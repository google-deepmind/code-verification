/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Lowering.CertDefs

import ProofLib.X86.Lowering.CertLemmas
import ProofLib.X86.Lowering.CertSites
import ProofLib.X86.V4.L0Machine
import ProofLib.X86.Logic.Hoare
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Core.V4.Core.Eval

/-!
# Placement-Generic x86-64 Lowering Certificate (`ProofLib.X86.Lowering.Cert`)

Uniform placement-generic lowering certificate inhabiting `ProofLib.X86.Program.X86LowerCert` in
`LeakModel.erased` (`[IsErasedLeakModel lm]`) and arbitrary `tls : Option (BitVec 64)`.
Re-exports all computable descriptors and steppers from `ProofLib.X86.Lowering.CertDefs`.
-/

set_option autoImplicit false

namespace ProofLib.X86.Lowering

open _root_.X86 (Reg64 Reg8 XmmReg CondCode X86Regs OpSize baseDispAddr)
open _root_.X86.ObjLink (CodeAtom RelocSite TargetRef LinkPlacement CodeAtomLoaded
  codeAtomRealizesSlice codeAtomRealizesSlice_bounds)
open AtomSep AtomSep.IPM
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Core.V5
open ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open scoped X86.SepNotation

public section

/-- Check that a terminator edge to block `tgt` with arguments `tgtArgs` matches `tgt`'s entry
    address `wantOff`, parameter locations, and stack-frame state. -/
@[expose] def checkBranchEdge (cert : X86AtomCert) (m : SymLocs) (depth : Nat)
    (fs : X86FrameState) (wantOff : BitVec 64) (tgt : BlockId) (tgtArgs : List VarId) : Bool :=
  match cert.machCfg.blocks[tgt]?, cert.l1Fn.blocks[tgt]? with
  | some tgtMb, some tgtBlk =>
      (tgtMb.addr == wantOff) &&
      (tgtArgs.length == tgtBlk.params.length) &&
      (certBlkParamLocs cert tgt).length == tgtBlk.params.length &&
      SymLocs.paramLocsValid (certBlkParamLocs cert tgt) (certBlkFrame cert tgt) &&
      X86FrameState.beq fs (certBlkFrame cert tgt) &&
      m.preservesFrame depth fs &&
      checkLocsMatchVars m depth (certBlkParamLocs cert tgt) tgtArgs
  | _, _ => false

/-- Compact 9-way classification of an `X86.Instr` for `checkInsnStreamStep`. -/
inductive InsnAction where
  | pushSave (r : Reg64)
  | popSave (r : Reg64)
  | subRsp (imm : BitVec 64)
  | addRsp (imm : BitVec 64)
  | callInd (target : X86.RmOperand)
  | ret0
  | jmpRel (disp : BitVec 64)
  | jccRel (cond : X86.CondCode) (disp : BitVec 64)
  | normal (inst : X86.Instr)

/-- Classify an `X86.Instr` into one of the 9 `InsnAction` cases. -/
@[expose] def classifyInsn : X86.Instr → InsnAction
  | .push .Q64 (.reg r) => .pushSave r
  | .pop .Q64 (.reg r) => .popSave r
  | .alu .sub .Q64 (.reg .rsp) (.imm imm) => .subRsp imm
  | .alu .add .Q64 (.reg .rsp) (.imm imm) => .addRsp imm
  | .callInd target => .callInd target
  | .ret imm => if imm == 0#16 then .ret0 else .normal (.ret imm)
  | .jmpRel disp => .jmpRel disp
  | .jccRel cond disp => .jccRel cond disp
  | other => .normal other

/-- Peek past leading `.undef` materialization ops to extract the `CallConvId` of a `.callInd`. -/
@[expose] def peekCallIndCc? : List Op → Option CallConvId
  | .undef _ :: rest => peekCallIndCc? rest
  | .callInd _ ccId _ :: _ => some ccId
  | _ => none

/-- Shared tail checker for indirect memory calls (`call qword [addr]` and relocated
    `.abs32sCallInd`/`.pc32CallInd`) given address ops `aOps` pushing `nA` values. -/
@[expose] def checkCallIndMemTail (cert : X86AtomCert) (m : SymLocs) (depth : Nat)
    (fs : X86FrameState) (remOps : List Op) (aOps : List Op) (nA : Nat)
    (k : SymLocs → Nat → List Op → Bool) : Bool :=
  let allocSz := certAllocaSize cert
  let loadOps := aOps ++ [.load .w64 0]
  let nLoad := nA + 1
  match stripPrefixOps loadOps remOps, nonCallOpsPushCount depth loadOps with
  | some remAfterLoad, some p =>
      if p != nLoad then false
      else
        let m1 := m.shift nLoad
        let depth1 := depth + nLoad
        match peekCallIndCc? remAfterLoad with
        | none => false
        | some ccId =>
            match x86CertCallConvTable.lookup ccId with
            | none => false
            | some calleeCc =>
                match consumeUndefLocs m1 depth1 fs calleeCc.argLocs remAfterLoad with
                | some (mPre, depthPre, .callInd vTgt ccId' argVars :: restOps) =>
                    let nRet := calleeCc.retLocs.length
                    let okPre :=
                      (ccId' == ccId) && (vTgt == depthPre - depth1) && decide (vTgt < depthPre) &&
                      decide (fs.totalOff % 16 = 8) && decide (fs.totalOff ≤ cert.frameSize) &&
                      (if allocSz == 0 then true else fs.totalOff == cert.frameSize) &&
                      mPre.preservesFrame depthPre fs &&
                      checkLocsMatchVars mPre depthPre calleeCc.argLocs argVars &&
                      SymLocs.locsNodup calleeCc.retLocs &&
                      SymLocs.paramLocsValid calleeCc.retLocs fs
                    if !okPre then false
                    else k (callPostLocs mPre depthPre fs calleeCc) (depthPre + nRet) restOps
                | _ => false
  | _, _ => false

/-- Single-instruction step of `checkInsnStreamAux`, factored out so equation reduction stays tiny. -/
@[expose] def checkInsnStreamStep (cert : X86AtomCert) (lm : LeakModel) (cc : CallConv X86Loc)
    (spans : List (Nat × Nat)) (curOff : BitVec 64) (remBytes : List (BitVec 8))
    (m : SymLocs) (depth : Nat) (fs : X86FrameState)
    (remOps : List Op) (term : Term) (bs : List (BitVec 8)) (offBv : BitVec 64)
    (rest : List (List (BitVec 8) × BitVec 64))
    (k : BitVec 64 → List (BitVec 8) → SymLocs → Nat → X86FrameState → List Op → Bool) : Bool :=
  if offBv != curOff then false
  else
    let off := offBv.toNat
    let nextOffBv := offBv + BitVec.ofNat 64 bs.length
    let allocSz := certAllocaSize cert
    let savedCap := cert.frameSize - allocSz
    -- 1. Check relocated callee site (`call rel32`, tail `jmp rel32`, or `call *sym@GOTPCREL(%rip)`)
    match findCalleeSite? cert.callees off with
    | some c =>
        let wantLen := if c.isGot then 6 else 5
        if bs.length != wantLen then false
        else if c.isTail then
          if c.isGot then false
          else match rest, term, x86CertCallConvTable.lookup c.ccId with
          | [], .tailCall sym ccId argVars, some calleeCc =>
              match consumeUndefLocs m depth fs calleeCc.argLocs remOps with
              | some (mPre, depthPre, []) =>
                  (allocSz == 0 || cert.tailAlloca) &&
                  (sym == c.symId) && (ccId == c.ccId) &&
                  (fs.pushed.isEmpty) && (fs.frameBytes == 0) &&
                  (calleeCc.retLocs.map x86LocIdx == cc.retLocs.map x86LocIdx) &&
                  mPre.preservesFrame depthPre fs &&
                  checkLocsMatchVars mPre depthPre calleeCc.argLocs argVars
              | _ => false
          | _, _, _ => false
        else
          match x86CertCallConvTable.lookup c.ccId with
          | some calleeCc =>
              match consumeUndefLocs m depth fs calleeCc.argLocs remOps with
              | some (mPre, depthPre, .call sym ccId argVars :: restOps) =>
                  let nRet := calleeCc.retLocs.length
                  let okPre :=
                    (sym == c.symId) && (ccId == c.ccId) &&
                    decide (fs.totalOff % 16 = 8) &&
                    decide (fs.totalOff ≤ cert.frameSize) &&
                    (if allocSz == 0 then true else fs.totalOff == cert.frameSize) &&
                    mPre.preservesFrame depthPre fs &&
                    checkLocsMatchVars mPre depthPre calleeCc.argLocs argVars &&
                    SymLocs.locsNodup calleeCc.retLocs &&
                    SymLocs.paramLocsValid calleeCc.retLocs fs
                  if !okPre then false
                  else
                    let mPost := callPostLocs mPre depthPre fs calleeCc
                    k nextOffBv (remBytes.drop bs.length) mPost (depthPre + nRet) fs restOps
              | _ => false
          | none => false
    | none =>
    -- 2. Check relocated data-ref site (`pc32Lea`, `abs32MovImm`, `abs32sDisp`, `pc32Load`,
    --    `abs32sDispExt`, `pc32DispExt`, `abs32sMovMemImm`)
    match findDataRefSite? cert.dataRefs off with
    | some d =>
        if bs.length != (d.nextOff - d.insnOff) then false
        else
          match d.kind with
          | .pc32Lea =>
              if bs.length != 7 then false
              else
                match ripRelDst? (cert.atom.bytes.getD off 0#8) (cert.atom.bytes.getD (off + 2) 0#8),
                      remOps with
                | some dst, .pure (.symAddr sym 0) [] :: restOps =>
                    if sym != d.symId then false
                    else
                      let mNext := (m.shift 1).set (.gpr dst) 0
                      k nextOffBv (remBytes.drop bs.length) mNext (depth + 1) fs restOps
                | _, _ => false
          | .abs32MovImm =>
              if d.isGot then false
              else match abs32MovImmDst? cert.atom d.insnOff d.relocOff, remOps with
              | some dst, .pure (.symAddr sym 0) [] :: restOps =>
                  if sym != d.symId then false
                  else
                    let mNext := (m.shift 1).set (.gpr dst) 0
                    k nextOffBv (remBytes.drop bs.length) mNext (depth + 1) fs restOps
              | _, _ => false
          | .abs32sDisp | .pc32Load =>
              if d.isGot then false
              else
                let isRip := d.kind == .pc32Load
                let pfx := (cert.atom.bytes.drop d.insnOff).take (d.relocOff - d.insnOff)
                let rspAllocaOff? : Option Int :=
                  if allocSz > 0 && (m.lookup (.gpr .rsp) == some depth) then
                    some (Int.ofNat (cert.frameSize - fs.totalOff))
                  else none
                match parseDisp32MemPfx? pfx isRip with
                | none => false
                | some info =>
                    match stepRelocDisp32Insn? lm m rspAllocaOff? d.symId info with
                    | none => false
                    | some (expOps, nPush, mNext) =>
                        match stripPrefixOps expOps remOps, nonCallOpsPushCount depth expOps with
                        | some restOps, some p =>
                            if p != nPush then false
                            else k nextOffBv (remBytes.drop bs.length) mNext (depth + nPush) fs restOps
                        | _, _ => false
          | .abs32sDispExt | .pc32DispExt =>
              if d.isGot then false
              else
                let isRip := d.kind == .pc32DispExt
                let pfx := (cert.atom.bytes.drop d.insnOff).take (d.relocOff - d.insnOff)
                let suf := if isRip then (cert.atom.bytes.drop (d.relocOff + 4)).take (d.nextOff - (d.relocOff + 4)) else []
                let rspAllocaOff? : Option Int :=
                  if allocSz > 0 && (m.lookup (.gpr .rsp) == some depth) then
                    some (Int.ofNat (cert.frameSize - fs.totalOff))
                  else none
                match parseDisp32Ext? pfx suf isRip with
                | none => false
                | some info =>
                    match stepRelocDisp32ExtInsn? lm m rspAllocaOff? d.symId info cert.reqCpu with
                    | none => false
                    | some (expOps, nPush, mNext) =>
                        match stripPrefixOps expOps remOps, nonCallOpsPushCount depth expOps with
                        | some restOps, some p =>
                            if p != nPush then false
                            else k nextOffBv (remBytes.drop bs.length) mNext (depth + nPush) fs restOps
                        | _, _ => false
          | .abs32sMovMemImm =>
              if d.isGot then false
              else
                let pfx := (cert.atom.bytes.drop d.insnOff).take (d.relocOff - d.insnOff)
                let rspAllocaOff? : Option Int :=
                  if allocSz > 0 && (m.lookup (.gpr .rsp) == some depth) then
                    some (Int.ofNat (cert.frameSize - fs.totalOff))
                  else none
                match parseAbs32sMovMemImm? pfx with
                | none => false
                | some (sz, addr) =>
                    match stepAbs32sMovMemImm? m rspAllocaOff? d.symId sz addr with
                    | none => false
                    | some (expOps, nPush, mNext) =>
                        match stripPrefixOps expOps remOps, nonCallOpsPushCount depth expOps with
                        | some restOps, some p =>
                            if p != nPush then false
                            else k nextOffBv (remBytes.drop bs.length) mNext (depth + nPush) fs restOps
                        | _, _ => false
          | .abs32sCallInd | .pc32CallInd =>
              if !cert.hasCallInd || d.isGot then false
              else
                let isRip := d.kind == .pc32CallInd
                let pfx := (cert.atom.bytes.drop d.insnOff).take (d.relocOff - d.insnOff)
                let rspAllocaOff? : Option Int :=
                  if allocSz > 0 && (m.lookup (.gpr .rsp) == some depth) then
                    some (Int.ofNat (cert.frameSize - fs.totalOff))
                  else none
                match parseCallIndDisp32? pfx isRip with
                | none => false
                | some (base?, index?) =>
                    let addrRes? : Option (List Op × Nat) :=
                      if isRip then some ([.pure (.symAddr d.symId 0) []], 1)
                      else memAddrSymOps m rspAllocaOff? d.symId base? index?
                    match addrRes? with
                    | none => false
                    | some (aOps, nA) =>
                        checkCallIndMemTail cert m depth fs remOps aOps nA
                          (fun mPost dPost restOps =>
                            k nextOffBv (remBytes.drop bs.length) mPost dPost fs restOps)
    | none =>
    -- 2b. Check relocated dense switch jump-table site (`jmp qword [idx*8 + tbl_sym]`)
    match findSwitchSite? cert.switchSites off with
    | some sw =>
        if bs.length != sw.nextOff - sw.insnOff then false
        else
          let pfx := (cert.atom.bytes.drop sw.insnOff).take (sw.relocOff - sw.insnOff)
          match parseJmpIndTablePfx? pfx, rest, term with
          | some idxReg, [], .switch scrut arms none =>
              let armLocs := (arms.map fun (tgt, _) => certBlkParamLocs cert tgt).flatten
              match consumeUndefLocs m depth fs armLocs remOps with
              | some (mPre, depthPre, []) =>
                  match mPre.lookup (.gpr idxReg) with
                  | some vIdx =>
                      (vIdx == scrut) && decide (scrut < depthPre) &&
                      (arms.length == sw.armOffs.length) &&
                      ((arms.zip sw.armOffs).all fun ((tgt, tgtArgs), armOff) =>
                        checkBranchEdge cert mPre depthPre fs (BitVec.ofNat 64 armOff) tgt tgtArgs)
                  | none => false
              | _ => false
          | _, _, _ => false
    | none =>
    -- 3. Non-relocated instruction slice from `atom.bytes` (O(|bs| + |relocs|) via threaded suffix)
    match checkInsnSliceFast spans off bs remBytes with
    | none => false
    | some remNext =>
      match X86.decode bs with
      | none => false
      | some (inst, dlen) =>
          if dlen != bs.length then false
          else
            match classifyInsn inst with
            -- Prologue/stack-arg `push r`
            | .pushSave r =>
                if fs.frameBytes == 0 && (calleeSavedIdx? r).isSome &&
                   !regInList r fs.pushed && decide (8 * fs.pushed.length + 8 ≤ savedCap) &&
                   (m.lookup (.gpr .rsp) == some depth) &&
                   (match calleeSavedIdx? r with
                    | some slot => m.lookup (.gpr r) == some (depth + 2 + slot)
                    | none => false) then
                  let fs' : X86FrameState := { pushed := r :: fs.pushed, frameBytes := 0 }
                  let m' := ((m.killVar depth).kill (.gpr r)).set (.gpr .rsp) depth
                  k nextOffBv remNext m' depth fs' remOps
                else if allocSz == 0 && fs.frameBytes == 0 && (calleeSavedIdx? r).isNone &&
                        decide (fs.totalOff + 8 ≤ cert.frameSize) &&
                        (m.lookup (.gpr .rsp) == some depth) then
                  let fs' : X86FrameState := { fs with frameBytes := 8 }
                  let m' := (m.killVar depth).set (.gpr .rsp) depth
                  k nextOffBv remNext m' depth fs' remOps
                else if allocSz > 0 && 8 * fs.pushed.length == savedCap &&
                        decide (fs.frameBytes + 8 ≤ allocSz) &&
                        (m.lookup (.gpr .rsp) == some depth) then
                  let slotOff : Int := Int.ofNat (allocSz - fs.frameBytes - 8)
                  match m.lookup (.gpr r) with
                  | some vR =>
                      if decide (vR < depth) then
                        let expOps : List Op :=
                          [.pure (.allocaAddr 0 slotOff) [], .store .w64 0 (vR + 1)]
                        match stripPrefixOps expOps remOps, nonCallOpsPushCount depth expOps with
                        | some restOps, some 1 =>
                            let fs' : X86FrameState := { fs with frameBytes := fs.frameBytes + 8 }
                            let m' := ((m.killVar depth).shift 1).set (.gpr .rsp) (depth + 1)
                            k nextOffBv remNext m' (depth + 1) fs' restOps
                        | _, _ => false
                      else
                        let expOps : List Op :=
                          [.undef (.int .w64), .pure (.allocaAddr 0 slotOff) [], .store .w64 0 1]
                        match stripPrefixOps expOps remOps with
                        | some restOps =>
                            let fs' : X86FrameState := { fs with frameBytes := fs.frameBytes + 8 }
                            let m' := ((m.killVar depth).shift 2).set (.gpr .rsp) (depth + 2)
                            k nextOffBv remNext m' (depth + 2) fs' restOps
                        | none => false
                  | none =>
                      let expOps : List Op :=
                        [.undef (.int .w64), .pure (.allocaAddr 0 slotOff) [], .store .w64 0 1]
                      match stripPrefixOps expOps remOps with
                      | some restOps =>
                          let fs' : X86FrameState := { fs with frameBytes := fs.frameBytes + 8 }
                          let m' := ((m.killVar depth).shift 2).set (.gpr .rsp) (depth + 2)
                          k nextOffBv remNext m' (depth + 2) fs' restOps
                      | none => false
                else false
            -- Epilogue: `pop r` (callee-saved LIFO, or scratch 8-byte alignment pop)
            | .popSave r =>
                match fs.pushed, calleeSavedIdx? r with
                | rTop :: restPushed, some slot =>
                    if fs.frameBytes != 0 || rTop.toNat != r.toNat ||
                       (m.lookup (.gpr .rsp) != some depth) then false
                    else
                      let fs' : X86FrameState := { pushed := restPushed, frameBytes := 0 }
                      let m' := ((m.killVar depth).set (.gpr r) (depth + 2 + slot)).set (.gpr .rsp) depth
                      k nextOffBv remNext m' depth fs' remOps
                | _, none =>
                    if !regNotRsp r || (m.lookup (.gpr .rsp) != some depth) then false
                    else if allocSz == 0 then
                      if fs.frameBytes != 8 then false
                      else
                        let fs' : X86FrameState := { fs with frameBytes := 0 }
                        let m' := ((m.killVar depth).kill (.gpr r)).set (.gpr .rsp) depth
                        k nextOffBv remNext m' depth fs' remOps
                    else if decide (8 ≤ fs.frameBytes) && (8 * fs.pushed.length == savedCap) then
                      let slotOff : Int := Int.ofNat (allocSz - fs.frameBytes)
                      let expOps : List Op := [.pure (.allocaAddr 0 slotOff) [], .load .w64 0]
                      match stripPrefixOps expOps remOps with
                      | some restOps =>
                          let fs' : X86FrameState := { fs with frameBytes := fs.frameBytes - 8 }
                          let m' := (((m.killVar depth).shift 2).set (.gpr r) 0).set (.gpr .rsp) (depth + 2)
                          k nextOffBv remNext m' (depth + 2) fs' restOps
                      | none => false
                    else false
                | _, _ => false
            -- Prologue / stack-arg frame allocation: `sub rsp, imm` (0 L1 ops)
            | .subRsp imm =>
                let immNat := imm.toNat
                let sizeOk :=
                  if allocSz == 0 then fs.frameBytes == 0 && decide (fs.totalOff + immNat ≤ cert.frameSize)
                  else decide (fs.frameBytes + immNat ≤ allocSz) && (8 * fs.pushed.length == savedCap)
                if !sizeOk || (m.lookup (.gpr .rsp) != some depth) then false
                else
                  let fs' : X86FrameState := { fs with frameBytes := fs.frameBytes + immNat }
                  let m' :=
                    ((m.killVar depth).killAll
                      [.flag .cf, .flag .pf, .flag .af, .flag .zf, .flag .sf, .flag .of]).set
                      (.gpr .rsp) depth
                  k nextOffBv remNext m' depth fs' remOps
            -- Epilogue / stack-arg cleanup: `add rsp, imm` (0 L1 ops)
            | .addRsp imm =>
                let immNat := imm.toNat
                let sizeOk :=
                  if allocSz == 0 then fs.frameBytes == immNat
                  else decide (immNat ≤ fs.frameBytes)
                if !sizeOk || (m.lookup (.gpr .rsp) != some depth) then false
                else
                  let fs' : X86FrameState := { fs with frameBytes := fs.frameBytes - immNat }
                  let m' :=
                    ((m.killVar depth).killAll
                      [.flag .cf, .flag .pf, .flag .af, .flag .zf, .flag .sf, .flag .of]).set
                      (.gpr .rsp) depth
                  k nextOffBv remNext m' depth fs' remOps
            -- Indirect call: `call r64` or `call qword [addr]`
            | .callInd target =>
                if !cert.hasCallInd then false
                else
                  match target with
                  | .reg r =>
                      if !regNotRsp r then false
                      else match peekCallIndCc? remOps with
                      | none => false
                      | some ccId =>
                          match x86CertCallConvTable.lookup ccId with
                          | none => false
                          | some calleeCc =>
                              match consumeUndefLocs m depth fs calleeCc.argLocs remOps with
                              | some (mPre, depthPre, .callInd vTgt ccId' argVars :: restOps) =>
                                  let nRet := calleeCc.retLocs.length
                                  let okPre :=
                                    (ccId' == ccId) &&
                                    (mPre.lookup (.gpr r) == some vTgt) &&
                                    decide (vTgt < depthPre) &&
                                    decide (fs.totalOff % 16 = 8) &&
                                    decide (fs.totalOff ≤ cert.frameSize) &&
                                    (if allocSz == 0 then true else fs.totalOff == cert.frameSize) &&
                                    mPre.preservesFrame depthPre fs &&
                                    checkLocsMatchVars mPre depthPre calleeCc.argLocs argVars &&
                                    SymLocs.locsNodup calleeCc.retLocs &&
                                    SymLocs.paramLocsValid calleeCc.retLocs fs
                                  if !okPre then false
                                  else
                                    let mPost := callPostLocs mPre depthPre fs calleeCc
                                    k nextOffBv remNext mPost (depthPre + nRet) fs restOps
                              | _ => false
                  | .mem addr =>
                      let rspAllocaOff? : Option Int :=
                        if allocSz > 0 && (m.lookup (.gpr .rsp) == some depth) then
                          some (Int.ofNat (cert.frameSize - fs.totalOff))
                        else none
                      match memAddrOps m rspAllocaOff? addr with
                      | none => false
                      | some (aOps, nA) =>
                          checkCallIndMemTail cert m depth fs remOps aOps nA
                            (fun mPost dPost restOps => k nextOffBv remNext mPost dPost fs restOps)
                  | .reg8 _ => false
            -- Terminator: `ret` (`C3`)
            | .ret0 =>
                match rest, term with
                | [], .ret retVars =>
                    match consumeUndefLocs m depth fs cc.retLocs remOps with
                    | some (mPre, depthPre, []) =>
                        (bs == [0xC3#8]) &&
                        fs.pushed.isEmpty && (fs.frameBytes == 0) &&
                        mPre.preservesFrame depthPre fs &&
                        checkLocsMatchVars mPre depthPre cc.retLocs retVars
                    | _ => false
                | _, _ => false
            -- Terminator: unconditional `jmp rel`
            | .jmpRel disp =>
                match rest, term with
                | [], .br tgt tgtArgs =>
                    match consumeUndefLocs m depth fs (certBlkParamLocs cert tgt) remOps with
                    | some (mPre, depthPre, []) =>
                        checkBranchEdge cert mPre depthPre fs (nextOffBv + disp) tgt tgtArgs
                    | _ => false
                | _, _ => false
            -- Terminator: conditional `jcc rel`
            | .jccRel cond disp =>
                match rest, term with
                | [], .condBr condVar thenBlk thenArgs elseBlk elseArgs =>
                    if !condFlagsOkBool cond m then false
                    else
                      let c := condCodeEval cond m.toMap
                      let n := c.1.length
                      match stripPrefixOps c.1 remOps, nonCallOpsPushCount depth c.1 with
                      | some remAfter, some p =>
                          if p != n then false
                          else
                            let edgeLocs := certBlkParamLocs cert thenBlk ++ certBlkParamLocs cert elseBlk
                            match consumeUndefLocs (m.shift n) (depth + n) fs edgeLocs remAfter with
                            | some (mPre, depthPre, []) =>
                                let u := depthPre - (depth + n)
                                (c.2 + u == condVar) && decide (condVar < depthPre) &&
                                checkBranchEdge cert mPre depthPre fs (nextOffBv + disp)
                                  thenBlk thenArgs &&
                                checkBranchEdge cert mPre depthPre fs nextOffBv
                                  elseBlk elseArgs
                            | _ => false
                      | _, _ => false
                | _, _ => false
            -- Standard body instruction via `stepNormalInsn?`
            | .normal other =>
                let rspAllocaOff? : Option Int :=
                  if allocSz > 0 && (m.lookup (.gpr .rsp) == some depth) then
                    some (Int.ofNat (cert.frameSize - fs.totalOff))
                  else none
                match stepNormalInsn? lm m depth other rspAllocaOff? cert.reqCpu with
                | none => false
                | some (expOps, nPush, mNext) =>
                    match stripPrefixOps expOps remOps, nonCallOpsPushCount depth expOps with
                    | some restOps, some p =>
                        if p != nPush then false
                        else
                          k nextOffBv remNext mNext (depth + nPush) fs restOps
                    | _, _ => false

/-- Fast symbolic execution of a block's instruction stream threading precomputed relocation
    spans and the remaining `atom.bytes` suffix (`O(|stream|)` byte checks per block). -/
@[expose] def checkInsnStreamAux (cert : X86AtomCert) (lm : LeakModel) (cc : CallConv X86Loc)
    (spans : List (Nat × Nat)) (curOff : BitVec 64) (remBytes : List (BitVec 8))
    (m : SymLocs) (depth : Nat) (fs : X86FrameState)
    (remOps : List Op) (term : Term) : List (List (BitVec 8) × BitVec 64) → Bool
  | [] =>
      -- Fall-through `br` (with optional `.undef` edge materialization) or dead `.unreachable` block
      match term with
      | .br tgt tgtArgs =>
          match consumeUndefLocs m depth fs (certBlkParamLocs cert tgt) remOps with
          | some (mPre, depthPre, []) =>
              checkBranchEdge cert mPre depthPre fs curOff tgt tgtArgs
          | _ => false
      | .unreachable => remOps.isEmpty
      | _ => false
  | (bs, offBv) :: rest =>
      -- Any instruction stream (e.g. `ud2` / `hlt` trap) satisfies a `.unreachable` (`⊥`) suffix
      match remOps, term with
      | [], .unreachable => true
      | _, _ =>
          checkInsnStreamStep cert lm cc spans curOff remBytes m depth fs remOps term bs offBv rest
            (fun nextOff nextRem m' depth' fs' remOps' =>
              checkInsnStreamAux cert lm cc spans nextOff nextRem m' depth' fs' remOps' term rest)

/-- Check the symbolic execution of a block's instruction stream `(insns.zip staticPcs)` against
    remaining L1 ops `remOps` and terminator `term`. -/
@[expose] def checkInsnStream (cert : X86AtomCert) (lm : LeakModel) (cc : CallConv X86Loc)
    (curOff : BitVec 64) (m : SymLocs) (depth : Nat) (fs : X86FrameState)
    (remOps : List Op) (term : Term) (stream : List (List (BitVec 8) × BitVec 64)) : Bool :=
  checkInsnStreamAux cert lm cc (certRelocSpans cert.atom) curOff
    (cert.atom.bytes.drop curOff.toNat) m depth fs remOps term stream

/-! ## 4. Whole-Certificate & Sharded Checkers (`checkX86AtomCert`, `checkX86AtomCertShard`) -/

/-- Check one `(MachBlock, V4Block)` pair against `cert` under `lm` using precomputed `spans`. -/
@[expose] def checkX86BlockWith (cert : X86AtomCert) (lm : LeakModel)
    (spans : List (Nat × Nat)) (blkId : BlockId)
    (mb : MachBlock (List (BitVec 8))) (blk : V4Block) : Bool :=
  match x86CertCallConvTable.lookup cert.ccId with
  | none => false
  | some cc =>
      let pLocs := certBlkParamLocs cert blkId
      let fs := certBlkFrame cert blkId
      (mb.staticPcs.length == mb.insns.length) &&
      (pLocs.length == blk.params.length) &&
      SymLocs.paramLocsValid pLocs fs &&
      frameStateOk cert fs &&
      (if blkId == cert.l1Fn.entry then
         (mb.addr == 0#64) && fs.pushed.isEmpty && (fs.frameBytes == 0) &&
         (pLocs.map x86LocIdx == cc.argLocs.map x86LocIdx)
       else true) &&
      checkInsnStreamAux cert lm cc spans mb.addr (cert.atom.bytes.drop mb.addr.toNat)
        (SymLocs.mkBlockEntry pLocs fs) blk.params.length fs
        blk.ops blk.term (mb.insns.zip mb.staticPcs)

/-- Check one `(MachBlock, V4Block)` pair against `cert` under `lm`. -/
@[expose] def checkX86Block (cert : X86AtomCert) (lm : LeakModel)
    (blkId : BlockId) (mb : MachBlock (List (BitVec 8))) (blk : V4Block) : Bool :=
  checkX86BlockWith cert lm (certRelocSpans cert.atom) blkId mb blk

theorem checkInsnStreamAux_with_stackNeed (cert : X86AtomCert) (s : Nat) (lm : LeakModel)
    (cc : CallConv X86Loc) (spans : List (Nat × Nat))
    (curOff : BitVec 64) (remBytes : List (BitVec 8))
    (m : SymLocs) (depth : Nat) (fs : X86FrameState)
    (remOps : List Op) (term : Term) (stream : List (List (BitVec 8) × BitVec 64)) :
    checkInsnStreamAux { cert with stackNeed := s } lm cc spans curOff remBytes m depth fs remOps term stream =
      checkInsnStreamAux cert lm cc spans curOff remBytes m depth fs remOps term stream := by
  induction stream generalizing curOff remBytes m depth fs remOps with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨_, _⟩
      unfold checkInsnStreamAux
      have hF :
          (fun a b c d e f =>
            checkInsnStreamAux { cert with stackNeed := s } lm cc spans a b c d e f term rest) =
          (fun a b c d e f =>
            checkInsnStreamAux cert lm cc spans a b c d e f term rest) := by
        funext a b c d e f; exact ih a b c d e f
      rw [hF]; rfl

theorem checkInsnStream_with_stackNeed (cert : X86AtomCert) (s : Nat) (lm : LeakModel)
    (cc : CallConv X86Loc) (curOff : BitVec 64) (m : SymLocs) (depth : Nat) (fs : X86FrameState)
    (remOps : List Op) (term : Term) (stream : List (List (BitVec 8) × BitVec 64)) :
    checkInsnStream { cert with stackNeed := s } lm cc curOff m depth fs remOps term stream =
      checkInsnStream cert lm cc curOff m depth fs remOps term stream :=
  checkInsnStreamAux_with_stackNeed cert s lm cc (certRelocSpans cert.atom) curOff
    (cert.atom.bytes.drop curOff.toNat) m depth fs remOps term stream

theorem checkX86BlockWith_with_stackNeed (cert : X86AtomCert) (s : Nat) (lm : LeakModel)
    (spans : List (Nat × Nat)) (blkId : BlockId)
    (mb : MachBlock (List (BitVec 8))) (blk : V4Block) :
    checkX86BlockWith { cert with stackNeed := s } lm spans blkId mb blk =
      checkX86BlockWith cert lm spans blkId mb blk := by
  unfold checkX86BlockWith
  cases x86CertCallConvTable.lookup cert.ccId with
  | none => rfl
  | some _ => simp only [checkInsnStreamAux_with_stackNeed]; rfl

/-- Pure header check verifying metadata, relocation sites, L1→L2 `checkRaise`, and raw-table
    consistency (independent of per-block Cert 1 sharding). -/
@[expose] def checkX86AtomCertHeader (cert : X86AtomCert) (lm : LeakModel) : Bool :=
  match x86CertCallConvTable.lookup cert.ccId with
  | none => false
  | some cc =>
      (cert.l1Fn.cc == cert.ccId) &&
      (cert.machCfg.entry == cert.l1Fn.entry) &&
      (cert.machCfg.blocks.length == cert.l1Fn.blocks.length) &&
      decide ((if cert.hasCallInd then cert.frameSize + 8 else cert.frameSize) ≤ cert.stackNeed) &&
      (match cert.l1Fn.allocas with
       | [] => !cert.tailAlloca
       | [d] => decide (0 < d.size) && decide (d.size ≤ cert.frameSize) && decide (0 < d.align) && !cert.tailAlloca
       | _ => false) &&
      (cc.retLocs.all fun l => x86LocIdx l != x86LocIdx (.gpr .rsp)) &&
      cert.callees.all (checkCalleeSite cert.atom) &&
      cert.dataRefs.all (checkDataRefSite cert.atom) &&
      cert.switchSites.all (checkSwitchSite cert.atom) &&
      cert.l2Hints.rodata.isEmpty &&
      checkRawTableEntries cert.l2Hints.rawTable &&
      checkRaise lm cert.l1Fn cert.l2Hints cert.l2Fn

/-- Header check variant allowing `cert.tailAlloca = true` (functions with both `allocSz > 0`
    and a tail call after full frame teardown, proved sound via `x86LowerCert_of_shards_tailAlloca`). -/
@[expose] def checkX86AtomCertHeaderTailAlloca (cert : X86AtomCert) (lm : LeakModel) : Bool :=
  match x86CertCallConvTable.lookup cert.ccId with
  | none => false
  | some cc =>
      (cert.l1Fn.cc == cert.ccId) &&
      (cert.machCfg.entry == cert.l1Fn.entry) &&
      (cert.machCfg.blocks.length == cert.l1Fn.blocks.length) &&
      decide ((if cert.hasCallInd then cert.frameSize + 8 else cert.frameSize) ≤ cert.stackNeed) &&
      (match cert.l1Fn.allocas with
       | [] => true
       | [d] => decide (0 < d.size) && decide (d.size ≤ cert.frameSize) && decide (0 < d.align)
       | _ => false) &&
      (cc.retLocs.all fun l => x86LocIdx l != x86LocIdx (.gpr .rsp)) &&
      cert.callees.all (checkCalleeSite cert.atom) &&
      cert.dataRefs.all (checkDataRefSite cert.atom) &&
      cert.switchSites.all (checkSwitchSite cert.atom) &&
      cert.l2Hints.rodata.isEmpty &&
      checkRawTableEntries cert.l2Hints.rawTable &&
      checkRaise lm cert.l1Fn cert.l2Hints cert.l2Fn

/-- `L1CheckData` descriptor for `tailAlloca = true` certificates. -/
@[expose] def x86AtomCheckDataTailAlloca (cert : X86AtomCert) (lm : LeakModel) :
    L1CheckData (List (BitVec 8)) :=
  let spans := certRelocSpans cert.atom
  { checkEntry := fun _ _ => checkX86AtomCertHeaderTailAlloca cert lm
    checkBlock := fun _ _ blkId mb blk => checkX86BlockWith cert lm spans blkId mb blk }

/-- Single-file certificate checker for `tailAlloca = true` certificates (`allocSz > 0` + tail call). -/
@[expose] def checkX86AtomCertTailAlloca (cert : X86AtomCert) (lm : LeakModel) : Bool :=
  checkL0L1 (x86AtomCheckDataTailAlloca cert lm) cert.machCfg cert.l1Fn

/-- `L1CheckData` descriptor tying `checkX86AtomCertHeader` and `checkX86Block` directly to
    `ProofLib.V4.L1.{checkL0L1, checkL0L1Slice, L0L1BlocksOk}`. -/
@[expose] def x86AtomCheckData (cert : X86AtomCert) (lm : LeakModel) :
    L1CheckData (List (BitVec 8)) :=
  let spans := certRelocSpans cert.atom
  { checkEntry := fun _ _ => checkX86AtomCertHeader cert lm
    checkBlock := fun _ _ blkId mb blk => checkX86BlockWith cert lm spans blkId mb blk }

/-- Sharded certificate checker verifying block slice `[start, start + count)` of `cert` via
    `ProofLib.V4.L1.checkL0L1Slice` (composable via `l0L1Slice_ok` + `ListForall2.append_zipIdx`). -/
@[expose] def checkX86AtomCertShard (cert : X86AtomCert) (lm : LeakModel)
    (start count : Nat) : Bool :=
  checkL0L1Slice (x86AtomCheckData cert lm) cert.machCfg cert.l1Fn start count

/-- Single-file certificate checker verifying header, all relocations, all L0→L1 blocks, and
    L1→L2 `checkRaise` in one `decide +kernel` call. -/
@[expose] def checkX86AtomCert (cert : X86AtomCert) (lm : LeakModel) : Bool :=
  checkL0L1 (x86AtomCheckData cert lm) cert.machCfg cert.l1Fn

/-- Build a `cpuOk` witness for a baseline certificate (no extra CPU features required). -/
theorem cpuOk_baseline {ctx : X86.SepProp} :
    ∃ cpu : Option X86.CpuProfile, X86CpuReq.baseline.holds cpu ∧ ctx ⊢ cpuRes cpu :=
  ⟨none, trivial,
    X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_emp ctx).symm)
      (X86.sepConj_elim_right ctx X86.emp)⟩

/-- Environment and placement agreement obligations connecting `cert` to concrete `ctx`, abstract
    `pl : LinkPlacement`, and V4 `envCtx` / `calleeStack` (standard `x86CallConvTable`, non-GOT calls). -/
structure X86AtomEnvOk (runCfg : X86.RunCfg) (lm : LeakModel) (tls : Option (BitVec 64))
    (ctx : X86.SepProp) (pl : LinkPlacement)
    (envCtx : ProofLib.X86.V4.X86EnvCtx) (calleeStack : SymId → Nat)
    (cert : X86AtomCert) : Prop where
  codeLoaded : ctx ⊢ CodeAtomLoaded cert.atom pl
  noExtern : ∀ pc, runCfg.prog.externAt? pc = none
  calleeAddrs : ∀ c ∈ cert.callees,
    pl.isUndefWeakTarget c.target = false ∧
    envCtx.symAddr c.symId =
      pl.targetBase c.target + BitVec.ofInt 64 (c.addend + ((c.nextOff : Int) - (c.relocOff : Int)))
  calleeSound : ∀ c ∈ cert.callees, ∀ (cc' : CallConv X86Loc) (spec : V4CallSpec X86.SepProp),
    x86CallConvTable.lookup c.ccId = some cc' →
    envCtx.calls c.symId c.ccId spec →
    FnSpecAt runCfg (envCtx.symAddr c.symId) ctx
      { cc := cc', spec := spec, stackNeed := calleeStack c.symId, lm := lm, tls := tls }
  calleeStacks : ∀ c ∈ cert.callees,
    (if c.isTail then calleeStack c.symId else calleeStack c.symId + 8 + cert.frameSize) ≤
      cert.stackNeed
  dataRefAddrs : ∀ d ∈ cert.dataRefs,
    pl.isUndefWeakTarget d.target = false ∧
    envCtx.symAddr d.symId =
      pl.targetBase d.target + BitVec.ofInt 64 d.effAddend
  cpuOk : ∃ cpu : Option X86.CpuProfile, cert.reqCpu.holds cpu ∧ ctx ⊢ cpuRes cpu := by
    exact ProofLib.X86.Lowering.cpuOk_baseline

/-- Build a `cpuOk` witness for a non-baseline certificate (`ssse3`/`avx`/`avx2`) from a concrete
    `X86.CpuProfile` owned by `ctx`. -/
theorem cpuOk_of_profile {ctx : X86.SepProp} {req : X86CpuReq} {c : X86.CpuProfile}
    (hcpu : req.holds (some c)) (hown : ctx ⊢ X86.cpuOwn c) :
    ∃ cpu : Option X86.CpuProfile, req.holds cpu ∧ ctx ⊢ cpuRes cpu :=
  ⟨some c, hcpu, hown⟩

/-- Zero-boilerplate `X86AtomEnvOk` constructor for leaf functions with no relocations. -/
theorem X86AtomEnvOk.leaf {runCfg : X86.RunCfg} {lm : LeakModel} {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} {pl : LinkPlacement} {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {calleeStack : SymId → Nat} {cert : X86AtomCert}
    (hCode : ctx ⊢ CodeAtomLoaded cert.atom pl)
    (hNoCallees : cert.callees = [] := by rfl)
    (hNoData : cert.dataRefs = [] := by rfl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hCpu : ∃ cpu : Option X86.CpuProfile, cert.reqCpu.holds cpu ∧ ctx ⊢ cpuRes cpu := by
      exact ProofLib.X86.Lowering.cpuOk_baseline) :
    X86AtomEnvOk runCfg lm tls ctx pl envCtx calleeStack cert where
  codeLoaded := hCode
  noExtern := hNoExt
  calleeAddrs := by rw [hNoCallees]; intro _ h; cases h
  calleeSound := by rw [hNoCallees]; intro _ h; cases h
  calleeStacks := by rw [hNoCallees]; intro _ h; cases h
  dataRefAddrs := by rw [hNoData]; intro _ h; cases h
  cpuOk := hCpu

/-- Extended environment and placement agreement obligations supporting `x86CertCallConvTable`
    (scalar-float and 2-register-return ABIs) and indirect `GOTPCREL*` call sites. -/
structure X86AtomEnvExtOk (runCfg : X86.RunCfg) (lm : LeakModel) (tls : Option (BitVec 64))
    (ctx : X86.SepProp) (pl : LinkPlacement)
    (envCtx : ProofLib.X86.V4.X86EnvCtx) (calleeStack : SymId → Nat)
    (cert : X86AtomCert) : Prop where
  codeLoaded : ctx ⊢ CodeAtomLoaded cert.atom pl
  noExtern : ∀ pc, runCfg.prog.externAt? pc = none
  calleeAddrs : ∀ c ∈ cert.callees,
    pl.isUndefWeakTarget c.target = false ∧
    envCtx.symAddr c.symId =
      pl.targetBase c.target + BitVec.ofInt 64 (c.addend + ((c.nextOff : Int) - (c.relocOff : Int)))
  calleeSound : ∀ c ∈ cert.callees, ∀ (cc' : CallConv X86Loc) (spec : V4CallSpec X86.SepProp),
    x86CertCallConvTable.lookup c.ccId = some cc' →
    envCtx.calls c.symId c.ccId spec →
    FnSpecAt runCfg (envCtx.symAddr c.symId) ctx
      { cc := cc', spec := spec, stackNeed := calleeStack c.symId, lm := lm, tls := tls }
  calleeGotSlots : ∀ c ∈ cert.callees, c.isGot = true →
    ctx ⊢ X86.ptsTo (pl.gotSlot c.target) .discarded (AsmCore.leBytes64 (envCtx.symAddr c.symId))
  calleeStacks : ∀ c ∈ cert.callees,
    (if c.isTail then calleeStack c.symId else calleeStack c.symId + 8 + cert.frameSize) ≤
      cert.stackNeed
  dataRefAddrs : ∀ d ∈ cert.dataRefs,
    pl.isUndefWeakTarget d.target = false ∧
    envCtx.symAddr d.symId =
      pl.targetBase d.target + BitVec.ofInt 64 d.effAddend
  dataRefGotSlots : ∀ d ∈ cert.dataRefs, d.isGot = true →
    ctx ⊢ X86.ptsTo (pl.gotSlot d.target) .discarded (AsmCore.leBytes64 (envCtx.symAddr d.symId))
  callIndSound : cert.hasCallInd = true →
    ∀ (targetAddr : BitVec 64) (ccId : CallConvId) (cc' : CallConv X86Loc) (spec : V4CallSpec X86.SepProp),
      x86CertCallConvTable.lookup ccId = some cc' →
      envCtx.callsInd targetAddr ccId spec →
      ∃ sn : Nat, sn + 8 + cert.frameSize ≤ cert.stackNeed ∧
        FnSpecAt runCfg targetAddr ctx
          { cc := cc', spec := spec, stackNeed := sn, lm := lm, tls := tls }
  switchTables : ∀ sw ∈ cert.switchSites,
    pl.isUndefWeakTarget sw.target = false ∧
    ∀ (i : Nat) (hi : i < sw.armOffs.length),
      ctx ⊢ X86.ptsTo
        (pl.targetBase sw.target + BitVec.ofInt 64 sw.addend + BitVec.ofNat 64 (8 * i))
        .discarded
        (AsmCore.leBytes64 (pl.atomAddr cert.atom.id + BitVec.ofNat 64 (sw.armOffs[i]'hi)))
  cpuOk : ∃ cpu : Option X86.CpuProfile, cert.reqCpu.holds cpu ∧ ctx ⊢ cpuRes cpu := by
    exact ProofLib.X86.Lowering.cpuOk_baseline

/-- Zero-boilerplate `X86AtomEnvExtOk` constructor for leaf functions with no relocations. -/
theorem X86AtomEnvExtOk.leaf {runCfg : X86.RunCfg} {lm : LeakModel} {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} {pl : LinkPlacement} {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {calleeStack : SymId → Nat} {cert : X86AtomCert}
    (hCode : ctx ⊢ CodeAtomLoaded cert.atom pl)
    (hNoCallees : cert.callees = [] := by rfl)
    (hNoData : cert.dataRefs = [] := by rfl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hNoCallInd : cert.hasCallInd = false := by rfl)
    (hNoSwitches : cert.switchSites = [] := by rfl)
    (hCpu : ∃ cpu : Option X86.CpuProfile, cert.reqCpu.holds cpu ∧ ctx ⊢ cpuRes cpu := by
      exact ProofLib.X86.Lowering.cpuOk_baseline) :
    X86AtomEnvExtOk runCfg lm tls ctx pl envCtx calleeStack cert where
  codeLoaded := hCode
  noExtern := hNoExt
  calleeAddrs := by rw [hNoCallees]; intro _ h; cases h
  calleeSound := by rw [hNoCallees]; intro _ h; cases h
  calleeGotSlots := by rw [hNoCallees]; intro _ h; cases h
  calleeStacks := by rw [hNoCallees]; intro _ h; cases h
  dataRefAddrs := by rw [hNoData]; intro _ h; cases h
  dataRefGotSlots := by rw [hNoData]; intro _ h; cases h
  callIndSound := by rw [hNoCallInd]; intro h; cases h
  switchTables := by rw [hNoSwitches]; intro _ h; cases h
  cpuOk := hCpu

/-- Lowering soundness judgment for functions that allocate a local stack alloca (`allocSz > 0`)
    and reclaim `midAllocaRes` inside tail-callee preconditions before jumping to a tail callee. -/
@[expose] def LowerCertTailAlloca
    (runCfg : X86.RunCfg) (entryAddr : BitVec 64) (ctx : X86.SepProp)
    (envCtx : (AllocaId → BitVec 64) → ProofLib.X86.V4.X86EnvCtx)
    (cc : CallConv X86Loc) (stackNeed : Nat) (lm : LeakModel) (tls : Option (BitVec 64))
    (abPred : (AllocaId → BitVec 64) → Prop) (fn : V4Fn) : Prop :=
  ∀ (rb : X86Regs) (retAddr : BitVec 64) (cap : Nat)
    (post tailPost : List Val → X86.SepProp),
    X86.rspAlignedEntry (rb.readReg64 .rsp) →
    rb.rflags.df = false →
    stackNeed ≤ cap →
    ∃ ab : AllocaId → BitVec 64, abPred ab ∧
      X86.Reaches runCfg entryAddr
        (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗
          X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          (midAllocaRes x86V4Arch.logic fn.allocas ab -∗
            wpFnTerm x86V4Arch lm (envCtx ab) (mkCallCfg tls) fn ab
              (fun rets => |==> (midAllocaRes x86V4Arch.logic fn.allocas ab ∗ post rets))
              (fun rets => |==> tailPost rets)
              (fun o _ => runCfg.onExit o) (readCallConvArgs cc rb)))
        (fun pc' =>
          ⌜pc' = retAddr⌝ ∗
          ∃ₛ rb' : X86Regs,
            ⌜SysvPreserved cc rb rb'⌝ ∗
            X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
            X86.stackBytes (rb.readReg64 .rsp) cap ∗
            (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb')))

/-- Lowering soundness judgment exposing the exact alloca base
    `ab 0 = rb.readReg64 .rsp - BitVec.ofNat 64 frameSize` (when `fn.allocas ≠ []`), allowing
    callers with SysV stack arguments at `[rsp + 8]`, `[rsp + 16]` to equate them with
    `ab 0 + frameSize + 8`, `ab 0 + frameSize + 16`. -/
@[expose] def LowerCertSp
    (runCfg : X86.RunCfg) (entryAddr : BitVec 64) (ctx : X86.SepProp)
    (envCtx : ProofLib.X86.V4.X86EnvCtx) (cc : CallConv X86Loc) (stackNeed frameSize : Nat)
    (lm : LeakModel) (tls : Option (BitVec 64))
    (abPred : (AllocaId → BitVec 64) → Prop) (fn : V4Fn) : Prop :=
  ∀ (rb : X86Regs) (retAddr : BitVec 64) (cap : Nat)
    (post tailPost : List Val → X86.SepProp),
    X86.rspAlignedEntry (rb.readReg64 .rsp) →
    rb.rflags.df = false →
    stackNeed ≤ cap →
    let ab : AllocaId → BitVec 64 :=
      if fn.allocas.isEmpty then fun _ => 0#64
      else fun _ => rb.readReg64 .rsp - BitVec.ofNat 64 frameSize
    X86.Reaches runCfg entryAddr
      (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        (⌜abPred ab⌝ -∗ midAllocaRes x86V4Arch.logic fn.allocas ab -∗
          wpFnTerm x86V4Arch lm envCtx (mkCallCfg tls) fn ab
            (fun rets => |==> (midAllocaRes x86V4Arch.logic fn.allocas ab ∗ post rets))
            (fun rets => |==> (midAllocaRes x86V4Arch.logic fn.allocas ab ∗ tailPost rets))
            (fun o _ => runCfg.onExit o) (readCallConvArgs cc rb)))
      (fun pc' =>
        ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb')))

/-- Tail-alloca lowering soundness judgment exposing the exact alloca base
    `ab 0 = rb.readReg64 .rsp - BitVec.ofNat 64 frameSize` (when `fn.allocas ≠ []`). -/
@[expose] def LowerCertTailAllocaSp
    (runCfg : X86.RunCfg) (entryAddr : BitVec 64) (ctx : X86.SepProp)
    (envCtx : (AllocaId → BitVec 64) → ProofLib.X86.V4.X86EnvCtx)
    (cc : CallConv X86Loc) (stackNeed frameSize : Nat) (lm : LeakModel) (tls : Option (BitVec 64))
    (abPred : (AllocaId → BitVec 64) → Prop) (fn : V4Fn) : Prop :=
  ∀ (rb : X86Regs) (retAddr : BitVec 64) (cap : Nat)
    (post tailPost : List Val → X86.SepProp),
    X86.rspAlignedEntry (rb.readReg64 .rsp) →
    rb.rflags.df = false →
    stackNeed ≤ cap →
    let ab : AllocaId → BitVec 64 :=
      if fn.allocas.isEmpty then fun _ => 0#64
      else fun _ => rb.readReg64 .rsp - BitVec.ofNat 64 frameSize
    X86.Reaches runCfg entryAddr
      (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        (⌜abPred ab⌝ -∗ midAllocaRes x86V4Arch.logic fn.allocas ab -∗
          wpFnTerm x86V4Arch lm (envCtx ab) (mkCallCfg tls) fn ab
            (fun rets => |==> (midAllocaRes x86V4Arch.logic fn.allocas ab ∗ post rets))
            (fun rets => |==> tailPost rets)
            (fun o _ => runCfg.onExit o) (readCallConvArgs cc rb)))
      (fun pc' =>
        ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb')))

/-- Environment and placement agreement obligations for `tailAlloca = true` certificates:
    tail-callee preconditions reclaim `midAllocaRes x86V4Arch.logic cert.l1Fn.allocas ab` before
    entering the tail callee with the full `X86.stackBytes rsp0 cap`. -/
structure X86AtomEnvTailAllocaOk (runCfg : X86.RunCfg) (lm : LeakModel) (tls : Option (BitVec 64))
    (ctx : X86.SepProp) (pl : LinkPlacement)
    (envCtx : (AllocaId → BitVec 64) → ProofLib.X86.V4.X86EnvCtx) (calleeStack : SymId → Nat)
    (cert : X86AtomCert) : Prop where
  codeLoaded : ctx ⊢ CodeAtomLoaded cert.atom pl
  noExtern : ∀ pc, runCfg.prog.externAt? pc = none
  calleeAddrs : ∀ ab, cert.abPred ab → ∀ c ∈ cert.callees,
    pl.isUndefWeakTarget c.target = false ∧
    (envCtx ab).symAddr c.symId =
      pl.targetBase c.target + BitVec.ofInt 64 (c.addend + ((c.nextOff : Int) - (c.relocOff : Int)))
  calleeSound : ∀ ab, cert.abPred ab → ∀ c ∈ cert.callees, c.isTail = false →
    ∀ (cc' : CallConv X86Loc) (spec : V4CallSpec X86.SepProp),
      x86CertCallConvTable.lookup c.ccId = some cc' →
      (envCtx ab).calls c.symId c.ccId spec →
      FnSpecAt runCfg ((envCtx ab).symAddr c.symId) ctx
        { cc := cc', spec := spec, stackNeed := calleeStack c.symId, lm := lm, tls := tls }
  tailCalleeSound : ∀ ab, cert.abPred ab → ∀ c ∈ cert.callees, c.isTail = true →
    ∀ (cc' : CallConv X86Loc) (spec : V4CallSpec X86.SepProp),
      x86CertCallConvTable.lookup c.ccId = some cc' →
      (envCtx ab).calls c.symId c.ccId spec →
      ∃ realSpec : V4CallSpec X86.SepProp,
        (∀ args, spec.pre args ⊢ |==> (midAllocaRes x86V4Arch.logic cert.l1Fn.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        FnSpecAt runCfg ((envCtx ab).symAddr c.symId) ctx
          { cc := cc', spec := realSpec, stackNeed := calleeStack c.symId, lm := lm, tls := tls }
  calleeGotSlots : ∀ ab, cert.abPred ab → ∀ c ∈ cert.callees, c.isGot = true →
    ctx ⊢ X86.ptsTo (pl.gotSlot c.target) .discarded (AsmCore.leBytes64 ((envCtx ab).symAddr c.symId))
  calleeStacks : ∀ c ∈ cert.callees,
    (if c.isTail then calleeStack c.symId else calleeStack c.symId + 8 + cert.frameSize) ≤
      cert.stackNeed
  dataRefAddrs : ∀ ab, cert.abPred ab → ∀ d ∈ cert.dataRefs,
    pl.isUndefWeakTarget d.target = false ∧
    (envCtx ab).symAddr d.symId =
      pl.targetBase d.target + BitVec.ofInt 64 d.effAddend
  dataRefGotSlots : ∀ ab, cert.abPred ab → ∀ d ∈ cert.dataRefs, d.isGot = true →
    ctx ⊢ X86.ptsTo (pl.gotSlot d.target) .discarded (AsmCore.leBytes64 ((envCtx ab).symAddr d.symId))
  callIndSound : cert.hasCallInd = true → ∀ ab, cert.abPred ab →
    ∀ (targetAddr : BitVec 64) (ccId : CallConvId) (cc' : CallConv X86Loc) (spec : V4CallSpec X86.SepProp),
      x86CertCallConvTable.lookup ccId = some cc' →
      (envCtx ab).callsInd targetAddr ccId spec →
      ∃ sn : Nat, sn + 8 + cert.frameSize ≤ cert.stackNeed ∧
        FnSpecAt runCfg targetAddr ctx
          { cc := cc', spec := spec, stackNeed := sn, lm := lm, tls := tls }
  switchTables : ∀ sw ∈ cert.switchSites,
    pl.isUndefWeakTarget sw.target = false ∧
    ∀ (i : Nat) (hi : i < sw.armOffs.length),
      ctx ⊢ X86.ptsTo
        (pl.targetBase sw.target + BitVec.ofInt 64 sw.addend + BitVec.ofNat 64 (8 * i))
        .discarded
        (AsmCore.leBytes64 (pl.atomAddr cert.atom.id + BitVec.ofNat 64 (sw.armOffs[i]'hi)))
  cpuOk : ∃ cpu : Option X86.CpuProfile, cert.reqCpu.holds cpu ∧ ctx ⊢ cpuRes cpu := by
    exact ProofLib.X86.Lowering.cpuOk_baseline

end

/-! ## 7. Instruction-Stream & Whole-Function L1 Soundness (`wpBlockTerm_ind`) -/
private def lowerExitPost (cc : CallConv X86Loc) (rb0 : X86Regs) (retAddr : BitVec 64)
    (cap frameSize allocSz : Nat) (post tailPost : List Val → X86.SepProp) (pc' : BitVec 64) :
    X86.SepProp :=
  ⌜pc' = retAddr⌝ ∗
  ∃ₛ rb' : X86Regs,
    ⌜SysvPreserved cc rb0 rb'⌝ ∗
    X86.regsOwn rb' ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
    ((frameResFor rb0 cap frameSize allocSz {} ∗ post (readCallConvRets cc rb')) ∨ₛ
     (X86.stackBytes (rb0.readReg64 .rsp) cap ∗ tailPost (readCallConvRets cc rb')))
private def blockEntryPhi (runCfg : X86.RunCfg) (lm : LeakModel) (tls : Option (BitVec 64))
    (ctx : X86.SepProp) (pl : LinkPlacement) (linkedBytes : List (BitVec 8))
    (cert : X86AtomCert) (cc : CallConv X86Loc)
    (rb0 : X86Regs) (retAddr : BitVec 64) (cap : Nat)
    (post tailPost : List Val → X86.SepProp) (blkId : BlockId) (args : List Val) : X86.SepProp :=
  ∃ₛ P : X86.SepProp,
    ⌜∀ (mb : MachBlock (List (BitVec 8))) (rb : X86Regs),
      cert.machCfg.blocks[blkId]? = some mb →
      let pLocs := certBlkParamLocs cert blkId
      let fs := certBlkFrame cert blkId
      args.length = pLocs.length →
      (∀ (i : Nat) (l : X86Loc) (v : Val), pLocs[i]? = some l → args[i]? = some v → v = x86LocEnv rb l) →
      rb.readReg64 .rsp = rb0.readReg64 .rsp - BitVec.ofNat 64 fs.totalOff →
      rb.rflags.df = rb0.rflags.df →
      (∀ r, calleeSavedIdx? r ≠ none → r ∉ fs.pushed → rb.readReg64 r = rb0.readReg64 r) →
      X86.Reaches runCfg (pl.atomAddr cert.atom.id + mb.addr)
        (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗
          X86.codeAt (pl.atomAddr cert.atom.id) linkedBytes ∗
          X86.regsOwn rb ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
          frameResFor rb0 cap cert.frameSize (certAllocaSize cert) fs ∗ P)
        (lowerExitPost cc rb0 retAddr cap cert.frameSize (certAllocaSize cert) post tailPost)⌝ ∗
    P
private theorem reaches_of_sep_exists_pure {α : Type}
    {A B C D E F G : X86.SepProp} {P : α → Prop} {R : α → X86.SepProp}
    {runCfg : X86.RunCfg} {pc : BitVec 64} {Post : BitVec 64 → X86.SepProp}
    (h : ∀ x, P x → X86.Reaches runCfg pc (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G ∗ R x) Post) :
    X86.Reaches runCfg pc (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G ∗ ∃ₛ x, ⌜P x⌝ ∗ R x) Post := by
  refine X86.Reaches.mono_pre
    (X86.Entails.trans
      (by sep_perm : (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G ∗ ∃ₛ x, ⌜P x⌝ ∗ R x) ⊢
        ((A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G) ∗ ∃ₛ x, ⌜P x⌝ ∗ R x))
      (sep_pull_exists _ _)) ?_
  refine X86.Reaches.exists_left fun x => ?_
  refine X86.Reaches.mono_pre
    (by sep_perm : ((A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G) ∗ ⌜P x⌝ ∗ R x) ⊢
      (⌜P x⌝ ∗ (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G ∗ R x))) ?_
  exact X86.Reaches.pure_left (h x)
private theorem checkBranchEdge_sound
    {runCfg : X86.RunCfg} {lm : LeakModel} {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} {pl : LinkPlacement} {linkedBytes : List (BitVec 8)}
    {cert : X86AtomCert} {cc : CallConv X86Loc}
    {rb0 rb : X86Regs} {retAddr : BitVec 64} {cap : Nat}
    {post tailPost : List Val → X86.SepProp}
    {m : SymLocs} {env : List Val} {fs : X86FrameState}
    {wantOff : BitVec 64} {tgt : BlockId} {tgtArgs : List VarId}
    (hag : x86EnvAgrees m.toMap (env ++ blockTail rb0 fs) rb)
    (hEdge : checkBranchEdge cert m env.length fs wantOff tgt tgtArgs = true) :
    X86.Reaches runCfg (pl.atomAddr cert.atom.id + wantOff)
      (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗
        X86.codeAt (pl.atomAddr cert.atom.id) linkedBytes ∗
        X86.regsOwn rb ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
        frameResFor rb0 cap cert.frameSize (certAllocaSize cert) fs ∗
        blockEntryPhi runCfg lm tls ctx pl linkedBytes cert cc rb0 retAddr cap post tailPost
          tgt (envGetList env tgtArgs))
      (lowerExitPost cc rb0 retAddr cap cert.frameSize (certAllocaSize cert) post tailPost) := by
  unfold checkBranchEdge at hEdge
  cases hMb : cert.machCfg.blocks[tgt]? with
  | none => simp [hMb] at hEdge
  | some tgtMb =>
      cases hBlk : cert.l1Fn.blocks[tgt]? with
      | none => simp [hMb, hBlk] at hEdge
      | some tgtBlk =>
          simp only [hMb, hBlk, Bool.and_eq_true, beq_iff_eq] at hEdge
          rcases hEdge with ⟨⟨⟨⟨⟨⟨hAddr, hArgLen⟩, hLocLen⟩, _⟩, hFsBeq⟩, hPres⟩, hMatch⟩
          have hFsEq : fs = certBlkFrame cert tgt := X86FrameState.beq_eq hFsBeq
          rcases SymLocs.preservesFrame_sound hag hPres with ⟨hRsp, hDf, hSaved⟩
          have hArgsEq : envGetList env tgtArgs = (certBlkParamLocs cert tgt).map (x86LocEnv rb) :=
            checkLocsMatchVars_sound hag hMatch
          have hArgs : ∀ (i : Nat) (l : X86Loc) (v : Val), (certBlkParamLocs cert tgt)[i]? = some l →
              (envGetList env tgtArgs)[i]? = some v → v = x86LocEnv rb l := by
            intro i l v hl hv; rw [hArgsEq, List.getElem?_map, hl, Option.map_some, Option.some.injEq] at hv; exact hv.symm
          have hLen : (envGetList env tgtArgs).length = (certBlkParamLocs cert tgt).length := by
            rw [hArgsEq, List.length_map]
          unfold blockEntryPhi
          refine reaches_of_sep_exists_pure fun P hJump => ?_
          rw [← hAddr, hFsEq]
          exact hJump tgtMb rb hMb hLen hArgs (hFsEq ▸ hRsp) hDf (hFsEq ▸ hSaved)
private theorem classifyInsn_sound (inst : X86.Instr) :
    match classifyInsn inst with
    | .pushSave r => inst = .push .Q64 (.reg r)
    | .popSave r => inst = .pop .Q64 (.reg r)
    | .subRsp imm => inst = .alu .sub .Q64 (.reg .rsp) (.imm imm)
    | .addRsp imm => inst = .alu .add .Q64 (.reg .rsp) (.imm imm)
    | .callInd target => inst = .callInd target
    | .ret0 => inst = .ret 0#16
    | .jmpRel disp => inst = .jmpRel disp
    | .jccRel cond disp => inst = .jccRel cond disp
    | .normal other => inst = other := by
  cases inst with
  | push sz op => cases sz <;> cases op <;> rfl
  | pop sz rm => cases sz <;> cases rm <;> rfl
  | alu op sz dst src =>
      cases op <;> cases sz <;> cases dst <;> cases src <;> try rfl
      all_goals (rename_i r _; cases r <;> rfl)
  | ret imm =>
      cases h : (imm == 0#16)
      · simp [classifyInsn, h]
      · have hEq : imm = 0#16 := beq_iff_eq.mp h
        subst hEq; rfl
  | _ => rfl
private structure X86StreamEnvOk (runCfg : X86.RunCfg) (lm : LeakModel) (tls : Option (BitVec 64))
    (ctx : X86.SepProp) (pl : LinkPlacement)
    (envCtx : ProofLib.X86.V4.X86EnvCtx) (calleeStack : SymId → Nat)
    (ab : AllocaId → BitVec 64) (cert : X86AtomCert) : Prop where
  codeLoaded : ctx ⊢ CodeAtomLoaded cert.atom pl
  noExtern : ∀ pc, runCfg.prog.externAt? pc = none
  calleeAddrs : ∀ c ∈ cert.callees,
    pl.isUndefWeakTarget c.target = false ∧
    envCtx.symAddr c.symId =
      pl.targetBase c.target + BitVec.ofInt 64 (c.addend + ((c.nextOff : Int) - (c.relocOff : Int)))
  calleeSound : ∀ c ∈ cert.callees, c.isTail = false →
    ∀ (cc' : CallConv X86Loc) (spec : V4CallSpec X86.SepProp),
      x86CertCallConvTable.lookup c.ccId = some cc' →
      envCtx.calls c.symId c.ccId spec →
      FnSpecAt runCfg (envCtx.symAddr c.symId) ctx
        { cc := cc', spec := spec, stackNeed := calleeStack c.symId, lm := lm, tls := tls }
  tailCalleeSound : ∀ c ∈ cert.callees, c.isTail = true →
    (certAllocaSize cert = 0 ∨ cert.tailAlloca = true) →
    ∀ (cc' : CallConv X86Loc) (spec : V4CallSpec X86.SepProp),
      x86CertCallConvTable.lookup c.ccId = some cc' →
      envCtx.calls c.symId c.ccId spec →
      ∃ realSpec : V4CallSpec X86.SepProp,
        (∀ args, spec.pre args ⊢ |==> (midAllocaRes x86V4Arch.logic cert.l1Fn.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        FnSpecAt runCfg (envCtx.symAddr c.symId) ctx
          { cc := cc', spec := realSpec, stackNeed := calleeStack c.symId, lm := lm, tls := tls }
  calleeGotSlots : ∀ c ∈ cert.callees, c.isGot = true →
    ctx ⊢ X86.ptsTo (pl.gotSlot c.target) .discarded (AsmCore.leBytes64 (envCtx.symAddr c.symId))
  calleeStacks : ∀ c ∈ cert.callees,
    (if c.isTail then calleeStack c.symId else calleeStack c.symId + 8 + cert.frameSize) ≤
      cert.stackNeed
  dataRefAddrs : ∀ d ∈ cert.dataRefs,
    pl.isUndefWeakTarget d.target = false ∧
    envCtx.symAddr d.symId = pl.targetBase d.target + BitVec.ofInt 64 d.effAddend
  dataRefGotSlots : ∀ d ∈ cert.dataRefs, d.isGot = true →
    ctx ⊢ X86.ptsTo (pl.gotSlot d.target) .discarded (AsmCore.leBytes64 (envCtx.symAddr d.symId))
  callIndSound : cert.hasCallInd = true →
    ∀ (targetAddr : BitVec 64) (ccId : CallConvId) (cc' : CallConv X86Loc) (spec : V4CallSpec X86.SepProp),
      x86CertCallConvTable.lookup ccId = some cc' →
      envCtx.callsInd targetAddr ccId spec →
      ∃ sn : Nat, sn + 8 + cert.frameSize ≤ cert.stackNeed ∧
        FnSpecAt runCfg targetAddr ctx
          { cc := cc', spec := spec, stackNeed := sn, lm := lm, tls := tls }
  switchTables : ∀ sw ∈ cert.switchSites,
    pl.isUndefWeakTarget sw.target = false ∧
    ∀ (i : Nat) (hi : i < sw.armOffs.length),
      ctx ⊢ X86.ptsTo
        (pl.targetBase sw.target + BitVec.ofInt 64 sw.addend + BitVec.ofNat 64 (8 * i))
        .discarded
        (AsmCore.leBytes64 (pl.atomAddr cert.atom.id + BitVec.ofNat 64 (sw.armOffs[i]'hi)))
  cpuOk : ∃ cpu : Option X86.CpuProfile, cert.reqCpu.holds cpu ∧ ctx ⊢ cpuRes cpu
private theorem cert_wpWritable8_to_uninit (addr : BitVec 64) :
    wpWritable x86IpmLogic addr 8 ⊢ |==> X86.ptsToUninit addr 8 := by
  change (X86.ptsToUninit addr 8 ∨ₛ ∃ₛ oldBs : List (BitVec 8), ⌜oldBs.length = 8⌝ ∗ X86.ptsTo addr .full oldBs) ⊢ _
  refine X86.sepOr_elim (X86.bupd_intro _) (X86.sepExists_elim fun oldBs => X86.pure_sepConj_elim_left fun hLen => ?_)
  rw [← hLen]; exact X86.ptsTo_to_uninit _ oldBs
private theorem cert_envAgrees_rsp_of_lk {m : SymLocs} {env : List Val} {rb0 rb : X86Regs} {fs : X86FrameState}
    (hag : x86EnvAgrees m.toMap (env ++ blockTail rb0 fs) rb) (hLk : m.lookup (.gpr .rsp) = some env.length) :
    rb.readReg64 .rsp = rb0.readReg64 .rsp - BitVec.ofNat 64 fs.totalOff := by
  have h1 := x86EnvAgrees_lookup hag (l := .gpr .rsp) (v := env.length) hLk
  rw [show env.length = env.length + 0 from (Nat.add_zero _).symm, envGet_append_ge] at h1
  simpa [blockTail, x86LocEnv] using h1.symm
private theorem cert_rspGe8_of_eq {rb0 rb : X86Regs} {fs : X86FrameState} {cap : Nat}
    (hRspEq : rb.readReg64 .rsp = rb0.readReg64 .rsp - BitVec.ofNat 64 fs.totalOff)
    (hCapBound : cap ≤ (rb0.readReg64 .rsp).toNat ∧ cap ≤ 2 ^ 64) (hOff : fs.totalOff + 8 ≤ cap) :
    8 ≤ (rb.readReg64 .rsp).toNat := by
  rw [hRspEq]; have hlt := (rb0.readReg64 .rsp).isLt
  have hMod : fs.totalOff % 2 ^ 64 = fs.totalOff := Nat.mod_eq_of_lt (by omega)
  have hsub : (rb0.readReg64 .rsp - BitVec.ofNat 64 fs.totalOff).toNat = (rb0.readReg64 .rsp).toNat - fs.totalOff := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hMod]; omega
  omega
private theorem cert_sysvPreserved_saved_gprs {ccId : CallConvId} {calleeCc : CallConv X86Loc}
    {rb rbIn rb' : X86Regs}
    (hCalCc : x86CertCallConvTable.lookup ccId = some calleeCc) (hPres : SysvPreserved calleeCc rbIn rb')
    (hEqIn : ∀ r, r ≠ .rsp → rbIn.readReg64 r = rb.readReg64 r) :
    ∀ r, calleeSavedIdx? r ≠ none → rb'.readReg64 r = rb.readReg64 r := by
  have hG := certSysvPreserved_gprs hCalCc hPres
  intro r hCs; cases r <;> simp [calleeSavedIdx?] at hCs
  · exact hG.1.trans (hEqIn .rbx (by decide))
  · exact hG.2.1.trans (hEqIn .rbp (by decide))
  · exact hG.2.2.1.trans (hEqIn .r12 (by decide))
  · exact hG.2.2.2.1.trans (hEqIn .r13 (by decide))
  · exact hG.2.2.2.2.1.trans (hEqIn .r14 (by decide))
  · exact hG.2.2.2.2.2.trans (hEqIn .r15 (by decide))
private theorem cert_dup_ctx3 {ctx : X86.SepProp} [X86.SepPersistent ctx] (tls : Option (BitVec 64)) (lm : LeakModel) :
    (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm) ⊢
      ((ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm) ∗ (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm)) :=
  X86.Entails.trans (X86.sepConj_mono (X86.Entails.of_eq (X86.pers_dup ctx))
    (X86.sepConj_mono (X86.Entails.of_eq (X86.pers_dup (tlsRes tls)))
      (X86.Entails.of_eq (@X86.pers_dup (x86V4Arch.ditInv lm) (x86V4Arch.ditInv_pers lm))))) (by sep_perm)
private theorem cert_sep_forall_mp {α : Type _} {P Q : α → X86.SepProp} (x : α) :
    (P x ∗ ∀ₛ y, P y -∗ Q y) ⊢ Q x :=
  X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepForall_elim _ x)) (X86.sepImp_mp_symm _ _)
private theorem cert_leBytes64_word64OfBytesLE (bs0 : List (BitVec 8)) (hLen8 : bs0.length = 8) :
    bs0 = AsmCore.leBytes64 (AsmCore.word64OfBytesLE bs0 0) := by
  rcases bs0 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, tail0⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hLen8)
  cases tail0 with
  | cons _ _ => simp at hLen8
  | nil =>
      simp only [AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE, AsmCore.leBytes64, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.cons.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]; grind)

set_option maxHeartbeats 800000 in
private theorem checkInsnStream_sound
    {runCfg : X86.RunCfg} {lm : LeakModel} [hErased : IsErasedLeakModel lm]
    {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    {linkedBytes : List (BitVec 8)} {cert : X86AtomCert} {cc : CallConv X86Loc}
    {rb0 : X86Regs} {retAddr : BitVec 64} {cap : Nat}
    {post tailPost : List Val → X86.SepProp} {blkId : BlockId}
    (hCc : x86CertCallConvTable.lookup cert.ccId = some cc)
    (hHdr : checkX86AtomCertHeaderTailAlloca cert lm = true)
    (hEnv : X86StreamEnvOk runCfg lm tls ctx pl envCtx calleeStack
      (if certAllocaSize cert == 0 then fun _ => 0#64
       else fun _ => rb0.readReg64 .rsp - BitVec.ofNat 64 cert.frameSize) cert)
    (hReal : codeAtomRealizesSlice cert.atom pl linkedBytes = true)
    (hLinkedBound : linkedBytes.length ≤ 2 ^ 64)
    (hAlign0 : X86.rspAlignedEntry (rb0.readReg64 .rsp))
    (hDf0 : rb0.rflags.df = false)
    (hCapGe : cert.stackNeed ≤ cap)
    (hCapBound : cap ≤ (rb0.readReg64 .rsp).toNat ∧ cap ≤ 2 ^ 64)
    (stream : List (List (BitVec 8) × BitVec 64))
    (curOff : BitVec 64) (remBytes : List (BitVec 8)) (m : SymLocs) (fs : X86FrameState)
    (remOps : List Op) (term : Term) (rb : X86Regs) (env : List Val)
    (hFsOk : frameStateOk cert fs = true)
    (hag : x86EnvAgrees m.toMap (env ++ blockTail rb0 fs) rb)
    (hRem : remBytes = cert.atom.bytes.drop curOff.toNat ∨ remBytes = [])
    (hChk : checkInsnStreamAux cert lm cc (certRelocSpans cert.atom) curOff remBytes m env.length fs remOps term stream = true) :
    let allocSz := certAllocaSize cert
    let ab : AllocaId → BitVec 64 :=
      if allocSz == 0 then fun _ => 0#64
      else fun _ => rb0.readReg64 .rsp - BitVec.ofNat 64 cert.frameSize
    X86.Reaches runCfg (pl.atomAddr cert.atom.id + curOff)
      (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗
        X86.codeAt (pl.atomAddr cert.atom.id) linkedBytes ∗
        X86.regsOwn rb ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
        frameResFor rb0 cap cert.frameSize allocSz fs ∗
        wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o)
          remOps env (fun env' =>
            wpTerm x86V4Arch lm envCtx blkId
              (blockEntryPhi runCfg lm tls ctx pl linkedBytes cert cc rb0 retAddr cap post tailPost)
              post tailPost term env'))
      (lowerExitPost cc rb0 retAddr cap cert.frameSize allocSz post tailPost) := by
  intro allocSz ab
  -- Extract header invariants once
  have hHdrUnpack :
      cert.frameSize ≤ cert.stackNeed ∧
      (cert.hasCallInd = true → cert.frameSize + 8 ≤ cert.stackNeed) ∧
      (match cert.l1Fn.allocas with
       | [] => True
       | [d] => 0 < d.size ∧ d.size ≤ cert.frameSize
       | _ => False) ∧
      allocSz ≤ cert.frameSize ∧
      (cc.retLocs.all fun l => x86LocIdx l != x86LocIdx (.gpr .rsp)) = true ∧
      (∀ c ∈ cert.callees, checkCalleeSite cert.atom c = true) ∧
      (∀ d ∈ cert.dataRefs, checkDataRefSite cert.atom d = true) ∧
      (∀ sw ∈ cert.switchSites, checkSwitchSite cert.atom sw = true) := by
    simp only [checkX86AtomCertHeaderTailAlloca, hCc, Bool.and_eq_true, decide_eq_true_eq] at hHdr
    have hFrS : cert.frameSize ≤ cert.stackNeed := by have h := hHdr.1.1.1.1.1.1.1.1.2; split at h <;> omega
    have hFrCI : cert.hasCallInd = true → cert.frameSize + 8 ≤ cert.stackNeed := by
      intro hCI; have h := hHdr.1.1.1.1.1.1.1.1.2; simp only [hCI, ↓reduceIte] at h; exact h
    have hAlOk : match cert.l1Fn.allocas with
        | [] => True
        | [d] => 0 < d.size ∧ d.size ≤ cert.frameSize
        | _ => False := by
      have hA := hHdr.1.1.1.1.1.1.1.2
      cases hList : cert.l1Fn.allocas with
      | nil => trivial
      | cons d rest =>
          cases rest with
          | nil =>
              rw [hList] at hA; simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
              exact ⟨hA.1.1, hA.1.2⟩
          | cons _ _ => rw [hList] at hA; cases hA
    have hAl : allocSz ≤ cert.frameSize := by
      dsimp only [allocSz, certAllocaSize]
      cases hList : cert.l1Fn.allocas with
      | nil => exact Nat.zero_le _
      | cons d rest =>
          cases rest with
          | nil => rw [hList] at hAlOk; exact hAlOk.2
          | cons _ _ => rw [hList] at hAlOk; exact False.elim hAlOk
    exact ⟨hFrS, hFrCI, hAlOk, hAl, hHdr.1.1.1.1.1.1.2,
           List.all_eq_true.mp hHdr.1.1.1.1.1.2, List.all_eq_true.mp hHdr.1.1.1.1.2,
           List.all_eq_true.mp hHdr.1.1.1.2⟩
  rcases hHdrUnpack with ⟨hFrameLeStack, hCallIndStack, hAllocOk, hAllocLe, hRetNoRsp, hCalleesOk, hDataRefsOk, hSwitchesOk⟩
  haveI : StaticLeakModel x86V4Arch lm := by
    rw [hErased.eq_erased]; infer_instance
  let l1Ctx : X86L1Ctx x86V4Arch :=
    { runCfg := runCfg, lm := lm, envCtx := envCtx, v4Cfg := mkCallCfg tls,
      ab := ab, onExit := fun o _ => runCfg.onExit o }
  let phi := blockEntryPhi runCfg lm tls ctx pl linkedBytes cert cc rb0 retAddr cap post tailPost
  let base := pl.atomAddr cert.atom.id
  let rsp0 := rb0.readReg64 .rsp
  induction stream generalizing curOff remBytes m fs remOps rb env with
  | nil =>
      dsimp only [checkInsnStreamAux] at hChk
      cases term with
      | br tgt tgtArgs =>
          dsimp only at hChk
          cases hCons : consumeUndefLocs m env.length fs (certBlkParamLocs cert tgt) remOps with
          | none => rw [hCons] at hChk; cases hChk
          | some p_0 =>
              rcases p_0 with ⟨mPre, depthPre, remAfter⟩
              cases remAfter with
              | cons _ _ => rw [hCons] at hChk; cases hChk
              | nil =>
                  rw [hCons] at hChk; dsimp only at hChk
                  rcases consumeUndefLocs_sound (lm := lm) (envCtx := envCtx)
                    (v4Cfg := mkCallCfg tls) (ab := ab) (onExit := fun o _ => runCfg.onExit o)
                    hag hCons with ⟨xsU, hLenU, hagPre, hPeelU⟩
                  have hEnvULen : (xsU ++ env).length = depthPre := by rw [List.length_append, hLenU]
                  refine X86.Reaches.mono_pre
                    (sep_mono7_r hPeelU) ?_
                  simp only [wpOps, wpTerm]
                  exact checkBranchEdge_sound hagPre (by rw [hEnvULen]; exact hChk)
      | unreachable =>
          cases remOps with
          | cons _ _ => cases hChk
          | nil =>
              simp only [wpOps, wpTerm]; dsimp only [x86V4Arch, x86V4ArchWith, x86IpmLogic]
              refine X86.Reaches.mono_pre
                (by sep_perm : (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗
                  X86.codeAt base linkedBytes ∗ X86.regsOwn rb ∗ X86.retSlot rsp0 retAddr ∗
                  frameResFor rb0 cap cert.frameSize allocSz fs ∗ ⌜False⌝) ⊢
                  (⌜False⌝ ∗ (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗
                  X86.codeAt base linkedBytes ∗ X86.regsOwn rb ∗ X86.retSlot rsp0 retAddr ∗
                  frameResFor rb0 cap cert.frameSize allocSz fs))) ?_
              exact X86.Reaches.pure_left False.elim
      | _ => cases hChk
  | cons hd rest ih =>
      have hFsLe : fs.totalOff ≤ cert.frameSize := frameStateOk_totalOff hAllocLe hFsOk
      rcases hd with ⟨bs, offBv⟩
      dsimp only [checkInsnStreamAux] at hChk
      by_cases hUnr : remOps = [] ∧ term = .unreachable
      · rcases hUnr with ⟨rfl, rfl⟩
        simp only [wpOps, wpTerm]; dsimp only [x86V4Arch, x86V4ArchWith, x86IpmLogic]
        refine X86.Reaches.mono_pre
          (by sep_perm : (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗
            X86.codeAt base linkedBytes ∗ X86.regsOwn rb ∗ X86.retSlot rsp0 retAddr ∗
            frameResFor rb0 cap cert.frameSize allocSz fs ∗ ⌜False⌝) ⊢
            (⌜False⌝ ∗ (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗
            X86.codeAt base linkedBytes ∗ X86.regsOwn rb ∗ X86.retSlot rsp0 retAddr ∗
            frameResFor rb0 cap cert.frameSize allocSz fs))) ?_
        exact X86.Reaches.pure_left False.elim
      have hChkStep : checkInsnStreamStep cert lm cc (certRelocSpans cert.atom) curOff remBytes m env.length fs remOps term bs offBv rest
          (fun nextOff nextRem m' depth' fs' remOps' =>
            checkInsnStreamAux cert lm cc (certRelocSpans cert.atom) nextOff nextRem m' depth' fs' remOps' term rest) = true := by
        cases hR : remOps with
        | nil =>
            cases hT : term with
            | unreachable => exact absurd ⟨hR, hT⟩ hUnr
            | _ => rw [hR, hT] at hChk; exact hChk
        | cons _ _ => rw [hR] at hChk; exact hChk
      clear hChk
      have hChk := hChkStep
      clear hChkStep
      unfold checkInsnStreamStep at hChk; dsimp only at hChk
      split at hChk
      · cases hChk
      · rename_i hOff
        have hOffEq : offBv = curOff := by
          cases hEq : (offBv == curOff)
          · exfalso; exact hOff (by simp [bne, hEq])
          · exact beq_iff_eq.mp hEq
        subst hOffEq
        have hRemDrop :
            remBytes.drop bs.length = cert.atom.bytes.drop (offBv + BitVec.ofNat 64 bs.length).toNat ∨
            remBytes.drop bs.length = [] := by
          rcases hRem with hR | hR
          · rw [hR, List.drop_drop, Nat.add_comm]
            by_cases hLt : offBv.toNat + bs.length < 2 ^ 64
            · left; congr 1
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
              omega
            · right
              have hAtomLen : cert.atom.bytes.length ≤ 2 ^ 64 := by
                rw [← (codeAtomRealizesSlice_bounds hReal).1]; exact hLinkedBound
              exact List.drop_eq_nil_iff.mpr (by omega)
          · rw [hR]; exact Or.inr List.drop_nil
        have hOfNatOff : BitVec.ofNat 64 offBv.toNat = offBv := by rw [BitVec.ofNat_toNat]; simp
        let rspOff? : Option Int :=
          if allocSz > 0 && (m.lookup (.gpr .rsp) == some env.length) then
            some (Int.ofNat (cert.frameSize - fs.totalOff))
          else none
        have hRspOfLk : m.lookup (.gpr .rsp) = some env.length →
            rb.readReg64 .rsp = rsp0 - BitVec.ofNat 64 fs.totalOff := fun hRspLk => by
          have h1 := x86EnvAgrees_lookup hag (l := .gpr .rsp) (v := env.length) hRspLk
          have h0 : env.length = env.length + 0 := (Nat.add_zero _).symm
          rw [h0, envGet_append_ge] at h1
          change Val.int .w64 (rsp0 - BitVec.ofNat 64 fs.totalOff) = Val.int .w64 (rb.readReg64 .rsp) at h1
          simpa using h1.symm
        have hRspGuardOf : ∀ off, rspOff? = some off → rb.readReg64 .rsp = l1Ctx.ab 0 + BitVec.ofInt 64 off := by
          intro off hOffSome; dsimp only [rspOff?] at hOffSome; split at hOffSome
          · rename_i hCond; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
            simp only [Option.some.injEq] at hOffSome; subst hOffSome
            have hNe0 : (allocSz == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
            have hAb0 : l1Ctx.ab 0 = rsp0 - BitVec.ofNat 64 cert.frameSize := by simp [l1Ctx, ab, hNe0, rsp0]
            rw [hRspOfLk hCond.2, hAb0]
            change rsp0 - BitVec.ofNat 64 fs.totalOff =
              rsp0 - BitVec.ofNat 64 cert.frameSize + BitVec.ofNat 64 (cert.frameSize - fs.totalOff)
            have hAdd : fs.totalOff + (cert.frameSize - fs.totalOff) = cert.frameSize := by omega
            rw [← hAdd, BitVec.ofNat_add]; bv_omega
          · cases hOffSome
        rcases hEnv.cpuOk with ⟨cpu, hCpuHolds, hCpuOwn⟩
        have hRunStepSim : ∀ {bsL : List (BitVec 8)} {expOps restOps : List Op} {p : Nat} {mNext : SymLocs},
            remOps = expOps ++ restOps →
            bsL.length = bs.length →
            (X86.codeAt base linkedBytes ⊢ X86.codeAt (base + offBv) bsL) →
            nonCallOpsPushCount env.length expOps = some p →
            X86L1StepSimG l1Ctx (X86.codeAt (base + offBv) bsL ∗ cpuRes cpu) (base + offBv)
              (fun rb _ => ∀ off, rspOff? = some off → rb.readReg64 .rsp = l1Ctx.ab 0 + BitVec.ofInt 64 off)
              (fun pc' _ _ => pc' = base + offBv + BitVec.ofNat 64 bsL.length) m.toMap mNext.toMap expOps →
            checkInsnStreamAux cert lm cc (certRelocSpans cert.atom) (offBv + BitVec.ofNat 64 bs.length) (remBytes.drop bs.length) mNext (env.length + p) fs restOps term rest = true →
            X86.Reaches runCfg (base + offBv)
              (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.codeAt base linkedBytes ∗
                X86.regsOwn rb ∗ X86.retSlot rsp0 retAddr ∗ frameResFor rb0 cap cert.frameSize allocSz fs ∗
                wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) remOps env
                  (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env'))
              (lowerExitPost cc rb0 retAddr cap cert.frameSize allocSz post tailPost) := by
          intro bsL expOps restOps p mNext hRemEq hBsLenEq hCodeL hPush hSim hNext; subst hRemEq
          refine X86.Reaches.mono_pre (sep_mono7_r (X86.Entails.of_eq
            (wpOps_append_x86 lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) expOps restOps env _))) ?_
          have hLiftTail := wpOps_append_tail lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o)
            expOps env (blockTail rb0 fs) p
            (fun env1 => wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) restOps env1
              (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env')) hPush
          refine X86.Reaches.trans
            (X86.Reaches.mono_pre (by
              have hDCtx := X86.Entails.of_eq (X86.pers_dup ctx)
              have hDCode := X86.Entails.of_eq (X86.pers_dup (X86.codeAt base linkedBytes))
              have hDDit : x86V4Arch.ditInv lm ⊢ (x86V4Arch.ditInv lm ∗ x86V4Arch.ditInv lm) :=
                X86.Entails.of_eq (@X86.pers_dup (x86V4Arch.ditInv lm) (x86V4Arch.ditInv_pers lm))
              refine X86.Entails.trans
                (X86.sepConj_mono (X86.Entails.trans hDCtx (X86.sepConj_mono_left _ hCpuOwn))
                  (X86.sepConj_mono_right _
                    (X86.sepConj_mono hDDit (X86.sepConj_mono (X86.Entails.trans hDCode (X86.sepConj_mono_left _ hCodeL))
                      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hLiftTail))))))) ?_
              unfold x86EnvMatch
              refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left hag X86.Entails.rfl))))
              sep_perm)
              (X86.Reaches.frame
                (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.codeAt base linkedBytes ∗ X86.retSlot rsp0 retAddr ∗
                  frameResFor rb0 cap cert.frameSize allocSz fs)
                (hSim rb (env ++ blockTail rb0 fs)
                  (fun env1T => ∃ₛ xs : List Val, ⌜xs.length = p ∧ env1T = xs ++ env ++ blockTail rb0 fs⌝ ∗
                    wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) restOps (xs ++ env)
                      (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env')) hRspGuardOf))) fun pc1 => ?_
          refine X86.Reaches.mono_pre (by
            refine X86.Entails.trans (by sep_perm) (X86.sepConj_elim_right (X86.codeAt (base + offBv) bsL ∗ cpuRes cpu) _) :
            _ ⊢ ((∃ₛ rb' : X86Regs, ∃ₛ env1T : List Val, ⌜pc1 = base + offBv + BitVec.ofNat 64 bsL.length⌝ ∗
              x86EnvMatch x86V4Arch lm mNext.toMap env1T rb' ∗
              (∃ₛ xs : List Val, ⌜xs.length = p ∧ env1T = xs ++ env ++ blockTail rb0 fs⌝ ∗
                wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) restOps (xs ++ env)
                  (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env'))) ∗
              (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.codeAt base linkedBytes ∗ X86.retSlot rsp0 retAddr ∗
                frameResFor rb0 cap cert.frameSize allocSz fs))) ?_
          refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) (X86.Reaches.exists_left fun rb' => ?_)
          refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) (X86.Reaches.exists_left fun env1T => ?_)
          refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜pc1 = base + offBv + BitVec.ofNat 64 bsL.length⌝ ∗
            ((∃ₛ xs : List Val, ⌜xs.length = p ∧ env1T = xs ++ env ++ blockTail rb0 fs⌝ ∗
              wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) restOps (xs ++ env)
                (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env')) ∗
            (x86EnvMatch x86V4Arch lm mNext.toMap env1T rb' ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗
              X86.codeAt base linkedBytes ∗ X86.retSlot rsp0 retAddr ∗ frameResFor rb0 cap cert.frameSize allocSz fs)))) ?_
          refine X86.Reaches.pure_left fun hpc1 => ?_
          refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) (X86.Reaches.exists_left fun xs => ?_)
          refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜xs.length = p ∧ env1T = xs ++ env ++ blockTail rb0 fs⌝ ∗
            (x86EnvMatch x86V4Arch lm mNext.toMap env1T rb' ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗
              X86.codeAt base linkedBytes ∗ X86.retSlot rsp0 retAddr ∗ frameResFor rb0 cap cert.frameSize allocSz fs ∗
              wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) restOps (xs ++ env)
                (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env')))) ?_
          refine X86.Reaches.pure_left fun ⟨hXsLen, hEnv1Eq⟩ => ?_
          subst hEnv1Eq; rw [hpc1, hBsLenEq, BitVec.add_assoc]
          refine X86.Reaches.mono_pre (by unfold x86EnvMatch; refine X86.Entails.trans (by sep_perm) (X86.sepConj_mono_right _ (X86.sepConj_elim_right (x86V4Arch.ditInv lm) _)) :
            _ ⊢ (⌜x86EnvAgrees mNext.toMap (xs ++ env ++ blockTail rb0 fs) rb'⌝ ∗
              (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.codeAt base linkedBytes ∗ X86.regsOwn rb' ∗
                X86.retSlot rsp0 retAddr ∗ frameResFor rb0 cap cert.frameSize allocSz fs ∗
                wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) restOps (xs ++ env)
                  (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env')))) ?_
          refine X86.Reaches.pure_left fun hag' => ?_
          have hLenXs : (xs ++ env).length = env.length + p := by rw [List.length_append, hXsLen, Nat.add_comm]
          exact ih (offBv + BitVec.ofNat 64 bs.length) (remBytes.drop bs.length) mNext fs restOps rb' (xs ++ env) hFsOk
            (by simpa [List.append_assoc] using hag') hRemDrop (by rw [hLenXs]; exact hNext)
        have hCallIndMem : ∀ {bsL : List (BitVec 8)} {addr : X86.MemAddr} {eff : BitVec 64}
            {aOps : List Op} {nA : Nat},
            bsL.length = bs.length → 1 ≤ bsL.length → bsL.length ≤ 15 →
            cert.hasCallInd = true →
            X86.decode bsL = some (.callInd (.mem addr), bsL.length) →
            (X86.codeAt base linkedBytes ⊢ X86.codeAt (base + offBv) bsL) →
            (∀ k, ∃ xsA : List Val, xsA.length + 1 = nA ∧
              wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o)
                (aOps ++ [.load .w64 0]) (env ++ blockTail rb0 fs) k =
              wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o)
                [.load .w64 0] (.int .w64 eff :: (xsA ++ (env ++ blockTail rb0 fs))) k) →
            (∀ s : X86.State, s.rip = base + offBv → X86Regs.ofState s = rb →
              X86.evalAddr s addr bsL.length = eff) →
            checkCallIndMemTail cert m env.length fs remOps aOps nA
              (fun mPost dPost restOps =>
                checkInsnStreamAux cert lm cc (certRelocSpans cert.atom) (offBv + BitVec.ofNat 64 bs.length) (remBytes.drop bs.length) mPost dPost fs restOps term rest) = true →
            X86.Reaches runCfg (base + offBv)
              (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.codeAt base linkedBytes ∗
                X86.regsOwn rb ∗ X86.retSlot rsp0 retAddr ∗ frameResFor rb0 cap cert.frameSize allocSz fs ∗
                wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) remOps env
                  (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env'))
              (lowerExitPost cc rb0 retAddr cap cert.frameSize allocSz post tailPost) := by
          intro bsL addr eff aOps nA hBsLenEq hPosL hLe15L hHasCI hDecL hCodeL hWpAAll hEffS hTailChk
          unfold checkCallIndMemTail at hTailChk; dsimp only at hTailChk
          let loadOps := aOps ++ [.load .w64 0]
          let nLoad := nA + 1
          cases hStrip : stripPrefixOps loadOps remOps with
          | none => simp [loadOps, hStrip] at hTailChk
          | some remAfterLoad =>
              cases hPush : nonCallOpsPushCount env.length loadOps with
              | none => simp [loadOps, hStrip, hPush] at hTailChk
              | some p =>
                  simp only [loadOps, hStrip, hPush] at hTailChk
                  by_cases hpNe : (p != nLoad) = true
                  · simp [nLoad, hpNe] at hTailChk
                  · simp only [nLoad, hpNe, Bool.false_eq_true, ↓reduceIte] at hTailChk
                    have hpEq : p = nLoad := by
                      cases hEq : (p == nLoad)
                      · exfalso; exact hpNe (by simp [bne, hEq])
                      · exact beq_iff_eq.mp hEq
                    subst hpEq
                    have hRemEq : remOps = loadOps ++ remAfterLoad := stripPrefixOps_sound hStrip
                    subst hRemEq
                    let m1 := m.shift nLoad
                    let depth1 := env.length + nLoad
                    cases hPeek : peekCallIndCc? remAfterLoad with
                    | none => rw [hPeek] at hTailChk; cases hTailChk
                    | some ccId =>
                        rw [hPeek] at hTailChk; dsimp only at hTailChk
                        cases hCalCc : x86CertCallConvTable.lookup ccId with
                        | none => rw [hCalCc] at hTailChk; cases hTailChk
                        | some calleeCc =>
                            rw [hCalCc] at hTailChk; dsimp only at hTailChk
                            cases hCons : consumeUndefLocs m1 depth1 fs calleeCc.argLocs remAfterLoad with
                            | none => rw [hCons] at hTailChk; cases hTailChk
                            | some p_1 =>
                                rcases p_1 with ⟨mPre, depthPre, remAfter⟩
                                rw [hCons] at hTailChk
                                cases remAfter with
                                | nil => cases hTailChk
                                | cons op0 restOps =>
                                    cases op0 with
                                    | callInd vTgt ccId' argVars =>
                                        let okPre : Bool :=
                                          (ccId' == ccId) && (vTgt == depthPre - depth1) && decide (vTgt < depthPre) &&
                                          decide (fs.totalOff % 16 = 8) && decide (fs.totalOff ≤ cert.frameSize) &&
                                          (if allocSz == 0 then true else fs.totalOff == cert.frameSize) &&
                                          mPre.preservesFrame depthPre fs &&
                                          checkLocsMatchVars mPre depthPre calleeCc.argLocs argVars &&
                                          SymLocs.locsNodup calleeCc.retLocs &&
                                          SymLocs.paramLocsValid calleeCc.retLocs fs
                                        change (if (!okPre) = true then false else _) = true at hTailChk
                                        cases hOkPre : okPre with
                                        | false => simp [hOkPre] at hTailChk
                                        | true =>
                                            simp only [hOkPre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hTailChk
                                            dsimp only [okPre] at hOkPre
                                            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOkPre
                                            rcases hOkPre with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hCcEq, hVTgtEq⟩, hTgtLt⟩, hMod16⟩, hTotLe⟩, hAllocTotB⟩, hPres⟩, hArgsM⟩, hRetNodup⟩, hRetValid⟩
                                            subst ccId'
                                            have hAllocTot : allocSz ≠ 0 → fs.totalOff = cert.frameSize := by
                                              intro hne; simp only [hne, ↓reduceIte, beq_iff_eq] at hAllocTotB; exact hAllocTotB
                                            have hLiftTail := wpOps_append_tail lm envCtx (mkCallCfg tls) ab
                                              (fun o _ => runCfg.onExit o) loadOps env (blockTail rb0 fs) nLoad
                                              (fun env1 => wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab
                                                (fun o _ => runCfg.onExit o) remAfterLoad env1
                                                (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env')) hPush
                                            obtain ⟨xsA, hXsALen, hWpA⟩ := hWpAAll
                                              (fun env1T => ∃ₛ xs : List Val,
                                                ⌜xs.length = nLoad ∧ env1T = xs ++ env ++ blockTail rb0 fs⌝ ∗
                                                wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab
                                                  (fun o _ => runCfg.onExit o) remAfterLoad (xs ++ env)
                                                  (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env'))
                                            let kAfterLoad : List (BitVec 8) → X86.SepProp := fun memBs =>
                                              ∃ₛ xs : List Val,
                                                ⌜xs.length = nLoad ∧
                                                  Val.decodeLE .w64 memBs :: .int .w64 eff :: (xsA ++ (env ++ blockTail rb0 fs)) =
                                                    xs ++ env ++ blockTail rb0 fs⌝ ∗
                                                wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab
                                                  (fun o _ => runCfg.onExit o) remAfterLoad (xs ++ env)
                                                  (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env')
                                            have hFromPts : ∀ (dq : Dfrac) (memBs : List (BitVec 8)), memBs.length = 8 →
                                                X86.Reaches runCfg (base + offBv)
                                                  (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗
                                                    X86.codeAt base linkedBytes ∗ X86.regsOwn rb ∗
                                                    X86.retSlot rsp0 retAddr ∗ frameResFor rb0 cap cert.frameSize allocSz fs ∗
                                                    X86.ptsTo eff dq memBs ∗ (X86.ptsTo eff dq memBs -∗ kAfterLoad memBs))
                                                  (lowerExitPost cc rb0 retAddr cap cert.frameSize allocSz post tailPost) := by
                                              intro dq memBs hMemLen
                                              let xs1 : List Val := Val.decodeLE .w64 memBs :: .int .w64 eff :: xsA
                                              have hXs1Len : xs1.length = nLoad := by simp [xs1, nLoad]; omega
                                              have hag1 : x86EnvAgrees m1.toMap ((xs1 ++ env) ++ blockTail rb0 fs) rb := by
                                                rw [SymLocs.toMap_shift, List.append_assoc, ← hXs1Len]; exact x86EnvAgrees_push_list hag xs1
                                              have hEnv1Len : (xs1 ++ env).length = depth1 := by rw [List.length_append, hXs1Len, Nat.add_comm]
                                              rcases consumeUndefLocs_sound (lm := lm) (envCtx := envCtx) (v4Cfg := mkCallCfg tls) (ab := ab)
                                                (onExit := fun o _ => runCfg.onExit o) hag1 (by rw [hEnv1Len]; exact hCons) with ⟨xsU, hLenU, hagPre, hPeelU⟩
                                              have hEnvULen : (xsU ++ (xs1 ++ env)).length = depthPre := by rw [List.length_append, hLenU]
                                              rcases SymLocs.preservesFrame_sound hagPre (by rw [hEnvULen]; exact hPres) with ⟨hRspEq, hDfEq, hSavedEq⟩
                                              have hArgsEq : envGetList (xsU ++ (xs1 ++ env)) argVars = readCallConvArgs calleeCc rb :=
                                                checkLocsMatchVars_sound hagPre (by rw [hEnvULen]; exact hArgsM)
                                              have hTgtEq : (envGet (xsU ++ (xs1 ++ env)) vTgt).as64 = AsmCore.word64OfBytesLE memBs 0 := by
                                                have hXsULen : xsU.length = depthPre - depth1 := by omega
                                                rw [hVTgtEq, ← hXsULen, show xsU.length = xsU.length + 0 from (Nat.add_zero _).symm, envGet_append_ge]
                                                simp [xs1, Val.decodeLE, Val.as64]
                                              have hNoRspArg : X86Loc.gpr .rsp ∉ calleeCc.argLocs := (certCallConv_invariants hCalCc).2.2.2.2
                                              have hAlignCur : X86.rspAligned16 (rb.readReg64 .rsp) := by
                                                rw [hRspEq]; exact X86.rspAlignedEntry_sub_frame hAlign0 hMod16 (by omega)
                                              have hStack8 : cert.frameSize + 8 ≤ cert.stackNeed := hCallIndStack hHasCI
                                              have hRspGe8 : 8 ≤ (rb.readReg64 .rsp).toNat := cert_rspGe8_of_eq hRspEq hCapBound (by omega)
                                              have hFrSplit := frameResFor_eq_call (rb0 := rb0) (cap := cap) (frameSize := cert.frameSize) (allocSz := allocSz) (fs := fs) hAllocTot
                                              have hCap8 : 8 ≤ cap - fs.totalOff := by omega
                                              have hPushSplit := X86.retSlot_push_split (rsp := rb.readReg64 .rsp) (cap := cap - fs.totalOff) hCap8
                                              have hStepM := step_call_ind_mem_only (runCfg := runCfg) (pc := base + offBv)
                                                (eff := eff) (addr := addr) (dq := dq) (memBs := memBs) (bs := bsL) (rb := rb)
                                                (hEnv.noExtern _) hPosL hLe15L hDecL hMemLen hEffS
                                              refine X86.Reaches.trans (X86.Reaches.mono_pre (by
                                                  have hDCode := X86.Entails.of_eq (X86.pers_dup (X86.codeAt base linkedBytes))
                                                  rw [hFrSplit, ← hRspEq]
                                                  exact X86.Entails.trans (by sep_perm) (X86.Entails.trans (X86.sepConj_mono
                                                    (X86.Entails.trans hDCode (X86.sepConj_mono_left _ hCodeL)) (X86.sepConj_mono_left _ hPushSplit)) (by sep_perm)))
                                                (X86.Reaches.frame _ hStepM)) fun pc1 => X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.Reaches.pure_left fun hpc1 => ?_)
                                              subst hpc1
                                              let postCallFr : X86.SepProp :=
                                                X86.regsOwn (rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)) ∗
                                                X86.retSlot (rb.readReg64 .rsp - 8#64) (base + offBv + BitVec.ofNat 64 bsL.length) ∗
                                                ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.codeAt base linkedBytes ∗ X86.retSlot rsp0 retAddr ∗
                                                X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - fs.totalOff - 8) ∗ frameRestFor rb0 cert.frameSize allocSz fs
                                              refine X86.Reaches.mono_pre (X86.Entails.trans (by dsimp only [postCallFr]; sep_perm : _ ⊢ ((X86.ptsTo eff dq memBs ∗ (X86.ptsTo eff dq memBs -∗ kAfterLoad memBs)) ∗ postCallFr)) (X86.sepConj_mono_left postCallFr (X86.sepImp_mp_symm _ _))) ?_
                                              unfold kAfterLoad
                                              refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _))
                                                (X86.Reaches.exists_left fun xs => X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.Reaches.pure_left fun ⟨_, hXsEq⟩ => ?_))
                                              have hXsId : xs = xs1 := (List.append_cancel_right (by simpa [xs1, List.append_assoc] using hXsEq)).symm
                                              subst hXsId
                                              refine X86.Reaches.mono_pre (X86.sepConj_mono_left postCallFr hPeelU) ?_
                                              simp only [wpOps, wpOp, hTgtEq, hArgsEq]
                                              let bodyCI : X86.SepProp := ∃ₛ spec, ⌜x86V4Arch.hasCallInd envCtx (AsmCore.word64OfBytesLE memBs 0) ccId spec⌝ ∗ spec.pre (readCallConvArgs calleeCc rb) ∗ ∀ₛ retVals : List Val, spec.post (readCallConvArgs calleeCc rb) retVals -∗ wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) restOps (retVals.reverse ++ (xsU ++ (xs1 ++ env))) (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env')
                                              refine X86.Reaches.bupd_left
                                                (X86.Entails.trans (X86.sepConj_mono_left postCallFr
                                                  (show _ ⊢ (|==> bodyCI) from by obtain rfl := hErased.eq_erased; exact X86.sepConj_elim_right _ _))
                                                  (X86.bupd_frame_r bodyCI postCallFr)) ?_
                                              refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ postCallFr)) ?_
                                              refine X86.Reaches.exists_left fun spec => X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.Reaches.pure_left fun hCallInd => ?_)
                                              obtain ⟨sn, hSnLe, hCallee⟩ := hEnv.callIndSound hHasCI (AsmCore.word64OfBytesLE memBs 0) ccId calleeCc spec hCalCc hCallInd
                                              let rbEntry := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
                                              have hRspEntry : rbEntry.readReg64 .rsp = rb.readReg64 .rsp - 8#64 := rfl
                                              have hCalleeR := hCallee rbEntry (base + offBv + BitVec.ofNat 64 bsL.length) (cap - fs.totalOff - 8)
                                                (X86.rspAligned16_sub8_entry hAlignCur hRspGe8) (hDfEq.trans hDf0) (by dsimp only; omega)
                                              rw [hRspEntry, readCallConvArgs_writeRsp rb _ hNoRspArg] at hCalleeR
                                              let qCIMem : List Val → X86.SepProp := fun retVals => wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) restOps (retVals.reverse ++ (xsU ++ (xs1 ++ env))) (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env')
                                              let fCIMem : X86.SepProp := ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.codeAt base linkedBytes ∗ X86.retSlot rsp0 retAddr ∗ frameRestFor rb0 cert.frameSize allocSz fs ∗ ∀ₛ retVals : List Val, spec.post (readCallConvArgs calleeCc rb) retVals -∗ qCIMem retVals
                                              let restCI : X86.SepProp := X86.regsOwn rbEntry ∗ X86.retSlot (rb.readReg64 .rsp - 8#64) (base + offBv + BitVec.ofNat 64 bsL.length) ∗ X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - fs.totalOff - 8) ∗ spec.pre (readCallConvArgs calleeCc rb) ∗ X86.codeAt base linkedBytes ∗ X86.retSlot rsp0 retAddr ∗ frameRestFor rb0 cert.frameSize allocSz fs ∗ ∀ₛ retVals : List Val, spec.post (readCallConvArgs calleeCc rb) retVals -∗ qCIMem retVals
                                              refine X86.Reaches.trans (X86.Reaches.mono_pre (by
                                                  dsimp only [postCallFr, fCIMem, qCIMem, rbEntry]
                                                  exact X86.Entails.trans (by dsimp only [restCI, qCIMem, rbEntry]; sep_perm : _ ⊢ ((ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm) ∗ restCI))
                                                    (X86.Entails.trans (X86.sepConj_mono_left restCI (cert_dup_ctx3 tls lm)) (by dsimp only [restCI, qCIMem, rbEntry]; sep_perm)))
                                                (X86.Reaches.frame fCIMem hCalleeR)) fun pc2 => X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.Reaches.pure_left fun hpc2 => ?_)
                                              rw [hpc2, hBsLenEq, BitVec.add_assoc]
                                              refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _))
                                                (X86.Reaches.exists_left fun rb' => X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.Reaches.pure_left fun hPres' => ?_))
                                              have hRspBack' : rb'.readReg64 .rsp = rsp0 - BitVec.ofNat 64 fs.totalOff := by
                                                have hr := hPres'.rsp_eq; rw [hRspEntry, BitVec.sub_add_cancel] at hr; exact hr.trans hRspEq
                                              have hSavedAll := cert_sysvPreserved_saved_gprs hCalCc hPres' fun r0 hne => by
                                                simpa [rbEntry, x86LocEnv] using x86LocEnv_writeReg64_ne rb (r := .rsp) (loc := .gpr r0) (fun he => hne (X86Loc.gpr.inj he)) _
                                              have hLenPost : ((readCallConvRets calleeCc rb').reverse ++ (xsU ++ (xs1 ++ env))).length = depthPre + calleeCc.retLocs.length := by
                                                rw [List.length_append, List.length_reverse, readCallConvRets_length, hEnvULen, Nat.add_comm]
                                              have hagPost : x86EnvAgrees (callPostLocs mPre depthPre fs calleeCc).toMap
                                                  (((readCallConvRets calleeCc rb').reverse ++ (xsU ++ (xs1 ++ env))) ++ blockTail rb0 fs) rb' := by
                                                have := callPost_agrees hagPre hRetNodup hRetValid hRspBack' (by rw [← hDfEq]; exact hPres'.df_eq)
                                                  hSavedAll (fun r0 hCs0 hNotM => (hSavedAll r0 hCs0).trans (hSavedEq r0 hCs0 hNotM))
                                                rwa [hEnvULen] at this
                                              have hRejoin := X86.retSlot_pop_join (rsp := rb.readReg64 .rsp) (cap := cap - fs.totalOff)
                                                (retAddr := base + (offBv + BitVec.ofNat 64 bs.length)) hCap8 (by omega)
                                              refine X86.Reaches.bupd_left (X86.Entails.trans (by sep_perm) (X86.Entails.trans (X86.sepConj_mono_left _ hRejoin) (X86.bupd_frame_r _ _))) ?_
                                              refine X86.Reaches.mono_pre ?_ (ih (offBv + BitVec.ofNat 64 bs.length) (remBytes.drop bs.length) _ fs restOps rb' ((readCallConvRets calleeCc rb').reverse ++ (xsU ++ (xs1 ++ env))) hFsOk hagPost hRemDrop (by rw [hLenPost]; exact hTailChk))
                                              rw [hFrSplit, ← hRspEq]; exact X86.Entails.trans (by dsimp only [fCIMem]; sep_perm) (sep_mono7_r (cert_sep_forall_mp (P := spec.post (readCallConvArgs calleeCc rb)) (Q := qCIMem) (readCallConvRets calleeCc rb')))
                                            refine X86.Reaches.mono_pre (sep_mono7_r (X86.Entails.trans
                                              (X86.Entails.of_eq (wpOps_append_x86 lm envCtx (mkCallCfg tls) ab
                                                (fun o _ => runCfg.onExit o) loadOps remAfterLoad env _)) hLiftTail)) ?_
                                            rw [show loadOps = aOps ++ [.load .w64 0] from rfl, hWpA]
                                            simp only [wpOps, wpOp, cert_envGet_cons_zero, Val.as64, MemW.bytes]
                                            refine X86.Reaches.mono_pre (sep_mono7_r (by obtain rfl := hErased.eq_erased; exact X86.Entails.rfl : _ ⊢
                                              (x86V4Arch.emitLeak lm (.memRead eff .w64) ∗
                                                uninitBupd x86IpmLogic
                                                  ((∃ₛ dq : Dfrac, ∃ₛ memBs : List (BitVec 8), ⌜memBs.length = 8⌝ ∗ X86.ptsTo eff dq memBs ∗ (X86.ptsTo eff dq memBs -∗ kAfterLoad memBs)) ∨ₛ
                                                   (X86.ptsToUninit eff 8 ∗ ∀ₛ memBs : List (BitVec 8), ⌜memBs.length = 8⌝ -∗ X86.ptsTo eff .full memBs -∗ kAfterLoad memBs))))) ?_
                                            exact X86.Reaches.mono_pre (by sep_perm)
                                              (reaches_peel_wpLoad (lm := lm) (addr := eff) (mw := .w64)
                                                (F := ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.codeAt base linkedBytes ∗
                                                  X86.regsOwn rb ∗ X86.retSlot rsp0 retAddr ∗ frameResFor rb0 cap cert.frameSize allocSz fs)
                                                (kPost := kAfterLoad) fun dq memBs hlen =>
                                                  X86.Reaches.mono_pre (by sep_perm) (hFromPts dq memBs hlen))
                                    | _ => cases hTailChk
        -- 1. Check relocated callee site
        cases hCal : findCalleeSite? cert.callees offBv.toNat with
        | some c =>
            rw [hCal] at hChk; dsimp only at hChk
            have hcMem : c ∈ cert.callees := List.mem_of_find?_eq_some hCal
            have hcOff : c.insnOff = offBv.toNat :=
              beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hCal).1
            have hcChk : checkCalleeSite cert.atom c = true := hCalleesOk c hcMem
            rcases hEnv.calleeAddrs c hcMem with ⟨hDef, hSymAddr⟩
            let wantLen : Nat := if c.isGot then 6 else 5
            by_cases hLenBad : (bs.length != wantLen) = true
            · simp [wantLen, hLenBad] at hChk
            · simp only [wantLen, hLenBad, Bool.false_eq_true, ↓reduceIte] at hChk
              have hBsLenEq : bs.length = wantLen := by
                cases hEq : (bs.length == wantLen)
                · exfalso; exact hLenBad (by simp [bne, hEq])
                · exact beq_iff_eq.mp hEq
              cases hTail : c.isTail with
              | true =>
                  -- Tail call (`jmp rel32`, non-GOT only)
                  simp only [hTail, ↓reduceIte] at hChk
                  cases hGot : c.isGot with
                  | true => simp [hGot] at hChk
                  | false =>
                  simp only [hGot, Bool.false_eq_true, ↓reduceIte] at hChk
                  rcases codeAt_of_calleeSite hReal hLinkedBound hcChk hGot hDef with
                    ⟨bsL, disp, hBsLen, hDecL, hTgtAddr, hCodeL⟩
                  rw [hcOff, hOfNatOff] at hTgtAddr hCodeL; rw [← hSymAddr] at hTgtAddr
                  simp only [hTail, ↓reduceIte] at hDecL
                  cases rest with
                  | cons _ _ => simp at hChk
                  | nil =>
                      cases term with
                      | tailCall sym ccId argVars =>
                          cases hCalCc : x86CertCallConvTable.lookup c.ccId with
                          | none => simp [hCalCc] at hChk
                          | some calleeCc =>
                              simp only [hCalCc] at hChk
                              cases hCons : consumeUndefLocs m env.length fs calleeCc.argLocs remOps with
                              | none => simp [hCons] at hChk
                              | some p_2 =>
                                  rcases p_2 with ⟨mPre, depthPre, remAfter⟩
                                  cases remAfter with
                                  | cons _ _ => simp [hCons] at hChk
                                  | nil =>
                                      simp only [hCons, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hChk
                                      rcases hChk with ⟨⟨⟨⟨⟨⟨⟨hAllocOrTail, hSymEq⟩, hCcEq⟩, hPushNil⟩, hFb0⟩, hRetEq⟩, hPres⟩, hArgsM⟩
                                      subst hSymEq; subst hCcEq
                                      have hFsEmpty : fs = {} := by
                                        cases fs with
                                        | mk ps fb =>
                                            simp only [List.isEmpty_iff] at hPushNil; dsimp only at hFb0
                                            simp only [hPushNil, hFb0]
                                      subst hFsEmpty
                                      rcases consumeUndefLocs_sound (lm := lm) (envCtx := envCtx)
                                        (v4Cfg := mkCallCfg tls) (ab := ab) (onExit := fun o _ => runCfg.onExit o)
                                        hag hCons with ⟨xsU, hLenU, hagPre, hPeelU⟩
                                      have hEnvULen : (xsU ++ env).length = depthPre := by
                                        rw [List.length_append, hLenU]
                                      rcases SymLocs.preservesFrame_sound hagPre (by rw [hEnvULen]; exact hPres) with
                                        ⟨hRspEq, hDfEq, hSavedEq⟩
                                      have hRsp0 : rb.readReg64 .rsp = rsp0 := by
                                        simpa [X86FrameState.totalOff, rsp0] using hRspEq
                                      have hArgsEq : envGetList (xsU ++ env) argVars = readCallConvArgs calleeCc rb :=
                                        checkLocsMatchVars_sound hagPre (by rw [hEnvULen]; exact hArgsM)
                                      have hRetLocsEq : calleeCc.retLocs = cc.retLocs := x86LocIdx_list_inj hRetEq
                                      have hStackLe : calleeStack c.symId ≤ cap := by
                                        have hs := hEnv.calleeStacks c hcMem
                                        simp only [hTail, ↓reduceIte] at hs; omega
                                      -- Step `jmpRel disp` using `hCodeL`
                                      have hStepJmp := X86.reaches_step_pure_det (cfg := runCfg) (pc := base + offBv) (bs := bsL) (rb := rb) (rb' := rb)
                                        (nextPc := base + offBv + BitVec.ofNat 64 bsL.length + disp) (hEnv.noExtern _) (by omega) (by omega)
                                        (by rw [hBsLen]; exact hDecL) (fun s hRun hRip hRb => by
                                          (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.EvalResult.pure, hRip, hRun, ← hRb, X86Regs.ofState, X86.CpuState.setRip]))
                                      refine X86.Reaches.mono_pre (sep_mono7_r hPeelU) ?_
                                      simp only [wpOps, wpTerm, hArgsEq]
                                      let fTail : X86.SepProp := ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.retSlot rsp0 retAddr ∗ frameResFor rb0 cap cert.frameSize allocSz {} ∗ ∃ₛ spec : V4CallSpec X86.SepProp, ⌜envCtx.calls c.symId c.ccId spec⌝ ∗ spec.pre (readCallConvArgs calleeCc rb) ∗ ∀ₛ retVals : List Val, spec.post (readCallConvArgs calleeCc rb) retVals -∗ tailPost retVals
                                      refine X86.Reaches.trans (X86.Reaches.mono_pre
                                        (by rw [show x86V4Arch.logic = x86IpmLogic from rfl]; dsimp only [fTail, IpmLogic.sepExistsT, IpmLogic.sepConj, IpmLogic.pure, IpmLogic.sepForallT, IpmLogic.sepImp, x86IpmLogic]; exact X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hCodeL)))) (by sep_perm))
                                        (X86.Reaches.frame fTail hStepJmp)) fun pc1 => ?_
                                      refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.Reaches.pure_left fun hpc1 => ?_)
                                      rw [hpc1, hBsLen, hTgtAddr]; dsimp only [fTail]
                                      refine X86.Reaches.mono_pre sep_pull_exists6 (X86.Reaches.exists_left fun spec => ?_)
                                      refine X86.Reaches.mono_pre sep_pull_pure6_head (X86.Reaches.pure_left fun hCall => ?_)
                                      rcases hEnv.tailCalleeSound c hcMem hTail hAllocOrTail calleeCc spec hCalCc hCall with
                                        ⟨realSpec, hReclaimPre, hPostLift, hCalleeFn⟩
                                      have hCallee := hCalleeFn rb retAddr cap (hRsp0 ▸ hAlign0) (hDfEq.trans hDf0) hStackLe
                                      dsimp only at hCallee; dsimp only [rsp0] at hRsp0 ⊢
                                      refine X86.Reaches.bupd_left
                                        (X86.Entails.trans (by sep_perm) (X86.Entails.trans (X86.sepConj_mono_left _ (hReclaimPre (readCallConvArgs calleeCc rb))) (X86.bupd_frame_r _ _))) ?_
                                      have hJoinTail := frameResFor_exit_join (rb0 := rb0) (cap := cap) (frameSize := cert.frameSize) (allocas := cert.l1Fn.allocas) hAllocOk (by omega) hCapBound.2
                                      refine X86.Reaches.conseq (by
                                          refine X86.Entails.trans (by sep_perm) (X86.Entails.trans (X86.sepConj_mono_left _ hJoinTail) ?_)
                                          rw [← hRsp0]; sep_perm)
                                        (fun pc' => ?_) (X86.Reaches.frame (∀ₛ retVals : List Val, spec.post (readCallConvArgs calleeCc rb) retVals -∗ tailPost retVals) hCallee)
                                      unfold lowerExitPost
                                      rw [X86.sepConj_comm _ (X86.sepForall _), ← X86.sepConj_assoc, X86.sepConj_comm (X86.sepForall _) (⌜pc' = retAddr⌝), X86.sepConj_assoc]
                                      refine X86.sepConj_mono_right _ ?_
                                      rw [X86.sepConj_comm (X86.sepForall _), X86.sepExists_sepConj_left]
                                      refine X86.sepExists_mono fun rb' => ?_
                                      rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hPres' => ?_
                                      have hSavedAll := cert_sysvPreserved_saved_gprs hCalCc hPres' (fun _ _ => rfl)
                                      have hPresFinal : SysvPreserved cc rb0 rb' :=
                                        sysvPreserved_of_frame hCc (by rw [hPres'.rsp_eq, hRsp0]) (by rw [hPres'.df_eq, hDfEq])
                                          (fun r hCs => (hSavedAll r hCs).trans (hSavedEq r hCs (by simp)))
                                      have hRetsEq : readCallConvRets calleeCc rb' = readCallConvRets cc rb' := by simp [readCallConvRets, hRetLocsEq]
                                      have hMp : (realSpec.post (readCallConvArgs calleeCc rb) (readCallConvRets calleeCc rb') ∗
                                          ∀ₛ retVals : List Val, spec.post (readCallConvArgs calleeCc rb) retVals -∗ tailPost retVals) ⊢ tailPost (readCallConvRets cc rb') := by
                                        rw [← hRetsEq]; exact X86.Entails.trans (X86.sepConj_mono_left _ (hPostLift _ _)) (cert_sep_forall_mp _)
                                      rw [hRsp0]; refine X86.pure_sepConj_intro_left hPresFinal ?_
                                      exact X86.Entails.trans (by sep_perm)
                                        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.Entails.trans (X86.sepConj_mono_right _ hMp) (X86.sepOr_intro_right _ _))))
                      | _ => simp at hChk
              | false =>
                  -- Direct `call rel32` or indirect GOT `call *sym@GOTPCREL(%rip)`
                  simp only [hTail, Bool.false_eq_true, ↓reduceIte] at hChk
                  cases hCalCc : x86CertCallConvTable.lookup c.ccId with
                  | none => simp [hCalCc] at hChk
                  | some calleeCc =>
                      rw [hCalCc] at hChk; dsimp only at hChk
                      cases hCons : consumeUndefLocs m env.length fs calleeCc.argLocs remOps with
                      | none => simp [hCons] at hChk
                      | some p_3 =>
                          rcases p_3 with ⟨mPre, depthPre, remAfter⟩
                          cases remAfter with
                          | nil => simp [hCons] at hChk
                          | cons op0 restOps =>
                              cases op0 with
                              | call sym ccId argVars =>
                                  simp only [hCons] at hChk
                                  let okPre : Bool :=
                                    (sym == c.symId) && (ccId == c.ccId) &&
                                    decide (fs.totalOff % 16 = 8) &&
                                    decide (fs.totalOff ≤ cert.frameSize) &&
                                    (if allocSz == 0 then true else fs.totalOff == cert.frameSize) &&
                                    mPre.preservesFrame depthPre fs &&
                                    checkLocsMatchVars mPre depthPre calleeCc.argLocs argVars &&
                                    SymLocs.locsNodup calleeCc.retLocs &&
                                    SymLocs.paramLocsValid calleeCc.retLocs fs
                                  change (if (!okPre) = true then false else _) = true at hChk
                                  cases hOkPre : okPre with
                                  | false => simp [hOkPre] at hChk
                                  | true =>
                                    simp only [hOkPre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
                                    dsimp only [okPre] at hOkPre
                                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOkPre
                                    rcases hOkPre with ⟨⟨⟨⟨⟨⟨⟨⟨hSymEq, hCcEq⟩, hMod16⟩, _⟩, hAllocTotB⟩, hPres⟩, hArgsM⟩, hRetNodup⟩, hRetValid⟩
                                    subst hSymEq; subst hCcEq
                                    have hAllocTot : allocSz ≠ 0 → fs.totalOff = cert.frameSize := by
                                      intro hne; simp only [hne, ↓reduceIte, beq_iff_eq] at hAllocTotB; exact hAllocTotB
                                    rcases consumeUndefLocs_sound (lm := lm) (envCtx := envCtx)
                                      (v4Cfg := mkCallCfg tls) (ab := ab) (onExit := fun o _ => runCfg.onExit o)
                                      hag hCons with ⟨xsU, hLenU, hagPre, hPeelU⟩
                                    have hEnvULen : (xsU ++ env).length = depthPre := by
                                      rw [List.length_append, hLenU]
                                    rcases SymLocs.preservesFrame_sound hagPre (by rw [hEnvULen]; exact hPres) with
                                      ⟨hRspEq, hDfEq, hSavedEq⟩
                                    have hArgsEq : envGetList (xsU ++ env) argVars = readCallConvArgs calleeCc rb :=
                                      checkLocsMatchVars_sound hagPre (by rw [hEnvULen]; exact hArgsM)
                                    have hCalStack : calleeStack c.symId + 8 ≤ cap - fs.totalOff := by
                                      have hs := hEnv.calleeStacks c hcMem
                                      simp only [hTail, Bool.false_eq_true, ↓reduceIte] at hs; omega
                                    have hNoRspArg : X86Loc.gpr .rsp ∉ calleeCc.argLocs :=
                                      (certCallConv_invariants hCalCc).2.2.2.2
                                    have hAlignCur : X86.rspAligned16 (rb.readReg64 .rsp) := by
                                      rw [hRspEq]
                                      exact X86.rspAlignedEntry_sub_frame hAlign0 hMod16 (by omega)
                                    have hRspGe8 : 8 ≤ (rb.readReg64 .rsp).toNat := cert_rspGe8_of_eq hRspEq hCapBound (by omega)
                                    refine X86.Reaches.mono_pre (sep_mono7_r hPeelU) ?_
                                    simp only [wpOps, wpOp, hArgsEq]
                                    have hFrSplit := frameResFor_eq_call (rb0 := rb0) (cap := cap) (frameSize := cert.frameSize) (allocSz := allocSz) (fs := fs) hAllocTot
                                    refine X86.Reaches.mono_pre (X86.Entails.trans
                                      (X86.sepConj_mono (X86.Entails.of_eq (X86.pers_dup ctx))
                                        (X86.sepConj_mono (X86.Entails.of_eq (X86.pers_dup (tlsRes tls)))
                                          (X86.sepConj_mono (X86.Entails.of_eq (@X86.pers_dup (x86V4Arch.ditInv lm) (x86V4Arch.ditInv_pers lm)))
                                            (X86.sepConj_mono (X86.Entails.of_eq (X86.pers_dup (X86.codeAt base linkedBytes)))
                                              (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.Entails.of_eq hFrSplit))))))))
                                      sep_pull_exists7) ?_
                                    refine X86.Reaches.exists_left fun spec => X86.Reaches.mono_pre sep_pull_pure7_head (X86.Reaches.pure_left fun hCall => ?_)
                                    have hCalFn := hEnv.calleeSound c hcMem hTail calleeCc spec hCalCc hCall
                                    have hCallStep :
                                        X86.Reaches runCfg (base + offBv)
                                          (X86.codeAt base linkedBytes ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.regsOwn rb ∗
                                            X86.stackBytes (rsp0 - BitVec.ofNat 64 fs.totalOff) (cap - fs.totalOff) ∗ spec.pre (readCallConvArgs calleeCc rb))
                                          (fun pc' => ⌜pc' = base + offBv + BitVec.ofNat 64 bs.length⌝ ∗
                                            ∃ₛ rb' : X86Regs,
                                              ⌜rb'.readReg64 .rsp = rsp0 - BitVec.ofNat 64 fs.totalOff ∧
                                                SysvPreserved calleeCc (rb.writeReg64 .rsp (rsp0 - BitVec.ofNat 64 fs.totalOff - 8#64)) rb'⌝ ∗
                                              X86.regsOwn rb' ∗ X86.stackBytes (rsp0 - BitVec.ofNat 64 fs.totalOff) (cap - fs.totalOff) ∗
                                              spec.post (readCallConvArgs calleeCc rb) (readCallConvRets calleeCc rb')) := by
                                      cases hGot : c.isGot with
                                      | false =>
                                          have hBs5 : bs.length = 5 := by simpa [wantLen, hGot] using hBsLenEq
                                          rcases codeAt_of_calleeSite hReal hLinkedBound hcChk hGot hDef with ⟨bsL, disp, hBsLen, hDecL, hTgtAddr, hCodeL⟩
                                          simp only [hTail, Bool.false_eq_true, ↓reduceIte] at hDecL
                                          rw [hcOff, hOfNatOff] at hTgtAddr hCodeL; rw [← hSymAddr] at hTgtAddr
                                          have hCalFn' := hCalFn; rw [← hTgtAddr, ← hBsLen] at hCalFn'
                                          have hStep := FnSpecAt.call_rel (runCfg := runCfg) (pc := base + offBv) (disp := disp) (bs := bsL) (ctx := ctx) (rb := rb) (cap := cap - fs.totalOff)
                                            (hEnv.noExtern _) (by omega) (by omega) (by rw [hBsLen]; exact hDecL) hNoRspArg hAlignCur hRspGe8 (hDfEq.trans hDf0) hCalStack hCalFn'
                                          rw [hRspEq, hBsLen, ← hBs5] at hStep
                                          exact X86.Reaches.mono_pre (X86.sepConj_mono_left _ hCodeL) hStep
                                      | true =>
                                          have hBs6 : bs.length = 6 := by simpa [wantLen, hGot] using hBsLenEq
                                          rcases codeAt_of_gotCalleeSite hReal hLinkedBound hcChk hGot hDef with ⟨_, _, hAdd0, hGotRes⟩
                                          rw [hAdd0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at hSymAddr
                                          have hGotSlot := hEnv.calleeGotSlots c hcMem hGot
                                          cases hGotRes with
                                          | unrelaxed bsL disp hBsLen hDecL hGotEq hCodeL =>
                                              rw [hcOff, hOfNatOff] at hGotEq hCodeL
                                              have hStep := cert_call_got_mem (runCfg := runCfg) (pc := base + offBv) (disp := disp) (gotAddr := pl.gotSlot c.target)
                                                (targetAddr := envCtx.symAddr c.symId) (bs := bsL) (ctx := ctx) (rb := rb) (cap := cap - fs.totalOff)
                                                (hEnv.noExtern _) (by omega) (by omega) (by rw [hBsLen]; exact hDecL) (by rw [hBsLen]; exact hGotEq) hGotSlot
                                                hNoRspArg hAlignCur hRspGe8 (hDfEq.trans hDf0) hCalStack hCalFn
                                              rw [hRspEq, hBsLen, ← hBs6] at hStep; exact X86.Reaches.mono_pre (X86.sepConj_mono_left _ hCodeL) hStep
                                          | relaxedAddr32 bsL disp hBsLen hDecL hTgtEq hCodeL =>
                                              rw [hcOff, hOfNatOff] at hTgtEq hCodeL; rw [← hSymAddr] at hTgtEq
                                              have hCalFn' := hCalFn; rw [← hTgtEq, ← hBsLen] at hCalFn'
                                              have hStep := FnSpecAt.call_rel (runCfg := runCfg) (pc := base + offBv) (disp := disp) (bs := bsL) (ctx := ctx) (rb := rb) (cap := cap - fs.totalOff)
                                                (hEnv.noExtern _) (by omega) (by omega) (by rw [hBsLen]; exact hDecL) hNoRspArg hAlignCur hRspGe8 (hDfEq.trans hDf0) hCalStack hCalFn'
                                              rw [hRspEq, hBsLen, ← hBs6] at hStep; exact X86.Reaches.mono_pre (X86.sepConj_mono_left _ hCodeL) hStep
                                          | relaxedCallNop bsCall disp hBsLen hDecCall hDecNop hTgtEq hCodeCall hCodeNop =>
                                              rw [hcOff, hOfNatOff] at hTgtEq hCodeCall hCodeNop; rw [← hSymAddr] at hTgtEq
                                              have hCalFn' := hCalFn; rw [← hTgtEq] at hCalFn'
                                              have hStep := cert_call_rel_nop (runCfg := runCfg) (pc := base + offBv) (disp := disp) (bsCall := bsCall) (ctx := ctx)
                                                (rb := rb) (cap := cap - fs.totalOff) (hEnv.noExtern _) (hEnv.noExtern _) hBsLen hDecCall hDecNop
                                                hNoRspArg hAlignCur hRspGe8 (hDfEq.trans hDf0) hCalStack hCalFn'
                                              rw [hRspEq, show (6#64 : BitVec 64) = BitVec.ofNat 64 bs.length by rw [hBs6]] at hStep
                                              refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.trans
                                                (X86.Entails.of_eq (X86.pers_dup (X86.codeAt base linkedBytes))) (X86.sepConj_mono hCodeCall hCodeNop))) (by sep_perm)) hStep
                                    let qCall : List Val → X86.SepProp := fun retVals => wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) restOps (retVals.reverse ++ (xsU ++ env)) (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env')
                                    let fCall : X86.SepProp := ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.codeAt base linkedBytes ∗ X86.retSlot rsp0 retAddr ∗ frameRestFor rb0 cert.frameSize allocSz fs ∗ ∀ₛ retVals : List Val, spec.post (readCallConvArgs calleeCc rb) retVals -∗ qCall retVals
                                    refine X86.Reaches.trans (X86.Reaches.mono_pre (by rw [show x86V4Arch.logic = x86IpmLogic from rfl]; dsimp only [fCall, qCall, IpmLogic.sepConj, IpmLogic.sepForallT, IpmLogic.sepImp, x86IpmLogic]; sep_perm) (X86.Reaches.frame fCall hCallStep)) fun pc1 => ?_
                                    refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.Reaches.pure_left fun hpc1 => ?_)
                                    refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _))
                                      (X86.Reaches.exists_left fun rb' => X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.Reaches.pure_left fun ⟨hRsp', hPres'⟩ => ?_))
                                    rw [hpc1, BitVec.add_assoc]
                                    have hSavedAll := cert_sysvPreserved_saved_gprs hCalCc hPres' fun r0 hne => by
                                      simpa [x86LocEnv] using x86LocEnv_writeReg64_ne rb (r := .rsp) (loc := .gpr r0) (fun he => hne (X86Loc.gpr.inj he)) _
                                    have hagPost := callPost_agrees (calleeCc := calleeCc) (m := mPre) (fs := fs) (rb0 := rb0) (rb := rb) (rb' := rb')
                                      (env := xsU ++ env) hagPre hRetNodup hRetValid hRsp' (by rw [hPres'.df_eq]; exact hDfEq)
                                      hSavedAll (fun r hCs hNotP => (hSavedAll r hCs).trans (hSavedEq r hCs hNotP))
                                    have hLenPost : ((readCallConvRets calleeCc rb').reverse ++ (xsU ++ env)).length = depthPre + calleeCc.retLocs.length := by
                                      simp [hEnvULen, Nat.add_comm]
                                    refine X86.Reaches.mono_pre ?_ (ih (offBv + BitVec.ofNat 64 bs.length) (remBytes.drop bs.length) _ fs restOps rb' ((readCallConvRets calleeCc rb').reverse ++ (xsU ++ env)) hFsOk hagPost hRemDrop (by rw [hLenPost, ← hEnvULen]; rw [← hEnvULen] at hChk; exact hChk))
                                    dsimp only [fCall]; rw [hFrSplit]; exact X86.Entails.trans (by sep_perm) (sep_mono7_r (cert_sep_forall_mp (P := spec.post (readCallConvArgs calleeCc rb)) (Q := qCall) (readCallConvRets calleeCc rb')))
                              | _ => simp [hCons] at hChk
        | none =>
        rw [hCal] at hChk; dsimp only at hChk
        -- 2. Check relocated data-ref site (`pc32Lea`, `abs32MovImm`, `abs32sDisp`, `pc32Load`)
        cases hDat : findDataRefSite? cert.dataRefs offBv.toNat with
        | some d =>
            rw [hDat] at hChk; dsimp only at hChk
            have hdMem : d ∈ cert.dataRefs := List.mem_of_find?_eq_some hDat
            have hdOff : d.insnOff = offBv.toNat := beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hDat).1
            have hdChk : checkDataRefSite cert.atom d = true := hDataRefsOk d hdMem
            rcases hEnv.dataRefAddrs d hdMem with ⟨hDef, hSymAddr⟩
            split at hChk
            · cases hChk
            · rename_i hBadD
              have hBsLenD : bs.length = d.nextOff - d.insnOff := by cases hE : (bs.length == d.nextOff - d.insnOff) with | false => exact absurd (by simp [bne, hE]) hBadD | true => exact beq_iff_eq.mp hE
              -- Shared helper for `pc32Lea` and `abs32MovImm`: consume `.pure (.symAddr d.symId 0) []` and continue with `ih`.
              have hSymFinish : ∀ (dst : Reg64) (restOps : List Op),
                  remOps = .pure (.symAddr d.symId 0) [] :: restOps →
                  checkInsnStreamAux cert lm cc (certRelocSpans cert.atom) (offBv + BitVec.ofNat 64 bs.length) (remBytes.drop bs.length)
                    ((m.shift 1).set (.gpr dst) 0) (env.length + 1) fs restOps term rest = true →
                  X86.Reaches runCfg (base + offBv)
                    (ctx ∗ X86.codeAt base linkedBytes ∗ X86.regsOwn rb)
                    (fun pc1 => ⌜pc1 = base + (offBv + BitVec.ofNat 64 bs.length)⌝ ∗
                      ctx ∗ X86.codeAt base linkedBytes ∗ X86.regsOwn (rb.writeReg64 dst (envCtx.symAddr d.symId))) →
                  X86.Reaches runCfg (base + offBv)
                    (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.codeAt base linkedBytes ∗ X86.regsOwn rb ∗
                      X86.retSlot rsp0 retAddr ∗ frameResFor rb0 cap cert.frameSize allocSz fs ∗
                      wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) remOps env
                        (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env'))
                    (lowerExitPost cc rb0 retAddr cap cert.frameSize allocSz post tailPost) := by
                intro dst restOps hRem hC hStepSym; subst hRem
                have hSymVal : evalCorePureOp (x86V4Arch.symAddr envCtx) ab (x86V4Arch.tlsBase (mkCallCfg tls)) (.symAddr d.symId 0) [] = .int .w64 (envCtx.symAddr d.symId) := by
                  simp [evalCorePureOp, x86V4Arch, x86V4ArchWith]
                simp only [wpOps, wpOp, envGetList, List.map_nil, hSymVal]
                let fSym : X86.SepProp := tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.retSlot rsp0 retAddr ∗ frameResFor rb0 cap cert.frameSize allocSz fs ∗ wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) restOps (.int .w64 (envCtx.symAddr d.symId) :: env) (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env')
                refine X86.Reaches.trans (X86.Reaches.mono_pre (by dsimp only [fSym]; sep_perm) (X86.Reaches.frame fSym hStepSym)) fun pc1 =>
                  X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.Reaches.pure_left fun hpc1 => ?_)
                rw [hpc1]
                have hagNext : x86EnvAgrees (((m.shift 1).set (.gpr dst) 0).toMap) ((.int .w64 (envCtx.symAddr d.symId) :: env) ++ blockTail rb0 fs) (rb.writeReg64 dst (envCtx.symAddr d.symId)) := by
                  rw [SymLocs.toMap_set, SymLocs.toMap_shift]
                  exact x86EnvAgrees_pushBind hag (l := .gpr dst) (x := .int .w64 (envCtx.symAddr d.symId))
                    (by simp [x86LocEnv, cert_readReg64_writeReg64_self]) (fun l' hne _ => x86LocEnv_writeReg64_ne rb hne _)
                exact X86.Reaches.mono_pre (by dsimp only [fSym]; sep_perm) (ih (offBv + BitVec.ofNat 64 bs.length) (remBytes.drop bs.length) _ fs restOps _ _ hFsOk hagNext hRemDrop (by simpa [List.length_cons] using hC))
              -- Shared helper for pure code-only `Reaches` steps lifted over `ctx ∗ codeAt base linkedBytes`.
              have hLiftCodeStep : ∀ {bsL : List (BitVec 8)} {rb' : X86Regs},
                  bsL.length = bs.length → (X86.codeAt base linkedBytes ⊢ X86.codeAt (base + offBv) bsL) →
                  X86.Reaches runCfg (base + offBv) (X86.codeAt (base + offBv) bsL ∗ X86.regsOwn rb)
                    (fun pc1 => ⌜pc1 = base + offBv + BitVec.ofNat 64 bsL.length⌝ ∗ X86.regsOwn rb') →
                  X86.Reaches runCfg (base + offBv) (ctx ∗ X86.codeAt base linkedBytes ∗ X86.regsOwn rb)
                    (fun pc1 => ⌜pc1 = base + (offBv + BitVec.ofNat 64 bs.length)⌝ ∗ ctx ∗ X86.codeAt base linkedBytes ∗ X86.regsOwn rb') := by
                intro bsL rb' hLenEq hCodeL hSt
                have hDCode := X86.Entails.of_eq (X86.pers_dup (X86.codeAt base linkedBytes))
                refine X86.Reaches.conseq
                  (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.Entails.trans hDCode (X86.sepConj_mono_left _ hCodeL)))) (by sep_perm))
                  (fun pc1 => X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
                    (X86.pure_sepConj_elim_left fun hpc1 => by rw [hpc1, hLenEq, BitVec.add_assoc]; exact X86.pure_sepConj_intro_left rfl (by sep_perm)))
                  (X86.Reaches.frame (ctx ∗ X86.codeAt base linkedBytes) hSt)
              -- Shared helper for `stripPrefixOps` + `nonCallOpsPushCount` + `hRunStepSim`.
              have hStripAndRun : ∀ {bsL : List (BitVec 8)} {expOps : List Op} {nPush : Nat} {mNext : SymLocs},
                  bsL.length = bs.length → (X86.codeAt base linkedBytes ⊢ X86.codeAt (base + offBv) bsL) →
                  X86L1StepSimG l1Ctx (X86.codeAt (base + offBv) bsL ∗ cpuRes cpu) (base + offBv)
                    (fun rb _ => ∀ off, rspOff? = some off → rb.readReg64 .rsp = l1Ctx.ab 0 + BitVec.ofInt 64 off)
                    (fun pc' _ _ => pc' = base + offBv + BitVec.ofNat 64 bsL.length) m.toMap mNext.toMap expOps →
                  (match stripPrefixOps expOps remOps, nonCallOpsPushCount env.length expOps with
                   | some restOps, some p => if p != nPush then false else checkInsnStreamAux cert lm cc (certRelocSpans cert.atom) (offBv + BitVec.ofNat 64 bs.length) (remBytes.drop bs.length) mNext (env.length + nPush) fs restOps term rest
                   | _, _ => false) = true →
                  X86.Reaches runCfg (base + offBv)
                    (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.codeAt base linkedBytes ∗ X86.regsOwn rb ∗
                      X86.retSlot rsp0 retAddr ∗ frameResFor rb0 cap cert.frameSize allocSz fs ∗
                      wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) remOps env
                        (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env'))
                    (lowerExitPost cc rb0 retAddr cap cert.frameSize allocSz post tailPost) := by
                intro bsL expOps nPush mNext hLenEq hCodeL hSim hC
                cases hStrip : stripPrefixOps expOps remOps with
                | none => simp [hStrip] at hC
                | some restOps =>
                  cases hPush : nonCallOpsPushCount env.length expOps with
                  | none => simp [hStrip, hPush] at hC
                  | some p =>
                    simp only [hStrip, hPush] at hC
                    by_cases hpNe : (p != nPush) = true
                    · simp [hpNe] at hC
                    · simp only [hpNe, Bool.false_eq_true, ↓reduceIte] at hC
                      have hpEq : p = nPush := by cases hEq : (p == nPush) with | false => exact absurd (by simp [bne, hEq]) hpNe | true => exact beq_iff_eq.mp hEq
                      subst hpEq; exact hRunStepSim (stripPrefixOps_sound hStrip) hLenEq hCodeL hPush hSim hC
              cases hKind : d.kind with
              | pc32Lea =>
                  simp only [hKind] at hChk
                  split at hChk
                  · cases hChk
                  · rename_i hNe7
                    have hBs7 : bs.length = 7 := by cases hE : (bs.length == 7) with | false => exact absurd (by simp [bne, hE]) hNe7 | true => exact beq_iff_eq.mp hE
                    cases hDst : ripRelDst? (cert.atom.bytes.getD offBv.toNat 0#8) (cert.atom.bytes.getD (offBv.toNat + 2) 0#8) with
                    | none => rw [hDst] at hChk; cases hChk
                    | some dst =>
                        rw [hDst] at hChk
                        cases remOps with
                        | nil => cases hChk
                        | cons op0 restOps =>
                          cases op0 with
                          | pure pop pargs =>
                            cases pop with
                            | symAddr sym offA =>
                              cases offA with
                              | negSucc _ => cases hChk
                              | ofNat k =>
                                cases k with
                                | succ _ => cases hChk
                                | zero =>
                                  cases pargs with
                                  | cons _ _ => cases hChk
                                  | nil =>
                                    change (if (sym != d.symId) = true then false else _) = true at hChk
                                    by_cases hSymNe : (sym != d.symId) = true
                                    · simp [hSymNe] at hChk
                                    · simp only [hSymNe, Bool.false_eq_true, ↓reduceIte] at hChk
                                      have hSymEq : sym = d.symId := by cases hEq : (sym == d.symId) with | false => exact absurd (by simp [bne, hEq]) hSymNe | true => exact beq_iff_eq.mp hEq
                                      subst hSymEq; refine hSymFinish dst restOps rfl hChk ?_; rw [← hdOff] at hDst
                                      cases hGot : d.isGot with
                                      | false =>
                                          rcases codeAt_of_pc32DataRef hReal hLinkedBound hdChk hKind hGot hDef hDst with ⟨bsL, disp, hBsLen, _, hDecL, hTgtAddr, hCodeL⟩
                                          rw [hdOff, hOfNatOff] at hTgtAddr hCodeL; rw [← hSymAddr] at hTgtAddr
                                          have hSt := step_lea_ripRel (cfg := runCfg) (pc := base + offBv) (disp := disp) (bs := bsL) (dst := dst) (rb := rb) (hEnv.noExtern _) (by omega) (by omega) (by rw [hBsLen]; exact hDecL)
                                          have hTgt' : base + offBv + BitVec.ofNat 64 bsL.length + disp = envCtx.symAddr d.symId := by rw [hBsLen]; exact hTgtAddr
                                          rw [hTgt'] at hSt; exact hLiftCodeStep (by omega) hCodeL hSt
                                      | true =>
                                          rcases codeAt_of_gotMovDataRef hReal hLinkedBound hdChk hKind hGot hDef hDst with ⟨hEff0, hLinked⟩
                                          have hTargetEq : pl.targetBase d.target = envCtx.symAddr d.symId := by rw [hSymAddr, hEff0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
                                          cases hLinked with
                                          | unrelaxed bsL disp hBsLen hDecL hGotEq hCodeL =>
                                              rw [hdOff, hOfNatOff] at hGotEq hCodeL
                                              change X86.codeAt base linkedBytes ⊢ X86.codeAt (base + offBv) bsL at hCodeL
                                              have hSlot := hEnv.dataRefGotSlots d hdMem hGot; rw [← hTargetEq] at hSlot
                                              have hDCode := X86.Entails.of_eq (X86.pers_dup (X86.codeAt base linkedBytes))
                                              have hDCtx := X86.Entails.of_eq (X86.pers_dup ctx)
                                              have hStepM := step_gotMov_unrelaxed (cfg := runCfg) (pc := base + offBv) (disp := disp) (gotAddr := pl.gotSlot d.target)
                                                (val := pl.targetBase d.target) (bs := bsL) (dst := dst) (rb := rb) (hEnv.noExtern _) (by omega) (by omega) (by rw [hBsLen]; exact hDecL) (by rw [hBsLen]; exact hGotEq)
                                              refine X86.Reaches.conseq
                                                (X86.Entails.trans (X86.sepConj_mono (X86.Entails.trans hDCtx (X86.sepConj_mono_right _ hSlot))
                                                  (X86.sepConj_mono_left _ (X86.Entails.trans hDCode (X86.sepConj_mono_left _ hCodeL)))) (by sep_perm))
                                                (fun pc1 => X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
                                                  (X86.pure_sepConj_elim_left fun hpc1 => by
                                                    rw [hpc1, hBsLen, hBs7, BitVec.add_assoc, hTargetEq]
                                                    exact X86.pure_sepConj_intro_left rfl (X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsTo (pl.gotSlot d.target) .discarded (AsmCore.leBytes64 (envCtx.symAddr d.symId)) ∗ (ctx ∗ X86.codeAt base linkedBytes ∗ X86.regsOwn (rb.writeReg64 dst (envCtx.symAddr d.symId))))) (X86.sepConj_elim_right _ _))))
                                                (X86.Reaches.frame (ctx ∗ X86.codeAt base linkedBytes) hStepM)
                                          | relaxedLea bsL disp hBsLen hDecL hTgtEq hCodeL =>
                                              rw [hdOff, hOfNatOff] at hTgtEq hCodeL
                                              have hSt := step_lea_ripRel (cfg := runCfg) (pc := base + offBv) (disp := disp) (bs := bsL) (dst := dst) (rb := rb) (hEnv.noExtern _) (by omega) (by omega) (by rw [hBsLen]; exact hDecL)
                                              have hTgt' : base + offBv + BitVec.ofNat 64 bsL.length + disp = envCtx.symAddr d.symId := by rw [hBsLen, hTgtEq, hTargetEq]
                                              rw [hTgt'] at hSt; exact hLiftCodeStep (by omega) hCodeL hSt
                                          | relaxedImm32 bsL val hBsLen hDecL hValEq hCodeL =>
                                              rw [hdOff, hOfNatOff] at hCodeL
                                              have hSt := step_gotMov_imm32 (cfg := runCfg) (pc := base + offBv) (val := val) (bs := bsL) (dst := dst) (rb := rb) (hEnv.noExtern _) (by omega) (by omega) (by rw [hBsLen]; exact hDecL)
                                              rw [hValEq, hTargetEq] at hSt; exact hLiftCodeStep (by omega) hCodeL hSt
                            | _ => cases hChk
                          | _ => cases hChk
              | abs32MovImm =>
                  simp only [hKind] at hChk
                  cases hGot : d.isGot with
                  | true => simp [hGot] at hChk
                  | false =>
                  simp only [hGot, Bool.false_eq_true, ↓reduceIte] at hChk
                  cases hDst : abs32MovImmDst? cert.atom d.insnOff d.relocOff with
                  | none => rw [hDst] at hChk; cases hChk
                  | some dst =>
                      rw [hDst] at hChk
                      cases remOps with
                      | nil => cases hChk
                      | cons op0 restOps =>
                        cases op0 with
                        | pure pop pargs =>
                          cases pop with
                          | symAddr sym offA =>
                            cases offA with
                            | negSucc _ => cases hChk
                            | ofNat k =>
                              cases k with
                              | succ _ => cases hChk
                              | zero =>
                                cases pargs with
                                | cons _ _ => cases hChk
                                | nil =>
                                  change (if (sym != d.symId) = true then false else _) = true at hChk
                                  by_cases hSymNe : (sym != d.symId) = true
                                  · simp [hSymNe] at hChk
                                  · simp only [hSymNe, Bool.false_eq_true, ↓reduceIte] at hChk
                                    have hSymEq : sym = d.symId := by cases hEq : (sym == d.symId) with | false => exact absurd (by simp [bne, hEq]) hSymNe | true => exact beq_iff_eq.mp hEq
                                    subst hSymEq; refine hSymFinish dst restOps rfl hChk ?_
                                    rcases codeAt_of_abs32MovImm hReal hLinkedBound hdChk hKind hDef hDst with ⟨bsL, imm, hBsLen, hPosL, hLe15L, _, hDecL, hImmEq, hCodeL⟩
                                    rw [hdOff, hOfNatOff] at hCodeL; rw [← hSymAddr] at hImmEq
                                    have hSt := step_mov_imm32_sym (cfg := runCfg) (pc := base + offBv) (imm := imm) (bs := bsL) (dst := dst) (rb := rb) (hEnv.noExtern _) hPosL hLe15L hDecL
                                    rw [hImmEq] at hSt; exact hLiftCodeStep (hBsLen.trans hBsLenD.symm) hCodeL hSt
                          | _ => cases hChk
                        | _ => cases hChk
              | abs32sDisp | pc32Load =>
                  have hKindOr : d.kind = .abs32sDisp ∨ d.kind = .pc32Load := by first | exact Or.inl hKind | exact Or.inr hKind
                  simp only [hKind] at hChk
                  cases hGot : d.isGot with
                  | true => simp [hGot] at hChk
                  | false =>
                  simp only [hGot, Bool.false_eq_true, ↓reduceIte] at hChk
                  cases hParse : parseDisp32MemPfx? ((cert.atom.bytes.drop d.insnOff).take (d.relocOff - d.insnOff)) (d.kind == .pc32Load) with
                  | none => simp only [hKind] at hParse; rw [hParse] at hChk; cases hChk
                  | some info =>
                      simp only [hKind] at hParse; rw [hParse] at hChk; dsimp only at hChk
                      cases hStep : stepRelocDisp32Insn? lm m rspOff? d.symId info with
                      | none => dsimp only [rspOff?, allocSz] at hStep; rw [hStep] at hChk; cases hChk
                      | some triple =>
                          rcases triple with ⟨expOps, nPush, mNext⟩
                          dsimp only [rspOff?, allocSz] at hStep; rw [hStep] at hChk; dsimp only at hChk
                          rcases codeAt_of_disp32DataRef hReal hLinkedBound hdChk hKindOr hDef (by simp only [hKind]; exact hParse) with ⟨bsL, disp, hBsLen, hPosL, hLe15L, hDecL, _, hDispEq, hCodeL⟩
                          rw [hdOff, hOfNatOff] at hDispEq hCodeL; rw [← hSymAddr] at hDispEq
                          have hDispSim : if info.ripRel then (base + offBv) + BitVec.ofNat 64 bsL.length + disp = l1Ctx.envCtx.symAddr d.symId else disp = l1Ctx.envCtx.symAddr d.symId := by
                            rw [show info.ripRel = (d.kind == .pc32Load) by simpa [hKind] using parseDisp32MemPfx?_ripRel hParse]
                            rcases hKindOr with hK | hK <;> (simp only [hK, show (X86DataRefKind.abs32sDisp == .pc32Load) = false from rfl, show (X86DataRefKind.pc32Load == .pc32Load) = true from rfl, Bool.false_eq_true, ↓reduceIte] at hDispEq ⊢; exact hDispEq)
                          exact hStripAndRun (hBsLen.trans hBsLenD.symm) hCodeL
                            (l1Step_frame_codeCtx (stepRelocDisp32Insn?_sound l1Ctx (pc := base + offBv) (disp := disp) (hEnv.noExtern _) hPosL hLe15L hDecL hDispSim hStep)) hChk
              | abs32sDispExt | pc32DispExt =>
                  have hKindOr : d.kind = .abs32sDispExt ∨ d.kind = .pc32DispExt := by first | exact Or.inl hKind | exact Or.inr hKind
                  simp only [hKind] at hChk
                  cases hGot : d.isGot with
                  | true => simp [hGot] at hChk
                  | false =>
                  simp only [hGot, Bool.false_eq_true, ↓reduceIte] at hChk
                  cases hParse : parseDisp32Ext? ((cert.atom.bytes.drop d.insnOff).take (d.relocOff - d.insnOff))
                      (if d.kind == .pc32DispExt then (cert.atom.bytes.drop (d.relocOff + 4)).take (d.nextOff - (d.relocOff + 4)) else [])
                      (d.kind == .pc32DispExt) with
                  | none => simp only [hKind] at hParse; rw [hParse] at hChk; cases hChk
                  | some info =>
                      simp only [hKind] at hParse; rw [hParse] at hChk; dsimp only at hChk
                      cases hStep : stepRelocDisp32ExtInsn? lm m rspOff? d.symId info cert.reqCpu with
                      | none => dsimp only [rspOff?, allocSz] at hStep; rw [hStep] at hChk; cases hChk
                      | some triple =>
                          rcases triple with ⟨expOps, nPush, mNext⟩
                          dsimp only [rspOff?, allocSz] at hStep; rw [hStep] at hChk; dsimp only at hChk
                          rcases codeAt_of_disp32ExtDataRef hReal hLinkedBound hdChk hKindOr hDef (by simp only [hKind]; exact hParse) with ⟨bsL, disp, hBsLen, hPosL, hLe15L, hDecL, hDispEq, hCodeL⟩
                          rw [hdOff, hOfNatOff] at hDispEq hCodeL; rw [← hSymAddr] at hDispEq
                          have hDispSim : if info.ripRel then (base + offBv) + BitVec.ofNat 64 bsL.length + disp = l1Ctx.envCtx.symAddr d.symId else disp = l1Ctx.envCtx.symAddr d.symId := by
                            rw [show info.ripRel = (d.kind == .pc32DispExt) by simpa [hKind] using parseDisp32Ext?_ripRel hParse]
                            rcases hKindOr with hK | hK <;> (simp only [hK, show (X86DataRefKind.abs32sDispExt == .pc32DispExt) = false from rfl, show (X86DataRefKind.pc32DispExt == .pc32DispExt) = true from rfl, Bool.false_eq_true, ↓reduceIte] at hDispEq ⊢; exact hDispEq)
                          exact hStripAndRun (hBsLen.trans hBsLenD.symm) hCodeL
                            (stepRelocDisp32ExtInsn?_sound l1Ctx (pc := base + offBv) (disp := disp) (hEnv.noExtern _) hPosL hLe15L hDecL hDispSim hCpuHolds hStep) hChk
              | abs32sMovMemImm =>
                  simp only [hKind] at hChk
                  cases hGot : d.isGot with
                  | true => simp [hGot] at hChk
                  | false =>
                  simp only [hGot, Bool.false_eq_true, ↓reduceIte] at hChk
                  cases hParse : parseAbs32sMovMemImm? ((cert.atom.bytes.drop d.insnOff).take (d.relocOff - d.insnOff)) with
                  | none => rw [hParse] at hChk; cases hChk
                  | some pair =>
                      rcases pair with ⟨sz, addr⟩; rw [hParse] at hChk; dsimp only at hChk
                      cases hStep : stepAbs32sMovMemImm? m rspOff? d.symId sz addr with
                      | none => dsimp only [rspOff?, allocSz] at hStep; rw [hStep] at hChk; cases hChk
                      | some p_4 =>
                          rcases p_4 with ⟨expOps, nPush, mNext⟩
                          dsimp only [rspOff?, allocSz] at hStep; rw [hStep] at hChk; dsimp only at hChk
                          rcases codeAt_of_abs32sMovMemImm hReal hLinkedBound hdChk hKind hDef hParse with ⟨bsL, imm, hBsLen, hPosL, hLe15L, hDecL, hImmEq, hCodeL⟩
                          rw [hdOff, hOfNatOff] at hCodeL; rw [← hSymAddr] at hImmEq
                          exact hStripAndRun (hBsLen.trans hBsLenD.symm) hCodeL
                            (l1Step_frame_codeCtx (stepAbs32sMovMemImm?_sound l1Ctx (pc := base + offBv) (imm := imm) (hEnv.noExtern _) hPosL hLe15L hDecL hImmEq hStep)) hChk
              | abs32sCallInd =>
                  simp only [hKind] at hChk
                  cases hHasCI : cert.hasCallInd with
                  | false => simp [hHasCI] at hChk
                  | true =>
                  cases hGot : d.isGot with
                  | true => simp [hHasCI, hGot] at hChk
                  | false =>
                  simp only [hHasCI, hGot, show (X86DataRefKind.abs32sCallInd == .pc32CallInd) = false from rfl,
                    Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hChk
                  cases hParse : parseCallIndDisp32? ((cert.atom.bytes.drop d.insnOff).take (d.relocOff - d.insnOff)) false with
                  | none => rw [hParse] at hChk; cases hChk
                  | some pair =>
                      rcases pair with ⟨base?, index?⟩
                      rw [hParse] at hChk; dsimp only at hChk
                      cases hAddr : memAddrSymOps m rspOff? d.symId base? index? with
                      | none => dsimp only [rspOff?, allocSz] at hAddr; rw [hAddr] at hChk; cases hChk
                      | some p_5 =>
                          rcases p_5 with ⟨aOps, nA⟩
                          dsimp only [rspOff?, allocSz] at hAddr; rw [hAddr] at hChk; dsimp only at hChk
                          rcases codeAt_of_callIndDataRef hReal hLinkedBound hdChk (Or.inl hKind) hDef
                              (by simp only [hKind, show (X86DataRefKind.abs32sCallInd == .pc32CallInd) = false from rfl]; exact hParse) with
                            ⟨bsL, disp, hBsLen, hPosL, hLe15L, hDecL, hDispEq, hCodeL⟩
                          simp only [hKind, show (X86DataRefKind.abs32sCallInd == .pc32CallInd) = false from rfl,
                            Bool.false_eq_true, ↓reduceIte] at hDecL hDispEq
                          rw [hdOff, hOfNatOff] at hCodeL; rw [← hSymAddr] at hDispEq
                          exact hCallIndMem
                            (hBsLen.trans hBsLenD.symm) hPosL hLe15L hHasCI hDecL hCodeL
                            (fun k => wpOps_memAddrSymOps l1Ctx (rest := [.load .w64 0]) (k := k) hag hRspGuardOf hAddr)
                            (fun s _ hRb => by
                              rw [cert_evalAddr_of_none s rfl rfl rfl, cert_eff_eq_of_ofState hRb]
                              dsimp only [addrEff]; rw [hDispEq]; cases base? <;> cases index? <;> rfl) hChk
              | pc32CallInd =>
                  simp only [hKind] at hChk
                  cases hHasCI : cert.hasCallInd with
                  | false => simp [hHasCI] at hChk
                  | true =>
                  cases hGot : d.isGot with
                  | true => simp [hHasCI, hGot] at hChk
                  | false =>
                  simp only [hHasCI, hGot, show (X86DataRefKind.pc32CallInd == .pc32CallInd) = true from rfl,
                    Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hChk
                  cases hParse : parseCallIndDisp32? ((cert.atom.bytes.drop d.insnOff).take (d.relocOff - d.insnOff)) true with
                  | none => rw [hParse] at hChk; cases hChk
                  | some p_6 =>
                      rcases p_6 with ⟨base?, index?⟩
                      rw [hParse] at hChk; dsimp only at hChk
                      rcases codeAt_of_callIndDataRef hReal hLinkedBound hdChk (Or.inr hKind) hDef
                          (by simp only [hKind, show (X86DataRefKind.pc32CallInd == .pc32CallInd) = true from rfl]; exact hParse) with
                        ⟨bsL, disp, hBsLen, hPosL, hLe15L, hDecL, hDispEq, hCodeL⟩
                      simp only [hKind, show (X86DataRefKind.pc32CallInd == .pc32CallInd) = true from rfl,
                        ↓reduceIte] at hDecL hDispEq
                      rw [hdOff, hOfNatOff] at hDispEq hCodeL; rw [← hSymAddr] at hDispEq
                      have hSym : x86V4Arch.symAddr l1Ctx.envCtx d.symId = envCtx.symAddr d.symId := rfl
                      exact hCallIndMem (eff := envCtx.symAddr d.symId)
                        (hBsLen.trans hBsLenD.symm) hPosL hLe15L hHasCI hDecL hCodeL
                        (fun k => ⟨[], rfl, by
                          change wpOps x86V4Arch l1Ctx.lm l1Ctx.envCtx l1Ctx.v4Cfg l1Ctx.ab l1Ctx.onExit
                              ([Op.pure (.symAddr d.symId 0) []] ++ [.load .w64 0]) (env ++ blockTail rb0 fs) k = _
                          simp only [List.cons_append, List.nil_append, cert_wpOps_pure_cons, CorePureOp.isDiv,
                            evalCorePureOp, hSym, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl⟩)
                        (fun s hRip _ => by
                          unfold X86.evalAddr; simp only [X86.evalEffectiveOffset, hRip, ↓reduceIte]
                          exact hDispEq) hChk
        | none =>
        rw [hDat] at hChk; dsimp only at hChk
        -- 2b. Check relocated dense switch jump-table site
        cases hSw : findSwitchSite? cert.switchSites offBv.toNat with
        | some sw =>
            rw [hSw] at hChk; dsimp only at hChk
            have hSwMem : sw ∈ cert.switchSites := List.mem_of_find?_eq_some hSw
            have hSwOff : sw.insnOff = offBv.toNat :=
              beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hSw).1
            have hSwChk : checkSwitchSite cert.atom sw = true := hSwitchesOk sw hSwMem
            rcases hEnv.switchTables sw hSwMem with ⟨hDefSw, hSlotsSw⟩
            split at hChk
            · cases hChk
            · rename_i hLenSw
              cases hParse : parseJmpIndTablePfx? ((cert.atom.bytes.drop sw.insnOff).take (sw.relocOff - sw.insnOff)) with
              | none => rw [hParse] at hChk; cases hChk
              | some idxReg =>
                  rw [hParse] at hChk
                  cases rest with
                  | cons _ _ => cases hChk
                  | nil =>
                      cases term with
                      | switch scrut arms defTgt =>
                          cases defTgt with
                          | some _ => cases hChk
                          | none =>
                              dsimp only at hChk
                              let armLocs := (arms.map fun (tgt, _) => certBlkParamLocs cert tgt).flatten
                              cases hCons : consumeUndefLocs m env.length fs armLocs remOps with
                              | none => rw [hCons] at hChk; cases hChk
                              | some p_7 =>
                                  rcases p_7 with ⟨mPre, depthPre, remAfter⟩
                                  cases remAfter with
                                  | cons _ _ => rw [hCons] at hChk; cases hChk
                                  | nil =>
                                      rw [hCons] at hChk; dsimp only at hChk
                                      rcases consumeUndefLocs_sound (lm := lm) (envCtx := envCtx)
                                        (v4Cfg := mkCallCfg tls) (ab := ab) (onExit := fun o _ => runCfg.onExit o)
                                        hag hCons with ⟨xsU, hLenU, hagPre, hPeelU⟩
                                      have hEnvULen : (xsU ++ env).length = depthPre := by
                                        rw [List.length_append, hLenU]
                                      cases hLkI : mPre.lookup (.gpr idxReg) with
                                      | none => rw [hLkI] at hChk; cases hChk
                                      | some vIdx =>
                                          rw [hLkI] at hChk
                                          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hChk
                                          rcases hChk with ⟨⟨⟨hIdxEq, hScrutLt⟩, hArmsLen⟩, hAllArms⟩
                                          subst hIdxEq
                                          have hIdxVal : envGet (xsU ++ env) vIdx = .int .w64 (rb.readReg64 idxReg) := by
                                            rw [← envGet_append_lt (by rw [hEnvULen]; exact hScrutLt)]
                                            simpa [x86LocEnv] using hagPre (.gpr idxReg) vIdx hLkI
                                          let idx := (rb.readReg64 idxReg).toNat
                                          have hAsNat : (envGet (xsU ++ env) vIdx).asNat = idx := by
                                            rw [hIdxVal]; rfl
                                          refine X86.Reaches.mono_pre
                                            (sep_mono7_r hPeelU) ?_
                                          have hSwitchWp :
                                              wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) [] (xsU ++ env)
                                                (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost (.switch vIdx arms none) env') =
                                              match arms[idx]? with
                                              | some (tgt, tgtArgs) =>
                                                  x86V4Arch.emitLeak lm (.switchArm blkId idx) ∗ phi tgt (envGetList (xsU ++ env) tgtArgs)
                                              | none => ⌜False⌝ := by obtain rfl := hErased.eq_erased; simp only [wpOps, wpTerm, hAsNat]; cases arms[idx]? <;> rfl
                                          rw [hSwitchWp]
                                          cases hArm : arms[idx]? with
                                          | none =>
                                              dsimp only
                                              refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜False⌝ ∗ (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.codeAt base linkedBytes ∗ X86.regsOwn rb ∗ X86.retSlot rsp0 retAddr ∗ frameResFor rb0 cap cert.frameSize allocSz fs))) (X86.Reaches.pure_left False.elim)
                                          | some armPair =>
                                              dsimp only
                                              rcases armPair with ⟨tgt, tgtArgs⟩
                                              have hIdxLtArms : idx < arms.length := (List.getElem?_eq_some_iff.mp hArm).1
                                              have hIdxLtOffs : idx < sw.armOffs.length := by omega
                                              have hArmElem : arms[idx]'hIdxLtArms = (tgt, tgtArgs) :=
                                                (List.getElem?_eq_some_iff.mp hArm).2
                                              have hZipMem : ((tgt, tgtArgs), sw.armOffs[idx]'hIdxLtOffs) ∈ arms.zip sw.armOffs := by
                                                refine List.mem_iff_getElem.mpr ⟨idx, by simp [List.length_zip]; omega, ?_⟩
                                                simp [List.getElem_zip, hArmElem]
                                              have hEdgeOk : checkBranchEdge cert mPre depthPre fs
                                                  (BitVec.ofNat 64 (sw.armOffs[idx]'hIdxLtOffs)) tgt tgtArgs = true :=
                                                List.all_eq_true.mp hAllArms _ hZipMem
                                              rcases codeAt_of_switchSite hReal hLinkedBound hSwChk hDefSw hParse with
                                                ⟨bsL, tblBase, _, hPosL, hLe15L, hDecL, hTblEq, hCodeL⟩
                                              rw [hSwOff, hOfNatOff] at hCodeL
                                              change X86.codeAt base linkedBytes ⊢ X86.codeAt (base + offBv) bsL at hCodeL
                                              have hSlotCtx := hSlotsSw idx hIdxLtOffs
                                              rw [← hTblEq] at hSlotCtx
                                              have hStepSw := cert_jmp_ind_table (runCfg := runCfg) (pc := base + offBv)
                                                (tblBase := tblBase) (armAddr := base + BitVec.ofNat 64 (sw.armOffs[idx]'hIdxLtOffs))
                                                (idxReg := idxReg) (bs := bsL) (ctx := ctx) (rb := rb)
                                                (hEnv.noExtern _) hPosL hLe15L hDecL hSlotCtx
                                              refine X86.Reaches.trans
                                                (X86.Reaches.mono_pre
                                                  (by
                                                    refine X86.Entails.trans (sep_dup_code4 hCodeL) ?_
                                                    refine X86.Entails.trans (by sep_perm)
                                                      (X86.sepConj_mono_right _
                                                        (X86.sepConj_elim_right (x86V4Arch.emitLeak lm (.switchArm blkId idx)) _)) :
                                                    _ ⊢ ((X86.codeAt (base + offBv) bsL ∗ ctx ∗ X86.regsOwn rb) ∗
                                                      (tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.codeAt base linkedBytes ∗
                                                        X86.retSlot rsp0 retAddr ∗ frameResFor rb0 cap cert.frameSize allocSz fs ∗
                                                        phi tgt (envGetList (xsU ++ env) tgtArgs))))
                                                  (X86.Reaches.frame _ hStepSw)) fun pc1 => ?_
                                              refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
                                              refine X86.Reaches.pure_left fun hpc1 => ?_
                                              rw [hpc1]
                                              have hEdgeR := checkBranchEdge_sound (runCfg := runCfg) (lm := lm) (tls := tls)
                                                (ctx := ctx) (pl := pl) (linkedBytes := linkedBytes) (cert := cert) (cc := cc)
                                                (rb0 := rb0) (retAddr := retAddr) (cap := cap) (post := post) (tailPost := tailPost)
                                                hagPre (by rw [hEnvULen]; exact hEdgeOk)
                                              exact X86.Reaches.mono_pre
                                                (by dsimp only [allocSz, rsp0, base, phi]; sep_perm) hEdgeR
                      | _ => cases hChk
        | none =>
        rw [hSw] at hChk; dsimp only at hChk
        -- 3. Non-relocated instruction slice
        cases hSl : checkInsnSliceFast (certRelocSpans cert.atom) offBv.toNat bs remBytes with
        | none => rw [hSl] at hChk; cases hChk
        | some remNext =>
            rw [hSl] at hChk; dsimp only at hChk
            rcases checkInsnSlice_of_fast hRem hSl with ⟨hSlOrig, hRemNextEq⟩
            subst hRemNextEq
            change (match X86.decode bs with | none => false | some (inst, dlen) => _) = true at hChk
            rcases codeAt_of_checkInsnSlice hReal hSlOrig with ⟨hPos, hLe15, hCodeBs⟩
            rw [hOfNatOff] at hCodeBs
            cases hDec : X86.decode bs with
            | none => rw [hDec] at hChk; cases hChk
            | some p_8 =>
                rcases p_8 with ⟨inst, dlen⟩
                rw [hDec] at hChk; dsimp only at hChk
                split at hChk
                · cases hChk
                · rename_i hDlen
                  have hDlenEq : dlen = bs.length := by
                    cases hEq : (dlen == bs.length)
                    · exfalso; exact hDlen (by simp [bne, hEq])
                    · exact beq_iff_eq.mp hEq
                  subst hDlenEq
                  -- Split on `classifyInsn inst` (8 exact constructors, no catch-all splitter)
                  have hActEq := classifyInsn_sound inst
                  cases hAct : classifyInsn inst with
                  | pushSave r =>
                    rw [hAct] at hChk hActEq; dsimp only at hChk hActEq; subst hActEq
                    by_cases hCond1 :
                        (fs.frameBytes == 0 && (calleeSavedIdx? r).isSome &&
                         !regInList r fs.pushed && decide (8 * fs.pushed.length + 8 ≤ cert.frameSize - certAllocaSize cert) &&
                         (m.lookup (.gpr .rsp) == some env.length) &&
                         (match calleeSavedIdx? r with
                          | some slot => m.lookup (.gpr r) == some (env.length + 2 + slot)
                          | none => false)) = true
                    · -- Branch 1: callee-saved prologue `push r`
                      simp only [hCond1, ↓reduceIte] at hChk
                      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hCond1
                      rcases hCond1 with ⟨⟨⟨⟨⟨hFb0, hCsSome⟩, _⟩, hPushLe⟩, hRspLk⟩, hSlotMatch⟩
                      cases hCs : calleeSavedIdx? r with
                      | none => simp [hCs] at hCsSome
                      | some slot =>
                          simp only [hCs, beq_iff_eq] at hSlotMatch
                          have hRspOld := cert_envAgrees_rsp_of_lk hag hRspLk
                          have hROld : rb.readReg64 r = rb0.readReg64 r := by
                            have h1 := x86EnvAgrees_lookup hag (l := .gpr r) (v := env.length + 2 + slot) hSlotMatch
                            rw [Nat.add_assoc, envGet_append_ge] at h1
                            have hSlot : envGet (blockTail rb0 fs) (2 + slot) = .int .w64 (rb0.readReg64 r) := by
                              cases r <;> simp [calleeSavedIdx?] at hCs; all_goals (subst hCs; rfl)
                            rw [hSlot] at h1; simpa [x86LocEnv] using h1.symm
                          let fs' : X86FrameState := { pushed := r :: fs.pushed, frameBytes := 0 }
                          have hTot' : fs'.totalOff = fs.totalOff + 8 := by simp [fs', X86FrameState.totalOff, hFb0]; omega
                          have hFs'Ok : frameStateOk cert fs' = true := by
                            unfold frameStateOk; by_cases h0 : certAllocaSize cert == 0
                            · have h0' : certAllocaSize cert = 0 := beq_iff_eq.mp h0
                              have hLe : fs'.totalOff ≤ cert.frameSize := by rw [hTot', X86FrameState.totalOff, hFb0, Nat.add_zero]; rw [h0', Nat.sub_zero] at hPushLe; omega
                              simp only [h0, ↓reduceIte, decide_eq_true_eq]; exact hLe
                            · simp only [h0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, fs', List.length_cons]
                              exact ⟨by change 8 * (fs.pushed.length + 1) ≤ cert.frameSize - allocSz; omega, Or.inl trivial⟩
                          rcases frameResFor_push_step (rb0 := rb0) (cap := cap) (frameSize := cert.frameSize) (allocSz := allocSz) (fs := fs) (r := r)
                            hFb0 hAllocLe (by omega) hCapBound.2 hPushLe with ⟨R, hFrSplit, hFrJoin⟩
                          have hStepPush := X86.step_push_reg64 (cfg := runCfg) (pc := base + offBv) (bs := bs) (src := r) (rb := rb) (hEnv.noExtern _) hPos hLe15 hDec
                          have hNewRspEq : rb.readReg64 .rsp - 8#64 = rsp0 - BitVec.ofNat 64 fs'.totalOff := by
                            rw [hRspOld, BitVec.sub_sub, ← BitVec.ofNat_add, hTot']
                          refine X86.Reaches.trans (X86.Reaches.mono_pre (by refine X86.Entails.trans (sep_dup_code4 hCodeBs) ?_; rw [hFrSplit, ← hNewRspEq]; sep_perm)
                            (X86.Reaches.frame _ hStepPush)) fun pc1 => X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.Reaches.pure_left fun hpc1 => ?_)
                          rw [hpc1, BitVec.add_assoc]
                          have hFrJoin' : (X86.ptsToU64 (rb.readReg64 .rsp - 8#64) .full (rb.readReg64 r) ∗ R) ⊢ frameResFor rb0 cap cert.frameSize allocSz fs' := by
                            rw [hNewRspEq, hROld]; exact hFrJoin
                          refine X86.Reaches.mono_pre ?_ (ih (offBv + BitVec.ofNat 64 bs.length) (remBytes.drop bs.length) _ fs' remOps (rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)) env hFs'Ok (envAgrees_push_saved hag hFb0 hRspOld) hRemDrop hChk)
                          exact X86.Entails.trans (by sep_perm) (sep_mono7_l hFrJoin')
                    · simp only [hCond1, Bool.false_eq_true, ↓reduceIte] at hChk
                      by_cases hCond2 :
                          (certAllocaSize cert == 0 && fs.frameBytes == 0 && (calleeSavedIdx? r).isNone &&
                           decide (fs.totalOff + 8 ≤ cert.frameSize) && (m.lookup (.gpr .rsp) == some env.length)) = true
                      · -- Branch 2: scratch alignment `push r` (`allocSz == 0`)
                        simp only [hCond2, ↓reduceIte] at hChk
                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond2
                        rcases hCond2 with ⟨⟨⟨⟨hAlloc0, hFb0⟩, _⟩, hTotLe⟩, hRspLk⟩
                        have hRspOld := cert_envAgrees_rsp_of_lk hag hRspLk
                        let fs' : X86FrameState := { fs with frameBytes := 8 }
                        have hTot' : fs'.totalOff = fs.totalOff + 8 := by simp [fs', X86FrameState.totalOff, hFb0]
                        have hFs'Ok : frameStateOk cert fs' = true := by
                          unfold frameStateOk; simp only [beq_iff_eq.mpr hAlloc0, ↓reduceIte, decide_eq_true_eq]; omega
                        have hNewRspEq : rb.readReg64 .rsp - 8#64 = rsp0 - BitVec.ofNat 64 fs'.totalOff := by
                          rw [hRspOld, BitVec.sub_sub, ← BitVec.ofNat_add, hTot']
                        have hFrSplit : frameResFor rb0 cap cert.frameSize allocSz fs ⊢
                            (X86.ptsToUninit (rb.readReg64 .rsp - 8#64) 8 ∗
                              (X86.stackBytes (rsp0 - BitVec.ofNat 64 fs'.totalOff) (cap - fs'.totalOff) ∗ savedSlotsRes rb0 rsp0 fs.pushed)) := by
                          have h0 : (allocSz == 0) = true := beq_iff_eq.mpr hAlloc0
                          simp only [frameResFor, h0, ↓reduceIte, frameRes, hFb0]
                          have hSp := X86.retSlot_push_split (rsp := rsp0 - BitVec.ofNat 64 fs.totalOff) (cap := cap - fs.totalOff) (by omega)
                          rw [show rsp0 - BitVec.ofNat 64 fs.totalOff - 8#64 = rsp0 - BitVec.ofNat 64 fs'.totalOff by rw [← hRspOld, hNewRspEq],
                              show cap - fs.totalOff - 8 = cap - fs'.totalOff by omega] at hSp
                          rw [hNewRspEq]; exact X86.Entails.trans (X86.sepConj_mono_left _ hSp) (by sep_perm)
                        have hStepPush := X86.step_push_reg64 (cfg := runCfg) (pc := base + offBv) (bs := bs) (src := r) (rb := rb) (hEnv.noExtern _) hPos hLe15 hDec
                        refine X86.Reaches.trans (X86.Reaches.mono_pre
                          (X86.Entails.trans (sep_dup_code4 hCodeBs) (X86.Entails.trans (sep_mono7_l hFrSplit) (by sep_perm)))
                          (X86.Reaches.frame _ hStepPush)) fun pc1 => X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.Reaches.pure_left fun hpc1 => ?_)
                        rw [hpc1, BitVec.add_assoc]
                        have hToUninit : X86.ptsToU64 (rb.readReg64 .rsp - 8#64) .full (rb.readReg64 r) ⊢
                            |==> X86.stackBytes (rsp0 - BitVec.ofNat 64 (8 * fs.pushed.length)) 8 := by
                          rw [X86.ptsToU64, show rb.readReg64 .rsp - 8#64 = rsp0 - BitVec.ofNat 64 (8 * fs.pushed.length) - BitVec.ofNat 64 8 by
                            rw [hNewRspEq]; simp [fs', X86FrameState.totalOff, BitVec.sub_sub, ← BitVec.ofNat_add]]
                          have hLen8 : (AsmCore.leBytes64 (rb.readReg64 r)).length = 8 := by simp [AsmCore.leBytes64]
                          have h1 := X86.ptsTo_to_uninit (rsp0 - BitVec.ofNat 64 (8 * fs.pushed.length) - BitVec.ofNat 64 8) (AsmCore.leBytes64 (rb.readReg64 r))
                          rw [hLen8] at h1; exact h1
                        refine X86.Reaches.bupd_left
                          (X86.Entails.trans (by sep_perm) (X86.Entails.trans (X86.sepConj_mono_left _ hToUninit) (X86.bupd_frame_r _ _))) ?_
                        have hFrJoin : (X86.stackBytes (rsp0 - BitVec.ofNat 64 (8 * fs.pushed.length)) 8 ∗
                            X86.stackBytes (rsp0 - BitVec.ofNat 64 fs'.totalOff) (cap - fs'.totalOff) ∗ savedSlotsRes rb0 rsp0 fs.pushed) ⊢
                            frameResFor rb0 cap cert.frameSize allocSz fs' := by
                          have h0 : (allocSz == 0) = true := beq_iff_eq.mpr hAlloc0
                          have hAddrEq : rsp0 - BitVec.ofNat 64 (8 * fs.pushed.length) - BitVec.ofNat 64 8 = rsp0 - BitVec.ofNat 64 fs'.totalOff := by
                            rw [BitVec.sub_sub, ← BitVec.ofNat_add]; simp [fs', X86FrameState.totalOff]
                          simp only [frameResFor, h0, ↓reduceIte, frameRes, X86.stackBytes, hAddrEq]; sep_perm
                        have hag' : x86EnvAgrees (((m.killVar env.length).set (.gpr .rsp) env.length).toMap)
                            (env ++ blockTail rb0 fs') (rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)) := by
                          intro l v hlk; rw [SymLocs.toMap_set] at hlk; simp only [setLocMap] at hlk
                          by_cases hRsp : l = .gpr .rsp
                          · subst hRsp; simp only [↓reduceIte, Option.some.injEq] at hlk; subst hlk
                            rw [show env.length = env.length + 0 from (Nat.add_zero _).symm, envGet_append_ge]
                            simpa [blockTail, x86LocEnv, cert_readReg64_writeReg64_self] using hNewRspEq.symm
                          · simp only [hRsp, ↓reduceIte] at hlk; rcases SymLocs.lookup_killVar_some hlk with ⟨hNe, hOrig⟩
                            rw [envGet_blockTail_change (fs := fs) (fs' := fs') hNe, hag l v hOrig, x86LocEnv_writeReg64_ne rb hRsp _]
                        refine X86.Reaches.mono_pre ?_ (ih (offBv + BitVec.ofNat 64 bs.length) (remBytes.drop bs.length) _ fs' remOps (rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)) env hFs'Ok hag' hRemDrop hChk)
                        exact X86.Entails.trans (by sep_perm) (sep_mono7_l hFrJoin)
                      · simp only [hCond2, Bool.false_eq_true, ↓reduceIte] at hChk
                        by_cases hCond3 :
                            (certAllocaSize cert > 0 && 8 * fs.pushed.length == cert.frameSize - certAllocaSize cert &&
                             decide (fs.frameBytes + 8 ≤ certAllocaSize cert) && (m.lookup (.gpr .rsp) == some env.length)) = true
                        · -- Branch 3: stack-arg / scratch-alignment `push r` inside alloca (`allocSz > 0`)
                          simp only [hCond3, ↓reduceIte] at hChk
                          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond3
                          rcases hCond3 with ⟨⟨⟨hAllocPos, hSavedEq⟩, hFbLe⟩, hRspLk⟩
                          let slotOff : Int := Int.ofNat (certAllocaSize cert - fs.frameBytes - 8)
                          have hRspOld := cert_envAgrees_rsp_of_lk hag hRspLk
                          let fs' : X86FrameState := { fs with frameBytes := fs.frameBytes + 8 }
                          have hTot' : fs'.totalOff = fs.totalOff + 8 := by simp [fs', X86FrameState.totalOff]; omega
                          have hNe0 : (allocSz == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
                          have hFs'Ok : frameStateOk cert fs' = true := by
                            unfold frameStateOk; simp only [show (certAllocaSize cert == 0) = false from hNe0,
                              Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, fs']
                            exact ⟨by omega, Or.inr ⟨by omega, hSavedEq⟩⟩
                          have hNewRspEq : rb.readReg64 .rsp - 8#64 = rsp0 - BitVec.ofNat 64 fs'.totalOff := by
                            rw [hRspOld, BitVec.sub_sub, ← BitVec.ofNat_add, hTot']
                          have hSlotAddr : ab 0 + BitVec.ofInt 64 slotOff = rb.readReg64 .rsp - 8#64 := by
                            have hAb0 : ab 0 = rsp0 - BitVec.ofNat 64 cert.frameSize := by simp [ab, hNe0, rsp0]
                            rw [hAb0, hNewRspEq]
                            change rsp0 - BitVec.ofNat 64 cert.frameSize + BitVec.ofNat 64 (allocSz - fs.frameBytes - 8) = rsp0 - BitVec.ofNat 64 fs'.totalOff
                            have hSum : fs'.totalOff + (allocSz - fs.frameBytes - 8) = cert.frameSize := by simp [fs', X86FrameState.totalOff]; omega
                            rw [← hSum, BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.sub_add_cancel]
                          -- Shared alloca-slot push step for both defined (`k=1`) and undef (`k=2`) cases
                          have hPushAllocaStep : ∀ (k : Nat) (xsPush : List Val) (restOps : List Op),
                              xsPush.length = k →
                              (wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) remOps env
                                (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env') ⊢
                                (x86V4Arch.emitLeak lm (.memWrite (rb.readReg64 .rsp - 8#64) .w64) ∗
                                  |==> (wpWritable x86IpmLogic (rb.readReg64 .rsp - 8#64) 8 ∗
                                    (X86.ptsToU64 (rb.readReg64 .rsp - 8#64) .full (rb.readReg64 r) -∗
                                      wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) restOps (xsPush ++ env)
                                        (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env'))))) →
                              checkInsnStreamAux cert lm cc (certRelocSpans cert.atom) (offBv + BitVec.ofNat 64 bs.length) (remBytes.drop bs.length)
                                (((m.killVar env.length).shift k).set (.gpr .rsp) (env.length + k))
                                (env.length + k) fs' restOps term rest = true →
                              X86.Reaches runCfg (base + offBv)
                                (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.codeAt base linkedBytes ∗ X86.regsOwn rb ∗
                                  X86.retSlot rsp0 retAddr ∗ frameResFor rb0 cap cert.frameSize allocSz fs ∗
                                  wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) remOps env
                                    (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env'))
                                (lowerExitPost cc rb0 retAddr cap cert.frameSize allocSz post tailPost) := by
                            intro k xsPush restOps hXsLen hPeel hNextChk
                            have hFrEq : frameResFor rb0 cap cert.frameSize allocSz fs = frameResFor rb0 cap cert.frameSize allocSz fs' := by
                              simp [frameResFor, hNe0, fs']
                            let kCont : X86.SepProp := X86.ptsToU64 (rb.readReg64 .rsp - 8#64) .full (rb.readReg64 r) -∗
                              wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) restOps (xsPush ++ env)
                                (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env')
                            let fBase : X86.SepProp := ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.codeAt base linkedBytes ∗
                              X86.regsOwn rb ∗ X86.retSlot rsp0 retAddr ∗ frameResFor rb0 cap cert.frameSize allocSz fs
                            refine X86.Reaches.mono_pre (sep_mono7_r (X86.Entails.trans hPeel (X86.sepConj_elim_right _ _))) ?_
                            refine X86.Reaches.bupd_left (X86.Entails.trans (by dsimp only [fBase, kCont]; sep_perm : _ ⊢ ((|==> (wpWritable x86IpmLogic (rb.readReg64 .rsp - 8#64) 8 ∗ kCont)) ∗ fBase)) (X86.bupd_frame_r _ _)) ?_
                            refine X86.Reaches.bupd_left (X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
                              (X86.Entails.trans (X86.sepConj_mono_left _ (cert_wpWritable8_to_uninit _)) (X86.bupd_frame_r _ _))) ?_
                            have hStepPush := X86.step_push_reg64 (cfg := runCfg) (pc := base + offBv) (bs := bs) (src := r) (rb := rb) (hEnv.noExtern _) hPos hLe15 hDec
                            let fPush : X86.SepProp := ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.codeAt base linkedBytes ∗ X86.retSlot rsp0 retAddr ∗ frameResFor rb0 cap cert.frameSize allocSz fs ∗ kCont
                            refine X86.Reaches.trans (X86.Reaches.mono_pre (by
                              have hDCode := X86.Entails.of_eq (X86.pers_dup (X86.codeAt base linkedBytes))
                              refine X86.Entails.trans (by dsimp only [fBase]; sep_perm : _ ⊢ (X86.codeAt base linkedBytes ∗ (X86.ptsToUninit (rb.readReg64 .rsp - 8#64) 8 ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.regsOwn rb ∗ X86.retSlot rsp0 retAddr ∗ frameResFor rb0 cap cert.frameSize allocSz fs ∗ kCont))) ?_
                              exact X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.trans hDCode (X86.sepConj_mono_left _ hCodeBs))) (by dsimp only [fPush]; sep_perm))
                              (X86.Reaches.frame fPush hStepPush)) fun pc1 => X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.Reaches.pure_left fun hpc1 => ?_)
                            rw [hpc1, BitVec.add_assoc]
                            have hag' : x86EnvAgrees ((((m.killVar env.length).shift k).set (.gpr .rsp) (env.length + k)).toMap)
                                ((xsPush ++ env) ++ blockTail rb0 fs') (rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)) := by
                              intro l v hlk; rw [SymLocs.toMap_set] at hlk; simp only [setLocMap] at hlk
                              by_cases hRsp : l = .gpr .rsp
                              · subst hRsp; simp only [↓reduceIte, Option.some.injEq] at hlk; subst hlk
                                have hL : (xsPush ++ env).length = env.length + k := by rw [List.length_append, hXsLen, Nat.add_comm]
                                rw [← hL, show (xsPush ++ env).length = (xsPush ++ env).length + 0 from (Nat.add_zero _).symm, envGet_append_ge]
                                simpa [blockTail, x86LocEnv, cert_readReg64_writeReg64_self] using hNewRspEq.symm
                              · simp only [hRsp, ↓reduceIte] at hlk; rw [SymLocs.toMap_shift] at hlk; simp only [shiftLocMap] at hlk
                                cases hOld : (m.killVar env.length).toMap l with
                                | none => rw [hOld] at hlk; cases hlk
                                | some vOld =>
                                    rw [hOld] at hlk; simp only [Option.map_some, Option.some.injEq] at hlk; subst hlk
                                    rcases SymLocs.lookup_killVar_some hOld with ⟨hNe, hOrig⟩
                                    rw [List.append_assoc, ← hXsLen, envGet_append_shift, envGet_blockTail_change (fs := fs) (fs' := fs') hNe,
                                        hag l vOld hOrig, x86LocEnv_writeReg64_ne rb hRsp _]
                            refine X86.Reaches.mono_pre ?_ (ih (offBv + BitVec.ofNat 64 bs.length) (remBytes.drop bs.length) _ fs' restOps (rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)) (xsPush ++ env) hFs'Ok hag' hRemDrop (by simpa [List.length_append, hXsLen, Nat.add_comm] using hNextChk))
                            dsimp only [fPush, kCont]; rw [hFrEq]; exact X86.Entails.trans (by sep_perm) (sep_mono7_r (X86.sepImp_mp_symm (X86.ptsToU64 (rb.readReg64 .rsp - 8#64) .full (rb.readReg64 r)) _))
                          have hPushUndefCore :
                              (match stripPrefixOps [.undef (.int .w64), .pure (.allocaAddr 0 slotOff) [], .store .w64 0 1] remOps with
                               | some restOps => checkInsnStreamAux cert lm cc (certRelocSpans cert.atom) (offBv + BitVec.ofNat 64 bs.length) (remBytes.drop bs.length)
                                   (((m.killVar env.length).shift 2).set (.gpr .rsp) (env.length + 2)) (env.length + 2) fs' restOps term rest
                               | none => false) = true →
                              X86.Reaches runCfg (base + offBv)
                                (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.codeAt base linkedBytes ∗ X86.regsOwn rb ∗
                                  X86.retSlot rsp0 retAddr ∗ frameResFor rb0 cap cert.frameSize allocSz fs ∗
                                  wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) remOps env
                                    (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env'))
                                (lowerExitPost cc rb0 retAddr cap cert.frameSize allocSz post tailPost) := by
                            intro hU; cases hStrip : stripPrefixOps [.undef (.int .w64), .pure (.allocaAddr 0 slotOff) [], .store .w64 0 1] remOps with
                            | none => rw [hStrip] at hU; cases hU
                            | some restOps =>
                                rw [hStrip] at hU; have hRemEq := stripPrefixOps_sound hStrip; subst hRemEq
                                refine hPushAllocaStep 2 [.int .w64 (rb.readReg64 .rsp - 8#64), .int .w64 (rb.readReg64 r)] restOps rfl ?_ hU
                                simp only [List.cons_append, List.nil_append, wpOps, wpOp]
                                refine X86.Entails.trans (X86.sepForall_elim _ (.int .w64 (rb.readReg64 r)))
                                  (X86.Entails.trans (X86.pure_sepConj_intro_left (φ := (Val.int .w64 (rb.readReg64 r)).ty = .int .w64) rfl X86.Entails.rfl)
                                    (X86.Entails.trans (X86.sepImp_mp_symm _ _) ?_))
                                simp only [evalCorePureOp, hSlotAddr, cert_envGet_cons_zero, cert_envGet_cons_succ, Val.as64, Val.encodeLE, X86.ptsToU64, MemW.bytes]
                                obtain rfl := hErased.eq_erased; exact X86.Entails.rfl
                          cases hLkR : m.lookup (.gpr r) with
                          | none => rw [hLkR] at hChk; exact hPushUndefCore hChk
                          | some vR =>
                              rw [hLkR] at hChk; dsimp only at hChk
                              by_cases hVLt : vR < env.length
                              · simp only [decide_eq_true hVLt, ↓reduceIte] at hChk
                                let expOps : List Op := [.pure (.allocaAddr 0 slotOff) [], .store .w64 0 (vR + 1)]
                                cases hStrip : stripPrefixOps expOps remOps with
                                | none => simp only [expOps, slotOff] at hStrip; rw [hStrip] at hChk; cases hChk
                                | some restOps =>
                                    cases hPush : nonCallOpsPushCount env.length expOps with
                                    | none => simp only [expOps, slotOff] at hStrip hPush; rw [hStrip, hPush] at hChk; cases hChk
                                    | some p =>
                                        cases p with
                                        | zero => simp only [expOps, slotOff] at hStrip hPush; rw [hStrip, hPush] at hChk; cases hChk
                                        | succ p' =>
                                            cases p' with
                                            | succ _ => simp only [expOps, slotOff] at hStrip hPush; rw [hStrip, hPush] at hChk; cases hChk
                                            | zero =>
                                                have hStrip' := hStrip; have hPush' := hPush; simp only [expOps, slotOff] at hStrip' hPush'; rw [hStrip', hPush'] at hChk
                                                have hRemEq : remOps = expOps ++ restOps := stripPrefixOps_sound hStrip; subst hRemEq
                                                have hVRVal : envGet env vR = .int .w64 (rb.readReg64 r) := by
                                                  rw [← envGet_append_lt (tail := blockTail rb0 fs) hVLt]; simpa [x86LocEnv] using hag (.gpr r) vR hLkR
                                                refine hPushAllocaStep 1 [.int .w64 (rb.readReg64 .rsp - 8#64)] restOps rfl ?_ hChk
                                                simp only [expOps, List.cons_append, List.nil_append, evalCorePureOp, hSlotAddr, wpOps, wpOp,
                                                  cert_envGet_cons_zero, cert_envGet_cons_succ, Val.as64, hVRVal, Val.encodeLE, X86.ptsToU64, MemW.bytes]
                                                obtain rfl := hErased.eq_erased; exact X86.Entails.rfl
                              · simp only [decide_eq_false hVLt, Bool.false_eq_true, ↓reduceIte] at hChk; exact hPushUndefCore hChk
                        · simp only [hCond3, Bool.false_eq_true, ↓reduceIte] at hChk
                  | popSave r =>
                    rw [hAct] at hChk hActEq; dsimp only at hChk hActEq; subst hActEq
                    cases hCs : calleeSavedIdx? r with
                    | none =>
                        simp only [hCs] at hChk
                        have hPopBase :
                            regNotRsp r = true ∧ m.lookup (.gpr .rsp) = some env.length ∧
                            (if allocSz == 0 then
                              if fs.frameBytes != 8 then false
                              else
                                checkInsnStreamAux cert lm cc (certRelocSpans cert.atom) (offBv + BitVec.ofNat 64 bs.length) (remBytes.drop bs.length)
                                  (((m.killVar env.length).kill (.gpr r)).set (.gpr .rsp) env.length)
                                  env.length { fs with frameBytes := 0 } remOps term rest
                             else if decide (8 ≤ fs.frameBytes) && (8 * fs.pushed.length == cert.frameSize - allocSz) then
                              let slotOff : Int := Int.ofNat (allocSz - fs.frameBytes)
                              let expOps : List Op := [.pure (.allocaAddr 0 slotOff) [], .load .w64 0]
                              match stripPrefixOps expOps remOps with
                              | some restOps =>
                                  checkInsnStreamAux cert lm cc (certRelocSpans cert.atom) (offBv + BitVec.ofNat 64 bs.length) (remBytes.drop bs.length)
                                    ((((m.killVar env.length).shift 2).set (.gpr r) 0).set (.gpr .rsp) (env.length + 2))
                                    (env.length + 2) { fs with frameBytes := fs.frameBytes - 8 } restOps term rest
                              | none => false
                             else false) = true := by
                          cases hP : fs.pushed <;>
                            (rw [hP] at hChk
                             split at hChk
                             · cases hChk
                             · rename_i hCF; replace hCF := Bool.eq_false_iff.mpr hCF
                               simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at hCF
                               exact ⟨hCF.1, hCF.2, by simpa [hP] using hChk⟩)
                        rcases hPopBase with ⟨hNotRsp, hRspLk, hPopBody⟩
                        have hNeRsp : r ≠ .rsp := regNotRsp_sound hNotRsp
                        have hRspOld := cert_envAgrees_rsp_of_lk hag hRspLk
                        by_cases hAlloc0 : allocSz = 0
                        · have hA0 : (allocSz == 0) = true := beq_iff_eq.mpr hAlloc0
                          simp only [hA0, ↓reduceIte] at hPopBody
                          split at hPopBody
                          · cases hPopBody
                          · rename_i hFbNe
                            have hFb8 : fs.frameBytes = 8 := by simpa [bne_eq_false_iff_eq] using Bool.eq_false_iff.mpr hFbNe
                            let fs' : X86FrameState := { fs with frameBytes := 0 }
                            have hTot : fs.totalOff = fs'.totalOff + 8 := by simp [fs', X86FrameState.totalOff, hFb8]
                            have hNewRspEq : rb.readReg64 .rsp + 8#64 = rsp0 - BitVec.ofNat 64 fs'.totalOff := by
                              rw [hRspOld, hTot, BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.sub_add_cancel]
                            have hFs'Ok : frameStateOk cert fs' = true := by
                              unfold frameStateOk; simp only [show (certAllocaSize cert == 0) = true from hA0, ↓reduceIte, decide_eq_true_eq]; omega
                            have hFrSplit : frameResFor rb0 cap cert.frameSize allocSz fs ⊢
                                (X86.ptsToUninit (rb.readReg64 .rsp) 8 ∗
                                  (X86.stackBytes (rsp0 - BitVec.ofNat 64 fs.totalOff) (cap - fs.totalOff) ∗ savedSlotsRes rb0 rsp0 fs.pushed)) := by
                              simp only [frameResFor, hA0, ↓reduceIte, frameRes, hFb8, hRspOld]; sep_perm
                            have hFrJoin : (X86.ptsToUninit (rb.readReg64 .rsp) 8 ∗
                                X86.stackBytes (rsp0 - BitVec.ofNat 64 fs.totalOff) (cap - fs.totalOff) ∗ savedSlotsRes rb0 rsp0 fs.pushed) ⊢
                                frameResFor rb0 cap cert.frameSize allocSz fs' := by
                              have hJ := X86.stackBytes_join (rsp := rsp0 - BitVec.ofNat 64 fs'.totalOff) (cap := cap - fs'.totalOff) (frame := 8) (by omega) (by omega)
                              rw [show (rsp0 - BitVec.ofNat 64 fs'.totalOff) - 8#64 = rsp0 - BitVec.ofNat 64 fs.totalOff by rw [BitVec.sub_sub, ← BitVec.ofNat_add, hTot],
                                  show cap - fs'.totalOff - 8 = cap - fs.totalOff by omega] at hJ
                              simp only [frameResFor, hA0, ↓reduceIte, frameRes, fs', X86.ptsToUninit_zero, hRspOld]
                              rw [← hJ]; sep_perm
                            have hStepPop := step_pop_scratch_reg64 (cfg := runCfg) (pc := base + offBv) (bs := bs) (dst := r) (rb := rb) (hEnv.noExtern _) hPos hLe15 hDec
                            refine X86.Reaches.trans (X86.Reaches.mono_pre
                              (X86.Entails.trans (sep_dup_code4 hCodeBs) (X86.Entails.trans (sep_mono7_l hFrSplit) (by sep_perm)))
                              (X86.Reaches.frame _ hStepPop)) fun pc1 => X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.Reaches.pure_left fun hpc1 => ?_)
                            rw [hpc1, BitVec.add_assoc]
                            refine X86.Reaches.mono_pre (X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _))) (X86.Reaches.exists_left fun vPop => ?_)
                            have hag' : x86EnvAgrees ((((m.killVar env.length).kill (.gpr r)).set (.gpr .rsp) env.length).toMap)
                                (env ++ blockTail rb0 fs') ((rb.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)).writeReg64 r vPop) := by
                              intro l v hlk; rw [SymLocs.toMap_set] at hlk; simp only [setLocMap] at hlk
                              by_cases hRspL : l = .gpr .rsp
                              · subst hRspL; simp only [↓reduceIte, Option.some.injEq] at hlk; subst hlk
                                rw [show env.length = env.length + 0 from (Nat.add_zero _).symm, envGet_append_ge,
                                    x86LocEnv_writeReg64_ne _ (r := r) (loc := .gpr .rsp) (fun he => hNeRsp (X86Loc.gpr.inj he).symm) vPop]
                                simpa [blockTail, x86LocEnv, cert_readReg64_writeReg64_self] using hNewRspEq.symm
                              · simp only [hRspL, ↓reduceIte] at hlk; rw [SymLocs.toMap_kill] at hlk; simp only [killLocMap] at hlk
                                by_cases hRL : l = .gpr r
                                · simp [hRL] at hlk
                                · simp only [hRL, ↓reduceIte] at hlk; rcases SymLocs.lookup_killVar_some hlk with ⟨hNe, hOrig⟩
                                  rw [envGet_blockTail_change (fs := fs) (fs' := fs') hNe, hag l v hOrig, x86LocEnv_writeReg64_ne _ hRL, x86LocEnv_writeReg64_ne _ hRspL]
                            refine X86.Reaches.mono_pre ?_ (ih (offBv + BitVec.ofNat 64 bs.length) (remBytes.drop bs.length) _ fs' remOps ((rb.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)).writeReg64 r vPop) env hFs'Ok hag' hRemDrop hPopBody)
                            exact X86.Entails.trans (by sep_perm) (sep_mono7_l hFrJoin)
                        · -- `allocSz > 0`: pop from alloca slot `[ab 0 + (allocSz - fs.frameBytes)]`
                          have hANe0 : (allocSz == 0) = false := beq_eq_false_iff_ne.mpr hAlloc0
                          simp only [hANe0, Bool.false_eq_true, ↓reduceIte] at hPopBody
                          split at hPopBody
                          · rename_i hCond; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond; rcases hCond with ⟨hFbGe8, hSavedEq⟩
                            let slotOff : Int := Int.ofNat (allocSz - fs.frameBytes)
                            let expOps : List Op := [.pure (.allocaAddr 0 slotOff) [], .load .w64 0]
                            cases hStrip : stripPrefixOps expOps remOps with
                            | none => dsimp only [slotOff, expOps] at hStrip; rw [hStrip] at hPopBody; cases hPopBody
                            | some restOps =>
                                dsimp only [slotOff, expOps] at hStrip; rw [hStrip] at hPopBody; dsimp only at hPopBody
                                have hOpsEq : remOps = expOps ++ restOps := stripPrefixOps_sound hStrip
                                let fs' : X86FrameState := { fs with frameBytes := fs.frameBytes - 8 }
                                have hTot : fs.totalOff = fs'.totalOff + 8 := by simp [fs', X86FrameState.totalOff]; omega
                                have hNewRspEq : rb.readReg64 .rsp + 8#64 = rsp0 - BitVec.ofNat 64 fs'.totalOff := by
                                  rw [hRspOld, hTot, BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.sub_add_cancel]
                                have hFbLeAlloc : fs.frameBytes ≤ allocSz := by
                                  unfold frameStateOk at hFsOk
                                  simp only [show (certAllocaSize cert == 0) = false from hANe0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hFsOk
                                  rcases hFsOk.2 with hZero | ⟨hLe, _⟩ <;> omega
                                have hFs'Ok : frameStateOk cert fs' = true := by
                                  unfold frameStateOk at hFsOk ⊢
                                  simp only [show (certAllocaSize cert == 0) = false from hANe0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, fs'] at hFsOk ⊢
                                  exact ⟨hFsOk.1, Or.inr ⟨by omega, hSavedEq⟩⟩
                                have hAbSlot : ab 0 + BitVec.ofInt 64 slotOff = rb.readReg64 .rsp := by
                                  have hAb0 : ab 0 = rsp0 - BitVec.ofNat 64 cert.frameSize := by dsimp only [ab]; rw [hANe0]; rfl
                                  have hSum : fs.totalOff + (allocSz - fs.frameBytes) = cert.frameSize := by simp only [X86FrameState.totalOff, hSavedEq]; omega
                                  change ab 0 + BitVec.ofNat 64 (allocSz - fs.frameBytes) = rb.readReg64 .rsp
                                  rw [hRspOld, hAb0, ← hSum, BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.sub_add_cancel]
                                have hFrEq : frameResFor rb0 cap cert.frameSize allocSz fs = frameResFor rb0 cap cert.frameSize allocSz fs' := by simp [frameResFor, hANe0, fs']
                                rw [hOpsEq]
                                have hWpUnfold : wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) (expOps ++ restOps) env
                                      (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env') ⊢
                                    (x86V4Arch.emitLeak lm (.memRead (rb.readReg64 .rsp) .w64) ∗
                                      uninitBupd x86IpmLogic
                                        ((∃ₛ (q : Dfrac) (bs0 : List (BitVec 8)), ⌜bs0.length = 8⌝ ∗ X86.ptsTo (rb.readReg64 .rsp) q bs0 ∗
                                          (X86.ptsTo (rb.readReg64 .rsp) q bs0 -∗ wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o)
                                              restOps (Val.decodeLE .w64 bs0 :: .int .w64 (rb.readReg64 .rsp) :: env)
                                              (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env'))) ∨ₛ
                                         (X86.ptsToUninit (rb.readReg64 .rsp) 8 ∗
                                          ∀ₛ bs0 : List (BitVec 8), ⌜bs0.length = 8⌝ -∗ X86.ptsTo (rb.readReg64 .rsp) .full bs0 -∗
                                            wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o)
                                              restOps (Val.decodeLE .w64 bs0 :: .int .w64 (rb.readReg64 .rsp) :: env)
                                              (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env')))) := by
                                  simp only [expOps, List.cons_append, List.nil_append, wpOps, wpOp, evalCorePureOp, hAbSlot, cert_envGet_cons_zero, Val.as64, MemW.bytes]
                                  obtain rfl := hErased.eq_erased; exact X86.Entails.rfl
                                refine X86.Reaches.mono_pre (sep_mono7_r hWpUnfold) ?_
                                refine X86.Reaches.mono_pre (by sep_perm) (reaches_peel_wpLoad (lm := lm) (addr := rb.readReg64 .rsp) (mw := .w64)
                                  (F := ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.codeAt base linkedBytes ∗ X86.regsOwn rb ∗ X86.retSlot rsp0 retAddr ∗ frameResFor rb0 cap cert.frameSize allocSz fs)
                                  (kPost := fun bs0 => wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o)
                                      restOps (Val.decodeLE .w64 bs0 :: .int .w64 (rb.readReg64 .rsp) :: env)
                                      (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env'))
                                  fun q bs0 hLen8 => ?_)
                                simp only [MemW.bytes] at hLen8
                                let vPop : BitVec 64 := AsmCore.word64OfBytesLE bs0 0
                                have hBytesEq : bs0 = AsmCore.leBytes64 vPop := cert_leBytes64_word64OfBytesLE bs0 hLen8
                                have hStepPop := X86.step_pop_reg64 (cfg := runCfg) (pc := base + offBv) (bs := bs) (dst := r) (rb := rb) (q := q) (v := vPop) (hEnv.noExtern _) hPos hLe15 hDec
                                let fPop : X86.SepProp := ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.codeAt base linkedBytes ∗ X86.retSlot rsp0 retAddr ∗ frameResFor rb0 cap cert.frameSize allocSz fs ∗
                                  (X86.ptsTo (rb.readReg64 .rsp) q bs0 -∗ wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) restOps (Val.decodeLE .w64 bs0 :: .int .w64 (rb.readReg64 .rsp) :: env) (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env'))
                                refine X86.Reaches.trans (X86.Reaches.mono_pre (by
                                    have hDCode := X86.Entails.of_eq (X86.pers_dup (X86.codeAt base linkedBytes))
                                    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.codeAt base linkedBytes ∗ (X86.ptsTo (rb.readReg64 .rsp) q bs0 ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.regsOwn rb ∗ X86.retSlot rsp0 retAddr ∗ frameResFor rb0 cap cert.frameSize allocSz fs ∗ (X86.ptsTo (rb.readReg64 .rsp) q bs0 -∗ wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) restOps (Val.decodeLE .w64 bs0 :: .int .w64 (rb.readReg64 .rsp) :: env) (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env'))))) ?_
                                    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.trans hDCode (X86.sepConj_mono_left _ hCodeBs))) ?_
                                    rw [hBytesEq]; dsimp only [fPop, X86.ptsToU64]; rw [← hBytesEq]; sep_perm) (X86.Reaches.frame fPop hStepPop))
                                  fun pc1 => X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.Reaches.pure_left fun hpc1 => ?_)
                                rw [hpc1, BitVec.add_assoc]
                                let rb' := (rb.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)).writeReg64 r vPop
                                have hag' : x86EnvAgrees (((((m.killVar env.length).shift 2).set (.gpr r) 0).set (.gpr .rsp) (env.length + 2)).toMap)
                                    ((Val.decodeLE .w64 bs0 :: .int .w64 (rb.readReg64 .rsp) :: env) ++ blockTail rb0 fs') rb' := by
                                  intro l v hlk; rw [SymLocs.toMap_set] at hlk; simp only [setLocMap] at hlk
                                  by_cases hRspL : l = .gpr .rsp
                                  · subst hRspL; simp only [↓reduceIte, Option.some.injEq] at hlk; subst hlk
                                    have hLen2 : (Val.decodeLE .w64 bs0 :: .int .w64 (rb.readReg64 .rsp) :: env).length = env.length + 2 := by simp
                                    rw [← hLen2, show (Val.decodeLE .w64 bs0 :: .int .w64 (rb.readReg64 .rsp) :: env).length = (Val.decodeLE .w64 bs0 :: .int .w64 (rb.readReg64 .rsp) :: env).length + 0 from (Nat.add_zero _).symm,
                                        envGet_append_ge, x86LocEnv_writeReg64_ne _ (r := r) (loc := .gpr .rsp) (fun he => hNeRsp (X86Loc.gpr.inj he).symm) vPop]
                                    simpa [rb', blockTail, x86LocEnv, cert_readReg64_writeReg64_self] using hNewRspEq.symm
                                  · simp only [hRspL, ↓reduceIte] at hlk; rw [SymLocs.toMap_set] at hlk; simp only [setLocMap] at hlk
                                    by_cases hRL : l = .gpr r
                                    · subst hRL; simp only [↓reduceIte, Option.some.injEq] at hlk; subst hlk
                                      simp only [List.cons_append, cert_envGet_cons_zero, Val.decodeLE, rb', x86LocEnv, cert_readReg64_writeReg64_self, vPop]
                                    · simp only [hRL, ↓reduceIte] at hlk; rw [SymLocs.toMap_shift] at hlk; simp only [shiftLocMap] at hlk
                                      cases hK : (m.killVar env.length).toMap l with
                                      | none => simp [hK] at hlk
                                      | some v0 =>
                                          simp only [hK, Option.map_some, Option.some.injEq] at hlk; subst hlk
                                          rcases SymLocs.lookup_killVar_some hK with ⟨hNe, hOrig⟩
                                          have hSkip2 : envGet (Val.decodeLE .w64 bs0 :: .int .w64 (rb.readReg64 .rsp) :: (env ++ blockTail rb0 fs')) (v0 + 2) = envGet (env ++ blockTail rb0 fs') v0 := by simp [envGet]
                                          rw [List.cons_append, List.cons_append, hSkip2, envGet_blockTail_change (fs := fs) (fs' := fs') hNe, hag l v0 hOrig, x86LocEnv_writeReg64_ne _ hRL, x86LocEnv_writeReg64_ne _ hRspL]
                                refine X86.Reaches.mono_pre ?_ (ih (offBv + BitVec.ofNat 64 bs.length) (remBytes.drop bs.length) _ fs' restOps rb' (Val.decodeLE .w64 bs0 :: .int .w64 (rb.readReg64 .rsp) :: env) hFs'Ok hag' hRemDrop (by simpa [fs', List.length_cons] using hPopBody))
                                dsimp only [fPop, X86.ptsToU64]; rw [← hBytesEq, hFrEq]; exact X86.Entails.trans (by sep_perm) (sep_mono7_r (X86.sepImp_mp_symm (X86.ptsTo (rb.readReg64 .rsp) q bs0) _))
                          · cases hPopBody
                    | some slot =>
                        cases hPushed : fs.pushed with
                        | nil => simp [hPushed, hCs] at hChk
                        | cons rTop restPushed =>
                            simp only [hPushed, hCs] at hChk; split at hChk
                            · contradiction
                            · rename_i hCondF; replace hCondF := Bool.eq_false_iff.mpr hCondF
                              simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hCondF
                              rcases hCondF with ⟨⟨hFb0, hTopEq⟩, hRspLk⟩
                              have hrEq : rTop = r := reg64_toNat_inj hTopEq; subst rTop
                              have hFsEq : fs = { pushed := r :: restPushed, frameBytes := 0 } := by cases fs; cases hPushed; cases hFb0; rfl
                              subst hFsEq
                              have hPushLe : 8 * (restPushed.length + 1) ≤ cert.frameSize - allocSz := by
                                unfold frameStateOk at hFsOk; by_cases h0 : certAllocaSize cert == 0
                                · have h0' : certAllocaSize cert = 0 := beq_iff_eq.mp h0
                                  simp only [h0, ↓reduceIte, X86FrameState.totalOff, List.length_cons] at hFsOk
                                  have hLe : 8 * (restPushed.length + 1) + 0 ≤ cert.frameSize := of_decide_eq_true hFsOk
                                  have hA0 : allocSz = 0 := h0'; omega
                                · simp only [h0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.length_cons] at hFsOk; exact hFsOk.1
                              have hRspOld : rb.readReg64 .rsp = rsp0 - BitVec.ofNat 64 (8 * (restPushed.length + 1)) := by
                                simpa [X86FrameState.totalOff] using cert_envAgrees_rsp_of_lk hag hRspLk
                              let fs' : X86FrameState := { pushed := restPushed, frameBytes := 0 }
                              have hFs'Ok : frameStateOk cert fs' = true := by
                                unfold frameStateOk; by_cases h0 : certAllocaSize cert == 0
                                · have h0' : certAllocaSize cert = 0 := beq_iff_eq.mp h0
                                  simp only [h0, ↓reduceIte, fs', X86FrameState.totalOff]; exact decide_eq_true (by have hA0 : allocSz = 0 := h0'; omega)
                                · simp only [h0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, fs', beq_self_eq_true, Bool.true_or, and_true]; change 8 * restPushed.length ≤ cert.frameSize - allocSz; omega
                              rcases frameResFor_pop_step (rb0 := rb0) (cap := cap) (frameSize := cert.frameSize) (allocSz := allocSz) (r := r) (restPushed := restPushed)
                                hAllocLe (by omega) hCapBound.2 hPushLe with ⟨R, hFrSplit, hRejoin⟩
                              have hStepPop := X86.step_pop_reg64 (cfg := runCfg) (pc := base + offBv) (bs := bs) (dst := r) (rb := rb) (q := .full) (v := rb0.readReg64 r) (hEnv.noExtern _) hPos hLe15 hDec
                              refine X86.Reaches.trans (X86.Reaches.mono_pre (by refine X86.Entails.trans (sep_dup_code4 hCodeBs) ?_; rw [hFrSplit, ← hRspOld]; sep_perm)
                                (X86.Reaches.frame _ hStepPop)) fun pc1 => X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.Reaches.pure_left fun hpc1 => ?_)
                              rw [hpc1, BitVec.add_assoc]; rw [← hRspOld] at hRejoin
                              refine X86.Reaches.bupd_left (X86.Entails.trans (by sep_perm) (X86.Entails.trans (X86.sepConj_mono_left _ hRejoin) (X86.bupd_frame_r _ _))) ?_
                              exact X86.Reaches.mono_pre (by sep_perm)
                                (ih (offBv + BitVec.ofNat 64 bs.length) (remBytes.drop bs.length) _ fs' remOps ((rb.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)).writeReg64 r (rb0.readReg64 r)) env hFs'Ok (envAgrees_pop_saved hag hCs hRspOld) hRemDrop hChk)
                  | subRsp imm =>
                    rw [hAct] at hChk hActEq; dsimp only at hChk hActEq; subst hActEq
                    let sizeOk : Bool :=
                      if allocSz == 0 then fs.frameBytes == 0 && decide (fs.totalOff + imm.toNat ≤ cert.frameSize)
                      else decide (fs.frameBytes + imm.toNat ≤ allocSz) && (8 * fs.pushed.length == cert.frameSize - allocSz)
                    change (if (!sizeOk || (m.lookup (.gpr .rsp) != some env.length)) = true
                            then false else _) = true at hChk
                    cases hCond : (!sizeOk || (m.lookup (.gpr .rsp) != some env.length)) with
                    | true => simp [hCond] at hChk
                    | false =>
                      simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hChk
                      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq,
                        Bool.not_eq_false'] at hCond
                      rcases hCond with ⟨hSizeOk, hRspLk⟩
                      have hRspOld := cert_envAgrees_rsp_of_lk hag hRspLk
                      let fs' : X86FrameState := { fs with frameBytes := fs.frameBytes + imm.toNat }
                      have hTot' : fs'.totalOff = fs.totalOff + imm.toNat := by simp [fs', X86FrameState.totalOff]; omega
                      have hImm : BitVec.ofNat 64 imm.toNat = imm := by rw [BitVec.ofNat_toNat]; simp
                      have hNewRspEq : rb.readReg64 .rsp - imm = rsp0 - BitVec.ofNat 64 fs'.totalOff := by
                        rw [hRspOld, ← hImm, BitVec.sub_sub, ← BitVec.ofNat_add, hTot']
                      have hFb0 : allocSz = 0 → fs.frameBytes = 0 := fun h0 => by
                        dsimp only [sizeOk] at hSizeOk; simp only [beq_iff_eq.mpr h0, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSizeOk; exact hSizeOk.1
                      have hTotLe0 : allocSz = 0 → fs.totalOff + imm.toNat ≤ cert.frameSize := fun h0 => by
                        dsimp only [sizeOk] at hSizeOk; simp only [beq_iff_eq.mpr h0, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSizeOk; exact hSizeOk.2
                      have hFs'Ok : frameStateOk cert fs' = true := by
                        unfold frameStateOk; by_cases h0 : certAllocaSize cert == 0
                        · simp only [h0, ↓reduceIte, decide_eq_true_eq, hTot']; exact hTotLe0 (beq_iff_eq.mp h0)
                        · dsimp only [sizeOk, allocSz] at hSizeOk
                          simp only [h0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hSizeOk
                          simp only [h0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, fs']; exact ⟨by omega, Or.inr hSizeOk⟩
                      have hFrameEq := frameResFor_subRsp_eq (rb0 := rb0) (cap := cap) (frameSize := cert.frameSize) (allocSz := allocSz) (fs := fs) (immNat := imm.toNat) hFb0 (by omega) hCapBound.2 hTotLe0
                      have hStepSub := step_rsp_addsub_imm (cfg := runCfg) (pc := base + offBv) (imm := imm) (bs := bs) (isSub := true) (rb := rb) (hEnv.noExtern _) hPos hLe15 hDec
                      simp only [↓reduceIte] at hStepSub
                      refine X86.Reaches.trans (X86.Reaches.mono_pre (X86.Entails.trans (sep_dup_code4 hCodeBs) (by sep_perm)) (X86.Reaches.frame _ hStepSub))
                        fun pc1 => X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.Reaches.pure_left fun hpc1 => ?_)
                      rw [hpc1, BitVec.add_assoc, hFrameEq]
                      exact X86.Reaches.mono_pre (by sep_perm) (ih (offBv + BitVec.ofNat 64 bs.length) (remBytes.drop bs.length) _ fs' remOps
                        ((rb.writeReg64 .rsp (rb.readReg64 .rsp - imm)).setRFlags (X86.computeSub .Q64 (rb.readReg64 .rsp) imm false rb.rflags.df).snd)
                        env hFs'Ok (envAgrees_rsp_frame hag hNewRspEq rfl) hRemDrop hChk)
                  | addRsp imm =>
                    rw [hAct] at hChk hActEq; dsimp only at hChk hActEq; subst hActEq
                    let sizeOk : Bool := if allocSz == 0 then fs.frameBytes == imm.toNat else decide (imm.toNat ≤ fs.frameBytes)
                    change (if (!sizeOk || (m.lookup (.gpr .rsp) != some env.length)) = true then false else _) = true at hChk
                    cases hCond : (!sizeOk || (m.lookup (.gpr .rsp) != some env.length)) with
                    | true => simp [hCond] at hChk
                    | false =>
                      simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hChk
                      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at hCond
                      rcases hCond with ⟨hSizeOk, hRspLk⟩
                      have hImmLeFb : imm.toNat ≤ fs.frameBytes := by
                        dsimp only [sizeOk] at hSizeOk; by_cases h0 : allocSz == 0
                        · simp only [h0, ↓reduceIte, beq_iff_eq] at hSizeOk; omega
                        · simp only [h0, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hSizeOk; exact hSizeOk
                      have hFbEq0 : allocSz = 0 → fs.frameBytes = imm.toNat := fun h0 => by
                        dsimp only [sizeOk] at hSizeOk; simp only [beq_iff_eq.mpr h0, ↓reduceIte, beq_iff_eq] at hSizeOk; exact hSizeOk
                      have hRspOld := cert_envAgrees_rsp_of_lk hag hRspLk
                      let fs' : X86FrameState := { fs with frameBytes := fs.frameBytes - imm.toNat }
                      have hTot : fs.totalOff = fs'.totalOff + imm.toNat := by simp [fs', X86FrameState.totalOff]; omega
                      have hImm : BitVec.ofNat 64 imm.toNat = imm := by rw [BitVec.ofNat_toNat]; simp
                      have hNewRspEq : rb.readReg64 .rsp + imm = rsp0 - BitVec.ofNat 64 fs'.totalOff := by
                        rw [hRspOld, hTot, BitVec.ofNat_add, ← BitVec.sub_sub, hImm, BitVec.sub_add_cancel]
                      have hFs'Ok : frameStateOk cert fs' = true := by
                        unfold frameStateOk at hFsOk ⊢; by_cases h0 : certAllocaSize cert == 0
                        · simp only [h0, ↓reduceIte, decide_eq_true_eq] at hFsOk ⊢; omega
                        · simp only [h0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, fs'] at hFsOk ⊢
                          rcases hFsOk with ⟨hPLe, hFb0 | ⟨hFLe, hPEq⟩⟩
                          · exact ⟨hPLe, Or.inl (by omega)⟩
                          · exact ⟨hPLe, Or.inr ⟨by omega, hPEq⟩⟩
                      have hFrameEq := frameResFor_addRsp_eq (rb0 := rb0) (cap := cap) (frameSize := cert.frameSize) (allocSz := allocSz) (fs := fs) (immNat := imm.toNat) hFbEq0 (by omega) hCapBound.2 (fun _ => hFsLe)
                      have hStepAdd := step_rsp_addsub_imm (cfg := runCfg) (pc := base + offBv) (imm := imm) (bs := bs) (isSub := false) (rb := rb) (hEnv.noExtern _) hPos hLe15 hDec
                      simp only [Bool.false_eq_true, ↓reduceIte] at hStepAdd
                      refine X86.Reaches.trans (X86.Reaches.mono_pre (X86.Entails.trans (sep_dup_code4 hCodeBs) (by sep_perm)) (X86.Reaches.frame _ hStepAdd))
                        fun pc1 => X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.Reaches.pure_left fun hpc1 => ?_)
                      rw [hpc1, BitVec.add_assoc, hFrameEq]
                      exact X86.Reaches.mono_pre (by sep_perm) (ih (offBv + BitVec.ofNat 64 bs.length) (remBytes.drop bs.length) _ fs' remOps
                        ((rb.writeReg64 .rsp (rb.readReg64 .rsp + imm)).setRFlags (X86.computeAdd .Q64 (rb.readReg64 .rsp) imm false rb.rflags.df).snd)
                        env hFs'Ok (envAgrees_rsp_frame hag hNewRspEq rfl) hRemDrop hChk)
                  | callInd target =>
                    rw [hAct] at hChk hActEq; dsimp only at hChk hActEq; subst hActEq
                    cases hHasCI : cert.hasCallInd with
                    | false => simp [hHasCI] at hChk
                    | true =>
                    simp only [hHasCI, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
                    cases target with
                    | reg8 _ => cases hChk
                    | reg r =>
                        cases hNotRsp : regNotRsp r with
                        | false => simp [hNotRsp] at hChk
                        | true =>
                        simp only [hNotRsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
                        cases hPeek : peekCallIndCc? remOps with
                        | none => rw [hPeek] at hChk; cases hChk
                        | some ccId =>
                            rw [hPeek] at hChk; dsimp only at hChk
                            cases hCalCc : x86CertCallConvTable.lookup ccId with
                            | none => rw [hCalCc] at hChk; cases hChk
                            | some calleeCc =>
                                rw [hCalCc] at hChk; dsimp only at hChk
                                cases hCons : consumeUndefLocs m env.length fs calleeCc.argLocs remOps with
                                | none => rw [hCons] at hChk; cases hChk
                                | some p_9 =>
                                    rcases p_9 with ⟨mPre, depthPre, remAfter⟩
                                    rw [hCons] at hChk
                                    cases remAfter with
                                    | nil => cases hChk
                                    | cons op0 restOps =>
                                        cases op0 with
                                        | callInd vTgt ccId' argVars =>
                                            let okPre : Bool :=
                                              (ccId' == ccId) &&
                                              (mPre.lookup (.gpr r) == some vTgt) &&
                                              decide (vTgt < depthPre) &&
                                              decide (fs.totalOff % 16 = 8) &&
                                              decide (fs.totalOff ≤ cert.frameSize) &&
                                              (if allocSz == 0 then true else fs.totalOff == cert.frameSize) &&
                                              mPre.preservesFrame depthPre fs &&
                                              checkLocsMatchVars mPre depthPre calleeCc.argLocs argVars &&
                                              SymLocs.locsNodup calleeCc.retLocs &&
                                              SymLocs.paramLocsValid calleeCc.retLocs fs
                                            change (if (!okPre) = true then false else _) = true at hChk
                                            cases hOkPre : okPre with
                                            | false => simp [hOkPre] at hChk
                                            | true =>
                                                simp only [hOkPre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
                                                dsimp only [okPre] at hOkPre
                                                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOkPre
                                                rcases hOkPre with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hCcEq, hLkTgt⟩, hTgtLt⟩, hMod16⟩, hTotLe⟩, hAllocTotB⟩, hPres⟩, hArgsM⟩, hRetNodup⟩, hRetValid⟩
                                                subst ccId'
                                                have hAllocTot : allocSz ≠ 0 → fs.totalOff = cert.frameSize := by
                                                  intro hne; simp only [hne, ↓reduceIte, beq_iff_eq] at hAllocTotB; exact hAllocTotB
                                                rcases consumeUndefLocs_sound (lm := lm) (envCtx := envCtx)
                                                  (v4Cfg := mkCallCfg tls) (ab := ab) (onExit := fun o _ => runCfg.onExit o)
                                                  hag hCons with ⟨xsU, hLenU, hagPre, hPeelU⟩
                                                have hEnvULen : (xsU ++ env).length = depthPre := by rw [List.length_append, hLenU]
                                                rcases SymLocs.preservesFrame_sound hagPre (by rw [hEnvULen]; exact hPres) with
                                                  ⟨hRspEq, hDfEq, hSavedEq⟩
                                                have hArgsEq : envGetList (xsU ++ env) argVars = readCallConvArgs calleeCc rb :=
                                                  checkLocsMatchVars_sound hagPre (by rw [hEnvULen]; exact hArgsM)
                                                have hTgtEq : (envGet (xsU ++ env) vTgt).as64 = rb.readReg64 r := by
                                                  have h1 : envGet (xsU ++ env) vTgt = .int .w64 (rb.readReg64 r) := by
                                                    rw [← envGet_append_lt (tail := blockTail rb0 fs) (by rw [hEnvULen]; exact hTgtLt)]
                                                    simpa [x86LocEnv] using hagPre (.gpr r) vTgt hLkTgt
                                                  rw [h1]
                                                have hNoRspArg : X86Loc.gpr .rsp ∉ calleeCc.argLocs :=
                                                  (certCallConv_invariants hCalCc).2.2.2.2
                                                have hAlignCur : X86.rspAligned16 (rb.readReg64 .rsp) := by
                                                  rw [hRspEq]; exact X86.rspAlignedEntry_sub_frame hAlign0 hMod16 (by omega)
                                                refine X86.Reaches.mono_pre (sep_mono7_r hPeelU) ?_
                                                simp only [wpOps, wpOp, hTgtEq, hArgsEq]
                                                let bodyCI : X86.SepProp := ∃ₛ spec, ⌜x86V4Arch.hasCallInd envCtx (rb.readReg64 r) ccId spec⌝ ∗ spec.pre (readCallConvArgs calleeCc rb) ∗ ∀ₛ retVals : List Val, spec.post (readCallConvArgs calleeCc rb) retVals -∗ wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) restOps (retVals.reverse ++ (xsU ++ env)) (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env')
                                                have hFrSplit := frameResFor_eq_call (rb0 := rb0) (cap := cap) (frameSize := cert.frameSize) (allocSz := allocSz) (fs := fs) hAllocTot
                                                refine X86.Reaches.bupd_left (X86.Entails.trans
                                                  (X86.sepConj_mono (X86.Entails.of_eq (X86.pers_dup ctx))
                                                    (X86.sepConj_mono (X86.Entails.of_eq (X86.pers_dup (tlsRes tls)))
                                                      (X86.sepConj_mono (X86.Entails.of_eq (@X86.pers_dup (x86V4Arch.ditInv lm) (x86V4Arch.ditInv_pers lm)))
                                                        (X86.sepConj_mono (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup (X86.codeAt base linkedBytes))) (X86.sepConj_mono_left _ hCodeBs))
                                                          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono (X86.Entails.of_eq hFrSplit)
                                                            (show _ ⊢ (|==> bodyCI) from by obtain rfl := hErased.eq_erased; exact X86.sepConj_elim_right _ _))))))))
                                                  (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.bupd_frame_l _ _)))))))
                                                    (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.bupd_frame_l _ _))))))
                                                      (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.bupd_frame_l _ _)))))
                                                        (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.bupd_frame_l _ _))))
                                                          (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.bupd_frame_l _ _)))
                                                            (X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_frame_l _ _))
                                                              (X86.bupd_frame_l _ _)))))))) ?_
                                                refine X86.Reaches.mono_pre sep_pull_exists7 ?_
                                                refine X86.Reaches.exists_left fun spec => X86.Reaches.mono_pre sep_pull_pure7_head (X86.Reaches.pure_left fun hCallInd => ?_)
                                                obtain ⟨sn, hSnLe, hCallee⟩ := hEnv.callIndSound hHasCI (rb.readReg64 r) ccId calleeCc spec hCalCc hCallInd
                                                have hRspGe8 : 8 ≤ (rb.readReg64 .rsp).toNat := cert_rspGe8_of_eq hRspEq hCapBound (by omega)
                                                have hStepCI := cert_call_ind_reg (runCfg := runCfg) (pc := base + offBv) (r := r) (bs := bs) (ctx := ctx)
                                                  (fnSpec := { cc := calleeCc, spec := spec, stackNeed := sn, lm := lm, tls := tls })
                                                  (rb := rb) (cap := cap - fs.totalOff) (hEnv.noExtern _) hPos hLe15 hDec hNoRspArg hAlignCur hRspGe8
                                                  (hDfEq.trans hDf0) (by dsimp only; omega) hCallee
                                                rw [hRspEq] at hStepCI
                                                let qCI : List Val → X86.SepProp := fun retVals => wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) restOps (retVals.reverse ++ (xsU ++ env)) (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost term env')
                                                let fCI : X86.SepProp := ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.codeAt base linkedBytes ∗ X86.retSlot rsp0 retAddr ∗ frameRestFor rb0 cert.frameSize allocSz fs ∗ ∀ₛ retVals : List Val, spec.post (readCallConvArgs calleeCc rb) retVals -∗ qCI retVals
                                                refine X86.Reaches.trans (X86.Reaches.mono_pre (by dsimp only [fCI, qCI]; sep_perm) (X86.Reaches.frame fCI hStepCI))
                                                  fun pc1 => X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.Reaches.pure_left fun hpc1 => ?_)
                                                rw [hpc1, BitVec.add_assoc]
                                                refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _))
                                                  (X86.Reaches.exists_left fun rb' => X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.Reaches.pure_left fun ⟨hRspBack, hPres'⟩ => ?_))
                                                have hSavedAll := cert_sysvPreserved_saved_gprs hCalCc hPres' fun r0 hne => by
                                                  simpa [x86LocEnv] using x86LocEnv_writeReg64_ne rb (r := .rsp) (loc := .gpr r0) (fun he => hne (X86Loc.gpr.inj he)) _
                                                have hLenPost : ((readCallConvRets calleeCc rb').reverse ++ (xsU ++ env)).length = depthPre + calleeCc.retLocs.length := by
                                                  rw [List.length_append, List.length_reverse, readCallConvRets_length, hEnvULen, Nat.add_comm]
                                                have hagPost : x86EnvAgrees (callPostLocs mPre depthPre fs calleeCc).toMap
                                                    (((readCallConvRets calleeCc rb').reverse ++ (xsU ++ env)) ++ blockTail rb0 fs) rb' := by
                                                  have := callPost_agrees hagPre hRetNodup hRetValid hRspBack (by rw [← hDfEq]; exact hPres'.df_eq)
                                                    hSavedAll (fun r0 hCs0 hNotM => (hSavedAll r0 hCs0).trans (hSavedEq r0 hCs0 hNotM))
                                                  rwa [hEnvULen] at this
                                                refine X86.Reaches.mono_pre ?_ (ih (offBv + BitVec.ofNat 64 bs.length) (remBytes.drop bs.length) _ fs restOps rb' ((readCallConvRets calleeCc rb').reverse ++ (xsU ++ env)) hFsOk hagPost hRemDrop (by rw [hLenPost]; exact hChk))
                                                dsimp only [fCI, rsp0]; rw [hFrSplit]; exact X86.Entails.trans (by sep_perm) (sep_mono7_r (cert_sep_forall_mp (P := spec.post (readCallConvArgs calleeCc rb)) (Q := qCI) (readCallConvRets calleeCc rb')))
                                        | _ => cases hChk
                    | mem addr =>
                        dsimp only at hChk
                        cases hAddr : memAddrOps m rspOff? addr with
                        | none =>
                            dsimp only [rspOff?] at hAddr; rw [hAddr] at hChk; cases hChk
                        | some p_10 =>
                            rcases p_10 with ⟨aOps, nA⟩
                            dsimp only [rspOff?] at hAddr; rw [hAddr] at hChk; dsimp only at hChk
                            obtain ⟨hSeg, hRip, hA32, _, _, _⟩ :=
                              wpOps_memAddrOps l1Ctx (rest := [.load .w64 0]) (k := fun _ => X86.emp) hag hRspGuardOf hAddr
                            have hEffS : ∀ s : X86.State, s.rip = base + offBv → X86Regs.ofState s = rb →
                                X86.evalAddr s addr bs.length = addrEff rb addr := fun s _ hRb => by
                              rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
                            exact hCallIndMem rfl hPos hLe15 hHasCI hDec hCodeBs
                              (fun k => by
                                obtain ⟨_, _, _, xsA', hLen', hWp⟩ := wpOps_memAddrOps l1Ctx (rest := [.load .w64 0]) (k := k) hag hRspGuardOf hAddr
                                exact ⟨xsA', hLen', hWp⟩) hEffS hChk
                  | ret0 =>
                    rw [hAct] at hChk hActEq; dsimp only at hChk hActEq; subst hActEq
                    cases rest with
                    | cons _ _ => simp at hChk
                    | nil =>
                        cases term with
                        | ret retVars =>
                            cases hCons : consumeUndefLocs m env.length fs cc.retLocs remOps with
                            | none => simp [hCons] at hChk
                            | some p_11 =>
                                rcases p_11 with ⟨mPre, depthPre, remAfter⟩
                                cases remAfter with
                                | cons _ _ => simp [hCons] at hChk
                                | nil =>
                                    simp only [hCons, Bool.and_eq_true, beq_iff_eq] at hChk
                                    rcases hChk with ⟨⟨⟨⟨hBsC3, hPushNil⟩, hFb0⟩, hPres⟩, hRetM⟩
                                    subst hBsC3
                                    have hFsEmpty : fs = {} := by
                                      cases fs with
                                      | mk ps fb =>
                                          simp only [List.isEmpty_iff] at hPushNil; dsimp only at hFb0
                                          simp only [hPushNil, hFb0]
                                    subst hFsEmpty
                                    rcases consumeUndefLocs_sound (lm := lm) (envCtx := envCtx)
                                      (v4Cfg := mkCallCfg tls) (ab := ab) (onExit := fun o _ => runCfg.onExit o)
                                      hag hCons with ⟨xsU, hLenU, hagPre, hPeelU⟩
                                    have hEnvULen : (xsU ++ env).length = depthPre := by
                                      rw [List.length_append, hLenU]
                                    rcases SymLocs.preservesFrame_sound hagPre (by rw [hEnvULen]; exact hPres) with
                                      ⟨hRspEq, hDfEq, hSavedEq⟩
                                    have hRsp0 : rb.readReg64 .rsp = rsp0 := by
                                      simpa [X86FrameState.totalOff, rsp0] using hRspEq
                                    have hRetsEq : envGetList (xsU ++ env) retVars = readCallConvRets cc rb :=
                                      checkLocsMatchVars_sound hagPre (by rw [hEnvULen]; exact hRetM)
                                    have hStepRet := X86.step_ret (cfg := runCfg) (pc := base + offBv) (retAddr := retAddr) (rb := rb) (q := .full) (hEnv.noExtern _)
                                    refine X86.Reaches.mono_pre (sep_mono7_r hPeelU) ?_
                                    simp only [wpOps, wpTerm, hRetsEq]
                                    refine X86.Reaches.mono_pre (P' := (X86.codeAt (base + offBv) [0xc3#8] ∗ X86.regsOwn rb ∗ X86.ptsTo (rb.readReg64 .rsp) .full (AsmCore.leBytes64 retAddr)) ∗ (frameResFor rb0 cap cert.frameSize allocSz {} ∗ post (readCallConvRets cc rb))) (by
                                      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hCodeBs)))) ?_
                                      unfold X86.retSlot; dsimp only [rsp0] at hRsp0 ⊢; rw [← hRsp0]
                                      exact X86.Entails.trans (by sep_perm : _ ⊢ ((X86.codeAt (base + offBv) [0xc3#8] ∗ X86.regsOwn rb ∗ X86.ptsTo (rb.readReg64 .rsp) .full (AsmCore.leBytes64 retAddr)) ∗ ((ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm) ∗ (frameResFor rb0 cap cert.frameSize allocSz {} ∗ post (readCallConvRets cc rb)))))
                                        (X86.sepConj_mono_right _ (X86.sepConj_elim_right (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm) _))) ?_
                                    refine X86.Reaches.mono_post (fun pc' => ?_) (X86.Reaches.frame (frameResFor rb0 cap cert.frameSize allocSz {} ∗ post (readCallConvRets cc rb)) hStepRet)
                                    let rb' := rb.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)
                                    have hPresFinal : SysvPreserved cc rb0 rb' :=
                                      sysvPreserved_of_frame hCc (by simpa [rb', cert_readReg64_writeReg64_self] using congrArg (· + 8#64) hRsp0) hDfEq fun r hCs => by
                                        have hNe : r ≠ .rsp := by intro he; subst he; simp [calleeSavedIdx?] at hCs
                                        exact Eq.trans (by simpa [rb', x86LocEnv] using x86LocEnv_writeReg64_ne rb (r := .rsp) (loc := .gpr r) (fun he => hNe (X86Loc.gpr.inj he)) _) (hSavedEq r hCs (by simp))
                                    have hRets' : readCallConvRets cc rb' = readCallConvRets cc rb := readCallConvRets_writeRsp rb _ hRetNoRsp
                                    unfold lowerExitPost X86.retSlot; dsimp only [rsp0] at hRsp0 ⊢; rw [show rb.writeReg64 .rsp (rb.readReg64 .rsp + 8#64) = rb' from rfl, hRsp0]
                                    refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜pc' = retAddr⌝ ∗ (X86.regsOwn rb' ∗ X86.ptsTo (rb0.readReg64 .rsp) .full (AsmCore.leBytes64 retAddr) ∗ (frameResFor rb0 cap cert.frameSize allocSz {} ∗ post (readCallConvRets cc rb)))))
                                      (X86.sepConj_mono_right _ (X86.Entails.trans (X86.pure_sepConj_intro_left hPresFinal (by rw [← hRets']; exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepOr_intro_left _ (X86.stackBytes (rb0.readReg64 .rsp) cap ∗ tailPost (readCallConvRets cc rb')))))) (X86.sepExists_intro (fun rb' : X86Regs => ⌜SysvPreserved cc rb0 rb'⌝ ∗ X86.regsOwn rb' ∗ X86.ptsTo (rb0.readReg64 .rsp) .full (AsmCore.leBytes64 retAddr) ∗ ((frameResFor rb0 cap cert.frameSize allocSz {} ∗ post (readCallConvRets cc rb')) ∨ₛ (X86.stackBytes (rb0.readReg64 .rsp) cap ∗ tailPost (readCallConvRets cc rb')))) rb')))
                        | _ => simp at hChk
                  | jmpRel disp =>
                    rw [hAct] at hChk hActEq; dsimp only at hChk hActEq; subst hActEq
                    cases rest with
                    | cons _ _ => simp at hChk
                    | nil =>
                        cases term with
                        | br tgt tgtArgs =>
                            dsimp only at hChk
                            cases hCons : consumeUndefLocs m env.length fs (certBlkParamLocs cert tgt) remOps with
                            | none => simp [hCons] at hChk
                            | some p_12 =>
                                rcases p_12 with ⟨mPre, depthPre, remAfter⟩
                                cases remAfter with
                                | cons _ _ => simp [hCons] at hChk
                                | nil =>
                                    rw [hCons] at hChk; dsimp only at hChk
                                    rcases consumeUndefLocs_sound (lm := lm) (envCtx := envCtx) (v4Cfg := mkCallCfg tls) (ab := ab) (onExit := fun o _ => runCfg.onExit o) hag hCons with ⟨xsU, hLenU, hagPre, hPeelU⟩
                                    have hStepJmp := X86.reaches_step_pure_det (cfg := runCfg) (pc := base + offBv) (bs := bs) (rb := rb) (rb' := rb) (nextPc := base + offBv + BitVec.ofNat 64 bs.length + disp)
                                      (hEnv.noExtern _) hPos hLe15 hDec (fun s hRun hRip hRb => by (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.EvalResult.pure, hRip, hRun, ← hRb, X86Regs.ofState, X86.CpuState.setRip]))
                                    let fJmp : X86.SepProp := ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.codeAt base linkedBytes ∗ X86.retSlot rsp0 retAddr ∗ frameResFor rb0 cap cert.frameSize allocSz fs ∗
                                      wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) [] (xsU ++ env) (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost (.br tgt tgtArgs) env')
                                    refine X86.Reaches.trans (X86.Reaches.mono_pre (X86.Entails.trans (sep_mono7_r hPeelU) (X86.Entails.trans (sep_dup_code4 hCodeBs) (by dsimp only [fJmp]; sep_perm))) (X86.Reaches.frame fJmp hStepJmp)) fun pc1 =>
                                      X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.Reaches.pure_left fun hpc1 => ?_)
                                    rw [show pc1 = base + (offBv + BitVec.ofNat 64 bs.length + disp) by rw [hpc1]; bv_omega]; dsimp only [fJmp]; simp only [wpOps, wpTerm]
                                    exact X86.Reaches.mono_pre (by dsimp only [allocSz, rsp0, base, phi]; sep_perm) (checkBranchEdge_sound (runCfg := runCfg) (lm := lm) (tls := tls) (ctx := ctx) (pl := pl) (linkedBytes := linkedBytes) (cc := cc) (retAddr := retAddr) (cap := cap) (post := post) (tailPost := tailPost) (tgt := tgt) (tgtArgs := tgtArgs) hagPre (by rw [List.length_append, hLenU]; exact hChk))
                        | _ => simp at hChk
                  | jccRel cond disp =>
                    rw [hAct] at hChk hActEq; dsimp only at hChk hActEq; subst hActEq
                    cases rest with
                    | cons _ _ => simp at hChk
                    | nil =>
                        cases term with
                        | condBr condVar thenBlk thenArgs elseBlk elseArgs =>
                            by_cases hFl : (!condFlagsOkBool cond m) = true
                            · simp [hFl] at hChk
                            · simp only [hFl, Bool.false_eq_true, ↓reduceIte] at hChk
                              have hFlags : condFlagsOk cond m.toMap := condFlagsOkBool_sound (by cases h : condFlagsOkBool cond m with | false => exact absurd (by simp [h]) hFl | true => rfl)
                              let c := condCodeEval cond m.toMap
                              cases hStrip : stripPrefixOps c.1 remOps with | none => simp [c, hStrip] at hChk | some remAfter =>
                              cases hPush : nonCallOpsPushCount env.length c.1 with | none => simp [c, hStrip, hPush] at hChk | some p =>
                              simp only [c, hStrip, hPush] at hChk
                              by_cases hPBad : (p != c.1.length) = true
                              · rw [hPBad] at hChk; cases hChk
                              · have hPF : (p != c.1.length) = false := Bool.eq_false_iff.mpr hPBad
                                dsimp only [c] at hPF; simp only [hPF, Bool.false_eq_true, ↓reduceIte] at hChk
                                have hPEq : p = c.1.length := by cases hEq : (p == c.1.length) with | false => exact absurd (by simp [bne, hEq]) hPBad | true => exact beq_iff_eq.mp hEq
                                subst hPEq
                                let edgeLocs := certBlkParamLocs cert thenBlk ++ certBlkParamLocs cert elseBlk
                                cases hCons : consumeUndefLocs (m.shift c.1.length) (env.length + c.1.length) fs edgeLocs remAfter with
                                | none => rw [hCons] at hChk; cases hChk
                                | some p_13 =>
                                    rcases p_13 with ⟨mPre, depthPre, remTail⟩
                                    cases remTail with
                                    | cons _ _ => rw [hCons] at hChk; cases hChk
                                    | nil =>
                                        rw [hCons] at hChk; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hChk
                                        rcases hChk with ⟨⟨⟨hCondEq, hCondLt⟩, hThenChk⟩, hElseChk⟩; subst hCondEq
                                        have hOpsEq : remOps = c.1 ++ remAfter := stripPrefixOps_sound hStrip; subst hOpsEq
                                        have hWpSplit := cert_wpOps_append l1Ctx c.1 remAfter env (fun env' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost (.condBr (c.2 + (depthPre - (env.length + c.1.length))) thenBlk thenArgs elseBlk elseArgs) env')
                                        dsimp only [l1Ctx] at hWpSplit; rw [hWpSplit]
                                        have hLiftTail := wpOps_append_tail lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) c.1 env (blockTail rb0 fs) c.1.length
                                          (fun env' => wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) remAfter env' (fun env'' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost (.condBr (c.2 + (depthPre - (env.length + c.1.length))) thenBlk thenArgs elseBlk elseArgs) env'')) hPush
                                        have hJcc := l1_rule_jcc_rel_branch_aux l1Ctx (pc := base + offBv) cond disp hPos hLe15 (hEnv.noExtern _) hDec hFlags
                                        let kJcc : List Val → X86.SepProp := fun env1T => ∃ₛ xs : List Val, ⌜xs.length = c.1.length ∧ env1T = xs ++ env ++ blockTail rb0 fs⌝ ∗
                                          wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) remAfter (xs ++ env) (fun env'' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost (.condBr (c.2 + (depthPre - (env.length + c.1.length))) thenBlk thenArgs elseBlk elseArgs) env'')
                                        let fJcc : X86.SepProp := ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.codeAt base linkedBytes ∗ X86.retSlot rsp0 retAddr ∗ frameResFor rb0 cap cert.frameSize allocSz fs
                                        refine X86.Reaches.trans (X86.Reaches.mono_pre (by
                                            have hDCode := X86.Entails.of_eq (X86.pers_dup (X86.codeAt base linkedBytes))
                                            have hDDit : x86V4Arch.ditInv lm ⊢ (x86V4Arch.ditInv lm ∗ x86V4Arch.ditInv lm) := X86.Entails.of_eq (@X86.pers_dup (x86V4Arch.ditInv lm) (x86V4Arch.ditInv_pers lm))
                                            refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono hDDit (X86.sepConj_mono (X86.Entails.trans hDCode (X86.sepConj_mono_left _ hCodeBs)) (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hLiftTail))))))) ?_
                                            unfold x86EnvMatch; exact X86.Entails.trans (by dsimp only [fJcc, kJcc]; sep_perm : _ ⊢ ((X86.codeAt (base + offBv) bs ∗ ((X86.regsOwn rb ∗ x86V4Arch.ditInv lm) ∗ wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) c.1 (env ++ blockTail rb0 fs) kJcc)) ∗ fJcc)) (X86.sepConj_mono_left fJcc (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left hag X86.Entails.rfl)))))
                                          (X86.Reaches.frame fJcc (hJcc rb (env ++ blockTail rb0 fs) kJcc trivial))) fun pc1 => ?_
                                        refine X86.Reaches.mono_pre (X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.sepConj_elim_right (X86.codeAt (base + offBv) bs) _)) ?_
                                        refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) (X86.Reaches.exists_left fun rb' => ?_)
                                        refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) (X86.Reaches.exists_left fun env1T => ?_)
                                        refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.Reaches.pure_left fun ⟨hpc1, hBoolT, _⟩ => ?_)
                                        refine X86.Reaches.mono_pre (by dsimp only [kJcc]; exact X86.Entails.trans (by sep_perm : _ ⊢ ((∃ₛ xs : List Val, ⌜xs.length = c.1.length ∧ env1T = xs ++ env ++ blockTail rb0 fs⌝ ∗ wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) remAfter (xs ++ env) (fun env'' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost (.condBr (c.2 + (depthPre - (env.length + c.1.length))) thenBlk thenArgs elseBlk elseArgs) env'')) ∗ (x86EnvMatch x86V4Arch lm (shiftLocMap c.1.length m.toMap) env1T rb' ∗ fJcc))) (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _))) ?_
                                        refine X86.Reaches.exists_left fun xs => X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.Reaches.pure_left fun ⟨hXsLen, hEnv1Eq⟩ => ?_)
                                        subst hEnv1Eq; have hLenXs : (xs ++ env).length = env.length + c.1.length := by rw [List.length_append, hXsLen, Nat.add_comm]
                                        refine X86.Reaches.mono_pre (by unfold x86EnvMatch; dsimp only [fJcc]; exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜x86EnvAgrees (shiftLocMap c.1.length m.toMap) (xs ++ env ++ blockTail rb0 fs) rb'⌝ ∗ (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.codeAt base linkedBytes ∗ X86.regsOwn rb' ∗ X86.retSlot rsp0 retAddr ∗ frameResFor rb0 cap cert.frameSize allocSz fs ∗ (x86V4Arch.ditInv lm ∗ wpOps x86V4Arch lm envCtx (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) remAfter (xs ++ env) (fun env'' => wpTerm x86V4Arch lm envCtx blkId phi post tailPost (.condBr (c.2 + (depthPre - (env.length + c.1.length))) thenBlk thenArgs elseBlk elseArgs) env''))))) (X86.sepConj_mono_right _ (sep_mono7_r (X86.sepConj_elim_right (x86V4Arch.ditInv lm) _)))) (X86.Reaches.pure_left fun hag1 => ?_)
                                        rw [← SymLocs.toMap_shift] at hag1
                                        rcases consumeUndefLocs_sound (lm := lm) (envCtx := envCtx) (v4Cfg := mkCallCfg tls) (ab := ab) (onExit := fun o _ => runCfg.onExit o) (rb0 := rb0) (rb := rb') hag1 (by rw [hLenXs]; exact hCons) with ⟨xsU, hLenU, hagPre, hPeelU⟩
                                        have hEnvULen : (xsU ++ (xs ++ env)).length = depthPre := by rw [List.length_append, hLenU]
                                        have hULenEq : xsU.length = depthPre - (env.length + c.1.length) := by omega
                                        have hC2Lt : c.2 < (xs ++ env).length := Nat.lt_of_add_lt_add_right (by rw [Nat.add_comm (xs ++ env).length xsU.length, hLenU, hULenEq]; exact hCondLt)
                                        have hBoolU : (envGet (xsU ++ (xs ++ env)) (c.2 + (depthPre - (env.length + c.1.length)))).asBool = X86.evalCond cond rb.rflags := by rw [← hULenEq, envGet_append_shift, ← envGet_append_lt hC2Lt]; exact hBoolT
                                        have hTermStep := l1Term_condBr (A := x86V4Arch) rfl lm envCtx blkId phi post tailPost (c.2 + (depthPre - (env.length + c.1.length))) thenBlk thenArgs elseBlk elseArgs (xsU ++ (xs ++ env))
                                        rw [hBoolU] at hTermStep
                                        refine X86.Reaches.mono_pre (sep_mono7_r (X86.Entails.trans hPeelU (by simpa [wpOps] using hTermStep))) ?_
                                        cases hTaken : X86.evalCond cond rb.rflags
                                        · simp only [hTaken, Bool.false_eq_true, ↓reduceIte] at hpc1 ⊢; rw [hpc1, BitVec.add_assoc]; exact checkBranchEdge_sound hagPre (by rw [hEnvULen]; exact hElseChk)
                                        · simp only [hTaken, ↓reduceIte] at hpc1 ⊢; rw [show pc1 = base + (offBv + BitVec.ofNat 64 bs.length + disp) by rw [hpc1]; bv_omega]; exact checkBranchEdge_sound hagPre (by rw [hEnvULen]; exact hThenChk)
                        | _ => simp at hChk
                  | normal other =>
                    rw [hAct] at hChk hActEq; dsimp only at hChk hActEq; subst hActEq
                    change (match stepNormalInsn? lm m env.length inst rspOff? cert.reqCpu with | none => false | some (expOps, nPush, mNext) => match stripPrefixOps expOps remOps, nonCallOpsPushCount env.length expOps with | some restOps, some p => if p != nPush then false else checkInsnStreamAux cert lm cc (certRelocSpans cert.atom) (offBv + BitVec.ofNat 64 bs.length) (remBytes.drop bs.length) mNext (env.length + nPush) fs restOps term rest | _, _ => false) = true at hChk
                    cases hStep : stepNormalInsn? lm m env.length inst rspOff? cert.reqCpu with | none => rw [hStep] at hChk; cases hChk | some triple =>
                    rcases triple with ⟨expOps, nPush, mNext⟩; rw [hStep] at hChk; dsimp only at hChk
                    cases hStrip : stripPrefixOps expOps remOps with | none => simp [hStrip] at hChk | some restOps =>
                    cases hPush : nonCallOpsPushCount env.length expOps with | none => simp [hStrip, hPush] at hChk | some p =>
                    simp only [hStrip, hPush] at hChk; by_cases hpNe : (p != nPush) = true
                    · simp [hpNe] at hChk
                    · simp only [hpNe, Bool.false_eq_true, ↓reduceIte] at hChk
                      have hpEq : p = nPush := by cases hEq : (p == nPush) with | false => exact absurd (by simp [bne, hEq]) hpNe | true => exact beq_iff_eq.mp hEq
                      subst hpEq; exact hRunStepSim (stripPrefixOps_sound hStrip) rfl hCodeBs hPush (stepNormalInsn?_sound l1Ctx (pc := base + offBv) (hEnv.noExtern _) hPos hLe15 hDec hCpuHolds hStep) hChk
where
  l1_rule_jcc_rel_branch_aux (l1Ctx : X86L1Ctx x86V4Arch) (cond : CondCode) (disp : BitVec 64)
      {pc : BitVec 64} {bs : List (BitVec 8)} {locMap : X86LocMap}
      (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
      (hext : l1Ctx.runCfg.prog.externAt? pc = none)
      (hdec : X86.decode bs = some (.jccRel cond disp, bs.length))
      (hFlags : condFlagsOk cond locMap) :
      let c := condCodeEval cond locMap
      ∀ (rb : X86Regs) (env : List Val) (k : List Val → X86.SepProp), True →
        X86.Reaches l1Ctx.runCfg pc (X86.codeAt pc bs ∗ x86EnvMatch x86V4Arch l1Ctx.lm locMap env rb ∗
          wpOps x86V4Arch l1Ctx.lm l1Ctx.envCtx l1Ctx.v4Cfg l1Ctx.ab l1Ctx.onExit c.1 env k)
        (fun pc' => X86.codeAt pc bs ∗ ∃ₛ rb' : X86Regs, ∃ₛ env' : List Val,
          ⌜pc' = (if X86.evalCond cond rb.rflags then pc + BitVec.ofNat 64 bs.length + disp
                  else pc + BitVec.ofNat 64 bs.length) ∧
            (envGet env' c.2).asBool = X86.evalCond cond rb.rflags ∧
            X86.evalCond cond rb'.rflags = X86.evalCond cond rb.rflags⌝ ∗
          x86EnvMatch x86V4Arch l1Ctx.lm (shiftLocMap c.1.length locMap) env' rb' ∗ k env') := by
    intro c rb env k _
    cases hEv : X86.evalCond cond rb.rflags
    · simpa [hEv] using l1_rule_jcc_rel_not_taken l1Ctx hext hpos hle15 hdec hFlags rb env k hEv
    · simpa [hEv] using l1_rule_jcc_rel_taken l1Ctx hext hpos hle15 hdec hFlags rb env k hEv

private theorem x86L1LowerCert_of_shards_core_sp
    {runCfg : X86.RunCfg} {lm : LeakModel} [hErased : IsErasedLeakModel lm]
    {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : (AllocaId → BitVec 64) → ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    {cert : X86AtomCert} {cc : CallConv X86Loc}
    {tailWrap : (AllocaId → BitVec 64) → (List Val → X86.SepProp) → List Val → X86.SepProp}
    (hCc : x86CertCallConvTable.lookup cert.ccId = some cc)
    (hHdr : checkX86AtomCertHeaderTailAlloca cert lm = true)
    (hBlocks : L0L1BlocksOk (x86AtomCheckData cert lm) cert.machCfg cert.l1Fn)
    (hTailWrap : ∀ ab tailPost rets, tailWrap ab tailPost rets ⊢ |==> tailPost rets)
    (hEnvOf : ∀ (rb0 : X86Regs),
      let allocSz := certAllocaSize cert
      let ab : AllocaId → BitVec 64 :=
        if allocSz == 0 then fun _ => 0#64
        else fun _ => rb0.readReg64 .rsp - BitVec.ofNat 64 cert.frameSize
      cert.abPred ab →
      X86StreamEnvOk runCfg lm tls ctx pl (envCtx ab) calleeStack ab cert) :
    ∀ (rb0 : X86Regs) (retAddr : BitVec 64) (cap : Nat)
      (post tailPost : List Val → X86.SepProp),
      X86.rspAlignedEntry (rb0.readReg64 .rsp) →
      rb0.rflags.df = false →
      cert.stackNeed ≤ cap →
      let ab : AllocaId → BitVec 64 :=
        if cert.l1Fn.allocas.isEmpty then fun _ => 0#64
        else fun _ => rb0.readReg64 .rsp - BitVec.ofNat 64 cert.frameSize
      X86.Reaches runCfg (pl.atomAddr cert.atom.id)
        (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗
          X86.regsOwn rb0 ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb0.readReg64 .rsp) cap ∗
          (⌜cert.abPred ab⌝ -∗ midAllocaRes x86V4Arch.logic cert.l1Fn.allocas ab -∗
            uninitBupd x86V4Arch.logic
              (wpFnTerm x86V4Arch lm (envCtx ab) (mkCallCfg tls) cert.l1Fn ab
                (fun rets => |==> (midAllocaRes x86V4Arch.logic cert.l1Fn.allocas ab ∗ post rets))
                (tailWrap ab tailPost)
                (fun o _ => runCfg.onExit o) (readCallConvArgs cc rb0))))
        (fun pc' =>
          ⌜pc' = retAddr⌝ ∗
          ∃ₛ rb' : X86Regs,
            ⌜SysvPreserved cc rb0 rb'⌝ ∗
            X86.regsOwn rb' ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
            X86.stackBytes (rb0.readReg64 .rsp) cap ∗
            (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) := by
  intro rb0 retAddr cap post tailPost hAlign0 hDf0 hCapGe
  let allocSz := certAllocaSize cert
  have h16 : (16 : Nat) ∣ 2 ^ 64 := by decide
  have hHdrParts : cert.machCfg.entry = cert.l1Fn.entry ∧
      cert.machCfg.blocks.length = cert.l1Fn.blocks.length ∧
      cert.frameSize ≤ cert.stackNeed ∧
      (match cert.l1Fn.allocas with
       | [] => True
       | [d] => 0 < d.size ∧ d.size ≤ cert.frameSize
       | _ => False) := by
    simp only [checkX86AtomCertHeaderTailAlloca, hCc, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hHdr
    have hA : match cert.l1Fn.allocas with
        | [] => True
        | [d] => 0 < d.size ∧ d.size ≤ cert.frameSize
        | _ => False := by
      have hRaw := hHdr.1.1.1.1.1.1.1.2
      cases hList : cert.l1Fn.allocas with
      | nil => trivial
      | cons d rest =>
          cases rest with
          | nil => rw [hList] at hRaw; simp only [Bool.and_eq_true, decide_eq_true_eq] at hRaw; exact ⟨hRaw.1.1, hRaw.1.2⟩
          | cons _ _ => rw [hList] at hRaw; cases hRaw
    exact ⟨hHdr.1.1.1.1.1.1.1.1.1.1.2, hHdr.1.1.1.1.1.1.1.1.1.2,
           by have h := hHdr.1.1.1.1.1.1.1.1.2; split at h <;> omega, hA⟩
  rcases hHdrParts with ⟨hEntryEq, hLenEq, hFrameLeStack, hAllocOk⟩
  have hEmptyEq : cert.l1Fn.allocas.isEmpty = (allocSz == 0) := by
    cases hList : cert.l1Fn.allocas with
    | nil => simp [allocSz, certAllocaSize, hList]
    | cons d rest =>
        cases rest with
        | nil =>
            rw [hList] at hAllocOk; simp [allocSz, certAllocaSize, hList, beq_eq_false_iff_ne.mpr (by omega : d.size ≠ 0)]
        | cons _ _ => rw [hList] at hAllocOk; cases hAllocOk
  rw [hEmptyEq]
  by_cases hAb0Zero :
      allocSz ≠ 0 ∧ (cert.frameSize < cert.stackNeed ∨ cert.frameSize % 16 ≠ 8) ∧
      rb0.readReg64 .rsp - BitVec.ofNat 64 cert.frameSize = 0#64
  · rcases hAb0Zero with ⟨_, hNeedOrMod, hSubZero⟩
    have hRspEq : rb0.readReg64 .rsp = BitVec.ofNat 64 cert.frameSize := by bv_omega
    rcases hNeedOrMod with hLtNeed | hModNe
    · have hCapP := X86.extract_pers (stackBytes_cap_le_rsp (rb0.readReg64 .rsp) cap)
      refine X86.Reaches.mono_pre
        (by
          refine X86.Entails.trans
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
              (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hCapP)))))) ?_
          sep_perm : _ ⊢ (⌜cap ≤ (rb0.readReg64 .rsp).toNat ∧ cap ≤ 2 ^ 64⌝ ∗ _)) ?_
      refine X86.Reaches.pure_left fun hCapB => False.elim ?_
      have hRspLe : (rb0.readReg64 .rsp).toNat ≤ cert.frameSize := by
        rw [hRspEq, BitVec.toNat_ofNat]; exact Nat.mod_le _ _
      omega
    · exfalso
      have hAlign : (rb0.readReg64 .rsp).toNat % 16 = 8 := hAlign0
      rw [hRspEq, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ h16] at hAlign
      exact hModNe hAlign
  · let ab : AllocaId → BitVec 64 :=
      if allocSz == 0 then fun _ => 0#64
      else fun _ => rb0.readReg64 .rsp - BitVec.ofNat 64 cert.frameSize
    have hAbPred : cert.abPred ab := by
      by_cases hAz : allocSz = 0
      · exact Or.inl hAz
      · right
        have hAb0 : ab 0 = rb0.readReg64 .rsp - BitVec.ofNat 64 cert.frameSize := by simp [ab, hAz]
        refine ⟨?_, fun hCond hZ => hAb0Zero ⟨hAz, hCond, by rwa [← hAb0]⟩⟩
        have hSum : ab 0 + BitVec.ofNat 64 (cert.frameSize + 8) = rb0.readReg64 .rsp + 8#64 := by
          rw [hAb0, BitVec.ofNat_add, show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
        rw [hSum, BitVec.toNat_add, Nat.mod_mod_of_dvd _ h16]
        have hAlign : (rb0.readReg64 .rsp).toNat % 16 = 8 := hAlign0
        simp only [BitVec.toNat_ofNat]; omega
    have hEnv := hEnvOf rb0 hAbPred
    let wpRest := midAllocaRes x86V4Arch.logic cert.l1Fn.allocas ab -∗ uninitBupd x86V4Arch.logic (wpFnTerm x86V4Arch lm (envCtx ab) (mkCallCfg tls) cert.l1Fn ab (fun rets => |==> (midAllocaRes x86V4Arch.logic cert.l1Fn.allocas ab ∗ post rets)) (tailWrap ab tailPost) (fun o _ => runCfg.onExit o) (readCallConvArgs cc rb0))
    refine X86.Reaches.mono_pre (P' := ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.regsOwn rb0 ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap ∗ wpRest)
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm)
          (X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_intro hAbPred)) (X86.sepImp_mp_symm _ _))))))))) ?_
    refine X86.Reaches.mono_pre (P' := ⌜cap ≤ (rb0.readReg64 .rsp).toNat ∧ cap ≤ 2 ^ 64⌝ ∗ ∃ₛ linkedBytes : List (BitVec 8), ⌜codeAtomRealizesSlice cert.atom pl linkedBytes = true⌝ ∗ (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.codeAt (pl.atomAddr cert.atom.id) linkedBytes ∗ X86.regsOwn rb0 ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap ∗ wpRest)) (by
      have hCapP := X86.extract_pers (stackBytes_cap_le_rsp (rb0.readReg64 .rsp) cap)
      have hDupCtx := X86.Entails.of_eq (X86.pers_dup ctx)
      refine X86.Entails.trans (X86.sepConj_mono (X86.Entails.trans hDupCtx (X86.sepConj_mono_left _ hEnv.codeLoaded))
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hCapP)))))) ?_
      unfold CodeAtomLoaded AtomSep.ObjLink.CodeAtomLoadedG
      dsimp only [IpmLogic.sepExistsT, IpmLogic.sepConj, IpmLogic.pure, X86.ObjLink.instIpmLogicX86, X86.ObjLink.x86RelocArch]
      refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜cap ≤ (rb0.readReg64 .rsp).toNat ∧ cap ≤ 2 ^ 64⌝ ∗ ((∃ₛ linkedBytes : List (BitVec 8), ⌜codeAtomRealizesSlice cert.atom pl linkedBytes = true⌝ ∗ X86.codeAt (pl.atomAddr cert.atom.id) linkedBytes) ∗ (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.regsOwn rb0 ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap ∗ wpRest)))) ?_
      refine X86.sepConj_mono_right _ (by rw [X86.sepExists_sepConj_left]; exact X86.sepExists_mono fun _ => by sep_perm)) ?_
    refine X86.Reaches.pure_left fun hCapBound => X86.Reaches.exists_left fun linkedBytes => X86.Reaches.pure_left fun hReal => ?_
    have hLinkedBound : linkedBytes.length ≤ 2 ^ 64 := by have := codeAtomRealizesSlice_bounds hReal; omega
    let post1 : List Val → X86.SepProp := fun rets => |==> (midAllocaRes x86V4Arch.logic cert.l1Fn.allocas ab ∗ post rets)
    let tailPost1 : List Val → X86.SepProp := tailWrap ab tailPost
    have hSplitEntry := frameResFor_entry_split (rb0 := rb0) (cap := cap) (frameSize := cert.frameSize) (allocas := cert.l1Fn.allocas) hAllocOk (by omega) hCapBound.1 hCapBound.2
    have hJoinExit := frameResFor_exit_join (rb0 := rb0) (cap := cap) (frameSize := cert.frameSize) (allocas := cert.l1Fn.allocas) hAllocOk (by omega) hCapBound.2
    refine X86.Reaches.mono_pre (X86.Entails.trans (sep_mono7_l hSplitEntry) (X86.Entails.trans (by dsimp only [wpRest]; sep_perm : _ ⊢ ((ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.codeAt (pl.atomAddr cert.atom.id) linkedBytes ∗ X86.regsOwn rb0 ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ frameResFor rb0 cap cert.frameSize (certAllocaSize cert) {}) ∗ (midAllocaRes x86V4Arch.logic cert.l1Fn.allocas ab ∗ wpRest))) (X86.sepConj_mono_right _ (X86.sepImp_mp_symm (midAllocaRes x86V4Arch.logic cert.l1Fn.allocas ab) _)))) ?_
    refine reaches_uninitBupd_elim ?_
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗ X86.codeAt (pl.atomAddr cert.atom.id) linkedBytes ∗ X86.regsOwn rb0 ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ frameResFor rb0 cap cert.frameSize (certAllocaSize cert) {} ∗ wpFnTerm x86V4Arch lm (envCtx ab) (mkCallCfg tls) cert.l1Fn ab post1 tailPost1 (fun o _ => runCfg.onExit o) (readCallConvArgs cc rb0))) ?_
    cases hEntryBlk : cert.l1Fn.blocks[cert.l1Fn.entry]? with
    | none =>
        have hFalse : wpFnTerm x86V4Arch lm (envCtx ab) (mkCallCfg tls) cert.l1Fn ab post1 tailPost1 (fun o _ => runCfg.onExit o) (readCallConvArgs cc rb0) ⊢ ⌜False⌝ := by
          unfold wpFnTerm
          have he := wpBlockTerm_elim x86V4Arch lm (envCtx ab) (mkCallCfg tls) cert.l1Fn ab post1 tailPost1 (fun o _ => runCfg.onExit o) cert.l1Fn.entry (readCallConvArgs cc rb0)
          simp only [wpBlockStep, hEntryBlk] at he; exact he
        exact X86.Reaches.mono_pre (X86.Entails.trans (sep_mono7_r hFalse) (by sep_perm)) (X86.Reaches.pure_left False.elim)
    | some entryBlk =>
    let phi := blockEntryPhi runCfg lm tls ctx pl linkedBytes cert cc rb0 retAddr cap post1 tailPost1
    have hInd : wpBlockTerm x86V4Arch lm (envCtx ab) (mkCallCfg tls) cert.l1Fn ab post1 tailPost1 (fun o _ => runCfg.onExit o) cert.l1Fn.entry (readCallConvArgs cc rb0) ⊢
        phi cert.l1Fn.entry (readCallConvArgs cc rb0) := by
      refine wpBlockTerm_ind x86V4Arch lm (envCtx ab) (mkCallCfg tls) cert.l1Fn ab post1 tailPost1 (fun o _ => runCfg.onExit o) phi (fun blkId args => ?_) _ _
      unfold wpBlockStep
      cases hBlk : cert.l1Fn.blocks[blkId]? with
      | none => exact X86.pure_elim False.elim
      | some blk =>
          unfold phi blockEntryPhi
          rw [show x86V4Arch.logic = x86IpmLogic from rfl]; dsimp only [IpmLogic.sepConj, IpmLogic.pure, x86IpmLogic]
          let P : X86.SepProp := wpOps x86V4Arch lm (envCtx ab) (mkCallCfg tls) ab (fun o _ => runCfg.onExit o) blk.ops args.reverse (fun env' => wpTerm x86V4Arch lm (envCtx ab) blkId phi post1 tailPost1 blk.term env')
          refine X86.Entails.trans (show _ ⊢ P from by obtain rfl := hErased.eq_erased; exact X86.sepConj_elim_right _ _) ?_
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ P)
          refine X86.pure_sepConj_intro_left (fun mb rb hMb hArgsLen hArgs hRsp hDf hSaved => ?_) X86.Entails.rfl
          have hBlkChk : checkX86BlockWith cert lm (certRelocSpans cert.atom) blkId mb blk = true := by simpa [x86AtomCheckData] using ListForall2.getElem?_zipIdx hBlocks hMb hBlk
          simp only [checkX86BlockWith, hCc, Bool.and_eq_true, beq_iff_eq] at hBlkChk
          rcases hBlkChk with ⟨⟨⟨⟨⟨_, hPLen⟩, _⟩, hFsOk⟩, _⟩, hStreamChk⟩
          exact checkInsnStream_sound hCc hHdr hEnv hReal hLinkedBound hAlign0 hDf0 hCapGe hCapBound
            (mb.insns.zip mb.staticPcs) mb.addr (cert.atom.bytes.drop mb.addr.toNat) (SymLocs.mkBlockEntry (certBlkParamLocs cert blkId) (certBlkFrame cert blkId))
            (certBlkFrame cert blkId) blk.ops blk.term rb args.reverse hFsOk (SymLocs.mkBlockEntry_agrees hArgsLen hArgs hRsp hDf hSaved)
            (Or.inl rfl)
            (by rw [List.length_reverse, hArgsLen, hPLen]; exact hStreamChk)
    refine X86.Reaches.mono_pre (sep_mono7_r hInd) ?_
    unfold phi blockEntryPhi
    refine reaches_of_sep_exists_pure fun P hEntryJump => ?_
    have hEntryLt : cert.l1Fn.entry < cert.machCfg.blocks.length := by rw [hLenEq]; exact (List.getElem?_eq_some_iff.mp hEntryBlk).1
    obtain ⟨entryMb, hEntryMb⟩ : ∃ mb, cert.machCfg.blocks[cert.l1Fn.entry]? = some mb := ⟨_, List.getElem?_eq_getElem hEntryLt⟩
    have hEntryChk : checkX86BlockWith cert lm (certRelocSpans cert.atom) cert.l1Fn.entry entryMb entryBlk = true := by simpa [x86AtomCheckData] using ListForall2.getElem?_zipIdx hBlocks hEntryMb hEntryBlk
    simp only [checkX86BlockWith, hCc, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hEntryChk
    rcases hEntryChk with ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, ⟨⟨⟨hMbAddr0, hPushNil⟩, hFb0⟩, hPLocsEq⟩⟩, _⟩
    have hFsEmpty : certBlkFrame cert cert.l1Fn.entry = {} := by cases hF : certBlkFrame cert cert.l1Fn.entry with | mk ps fb => simp only [hF, List.isEmpty_iff] at hPushNil hFb0; simp [hPushNil, hFb0]
    have hPLocs : certBlkParamLocs cert cert.l1Fn.entry = cc.argLocs := x86LocIdx_list_inj hPLocsEq
    have hRun := hEntryJump entryMb rb0 hEntryMb (by rw [hPLocs]; exact readCallConvArgs_length cc rb0)
      (fun i l v hl hv => by rw [hPLocs] at hl; simp only [readCallConvArgs, List.getElem?_map, hl, Option.map_some, Option.some.injEq] at hv; exact hv.symm)
      (by rw [hFsEmpty]; simp [X86FrameState.totalOff]) rfl (fun _ _ _ => rfl)
    rw [hMbAddr0, BitVec.add_zero, hFsEmpty] at hRun
    refine X86.Reaches.bupd_post (X86.Reaches.mono_post (fun pc' => ?_) hRun)
    unfold lowerExitPost post1 tailPost1
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepExists_elim fun rb' => ?_)) (X86.bupd_frame_l _ _)
    have hExitBranch : ((frameResFor rb0 cap cert.frameSize allocSz {} ∗ |==> (midAllocaRes x86V4Arch.logic cert.l1Fn.allocas ab ∗ post (readCallConvRets cc rb'))) ∨ₛ
        (X86.stackBytes (rb0.readReg64 .rsp) cap ∗ tailWrap ab tailPost (readCallConvRets cc rb'))) ⊢
        |==> (X86.stackBytes (rb0.readReg64 .rsp) cap ∗ (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) :=
      X86.sepOr_elim (X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono (X86.Entails.trans (by sep_perm) (X86.sepConj_mono hJoinExit (X86.sepOr_intro_left _ _)))))
        (X86.Entails.trans (X86.sepConj_mono_right _ (hTailWrap _ _ _)) (X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono (X86.sepConj_mono_right _ (X86.sepOr_intro_right _ _)))))
    exact X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hExitBranch)))
      (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.bupd_frame_l _ _)))
        (X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_frame_l _ _))
          (X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono (X86.sepExists_intro (fun rb' : X86Regs => ⌜SysvPreserved cc rb0 rb'⌝ ∗ X86.regsOwn rb' ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap ∗ (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) rb')))))

private theorem x86L1LowerCert_of_shards_core
    {runCfg : X86.RunCfg} {lm : LeakModel} [IsErasedLeakModel lm] {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : (AllocaId → BitVec 64) → ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    {cert : X86AtomCert} {cc : CallConv X86Loc}
    {tailWrap : (AllocaId → BitVec 64) → (List Val → X86.SepProp) → List Val → X86.SepProp}
    (hCc : x86CertCallConvTable.lookup cert.ccId = some cc)
    (hHdr : checkX86AtomCertHeaderTailAlloca cert lm = true)
    (hBlocks : L0L1BlocksOk (x86AtomCheckData cert lm) cert.machCfg cert.l1Fn)
    (hTailWrap : ∀ ab tailPost rets, tailWrap ab tailPost rets ⊢ |==> tailPost rets)
    (hEnvOf : ∀ (rb0 : X86Regs),
      let allocSz := certAllocaSize cert
      let ab : AllocaId → BitVec 64 :=
        if allocSz == 0 then fun _ => 0#64
        else fun _ => rb0.readReg64 .rsp - BitVec.ofNat 64 cert.frameSize
      cert.abPred ab →
      X86StreamEnvOk runCfg lm tls ctx pl (envCtx ab) calleeStack ab cert) :
    ∀ (rb0 : X86Regs) (retAddr : BitVec 64) (cap : Nat)
      (post tailPost : List Val → X86.SepProp),
      X86.rspAlignedEntry (rb0.readReg64 .rsp) →
      rb0.rflags.df = false →
      cert.stackNeed ≤ cap →
      ∃ ab : AllocaId → BitVec 64, cert.abPred ab ∧
        X86.Reaches runCfg (pl.atomAddr cert.atom.id)
          (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗
            X86.regsOwn rb0 ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
            X86.stackBytes (rb0.readReg64 .rsp) cap ∗
            (midAllocaRes x86V4Arch.logic cert.l1Fn.allocas ab -∗
              uninitBupd x86V4Arch.logic
                (wpFnTerm x86V4Arch lm (envCtx ab) (mkCallCfg tls) cert.l1Fn ab
                  (fun rets => |==> (midAllocaRes x86V4Arch.logic cert.l1Fn.allocas ab ∗ post rets))
                  (tailWrap ab tailPost)
                  (fun o _ => runCfg.onExit o) (readCallConvArgs cc rb0))))
          (fun pc' =>
            ⌜pc' = retAddr⌝ ∗
            ∃ₛ rb' : X86Regs,
              ⌜SysvPreserved cc rb0 rb'⌝ ∗
              X86.regsOwn rb' ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
              X86.stackBytes (rb0.readReg64 .rsp) cap ∗
              (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) := by
  intro rb0 retAddr cap post tailPost hAlign0 hDf0 hCapGe
  let allocSz := certAllocaSize cert
  have h16 : (16 : Nat) ∣ 2 ^ 64 := by decide
  by_cases hAb0Zero :
      allocSz ≠ 0 ∧ (cert.frameSize < cert.stackNeed ∨ cert.frameSize % 16 ≠ 8) ∧
      rb0.readReg64 .rsp - BitVec.ofNat 64 cert.frameSize = 0#64
  · rcases hAb0Zero with ⟨_, hNeedOrMod, hSubZero⟩
    have hRspEq : rb0.readReg64 .rsp = BitVec.ofNat 64 cert.frameSize := by bv_omega
    let k : Nat := 16 - (cert.frameSize + 8) % 16
    let abDummy : AllocaId → BitVec 64 := fun _ => BitVec.ofNat 64 k
    have hKPos : 1 ≤ k ∧ k ≤ 16 := by dsimp only [k]; omega
    have hAbDummyPred : cert.abPred abDummy := by
      right
      refine ⟨?_, fun _ hZ => ?_⟩
      · change (BitVec.ofNat 64 k + BitVec.ofNat 64 (cert.frameSize + 8)).toNat % 16 = 0
        rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ h16]; simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
        have hMod264 : (cert.frameSize + 8) % 2 ^ 64 % 16 = (cert.frameSize + 8) % 16 := Nat.mod_mod_of_dvd _ h16
        omega
      · have hToN := congrArg BitVec.toNat hZ
        simp only [abDummy, BitVec.toNat_ofNat] at hToN; rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at hToN; omega
    refine ⟨abDummy, hAbDummyPred, ?_⟩
    rcases hNeedOrMod with hLtNeed | hModNe
    · have hCapP := X86.extract_pers (stackBytes_cap_le_rsp (rb0.readReg64 .rsp) cap)
      refine X86.Reaches.mono_pre
        (by
          refine X86.Entails.trans
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
              (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hCapP)))))) ?_
          sep_perm : _ ⊢ (⌜cap ≤ (rb0.readReg64 .rsp).toNat ∧ cap ≤ 2 ^ 64⌝ ∗ _)) ?_
      refine X86.Reaches.pure_left fun hCapB => False.elim ?_
      have hRspLe : (rb0.readReg64 .rsp).toNat ≤ cert.frameSize := by rw [hRspEq, BitVec.toNat_ofNat]; exact Nat.mod_le _ _
      omega
    · exfalso
      have hAlign : (rb0.readReg64 .rsp).toNat % 16 = 8 := hAlign0
      rw [hRspEq, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ h16] at hAlign
      exact hModNe hAlign
  · have hEmptyEq : cert.l1Fn.allocas.isEmpty = (allocSz == 0) := by
      simp only [checkX86AtomCertHeaderTailAlloca, hCc, Bool.and_eq_true, decide_eq_true_eq] at hHdr
      have hRaw := hHdr.1.1.1.1.1.1.1.2
      cases hList : cert.l1Fn.allocas with
      | nil => simp [allocSz, certAllocaSize, hList]
      | cons d rest =>
          cases rest with
          | nil =>
              rw [hList] at hRaw; simp only [Bool.and_eq_true, decide_eq_true_eq] at hRaw
              simp [allocSz, certAllocaSize, hList, beq_eq_false_iff_ne.mpr (by omega : d.size ≠ 0)]
          | cons _ _ => rw [hList] at hRaw; cases hRaw
    let ab : AllocaId → BitVec 64 :=
      if cert.l1Fn.allocas.isEmpty then fun _ => 0#64
      else fun _ => rb0.readReg64 .rsp - BitVec.ofNat 64 cert.frameSize
    have hAbPred : cert.abPred ab := by
      dsimp only [ab]; rw [hEmptyEq]
      by_cases hAz : allocSz = 0
      · exact Or.inl hAz
      · right
        have hAb0 : (if (allocSz == 0) = true then (fun _ : AllocaId => 0#64)
            else fun _ => rb0.readReg64 .rsp - BitVec.ofNat 64 cert.frameSize) 0 =
            rb0.readReg64 .rsp - BitVec.ofNat 64 cert.frameSize := by simp [hAz]
        refine ⟨?_, fun hCond hZ => hAb0Zero ⟨hAz, hCond, by rwa [← hAb0]⟩⟩
        have hSum : (if (allocSz == 0) = true then (fun _ : AllocaId => 0#64)
            else fun _ => rb0.readReg64 .rsp - BitVec.ofNat 64 cert.frameSize) 0 +
            BitVec.ofNat 64 (cert.frameSize + 8) = rb0.readReg64 .rsp + 8#64 := by
          rw [hAb0, BitVec.ofNat_add, show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
        rw [hSum, BitVec.toNat_add, Nat.mod_mod_of_dvd _ h16]
        have hAlign : (rb0.readReg64 .rsp).toNat % 16 = 8 := hAlign0
        simp only [BitVec.toNat_ofNat]; omega
    have hCore := x86L1LowerCert_of_shards_core_sp hCc hHdr hBlocks hTailWrap hEnvOf rb0 retAddr cap post tailPost hAlign0 hDf0 hCapGe
    refine ⟨ab, hAbPred, X86.Reaches.mono_pre ?_ hCore⟩
    exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepImp_intro (X86.sepConj_elim_left _ _)))))))
private theorem checkX86AtomCertHeader_to_tailAlloca {cert : X86AtomCert} {lm : LeakModel}
    {cc : CallConv X86Loc}
    (hCc : x86CertCallConvTable.lookup cert.ccId = some cc)
    (hHdr : checkX86AtomCertHeader cert lm = true) :
    checkX86AtomCertHeaderTailAlloca cert lm = true ∧ cert.tailAlloca = false ∧
    (certAllocaSize cert = 0 → cert.l1Fn.allocas = []) := by
  simp only [checkX86AtomCertHeader, checkX86AtomCertHeaderTailAlloca, hCc, Bool.and_eq_true] at hHdr ⊢
  rcases hHdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
  cases hList : cert.l1Fn.allocas with
  | nil =>
      rw [hList] at h5
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, rfl⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩,
             by simpa using h5, fun _ => rfl⟩
  | cons d rest =>
      cases rest with
      | nil =>
          rw [hList] at h5; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h5
          refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ?_⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩,
                  h5.2, fun hAz => ?_⟩
          · simp [h5.1.1.1, h5.1.1.2, h5.1.2]
          · simp [certAllocaSize, hList] at hAz; omega
      | cons _ _ => rw [hList] at h5; cases h5

private theorem X86StreamEnvOk.ofExt {runCfg : X86.RunCfg} {lm : LeakModel} {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} {pl : LinkPlacement} {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {calleeStack : SymId → Nat} {cert : X86AtomCert} {ab : AllocaId → BitVec 64}
    (hNoTA : cert.tailAlloca = false) (hAzNil : certAllocaSize cert = 0 → cert.l1Fn.allocas = [])
    (hEnv : X86AtomEnvExtOk runCfg lm tls ctx pl envCtx calleeStack cert) :
    X86StreamEnvOk runCfg lm tls ctx pl envCtx calleeStack ab cert where
  codeLoaded := hEnv.codeLoaded; noExtern := hEnv.noExtern; calleeAddrs := hEnv.calleeAddrs
  calleeSound := fun c hc _ cc' spec hC hCall => hEnv.calleeSound c hc cc' spec hC hCall
  tailCalleeSound := fun c hc _ hOr cc' spec hC hCall => by
    have hNil : cert.l1Fn.allocas = [] := hAzNil (hOr.elim id (fun h => by rw [hNoTA] at h; cases h))
    refine ⟨spec, fun args => ?_, fun _ _ => X86.Entails.rfl, hEnv.calleeSound c hc cc' spec hC hCall⟩
    rw [hNil, midAllocaRes_nil]; change spec.pre args ⊢ |==> (X86.emp ∗ spec.pre args)
    rw [X86.emp_sepConj]; exact X86.bupd_intro _
  calleeGotSlots := hEnv.calleeGotSlots; calleeStacks := hEnv.calleeStacks
  dataRefAddrs := hEnv.dataRefAddrs; dataRefGotSlots := hEnv.dataRefGotSlots
  callIndSound := hEnv.callIndSound; switchTables := hEnv.switchTables
  cpuOk := hEnv.cpuOk

private theorem X86StreamEnvOk.ofTailAlloca {runCfg : X86.RunCfg} {lm : LeakModel} {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} {pl : LinkPlacement} {envCtx : (AllocaId → BitVec 64) → ProofLib.X86.V4.X86EnvCtx}
    {calleeStack : SymId → Nat} {cert : X86AtomCert} {ab : AllocaId → BitVec 64}
    (hAb : cert.abPred ab) (hEnv : X86AtomEnvTailAllocaOk runCfg lm tls ctx pl envCtx calleeStack cert) :
    X86StreamEnvOk runCfg lm tls ctx pl (envCtx ab) calleeStack ab cert where
  codeLoaded := hEnv.codeLoaded; noExtern := hEnv.noExtern
  calleeAddrs := hEnv.calleeAddrs _ hAb; calleeSound := hEnv.calleeSound _ hAb
  tailCalleeSound := fun c hc hT _ => hEnv.tailCalleeSound _ hAb c hc hT
  calleeGotSlots := hEnv.calleeGotSlots _ hAb; calleeStacks := hEnv.calleeStacks
  dataRefAddrs := hEnv.dataRefAddrs _ hAb; dataRefGotSlots := hEnv.dataRefGotSlots _ hAb
  callIndSound := fun hCI => hEnv.callIndSound hCI _ hAb; switchTables := hEnv.switchTables
  cpuOk := hEnv.cpuOk

private theorem x86L1LowerCert_of_shards
    {runCfg : X86.RunCfg} {lm : LeakModel} [IsErasedLeakModel lm] {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    {cert : X86AtomCert} {cc : CallConv X86Loc}
    (hCc : x86CertCallConvTable.lookup cert.ccId = some cc)
    (hHdr : checkX86AtomCertHeader cert lm = true)
    (hBlocks : L0L1BlocksOk (x86AtomCheckData cert lm) cert.machCfg cert.l1Fn)
    (hEnv : X86AtomEnvExtOk runCfg lm tls ctx pl envCtx calleeStack cert) :
    LowerCert runCfg (pl.atomAddr cert.atom.id) ctx envCtx cc cert.stackNeed lm tls
      cert.abPred cert.l1Fn := by
  rcases checkX86AtomCertHeader_to_tailAlloca hCc hHdr with ⟨hHdrT, hNoTA, hAzNil⟩
  exact x86L1LowerCert_of_shards_core (envCtx := fun _ => envCtx)
    (tailWrap := fun ab tp rets => |==> (midAllocaRes x86V4Arch.logic cert.l1Fn.allocas ab ∗ tp rets))
    hCc hHdrT hBlocks (fun _ _ _ => X86.bupd_mono (X86.sepConj_elim_right _ _))
    (fun _ _ => X86StreamEnvOk.ofExt hNoTA hAzNil hEnv)

private theorem sep_mono6_r {A B C D E F P Q : X86.SepProp} (h : P ⊢ Q) :
    (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ P) ⊢ (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ Q) :=
  X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ h)))))

private theorem x86L1LowerCert_of_shards_tailAlloca
    {runCfg : X86.RunCfg} {lm : LeakModel} [IsErasedLeakModel lm] {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : (AllocaId → BitVec 64) → ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    {cert : X86AtomCert} {cc : CallConv X86Loc}
    (hCc : x86CertCallConvTable.lookup cert.ccId = some cc)
    (hHdr : checkX86AtomCertHeaderTailAlloca cert lm = true)
    (hBlocks : L0L1BlocksOk (x86AtomCheckData cert lm) cert.machCfg cert.l1Fn)
    (hEnv : X86AtomEnvTailAllocaOk runCfg lm tls ctx pl envCtx calleeStack cert) :
    LowerCertTailAlloca runCfg (pl.atomAddr cert.atom.id) ctx envCtx cc cert.stackNeed lm tls
      cert.abPred cert.l1Fn := by
  intro rb retAddr cap post tailPost hsp hdf hcap
  obtain ⟨ab, hab, hReach⟩ :=
    x86L1LowerCert_of_shards_core (envCtx := envCtx) (tailWrap := fun _ tp rets => |==> tp rets)
      hCc hHdr hBlocks (fun _ _ _ => X86.Entails.rfl)
      (fun _ hAb => X86StreamEnvOk.ofTailAlloca hAb hEnv) rb retAddr cap post tailPost hsp hdf hcap
  refine ⟨ab, hab, X86.Reaches.mono_pre (sep_mono6_r ?_) hReach⟩
  exact X86.sepImp_intro (X86.Entails.trans (X86.sepImp_mp _ _) (uninitBupd_intro x86V4Arch.logic _))

private theorem x86Cert_l2_refines {cert : X86AtomCert} {lm : LeakModel} {cc : CallConv X86Loc}
    (hCc : x86CertCallConvTable.lookup cert.ccId = some cc)
    (hHdr : checkX86AtomCertHeaderTailAlloca cert lm = true) :
    FnRefinesTerm x86V4Arch lm X86.emp X86.sepPersistent_emp cert.l2Fn cert.l1Fn ∧
    cert.l2Fn.allocas = cert.l1Fn.allocas := by
  simp only [checkX86AtomCertHeaderTailAlloca, hCc, Bool.and_eq_true, List.isEmpty_iff] at hHdr
  have hRoOk : RodataCtxOk x86V4Arch X86.emp cert.l2Hints.rodata := by rw [hHdr.1.1.2]; intro _ _ hm; cases hm
  have hRawOk : RawTableConsistent x86V4Arch (rawTableLookup cert.l2Hints.rawTable) :=
    checkRawTableEntries_sound hHdr.1.2
  refine ⟨checkRaise_sound_term x86V4Arch lm X86.emp X86.sepPersistent_emp
    cert.l1Fn cert.l2Fn cert.l2Hints hRoOk hRawOk hHdr.2, ?_⟩
  have hEqFn : raiseFn lm cert.l1Fn cert.l2Hints = cert.l2Fn := (beqV4Fn_eq_true_iff _ _).mp hHdr.2
  rw [← hEqFn, (raiseFn_meta lm cert.l1Fn cert.l2Hints).2.2]

private theorem x86Cert_wp_refines {runCfg : X86.RunCfg} {cert : X86AtomCert} {lm : LeakModel}
    {tls : Option (BitVec 64)} {envCtx : ProofLib.X86.V4.X86EnvCtx} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → X86.SepProp} {args : List Val}
    (hRef : FnRefinesTerm x86V4Arch lm X86.emp X86.sepPersistent_emp cert.l2Fn cert.l1Fn) :
    wpFnTerm x86V4Arch lm envCtx (mkCallCfg tls) cert.l2Fn ab post tailPost (fun o _ => runCfg.onExit o) args ⊢
      wpFnTerm x86V4Arch lm envCtx (mkCallCfg tls) cert.l1Fn ab post tailPost (fun o _ => runCfg.onExit o) args :=
  X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm)
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_eq_self X86.emp).symm))
      (hRef envCtx (mkCallCfg tls) ab post tailPost (fun o _ => runCfg.onExit o) args))

/-! ## 8. Public Placement-Generic Lowering Soundness (`x86LowerCert_of_check`, `x86LowerCert_of_shards`) -/
public section

/-- Lift a standard `X86AtomEnvOk` (no GOT calls, all callee CCs in `x86CallConvTable`) to
    `X86AtomEnvExtOk`. -/
theorem X86AtomEnvExtOk.ofBase {runCfg : X86.RunCfg} {lm : LeakModel} {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} {pl : LinkPlacement} {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {calleeStack : SymId → Nat} {cert : X86AtomCert}
    (hEnv : X86AtomEnvOk runCfg lm tls ctx pl envCtx calleeStack cert)
    (hBase : ((cert.callees.all fun c => !c.isGot && decide (c.ccId < 8)) &&
              (cert.dataRefs.all fun d => !d.isGot) &&
              !cert.hasCallInd && cert.switchSites.isEmpty) = true := by decide) :
    X86AtomEnvExtOk runCfg lm tls ctx pl envCtx calleeStack cert where
  codeLoaded := hEnv.codeLoaded
  noExtern := hEnv.noExtern
  calleeAddrs := hEnv.calleeAddrs
  calleeSound := fun c hc cc' spec hCc hCall => by
    simp only [Bool.and_eq_true] at hBase
    have h1 := List.all_eq_true.mp hBase.1.1.1 c hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
    exact hEnv.calleeSound c hc cc' spec (x86CertCallConvTable_to_base h1.2 hCc) hCall
  calleeGotSlots := fun c hc hGot => by
    simp only [Bool.and_eq_true] at hBase
    have h1 := List.all_eq_true.mp hBase.1.1.1 c hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
    rw [h1.1] at hGot; cases hGot
  calleeStacks := hEnv.calleeStacks
  dataRefAddrs := hEnv.dataRefAddrs
  dataRefGotSlots := fun d hd hGot => by
    simp only [Bool.and_eq_true] at hBase
    have h1 := List.all_eq_true.mp hBase.1.1.2 d hd
    simp only [Bool.not_eq_true'] at h1
    rw [h1] at hGot; cases hGot
  callIndSound := fun hCI => by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hBase
    rw [hBase.1.2] at hCI; cases hCI
  switchTables := fun sw hsw => by
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hBase
    rw [hBase.2] at hsw; cases hsw
  cpuOk := hEnv.cpuOk

/-- ONE uniform placement-generic lowering theorem (extended ABI + GOT-call sharded variant):
    given a verified header (`checkX86AtomCertHeader`), sharded L0→L1 blocks (`L0L1BlocksOk`),
    and extended environment/placement agreement (`X86AtomEnvExtOk`), directly produces
    `ProofLib.X86.Program.X86LowerCert` for `cert.toMidFn` in `LeakModel.erased`
    (`[IsErasedLeakModel lm]`) and any `tls : Option (BitVec 64)`. -/
theorem x86LowerCert_of_shards_ext
    {runCfg : X86.RunCfg} {lm : LeakModel} [IsErasedLeakModel lm] {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    {cert : X86AtomCert} {cc : CallConv X86Loc}
    (hCc : x86CertCallConvTable.lookup cert.ccId = some cc)
    (hHdr : checkX86AtomCertHeader cert lm = true)
    (hBlocks : L0L1BlocksOk (x86AtomCheckData cert lm) cert.machCfg cert.l1Fn)
    (hEnv : X86AtomEnvExtOk runCfg lm tls ctx pl envCtx calleeStack cert) :
    X86LowerCert runCfg (pl.atomAddr cert.atom.id) ctx envCtx cc cert.stackNeed lm tls cert.toMidFn := by
  have hL1 := x86L1LowerCert_of_shards hCc hHdr hBlocks hEnv
  rcases x86Cert_l2_refines hCc (checkX86AtomCertHeader_to_tailAlloca hCc hHdr).1 with ⟨hRef, hAllocasEq⟩
  intro rb retAddr cap post tailPost hsp hdf hcap
  obtain ⟨ab, hab, hReach⟩ := hL1 rb retAddr cap post tailPost hsp hdf hcap
  refine ⟨ab, hab, X86.Reaches.mono_pre (sep_mono6_r ?_) hReach⟩
  dsimp only [X86AtomCert.toMidFn]; rw [hAllocasEq]
  exact X86.sepImp_intro (X86.Entails.trans (X86.sepImp_mp _ _)
    (uninitBupd_mono x86V4Arch.logic (x86Cert_wp_refines hRef)))

/-- ONE uniform placement-generic lowering theorem (extended ABI + GOT-call single-file variant). -/
theorem x86LowerCert_of_check_ext
    {runCfg : X86.RunCfg} {lm : LeakModel} [IsErasedLeakModel lm] {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    {cert : X86AtomCert} {cc : CallConv X86Loc}
    (hCc : x86CertCallConvTable.lookup cert.ccId = some cc)
    (hChk : checkX86AtomCert cert lm = true)
    (hEnv : X86AtomEnvExtOk runCfg lm tls ctx pl envCtx calleeStack cert) :
    X86LowerCert runCfg (pl.atomAddr cert.atom.id) ctx envCtx cc cert.stackNeed lm tls cert.toMidFn := by
  have hHdr : checkX86AtomCertHeader cert lm = true := by
    simp only [checkX86AtomCert, checkL0L1, x86AtomCheckData, Bool.and_eq_true] at hChk; exact hChk.1
  exact x86LowerCert_of_shards_ext hCc hHdr
    (l0L1BlocksOk_of_check (x86AtomCheckData cert lm) cert.machCfg cert.l1Fn hChk) hEnv

/-- Backwards-compatible placement-generic lowering theorem (sharded variant, standard
    `x86CallConvTable`, non-GOT callees). -/
theorem x86LowerCert_of_shards
    {runCfg : X86.RunCfg} {lm : LeakModel} [IsErasedLeakModel lm] {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    {cert : X86AtomCert} {cc : CallConv X86Loc}
    (hCc : x86CallConvTable.lookup cert.ccId = some cc)
    (hHdr : checkX86AtomCertHeader cert lm = true)
    (hBlocks : L0L1BlocksOk (x86AtomCheckData cert lm) cert.machCfg cert.l1Fn)
    (hEnv : X86AtomEnvOk runCfg lm tls ctx pl envCtx calleeStack cert)
    (hBase : ((cert.callees.all fun c => !c.isGot && decide (c.ccId < 8)) &&
              (cert.dataRefs.all fun d => !d.isGot) &&
              !cert.hasCallInd && cert.switchSites.isEmpty) = true := by decide) :
    X86LowerCert runCfg (pl.atomAddr cert.atom.id) ctx envCtx cc cert.stackNeed lm tls cert.toMidFn :=
  x86LowerCert_of_shards_ext (x86CertCallConvTable_of_base hCc) hHdr hBlocks
    (X86AtomEnvExtOk.ofBase hEnv hBase)

/-- Backwards-compatible placement-generic lowering theorem (single-file `decide +kernel` variant,
    standard `x86CallConvTable`, non-GOT callees). -/
theorem x86LowerCert_of_check
    {runCfg : X86.RunCfg} {lm : LeakModel} [IsErasedLeakModel lm] {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    {cert : X86AtomCert} {cc : CallConv X86Loc}
    (hCc : x86CallConvTable.lookup cert.ccId = some cc)
    (hChk : checkX86AtomCert cert lm = true)
    (hEnv : X86AtomEnvOk runCfg lm tls ctx pl envCtx calleeStack cert)
    (hBase : ((cert.callees.all fun c => !c.isGot && decide (c.ccId < 8)) &&
              (cert.dataRefs.all fun d => !d.isGot) &&
              !cert.hasCallInd && cert.switchSites.isEmpty) = true := by decide) :
    X86LowerCert runCfg (pl.atomAddr cert.atom.id) ctx envCtx cc cert.stackNeed lm tls cert.toMidFn :=
  x86LowerCert_of_check_ext (x86CertCallConvTable_of_base hCc) hChk
    (X86AtomEnvExtOk.ofBase hEnv hBase)

/-- Placement-generic lowering theorem for `tailAlloca = true` certificates (sharded variant):
    produces `LowerCertTailAlloca` for `cert.l2Fn` when tail-callee preconditions reclaim
    `midAllocaRes` before jumping to the tail callee. -/
theorem x86LowerCert_of_shards_tailAlloca
    {runCfg : X86.RunCfg} {lm : LeakModel} [IsErasedLeakModel lm] {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : (AllocaId → BitVec 64) → ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    {cert : X86AtomCert} {cc : CallConv X86Loc}
    (hCc : x86CertCallConvTable.lookup cert.ccId = some cc)
    (hHdr : checkX86AtomCertHeaderTailAlloca cert lm = true)
    (hBlocks : L0L1BlocksOk (x86AtomCheckData cert lm) cert.machCfg cert.l1Fn)
    (hEnv : X86AtomEnvTailAllocaOk runCfg lm tls ctx pl envCtx calleeStack cert) :
    LowerCertTailAlloca runCfg (pl.atomAddr cert.atom.id) ctx envCtx cc cert.stackNeed lm tls
      cert.abPred cert.l2Fn := by
  have hL1 := x86L1LowerCert_of_shards_tailAlloca hCc hHdr hBlocks hEnv
  rcases x86Cert_l2_refines hCc hHdr with ⟨hRef, hAllocasEq⟩
  intro rb retAddr cap post tailPost hsp hdf hcap
  obtain ⟨ab, hab, hReach⟩ := hL1 rb retAddr cap post tailPost hsp hdf hcap
  refine ⟨ab, hab, X86.Reaches.mono_pre (sep_mono6_r ?_) hReach⟩
  rw [hAllocasEq]
  exact X86.sepImp_intro (X86.Entails.trans (X86.sepImp_mp _ _) (x86Cert_wp_refines hRef))

/-- Placement-generic lowering theorem for `tailAlloca = true` certificates (single-file variant). -/
theorem x86LowerCert_of_check_tailAlloca
    {runCfg : X86.RunCfg} {lm : LeakModel} [IsErasedLeakModel lm] {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : (AllocaId → BitVec 64) → ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    {cert : X86AtomCert} {cc : CallConv X86Loc}
    (hCc : x86CertCallConvTable.lookup cert.ccId = some cc)
    (hChk : checkX86AtomCertTailAlloca cert lm = true)
    (hEnv : X86AtomEnvTailAllocaOk runCfg lm tls ctx pl envCtx calleeStack cert) :
    LowerCertTailAlloca runCfg (pl.atomAddr cert.atom.id) ctx envCtx cc cert.stackNeed lm tls
      cert.abPred cert.l2Fn := by
  have hHdr : checkX86AtomCertHeaderTailAlloca cert lm = true := by
    simp only [checkX86AtomCertTailAlloca, checkL0L1, x86AtomCheckDataTailAlloca, Bool.and_eq_true] at hChk; exact hChk.1
  exact x86LowerCert_of_shards_tailAlloca hCc hHdr
    (l0L1BlocksOk_of_check (x86AtomCheckDataTailAlloca cert lm) cert.machCfg cert.l1Fn hChk) hEnv

/-- Lift a `LowerCertTailAlloca` judgment + IR proof into a standard `ProofLib.X86.ABI.FnSpecAt`. -/
theorem LowerCertTailAlloca.toFnSpecAt
    {runCfg : X86.RunCfg} {entryAddr : BitVec 64} {ctx : X86.SepProp}
    {envCtx : (AllocaId → BitVec 64) → ProofLib.X86.V4.X86EnvCtx}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn} {fnSpec : FnSpec}
    (hLower : LowerCertTailAlloca runCfg entryAddr ctx envCtx fnSpec.cc fnSpec.stackNeed
      fnSpec.lm fnSpec.tls abPred fn)
    (hWp : ∀ (ab : AllocaId → BitVec 64) (args : List Val), abPred ab →
      (fnSpec.spec.pre args ∗ midAllocaRes x86V4Arch.logic fn.allocas ab) ⊢
        wpFnTerm x86V4Arch fnSpec.lm (envCtx ab) (mkCallCfg fnSpec.tls) fn ab
          (fun rets => |==> (midAllocaRes x86V4Arch.logic fn.allocas ab ∗ fnSpec.spec.post args rets))
          (fun rets => |==> fnSpec.spec.post args rets)
          (fun o _ => runCfg.onExit o) args) :
    FnSpecAt runCfg entryAddr ctx fnSpec := by
  intro rb retAddr cap hsp hdf hcap
  obtain ⟨ab, hab, hReach⟩ := hLower rb retAddr cap
    (fnSpec.spec.post (readCallConvArgs fnSpec.cc rb))
    (fnSpec.spec.post (readCallConvArgs fnSpec.cc rb)) hsp hdf hcap
  refine X86.Reaches.conseq (sep_mono6_r (X86.sepImp_intro (hWp ab (readCallConvArgs fnSpec.cc rb) hab)))
    (fun pc' => X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' =>
      X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepOr_elim X86.Entails.rfl X86.Entails.rfl)))))) hReach

/-- Placement-generic lowering theorem exposing `ab 0 = rb.readReg64 .rsp - BitVec.ofNat 64 cert.frameSize`
    (extended ABI sharded variant). -/
theorem x86LowerCert_of_shards_ext_sp
    {runCfg : X86.RunCfg} {lm : LeakModel} [IsErasedLeakModel lm] {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    {cert : X86AtomCert} {cc : CallConv X86Loc}
    (hCc : x86CertCallConvTable.lookup cert.ccId = some cc)
    (hHdr : checkX86AtomCertHeader cert lm = true)
    (hBlocks : L0L1BlocksOk (x86AtomCheckData cert lm) cert.machCfg cert.l1Fn)
    (hEnv : X86AtomEnvExtOk runCfg lm tls ctx pl envCtx calleeStack cert) :
    LowerCertSp runCfg (pl.atomAddr cert.atom.id) ctx envCtx cc cert.stackNeed cert.frameSize
      lm tls cert.abPred cert.l2Fn := by
  rcases checkX86AtomCertHeader_to_tailAlloca hCc hHdr with ⟨hHdrT, hNoTA, hAzNil⟩
  rcases x86Cert_l2_refines hCc hHdrT with ⟨hRef, hAllocasEq⟩
  intro rb retAddr cap post tailPost hsp hdf hcap
  have hReach := x86L1LowerCert_of_shards_core_sp (envCtx := fun _ => envCtx)
    (tailWrap := fun ab tp rets => |==> (midAllocaRes x86V4Arch.logic cert.l1Fn.allocas ab ∗ tp rets))
    hCc hHdrT hBlocks (fun _ _ _ => X86.bupd_mono (X86.sepConj_elim_right _ _))
    (fun _ _ => X86StreamEnvOk.ofExt hNoTA hAzNil hEnv) rb retAddr cap post tailPost hsp hdf hcap
  rw [hAllocasEq]
  refine X86.Reaches.mono_pre (sep_mono6_r ?_) hReach
  exact X86.sepImp_intro (X86.sepImp_intro (X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepImp_mp _ _))
    (X86.Entails.trans (X86.sepImp_mp _ _)
      (X86.Entails.trans (x86Cert_wp_refines hRef) (uninitBupd_intro x86V4Arch.logic _)))))

/-- Placement-generic lowering theorem exposing `ab 0 = rb.readReg64 .rsp - BitVec.ofNat 64 cert.frameSize`
    (extended ABI single-file variant). -/
theorem x86LowerCert_of_check_ext_sp
    {runCfg : X86.RunCfg} {lm : LeakModel} [IsErasedLeakModel lm] {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    {cert : X86AtomCert} {cc : CallConv X86Loc}
    (hCc : x86CertCallConvTable.lookup cert.ccId = some cc)
    (hChk : checkX86AtomCert cert lm = true)
    (hEnv : X86AtomEnvExtOk runCfg lm tls ctx pl envCtx calleeStack cert) :
    LowerCertSp runCfg (pl.atomAddr cert.atom.id) ctx envCtx cc cert.stackNeed cert.frameSize
      lm tls cert.abPred cert.l2Fn := by
  have hHdr : checkX86AtomCertHeader cert lm = true := by
    simp only [checkX86AtomCert, checkL0L1, x86AtomCheckData, Bool.and_eq_true] at hChk; exact hChk.1
  exact x86LowerCert_of_shards_ext_sp hCc hHdr
    (l0L1BlocksOk_of_check (x86AtomCheckData cert lm) cert.machCfg cert.l1Fn hChk) hEnv

/-- Placement-generic `tailAlloca` lowering theorem exposing
    `ab 0 = rb.readReg64 .rsp - BitVec.ofNat 64 cert.frameSize` (sharded variant). -/
theorem x86LowerCert_of_shards_tailAlloca_sp
    {runCfg : X86.RunCfg} {lm : LeakModel} [IsErasedLeakModel lm] {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : (AllocaId → BitVec 64) → ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    {cert : X86AtomCert} {cc : CallConv X86Loc}
    (hCc : x86CertCallConvTable.lookup cert.ccId = some cc)
    (hHdr : checkX86AtomCertHeaderTailAlloca cert lm = true)
    (hBlocks : L0L1BlocksOk (x86AtomCheckData cert lm) cert.machCfg cert.l1Fn)
    (hEnv : X86AtomEnvTailAllocaOk runCfg lm tls ctx pl envCtx calleeStack cert) :
    LowerCertTailAllocaSp runCfg (pl.atomAddr cert.atom.id) ctx envCtx cc cert.stackNeed cert.frameSize
      lm tls cert.abPred cert.l2Fn := by
  rcases x86Cert_l2_refines hCc hHdr with ⟨hRef, hAllocasEq⟩
  intro rb retAddr cap post tailPost hsp hdf hcap
  have hReach := x86L1LowerCert_of_shards_core_sp (envCtx := envCtx) (tailWrap := fun _ tp rets => |==> tp rets)
    hCc hHdr hBlocks (fun _ _ _ => X86.Entails.rfl) (fun _ hAb => X86StreamEnvOk.ofTailAlloca hAb hEnv)
    rb retAddr cap post tailPost hsp hdf hcap
  rw [hAllocasEq]
  refine X86.Reaches.mono_pre (sep_mono6_r ?_) hReach
  exact X86.sepImp_intro (X86.sepImp_intro (X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepImp_mp _ _))
    (X86.Entails.trans (X86.sepImp_mp _ _)
      (X86.Entails.trans (x86Cert_wp_refines hRef) (uninitBupd_intro x86V4Arch.logic _)))))

/-- Placement-generic `tailAlloca` lowering theorem exposing
    `ab 0 = rb.readReg64 .rsp - BitVec.ofNat 64 cert.frameSize` (single-file variant). -/
theorem x86LowerCert_of_check_tailAlloca_sp
    {runCfg : X86.RunCfg} {lm : LeakModel} [IsErasedLeakModel lm] {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : (AllocaId → BitVec 64) → ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    {cert : X86AtomCert} {cc : CallConv X86Loc}
    (hCc : x86CertCallConvTable.lookup cert.ccId = some cc)
    (hChk : checkX86AtomCertTailAlloca cert lm = true)
    (hEnv : X86AtomEnvTailAllocaOk runCfg lm tls ctx pl envCtx calleeStack cert) :
    LowerCertTailAllocaSp runCfg (pl.atomAddr cert.atom.id) ctx envCtx cc cert.stackNeed cert.frameSize
      lm tls cert.abPred cert.l2Fn := by
  have hHdr : checkX86AtomCertHeaderTailAlloca cert lm = true := by
    simp only [checkX86AtomCertTailAlloca, checkL0L1, x86AtomCheckDataTailAlloca, Bool.and_eq_true] at hChk; exact hChk.1
  exact x86LowerCert_of_shards_tailAlloca_sp hCc hHdr
    (l0L1BlocksOk_of_check (x86AtomCheckDataTailAlloca cert lm) cert.machCfg cert.l1Fn hChk) hEnv

/-- Lift a `LowerCertTailAllocaSp` judgment + IR proof into a standard `ProofLib.X86.ABI.FnSpecAt`. -/
theorem LowerCertTailAllocaSp.toFnSpecAt
    {runCfg : X86.RunCfg} {entryAddr : BitVec 64} {ctx : X86.SepProp}
    {envCtx : (AllocaId → BitVec 64) → ProofLib.X86.V4.X86EnvCtx}
    {frameSize : Nat} {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn} {fnSpec : FnSpec}
    (hLower : LowerCertTailAllocaSp runCfg entryAddr ctx envCtx fnSpec.cc fnSpec.stackNeed
      frameSize fnSpec.lm fnSpec.tls abPred fn)
    (hWp : ∀ (rb : X86Regs),
      let ab : AllocaId → BitVec 64 :=
        if fn.allocas.isEmpty then fun _ => 0#64
        else fun _ => rb.readReg64 .rsp - BitVec.ofNat 64 frameSize
      abPred ab →
      (fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb) ∗ midAllocaRes x86V4Arch.logic fn.allocas ab) ⊢
        wpFnTerm x86V4Arch fnSpec.lm (envCtx ab) (mkCallCfg fnSpec.tls) fn ab
          (fun rets => |==> (midAllocaRes x86V4Arch.logic fn.allocas ab ∗ fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) rets))
          (fun rets => |==> fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) rets)
          (fun o _ => runCfg.onExit o) (readCallConvArgs fnSpec.cc rb)) :
    FnSpecAt runCfg entryAddr ctx fnSpec := by
  intro rb retAddr cap hsp hdf hcap
  have hReach := hLower rb retAddr cap
    (fnSpec.spec.post (readCallConvArgs fnSpec.cc rb))
    (fnSpec.spec.post (readCallConvArgs fnSpec.cc rb)) hsp hdf hcap
  refine X86.Reaches.conseq (sep_mono6_r (X86.sepImp_intro (X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _))
    (X86.pure_sepConj_elim_left fun hab => X86.sepImp_intro (hWp rb hab)))))
    (fun pc' => X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' =>
      X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepOr_elim X86.Entails.rfl X86.Entails.rfl)))))) hReach

/-- Lift a `LowerCertSp` judgment + IR proof into a standard `ProofLib.X86.ABI.FnSpecAt`. -/
theorem LowerCertSp.toFnSpecAt
    {runCfg : X86.RunCfg} {entryAddr : BitVec 64} {ctx : X86.SepProp}
    {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {frameSize : Nat} {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn} {fnSpec : FnSpec}
    (hLower : LowerCertSp runCfg entryAddr ctx envCtx fnSpec.cc fnSpec.stackNeed
      frameSize fnSpec.lm fnSpec.tls abPred fn)
    (hWp : ∀ (rb : X86Regs),
      let ab : AllocaId → BitVec 64 :=
        if fn.allocas.isEmpty then fun _ => 0#64
        else fun _ => rb.readReg64 .rsp - BitVec.ofNat 64 frameSize
      abPred ab →
      (fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb) ∗ midAllocaRes x86V4Arch.logic fn.allocas ab) ⊢
        wpFnTerm x86V4Arch fnSpec.lm envCtx (mkCallCfg fnSpec.tls) fn ab
          (fun rets => |==> (midAllocaRes x86V4Arch.logic fn.allocas ab ∗ fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) rets))
          (fun rets => |==> (midAllocaRes x86V4Arch.logic fn.allocas ab ∗ fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) rets))
          (fun o _ => runCfg.onExit o) (readCallConvArgs fnSpec.cc rb)) :
    FnSpecAt runCfg entryAddr ctx fnSpec := by
  intro rb retAddr cap hsp hdf hcap
  have hReach := hLower rb retAddr cap
    (fnSpec.spec.post (readCallConvArgs fnSpec.cc rb))
    (fnSpec.spec.post (readCallConvArgs fnSpec.cc rb)) hsp hdf hcap
  refine X86.Reaches.conseq (sep_mono6_r (X86.sepImp_intro (X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _))
    (X86.pure_sepConj_elim_left fun hab => X86.sepImp_intro (hWp rb hab)))))
    (fun pc' => X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' =>
      X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepOr_elim X86.Entails.rfl X86.Entails.rfl)))))) hReach

end

end ProofLib.X86.Lowering
