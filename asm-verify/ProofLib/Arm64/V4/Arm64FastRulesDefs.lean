/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64FastHelpers
public import ProofLib.Arm64.V4.Arm64AtomTypes
public import ProofLib.Arm64.V4.Arm64RulesAlu
public import ProofLib.Arm64.V4.Arm64RulesFlags
public import ProofLib.Arm64.V4.Arm64RulesCtrl

/-!
# Fast-State Cert 1 ALU, Island, Flag/CSEL, & Control-Flow Checker Definitions (`ProofLib.Arm64.V4.Arm64FastRulesDefs`)

Pure `@[expose]` fast-state checker definitions shared between `Arm64AtomBridge.Checkers`
and the soundness proofs in `ProofLib.Arm64.V4.Arm64FastRules`.

- **Layer / Role**: AArch64 V4 L0 → L1 fast checker definitions (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V4

open _root_.Arm64
open ProofLib.V4
open ProofLib.V4.L1

public section

/-- Fast `aluReadReg` over `FastLocMap`, avoiding `arm64GprLoc?` / `arm64RegOrSpLoc?` `dite`. -/
@[expose] def aluReadRegFast (w : W) (allowSp : Bool) (r : Reg) (fm : FastLocMap)
    (ops : List Op) : Option (List Op × AluRef) :=
  if arm64IsZr r then
    some (aluEmit ops (.const w (BitVec.ofNat w.bits 0)) [])
  else
    match fm.lookupReg allowSp r with
    | none => none
    | some v =>
        match w with
        | .w64 => some (ops, .orig v)
        | .w8 | .w16 | .w32 => some (aluEmit ops (.trunc .w64 w) [.orig v])

@[expose] def aluExtendRegFast (dstW : W) (r : Reg) (ext : ExtendType)
    (fm : FastLocMap) (ops : List Op) : Option (List Op × AluRef) :=
  let (srcW, signed) : W × Bool := match ext with
    | .UXTB => (.w8, false) | .UXTH => (.w16, false)
    | .UXTW => (.w32, false) | .UXTX => (dstW, false)
    | .SXTB => (.w8, true) | .SXTH => (.w16, true)
    | .SXTW => (.w32, true) | .SXTX => (dstW, true)
  match aluReadRegFast srcW false r fm ops with
  | none => none
  | some (ops, raw) =>
      if arm64WEq srcW dstW then some (ops, raw)
      else if signed then some (aluEmit ops (.sext srcW dstW) [raw])
      else some (aluEmit ops (.zext srcW dstW) [raw])

@[expose] def aluBitfieldOpsFast (w : RegWidth) (op : BitfieldOp) (rn : Reg)
    (immr imms : Nat) (fm : FastLocMap) : Option (List Op) :=
  let iw := arm64RegWidthToW w
  let N := iw.bits
  let r := immr % N
  let s := imms % N
  match op with
  | .BFM => none
  | .UBFM =>
      match aluReadRegFast iw false rn fm [] with
      | none => none
      | some (ops, src) =>
          if s + 1 == N then
            let (ops, shV) := aluEmit ops (.const iw (BitVec.ofNat iw.bits r)) []
            let (ops, res) := aluEmit ops (.bin .lshr iw) [src, shV]
            some (aluFinishGpr w ops res)
          else if r > s && s + 1 == r then
            let (ops, shV) := aluEmit ops (.const iw (BitVec.ofNat iw.bits (N - r))) []
            let (ops, res) := aluEmit ops (.bin .shl iw) [src, shV]
            some (aluFinishGpr w ops res)
          else if s ≥ r then
            let len := s - r + 1
            let mask := BitVec.ofNat iw.bits (Nat.shiftLeft 1 len - 1)
            let (ops, base) :=
              if r == 0 then (ops, src)
              else
                let (ops, shV) := aluEmit ops (.const iw (BitVec.ofNat iw.bits r)) []
                aluEmit ops (.bin .lshr iw) [src, shV]
            let (ops, mV) := aluEmit ops (.const iw mask) []
            let (ops, res) := aluEmit ops (.bin .and iw) [base, mV]
            some (aluFinishGpr w ops res)
          else
            let len := s + 1
            let pos := N - r
            let mask := BitVec.ofNat iw.bits (Nat.shiftLeft 1 len - 1)
            let (ops, mV) := aluEmit ops (.const iw mask) []
            let (ops, masked) := aluEmit ops (.bin .and iw) [src, mV]
            let (ops, pV) := aluEmit ops (.const iw (BitVec.ofNat iw.bits pos)) []
            let (ops, res) := aluEmit ops (.bin .shl iw) [masked, pV]
            some (aluFinishGpr w ops res)
  | .SBFM =>
      match aluReadRegFast iw false rn fm [] with
      | none => none
      | some (ops, src) =>
          if s + 1 == N then
            let (ops, shV) := aluEmit ops (.const iw (BitVec.ofNat iw.bits r)) []
            let (ops, res) := aluEmit ops (.bin .ashr iw) [src, shV]
            some (aluFinishGpr w ops res)
          else
            let shlAmt := N - 1 - s
            let ashrAmt := if s ≥ r then N - (s - r + 1) else r - s - 1
            let (ops, lV) := aluEmit ops (.const iw (BitVec.ofNat iw.bits shlAmt)) []
            let (ops, shifted) := aluEmit ops (.bin .shl iw) [src, lV]
            let (ops, rV) := aluEmit ops (.const iw (BitVec.ofNat iw.bits ashrAmt)) []
            let (ops, res) := aluEmit ops (.bin .ashr iw) [shifted, rV]
            some (aluFinishGpr w ops res)

@[expose] def aluBfmOpsFast (w : RegWidth) (rd rn : Reg) (immr imms : Nat)
    (fm : FastLocMap) : Option (List Op) :=
  let iw := arm64RegWidthToW w
  let N := iw.bits
  let r := immr % N
  let s := imms % N
  match aluReadRegFast iw false rd fm [] with
  | none => none
  | some (ops, dst) =>
      match aluReadRegFast iw false rn fm ops with
      | none => none
      | some (ops, src) =>
          if s ≥ r then
            let len := s - r + 1
            let (ops, shifted) :=
              if r == 0 then (ops, src)
              else
                let (ops, shV) := aluEmit ops (.const iw (BitVec.ofNat iw.bits r)) []
                aluEmit ops (.bin .lshr iw) [src, shV]
            let (ops, res) := aluEmit ops (.insertBits iw 0 len) [dst, shifted]
            some (aluFinishGpr w ops res)
          else
            let len := s + 1
            let pos := N - r
            let (ops, res) := aluEmit ops (.insertBits iw pos len) [dst, src]
            some (aluFinishGpr w ops res)

@[expose] def aluExtrOpsFast (w : RegWidth) (rn rm : Reg) (lsb : Nat)
    (fm : FastLocMap) : Option (List Op) :=
  let iw := arm64RegWidthToW w
  let N := iw.bits
  let k := lsb % N
  if k == 0 then
    match aluReadRegFast iw false rm fm [] with
    | none => none
    | some (ops, m) =>
        let (ops, c0) := aluEmit ops (.const iw (BitVec.ofNat iw.bits 0)) []
        let (ops, res) := aluEmit ops (.bin .ror iw) [m, c0]
        some (aluFinishGpr w ops res)
  else if rn == rm then
    match aluReadRegFast iw false rn fm [] with
    | none => none
    | some (ops, n) =>
        let (ops, cK) := aluEmit ops (.const iw (BitVec.ofNat iw.bits k)) []
        let (ops, res) := aluEmit ops (.bin .ror iw) [n, cK]
        some (aluFinishGpr w ops res)
  else
    match aluReadRegFast iw false rn fm [] with
    | none => none
    | some (ops, n) =>
        match aluReadRegFast iw false rm fm ops with
        | none => none
        | some (ops, m) =>
            let (ops, cK) := aluEmit ops (.const iw (BitVec.ofNat iw.bits k)) []
            let (ops, lo) := aluEmit ops (.bin .lshr iw) [m, cK]
            let (ops, cNK) := aluEmit ops (.const iw (BitVec.ofNat iw.bits (N - k))) []
            let (ops, hi) := aluEmit ops (.bin .shl iw) [n, cNK]
            let (ops, res) := aluEmit ops (.bin .or iw) [lo, hi]
            some (aluFinishGpr w ops res)

@[expose] def aluDataProc1OpsFast (w : RegWidth) (op : DataProc1Op) (rn : Reg)
    (fm : FastLocMap) : Option (List Op) :=
  let iw := arm64RegWidthToW w
  match aluReadRegFast iw false rn fm [] with
  | none => none
  | some (ops, v) =>
      match op with
      | .RBIT =>
          let (ops, res) := aluEmit ops (.un .rbit iw) [v]
          some (aluFinishGpr w ops res)
      | .CLZ =>
          let (ops, res) := aluEmit ops (.un .clz iw) [v]
          some (aluFinishGpr w ops res)
      | .REV =>
          let (ops, res) := aluEmit ops (.un .bswap iw) [v]
          some (aluFinishGpr w ops res)
      | .REV32 =>
          match w with
          | .W32 =>
              let (ops, res) := aluEmit ops (.un .bswap .w32) [v]
              some (aluFinishGpr .W32 ops res)
          | .W64 =>
              let (ops, lo32) := aluEmit ops (.trunc .w64 .w32) [v]
              let (ops, loSw) := aluEmit ops (.un .bswap .w32) [lo32]
              let (ops, c32) := aluEmit ops (.const .w64 32#64) []
              let (ops, hi64) := aluEmit ops (.bin .lshr .w64) [v, c32]
              let (ops, hi32) := aluEmit ops (.trunc .w64 .w32) [hi64]
              let (ops, hiSw) := aluEmit ops (.un .bswap .w32) [hi32]
              let (ops, loExt) := aluEmit ops (.zext .w32 .w64) [loSw]
              let (ops, hiExt) := aluEmit ops (.zext .w32 .w64) [hiSw]
              let (ops, res) := aluEmit ops (.insertBits .w64 32 32) [loExt, hiExt]
              some (aluFinishGpr .W64 ops res)
      | .REV16 =>
          let maskVal : BitVec iw.bits := BitVec.ofNat iw.bits 0x00ff00ff00ff00ff
          let (ops, mask) := aluEmit ops (.const iw maskVal) []
          let (ops, eight) := aluEmit ops (.const iw (BitVec.ofNat iw.bits 8)) []
          let (ops, loB) := aluEmit ops (.bin .and iw) [v, mask]
          let (ops, loShl) := aluEmit ops (.bin .shl iw) [loB, eight]
          let (ops, hiShr) := aluEmit ops (.bin .lshr iw) [v, eight]
          let (ops, hiB) := aluEmit ops (.bin .and iw) [hiShr, mask]
          let (ops, res) := aluEmit ops (.bin .or iw) [loShl, hiB]
          some (aluFinishGpr w ops res)
      | .CLS => none

/-- Direct-prefix GPR-destination ALU check on `FastStepState` with zero `dite` / `List.take`. -/
@[expose] def arm64AluGprCheckFast (cc : CallConv Arm64Loc) (rd : Reg) (fst : FastStepState)
    (remOps : List Op) (expOps? : Option (List Op)) : Option (FastStepState × List Op) :=
  match rd with
  | .xzr => some (fst, remOps)
  | .sp => none
  | .gpr idx =>
      let n := idx.toNat
      match Nat.beq n 31 with
      | true => some (fst, remOps)
      | false =>
          if canWriteGprIdxFast cc fst n then
            match expOps? with
            | none => none
            | some expOps =>
                match stripPrefixOps? remOps expOps with
                | none => none
                | some opsRest =>
                    some ({ fst with flm := (fst.flm.shift expOps.length).setGprIdx n 0 }, opsRest)
          else none

/-- Fast pure `Arm64Raw` island check on `FastStepState` (zero `PreservedMap`/`LocMap` scans). -/
@[expose] def arm64CheckIslandFastState (lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : _root_.Arm64.Instr) (fst : FastStepState) (op : Op) : Option FastStepState :=
  match op with
  | .isaRaw r' argVars =>
      match arm64RawClassify insn with
      | some (r, inLocs, outLocs) =>
          if Nat.beq r r' &&
              maskDisjointInReg fst.inRegMask outLocs &&
              retAddrDisjointFast cc fst.retState outLocs &&
              Arm64Loc.eligibleIslandLocs inLocs &&
              Arm64Loc.eligibleIslandLocs outLocs then
            match arm64RawTable r, fst.flm.resolveLocsFast inLocs with
            | some (_eff, timing, retTys), some expectedArgs =>
                if arm64NatListEq argVars expectedArgs &&
                    Nat.beq outLocs.length retTys.length then
                  match lm, timing with
                  | .traced, .varTime => none
                  | _, _ => some { fst with flm := fst.flm.pushLocs outLocs }
                else none
            | _, _ => none
          else none
      | none => none
  | _ => none

/-- Whether `remOps` starts with a zero-arg `allocaAddr` pure op (SP-alloca path). -/
@[expose] def isAllocaOpHead : List Op → Bool
  | .pure (.allocaAddr _ _) [] :: _ => true
  | _ => false

/-- Whether `remOps` starts with a zero-arg `allocaAddr` pure op NOT followed by a spill-demote
    `[const .w64 imm, bin .add .w64 ...]` pair, guaranteeing `checkSpillDemotePrefix` returns `none`
    even when `st.spills` is non-empty. -/
@[expose] def isDirectAllocaMemHead : List Op → Bool
  | .pure (.allocaAddr _ _) [] :: .pure (.const .w64 _) [] :: .pure (.bin .add .w64) _ :: _ => false
  | .pure (.allocaAddr _ _) [] :: _ => true
  | _ => false

/-- Fast single-instruction ALU & pure `Arm64Raw` island checker on `FastStepState`.
    Returns `some (fst', opsRest)` directly from `remOps` without `arm64SplitAtNat` or `LocMap` walks.
    Leaves `.sysReg`, `.addSubImm` with `rd = .sp` or leading `.allocaAddr`, and memory/flag/ctrl
    instructions to their dedicated checkers (`none`). -/
@[expose] def checkArm64AluInsnFast (lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : _root_.Arm64.Instr) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  match insn with
  | .nop => some (fst, remOps)
  | .hint imm => if isPureNopHint imm then some (fst, remOps) else none
  | .prfm _ _ | .prfmLit _ _ =>
      match lm with
      | .erased => some (fst, remOps)
      | .traced => none
  | .barrier crm op2 =>
      if (op2 == 4#3 && (crm == 0xb#4 || crm == 0x3#4 || crm == 0xf#4)) || op2 == 6#3 then none
      else some (fst, remOps)
  | .addSubImm w op rd rn imm12 shift12 =>
      match op with
      | .ADD | .SUB =>
          match rd with
          | .sp => none
          | _ =>
              if isAllocaOpHead remOps then none
              else
                let bop : BinOp := match op with | .ADD => .add | _ => .sub
                let iw := arm64RegWidthToW w
                let exp? :=
                  match aluReadRegFast iw true rn fst.flm [] with
                  | none => none
                  | some (b, lhs) =>
                      let imm64 : BitVec 64 :=
                        if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
                      let (b, rhs) := aluEmit b (.const iw (imm64.truncate iw.bits)) []
                      let (b, res) := aluEmit b (.bin bop iw) [lhs, rhs]
                      some (aluFinishGpr w b res)
                arm64AluGprCheckFast cc rd fst remOps exp?
      | .ADDS | .SUBS => none
  | .addSubShift w op rd rn rm sh amt =>
      match op with
      | .ADD | .SUB =>
          let bop : BinOp := match op with | .ADD => .add | _ => .sub
          let iw := arm64RegWidthToW w
          let exp? :=
            match aluReadRegFast iw false rn fst.flm [] with
            | none => none
            | some (b, lhs) =>
                match aluReadRegFast iw false rm fst.flm b with
                | none => none
                | some (b, rhsRaw) =>
                    let (b, rhs) := aluApplyShift iw b rhsRaw sh amt
                    let (b, res) := aluEmit b (.bin bop iw) [lhs, rhs]
                    some (aluFinishGpr w b res)
          arm64AluGprCheckFast cc rd fst remOps exp?
      | .ADDS | .SUBS => none
  | .addSubExt w op rd rn rm ext amt =>
      match op with
      | .ADD | .SUB =>
          let bop : BinOp := match op with | .ADD => .add | _ => .sub
          let iw := arm64RegWidthToW w
          if Nat.blt amt iw.bits then
            let exp? :=
              match aluReadRegFast iw true rn fst.flm [] with
              | none => none
              | some (b, lhs) =>
                  match aluExtendRegFast iw rm ext fst.flm b with
                  | none => none
                  | some (b, extV) =>
                      let (b, rhs) := aluApplyShift iw b extV .LSL amt
                      let (b, res) := aluEmit b (.bin bop iw) [lhs, rhs]
                      some (aluFinishGpr w b res)
            arm64AluGprCheckFast cc rd fst remOps exp?
          else none
      | .ADDS | .SUBS => none
  | .logicalImm w op rd rn mask =>
      match op with
      | .ANDS | .BICS => none
      | _ =>
          let iw := arm64RegWidthToW w
          let exp? :=
            match aluReadRegFast iw false rn fst.flm [] with
            | none => none
            | some (b, lhs) =>
                let (b, rhs) := aluEmit b (.const iw (mask.truncate iw.bits)) []
                aluLogicalCombine w op b lhs rhs
          arm64AluGprCheckFast cc rd fst remOps exp?
  | .logicalShift w op rd rn rm sh amt =>
      match op with
      | .ANDS | .BICS => none
      | _ =>
          let iw := arm64RegWidthToW w
          let exp? :=
            match aluReadRegFast iw false rn fst.flm [] with
            | none => none
            | some (b, lhs) =>
                match aluReadRegFast iw false rm fst.flm b with
                | none => none
                | some (b, rhsRaw) =>
                    let (b, rhs) := aluApplyShift iw b rhsRaw sh amt
                    aluLogicalCombine w op b lhs rhs
          arm64AluGprCheckFast cc rd fst remOps exp?
  | .dataProc2 w op rd rn rm =>
      let iw := arm64RegWidthToW w
      let bop : BinOp := match op with
        | .UDIV => .udiv | .SDIV => .sdiv
        | .LSLV => .shl | .LSRV => .lshr | .ASRV => .ashr | .RORV => .ror
      let exp? :=
        match aluReadRegFast iw false rn fst.flm [] with
        | none => none
        | some (b, lhs) =>
            match aluReadRegFast iw false rm fst.flm b with
            | none => none
            | some (b, rhs) =>
                let (b, res) := aluEmit b (.bin bop iw) [lhs, rhs]
                some (aluFinishGpr w b res)
      arm64AluGprCheckFast cc rd fst remOps exp?
  | .dataProc3 w op rd rn rm ra =>
      match op with
      | .MADD | .MSUB =>
          let iw := arm64RegWidthToW w
          let bop : BinOp := match op with | .MSUB => .sub | _ => .add
          let exp? :=
            match aluReadRegFast iw false rn fst.flm [] with
            | none => none
            | some (b, n) =>
                match aluReadRegFast iw false rm fst.flm b with
                | none => none
                | some (b, m) =>
                    match aluReadRegFast iw false ra fst.flm b with
                    | none => none
                    | some (b, a) =>
                        let (b, prod) := aluEmit b (.bin .mul iw) [n, m]
                        let (b, res) := aluEmit b (.bin bop iw) [a, prod]
                        some (aluFinishGpr w b res)
          arm64AluGprCheckFast cc rd fst remOps exp?
      | .SMADDL | .SMSUBL | .UMADDL | .UMSUBL =>
          match w with
          | .W64 =>
              let signed : Bool := match op with | .SMADDL | .SMSUBL => true | _ => false
              let bop : BinOp := match op with | .SMSUBL | .UMSUBL => .sub | _ => .add
              let extOp : CorePureOp := if signed then .sext .w32 .w64 else .zext .w32 .w64
              let exp? :=
                match aluReadRegFast .w32 false rn fst.flm [] with
                | none => none
                | some (b, n32) =>
                    match aluReadRegFast .w32 false rm fst.flm b with
                    | none => none
                    | some (b, m32) =>
                        let (b, n64) := aluEmit b extOp [n32]
                        let (b, m64) := aluEmit b extOp [m32]
                        match aluReadRegFast .w64 false ra fst.flm b with
                        | none => none
                        | some (b, a64) =>
                            let (b, prod) := aluEmit b (.bin .mul .w64) [n64, m64]
                            let (b, res) := aluEmit b (.bin bop .w64) [a64, prod]
                            some (aluFinishGpr .W64 b res)
              arm64AluGprCheckFast cc rd fst remOps exp?
          | .W32 => none
      | .SMULH | .UMULH =>
          match w with
          | .W32 => none
          | .W64 =>
              if arm64IsZr rd then some (fst, remOps)
              else match rd with
              | .sp => none
              | _ =>
                  match remOps with
                  | op0@(.isaRaw _ _) :: rest =>
                      match arm64CheckIslandFastState lm cc insn fst op0 with
                      | some fst' => some (fst', rest)
                      | none => none
                  | _ =>
                      let bop : BinOp := match op with | .SMULH => .mulhS | _ => .mulhU
                      let exp? :=
                        match aluReadRegFast .w64 false rn fst.flm [] with
                        | none => none
                        | some (b, n) =>
                            match aluReadRegFast .w64 false rm fst.flm b with
                            | none => none
                            | some (b, m) =>
                                let (b, res) := aluEmit b (.bin bop .w64) [n, m]
                                some (aluFinishGpr .W64 b res)
                      arm64AluGprCheckFast cc rd fst remOps exp?
  | .moveWide w op rd imm16 hw =>
      let iw := arm64RegWidthToW w
      let shifted64 : BitVec 64 := (imm16.zeroExtend 64) <<< hw
      let exp? :=
        match op with
        | .MOVZ =>
            let (b, res) := aluEmit [] (.const iw (shifted64.truncate iw.bits)) []
            some (aluFinishGpr w b res)
        | .MOVN =>
            let (b, res) := aluEmit [] (.const iw ((~~~shifted64).truncate iw.bits)) []
            some (aluFinishGpr w b res)
        | .MOVK =>
            if Nat.ble (Nat.add hw 16) iw.bits then
              match aluReadRegFast iw false rd fst.flm [] with
              | none => none
              | some (b, base) =>
                  let (b, piece) := aluEmit b (.const iw (imm16.zeroExtend iw.bits)) []
                  let (b, res) := aluEmit b (.insertBits iw hw 16) [base, piece]
                  some (aluFinishGpr w b res)
            else none
      arm64AluGprCheckFast cc rd fst remOps exp?
  | .bitfield w op rd rn immr imms =>
      let exp? := match op with
        | .BFM => aluBfmOpsFast w rd rn immr imms fst.flm
        | _ => aluBitfieldOpsFast w op rn immr imms fst.flm
      arm64AluGprCheckFast cc rd fst remOps exp?
  | .extr w rd rn rm lsb =>
      arm64AluGprCheckFast cc rd fst remOps (aluExtrOpsFast w rn rm lsb fst.flm)
  | .dataProc1 w op rd rn =>
      arm64AluGprCheckFast cc rd fst remOps (aluDataProc1OpsFast w op rn fst.flm)
  | .simdImmShift q op immh immb opc rn rd =>
      match (if immh == 0#4 then arm64SimdModImmConst? lm q op immb opc rn else none) with
      | some val =>
          match remOps with
          | op0 :: rest =>
              if arm64OpEq op0 (.pure (.const128 val) []) &&
                  canWriteVRegIdxFast fst rd.toNat then
                some ({ fst with flm := (fst.flm.shift 1).setVRegIdx rd.toNat 0 }, rest)
              else none
          | [] => none
      | none =>
          match remOps with
          | op0 :: rest =>
              match arm64CheckIslandFastState lm cc insn fst op0 with
              | some fst' => some (fst', rest)
              | none => none
          | [] => none
  | .fmovGprVec .. | .fpDataProc1 .. | .fpDataProc2 .. | .fpDataProc3 .. | .fpImm ..
  | .fpCompare .. | .fpCondCompare .. | .fpFixedConv ..
  | .simdFabdScalar .. | .simdIntToFpScalar .. | .simdFpToIntScalar ..
  | .simdThreeSame .. | .simdTwoRegMisc .. | .simdAcrossLanes .. | .simdPermute ..
  | .simdExt .. | .simdAddpScalar .. | .simdTbl .. | .simdDupScalar ..
  | .simdPmull .. | .simdThreeDiff ..
  | .aes .. | .cryptoSha2Reg .. | .cryptoSha3Reg .. | .cryptoSha512Reg2 .. | .cryptoSha512Reg3 .. =>
      match remOps with
      | op0 :: rest =>
          match arm64CheckIslandFastState lm cc insn fst op0 with
          | some fst' => some (fst', rest)
          | none => none
      | [] => none
  | _ => none

/-! ## 2. Fast Flag-Setting & Branchless Conditional-Select Checker -/

/-- Fast `emitReadReg` over `FastLocMap`, avoiding `arm64RegOrSpLoc?` `dite`. -/
@[expose] def emitReadRegFast (e : FlagEmit) (fm : FastLocMap) (r : Reg) (w : W) :
    Option (FlagEmit × FlagHandle) :=
  match r with
  | .xzr => some (e.push (.const w (BitVec.ofNat w.bits 0)) [])
  | .sp =>
      match fm.lookupGprIdx 31 with
      | none => none
      | some v =>
          if arm64WEq w .w64 then some (e, .base v)
          else some (e.push (.trunc .w64 w) [.base v])
  | .gpr idx =>
      let n := idx.toNat
      match Nat.beq n 31 with
      | true => some (e.push (.const w (BitVec.ofNat w.bits 0)) [])
      | false =>
          match fm.lookupGprIdx n with
          | none => none
          | some v =>
              if arm64WEq w .w64 then some (e, .base v)
              else some (e.push (.trunc .w64 w) [.base v])

@[expose] def emitExtendFast (e : FlagEmit) (fm : FastLocMap) (rm : Reg)
    (ext : ExtendType) (dstW : W) : Option (FlagEmit × FlagHandle) :=
  let srcW := extendSrcW ext dstW
  match emitReadRegFast e fm rm srcW with
  | none => none
  | some (e1, raw) =>
      if arm64WEq srcW dstW then some (e1, raw)
      else if extendSigned ext then some (e1.push (.sext srcW dstW) [raw])
      else some (e1.push (.zext srcW dstW) [raw])

@[expose] def applyFlagLocUpdatesFast (fm : FastLocMap) (depth : Nat)
    (updates : List (Arm64Loc × FlagHandle)) : FastLocMap :=
  updates.foldl (fun acc p => acc.set p.1 (p.2.toVar depth)) (fm.shift depth)

@[expose] def finishFlagRuleFast (cc : CallConv Arm64Loc) (fst : FastStepState)
    (remOps : List Op) (prefixOps : List Op) (fmBase : FastLocMap) (e : FlagEmit)
    (updates : List (Arm64Loc × FlagHandle)) : Option (FastStepState × List Op) :=
  let writtenLocs := updates.map Prod.fst
  if maskDisjointInReg fst.inRegMask writtenLocs &&
      retAddrDisjointFast cc fst.retState writtenLocs then
    match stripPrefixOps? remOps (prefixOps ++ e.opsRev.reverse) with
    | none => none
    | some opsRest =>
        some ({ fst with flm := applyFlagLocUpdatesFast fmBase e.depth updates }, opsRest)
  else none

/-- Fast flag-setting & branchless select checker on `FastStepState`. -/
@[expose] def checkArm64FlagsInsnFast (lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : _root_.Arm64.Instr) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  match insn with
  | .addSubImm w op rd rn imm12 shift12 =>
      if !op.setsFlags then none
      else
        let w' := arm64RegWidthToW w
        match emitReadRegFast {} fst.flm rn w' with
        | none => none
        | some (e1, lhs) =>
            let imm64 : BitVec 64 :=
              if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
            let p2 := e1.push (.const w' (imm64.truncate w'.bits)) []
            match emitAddSubFlags p2.1 w' (op == .SUBS) rd lhs p2.2 with
            | none => none
            | some (e3, updates) => finishFlagRuleFast cc fst remOps [] fst.flm e3 updates
  | .addSubShift w op rd rn rm shift amount =>
      if !op.setsFlags then none
      else
        let w' := arm64RegWidthToW w
        match emitReadRegFast {} fst.flm rn w' with
        | none => none
        | some (e1, lhs) =>
            match emitReadRegFast e1 fst.flm rm w' with
            | none => none
            | some (e2, rhsRaw) =>
                let p3 := emitShift e2 w' rhsRaw shift amount
                match emitAddSubFlags p3.1 w' (op == .SUBS) rd lhs p3.2 with
                | none => none
                | some (e4, updates) => finishFlagRuleFast cc fst remOps [] fst.flm e4 updates
  | .addSubExt w op rd rn rm ext amount =>
      if !op.setsFlags then none
      else
        let w' := arm64RegWidthToW w
        if !(Nat.blt amount w'.bits) then none
        else
          match emitReadRegFast {} fst.flm rn w' with
          | none => none
          | some (e1, lhs) =>
              match emitExtendFast e1 fst.flm rm ext w' with
              | none => none
              | some (e2, rhsExt) =>
                  let p3 := emitShift e2 w' rhsExt .LSL amount
                  match emitAddSubFlags p3.1 w' (op == .SUBS) rd lhs p3.2 with
                  | none => none
                  | some (e4, updates) => finishFlagRuleFast cc fst remOps [] fst.flm e4 updates
  | .logicalImm w op rd rn mask =>
      match op with
      | .ANDS | .BICS =>
          let w' := arm64RegWidthToW w
          match emitReadRegFast {} fst.flm rn w' with
          | none => none
          | some (e1, lhs) =>
              let p2 := e1.push (.const w' (mask.truncate w'.bits)) []
              match emitLogicalFlags p2.1 w' (op == .BICS) rd lhs p2.2 with
              | none => none
              | some (e3, updates) => finishFlagRuleFast cc fst remOps [] fst.flm e3 updates
      | _ => none
  | .logicalShift w op rd rn rm shift amount =>
      match op with
      | .ANDS | .BICS =>
          let w' := arm64RegWidthToW w
          match emitReadRegFast {} fst.flm rn w' with
          | none => none
          | some (e1, lhs) =>
              match emitReadRegFast e1 fst.flm rm w' with
              | none => none
              | some (e2, rhsRaw) =>
                  let p3 := emitShift e2 w' rhsRaw shift amount
                  match emitLogicalFlags p3.1 w' (op == .BICS) rd lhs p3.2 with
                  | none => none
                  | some (e4, updates) => finishFlagRuleFast cc fst remOps [] fst.flm e4 updates
      | _ => none
  | .addSubCarry w op rd rn rm =>
      let w' := arm64RegWidthToW w
      match emitReadRegFast {} fst.flm rn w' with
      | none => none
      | some (e1, lhs) =>
          match emitReadRegFast e1 fst.flm rm w' with
          | none => none
          | some (e2, rhs) =>
              match fst.flm.lookup .flagC with
              | none => none
              | some cVar =>
                  match emitAddSubCarry e2 w' op rd lhs rhs (.base cVar) with
                  | none => none
                  | some (e3, updates) => finishFlagRuleFast cc fst remOps [] fst.flm e3 updates
  | .condCompareReg w isSub rn rm nzcv cond =>
      let w' := arm64RegWidthToW w
      match arm64CondOpsFast cond fst.flm with
      | none => none
      | some (cOps, condVar) =>
          let fm1 := fst.flm.shift cOps.length
          match emitReadRegFast {} fm1 rn w' with
          | none => none
          | some (e1, lhs) =>
              match emitReadRegFast e1 fm1 rm w' with
              | none => none
              | some (e2, rhs) =>
                  let p3 := emitCondCompareFlags e2 w' isSub (.base condVar) lhs rhs nzcv
                  finishFlagRuleFast cc fst remOps cOps fm1 p3.1 p3.2
  | .condCompareImm w isSub rn imm5 nzcv cond =>
      let w' := arm64RegWidthToW w
      match arm64CondOpsFast cond fst.flm with
      | none => none
      | some (cOps, condVar) =>
          let fm1 := fst.flm.shift cOps.length
          match emitReadRegFast {} fm1 rn w' with
          | none => none
          | some (e1, lhs) =>
              let p2 := e1.push (.const w' (imm5.zeroExtend w'.bits)) []
              let p3 := emitCondCompareFlags p2.1 w' isSub (.base condVar) lhs p2.2 nzcv
              finishFlagRuleFast cc fst remOps cOps fm1 p3.1 p3.2
  | .condSelect w op rd rn rm cond =>
      let w' := arm64RegWidthToW w
      match arm64CondOpsFast cond fst.flm with
      | none => none
      | some (cOps, condVar) =>
          let fm1 := fst.flm.shift cOps.length
          match emitReadRegFast {} fm1 rn w' with
          | none => none
          | some (e1, tVal) =>
              match emitReadRegFast e1 fm1 rm w' with
              | none => none
              | some (e2, mVal) =>
                  match emitCondSelect e2 w' op rd (.base condVar) tVal mVal with
                  | none => none
                  | some (e3, updates) => finishFlagRuleFast cc fst remOps cOps fm1 e3 updates
  | .fpCondSelect ftype rm cond rn rd =>
      match lm with
      | .traced => none
      | .erased =>
          match fcselBitcastIds? ftype with
          | none => none
          | some (toScalarId, fromScalarId) =>
              match arm64CondOpsFast (CondCode.ofBits cond) fst.flm with
              | none => none
              | some (cOps, condVar) =>
                  let fm1 := fst.flm.shift cOps.length
                  match fm1.lookupVRegIdx rn.toNat, fm1.lookupVRegIdx rm.toNat with
                  | some rnVar, some rmVar =>
                      let expOps : List Op :=
                        cOps ++
                          [ Op.pure (.select .v128) [condVar, rnVar, rmVar]
                          , Op.isaRaw toScalarId [0]
                          , Op.isaRaw fromScalarId [0] ]
                      if canWriteVRegIdxFast fst rd.toNat then
                        match stripPrefixOps? remOps expOps with
                        | some opsRest =>
                            some ({ fst with flm := (fm1.shift 3).setVRegIdx rd.toNat 0 }, opsRest)
                        | none =>
                            if ftype == 0b01#2 then
                              let p1 := emitFpCondSelect64 {} rd (.base condVar) (.base rnVar) (.base rmVar)
                              finishFlagRuleFast cc fst remOps cOps fm1 p1.1 p1.2
                            else none
                      else none
                  | _, _ => none
  | _ => none

/-! ## 3. Exact-Length Connection to `findArm64InsnSplitFast` -/

/-- Fast `checkLocsVars` over `FastLocMap`. -/
@[expose] def checkLocsVarsFast (fm : FastLocMap) : List Arm64Loc → List VarId → Bool
  | [], [] => true
  | l :: ls, v :: vs =>
      (match fm.lookup l with | some v' => Nat.beq v' v | none => false) &&
        checkLocsVarsFast fm ls vs
  | _, _ => false

/-- Fast `checkTargetArgs` using `IdxTree` for `argVars.reverse` (O(P log P) instead of O(P^2)). -/
@[expose] def checkTargetArgsFast (fm : FastLocMap) (tgtLocs : LocMap Arm64Loc)
    (argVars : List VarId) : Bool :=
  let revTree := IdxTree.ofList argVars.reverse
  tgtLocs.all fun (loc, paramIdx) =>
    match revTree.get? paramIdx, fm.lookup loc with
    | some v, some v' => Nat.beq v' v
    | _, _ => false

/-- Fast `checkFallthroughUndefLocMap` over `FastLocMap`. -/
@[expose] def checkFallthroughUndefFast (tgtLocs : LocMap Arm64Loc) (revArgs : List VarId) :
    FastLocMap → List Op → Option FastLocMap
  | fm, [] => some fm
  | fm, .undef ty :: rest =>
      match findFallthroughUndefLoc revArgs rest.length ty tgtLocs with
      | some loc => checkFallthroughUndefFast tgtLocs revArgs ((fm.shift 1).set loc 0) rest
      | none => none
  | _, _ :: _ => none

/-- Single O(log B) `IdxTree` lookup replacing 5 linear `hints.blocks[tgt]?`/`mcfg.blocks[tgt]?` walks. -/
@[expose] def checkBranchTargetFast (blkTree : IdxTree Arm64AtomBlockHint)
    (fm : FastLocMap) (fst : FastStepState)
    (expectedPc : BitVec 64) (tgt : BlockId) (argVars : List VarId) : Bool :=
  match blkTree.get? tgt with
  | none => false
  | some h =>
      (BitVec.ofNat 64 h.off == expectedPc) &&
      (fst.spOffset == h.spOff) &&
      arm64SavedMapEq fst.savedMap h.saved &&
      SavedLocState.beq fst.retState h.retState &&
      checkTargetArgsFast fm h.entryLocs argVars

/-- Fast 0-instruction fallthrough checker using `IdxTree` and `FastLocMap`. -/
@[expose] def checkArm64FallthroughFast (blkTree : IdxTree Arm64AtomBlockHint)
    (nextPc : BitVec 64) (fst : FastStepState) (ops : List Op) (term : Term) : Bool :=
  match term with
  | .br tgt argVars =>
      match blkTree.get? tgt with
      | none => false
      | some h =>
          match checkFallthroughUndefFast h.entryLocs argVars.reverse fst.flm ops with
          | none => false
          | some fm' =>
              (BitVec.ofNat 64 h.off == nextPc) &&
              (fst.spOffset == h.spOff) &&
              arm64SavedMapEq fst.savedMap h.saved &&
              SavedLocState.beq fst.retState h.retState &&
              checkTargetArgsFast fm' h.entryLocs argVars
  | .unreachable => ops.isEmpty
  | _ => false

/-- Fast `arm64CbzOps` over `FastLocMap`. -/
@[expose] def arm64CbzOpsFast (w : RegWidth) (isNonZero : Bool) (rt : Reg)
    (fm : FastLocMap) : Option (List Op × VarId) :=
  let pred : CmpPred := if isNonZero then .ne else .eq
  match rt with
  | .xzr => some ([.pure (.constBool (!isNonZero)) []], 0)
  | .sp => none
  | .gpr _ =>
      match fm.lookupReg false rt with
      | none => none
      | some rtVar =>
          match w with
          | .W64 => some ([.pure (.const .w64 0#64) [], .pure (.cmp pred .w64) [rtVar + 1, 0]], 0)
          | .W32 => some ([.pure (.trunc .w64 .w32) [rtVar],
                           .pure (.const .w32 0#32) [],
                           .pure (.cmp pred .w32) [1, 0]], 0)

/-- Fast `arm64TbzOps` over `FastLocMap`. -/
@[expose] def arm64TbzOpsFast (isNonZero : Bool) (rt : Reg) (bitPos : Nat)
    (fm : FastLocMap) : Option (List Op × VarId) :=
  if Nat.blt bitPos 64 then
    let pred : CmpPred := if isNonZero then .ne else .eq
    match rt with
    | .xzr => some ([.pure (.constBool (!isNonZero)) []], 0)
    | .sp => none
    | .gpr _ =>
        match fm.lookupReg false rt with
        | none => none
        | some rtVar =>
            let mask : BitVec 64 := 1#64 <<< bitPos
            some ([.pure (.const .w64 mask) [],
                   .pure (.bin .and .w64) [rtVar + 1, 0],
                   .pure (.const .w64 0#64) [],
                   .pure (.cmp pred .w64) [1, 0]], 0)
  else none

/-- Fast block-terminator checker over `FastStepState` + `IdxTree` (uses `arm64OpsEq` instead of
    `decide`-based `arm64CtrlOpsEq`; leaves exiting `SVC #0` to fallback `false`). -/
@[expose] def checkArm64TermFast (cc : CallConv Arm64Loc)
    (blkTree : IdxTree Arm64AtomBlockHint) (allInRegSaved : PreservedMap Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (fst : FastStepState)
    (ops : List Op) (term : Term) : Bool :=
  match insn, ops, term with
  | _, [], .unreachable => true
  | .b offset, [], .br tgt argVars =>
      checkBranchTargetFast blkTree fst.flm fst (pc + offset) tgt argVars
  | .bCond cond offset, ops, .condBr condVar thenBlk thenArgs elseBlk elseArgs =>
      match arm64CondOpsFast cond fst.flm with
      | none => false
      | some (expOps, expCondVar) =>
          let shifted := fst.flm.shift ops.length
          arm64OpsEq ops expOps && Nat.beq condVar expCondVar &&
          checkBranchTargetFast blkTree shifted fst (pc + offset) thenBlk thenArgs &&
          checkBranchTargetFast blkTree shifted fst (pc + 4#64) elseBlk elseArgs
  | .cbz w isNonZero rt offset, ops, .condBr condVar thenBlk thenArgs elseBlk elseArgs =>
      match arm64CbzOpsFast w isNonZero rt fst.flm with
      | none => false
      | some (expOps, expCondVar) =>
          let shifted := fst.flm.shift ops.length
          arm64OpsEq ops expOps && Nat.beq condVar expCondVar &&
          checkBranchTargetFast blkTree shifted fst (pc + offset) thenBlk thenArgs &&
          checkBranchTargetFast blkTree shifted fst (pc + 4#64) elseBlk elseArgs
  | .tbz _ isNonZero rt bitPos offset, ops, .condBr condVar thenBlk thenArgs elseBlk elseArgs =>
      match arm64TbzOpsFast isNonZero rt bitPos fst.flm with
      | none => false
      | some (expOps, expCondVar) =>
          let shifted := fst.flm.shift ops.length
          arm64OpsEq ops expOps && Nat.beq condVar expCondVar &&
          checkBranchTargetFast blkTree shifted fst (pc + offset) thenBlk thenArgs &&
          checkBranchTargetFast blkTree shifted fst (pc + 4#64) elseBlk elseArgs
  | .ret (.gpr idx), [], .ret retVars =>
      !cc.callerReturnSlot &&
      Nat.beq idx.toNat 30 &&
      (fst.spOffset == 0) &&
      SavedLocState.beq fst.retState .inReg &&
      arm64SavedMapEq fst.savedMap allInRegSaved &&
      checkLocsVarsFast fst.flm cc.retLocs retVars
  | _, _, _ => false

end -- public section

end ProofLib.Arm64.V4
