/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import

/-!
# O(1) Relocation-Free Sub-Atom Memory & Slot-Tree Steppers (`Ntt1024FwdMem`)

Provides closed `O(1)` `Reaches` steppers for `ldr q/s/d`, `str q`, `ldp q, q`, `stp q, q`, and
`ldurh`/`ldrh` over 16B/8B/4B/2B `ptsTo` slots, plus balanced tree-to-slot decompositions so
`sym_ntt_seg` never invokes quadratic byte-slice `writeSlice`/`readSlice` simplification
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem

open Arm64 (
  Instr Reg VReg AddrMode SimdMemSize MemWidth RegWidth ConditionHolds
  leBytes16 leBytes32 leBytes64 leBytes128
  word16OfBytesLE word32OfBytesLE word64OfBytesLE word128OfBytesLE
)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp Entails Reaches emp regsOwn MachineRegs ptsTo ptsToUninit
  ptsTo_append sepConj_emp sepConj_assoc sepConj_comm sepConj_left_comm
  checkMemSPAligned evalAddrModePure applyAddrWritebackPure
  evalMemReadAddr? evalMemReadFinish? evalMemWrite? evalPureInstr?
  step_atom_memRead_noReloc step_atom_memWrite_ptsTo_noReloc
  word16OfBytesLE_leBytes16 word32OfBytesLE_leBytes32
  word64OfBytesLE_leBytes64 word128OfBytesLE_leBytes128
  word128OfBytesLE_append_leBytes128_zero word128OfBytesLE_append_leBytes128_sixteen
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded relocSiteAt step_atom_pure_noReloc)

private theorem length_leBytes16 (v : BitVec 16) : (leBytes16 v).length = 2 := rfl
private theorem length_leBytes32 (v : BitVec 32) : (leBytes32 v).length = 4 := rfl
private theorem length_leBytes64 (v : BitVec 64) : (leBytes64 v).length = 8 := rfl
private theorem length_leBytes128 (v : BitVec 128) : (leBytes128 v).length = 16 := rfl

/-! ## 1. Canonical Address Normalization & Linear `SepProp` Extraction Lemmas -/

theorem add_zero_bv64 (x : BitVec 64) : x = x + 0#64 := (BitVec.add_zero x).symm

theorem add_assoc_bv64 {e x c1 d c2 : BitVec 64} (he : e = x + c1) (hc : c1 + d = c2) :
    e + d = x + c2 := by
  rw [he, BitVec.add_assoc, hc]

theorem sub_lit_bv64 {e x c1 d c2 : BitVec 64} (he : e = x + c1) (hc : c1 - d = c2) :
    e - d = x + c2 := by
  subst hc
  rw [he, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem addr_eq_of_canon {a b root c : BitVec 64} (ha : a = root + c) (hb : b = root + c) :
    a = b :=
  ha.trans hb.symm

theorem pull_sep_here_last (A : SepProp) : A = A ∗ emp := (sepConj_emp A).symm

theorem pull_sep_left {L R A L' : SepProp} (h : L = A ∗ L') :
    (L ∗ R) = (A ∗ (L' ∗ R)) := by
  rw [h, sepConj_assoc]

theorem pull_sep_step {H T A R : SepProp} (h : T = A ∗ R) :
    (H ∗ T) = (A ∗ (H ∗ R)) := by
  rw [h, sepConj_left_comm]

theorem pull_sep2_combine {T A1 R1 A2 R2 : SepProp}
    (h1 : T = A1 ∗ R1) (h2 : R1 = A2 ∗ R2) :
    T = A1 ∗ A2 ∗ R2 := by
  rw [h1, h2]

theorem pull_pair_here_last (A B : SepProp) : (A ∗ B) = (A ∗ B ∗ emp) := by
  rw [sepConj_emp]

theorem pull_pair_left {L R A B L' : SepProp} (h : L = A ∗ B ∗ L') :
    (L ∗ R) = (A ∗ B ∗ (L' ∗ R)) := by
  rw [h]; sep_perm

theorem pull_pair_step {H T A B R : SepProp} (h : T = A ∗ B ∗ R) :
    (H ∗ T) = (A ∗ B ∗ (H ∗ R)) := by
  rw [h]; sep_perm

theorem reaches_realign_read {onExit : ProcessOutcome → Prop}
    {pc nextPc : BitVec 64} {ctx regOld regNew rTail atomA res : SepProp}
    {post : BitVec 64 → SepProp}
    (hPull : rTail = atomA ∗ res)
    (hStep : Reaches onExit nextPc (ctx ∗ regNew ∗ atomA ∗ res) post →
             Reaches onExit pc (ctx ∗ regOld ∗ atomA ∗ res) post)
    (hCont : Reaches onExit nextPc (ctx ∗ regNew ∗ rTail) post) :
    Reaches onExit pc (ctx ∗ regOld ∗ rTail) post := by
  rw [hPull]; apply hStep; rw [← hPull]; exact hCont

theorem reaches_realign_write {onExit : ProcessOutcome → Prop}
    {pc nextPc : BitVec 64} {ctx regOld regNew rIn rOut oldA newA res : SepProp}
    {post : BitVec 64 → SepProp}
    (hIn : rIn = oldA ∗ res) (hOut : rOut = newA ∗ res)
    (hStep : Reaches onExit nextPc (ctx ∗ regNew ∗ newA ∗ res) post →
             Reaches onExit pc (ctx ∗ regOld ∗ oldA ∗ res) post)
    (hCont : Reaches onExit nextPc (ctx ∗ regNew ∗ rOut) post) :
    Reaches onExit pc (ctx ∗ regOld ∗ rIn) post := by
  rw [hIn]; apply hStep; rw [← hOut]; exact hCont

theorem reaches_realign_read2 {onExit : ProcessOutcome → Prop}
    {pc nextPc : BitVec 64} {ctx regOld regNew rTail a1 a2 res : SepProp}
    {post : BitVec 64 → SepProp}
    (hPull : rTail = a1 ∗ a2 ∗ res)
    (hStep : Reaches onExit nextPc (ctx ∗ regNew ∗ a1 ∗ a2 ∗ res) post →
             Reaches onExit pc (ctx ∗ regOld ∗ a1 ∗ a2 ∗ res) post)
    (hCont : Reaches onExit nextPc (ctx ∗ regNew ∗ rTail) post) :
    Reaches onExit pc (ctx ∗ regOld ∗ rTail) post := by
  rw [hPull]; apply hStep; rw [← hPull]; exact hCont

theorem reaches_realign_write2 {onExit : ProcessOutcome → Prop}
    {pc nextPc : BitVec 64} {ctx regOld regNew rIn rOut o1 o2 n1 n2 res : SepProp}
    {post : BitVec 64 → SepProp}
    (hIn : rIn = o1 ∗ o2 ∗ res) (hOut : rOut = n1 ∗ n2 ∗ res)
    (hStep : Reaches onExit nextPc (ctx ∗ regNew ∗ n1 ∗ n2 ∗ res) post →
             Reaches onExit pc (ctx ∗ regOld ∗ o1 ∗ o2 ∗ res) post)
    (hCont : Reaches onExit nextPc (ctx ∗ regNew ∗ rOut) post) :
    Reaches onExit pc (ctx ∗ regOld ∗ rIn) post := by
  rw [hIn]; apply hStep; rw [← hOut]; exact hCont

/-! ## 2. Fast GPR `MOV` / `ADD` / `B.<cond>` Bridges for Symbolic Base Pointers -/

theorem evalPure_mov_x (pc : BitVec 64) (rd rm : Reg) (rb : MachineRegs) :
    evalPureInstr? pc (.logicalShift .W64 .ORR rd .xzr rm .LSL 0) rb =
      some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rm)) := by
  dsimp only [evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
    AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64, MachineRegs.readReg,
    MachineRegs.readReg64, MachineRegs.writeReg]
  simp only [Nat.zero_mod, BitVec.shiftLeft_zero, BitVec.zero_or, Bool.false_eq_true, ↓reduceIte]

theorem evalPure_add_imm64 (pc : BitVec 64) (rd rn : Reg) (imm12 : BitVec 12) (sh : Bool)
    (rb : MachineRegs) {res : BitVec 64}
    (hres : rb.readReg64 rn + (if sh then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64) =
      res) :
    evalPureInstr? pc (.addSubImm .W64 .ADD rd rn imm12 sh) rb =
      some (pc + 4#64, rb.writeReg64 rd res) := by
  dsimp only [evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
    AtomSep.applyOptPState, MachineRegs.readReg, MachineRegs.writeReg]
  rw [hres]

theorem evalPure_add_reg64 (pc : BitVec 64) (rd rn rm : Reg) (amt : Nat)
    (rb : MachineRegs) {res : BitVec 64}
    (hres : rb.readReg64 rn + Arm64.shift64 (rb.readReg64 rm) .LSL amt = res) :
    evalPureInstr? pc (.addSubShift .W64 .ADD rd rn rm .LSL amt) rb =
      some (pc + 4#64, rb.writeReg64 rd res) := by
  dsimp only [evalPureInstr?, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry,
    AtomSep.applyOptPState, Arm64.shiftVal, MachineRegs.readReg, MachineRegs.writeReg]
  rw [hres]

theorem step_seg_bcond {onExit : ProcessOutcome → Prop} {R : SepProp}
    {atom : CodeAtom} {pl : LinkPlacement} {len off targetOff : Nat} {w : BitVec 32}
    {cond : Arm64.CondCode} {delta : BitVec 64} {rb : MachineRegs}
    {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len)
    (hnorel : atom.relocs = [])
    (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0)
    (hoff_bnd : off + 4 ≤ len)
    (hw : word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.bCond cond delta))
    (hcond : ConditionHolds cond rb.pstate = true)
    (htgt : BitVec.ofNat 64 off + delta = BitVec.ofNat 64 targetOff)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 targetOff)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ R) post := by
  have hrel_none : relocSiteAt atom.relocs off = none := by rw [hnorel]; rfl
  have hdec' : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.bCond cond delta) :=
    hw ▸ hdec
  have heval : evalPureInstr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) (.bCond cond delta) rb =
      some ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + delta, rb) := by
    dsimp only [evalPureInstr?]
    rw [hcond]
    simp only [↓reduceIte]
  refine step_atom_pure_noReloc (Entails.refl _) hoff_al (hlen ▸ hoff_bnd)
    hrel_none hal_atom hdec' heval ?_
  rw [BitVec.add_assoc, htgt]
  exact hcont

/-! ## 3. O(1) Relocation-Free Sub-Atom Memory Steppers (`16`B, `2×16`B, `8`B, `4`B, `2`B) -/

theorem step_seg_ldr128 {onExit : ProcessOutcome → Prop} {R : SepProp}
    {atom : CodeAtom} {pl : LinkPlacement} {len off off4 : Nat} {w : BitVec 32}
    {vt : VReg} {addrMode : AddrMode} {rb rbWb rb' : MachineRegs}
    {ea ptsAddr : BitVec 64} {dq : Dfrac} {v : BitVec 128}
    {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = [])
    (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4)
    (hw : word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.ldrSimd .Q128 vt addrMode))
    (hsp : checkMemSPAligned (.ldrSimd .Q128 vt addrMode) rb = true)
    (hea : (evalAddrModePure rb addrMode).1 = ea)
    (haddr : ea = ptsAddr)
    (hwb : applyAddrWritebackPure rb (evalAddrModePure rb addrMode).2 = rbWb)
    (hrb' : rbWb.writeVReg128 vt v = rb')
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4)
      (CodeAtomLoaded atom pl ∗ regsOwn rb' ∗ ptsTo ptsAddr dq (leBytes128 v) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ ptsTo ptsAddr dq (leBytes128 v) ∗ R) post := by
  subst haddr
  rcases hpair : evalAddrModePure rb addrMode with ⟨ea0, wb⟩
  rw [hpair] at hea hwb
  dsimp only at hea hwb
  have hrel_none : relocSiteAt atom.relocs off = none := by rw [hnorel]; rfl
  have hdec' : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.ldrSimd .Q128 vt addrMode) :=
    hw ▸ hdec
  have had : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldrSimd .Q128 vt addrMode) rb = some (ea, 16) := by
    dsimp only [evalMemReadAddr?, SimdMemSize.bytes]
    rw [hpair, hea]
  have hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldrSimd .Q128 vt addrMode) rb (leBytes128 v) =
      some ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64, rb') := by
    dsimp only [evalMemReadFinish?, AtomSep.decodeSimdSizedPure]
    rw [hpair, word128OfBytesLE_leBytes128, hwb, hrb']
  refine step_atom_memRead_noReloc (Entails.refl _) hoff_al (hlen ▸ hoff_bnd)
    hrel_none hal_atom hdec' hsp had (length_leBytes128 v) hfin ?_
  rw [AtomSep.atomAddr_add_off_add4, hoff4]; exact hcont

theorem step_seg_str128 {onExit : ProcessOutcome → Prop} {R : SepProp}
    {atom : CodeAtom} {pl : LinkPlacement} {len off off4 : Nat} {w : BitVec 32}
    {vt : VReg} {addrMode : AddrMode} {rb rb' : MachineRegs}
    {ea ptsAddr : BitVec 64} {vOld vNew : BitVec 128}
    {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = [])
    (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4)
    (hw : word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.strSimd .Q128 vt addrMode))
    (hsp : checkMemSPAligned (.strSimd .Q128 vt addrMode) rb = true)
    (hea : (evalAddrModePure rb addrMode).1 = ea)
    (haddr : ea = ptsAddr)
    (hv : rb.readVReg128 vt = vNew)
    (hrb' : applyAddrWritebackPure rb (evalAddrModePure rb addrMode).2 = rb')
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4)
      (CodeAtomLoaded atom pl ∗ regsOwn rb' ∗ ptsTo ptsAddr .full (leBytes128 vNew) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ ptsTo ptsAddr .full (leBytes128 vOld) ∗ R) post := by
  subst haddr
  rcases hpair : evalAddrModePure rb addrMode with ⟨ea0, wb⟩
  rw [hpair] at hea hrb'
  dsimp only at hea hrb'
  have hrel_none : relocSiteAt atom.relocs off = none := by rw [hnorel]; rfl
  have hdec' : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.strSimd .Q128 vt addrMode) :=
    hw ▸ hdec
  have heval : evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.strSimd .Q128 vt addrMode) rb =
      some (ea, leBytes128 vNew, (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64, rb') := by
    dsimp only [evalMemWrite?, AtomSep.encodeSimdSizedPure]
    rw [hpair, hea, hv, hrb']
  have hlenEq : (leBytes128 vOld).length = (leBytes128 vNew).length := rfl
  refine step_atom_memWrite_ptsTo_noReloc (Entails.refl _) hoff_al (hlen ▸ hoff_bnd)
    hrel_none hal_atom hdec' hsp heval hlenEq ?_
  rw [AtomSep.atomAddr_add_off_add4, hoff4]; exact hcont

theorem step_seg_ldp128 {onExit : ProcessOutcome → Prop} {R : SepProp}
    {atom : CodeAtom} {pl : LinkPlacement} {len off off4 : Nat} {w : BitVec 32}
    {vt1 vt2 : VReg} {addrMode : AddrMode} {rb rbWb rb' : MachineRegs}
    {ea ptsAddr1 ptsAddr2 : BitVec 64} {dq : Dfrac} {v1 v2 : BitVec 128}
    {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = [])
    (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4)
    (hw : word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.ldpSimd .Q128 vt1 vt2 addrMode))
    (hsp : checkMemSPAligned (.ldpSimd .Q128 vt1 vt2 addrMode) rb = true)
    (hea : (evalAddrModePure rb addrMode).1 = ea)
    (haddr1 : ea = ptsAddr1) (haddr2 : ea + 16#64 = ptsAddr2)
    (hwb : applyAddrWritebackPure rb (evalAddrModePure rb addrMode).2 = rbWb)
    (hrb' : (rbWb.writeVReg128 vt1 v1).writeVReg128 vt2 v2 = rb')
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4)
      (CodeAtomLoaded atom pl ∗ regsOwn rb' ∗
       ptsTo ptsAddr1 dq (leBytes128 v1) ∗ ptsTo ptsAddr2 dq (leBytes128 v2) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗
       ptsTo ptsAddr1 dq (leBytes128 v1) ∗ ptsTo ptsAddr2 dq (leBytes128 v2) ∗ R) post := by
  subst haddr1; subst haddr2
  rcases hpair : evalAddrModePure rb addrMode with ⟨ea0, wb⟩
  rw [hpair] at hea hwb
  dsimp only at hea hwb
  have hmerge : ∀ (vA vB : BitVec 128) (reg : SepProp),
      (CodeAtomLoaded atom pl ∗ reg ∗
       ptsTo ea dq (leBytes128 vA) ∗ ptsTo (ea + 16#64) dq (leBytes128 vB) ∗ R) =
      (CodeAtomLoaded atom pl ∗ reg ∗ ptsTo ea dq (leBytes128 vA ++ leBytes128 vB) ∗ R) := by
    intro vA vB reg
    have hp := ptsTo_append (addr := ea) (dq := dq) (bs1 := leBytes128 vA) (bs2 := leBytes128 vB)
      (by simp)
    rw [length_leBytes128] at hp
    rw [← sepConj_assoc (ptsTo ea dq (leBytes128 vA)), ← hp]
  rw [hmerge v1 v2 (regsOwn rb)]
  have hrel_none : relocSiteAt atom.relocs off = none := by rw [hnorel]; rfl
  have hdec' : Arm64.decode (word32OfBytesLE atom.bytes off) =
      some (.ldpSimd .Q128 vt1 vt2 addrMode) := hw ▸ hdec
  have had : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldpSimd .Q128 vt1 vt2 addrMode) rb = some (ea, 32) := by
    dsimp only [evalMemReadAddr?, SimdMemSize.bytes]
    rw [hpair, hea]
  have hlen32 : (leBytes128 v1 ++ leBytes128 v2).length = 32 := rfl
  have hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldpSimd .Q128 vt1 vt2 addrMode) rb (leBytes128 v1 ++ leBytes128 v2) =
      some ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64, rb') := by
    dsimp only [evalMemReadFinish?, AtomSep.decodeSimdSizedPure, SimdMemSize.bytes]
    rw [hpair, word128OfBytesLE_append_leBytes128_zero, word128OfBytesLE_append_leBytes128_sixteen,
      word128OfBytesLE_leBytes128, hwb, hrb']
  refine step_atom_memRead_noReloc (Entails.refl _) hoff_al (hlen ▸ hoff_bnd)
    hrel_none hal_atom hdec' hsp had hlen32 hfin ?_
  rw [AtomSep.atomAddr_add_off_add4, hoff4, ← hmerge v1 v2 (regsOwn rb')]
  exact hcont

theorem step_seg_stp128 {onExit : ProcessOutcome → Prop} {R : SepProp}
    {atom : CodeAtom} {pl : LinkPlacement} {len off off4 : Nat} {w : BitVec 32}
    {vt1 vt2 : VReg} {addrMode : AddrMode} {rb rb' : MachineRegs}
    {ea ptsAddr1 ptsAddr2 : BitVec 64} {v1Old v2Old v1New v2New : BitVec 128}
    {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = [])
    (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4)
    (hw : word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.stpSimd .Q128 vt1 vt2 addrMode))
    (hsp : checkMemSPAligned (.stpSimd .Q128 vt1 vt2 addrMode) rb = true)
    (hea : (evalAddrModePure rb addrMode).1 = ea)
    (haddr1 : ea = ptsAddr1) (haddr2 : ea + 16#64 = ptsAddr2)
    (hv1 : rb.readVReg128 vt1 = v1New) (hv2 : rb.readVReg128 vt2 = v2New)
    (hrb' : applyAddrWritebackPure rb (evalAddrModePure rb addrMode).2 = rb')
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4)
      (CodeAtomLoaded atom pl ∗ regsOwn rb' ∗
       ptsTo ptsAddr1 .full (leBytes128 v1New) ∗ ptsTo ptsAddr2 .full (leBytes128 v2New) ∗ R)
      post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗
       ptsTo ptsAddr1 .full (leBytes128 v1Old) ∗ ptsTo ptsAddr2 .full (leBytes128 v2Old) ∗ R)
      post := by
  subst haddr1; subst haddr2
  rcases hpair : evalAddrModePure rb addrMode with ⟨ea0, wb⟩
  rw [hpair] at hea hrb'
  dsimp only at hea hrb'
  have hmerge : ∀ (vA vB : BitVec 128) (reg : SepProp),
      (CodeAtomLoaded atom pl ∗ reg ∗
       ptsTo ea .full (leBytes128 vA) ∗ ptsTo (ea + 16#64) .full (leBytes128 vB) ∗ R) =
      (CodeAtomLoaded atom pl ∗ reg ∗ ptsTo ea .full (leBytes128 vA ++ leBytes128 vB) ∗ R) := by
    intro vA vB reg
    have hp := ptsTo_append (addr := ea) (dq := .full) (bs1 := leBytes128 vA) (bs2 := leBytes128 vB)
      (by simp)
    rw [length_leBytes128] at hp
    rw [← sepConj_assoc (ptsTo ea .full (leBytes128 vA)), ← hp]
  rw [hmerge v1Old v2Old (regsOwn rb)]
  have hrel_none : relocSiteAt atom.relocs off = none := by rw [hnorel]; rfl
  have hdec' : Arm64.decode (word32OfBytesLE atom.bytes off) =
      some (.stpSimd .Q128 vt1 vt2 addrMode) := hw ▸ hdec
  have heval : evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.stpSimd .Q128 vt1 vt2 addrMode) rb =
      some (ea, leBytes128 v1New ++ leBytes128 v2New,
        (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64, rb') := by
    dsimp only [evalMemWrite?, AtomSep.encodeSimdSizedPure]
    rw [hpair, hea, hv1, hv2, hrb']
  have hlenEq : (leBytes128 v1Old ++ leBytes128 v2Old).length =
      (leBytes128 v1New ++ leBytes128 v2New).length := rfl
  refine step_atom_memWrite_ptsTo_noReloc (Entails.refl _) hoff_al (hlen ▸ hoff_bnd)
    hrel_none hal_atom hdec' hsp heval hlenEq ?_
  rw [AtomSep.atomAddr_add_off_add4, hoff4, ← hmerge v1New v2New (regsOwn rb')]
  exact hcont

theorem step_seg_ldr32_simd {onExit : ProcessOutcome → Prop} {R : SepProp}
    {atom : CodeAtom} {pl : LinkPlacement} {len off off4 : Nat} {w : BitVec 32}
    {vt : VReg} {addrMode : AddrMode} {rb rbWb rb' : MachineRegs}
    {ea ptsAddr : BitVec 64} {dq : Dfrac} {w32 : BitVec 32} {vNew : BitVec 128}
    {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = [])
    (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4)
    (hw : word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.ldrSimd .S32 vt addrMode))
    (hsp : checkMemSPAligned (.ldrSimd .S32 vt addrMode) rb = true)
    (hea : (evalAddrModePure rb addrMode).1 = ea)
    (haddr : ea = ptsAddr)
    (hval : w32.zeroExtend 128 = vNew)
    (hwb : applyAddrWritebackPure rb (evalAddrModePure rb addrMode).2 = rbWb)
    (hrb' : rbWb.writeVReg128 vt vNew = rb')
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4)
      (CodeAtomLoaded atom pl ∗ regsOwn rb' ∗ ptsTo ptsAddr dq (leBytes32 w32) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ ptsTo ptsAddr dq (leBytes32 w32) ∗ R) post := by
  subst haddr
  rcases hpair : evalAddrModePure rb addrMode with ⟨ea0, wb⟩
  rw [hpair] at hea hwb
  dsimp only at hea hwb
  have hrel_none : relocSiteAt atom.relocs off = none := by rw [hnorel]; rfl
  have hdec' : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.ldrSimd .S32 vt addrMode) :=
    hw ▸ hdec
  have had : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldrSimd .S32 vt addrMode) rb = some (ea, 4) := by
    dsimp only [evalMemReadAddr?, SimdMemSize.bytes]
    rw [hpair, hea]
  have hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldrSimd .S32 vt addrMode) rb (leBytes32 w32) =
      some ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64, rb') := by
    dsimp only [evalMemReadFinish?, AtomSep.decodeSimdSizedPure]
    rw [hpair, word32OfBytesLE_leBytes32, hval, hwb, hrb']
  refine step_atom_memRead_noReloc (Entails.refl _) hoff_al (hlen ▸ hoff_bnd)
    hrel_none hal_atom hdec' hsp had (length_leBytes32 w32) hfin ?_
  rw [AtomSep.atomAddr_add_off_add4, hoff4]; exact hcont

theorem step_seg_ldr64_simd {onExit : ProcessOutcome → Prop} {R : SepProp}
    {atom : CodeAtom} {pl : LinkPlacement} {len off off4 : Nat} {w : BitVec 32}
    {vt : VReg} {addrMode : AddrMode} {rb rbWb rb' : MachineRegs}
    {ea ptsAddr : BitVec 64} {dq : Dfrac} {w64 : BitVec 64} {vNew : BitVec 128}
    {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = [])
    (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4)
    (hw : word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.ldrSimd .D64 vt addrMode))
    (hsp : checkMemSPAligned (.ldrSimd .D64 vt addrMode) rb = true)
    (hea : (evalAddrModePure rb addrMode).1 = ea)
    (haddr : ea = ptsAddr)
    (hval : w64.zeroExtend 128 = vNew)
    (hwb : applyAddrWritebackPure rb (evalAddrModePure rb addrMode).2 = rbWb)
    (hrb' : rbWb.writeVReg128 vt vNew = rb')
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4)
      (CodeAtomLoaded atom pl ∗ regsOwn rb' ∗ ptsTo ptsAddr dq (leBytes64 w64) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ ptsTo ptsAddr dq (leBytes64 w64) ∗ R) post := by
  subst haddr
  rcases hpair : evalAddrModePure rb addrMode with ⟨ea0, wb⟩
  rw [hpair] at hea hwb
  dsimp only at hea hwb
  have hrel_none : relocSiteAt atom.relocs off = none := by rw [hnorel]; rfl
  have hdec' : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.ldrSimd .D64 vt addrMode) :=
    hw ▸ hdec
  have had : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldrSimd .D64 vt addrMode) rb = some (ea, 8) := by
    dsimp only [evalMemReadAddr?, SimdMemSize.bytes]
    rw [hpair, hea]
  have hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldrSimd .D64 vt addrMode) rb (leBytes64 w64) =
      some ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64, rb') := by
    dsimp only [evalMemReadFinish?, AtomSep.decodeSimdSizedPure]
    rw [hpair, word64OfBytesLE_leBytes64, hval, hwb, hrb']
  refine step_atom_memRead_noReloc (Entails.refl _) hoff_al (hlen ▸ hoff_bnd)
    hrel_none hal_atom hdec' hsp had (length_leBytes64 w64) hfin ?_
  rw [AtomSep.atomAddr_add_off_add4, hoff4]; exact hcont

private theorem zext16_trunc32_zext64 (w16 : BitVec 16) :
    ((w16.zeroExtend 64).truncate 32).zeroExtend 64 = w16.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · simp only [h32, decide_false, Bool.false_and]
    exact (BitVec.getLsbD_of_ge w16 i (by omega)).symm

theorem writeReg64_congr (rb : MachineRegs) (r : Reg) {a b : BitVec 64} (h : a = b) :
    rb.writeReg64 r a = rb.writeReg64 r b :=
  h ▸ rfl

theorem step_seg_ldrh16 {onExit : ProcessOutcome → Prop} {R : SepProp}
    {atom : CodeAtom} {pl : LinkPlacement} {len off off4 : Nat} {w : BitVec 32}
    {rt : Reg} {addrMode : AddrMode} {rb rbWb rb' : MachineRegs}
    {ea ptsAddr : BitVec 64} {dq : Dfrac} {w16 : BitVec 16} {vNew : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = [])
    (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4)
    (hw : word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.ldr .W32 .H16 false rt addrMode))
    (hsp : checkMemSPAligned (.ldr .W32 .H16 false rt addrMode) rb = true)
    (hea : (evalAddrModePure rb addrMode).1 = ea)
    (haddr : ea = ptsAddr)
    (hval : w16.zeroExtend 64 = vNew)
    (hwb : applyAddrWritebackPure rb (evalAddrModePure rb addrMode).2 = rbWb)
    (hrb' : rbWb.writeReg64 rt vNew = rb')
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4)
      (CodeAtomLoaded atom pl ∗ regsOwn rb' ∗ ptsTo ptsAddr dq (leBytes16 w16) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ ptsTo ptsAddr dq (leBytes16 w16) ∗ R) post := by
  subst haddr
  rcases hpair : evalAddrModePure rb addrMode with ⟨ea0, wb⟩
  rw [hpair] at hea hwb
  dsimp only at hea hwb
  have hrel_none : relocSiteAt atom.relocs off = none := by rw [hnorel]; rfl
  have hdec' : Arm64.decode (word32OfBytesLE atom.bytes off) =
      some (.ldr .W32 .H16 false rt addrMode) := hw ▸ hdec
  have had : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldr .W32 .H16 false rt addrMode) rb = some (ea, 2) := by
    dsimp only [evalMemReadAddr?, MemWidth.bytes]
    rw [hpair, hea]
  have hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldr .W32 .H16 false rt addrMode) rb (leBytes16 w16) =
      some ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64, rb') := by
    dsimp only [evalMemReadFinish?, AtomSep.decodeMemSizedPure, MachineRegs.writeReg,
      MachineRegs.writeReg32]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hpair, word16OfBytesLE_leBytes16, zext16_trunc32_zext64, hval, hwb, hrb']
  refine step_atom_memRead_noReloc (Entails.refl _) hoff_al (hlen ▸ hoff_bnd)
    hrel_none hal_atom hdec' hsp had (length_leBytes16 w16) hfin ?_
  rw [AtomSep.atomAddr_add_off_add4, hoff4]; exact hcont

/-! ## 4. Slot-Tree Decompositions (`polySlot8`, `zetaSlot16`, `uninit` 16B Scratch) -/

@[expose] def polySlot8 (base : BitVec 64) (dq : Dfrac)
    (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 128) : SepProp :=
  ptsTo base dq (leBytes128 v0) ∗
  ptsTo (base + 0x10#64) dq (leBytes128 v1) ∗
  ptsTo (base + 0x20#64) dq (leBytes128 v2) ∗
  ptsTo (base + 0x30#64) dq (leBytes128 v3) ∗
  ptsTo (base + 0x40#64) dq (leBytes128 v4) ∗
  ptsTo (base + 0x50#64) dq (leBytes128 v5) ∗
  ptsTo (base + 0x60#64) dq (leBytes128 v6) ∗
  ptsTo (base + 0x70#64) dq (leBytes128 v7)

theorem ptsTo_tree8_128 (base : BitVec 64) (dq : Dfrac)
    (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 128) :
    ptsTo base dq
      (((leBytes128 v0 ++ leBytes128 v1) ++ (leBytes128 v2 ++ leBytes128 v3)) ++
       ((leBytes128 v4 ++ leBytes128 v5) ++ (leBytes128 v6 ++ leBytes128 v7))) =
    polySlot8 base dq v0 v1 v2 v3 v4 v5 v6 v7 := by
  have hp2 : ∀ (b : BitVec 64) (x y : BitVec 128),
      ptsTo b dq (leBytes128 x ++ leBytes128 y) =
        (ptsTo b dq (leBytes128 x) ∗ ptsTo (b + 0x10#64) dq (leBytes128 y)) := by
    intro b x y
    rw [ptsTo_append (by simp), length_leBytes128]
  have hp4 : ∀ (b : BitVec 64) (x0 x1 x2 x3 : BitVec 128),
      ptsTo b dq ((leBytes128 x0 ++ leBytes128 x1) ++ (leBytes128 x2 ++ leBytes128 x3)) =
        (ptsTo b dq (leBytes128 x0 ++ leBytes128 x1) ∗
         ptsTo (b + 0x20#64) dq (leBytes128 x2 ++ leBytes128 x3)) := by
    intro b x0 x1 x2 x3
    have hl1 : (leBytes128 x0 ++ leBytes128 x1).length = 0x20 := rfl
    rw [ptsTo_append (by simp), hl1]
  have hlL : ((leBytes128 v0 ++ leBytes128 v1) ++ (leBytes128 v2 ++ leBytes128 v3)).length = 0x40 :=
    rfl
  rw [ptsTo_append (by simp), hlL, hp4, hp4, hp2, hp2, hp2, hp2]
  have ha3 : (base + 0x20#64) + 0x10#64 = base + 0x30#64 := by rw [BitVec.add_assoc]; rfl
  have ha5 : (base + 0x40#64) + 0x10#64 = base + 0x50#64 := by rw [BitVec.add_assoc]; rfl
  have ha6 : (base + 0x40#64) + 0x20#64 = base + 0x60#64 := by rw [BitVec.add_assoc]; rfl
  have ha7 : (base + 0x60#64) + 0x10#64 = base + 0x70#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha3, ha5, ha6, ha7]
  unfold polySlot8; sep_perm

@[expose] def zetaSlot16 (base : BitVec 64) (dq : Dfrac)
    (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 : BitVec 16) : SepProp :=
  ptsTo base dq (leBytes16 z0) ∗ ptsTo (base + 0x02#64) dq (leBytes16 z1) ∗
  ptsTo (base + 0x04#64) dq (leBytes16 z2) ∗ ptsTo (base + 0x06#64) dq (leBytes16 z3) ∗
  ptsTo (base + 0x08#64) dq (leBytes16 z4) ∗ ptsTo (base + 0x0a#64) dq (leBytes16 z5) ∗
  ptsTo (base + 0x0c#64) dq (leBytes16 z6) ∗ ptsTo (base + 0x0e#64) dq (leBytes16 z7) ∗
  ptsTo (base + 0x10#64) dq (leBytes16 z8) ∗ ptsTo (base + 0x12#64) dq (leBytes16 z9) ∗
  ptsTo (base + 0x14#64) dq (leBytes16 z10) ∗ ptsTo (base + 0x16#64) dq (leBytes16 z11) ∗
  ptsTo (base + 0x18#64) dq (leBytes16 z12) ∗ ptsTo (base + 0x1a#64) dq (leBytes16 z13) ∗
  ptsTo (base + 0x1c#64) dq (leBytes16 z14) ∗ ptsTo (base + 0x1e#64) dq (leBytes16 z15)

theorem ptsTo_tree16_16 (base : BitVec 64) (dq : Dfrac)
    (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 : BitVec 16) :
    ptsTo base dq
      ((((leBytes16 z0 ++ leBytes16 z1) ++ (leBytes16 z2 ++ leBytes16 z3)) ++
        ((leBytes16 z4 ++ leBytes16 z5) ++ (leBytes16 z6 ++ leBytes16 z7))) ++
       (((leBytes16 z8 ++ leBytes16 z9) ++ (leBytes16 z10 ++ leBytes16 z11)) ++
        ((leBytes16 z12 ++ leBytes16 z13) ++ (leBytes16 z14 ++ leBytes16 z15)))) =
    zetaSlot16 base dq z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 := by
  have hp2 : ∀ (b : BitVec 64) (x y : BitVec 16),
      ptsTo b dq (leBytes16 x ++ leBytes16 y) =
        (ptsTo b dq (leBytes16 x) ∗ ptsTo (b + 0x02#64) dq (leBytes16 y)) := by
    intro b x y
    rw [ptsTo_append (by simp), length_leBytes16]
  have hp4 : ∀ (b : BitVec 64) (x0 x1 x2 x3 : BitVec 16),
      ptsTo b dq ((leBytes16 x0 ++ leBytes16 x1) ++ (leBytes16 x2 ++ leBytes16 x3)) =
        (ptsTo b dq (leBytes16 x0 ++ leBytes16 x1) ∗
         ptsTo (b + 0x04#64) dq (leBytes16 x2 ++ leBytes16 x3)) := by
    intro b x0 x1 x2 x3
    have hl1 : (leBytes16 x0 ++ leBytes16 x1).length = 0x04 := rfl
    rw [ptsTo_append (by simp), hl1]
  have hp8 : ∀ (b : BitVec 64) (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 16),
      ptsTo b dq (((leBytes16 x0 ++ leBytes16 x1) ++ (leBytes16 x2 ++ leBytes16 x3)) ++
        ((leBytes16 x4 ++ leBytes16 x5) ++ (leBytes16 x6 ++ leBytes16 x7))) =
        (ptsTo b dq ((leBytes16 x0 ++ leBytes16 x1) ++ (leBytes16 x2 ++ leBytes16 x3)) ∗
         ptsTo (b + 0x08#64) dq
           ((leBytes16 x4 ++ leBytes16 x5) ++ (leBytes16 x6 ++ leBytes16 x7))) := by
    intro b x0 x1 x2 x3 x4 x5 x6 x7
    have hl1 : ((leBytes16 x0 ++ leBytes16 x1) ++ (leBytes16 x2 ++ leBytes16 x3)).length = 0x08 :=
      rfl
    rw [ptsTo_append (by simp), hl1]
  have hlL : ((((leBytes16 z0 ++ leBytes16 z1) ++ (leBytes16 z2 ++ leBytes16 z3)) ++
      ((leBytes16 z4 ++ leBytes16 z5) ++ (leBytes16 z6 ++ leBytes16 z7)))).length = 0x10 := rfl
  rw [ptsTo_append (by simp), hlL, hp8, hp8, hp4, hp4, hp4, hp4,
      hp2, hp2, hp2, hp2, hp2, hp2, hp2, hp2]
  have ha06 : (base + 0x04#64) + 0x02#64 = base + 0x06#64 := by rw [BitVec.add_assoc]; rfl
  have ha0a : (base + 0x08#64) + 0x02#64 = base + 0x0a#64 := by rw [BitVec.add_assoc]; rfl
  have ha0c : (base + 0x08#64) + 0x04#64 = base + 0x0c#64 := by rw [BitVec.add_assoc]; rfl
  have ha0e : (base + 0x0c#64) + 0x02#64 = base + 0x0e#64 := by rw [BitVec.add_assoc]; rfl
  have ha12 : (base + 0x10#64) + 0x02#64 = base + 0x12#64 := by rw [BitVec.add_assoc]; rfl
  have ha14 : (base + 0x10#64) + 0x04#64 = base + 0x14#64 := by rw [BitVec.add_assoc]; rfl
  have ha16 : (base + 0x14#64) + 0x02#64 = base + 0x16#64 := by rw [BitVec.add_assoc]; rfl
  have ha18 : (base + 0x10#64) + 0x08#64 = base + 0x18#64 := by rw [BitVec.add_assoc]; rfl
  have ha1a : (base + 0x18#64) + 0x02#64 = base + 0x1a#64 := by rw [BitVec.add_assoc]; rfl
  have ha1c : (base + 0x18#64) + 0x04#64 = base + 0x1c#64 := by rw [BitVec.add_assoc]; rfl
  have ha1e : (base + 0x1c#64) + 0x02#64 = base + 0x1e#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha06, ha0a, ha0c, ha0e, ha12, ha14, ha16, ha18, ha1a, ha1c, ha1e]
  unfold zetaSlot16; sep_perm

@[expose] def spillSlot13 (base : BitVec 64) (dq : Dfrac)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : BitVec 128) : SepProp :=
  polySlot8 base dq v0 v1 v2 v3 v4 v5 v6 v7 ∗
  ptsTo (base + 0x80#64) dq (leBytes128 v8) ∗
  ptsTo (base + 0x90#64) dq (leBytes128 v9) ∗
  ptsTo (base + 0xa0#64) dq (leBytes128 v10) ∗
  ptsTo (base + 0xb0#64) dq (leBytes128 v11) ∗
  ptsTo (base + 0xc0#64) dq (leBytes128 v12)

theorem ptsTo_tree13_128 (base : BitVec 64) (dq : Dfrac)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : BitVec 128) :
    ptsTo base dq
      ((((leBytes128 v0 ++ leBytes128 v1) ++ (leBytes128 v2 ++ leBytes128 v3)) ++
        ((leBytes128 v4 ++ leBytes128 v5) ++ (leBytes128 v6 ++ leBytes128 v7))) ++
       (((leBytes128 v8 ++ leBytes128 v9) ++ (leBytes128 v10 ++ leBytes128 v11)) ++
        leBytes128 v12)) =
    spillSlot13 base dq v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 := by
  have hl8 : (((leBytes128 v0 ++ leBytes128 v1) ++ (leBytes128 v2 ++ leBytes128 v3)) ++
      ((leBytes128 v4 ++ leBytes128 v5) ++ (leBytes128 v6 ++ leBytes128 v7))).length = 0x80 := rfl
  have hl4 : ((leBytes128 v8 ++ leBytes128 v9) ++ (leBytes128 v10 ++ leBytes128 v11)).length =
      0x40 := rfl
  have hl2a : (leBytes128 v8 ++ leBytes128 v9).length = 0x20 := rfl
  rw [ptsTo_append (by simp), hl8, ptsTo_tree8_128,
      ptsTo_append (by simp), hl4,
      ptsTo_append (by simp), hl2a,
      ptsTo_append (by simp), length_leBytes128,
      ptsTo_append (by simp), length_leBytes128]
  have ha90 : (base + 0x80#64) + 0x10#64 = base + 0x90#64 := by rw [BitVec.add_assoc]; rfl
  have haa0 : (base + 0x80#64) + 0x20#64 = base + 0xa0#64 := by rw [BitVec.add_assoc]; rfl
  have hab0 : (base + 0xa0#64) + 0x10#64 = base + 0xb0#64 := by rw [BitVec.add_assoc]; rfl
  have hac0 : (base + 0x80#64) + 0x40#64 = base + 0xc0#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha90, haa0, hab0, hac0]
  unfold spillSlot13; sep_perm

@[expose] def zetaSlot4_32 (base : BitVec 64) (dq : Dfrac)
    (w0 w1 w2 w3 : BitVec 32) : SepProp :=
  ptsTo base dq (leBytes32 w0) ∗ ptsTo (base + 0x04#64) dq (leBytes32 w1) ∗
  ptsTo (base + 0x08#64) dq (leBytes32 w2) ∗ ptsTo (base + 0x0c#64) dq (leBytes32 w3)

theorem ptsTo_tree4_32 (base : BitVec 64) (dq : Dfrac) (w0 w1 w2 w3 : BitVec 32) :
    ptsTo base dq ((leBytes32 w0 ++ leBytes32 w1) ++ (leBytes32 w2 ++ leBytes32 w3)) =
    zetaSlot4_32 base dq w0 w1 w2 w3 := by
  have hl1 : (leBytes32 w0 ++ leBytes32 w1).length = 0x08 := rfl
  rw [ptsTo_append (by simp), hl1,
      ptsTo_append (by simp), length_leBytes32,
      ptsTo_append (by simp), length_leBytes32]
  have hac : (base + 0x08#64) + 0x04#64 = base + 0x0c#64 := by rw [BitVec.add_assoc]; rfl
  rw [hac]; unfold zetaSlot4_32; sep_perm

@[expose] def zetaSlot4_64 (base : BitVec 64) (dq : Dfrac)
    (w0 w1 w2 w3 : BitVec 64) : SepProp :=
  ptsTo base dq (leBytes64 w0) ∗ ptsTo (base + 0x08#64) dq (leBytes64 w1) ∗
  ptsTo (base + 0x10#64) dq (leBytes64 w2) ∗ ptsTo (base + 0x18#64) dq (leBytes64 w3)

theorem ptsTo_tree4_64 (base : BitVec 64) (dq : Dfrac) (w0 w1 w2 w3 : BitVec 64) :
    ptsTo base dq ((leBytes64 w0 ++ leBytes64 w1) ++ (leBytes64 w2 ++ leBytes64 w3)) =
    zetaSlot4_64 base dq w0 w1 w2 w3 := by
  have hl1 : (leBytes64 w0 ++ leBytes64 w1).length = 0x10 := rfl
  rw [ptsTo_append (by simp), hl1,
      ptsTo_append (by simp), length_leBytes64,
      ptsTo_append (by simp), length_leBytes64]
  have ha18 : (base + 0x10#64) + 0x08#64 = base + 0x18#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha18]; unfold zetaSlot4_64; sep_perm

@[expose] def slots16 (base : BitVec 64) (startOff : Nat) : List (BitVec 128) → SepProp
  | [] => emp
  | v :: vs =>
    ptsTo (base + BitVec.ofNat 64 startOff) .full (leBytes128 v) ∗
      slots16 base (startOff + 16) vs

theorem reaches_with_slots16 {onExit : ProcessOutcome → Prop}
    {pc base : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (n : Nat) (startOff : Nat) (hbnd : startOff + 16 * n ≤ 2 ^ 64)
    (h : ∀ vs : List (BitVec 128), vs.length = n →
      Reaches onExit pc (slots16 base startOff vs ∗ R) post) :
    Reaches onExit pc (ptsToUninit (base + BitVec.ofNat 64 startOff) (16 * n) ∗ R) post := by
  induction n generalizing startOff R with
  | zero =>
    simp only [Nat.mul_zero, AtomSep.ptsToUninit_zero]
    rw [AtomSep.emp_sepConj]
    have h0 := h [] rfl
    simpa [slots16, AtomSep.emp_sepConj] using h0
  | succ k ih =>
    have hmul : 16 * (k + 1) = 16 + 16 * k := by omega
    rw [hmul, AtomSep.ptsToUninit_add (by omega)]
    have hadd : (base + BitVec.ofNat 64 startOff) + 16#64 =
        base + BitVec.ofNat 64 (startOff + 16) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadd, sepConj_assoc]
    refine Reaches.materialize_uninit (base + BitVec.ofNat 64 startOff) 16 fun bs hbs => ?_
    have hbs128 : bs = leBytes128 (word128OfBytesLE bs 0) := by
      have htake := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)
      rw [List.drop_zero, List.take_of_length_le (by omega)] at htake
      exact htake.symm
    rw [hbs128, show (ptsTo (base + BitVec.ofNat 64 startOff) .full
         (leBytes128 (word128OfBytesLE bs 0)) ∗
         (ptsToUninit (base + BitVec.ofNat 64 (startOff + 16)) (16 * k) ∗ R)) =
        (ptsToUninit (base + BitVec.ofNat 64 (startOff + 16)) (16 * k) ∗
         (ptsTo (base + BitVec.ofNat 64 startOff) .full
           (leBytes128 (word128OfBytesLE bs 0)) ∗ R)) by sep_perm]
    refine ih (startOff + 16) (by omega) fun vs hvs => ?_
    have hcons := h (word128OfBytesLE bs 0 :: vs) (by simp [hvs])
    dsimp only [slots16] at hcons
    rw [show (slots16 base (startOff + 16) vs ∗
         (ptsTo (base + BitVec.ofNat 64 startOff) .full
           (leBytes128 (word128OfBytesLE bs 0)) ∗ R)) =
        ((ptsTo (base + BitVec.ofNat 64 startOff) .full
           (leBytes128 (word128OfBytesLE bs 0)) ∗
          slots16 base (startOff + 16) vs) ∗ R) by sep_perm]
    exact hcons

theorem reaches_restore_slots16 {onExit : ProcessOutcome → Prop}
    {pc base : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (startOff : Nat) (vs : List (BitVec 128)) (hbnd : startOff + 16 * vs.length ≤ 2 ^ 64)
    (h : Reaches onExit pc
      (ptsToUninit (base + BitVec.ofNat 64 startOff) (16 * vs.length) ∗ R) post) :
    Reaches onExit pc (slots16 base startOff vs ∗ R) post := by
  induction vs generalizing startOff R with
  | nil =>
    simpa [slots16, AtomSep.ptsToUninit_zero] using h
  | cons v vs ih =>
    dsimp only [slots16, List.length_cons] at hbnd h ⊢
    rw [sepConj_assoc]
    rw [show (ptsTo (base + BitVec.ofNat 64 startOff) .full (leBytes128 v) ∗
         (slots16 base (startOff + 16) vs ∗ R)) =
        (slots16 base (startOff + 16) vs ∗
         (ptsTo (base + BitVec.ofNat 64 startOff) .full (leBytes128 v) ∗ R)) by sep_perm]
    refine ih (startOff + 16) (by omega) ?_
    rw [show (ptsToUninit (base + BitVec.ofNat 64 (startOff + 16)) (16 * vs.length) ∗
         (ptsTo (base + BitVec.ofNat 64 startOff) .full (leBytes128 v) ∗ R)) =
        (ptsTo (base + BitVec.ofNat 64 startOff) .full (leBytes128 v) ∗
         (ptsToUninit (base + BitVec.ofNat 64 (startOff + 16)) (16 * vs.length) ∗ R)) by sep_perm]
    refine Reaches.bupd_left
      (Q := ptsToUninit (base + BitVec.ofNat 64 startOff) 16 ∗
        (ptsToUninit (base + BitVec.ofNat 64 (startOff + 16)) (16 * vs.length) ∗ R)) ?_ ?_
    · have hu := AtomSep.ptsTo_uninit_of_full (base + BitVec.ofNat 64 startOff) (leBytes128 v)
      rw [length_leBytes128] at hu
      exact Entails.trans (AtomSep.sepConj_mono_left _ hu) (AtomSep.bupd_frame_r _ _)
    · rw [← sepConj_assoc]
      have hadd : (base + BitVec.ofNat 64 startOff) + 16#64 =
          base + BitVec.ofNat 64 (startOff + 16) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hmul : 16 + 16 * vs.length = 16 * (vs.length + 1) := by omega
      rw [← hadd, ← AtomSep.ptsToUninit_add (by omega), hmul]
      exact h

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem
