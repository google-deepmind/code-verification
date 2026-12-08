/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0a -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step -- proof-setup: allow-public-import

/-!
# `keccakRcAtom` Slicing, Spill Framing, & `O(1)` Stack Spill Stepper (`KyberSampleKeccak0`)

Provides `keccakRcAtom` `.rodata` slicing, `UninitAt` / `FindPtsTo128` spill framing, and
`sym_keccak_seg` (`O(1)` `ldr q`/`str q` stack-spill stepping on top of `Ntt1024Step`,
`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0

open Lean Meta Elab Tactic
open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Dfrac MachineRegs Reaches regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (keccakRoundConstants)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (pack2x64)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom ld1r_2d_pack)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdStep (stepSingleMlkemInstr)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (step_seg_pure)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step (
  evalFastKyberPure?
  mkRbVHelper latchSegRegsAndFpsr
)

theorem keccakRc_subslice (pl : LinkPlacement) {r : Nat} (hr : r < 24) :
    RODataAtomLoaded keccakRcAtom pl ⊢
      ptsTo (pl.atomAddr keccakRcAtom.id + BitVec.ofNat 64 (8 * r)) .discarded
        (leBytes64 (keccakRoundConstants.getD r 0#64)) := by
  have heq : AtomSep.Pure.readSlice (AtomSep.realizeRODataBytes keccakRcAtom pl) (8 * r) 8 =
      leBytes64 (keccakRoundConstants.getD r 0#64) := by
    change AtomSep.Pure.readSlice keccakRcAtom.bytes (8 * r) 8 =
      leBytes64 (keccakRoundConstants.getD r 0#64)
    rcases (by omega :
        r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
        r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨
        r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  rw [← heq]
  exact AtomSep.roDataAtomLoaded_extract_subslice keccakRcAtom pl (8 * r) 8
    (by decide +kernel) (by change 8 * r + 8 ≤ 192; omega)

class FindKeccakRc (pl : LinkPlacement) (P : SepProp) where
  prf : P ⊢ RODataAtomLoaded keccakRcAtom pl ∗ P

instance (priority := 100) findKeccakRc_here (pl : LinkPlacement) (Rest : SepProp) :
    FindKeccakRc pl (RODataAtomLoaded keccakRcAtom pl ∗ Rest) where
  prf := by rw [← AtomSep.sepConj_assoc, ← AtomSep.pers_dup (RODataAtomLoaded keccakRcAtom pl)]; exact AtomSep.Entails.refl _

instance (priority := 95) findKeccakRc_single (pl : LinkPlacement) :
    FindKeccakRc pl (RODataAtomLoaded keccakRcAtom pl) where
  prf := by rw [← AtomSep.pers_dup (RODataAtomLoaded keccakRcAtom pl)]; exact AtomSep.Entails.refl _

instance (priority := 50) findKeccakRc_right (pl : LinkPlacement) (A P : SepProp)
    [h : FindKeccakRc pl P] :
    FindKeccakRc pl (A ∗ P) where
  prf := by
    refine (AtomSep.sepConj_mono_right A h.prf).trans ?_
    rw [AtomSep.sepConj_left_comm]
    exact AtomSep.Entails.refl _

theorem step_seg_keccakRc_ld1r {onExit : ProcessOutcome → Prop} {Rest : SepProp}
    {atom : CodeAtom} {pl : LinkPlacement} {len off off4 : Nat}
    {rnBits rm vt : BitVec 5} {r : Nat}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    [hro : FindKeccakRc pl Rest]
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = [])
    (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE atom.bytes off) =
      some (.simdLd1r true 3#2 (.gpr rnBits) false rm vt))
    (hr : r < 24)
    (hrn : rb.readReg64 (.gpr rnBits) = pl.atomAddr keccakRcAtom.id + BitVec.ofNat 64 (8 * r))
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4)
      (CodeAtomLoaded atom pl ∗
        regsOwn (rb.writeVReg128 vt (pack2x64 fun _ => keccakRoundConstants.getD r 0#64)) ∗
        Rest) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ Rest) post := by
  let rc := keccakRoundConstants.getD r 0#64
  have hrel_none : AtomSep.ObjLink.relocSiteAt atom.relocs off = none := by rw [hnorel]; rfl
  have hpre : (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ Rest) ⊢
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ ptsTo (rb.readReg64 (.gpr rnBits)) .discarded (leBytes64 rc) ∗ Rest) := by
    rw [hrn]
    exact AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (hro.prf.trans (AtomSep.sepConj_mono_left Rest (keccakRc_subslice pl hr))))
  have hfin : AtomSep.evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.simdLd1r true 3#2 (.gpr rnBits) false rm vt) rb (leBytes64 rc) =
      some ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64,
        rb.writeVReg128 vt (pack2x64 fun _ => rc)) := by
    have hmsz : Arm64.MemWidth.ofBits 3#2 = .X64 := rfl
    dsimp only [AtomSep.evalMemReadFinish?]
    rw [hmsz]
    dsimp only [AtomSep.decodeMemSizedPure, Arm64.MemWidth.bytes]
    rw [AtomSep.Pure.word64OfBytesLE_leBytes64, ld1r_2d_pack]
    rfl
  refine AtomSep.Reaches.mono_pre hpre ?_
  refine AtomSep.step_atom_memRead_noReloc (AtomSep.Entails.refl _) hoff_al (by omega)
    hrel_none hal_atom hdec rfl rfl (AtomSep.length_leBytes64 rc) hfin ?_
  rw [AtomSep.atomAddr_add_off_add4, hoff4]
  refine AtomSep.Reaches.mono_pre ?_ hcont
  exact AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
    (AtomSep.sepConj_elim_right (ptsTo (rb.readReg64 (.gpr rnBits)) .discarded (leBytes64 rc)) Rest))

theorem bv64_ofNat_8r_add8 (r : Nat) :
    BitVec.ofNat 64 (8 * r) + 8#64 = BitVec.ofNat 64 (8 * (r + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mul_add]

theorem bind_regs_code3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C1 Rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (C1 ∗ regsOwn rb' ∗ Rest) post) :
    Reaches onExit pc (C1 ∗ regsOwn rb ∗ Rest) post := h rb rfl

theorem finish_round_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C1 Mem1 Mem2 : SepProp} {rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hmem : Mem1 ⊢ Mem2)
    (hreach : Reaches onExit pc (C1 ∗ regsOwn rb' ∗ Mem2) post) :
    Reaches onExit pc (C1 ∗ regsOwn rb' ∗ Mem1) post :=
  AtomSep.Reaches.mono_pre
    (AtomSep.sepConj_mono_right C1 (AtomSep.sepConj_mono_right (regsOwn rb') hmem))
    hreach

class UninitAt (addr : BitVec 64) (P : SepProp) (Q : outParam SepProp) where
  prf : P ⊢ |==> Q

instance (priority := 100) uninitAt_here (addr : BitVec 64) (v : BitVec 128) (Rest : SepProp) :
    UninitAt addr (ptsTo addr .full (leBytes128 v) ∗ Rest) (ptsToUninit addr 16 ∗ Rest) where
  prf := (AtomSep.sepConj_mono_left Rest (AtomSep.ptsTo_uninit_of_full addr (leBytes128 v))).trans
    (AtomSep.bupd_frame_r _ _)

instance (priority := 95) uninitAt_single (addr : BitVec 64) (v : BitVec 128) :
    UninitAt addr (ptsTo addr .full (leBytes128 v)) (ptsToUninit addr 16) where
  prf := AtomSep.ptsTo_uninit_of_full addr (leBytes128 v)

instance (priority := 50) uninitAt_right (addr : BitVec 64) (A P Q : SepProp) [h : UninitAt addr P Q] :
    UninitAt addr (A ∗ P) (A ∗ Q) where
  prf := (AtomSep.sepConj_mono_right A h.prf).trans (AtomSep.bupd_frame_l A Q)

theorem reaches_uninit16_at (addr : BitVec 64) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Q : SepProp} {post : BitVec 64 → SepProp} [h : UninitAt addr P Q]
    (hnext : Reaches onExit pc Q post) :
    Reaches onExit pc P post := AtomSep.Reaches.bupd_left h.prf hnext

class FindPtsTo128 (addr : BitVec 64) (P : SepProp) (v : outParam (BitVec 128))
    (F : outParam (BitVec 128 → SepProp)) where
  eq_at : P = F v

instance (priority := 100) findPtsTo128_here (addr : BitVec 64) (v : BitVec 128) (Rest : SepProp) :
    FindPtsTo128 addr (ptsTo addr .full (leBytes128 v) ∗ Rest) v
      (fun w => ptsTo addr .full (leBytes128 w) ∗ Rest) where eq_at := rfl

instance (priority := 95) findPtsTo128_single (addr : BitVec 64) (v : BitVec 128) :
    FindPtsTo128 addr (ptsTo addr .full (leBytes128 v)) v
      (fun w => ptsTo addr .full (leBytes128 w)) where eq_at := rfl

instance (priority := 50) findPtsTo128_right (addr : BitVec 64) (A P : SepProp)
    (v : BitVec 128) (F : BitVec 128 → SepProp) [h : FindPtsTo128 addr P v F] :
    FindPtsTo128 addr (A ∗ P) v (fun w => A ∗ F w) where
  eq_at := congrArg (A ∗ ·) h.eq_at

theorem reaches_rw_sp_lane (addr : BitVec 64) (target : BitVec 128)
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {v : BitVec 128} {F : BitVec 128 → SepProp} {post : BitVec 64 → SepProp}
    [h : FindPtsTo128 addr P v F] (heq : v = target)
    (hnext : Reaches onExit pc (F target) post) :
    Reaches onExit pc P post := by rw [h.eq_at, heq]; exact hnext

theorem reaches_eq_pc_pre {onExit : ProcessOutcome → Prop} {pc pc' : BitVec 64}
    {P P' : SepProp} {post : BitVec 64 → SepProp}
    (hpc : pc = pc') (hP : P = P')
    (h : Reaches onExit pc' P' post) :
    Reaches onExit pc P post := by rw [hpc, hP]; exact h

theorem step_seg_ldr128_sp {onExit : ProcessOutcome → Prop} {rTail RAfter : SepProp}
    {atom : CodeAtom} {pl : LinkPlacement} {len off off4 : Nat} {w : BitVec 32}
    {vt : Arm64.VReg} {imm : BitVec 64} {dq : Dfrac} {val : BitVec 128}
    {rb rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = [])
    (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4)
    (hw : Arm64.word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.ldrSimd .Q128 vt (.Offset .sp imm)))
    (hsp16 : rb.sp.toNat % 16 = 0)
    (hrb' : rb.writeVReg128 vt val = rb')
    (hpull : rTail = ptsTo (rb.sp + imm) dq (leBytes128 val) ∗ RAfter)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4)
      (CodeAtomLoaded atom pl ∗ regsOwn rb' ∗
        (ptsTo (rb.sp + imm) dq (leBytes128 val) ∗ RAfter)) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ rTail) post := by
  rw [hpull]
  have hrel_none : AtomSep.ObjLink.relocSiteAt atom.relocs off = none := by rw [hnorel]; rfl
  have hdec' : Arm64.decode (Arm64.word32OfBytesLE atom.bytes off) =
      some (.ldrSimd .Q128 vt (.Offset .sp imm)) := by rw [hw]; exact hdec
  have hspAl : AtomSep.checkMemSPAligned (.ldrSimd .Q128 vt (.Offset .sp imm)) rb = true :=
    AtomSep.spAligned_of_mod16 hsp16
  have hfin : AtomSep.evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldrSimd .Q128 vt (.Offset .sp imm)) rb (leBytes128 val) =
      some ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64, rb') := by
    dsimp only [AtomSep.evalMemReadFinish?, AtomSep.evalAddrModePure,
      AtomSep.decodeSimdSizedPure, AtomSep.applyAddrWritebackPure]
    rw [AtomSep.Pure.word128OfBytesLE_leBytes128, hrb']
  refine AtomSep.step_atom_memRead_noReloc (AtomSep.Entails.refl _) hoff_al (by omega)
    hrel_none hal_atom hdec' hspAl rfl (AtomSep.length_leBytes128 val) hfin ?_
  rw [AtomSep.atomAddr_add_off_add4, hoff4]; exact hcont

theorem step_seg_str128_sp {onExit : ProcessOutcome → Prop} {rTail RAfter : SepProp}
    {atom : CodeAtom} {pl : LinkPlacement} {len off off4 : Nat} {w : BitVec 32}
    {vt : Arm64.VReg} {imm : BitVec 64} {oldVal newVal : BitVec 128}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = [])
    (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4)
    (hw : Arm64.word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.strSimd .Q128 vt (.Offset .sp imm)))
    (hsp16 : rb.sp.toNat % 16 = 0)
    (hval : rb.readVReg128 vt = newVal)
    (hpull : rTail = ptsTo (rb.sp + imm) .full (leBytes128 oldVal) ∗ RAfter)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗
        (ptsTo (rb.sp + imm) .full (leBytes128 newVal) ∗ RAfter)) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ rTail) post := by
  rw [hpull]
  have hrel_none : AtomSep.ObjLink.relocSiteAt atom.relocs off = none := by rw [hnorel]; rfl
  have hdec' : Arm64.decode (Arm64.word32OfBytesLE atom.bytes off) =
      some (.strSimd .Q128 vt (.Offset .sp imm)) := by rw [hw]; exact hdec
  have hspAl : AtomSep.checkMemSPAligned (.strSimd .Q128 vt (.Offset .sp imm)) rb = true :=
    AtomSep.spAligned_of_mod16 hsp16
  have hev : AtomSep.evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.strSimd .Q128 vt (.Offset .sp imm)) rb =
      some (rb.sp + imm, leBytes128 newVal, (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64, rb) := by
    dsimp only [AtomSep.evalMemWrite?, AtomSep.evalAddrModePure,
      AtomSep.encodeSimdSizedPure, AtomSep.applyAddrWritebackPure]
    rw [hval]; rfl
  have hlenEq : (leBytes128 oldVal).length = (leBytes128 newVal).length := by
    rw [AtomSep.length_leBytes128, AtomSep.length_leBytes128]
  refine AtomSep.step_atom_memWrite_ptsTo_noReloc (AtomSep.Entails.refl _) hoff_al (by omega)
    hrel_none hal_atom hdec' hspAl hev hlenEq ?_
  rw [AtomSep.atomAddr_add_off_add4, hoff4]; exact hcont

theorem step_seg_str128_uninit_sp {onExit : ProcessOutcome → Prop} {rTail RAfter : SepProp}
    {atom : CodeAtom} {pl : LinkPlacement} {len off off4 : Nat} {w : BitVec 32}
    {vt : Arm64.VReg} {imm : BitVec 64} {newVal : BitVec 128}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = [])
    (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4)
    (hw : Arm64.word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.strSimd .Q128 vt (.Offset .sp imm)))
    (hsp16 : rb.sp.toNat % 16 = 0)
    (hval : rb.readVReg128 vt = newVal)
    (hpull : rTail = ptsToUninit (rb.sp + imm) 16 ∗ RAfter)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗
        (ptsTo (rb.sp + imm) .full (leBytes128 newVal) ∗ RAfter)) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ rTail) post := by
  rw [hpull, ← AtomSep.length_leBytes128 newVal]
  have hrel_none : AtomSep.ObjLink.relocSiteAt atom.relocs off = none := by rw [hnorel]; rfl
  have hdec' : Arm64.decode (Arm64.word32OfBytesLE atom.bytes off) =
      some (.strSimd .Q128 vt (.Offset .sp imm)) := by rw [hw]; exact hdec
  have hspAl : AtomSep.checkMemSPAligned (.strSimd .Q128 vt (.Offset .sp imm)) rb = true :=
    AtomSep.spAligned_of_mod16 hsp16
  have hev : AtomSep.evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.strSimd .Q128 vt (.Offset .sp imm)) rb =
      some (rb.sp + imm, leBytes128 newVal, (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64, rb) := by
    dsimp only [AtomSep.evalMemWrite?, AtomSep.evalAddrModePure,
      AtomSep.encodeSimdSizedPure, AtomSep.applyAddrWritebackPure]
    rw [hval]; rfl
  refine AtomSep.step_atom_memWrite_uninit_noReloc (AtomSep.Entails.refl _) hoff_al (by omega)
    hrel_none hal_atom hdec' hspAl hev ?_
  rw [AtomSep.atomAddr_add_off_add4, hoff4]; exact hcont

meta def evalGroundNatLit? (e : Expr) : Option Nat :=
  let c := e.cleanupAnnotations
  if let some n := c.rawNatLit? then some n
  else if c.isAppOfArity ``OfNat.ofNat 3 then (c.getArg! 1).cleanupAnnotations.rawNatLit?
  else none

meta def evalGroundBvAny? (e : Expr) : Option (Nat × Nat) :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``BitVec.ofNat 2 then
    match evalGroundNatLit? (c.getArg! 0), evalGroundNatLit? (c.getArg! 1) with
    | some w, some v => some (w, v % (2 ^ w))
    | _, _ => none
  else if c.isAppOfArity ``OfNat.ofNat 3 then
    let ty := (c.getArg! 0).cleanupAnnotations
    if ty.isAppOfArity ``BitVec 1 then
      match evalGroundNatLit? (ty.getArg! 0), evalGroundNatLit? (c.getArg! 1) with
      | some w, some v => some (w, v % (2 ^ w))
      | _, _ => none
    else none
  else none

meta partial def rightAssocSep (e : Expr) : MetaM (Expr × Expr) := do
  let ec := e.cleanupAnnotations
  unless ec.isAppOfArity ``AtomSep.sepConj 2 do
    return (e, ← mkEqRefl e)
  let lhs := ec.getArg! 0
  let rhs := ec.getArg! 1
  if lhs.cleanupAnnotations.isAppOfArity ``AtomSep.sepConj 2 then
    let a := lhs.cleanupAnnotations.getArg! 0
    let b := lhs.cleanupAnnotations.getArg! 1
    let h1 := mkApp3 (mkConst ``AtomSep.sepConj_assoc) a b rhs
    let next := mkApp2 (mkConst ``AtomSep.sepConj) a (mkApp2 (mkConst ``AtomSep.sepConj) b rhs)
    let (e', h2) ← rightAssocSep next
    return (e', ← mkEqTrans h1 h2)
  else
    let (rhs', hR) ← rightAssocSep rhs
    let e' := mkApp2 (mkConst ``AtomSep.sepConj) lhs rhs'
    let hCongr ← mkCongrArg (mkApp (mkConst ``AtomSep.sepConj) lhs) hR
    return (e', hCongr)

meta partial def pullPredToFront? (pred : Expr → Bool) (e : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    let head := ec.getArg! 0
    let rest := ec.getArg! 1
    if pred head.cleanupAnnotations then
      return some (head, rest, ← mkEqRefl e)
    let some (found, rAfter, hSub) ← pullPredToFront? pred rest | return none
    let hCongr ← mkCongrArg (mkApp (mkConst ``AtomSep.sepConj) head) hSub
    let hSwap := mkApp3 (mkConst ``AtomSep.sepConj_left_comm) head found rAfter
    return some (found, mkApp2 (mkConst ``AtomSep.sepConj) head rAfter, ← mkEqTrans hCongr hSwap)
  else if pred ec then
    let empE := mkConst ``AtomSep.emp
    let hEmp ← mkEqSymm (mkApp (mkConst ``AtomSep.sepConj_emp) e)
    return some (e, empE, hEmp)
  else
    return none

meta def extractAtomBytesClean (atomNm : Name) : MetaM (Expr × Array UInt8) := do
  let mut nm := atomNm
  for _ in [0 : 8] do
    let some (.const nm' _) := (← getConstInfo nm).value? | break
    nm := nm'
  let some val := (← getConstInfo nm).value? | throwError "extractAtomBytesClean: `{nm}` has no value"
  let valC := val.cleanupAnnotations
  let bytesExpr :=
    if valC.isAppOfArity ``Ntt1024Base.subAtom 2 then valC.getArg! 1 else valC.getArg! 3
  let mut cur := bytesExpr.cleanupAnnotations
  let mut arr : Array UInt8 := #[]
  for _ in [0 : 65536] do
    while cur.isConst do
      let some cval := (← getConstInfo cur.constName!).value? | break
      cur := cval.cleanupAnnotations
    unless cur.isAppOfArity ``List.cons 3 do
      cur := (← whnf cur).cleanupAnnotations
    unless cur.isAppOfArity ``List.cons 3 do
      break
    let mut hd := (cur.getArg! 1).cleanupAnnotations
    while hd.isConst do
      let some hval := (← getConstInfo hd.constName!).value? | break
      hd := hval.cleanupAnnotations
    let bVal ← match evalGroundBvAny? hd with
      | some (_, v) => Pure.pure v
      | none =>
        let some bv ← AtomSep.SymExecImpl.evalClosedBitVecNat? 8 hd
          | throwError "extractAtomBytesClean: non-literal byte `{hd}` in `{atomNm}`"
        Pure.pure bv.toNat
    arr := arr.push bVal.toUInt8
    cur := (cur.getArg! 2).cleanupAnnotations
  unless arr.size ≥ 4 do
    throwError "extractAtomBytesClean: `{atomNm}` extracted {arr.size} bytes"
  return (mkConst atomNm, arr)

meta def mkRawBv64 (n : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 64) (mkRawNatLit n)

meta partial def toRawNatLits (e : Expr) : Expr :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``OfNat.ofNat 3 && (c.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
    match (c.getArg! 1).cleanupAnnotations.rawNatLit? with
    | some n => mkRawNatLit n
    | none => e
  else
    match c with
    | .app f a => mkApp (toRawNatLits f) (toRawNatLits a)
    | _ => c

meta def tryFastPureMVar? (subGoal : MVarId) (onExit midPost : Expr)
    (atomConst atomBytesExpr segLenExpr : Expr) (rawBytes : Array UInt8)
    (hlenPrf hnorelPrf halPrf : Expr)
    (decCacheRef : IO.Ref (Std.HashMap UInt32 (Option (Expr × Expr))))
    (pc P : Expr) : MetaM (Option MVarId) := do
  let segLen := rawBytes.size
  let pcC := pc.cleanupAnnotations
  let pC := P.cleanupAnnotations
  unless pcC.isAppOfArity ``HAdd.hAdd 6 && pC.isAppOfArity ``AtomSep.sepConj 2 do return none
  let baseExpr := pcC.getArg! 4
  let some (64, curOff) := evalGroundBvAny? (pcC.getArg! 5) | return none
  let ctxExpr := pC.getArg! 0
  let rest1 := (pC.getArg! 1).cleanupAnnotations
  unless curOff + 4 ≤ segLen &&
         ctxExpr.cleanupAnnotations.isAppOfArity ``CodeAtomLoaded 2 &&
         ctxExpr.cleanupAnnotations.getArg! 0 == atomConst &&
         rest1.isAppOfArity ``AtomSep.sepConj 2 &&
         (rest1.getArg! 0).cleanupAnnotations.isAppOfArity ``regsOwn 1 do return none
  let plExpr := ctxExpr.cleanupAnnotations.getArg! 1
  let rbC := (rest1.getArg! 0).cleanupAnnotations.getArg! 0 |>.cleanupAnnotations
  let rTail := rest1.getArg! 1
  unless rbC.isAppOfArity ``MachineRegs.mk 35 &&
         (rbC.getArg! 34).cleanupAnnotations.isAppOfArity ``AtomSep.SimdRegs.mk 32 do return none
  let (f34, sv32) := AtomSep.SymExecImpl.extractMachineRegsFields rbC
  let wU32 : UInt32 :=
    rawBytes[curOff]!.toUInt32 ||| (rawBytes[curOff + 1]!.toUInt32 <<< 8) |||
    (rawBytes[curOff + 2]!.toUInt32 <<< 16) ||| (rawBytes[curOff + 3]!.toUInt32 <<< 24)
  let decCache ← decCacheRef.get
  let decOpt ← match decCache[wU32]? with
    | some cached => Pure.pure cached
    | none =>
      let wLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wU32.toNat)
      let decCall := mkApp (mkConst ``Arm64.decode) wLit
      let decW ← whnf decCall
      let res ← if decW.isAppOfArity ``Option.some 2 then
        let ie0 ← AtomSep.SymExecImpl.preReduceConcreteRegs (decW.getArg! 1)
        let ie := toRawNatLits ie0
        let someInst := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Arm64.Instr) ie
        let hd ← mkExpectedTypeHint (← mkEqRefl someInst) (← mkEq decCall someInst)
        Pure.pure (some (ie, hd))
      else Pure.pure none
      decCacheRef.modify (·.insert wU32 res)
      Pure.pure res
  let some (instExpr, hDecLit) := decOpt | return none
  let pcCanon := mkApp2 pcC.appFn!.appFn! baseExpr (AtomSep.SymExecImpl.mkBv64OfNat curOff)
  let some (rbNext, hEval) ← subGoal.withContext (evalFastKyberPure? pcCanon instExpr rbC f34 sv32)
    | return none
  subGoal.withContext do
    let offLit := mkNatLit curOff
    let off4Lit := mkNatLit (curOff + 4)
    let wLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wU32.toNat)
    let w0Expr := mkApp2 (mkConst ``Arm64.word32OfBytesLE) atomBytesExpr offLit
    let hw ← mkExpectedTypeHint (← mkEqRefl wLit) (← mkEq w0Expr wLit)
    let hoffAl ← mkDecideProof (← mkEq (← mkAppM ``HMod.hMod #[offLit, mkNatLit 4]) (mkNatLit 0))
    let hoffBnd ← mkDecideProof (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offLit, mkNatLit 4], segLenExpr])
    let hoff4 ← mkEqRefl off4Lit
    let nextPc := mkApp2 pcC.appFn!.appFn! baseExpr (AtomSep.SymExecImpl.mkBv64OfNat (curOff + 4))
    let nextPre := mkApp2 (mkConst ``AtomSep.sepConj) ctxExpr
      (mkApp2 (mkConst ``AtomSep.sepConj) (mkApp (mkConst ``regsOwn) rbNext) rTail)
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar
      (mkApp4 (mkConst ``Reaches) onExit nextPc nextPre midPost) (← subGoal.getTag)
    let stepPrf := mkAppN (mkConst ``step_seg_pure)
      #[onExit, rTail, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit,
        instExpr, rbC, rbNext, midPost, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4,
        hw, hDecLit, hEval, nextMVar]
    subGoal.assign stepPrf
    return some nextMVar.mvarId!

meta def canonKeccakGoal (mvarId0 : MVarId) (atomConst : Expr) : MetaM MVarId := do
  let mvarId ← AtomSep.SymExecImpl.normGoalRegsInPlace mvarId0 (etaBareFVar := false)
  mvarId.withContext do
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``Reaches 4 do return mvarId
    let onExit := goalTy.getArg! 0
    let pc := goalTy.getArg! 1
    let P := goalTy.getArg! 2
    let post := goalTy.getArg! 3
    let (pcCanon, hPcEq?) ← match ← AtomSep.SymExecImpl.parseAtomPc? pc with
      | some (plE, idE, curOff, hOpt) =>
        let baseE := mkApp2 (mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) plE idE
        let cPc ← mkAppM ``HAdd.hAdd #[baseE, mkRawBv64 curOff]
        let hEq ← match hOpt with
          | some h => mkExpectedTypeHint h (← mkEq pc cPc)
          | none => mkExpectedTypeHint (← mkEqRefl cPc) (← mkEq pc cPc)
        Pure.pure (cPc, some hEq)
      | none => Pure.pure (pc, none)
    let pC := P.cleanupAnnotations
    let pAlreadyOk : Bool :=
      if pC.isAppOfArity ``AtomSep.sepConj 2 then
        let c0 := (pC.getArg! 0).cleanupAnnotations
        let r1 := (pC.getArg! 1).cleanupAnnotations
        c0.isAppOfArity ``CodeAtomLoaded 2 && c0.getArg! 0 == atomConst &&
        r1.isAppOfArity ``AtomSep.sepConj 2 &&
        (r1.getArg! 0).cleanupAnnotations.isAppOfArity ``regsOwn 1
      else false
    if pAlreadyOk then
      if pc == pcCanon then
        return mvarId
      else if let some hPc := hPcEq? then
        let nextTy := mkApp4 (mkConst ``Reaches) onExit pcCanon P post
        let nextMVar ← mkFreshExprSyntheticOpaqueMVar nextTy (← mvarId.getTag)
        mvarId.assign (mkAppN (mkConst ``reaches_eq_pc_pre)
          #[onExit, pc, pcCanon, P, P, post, hPc, ← mkEqRefl P, nextMVar])
        return nextMVar.mvarId!
      else
        return mvarId
    let (pR, hAssoc) ← rightAssocSep P
    let some (codeAtom, r1, hPull1) ← pullPredToFront?
        (fun a => a.isAppOfArity ``CodeAtomLoaded 2 && a.getArg! 0 == atomConst) pR
      | return mvarId
    let some (regsAtom, r2, hPull2) ← pullPredToFront?
        (fun a => a.isAppOfArity ``regsOwn 1) r1
      | return mvarId
    let pCanon := mkApp2 (mkConst ``AtomSep.sepConj) codeAtom
      (mkApp2 (mkConst ``AtomSep.sepConj) regsAtom r2)
    let hStep2 ← mkCongrArg (mkApp (mkConst ``AtomSep.sepConj) codeAtom) hPull2
    let hPEq ← mkEqTrans hAssoc (← mkEqTrans hPull1 hStep2)
    let hPc ← match hPcEq? with
      | some h => Pure.pure h
      | none => mkEqRefl pcCanon
    let nextTy := mkApp4 (mkConst ``Reaches) onExit pcCanon pCanon post
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar nextTy (← mvarId.getTag)
    mvarId.assign (mkAppN (mkConst ``reaches_eq_pc_pre)
      #[onExit, pc, pcCanon, P, pCanon, post, hPc, hPEq, nextMVar])
    return nextMVar.mvarId!

meta def matchSpSlotAtom? (allowUninit : Bool) (spExpr targetAddr : Expr) (immNat : Nat)
    (atom : Expr) : MetaM (Option (Bool × Expr × Expr × Expr × Expr)) := do
  let hc := atom.cleanupAnnotations
  if hc.isAppOfArity ``AtomSep.ptsTo 3 then
    let sa := (hc.getArg! 0).cleanupAnnotations
    let dq := hc.getArg! 1
    let bs := (hc.getArg! 2).cleanupAnnotations
    if sa.isAppOfArity ``HAdd.hAdd 6 &&
       (sa.getArg! 4).cleanupAnnotations == spExpr.cleanupAnnotations &&
       evalGroundBvAny? (sa.getArg! 5) == some (64, immNat) &&
       bs.isAppOfArity ``Arm64.leBytes128 1 then
      let val128 := bs.getArg! 0
      let targetAtom := mkApp3 (mkConst ``AtomSep.ptsTo) targetAddr dq (mkApp (mkConst ``Arm64.leBytes128) val128)
      let hHead ← mkExpectedTypeHint (← mkEqRefl targetAtom) (← mkEq atom targetAtom)
      return some (false, dq, val128, targetAtom, hHead)
  else if allowUninit && hc.isAppOfArity ``AtomSep.ptsToUninit 2 then
    let sa := (hc.getArg! 0).cleanupAnnotations
    if sa.isAppOfArity ``HAdd.hAdd 6 &&
       (sa.getArg! 4).cleanupAnnotations == spExpr.cleanupAnnotations &&
       evalGroundBvAny? (sa.getArg! 5) == some (64, immNat) &&
       evalGroundNatLit? (hc.getArg! 1) == some 16 then
      let nat16 ← mkAppOptM ``OfNat.ofNat #[mkConst ``Nat, mkNatLit 16, none]
      let targetAtom := mkApp2 (mkConst ``AtomSep.ptsToUninit) targetAddr nat16
      let hHead ← mkExpectedTypeHint (← mkEqRefl targetAtom) (← mkEq atom targetAtom)
      return some (true, targetAtom, targetAtom, targetAtom, hHead)
  return none

meta partial def pullSpSlot? (allowUninit : Bool) (spExpr targetAddr : Expr) (immNat : Nat)
    (e : Expr) : MetaM (Option (Bool × Expr × Expr × Expr × Expr × Expr)) := do
  let ec := e.cleanupAnnotations
  if !ec.isAppOfArity ``AtomSep.sepConj 2 then
    let some (isU, dq, val128, targetAtom, hHead) ← matchSpSlotAtom? allowUninit spExpr targetAddr immNat e
      | return none
    let hEmp ← mkEqSymm (mkApp (mkConst ``AtomSep.sepConj_emp) targetAtom)
    return some (isU, dq, val128, targetAtom, mkConst ``AtomSep.emp, ← mkEqTrans hHead hEmp)
  let head := ec.getArg! 0
  let rest := ec.getArg! 1
  if let some (isU, dq, val128, targetAtom, hHead) ← matchSpSlotAtom? allowUninit spExpr targetAddr immNat head then
    let fnLam := Expr.lam `x (mkConst ``SepProp) (mkApp2 (mkConst ``AtomSep.sepConj) (.bvar 0) rest) .default
    return some (isU, dq, val128, targetAtom, rest, ← mkCongrArg fnLam hHead)
  let some (isU, dq, val128, targetAtom, rAfter, hSub) ← pullSpSlot? allowUninit spExpr targetAddr immNat rest
    | return none
  let hCongr ← mkCongrArg (mkApp (mkConst ``AtomSep.sepConj) head) hSub
  let hSwap := mkApp3 (mkConst ``AtomSep.sepConj_left_comm) head targetAtom rAfter
  return some (isU, dq, val128, targetAtom, mkApp2 (mkConst ``AtomSep.sepConj) head rAfter, ← mkEqTrans hCongr hSwap)

meta def decodeSpQ128Opcode? (wU32 : UInt32) :
    MetaM (Option (Bool × Expr × Nat × Nat × Expr × Expr)) := do
  let masked := wU32 &&& 0xffc003e0
  let isLdr := masked == 0x3dc003e0
  let isStr := masked == 0x3d8003e0
  unless isLdr || isStr do return none
  let vtIdx := (wU32 &&& 0x1f).toNat
  let immNat := (((wU32 >>> 10) &&& 0xfff).toNat) * 16
  let wLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wU32.toNat)
  let decCall := mkApp (mkConst ``Arm64.decode) wLit
  let vtCanon := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 5) (mkNatLit vtIdx)
  let immCanon := AtomSep.SymExecImpl.mkBv64OfNat immNat
  let addrCanon := mkApp2 (mkConst ``Arm64.AddrMode.Offset) (mkConst ``Arm64.Reg.sp) immCanon
  let ieCanon := mkApp3
    (mkConst (if isLdr then ``Arm64.Instr.ldrSimd else ``Arm64.Instr.strSimd))
    (mkConst ``Arm64.SimdMemSize.Q128) vtCanon addrCanon
  let someInstCanon := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Arm64.Instr) ieCanon
  let hDecLit ← mkExpectedTypeHint (← mkEqRefl someInstCanon) (← mkEq decCall someInstCanon)
  return some (isLdr, vtCanon, vtIdx, immNat, immCanon, hDecLit)

meta def tryFastLdrStrSpMVar? (subGoal : MVarId) (onExit midPost : Expr)
    (atomConst atomBytesExpr segLenExpr : Expr) (rawBytes : Array UInt8)
    (hlenPrf hnorelPrf halPrf hsp16Prf : Expr)
    (spDecCacheRef : IO.Ref (Std.HashMap UInt32 (Option (Bool × Expr × Nat × Nat × Expr × Expr))))
    (pc P : Expr) : MetaM (Option MVarId) := do
  let segLen := rawBytes.size
  let pcC := pc.cleanupAnnotations
  let pC := P.cleanupAnnotations
  unless pcC.isAppOfArity ``HAdd.hAdd 6 && pC.isAppOfArity ``AtomSep.sepConj 2 do return none
  let baseExpr := pcC.getArg! 4
  let some (64, curOff) := evalGroundBvAny? (pcC.getArg! 5) | return none
  let ctxExpr := pC.getArg! 0
  let rest1 := (pC.getArg! 1).cleanupAnnotations
  unless curOff + 4 ≤ segLen &&
         ctxExpr.cleanupAnnotations.isAppOfArity ``CodeAtomLoaded 2 &&
         ctxExpr.cleanupAnnotations.getArg! 0 == atomConst &&
         rest1.isAppOfArity ``AtomSep.sepConj 2 &&
         (rest1.getArg! 0).cleanupAnnotations.isAppOfArity ``regsOwn 1 do return none
  let plExpr := ctxExpr.cleanupAnnotations.getArg! 1
  let rbC := (rest1.getArg! 0).cleanupAnnotations.getArg! 0 |>.cleanupAnnotations
  let rTail := rest1.getArg! 1
  unless rbC.isAppOfArity ``MachineRegs.mk 35 &&
         (rbC.getArg! 34).cleanupAnnotations.isAppOfArity ``AtomSep.SimdRegs.mk 32 do return none
  let (f34, sv32) := AtomSep.SymExecImpl.extractMachineRegsFields rbC
  let wU32 : UInt32 :=
    rawBytes[curOff]!.toUInt32 ||| (rawBytes[curOff + 1]!.toUInt32 <<< 8) |||
    (rawBytes[curOff + 2]!.toUInt32 <<< 16) ||| (rawBytes[curOff + 3]!.toUInt32 <<< 24)
  let spCache ← spDecCacheRef.get
  let decOpt ← match spCache[wU32]? with
    | some cached => Pure.pure cached
    | none =>
      let res ← decodeSpQ128Opcode? wU32
      spDecCacheRef.modify (·.insert wU32 res)
      Pure.pure res
  let some (isLdr, vt, vtIdx, immNat, immE, hDecLit) := decOpt | return none
  let spExpr := f34[31]!
  subGoal.withContext do
    let rbSpProj := mkApp (mkConst ``MachineRegs.sp) rbC
    let targetAddr ← mkAppM ``HAdd.hAdd #[rbSpProj, immE]
    let (eR, hAssoc) ← rightAssocSep rTail
    let some (isU, dq, val128, _, rAfter, hPullR) ← pullSpSlot? (!isLdr) spExpr targetAddr immNat eR
      | return none
    let hPull ← mkEqTrans hAssoc hPullR
    let offLit := mkNatLit curOff
    let off4Lit := mkNatLit (curOff + 4)
    let wLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wU32.toNat)
    let w0Expr := mkApp2 (mkConst ``Arm64.word32OfBytesLE) atomBytesExpr offLit
    let hw ← mkExpectedTypeHint (← mkEqRefl wLit) (← mkEq w0Expr wLit)
    let hoffAl ← mkDecideProof (← mkEq (← mkAppM ``HMod.hMod #[offLit, mkNatLit 4]) (mkNatLit 0))
    let hoffBnd ← mkDecideProof (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offLit, mkNatLit 4], segLenExpr])
    let hoff4 ← mkEqRefl off4Lit
    let nextPc := mkApp2 pcC.appFn!.appFn! baseExpr (AtomSep.SymExecImpl.mkBv64OfNat (curOff + 4))
    let spTargetAddr ← mkAppM ``HAdd.hAdd #[spExpr, AtomSep.SymExecImpl.mkBv64OfNat immNat]
    if isLdr then
      let rbNext := mkRbVHelper f34 sv32 vtIdx val128
      let hrb' ← mkExpectedTypeHint (← mkEqRefl rbNext)
        (← mkEq (mkApp3 (mkConst ``MachineRegs.writeVReg128) rbC vt val128) rbNext)
      let newSlot := mkApp3 (mkConst ``AtomSep.ptsTo) spTargetAddr dq (mkApp (mkConst ``Arm64.leBytes128) val128)
      let nextTail := mkApp2 (mkConst ``AtomSep.sepConj) newSlot rAfter
      let nextPre := mkApp2 (mkConst ``AtomSep.sepConj) ctxExpr
        (mkApp2 (mkConst ``AtomSep.sepConj) (mkApp (mkConst ``regsOwn) rbNext) nextTail)
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar
        (mkApp4 (mkConst ``Reaches) onExit nextPc nextPre midPost) (← subGoal.getTag)
      let stepPrf := mkAppN (mkConst ``step_seg_ldr128_sp)
        #[onExit, rTail, rAfter, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit,
          vt, immE, dq, val128, rbC, rbNext, midPost,
          hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hDecLit, hsp16Prf, hrb', hPull, nextMVar]
      subGoal.assign stepPrf
      return some nextMVar.mvarId!
    else
      let newVal := sv32[vtIdx]!
      let hval ← mkExpectedTypeHint (← mkEqRefl newVal)
        (← mkEq (mkApp2 (mkConst ``MachineRegs.readVReg128) rbC vt) newVal)
      let newSlot := mkApp3 (mkConst ``AtomSep.ptsTo) spTargetAddr (mkConst ``Dfrac.full)
        (mkApp (mkConst ``Arm64.leBytes128) newVal)
      let nextTail := mkApp2 (mkConst ``AtomSep.sepConj) newSlot rAfter
      let nextPre := mkApp2 (mkConst ``AtomSep.sepConj) ctxExpr
        (mkApp2 (mkConst ``AtomSep.sepConj) (mkApp (mkConst ``regsOwn) rbC) nextTail)
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar
        (mkApp4 (mkConst ``Reaches) onExit nextPc nextPre midPost) (← subGoal.getTag)
      let stepPrf :=
        if isU then
          mkAppN (mkConst ``step_seg_str128_uninit_sp)
            #[onExit, rTail, rAfter, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit,
              vt, immE, newVal, rbC, midPost,
              hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hDecLit, hsp16Prf, hval, hPull, nextMVar]
        else
          mkAppN (mkConst ``step_seg_str128_sp)
            #[onExit, rTail, rAfter, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit,
              vt, immE, val128, newVal, rbC, midPost,
              hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hDecLit, hsp16Prf, hval, hPull, nextMVar]
      subGoal.assign stepPrf
      return some nextMVar.mvarId!

meta def runKeccakSegChunk (mvarId0 : MVarId) (atomConst atomBytesExpr segLenExpr : Expr)
    (rawBytes : Array UInt8) (hlenPrf hnorelPrf halPrf hsp16Prf : Expr)
    (decCacheRef : IO.Ref (Std.HashMap UInt32 (Option (Expr × Expr))))
    (spDecCacheRef : IO.Ref (Std.HashMap UInt32 (Option (Bool × Expr × Nat × Nat × Expr × Expr))))
    (stopOff maxSteps : Nat) : MetaM (MVarId × Nat × Bool) := do
  let curGoal ← canonKeccakGoal mvarId0 atomConst
  curGoal.withContext do
    let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``Reaches 4 do
      throwError "sym_keccak_seg: expected `Reaches` goal"
    let onExit := goalTy.getArg! 0
    let pc0 := goalTy.getArg! 1
    let P0 := goalTy.getArg! 2
    let post := goalTy.getArg! 3
    if let some (_, _, off0, _) ← AtomSep.SymExecImpl.parseAtomPc? pc0 then
      if off0 == stopOff then return (curGoal, 0, true)
    let mPcNext ← mkFreshExprMVar AtomSep.SymExecImpl.bv64Type
    let mPNext ← mkFreshExprMVar (mkConst ``SepProp)
    let midPost := Expr.lam `pc' AtomSep.SymExecImpl.bv64Type
      (mkApp2 (mkConst ``AtomSep.sepConj)
        (mkApp (mkConst ``AtomSep.pure)
          (mkApp3 (mkConst ``Eq [Level.one]) AtomSep.SymExecImpl.bv64Type (.bvar 0) mPcNext))
        mPNext)
      .default
    let rawChunkTy := mkApp4 (mkConst ``Reaches) onExit pc0 P0 midPost
    let mChunk ← mkFreshExprSyntheticOpaqueMVar rawChunkTy
    let mut subGoal := mChunk.mvarId!
    let mut stepsDone := 0
    let mut reachedStop := false
    while stepsDone < maxSteps do
      let ty := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
      let pc := ty.getArg! 1
      let P := ty.getArg! 2
      if let some (_, _, curOffCheck, _) ← subGoal.withContext (AtomSep.SymExecImpl.parseAtomPc? pc) then
        if curOffCheck == stopOff then
          reachedStop := true
          break
      match ← tryFastPureMVar? subGoal onExit midPost atomConst atomBytesExpr segLenExpr
                rawBytes hlenPrf hnorelPrf halPrf decCacheRef pc P with
      | some nextSub => subGoal := nextSub
      | none =>
        match ← tryFastLdrStrSpMVar? subGoal onExit midPost atomConst atomBytesExpr segLenExpr
                  rawBytes hlenPrf hnorelPrf halPrf hsp16Prf spDecCacheRef pc P with
        | some nextSub => subGoal := nextSub
        | none =>
          subGoal ← stepSingleMlkemInstr subGoal
          subGoal ← canonKeccakGoal subGoal atomConst
      stepsDone := stepsDone + 1
    subGoal ← AtomSep.SymExecImpl.finishStepCont subGoal (AtomSep.SymExecImpl.mkBv64OfNat 0) 0
      (normPcAndRegs := false) (reassocPre := true)
    subGoal ← canonKeccakGoal subGoal atomConst
    let (pcEnd, PEnd, endHit) ← subGoal.withContext do
      let endTy := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
      let pcE := endTy.getArg! 1
      let pE := endTy.getArg! 2
      let hit ← match ← AtomSep.SymExecImpl.parseAtomPc? pcE with
        | some (_, _, curOffCheck, _) => Pure.pure (curOffCheck == stopOff)
        | none => Pure.pure false
      unless (← isDefEq mPcNext pcE) && (← isDefEq mPNext pE) do
        throwError "sym_keccak_seg: failed unifying chunk boundary state"
      subGoal.assign (mkApp3 (mkConst ``Reaches.refl) onExit pcE pE)
      Pure.pure (← instantiateMVars pcE, ← instantiateMVars pE, hit)
    if endHit then reachedStop := true
    let chunkPrf ← instantiateMVars mChunk
    let chunkTy ← instantiateMVars rawChunkTy
    let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Reaches) onExit pcEnd PEnd post)
    let cutBody := mkAppN (mkConst ``AtomSep.Reaches.cut_at) #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
    curGoal.assign (mkApp (Expr.lam `_hChunk chunkTy cutBody .default) chunkPrf)
    return (← latchSegRegsAndFpsr mNext.mvarId!, stepsDone, reachedStop)

meta def symKeccakSegCore (mvarId0 : MVarId) (atomNm : Name)
    (hlenPrf hnorelPrf halPrf hsp16Prf : Expr) (stopOff : Nat) (chunkSize : Nat := 64) : MetaM MVarId :=
  AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
    let (atomConst, rawBytes) ← extractAtomBytesClean atomNm
    let segLenExpr := mkNatLit rawBytes.size
    let atomBytesExpr := mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomConst
    let decCacheRef ← IO.mkRef ({} : Std.HashMap UInt32 (Option (Expr × Expr)))
    let spDecCacheRef ← IO.mkRef ({} : Std.HashMap UInt32 (Option (Bool × Expr × Nat × Nat × Expr × Expr)))
    let mut curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace mvarId0 (etaBareFVar := false)
    for _ in [0 : 96] do
      let (nextGoal, stepsInChunk, reachedStop) ←
        runKeccakSegChunk curGoal atomConst atomBytesExpr segLenExpr rawBytes
          hlenPrf hnorelPrf halPrf hsp16Prf decCacheRef spDecCacheRef stopOff chunkSize
      curGoal := nextGoal
      if reachedStop || stepsInChunk == 0 then break
    return curGoal

elab "sym_keccak_seg" ppSpace atomId:ident ppSpace hlenId:ident ppSpace hnorelId:ident
    ppSpace halId:ident ppSpace hsp16Id:ident ppSpace "to" ppSpace stopStx:num : tactic =>
  withMainContext do
    let hlen := mkConst (← resolveGlobalConstNoOverload hlenId)
    let hnorel := mkConst (← resolveGlobalConstNoOverload hnorelId)
    let hal := mkConst (← resolveGlobalConstNoOverload halId)
    let hsp16 ← elabTerm hsp16Id none
    replaceMainGoal [← symKeccakSegCore (← getMainGoal) (← resolveGlobalConstNoOverload atomId) hlen hnorel hal hsp16 stopStx.getNat]

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0
