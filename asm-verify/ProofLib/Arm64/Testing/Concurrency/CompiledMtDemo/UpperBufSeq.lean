/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic.ABI
public import ProofLib.Arm64.Testing.Concurrency.CompiledMtDemo.MtDemoAtoms
import ProofLib.Arm64.SymExec.Stepper
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.BV.FlagsCore
import ProofLib.Arm64.Logic.World

/-!
# Sequential `AbiCallOk` Specification for Compiled `upper_buf`

Verifies the real AArch64 `upper_buf` atom (`upper_bufAtom`, 11 instructions, 0 relocations,
0 stack bytes) from `MtDemoAtoms.lean` against an in-place ASCII-uppercasing `AbiSpec`.
-/

set_option autoImplicit false

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

namespace ProofLib.Arm64.Testing.Concurrency.CompiledMtDemo

/-- Uppercase ASCII lowercase bytes `'a'..'z'` (`0x61..0x7a`) in place; leave all other bytes
    unchanged. -/
@[expose] public def asciiUpperByte (b : BitVec 8) : BitVec 8 :=
  if 0x61#8 ≤ b ∧ b ≤ 0x7a#8 then b - 0x20#8 else b

/-- AAPCS64 contract for `upper_buf(buf, len)`: maps `asciiUpperByte` in place over
    `ptsTo rb.x0 .full bs` with zero stack usage. -/
@[expose] public def mtDemoUpperBufSpec (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x1 = BitVec.ofNat 64 bs.length ∧ rb.x0.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      ptsTo rb.x0 .full bs
  post := fun rb _ =>
    ptsTo rb.x0 .full (bs.map asciiUpperByte)

private theorem sub_0x61_ule_0x19_iff (b : BitVec 8) :
    b.zeroExtend 32 - 0x61#32 ≤ 0x19#32 ↔ 0x61#8 ≤ b ∧ b ≤ 0x7a#8 := by
  bv_omega

private theorem truncate8_zeroExtend32_sub_0x20 (b : BitVec 8) :
    (b.zeroExtend 32 - 0x20#32).truncate 8 = b - 0x20#8 := by
  bv_omega

private theorem sep_pull_third_out (A B C D : SepProp) :
    (A ∗ B ∗ C ∗ D) ⊢ ((A ∗ B ∗ D) ∗ C) := by
  sep_perm

private theorem sep_push_into_post {φ : Prop} {Φ : MachineRegs → SepProp} (F : SepProp) :
    ((⌜φ⌝ ∗ ∃ₛ rb', Φ rb') ∗ F) ⊢ (⌜φ⌝ ∗ ∃ₛ rb', Φ rb' ∗ F) := by
  rw [sepConj_assoc, sepExists_sepConj_left]
  exact Entails.rfl

/-- `CodeAtomLoaded upper_bufAtom pl` (44 executable bytes) is disjoint from a full `2^64`-byte
    writable buffer covering the entire address space. -/
private theorem upper_buf_len_lt_pow64 (pl : LinkPlacement) (bs : List (BitVec 8))
    (hlen : bs.length = 2 ^ 64) :
    (CodeAtomLoaded upper_bufAtom pl ∗ ptsTo 0#64 .full bs) ⊢ ⌜False⌝ := by
  unfold CodeAtomLoaded
  rw [sepExists_sepConj_left]
  apply sepExists_elim
  intro slice
  rw [sepConj_assoc]
  apply pure_sepConj_elim_left
  intro hreal
  have hcodeLen : 0 < slice.length := by
    have hlenEq : slice.length = upper_bufAtom.bytes.length := by
      unfold codeAtomRealizesSlice at hreal
      simp only [Bool.and_eq_true, beq_iff_eq] at hreal
      exact hreal.1.1.1.1.2
    rw [hlenEq]
    decide
  let addr := pl.atomAddr upper_bufAtom.id
  have hsplit : ptsTo 0#64 .full bs =
      (ptsTo 0#64 .full (bs.take addr.toNat) ∗ ptsTo addr .full (bs.drop addr.toNat)) := by
    have h := AtomSep.ptsTo_split_at (addr := 0#64) (dq := .full) (bs := bs) (n := addr.toNat)
      (by omega) (by omega)
    simpa [BitVec.ofNat_toNat] using h
  have hdropPos : 0 < (bs.drop addr.toNat).length := by
    simp [hlen]; omega
  rw [hsplit]
  have hdisj : (codeAt addr slice ∗ ptsTo addr .full (bs.drop addr.toNat)) ⊢ ⌜False⌝ :=
    codeAt_disjoint_ptsTo_own (q := Qp.full) hcodeLen hdropPos
  refine (Entails.trans (by sep_perm) (sepConj_mono hdisj Entails.rfl)).trans ?_
  exact pure_sepConj_elim_left False.elim

/-- Single-byte loop body (`+0x04..+0x1c`): uppercases the byte at `ptr` in place and transfers
    control to the loop latch at `+0x1c`, preserving `x0`, `x1`, `x30`, and callee-saved regs. -/
private theorem upper_buf_byte_step
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (b : BitVec 8) (ptr : BitVec 64) (rb : MachineRegs) (R : SepProp)
    (post : BitVec 64 → SepProp)
    (hx0 : rb.x0 = ptr) (hx30 : rb.x30 = rb0.x30) (hcs : CalleeSavedPreserved rb0 rb)
    (hlatch : ∀ (bOut : BitVec 8), bOut = asciiUpperByte b →
      ∀ rbL : MachineRegs,
        rbL.x0 = ptr → rbL.x1 = rb.x1 → rbL.x30 = rb0.x30 →
        CalleeSavedPreserved rb0 rbL →
        Reaches onExit (pl.atomAddr upper_bufAtom.id + 0x1c#64)
          (CodeAtomLoaded upper_bufAtom pl ∗ regsOwn rbL ∗ ptsTo ptr .full [bOut] ∗ R) post) :
    Reaches onExit (pl.atomAddr upper_bufAtom.id + 4#64)
      (CodeAtomLoaded upper_bufAtom pl ∗ regsOwn rb ∗ ptsTo ptr .full [b] ∗ R) post := by
  sym_steps
  sym_branch hhi
  · simp only [decide_eq_true_eq] at hhi
    have hsame : b = asciiUpperByte b := by
      simp only [asciiUpperByte]
      have hnot : ¬ (0x61#8 ≤ b ∧ b ≤ 0x7a#8) :=
        mt (sub_0x61_ule_0x19_iff b).mpr (BitVec.not_le.mpr (by simpa using hhi))
      simp [hnot]
    refine hlatch b hsame _ hx0 rfl hx30 (by cases hcs; constructor <;> assumption)
  · simp only [decide_eq_false_iff_not] at hhi
    sym_steps 2
    have hbyte : (b.zeroExtend 32 - 0x20#32).truncate 8 = asciiUpperByte b := by
      rw [truncate8_zeroExtend32_sub_0x20]
      have hlo : 0x61#8 ≤ b ∧ b ≤ 0x7a#8 :=
        (sub_0x61_ule_0x19_iff b).mp (BitVec.not_lt.mp (by simpa using hhi))
      simp [asciiUpperByte, hlo]
    refine hlatch _ ?_ _ hx0 rfl hx30 (by cases hcs; constructor <;> assumption)
    simpa [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth] using hbyte

/-- Loop-body verification starting at `upper_buf + 0x4` (`ldrb w8, [x0]`). -/
private theorem upper_buf_loop
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs) :
    ∀ (rest : List (BitVec 8)) (b : BitVec 8) (ptr : BitVec 64) (rb : MachineRegs),
      rb.x0 = ptr →
      rb.x1 = BitVec.ofNat 64 (rest.length + 1) →
      rb.x30 = rb0.x30 →
      CalleeSavedPreserved rb0 rb →
      rest.length + 1 < 2 ^ 64 →
      Reaches onExit (pl.atomAddr upper_bufAtom.id + 4#64)
        (CodeAtomLoaded upper_bufAtom pl ∗ regsOwn rb ∗ ptsTo ptr .full (b :: rest))
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
          ptsTo ptr .full (asciiUpperByte b :: rest.map asciiUpperByte)) := by
  intro rest
  induction rest with
  | nil =>
      intro b ptr rb hx0 hx1 hx30 hcs _
      refine Reaches.conseq (by sep_perm) (fun _ => Entails.rfl)
        (upper_buf_byte_step onExit pl rb0 b ptr rb emp _ hx0 hx30 hcs ?_)
      rintro _ rfl rbL _ hx1L hx30L hcsL
      have hx1One : rbL.x1 = 1#64 := hx1L.trans hx1
      sym_steps
      sym_branch hne
      · exfalso
        simp [hx1One] at hne
      · sym_steps
        sym_ret
  | cons b' rest' ih =>
      intro b ptr rb hx0 hx1 hx30 hcs hlt
      have hsplit : ptsTo ptr .full (b :: b' :: rest') =
          (ptsTo ptr .full [b] ∗ ptsTo (ptr + 1#64) .full (b' :: rest')) := by
        have h := AtomSep.ptsTo_split_at (addr := ptr) (dq := .full)
          (bs := b :: b' :: rest') (n := 1) (by simp) (by simp at hlt; simp; omega)
        simpa using h
      have hjoin :
          (ptsTo ptr .full [asciiUpperByte b] ∗
            ptsTo (ptr + 1#64) .full (asciiUpperByte b' :: rest'.map asciiUpperByte)) =
          ptsTo ptr .full (asciiUpperByte b :: asciiUpperByte b' :: rest'.map asciiUpperByte) := by
        have h := AtomSep.ptsTo_split_at (addr := ptr) (dq := .full)
          (bs := asciiUpperByte b :: asciiUpperByte b' :: rest'.map asciiUpperByte) (n := 1)
          (by simp) (by simp at hlt; simp; omega)
        simpa using h.symm
      rw [hsplit]
      refine Reaches.conseq (by sep_perm) (fun _ => Entails.rfl)
        (upper_buf_byte_step onExit pl rb0 b ptr rb (ptsTo (ptr + 1#64) .full (b' :: rest')) _
          hx0 hx30 hcs ?_)
      rintro _ rfl rbL hx0L hx1L hx30L hcsL
      have hx1Val : rbL.x1 = BitVec.ofNat 64 (rest'.length + 2) := hx1L.trans hx1
      sym_steps
      sym_branch hne
      · have hx1Sub : BitVec.ofNat 64 (rest'.length + 2) - 1#64 =
            BitVec.ofNat 64 (rest'.length + 1) := by
          rw [show BitVec.ofNat 64 (rest'.length + 2) =
              BitVec.ofNat 64 (rest'.length + 1) + 1#64 from BitVec.ofNat_add _ 1,
              BitVec.add_sub_cancel]
        refine Reaches.conseq (sep_pull_third_out _ _ _ _) ?_
          (Reaches.frame (ptsTo ptr .full [asciiUpperByte b])
            (ih b' (ptr + 1#64) _ ?_ ?_ ?_ ?_ ?_))
        · intro pc'
          refine (sep_push_into_post _).trans (sepConj_mono Entails.rfl ?_)
          apply sepExists_elim
          intro rb'
          refine Entails.trans ?_ (sepExists_intro _ rb')
          dsimp only [List.map]
          rw [← hjoin]
          sep_perm
        · dsimp only; rw [hx0L]
        · dsimp only; rw [hx1Val, hx1Sub]
        · exact hx30L
        · cases hcsL; constructor <;> assumption
        · simp at hlt; omega
      · exfalso
        have hnz : BitVec.ofNat 64 (rest'.length + 2) ≠ 1#64 := fun heq => by
          have := congrArg BitVec.toNat heq
          simp [Nat.mod_eq_of_lt (by simp at hlt; omega : rest'.length + 2 < 2 ^ 64)] at this
        simp [hx1Val, hnz] at hne

/-- Compiled `upper_bufAtom` satisfies `mtDemoUpperBufSpec bs` at any link placement `pl`. -/
public theorem mtDemo_upper_buf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr upper_bufAtom.id)
      (CodeAtomLoaded upper_bufAtom pl) (mtDemoUpperBufSpec bs) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only [mtDemoUpperBufSpec]
  refine Reaches.conseq
    (P' := ⌜rb0.x1 = BitVec.ofNat 64 bs.length ∧ rb0.x0.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      (CodeAtomLoaded upper_bufAtom pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗
        ptsTo rb0.x0 .full bs))
    (by sep_perm) (fun _ => Entails.rfl) ?_
  apply Reaches.pure_left
  rintro ⟨hx1, hbound⟩
  by_cases hfull : bs.length = 2 ^ 64
  · have hx0 : rb0.x0 = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
    rw [hx0]
    refine Reaches.conseq (P' := ⌜False⌝ ∗ emp) ?_ (fun _ => Entails.rfl)
      (Reaches.pure_left False.elim)
    refine Entails.trans
      (by sep_perm : _ ⊢ (CodeAtomLoaded upper_bufAtom pl ∗ ptsTo 0#64 .full bs) ∗
        (regsOwn rb0 ∗ StackBelow rb0.sp 0)) ?_
    exact (sepConj_mono (upper_buf_len_lt_pow64 pl bs hfull) Entails.rfl).trans
      (pure_sepConj_elim_left False.elim)
  · have hlt : bs.length < 2 ^ 64 := by omega
    cases bs with
    | nil =>
        sym_branch hcbz
        · sym_steps
          sym_ret
        · exfalso
          simp [hx1] at hcbz
    | cons b rest =>
        sym_branch hcbz
        · exfalso
          have hnz : BitVec.ofNat 64 (rest.length + 1) ≠ 0#64 := fun heq => by
            have := congrArg BitVec.toNat heq
            simp [Nat.mod_eq_of_lt (by simp at hlt; omega : rest.length + 1 < 2 ^ 64)] at this
          simp [hx1, hnz] at hcbz
        · have hloop := upper_buf_loop onExit pl rb0 rest b rb0.x0 rb0 rfl
            (by simpa using hx1) rfl (CalleeSavedPreserved.refl rb0) (by simpa using hlt)
          refine Reaches.conseq (by sep_perm) ?_ (Reaches.frame (StackBelow rb0.sp 0) hloop)
          intro pc'
          refine (sep_push_into_post _).trans (sepConj_mono Entails.rfl ?_)
          apply sepExists_elim
          intro rb'
          refine Entails.trans ?_ (sepExists_intro _ rb')
          dsimp only [CalleeSavedPreservedFor, List.map]
          sep_perm

end ProofLib.Arm64.Testing.Concurrency.CompiledMtDemo
