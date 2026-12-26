/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Pure.Qsort
public import VerifiedLibraries.Musl.Proofs.Qsort.Defs
public import VerifiedLibraries.Musl.Proofs.Qsort.Swap
import VerifiedLibraries.Musl.Proofs.Pure.QsortAlgo
import VerifiedLibraries.Musl.Proofs.Qsort.NintherSort3
import VerifiedLibraries.Musl.Proofs.Qsort.InsertionSort
import VerifiedLibraries.Musl.Proofs.Qsort.Heapsort
import VerifiedLibraries.Musl.Proofs.Qsort.PartitionLeft
import VerifiedLibraries.Musl.Proofs.Qsort.PartitionBlock
import VerifiedLibraries.Musl.Proofs.Qsort.Ninther
import VerifiedLibraries.Musl.Generated.QsortBodyV4
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics

/-!
# Outer PDQ Workstack Loop Proof for `qsort` (`VerifiedLibraries.Musl.Proofs.Qsort.OuterLoop`)

Assembles the five Wave B region proofs (`InsertionSort`, `Heapsort`, `PartitionLeft`,
`PartitionBlock`, `Ninther`) with the outer PDQ workstack control blocks (`1..2`, `14..17`,
`108..109`, `187..188`, `196`, `203..205`, `260`) into the full body weakest-precondition
theorem `qsort_body_wp` over `QsortWpBlk`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.Generated.QsortBodyV4

/-! ### 1. Pure Loop Invariant & Termination Measure Helpers -/

/-- Strengthened per-frame invariant: `leftmost = true ↔ a = 0` and `limit < 2^64`. -/
private def PdqFrameStrongWf (f : PdqFrame) : Prop :=
  (f.leftmost = true ↔ f.a = 0) ∧ f.limit < 2 ^ 64

private theorem PdqFrameStrongWf_nonvacuous : ∃ f : PdqFrame, PdqFrameStrongWf f :=
  ⟨⟨0, 0, 0, true, true, false⟩, by simp [PdqFrameStrongWf]⟩

private theorem stkWeight_append (xs ys : List PdqFrame) :
    stkWeight (xs ++ ys) = stkWeight xs + stkWeight ys := by
  induction xs with
  | nil => simp [stkWeight]
  | cons x rest ih =>
    simp only [List.cons_append, stkWeight, ih]
    omega

private theorem stkWeight_snoc (xs : List PdqFrame) (f : PdqFrame) :
    stkWeight (xs ++ [f]) = stkWeight xs + (2 * (f.b - f.a) + 1) := by
  rw [stkWeight_append]; simp [stkWeight]

private theorem subtreeBound_pop {n curMax : Nat} {init : List PdqFrame} {f : PdqFrame}
    (hb : SubtreeBound n curMax (init ++ [f]).reverse) :
    SubtreeBound n (f.b - f.a) init.reverse := by
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at hb
  exact subtreeBound_mono (by omega) hb.2

private theorem bv64_ofNat_ule {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ule (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x ≤ y) := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem bv64_ofNat_ult {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x < y) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem bv64_ofNat_eq {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x == BitVec.ofNat 64 y) = decide (x = y) := by
  by_cases h : x = y
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro heq
    have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hto
    exact h hto

private theorem bv64_lshr3_ofNat {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> (3 : Nat) = BitVec.ofNat 64 (n / 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by omega : n / 8 < 2 ^ 64), Nat.shiftRight_eq_div_pow]

/-! ### 2. `bupd` Absorption & Scratch Reclamation Helpers -/

private theorem bupd_both {P₁ P₂ Q₁ Q₂ : SepProp}
    (h1 : P₁ ⊢ |==> Q₁) (h2 : P₂ ⊢ |==> Q₂) : (P₁ ∗ P₂) ⊢ |==> (Q₁ ∗ Q₂) :=
  Entails.trans (sepConj_mono h1 h2) (bupd_sepConj Q₁ Q₂)

/-- Absorb a `|==>` update right before any `.store` op in `progArch ... MidProg.empty`. -/
private theorem qsort_wpOps_store_bupd {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P Q : SepProp}
    (hUpd : P ⊢ |==> Q)
    (hCont : Q ⊢ wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg onExit)
      .erased ext cfg ab onExit (.store w addrVar valVar :: rest) env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg onExit)
      .erased ext cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  refine Entails.trans hUpd (Entails.trans (bupd_mono hCont) ?_)
  dsimp only [wpOps, wpOp, progArch, midArch, arm64V4Arch, arm64V4ArchOpt,
    AtomSep.IPM.instIpmLogicAtomSep, arm64EmitLeak]
  change |==> (emp ∗ |==> _) ⊢ emp ∗ |==> _
  rw [emp_sepConj, emp_sepConj]
  exact Entails.of_eq (bupd_trans _)

private theorem qsort_bupd_frame_l {P Q R : SepProp} (h : P ⊢ |==> Q) :
    (P ∗ R) ⊢ |==> (Q ∗ R) :=
  Entails.trans (sepConj_mono_left R h) (AtomSep.bupd_frame_r Q R)

private theorem qsort_bupd_frame_r {P Q R : SepProp} (h : P ⊢ |==> Q) :
    (R ∗ P) ⊢ |==> (R ∗ Q) :=
  Entails.trans (sepConj_mono_right R h) (AtomSep.bupd_frame_l R Q)

private theorem ptsToUninit_60_split_8_4 (sp1 : BitVec 64) :
    ptsToUninit (sp1 + 0x60#64) 12 =
      (ptsToUninit (sp1 + 0x60#64) 8 ∗ ptsToUninit (sp1 + 0x68#64) 4) := by
  have h := ptsToUninit_split (sp1 + 0x60#64) 8 4 (by omega)
  simpa [BitVec.add_assoc] using h

private theorem ptsToUninit_b8_split_4_4 (sp1 : BitVec 64) :
    ptsToUninit (sp1 + 0xb8#64) 8 =
      (ptsToUninit (sp1 + 0xb8#64) 4 ∗ ptsToUninit (sp1 + 0xbc#64) 4) := by
  have h := ptsToUninit_split (sp1 + 0xb8#64) 4 4 (by omega)
  simpa [BitVec.add_assoc] using h

private theorem ptsToU32_b8_bupd_uninit8 (sp1 : BitVec 64) (v : BitVec 32) :
    (ptsToU32 (sp1 + 0xb8#64) .full v ∗ ptsToUninit (sp1 + 0xbc#64) 4) ⊢
      |==> ptsToUninit (sp1 + 0xb8#64) 8 := by
  rw [ptsToUninit_b8_split_4_4]
  exact qsort_bupd_frame_l (ptsToU32_bupd_uninit _ _)

private theorem ptsToU64_b0_bupd_uninit24 (sp1 : BitVec 64) (v : BitVec 64) :
    (ptsToUninit (sp1 + 0xa0#64) 8 ∗ ptsToUninit (sp1 + 0xa8#64) 8 ∗
      ptsToU64 (sp1 + 0xb0#64) .full v) ⊢
      |==> ptsToUninit (sp1 + 0xa0#64) 24 := by
  rw [ptsToUninit_a0_split]
  exact qsort_bupd_frame_r (qsort_bupd_frame_r (ptsToU64_bupd_uninit _ _))

private theorem scratch_reclaim_78_90_d8 (sp1 v78 v90 vD8 : BitVec 64) :
    (ptsToUninit (sp1 + 0x60#64) 12 ∗
     ptsToU64 (sp1 + 0x78#64) .full v78 ∗
     ptsToU64 (sp1 + 0x90#64) .full v90 ∗
     ptsToUninit (sp1 + 0xa0#64) 24 ∗
     ptsToUninit (sp1 + 0xc0#64) 16 ∗
     ptsToU64 (sp1 + 0xd8#64) .full vD8 ∗
     ptsToUninit (sp1 + 0x900#64) 256) ⊢ |==> QsortScratchOwn sp1 := by
  rw [qsortScratchOwn_eq]
  exact Entails.trans (bupd_both (bupd_intro _)
    (bupd_both (ptsToU64_bupd_uninit _ _)
      (bupd_both (ptsToU64_bupd_uninit _ _)
        (bupd_both (bupd_intro _)
          (bupd_both (bupd_intro _)
            (bupd_both (ptsToU64_bupd_uninit _ _) (bupd_intro _)))))))
    (bupd_mono Entails.rfl)

private theorem scratch_reclaim_78_90_b0_c8_d8 (sp1 v78 v90 vB0 vC8 vD8 : BitVec 64) :
    (ptsToUninit (sp1 + 0x60#64) 8 ∗ ptsToUninit (sp1 + 0x68#64) 4 ∗
     ptsToU64 (sp1 + 0x78#64) .full v78 ∗
     ptsToU64 (sp1 + 0x90#64) .full v90 ∗
     ptsToUninit (sp1 + 0xa0#64) 8 ∗ ptsToUninit (sp1 + 0xa8#64) 8 ∗
     ptsToU64 (sp1 + 0xb0#64) .full vB0 ∗
     ptsToUninit (sp1 + 0xc0#64) 8 ∗ ptsToU64 (sp1 + 0xc8#64) .full vC8 ∗
     ptsToU64 (sp1 + 0xd8#64) .full vD8 ∗
     ptsToUninit (sp1 + 0x900#64) 256) ⊢ |==> QsortScratchOwn sp1 := by
  rw [qsortScratchOwn_eq, ptsToUninit_60_split_8_4, ptsToUninit_a0_split, ptsToUninit_c0_split]
  exact Entails.trans (bupd_both (bupd_intro _) (bupd_both (bupd_intro _)
    (bupd_both (ptsToU64_bupd_uninit _ _) (bupd_both (ptsToU64_bupd_uninit _ _)
      (bupd_both (bupd_intro _) (bupd_both (bupd_intro _)
        (bupd_both (ptsToU64_bupd_uninit _ _) (bupd_both (bupd_intro _)
          (bupd_both (ptsToU64_bupd_uninit _ _) (bupd_both (ptsToU64_bupd_uninit _ _)
            (bupd_intro _)))))))))))
    (bupd_mono (by sep_perm))

private theorem scratch_reclaim_78_90_b0_d8 (sp1 v78 v90 vB0 vD8 : BitVec 64) :
    (ptsToUninit (sp1 + 0x60#64) 8 ∗ ptsToUninit (sp1 + 0x68#64) 4 ∗
     ptsToU64 (sp1 + 0x78#64) .full v78 ∗
     ptsToU64 (sp1 + 0x90#64) .full v90 ∗
     ptsToUninit (sp1 + 0xa0#64) 8 ∗ ptsToUninit (sp1 + 0xa8#64) 8 ∗
     ptsToU64 (sp1 + 0xb0#64) .full vB0 ∗
     ptsToUninit (sp1 + 0xc0#64) 16 ∗
     ptsToU64 (sp1 + 0xd8#64) .full vD8 ∗
     ptsToUninit (sp1 + 0x900#64) 256) ⊢ |==> QsortScratchOwn sp1 := by
  rw [qsortScratchOwn_eq, ptsToUninit_60_split_8_4, ptsToUninit_a0_split]
  exact Entails.trans (bupd_both (bupd_intro _) (bupd_both (bupd_intro _)
    (bupd_both (ptsToU64_bupd_uninit _ _) (bupd_both (ptsToU64_bupd_uninit _ _)
      (bupd_both (bupd_intro _) (bupd_both (bupd_intro _)
        (bupd_both (ptsToU64_bupd_uninit _ _) (bupd_both (bupd_intro _)
          (bupd_both (ptsToU64_bupd_uninit _ _) (bupd_intro _))))))))))
    (bupd_mono (by sep_perm))

private theorem scratch_reclaim_c8_d8 (sp1 vC8 vD8 : BitVec 64) :
    (ptsToUninit (sp1 + 0x60#64) 12 ∗
     ptsToUninit (sp1 + 0x78#64) 8 ∗
     ptsToUninit (sp1 + 0x90#64) 8 ∗
     ptsToUninit (sp1 + 0xa0#64) 24 ∗
     ptsToUninit (sp1 + 0xc0#64) 8 ∗ ptsToU64 (sp1 + 0xc8#64) .full vC8 ∗
     ptsToU64 (sp1 + 0xd8#64) .full vD8 ∗
     ptsToUninit (sp1 + 0x900#64) 256) ⊢ |==> QsortScratchOwn sp1 := by
  rw [qsortScratchOwn_eq, ptsToUninit_c0_split]
  exact Entails.trans (bupd_both (bupd_intro _) (bupd_both (bupd_intro _)
    (bupd_both (bupd_intro _) (bupd_both (bupd_intro _)
      (bupd_both (bupd_intro _) (bupd_both (ptsToU64_bupd_uninit _ _)
        (bupd_both (ptsToU64_bupd_uninit _ _) (bupd_intro _))))))))
    (bupd_mono (by sep_perm))

private theorem scratch_reclaim_d8_of (sp1 : BitVec 64) (S : SepProp)
    (hS : S ⊢ |==> ptsToUninit (sp1 + 0xd8#64) 8) :
    (ptsToUninit (sp1 + 0x60#64) 12 ∗
     ptsToUninit (sp1 + 0x78#64) 8 ∗
     ptsToUninit (sp1 + 0x90#64) 8 ∗
     ptsToUninit (sp1 + 0xa0#64) 24 ∗
     ptsToUninit (sp1 + 0xc0#64) 16 ∗
     S ∗
     ptsToUninit (sp1 + 0x900#64) 256) ⊢ |==> QsortScratchOwn sp1 := by
  rw [qsortScratchOwn_eq]
  exact Entails.trans (bupd_both (bupd_intro _) (bupd_both (bupd_intro _)
    (bupd_both (bupd_intro _) (bupd_both (bupd_intro _)
      (bupd_both (bupd_intro _) (bupd_both hS (bupd_intro _)))))))
    (bupd_mono Entails.rfl)

/-! ### 3. Outer-Loop Block Stepping Lemmas -/

/-- Block `108 → 125` fast path when `a = 0 ∨ E.lt cur[a - 1] cur[piv] = true`. -/
private theorem qsort_blk108_to_125_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes F : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp}
    {a b piv : Nat} {wasBal : Bool} {vB0 : BitVec 64}
    (hPerm : cur.Perm rows)
    (hap : a ≤ piv) (hpb : piv < b) (hb_len : b ≤ cur.length)
    (hlen64 : cur.length < 2 ^ 64)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (hGuard : a = 0 ∨ ∃ (ha1 : 1 ≤ a), E.lt (cur[a - 1]'(by omega)) (cur[piv]'(by omega)) = true)
    (h125 :
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
       ptsToUninit (sp1 + 0xa0#64) 24 ∗
       ptsToUninit (sp1 + 0xb8#64) 8 ∗
       ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 125
          [.int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 (E.elemSize * piv)),
           .int .w64 (BitVec.ofNat 64 a),
           .int .w64 esPtr,
           .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
     ptsToUninit (sp1 + 0xa0#64) 8 ∗ ptsToUninit (sp1 + 0xa8#64) 8 ∗
     ptsToU64 (sp1 + 0xb0#64) .full vB0 ∗
     ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
     ptsToUninit (sp1 + 0xbc#64) 4 ∗
     ptsToUninit (sp1 + 0xc8#64) 8 ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 108
        [.int .w64 (BitVec.ofNat 64 piv),
         .int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 (BitVec.ofNat 64 a),
         .int .w64 esPtr,
         .int .w64 cmpAddr] := by
  refine qsortWpBlk_enter E (by decide) rfl rfl ?_
  prog_pure_n 4
  refine qsort_wpOps_store_bupd
    (Q := ptsToUninit (sp1 + 0xc8#64) 8 ∗
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
       ptsToUninit (sp1 + 0xa0#64) 24 ∗
       ptsToUninit (sp1 + 0xb8#64) 8 ∗ F)) ?_ ?_
  · refine Entails.trans (Q :=
        (ptsToUninit (sp1 + 0xa0#64) 8 ∗ ptsToUninit (sp1 + 0xa8#64) 8 ∗
          ptsToU64 (sp1 + 0xb0#64) .full vB0) ∗
        (ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
          ptsToUninit (sp1 + 0xbc#64) 4) ∗
        (ptsToUninit (sp1 + 0xc8#64) 8 ∗ ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗ F))
      (by sep_perm) ?_
    exact Entails.trans (bupd_both (ptsToU64_b0_bupd_uninit24 sp1 vB0)
      (bupd_both (ptsToU32_b8_bupd_uninit8 sp1 _) (bupd_intro _)))
      (bupd_mono (by sep_perm))
  prog_store
  prog_pure_n 2
  have hMul : BitVec.ofNat 64 piv * BitVec.ofNat 64 E.elemSize =
      BitVec.ofNat 64 (E.elemSize * piv) := bv64_mul_ofNat_comm E.elemSize piv
  have hC8 : ptsTo (sp1 + 0xc8#64) .full (Val.encodeLE .w64 (.int .w64 (0#64 - BitVec.ofNat 64 E.elemSize))) =
      ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) := by
    simp [ptsToU64, Val.encodeLE, leBytes64]
  rcases hGuard with ha0 | ⟨ha1, hlt⟩
  · subst ha0
    refine qsort_condBr_true (by simp [envGet, Val.asBool]) rfl ?_
    simp only [hMul, hC8]
    exact Entails.trans (by sep_perm) h125
  · have haNe : (BitVec.ofNat 64 a == 0#64) = false := by
      have h0 : (0#64 : BitVec 64) = BitVec.ofNat 64 0 := rfl
      rw [h0, bv64_ofNat_eq (by omega) (by omega)]; simp [show a ≠ 0 by omega]
    refine qsort_condBr_false (by simp [envGet, Val.asBool, haNe]) rfl ?_
    simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ, hMul]
    refine qsortWpBlk_enter E (by decide) rfl rfl ?_
    prog_pure_n 7
    refine wpOps_qsortCmp E
      (i := a - 1) (j := piv)
      (F := ptsToUninit (sp1 + 0xa0#64) 24 ∗ ptsToUninit (sp1 + 0xb8#64) 8 ∗
        ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗ F)
      rfl
      (by
        simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ,
          bv64_ofNat_sub_one ha1 (by omega), bv64_add_mul_comm])
      hPerm (by omega) (by omega) hbnd
      (by simp only [hC8]; sep_perm) ?_
    intro ret hret
    prog_pure_n 4
    have hBit : (ret.truncate 32).getLsbD 31 = true := by
      rw [bit31_eq_slt_zero, hret, hlt]
    have hCond : (((ret.truncate 32).setWidth 64 &&& 0x80000000#64) != 0#64) = true := by
      rw [bne_iff_ne]
      intro hEq
      have hB := congrArg (fun x : BitVec 64 => x.getLsbD 31) hEq
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
        show (31 : Nat) < 64 by decide, decide_true, Bool.true_and, hBit,
        BitVec.getLsbD_zero] at hB
      have hMask : (0x80000000#64 : BitVec 64).getLsbD 31 = true := by decide
      rw [hMask] at hB
      exact absurd hB (by decide)
    have hCond' : ((ret &&& 0x80000000#64) != 0#64) = true := by
      rw [bne_iff_ne]
      intro hEq
      have hB := congrArg (fun x : BitVec 64 => x.getLsbD 31) hEq
      have hBit64 : ret.getLsbD 31 = true := by
        rw [BitVec.truncate, BitVec.getLsbD_setWidth] at hBit
        simpa using hBit
      have hMask : (0x80000000#64 : BitVec 64).getLsbD 31 = true := by decide
      simp only [BitVec.getLsbD_and, hBit64, hMask, BitVec.getLsbD_zero] at hB
      exact absurd hB (by decide)
    refine qsort_condBr_true
      (by dsimp only [envGet, List.getD_cons_zero, Val.asBool]; exact hCond') rfl ?_
    exact Entails.trans (by sep_perm) h125

/-- Block `187..188` (`partialInsertionSort` fast path). -/
private theorem qsort_blk187_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes F : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp}
    {a b piv : Nat}
    (hPerm : cur.Perm rows) (hab : a ≤ b) (hb : b ≤ cur.length)
    (hlen64 : cur.length < 2 ^ 64)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (h108 : ∀ (cur' : List α), SlicePerm cur cur' a b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 108
          [.int .w64 (BitVec.ofNat 64 piv),
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 a),
           .int .w64 esPtr,
           .int .w64 cmpAddr])
    (h203 : ∀ (cur' : List α), SlicePerm cur cur' a b → SortedRange E cur' a b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 203
          [.int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 esPtr,
           .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
     QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 187
        [.int .w64 (BitVec.ofNat 64 piv),
         .int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 (BitVec.ofNat 64 a),
         .int .w64 esPtr,
         .int .w64 (BitVec.ofNat 64 b),
         .int .w64 cmpAddr] := by
  refine qsortWpBlk_enter E (by decide) rfl rfl ?_
  prog_pure_n 5
  refine wpOps_qsortPartialInsertionSort E
    (a := a) (b := b)
    (F := ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
      ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
      ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗ F)
    (by simp [envGetList, envGet])
    hPerm hab hb hlen64 hbnd
    (by rw [qsortConstOwn_eq]; sep_perm) ?_
  intro ret cur' hSp hRet
  prog_pure_n 4
  rcases hRet with ⟨hOne, hSorted⟩ | hZero
  · have hBit : ((ret &&& 1#64) == 0#64) = false := by
      have h0 : (ret.truncate 32).getLsbD 0 = true := by rw [hOne]; decide
      rw [BitVec.truncate, BitVec.getLsbD_setWidth] at h0
      simp only [show (0 : Nat) < 32 by decide, decide_true, Bool.true_and] at h0
      rw [beq_eq_false_iff_ne]
      intro hEq
      have hB := congrArg (fun x : BitVec 64 => x.getLsbD 0) hEq
      simp only [BitVec.getLsbD_and, h0, BitVec.getLsbD_zero] at hB
      exact absurd hB (by decide)
    refine qsort_condBr_false (by simp [envGet, Val.asBool, hBit]) rfl ?_
    refine qsortWpBlk_enter E (by decide) rfl rfl ?_
    refine qsort_br rfl ?_
    exact Entails.trans (by rw [qsortConstOwn_eq]; sep_perm) (h203 cur' hSp hSorted)
  · have hBit : ((ret &&& 1#64) == 0#64) = true := by
      have h0 : (ret.truncate 32).getLsbD 0 = false := by rw [hZero]; decide
      rw [BitVec.truncate, BitVec.getLsbD_setWidth] at h0
      simp only [show (0 : Nat) < 32 by decide, decide_true, Bool.true_and] at h0
      rw [beq_iff_eq]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      cases i with
      | zero => rw [h0]; rfl
      | succ k =>
        have h1 : (1#64 : BitVec 64).getLsbD (k + 1) = false := by
          simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
        rw [h1, Bool.and_false]
    refine qsort_condBr_true (by simp [envGet, Val.asBool, hBit]) rfl ?_
    exact Entails.trans (by rw [qsortConstOwn_eq]; sep_perm) (h108 cur' hSp)

/-- Block `15`: length dispatch (`b - a ≤ 24` → `BLK 2`, else `BLK 16`). -/
private theorem qsort_blk15_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes Pre : SepProp} {rows : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp}
    {a b : Nat} {wasPart : Bool}
    (hab : a ≤ b) (hb64 : b < 2 ^ 64)
    (h2 : b - a < 25 → Pre ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 2
        [.int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 (BitVec.ofNat 64 a),
         .int .w64 esPtr,
         .int .w64 (BitVec.ofNat 64 b),
         .int .w64 cmpAddr])
    (h16 : 25 ≤ b - a → Pre ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 16
        [.int .w64 (BitVec.ofNat 64 (b - a)),
         .int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 (if wasPart then 1#64 else 0#64),
         .int .w64 (BitVec.ofNat 64 a),
         .int .w64 esPtr,
         .int .w64 (BitVec.ofNat 64 b),
         .int .w64 cmpAddr]) :
    Pre ⊢ QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 15
      [.int .w64 (BitVec.ofNat 64 E.elemSize),
       .int .w64 (if wasPart then 1#64 else 0#64),
       .int .w64 (BitVec.ofNat 64 a),
       .int .w64 esPtr,
       .int .w64 (BitVec.ofNat 64 b),
       .int .w64 cmpAddr] := by
  refine qsortWpBlk_enter E (by decide) rfl rfl ?_
  prog_pure_n 3
  rw [bv64_ofNat_sub_ofNat hab hb64]
  by_cases hSmall : b - a < 25
  · refine qsort_condBr_true
      (by
        dsimp only [envGet, List.getD_cons_zero, Val.asBool]
        exact (bv64_ofNat_ule (x := b - a) (y := 24) (by omega) (by omega)).trans
          (by simp [show b - a ≤ 24 by omega])) rfl ?_
    exact h2 hSmall
  · refine qsort_condBr_false
      (by
        dsimp only [envGet, List.getD_cons_zero, Val.asBool]
        exact (bv64_ofNat_ule (x := b - a) (y := 24) (by omega) (by omega)).trans
          (by simp [show ¬ (b - a ≤ 24) by omega])) rfl ?_
    exact h16 (by omega)

/-- Block `14 → 15`: post-`partitionLeft` advance from `[a, b)` to `[pivotEnd + 1, b)`. -/
private theorem qsort_blk14_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes F : SepProp} {rows : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp}
    {pivotEnd b : Nat} {wasPart : Bool}
    (h15 :
      (ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
       ptsToU64 (sp1 + 0xb0#64) .full (if wasPart then 1#64 else 0#64) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 15
          [.int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (if wasPart then 1#64 else 0#64),
           .int .w64 (BitVec.ofNat 64 (pivotEnd + 1)),
           .int .w64 esPtr,
           .int .w64 (BitVec.ofNat 64 b),
           .int .w64 cmpAddr]) :
    (ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
     ptsToU64 (sp1 + 0xb0#64) .full (if wasPart then 1#64 else 0#64) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 14
        [.int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 (BitVec.ofNat 64 pivotEnd),
         .int .w64 esPtr,
         .int .w64 cmpAddr] := by
  refine qsortWpBlk_enter E (by decide) rfl rfl ?_
  prog_pure_n 3
  prog_load
  prog_pure_n 1
  prog_load
  refine qsort_br rfl ?_
  simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ,
    bv64_ofNat_add_one]
  exact Entails.trans (by sep_perm) h15

/-- Block `196 → 15`: post-`partitionBlock` workstack push of the larger half and active update
    to the smaller half, reclaiming `(0x78, 0x90, 0xd8)` at the trailing `.store`. -/
private theorem qsort_blk196_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes F : SepProp} {rows : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp}
    {a b pivotIdx limit : Nat} {leftmost alreadyPart : Bool}
    {stk : List PdqFrame}
    (hap : a ≤ pivotIdx) (hpb : pivotIdx < b) (hb64 : b < 2 ^ 64)
    (hStkLt : stk.length < 64)
    (h15 :
      let lSize := pivotIdx - a
      let rSize := b - (pivotIdx + 1)
      let minSize := min lSize rSize
      let pushWasBal := decide ((b - a) / 8 ≤ minSize)
      let pushFrame : PdqFrame :=
        if lSize < rSize then
          ⟨pivotIdx + 1, b, limit, false, pushWasBal, alreadyPart⟩
        else
          ⟨a, pivotIdx, limit, leftmost, pushWasBal, alreadyPart⟩
      let actA := if lSize < rSize then a else pivotIdx + 1
      let actB := if lSize < rSize then pivotIdx else b
      let actLeftmost := if lSize < rSize then leftmost else false
      (QsortActiveOwn sp1 limit (stk.length + 1) actLeftmost true ∗
       QsortScratchOwn sp1 ∗
       QsortWorkstackOwn sp1 (stk ++ [pushFrame]) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 15
          [.int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (if alreadyPart then 1#64 else 0#64),
           .int .w64 (BitVec.ofNat 64 actA),
           .int .w64 esPtr,
           .int .w64 (BitVec.ofNat 64 actB),
           .int .w64 cmpAddr]) :
    (ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
     ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stk.length) ∗
     ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
     ptsToU64 (sp1 + 0x80#64) .full (BitVec.ofNat 64 limit) ∗
     ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
     ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
     ptsToUninit (sp1 + 0x60#64) 12 ∗
     ptsToUninit (sp1 + 0xa0#64) 24 ∗
     ptsToUninit (sp1 + 0xb8#64) 8 ∗
     ptsToUninit (sp1 + 0xc0#64) 16 ∗
     ptsToUninit (sp1 + 0x900#64) 256 ∗
     QsortWorkstackOwn sp1 stk ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 196
        [.int .w64 (BitVec.ofNat 64 pivotIdx),
         .int .w64 (BitVec.ofNat 64 b),
         .int .w64 (if leftmost then 1#64 else 0#64),
         .int .w64 (BitVec.ofNat 64 stk.length),
         .int .w64 (BitVec.ofNat 64 (b - a)),
         .int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 (if alreadyPart then 1#64 else 0#64),
         .int .w64 (BitVec.ofNat 64 a),
         .int .w64 esPtr,
         .int .w64 cmpAddr] := by
  dsimp only at h15
  rw [qsortWorkstackOwn_push_split sp1 stk hStkLt, ptsToUninit_b8_split_4_4 sp1]
  let slot := sp1 + 0x100#64 + BitVec.ofNat 64 (32 * stk.length)
  have hSlot : sp1 + 0x100#64 + (BitVec.ofNat 64 stk.length <<< (5 : Nat)) = slot := by
    simp [slot, bv64_shl5_eq_mul32]
  have hPiv1 : BitVec.ofNat 64 pivotIdx + 1#64 = BitVec.ofNat 64 (pivotIdx + 1) :=
    bv64_ofNat_add_one pivotIdx
  have hLSize : BitVec.ofNat 64 pivotIdx - BitVec.ofNat 64 a = BitVec.ofNat 64 (pivotIdx - a) :=
    bv64_ofNat_sub_ofNat hap (by omega)
  have hRSize : BitVec.ofNat 64 b - BitVec.ofNat 64 (pivotIdx + 1) =
      BitVec.ofNat 64 (b - (pivotIdx + 1)) :=
    bv64_ofNat_sub_ofNat (by omega) hb64
  have hStk1 : BitVec.ofNat 64 stk.length + 1#64 = BitVec.ofNat 64 (stk.length + 1) :=
    bv64_ofNat_add_one stk.length
  have hShr3 : BitVec.ofNat 64 (b - a) >>> (3 : Nat) = BitVec.ofNat 64 ((b - a) / 8) :=
    bv64_lshr3_ofNat (by omega)
  -- Split the comparison `lSize < rSize` and balance check `pushWasBal` upfront so all `select`s collapse.
  let lSize := pivotIdx - a
  let rSize := b - (pivotIdx + 1)
  have hUltEq : BitVec.ult (BitVec.ofNat 64 (pivotIdx - a)) (BitVec.ofNat 64 (b - (pivotIdx + 1))) =
      decide (pivotIdx - a < b - (pivotIdx + 1)) := bv64_ofNat_ult (by omega) (by omega)
  have hUgeEq : BitVec.ule (BitVec.ofNat 64 (b - (pivotIdx + 1))) (BitVec.ofNat 64 (pivotIdx - a)) =
      decide (b - (pivotIdx + 1) ≤ pivotIdx - a) := bv64_ofNat_ule (by omega) (by omega)
  refine qsortWpBlk_enter E (by decide) rfl rfl ?_
  prog_pure_n 12
  rw [hPiv1, hLSize, hRSize, hSlot, hStk1]
  prog_store
  -- Reduce the `select` cluster cleanly via `by_cases hLt : pivotIdx - a < b - (pivotIdx + 1)`
  by_cases hLt : pivotIdx - a < b - (pivotIdx + 1)
  · have hMin : min (pivotIdx - a) (b - (pivotIdx + 1)) = pivotIdx - a :=
      Nat.min_eq_left (Nat.le_of_lt hLt)
    have hBalEq : BitVec.ult (BitVec.ofNat 64 (pivotIdx - a)) (BitVec.ofNat 64 ((b - a) / 8)) =
        decide (pivotIdx - a < (b - a) / 8) := bv64_ofNat_ult (by omega) (by omega)
    prog_pure_n 4
    simp only [hUltEq, hLt, decide_true, ↓reduceIte]
    prog_pure_n 4
    simp only [hPiv1]
    prog_pure_n 4
    prog_pure_n 6
    simp only [hPiv1]
    prog_store
    prog_pure_n 2
    prog_store
    prog_pure_n 8
    simp only [hUgeEq, show ¬ (b - (pivotIdx + 1) ≤ pivotIdx - a) by omega, decide_false]
    prog_load
    prog_pure_n 3
    prog_store
    prog_pure_n 3
    prog_store
    prog_pure_n 6
    prog_store
    prog_pure_n 7
    simp only [hShr3]
    prog_store
    prog_pure_n 1
    prog_store
    prog_pure_n 1
    let pushFrame : PdqFrame :=
      ⟨pivotIdx + 1, b, limit, false, decide ((b - a) / 8 ≤ min (pivotIdx - a) (b - (pivotIdx + 1))), alreadyPart⟩
    refine qsort_wpOps_store_bupd
      (Q := ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
        (QsortScratchOwn sp1 ∗
         ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 (stk.length + 1)) ∗
         ptsToU64 (sp1 + 0x80#64) .full (BitVec.ofNat 64 limit) ∗
         ptsToU32 (sp1 + 0xb8#64) .full 1#32 ∗
         ptsToUninit (sp1 + 0xbc#64) 4 ∗
         QsortWorkstackOwn sp1 (stk ++ [pushFrame]) ∗ F)) ?_ ?_
    · have hBalB : (if decide (pivotIdx - a < (b - a) / 8) = true then (0#32 : BitVec 32) else 1#32).truncate 8 =
          if pushFrame.wasBalanced then 1#8 else 0#8 := by
        dsimp only [pushFrame]
        simp only [hMin]
        by_cases hb : (b - a) / 8 ≤ pivotIdx - a
        · simp [hb, show ¬ (pivotIdx - a < (b - a) / 8) by omega]
        · simp [hb, show pivotIdx - a < (b - a) / 8 by omega]
      have hPartB : (if alreadyPart = true then (1#64 : BitVec 64) else 0#64).truncate 8 =
          if alreadyPart then 1#8 else 0#8 := by cases alreadyPart <;> decide
      have hLeft0 : ((0#32 &&& (if leftmost = true then (1#64 : BitVec 64) else 0#64).truncate 32)).truncate 8 = 0#8 := by
        cases leftmost <;> decide
      simp only [Val.encodeLE, BitVec.truncate] at hBalB hPartB hLeft0 ⊢
      refine Entails.trans (Q :=
          (ptsToUninit (sp1 + 0x60#64) 12 ∗
           ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
           ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
           ptsToUninit (sp1 + 0xa0#64) 24 ∗
           ptsToUninit (sp1 + 0xc0#64) 16 ∗
           ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
           ptsToUninit (sp1 + 0x900#64) 256) ∗
          (ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
           ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 (stk.length + 1)) ∗
           ptsToU64 (sp1 + 0x80#64) .full (BitVec.ofNat 64 limit) ∗
           ptsToU32 (sp1 + 0xb8#64) .full 1#32 ∗
           ptsToUninit (sp1 + 0xbc#64) 4 ∗
           QsortWorkstackOwn sp1 (stk ++ [pushFrame]) ∗ F)) ?_ ?_
      · have hPack := qsortWorkstackOwn_push_pack_fields sp1 stk pushFrame
        dsimp only [pushFrame] at hPack ⊢
        simp only [ptsToU64, ptsToU32, leBytes64, leBytes32, Val.asInt, Val.as64,
          ↓reduceDIte, hUltEq, hLt, decide_true, Bool.false_eq_true, ↓reduceIte, hBalEq] at hPack ⊢
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left F hPack)))))))
        rw [hBalB, hPartB]
        sep_perm
      · exact Entails.trans (qsort_bupd_frame_l (scratch_reclaim_78_90_d8 sp1 _ _ _))
          (bupd_mono (by sep_perm))
    prog_store
    refine qsort_br rfl ?_
    simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ,
      hUltEq, hLt, decide_true, Bool.false_eq_true, ↓reduceIte] at h15 ⊢
    rw [qsortActiveOwn_eq] at h15
    have h6c : ptsTo (sp1 + 0x6c#64) .full
        (Val.encodeLE .w32 (.int .w32 (1#32 &&& (if leftmost = true then 1#64 else 0#64).truncate 32))) =
        ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) := by
      cases leftmost <;> rfl
    rw [h6c]
    exact Entails.trans (by sep_perm) h15
  · have hMin : min (pivotIdx - a) (b - (pivotIdx + 1)) = b - (pivotIdx + 1) :=
      Nat.min_eq_right (by omega)
    have hBalEq : BitVec.ult (BitVec.ofNat 64 (b - (pivotIdx + 1))) (BitVec.ofNat 64 ((b - a) / 8)) =
        decide (b - (pivotIdx + 1) < (b - a) / 8) := bv64_ofNat_ult (by omega) (by omega)
    prog_pure_n 4
    simp only [hUltEq, hLt, decide_false]
    prog_pure_n 4
    prog_pure_n 4
    prog_pure_n 6
    simp only [hPiv1]
    prog_store
    prog_pure_n 2
    prog_store
    prog_pure_n 8
    simp only [hUgeEq, show b - (pivotIdx + 1) ≤ pivotIdx - a by omega, decide_true, ↓reduceIte]
    prog_load
    prog_pure_n 3
    prog_store
    prog_pure_n 3
    prog_store
    prog_pure_n 6
    prog_store
    prog_pure_n 7
    simp only [hShr3]
    prog_store
    prog_pure_n 1
    prog_store
    prog_pure_n 1
    let pushFrame : PdqFrame :=
      ⟨a, pivotIdx, limit, leftmost, decide ((b - a) / 8 ≤ min (pivotIdx - a) (b - (pivotIdx + 1))), alreadyPart⟩
    refine qsort_wpOps_store_bupd
      (Q := ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
        (QsortScratchOwn sp1 ∗
         ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 (stk.length + 1)) ∗
         ptsToU64 (sp1 + 0x80#64) .full (BitVec.ofNat 64 limit) ∗
         ptsToU32 (sp1 + 0xb8#64) .full 1#32 ∗
         ptsToUninit (sp1 + 0xbc#64) 4 ∗
         QsortWorkstackOwn sp1 (stk ++ [pushFrame]) ∗ F)) ?_ ?_
    · have hBalB : (if decide (b - (pivotIdx + 1) < (b - a) / 8) = true then (0#32 : BitVec 32) else 1#32).truncate 8 =
          if pushFrame.wasBalanced then 1#8 else 0#8 := by
        dsimp only [pushFrame]
        simp only [hMin]
        by_cases hb : (b - a) / 8 ≤ b - (pivotIdx + 1)
        · simp [hb, show ¬ (b - (pivotIdx + 1) < (b - a) / 8) by omega]
        · simp [hb, show b - (pivotIdx + 1) < (b - a) / 8 by omega]
      have hPartB : (if alreadyPart = true then (1#64 : BitVec 64) else 0#64).truncate 8 =
          if alreadyPart then 1#8 else 0#8 := by cases alreadyPart <;> decide
      have hLeft1 : ((1#32 &&& (if leftmost = true then (1#64 : BitVec 64) else 0#64).truncate 32)).truncate 8 =
          if leftmost then 1#8 else 0#8 := by cases leftmost <;> decide
      simp only [Val.encodeLE, BitVec.truncate] at hBalB hPartB hLeft1 ⊢
      refine Entails.trans (Q :=
          (ptsToUninit (sp1 + 0x60#64) 12 ∗
           ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
           ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
           ptsToUninit (sp1 + 0xa0#64) 24 ∗
           ptsToUninit (sp1 + 0xc0#64) 16 ∗
           ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
           ptsToUninit (sp1 + 0x900#64) 256) ∗
          (ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
           ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 (stk.length + 1)) ∗
           ptsToU64 (sp1 + 0x80#64) .full (BitVec.ofNat 64 limit) ∗
           ptsToU32 (sp1 + 0xb8#64) .full 1#32 ∗
           ptsToUninit (sp1 + 0xbc#64) 4 ∗
           QsortWorkstackOwn sp1 (stk ++ [pushFrame]) ∗ F)) ?_ ?_
      · have hPack := qsortWorkstackOwn_push_pack_fields sp1 stk pushFrame
        dsimp only [pushFrame] at hPack ⊢
        simp only [ptsToU64, ptsToU32, leBytes64, leBytes32, Val.asInt, Val.as64,
          ↓reduceDIte, hUltEq, hLt, decide_false, Bool.false_eq_true, ↓reduceIte, hBalEq] at hPack ⊢
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left F hPack)))))))
        rw [hBalB, hPartB, hLeft1]
        sep_perm
      · exact Entails.trans (qsort_bupd_frame_l (scratch_reclaim_78_90_d8 sp1 _ _ _))
          (bupd_mono (by sep_perm))
    prog_store
    refine qsort_br rfl ?_
    simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ,
      hUltEq, hLt, decide_false, Bool.false_eq_true, ↓reduceIte] at h15 ⊢
    rw [qsortActiveOwn_eq] at h15
    have h6c : ptsTo (sp1 + 0x6c#64) .full (Val.encodeLE .w32 (.int .w32 0#32)) =
        ptsToU32 (sp1 + 0x6c#64) .full 0#32 := rfl
    rw [h6c]
    exact Entails.trans (by sep_perm) h15

/-- Block `203..205` (workstack pop & exit):
    - When `stk = []`: reclaims the entire stack frame via `qsort_frame_reclaim` into `post []` at `BLK 260`.
    - When `stk = init ++ [f]`: pops `f`, absorbs `hS` and the pop reclamation wand at `BLK 204`'s stores,
      and jumps to `BLK 16` (`25 ≤ f.b - f.a`) or `BLK 2` (`f.b - f.a < 25`). -/
private theorem qsort_blk203_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes S : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {postMem : SepProp}
    {limit : Nat} {leftmost wasBal : Bool} {stk : List PdqFrame}
    (hStkLe : stk.length ≤ 64)
    (hS : S ⊢ |==> QsortScratchOwn sp1)
    (hEmpty : stk = [] →
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes) ⊢ postMem)
    (hPop : ∀ (init : List PdqFrame) (f : PdqFrame), stk = init ++ [f] →
      f.a ≤ f.b → f.b < 2 ^ 64 →
      ((f.b - f.a < 25 →
        (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
         QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
         QsortActiveOwn sp1 f.limit init.length f.leftmost f.wasBalanced ∗
         QsortScratchOwn sp1 ∗ QsortWorkstackOwn sp1 init) ⊢
          QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg
            (fun _ => |==> (ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ postMem)) 2
            [.int .w64 (BitVec.ofNat 64 E.elemSize),
             .int .w64 (BitVec.ofNat 64 f.a),
             .int .w64 esPtr,
             .int .w64 (BitVec.ofNat 64 f.b),
             .int .w64 cmpAddr]) ∧
       (25 ≤ f.b - f.a →
        (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
         QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
         QsortActiveOwn sp1 f.limit init.length f.leftmost f.wasBalanced ∗
         QsortScratchOwn sp1 ∗ QsortWorkstackOwn sp1 init) ⊢
          QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg
            (fun _ => |==> (ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ postMem)) 16
            [.int .w64 (BitVec.ofNat 64 (f.b - f.a)),
             .int .w64 (BitVec.ofNat 64 E.elemSize),
             .int .w64 (if f.wasPartitioned then 1#64 else 0#64),
             .int .w64 (BitVec.ofNat 64 f.a),
             .int .w64 esPtr,
             .int .w64 (BitVec.ofNat 64 f.b),
             .int .w64 cmpAddr])))
    (hTopBounds : ∀ (init : List PdqFrame) (f : PdqFrame), stk = init ++ [f] →
      f.a ≤ f.b ∧ f.b < 2 ^ 64) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
     QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
     QsortActiveOwn sp1 limit stk.length leftmost wasBal ∗
     S ∗ QsortWorkstackOwn sp1 stk) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg
        (fun _ => |==> (ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ postMem)) 203
        [.int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 esPtr,
         .int .w64 cmpAddr] := by
  let post : List Val → SepProp := fun _ => |==> (ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ postMem)
  rw [qsortActiveOwn_eq]
  refine qsortWpBlk_enter E (by decide) rfl rfl ?_
  prog_pure_n 1
  prog_load
  prog_pure_n 3
  cases hStk : stk.reverse with
  | nil =>
    have hNil : stk = [] := List.reverse_eq_nil_iff.mp hStk
    subst hNil
    refine qsort_condBr_true (by simp [envGet, Val.asBool]) rfl ?_
    refine Entails.trans ?_ (qsortWpBlk_exit E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post)
    dsimp only [post]
    have hPost := hEmpty rfl
    have hRec := qsort_frame_reclaim sp1 esPtr wrapAddr cmpAddr E.elemSize limit 0 leftmost wasBal [] (by omega)
    rw [qsortActiveOwn_eq] at hRec
    refine Entails.trans (Q :=
        (QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
         (ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
          ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 0) ∗
          ptsToU64 (sp1 + 0x80#64) .full (BitVec.ofNat 64 limit) ∗
          ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
          ptsToUninit (sp1 + 0xbc#64) 4) ∗
         S ∗ QsortWorkstackOwn sp1 []) ∗
        (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes)) (by sep_perm) ?_
    refine Entails.trans (sepConj_mono (qsort_bupd_frame_r (qsort_bupd_frame_r (qsort_bupd_frame_l hS))) hPost) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
    refine Entails.trans (bupd_mono (sepConj_mono_left _ hRec)) ?_
    refine Entails.trans (bupd_mono (AtomSep.bupd_frame_r _ _)) ?_
    exact Entails.of_eq (bupd_trans _)
  | cons f revInit =>
    let init := revInit.reverse
    have hEq : stk = init ++ [f] := by
      have := congrArg List.reverse hStk
      simpa [init] using this
    subst hEq
    have hLen : (init ++ [f]).length = init.length + 1 := by simp
    have hInitLt : init.length < 64 := by rw [hLen] at hStkLe; omega
    obtain ⟨hfab, hfb64⟩ := hTopBounds init f rfl
    have hUltFalse : BitVec.ult (BitVec.ofNat 64 (init.length + 1)) 1#64 = false := by
      exact (bv64_ofNat_ult (x := init.length + 1) (y := 1) (by omega) (by omega)).trans
        (by simp)
    rw [hLen]
    refine qsort_condBr_false (by simp [envGet, Val.asBool, hUltFalse]) rfl ?_
    simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ,
      bv64_ofNat_sub_one (by omega : 1 ≤ init.length + 1) (by omega : init.length + 1 < 2 ^ 64),
      show init.length + 1 - 1 = init.length by omega]
    refine qsortWpBlk_enter E (by decide) rfl rfl ?_
    prog_pure_n 2
    -- Absorb `hS : S ⊢ |==> QsortScratchOwn sp1` right at BLK 204's first store `[sp+0x70] := init.length`
    refine qsort_wpOps_store_bupd
      (Q := ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 (init.length + 1)) ∗
        (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
         QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
         ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
         ptsToU64 (sp1 + 0x80#64) .full (BitVec.ofNat 64 limit) ∗
         ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
         ptsToUninit (sp1 + 0xbc#64) 4 ∗
         QsortScratchOwn sp1 ∗ QsortWorkstackOwn sp1 (init ++ [f])))
      (by
        refine Entails.trans (Q := S ∗
          (ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 (init.length + 1)) ∗
           ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
           QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
           ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
           ptsToU64 (sp1 + 0x80#64) .full (BitVec.ofNat 64 limit) ∗
           ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
           ptsToUninit (sp1 + 0xbc#64) 4 ∗
           QsortWorkstackOwn sp1 (init ++ [f]))) (by sep_perm) ?_
        exact Entails.trans (qsort_bupd_frame_l hS) (bupd_mono (by sep_perm))) ?_
    prog_store
    -- Focus top frame `f` at `slot := sp1 + 0x100 + 32 * init.length`
    let slot := sp1 + 0x100#64 + BitVec.ofNat 64 (32 * init.length)
    have hSlot : sp1 + 0x100#64 + (BitVec.ofNat 64 init.length <<< (5 : Nat)) = slot := by
      simp [slot, bv64_shl5_eq_mul32]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (qsortWorkstackOwn_pop sp1 init f hInitLt)))))))))) ?_
    dsimp only
    rw [pdqFrameSlotOwn_eq_fields slot f]
    prog_pure_n 5
    rw [hSlot]
    prog_load -- f.limit at [slot + 16]
    prog_load -- f.a at [slot + 0]
    prog_pure_n 2
    prog_load -- f.b at [slot + 8]
    prog_pure_n 2
    prog_load -- f.wasPartitioned at [slot + 26]
    prog_pure_n 2
    prog_store -- [sp + 0x80] := f.limit
    prog_pure_n 2
    prog_load -- f.wasBalanced at [slot + 25]
    prog_pure_n 2
    prog_load -- f.leftmost at [slot + 24]
    prog_pure_n 2
    -- All loads from `PdqFrameSlotOwn slot f` are done! Apply the pop wand at `[sp + 0xb8] := f.wasBalanced`.
    refine qsort_wpOps_store_bupd
      (Q := ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
        (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
         QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
         ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
         ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 init.length) ∗
         ptsToU64 (sp1 + 0x80#64) .full (BitVec.ofNat 64 f.limit) ∗
         ptsToUninit (sp1 + 0xbc#64) 4 ∗
         QsortScratchOwn sp1 ∗ QsortWorkstackOwn sp1 init)) ?_ ?_
    · refine Entails.trans (Q :=
          (PdqFrameSlotOwn slot f ∗ (PdqFrameSlotOwn slot f -∗ |==> QsortWorkstackOwn sp1 init)) ∗
          (ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
           ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
           QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
           ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
           ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 init.length) ∗
           ptsToU64 (sp1 + 0x80#64) .full (BitVec.ofNat 64 f.limit) ∗
           ptsToUninit (sp1 + 0xbc#64) 4 ∗ QsortScratchOwn sp1)) ?_ ?_
      · rw [pdqFrameSlotOwn_eq_fields slot f]
        simp only [ptsToU64, leBytes64]
        sep_perm
      · refine Entails.trans (sepConj_mono_left _ (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_elim Entails.rfl))) ?_
        exact Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono (by sep_perm))
    prog_store -- [sp + 0xb8] := f.wasBalanced
    prog_pure_n 2
    prog_store -- [sp + 0x6c] := f.leftmost
    prog_pure_n 3
    rw [bv64_ofNat_sub_ofNat hfab hfb64]
    have hZextPart : (if f.wasPartitioned then (1#8 : BitVec 8) else 0#8).zeroExtend 64 =
        if f.wasPartitioned then 1#64 else 0#64 := by cases f.wasPartitioned <;> decide
    have hB8 : ptsTo (sp1 + 0xb8#64) .full (Val.encodeLE .w32 (.int .w32 (BitVec.zeroExtend 32 (if f.wasBalanced then 1#8 else 0#8)))) =
        ptsToU32 (sp1 + 0xb8#64) .full (if f.wasBalanced then 1#32 else 0#32) := by
      cases f.wasBalanced <;> rfl
    have h6C : ptsTo (sp1 + 0x6c#64) .full (Val.encodeLE .w32 (.int .w32 (BitVec.zeroExtend 32 (if f.leftmost then 1#8 else 0#8)))) =
        ptsToU32 (sp1 + 0x6c#64) .full (if f.leftmost then 1#32 else 0#32) := by
      cases f.leftmost <;> rfl
    obtain ⟨hPopSmall, hPopLarge⟩ := hPop init f rfl hfab hfb64
    by_cases hLarge : 25 ≤ f.b - f.a
    · refine qsort_condBr_true
        (by
          dsimp only [envGet, List.getD_cons_zero, Val.asBool]
          exact (bv64_ofNat_ule (x := 25) (y := f.b - f.a) (by omega) (by omega)).trans
            (by simp [hLarge])) rfl ?_
      simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ,
        hZextPart]
      rw [qsortActiveOwn_eq] at hPopLarge
      rw [hB8, h6C]
      exact Entails.trans (by sep_perm) (hPopLarge hLarge)
    · refine qsort_condBr_false
        (by
          dsimp only [envGet, List.getD_cons_zero, Val.asBool]
          exact (bv64_ofNat_ule (x := 25) (y := f.b - f.a) (by omega) (by omega)).trans
            (by simp [hLarge])) rfl ?_
      simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
      refine qsortWpBlk_enter E (by decide) rfl rfl ?_
      refine qsort_br rfl ?_
      rw [qsortActiveOwn_eq] at hPopSmall
      rw [hB8, h6C]
      exact Entails.trans (by sep_perm) (hPopSmall (by omega))

/-! ### 4. Main Strong-Induction PDQ Workstack Loop (`qsort_loop_wp`) -/

/-- Strong-induction invariant for the PDQ outer workstack loop at both entry headers
    (`BLK 2` for `b - a < 25` and `BLK 16` for `25 ≤ b - a`), inducting on
    `w = 2 * (b - a) + 1 + stkWeight stk`. -/
private theorem qsort_loop_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows : List α} {cfg : Arm64CallCfg}
    (hRowsLen : rows.length < 2 ^ 31)
    (hbnd : esPtr.toNat + E.elemSize * rows.length ≤ 2 ^ 64)
    (w : Nat) :
    ∀ (cur : List α) (a b limit : Nat) (leftmost wasBal wasPart : Bool)
      (stk : List PdqFrame) (S : SepProp),
      2 * (b - a) + 1 + stkWeight stk = w →
      cur.Perm rows →
      GlobalPartitionInv E rows.length cur ((a, b) :: stk.reverse.map (fun f => (f.a, f.b))) →
      SubtreeBound rows.length (b - a) stk.reverse →
      PdqFrameStrongWf ⟨a, b, limit, leftmost, wasBal, wasPart⟩ →
      (∀ f ∈ stk, PdqFrameStrongWf f) →
      (S ⊢ |==> QsortScratchOwn sp1) →
      let postMem : SepProp :=
        ∃ₛ sorted : List α,
          ⌜sorted.Perm rows ∧ sorted.Pairwise (fun x y => E.le x y)⌝ ∗
          ptsTo esPtr .full (E.rowsBytes sorted) ∗ cmpRes
      let post : List Val → SepProp :=
        fun _ => |==> (ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ postMem)
      ((b - a < 25 → (leftmost = true → S = QsortScratchOwn sp1) →
        (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
         QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
         QsortActiveOwn sp1 limit stk.length leftmost wasBal ∗
         S ∗ QsortWorkstackOwn sp1 stk) ⊢
          QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 2
            [.int .w64 (BitVec.ofNat 64 E.elemSize),
             .int .w64 (BitVec.ofNat 64 a),
             .int .w64 esPtr,
             .int .w64 (BitVec.ofNat 64 b),
             .int .w64 cmpAddr]) ∧
       (25 ≤ b - a →
        (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
         QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
         QsortActiveOwn sp1 limit stk.length leftmost wasBal ∗
         S ∗ QsortWorkstackOwn sp1 stk) ⊢
          QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 16
            [.int .w64 (BitVec.ofNat 64 (b - a)),
             .int .w64 (BitVec.ofNat 64 E.elemSize),
             .int .w64 (if wasPart then 1#64 else 0#64),
             .int .w64 (BitVec.ofNat 64 a),
             .int .w64 esPtr,
             .int .w64 (BitVec.ofNat 64 b),
             .int .w64 cmpAddr])) := by
  induction w using Nat.strongRecOn with
  | ind w' ih =>
  intro cur a b limit leftmost wasBal wasPart stk S hw hPerm hGlob hSub hActWf hStkWf hS
  dsimp only [PdqFrameStrongWf] at hActWf
  let postMem : SepProp :=
    ∃ₛ sorted : List α,
      ⌜sorted.Perm rows ∧ sorted.Pairwise (fun x y => E.le x y)⌝ ∗
      ptsTo esPtr .full (E.rowsBytes sorted) ∗ cmpRes
  let post : List Val → SepProp :=
    fun _ => |==> (ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ postMem)
  have hCurLen : cur.length = rows.length := hPerm.length_eq
  have hCurBnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64 := by rw [hCurLen]; exact hbnd
  have hab_hb : a ≤ b ∧ b ≤ cur.length := by
    have h := hGlob.bounds (a, b) (List.mem_cons_self ..)
    exact ⟨h.1, by rw [hCurLen]; exact h.2⟩
  obtain ⟨hab, hb⟩ := hab_hb
  have hStkLt32 : stk.length < 32 := by
    have h := hSub.depth_lt_32 hRowsLen
    simpa using h
  -- Shared workstack-pop helper after `[a, b)` has been sorted into `cur'`.
  have hFinish203 : ∀ (cur' : List α) (lim' : Nat) (S' : SepProp),
      SlicePerm cur cur' a b → SortedRange E cur' a b →
      (S' ⊢ |==> QsortScratchOwn sp1) →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
       QsortActiveOwn sp1 lim' stk.length leftmost wasBal ∗
       S' ∗ QsortWorkstackOwn sp1 stk) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 203
          [.int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 esPtr, .int .w64 cmpAddr] := by
    intro cur' lim' S' hSp hSorted hS'
    have hPerm' : cur'.Perm rows := hSp.1.trans hPerm
    have hGlob' : GlobalPartitionInv E rows.length cur' (stk.reverse.map (fun f => (f.a, f.b))) :=
      globalPartitionInv_pop_sorted (globalPartitionInv_of_slicePerm hGlob hSp) hSorted
    refine qsort_blk203_wp E (by omega) hS' ?_ ?_ ?_
    · intro hNil
      subst hNil
      simp only [List.reverse_nil, List.map_nil] at hGlob'
      refine Entails.trans ?_ (sepExists_intro _ cur')
      exact pure_sepConj_intro_left ⟨hPerm', globalPartitionInv_done hGlob'⟩ Entails.rfl
    · intro init f hEq hfab hfb64
      have hSubPop : SubtreeBound rows.length (f.b - f.a) init.reverse := by
        rw [hEq] at hSub; exact subtreeBound_pop hSub
      have hGlobPop : GlobalPartitionInv E rows.length cur' ((f.a, f.b) :: init.reverse.map (fun g => (g.a, g.b))) := by
        rw [hEq] at hGlob'; simpa [List.reverse_append] using hGlob'
      have hfWf : PdqFrameStrongWf f := hStkWf f (by rw [hEq]; simp)
      have hInitWf : ∀ g ∈ init, PdqFrameStrongWf g := fun g hg => hStkWf g (by rw [hEq]; simp [hg])
      have hWlt : 2 * (f.b - f.a) + 1 + stkWeight init < w' := by
        have hW := hw; rw [hEq, stkWeight_snoc] at hW; omega
      have hRec := ih (2 * (f.b - f.a) + 1 + stkWeight init) hWlt
        cur' f.a f.b f.limit f.leftmost f.wasBalanced f.wasPartitioned init
        (QsortScratchOwn sp1) rfl hPerm' hGlobPop hSubPop hfWf hInitWf (bupd_intro _)
      exact ⟨fun hSm => hRec.1 hSm (fun _ => rfl), hRec.2⟩
    · intro init f hEq
      have hMem : (f.a, f.b) ∈ stk.reverse.map (fun g => (g.a, g.b)) := by
        rw [hEq]; simp [List.reverse_append]
      have hbndF := hGlob'.bounds (f.a, f.b) hMem
      exact ⟨hbndF.1, by omega⟩
  constructor
  · -- Branch 1: `BLK 2` (`b - a < 25`) → guarded (`BLK 3`) or unguarded (`BLK 198`) insertion sort
    intro hSmall hCleanLeft
    rw [qsortActiveOwn_eq]
    refine qsortWpBlk_enter E (by decide) rfl rfl ?_
    prog_pure_n 1
    prog_load
    prog_pure_n 5
    cases leftmost with
    | false =>
      refine qsort_condBr_true (by simp [envGet, Val.asBool]) rfl ?_
      have haPos : 1 ≤ a := by
        by_cases ha0 : a = 0
        · exfalso; exact Bool.false_ne_true (hActWf.1.mpr ha0)
        · omega
      have hGuard : ∀ k (hk : k < cur.length), a ≤ k → k < b →
          E.le (cur[a - 1]'(by omega)) (cur[k]'hk) := fun k hk hak hkb =>
        globalPartitionInv_left_guard hGlob haPos hak hkb (by omega) hk
      refine Entails.trans (Q := ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
          (QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
           QsortActiveOwn sp1 limit stk.length false wasBal ∗
           S ∗ QsortWorkstackOwn sp1 stk)) (by rw [qsortActiveOwn_eq]; sep_perm) ?_
      refine qsort_insertionSort_unguarded_wp E hPerm haPos hab hb (by omega) hCurBnd hGuard ?_
      intro cur' hSp hSorted
      exact Entails.trans (by sep_perm) (hFinish203 cur' limit S hSp hSorted hS)
    | true =>
      refine qsort_condBr_false (by simp [envGet, Val.asBool]) rfl ?_
      have hSEq : S = QsortScratchOwn sp1 := hCleanLeft rfl
      subst hSEq
      refine Entails.trans (Q := ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
          ptsToUninit (sp1 + 0xd8#64) 8 ∗
          (QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
           QsortActiveOwn sp1 limit stk.length true wasBal ∗
           ptsToUninit (sp1 + 0x60#64) 12 ∗
           ptsToUninit (sp1 + 0x78#64) 8 ∗
           ptsToUninit (sp1 + 0x90#64) 8 ∗
           ptsToUninit (sp1 + 0xa0#64) 24 ∗
           ptsToUninit (sp1 + 0xc0#64) 16 ∗
           ptsToUninit (sp1 + 0x900#64) 256 ∗
           QsortWorkstackOwn sp1 stk))
        (by rw [qsortActiveOwn_eq, qsortScratchOwn_eq]; sep_perm) ?_
      refine qsort_insertionSort_guarded_wp E hPerm hab hb (by omega) hCurBnd ?_
      intro cur' S_d8 hSp hSorted hS_d8
      let S_all : SepProp :=
        ptsToUninit (sp1 + 0x60#64) 12 ∗ ptsToUninit (sp1 + 0x78#64) 8 ∗
        ptsToUninit (sp1 + 0x90#64) 8 ∗ ptsToUninit (sp1 + 0xa0#64) 24 ∗
        ptsToUninit (sp1 + 0xc0#64) 16 ∗ S_d8 ∗ ptsToUninit (sp1 + 0x900#64) 256
      exact Entails.trans (by dsimp only [S_all]; sep_perm)
        (hFinish203 cur' limit S_all hSp hSorted (scratch_reclaim_d8_of sp1 S_d8 hS_d8))
  · -- Branch 2: `BLK 16` (`25 ≤ b - a`) → heapsort (`limit = 0`) or breakPatterns + ninther + partition
    intro hLarge
    rw [qsortActiveOwn_eq]
    refine qsortWpBlk_enter E (by decide) rfl rfl ?_
    prog_pure_n 1
    prog_load -- limit from [sp + 0x80]
    prog_pure_n 1
    -- Absorb `hS : S ⊢ |==> QsortScratchOwn sp1` right at `[sp + 0xd8] := a`
    refine qsort_wpOps_store_bupd
      (Q := ptsToUninit (sp1 + 0xd8#64) 8 ∗
        (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
         QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
         ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
         ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stk.length) ∗
         ptsToU64 (sp1 + 0x80#64) .full (BitVec.ofNat 64 limit) ∗
         ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
         ptsToUninit (sp1 + 0xbc#64) 4 ∗
         ptsToUninit (sp1 + 0x60#64) 12 ∗
         ptsToUninit (sp1 + 0x78#64) 8 ∗
         ptsToUninit (sp1 + 0x90#64) 8 ∗
         ptsToUninit (sp1 + 0xa0#64) 24 ∗
         ptsToUninit (sp1 + 0xc0#64) 16 ∗
         ptsToUninit (sp1 + 0x900#64) 256 ∗
         QsortWorkstackOwn sp1 stk))
      (by
        refine Entails.trans (Q := S ∗
          (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
           QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
           ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
           ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stk.length) ∗
           ptsToU64 (sp1 + 0x80#64) .full (BitVec.ofNat 64 limit) ∗
           ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
           ptsToUninit (sp1 + 0xbc#64) 4 ∗
           QsortWorkstackOwn sp1 stk)) (by sep_perm) ?_
        exact Entails.trans (qsort_bupd_frame_l hS) (bupd_mono (by rw [qsortScratchOwn_eq]; sep_perm))) ?_
    prog_store
    prog_pure_n 2
    have hD8 : ptsTo (sp1 + 0xd8#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 a))) =
        ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) := by
      simp [ptsToU64, Val.encodeLE, leBytes64]
    rw [hD8]
    by_cases hLim0 : limit = 0
    · subst hLim0
      refine qsort_condBr_true (by simp [envGet, Val.asBool]) rfl ?_
      refine Entails.trans (Q := ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
          ptsToUninit (sp1 + 0xc8#64) 8 ∗
          ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
          (QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
           QsortActiveOwn sp1 0 stk.length leftmost wasBal ∗
           ptsToUninit (sp1 + 0x60#64) 12 ∗
           ptsToUninit (sp1 + 0x78#64) 8 ∗
           ptsToUninit (sp1 + 0x90#64) 8 ∗
           ptsToUninit (sp1 + 0xa0#64) 24 ∗
           ptsToUninit (sp1 + 0xc0#64) 8 ∗
           ptsToUninit (sp1 + 0x900#64) 256 ∗
           QsortWorkstackOwn sp1 stk))
        (by rw [qsortActiveOwn_eq, ptsToUninit_c0_split]; sep_perm) ?_
      refine qsort_heapsort_wp E (by omega) (by omega) hb hPerm hCurBnd ?_
      intro cur' hSp hSorted
      let S_all : SepProp :=
        ptsToUninit (sp1 + 0x60#64) 12 ∗ ptsToUninit (sp1 + 0x78#64) 8 ∗
        ptsToUninit (sp1 + 0x90#64) 8 ∗ ptsToUninit (sp1 + 0xa0#64) 24 ∗
        ptsToUninit (sp1 + 0xc0#64) 8 ∗
        ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
        ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
        ptsToUninit (sp1 + 0x900#64) 256
      exact Entails.trans (by dsimp only [S_all]; sep_perm)
        (hFinish203 cur' 0 S_all hSp hSorted (scratch_reclaim_c8_d8 sp1 _ _))
    · have hLimPos : 1 ≤ limit := by omega
      have hLimNe : (BitVec.ofNat 64 limit == 0#64) = false := by
        have h0 : (0#64 : BitVec 64) = BitVec.ofNat 64 0 := rfl
        rw [h0, bv64_ofNat_eq hActWf.2 (by omega)]; simp [hLim0]
      refine qsort_condBr_false (by simp [envGet, Val.asBool, hLimNe]) rfl ?_
      simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
      -- Shared continuation from `BLK 18` (`ninther` → `108` / `187`) for any `cur1` (`SlicePerm cur cur1 a b`) and `lim1 < 2^64`.
      have hBlk18 : ∀ (cur1 : List α) (lim1 : Nat),
          SlicePerm cur cur1 a b → lim1 < 2 ^ 64 →
          (ptsTo esPtr .full (E.rowsBytes cur1) ∗ cmpRes ∗
           QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
           ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
           ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stk.length) ∗
           ptsToU64 (sp1 + 0x80#64) .full (BitVec.ofNat 64 lim1) ∗
           ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
           ptsToUninit (sp1 + 0xbc#64) 4 ∗
           ptsToUninit (sp1 + 0x60#64) 12 ∗
           ptsToUninit (sp1 + 0x78#64) 8 ∗
           ptsToUninit (sp1 + 0x90#64) 8 ∗
           ptsToUninit (sp1 + 0xa0#64) 24 ∗
           ptsToUninit (sp1 + 0xc0#64) 16 ∗
           ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
           ptsToUninit (sp1 + 0x900#64) 256 ∗
           QsortWorkstackOwn sp1 stk) ⊢
            QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 18
              [.int .w64 (BitVec.ofNat 64 (b - a)),
               .int .w64 (BitVec.ofNat 64 E.elemSize),
               .int .w64 (if wasPart then 1#64 else 0#64),
               .int .w64 (BitVec.ofNat 64 a),
               .int .w64 esPtr,
               .int .w64 (BitVec.ofNat 64 b),
               .int .w64 cmpAddr] := by
        intro cur1 lim1 hSp1 hLim1_64
        have hPerm1 : cur1.Perm rows := hSp1.1.trans hPerm
        have hLen1 : cur1.length = rows.length := hPerm1.length_eq
        have hb1 : b ≤ cur1.length := by rw [hLen1, ← hCurLen]; exact hb
        have hbnd1 : esPtr.toNat + E.elemSize * cur1.length ≤ 2 ^ 64 := by rw [hLen1]; exact hbnd
        -- Shared handler for `BLK 108` (`partitionLeft` / `partitionBlock`).
        have hBlk108 : ∀ (cur2 : List α) (piv : Nat),
            SlicePerm cur cur2 a b → a ≤ piv → piv < b →
            (ptsTo esPtr .full (E.rowsBytes cur2) ∗ cmpRes ∗
             QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
             ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
             ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
             ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
             ptsToU64 (sp1 + 0xb0#64) .full (if wasPart then 1#64 else 0#64) ∗
             ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
             ptsToUninit (sp1 + 0x60#64) 8 ∗
             ptsToUninit (sp1 + 0xa0#64) 8 ∗
             ptsToUninit (sp1 + 0xa8#64) 8 ∗
             ptsToUninit (sp1 + 0xc0#64) 16 ∗
             (ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
              ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stk.length) ∗
              ptsToU64 (sp1 + 0x80#64) .full (BitVec.ofNat 64 lim1) ∗
              ptsToUninit (sp1 + 0xbc#64) 4 ∗
              ptsToUninit (sp1 + 0x68#64) 4 ∗
              ptsToUninit (sp1 + 0x900#64) 256 ∗
              QsortWorkstackOwn sp1 stk)) ⊢
              QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 108
                [.int .w64 (BitVec.ofNat 64 piv),
                 .int .w64 (BitVec.ofNat 64 E.elemSize),
                 .int .w64 (BitVec.ofNat 64 a),
                 .int .w64 esPtr,
                 .int .w64 cmpAddr] := by
          intro cur2 piv hSp2 hap hpb
          have hPerm2 : cur2.Perm rows := hSp2.1.trans hPerm
          have hLen2 : cur2.length = rows.length := hPerm2.length_eq
          have hb2 : b ≤ cur2.length := by rw [hLen2, ← hCurLen]; exact hb
          have hbnd2 : esPtr.toNat + E.elemSize * cur2.length ≤ 2 ^ 64 := by rw [hLen2]; exact hbnd
          have hGlob2 : GlobalPartitionInv E rows.length cur2 ((a, b) :: stk.reverse.map (fun f => (f.a, f.b))) :=
            globalPartitionInv_of_slicePerm hGlob hSp2
          by_cases hGuard : a = 0 ∨ ∃ (ha1 : 1 ≤ a), E.lt (cur2[a - 1]'(by omega)) (cur2[piv]'(by omega)) = true
          · -- Fast path `BLK 108 → BLK 125 → BLK 196 → BLK 15` (`qsort_partitionBlock_wp`)
            refine Entails.trans (Q :=
                ptsTo esPtr .full (E.rowsBytes cur2) ∗ cmpRes ∗
                ptsToUninit (sp1 + 0xa0#64) 8 ∗ ptsToUninit (sp1 + 0xa8#64) 8 ∗
                ptsToU64 (sp1 + 0xb0#64) .full (if wasPart then 1#64 else 0#64) ∗
                ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
                ptsToUninit (sp1 + 0xbc#64) 4 ∗
                ptsToUninit (sp1 + 0xc8#64) 8 ∗
                (QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
                 ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
                 ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stk.length) ∗
                 ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
                 ptsToU64 (sp1 + 0x80#64) .full (BitVec.ofNat 64 lim1) ∗
                 ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
                 ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
                 ptsToUninit (sp1 + 0x60#64) 12 ∗
                 ptsToUninit (sp1 + 0xc0#64) 8 ∗
                 ptsToUninit (sp1 + 0x900#64) 256 ∗
                 QsortWorkstackOwn sp1 stk))
              (by rw [ptsToUninit_c0_split, ptsToUninit_60_split_8_4]; sep_perm) ?_
            refine qsort_blk108_to_125_wp E hPerm2 hap hpb hb2 (by omega) hbnd2 hGuard ?_
            have hs_lt64 : E.elemSize < 2 ^ 64 := ninther_elemSize_lt_pow64 E hLarge hb2 hbnd2
            refine Entails.trans (Q :=
                ptsTo esPtr .full (E.rowsBytes cur2) ∗ cmpRes ∗
                ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
                ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stk.length) ∗
                ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
                ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
                ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
                ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
                ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
                ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
                ptsToUninit (sp1 + 0xa0#64) 24 ∗
                ptsToUninit (sp1 + 0xb8#64) 8 ∗
                ptsToUninit (sp1 + 0xc0#64) 8 ∗
                ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
                ptsToUninit (sp1 + 0x900#64) 256 ∗
                (QsortCtxStructOwn (sp1 + 0xe0#64) esPtr wrapAddr cmpAddr E.elemSize .full ∗
                 ptsToU64 (sp1 + 0x80#64) .full (BitVec.ofNat 64 lim1) ∗
                 ptsToUninit (sp1 + 0x60#64) 12 ∗
                 QsortWorkstackOwn sp1 stk))
              (by rw [qsortConstOwn_eq]; sep_perm) ?_
            refine qsort_partitionBlock_wp E hPerm2 hap hpb hb2 (by omega) hs_lt64 hbnd2 ?_
            intro cur3 piv3 alreadyPart hap3 hpb3 hSp3 hPart3
            have hPerm3 : cur3.Perm rows := hSp3.1.trans hPerm2
            have hGlob3_pre : GlobalPartitionInv E rows.length cur3 ((a, b) :: stk.reverse.map (fun f => (f.a, f.b))) :=
              globalPartitionInv_of_slicePerm hGlob2 hSp3
            have hSplit := globalPartitionInv_split_pivot hGlob3_pre hap3 hpb3 hPart3.1 hPart3.2
            refine Entails.trans (Q :=
                ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
                ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stk.length) ∗
                ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
                ptsToU64 (sp1 + 0x80#64) .full (BitVec.ofNat 64 lim1) ∗
                ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
                ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
                ptsToUninit (sp1 + 0x60#64) 12 ∗
                ptsToUninit (sp1 + 0xa0#64) 24 ∗
                ptsToUninit (sp1 + 0xb8#64) 8 ∗
                ptsToUninit (sp1 + 0xc0#64) 16 ∗
                ptsToUninit (sp1 + 0x900#64) 256 ∗
                QsortWorkstackOwn sp1 stk ∗
                (ptsTo esPtr .full (E.rowsBytes cur3) ∗ cmpRes ∗
                 QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize))
              (by rw [qsortConstOwn_eq]; sep_perm) ?_
            refine qsort_blk196_wp E hap3 hpb3 (by omega) (by omega) ?_
            dsimp only
            let lSize := piv3 - a
            let rSize := b - (piv3 + 1)
            let pushWasBal := decide ((b - a) / 8 ≤ min lSize rSize)
            let pushFrame : PdqFrame :=
              if lSize < rSize then ⟨piv3 + 1, b, lim1, false, pushWasBal, alreadyPart⟩
              else ⟨a, piv3, lim1, leftmost, pushWasBal, alreadyPart⟩
            let actA := if lSize < rSize then a else piv3 + 1
            let actB := if lSize < rSize then piv3 else b
            let actLeftmost := if lSize < rSize then leftmost else false
            have hActAB : actA ≤ actB ∧ actB < 2 ^ 64 := by
              dsimp only [actA, actB]; split <;> omega
            have hSubNext : SubtreeBound rows.length (actB - actA) (stk ++ [pushFrame]).reverse := by
              rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
              dsimp only [actA, actB, pushFrame, lSize, rSize]
              by_cases hLt : piv3 - a < b - (piv3 + 1)
              · simp only [hLt, ↓reduceIte]
                exact ⟨by dsimp only; omega, by
                  dsimp only
                  have hSum : (b - (piv3 + 1)) + 1 + (piv3 - a) = b - a := by omega
                  simpa [hSum] using hSub⟩
              · simp only [hLt, ↓reduceIte]
                exact ⟨by dsimp only; omega, by
                  dsimp only
                  have hSum : (piv3 - a) + 1 + (b - (piv3 + 1)) = b - a := by omega
                  simpa [hSum] using hSub⟩
            have hGlobNext : GlobalPartitionInv E rows.length cur3
                ((actA, actB) :: (stk ++ [pushFrame]).reverse.map (fun f => (f.a, f.b))) := by
              rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]
              dsimp only [actA, actB, pushFrame, lSize, rSize]
              split
              · exact hSplit.1
              · exact hSplit.2
            have hActWfNext : PdqFrameStrongWf ⟨actA, actB, lim1, actLeftmost, true, alreadyPart⟩ := by
              dsimp only [PdqFrameStrongWf, actA, actLeftmost]
              split
              · exact ⟨hActWf.1, hLim1_64⟩
              · exact ⟨by simp, hLim1_64⟩
            have hPushWf : PdqFrameStrongWf pushFrame := by
              dsimp only [PdqFrameStrongWf, pushFrame]
              split
              · exact ⟨by simp, hLim1_64⟩
              · exact ⟨hActWf.1, hLim1_64⟩
            have hStkWfNext : ∀ g ∈ stk ++ [pushFrame], PdqFrameStrongWf g := by
              intro g hg
              rcases List.mem_append.mp hg with hg1 | hg2
              · exact hStkWf g hg1
              · simp only [List.mem_singleton] at hg2; subst hg2; exact hPushWf
            have hWNext : 2 * (actB - actA) + 1 + stkWeight (stk ++ [pushFrame]) < w' := by
              rw [stkWeight_snoc]
              dsimp only [actA, actB, pushFrame, lSize, rSize]
              by_cases hLt : piv3 - a < b - (piv3 + 1)
              · simp only [hLt, ↓reduceIte]; omega
              · simp only [hLt, ↓reduceIte]; omega
            have hLenNext : (stk ++ [pushFrame]).length = stk.length + 1 := by simp
            have hRec := ih (2 * (actB - actA) + 1 + stkWeight (stk ++ [pushFrame])) hWNext
              cur3 actA actB lim1 actLeftmost true alreadyPart (stk ++ [pushFrame])
              (QsortScratchOwn sp1) rfl hPerm3 hGlobNext hSubNext hActWfNext hStkWfNext (bupd_intro _)
            rw [hLenNext] at hRec
            refine qsort_blk15_wp E hActAB.1 hActAB.2 ?_ ?_
            · intro hSm; exact Entails.trans (by sep_perm) (hRec.1 hSm (fun _ => rfl))
            · intro hLg; exact Entails.trans (by sep_perm) (hRec.2 hLg)
          · -- `partitionLeft` path (`1 ≤ a ∧ E.lt cur2[a-1] cur2[piv] = false`) → `BLK 14 → BLK 15`
            refine Entails.trans (Q :=
                ptsTo esPtr .full (E.rowsBytes cur2) ∗ cmpRes ∗
                ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
                ptsToU64 (sp1 + 0xb0#64) .full (if wasPart then 1#64 else 0#64) ∗
                ptsToUninit (sp1 + 0xc8#64) 8 ∗
                ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
                (QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
                 ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
                 ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stk.length) ∗
                 ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
                 ptsToU64 (sp1 + 0x80#64) .full (BitVec.ofNat 64 lim1) ∗
                 ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
                 ptsToUninit (sp1 + 0xbc#64) 4 ∗
                 ptsToUninit (sp1 + 0x60#64) 8 ∗
                 ptsToUninit (sp1 + 0x68#64) 4 ∗
                 ptsToUninit (sp1 + 0xa0#64) 8 ∗
                 ptsToUninit (sp1 + 0xa8#64) 8 ∗
                 ptsToUninit (sp1 + 0xc0#64) 8 ∗
                 ptsToUninit (sp1 + 0x900#64) 256 ∗
                 QsortWorkstackOwn sp1 stk))
              (by rw [ptsToUninit_c0_split]; sep_perm) ?_
            refine qsort_partitionLeft_wp E hPerm2 hap hpb hb2 (by omega) hbnd2
              (fun hG => absurd hG hGuard) ?_
            intro cur3 pivotEnd vD8' ha1 hge hlo hhi hSp3 hle _
            have hLeftFalse : leftmost = false := by
              cases hL : leftmost
              · rfl
              · have ha0 := hActWf.1.mp hL; omega
            have hPerm3 : cur3.Perm rows := hSp3.1.trans hPerm2
            have hLen3 : cur3.length = rows.length := hPerm3.length_eq
            have hGlob3 : GlobalPartitionInv E rows.length cur3
                ((pivotEnd + 1, b) :: stk.reverse.map (fun f => (f.a, f.b))) :=
              (globalPartitionInv_of_slicePerm hGlob2 hSp3).advance_left_of_guard
                ha1 (by omega) hlo hhi
                (by
                  have hEq : cur3[a - 1]'(by omega) = cur2[a - 1]'(by omega) :=
                    hSp3.2.1 (a - 1) (by omega) (by omega) (Or.inl (by omega))
                  rw [hEq]; exact hge)
                hle
            have hSub3 : SubtreeBound rows.length (b - (pivotEnd + 1)) stk.reverse :=
              subtreeBound_mono (by omega) hSub
            have hActWf3 : PdqFrameStrongWf ⟨pivotEnd + 1, b, lim1, leftmost, wasBal, wasPart⟩ :=
              ⟨by simp [hLeftFalse], hLim1_64⟩
            have hW3 : 2 * (b - (pivotEnd + 1)) + 1 + stkWeight stk < w' := by omega
            let S3 : SepProp :=
              ptsToUninit (sp1 + 0x60#64) 8 ∗ ptsToUninit (sp1 + 0x68#64) 4 ∗
              ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
              ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
              ptsToUninit (sp1 + 0xa0#64) 8 ∗ ptsToUninit (sp1 + 0xa8#64) 8 ∗
              ptsToU64 (sp1 + 0xb0#64) .full (if wasPart then 1#64 else 0#64) ∗
              ptsToUninit (sp1 + 0xc0#64) 8 ∗
              ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
              ptsToU64 (sp1 + 0xd8#64) .full vD8' ∗
              ptsToUninit (sp1 + 0x900#64) 256
            have hS3 : S3 ⊢ |==> QsortScratchOwn sp1 :=
              scratch_reclaim_78_90_b0_c8_d8 sp1 _ _ _ _ _
            have hRec := ih (2 * (b - (pivotEnd + 1)) + 1 + stkWeight stk) hW3
              cur3 (pivotEnd + 1) b lim1 leftmost wasBal wasPart stk S3 rfl
              hPerm3 hGlob3 hSub3 hActWf3 hStkWf hS3
            refine Entails.trans (Q :=
                ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
                ptsToU64 (sp1 + 0xb0#64) .full (if wasPart then 1#64 else 0#64) ∗
                (ptsTo esPtr .full (E.rowsBytes cur3) ∗ cmpRes ∗
                 QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
                 QsortActiveOwn sp1 lim1 stk.length leftmost wasBal ∗
                 ptsToUninit (sp1 + 0x60#64) 8 ∗ ptsToUninit (sp1 + 0x68#64) 4 ∗
                 ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
                 ptsToUninit (sp1 + 0xa0#64) 8 ∗ ptsToUninit (sp1 + 0xa8#64) 8 ∗
                 ptsToUninit (sp1 + 0xc0#64) 8 ∗
                 ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
                 ptsToU64 (sp1 + 0xd8#64) .full vD8' ∗
                 ptsToUninit (sp1 + 0x900#64) 256 ∗
                 QsortWorkstackOwn sp1 stk))
              (by rw [qsortActiveOwn_eq]; sep_perm) ?_
            refine qsort_blk14_wp E ?_
            refine qsort_blk15_wp E (by omega) (by omega) ?_ ?_
            · intro hSm
              exact Entails.trans (by dsimp only [S3]; sep_perm)
                (hRec.1 hSm (fun hT => by rw [hLeftFalse] at hT; cases hT))
            · intro hLg
              exact Entails.trans (by dsimp only [S3]; sep_perm) (hRec.2 hLg)
        -- Apply `qsort_ninther_wp` at `BLK 18`
        refine Entails.trans (Q :=
            ptsTo esPtr .full (E.rowsBytes cur1) ∗ cmpRes ∗
            QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
            ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
            ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
            ptsToUninit (sp1 + 0x60#64) 8 ∗
            ptsToUninit (sp1 + 0x78#64) 8 ∗
            ptsToUninit (sp1 + 0x90#64) 8 ∗
            ptsToUninit (sp1 + 0xa0#64) 24 ∗
            ptsToUninit (sp1 + 0xc0#64) 16 ∗
            (ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
             ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stk.length) ∗
             ptsToU64 (sp1 + 0x80#64) .full (BitVec.ofNat 64 lim1) ∗
             ptsToUninit (sp1 + 0xbc#64) 4 ∗
             ptsToUninit (sp1 + 0x68#64) 4 ∗
             ptsToUninit (sp1 + 0x900#64) 256 ∗
             QsortWorkstackOwn sp1 stk))
          (by rw [ptsToUninit_60_split_8_4]; sep_perm) ?_
        refine qsort_ninther_wp E hPerm1 hLarge hb1 (by omega) hbnd1 ?_ ?_
        · intro cur2 piv hSp2 hap hpb
          exact hBlk108 cur2 piv (hSp1.trans hSp2) hap hpb
        · intro cur2 piv hSp2 hap hpb _ _
          have hPerm2 : cur2.Perm rows := hSp2.1.trans hPerm1
          have hLen2 : cur2.length = rows.length := hPerm2.length_eq
          have hb2 : b ≤ cur2.length := by rw [hLen2, ← hCurLen]; exact hb
          have hbnd2 : esPtr.toNat + E.elemSize * cur2.length ≤ 2 ^ 64 := by rw [hLen2]; exact hbnd
          refine Entails.trans (Q :=
              ptsTo esPtr .full (E.rowsBytes cur2) ∗ cmpRes ∗
              QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
              (ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
               ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
               ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
               ptsToU64 (sp1 + 0xb0#64) .full (if wasPart then 1#64 else 0#64) ∗
               ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
               ptsToUninit (sp1 + 0x60#64) 8 ∗
               ptsToUninit (sp1 + 0xa0#64) 8 ∗
               ptsToUninit (sp1 + 0xa8#64) 8 ∗
               ptsToUninit (sp1 + 0xc0#64) 16 ∗
               (ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
                ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stk.length) ∗
                ptsToU64 (sp1 + 0x80#64) .full (BitVec.ofNat 64 lim1) ∗
                ptsToUninit (sp1 + 0xbc#64) 4 ∗
                ptsToUninit (sp1 + 0x68#64) 4 ∗
                ptsToUninit (sp1 + 0x900#64) 256 ∗
                QsortWorkstackOwn sp1 stk))) (by sep_perm) ?_
          refine qsort_blk187_wp E hPerm2 hab hb2 (by omega) hbnd2 ?_ ?_
          · intro cur3 hSp3
            exact Entails.trans (by sep_perm)
              (hBlk108 cur3 piv ((hSp1.trans hSp2).trans hSp3) hap hpb)
          · intro cur3 hSp3 hSorted3
            let S_pis : SepProp :=
              ptsToUninit (sp1 + 0x60#64) 8 ∗ ptsToUninit (sp1 + 0x68#64) 4 ∗
              ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
              ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
              ptsToUninit (sp1 + 0xa0#64) 8 ∗ ptsToUninit (sp1 + 0xa8#64) 8 ∗
              ptsToU64 (sp1 + 0xb0#64) .full (if wasPart then 1#64 else 0#64) ∗
              ptsToUninit (sp1 + 0xc0#64) 16 ∗
              ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
              ptsToUninit (sp1 + 0x900#64) 256
            exact Entails.trans (by rw [qsortActiveOwn_eq]; dsimp only [S_pis]; sep_perm)
              (hFinish203 cur3 lim1 S_pis ((hSp1.trans hSp2).trans hSp3) hSorted3
                (scratch_reclaim_78_90_b0_d8 sp1 _ _ _ _))
      -- Enter `BLK 17`: check `wasBal` at `[sp + 0xb8]`
      refine qsortWpBlk_enter E (by decide) rfl rfl ?_
      prog_pure_n 1
      prog_load
      prog_pure_n 5
      cases wasBal with
      | false =>
        refine qsort_condBr_true (by simp [envGet, Val.asBool]) rfl ?_
        refine Entails.trans (Q :=
            ptsTo esPtr .full (E.rowsBytes cur) ∗
            QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
            ptsToU64 (sp1 + 0x80#64) .full (BitVec.ofNat 64 limit) ∗
            (cmpRes ∗
             ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
             ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stk.length) ∗
             ptsToU32 (sp1 + 0xb8#64) .full 0#32 ∗
             ptsToUninit (sp1 + 0xbc#64) 4 ∗
             ptsToUninit (sp1 + 0x60#64) 12 ∗
             ptsToUninit (sp1 + 0x78#64) 8 ∗
             ptsToUninit (sp1 + 0x90#64) 8 ∗
             ptsToUninit (sp1 + 0xa0#64) 24 ∗
             ptsToUninit (sp1 + 0xc0#64) 16 ∗
             ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
             ptsToUninit (sp1 + 0x900#64) 256 ∗
             QsortWorkstackOwn sp1 stk)) (by sep_perm) ?_
        refine qsort_breakPatterns_step_wp E hPerm hab hb (by omega) hLimPos hActWf.2 hCurBnd ?_
        intro cur1 hSp1
        have hLimLt64 : limit < 2 ^ 64 := hActWf.2
        exact Entails.trans (by sep_perm) (hBlk18 cur1 (limit - 1) hSp1 (by omega))
      | true =>
        refine qsort_condBr_false (by simp [envGet, Val.asBool]) rfl ?_
        exact Entails.trans (by sep_perm) (hBlk18 cur limit (SlicePerm.refl cur a b) hActWf.2)

/-! ### 5. Top-Level Body WP Theorem (`BLK 1 → BLK 260`) -/

/-- Full certified body weakest-precondition theorem for musl `qsort` (`BLK 1 → BLK 260`)
    over ProofLib V5 Tier 0 (`QsortWpBlk`). -/
public theorem qsort_body_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows : List α} {cfg : Arm64CallCfg}
    (hRowsLen : rows.length < 2 ^ 31)
    (hbnd : esPtr.toNat + E.elemSize * rows.length ≤ 2 ^ 64) :
    let postMem : SepProp :=
      ∃ₛ sorted : List α,
        ⌜sorted.Perm rows ∧ sorted.Pairwise (fun x y => E.le x y)⌝ ∗
        ptsTo esPtr .full (E.rowsBytes sorted) ∗ cmpRes
    (ptsTo esPtr .full (E.rowsBytes rows) ∗ cmpRes ∗
     ptsToUninit (sp1 + 0x60#64) 0x9a0) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg
        (fun _ => |==> (ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ postMem)) 1
        [.int .w64 esPtr,
         .int .w64 (BitVec.ofNat 64 rows.length),
         .int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 cmpAddr] := by
  dsimp only
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (qsort_frame_split_init sp1))) ?_
  refine qsortWpBlk_enter E (by decide) rfl rfl ?_
  prog_pure_n 3
  have hWrapSym : (progArch arm64V4Arch .erased MidProg.empty
      (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows) cfg
      (fun o _ => onExit o)).symAddr
      (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows) 0 = wrapAddr := rfl
  rw [hWrapSym]
  prog_store -- [sp + 0xf0] := wrapAddr
  prog_pure_n 2
  prog_store -- [sp + 0xf8] := cmpAddr
  prog_pure_n 16
  prog_store -- [sp + 0x80] := limit0
  prog_pure_n 2
  prog_store -- [sp + 0x88] := elemSize
  prog_pure_n 4
  prog_store -- [sp + 0x70] := 0
  prog_pure_n 1
  prog_store -- [sp + 0xe0] := esPtr
  prog_pure_n 2
  prog_store -- [sp + 0xe8] := elemSize
  prog_pure_n 1
  prog_store -- [sp + 0xb8] := 1#32
  prog_pure_n 1
  prog_store -- [sp + 0x6c] := 1#32
  prog_pure_n 1
  prog_store -- [sp + 0x98] := cmpAddr
  prog_pure_n 1
  prog_store -- [sp + 0xd0] := esPtr
  prog_pure_n 4
  let limitBv : BitVec 64 :=
    if (BitVec.ofNat 64 rows.length == 0#64) = true then 0#64
    else BitVec.ofNat 64 (bvClz (BitVec.ofNat 64 rows.length)) ^^^ 63#64
  let limit0 : Nat := limitBv.toNat
  have hLimEq : BitVec.ofNat 64 limit0 = limitBv := BitVec.eq_of_toNat_eq (by simp [limit0])
  have hLimLt : limit0 < 2 ^ 64 := limitBv.isLt
  have hLoop := qsort_loop_wp E (onExit := onExit) (wrapAddr := wrapAddr) (bpAddr := bpAddr)
    (pisAddr := pisAddr) (cmpAddr := cmpAddr) (cmpRes := cmpRes) (cfg := cfg)
    hRowsLen hbnd (2 * rows.length + 1)
    rows 0 rows.length limit0 true true true [] (QsortScratchOwn sp1)
    (by simp [stkWeight])
    (List.Perm.refl rows)
    globalPartitionInv_init
    (show SubtreeBound rows.length (rows.length - 0) [] by simp [SubtreeBound])
    ⟨by simp, hLimLt⟩
    (fun _ h => by simp at h)
    (bupd_intro _)
  have hPack :
      (ptsTo esPtr .full (E.rowsBytes rows) ∗ cmpRes ∗
       ptsToUninit (sp1 + 0x60#64) 12 ∗
       ptsTo (sp1 + 0x6c#64) .full (Val.encodeLE .w32 (.int .w32 1#32)) ∗
       ptsTo (sp1 + 0x70#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
       ptsToUninit (sp1 + 0x78#64) 8 ∗
       ptsTo (sp1 + 0x80#64) .full (Val.encodeLE .w64 (.int .w64 limitBv)) ∗
       ptsTo (sp1 + 0x88#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 E.elemSize))) ∗
       ptsToUninit (sp1 + 0x90#64) 8 ∗
       ptsTo (sp1 + 0x98#64) .full (Val.encodeLE .w64 (.int .w64 cmpAddr)) ∗
       ptsToUninit (sp1 + 0xa0#64) 24 ∗
       ptsTo (sp1 + 0xb8#64) .full (Val.encodeLE .w32 (.int .w32 1#32)) ∗
       ptsToUninit (sp1 + 0xbc#64) 4 ∗
       ptsToUninit (sp1 + 0xc0#64) 16 ∗
       ptsTo (sp1 + 0xd0#64) .full (Val.encodeLE .w64 (.int .w64 esPtr)) ∗
       ptsToUninit (sp1 + 0xd8#64) 8 ∗
       ptsTo (sp1 + 0xe0#64) .full (Val.encodeLE .w64 (.int .w64 esPtr)) ∗
       ptsTo (sp1 + 0xe8#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 E.elemSize))) ∗
       ptsTo (sp1 + 0xf0#64) .full (Val.encodeLE .w64 (.int .w64 wrapAddr)) ∗
       ptsTo (sp1 + 0xf8#64) .full (Val.encodeLE .w64 (.int .w64 cmpAddr)) ∗
       ptsToUninit (sp1 + 0x100#64) 2048 ∗
       ptsToUninit (sp1 + 0x900#64) 256) ⊢
      (ptsTo esPtr .full (E.rowsBytes rows) ∗ cmpRes ∗
       QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
       QsortActiveOwn sp1 limit0 0 true true ∗
       QsortScratchOwn sp1 ∗ QsortWorkstackOwn sp1 []) := by
    rw [qsortConstOwn_eq_slots, qsortActiveOwn_eq, qsortScratchOwn_eq, hLimEq]
    unfold QsortWorkstackOwn PdqFramesOwn
    simp only [Val.encodeLE, ptsToU64, ptsToU32, leBytes64, leBytes32,
      List.length_nil, Nat.mul_zero, Nat.sub_zero, ↓reduceIte]
    have h0 : (BitVec.ofNat 64 0 : BitVec 64) = 0#64 := rfl
    rw [h0, BitVec.add_zero]
    rw [emp_sepConj]
    sep_perm
  by_cases hLarge : 25 ≤ rows.length
  · refine qsort_condBr_true
      (by
        dsimp only [envGet, List.getD_cons_zero, Val.asBool]
        exact (bv64_ofNat_ule (x := 25) (y := rows.length) (by omega) (by omega)).trans
          (by simp [hLarge])) rfl ?_
    simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
    exact Entails.trans (Entails.trans (by sep_perm) hPack) (hLoop.2 (by omega))
  · refine qsort_condBr_false
      (by
        dsimp only [envGet, List.getD_cons_zero, Val.asBool]
        exact (bv64_ofNat_ule (x := 25) (y := rows.length) (by omega) (by omega)).trans
          (by simp [hLarge])) rfl ?_
    simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
    exact Entails.trans (Entails.trans (by sep_perm) hPack) (hLoop.1 (by omega) (fun _ => rfl))

end VerifiedLibraries.Musl
