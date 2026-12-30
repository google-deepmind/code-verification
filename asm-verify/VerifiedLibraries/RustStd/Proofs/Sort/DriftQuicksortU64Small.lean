/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortDefs
public import VerifiedLibraries.RustStd.Generated.Sort.DriftQuicksortU64Decomp
import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortV5Helpers
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortV5Helpers

/-!
# Small-Slice Sort Proof for Rust 1.98.1 `stable::quicksort::<u64>` (`len ≤ 32`)

Proves the inlined `small_sort_general_with_scratch` path (`B1..B4`, `B47..B76`) of
`driftQuicksortU64_l2`:
- `len < 2`: immediate return (`B1 → B76`).
- `2 ≤ len ≤ 7`: 1-element runs (`B49`), left/right insertion sort (`B50..B69`), bidirectional merge (`B70..B76`).
- `8 ≤ len ≤ 15`: inline `sort4_stable` runs (`B48`), insertion sort, bidirectional merge.
- `16 ≤ len ≤ 32`: two `sort8_stable` calls (`B4`, `sym = 2`), insertion sort, bidirectional merge.

Also exports shared Tier-0 / `BufReaches` bridge helpers (`wpBlockTerm_of_bufReaches_empty`,
`ptsToUninit_elim_u64List`) reused by `DriftQuicksortU64Part` and `DriftQuicksortU64`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64 AtomSep AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure.Driftsort
open VerifiedLibraries.RustStd.Generated.Sort.DriftQuicksortU64Decomp

/-! ## 1. Shared Tier-0 / `BufReaches` & `u64` Buffer Helpers -/

private theorem planFieldsRes_empty (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64)
    (rs : RegEnv) :
    planFieldsRes arm64V4Arch.logic allocas Mem2RegPlan.empty ab rs = emp := by
  have hBuild : ∀ s sz, slotFieldsRes arm64V4Arch.logic (ab s) rs
      ((buildSlotPartition s sz Mem2RegPlan.empty).getD []) = emp := by
    intro s sz
    simp only [buildSlotPartition, collectSlotPieces, Mem2RegPlan.empty, List.zipIdx_nil,
      List.filterMap_nil, List.append_nil, sortPiecesByOff, fillGaps]
    split
    · split <;> rfl
    · rfl
  have hAux : ∀ (k : Nat) (slots : List AllocaSlot),
      List.foldr (fun x acc => sepConj (slotFieldsRes arm64V4Arch.logic (ab x.1) rs x.2) acc) emp
        ((slots.zipIdx k).map fun (d, s) =>
          (s, (buildSlotPartition s d.size Mem2RegPlan.empty).getD [])) = emp := by
    intro k slots
    induction slots generalizing k with
    | nil => rfl
    | cons sl rest ih =>
        simp only [List.zipIdx_cons, List.map_cons, List.foldr_cons]
        rw [hBuild, ih (k + 1), emp_sepConj]
  exact hAux 0 allocas

/-- Lift any call-free `BufReaches` derivation under `Mem2RegPlan.empty` directly into
    `wpBlockTerm` under `progArchN` with an arbitrary separation-logic frame `F`. -/
public theorem wpBlockTerm_of_bufReaches_empty
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {Stop : StepOutcome → BufMem → Prop} {F : SepProp}
    {b : BlockId} {vs : List Val} {m : BufMem}
    (hReach : BufReaches (promoteFn fn Mem2RegPlan.empty) ext.symAddr ab cfg.tlsBase Stop b vs [] m)
    (hJump : ∀ nb nvs nrs m', Stop (.jump nb nvs nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg fn ab
          post tailPost onExit nb nvs)
    (hRet : ∀ vals nrs m', Stop (.ret vals nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ post vals) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg fn ab
        post tailPost onExit b vs := by
  let A := progArchN arm64V4Arch .erased P ext cfg onExit d
  have hSysFrame : ∀ (R : SepProp) (nr : BitVec 64) (args : List Val) (k : Val → SepProp),
      (R ∗ A.wpSyscall .erased cfg onExit nr args k) ⊢
        A.wpSyscall .erased cfg onExit nr args (fun r => R ∗ k r) :=
    arm64WpSyscall_frame_l .erased cfg onExit
  have hValid : checkMem2Reg fn Mem2RegPlan.empty = true := checkMem2Reg_empty fn
  haveI : BufRawSound BufRawSem.empty A cfg := instBufRawSoundEmpty A cfg
  have hAux : ∀ {b' vs' rs' m'},
      BufReaches (promoteFn fn Mem2RegPlan.empty) ext.symAddr ab cfg.tlsBase Stop b' vs' rs' m' →
      RegEnvWf Mem2RegPlan.empty.fields rs' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        wpBlockTerm A .erased ext cfg fn ab post tailPost onExit b' vs' := by
    intro b' vs' rs' m' hR
    induction hR with
    | done b₁ vs₁ rs₁ m₁ hS => intro _; exact hJump b₁ vs₁ rs₁ m₁ hS
    | stepMid b₁ vs₁ rs₁ m₁ Mid hStep hR _ ih =>
        intro hWf
        have hAbs : AbsEnvMatches ab (entryAbsAt Mem2RegPlan.empty b₁).reverse vs₁.reverse := by
          simpa [entryAbsAt, Mem2RegPlan.empty] using absEnvMatches_nil ab vs₁.reverse
        have hPfr : ∀ rs, planFieldsRes A.logic fn.allocas Mem2RegPlan.empty ab rs = emp :=
          fun rs => planFieldsRes_empty fn.allocas ab rs
        have h1 : (interpBufMem A.logic m₁ ∗ F) ⊢
            wpFuncM A ext cfg onExit
              (fun out =>
                match out with
                | .jump nb nvs nrs =>
                    A.logic.sepImp
                      (A.logic.pure (RegEnvWf Mem2RegPlan.empty.fields nrs ∧
                        AbsEnvMatches ab (entryAbsAt Mem2RegPlan.empty nb).reverse nvs.reverse))
                      (A.logic.sepImp (planFieldsRes A.logic fn.allocas Mem2RegPlan.empty ab nrs)
                        (wpBlockTerm A .erased ext cfg fn ab post tailPost onExit nb nvs))
                | .ret vals nrs =>
                    A.logic.sepImp (planFieldsRes A.logic fn.allocas Mem2RegPlan.empty ab nrs)
                      (post vals))
              (fun vals =>
                A.logic.sepForallT fun nrs : RegEnv =>
                  A.logic.sepImp (planFieldsRes A.logic fn.allocas Mem2RegPlan.empty ab nrs)
                    (tailPost vals))
              (evalPromotedBlockStep (promoteFn fn Mem2RegPlan.empty) ext.symAddr ab cfg.tlsBase
                b₁ vs₁ rs₁) := by
          refine wpFuncM_of_bufFuncMReaches A ext cfg onExit hStep ?_
          rintro (⟨nb, nvs, nrs⟩ | ⟨vals, nrs⟩) m₂ hM
          · change (interpBufMem arm64V4Arch.logic m₂ ∗ F) ⊢ _
            refine sepImp_intro ?_; rw [sepConj_comm]
            refine pure_sepConj_elim_left fun hNext => sepImp_intro ?_
            rw [hPfr, sepConj_emp]
            exact ih nb nvs nrs m₂ hM hNext.1
          · change (interpBufMem arm64V4Arch.logic m₂ ∗ F) ⊢ _
            refine sepImp_intro ?_; rw [hPfr, sepConj_emp]
            exact hRet vals nrs m₂ (hR vals nrs m₂ hM)
        have h2 := mem2reg_blockStep_sound A ext cfg ab onExit hSysFrame fn Mem2RegPlan.empty
          hValid (wpBlockTerm A .erased ext cfg fn ab post tailPost onExit) post tailPost
          b₁ vs₁ rs₁ hWf hAbs
        change (planFieldsRes A.logic fn.allocas Mem2RegPlan.empty ab rs₁ ∗ _) ⊢ _ at h2
        rw [hPfr, emp_sepConj] at h2
        exact Entails.trans h1 (Entails.trans h2
          (wpBlockTerm_unfold A .erased ext cfg fn ab post tailPost onExit b₁ vs₁))
  exact hAux hReach (regEnvWf_init Mem2RegPlan.empty)

private theorem leBytes64_of_8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    Arm64.leBytes64 (Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0) =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
  simp only [Arm64.leBytes64, AsmCore.leBytes64, Arm64.word64OfBytesLE, AsmCore.word64OfBytesLE,
    AsmCore.word32OfBytesLE, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp; rw [BitVec.getLsbD_append]; grind)

/-- Decompose a `8 * n`-byte list into `n` little-endian `u64` words. -/
public theorem exists_u64List_of_bytes :
    ∀ (n : Nat) (bs : List (BitVec 8)), bs.length = 8 * n →
      ∃ xs : List (BitVec 64), xs.length = n ∧ u64ListBytes xs = bs
  | 0, bs, h => by
      cases bs with
      | nil => exact ⟨[], rfl, rfl⟩
      | cons _ _ => simp at h
  | n + 1, bs, h => by
      match bs with
      | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
          have hRestLen : rest.length = 8 * n := by simp at h; omega
          obtain ⟨xs, hXsLen, hXsEq⟩ := exists_u64List_of_bytes n rest hRestLen
          refine ⟨Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 :: xs,
            by simp [hXsLen], ?_⟩
          rw [u64ListBytes_cons, leBytes64_of_8, hXsEq]; rfl
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
      | [_, _, _, _, _, _, _] =>
          simp at h; try omega

/-- Materialize `ptsToUninit base (8 * n)` into an arbitrary `n`-element `u64` list under any
    `ElimUninit` goal (such as `wpBlockTerm`, `wpOps`, `wpProgCallN`). -/
public theorem ptsToUninit_elim_u64List {base : BitVec 64} {n : Nat} {F Q : SepProp}
    [AtomSep.IPM.ElimUninit Q]
    (h : ∀ sc : List (BitVec 64), sc.length = n →
      (ptsTo base .full (u64ListBytes sc) ∗ F) ⊢ Q) :
    (ptsToUninit base (8 * n) ∗ F) ⊢ Q := by
  refine AtomSep.IPM.ElimModal.elim_modal (Q := Q)
    (P := ptsToUninit base (8 * n))
    (P' := ∃ₛ bs : List (BitVec 8), ⌜bs.length = 8 * n⌝ ∗ ptsTo base .full bs) ?_
  change (sepExists (fun bs : List (BitVec 8) => ⌜bs.length = 8 * n⌝ ∗ ptsTo base .full bs) ∗ F) ⊢ Q
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun bs => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hLen => ?_
  obtain ⟨sc, hScLen, hScEq⟩ := exists_u64List_of_bytes n bs hLen
  rw [← hScEq]
  exact h sc hScLen

/-! ## 2. Pure `BufReaches` Proof for Bidirectional Merge (`B70..B76`) -/

private theorem bv64_neg8_eq : (0xfffffffffffffff8#64 : BitVec 64) = -8#64 := by decide
private theorem bv64_allOnes_shl3 : (0xffffffffffffffff#64 : BitVec 64) <<< 3 = -8#64 := by decide

private theorem bv64_ofNat_mul8_sub8 {i : Nat} (hi : 1 ≤ i) :
    BitVec.ofNat 64 (8 * i) - 8#64 = BitVec.ofNat 64 (8 * (i - 1)) := by
  have hEq : 8 * i = 8 * (i - 1) + 8 := by omega
  rw [hEq, BitVec.ofNat_add]
  change BitVec.ofNat 64 (8 * (i - 1)) + 8#64 - 8#64 = BitVec.ofNat 64 (8 * (i - 1))
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, show (8#64 : BitVec 64) + -8#64 = 0#64 by decide,
    BitVec.add_zero]

private theorem bv64_add_mul8_sub8 (base : BitVec 64) {i : Nat} (hi : 1 ≤ i) :
    (base + BitVec.ofNat 64 (8 * i)) + 0xfffffffffffffff8#64 =
      base + BitVec.ofNat 64 (8 * (i - 1)) := by
  rw [bv64_neg8_eq, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, bv64_ofNat_mul8_sub8 hi]

private theorem bv64_add_mul8_add8 (base : BitVec 64) (i : Nat) :
    (base + BitVec.ofNat 64 (8 * i)) + 8#64 = base + BitVec.ofNat 64 (8 * (i + 1)) := by
  rw [BitVec.add_assoc, show 8 * (i + 1) = 8 * i + 8 by omega, BitVec.ofNat_add]

private theorem bv64_sub8_add8 (x : BitVec 64) : (x - 8#64) + 8#64 = x :=
  BitVec.sub_add_cancel x 8#64

private theorem bv64_add_sub_eq (a b c : BitVec 64) : a + (b - c) = a + b - c := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem bv64_add_mul8_sub8_eq (base : BitVec 64) {i : Nat} (hi : 1 ≤ i) :
    base + BitVec.ofNat 64 (8 * i) - 8#64 = base + BitVec.ofNat 64 (8 * (i - 1)) := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, bv64_ofNat_mul8_sub8 hi]

private theorem bv64_add_mul8_sub8_step_false (base : BitVec 64) {i : Nat} (c : Bool)
    (hi : c = false → 1 ≤ i) :
    (base + BitVec.ofNat 64 (8 * i) - 8#64) +
      ((if c then 0#64 else 0xffffffffffffffff#64) <<< 3) =
      base + BitVec.ofNat 64 (8 * (i - if c then 0 else 1)) - 8#64 := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, bv64_allOnes_shl3]
    have hi1 : 1 ≤ i := hi rfl
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-8#64) (-8#64),
      ← BitVec.add_assoc, BitVec.add_assoc base, ← BitVec.sub_eq_add_neg, ← BitVec.sub_eq_add_neg,
      bv64_ofNat_mul8_sub8 hi1]
  · simp

private theorem bv64_add_mul8_add_zext32_false (base : BitVec 64) (i : Nat) (c : Bool) :
    (base + BitVec.ofNat 64 (8 * i)) +
      (BitVec.zeroExtend 64 (if c then 0#32 else 1#32) <<< 3) =
      base + BitVec.ofNat 64 (8 * (i + if c then 0 else 1)) := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h8 : (BitVec.zeroExtend 64 (1#32) <<< 3) = 8#64 := by decide
    rw [h8]; exact bv64_add_mul8_add8 base i
  · simp

private theorem bv64_sub1_ofNat {n : Nat} (hn : 1 ≤ n) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  have hEq : n = (n - 1) + 1 := by omega
  rw [hEq, BitVec.ofNat_add]
  change BitVec.ofNat 64 (n - 1) + 1#64 - 1#64 = BitVec.ofNat 64 (n - 1)
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, show (1#64 : BitVec 64) + -1#64 = 0#64 by decide,
    BitVec.add_zero]

private theorem bv64_ult_of_noWrap (base : BitVec 64) {a b n : Nat}
    (ha : a ≤ n) (hb : b ≤ n) (hNoWrap : base.toNat + 8 * n < 2 ^ 64) :
    (base + BitVec.ofNat 64 (8 * a)).ult (base + BitVec.ofNat 64 (8 * b)) = decide (a < b) := by
  have hA : (base + BitVec.ofNat 64 (8 * a)).toNat = base.toNat + 8 * a := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hB : (base + BitVec.ofNat 64 (8 * b)).toNat = base.toNat + 8 * b := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  simp only [BitVec.ult, hA, hB]
  by_cases h : a < b <;> simp [h] <;> omega

/-- Helper: in `sc` of length `len` (`L = sc.take half`, `R = sc.drop half`), index `i < half`
    reads `L[i]` and index `half + j < len` reads `R[j]`. -/
private theorem sc_getElem_left {sc : List (BitVec 64)} {half i : Nat}
    (hHalf : half ≤ sc.length) (hi : i < half) :
    sc[i]'(by omega) = (sc.take half)[i]'(by simp [List.length_take]; omega) := by
  simp [List.getElem_take]

private theorem sc_getElem_right {sc : List (BitVec 64)} {half j : Nat}
    (hj : half + j < sc.length) :
    sc[half + j]'hj = (sc.drop half)[j]'(by simp [List.length_drop]; omega) := by
  simp [List.getElem_drop]

private theorem list_eq_of_take_drop_mid {α : Type} {xs ys : List α} {t : Nat}
    (hTake : xs.take t = ys.take t) (hDrop : xs.drop t = ys.drop t) :
    xs = ys := by
  rw [← List.take_append_drop t xs, ← List.take_append_drop t ys, hTake, hDrop]

private theorem list_eq_of_take_mid_drop {α : Type} {xs ys : List α} {h : Nat}
    (hLen : xs.length = ys.length) (hOdd : xs.length = 2 * h + 1)
    (hTake : xs.take h = ys.take h)
    (hMid : xs[h]'(by omega) = ys[h]'(by omega))
    (hDrop : xs.drop (h + 1) = ys.drop (h + 1)) :
    xs = ys := by
  have h1 := list_decompose xs h (by omega)
  have h2 := list_decompose ys h (by omega)
  rw [h1, hTake, hMid, hDrop, ← h2]

private theorem countP_take_le_length {α : Type} (p : α → Bool) (xs : List α) (k : Nat) :
    (xs.take k).countP p ≤ k := by
  calc (xs.take k).countP p ≤ (xs.take k).length := List.countP_le_length
    _ ≤ k := List.length_take_le k xs

private theorem countP_take_le_total {α : Type} (p : α → Bool) (xs : List α) (k : Nat) :
    (xs.take k).countP p ≤ xs.countP p := by
  have h := congrArg (List.countP p) (List.take_append_drop k xs)
  rw [List.countP_append] at h; omega

private theorem countP_take_ge {α : Type} (p : α → Bool) (xs : List α) (k : Nat) :
    xs.countP p - (xs.length - k) ≤ (xs.take k).countP p := by
  have hSplit := congrArg (List.countP p) (List.take_append_drop k xs)
  rw [List.countP_append] at hSplit
  have hDrop : (xs.drop k).countP p ≤ xs.length - k := by
    calc (xs.drop k).countP p ≤ (xs.drop k).length := List.countP_le_length
      _ = xs.length - k := List.length_drop
  omega

private theorem countP_take_succ {α : Type} (p : α → Bool) (xs : List α) {k : Nat} (hk : k < xs.length) :
    (xs.take (k + 1)).countP p = (xs.take k).countP p + if p xs[k] then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem hk, List.countP_append]
  simp [List.countP_cons]

private theorem small_b70_bimerge
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr scratchPtr : BitVec 64) (dst0 sc : List (BitVec 64))
    (hLenLo : 2 ≤ sc.length) (hLenHi : sc.length ≤ 32)
    (hDstLen : dst0.length = sc.length)
    (hScNoWrap : scratchPtr.toNat + 8 * sc.length < 2 ^ 64)
    (hL : SortedByKey BitVec.toNat (sc.take (sc.length / 2)))
    (hR : SortedByKey BitVec.toNat (sc.drop (sc.length / 2))) :
    let len := sc.length
    let half := len / 2
    let ys := (mergeTagged BitVec.toNat (sc.take half) (sc.drop half)).map Prod.snd
    BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
      (fun out m' => out = .ret [] [] ∧
        m' = [.init ptr .full (u64ListBytes ys), .init scratchPtr .full (u64ListBytes sc)])
      70
      [.int .w64 (scratchPtr + BitVec.ofNat 64 (8 * half)),
       .int .w64 scratchPtr,
       .int .w64 ptr,
       .int .w64 (BitVec.ofNat 64 len),
       .int .w64 (BitVec.ofNat 64 half)]
      []
      [.init ptr .full (u64ListBytes dst0), .init scratchPtr .full (u64ListBytes sc)] := by
  intro len half ys
  let L := sc.take half
  let R := sc.drop half
  let M := mergeTagged BitVec.toNat L R
  have hLLen : L.length = half := by simp [L, half, List.length_take]; omega
  have hRLen : R.length = len - half := by simp [R, half, len, List.length_drop]
  have hMLen : M.length = len := by
    rw [mergeTagged_length, hLLen, hRLen]; omega
  have hMCntL : M.countP (fun p => !p.1) = half := by
    rw [mergeTagged_countP_false, hLLen]
  have hMCntR : M.countP (fun p => p.1) = len - half := by
    rw [mergeTagged_countP_true, hRLen]
  have hBound : 8 * len ≤ 2 ^ 64 := by omega
  have hShlLen : BitVec.ofNat 64 len <<< 3 = BitVec.ofNat 64 (8 * len) :=
    bv64_ofNat_shl3 (by omega)
  -- Step B70 -> B71
  buf_enter; buf_pure 8; buf_br
  -- Loop invariant at B71 indexed by remaining count `rem = half - t` (1 ≤ rem ≤ half)
  let Inv : Nat → List Val → RegEnv → BufMem → Prop := fun rem vs rs m =>
    ∃ (t : Nat) (dst : List (BitVec 64)),
      t < half ∧ rem = half - t ∧
      dst.length = len ∧
      dst.take t = (M.take t).map Prod.snd ∧
      dst.drop (len - t) = (M.drop (len - t)).map Prod.snd ∧
      rs = [] ∧
      m = [.init ptr .full (u64ListBytes dst), .init scratchPtr .full (u64ListBytes sc)] ∧
      let iL := (M.take t).countP (fun p => !p.1)
      let iR := (M.take t).countP (fun p => p.1)
      let jL := (M.take (len - t)).countP (fun p => !p.1)
      let jR := (M.take (len - t)).countP (fun p => p.1)
      vs = [
        .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (half + iR))),
        .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (half + jR)) - 8#64),
        .int .w64 (ptr + BitVec.ofNat 64 (8 * (len - t)) - 8#64),
        .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * jL) - 8#64),
        .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * iL)),
        .int .w64 (ptr + BitVec.ofNat 64 (8 * t)),
        .int .w64 (BitVec.ofNat 64 len),
        .int .w64 (BitVec.ofNat 64 rem)]
  have hLoop : ∀ rem vs rs m, Inv rem vs rs m →
      BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
        (fun out m' => out = .ret [] [] ∧
          m' = [.init ptr .full (u64ListBytes ys), .init scratchPtr .full (u64ListBytes sc)])
        71 vs rs m := by
    refine BufReaches.loop_nat 71 Inv _ ?_
    intro rem vs rs m ih ⟨t, dst, ht, hRem, hDstL, hTakeT, hDropT, hRs, hM, hVs⟩
    subst hRs hM hVs
    let iL := (M.take t).countP (fun p => !p.1)
    let iR := (M.take t).countP (fun p => p.1)
    let jL := (M.take (len - t)).countP (fun p => !p.1)
    let jR := (M.take (len - t)).countP (fun p => p.1)
    have hiL_lt : iL < L.length := by
      have := countP_take_le_length (fun p : Bool × BitVec 64 => !p.1) M t; omega
    have hiR_lt : iR < R.length := by
      have := countP_take_le_length (fun p : Bool × BitVec 64 => p.1) M t; omega
    have hjL_pos : 0 < jL := by
      have := countP_take_ge (fun p : Bool × BitVec 64 => !p.1) M (len - t)
      omega
    have hjR_pos : 0 < jR := by
      have := countP_take_ge (fun p : Bool × BitVec 64 => p.1) M (len - t)
      omega
    have hjL_le : jL ≤ half := by
      have := countP_take_le_total (fun p : Bool × BitVec 64 => !p.1) M (len - t); omega
    have hjR_le : jR ≤ len - half := by
      have := countP_take_le_total (fun p : Bool × BitVec 64 => p.1) M (len - t); omega
    -- Step B71: 4 loads + 2 stores + pure ops (generalize loaded words so pure DAG stays tiny)
    let vRF : BitVec 64 := sc[half + iR]'(by omega)
    let vLF : BitVec 64 := sc[iL]'(by omega)
    let vRB : BitVec 64 := sc[half + jR - 1]'(by omega)
    let vLB : BitVec 64 := sc[jL - 1]'(by omega)
    have hvRF : (BufCell.init scratchPtr .full (u64ListBytes sc)).read
        (scratchPtr + BitVec.ofNat 64 (8 * (half + iR))) .w64 = some (.int .w64 vRF) :=
      bufCell_read_u64List_addr scratchPtr _ .full sc rfl (by omega) hBound
    have hvLF : (BufCell.init scratchPtr .full (u64ListBytes sc)).read
        (scratchPtr + BitVec.ofNat 64 (8 * iL)) .w64 = some (.int .w64 vLF) :=
      bufCell_read_u64List_addr scratchPtr _ .full sc rfl (by omega) hBound
    have hvRB : (BufCell.init scratchPtr .full (u64ListBytes sc)).read
        (scratchPtr + BitVec.ofNat 64 (8 * (half + jR)) - 8#64) .w64 = some (.int .w64 vRB) :=
      bufCell_read_u64List_addr scratchPtr _ .full sc
        (bv64_add_mul8_sub8_eq scratchPtr (by omega)) (by omega) hBound
    have hvLB : (BufCell.init scratchPtr .full (u64ListBytes sc)).read
        (scratchPtr + BitVec.ofNat 64 (8 * jL) - 8#64) .w64 = some (.int .w64 vLB) :=
      bufCell_read_u64List_addr scratchPtr _ .full sc
        (bv64_add_mul8_sub8_eq scratchPtr (by omega)) (by omega) hBound
    buf_enter
    buf_load 1; · exact hvRF
    buf_load 1; · exact hvLF
    buf_load 1; · exact hvRB
    buf_load 1; · exact hvLB
    buf_pure 6; buf_pure 3
    buf_store 0
    · exact bufCell_write_u64List_addr ptr _ dst _ rfl (by omega) (by omega)
    buf_pure 8; buf_pure 8; buf_pure 8; buf_pure 8
    buf_store 0
    · exact bufCell_write_u64List_addr ptr _ _ _
        (bv64_add_mul8_sub8_eq ptr (by omega))
        (by simp [List.length_set]; omega) (by simp [List.length_set]; omega)
    buf_pure 2
    -- Forward and backward merge step equalities from `DriftsortPure`
    have hFwd :
        M[t]'(by omega) =
          (if (R[iR]'hiR_lt).toNat < (L[iL]'hiL_lt).toNat then (true, R[iR]'hiR_lt)
            else (false, L[iL]'hiL_lt)) ∧
        (M.take (t + 1)).countP (fun p => !p.1) =
          iL + (if (R[iR]'hiR_lt).toNat < (L[iL]'hiL_lt).toNat then 0 else 1) ∧
        (M.take (t + 1)).countP (fun p => p.1) =
          iR + (if (R[iR]'hiR_lt).toNat < (L[iL]'hiL_lt).toNat then 1 else 0) :=
      mergeTagged_fwd_step (key := BitVec.toNat) L R t hiL_lt hiR_lt
    have hBwd :
        M[len - t - 1]'(by omega) =
          (if (R[jR - 1]'(by omega)).toNat < (L[jL - 1]'(by omega)).toNat
            then (false, L[jL - 1]'(by omega)) else (true, R[jR - 1]'(by omega))) ∧
        (M.take (len - t - 1)).countP (fun p => !p.1) =
          jL - (if (R[jR - 1]'(by omega)).toNat < (L[jL - 1]'(by omega)).toNat then 1 else 0) ∧
        (M.take (len - t - 1)).countP (fun p => p.1) =
          jR - (if (R[jR - 1]'(by omega)).toNat < (L[jL - 1]'(by omega)).toNat then 0 else 1) :=
      mergeTagged_bwd_step (key := BitVec.toNat) hL hR (len - t)
        (by rw [hLLen, hRLen]; omega) hjL_pos hjR_pos
    have hScRF : vRF = R[iR]'hiR_lt := sc_getElem_right (by omega)
    have hScLF : vLF = L[iL]'hiL_lt := sc_getElem_left (by omega) (by omega)
    have hScRB : vRB = R[jR - 1]'(by omega) := by
      dsimp only [vRB]
      have hIdx : half + jR - 1 = half + (jR - 1) := by omega
      simp only [hIdx]; exact sc_getElem_right (by omega)
    have hScLB : vLB = L[jL - 1]'(by omega) := sc_getElem_left (by omega) (by omega)
    have hFwdCmp : vRF.ult vLF = decide ((R[iR]'hiR_lt).toNat < (L[iL]'hiL_lt).toNat) := by
      simp [hScRF, hScLF, BitVec.ult]
    have hFwdCmpLe : vLF.ule vRF = decide (¬ (R[iR]'hiR_lt).toNat < (L[iL]'hiL_lt).toNat) := by
      simp only [hScRF, hScLF, BitVec.ule]
      by_cases h : (R[iR]'hiR_lt).toNat < (L[iL]'hiL_lt).toNat <;> simp [h] <;> omega
    have hBwdCmpLt : vRB.ult vLB = decide ((R[jR - 1]'(by omega)).toNat < (L[jL - 1]'(by omega)).toNat) := by
      simp [hScRB, hScLB, BitVec.ult]
    have hBwdCmpLe : vLB.ule vRB = decide (¬ (R[jR - 1]'(by omega)).toNat < (L[jL - 1]'(by omega)).toNat) := by
      simp only [hScRB, hScLB, BitVec.ule]
      by_cases h : (R[jR - 1]'(by omega)).toNat < (L[jL - 1]'(by omega)).toNat <;> simp [h] <;> omega
    have hFwdVal : (if vRF.ult vLF = true then vRF else vLF) = (M[t]'(by omega)).2 := by
      rw [hFwd.1, hFwdCmp, hScRF, hScLF]
      by_cases h : (R[iR]'hiR_lt).toNat < (L[iL]'hiL_lt).toNat <;> simp [h]
    have hBwdVal : (if vLB.ult vRB = true then vRB else vLB) = (M[len - t - 1]'(by omega)).2 := by
      rw [hBwd.1, hScRB, hScLB]
      simp only [BitVec.ult]
      by_cases hLt : (R[jR - 1]'(by omega)).toNat < (L[jL - 1]'(by omega)).toNat
      · have hNot : ¬ (L[jL - 1]'(by omega)).toNat < (R[jR - 1]'(by omega)).toNat := by omega
        simp [hLt, hNot]
      · by_cases hGt : (L[jL - 1]'(by omega)).toNat < (R[jR - 1]'(by omega)).toNat
        · simp [hLt, hGt]
        · have hEq : R[jR - 1]'(by omega) = L[jL - 1]'(by omega) :=
            BitVec.eq_of_toNat_eq (by omega)
          simp [hEq]
    -- New `dst'` satisfies `take (t+1)` and `drop (len - (t+1))`
    let dst' := (dst.set t (if vRF.ult vLF = true then vRF else vLF)).set
      (len - t - 1) (if vLB.ult vRB = true then vRB else vLB)
    have hDst'Len : dst'.length = len := by simp [dst', hDstL]
    have hTakeNext : dst'.take (t + 1) = (M.take (t + 1)).map Prod.snd := by
      dsimp only [dst']
      rw [drift_list_take_set_ge _ (len - t - 1) (t + 1) _ (by omega)]
      rw [drift_list_take_set_eq_append _ t _ (by omega), hTakeT, hFwdVal]
      rw [List.take_succ_eq_append_getElem (by omega), List.map_append]; rfl
    have hDropNext : dst'.drop (len - (t + 1)) = (M.drop (len - (t + 1))).map Prod.snd := by
      dsimp only [dst']
      have hIdx : len - (t + 1) = len - t - 1 := by omega
      rw [hIdx, drift_list_drop_set_eq_cons _ _ _ (by simp [hDstL]; omega)]
      have hIdx1 : len - t - 1 + 1 = len - t := by omega
      rw [hIdx1, drift_list_drop_set_lt _ t (len - t) _ (by omega), hDropT, hBwdVal]
      have hDropM : M.drop (len - t - 1) = M[len - t - 1]'(by omega) :: M.drop (len - t) := by
        simpa [hIdx1] using List.drop_eq_getElem_cons (l := M) (i := len - t - 1) (by omega)
      rw [hDropM, List.map_cons]
    -- Updated pointer arithmetic
    have hrFwdNext : scratchPtr + BitVec.ofNat 64 (8 * (half + iR)) +
        BitVec.zeroExtend 64 (if vLF.ule vRF = true then 0#32 else 1#32) <<< 3 =
        scratchPtr + BitVec.ofNat 64 (8 * (half + (M.take (t + 1)).countP (fun p => p.1))) := by
      rw [bv64_add_mul8_add_zext32_false, hFwd.2.2, hFwdCmpLe]
      congr 1; congr 1
      by_cases h : (R[iR]'hiR_lt).toNat < (L[iL]'hiL_lt).toNat <;> simp [h] <;> omega
    have hlFwdNext : scratchPtr + BitVec.ofNat 64 (8 * iL) +
        BitVec.zeroExtend 64 (if vRF.ult vLF = true then 0#32 else 1#32) <<< 3 =
        scratchPtr + BitVec.ofNat 64 (8 * (M.take (t + 1)).countP (fun p => !p.1)) := by
      rw [bv64_add_mul8_add_zext32_false, hFwd.2.1, hFwdCmp]
      congr 1; congr 1
      by_cases h : (R[iR]'hiR_lt).toNat < (L[iL]'hiL_lt).toNat <;> simp [h]
    have hrBwdNext : scratchPtr + BitVec.ofNat 64 (8 * (half + jR)) - 8#64 +
        (if vRB.ult vLB = true then 0#64 else 0xffffffffffffffff#64) <<< 3 =
        scratchPtr + BitVec.ofNat 64 (8 * (half + (M.take (len - (t + 1))).countP (fun p => p.1))) - 8#64 := by
      rw [bv64_add_mul8_sub8_step_false _ _ (by intro _; omega)]
      have hEq : len - (t + 1) = len - t - 1 := by omega
      rw [hEq, hBwd.2.2, hBwdCmpLt]
      congr 1; congr 1; congr 1
      by_cases h : (R[jR - 1]'(by omega)).toNat < (L[jL - 1]'(by omega)).toNat <;>
        simp [h] <;> omega
    have hlBwdNext : scratchPtr + BitVec.ofNat 64 (8 * jL) - 8#64 +
        (if vLB.ule vRB = true then 0#64 else 0xffffffffffffffff#64) <<< 3 =
        scratchPtr + BitVec.ofNat 64 (8 * (M.take (len - (t + 1))).countP (fun p => !p.1)) - 8#64 := by
      rw [bv64_add_mul8_sub8_step_false _ _ (by intro _; omega)]
      have hEq : len - (t + 1) = len - t - 1 := by omega
      rw [hEq, hBwd.2.1, hBwdCmpLe]
      congr 1; congr 1; congr 1
      by_cases h : (R[jR - 1]'(by omega)).toNat < (L[jL - 1]'(by omega)).toNat <;>
        simp [h] <;> omega
    have hDstFwdNext : ptr + BitVec.ofNat 64 (8 * t) + 8#64 = ptr + BitVec.ofNat 64 (8 * (t + 1)) :=
      bv64_add_mul8_add8 ptr t
    have hDstBwdNext : ptr + BitVec.ofNat 64 (8 * (len - t)) - 8#64 + 0xfffffffffffffff8#64 =
        ptr + BitVec.ofNat 64 (8 * (len - (t + 1))) - 8#64 := by
      have hEq := bv64_add_mul8_sub8_step_false ptr (i := len - t) false (by intro _; omega)
      simp only [Bool.false_eq_true, ↓reduceIte, bv64_allOnes_shl3, ← bv64_neg8_eq] at hEq
      simpa [show len - t - 1 = len - (t + 1) by omega] using hEq
    -- Branch on `rem != 1`
    buf_branch
    · -- Loop continues (`rem ≠ 1`, i.e., `t + 1 < half`)
      rename_i hCond
      have hRemGt1 : 1 < rem := by
        cases hRem1 : (rem == 1)
        · simp at hRem1; omega
        · simp at hRem1; subst hRem1; simp at hCond
      refine ih (rem - 1) (by omega) _ [] _
        ⟨t + 1, dst', by omega, by omega, hDst'Len, hTakeNext, hDropNext, rfl, rfl, ?_⟩
      rw [hrFwdNext, hrBwdNext, hDstBwdNext, hlBwdNext, hlFwdNext, hDstFwdNext,
        bv64_sub1_ofNat (by omega)]
    · -- Loop exits (`rem = 1`, i.e., `t + 1 = half`) -> B72
      rename_i hCond
      have hRemEq1 : rem = 1 := by
        have hEq : BitVec.ofNat 64 rem = 1#64 := by simpa [bne_iff_ne] using hCond
        have hNat := congrArg BitVec.toNat hEq
        simp only [BitVec.toNat_ofNat] at hNat; omega
      have htHalf : t + 1 = half := by omega
      rw [htHalf] at hTakeNext hDropNext hrFwdNext hlFwdNext hrBwdNext hlBwdNext hDstFwdNext
      let fL := (M.take half).countP (fun p => !p.1)
      let fR := (M.take half).countP (fun p => p.1)
      let bL := (M.take (len - half)).countP (fun p => !p.1)
      let bR := (M.take (len - half)).countP (fun p => p.1)
      rw [hrFwdNext, hlFwdNext, hrBwdNext, hlBwdNext, hDstFwdNext]
      -- B72: checks `len &&& 1 == 0`
      buf_enter; buf_pure 6
      buf_branch
      · -- Even case: `len = 2 * half` -> B74
        rename_i hCond_1
        have hEven : len = 2 * half := by
          have hBit : (BitVec.ofNat 64 len &&& 1#64) = 0#64 := by simpa using hCond_1
          have hNat := congrArg BitVec.toNat hBit
          simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at hNat
          rw [Nat.mod_eq_of_lt (by omega), show 1 % 2 ^ 64 = 1 by decide,
            show 0 % 2 ^ 64 = 0 by decide, Nat.and_one_is_mod] at hNat
          omega
        have hLenSub : len - half = half := by omega
        have hDstEq : dst' = ys :=
          list_eq_of_take_drop_mid
            (by rw [hTakeNext, List.map_take])
            (by rw [hLenSub] at hDropNext; rw [hDropNext, List.map_drop])
        -- B74: `fL == bL`
        buf_enter; buf_pure 1
        buf_branch
        · rename_i hCond_2; exfalso; simp [hLenSub] at hCond_2
        · -- B75: `fR == bR`
          buf_enter; buf_pure 3
          buf_branch
          · rename_i hCond_3; exfalso; simp [hLenSub] at hCond_3
          · buf_enter; buf_ret
            exact ⟨rfl, by simp [dst', hDstEq]⟩
      · -- Odd case: `len = 2 * half + 1` -> B73
        rename_i hCond_1
        have hOdd : len = 2 * half + 1 := by
          have hBit : (BitVec.ofNat 64 len &&& 1#64) ≠ 0#64 := by simpa using hCond_1
          have hNat : (BitVec.ofNat 64 len &&& 1#64).toNat ≠ 0 := by
            intro h0; exact hBit (BitVec.eq_of_toNat_eq (by simpa using h0))
          simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at hNat
          rw [Nat.mod_eq_of_lt (by omega), show 1 % 2 ^ 64 = 1 by decide,
            Nat.and_one_is_mod] at hNat
          omega
        have hLenSub : len - half = half + 1 := by omega
        have hBiOdd :
            (fL < bL ∧ bL = fL + 1 ∧ bR = fR ∧
              ∃ (hiL : fL < L.length), (M[half]'(by omega)).2 = L[fL]'hiL) ∨
            (fL = bL ∧ bR = fR + 1 ∧
              ∃ (hiR : fR < R.length), (M[half]'(by omega)).2 = R[fR]'hiR) := by
          dsimp only [fL, fR, bL, bR]
          rw [hLenSub]
          exact mergeTagged_biMerge_odd (key := BitVec.toNat) hL hR half (by rw [hLLen, hRLen]; omega)
        have hFL_le : fL ≤ half := by
          have := countP_take_le_total (fun p : Bool × BitVec 64 => !p.1) M half; omega
        have hBL_le : bL ≤ half := by
          have := countP_take_le_total (fun p : Bool × BitVec 64 => !p.1) M (len - half); omega
        have hUltEq : (scratchPtr + BitVec.ofNat 64 (8 * fL)).ult
            (scratchPtr + BitVec.ofNat 64 (8 * bL)) = decide (fL < bL) :=
          bv64_ult_of_noWrap scratchPtr (n := len) (by omega) (by omega) hScNoWrap
        -- Step B73
        buf_enter
        buf_pure 8; buf_pure 4
        -- Which side holds the middle element?
        have hReadMid :
            (BufCell.init scratchPtr .full (u64ListBytes sc)).read
              (if (scratchPtr + BitVec.ofNat 64 (8 * fL)).ult
                  (scratchPtr + BitVec.ofNat 64 (8 * bL)) = true
                then scratchPtr + BitVec.ofNat 64 (8 * fL)
                else scratchPtr + BitVec.ofNat 64 (8 * (half + fR))) .w64 =
            some (.int .w64 (M[half]'(by omega)).2) := by
          rw [hUltEq]
          rcases hBiOdd with ⟨hLt, _, _, hiL, hEqM⟩ | ⟨hEqFL, _, hiR, hEqM⟩
          · simp only [decide_eq_true hLt, ↓reduceIte]
            rw [bufCell_read_u64List_addr scratchPtr _ .full sc rfl (by omega) hBound]
            exact congrArg (fun v => some (Val.int .w64 v))
              (by rw [sc_getElem_left (half := half) (by omega) (by rw [← hLLen]; exact hiL)]; exact hEqM.symm)
          · have hNotLt : ¬ fL < bL := by omega
            simp only [decide_eq_false hNotLt, Bool.false_eq_true, ↓reduceIte]
            rw [bufCell_read_u64List_addr scratchPtr _ .full sc rfl (by omega) hBound]
            exact congrArg (fun v => some (Val.int .w64 v))
              (by rw [sc_getElem_right (by omega)]; exact hEqM.symm)
        buf_load 1; · exact hReadMid
        buf_pure 8
        buf_store 0
        · exact bufCell_write_u64List_addr ptr _ dst' _ rfl (by omega) (by omega)
        buf_br
        have hDstEq : dst'.set half (M[half]'(by omega)).2 = ys := by
          refine list_eq_of_take_mid_drop
            (by rw [List.length_set, hDst'Len]; dsimp only [ys]; rw [List.length_map]; exact hMLen.symm)
            (by rw [List.length_set, hDst'Len]; exact hOdd)
            (by rw [drift_list_take_set_ge _ half half _ (Nat.le_refl _), hTakeNext, List.map_take])
            (by simp only [List.getElem_set_self, ys, List.getElem_map]; rfl)
            (by rw [drift_list_drop_set_lt _ half (half + 1) _ (by omega), ← hLenSub, hDropNext,
                  List.map_drop])
        -- B74..B76 checks pass in both cases of `hBiOdd`
        have hUleFL : (scratchPtr + BitVec.ofNat 64 (8 * bL)).ule
            (scratchPtr + BitVec.ofNat 64 (8 * fL)) = decide (bL ≤ fL) := by
          have hA : (scratchPtr + BitVec.ofNat 64 (8 * bL)).toNat = scratchPtr.toNat + 8 * bL := by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hB : (scratchPtr + BitVec.ofNat 64 (8 * fL)).toNat = scratchPtr.toNat + 8 * fL := by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          simp only [BitVec.ule, hA, hB]
          by_cases h : bL ≤ fL <;> simp [h] <;> omega
        have hBothEq :
            scratchPtr + BitVec.ofNat 64 (8 * fL) +
              BitVec.zeroExtend 64
                (if (scratchPtr + BitVec.ofNat 64 (8 * bL)).ule
                    (scratchPtr + BitVec.ofNat 64 (8 * fL)) = true then 0#32 else 1#32) <<< 3 =
              scratchPtr + BitVec.ofNat 64 (8 * bL) ∧
            scratchPtr + BitVec.ofNat 64 (8 * (half + fR)) +
              BitVec.zeroExtend 64
                (if (scratchPtr + BitVec.ofNat 64 (8 * fL)).ult
                    (scratchPtr + BitVec.ofNat 64 (8 * bL)) = true then 0#32 else 1#32) <<< 3 =
              scratchPtr + BitVec.ofNat 64 (8 * (half + bR)) := by
          rw [hUleFL, hUltEq]
          rcases hBiOdd with ⟨hLt, hBLeq, hBReq, _, _⟩ | ⟨hEqFL, hBReq, _, _⟩
          · have hNotLe : ¬ bL ≤ fL := by omega
            simp only [decide_eq_false hNotLe, decide_eq_true hLt, bv64_add_mul8_add_zext32_false]
            exact ⟨by simp [hBLeq], by simp [hBReq]⟩
          · have hLe : bL ≤ fL := by omega
            have hNotLt : ¬ fL < bL := by omega
            simp only [decide_eq_true hLe, decide_eq_false hNotLt, bv64_add_mul8_add_zext32_false]
            exact ⟨by simp [hEqFL], by simp [hBReq, Nat.add_assoc]⟩
        rw [show scratchPtr + BitVec.ofNat 64 (8 * fL) +
              BitVec.zeroExtend 64
                (if (scratchPtr + BitVec.ofNat 64 (8 * bL)).ule
                    (scratchPtr + BitVec.ofNat 64 (8 * fL)) = true then 0#32 else 1#32) <<< 3 =
              scratchPtr + BitVec.ofNat 64 (8 * bL) from hBothEq.1,
            show scratchPtr + BitVec.ofNat 64 (8 * (half + fR)) +
              BitVec.zeroExtend 64
                (if (scratchPtr + BitVec.ofNat 64 (8 * fL)).ult
                    (scratchPtr + BitVec.ofNat 64 (8 * bL)) = true then 0#32 else 1#32) <<< 3 =
              scratchPtr + BitVec.ofNat 64 (8 * (half + bR)) from hBothEq.2]
        buf_enter; buf_pure 1
        buf_branch
        · rename_i hCond_2; exfalso; simp [bL] at hCond_2
        · buf_enter; buf_pure 3
          buf_branch
          · rename_i hCond_3; exfalso; simp [bR] at hCond_3
          · buf_enter; buf_ret
            exact ⟨rfl, by simp [dst', hDstEq]⟩
  -- Enter loop with `t = 0`, `rem = half`
  have hTakeAll : M.take len = M := List.take_of_length_le (by omega)
  refine hLoop half _ [] _ ⟨0, dst0, by omega, by omega, hDstLen, by simp,
    by rw [Nat.sub_zero, List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]; rfl,
    rfl, rfl, ?_⟩
  simp only [Nat.sub_zero, List.take_zero, List.countP_nil, Nat.add_zero, Nat.mul_zero,
    BitVec.add_zero, hTakeAll, hMCntL, hMCntR, hShlLen,
    show half + (len - half) = len by omega, bv64_add_sub_eq]

/-! ## 3. Pure Insertion-Sort Hole Invariant & `B50..B69` Proofs -/

/-- Pure hole-shifting invariant for inserting `v` into sorted `base` (length `k`, sitting at
    `sc[off .. off + k)`) at hole index `j` (`1 ≤ j ≤ k`), knowing `v < base[i]` for `j - 1 ≤ i < k`. -/
private structure InsertHoleInv (sc base : List (BitVec 64)) (off k j : Nat) (v : BitVec 64) : Prop where
  hBound : off + k < sc.length
  hBaseLen : base.length = k
  hj1 : 1 ≤ j
  hjk : j ≤ k
  hPre : ∀ i (hi : i < j), sc[off + i]'(by omega) = base[i]'(by omega)
  hSuf : ∀ i (hi : j < i) (hik : i ≤ k), sc[off + i]'(by omega) = base[i - 1]'(by omega)
  hGt : ∀ i (_hi : j - 1 ≤ i) (hik : i < k), v.toNat < (base[i]'(by omega)).toNat

private theorem insertHoleInv_start {sc : List (BitVec 64)} {off k : Nat} {v : BitVec 64}
    (hk1 : 1 ≤ k) (hBound : off + k < sc.length)
    (hvLt : v.toNat < (sc[off + (k - 1)]'(by omega)).toNat) :
    let base := (sc.drop off).take k
    InsertHoleInv (sc.set (off + k) v) base off k k v := by
  intro base
  have hBaseLen : base.length = k := by simp [base, List.length_take, List.length_drop]; omega
  refine ⟨by simp [List.length_set]; omega, hBaseLen, hk1, Nat.le_refl _, ?_, ?_, ?_⟩
  · intro i hi
    rw [List.getElem_set_ne (by omega)]
    simp [base, List.getElem_take, List.getElem_drop]
  · intro i hi hik; omega
  · intro i hi hik
    have hiEq : i = k - 1 := by omega
    subst hiEq
    simpa [base, List.getElem_take, List.getElem_drop] using hvLt

private theorem insertHoleInv_shift {sc base : List (BitVec 64)} {off k j : Nat} {v : BitVec 64}
    (hInv : InsertHoleInv sc base off k j v) :
    let sc' := sc.set (off + j) (base[j - 1]'(by have := hInv.hBaseLen; have := hInv.hj1; have := hInv.hjk; omega))
    sc'.length = sc.length ∧
    (∀ i (hi : i < sc.length), i < off ∨ off + k < i → sc'[i]'(by simp [sc']; omega) = sc[i]'hi) ∧
    (∀ i (hi : i < j - 1),
      sc'[off + i]'(by have := hInv.hBound; have := hInv.hjk; simp [sc']; omega) =
      base[i]'(by have := hInv.hBaseLen; have := hInv.hjk; omega)) ∧
    (∀ i (hi : j - 1 < i) (hik : i ≤ k),
      sc'[off + i]'(by have := hInv.hBound; have := hInv.hjk; simp [sc']; omega) =
      base[i - 1]'(by have := hInv.hBaseLen; omega)) := by
  obtain ⟨hB, hBL, hj1, hjk, hPre, hSuf, _⟩ := hInv
  intro sc'
  refine ⟨by simp [sc'], ?_, ?_, ?_⟩
  · intro i hi hOut; dsimp only [sc']; rw [List.getElem_set_ne (by omega)]
  · intro i hi; dsimp only [sc']; rw [List.getElem_set_ne (by omega)]; exact hPre i (by omega)
  · intro i hi hik
    dsimp only [sc']
    by_cases hij : i = j
    · subst hij; rw [List.getElem_set_self]
    · rw [List.getElem_set_ne (by omega)]; exact hSuf i (by omega) hik

private theorem insertHoleInv_finish {sc base : List (BitVec 64)} {off k m : Nat} {v : BitVec 64}
    (hB : off + k < sc.length) (hBL : base.length = k) (hm : m ≤ k)
    (hPre : ∀ i (hi : i < m), sc[off + i]'(by omega) = base[i]'(by omega))
    (hSuf : ∀ i (hi : m < i) (hik : i ≤ k), sc[off + i]'(by omega) = base[i - 1]'(by omega)) :
    let sc' := sc.set (off + m) v
    ((sc'.drop off).take (k + 1) = base.take m ++ v :: base.drop m) ∧
    (sc'.take off = sc.take off) ∧
    (sc'.drop (off + k + 1) = sc.drop (off + k + 1)) := by
  intro sc'
  have hSc'Len : sc'.length = sc.length := List.length_set
  refine ⟨?_, ?_, ?_⟩
  · apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, hSc'Len, List.length_append, List.length_cons]
      omega
    · intro i h1 h2
      have hiLt : i < k + 1 := by simp only [List.length_take, List.length_drop, hSc'Len] at h1; omega
      simp only [List.getElem_take, List.getElem_drop]
      by_cases hLt : i < m
      · have hL : sc'[off + i]'(by omega) = base[i]'(by omega) := by
          dsimp only [sc']; rw [List.getElem_set_ne (by omega)]; exact hPre i hLt
        rw [hL, List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
      · by_cases hEq : i = m
        · subst hEq
          have hL : sc'[off + i]'(by omega) = v := by dsimp only [sc']; simp
          have hTakeL : (base.take i).length = i := by simp [List.length_take, hBL]; omega
          rw [hL, List.getElem_append_right (by omega)]
          simp [hTakeL]
        · have hL : sc'[off + i]'(by omega) = base[i - 1]'(by omega) := by
            dsimp only [sc']; rw [List.getElem_set_ne (by omega)]; exact hSuf i (by omega) (by omega)
          have hTakeL : (base.take m).length = m := by simp [List.length_take, hBL]; omega
          rw [hL, List.getElem_append_right (by omega)]
          have hSub : i - (base.take m).length = (i - m - 1) + 1 := by omega
          simp only [hSub, List.getElem_cons_succ, List.getElem_drop]
          congr 1; omega
  · exact drift_list_take_set_ge sc (off + m) off v (by omega)
  · exact drift_list_drop_set_lt sc (off + m) (off + k + 1) v (by omega)

private theorem list_drop_take_set_snoc {sc : List (BitVec 64)} {off k : Nat} {v : BitVec 64}
    (hB : off + k < sc.length) :
    let sc' := sc.set (off + k) v
    ((sc'.drop off).take (k + 1) = (sc.drop off).take k ++ [v]) ∧
    (sc'.take off = sc.take off) ∧
    (sc'.drop (off + k + 1) = sc.drop (off + k + 1)) := by
  intro sc'
  have h := insertHoleInv_finish (sc := sc) (base := (sc.drop off).take k) (off := off)
    (k := k) (m := k) (v := v) hB (by simp [List.length_take, List.length_drop]; omega)
    (Nat.le_refl _)
    (fun i hi => by simp [List.getElem_take, List.getElem_drop])
    (fun i hi hik => by omega)
  have hBaseLen : ((sc.drop off).take k).length = k := by
    simp [List.length_take, List.length_drop]; omega
  rw [List.take_of_length_le (l := (sc.drop off).take k) (Nat.le_of_eq hBaseLen),
      List.drop_of_length_le (l := (sc.drop off).take k) (Nat.le_of_eq hBaseLen)] at h
  exact h

private theorem bv64_8_sub_mul8_sub8 {j : Nat} (hj : 1 ≤ j) :
    (8#64 - BitVec.ofNat 64 (8 * j)) + 8#64 = 8#64 - BitVec.ofNat 64 (8 * (j - 1)) := by
  have hEq : 8 * j = 8 * (j - 1) + 8 := by omega
  rw [hEq, BitVec.ofNat_add]
  change (8#64 - (BitVec.ofNat 64 (8 * (j - 1)) + 8#64)) + 8#64 = 8#64 - BitVec.ofNat 64 (8 * (j - 1))
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc,
    BitVec.sub_add_cancel]

private theorem bv64_8_sub_mul8_sub_8 (k : Nat) :
    (8#64 - BitVec.ofNat 64 (8 * k)) - 8#64 = 8#64 - BitVec.ofNat 64 (8 * (k + 1)) := by
  have hEq : 8 * (k + 1) = 8 * k + 8 := by omega
  rw [hEq, BitVec.ofNat_add]
  change (8#64 - BitVec.ofNat 64 (8 * k)) - 8#64 = 8#64 - (BitVec.ofNat 64 (8 * k) + 8#64)
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_add,
    BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem bv64_add_sub16 (base : BitVec 64) {i : Nat} (hi : 2 ≤ i) :
    (base + BitVec.ofNat 64 (8 * i)) + 0xfffffffffffffff0#64 =
      base + BitVec.ofNat 64 (8 * (i - 2)) := by
  have hNeg16 : (0xfffffffffffffff0#64 : BitVec 64) = -16#64 := by decide
  have hEq : 8 * i = 8 * (i - 2) + 16 := by omega
  rw [hNeg16, BitVec.add_assoc, hEq, BitVec.ofNat_add]
  change base + (BitVec.ofNat 64 (8 * (i - 2)) + 16#64 + -16#64) = _
  rw [BitVec.add_assoc, show (16#64 : BitVec 64) + -16#64 = 0#64 by decide, BitVec.add_zero]

private theorem bv64_ofNat_add1 (k : Nat) :
    BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.ofNat_add]

private theorem bv64_ofNat_mul8_add8 (k : Nat) :
    BitVec.ofNat 64 (8 * k) + 8#64 = BitVec.ofNat 64 (8 * (k + 1)) := by
  rw [show 8 * (k + 1) = 8 * k + 8 by omega, BitVec.ofNat_add]

/-- Right-half insertion sort (`B60..B69`) followed by bidirectional merge (`B70..B76`). -/
private theorem small_b60_insort_right
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr scratchPtr : BitVec 64) (xs sc0 : List (BitVec 64)) (initS : Nat)
    (hLenLo : 2 ≤ xs.length) (hLenHi : xs.length ≤ 32)
    (hScLen : sc0.length = xs.length)
    (hScNoWrap : scratchPtr.toNat + 8 * xs.length < 2 ^ 64)
    (hInitPos : 1 ≤ initS) (hInitLe : initS ≤ xs.length - xs.length / 2)
    (hLeftSorted : StableSortedByKey BitVec.toNat (xs.take (xs.length / 2)) (sc0.take (xs.length / 2)))
    (hRightInit : StableSortedByKey BitVec.toNat
      ((xs.drop (xs.length / 2)).take initS)
      ((sc0.drop (xs.length / 2)).take initS)) :
    let len := xs.length
    let half := len / 2
    BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
      (fun out m' => out = .ret [] [] ∧
        ∃ ys sc' : List (BitVec 64),
          StableSortedByKey BitVec.toNat xs ys ∧
          sc'.length = len ∧
          m' = [.init ptr .full (u64ListBytes ys), .init scratchPtr .full (u64ListBytes sc')])
      60
      [.int .w64 (BitVec.ofNat 64 initS),
       .int .w64 (BitVec.ofNat 64 (len - half)),
       .int .w64 scratchPtr,
       .int .w64 ptr,
       .int .w64 (BitVec.ofNat 64 len),
       .int .w64 (BitVec.ofNat 64 half),
       .int .w64 (BitVec.ofNat 64 (8 * half))]
      []
      [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc0)] := by
  intro len half
  have hLenDef : len = xs.length := rfl
  have hHalfDef : half = xs.length / 2 := rfl
  have hBound : 8 * len ≤ 2 ^ 64 := by omega
  have hFinish : ∀ sc : List (BitVec 64),
      sc.length = len →
      StableSortedByKey BitVec.toNat (xs.take half) (sc.take half) →
      StableSortedByKey BitVec.toNat (xs.drop half) (sc.drop half) →
      BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
        (fun out m' => out = .ret [] [] ∧
          ∃ ys sc' : List (BitVec 64),
            StableSortedByKey BitVec.toNat xs ys ∧
            sc'.length = len ∧
            m' = [.init ptr .full (u64ListBytes ys), .init scratchPtr .full (u64ListBytes sc')])
        70
        [.int .w64 (scratchPtr + BitVec.ofNat 64 (8 * half)),
         .int .w64 scratchPtr,
         .int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 len),
         .int .w64 (BitVec.ofNat 64 half)]
        []
        [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc)] := by
    intro sc hSL hLS hRS
    have hBM := small_b70_bimerge symAddr ab tls ptr scratchPtr xs sc
      (by omega) (by omega) (by omega) (by rw [hSL]; exact hScNoWrap)
      (by rw [hSL]; exact hLS.2.1) (by rw [hSL]; exact hRS.2.1)
    have hStable : StableSortedByKey BitVec.toNat xs
        ((mergeTagged BitVec.toNat (sc.take half) (sc.drop half)).map Prod.snd) := by
      rw [mergeTagged_snd_eq_stableMerge]
      have hXsSplit : xs = xs.take half ++ xs.drop half := (List.take_append_drop half xs).symm
      rw [hXsSplit]
      exact StableSortedByKey.of_stableMerge hLS hRS
    have hConseq : ∀ {Stop₁ Stop₂ : StepOutcome → BufMem → Prop} {b vs rs m},
        BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls Stop₁ b vs rs m →
        (∀ o m', Stop₁ o m' → Stop₂ o m') →
        BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls Stop₂ b vs rs m := by
      intro S1 S2 b vs rs m hR hImp
      induction hR with
      | done b₁ vs₁ rs₁ m₁ h => exact .done b₁ vs₁ rs₁ m₁ (hImp _ _ h)
      | stepMid b₁ vs₁ rs₁ m₁ Mid hStep hRet _ ih =>
          exact .stepMid b₁ vs₁ rs₁ m₁ Mid hStep (fun vals nrs m₂ hm => hImp _ _ (hRet vals nrs m₂ hm)) ih
    refine hConseq (by simpa [hSL] using hBM) ?_
    rintro out m' ⟨hOut, hM⟩
    exact ⟨hOut, _, sc, hStable, hSL, hM⟩
  -- Enter B60: if `initS ≥ len - half` jump straight to B70
  have hInit64 : initS < 2 ^ 64 := by omega
  have hDiff64 : len - half < 2 ^ 64 := by omega
  buf_enter; buf_pure 2
  buf_branch
  · rename_i hCond
    have hEq : initS = len - half := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq] at hCond
      rw [Nat.mod_eq_of_lt hInit64, Nat.mod_eq_of_lt hDiff64] at hCond; omega
    have hRFull : StableSortedByKey BitVec.toNat (xs.drop half) (sc0.drop half) := by
      rw [← List.take_of_length_le (l := xs.drop half) (i := initS) (by simp; omega),
          ← List.take_of_length_le (l := sc0.drop half) (i := initS) (by simp [hScLen]; omega)]
      exact hRightInit
    exact hFinish sc0 hScLen hLeftSorted hRFull
  · rename_i hCond
    have hInitLt : initS < len - half := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq] at hCond
      rw [Nat.mod_eq_of_lt hInit64, Nat.mod_eq_of_lt hDiff64] at hCond; omega
    -- B61 -> B65
    buf_enter; buf_pure 9; buf_br
    -- Outer loop at B65, indexed by `rem = (len - half) - k` (`1 ≤ rem`)
    let InvOuter : Nat → List Val → RegEnv → BufMem → Prop := fun rem vs rs m =>
      ∃ (k : Nat) (sc : List (BitVec 64)),
        1 ≤ k ∧ k < len - half ∧ rem = (len - half) - k ∧
        sc.length = len ∧
        sc.take half = sc0.take half ∧
        StableSortedByKey BitVec.toNat ((xs.drop half).take k) ((sc.drop half).take k) ∧
        rs = [] ∧
        m = [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc)] ∧
        vs = [
          .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * half)),
          .int .w64 (BitVec.ofNat 64 k),
          .int .w64 (BitVec.ofNat 64 (len - half)),
          .int .w64 (ptr + BitVec.ofNat 64 (8 * half)),
          .int .w64 (8#64 - BitVec.ofNat 64 (8 * k)),
          .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (half + k))),
          .int .w64 scratchPtr,
          .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 len),
          .int .w64 (BitVec.ofNat 64 half)]
    have hOuter : ∀ rem vs rs m, InvOuter rem vs rs m →
        BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
          (fun out m' => out = .ret [] [] ∧
            ∃ ys sc' : List (BitVec 64),
              StableSortedByKey BitVec.toNat xs ys ∧
              sc'.length = len ∧
              m' = [.init ptr .full (u64ListBytes ys), .init scratchPtr .full (u64ListBytes sc')])
          65 vs rs m := by
      refine BufReaches.loop_nat 65 InvOuter _ ?_
      intro rem vs rs m ih ⟨k, sc, hk1, hkLt, hRem, hSL, hTakeL, hSortK, hRs, hM, hVs⟩
      subst hRs hM hVs
      have hShlK : BitVec.ofNat 64 k <<< 3 = BitVec.ofNat 64 (8 * k) := bv64_ofNat_shl3 (by omega)
      have hPtrK : (ptr + BitVec.ofNat 64 (8 * half)) + BitVec.ofNat 64 (8 * k) =
          ptr + BitVec.ofNat 64 (8 * (half + k)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * half + 8 * k = 8 * (half + k) by omega]
      have hScK : (scratchPtr + BitVec.ofNat 64 (8 * half)) + BitVec.ofNat 64 (8 * k) =
          scratchPtr + BitVec.ofNat 64 (8 * (half + k)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * half + 8 * k = 8 * (half + k) by omega]
      have hScPrev : (scratchPtr + BitVec.ofNat 64 (8 * (half + k))) + 0xfffffffffffffff8#64 =
          scratchPtr + BitVec.ofNat 64 (8 * (half + k - 1)) :=
        bv64_add_mul8_sub8 scratchPtr (by omega)
      -- Helper for stepping B64 (increment k, loop or finish to B70)
      have hStepB64 : ∀ scNext : List (BitVec 64),
          scNext.length = len →
          scNext.take half = sc0.take half →
          StableSortedByKey BitVec.toNat ((xs.drop half).take (k + 1)) ((scNext.drop half).take (k + 1)) →
          BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
            (fun out m' => out = .ret [] [] ∧
              ∃ ys sc' : List (BitVec 64),
                StableSortedByKey BitVec.toNat xs ys ∧
                sc'.length = len ∧
                m' = [.init ptr .full (u64ListBytes ys), .init scratchPtr .full (u64ListBytes sc')])
            64
            [.int .w64 (scratchPtr + BitVec.ofNat 64 (8 * half)),
             .int .w64 (BitVec.ofNat 64 k),
             .int .w64 (BitVec.ofNat 64 (len - half)),
             .int .w64 (ptr + BitVec.ofNat 64 (8 * half)),
             .int .w64 (8#64 - BitVec.ofNat 64 (8 * k)),
             .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (half + k))),
             .int .w64 scratchPtr,
             .int .w64 ptr,
             .int .w64 (BitVec.ofNat 64 len),
             .int .w64 (BitVec.ofNat 64 half)]
            []
            [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes scNext)] := by
        intro scNext hSLn hTakeLn hSortNext
        buf_enter; buf_pure 7
        rw [bv64_ofNat_add1, bv64_8_sub_mul8_sub_8, bv64_add_mul8_add8]
        buf_branch
        · rename_i hDone
          have hkEq : k + 1 = len - half := by
            have hEq : BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 (len - half) := by simpa using hDone
            have hNat := congrArg BitVec.toNat hEq
            simp only [BitVec.toNat_ofNat] at hNat
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hNat; exact hNat
          have hRFull : StableSortedByKey BitVec.toNat (xs.drop half) (scNext.drop half) := by
            rw [← List.take_of_length_le (l := xs.drop half) (i := k + 1) (by simp; omega),
                ← List.take_of_length_le (l := scNext.drop half) (i := k + 1) (by simp [hSLn]; omega)]
            exact hSortNext
          exact hFinish scNext hSLn (by rw [hTakeLn]; exact hLeftSorted) hRFull
        · rename_i hNotDone
          have hkNextLt : k + 1 < len - half := by
            have hNe : BitVec.ofNat 64 (k + 1) ≠ BitVec.ofNat 64 (len - half) := by simpa using hNotDone
            by_cases hEq : k + 1 = len - half
            · exfalso; exact hNe (by rw [hEq])
            · omega
          refine ih (rem - 1) (by omega) _ [] _
            ⟨k + 1, scNext, by omega, hkNextLt, by omega, hSLn, hTakeLn, hSortNext, rfl, rfl, ?_⟩
          rw [show half + k + 1 = half + (k + 1) by omega]
      -- Step B65: load `v = xs[half + k]`, load `prev = sc[half + k - 1]`, store `sc[half + k] := v`
      let v : BitVec 64 := xs[half + k]'(by omega)
      let prev : BitVec 64 := sc[half + k - 1]'(by omega)
      have hvRead : (BufCell.init ptr .full (u64ListBytes xs)).read
          ((ptr + BitVec.ofNat 64 (8 * half)) + (BitVec.ofNat 64 k <<< 3)) .w64 = some (.int .w64 v) :=
        bufCell_read_u64List_addr ptr _ .full xs (by rw [hShlK, hPtrK]) (by omega) hBound
      have hPrevRead : (BufCell.init scratchPtr .full (u64ListBytes sc)).read
          (((scratchPtr + BitVec.ofNat 64 (8 * half)) + (BitVec.ofNat 64 k <<< 3)) + 0xfffffffffffffff8#64) .w64 =
          some (.int .w64 prev) :=
        bufCell_read_u64List_addr scratchPtr _ .full sc (by rw [hShlK, hScK, hScPrev]) (by omega) (by omega)
      have hWriteV : (BufCell.init scratchPtr .full (u64ListBytes sc)).write
          ((scratchPtr + BitVec.ofNat 64 (8 * half)) + (BitVec.ofNat 64 k <<< 3)) .w64 (.int .w64 v) =
          some [.init scratchPtr .full (u64ListBytes (sc.set (half + k) v))] :=
        bufCell_write_u64List_addr scratchPtr _ sc v (by rw [hShlK, hScK]) (by omega) (by omega)
      buf_enter
      buf_pure 4
      buf_load 0; · exact hvRead
      buf_pure 2
      buf_load 1; · exact hPrevRead
      buf_store 1; · exact hWriteV
      buf_pure 1
      have hXsTakeNext : (xs.drop half).take (k + 1) = (xs.drop half).take k ++ [v] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        congr 1; simp [v, List.getElem_drop]
      buf_branch
      · -- Fast path: `prev ≤ v`, already in sorted order -> B64
        rename_i hGe
        have hPrevLe : prev.toNat ≤ v.toNat := by
          simp only [BitVec.ule] at hGe; simpa using hGe
        have hSnoc := list_drop_take_set_snoc (sc := sc) (off := half) (k := k) (v := v) (by omega)
        have hSortNext : StableSortedByKey BitVec.toNat ((xs.drop half).take (k + 1))
            (((sc.set (half + k) v).drop half).take (k + 1)) := by
          rw [hXsTakeNext, hSnoc.1]
          have hIns := stableSortedByKey_insert_split (key := BitVec.toNat) v k hSortK
            (by simp [List.length_take, List.length_drop, hSL]; omega)
            (Or.inr fun hjm => by
              simp only [List.getElem_take, List.getElem_drop]
              have hIdx : half + (k - 1) = half + k - 1 := by omega
              simpa [prev, hIdx] using hPrevLe)
            (fun i hi hki => by simp [List.length_take, List.length_drop, hSL] at hi; omega)
          have hBaseLen : ((sc.drop half).take k).length = k := by
            simp [List.length_take, List.length_drop, hSL]; omega
          rw [List.take_of_length_le (l := (sc.drop half).take k) (Nat.le_of_eq hBaseLen),
              List.drop_of_length_le (l := (sc.drop half).take k) (Nat.le_of_eq hBaseLen)] at hIns
          exact hIns
        exact hStepB64 (sc.set (half + k) v) (by simp [hSL]) (by rw [hSnoc.2.1, hTakeL]) hSortNext
      · -- Shift path: `v < prev` -> B66 -> B67
        rename_i hLt
        have hvLtPrev : v.toNat < prev.toNat := by
          simp only [BitVec.ule] at hLt
          have : ¬ prev.toNat ≤ v.toNat := by simpa using hLt
          omega
        let base := (sc.drop half).take k
        have hBaseLen : base.length = k := by simp [base, List.length_take, List.length_drop, hSL]; omega
        have hInv0 : InsertHoleInv (sc.set (half + k) v) base half k k v :=
          insertHoleInv_start hk1 (by omega) (by
            have hIdx : half + (k - 1) = half + k - 1 := by omega
            simpa [prev, hIdx] using hvLtPrev)
        have hSc0TakeL : (sc.set (half + k) v).take half = sc0.take half := by
          rw [drift_list_take_set_ge _ (half + k) half _ (by omega), hTakeL]
        -- B66 -> B67: inner shift loop indexed by `j` (1 ≤ j ≤ k)
        buf_enter; buf_pure 4; buf_br
        let InvInner : Nat → List Val → RegEnv → BufMem → Prop := fun j vs rs m =>
          ∃ (scI : List (BitVec 64)) (hInvI : InsertHoleInv scI base half k j v),
            scI.length = len ∧
            scI.take half = sc0.take half ∧
            rs = [] ∧
            m = [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes scI)] ∧
            vs = [
              .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * half)),
              .int .w64 (BitVec.ofNat 64 k),
              .int .w64 (BitVec.ofNat 64 (len - half)),
              .int .w64 (ptr + BitVec.ofNat 64 (8 * half)),
              .int .w64 (8#64 - BitVec.ofNat 64 (8 * k)),
              .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (half + k))),
              .int .w64 v,
              .int .w64 (base[j - 1]'(by obtain ⟨_, hBL, hj1, hjk, _⟩ := hInvI; omega)),
              .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (half + j))),
              .int .w64 (8#64 - BitVec.ofNat 64 (8 * j)),
              .int .w64 scratchPtr,
              .int .w64 ptr,
              .int .w64 (BitVec.ofNat 64 len),
              .int .w64 (BitVec.ofNat 64 half)]
        have hInner : ∀ j vs rs m, InvInner j vs rs m →
            BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
              (fun out m' => out = .ret [] [] ∧
                ∃ ys sc' : List (BitVec 64),
                  StableSortedByKey BitVec.toNat xs ys ∧
                  sc'.length = len ∧
                  m' = [.init ptr .full (u64ListBytes ys), .init scratchPtr .full (u64ListBytes sc')])
              67 vs rs m := by
          refine BufReaches.loop_nat 67 InvInner _ ?_
          intro j vs rs m ihIn ⟨scI, hInvI, hScILen, hScITakeL, hRsI, hMI, hVsI⟩
          subst hRsI hMI hVsI
          have hShift := insertHoleInv_shift hInvI
          obtain ⟨hBI, hBLI, hj1, hjk, hPreI, hSufI, hGtI⟩ := hInvI
          let cur : BitVec 64 := base[j - 1]'(by omega)
          let sc1 := scI.set (half + j) cur
          have hSc1Len : sc1.length = len := by simp [sc1, hScILen]
          have hSc1TakeL : sc1.take half = sc0.take half := by
            rw [drift_list_take_set_ge _ (half + j) half _ (by omega), hScITakeL]
          -- Helper for B63 (write `v` at `half + m`, then B64)
          have hWriteHole : ∀ (mIdx : Nat) (hm : mIdx ≤ k),
              (mIdx = 0 ∨ ∀ (hmm : mIdx - 1 < base.length), (base[mIdx - 1]'hmm).toNat ≤ v.toNat) →
              (∀ i (hi : i < k), mIdx ≤ i → v.toNat < (base[i]'(by omega)).toNat) →
              (∀ i (hi : i < mIdx), sc1[half + i]'(by omega) = base[i]'(by omega)) →
              (∀ i (hi : mIdx < i) (hik : i ≤ k), sc1[half + i]'(by omega) = base[i - 1]'(by omega)) →
              BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
                (fun out m' => out = .ret [] [] ∧
                  ∃ ys sc' : List (BitVec 64),
                    StableSortedByKey BitVec.toNat xs ys ∧
                    sc'.length = len ∧
                    m' = [.init ptr .full (u64ListBytes ys), .init scratchPtr .full (u64ListBytes sc')])
                63
                [.int .w64 (scratchPtr + BitVec.ofNat 64 (8 * half)),
                 .int .w64 (BitVec.ofNat 64 k),
                 .int .w64 (BitVec.ofNat 64 (len - half)),
                 .int .w64 (ptr + BitVec.ofNat 64 (8 * half)),
                 .int .w64 (8#64 - BitVec.ofNat 64 (8 * k)),
                 .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (half + k))),
                 .int .w64 v,
                 .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (half + mIdx))),
                 .int .w64 scratchPtr,
                 .int .w64 ptr,
                 .int .w64 (BitVec.ofNat 64 len),
                 .int .w64 (BitVec.ofNat 64 half)]
                []
                [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc1)] := by
            intro mIdx hm hLeftM hRightM hPreM hSufM
            buf_enter
            buf_store 1
            · exact bufCell_write_u64List_addr scratchPtr _ sc1 v rfl (by omega) (by omega)
            buf_br
            have hFin := insertHoleInv_finish (sc := sc1) (base := base) (off := half)
              (k := k) (m := mIdx) (v := v) (by omega) hBaseLen hm hPreM hSufM
            have hSortNext : StableSortedByKey BitVec.toNat ((xs.drop half).take (k + 1))
                (((sc1.set (half + mIdx) v).drop half).take (k + 1)) := by
              rw [hXsTakeNext, hFin.1]
              exact stableSortedByKey_insert_split (key := BitVec.toNat) v mIdx hSortK
                (by omega) hLeftM (fun i hi hmi => hRightM i (by omega) hmi)
            exact hStepB64 (sc1.set (half + mIdx) v) (by simp [hSc1Len])
              (by rw [hFin.2.1, hSc1TakeL]) hSortNext
          -- Step B67: store `cur` at `half + j`, branch on `8 - 8*j == 0`
          buf_enter
          buf_store 1
          · exact bufCell_write_u64List_addr scratchPtr _ scI cur rfl (by omega) (by omega)
          buf_pure 2
          buf_branch
          · -- `8 - 8*j = 0`, so `j = 1` -> B62 -> B63 at `mIdx = 0`
            rename_i hZero
            have hjEq1 : j = 1 := by
              have hEq : 8#64 - BitVec.ofNat 64 (8 * j) = 0#64 := by simpa using hZero
              have hEq2 : BitVec.ofNat 64 (8 * j) = 8#64 := by
                have := congrArg (· + BitVec.ofNat 64 (8 * j)) hEq
                simpa [BitVec.sub_add_cancel] using this.symm
              have hNat := congrArg BitVec.toNat hEq2
              simp only [BitVec.toNat_ofNat] at hNat
              rw [Nat.mod_eq_of_lt (by omega)] at hNat; omega
            buf_enter; buf_pure 2; buf_br
            refine hWriteHole 0 (by omega) (Or.inl rfl)
              (fun i hi _ => hGtI i (by omega) (by omega))
              (fun i hi => by omega)
              (fun i hi hik => by
                have := hShift.2.2.2 i (by omega) hik
                simpa [sc1, cur] using this)
          · -- `8 - 8*j ≠ 0`, so `2 ≤ j` -> B68
            rename_i hNonZero
            have hjGe2 : 2 ≤ j := by
              cases hj1c : (j == 1)
              · simp at hj1c; omega
              · simp at hj1c; subst hj1c; simp at hNonZero
            have hSc1Prev : (BufCell.init scratchPtr .full (u64ListBytes sc1)).read
                ((scratchPtr + BitVec.ofNat 64 (8 * (half + j))) + 0xfffffffffffffff0#64) .w64 =
                some (.int .w64 (base[j - 2]'(by omega))) := by
              rw [bufCell_read_u64List_addr scratchPtr _ .full sc1
                (by rw [bv64_add_sub16 scratchPtr (by omega), show half + j - 2 = half + (j - 2) by omega])
                (by omega) (by omega)]
              exact congrArg (fun x => some (Val.int .w64 x))
                (by simpa [sc1, cur] using hShift.2.2.1 (j - 2) (by omega))
            buf_enter
            buf_pure 2
            buf_load 1; · exact hSc1Prev
            buf_pure 5
            rw [bv64_8_sub_mul8_sub8 (by omega), bv64_add_mul8_sub8_eq scratchPtr (by omega)]
            buf_branch
            · -- `v < base[j - 2]` -> loop back to B67 with `j - 1`
              rename_i hLt2
              have hvLt2 : v.toNat < (base[j - 2]'(by omega)).toNat := by
                simp only [BitVec.ult, decide_eq_true_eq] at hLt2; exact hLt2
              have hInvNext : InsertHoleInv sc1 base half k (j - 1) v := by
                refine ⟨by omega, hBaseLen, by omega, by omega,
                  fun i hi => by simpa [sc1, cur] using hShift.2.2.1 i hi,
                  fun i hi hik => by simpa [sc1, cur] using hShift.2.2.2 i hi hik,
                  fun i hi hik => ?_⟩
                by_cases hij : i = j - 2
                · subst hij; exact hvLt2
                · exact hGtI i (by omega) hik
              refine ihIn (j - 1) (by omega) _ [] _ ⟨sc1, hInvNext, hSc1Len, hSc1TakeL, rfl, rfl, ?_⟩
              simp [show half + j - 1 = half + (j - 1) by omega, show j - 1 - 1 = j - 2 by omega]
            · -- `base[j - 2] ≤ v` -> B69 -> B63 at `mIdx = j - 1`
              rename_i hGe2
              have hLe2 : (base[j - 2]'(by omega)).toNat ≤ v.toNat := by
                simp only [BitVec.ult, decide_eq_true_eq] at hGe2; omega
              buf_enter; buf_br
              have hRes := hWriteHole (j - 1) (by omega)
                (Or.inr fun _ => by
                  have hIdx : j - 1 - 1 = j - 2 := by omega
                  simp only [hIdx]; exact hLe2)
                (fun i hi hmi => hGtI i (by omega) (by omega))
                (fun i hi => by simpa [sc1, cur] using hShift.2.2.1 i hi)
                (fun i hi hik => by simpa [sc1, cur] using hShift.2.2.2 i hi hik)
              simpa [show half + j - 1 = half + (j - 1) by omega] using hRes
        refine hInner k _ [] _ ⟨sc.set (half + k) v, hInv0, by simp [hSL], hSc0TakeL, rfl, rfl, ?_⟩
        have hPrevEq : base[k - 1]'(by omega) = prev := by
          simp only [base, prev, List.getElem_take, List.getElem_drop]
          congr 1; omega
        rw [hPrevEq]
    refine hOuter ((len - half) - initS) _ [] _
      ⟨initS, sc0, hInitPos, hInitLt, rfl, hScLen, rfl, hRightInit, rfl, rfl, ?_⟩
    have hShlI : BitVec.ofNat 64 initS <<< 3 = BitVec.ofNat 64 (8 * initS) := bv64_ofNat_shl3 (by omega)
    have hShlH : BitVec.ofNat 64 half <<< 3 = BitVec.ofNat 64 (8 * half) := bv64_ofNat_shl3 (by omega)
    rw [hShlI, hShlH, ← BitVec.ofNat_add, show 8 * initS + 8 * half = 8 * (half + initS) by omega]

/-- Left-half insertion sort (`B50..B59`) followed by right-half insertion sort (`B60..B69`)
    and bidirectional merge (`B70..B76`). -/
private theorem small_b50_insort_left
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr scratchPtr : BitVec 64) (xs sc0 : List (BitVec 64)) (initS : Nat)
    (hLenLo : 2 ≤ xs.length) (hLenHi : xs.length ≤ 32)
    (hScLen : sc0.length = xs.length)
    (hScNoWrap : scratchPtr.toNat + 8 * xs.length < 2 ^ 64)
    (hInitPos : 1 ≤ initS) (hInitLe : initS ≤ xs.length / 2)
    (hLeftInit : StableSortedByKey BitVec.toNat (xs.take initS) (sc0.take initS))
    (hRightInit : StableSortedByKey BitVec.toNat
      ((xs.drop (xs.length / 2)).take initS)
      ((sc0.drop (xs.length / 2)).take initS)) :
    let len := xs.length
    let half := len / 2
    BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
      (fun out m' => out = .ret [] [] ∧
        ∃ ys sc' : List (BitVec 64),
          StableSortedByKey BitVec.toNat xs ys ∧
          sc'.length = len ∧
          m' = [.init ptr .full (u64ListBytes ys), .init scratchPtr .full (u64ListBytes sc')])
      50
      [.int .w64 (BitVec.ofNat 64 initS),
       .int .w64 scratchPtr,
       .int .w64 ptr,
       .int .w64 (BitVec.ofNat 64 len),
       .int .w64 (BitVec.ofNat 64 half),
       .int .w64 (BitVec.ofNat 64 (8 * half))]
      []
      [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc0)] := by
  intro len half
  have hLenDef : len = xs.length := rfl
  have hHalfDef : half = xs.length / 2 := rfl
  have hBound : 8 * len ≤ 2 ^ 64 := by omega
  have hInit64 : initS < 2 ^ 64 := by omega
  have hHalf64 : half < 2 ^ 64 := by omega
  have hSubHalf : BitVec.ofNat 64 len - BitVec.ofNat 64 half = BitVec.ofNat 64 (len - half) := by
    have hEq : len = (len - half) + half := by omega
    rw [hEq, BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero, Nat.add_sub_cancel]
  have hToRight : ∀ sc : List (BitVec 64),
      sc.length = len →
      sc.drop half = sc0.drop half →
      StableSortedByKey BitVec.toNat (xs.take half) (sc.take half) →
      BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
        (fun out m' => out = .ret [] [] ∧
          ∃ ys sc' : List (BitVec 64),
            StableSortedByKey BitVec.toNat xs ys ∧
            sc'.length = len ∧
            m' = [.init ptr .full (u64ListBytes ys), .init scratchPtr .full (u64ListBytes sc')])
        60
        [.int .w64 (BitVec.ofNat 64 initS),
         .int .w64 (BitVec.ofNat 64 (len - half)),
         .int .w64 scratchPtr,
         .int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 len),
         .int .w64 (BitVec.ofNat 64 half),
         .int .w64 (BitVec.ofNat 64 (8 * half))]
        []
        [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc)] := by
    intro sc hSL hDropR hLS
    exact small_b60_insort_right symAddr ab tls ptr scratchPtr xs sc initS
      hLenLo hLenHi hSL hScNoWrap hInitPos (by omega) hLS (by rw [hDropR]; exact hRightInit)
  -- Enter B50: if `half ≤ initS` jump straight to B60
  buf_enter; buf_pure 2
  rw [hSubHalf]
  buf_branch
  · rename_i hCond
    have hEq : initS = half := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq] at hCond
      rw [Nat.mod_eq_of_lt hInit64, Nat.mod_eq_of_lt hHalf64] at hCond; omega
    exact hToRight sc0 hScLen rfl (by rw [← hEq]; exact hLeftInit)
  · rename_i hCond
    have hInitLt : initS < half := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq] at hCond
      rw [Nat.mod_eq_of_lt hInit64, Nat.mod_eq_of_lt hHalf64] at hCond; omega
    -- B51 -> B55
    buf_enter; buf_pure 4; buf_br
    -- Outer loop at B55, indexed by `rem = half - k` (`1 ≤ rem`)
    let InvOuter : Nat → List Val → RegEnv → BufMem → Prop := fun rem vs rs m =>
      ∃ (k : Nat) (sc : List (BitVec 64)),
        1 ≤ k ∧ k < half ∧ rem = half - k ∧
        sc.length = len ∧
        sc.drop half = sc0.drop half ∧
        StableSortedByKey BitVec.toNat (xs.take k) (sc.take k) ∧
        rs = [] ∧
        m = [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc)] ∧
        vs = [
          .int .w64 (BitVec.ofNat 64 (8 * k)),
          .int .w64 (BitVec.ofNat 64 initS),
          .int .w64 (BitVec.ofNat 64 (len - half)),
          .int .w64 (BitVec.ofNat 64 k),
          .int .w64 scratchPtr,
          .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 len),
          .int .w64 (BitVec.ofNat 64 half),
          .int .w64 (BitVec.ofNat 64 (8 * half))]
    have hOuter : ∀ rem vs rs m, InvOuter rem vs rs m →
        BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
          (fun out m' => out = .ret [] [] ∧
            ∃ ys sc' : List (BitVec 64),
              StableSortedByKey BitVec.toNat xs ys ∧
              sc'.length = len ∧
              m' = [.init ptr .full (u64ListBytes ys), .init scratchPtr .full (u64ListBytes sc')])
          55 vs rs m := by
      refine BufReaches.loop_nat 55 InvOuter _ ?_
      intro rem vs rs m ih ⟨k, sc, hk1, hkLt, hRem, hSL, hDropR, hSortK, hRs, hM, hVs⟩
      subst hRs hM hVs
      have hShlK : BitVec.ofNat 64 k <<< 3 = BitVec.ofNat 64 (8 * k) := bv64_ofNat_shl3 (by omega)
      have hScPrev : (scratchPtr + BitVec.ofNat 64 (8 * k)) + 0xfffffffffffffff8#64 =
          scratchPtr + BitVec.ofNat 64 (8 * (k - 1)) :=
        bv64_add_mul8_sub8 scratchPtr (by omega)
      -- Helper for B54 (increment k, loop or finish to B60)
      have hStepB54 : ∀ scNext : List (BitVec 64),
          scNext.length = len →
          scNext.drop half = sc0.drop half →
          StableSortedByKey BitVec.toNat (xs.take (k + 1)) (scNext.take (k + 1)) →
          BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
            (fun out m' => out = .ret [] [] ∧
              ∃ ys sc' : List (BitVec 64),
                StableSortedByKey BitVec.toNat xs ys ∧
                sc'.length = len ∧
                m' = [.init ptr .full (u64ListBytes ys), .init scratchPtr .full (u64ListBytes sc')])
            54
            [.int .w64 (BitVec.ofNat 64 (8 * k)),
             .int .w64 (BitVec.ofNat 64 initS),
             .int .w64 (BitVec.ofNat 64 (len - half)),
             .int .w64 (BitVec.ofNat 64 k),
             .int .w64 scratchPtr,
             .int .w64 ptr,
             .int .w64 (BitVec.ofNat 64 len),
             .int .w64 (BitVec.ofNat 64 half),
             .int .w64 (BitVec.ofNat 64 (8 * half))]
            []
            [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes scNext)] := by
        intro scNext hSLn hDropRn hSortNext
        buf_enter; buf_pure 5
        rw [bv64_ofNat_add1, bv64_ofNat_mul8_add8]
        buf_branch
        · rename_i hDone
          have hkEq : k + 1 = half := by
            have hEq : BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 half := by simpa using hDone
            have hNat := congrArg BitVec.toNat hEq
            simp only [BitVec.toNat_ofNat] at hNat
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hNat; exact hNat
          exact hToRight scNext hSLn hDropRn (by rw [← hkEq]; exact hSortNext)
        · rename_i hNotDone
          have hkNextLt : k + 1 < half := by
            have hNe : BitVec.ofNat 64 (k + 1) ≠ BitVec.ofNat 64 half := by simpa using hNotDone
            by_cases hEq : k + 1 = half
            · exfalso; exact hNe (by rw [hEq])
            · omega
          exact ih (rem - 1) (by omega) _ [] _
            ⟨k + 1, scNext, by omega, hkNextLt, by omega, hSLn, hDropRn, hSortNext, rfl, rfl, rfl⟩
      -- Step B55
      let v : BitVec 64 := xs[k]'(by omega)
      let prev : BitVec 64 := sc[k - 1]'(by omega)
      have hvRead : (BufCell.init ptr .full (u64ListBytes xs)).read
          (ptr + (BitVec.ofNat 64 k <<< 3)) .w64 = some (.int .w64 v) :=
        bufCell_read_u64List_addr ptr _ .full xs (by rw [hShlK]) (by omega) hBound
      have hPrevRead : (BufCell.init scratchPtr .full (u64ListBytes sc)).read
          ((scratchPtr + (BitVec.ofNat 64 k <<< 3)) + 0xfffffffffffffff8#64) .w64 =
          some (.int .w64 prev) :=
        bufCell_read_u64List_addr scratchPtr _ .full sc (by rw [hShlK, hScPrev]) (by omega) (by omega)
      have hWriteV : (BufCell.init scratchPtr .full (u64ListBytes sc)).write
          (scratchPtr + (BitVec.ofNat 64 k <<< 3)) .w64 (.int .w64 v) =
          some [.init scratchPtr .full (u64ListBytes (sc.set k v))] :=
        bufCell_write_u64List_addr scratchPtr _ sc v (by rw [hShlK]) (by omega) (by omega)
      buf_enter
      buf_pure 4
      buf_load 0; · exact hvRead
      buf_pure 2
      buf_load 1; · exact hPrevRead
      buf_store 1; · exact hWriteV
      buf_pure 1
      have hXsTakeNext : xs.take (k + 1) = xs.take k ++ [v] := by
        rw [List.take_succ_eq_append_getElem (by omega)]
      buf_branch
      · -- Fast path: `prev ≤ v` -> B54
        rename_i hGe
        have hPrevLe : prev.toNat ≤ v.toNat := by
          simp only [BitVec.ule] at hGe; simpa using hGe
        have hSortNext : StableSortedByKey BitVec.toNat (xs.take (k + 1)) ((sc.set k v).take (k + 1)) := by
          rw [hXsTakeNext, drift_list_take_set_eq_append _ k v (by omega)]
          have hIns := stableSortedByKey_insert_split (key := BitVec.toNat) v k hSortK
            (by simp [List.length_take, hSL]; omega)
            (Or.inr fun _ => by simp only [List.getElem_take]; exact hPrevLe)
            (fun i hi hki => by simp [List.length_take, hSL] at hi; omega)
          have hBaseLen : (sc.take k).length = k := by simp [List.length_take, hSL]; omega
          rw [List.take_of_length_le (l := sc.take k) (Nat.le_of_eq hBaseLen),
              List.drop_of_length_le (l := sc.take k) (Nat.le_of_eq hBaseLen)] at hIns
          exact hIns
        exact hStepB54 (sc.set k v) (by simp [hSL])
          (by rw [drift_list_drop_set_lt _ k half _ (by omega), hDropR]) hSortNext
      · -- Shift path: `v < prev` -> B56 -> B57
        rename_i hLt
        have hvLtPrev : v.toNat < prev.toNat := by
          simp only [BitVec.ule] at hLt
          have : ¬ prev.toNat ≤ v.toNat := by simpa using hLt
          omega
        let base := sc.take k
        have hBaseLen : base.length = k := by simp [base, List.length_take, hSL]; omega
        have hInv0 : InsertHoleInv (sc.set k v) base 0 k k v := by
          simpa [base] using insertHoleInv_start (sc := sc) (off := 0) hk1 (by omega)
            (by simpa [prev] using hvLtPrev)
        have hSc0DropR : (sc.set k v).drop half = sc0.drop half := by
          rw [drift_list_drop_set_lt _ k half _ (by omega), hDropR]
        -- B56 -> B57
        buf_enter; buf_pure 2; buf_br
        let InvInner : Nat → List Val → RegEnv → BufMem → Prop := fun j vs rs m =>
          ∃ (scI : List (BitVec 64)) (hInvI : InsertHoleInv scI base 0 k j v),
            scI.length = len ∧
            scI.drop half = sc0.drop half ∧
            rs = [] ∧
            m = [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes scI)] ∧
            vs = [
              .int .w64 (BitVec.ofNat 64 (8 * k)),
              .int .w64 (BitVec.ofNat 64 initS),
              .int .w64 (BitVec.ofNat 64 (len - half)),
              .int .w64 (BitVec.ofNat 64 k),
              .int .w64 v,
              .int .w64 (base[j - 1]'(by obtain ⟨_, hBL, hj1, hjk, _⟩ := hInvI; omega)),
              .int .w64 (BitVec.ofNat 64 (8 * j)),
              .int .w64 scratchPtr,
              .int .w64 ptr,
              .int .w64 (BitVec.ofNat 64 len),
              .int .w64 (BitVec.ofNat 64 half),
              .int .w64 (BitVec.ofNat 64 (8 * half))]
        have hInner : ∀ j vs rs m, InvInner j vs rs m →
            BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
              (fun out m' => out = .ret [] [] ∧
                ∃ ys sc' : List (BitVec 64),
                  StableSortedByKey BitVec.toNat xs ys ∧
                  sc'.length = len ∧
                  m' = [.init ptr .full (u64ListBytes ys), .init scratchPtr .full (u64ListBytes sc')])
              57 vs rs m := by
          refine BufReaches.loop_nat 57 InvInner _ ?_
          intro j vs rs m ihIn ⟨scI, hInvI, hScILen, hScIDropR, hRsI, hMI, hVsI⟩
          subst hRsI hMI hVsI
          have hShift := insertHoleInv_shift hInvI
          obtain ⟨hBI, hBLI, hj1, hjk, hPreI, hSufI, hGtI⟩ := hInvI
          let cur : BitVec 64 := base[j - 1]'(by omega)
          let sc1 := scI.set j cur
          have hSc1Len : sc1.length = len := by simp [sc1, hScILen]
          have hSc1DropR : sc1.drop half = sc0.drop half := by
            rw [drift_list_drop_set_lt _ j half _ (by omega), hScIDropR]
          -- Helper for B53 (write `v` at `mIdx`, then B54)
          have hWriteHole : ∀ (mIdx : Nat) (hm : mIdx ≤ k),
              (mIdx = 0 ∨ ∀ (hmm : mIdx - 1 < base.length), (base[mIdx - 1]'hmm).toNat ≤ v.toNat) →
              (∀ i (hi : i < k), mIdx ≤ i → v.toNat < (base[i]'(by omega)).toNat) →
              (∀ i (hi : i < mIdx), sc1[i]'(by omega) = base[i]'(by omega)) →
              (∀ i (hi : mIdx < i) (hik : i ≤ k), sc1[i]'(by omega) = base[i - 1]'(by omega)) →
              BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
                (fun out m' => out = .ret [] [] ∧
                  ∃ ys sc' : List (BitVec 64),
                    StableSortedByKey BitVec.toNat xs ys ∧
                    sc'.length = len ∧
                    m' = [.init ptr .full (u64ListBytes ys), .init scratchPtr .full (u64ListBytes sc')])
                53
                [.int .w64 (BitVec.ofNat 64 (8 * k)),
                 .int .w64 (BitVec.ofNat 64 initS),
                 .int .w64 (BitVec.ofNat 64 (len - half)),
                 .int .w64 (BitVec.ofNat 64 k),
                 .int .w64 v,
                 .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * mIdx)),
                 .int .w64 scratchPtr,
                 .int .w64 ptr,
                 .int .w64 (BitVec.ofNat 64 len),
                 .int .w64 (BitVec.ofNat 64 half),
                 .int .w64 (BitVec.ofNat 64 (8 * half))]
                []
                [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc1)] := by
            intro mIdx hm hLeftM hRightM hPreM hSufM
            buf_enter
            buf_store 1
            · exact bufCell_write_u64List_addr scratchPtr _ sc1 v rfl (by omega) (by omega)
            buf_br
            have hFin := insertHoleInv_finish (sc := sc1) (base := base) (off := 0)
              (k := k) (m := mIdx) (v := v) (by omega) hBaseLen hm
              (fun i hi => by simpa using hPreM i hi)
              (fun i hi hik => by simpa using hSufM i hi hik)
            have hSortNext : StableSortedByKey BitVec.toNat (xs.take (k + 1))
                ((sc1.set mIdx v).take (k + 1)) := by
              rw [hXsTakeNext]
              have hEq : (sc1.set mIdx v).take (k + 1) = base.take mIdx ++ v :: base.drop mIdx := by
                simpa using hFin.1
              rw [hEq]
              exact stableSortedByKey_insert_split (key := BitVec.toNat) v mIdx hSortK
                (by omega) hLeftM (fun i hi hmi => hRightM i (by omega) hmi)
            exact hStepB54 (sc1.set mIdx v) (by simp [hSc1Len])
              (by rw [drift_list_drop_set_lt _ mIdx half _ (by omega), hSc1DropR]) hSortNext
          -- Step B57: `x14 := 8*j - 8`, store `cur` at `scratchPtr + 8*j`, branch on `x14 == 0`
          buf_enter
          buf_pure 4
          buf_store 1
          · exact bufCell_write_u64List_addr scratchPtr _ scI cur rfl (by omega) (by omega)
          rw [bv64_ofNat_mul8_sub8 hj1]
          buf_branch
          · -- `8*(j - 1) = 0`, so `j = 1` -> B52 -> B53 at `mIdx = 0`
            rename_i hZero
            have hjEq1 : j = 1 := by
              have hEq : BitVec.ofNat 64 (8 * j) = 8#64 := by simpa using hZero
              have hNat := congrArg BitVec.toNat hEq
              simp only [BitVec.toNat_ofNat] at hNat
              rw [Nat.mod_eq_of_lt (by omega)] at hNat; omega
            buf_enter; buf_pure 2; buf_br
            have hRes := hWriteHole 0 (by omega) (Or.inl rfl)
              (fun i hi _ => hGtI i (by omega) (by omega))
              (fun i hi => by omega)
              (fun i hi hik => by
                have := hShift.2.2.2 i (by omega) hik
                simpa [sc1, cur] using this)
            simpa using hRes
          · -- `8*(j - 1) ≠ 0`, so `2 ≤ j` -> B58
            rename_i hNonZero
            have hjGe2 : 2 ≤ j := by
              cases hj1c : (j == 1)
              · simp at hj1c; omega
              · simp at hj1c; subst hj1c; simp at hNonZero
            have hSc1Prev : (BufCell.init scratchPtr .full (u64ListBytes sc1)).read
                ((scratchPtr + BitVec.ofNat 64 (8 * j)) + 0xfffffffffffffff0#64) .w64 =
                some (.int .w64 (base[j - 2]'(by omega))) := by
              rw [bufCell_read_u64List_addr scratchPtr _ .full sc1
                (bv64_add_sub16 scratchPtr (by omega)) (by omega) (by omega)]
              exact congrArg (fun x => some (Val.int .w64 x))
                (by simpa [sc1, cur] using hShift.2.2.1 (j - 2) (by omega))
            buf_enter
            buf_pure 5
            buf_load 1; · exact hSc1Prev
            buf_pure 1
            buf_branch
            · -- `v < base[j - 2]` -> loop back to B57 with `j - 1`
              rename_i hLt2
              have hvLt2 : v.toNat < (base[j - 2]'(by omega)).toNat := by
                simp only [BitVec.ult, decide_eq_true_eq] at hLt2; exact hLt2
              have hInvNext : InsertHoleInv sc1 base 0 k (j - 1) v := by
                refine ⟨by omega, hBaseLen, by omega, by omega,
                  fun i hi => by simpa [sc1, cur] using hShift.2.2.1 i hi,
                  fun i hi hik => by simpa [sc1, cur] using hShift.2.2.2 i hi hik,
                  fun i hi hik => ?_⟩
                by_cases hij : i = j - 2
                · subst hij; exact hvLt2
                · exact hGtI i (by omega) hik
              refine ihIn (j - 1) (by omega) _ [] _ ⟨sc1, hInvNext, hSc1Len, hSc1DropR, rfl, rfl, ?_⟩
              simp [show j - 1 - 1 = j - 2 by omega]
            · -- `base[j - 2] ≤ v` -> B59 -> B53 at `mIdx = j - 1`
              rename_i hGe2
              have hLe2 : (base[j - 2]'(by omega)).toNat ≤ v.toNat := by
                simp only [BitVec.ult, decide_eq_true_eq] at hGe2; omega
              buf_enter; buf_pure 1; buf_br
              exact hWriteHole (j - 1) (by omega)
                (Or.inr fun _ => by
                  have hIdx : j - 1 - 1 = j - 2 := by omega
                  simp only [hIdx]; exact hLe2)
                (fun i hi hmi => hGtI i (by omega) (by omega))
                (fun i hi => by simpa [sc1, cur] using hShift.2.2.1 i hi)
                (fun i hi hik => by simpa [sc1, cur] using hShift.2.2.2 i hi hik)
        refine hInner k _ [] _ ⟨sc.set k v, hInv0, by simp [hSL], hSc0DropR, rfl, rfl, ?_⟩
        have hPrevEq : base[k - 1]'(by omega) = prev := by
          simp only [base, prev, List.getElem_take]
        rw [hPrevEq]
    refine hOuter (half - initS) _ [] _
      ⟨initS, sc0, hInitPos, hInitLt, rfl, hScLen, rfl, hLeftInit, rfl, rfl, ?_⟩
    rw [bv64_ofNat_shl3 (by omega)]

/-- `2 ≤ len ≤ 7` initialization (`B49` -> `B50`): copies `xs[0]` to `sc[0]` and `xs[half]` to `sc[half]`. -/
private theorem small_b49_init1
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr scratchPtr : BitVec 64) (xs sc0 : List (BitVec 64))
    (hLenLo : 2 ≤ xs.length) (hLenHi : xs.length ≤ 7)
    (hScLen : sc0.length = xs.length)
    (hScNoWrap : scratchPtr.toNat + 8 * xs.length < 2 ^ 64) :
    let len := xs.length
    let half := len / 2
    BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
      (fun out m' => out = .ret [] [] ∧
        ∃ ys sc' : List (BitVec 64),
          StableSortedByKey BitVec.toNat xs ys ∧
          sc'.length = len ∧
          m' = [.init ptr .full (u64ListBytes ys), .init scratchPtr .full (u64ListBytes sc')])
      49
      [.int .w64 scratchPtr,
       .int .w64 ptr,
       .int .w64 (BitVec.ofNat 64 len),
       .int .w64 (BitVec.ofNat 64 half),
       .int .w64 (BitVec.ofNat 64 (8 * half))]
      []
      [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc0)] := by
  intro len half
  have hLenDef : len = xs.length := rfl
  have hHalfDef : half = xs.length / 2 := rfl
  have hBound : 8 * len ≤ 2 ^ 64 := by omega
  have hShlH : BitVec.ofNat 64 half <<< 3 = BitVec.ofNat 64 (8 * half) := bv64_ofNat_shl3 (by omega)
  let x0 := xs[0]'(by omega)
  let xh := xs[half]'(by omega)
  buf_enter
  buf_load 0
  · exact bufCell_read_u64List_addr ptr _ .full xs (i := 0) (by simp) (by omega) hBound
  buf_pure 3
  buf_load 0
  · exact bufCell_read_u64List_addr ptr _ .full xs (i := half) (by rw [hShlH]) (by omega) hBound
  buf_store 1
  · exact bufCell_write_u64List_addr scratchPtr _ sc0 (i := 0) x0 (by simp) (by omega) (by omega)
  buf_pure 3
  buf_store 1
  · exact bufCell_write_u64List_addr scratchPtr _ (sc0.set 0 x0) (i := half) xh (by rw [hShlH])
      (by simp [hScLen]; omega) (by simp [hScLen]; omega)
  buf_pure 1
  buf_br
  let sc1 := (sc0.set 0 x0).set half xh
  have hSc1Len : sc1.length = xs.length := by simp [sc1, hScLen]
  have hLeft1 : StableSortedByKey BitVec.toNat (xs.take 1) (sc1.take 1) := by
    have hXs1 : xs.take 1 = [x0] := by
      cases xs with
      | nil => simp at hLenLo
      | cons a rest => rfl
    have hSc1 : sc1.take 1 = [x0] := by
      dsimp only [sc1]
      rw [drift_list_take_set_ge _ half 1 _ (by omega)]
      have := drift_list_take_set_eq_append sc0 0 x0 (by omega)
      simpa using this
    rw [hXs1, hSc1]; exact StableSortedByKey.singleton x0
  have hRight1 : StableSortedByKey BitVec.toNat ((xs.drop half).take 1) ((sc1.drop half).take 1) := by
    have hXs1 : (xs.drop half).take 1 = [xh] := by
      rw [List.drop_eq_getElem_cons (by omega)]; rfl
    have hSc1 : (sc1.drop half).take 1 = [xh] := by
      dsimp only [sc1]
      rw [drift_list_drop_set_eq_cons _ half xh (by simp [hScLen]; omega)]; rfl
    rw [hXs1, hSc1]; exact StableSortedByKey.singleton xh
  exact small_b50_insort_left symAddr ab tls ptr scratchPtr xs sc1 1
    hLenLo (by omega) hSc1Len hScNoWrap (Nat.le_refl 1) (by omega) hLeft1 hRight1

private def get4Bv (a0 a1 a2 a3 : BitVec 64) (i : Nat) : BitVec 64 :=
  match i with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3

private theorem bv64_zext32_ite_01_rev (c : Bool) :
    BitVec.zeroExtend 64 (if c = true then (0#32 : BitVec 32) else 1#32) =
      BitVec.ofNat 64 (if !c then 1 else 0) := by
  cases c <;> decide

private theorem bv64_ite_ofNat (c : Bool) (a b : Nat) :
    (if c = true then BitVec.ofNat 64 a else BitVec.ofNat 64 b) =
      BitVec.ofNat 64 (if c then a else b) := by
  cases c <;> rfl

private theorem bv64_ite_23_rev (c : Bool) :
    (if c = true then (2#64 : BitVec 64) else 3#64) =
      BitVec.ofNat 64 (if !c then 3 else 2) := by
  cases c <;> decide

private theorem bv64_ult_eq_decide (x y : BitVec 64) :
    x.ult y = decide (x.toNat < y.toNat) := by
  simp [BitVec.ult]

private theorem bv64_ule_eq_not_decide (x y : BitVec 64) :
    x.ule y = !decide (y.toNat < x.toNat) := by
  simp only [BitVec.ule]
  by_cases h : y.toNat < x.toNat
  · have h' : ¬ x.toNat ≤ y.toNat := by omega
    simp [h, h']
  · have h' : x.toNat ≤ y.toNat := by omega
    simp [h, h']

private theorem bv64_ugt_csel_eq (x y : BitVec 64) :
    (if x.ult y = true then y else x) =
      (if decide (y.toNat < x.toNat) = true then x else y) := by
  rw [bv64_ult_eq_decide]
  by_cases h1 : x.toNat < y.toNat
  · have h2 : ¬ y.toNat < x.toNat := by omega
    simp [h1, h2]
  · by_cases h2 : y.toNat < x.toNat
    · simp [h1, h2]
    · have heq : x = y := BitVec.eq_of_toNat_eq (by omega)
      subst heq; simp

private theorem bufCell_read_u64List_get4
    (base addr : BitVec 64) (xs : List (BitVec 64)) (off idx : Nat)
    (hAddr : addr = (base + BitVec.ofNat 64 (8 * off)) + (BitVec.ofNat 64 idx <<< 3))
    (hOff : off + 4 ≤ xs.length) (hIdx : idx < 4) (hBound : 8 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base .full (u64ListBytes xs)).read addr .w64 =
      some (.int .w64 (get4Bv (xs[off]'(by omega)) (xs[off + 1]'(by omega))
        (xs[off + 2]'(by omega)) (xs[off + 3]'(by omega)) idx)) := by
  have hShl : BitVec.ofNat 64 idx <<< 3 = BitVec.ofNat 64 (8 * idx) := bv64_ofNat_shl3 (by omega)
  have hA : addr = base + BitVec.ofNat 64 (8 * (off + idx)) := by
    rw [hAddr, hShl, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
  have hRead := bufCell_read_u64List_addr base addr .full xs (i := off + idx) hA (by omega) hBound
  rw [hRead]
  congr 1; congr 1
  match idx, hIdx with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

private theorem bufCell_read_u64List_get4_zero
    (base addr : BitVec 64) (xs : List (BitVec 64)) (idx : Nat)
    (hAddr : addr = base + (BitVec.ofNat 64 idx <<< 3))
    (hLen : 4 ≤ xs.length) (hIdx : idx < 4) (hBound : 8 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base .full (u64ListBytes xs)).read addr .w64 =
      some (.int .w64 (get4Bv (xs[0]'(by omega)) (xs[1]'(by omega))
        (xs[2]'(by omega)) (xs[3]'(by omega)) idx)) := by
  have hShl : BitVec.ofNat 64 idx <<< 3 = BitVec.ofNat 64 (8 * idx) := bv64_ofNat_shl3 (by omega)
  have hA : addr = base + BitVec.ofNat 64 (8 * idx) := by rw [hAddr, hShl]
  have hRead := bufCell_read_u64List_addr base addr .full xs (i := idx) hA (by omega) hBound
  rw [hRead]
  congr 1; congr 1
  match idx, hIdx with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

private theorem list_take4_eq_four (xs : List (BitVec 64)) (h : 4 ≤ xs.length) :
    xs.take 4 = [xs[0]'(by omega), xs[1]'(by omega), xs[2]'(by omega), xs[3]'(by omega)] := by
  match xs, h with
  | a0 :: a1 :: a2 :: a3 :: _, _ => rfl

private theorem list_drop_take4_eq_four (xs : List (BitVec 64)) (off : Nat)
    (h : off + 4 ≤ xs.length) :
    (xs.drop off).take 4 =
      [xs[off]'(by omega), xs[off + 1]'(by omega), xs[off + 2]'(by omega), xs[off + 3]'(by omega)] := by
  have h1 := list_take4_eq_four (xs.drop off) (by simp; omega)
  simpa [List.getElem_drop] using h1

private theorem small_b48_sort4
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr scratchPtr : BitVec 64) (xs sc0 : List (BitVec 64))
    (hLenLo : 8 ≤ xs.length) (hLenHi : xs.length ≤ 15)
    (hScLen : sc0.length = xs.length)
    (hScNoWrap : scratchPtr.toNat + 8 * xs.length < 2 ^ 64) :
    let len := xs.length
    let half := len / 2
    BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
      (fun out m' => out = .ret [] [] ∧
        ∃ ys sc' : List (BitVec 64),
          StableSortedByKey BitVec.toNat xs ys ∧
          sc'.length = len ∧
          m' = [.init ptr .full (u64ListBytes ys), .init scratchPtr .full (u64ListBytes sc')])
      48
      [.int .w64 scratchPtr,
       .int .w64 ptr,
       .int .w64 (BitVec.ofNat 64 len),
       .int .w64 (BitVec.ofNat 64 half),
       .int .w64 (BitVec.ofNat 64 (8 * half))]
      []
      [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc0)] := by
  intro len half
  have hLenDef : len = xs.length := rfl
  have hHalfDef : half = xs.length / 2 := rfl
  have hBound : 8 * len ≤ 2 ^ 64 := by omega
  have hHalfLo : 4 ≤ half := by omega
  have hHalfHi : half + 4 ≤ len := by omega
  let a0 := xs[0]'(by omega)
  let a1 := xs[1]'(by omega)
  let a2 := xs[2]'(by omega)
  let a3 := xs[3]'(by omega)
  let b0 := xs[half]'(by omega)
  let b1 := xs[half + 1]'(by omega)
  let b2 := xs[half + 2]'(by omega)
  let b3 := xs[half + 3]'(by omega)
  -- Right half sorting network indices & intermediates
  let rb01 : Bool := decide (b1.toNat < b0.toNat)
  let r_hi01 : Nat := if !rb01 then 1 else 0
  let r_lo01 : Nat := if rb01 then 1 else 0
  let rb23 : Bool := decide (b3.toNat < b2.toNat)
  let r_hi23 : Nat := if !rb23 then 3 else 2
  let r_lo23 : Nat := if rb23 then 3 else 2
  let rp0 := get4Bv b0 b1 b2 b3 r_lo01
  let rp1 := get4Bv b0 b1 b2 b3 r_hi01
  let rp2 := get4Bv b0 b1 b2 b3 r_lo23
  let rp3 := get4Bv b0 b1 b2 b3 r_hi23
  let rb_hi : Bool := decide (rp3.toNat < rp1.toNat)
  let rb_lo : Bool := decide (rp2.toNat < rp0.toNat)
  let r_x4 : Nat := if rb_hi then r_lo23 else r_hi01
  let r_m1i : Nat := if rb_lo then r_lo01 else r_x4
  let r_x8 : Nat := if rb_lo then r_hi01 else r_lo23
  let r_m2i : Nat := if rb_hi then r_hi23 else r_x8
  let rm1 := get4Bv b0 b1 b2 b3 r_m1i
  let rm2 := get4Bv b0 b1 b2 b3 r_m2i
  -- Left half sorting network indices & intermediates
  let lb01 : Bool := decide (a1.toNat < a0.toNat)
  let l_hi01 : Nat := if !lb01 then 1 else 0
  let l_lo01 : Nat := if lb01 then 1 else 0
  let lb23 : Bool := decide (a3.toNat < a2.toNat)
  let l_hi23 : Nat := if !lb23 then 3 else 2
  let l_lo23 : Nat := if lb23 then 3 else 2
  let lp0 := get4Bv a0 a1 a2 a3 l_lo01
  let lp1 := get4Bv a0 a1 a2 a3 l_hi01
  let lp2 := get4Bv a0 a1 a2 a3 l_lo23
  let lp3 := get4Bv a0 a1 a2 a3 l_hi23
  let lb_hi : Bool := decide (lp3.toNat < lp1.toNat)
  let lb_lo : Bool := decide (lp2.toNat < lp0.toNat)
  let l_x4 : Nat := if lb_hi then l_lo23 else l_hi01
  let l_m1i : Nat := if lb_lo then l_lo01 else l_x4
  let l_x8 : Nat := if lb_lo then l_hi01 else l_lo23
  let l_m2i : Nat := if lb_hi then l_hi23 else l_x8
  let lm1 := get4Bv a0 a1 a2 a3 l_m1i
  let lm2 := get4Bv a0 a1 a2 a3 l_m2i
  -- Helper offset equalities
  have hAddrOff : ∀ (base : BitVec 64) (off k : Nat),
      (base + BitVec.ofNat 64 (8 * off)) + BitVec.ofNat 64 (8 * k) =
        base + BitVec.ofNat 64 (8 * (off + k)) := fun base off k => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
  buf_enter
  -- Load b0, b1, b2, b3, a0, a1
  buf_pure 2
  buf_load 0
  · exact bufCell_read_u64List_addr ptr _ .full xs (i := half) rfl (by omega) hBound
  buf_pure 2
  buf_load 0
  · exact bufCell_read_u64List_addr ptr _ .full xs (i := half + 1) (hAddrOff ptr half 1) (by omega) hBound
  buf_pure 2
  buf_load 0
  · exact bufCell_read_u64List_addr ptr _ .full xs (i := half + 2) (hAddrOff ptr half 2) (by omega) hBound
  buf_pure 2
  buf_load 0
  · exact bufCell_read_u64List_addr ptr _ .full xs (i := half + 3) (hAddrOff ptr half 3) (by omega) hBound
  buf_load 0
  · exact bufCell_read_u64List_addr ptr _ .full xs (i := 0) (by simp) (by omega) hBound
  buf_pure 2
  buf_load 0
  · exact bufCell_read_u64List_addr ptr _ .full xs (i := 1) rfl (by omega) hBound
  -- Right half pair indices + 4 indexed loads
  buf_pure 8
  buf_pure 8
  buf_pure 4
  buf_load 0
  · exact bufCell_read_u64List_get4 ptr _ xs half r_hi01
      (by simp only [r_hi01, rb01, b0, b1, bv64_zext32_ite_01_rev, bv64_ult_eq_decide])
      hHalfHi (by dsimp only [r_hi01]; split <;> omega) hBound
  buf_pure 3
  buf_load 0
  · exact bufCell_read_u64List_get4 ptr _ xs half r_hi23
      (by simp only [r_hi23, rb23, b2, b3, bv64_ite_23_rev, bv64_ult_eq_decide])
      hHalfHi (by dsimp only [r_hi23]; split <;> omega) hBound
  buf_pure 4
  buf_load 0
  · exact bufCell_read_u64List_get4 ptr _ xs half r_lo01
      (by simp only [r_lo01, rb01, b0, b1, bv64_zext32_ite_01_rev, bv64_ule_eq_not_decide, Bool.not_not])
      hHalfHi (by dsimp only [r_lo01]; split <;> omega) hBound
  buf_pure 3
  buf_load 0
  · exact bufCell_read_u64List_get4 ptr _ xs half r_lo23
      (by simp only [r_lo23, rb23, b2, b3, bv64_ite_23_rev, bv64_ule_eq_not_decide, Bool.not_not])
      hHalfHi (by dsimp only [r_lo23]; split <;> omega) hBound
  -- Right half outer min/max + load a2, a3
  buf_pure 8
  buf_load 0
  · exact bufCell_read_u64List_addr ptr _ .full xs (i := 2) rfl (by omega) hBound
  buf_pure 2
  buf_load 0
  · exact bufCell_read_u64List_addr ptr _ .full xs (i := 3) rfl (by omega) hBound
  -- Right half mid indices + left half pair indices + 4 left indexed loads
  buf_pure 8
  buf_pure 8
  buf_pure 8
  buf_pure 2
  buf_load 0
  · exact bufCell_read_u64List_get4_zero ptr _ xs l_hi01
      (by simp only [l_hi01, lb01, a0, a1, bv64_zext32_ite_01_rev, bv64_ult_eq_decide])
      (by omega) (by dsimp only [l_hi01]; split <;> omega) hBound
  buf_pure 3
  buf_load 0
  · exact bufCell_read_u64List_get4_zero ptr _ xs l_hi23
      (by simp only [l_hi23, lb23, a2, a3, bv64_ite_23_rev, bv64_ult_eq_decide])
      (by omega) (by dsimp only [l_hi23]; split <;> omega) hBound
  buf_pure 4
  buf_load 0
  · exact bufCell_read_u64List_get4_zero ptr _ xs l_lo01
      (by simp only [l_lo01, lb01, a0, a1, bv64_zext32_ite_01_rev, bv64_ule_eq_not_decide, Bool.not_not])
      (by omega) (by dsimp only [l_lo01]; split <;> omega) hBound
  buf_pure 3
  buf_load 0
  · exact bufCell_read_u64List_get4_zero ptr _ xs l_lo23
      (by simp only [l_lo23, lb23, a2, a3, bv64_ite_23_rev, bv64_ule_eq_not_decide, Bool.not_not])
      (by omega) (by dsimp only [l_lo23]; split <;> omega) hBound
  -- Left half outer min/max + mid indices + final 4 mid loads & 8 stores
  have hR_hi01_lt : r_hi01 < 4 := by dsimp only [r_hi01]; split <;> omega
  have hR_lo01_lt : r_lo01 < 4 := by dsimp only [r_lo01]; split <;> omega
  have hR_hi23_lt : r_hi23 < 4 := by dsimp only [r_hi23]; split <;> omega
  have hR_lo23_lt : r_lo23 < 4 := by dsimp only [r_lo23]; split <;> omega
  have hL_hi01_lt : l_hi01 < 4 := by dsimp only [l_hi01]; split <;> omega
  have hL_lo01_lt : l_lo01 < 4 := by dsimp only [l_lo01]; split <;> omega
  have hL_hi23_lt : l_hi23 < 4 := by dsimp only [l_hi23]; split <;> omega
  have hL_lo23_lt : l_lo23 < 4 := by dsimp only [l_lo23]; split <;> omega
  have hR_hi01_bv : BitVec.zeroExtend 64 (if b1.ult b0 = true then 0#32 else 1#32) = BitVec.ofNat 64 r_hi01 := by
    simp only [r_hi01, rb01, bv64_zext32_ite_01_rev, bv64_ult_eq_decide]
  have hR_lo01_bv : BitVec.zeroExtend 64 (if b0.ule b1 = true then 0#32 else 1#32) = BitVec.ofNat 64 r_lo01 := by
    simp only [r_lo01, rb01, bv64_zext32_ite_01_rev, bv64_ule_eq_not_decide, Bool.not_not]
  have hR_hi23_bv : (if b3.ult b2 = true then 2#64 else 3#64) = BitVec.ofNat 64 r_hi23 := by
    simp only [r_hi23, rb23, bv64_ite_23_rev, bv64_ult_eq_decide]
  have hR_lo23_bv : (if b2.ule b3 = true then 2#64 else 3#64) = BitVec.ofNat 64 r_lo23 := by
    simp only [r_lo23, rb23, bv64_ite_23_rev, bv64_ule_eq_not_decide, Bool.not_not]
  have hL_hi01_bv : BitVec.zeroExtend 64 (if a1.ult a0 = true then 0#32 else 1#32) = BitVec.ofNat 64 l_hi01 := by
    simp only [l_hi01, lb01, bv64_zext32_ite_01_rev, bv64_ult_eq_decide]
  have hL_lo01_bv : BitVec.zeroExtend 64 (if a0.ule a1 = true then 0#32 else 1#32) = BitVec.ofNat 64 l_lo01 := by
    simp only [l_lo01, lb01, bv64_zext32_ite_01_rev, bv64_ule_eq_not_decide, Bool.not_not]
  have hL_hi23_bv : (if a3.ult a2 = true then 2#64 else 3#64) = BitVec.ofNat 64 l_hi23 := by
    simp only [l_hi23, lb23, bv64_ite_23_rev, bv64_ult_eq_decide]
  have hL_lo23_bv : (if a2.ule a3 = true then 2#64 else 3#64) = BitVec.ofNat 64 l_lo23 := by
    simp only [l_lo23, lb23, bv64_ite_23_rev, bv64_ule_eq_not_decide, Bool.not_not]
  buf_pure 8
  buf_pure 8
  buf_load 0
  · exact bufCell_read_u64List_get4_zero ptr _ xs l_m1i
      (by
        dsimp only [l_m1i, l_x4, lb_lo, lb_hi, lp0, lp1, lp2, lp3]
        rw [hL_lo01_bv, hL_lo23_bv, hL_hi01_bv, bv64_ult_eq_decide, bv64_ult_eq_decide,
          bv64_ite_ofNat, bv64_ite_ofNat])
      (by omega) (by dsimp only [l_m1i, l_x4]; split; { exact hL_lo01_lt }; { split <;> assumption }) hBound
  buf_pure 3
  buf_load 0
  · exact bufCell_read_u64List_get4 ptr _ xs half r_m1i
      (by
        dsimp only [r_m1i, r_x4, rb_lo, rb_hi, rp0, rp1, rp2, rp3]
        rw [hR_lo01_bv, hR_lo23_bv, hR_hi01_bv, bv64_ult_eq_decide, bv64_ult_eq_decide,
          bv64_ite_ofNat, bv64_ite_ofNat])
      hHalfHi (by dsimp only [r_m1i, r_x4]; split; { exact hR_lo01_lt }; { split <;> assumption }) hBound
  buf_pure 5
  buf_load 0
  · exact bufCell_read_u64List_get4 ptr _ xs half r_m2i
      (by
        dsimp only [r_m2i, r_x8, rb_lo, rb_hi, rp0, rp1, rp2, rp3]
        rw [hR_hi23_bv, hR_hi01_bv, hR_lo23_bv, bv64_ult_eq_decide, bv64_ult_eq_decide,
          bv64_ite_ofNat, bv64_ite_ofNat])
      hHalfHi (by dsimp only [r_m2i, r_x8]; split; { exact hR_hi23_lt }; { split <;> assumption }) hBound
  -- Store l_s0 at sc[0]
  buf_store 1
  · exact bufCell_write_u64List_addr scratchPtr _ sc0 (i := 0) _ (by simp) (by omega) (by omega)
  buf_pure 3
  buf_load 0
  · exact bufCell_read_u64List_get4_zero ptr _ xs l_m2i
      (by
        dsimp only [l_m2i, l_x8, lb_lo, lb_hi, lp0, lp1, lp2, lp3]
        rw [hL_hi23_bv, hL_hi01_bv, hL_lo23_bv, bv64_ult_eq_decide, bv64_ult_eq_decide,
          bv64_ite_ofNat, bv64_ite_ofNat])
      (by omega) (by dsimp only [l_m2i, l_x8]; split; { exact hL_hi23_lt }; { split <;> assumption }) hBound
  -- Store l_s3 at sc[3]
  buf_pure 2
  buf_store 1
  · exact bufCell_write_u64List_addr scratchPtr _ _ (i := 3) _ rfl (by simp [hScLen]; omega) (by simp [hScLen]; omega)
  -- Store l_s1, l_s2 at sc[1], sc[2]
  buf_pure 8
  buf_store 1
  · exact bufCell_write_u64List_addr scratchPtr _ _ (i := 1) _ rfl (by simp [hScLen]; omega) (by simp [hScLen]; omega)
  buf_pure 2
  buf_store 1
  · exact bufCell_write_u64List_addr scratchPtr _ _ (i := 2) _ rfl (by simp [hScLen]; omega) (by simp [hScLen]; omega)
  -- Store r_s0, r_s1, r_s2, r_s3 at sc[half..half+4)
  buf_pure 8
  buf_store 1
  · exact bufCell_write_u64List_addr scratchPtr _ _ (i := half) _ rfl (by simp [hScLen]; omega) (by simp [hScLen]; omega)
  buf_pure 2
  buf_store 1
  · exact bufCell_write_u64List_addr scratchPtr _ _ (i := half + 1) _ (hAddrOff scratchPtr half 1)
      (by simp [hScLen]; omega) (by simp [hScLen]; omega)
  buf_pure 2
  buf_store 1
  · exact bufCell_write_u64List_addr scratchPtr _ _ (i := half + 2) _ (hAddrOff scratchPtr half 2)
      (by simp [hScLen]; omega) (by simp [hScLen]; omega)
  buf_pure 2
  buf_store 1
  · exact bufCell_write_u64List_addr scratchPtr _ _ (i := half + 3) _ (hAddrOff scratchPtr half 3)
      (by simp [hScLen]; omega) (by simp [hScLen]; omega)
  buf_pure 2
  buf_br
  -- Verify left [0..4) and right [half..half+4) match `sort4NetIdx`
  let ls0 := if lb_lo then lp2 else lp0
  let ls3 := if lb_hi then lp1 else lp3
  let lb_mid : Bool := decide (lm2.toNat < lm1.toNat)
  let ls1 := if lb_mid then lm2 else lm1
  let ls2 := if lb_mid then lm1 else lm2
  let rs0 := if rb_lo then rp2 else rp0
  let rs3 := if rb_hi then rp1 else rp3
  let rb_mid : Bool := decide (rm2.toNat < rm1.toNat)
  let rs1 := if rb_mid then rm2 else rm1
  let rs2 := if rb_mid then rm1 else rm2
  have hNorm : ∀ x y : BitVec 64,
      (if x.ult y = true then x else y) = (if decide (x.toNat < y.toNat) = true then x else y) := fun x y => by
    rw [bv64_ult_eq_decide]
  have hLeftSort : StableSortedByKey BitVec.toNat (xs.take 4) [ls0, ls1, ls2, ls3] := by
    rw [list_take4_eq_four xs (by omega)]
    exact StableSortedByKey.of_sort4NetIdx a0 a1 a2 a3
  have hRightSort : StableSortedByKey BitVec.toNat ((xs.drop half).take 4) [rs0, rs1, rs2, rs3] := by
    rw [list_drop_take4_eq_four xs half hHalfHi]
    exact StableSortedByKey.of_sort4NetIdx b0 b1 b2 b3
  have hScTake : ∀ (s : List (BitVec 64)) (v0 v1 v2 v3 w0 w1 w2 w3 : BitVec 64),
      s.length = len →
      ((((((((s.set 0 v0).set 3 v3).set 1 v1).set 2 v2).set half w0).set (half + 1) w1).set (half + 2) w2).set (half + 3) w3).take 4 =
        [v0, v1, v2, v3] := by
    intro s v0 v1 v2 v3 w0 w1 w2 w3 hsLen
    refine List.ext_getElem (by simp [hsLen]; omega) fun i hi _ => ?_
    simp only [List.getElem_take]
    match i, hi with
    | 0, _ =>
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_set_ne (by omega), List.getElem_set_self]
      rfl
    | 1, _ =>
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_set_ne (by omega), List.getElem_set_self]
      rfl
    | 2, _ =>
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_set_self]
      rfl
    | 3, _ =>
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_set_self]
      rfl
  have hScDropTake : ∀ (s : List (BitVec 64)) (v0 v1 v2 v3 w0 w1 w2 w3 : BitVec 64),
      s.length = len →
      (((((((((s.set 0 v0).set 3 v3).set 1 v1).set 2 v2).set half w0).set (half + 1) w1).set (half + 2) w2).set (half + 3) w3).drop half).take 4 =
        [w0, w1, w2, w3] := by
    intro s v0 v1 v2 v3 w0 w1 w2 w3 hsLen
    refine List.ext_getElem (by simp [hsLen]; omega) fun i hi _ => ?_
    simp only [List.getElem_take, List.getElem_drop]
    match i, hi with
    | 0, _ => simp
    | 1, _ => simp
    | 2, _ => simp
    | 3, _ => simp
  refine small_b50_insort_left symAddr ab tls ptr scratchPtr xs _ 4
    (by omega) (by omega) (by simp [hScLen]) hScNoWrap (by omega) hHalfLo ?_ ?_
  · rw [hScTake sc0 _ _ _ _ _ _ _ _ hScLen]
    simpa only [ls0, ls1, ls2, ls3, lb_lo, lb_hi, lb_mid, lp0, lp1, lp2, lp3, lm1, lm2,
      bv64_ugt_csel_eq, hNorm] using hLeftSort
  · rw [hScDropTake sc0 _ _ _ _ _ _ _ _ hScLen]
    simpa only [rs0, rs1, rs2, rs3, rb_lo, rb_hi, rb_mid, rp0, rp1, rp2, rp3, rm1, rm2,
      bv64_ugt_csel_eq, hNorm] using hRightSort

public theorem ptsTo_u64List_extract_va_bound (base : BitVec 64) (dq : Dfrac)
    (xs : List (BitVec 64)) (hne : xs ≠ []) :
    ptsTo base dq (u64ListBytes xs) ⊢
      ⌜base.toNat + 8 * xs.length ≤ USER_VA_LIMIT⌝ ∗ ptsTo base dq (u64ListBytes xs) := by
  have hBsNe : u64ListBytes xs ≠ [] := by
    intro h0
    have hLen : (u64ListBytes xs).length = 8 * xs.length := u64ListBytes_length xs
    rw [h0] at hLen
    cases xs with
    | nil => exact hne rfl
    | cons _ _ => simp at hLen
  have hB : ptsTo base dq (u64ListBytes xs) ⊢ ⌜base.toNat + 8 * xs.length ≤ USER_VA_LIMIT⌝ := by
    rw [← u64ListBytes_length xs]
    exact AtomSep.ptsTo_va_bound hBsNe
  exact AtomSep.assert_pure_left hB

public theorem ptsToUninit_extract_va_bound (base : BitVec 64) (len : Nat) (hpos : 0 < len) :
    ptsToUninit base len ⊢ ⌜base.toNat + len ≤ USER_VA_LIMIT⌝ ∗ ptsToUninit base len :=
  AtomSep.assert_pure_left (AtomSep.ptsToUninit_va_bound hpos)

private theorem u64List_merge_ent (base : BitVec 64) (dq : Dfrac)
    (xs ys : List (BitVec 64)) (hBound : 8 * (xs.length + ys.length) ≤ 2 ^ 64) :
    (ptsTo base dq (u64ListBytes xs) ∗
      ptsTo (base + BitVec.ofNat 64 (8 * xs.length)) dq (u64ListBytes ys)) ⊢
      ptsTo base dq (u64ListBytes (xs ++ ys)) := by
  have h := u64Array_split_at base dq (xs ++ ys) xs.length (by simp) (by simp; omega)
  simp only [List.take_left, List.drop_left] at h
  exact Entails.of_eq h.symm

@[expose] public def opsAbsorbsUninitLoad : List Op → Bool
  | [] => false
  | .pure _ _ :: rest => opsAbsorbsUninitLoad rest
  | .load _ _ :: _ => true
  | .call _ _ _ :: _ => true
  | _ => false

public theorem elimUninit_wpOps_of_load
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {k : List Val → SepProp} :
    ∀ (ops : List Op) (env : List Val), opsAbsorbsUninitLoad ops = true →
      AtomSep.IPM.ElimUninit
        (wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit ops env k)
  | [], _, h => by simp [opsAbsorbsUninitLoad] at h
  | op :: rest, env, h => by
      cases op with
      | pure pop args =>
          exact @ProofLib.Core.V5.instElimUninitWpOpsPure SepProp
            (progArchN arm64V4Arch .erased P ext cfg onExit d) ext cfg ab onExit pop args rest env k
            (elimUninit_wpOps_of_load rest _ h)
      | load w a =>
          exact @ProofLib.Core.V5.instElimUninitWpOpsLoad SepProp
            (progArchN arm64V4Arch .erased P ext cfg onExit d) ext cfg ab onExit w a rest env k
      | call sym cc args =>
          exact @ProofLib.Core.V5.instElimUninitWpOpsProgCallN SepProp arm64V4Arch
            P ext cfg ab onExit d sym cc args rest env k inferInstance
      | _ => simp [opsAbsorbsUninitLoad] at h

/-- Materialize `ptsToUninit base (8 * n)` into an arbitrary `n`-element `u64` list directly
    before a `wpOps` whose head ops are `pure*` followed by a `.load` or `.call`. -/
public theorem wpOps_elimUninit_u64List
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {ops : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {n : Nat} {F : SepProp}
    (hOk : opsAbsorbsUninitLoad ops = true)
    (h : ∀ sc : List (BitVec 64), sc.length = n →
      (ptsTo base .full (u64ListBytes sc) ∗ F) ⊢
        wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit ops env k) :
    (ptsToUninit base (8 * n) ∗ F) ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit ops env k := by
  haveI := elimUninit_wpOps_of_load (P := P) (ext := ext) (cfg := cfg) (onExit := onExit) (d := d)
    (ab := ab) (k := k) ops env hOk
  exact ptsToUninit_elim_u64List h

/-- Materialize `ptsToUninit base (8 * n)` into an arbitrary `n`-element `u64` list directly
    before entering a `wpBlockTerm` whose head ops are `pure*` followed by a `.load` or `.call`. -/
public theorem wpBlockTerm_elimUninit_u64List
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop} {d : Nat}
    {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {blkId : BlockId} {args : List Val} {base : BitVec 64} {n : Nat} {F : SepProp}
    (hOk : (match fn.blocks[blkId]? with
      | some blk => opsAbsorbsUninitLoad blk.ops
      | none => false) = true)
    (h : ∀ sc : List (BitVec 64), sc.length = n →
      (ptsTo base .full (u64ListBytes sc) ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg fn ab
          post tailPost onExit blkId args) :
    (ptsToUninit base (8 * n) ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg fn ab
        post tailPost onExit blkId args := by
  have hStepEq := wpBlockTerm_eq_step (progArchN arm64V4Arch .erased P ext cfg onExit d)
    .erased ext cfg fn ab post tailPost onExit blkId args
  rw [hStepEq]
  cases hBlk : fn.blocks[blkId]? with
  | none => simp [hBlk] at hOk
  | some blk =>
      simp only [hBlk] at hOk
      have hStepSimp : wpBlockStep (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          fn ab post tailPost onExit
          (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg fn ab post tailPost onExit)
          blkId args =
          wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
            blk.ops args.reverse (fun env' =>
              wpTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext blkId
                (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg fn ab post tailPost onExit)
                post tailPost blk.term env') := by
        simp only [wpBlockStep, hBlk, progArchN, midArch, arm64V4Arch]
        exact emp_sepConj _
      rw [hStepSimp]
      haveI : AtomSep.IPM.ElimUninit
          (wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
            blk.ops args.reverse (fun env' =>
              wpTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext blkId
                (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg fn ab post tailPost onExit)
                post tailPost blk.term env')) :=
        elimUninit_wpOps_of_load blk.ops _ hOk
      exact ptsToUninit_elim_u64List fun sc hLen => by
        have h1 := h sc hLen
        rwa [hStepEq, hStepSimp] at h1

public theorem interpBufMem_two_init (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8)) :
    interpBufMem arm64V4Arch.logic [.init p1 dq1 bs1, .init p2 dq2 bs2] =
      (ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2) := by
  change (ptsTo p1 dq1 bs1 ∗ (ptsTo p2 dq2 bs2 ∗ emp)) = _
  rw [sepConj_emp]

private theorem sep_elim_pure_mid {φ : Prop} {A B C : SepProp}
    (h : φ → (A ∗ B ⊢ C)) : (A ∗ (⌜φ⌝ ∗ B)) ⊢ C :=
  Entails.trans (Entails.of_eq (by sep_perm)) (pure_sepConj_elim_left h)

private theorem reclaim_scratch_u64_ent (ptr scratchPtr : BitVec 64) (ys sc' : List (BitVec 64))
    (n scLen : Nat) (Rest : SepProp)
    (hSc'Len : sc'.length = n) (hle : n ≤ scLen) (hBound : 8 * scLen ≤ 2 ^ 64) :
    (ptsTo ptr .full (u64ListBytes ys) ∗
      ptsTo scratchPtr .full (u64ListBytes sc') ∗
      ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * n)) (8 * scLen - 8 * n) ∗ Rest) ⊢
      |==> (ptsTo ptr .full (u64ListBytes ys) ∗ ptsToUninit scratchPtr (8 * scLen) ∗ Rest) := by
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono (ptsTo_u64List_to_uninit scratchPtr sc') Entails.rfl)) ?_
  rw [hSc'Len]
  refine Entails.trans (sepConj_mono Entails.rfl (AtomSep.bupd_frame_r _ _)) ?_
  refine Entails.trans (AtomSep.bupd_frame_l _ _) ?_
  refine AtomSep.bupd_mono ?_
  refine Entails.trans (Entails.of_eq (show _ =
    (ptsToUninit scratchPtr (8 * n) ∗ ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * n)) (8 * scLen - 8 * n)) ∗
      (ptsTo ptr .full (u64ListBytes ys) ∗ Rest) by sep_perm)) ?_
  refine Entails.trans (sepConj_mono (ptsToUninit_merge_ent scratchPtr (8 * n) (8 * scLen) (by omega) hBound) Entails.rfl) ?_
  exact Entails.of_eq (by sep_perm)

/-- Tier-0 `MidProg` specification of the inlined `small_sort_general_with_scratch` path (`B1`)
    for `len ≤ 32`. Calls ONLY `sort8_stable` (`sym = 2`, `cc = 15`); does not touch
    `median3_rec`, `memcpy`, `drift::sort`, or self-recursive `quicksort`. -/
public theorem driftQuicksortU64_small_sort_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (ptr scratchPtr : BitVec 64) (xs : List (BitVec 64)) (scLen : Nat) (R : SepProp)
    (hLen : xs.length ≤ 32)
    (hScCap : 2 ≤ xs.length → xs.length + 16 ≤ scLen)
    (hScBound : 8 * scLen ≤ 2 ^ 63)
    (hP2 : P.fns 2 = none)
    (hSort8 : ∀ ys, ext.calls 2 15 (V4CallSpec.ofCallSpecExact 15 3 0 (sort8StableU64Spec .full ys)))
    (hPost : ∀ ys : List (BitVec 64), StableSortedByKey BitVec.toNat xs ys →
      (|==> (ptsTo ptr .full (u64ListBytes ys) ∗
        ptsToUninit scratchPtr (8 * scLen) ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗ R)) ⊢ post []) :
    (ptsTo ptr .full (u64ListBytes xs) ∗
      ptsToUninit scratchPtr (8 * scLen) ∗
      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗ R) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU64_l2 ab post tailPost onExit 1
        [.int .w64 scratchPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length)] := by
  have hLenLt64 : xs.length < 2 ^ 64 := by omega
  have hScLt64 : scLen < 2 ^ 64 := by omega
  -- Enter B1: `cmp len, #2; b.lo B76`
  prog_enter
  prog_steps_block
  by_cases hLt2 : xs.length < 2
  · -- `len < 2`: branch to B76 (ret [])
    have hCondTrue : (BitVec.ofNat 64 xs.length).ult 2#64 = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt64]
      exact decide_eq_true hLt2
    simp only [hCondTrue, ↓reduceIte]
    prog_steps_block
    refine Entails.trans ?_ (hPost xs (stableSortedByKey_of_lt_two hLt2))
    exact AtomSep.bupd_intro _
  · -- `2 ≤ len ≤ 32`: branch to B2
    have hGe2 : 2 ≤ xs.length := by omega
    have hScGe : xs.length + 16 ≤ scLen := hScCap hGe2
    have hCondFalse : (BitVec.ofNat 64 xs.length).ult 2#64 = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt64]
      exact decide_eq_false (by omega)
    simp only [hCondFalse, Bool.false_eq_true, ↓reduceIte]
    -- Extract VA bound on scratch buffer so `scratchPtr.toNat + 8 * xs.length < 2 ^ 64`
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono (ptsToUninit_extract_va_bound scratchPtr (8 * scLen) (by omega)) Entails.rfl)) ?_
    refine Entails.trans (Entails.of_eq (show _ =
      ptsTo ptr .full (u64ListBytes xs) ∗
        (⌜scratchPtr.toNat + 8 * scLen ≤ USER_VA_LIMIT⌝ ∗
          (ptsToUninit scratchPtr (8 * scLen) ∗ ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗ R)) by sep_perm)) ?_
    refine sep_elim_pure_mid fun hScVa => ?_
    have hScNoWrap : scratchPtr.toNat + 8 * xs.length < 2 ^ 64 := by
      have : USER_VA_LIMIT = 2 ^ 48 := rfl
      omega
    -- B2: load `scratchCap` from `ab 0 + 16`, check `scLen < len + 16`
    prog_enter
    prog_steps_block
    have hAdd16 : BitVec.ofNat 64 xs.length + 16#64 = BitVec.ofNat 64 (xs.length + 16) := by
      rw [← BitVec.ofNat_add]
    have hCapOk : (BitVec.ofNat 64 scLen).ult (BitVec.ofNat 64 xs.length + 16#64) = false := by
      rw [hAdd16]
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hScLt64,
        Nat.mod_eq_of_lt (show xs.length + 16 < 2 ^ 64 by omega)]
      exact decide_eq_false (by omega)
    simp only [hCapOk, Bool.false_eq_true, ↓reduceIte]
    -- B3: compute `half = len >>> 1`, `halfBytes = half <<< 3`, branch `len ≤ 15`
    prog_enter
    prog_steps_block
    have hHalfBv : BitVec.ofNat 64 xs.length >>> 1 = BitVec.ofNat 64 (xs.length / 2) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt64,
        Nat.mod_eq_of_lt (show xs.length / 2 < 2 ^ 64 by omega)]
      omega
    have hHalfBytesBv : (BitVec.ofNat 64 xs.length >>> 1) <<< 3 = BitVec.ofNat 64 (8 * (xs.length / 2)) := by
      rw [hHalfBv, bv64_ofNat_shl3 (by omega)]
    by_cases hLe15 : xs.length ≤ 15
    · -- `2 ≤ len ≤ 15`: branch to B47
      have hCondLe15 : (BitVec.ofNat 64 xs.length).ule 15#64 = true := by
        simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt64]
        exact decide_eq_true hLe15
      simp only [hCondLe15, ↓reduceIte]
      -- B47: branch `len ≤ 7` -> B49 else B48
      prog_enter
      prog_steps_block
      -- Split scratch into `8 * len` + `8 * scLen - 8 * len` and materialize `sc0`
      refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono
        (ptsToUninit_split_ent scratchPtr (8 * xs.length) (8 * scLen) (by omega) (by omega)) Entails.rfl)) ?_
      refine Entails.trans (Entails.of_eq (show _ =
        ptsToUninit scratchPtr (8 * xs.length) ∗
          (ptsTo ptr .full (u64ListBytes xs) ∗
            ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * scLen - 8 * xs.length) ∗
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗ R) by sep_perm)) ?_
      by_cases hLe7 : xs.length ≤ 7
      · have hCondLe7 : (BitVec.ofNat 64 xs.length).ule 7#64 = true := by
          simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt64]
          exact decide_eq_true hLe7
        simp only [hCondLe7, ↓reduceIte]
        rw [hHalfBytesBv, hHalfBv]
        refine wpBlockTerm_elimUninit_u64List ?_ fun sc0 hSc0Len => ?_
        · decide
        refine Entails.trans (Entails.of_eq (show _ =
          interpBufMem arm64V4Arch.logic [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc0)] ∗
            (ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * scLen - 8 * xs.length) ∗
              ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗ R) by
          rw [interpBufMem_two_init]; sep_perm)) ?_
        refine wpBlockTerm_of_bufReaches_empty
          (F := ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * scLen - 8 * xs.length) ∗
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗ R)
          (small_b49_init1 ext.symAddr ab cfg.tlsBase ptr scratchPtr xs sc0 hGe2 hLe7 hSc0Len hScNoWrap)
          (fun _ _ _ _ ⟨hOut, _⟩ => by cases hOut)
          (fun vals _ m' ⟨hOut, ys, sc', hSort, hSc'Len, hM'⟩ => by
            cases hOut; subst hM'
            rw [interpBufMem_two_init]
            refine Entails.trans ?_ (hPost ys hSort)
            refine Entails.trans (Entails.of_eq (by sep_perm)) ?_
            exact reclaim_scratch_u64_ent ptr scratchPtr ys sc' xs.length scLen
              (ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗ R) hSc'Len (by omega) (by omega))
      · have hCondGt7 : (BitVec.ofNat 64 xs.length).ule 7#64 = false := by
          simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt64]
          exact decide_eq_false (by omega)
        simp only [hCondGt7, Bool.false_eq_true, ↓reduceIte]
        rw [hHalfBytesBv, hHalfBv]
        refine wpBlockTerm_elimUninit_u64List ?_ fun sc0 hSc0Len => ?_
        · decide
        refine Entails.trans (Entails.of_eq (show _ =
          interpBufMem arm64V4Arch.logic [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc0)] ∗
            (ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * scLen - 8 * xs.length) ∗
              ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗ R) by
          rw [interpBufMem_two_init]; sep_perm)) ?_
        refine wpBlockTerm_of_bufReaches_empty
          (F := ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * scLen - 8 * xs.length) ∗
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗ R)
          (small_b48_sort4 ext.symAddr ab cfg.tlsBase ptr scratchPtr xs sc0 (by omega) hLe15 hSc0Len hScNoWrap)
          (fun _ _ _ _ ⟨hOut, _⟩ => by cases hOut)
          (fun vals _ m' ⟨hOut, ys, sc', hSort, hSc'Len, hM'⟩ => by
            cases hOut; subst hM'
            rw [interpBufMem_two_init]
            refine Entails.trans ?_ (hPost ys hSort)
            refine Entails.trans (Entails.of_eq (by sep_perm)) ?_
            exact reclaim_scratch_u64_ent ptr scratchPtr ys sc' xs.length scLen
              (ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗ R) hSc'Len (by omega) (by omega))
    · -- `16 ≤ len ≤ 32`: branch to B4 (two `sort8_stable` calls -> B50 with `initS = 8`)
      have hGe16 : 16 ≤ xs.length := by omega
      have hCondGt15 : (BitVec.ofNat 64 xs.length).ule 15#64 = false := by
        simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt64]
        exact decide_eq_false (by omega)
      simp only [hCondGt15, Bool.false_eq_true, ↓reduceIte]
      let half := xs.length / 2
      have hHalfLo : 8 ≤ half := by omega
      have hHalfHi : half + 8 ≤ xs.length := by omega
      -- Split `xs` into 4 parts: `[0..8)`, `[8..half)`, `[half..half+8)`, `[half+8..len)`
      have hXsSplit1 := u64Array_split_at ptr .full xs half (by omega) (by omega)
      have hXsSplitL := u64Array_split_at ptr .full (xs.take half) 8 (by simp; omega) (by simp; omega)
      have hXsSplitR := u64Array_split_at (ptr + BitVec.ofNat 64 (8 * half)) .full (xs.drop half) 8
        (by simp; omega) (by simp; omega)
      have hTake8 : (xs.take half).take 8 = xs.take 8 := by rw [List.take_take, Nat.min_eq_left hHalfLo]
      rw [hTake8] at hXsSplitL
      -- Split scratch `8 * scLen` into `[0..8*len)` + `[8*len..8*len+64)` + `[8*len+64..8*len+128)` + tail
      -- and split `[0..8*len)` into `[0..64)` + `[64..8*half)` + `[8*half..8*half+64)` + `[8*half+64..8*len)`
      have hScSplitA := ptsToUninit_split_ent scratchPtr (8 * xs.length) (8 * scLen) (by omega) (by omega)
      have hScSplitB := ptsToUninit_split_ent (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) 64
        (8 * scLen - 8 * xs.length) (by omega) (by omega)
      have hScSplitC := ptsToUninit_split_ent
        ((scratchPtr + BitVec.ofNat 64 (8 * xs.length)) + 64#64) 64
        (8 * scLen - 8 * xs.length - 64) (by omega) (by omega)
      have hScSplitL := ptsToUninit_split_ent scratchPtr (8 * half) (8 * xs.length) (by omega) (by omega)
      have hScSplitL0 := ptsToUninit_split_ent scratchPtr 64 (8 * half) (by omega) (by omega)
      have hScSplitR0 := ptsToUninit_split_ent (scratchPtr + BitVec.ofNat 64 (8 * half)) 64
        (8 * xs.length - 8 * half) (by omega) (by omega)
      -- Apply splits to hypothesis
      refine Entails.trans (sepConj_mono (Entails.of_eq hXsSplit1) (sepConj_mono hScSplitA Entails.rfl)) ?_
      refine Entails.trans (sepConj_mono (sepConj_mono (Entails.of_eq hXsSplitL) (Entails.of_eq hXsSplitR))
        (sepConj_mono (sepConj_mono hScSplitL hScSplitB) Entails.rfl)) ?_
      refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono
        (sepConj_mono (sepConj_mono hScSplitL0 hScSplitR0) (sepConj_mono Entails.rfl hScSplitC)) Entails.rfl)) ?_
      -- Enter B4
      prog_enter
      prog_steps_block
      -- Materialize the two uninit scratch gaps `g1` (`half - 8`) and `g2` (`len - half - 8`)
      -- while standing right before `Op.call 2 15` (`instElimUninitWpOpsProgCallN`).
      have hGap1Eq : 8 * half - 64 = 8 * (half - 8) := by omega
      have hGap2Eq : 8 * xs.length - 8 * half - 64 = 8 * (xs.length - half - 8) := by omega
      rw [hGap1Eq, hGap2Eq]
      refine Entails.trans (Entails.of_eq (show _ =
        ptsToUninit (scratchPtr + 64#64) (8 * (half - 8)) ∗
          (ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * half) + 64#64) (8 * (xs.length - half - 8)) ∗
            ((ptsTo ptr .full (u64ListBytes (xs.take 8)) ∗
                ptsTo (ptr + BitVec.ofNat 64 (8 * 8)) .full (u64ListBytes ((xs.take half).drop 8))) ∗
              (ptsTo (ptr + BitVec.ofNat 64 (8 * half)) .full (u64ListBytes ((xs.drop half).take 8)) ∗
                ptsTo (ptr + BitVec.ofNat 64 (8 * half) + BitVec.ofNat 64 (8 * 8)) .full (u64ListBytes ((xs.drop half).drop 8)))) ∗
            (ptsToUninit scratchPtr 64 ∗
              ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * half)) 64 ∗
              ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) 64 ∗
              ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length) + 64#64) 64 ∗
              ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length) + 64#64 + 64#64)
                (8 * scLen - 8 * xs.length - 64 - 64)) ∗
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗ R) by sep_perm)) ?_
      refine wpOps_elimUninit_u64List ?_ fun g1 hG1Len => ?_
      · rfl
      refine Entails.trans (Entails.of_eq (show _ =
        ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * half) + 64#64) (8 * (xs.length - half - 8)) ∗
          (ptsTo (scratchPtr + 64#64) .full (u64ListBytes g1) ∗
            ((ptsTo ptr .full (u64ListBytes (xs.take 8)) ∗
                ptsTo (ptr + BitVec.ofNat 64 (8 * 8)) .full (u64ListBytes ((xs.take half).drop 8))) ∗
              (ptsTo (ptr + BitVec.ofNat 64 (8 * half)) .full (u64ListBytes ((xs.drop half).take 8)) ∗
                ptsTo (ptr + BitVec.ofNat 64 (8 * half) + BitVec.ofNat 64 (8 * 8)) .full (u64ListBytes ((xs.drop half).drop 8)))) ∗
            (ptsToUninit scratchPtr 64 ∗
              ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * half)) 64 ∗
              ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) 64 ∗
              ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length) + 64#64) 64 ∗
              ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length) + 64#64 + 64#64)
                (8 * scLen - 8 * xs.length - 64 - 64)) ∗
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗ R) by sep_perm)) ?_
      refine wpOps_elimUninit_u64List ?_ fun g2 hG2Len => ?_
      · rfl
      -- Call 1: `sort8_stable(ptr, scratchPtr, scratchPtr + 8 * len)`
      have hLenShl3 : BitVec.ofNat 64 xs.length <<< 3 = BitVec.ofNat 64 (8 * xs.length) :=
        bv64_ofNat_shl3 (by omega)
      rw [hLenShl3]
      prog_ext_call! (hSort8 (xs.take 8)) => _
      · simp; omega
      -- Unpack Call 1 postcondition
      dsimp only [CallSpec.a64, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun ys0 => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hSort0 => ?_
      have hYs0Len : ys0.length = 8 := by
        have := hSort0.length_eq; simp at this; omega
      -- Call 2: `sort8_stable(ptr + 8 * half, scratchPtr + 8 * half, scratchPtr + 8 * len + 64)`
      prog_steps_block
      rw [hHalfBytesBv]
      prog_ext_call! (hSort8 ((xs.drop half).take 8)) => _
      · simp; omega
      -- Unpack Call 2 postcondition
      dsimp only [CallSpec.a64, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun ys1 => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hSort1 => ?_
      have hYs1Len : ys1.length = 8 := by
        have := hSort1.length_eq; simp at this; omega
      -- Step to B50 (`initS = 8`)
      prog_steps_block
      -- Reassemble `ptsTo ptr .full (u64ListBytes xs)` and `ptsTo scratchPtr .full (u64ListBytes (ys0 ++ g1 ++ ys1 ++ g2))`
      let scL := ys0 ++ g1
      let scR := ys1 ++ g2
      let sc := scL ++ scR
      have hScLLen : scL.length = half := by simp [scL, hYs0Len, hG1Len]; omega
      have hScRLen : scR.length = xs.length - half := by simp [scR, hYs1Len, hG2Len]; omega
      have hScFullLen : sc.length = xs.length := by simp [sc, hScLLen, hScRLen]; omega
      have hMergeScL : (ptsTo scratchPtr .full (u64ListBytes ys0) ∗
          ptsTo (scratchPtr + 64#64) .full (u64ListBytes g1)) ⊢
          ptsTo scratchPtr .full (u64ListBytes scL) := by
        simpa [hYs0Len] using u64List_merge_ent scratchPtr .full ys0 g1 (by omega)
      have hMergeScR : (ptsTo (scratchPtr + BitVec.ofNat 64 (8 * half)) .full (u64ListBytes ys1) ∗
          ptsTo (scratchPtr + BitVec.ofNat 64 (8 * half) + 64#64) .full (u64ListBytes g2)) ⊢
          ptsTo (scratchPtr + BitVec.ofNat 64 (8 * half)) .full (u64ListBytes scR) := by
        simpa [hYs1Len] using u64List_merge_ent (scratchPtr + BitVec.ofNat 64 (8 * half)) .full ys1 g2 (by omega)
      have hMergeSc : (ptsTo scratchPtr .full (u64ListBytes scL) ∗
          ptsTo (scratchPtr + BitVec.ofNat 64 (8 * half)) .full (u64ListBytes scR)) ⊢
          ptsTo scratchPtr .full (u64ListBytes sc) := by
        simpa [hScLLen] using u64List_merge_ent scratchPtr .full scL scR (by omega)
      -- Reassemble `ptr` from its 4 pieces
      have hMergePtr : (ptsTo ptr .full (u64ListBytes (xs.take 8)) ∗
          ptsTo (ptr + BitVec.ofNat 64 (8 * 8)) .full (u64ListBytes ((xs.take half).drop 8)) ∗
          ptsTo (ptr + BitVec.ofNat 64 (8 * half)) .full (u64ListBytes ((xs.drop half).take 8)) ∗
          ptsTo (ptr + BitVec.ofNat 64 (8 * half) + BitVec.ofNat 64 (8 * 8)) .full (u64ListBytes ((xs.drop half).drop 8))) ⊢
          ptsTo ptr .full (u64ListBytes xs) := by
        rw [hXsSplit1, hXsSplitL, hXsSplitR]
        exact Entails.of_eq (by sep_perm)
      -- Reassemble trailing scratch `[8*len .. 8*scLen)`
      have hMergeTrail : (ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) 64 ∗
          ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length) + 64#64) 64 ∗
          ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length) + 64#64 + 64#64)
            (8 * scLen - 8 * xs.length - 64 - 64)) ⊢
          ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * scLen - 8 * xs.length) := by
        have hM1 := ptsToUninit_merge_ent (scratchPtr + BitVec.ofNat 64 (8 * xs.length) + 64#64) 64
          (8 * scLen - 8 * xs.length - 64) (by omega) (by omega)
        have hM2 := ptsToUninit_merge_ent (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) 64
          (8 * scLen - 8 * xs.length) (by omega) (by omega)
        refine Entails.trans (sepConj_mono Entails.rfl hM1) hM2
      -- Combine into `[ptr, scratchPtr]` + frame `F` and invoke `small_b50_insort_left` (with `initS = 8`)
      have hLeft8 : StableSortedByKey BitVec.toNat (xs.take 8) (sc.take 8) := by
        have hT : sc.take 8 = ys0 := by
          simp only [sc, scL, List.append_assoc]
          rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        rw [hT]; exact hSort0
      have hRight8 : StableSortedByKey BitVec.toNat ((xs.drop half).take 8) ((sc.drop half).take 8) := by
        have hD : sc.drop half = scR := by simp [sc, hScLLen]
        have hT : scR.take 8 = ys1 := by
          simp only [scR]; rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        rw [hD, hT]; exact hSort1
      -- Rearrange resources to `interpBufMem [ptr, sc] ∗ (trail ∗ ab0+16 ∗ R)`
      refine Entails.trans (Entails.of_eq (show _ =
        (ptsTo ptr .full (u64ListBytes (xs.take 8)) ∗
          ptsTo (ptr + BitVec.ofNat 64 (8 * 8)) .full (u64ListBytes ((xs.take half).drop 8)) ∗
          ptsTo (ptr + BitVec.ofNat 64 (8 * half)) .full (u64ListBytes ((xs.drop half).take 8)) ∗
          ptsTo (ptr + BitVec.ofNat 64 (8 * half) + BitVec.ofNat 64 (8 * 8)) .full (u64ListBytes ((xs.drop half).drop 8))) ∗
        ((ptsTo scratchPtr .full (u64ListBytes ys0) ∗
            ptsTo (scratchPtr + 64#64) .full (u64ListBytes g1)) ∗
          (ptsTo (scratchPtr + BitVec.ofNat 64 (8 * half)) .full (u64ListBytes ys1) ∗
            ptsTo (scratchPtr + BitVec.ofNat 64 (8 * half) + 64#64) .full (u64ListBytes g2))) ∗
        ((ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) 64 ∗
            ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length) + 64#64) 64 ∗
            ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length) + 64#64 + 64#64)
              (8 * scLen - 8 * xs.length - 64 - 64)) ∗
          ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗ R) by sep_perm)) ?_
      refine Entails.trans (sepConj_mono hMergePtr
        (sepConj_mono (Entails.trans (sepConj_mono hMergeScL hMergeScR) hMergeSc)
          (sepConj_mono hMergeTrail Entails.rfl))) ?_
      refine Entails.trans (Entails.of_eq (show _ =
        interpBufMem arm64V4Arch.logic [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc)] ∗
          (ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * scLen - 8 * xs.length) ∗
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗ R) by
        rw [interpBufMem_two_init]; sep_perm)) ?_
      rw [hHalfBv]
      refine wpBlockTerm_of_bufReaches_empty
        (F := ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * scLen - 8 * xs.length) ∗
          ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗ R)
        (small_b50_insort_left ext.symAddr ab cfg.tlsBase ptr scratchPtr xs sc 8
          (by omega) hLen hScFullLen hScNoWrap (by omega) hHalfLo hLeft8 hRight8)
        (fun _ _ _ _ ⟨hOut, _⟩ => by cases hOut)
        (fun vals _ m' ⟨hOut, ys, sc', hSort, hSc'Len, hM'⟩ => by
          cases hOut; subst hM'
          rw [interpBufMem_two_init]
          refine Entails.trans ?_ (hPost ys hSort)
          refine Entails.trans (Entails.of_eq (by sep_perm)) ?_
          exact reclaim_scratch_u64_ent ptr scratchPtr ys sc' xs.length scLen
            (ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗ R) hSc'Len (by omega) (by omega))

end VerifiedLibraries.RustStd.Sort
