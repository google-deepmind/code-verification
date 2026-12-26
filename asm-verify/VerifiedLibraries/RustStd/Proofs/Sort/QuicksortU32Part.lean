/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortDefs
public import VerifiedLibraries.RustStd.Generated.Sort.QuicksortU32Decomp
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortV5Helpers
import VerifiedLibraries.RustStd.Proofs.Pure.IpnsortPure

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open AtomSep ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Generated.Sort.QuicksortU32Decomp

/-! ## Private Bitvector & Memory Helpers for `u32` Arrays in Tier-0 `MidProg` -/

private theorem ptsTo_u32List_noWrap (ptr : BitVec 64) (dq : Dfrac) (xs : List (BitVec 32))
    (hne : 0 < xs.length) :
    ptsTo ptr dq (u32ListBytes xs) ⊢
      ⌜ptr.toNat + 4 * xs.length ≤ 2 ^ 48⌝ ∗ ptsTo ptr dq (u32ListBytes xs) := by
  have hbsNe : u32ListBytes xs ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [u32ListBytes_length, List.length_nil] at hlen
    omega
  rw [← pers_and_eq_sepConj]
  refine sepAnd_intro ?_ Entails.rfl
  refine Entails.trans (ptsTo_va_bound hbsNe) ?_
  apply pure_elim; intro hVa
  rw [u32ListBytes_length] at hVa
  exact pure_intro (by simpa [Arm64.USER_VA_LIMIT] using hVa)

private theorem bv64_ptr_ult_iff {ptr : BitVec 64} {n i j : Nat}
    (hNoWrap : ptr.toNat + 4 * n ≤ 2 ^ 48) (hi : i ≤ n) (hj : j ≤ n) :
    ((ptr + BitVec.ofNat 64 (4 * i)).ult (ptr + BitVec.ofNat 64 (4 * j)) = true) ↔ i < j := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem bv64_ptr_eq_iff {ptr : BitVec 64} {n i j : Nat}
    (hNoWrap : ptr.toNat + 4 * n ≤ 2 ^ 48) (hi : i ≤ n) (hj : j ≤ n) :
    (ptr + BitVec.ofNat 64 (4 * i) = ptr + BitVec.ofNat 64 (4 * j)) ↔ i = j := by
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
    omega
  · intro h; subst h; rfl

private theorem bv64_ptr_add_neg4 (ptr : BitVec 64) {i : Nat} (hi : 1 ≤ i) :
    (ptr + BitVec.ofNat 64 (4 * i)) + 0xfffffffffffffffc#64 =
      ptr + BitVec.ofNat 64 (4 * (i - 1)) := by
  have h4 : (4 : Nat) * i = 4 * (i - 1) + 4 := by omega
  rw [h4, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc]
  have h0 : BitVec.ofNat 64 4 + 0xfffffffffffffffc#64 = 0#64 := by decide
  rw [h0, BitVec.add_zero]

private theorem bv64_ptr_sub_4 (ptr : BitVec 64) {i : Nat} (hi : 1 ≤ i) :
    (ptr + BitVec.ofNat 64 (4 * i)) - 4#64 = ptr + BitVec.ofNat 64 (4 * (i - 1)) := by
  have h4 : (4 : Nat) * i = 4 * (i - 1) + 4 := by omega
  rw [h4, BitVec.ofNat_add]
  bv_omega

private theorem bv64_ptr_add_4 (ptr : BitVec 64) (i : Nat) :
    (ptr + BitVec.ofNat 64 (4 * i)) + 4#64 = ptr + BitVec.ofNat 64 (4 * (i + 1)) := by
  have h4 : (4 : Nat) * (i + 1) = 4 * i + 4 := by omega
  rw [h4, BitVec.ofNat_add, BitVec.add_assoc]

private theorem bv64_ptr_add_8 (ptr : BitVec 64) (i : Nat) :
    (ptr + BitVec.ofNat 64 (4 * i)) + 8#64 = ptr + BitVec.ofNat 64 (4 * (i + 2)) := by
  have h4 : (4 : Nat) * (i + 2) = 4 * i + 8 := by omega
  rw [h4, BitVec.ofNat_add, BitVec.add_assoc]

private theorem bv64_ptr4_add_shl2 (ptr : BitVec 64) {i : Nat} (hi : 4 * i < 2 ^ 64) :
    (ptr + 4#64) + (BitVec.ofNat 64 i <<< 2) = ptr + BitVec.ofNat 64 (4 * (1 + i)) := by
  rw [bv64_ofNat_shl2 hi]
  have h4 : (4 : Nat) * (1 + i) = 4 + 4 * i := by omega
  rw [h4, BitVec.ofNat_add, BitVec.add_assoc]

private theorem bv64_add_not_eq_sub_sub1 {len mid : Nat} (hmid : mid < len) (hlen : len < 2 ^ 64) :
    BitVec.ofNat 64 len + ~~~(BitVec.ofNat 64 mid) = BitVec.ofNat 64 (len - 1 - mid) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

private theorem wpOps_load_u32List
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {d : Nat} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {ptr : BitVec 64} {dq : Dfrac} {xs : List (BitVec 32)} {i : Nat} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = ptr + BitVec.ofNat 64 (4 * i))
    (hi : i < xs.length)
    (hCont : (ptsTo ptr dq (u32ListBytes xs) ∗ F) ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
        ext cfg ab onExit rest (.int .w32 xs[i] :: env) k) :
    (ptsTo ptr dq (u32ListBytes xs) ∗ F) ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
        ext cfg ab onExit (.load .w32 addrVar :: rest) env k := by
  refine wpOps_load_slice_erased
    (A := progArchN arm64V4Arch .erased P ext cfg onExit d) (w := .w32) (off := 4 * i)
    hAddr ?_ ?_
  · rw [u32ListBytes_length]; change 4 * i + 4 ≤ 4 * xs.length; omega
  · change (ptsTo ptr dq (u32ListBytes xs) ∗ F) ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit rest
        (Val.decodeLE .w32 (((u32ListBytes xs).drop (4 * i)).take 4) :: env) k
    rw [u32ListBytes_drop_take_four xs hi, val_decodeLE_w32_leBytes32]
    exact hCont

private theorem wpOps_store_u32List
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {d : Nat} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {ptr : BitVec 64} {xs : List (BitVec 32)} {i : Nat} {v : BitVec 32} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = ptr + BitVec.ofNat 64 (4 * i))
    (hVal : envGet env valVar = .int .w32 v)
    (hi : i < xs.length)
    (hBound : 4 * xs.length ≤ 2 ^ 64)
    (hCont : (ptsTo ptr .full (u32ListBytes (xs.set i v)) ∗ F) ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
        ext cfg ab onExit rest env k) :
    (ptsTo ptr .full (u32ListBytes xs) ∗ F) ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
        ext cfg ab onExit (.store .w32 addrVar valVar :: rest) env k := by
  have hSplit1 := u32Array_split3 ptr .full xs i hi hBound
  have hSplit2 : ptsTo ptr .full (u32ListBytes (xs.set i v)) =
      ptsTo ptr .full (u32ListBytes (xs.take i)) ∗
      ptsTo (ptr + BitVec.ofNat 64 (4 * i)) .full (Arm64.leBytes32 v) ∗
      ptsTo (ptr + BitVec.ofNat 64 (4 * (i + 1))) .full (u32ListBytes (xs.drop (i + 1))) := by
    have h := u32Array_split3 ptr .full (xs.set i v) i (by simp [hi]) (by simp [hBound])
    simp only [List.take_set_of_le (Nat.le_refl i), List.getElem_set_self,
      List.drop_set_of_lt (Nat.lt_succ_self i)] at h
    exact h
  refine wpOps_store_full_pulled_erased
    (A := progArchN arm64V4Arch .erased P ext cfg onExit d) (w := .w32)
    (a := ptr + BitVec.ofNat 64 (4 * i))
    (oldBs := Arm64.leBytes32 xs[i])
    (v := .int .w32 v)
    (F := ptsTo ptr .full (u32ListBytes (xs.take i)) ∗
          ptsTo (ptr + BitVec.ofNat 64 (4 * (i + 1))) .full (u32ListBytes (xs.drop (i + 1))) ∗ F)
    ?_ hAddr hVal (by exact leBytes32_len _) ?_
  · show ptsTo ptr .full (u32ListBytes xs) ∗ F =
      ptsTo (ptr + BitVec.ofNat 64 (4 * i)) .full (Arm64.leBytes32 xs[i]) ∗
      (ptsTo ptr .full (u32ListBytes (xs.take i)) ∗
       ptsTo (ptr + BitVec.ofNat 64 (4 * (i + 1))) .full (u32ListBytes (xs.drop (i + 1))) ∗ F)
    rw [hSplit1]; sep_perm
  · show (ptsTo (ptr + BitVec.ofNat 64 (4 * i)) .full (Val.encodeLE .w32 (.int .w32 v)) ∗
          (ptsTo ptr .full (u32ListBytes (xs.take i)) ∗
           ptsTo (ptr + BitVec.ofNat 64 (4 * (i + 1))) .full (u32ListBytes (xs.drop (i + 1))) ∗ F)) ⊢ _
    rw [val_encodeLE_w32]
    have hEq : (ptsTo (ptr + BitVec.ofNat 64 (4 * i)) .full (Arm64.leBytes32 v) ∗
        (ptsTo ptr .full (u32ListBytes (xs.take i)) ∗
         ptsTo (ptr + BitVec.ofNat 64 (4 * (i + 1))) .full (u32ListBytes (xs.drop (i + 1))) ∗ F)) =
        (ptsTo ptr .full (u32ListBytes (xs.set i v)) ∗ F) := by
      rw [hSplit2]; sep_perm
    rw [hEq]
    exact hCont

private theorem listSwap_eq_set_set {α : Type} (xs : List α) (i j : Nat)
    (hi : i < xs.length) (hj : j < xs.length) :
    (xs.set i xs[j]).set j xs[i] = Pure.listSwap xs i j := by
  simp [Pure.listSwap, hi, hj]

private theorem bv64_cinc_le (lt : Nat) (piv elem : BitVec 32) :
    (if piv.ult elem = true then BitVec.ofNat 64 lt else BitVec.ofNat 64 lt + 1#64) =
      BitVec.ofNat 64 (lt + if decide (elem.toNat ≤ piv.toNat) = true then 1 else 0) := by
  have h1 : (piv.ult elem = true) ↔ piv.toNat < elem.toNat := by
    simp [BitVec.ult]
  by_cases h : piv.toNat < elem.toNat
  · have hlt : piv.ult elem = true := h1.mpr h
    have hle : ¬ (elem.toNat ≤ piv.toNat) := by omega
    simp [hlt, hle]
  · have hlt : piv.ult elem = false := by
      cases hc : piv.ult elem
      · rfl
      · exact absurd (h1.mp hc) h
    have hle : elem.toNat ≤ piv.toNat := by omega
    simp [hlt, hle, BitVec.ofNat_add]

private theorem bv64_cinc_lt (lt : Nat) (piv elem : BitVec 32) :
    (if piv.ule elem = true then BitVec.ofNat 64 lt else BitVec.ofNat 64 lt + 1#64) =
      BitVec.ofNat 64 (lt + if decide (elem.toNat < piv.toNat) = true then 1 else 0) := by
  have h1 : (piv.ule elem = true) ↔ piv.toNat ≤ elem.toNat := by
    simp [BitVec.ule]
  by_cases h : piv.toNat ≤ elem.toNat
  · have hle : piv.ule elem = true := h1.mpr h
    have hlt : ¬ (elem.toNat < piv.toNat) := by omega
    simp [hle, hlt]
  · have hle : piv.ule elem = false := by
      cases hc : piv.ule elem
      · rfl
      · exact absurd (h1.mp hc) h
    have hlt : elem.toNat < piv.toNat := by omega
    simp [hle, hlt, BitVec.ofNat_add]

private theorem lomutoCyclic_bounds {α : Type} {pred : α → Bool} {xs0 xs : List α}
    {piv gapVal : α} {lt r : Nat} (hinv : Pure.LomutoCyclicInv pred xs0 xs piv gapVal lt r) :
    xs.length = xs0.length ∧ 2 ≤ r ∧ r ≤ xs.length ∧ lt ≤ r - 2 ∧ 1 + lt < xs.length := by
  rcases hinv with ⟨hlen, h2r, hrle, hlt, _⟩
  exact ⟨hlen, h2r, hrle, by omega, by omega⟩

/-! ## 1. `choose_pivot` (Blocks 25 → 26 / 27 → 28) -/

/-- `quicksort<u32>` pivot selection (`choose_pivot`, block 25 → block 28).
For `33 ≤ len < 64`, runs inline median-of-3 on `[0, 4*(len/8), 7*(len/8)]`;
for `len ≥ 64`, invokes `median3_rec` (`sym_id = 1`, `cc_id = 21`).
Both paths preserve the slice intact and pass a valid pivot pointer
`ptr + 4 * pivIdx` (`pivIdx < xs.length`) to block 28. -/
public theorem quicksortU32_choose_pivot_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {d : Nat} {ptr isLess x22 x23 : BitVec 64} {xs : List (BitVec 32)} {F : SepProp}
    (hLen : 33 ≤ xs.length)
    (hLenBound : xs.length < 2 ^ 60)
    (hMed3 : 64 ≤ xs.length →
      ptsTo ptr .full (u32ListBytes xs) ⊢
        wpProgCallN arm64V4Arch .erased P ext cfg onExit d 1 21
          [.int .w64 ptr,
           .int .w64 (ptr + BitVec.ofNat 64 (4 * (4 * (xs.length / 8)))),
           .int .w64 (ptr + BitVec.ofNat 64 (4 * (7 * (xs.length / 8)))),
           .int .w64 (BitVec.ofNat 64 (xs.length / 8))]
          (fun rets =>
            ∃ₛ pivIdx : Nat,
              ⌜pivIdx < xs.length ∧ rets = [.int .w64 (ptr + BitVec.ofNat 64 (4 * pivIdx))]⌝ ∗
              ptsTo ptr .full (u32ListBytes xs)))
    (hCont : ∀ pivIdx : Nat, pivIdx < xs.length →
      (ptsTo ptr .full (u32ListBytes xs) ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
          ext cfg quicksortU32_l2 ab post tailPost onExit 28
          [.int .w64 (ptr + BitVec.ofNat 64 (4 * pivIdx)),
           .int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length),
           .int .w64 isLess, .int .w64 x22, .int .w64 x23, .int .w64 28#64]) :
    (ptsTo ptr .full (u32ListBytes xs) ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
        ext cfg quicksortU32_l2 ab post tailPost onExit 25
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length),
         .int .w64 isLess, .int .w64 x22, .int .w64 x23, .int .w64 28#64] := by
  have hStep : BitVec.ofNat 64 xs.length >>> (3 : Nat) = BitVec.ofNat 64 (xs.length / 8) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    omega
  have hStepShl4 : BitVec.ofNat 64 (xs.length / 8) <<< (4 : Nat) =
      BitVec.ofNat 64 (4 * (4 * (xs.length / 8))) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    omega
  have hStepMul28 : BitVec.ofNat 64 (xs.length / 8) * 28#64 =
      BitVec.ofNat 64 (4 * (7 * (xs.length / 8))) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  prog_enter
  prog_steps_block
  split
  · -- True branch: `xs.length ≥ 64`, block 27 (`bl median3_rec`)
    rename_i hGe
    have hGeNat : 64 ≤ xs.length := by
      have : (64 : Nat) ≤ (BitVec.ofNat 64 xs.length).toNat := by
        simpa [BitVec.ule, BitVec.le_def] using hGe
      rw [BitVec.toNat_ofNat] at this; omega
    prog_enter
    prog_pure_n 2
    refine wpOps_midCall (A := arm64V4Arch)
      (callRec := wpProgCallN arm64V4Arch .erased P ext cfg onExit d) ?_
    simp only [envGetList]
    rw [hStep, hStepShl4, hStepMul28]
    refine wpProgCallN_apply_lemma (hMed3 hGeNat) Entails.rfl fun rets => ?_
    show (∃ₛ pivIdx : Nat,
        ⌜pivIdx < xs.length ∧ rets = [.int .w64 (ptr + BitVec.ofNat 64 (4 * pivIdx))]⌝ ∗
        ptsTo ptr .full (u32ListBytes xs)) ∗ F ⊢ _
    rw [sepExists_sepConj_left]
    apply sepExists_elim; intro pivIdx
    rw [sepConj_assoc]
    apply pure_sepConj_elim_left; rintro ⟨hPivLt, rfl⟩
    dsimp only [List.reverse, List.append]
    dsimp only [wpOps]
    prog_term
    exact hCont pivIdx hPivLt
  · -- False branch: `33 ≤ xs.length < 64`, block 26 (inline median-of-3)
    rename_i hLt
    have hI0 : 0 < xs.length := by omega
    have hI1 : 4 * (xs.length / 8) < xs.length := by omega
    have hI2 : 7 * (xs.length / 8) < xs.length := by omega
    prog_enter
    refine wpOps_load_u32List (i := 0) ?_ hI0 ?_
    · simp [envGet]
    refine wpOps_load_u32List (i := 4 * (xs.length / 8)) ?_ hI1 ?_
    · simp [envGet, hStep, hStepShl4]
    refine wpOps_load_u32List (i := 7 * (xs.length / 8)) ?_ hI2 ?_
    · simp [envGet, hStep, hStepMul28]
    prog_pure_n 20
    dsimp only [wpOps]
    prog_term
    simp only [hStep, hStepShl4, hStepMul28]
    by_cases hC1 :
      (((if xs[4 * (xs.length / 8)].ule xs[0] = true then 0#32 else 1#32) ^^^
        (if xs[7 * (xs.length / 8)].ule xs[0] = true then 0#32 else 1#32)) != 0#32) = true
    · simp only [hC1, ↓reduceIte]
      simpa using hCont 0 hI0
    · simp only [hC1, Bool.false_eq_true, ↓reduceIte]
      by_cases hC2 :
        (((if xs[4 * (xs.length / 8)].ule xs[0] = true then 0#32 else 1#32) ^^^
          (if xs[7 * (xs.length / 8)].ule xs[4 * (xs.length / 8)] = true then 0#32 else 1#32)) != 0#32) = true
      · simp only [hC2, ↓reduceIte]
        exact hCont (7 * (xs.length / 8)) hI2
      · simp only [hC2, Bool.false_eq_true, ↓reduceIte]
        exact hCont (4 * (xs.length / 8)) hI1

/-! ## 2. Equal-Ancestor Partition (Blocks 30 → 31 → 32 → 33 → 34/47/48 → 49 → 50 → 23) -/

private theorem quicksortU32_eq_anc_finish_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {d : Nat} {ptr isLess limit' : BitVec 64}
    {xs xsCur : List (BitVec 32)} {pivVal gapVal : BitVec 32} {lt : Nat} {F : SepProp}
    (hLen : 33 ≤ xs.length)
    (hLenBound : xs.length < 2 ^ 60)
    (hInv : Pure.LomutoCyclicInv (fun x : BitVec 32 => decide (x.toNat ≤ pivVal.toNat))
      xs xsCur pivVal gapVal lt xsCur.length)
    (hCont : ∀ (ys : List (BitVec 32)) (splitIdx : Nat),
      0 < splitIdx →
      splitIdx ≤ xs.length →
      ys.length = xs.length →
      ys.Perm xs →
      (∀ i (hi : i < ys.length), i < splitIdx → ys[i].toNat ≤ pivVal.toNat) →
      (∀ i (hi : i < ys.length), splitIdx ≤ i → pivVal.toNat < ys[i].toNat) →
      (ptsTo ptr .full (u32ListBytes ys) ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
          ext cfg quicksortU32_l2 ab post tailPost onExit 23
          [.int .w64 (ptr + BitVec.ofNat 64 (4 * splitIdx)),
           .int .w64 (BitVec.ofNat 64 (xs.length - splitIdx)),
           .int .w64 isLess, .int .w64 limit', .int .w64 0#64, .int .w64 28#64]) :
    (ptsTo ptr .full (u32ListBytes xsCur) ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
        ext cfg quicksortU32_l2 ab post tailPost onExit 49
        [.int .w64 (ptr + 4#64),
         .int .w64 (BitVec.zeroExtend 64 gapVal),
         .int .w64 (BitVec.zeroExtend 64 pivVal),
         .int .w64 (BitVec.ofNat 64 lt),
         .int .w64 (ptr + BitVec.ofNat 64 (4 * (xs.length - 1))),
         .int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 xs.length),
         .int .w64 isLess, .int .w64 limit', .int .w64 28#64] := by
  have ⟨hCurLen, _, _, hLtLe, h1Lt⟩ := lomutoCyclic_bounds hInv
  have hFin := Pure.lomutoCyclic_finish_swap
    (fun x : BitVec 32 => decide (x.toNat ≤ pivVal.toNat)) hInv
  dsimp only at hFin
  rcases hFin with ⟨hMidLt, hXs2Len, hXs2Perm, hXs2Mid, hXs2Lt, hXs2Gt⟩
  let disp := xsCur[1 + lt]'h1Lt
  let xs1 := (xsCur.set (xsCur.length - 1) disp).set (1 + lt) gapVal
  let mid := lt + if decide (gapVal.toNat ≤ pivVal.toNat) = true then 1 else 0
  let xs2 := Pure.listSwap xs1 0 mid
  have hXs1Len : xs1.length = xs.length := by simp [xs1, hCurLen]
  have hBound4 : 4 * xsCur.length ≤ 2 ^ 64 := by omega
  have hBound41 : 4 * (xsCur.set (xsCur.length - 1) disp).length ≤ 2 ^ 64 := by simp; omega
  have hBound42 : 4 * xs1.length ≤ 2 ^ 64 := by omega
  have hBound43 : 4 * (xs1.set 0 (xs1[mid]'(by omega))).length ≤ 2 ^ 64 := by simp; omega
  have h1LtAddr : (ptr + 4#64) + (BitVec.ofNat 64 lt <<< 2) =
      ptr + BitVec.ofNat 64 (4 * (1 + lt)) :=
    bv64_ptr4_add_shl2 ptr (by omega)
  have hCinc : (if pivVal.ult gapVal = true then BitVec.ofNat 64 lt else BitVec.ofNat 64 lt + 1#64) =
      BitVec.ofNat 64 mid := bv64_cinc_le lt pivVal gapVal
  prog_enter
  prog_pure_n 5
  refine wpOps_load_u32List (i := 1 + lt) ?_ h1Lt ?_
  · simp [envGet, h1LtAddr]
  prog_pure_n 5
  refine wpOps_store_u32List (i := xsCur.length - 1) (v := disp) ?_ ?_ (by omega) hBound4 ?_
  · simp [envGet, hCurLen]
  · simp [envGet]; rfl
  prog_pure_n 4
  refine wpOps_store_u32List (i := 1 + lt) (v := gapVal) ?_ ?_ (by simp; omega) hBound41 ?_
  · simp [envGet, h1LtAddr]
  · simp [envGet]
  dsimp only [wpOps]
  prog_term
  rw [hCinc]
  split
  · -- Panic branch (`mid ≥ xs.length`), impossible since `mid < xs.length`
    rename_i hBad
    exfalso
    have : xs.length ≤ mid := by
      have h1 : (BitVec.ofNat 64 xs.length).toNat ≤ (BitVec.ofNat 64 mid).toNat := by
        simpa [BitVec.ule, BitVec.le_def] using hBad
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
      omega
    omega
  · -- Block 50: final swap `xs1[0] ↔ xs1[mid]` and jump to block 23
    rename_i _
    have hMidAddr : ptr + (BitVec.ofNat 64 mid <<< 2) = ptr + BitVec.ofNat 64 (4 * mid) := by
      rw [bv64_ofNat_shl2 (by omega)]
    have hSplitAdd : BitVec.ofNat 64 mid + 1#64 = BitVec.ofNat 64 (mid + 1) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hSubLen : BitVec.ofNat 64 xs.length - BitVec.ofNat 64 (mid + 1) =
        BitVec.ofNat 64 (xs.length - (mid + 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hSplitAddr : ptr + (BitVec.ofNat 64 (mid + 1) <<< 2) =
        ptr + BitVec.ofNat 64 (4 * (mid + 1)) := by
      rw [bv64_ofNat_shl2 (by omega)]
    prog_enter
    prog_pure_n 3
    refine wpOps_load_u32List (i := mid) ?_ (by rw [hXs1Len]; omega) ?_
    · simp [envGet, hMidAddr]
    refine wpOps_load_u32List (i := 0) ?_ (by rw [hXs1Len]; omega) ?_
    · simp [envGet]
    prog_pure_n 4
    refine wpOps_store_u32List (i := 0) (v := xs1[mid]'(by rw [hXs1Len]; omega)) ?_ ?_
      (by rw [hXs1Len]; omega) hBound42 ?_
    · simp [envGet]
    · simp [envGet]; rfl
    prog_pure_n 3
    refine wpOps_store_u32List (i := mid) (v := xs1[0]'(by rw [hXs1Len]; omega)) ?_ ?_
      (by simp; omega) hBound43 ?_
    · simp [envGet, hMidAddr]
    · simp only [envGet]; rfl
    prog_pure_n 3
    dsimp only [wpOps]
    prog_term
    rw [listSwap_eq_set_set xs1 0 mid (by rw [hXs1Len]; omega) (by rw [hXs1Len]; omega),
      hSplitAdd, hSubLen, hSplitAddr]
    refine hCont xs2 (mid + 1) (by omega) (by omega) hXs2Len hXs2Perm ?_ ?_
    · intro i hi hlt
      by_cases heq : i = mid
      · subst heq; rw [hXs2Mid]; exact Nat.le_refl _
      · have hpred := hXs2Lt i hi (by omega)
        exact of_decide_eq_true hpred
    · intro i hi hge
      have hpred := hXs2Gt i hi (by omega)
      have hnot : ¬ (xs2[i].toNat ≤ pivVal.toNat) := by
        intro hle
        rw [decide_eq_true hle] at hpred
        exact Bool.noConfusion hpred
      omega

/-- Equal-ancestor partition (`quicksort<u32>`, block 30 → block 23).
Partitions `xs` around `pivVal = xs[pivIdx]` using `≤ pivVal` (2× unrolled branchless cyclic
Lomuto + scalar tail), swaps the pivot into `mid`, and jumps to loop header block 23 on the
strictly smaller suffix `xs.drop (mid + 1)` with `anc = 0#64`. -/
public theorem quicksortU32_eq_anc_part_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {d : Nat} {ptr isLess limit' : BitVec 64}
    {xs : List (BitVec 32)} {pivIdx : Nat} {F : SepProp}
    (hLen : 33 ≤ xs.length)
    (hLenBound : xs.length < 2 ^ 60)
    (hPivIdx : pivIdx < xs.length)
    (hCont : ∀ (ys : List (BitVec 32)) (splitIdx : Nat),
      0 < splitIdx →
      splitIdx ≤ xs.length →
      ys.length = xs.length →
      ys.Perm xs →
      (∀ i (hi : i < ys.length), i < splitIdx → ys[i].toNat ≤ (xs[pivIdx]'hPivIdx).toNat) →
      (∀ i (hi : i < ys.length), splitIdx ≤ i → (xs[pivIdx]'hPivIdx).toNat < ys[i].toNat) →
      (ptsTo ptr .full (u32ListBytes ys) ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
          ext cfg quicksortU32_l2 ab post tailPost onExit 23
          [.int .w64 (ptr + BitVec.ofNat 64 (4 * splitIdx)),
           .int .w64 (BitVec.ofNat 64 (xs.length - splitIdx)),
           .int .w64 isLess, .int .w64 limit', .int .w64 0#64, .int .w64 28#64]) :
    (ptsTo ptr .full (u32ListBytes xs) ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
        ext cfg quicksortU32_l2 ab post tailPost onExit 30
        [.int .w64 (ptr + BitVec.ofNat 64 (4 * xs.length)),
         .int .w64 (BitVec.zeroExtend 64 (xs[pivIdx]'hPivIdx)),
         .int .w64 (BitVec.ofNat 64 (4 * pivIdx)),
         .int .w64 (BitVec.zeroExtend 64 (xs[0]'(by omega))),
         .int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 xs.length),
         .int .w64 isLess, .int .w64 limit', .int .w64 28#64] := by
  -- Extract VA no-wrap bound from `ptsTo ptr .full (u32ListBytes xs)`.
  refine Entails.trans (sepConj_mono (ptsTo_u32List_noWrap ptr .full xs (by omega)) Entails.rfl) ?_
  rw [sepConj_assoc]
  apply pure_sepConj_elim_left; intro hNoWrap
  let pivVal := xs[pivIdx]'hPivIdx
  let pred : BitVec 32 → Bool := fun x => decide (x.toNat ≤ pivVal.toNat)
  have hBound4 : 4 * xs.length ≤ 2 ^ 64 := by omega
  have hBound4s : 4 * (xs.set 0 pivVal).length ≤ 2 ^ 64 := by simp; omega
  -- Step block 30: initial swap `xs[0] ↔ xs[pivIdx]`, load `gapVal = xs1[1]` and `pivVal = xs1[0]`.
  prog_enter
  prog_pure_n 1
  refine wpOps_store_u32List (i := 0) (v := pivVal) ?_ ?_ (by omega) hBound4 ?_
  · simp [envGet]
  · simp [envGet]; rfl
  prog_pure_n 6
  refine wpOps_store_u32List (i := pivIdx) (v := xs[0]'(by omega)) ?_ ?_
    (by simp; omega) hBound4s ?_
  · simp [envGet]
  · simp [envGet]
  rw [listSwap_eq_set_set xs 0 pivIdx (by omega) hPivIdx]
  let xsInit := Pure.listSwap xs 0 pivIdx
  have hInitLen : xsInit.length = xs.length := Pure.listSwap_length xs 0 pivIdx
  have hInitPerm : xsInit.Perm xs := Pure.listSwap_perm xs 0 pivIdx
  have hInit0 : xsInit[0]'(by omega) = pivVal := by
    change (Pure.listSwap xs 0 pivIdx)[0]'(by rw [Pure.listSwap_length]; omega) = pivVal
    rw [Pure.listSwap_getElem xs (by omega) hPivIdx (by omega)]
    by_cases h0 : pivIdx = 0
    · subst h0; rfl
    · simp [Ne.symm h0, pivVal]
  prog_pure_n 4
  refine wpOps_load_u32List (i := 1) ?_ (by rw [hInitLen]; omega) ?_
  · simp [envGet]
  prog_pure_n 1
  refine wpOps_load_u32List (i := 0) ?_ (by rw [hInitLen]; omega) ?_
  · simp [envGet]
  prog_pure_n 2
  dsimp only [wpOps]
  prog_term
  split
  · -- Branch `ptr + 8 ≥ endPtr - 4`: impossible since `33 ≤ xs.length` and no wrap.
    rename_i hGe
    exfalso
    rw [bv64_ptr_sub_4 ptr (by omega)] at hGe
    have hlt := (bv64_ptr_ult_iff hNoWrap (i := 2) (j := xs.length - 1) (by omega) (by omega)).mpr
      (by omega)
    simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at hlt hGe
    change (ptr + 8#64).toNat < (ptr + BitVec.ofNat 64 (4 * (xs.length - 1))).toNat at hlt
    omega
  · -- Block 31 → Block 32 (2× unrolled cyclic Lomuto loop)
    rename_i _
    rw [bv64_ptr_sub_4 ptr (by omega), hInit0]
    prog_enter
    prog_pure_n 1
    dsimp only [wpOps]
    prog_term
    let gapVal := xsInit[1]'(by omega)
    have hInv0 : Pure.LomutoCyclicInv pred xs xsInit pivVal gapVal 0 2 := by
      have h := Pure.lomutoCyclic_init pred hInitPerm (by omega)
      simpa [hInit0, gapVal] using h
    -- Loop invariant on block 32 indexed by remaining elements `n = xs.length - r`
    let inv32 : Nat → List Val → SepProp := fun n args =>
      ∃ₛ (xsCur : List (BitVec 32)) (lt r : Nat),
        ⌜n = xs.length - r ∧
         Pure.LomutoCyclicInv pred xs xsCur pivVal gapVal lt r ∧
         r < xs.length - 1 ∧
         args = [.int .w64 (ptr + BitVec.ofNat 64 (4 * xs.length)),
                 .int .w64 (ptr + 4#64),
                 .int .w64 (BitVec.zeroExtend 64 gapVal),
                 .int .w64 (BitVec.zeroExtend 64 pivVal),
                 .int .w64 (ptr + BitVec.ofNat 64 (4 * r)),
                 .int .w64 (BitVec.ofNat 64 lt),
                 .int .w64 (ptr + BitVec.ofNat 64 (4 * (xs.length - 1))),
                 .int .w64 ptr,
                 .int .w64 (BitVec.ofNat 64 xs.length),
                 .int .w64 isLess, .int .w64 limit', .int .w64 28#64]⌝ ∗
        ptsTo ptr .full (u32ListBytes xsCur) ∗ F
    have hLoop : ∀ n args,
        inv32 n args ⊢
          wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
            ext cfg quicksortU32_l2 ab post tailPost onExit 32 args := by
      refine wpBlockTerm_loop_gen (A := progArchN arm64V4Arch .erased P ext cfg onExit d)
        32 inv32 fun n args ih => ?_
      apply sepExists_elim; intro xsCur
      apply sepExists_elim; intro lt
      apply sepExists_elim; intro r
      apply pure_sepConj_elim_left; rintro ⟨hn, hInv, hrLt1, rfl⟩
      have ⟨hCurLen, h2r, hrLe, hLtLe, h1Lt⟩ := lomutoCyclic_bounds hInv
      have hBoundCur : 4 * xsCur.length ≤ 2 ^ 64 := by omega
      -- Step 1 of 2× unrolled loop (index `r`)
      have hStep1 := Pure.lomutoCyclic_step pred hInv (by omega)
      dsimp only at hStep1
      let elem1 := xsCur[r]'(by omega)
      let disp1 := xsCur[1 + lt]'h1Lt
      let xsMid := (xsCur.set (r - 1) disp1).set (1 + lt) elem1
      let lt1 := lt + if pred elem1 = true then 1 else 0
      have hMidLen : xsMid.length = xs.length := by simp [xsMid, hCurLen]
      have ⟨_, _, _, hLt1Le, h1Lt1⟩ := lomutoCyclic_bounds hStep1
      have h1Lt1' : 1 + lt1 < xsMid.length := h1Lt1
      -- Step 2 of 2× unrolled loop (index `r + 1`)
      have hStep2 := Pure.lomutoCyclic_step pred hStep1 (by rw [hMidLen]; omega)
      dsimp only at hStep2
      let elem2 := xsMid[r + 1]'(by rw [hMidLen]; omega)
      let disp2 := xsMid[1 + lt1]'h1Lt1'
      let xsNext := (xsMid.set r disp2).set (1 + lt1) elem2
      let lt2 := lt1 + if pred elem2 = true then 1 else 0
      have hNextLen : xsNext.length = xs.length := by simp [xsNext, hMidLen]
      have hCinc1 : (if pivVal.ult (xsCur[r]'(by omega)) = true then BitVec.ofNat 64 lt
          else BitVec.ofNat 64 lt + 1#64) = BitVec.ofNat 64 lt1 := bv64_cinc_le lt pivVal elem1
      have hCinc2 : (if pivVal.ult (xsMid[r + 1]'(by rw [hMidLen]; omega)) = true then BitVec.ofNat 64 lt1
          else BitVec.ofNat 64 lt1 + 1#64) = BitVec.ofNat 64 lt2 := bv64_cinc_le lt1 pivVal elem2
      have h1LtAddr : (ptr + 4#64) + (BitVec.ofNat 64 lt <<< 2) =
          ptr + BitVec.ofNat 64 (4 * (1 + lt)) := bv64_ptr4_add_shl2 ptr (by omega)
      have h1Lt1Addr : (ptr + 4#64) + (BitVec.ofNat 64 lt1 <<< 2) =
          ptr + BitVec.ofNat 64 (4 * (1 + lt1)) := bv64_ptr4_add_shl2 ptr (by omega)
      prog_enter
      refine wpOps_load_u32List (i := r) ?_ (by omega) ?_
      · simp [envGet]
      prog_pure_n 3
      refine wpOps_load_u32List (i := 1 + lt) ?_ h1Lt ?_
      · simp [envGet, h1LtAddr]
      prog_pure_n 3
      refine wpOps_store_u32List (i := r - 1) (v := disp1) ?_ ?_ (by omega) hBoundCur ?_
      · simp only [envGet, Val.as64]; exact bv64_ptr_add_neg4 ptr (by omega)
      · simp [envGet]; rfl
      prog_pure_n 3
      refine wpOps_store_u32List (i := 1 + lt) (v := elem1) ?_ ?_
        (by simp; omega) (by simp; omega) ?_
      · simp [envGet, h1LtAddr]
      · simp [envGet]; rfl
      prog_pure_n 6
      refine wpOps_load_u32List (i := r + 1) ?_ (by rw [hMidLen]; omega) ?_
      · simp [envGet, bv64_ptr_add_4 ptr r]
      prog_pure_n 3
      refine wpOps_load_u32List (i := 1 + lt1) ?_ h1Lt1' ?_
      · simp [envGet, hCinc1, h1Lt1Addr]
      prog_pure_n 3
      refine wpOps_store_u32List (i := r) (v := disp2) ?_ ?_
        (by rw [hMidLen]; omega) (by rw [hMidLen]; omega) ?_
      · simp [envGet]
      · simp [envGet]; rfl
      prog_pure_n 7
      refine wpOps_store_u32List (i := 1 + lt1) (v := elem2) ?_ ?_
        (by simp; omega) (by simp; omega) ?_
      · simp [envGet, hCinc1, h1Lt1Addr]
      · simp [envGet]; rfl
      prog_pure_n 1
      dsimp only [wpOps]
      prog_term
      rw [bv64_ptr_add_8 ptr r, hCinc1, hCinc2]
      split
      · -- Continue 2× unrolled loop: `ptr + 4*(r+2) < ptr + 4*(len-1)`
        rename_i hContLoop
        have hNextLt : r + 2 < xs.length - 1 :=
          (bv64_ptr_ult_iff hNoWrap (by omega) (by omega)).mp hContLoop
        refine Entails.trans ?_ (ih (xs.length - (r + 2)) _ (by omega))
        refine Entails.trans ?_ (sepExists_intro _ xsNext)
        refine Entails.trans ?_ (sepExists_intro _ lt2)
        refine Entails.trans ?_ (sepExists_intro _ (r + 2))
        exact pure_sepConj_intro_left ⟨rfl, hStep2, hNextLt, rfl⟩ Entails.rfl
      · -- Exit 2× unrolled loop to block 33 (`r + 2 ∈ {len - 1, len}`)
        rename_i hExitLoop
        have hNextGe : xs.length - 1 ≤ r + 2 := Nat.le_of_not_lt fun hlt =>
          hExitLoop ((bv64_ptr_ult_iff hNoWrap (i := r + 2) (j := xs.length - 1)
            (by omega) (by omega)).mpr hlt)
        prog_enter
        prog_pure_n 3
        dsimp only [wpOps]
        prog_term
        split
        · -- `ptr + 4*(r+2) ≠ endPtr` ⇒ `r + 2 = xs.length - 1`, run 1 scalar step in block 47
          rename_i hNeEnd
          have hREq : r + 2 = xs.length - 1 := by
            have hne : ptr + BitVec.ofNat 64 (4 * (r + 2)) ≠
                ptr + BitVec.ofNat 64 (4 * xs.length) := by
              simpa [bne_iff_ne] using hNeEnd
            have hneNat : r + 2 ≠ xs.length := fun heq => hne (by rw [heq])
            omega
          have hStep3 := Pure.lomutoCyclic_step pred hStep2 (by simp; omega)
          dsimp only at hStep3
          have ⟨_, _, _, hLt2Le, h1Lt2⟩ := lomutoCyclic_bounds hStep2
          have h1Lt2' : 1 + lt2 < xsNext.length := h1Lt2
          let elem3 := xsNext[r + 2]'(by rw [hNextLen]; omega)
          let disp3 := xsNext[1 + lt2]'h1Lt2'
          let xsEnd := (xsNext.set (r + 2 - 1) disp3).set (1 + lt2) elem3
          let lt3 := lt2 + if pred elem3 = true then 1 else 0
          have hEndLen : xsEnd.length = xs.length := by simp [xsEnd, hNextLen]
          have hInvEnd : Pure.LomutoCyclicInv pred xs xsEnd pivVal gapVal lt3 xsEnd.length := by
            have hr3 : r + 1 + 1 + 1 = xsEnd.length := by omega
            rw [hr3] at hStep3
            exact hStep3
          have h1Lt2Addr : (ptr + 4#64) + (BitVec.ofNat 64 lt2 <<< 2) =
              ptr + BitVec.ofNat 64 (4 * (1 + lt2)) := bv64_ptr4_add_shl2 ptr (by omega)
          have hCinc3 : (if pivVal.ult (xsNext[r + 2]'(by rw [hNextLen]; omega)) = true then
              BitVec.ofNat 64 lt2 else BitVec.ofNat 64 lt2 + 1#64) = BitVec.ofNat 64 lt3 :=
            bv64_cinc_le lt2 pivVal elem3
          prog_enter
          prog_pure_n 7
          refine wpOps_load_u32List (i := 1 + lt2) ?_ h1Lt2' ?_
          · simp [envGet, h1Lt2Addr]
          prog_pure_n 2
          refine wpOps_load_u32List (i := r + 2) ?_ (by rw [hNextLen]; omega) ?_
          · simp [envGet]
          refine wpOps_store_u32List (i := r + 2 - 1) (v := disp3) ?_ ?_
            (by rw [hNextLen]; omega) (by rw [hNextLen]; omega) ?_
          · simp only [envGet, Val.as64]; exact bv64_ptr_sub_4 ptr (by omega)
          · simp [envGet]; rfl
          prog_pure_n 4
          refine wpOps_store_u32List (i := 1 + lt2) (v := elem3) ?_ ?_
            (by simp; omega) (by simp; omega) ?_
          · simp [envGet, h1Lt2Addr]
          · simp [envGet]; rfl
          prog_pure_n 5
          dsimp only [wpOps]
          prog_term
          rw [bv64_ptr_add_4 ptr (r + 2), show r + 2 + 1 = xs.length by omega, hCinc3]
          split
          · -- Loop back in block 47: impossible since `r + 2 + 1 = xs.length`
            rename_i hStillNe
            exfalso
            simp at hStillNe
          · -- Exit block 47 → block 48 → block 49
            rename_i _
            prog_enter
            prog_pure_n 2
            dsimp only [wpOps]
            prog_term
            rw [bv64_ptr_sub_4 ptr (by omega)]
            exact quicksortU32_eq_anc_finish_wp hLen hLenBound hInvEnd hCont
        · -- `ptr + 4*(r+2) = endPtr` ⇒ `r + 2 = xs.length`, go block 34 → block 49
          rename_i hEqEnd
          have hREq : r + 2 = xs.length := by
            have heq : ptr + BitVec.ofNat 64 (4 * (r + 2)) =
                ptr + BitVec.ofNat 64 (4 * xs.length) := by
              simpa [bne_iff_ne] using hEqEnd
            exact (bv64_ptr_eq_iff hNoWrap (by omega) (by omega)).mp heq
          have hInvEnd : Pure.LomutoCyclicInv pred xs xsNext pivVal gapVal lt2 xsNext.length := by
            have hr2 : r + 2 = xsNext.length := by omega
            simpa [hr2] using hStep2
          rw [bv64_ptr_sub_4 ptr (by omega), hREq]
          prog_enter
          dsimp only [wpOps]
          prog_term
          exact quicksortU32_eq_anc_finish_wp hLen hLenBound hInvEnd hCont
    refine Entails.trans ?_ (hLoop (xs.length - 2) _)
    refine Entails.trans ?_ (sepExists_intro _ xsInit)
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ 2)
    exact pure_sepConj_intro_left ⟨rfl, hInv0, by omega, rfl⟩ Entails.rfl

/-! ## 3. Normal Partition (Blocks 36 → 37 → 38 → 39 → 40/42/43 → 44 → 45 → 23) -/

private theorem quicksortU32_normal_finish_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {d : Nat} {ptr isLess x23 : BitVec 64} {limit32 : BitVec 32}
    {xs xsCur : List (BitVec 32)} {pivVal gapVal : BitVec 32} {lt : Nat} {F : SepProp}
    (hLen : 33 ≤ xs.length)
    (hLenBound : xs.length < 2 ^ 60)
    (hInv : Pure.LomutoCyclicInv (fun x : BitVec 32 => decide (x.toNat < pivVal.toNat))
      xs xsCur pivVal gapVal lt xsCur.length)
    (hRec : ∀ (xs2 : List (BitVec 32)) (mid : Nat)
      (hMidLt : mid < xs.length) (hXs2Len : xs2.length = xs.length),
      xs2.Perm xs →
      xs2[mid]'(by omega) = pivVal →
      (∀ i (hi : i < xs2.length), i < mid → xs2[i].toNat < pivVal.toNat) →
      (∀ i (hi : i < xs2.length), mid < i → pivVal.toNat ≤ xs2[i].toNat) →
      (ptsTo ptr .full (u32ListBytes (xs2.take mid)) ∗
       ptsTo (ptr + BitVec.ofNat 64 (4 * mid)) .full (Arm64.leBytes32 pivVal) ∗
       ptsTo (ptr + BitVec.ofNat 64 (4 * (mid + 1))) .full (u32ListBytes (xs2.drop (mid + 1))) ∗
       F) ⊢
        wpProgCallN arm64V4Arch .erased P ext cfg onExit d 0 25
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 mid), .int .w64 x23,
           .int .w64 (BitVec.zeroExtend 64 limit32), .int .w64 isLess]
          (fun rets =>
            ⌜rets = []⌝ ∗
            wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
              ext cfg quicksortU32_l2 ab post tailPost onExit 23
              [.int .w64 (ptr + BitVec.ofNat 64 (4 * (mid + 1))),
               .int .w64 (BitVec.ofNat 64 (xs.length - 1 - mid)),
               .int .w64 isLess, .int .w64 (BitVec.zeroExtend 64 limit32),
               .int .w64 (ptr + BitVec.ofNat 64 (4 * mid)), .int .w64 28#64])) :
    (ptsTo ptr .full (u32ListBytes xsCur) ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
        ext cfg quicksortU32_l2 ab post tailPost onExit 44
        [.int .w64 (ptr + 4#64),
         .int .w64 (BitVec.zeroExtend 64 gapVal),
         .int .w64 (BitVec.zeroExtend 64 pivVal),
         .int .w64 (BitVec.ofNat 64 lt),
         .int .w64 (ptr + BitVec.ofNat 64 (4 * (xs.length - 1))),
         .int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 xs.length),
         .int .w64 isLess, .int .w64 (BitVec.zeroExtend 64 limit32),
         .int .w64 x23, .int .w64 28#64] := by
  have ⟨hCurLen, _, _, hLtLe, h1Lt⟩ := lomutoCyclic_bounds hInv
  have hFin := Pure.lomutoCyclic_finish_swap
    (fun x : BitVec 32 => decide (x.toNat < pivVal.toNat)) hInv
  dsimp only at hFin
  rcases hFin with ⟨hMidLt, hXs2Len, hXs2Perm, hXs2Mid, hXs2Lt, hXs2Gt⟩
  let disp := xsCur[1 + lt]'h1Lt
  let xs1 := (xsCur.set (xsCur.length - 1) disp).set (1 + lt) gapVal
  let mid := lt + if decide (gapVal.toNat < pivVal.toNat) = true then 1 else 0
  let xs2 := Pure.listSwap xs1 0 mid
  have hXs1Len : xs1.length = xs.length := by simp [xs1, hCurLen]
  have hBound4 : 4 * xsCur.length ≤ 2 ^ 64 := by omega
  have hBound41 : 4 * (xsCur.set (xsCur.length - 1) disp).length ≤ 2 ^ 64 := by simp; omega
  have hBound42 : 4 * xs1.length ≤ 2 ^ 64 := by omega
  have hBound43 : 4 * (xs1.set 0 (xs1[mid]'(by rw [hXs1Len]; omega))).length ≤ 2 ^ 64 := by
    simp [hXs1Len]; omega
  have h1LtAddr : (ptr + 4#64) + (BitVec.ofNat 64 lt <<< 2) =
      ptr + BitVec.ofNat 64 (4 * (1 + lt)) := bv64_ptr4_add_shl2 ptr (by omega)
  have hCinc : (if pivVal.ule gapVal = true then BitVec.ofNat 64 lt else BitVec.ofNat 64 lt + 1#64) =
      BitVec.ofNat 64 mid := bv64_cinc_lt lt pivVal gapVal
  prog_enter
  prog_pure_n 6
  refine wpOps_load_u32List (i := 1 + lt) ?_ h1Lt ?_
  · simp [envGet, h1LtAddr]
  prog_pure_n 4
  refine wpOps_store_u32List (i := xsCur.length - 1) (v := disp) ?_ ?_ (by omega) hBound4 ?_
  · simp [envGet, hCurLen]
  · simp [envGet]; rfl
  prog_pure_n 4
  refine wpOps_store_u32List (i := 1 + lt) (v := gapVal) ?_ ?_ (by simp; omega) hBound41 ?_
  · simp [envGet, h1LtAddr]
  · simp [envGet]
  dsimp only [wpOps]
  prog_term
  rw [hCinc]
  split
  · -- Panic branch (`mid ≥ xs.length`), impossible since `mid < xs.length`
    rename_i hBad
    exfalso
    have : xs.length ≤ mid := by
      have h1 : (BitVec.ofNat 64 xs.length).toNat ≤ (BitVec.ofNat 64 mid).toNat := by
        simpa [BitVec.ule, BitVec.le_def] using hBad
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
      omega
    omega
  · -- Block 45: swap `xs1[0] ↔ xs1[mid]`, recursive `call 0 25` on `[0..mid)`, jump to block 23
    rename_i _
    have hMidAddr : ptr + (BitVec.ofNat 64 mid <<< 2) = ptr + BitVec.ofNat 64 (4 * mid) := by
      rw [bv64_ofNat_shl2 (by omega)]
    prog_enter
    prog_pure_n 3
    refine wpOps_load_u32List (i := 0) ?_ (by rw [hXs1Len]; omega) ?_
    · simp [envGet]
    prog_pure_n 12
    refine wpOps_load_u32List (i := mid) ?_ (by rw [hXs1Len]; omega) ?_
    · simp [envGet, hMidAddr]
    prog_pure_n 7
    refine wpOps_store_u32List (i := 0) (v := xs1[mid]'(by rw [hXs1Len]; omega)) ?_ ?_
      (by rw [hXs1Len]; omega) hBound42 ?_
    · simp [envGet]
    · simp only [envGet]; rfl
    prog_pure_n 3
    refine wpOps_store_u32List (i := mid) (v := xs1[0]'(by rw [hXs1Len]; omega)) ?_ ?_
      (by simp; omega) hBound43 ?_
    · simp [envGet, hMidAddr]
    · simp only [envGet]; rfl
    rw [listSwap_eq_set_set xs1 0 mid (by rw [hXs1Len]; omega) (by rw [hXs1Len]; omega)]
    refine wpOps_midCall (A := arm64V4Arch)
      (callRec := wpProgCallN arm64V4Arch .erased P ext cfg onExit d) ?_
    simp only [envGetList]
    have hSplit3 := u32Array_split3 ptr .full xs2 mid (by rw [hXs2Len]; omega) (by rw [hXs2Len]; omega)
    rw [hXs2Mid] at hSplit3
    have hEqPre : (ptsTo ptr .full (u32ListBytes xs2) ∗ F) =
        (ptsTo ptr .full (u32ListBytes (xs2.take mid)) ∗
         ptsTo (ptr + BitVec.ofNat 64 (4 * mid)) .full (Arm64.leBytes32 pivVal) ∗
         ptsTo (ptr + BitVec.ofNat 64 (4 * (mid + 1))) .full (u32ListBytes (xs2.drop (mid + 1))) ∗
         F) := by
      rw [hSplit3]; sep_perm
    rw [hEqPre]
    refine Entails.trans (hRec xs2 mid (by omega) hXs2Len hXs2Perm hXs2Mid ?_ ?_) ?_
    · intro i hi hlt
      exact of_decide_eq_true (hXs2Lt i hi hlt)
    · intro i hi hgt
      have hpred := hXs2Gt i hi hgt
      have hnot : ¬ (xs2[i].toNat < pivVal.toNat) := by
        intro hlt
        rw [decide_eq_true hlt] at hpred
        exact Bool.noConfusion hpred
      omega
    · refine wpProgCallN_mono_k arm64V4Arch .erased P ext cfg onExit d (fun rets => ?_) _ _ _
      apply pure_sepConj_elim_left; intro hRets
      subst hRets
      dsimp only [List.reverse, List.append]
      prog_pure_n 4
      dsimp only [wpOps]
      prog_term
      rw [hMidAddr, bv64_ptr_add_4 ptr mid,
        bv64_add_not_eq_sub_sub1 (by omega) (by omega)]
      exact Entails.rfl

/-- Normal partition (`quicksort<u32>`, block 36 → block 45 `call 0 25` → block 23).
Partitions `xs` around `pivVal = xs[pivIdx]` using `< pivVal` (2× unrolled branchless cyclic
Lomuto + scalar tail), swaps the pivot into slot `mid`, splits memory into
`[0..mid) ∗ [mid] ∗ [mid+1..len)`, invokes the recursive call `hRec` on `[0..mid)`, and
continues at block 23 on `[mid+1..len)` with new ancestor pointer `ptr + 4 * mid`. -/
public theorem quicksortU32_normal_part_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {d : Nat} {ptr isLess x23 : BitVec 64} {limit32 : BitVec 32}
    {xs : List (BitVec 32)} {pivIdx : Nat} {F : SepProp}
    (hLen : 33 ≤ xs.length)
    (hLenBound : xs.length < 2 ^ 60)
    (hPivIdx : pivIdx < xs.length)
    (hRec : ∀ (xs2 : List (BitVec 32)) (mid : Nat)
      (hMidLt : mid < xs.length) (hXs2Len : xs2.length = xs.length),
      xs2.Perm xs →
      xs2[mid]'(by omega) = xs[pivIdx]'hPivIdx →
      (∀ i (hi : i < xs2.length), i < mid → xs2[i].toNat < (xs[pivIdx]'hPivIdx).toNat) →
      (∀ i (hi : i < xs2.length), mid < i → (xs[pivIdx]'hPivIdx).toNat ≤ xs2[i].toNat) →
      (ptsTo ptr .full (u32ListBytes (xs2.take mid)) ∗
       ptsTo (ptr + BitVec.ofNat 64 (4 * mid)) .full (Arm64.leBytes32 (xs[pivIdx]'hPivIdx)) ∗
       ptsTo (ptr + BitVec.ofNat 64 (4 * (mid + 1))) .full (u32ListBytes (xs2.drop (mid + 1))) ∗
       F) ⊢
        wpProgCallN arm64V4Arch .erased P ext cfg onExit d 0 25
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 mid), .int .w64 x23,
           .int .w64 (BitVec.zeroExtend 64 limit32), .int .w64 isLess]
          (fun rets =>
            ⌜rets = []⌝ ∗
            wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
              ext cfg quicksortU32_l2 ab post tailPost onExit 23
              [.int .w64 (ptr + BitVec.ofNat 64 (4 * (mid + 1))),
               .int .w64 (BitVec.ofNat 64 (xs.length - 1 - mid)),
               .int .w64 isLess, .int .w64 (BitVec.zeroExtend 64 limit32),
               .int .w64 (ptr + BitVec.ofNat 64 (4 * mid)), .int .w64 28#64])) :
    (ptsTo ptr .full (u32ListBytes xs) ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
        ext cfg quicksortU32_l2 ab post tailPost onExit 36
        [.int .w64 (ptr + BitVec.ofNat 64 (4 * xs.length)),
         .int .w64 (BitVec.zeroExtend 64 (xs[pivIdx]'hPivIdx)),
         .int .w64 (BitVec.ofNat 64 (4 * pivIdx)),
         .int .w64 (BitVec.zeroExtend 64 (xs[0]'(by omega))),
         .int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 xs.length),
         .int .w64 isLess, .int .w64 (BitVec.zeroExtend 64 limit32),
         .int .w64 x23, .int .w64 28#64] := by
  refine Entails.trans (sepConj_mono (ptsTo_u32List_noWrap ptr .full xs (by omega)) Entails.rfl) ?_
  rw [sepConj_assoc]
  apply pure_sepConj_elim_left; intro hNoWrap
  let pivVal := xs[pivIdx]'hPivIdx
  let pred : BitVec 32 → Bool := fun x => decide (x.toNat < pivVal.toNat)
  have hBound4 : 4 * xs.length ≤ 2 ^ 64 := by omega
  have hBound4s : 4 * (xs.set 0 pivVal).length ≤ 2 ^ 64 := by simp; omega
  prog_enter
  prog_pure_n 1
  refine wpOps_store_u32List (i := 0) (v := pivVal) ?_ ?_ (by omega) hBound4 ?_
  · simp [envGet]
  · simp [envGet]; rfl
  prog_pure_n 6
  refine wpOps_store_u32List (i := pivIdx) (v := xs[0]'(by omega)) ?_ ?_
    (by simp; omega) hBound4s ?_
  · simp [envGet]
  · simp [envGet]
  rw [listSwap_eq_set_set xs 0 pivIdx (by omega) hPivIdx]
  let xsInit := Pure.listSwap xs 0 pivIdx
  have hInitLen : xsInit.length = xs.length := Pure.listSwap_length xs 0 pivIdx
  have hInitPerm : xsInit.Perm xs := Pure.listSwap_perm xs 0 pivIdx
  have hInit0 : xsInit[0]'(by omega) = pivVal := by
    change (Pure.listSwap xs 0 pivIdx)[0]'(by rw [Pure.listSwap_length]; omega) = pivVal
    rw [Pure.listSwap_getElem xs (by omega) hPivIdx (by omega)]
    by_cases h0 : pivIdx = 0
    · subst h0; rfl
    · simp [Ne.symm h0, pivVal]
  prog_pure_n 4
  refine wpOps_load_u32List (i := 1) ?_ (by rw [hInitLen]; omega) ?_
  · simp [envGet]
  prog_pure_n 1
  refine wpOps_load_u32List (i := 0) ?_ (by rw [hInitLen]; omega) ?_
  · simp [envGet]
  prog_pure_n 2
  dsimp only [wpOps]
  prog_term
  split
  · rename_i hGe
    exfalso
    rw [bv64_ptr_sub_4 ptr (by omega)] at hGe
    have hlt := (bv64_ptr_ult_iff hNoWrap (i := 2) (j := xs.length - 1) (by omega) (by omega)).mpr
      (by omega)
    simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at hlt hGe
    change (ptr + 8#64).toNat < (ptr + BitVec.ofNat 64 (4 * (xs.length - 1))).toNat at hlt
    omega
  · rename_i _
    rw [bv64_ptr_sub_4 ptr (by omega), hInit0]
    prog_enter
    prog_pure_n 1
    dsimp only [wpOps]
    prog_term
    let gapVal := xsInit[1]'(by omega)
    have hInv0 : Pure.LomutoCyclicInv pred xs xsInit pivVal gapVal 0 2 := by
      have h := Pure.lomutoCyclic_init pred hInitPerm (by omega)
      simpa [hInit0, gapVal] using h
    let inv38 : Nat → List Val → SepProp := fun n args =>
      ∃ₛ (xsCur : List (BitVec 32)) (lt r : Nat),
        ⌜n = xs.length - r ∧
         Pure.LomutoCyclicInv pred xs xsCur pivVal gapVal lt r ∧
         r < xs.length - 1 ∧
         args = [.int .w64 (ptr + BitVec.ofNat 64 (4 * xs.length)),
                 .int .w64 (ptr + 4#64),
                 .int .w64 (BitVec.zeroExtend 64 gapVal),
                 .int .w64 (BitVec.zeroExtend 64 pivVal),
                 .int .w64 (ptr + BitVec.ofNat 64 (4 * r)),
                 .int .w64 (BitVec.ofNat 64 lt),
                 .int .w64 (ptr + BitVec.ofNat 64 (4 * (xs.length - 1))),
                 .int .w64 ptr,
                 .int .w64 (BitVec.ofNat 64 xs.length),
                 .int .w64 isLess, .int .w64 (BitVec.zeroExtend 64 limit32),
                 .int .w64 x23, .int .w64 28#64]⌝ ∗
        ptsTo ptr .full (u32ListBytes xsCur) ∗ F
    have hLoop : ∀ n args,
        inv38 n args ⊢
          wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
            ext cfg quicksortU32_l2 ab post tailPost onExit 38 args := by
      refine wpBlockTerm_loop_gen (A := progArchN arm64V4Arch .erased P ext cfg onExit d)
        38 inv38 fun n args ih => ?_
      apply sepExists_elim; intro xsCur
      apply sepExists_elim; intro lt
      apply sepExists_elim; intro r
      apply pure_sepConj_elim_left; rintro ⟨hn, hInv, hrLt1, rfl⟩
      have ⟨hCurLen, h2r, hrLe, hLtLe, h1Lt⟩ := lomutoCyclic_bounds hInv
      have hBoundCur : 4 * xsCur.length ≤ 2 ^ 64 := by omega
      have hStep1 := Pure.lomutoCyclic_step pred hInv (by omega)
      dsimp only at hStep1
      let elem1 := xsCur[r]'(by omega)
      let disp1 := xsCur[1 + lt]'h1Lt
      let xsMid := (xsCur.set (r - 1) disp1).set (1 + lt) elem1
      let lt1 := lt + if pred elem1 = true then 1 else 0
      have hMidLen : xsMid.length = xs.length := by simp [xsMid, hCurLen]
      have ⟨_, _, _, hLt1Le, h1Lt1⟩ := lomutoCyclic_bounds hStep1
      have h1Lt1' : 1 + lt1 < xsMid.length := h1Lt1
      have hStep2 := Pure.lomutoCyclic_step pred hStep1 (by rw [hMidLen]; omega)
      dsimp only at hStep2
      let elem2 := xsMid[r + 1]'(by rw [hMidLen]; omega)
      let disp2 := xsMid[1 + lt1]'h1Lt1'
      let xsNext := (xsMid.set r disp2).set (1 + lt1) elem2
      let lt2 := lt1 + if pred elem2 = true then 1 else 0
      have hNextLen : xsNext.length = xs.length := by simp [xsNext, hMidLen]
      have hCinc1 : (if pivVal.ule (xsCur[r]'(by omega)) = true then BitVec.ofNat 64 lt
          else BitVec.ofNat 64 lt + 1#64) = BitVec.ofNat 64 lt1 := bv64_cinc_lt lt pivVal elem1
      have hCinc2 : (if pivVal.ule (xsMid[r + 1]'(by rw [hMidLen]; omega)) = true then
          BitVec.ofNat 64 lt1 else BitVec.ofNat 64 lt1 + 1#64) = BitVec.ofNat 64 lt2 :=
        bv64_cinc_lt lt1 pivVal elem2
      have h1LtAddr : (ptr + 4#64) + (BitVec.ofNat 64 lt <<< 2) =
          ptr + BitVec.ofNat 64 (4 * (1 + lt)) := bv64_ptr4_add_shl2 ptr (by omega)
      have h1Lt1Addr : (ptr + 4#64) + (BitVec.ofNat 64 lt1 <<< 2) =
          ptr + BitVec.ofNat 64 (4 * (1 + lt1)) := bv64_ptr4_add_shl2 ptr (by omega)
      prog_enter
      refine wpOps_load_u32List (i := r) ?_ (by omega) ?_
      · simp [envGet]
      prog_pure_n 3
      refine wpOps_load_u32List (i := 1 + lt) ?_ h1Lt ?_
      · simp [envGet, h1LtAddr]
      prog_pure_n 4
      refine wpOps_store_u32List (i := r - 1) (v := disp1) ?_ ?_ (by omega) hBoundCur ?_
      · simp only [envGet, Val.as64]; exact bv64_ptr_add_neg4 ptr (by omega)
      · simp [envGet]; rfl
      prog_pure_n 3
      refine wpOps_store_u32List (i := 1 + lt) (v := elem1) ?_ ?_
        (by simp; omega) (by simp; omega) ?_
      · simp [envGet, h1LtAddr]
      · simp [envGet]; rfl
      prog_pure_n 5
      refine wpOps_load_u32List (i := r + 1) ?_ (by rw [hMidLen]; omega) ?_
      · simp [envGet, bv64_ptr_add_4 ptr r]
      prog_pure_n 3
      refine wpOps_load_u32List (i := 1 + lt1) ?_ h1Lt1' ?_
      · simp [envGet, hCinc1, h1Lt1Addr]
      prog_pure_n 4
      refine wpOps_store_u32List (i := r) (v := disp2) ?_ ?_
        (by rw [hMidLen]; omega) (by rw [hMidLen]; omega) ?_
      · simp [envGet]
      · simp [envGet]; rfl
      prog_pure_n 6
      refine wpOps_store_u32List (i := 1 + lt1) (v := elem2) ?_ ?_
        (by simp; omega) (by simp; omega) ?_
      · simp [envGet, hCinc1, h1Lt1Addr]
      · simp [envGet]; rfl
      prog_pure_n 1
      dsimp only [wpOps]
      prog_term
      rw [bv64_ptr_add_8 ptr r, hCinc1, hCinc2]
      split
      · rename_i hContLoop
        have hNextLt : r + 2 < xs.length - 1 :=
          (bv64_ptr_ult_iff hNoWrap (by omega) (by omega)).mp hContLoop
        refine Entails.trans ?_ (ih (xs.length - (r + 2)) _ (by omega))
        refine Entails.trans ?_ (sepExists_intro _ xsNext)
        refine Entails.trans ?_ (sepExists_intro _ lt2)
        refine Entails.trans ?_ (sepExists_intro _ (r + 2))
        exact pure_sepConj_intro_left ⟨rfl, hStep2, hNextLt, rfl⟩ Entails.rfl
      · rename_i hExitLoop
        have hNextGe : xs.length - 1 ≤ r + 2 := Nat.le_of_not_lt fun hlt =>
          hExitLoop ((bv64_ptr_ult_iff hNoWrap (i := r + 2) (j := xs.length - 1)
            (by omega) (by omega)).mpr hlt)
        prog_enter
        prog_pure_n 3
        dsimp only [wpOps]
        prog_term
        split
        · rename_i hNeEnd
          have hREq : r + 2 = xs.length - 1 := by
            have hne : ptr + BitVec.ofNat 64 (4 * (r + 2)) ≠
                ptr + BitVec.ofNat 64 (4 * xs.length) := by
              simpa [bne_iff_ne] using hNeEnd
            have hneNat : r + 2 ≠ xs.length := fun heq => hne (by rw [heq])
            omega
          have hStep3 := Pure.lomutoCyclic_step pred hStep2 (by simp; omega)
          dsimp only at hStep3
          have ⟨_, _, _, hLt2Le, h1Lt2⟩ := lomutoCyclic_bounds hStep2
          have h1Lt2' : 1 + lt2 < xsNext.length := h1Lt2
          let elem3 := xsNext[r + 2]'(by rw [hNextLen]; omega)
          let disp3 := xsNext[1 + lt2]'h1Lt2'
          let xsEnd := (xsNext.set (r + 2 - 1) disp3).set (1 + lt2) elem3
          let lt3 := lt2 + if pred elem3 = true then 1 else 0
          have hEndLen : xsEnd.length = xs.length := by simp [xsEnd, hNextLen]
          have hInvEnd : Pure.LomutoCyclicInv pred xs xsEnd pivVal gapVal lt3 xsEnd.length := by
            have hr3 : r + 1 + 1 + 1 = xsEnd.length := by omega
            rw [hr3] at hStep3
            exact hStep3
          have h1Lt2Addr : (ptr + 4#64) + (BitVec.ofNat 64 lt2 <<< 2) =
              ptr + BitVec.ofNat 64 (4 * (1 + lt2)) := bv64_ptr4_add_shl2 ptr (by omega)
          have hCinc3 : (if pivVal.ule (xsNext[r + 2]'(by rw [hNextLen]; omega)) = true then
              BitVec.ofNat 64 lt2 else BitVec.ofNat 64 lt2 + 1#64) = BitVec.ofNat 64 lt3 :=
            bv64_cinc_lt lt2 pivVal elem3
          prog_enter
          prog_pure_n 7
          refine wpOps_load_u32List (i := 1 + lt2) ?_ h1Lt2' ?_
          · simp [envGet, h1Lt2Addr]
          prog_pure_n 2
          refine wpOps_load_u32List (i := r + 2) ?_ (by rw [hNextLen]; omega) ?_
          · simp [envGet]
          refine wpOps_store_u32List (i := r + 2 - 1) (v := disp3) ?_ ?_
            (by rw [hNextLen]; omega) (by rw [hNextLen]; omega) ?_
          · simp only [envGet, Val.as64]; exact bv64_ptr_sub_4 ptr (by omega)
          · simp [envGet]; rfl
          prog_pure_n 5
          refine wpOps_store_u32List (i := 1 + lt2) (v := elem3) ?_ ?_
            (by simp; omega) (by simp; omega) ?_
          · simp [envGet, h1Lt2Addr]
          · simp [envGet]; rfl
          prog_pure_n 4
          dsimp only [wpOps]
          prog_term
          rw [bv64_ptr_add_4 ptr (r + 2), show r + 2 + 1 = xs.length by omega, hCinc3]
          split
          · rename_i hStillNe
            exfalso
            simp at hStillNe
          · rename_i _
            prog_enter
            prog_pure_n 2
            dsimp only [wpOps]
            prog_term
            rw [bv64_ptr_sub_4 ptr (by omega)]
            exact quicksortU32_normal_finish_wp hLen hLenBound hInvEnd hRec
        · rename_i hEqEnd
          have hREq : r + 2 = xs.length := by
            have heq : ptr + BitVec.ofNat 64 (4 * (r + 2)) =
                ptr + BitVec.ofNat 64 (4 * xs.length) := by
              simpa [bne_iff_ne] using hEqEnd
            exact (bv64_ptr_eq_iff hNoWrap (by omega) (by omega)).mp heq
          have hInvEnd : Pure.LomutoCyclicInv pred xs xsNext pivVal gapVal lt2 xsNext.length := by
            have hr2 : r + 2 = xsNext.length := by omega
            simpa [hr2] using hStep2
          rw [bv64_ptr_sub_4 ptr (by omega), hREq]
          prog_enter
          dsimp only [wpOps]
          prog_term
          exact quicksortU32_normal_finish_wp hLen hLenBound hInvEnd hRec
    refine Entails.trans ?_ (hLoop (xs.length - 2) _)
    refine Entails.trans ?_ (sepExists_intro _ xsInit)
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ 2)
    exact pure_sepConj_intro_left ⟨rfl, hInv0, by omega, rfl⟩ Entails.rfl

/-! ## 4. Combined Partition Step (Blocks 25 → 28 → 29/35 → 30/36 → 23) -/

/-- Full partition step of `quicksort<u32>` from block 25 (after `cbz w22`) to block 23
(main loop header). Runs `choose_pivot`, decrements `limit`, dispatches on `ancPivotU32Res`
and `*anc < pivVal` into either equal-ancestor partition (block 30 → block 23) or normal
partition + recursive call (block 36 → block 45 `call 0 25` → block 23). -/
public theorem quicksortU32_partition_step_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {d : Nat} {ptr isLess x22 x23 : BitVec 64}
    {xs : List (BitVec 32)} {anc : AncPivot 32} {F : SepProp}
    (hLen : 33 ≤ xs.length)
    (hLenBound : xs.length < 2 ^ 60)
    (hMed3 : 64 ≤ xs.length →
      ptsTo ptr .full (u32ListBytes xs) ⊢
        wpProgCallN arm64V4Arch .erased P ext cfg onExit d 1 21
          [.int .w64 ptr,
           .int .w64 (ptr + BitVec.ofNat 64 (4 * (4 * (xs.length / 8)))),
           .int .w64 (ptr + BitVec.ofNat 64 (4 * (7 * (xs.length / 8)))),
           .int .w64 (BitVec.ofNat 64 (xs.length / 8))]
          (fun rets =>
            ∃ₛ pivIdx : Nat,
              ⌜pivIdx < xs.length ∧ rets = [.int .w64 (ptr + BitVec.ofNat 64 (4 * pivIdx))]⌝ ∗
              ptsTo ptr .full (u32ListBytes xs)))
    (hEqAnc : ∀ (ys : List (BitVec 32)) (splitIdx : Nat) (pivVal : BitVec 32),
      0 < splitIdx →
      splitIdx ≤ xs.length →
      ys.length = xs.length →
      ys.Perm xs →
      (∀ i (hi : i < ys.length), i < splitIdx → ys[i] = pivVal) →
      (∀ i (hi : i < ys.length), splitIdx ≤ i → pivVal.toNat < ys[i].toNat) →
      (ptsTo ptr .full (u32ListBytes (ys.take splitIdx)) ∗
       ptsTo (ptr + BitVec.ofNat 64 (4 * splitIdx)) .full (u32ListBytes (ys.drop splitIdx)) ∗
       ancPivotU32Res anc xs x23 ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
          ext cfg quicksortU32_l2 ab post tailPost onExit 23
          [.int .w64 (ptr + BitVec.ofNat 64 (4 * splitIdx)),
           .int .w64 (BitVec.ofNat 64 (xs.length - splitIdx)),
           .int .w64 isLess,
           .int .w64 (BitVec.zeroExtend 64 (x22.truncate 32 - 1#32)),
           .int .w64 0#64, .int .w64 28#64])
    (hNormal : ∀ (xs2 : List (BitVec 32)) (mid : Nat) (pivVal : BitVec 32)
      (hMidLt : mid < xs.length) (hXs2Len : xs2.length = xs.length),
      xs2.Perm xs →
      xs2[mid]'(by omega) = pivVal →
      (∀ i (hi : i < xs2.length), i < mid → xs2[i].toNat < pivVal.toNat) →
      (∀ i (hi : i < xs2.length), mid < i → pivVal.toNat ≤ xs2[i].toNat) →
      (ptsTo ptr .full (u32ListBytes (xs2.take mid)) ∗
       ptsTo (ptr + BitVec.ofNat 64 (4 * mid)) .full (Arm64.leBytes32 pivVal) ∗
       ptsTo (ptr + BitVec.ofNat 64 (4 * (mid + 1))) .full (u32ListBytes (xs2.drop (mid + 1))) ∗
       ancPivotU32Res anc xs x23 ∗ F) ⊢
        wpProgCallN arm64V4Arch .erased P ext cfg onExit d 0 25
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 mid), .int .w64 x23,
           .int .w64 (BitVec.zeroExtend 64 (x22.truncate 32 - 1#32)), .int .w64 isLess]
          (fun rets =>
            ⌜rets = []⌝ ∗
            wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
              ext cfg quicksortU32_l2 ab post tailPost onExit 23
              [.int .w64 (ptr + BitVec.ofNat 64 (4 * (mid + 1))),
               .int .w64 (BitVec.ofNat 64 (xs.length - 1 - mid)),
               .int .w64 isLess,
               .int .w64 (BitVec.zeroExtend 64 (x22.truncate 32 - 1#32)),
               .int .w64 (ptr + BitVec.ofNat 64 (4 * mid)), .int .w64 28#64])) :
    (ptsTo ptr .full (u32ListBytes xs) ∗ ancPivotU32Res anc xs x23 ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
        ext cfg quicksortU32_l2 ab post tailPost onExit 25
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length),
         .int .w64 isLess, .int .w64 x22, .int .w64 x23, .int .w64 28#64] := by
  refine quicksortU32_choose_pivot_wp hLen hLenBound hMed3 fun pivIdx hPivIdx => ?_
  have hEndPtr : ptr + (BitVec.ofNat 64 xs.length <<< 2) =
      ptr + BitVec.ofNat 64 (4 * xs.length) := by rw [bv64_ofNat_shl2 (by omega)]
  have hPivOff : (ptr + BitVec.ofNat 64 (4 * pivIdx)) - ptr = BitVec.ofNat 64 (4 * pivIdx) := by
    bv_omega
  prog_enter
  prog_pure_n 10
  dsimp only [wpOps]
  prog_term
  rw [hEndPtr, hPivOff]
  cases anc with
  | none =>
    -- `ancPivotU32Res none xs x23 = ⌜x23 = 0#64⌝`
    have hEqPre : (ptsTo ptr .full (u32ListBytes xs) ∗ ancPivotU32Res none xs x23 ∗ F) =
        (⌜x23 = 0#64⌝ ∗ ptsTo ptr .full (u32ListBytes xs) ∗ F) := by
      simp only [ancPivotU32Res]; sep_perm
    rw [hEqPre]
    apply pure_sepConj_elim_left; intro hX23
    subst hX23
    simp only [beq_self_eq_true, ↓reduceIte]
    -- Block 35 → Block 36 (normal partition)
    prog_enter
    refine wpOps_load_u32List (i := 0) ?_ (by omega) ?_
    · simp [envGet]
    prog_pure_n 2
    refine wpOps_load_u32List (i := pivIdx) ?_ hPivIdx ?_
    · simp [envGet]
    prog_pure_n 1
    dsimp only [wpOps]
    prog_term
    refine quicksortU32_normal_part_wp hLen hLenBound hPivIdx ?_
    intro xs2 mid hMidLt hXs2Len hXs2Perm hXs2Mid hXs2Lt hXs2Gt
    refine Entails.trans ?_
      (hNormal xs2 mid (xs[pivIdx]'hPivIdx) hMidLt hXs2Len hXs2Perm hXs2Mid hXs2Lt hXs2Gt)
    have hEq : (ptsTo ptr .full (u32ListBytes (xs2.take mid)) ∗
        ptsTo (ptr + BitVec.ofNat 64 (4 * mid)) .full (Arm64.leBytes32 (xs[pivIdx]'hPivIdx)) ∗
        ptsTo (ptr + BitVec.ofNat 64 (4 * (mid + 1))) .full (u32ListBytes (xs2.drop (mid + 1))) ∗
        ancPivotU32Res none xs 0#64 ∗ F) =
        (⌜(0#64 : BitVec 64) = 0#64⌝ ∗
         ptsTo ptr .full (u32ListBytes (xs2.take mid)) ∗
         ptsTo (ptr + BitVec.ofNat 64 (4 * mid)) .full (Arm64.leBytes32 (xs[pivIdx]'hPivIdx)) ∗
         ptsTo (ptr + BitVec.ofNat 64 (4 * (mid + 1))) .full (u32ListBytes (xs2.drop (mid + 1))) ∗
         F) := by
      simp only [ancPivotU32Res]; sep_perm
    rw [hEq]
    exact pure_sepConj_intro_left rfl Entails.rfl
  | some ancT =>
    rcases ancT with ⟨ancPtr, ancDq, ancVal⟩
    have hEqPre : (ptsTo ptr .full (u32ListBytes xs) ∗
        ancPivotU32Res (some (ancPtr, ancDq, ancVal)) xs x23 ∗ F) =
        (⌜x23 = ancPtr ∧ ancPtr ≠ 0#64 ∧ ∀ x ∈ xs, ancVal.toNat ≤ x.toNat⌝ ∗
         ptsTo ptr .full (u32ListBytes xs) ∗ ptsTo ancPtr ancDq (Arm64.leBytes32 ancVal) ∗ F) := by
      simp only [ancPivotU32Res]; sep_perm
    rw [hEqPre]
    apply pure_sepConj_elim_left; rintro ⟨rfl, hAncNe, hAncLe⟩
    have hBeqFalse : (x23 == 0#64) = false := beq_false_of_ne hAncNe
    simp only [hBeqFalse, Bool.false_eq_true, ↓reduceIte]
    -- Block 29: load `*x23`, `*pivPtr`, `*ptr`, compare `ancVal < pivVal`
    prog_enter
    refine wpOps_load_ptsTo_pulled_erased
      (A := progArchN arm64V4Arch .erased P ext cfg onExit d) (w := .w32)
      (a := x23) (dq := ancDq) (bs := Arm64.leBytes32 ancVal)
      (F := ptsTo ptr .full (u32ListBytes xs) ∗ F)
      ?_ (by simp [envGet]) (by exact leBytes32_len _) ?_
    · show ptsTo ptr .full (u32ListBytes xs) ∗ ptsTo x23 ancDq (Arm64.leBytes32 ancVal) ∗ F =
        ptsTo x23 ancDq (Arm64.leBytes32 ancVal) ∗ (ptsTo ptr .full (u32ListBytes xs) ∗ F)
      sep_perm
    rw [val_decodeLE_w32_leBytes32]
    prog_pure_n 1
    refine wpOps_load_u32List (i := pivIdx) ?_ hPivIdx ?_
    · simp [envGet]
    prog_pure_n 1
    refine wpOps_load_u32List (i := 0) ?_ (by omega) ?_
    · simp [envGet]
    prog_pure_n 2
    dsimp only [wpOps]
    prog_term
    split
    · -- `ancVal < pivVal` → Block 36 (normal partition)
      rename_i _
      refine quicksortU32_normal_part_wp hLen hLenBound hPivIdx ?_
      intro xs2 mid hMidLt hXs2Len hXs2Perm hXs2Mid hXs2Lt hXs2Gt
      refine Entails.trans ?_
        (hNormal xs2 mid (xs[pivIdx]'hPivIdx) hMidLt hXs2Len hXs2Perm hXs2Mid hXs2Lt hXs2Gt)
      have hEq : (ptsTo ptr .full (u32ListBytes (xs2.take mid)) ∗
          ptsTo (ptr + BitVec.ofNat 64 (4 * mid)) .full (Arm64.leBytes32 (xs[pivIdx]'hPivIdx)) ∗
          ptsTo (ptr + BitVec.ofNat 64 (4 * (mid + 1))) .full (u32ListBytes (xs2.drop (mid + 1))) ∗
          ancPivotU32Res (some (x23, ancDq, ancVal)) xs x23 ∗ F) =
          (⌜x23 = x23 ∧ x23 ≠ 0#64 ∧ ∀ x ∈ xs, ancVal.toNat ≤ x.toNat⌝ ∗
           ptsTo ptr .full (u32ListBytes (xs2.take mid)) ∗
           ptsTo (ptr + BitVec.ofNat 64 (4 * mid)) .full (Arm64.leBytes32 (xs[pivIdx]'hPivIdx)) ∗
           ptsTo (ptr + BitVec.ofNat 64 (4 * (mid + 1))) .full (u32ListBytes (xs2.drop (mid + 1))) ∗
           ptsTo x23 ancDq (Arm64.leBytes32 ancVal) ∗ F) := by
        simp only [ancPivotU32Res]; sep_perm
      rw [hEq]
      exact pure_sepConj_intro_left ⟨rfl, hAncNe, hAncLe⟩ Entails.rfl
    · -- `¬ (ancVal < pivVal)` ⇒ `pivVal = ancVal` → Block 30 (equal-ancestor partition)
      rename_i hNotLt
      have hPivLeAnc : (xs[pivIdx]'hPivIdx).toNat ≤ ancVal.toNat := by
        have : ¬ (ancVal.toNat < (xs[pivIdx]'hPivIdx).toNat) := by
          simpa [BitVec.ult] using hNotLt
        omega
      have hAncLePiv : ancVal.toNat ≤ (xs[pivIdx]'hPivIdx).toNat :=
        hAncLe _ (List.getElem_mem hPivIdx)
      refine quicksortU32_eq_anc_part_wp hLen hLenBound hPivIdx ?_
      intro ys splitIdx hPos hLeLen hYsLen hYsPerm hYsLe hYsGt
      have hSplitAt := u32Array_split_at ptr .full ys splitIdx (by omega) (by omega)
      refine Entails.trans ?_
        (hEqAnc ys splitIdx (xs[pivIdx]'hPivIdx) hPos hLeLen hYsLen hYsPerm ?_ hYsGt)
      · have hEq : (ptsTo ptr .full (u32ListBytes (ys.take splitIdx)) ∗
            ptsTo (ptr + BitVec.ofNat 64 (4 * splitIdx)) .full (u32ListBytes (ys.drop splitIdx)) ∗
            ancPivotU32Res (some (x23, ancDq, ancVal)) xs x23 ∗ F) =
            (⌜x23 = x23 ∧ x23 ≠ 0#64 ∧ ∀ x ∈ xs, ancVal.toNat ≤ x.toNat⌝ ∗
             ptsTo ptr .full (u32ListBytes ys) ∗
             ptsTo x23 ancDq (Arm64.leBytes32 ancVal) ∗ F) := by
          simp only [ancPivotU32Res]; rw [hSplitAt]; sep_perm
        rw [hEq]
        exact pure_sepConj_intro_left ⟨rfl, hAncNe, hAncLe⟩ Entails.rfl
      · intro i hi hlt
        have hle := hYsLe i hi hlt
        have hmem : ys[i] ∈ xs := hYsPerm.subset (List.getElem_mem hi)
        have hge := hAncLe _ hmem
        apply BitVec.eq_of_toNat_eq
        omega

end VerifiedLibraries.RustStd.Sort
