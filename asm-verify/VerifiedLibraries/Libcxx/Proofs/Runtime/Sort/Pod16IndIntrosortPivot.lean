/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Proofs.Pure.Introsort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16Defs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16IndDefs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16IndIntrosortCommon
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16V5Helpers
import VerifiedLibraries.Libcxx.Generated.StdIntrosortPod16IndDecomp

set_option autoImplicit false

/-!
# Pivot Selection Paths (`B12`–`B59`) for Indirect-Comparator 16-Byte POD `__introsort`

Verifies the pivot-selection phase (`n ≥ 24`) of `std::__1::__introsort` on 16-byte POD elements:

- `24 ≤ n < 129` (`B16`–`B18`, `B22`–`B25`, `B35`–`B39`): median-of-3 on `(mid, 0, n - 1)`,
  establishing `lt ys[n - 1] ys[0] = false` (right-guard witness `m = n - 1`).
- `n ≥ 129` (`B13`–`B15`, `B19`–`B21`, `B26`–`B34`, `B40`–`B59`): Tukey ninther
  (`sort3 (0, mid, n - 1)`, `sort3 (1, mid - 1, n - 2)`, `sort3 (2, mid + 1, n - 3)`,
  `sort3 (mid - 1, mid, mid + 1)`, then swap `(0, mid)` in `B59`), establishing
  `lt ys[mid + 1] ys[0] = false` (right-guard witness `m = mid + 1`).
-/

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open AsmCore.Process VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdIntrosortPod16IndDecomp

/-! ## 1. Slot-Preserving Helpers & BitVec Lemmas -/

private theorem bv64_shl4_ofNat (k : Nat) (hk : 16 * k < 2 ^ 64) :
    (BitVec.ofNat 64 k) <<< 4 = BitVec.ofNat 64 (16 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq]
  omega

private theorem bv64_first_add_8_eq_idx0_hi (first : BitVec 64) :
    first + 8#64 = first + BitVec.ofNat 64 (16 * 0) + 8#64 := by bv_omega

private theorem bv64_zext_or0_trunc32_and1_zero {r0 : BitVec 64} {b : Bool} (hr : r0.getLsbD 0 = b) :
    ((BitVec.zeroExtend 64 (BitVec.truncate 32 r0) &&& 1#64) == 0#64) = !b := by
  have h0 : (BitVec.zeroExtend 64 (BitVec.truncate 32 r0)).getLsbD 0 = b := by
    rw [bv64_zext_trunc32_getLsbD0]; exact hr
  exact bv64_and1_eq_zero_iff h0

private theorem valid_of_perm_p {valid : Pod16 → Prop} {xs ys : List Pod16}
    (hV : ∀ x ∈ xs, valid x) (hP : ys.Perm xs) : ∀ x ∈ ys, valid x :=
  fun _ hx => hV _ (hP.subset hx)

private theorem temp16_of_ptsTo (a : BitVec 64) (v : Pod16) :
    ptsTo a .full (pod16Bytes v) ⊢ Temp16 a :=
  temp16_of_pod16 a v

/-- Store a `Pod16` into `Temp16` at slot 2, leaving `ptsTo a .full (pod16Bytes v)` at slot 2. -/
private theorem wp_slot2_store_temp16 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {A C D F : SepProp} {a : BitVec 64} {v : Pod16}
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = .v128 (pod16ToU128 v))
    (hCont : (A ∗ ptsTo a .full (pod16Bytes v) ∗ C ∗ D ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k) :
    (A ∗ Temp16 a ∗ C ∗ D ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.store .w128 addrVar valVar :: rest) env k := by
  refine Entails.trans sep_pull2 ?_
  exact wpIntroOps_store_temp16 hAddr hVal (Entails.trans sep_pull2 hCont)

/-- Store a `Pod16` into `Temp16` at slot 2 and immediately repack it as `Temp16` (for swaps that
    spill to the frame scratch slot without reloading from it). -/
private theorem wp_slot2_store_temp16_keep {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {A C D F : SepProp} {a : BitVec 64} {v : Pod16}
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = .v128 (pod16ToU128 v))
    (hCont : (A ∗ Temp16 a ∗ C ∗ D ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k) :
    (A ∗ Temp16 a ∗ C ∗ D ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.store .w128 addrVar valVar :: rest) env k := by
  refine wp_slot2_store_temp16 hAddr hVal ?_
  exact Entails.trans (sepConj_mono_right A (sepConj_mono_left _ (temp16_of_ptsTo a v))) hCont

/-- Load from `ptsTo a .full (pod16Bytes v)` at slot 2 and release it back to `Temp16 a`. -/
private theorem wp_slot2_load_temp16 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {A C D F : SepProp} {a : BitVec 64} {v : Pod16}
    (hAddr : (envGet env addrVar).as64 = a)
    (hCont : (A ∗ Temp16 a ∗ C ∗ D ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) rest
        (.v128 (pod16ToU128 v) :: env) k) :
    (A ∗ ptsTo a .full (pod16Bytes v) ∗ C ∗ D ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.load .w128 addrVar :: rest) env k := by
  refine Entails.trans sep_pull2 ?_
  exact wpIntroOps_load_temp16_release hAddr (Entails.trans sep_pull2 hCont)

/-- Load a 64-bit word from `ptsToU64` at slot 3, preserving all 5 slots. -/
private theorem wp_slot3_load_u64 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {A B D F : SepProp} {a v : BitVec 64} {dq : Dfrac}
    (hAddr : (envGet env addrVar).as64 = a)
    (hCont : (A ∗ B ∗ ptsToU64 a dq v ∗ D ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) rest
        (.int .w64 v :: env) k) :
    (A ∗ B ∗ ptsToU64 a dq v ∗ D ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.load .w64 addrVar :: rest) env k := by
  refine Entails.trans sep_pull3 ?_
  exact wpIntroOps_load_u64 hAddr (Entails.trans (by sep_perm) hCont)

/-- Step an indirect comparator `BLR` using `cmpMem` at slot 4, preserving all 5 slots. -/
private theorem wp_slot4_cmp {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {targetVar : VarId} {argVars : List VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem A B C F : SepProp}
    {cmpFn : BitVec 64} {cmpStack : Nat} {a b : Pod16}
    (hCall : ext.callsInd cmpFn 1 (pod16IndCmpV4Spec 1 lt valid cmpMem cmpStack))
    (hFn : (envGet env targetVar).as64 = cmpFn)
    (hArgs : envGetList env argVars =
      [.int .w64 a.1, .int .w64 a.2, .int .w64 b.1, .int .w64 b.2])
    (ha : valid a) (hb : valid b)
    (hCont : ∀ r0 : BitVec 64, r0.getLsbD 0 = lt a b →
      (A ∗ B ∗ C ∗ cmpMem ∗ F) ⊢
        wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) rest
          (.int .w64 r0 :: env) k) :
    (A ∗ B ∗ C ∗ cmpMem ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.callInd targetVar 1 argVars :: rest) env k := by
  refine Entails.trans sep_pull4 ?_
  exact wpIntroOps_callInd_cmp hCall hFn hArgs ha hb fun r0 hr0 =>
    Entails.trans (by sep_perm) (hCont r0 hr0)

/-! ## 2. Median-of-3 (`24 ≤ n < 129`: `B16`–`B18`, `B22`–`B25`, `B35`–`B39`) -/

/-- `B16` (`24 ≤ n < 129`): sorts `(mid, 0, n - 1)` so `ys[mid] ≤ ys[0] ≤ ys[n - 1]`, guaranteeing
    `lt ys[n - 1] ys[0] = false`, and jumps to `B60` (`leftmost = false`) or `B61` (`leftmost = true`). -/
private theorem wpIntro_B16_med3
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {cmpStack : Nat}
    {xs : List Pod16} {first last compSlot lmVal depthState : BitVec 64} {leftmost : Bool}
    {F : SepProp}
    (hord : StrictWeakOrder lt)
    (hBase : IntrosortIndBaseExt ext ab lt valid cmpMem dqComp cmpFn cmpStack)
    (hGe24 : 24 ≤ xs.length)
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hBound : 16 * xs.length ≤ 2 ^ 48)
    (hLm : lmVal.getLsbD 0 = leftmost)
    (hValid : ∀ x ∈ xs, valid x)
    (hCont : ∀ ys : List Pod16, ys.Perm xs →
      (∃ m : Nat, ∃ hm : m < ys.length, 1 ≤ m ∧ lt (ys[m]'hm) (ys[0]'(by omega)) = false) →
      (ptsTo first .full (pod16ListBytes ys) ∗ Temp16 (ab 0 + 80#64) ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
        wpIntroBlk ext onExit ab post tailPost (if leftmost then 61 else 60)
          [.int .w64 compSlot, .int .w64 last, .int .w64 lmVal, .int .w64 first,
           .int .w64 (ab 0 + 96#64), .int .w64 depthState]) :
    (ptsTo first .full (pod16ListBytes xs) ∗ Temp16 (ab 0 + 80#64) ∗
      ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
      wpIntroBlk ext onExit ab post tailPost 16
        [.int .w64 compSlot, .int .w64 last, .int .w64 lmVal, .int .w64 first,
         .int .w64 (ab 0 + 96#64), .int .w64 (first + BitVec.ofNat 64 (16 * (xs.length / 2))),
         .int .w64 cmpFn, .int .w64 depthState] := by
  let n := xs.length
  let mid := n / 2
  rw [show xs.length / 2 = mid from rfl]
  have hBnd64 : 16 * xs.length ≤ 2 ^ 64 := by omega
  have h0Lt : 0 < xs.length := by omega
  have hMidLt : mid < xs.length := by omega
  have hEndLt : n - 1 < xs.length := by omega
  have h0NeMid : (0 : Nat) ≠ mid := by omega
  have h0NeEnd : (0 : Nat) ≠ n - 1 := by omega
  have hMidNeEnd : mid ≠ n - 1 := by omega
  have hv0 : valid (xs[0]'h0Lt) := hValid _ (List.getElem_mem _)
  have hvMid : valid (xs[mid]'hMidLt) := hValid _ (List.getElem_mem _)
  have hvEnd : valid (xs[n - 1]'hEndLt) := hValid _ (List.getElem_mem _)
  have hEndAddr : last + 0xfffffffffffffff0#64 = first + BitVec.ofNat 64 (16 * (n - 1)) := by
    rw [hLast]; exact bv64_16_mul_add_neg16 first (by omega)
  have hEndSub : last - 16#64 = first + BitVec.ofNat 64 (16 * (n - 1)) := by
    rw [hLast, show 16 * xs.length = 16 * (n - 1) + 16 by omega]; bv_omega
  -- Shared continuation B38 -> B60/B39->B61
  have hB38 : ∀ ys : List Pod16, (hP : ys.Perm xs) →
      lt (ys[n - 1]'(by rw [hP.length_eq]; omega)) (ys[0]'(by rw [hP.length_eq]; omega)) = false →
      (ptsTo first .full (pod16ListBytes ys) ∗ Temp16 (ab 0 + 80#64) ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
        wpIntroBlk ext onExit ab post tailPost 38
          [.int .w64 compSlot, .int .w64 last, .int .w64 lmVal, .int .w64 first,
           .int .w64 (ab 0 + 96#64), .int .w64 depthState] := by
    intro ys hP hG
    have hW : ∃ m : Nat, ∃ hm : m < ys.length, 1 ≤ m ∧ lt (ys[m]'hm) (ys[0]'(by omega)) = false :=
      ⟨n - 1, by rw [hP.length_eq]; omega, by omega, hG⟩
    prog_enter; prog_pure_n 4; prog_term; prog_term
    rw [bv64_and1_eq_zero_iff hLm]
    cases leftmost with
    | false =>
      simp only [Bool.not_false, ↓reduceIte] at hCont ⊢
      exact hCont ys hP hW
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCont ⊢
      prog_enter; prog_term; prog_term
      exact hCont ys hP hW
  -- Shared finish B37 (stores Temp16 into n - 1 -> B38)
  have hB37 : ∀ (ys : List Pod16) (v : Pod16),
      (hLy : ys.length = n) → (ys.set (n - 1) v).Perm xs →
      lt v ((ys.set (n - 1) v)[0]'(by simp [hLy]; omega)) = false →
      (ptsTo first .full (pod16ListBytes ys) ∗ ptsTo (ab 0 + 80#64) .full (pod16Bytes v) ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
        wpIntroBlk ext onExit ab post tailPost 37
          [.int .w64 compSlot, .int .w64 last, .int .w64 lmVal, .int .w64 first,
           .int .w64 (ab 0 + 96#64), .int .w64 (last - 16#64), .int .w64 depthState] := by
    intro ys v hLy hP hG
    prog_enter; prog_pure_n 2
    refine wp_slot2_load_temp16 (by simp [envGet]) ?_
    refine wpIntroOps_store_pod16_v128 (i := n - 1) (v := v) (by omega) (by omega)
      (by simp [envGet, hEndSub]) (by simp [envGet]) ?_
    prog_term; prog_term
    exact hB38 (ys.set (n - 1) v) hP (by simpa [List.getElem_set_self] using hG)
  -- B16: cmp1 = lt xs[0] xs[mid], cmp2 = lt xs[n - 1] xs[0]
  prog_enter
  refine wpIntroOps_load_pod16_lo (i := 0) h0Lt hBnd64 (by simp [envGet]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_hi (i := 0) h0Lt hBnd64 (by simp [envGet, bv64_first_add_8_eq_idx0_hi]) ?_
  refine wpIntroOps_load_pod16_lo (i := mid) hMidLt hBnd64 (by simp [envGet]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_hi (i := mid) hMidLt hBnd64 (by simp [envGet]) ?_
  refine wp_slot4_cmp hBase.indCmp (a := xs[0]'h0Lt) (b := xs[mid]'hMidLt)
    (by simp [envGet]) (by simp [envGetList, envGet]) hv0 hvMid fun r01 hr01 => ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_lo (i := n - 1) hEndLt hBnd64 (by simp [envGet, hEndAddr]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_hi (i := n - 1) hEndLt hBnd64 (by simp [envGet, hEndAddr]) ?_
  prog_pure_n 4
  refine wpIntroOps_load_pod16_lo (i := 0) h0Lt hBnd64 (by simp [envGet]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_hi (i := 0) h0Lt hBnd64 (by simp [envGet, bv64_first_add_8_eq_idx0_hi]) ?_
  refine wp_slot3_load_u64 (by simp [envGet]) ?_
  prog_pure_n 2
  refine wp_slot4_cmp hBase.indCmp (a := xs[n - 1]'hEndLt) (b := xs[0]'h0Lt)
    (by simp [envGet]) (by simp [envGetList, envGet]) hvEnd hv0 fun r12 hr12 => ?_
  prog_pure_n 4; prog_term; prog_term
  rw [bv64_zext_or0_trunc32_and1_zero hr01]
  cases hc01 : lt (xs[0]'h0Lt) (xs[mid]'hMidLt) with
  | false =>
    -- B22: xs[mid] ≤ xs[0]
    simp only [Bool.not_false, ↓reduceIte]
    prog_enter; prog_pure_n 4; prog_term; prog_term
    rw [bv64_and1_eq_zero_iff hr12]
    cases hc12 : lt (xs[n - 1]'hEndLt) (xs[0]'h0Lt) with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact hB38 xs (List.Perm.refl xs) hc12
    | true =>
      -- B23: swap (0, n - 1) via Temp16, then cmp(xs1[0], xs1[mid])
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      refine wpIntroOps_load_pod16_v128 (i := 0) h0Lt hBnd64 (by simp [envGet]) ?_
      prog_pure_n 4
      refine wp_slot2_store_temp16 (by simp [envGet]) (by simp [envGet]; rfl) ?_
      refine wpIntroOps_load_pod16_v128 (i := n - 1) hEndLt hBnd64 (by simp [envGet, hEndSub]) ?_
      refine wpIntroOps_store_pod16_v128 (i := 0) (v := xs[n - 1]'hEndLt) h0Lt hBnd64
        (by simp [envGet]) (by simp [envGet]) ?_
      prog_pure_n 2
      refine wp_slot2_load_temp16 (by simp [envGet]) ?_
      refine wpIntroOps_store_pod16_v128 (i := n - 1) (v := xs[0]'h0Lt) (by simp; omega)
        (by simp; omega) (by simp [envGet, hEndSub]) (by simp [envGet]) ?_
      rw [list_swap_set_set h0Lt hEndLt]
      let xs1 := listSwap xs 0 (n - 1)
      rw [show listSwap xs 0 (n - 1) = xs1 from rfl]
      have hL1 : xs1.length = n := listSwap_length xs 0 (n - 1)
      have hP1 : xs1.Perm xs := listSwap_perm xs 0 (n - 1)
      have h10 : xs1[0]'(by rw [hL1]; omega) = xs[n - 1]'hEndLt := listSwap_getElem_left xs h0Lt hEndLt
      have h1E : xs1[n - 1]'(by rw [hL1]; omega) = xs[0]'h0Lt := listSwap_getElem_right xs h0Lt hEndLt
      have h1M : xs1[mid]'(by rw [hL1]; omega) = xs[mid]'hMidLt :=
        listSwap_getElem_other xs h0Lt hEndLt hMidLt h0NeMid.symm hMidNeEnd
      refine wpIntroOps_load_pod16_lo (i := 0) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_hi (i := 0) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet, bv64_first_add_8_eq_idx0_hi]) ?_
      refine wp_slot3_load_u64 (by simp [envGet]) ?_
      refine wpIntroOps_load_pod16_lo (i := mid) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_hi (i := mid) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet]) ?_
      refine wp_slot4_cmp hBase.indCmp (a := xs1[0]'(by rw [hL1]; omega))
        (b := xs1[mid]'(by rw [hL1]; omega))
        (by simp [envGet]) (by simp [envGetList, envGet])
        (by rw [h10]; exact hvEnd) (by rw [h1M]; exact hvMid) fun r2 hr2 => ?_
      prog_pure_n 4; prog_term; prog_term
      rw [bv64_and1_eq_zero_iff hr2]
      cases hc2 : lt (xs1[0]'(by rw [hL1]; omega)) (xs1[mid]'(by rw [hL1]; omega)) with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact hB38 xs1 hP1 (by rw [h1E, h10]; exact hord.asymm _ _ hc12)
      | true =>
        -- B24: swap (mid, 0) via Temp16, then branch on lmVal -> B60 / B25->B61
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        prog_enter
        refine wpIntroOps_load_pod16_v128 (i := mid) (by rw [hL1]; omega) (by rw [hL1]; omega)
          (by simp [envGet]) ?_
        prog_pure_n 2
        refine wp_slot2_store_temp16 (by simp [envGet]) (by simp [envGet]; rfl) ?_
        refine wpIntroOps_load_pod16_v128 (i := 0) (by rw [hL1]; omega) (by rw [hL1]; omega)
          (by simp [envGet]) ?_
        refine wpIntroOps_store_pod16_v128 (i := mid) (v := xs1[0]'(by rw [hL1]; omega))
          (by rw [hL1]; omega) (by rw [hL1]; omega) (by simp [envGet]) (by simp [envGet]) ?_
        prog_pure_n 2
        refine wp_slot2_load_temp16 (by simp [envGet]) ?_
        refine wpIntroOps_store_pod16_v128 (i := 0) (v := xs1[mid]'(by rw [hL1]; omega))
          (by simp [hL1]; omega) (by simp [hL1]; omega) (by simp [envGet]) (by simp [envGet]) ?_
        rw [list_swap_set_set (show mid < xs1.length by rw [hL1]; omega)
          (show 0 < xs1.length by rw [hL1]; omega)]
        let xs2 := listSwap xs1 mid 0
        have hL2 : xs2.length = n := by rw [listSwap_length, hL1]
        have hP2 : xs2.Perm xs := (listSwap_perm xs1 mid 0).trans hP1
        have h20 : xs2[0]'(by rw [hL2]; omega) = xs[mid]'hMidLt := by
          rw [listSwap_getElem_right xs1 (by rw [hL1]; omega) (by rw [hL1]; omega), h1M]
        have h2E : xs2[n - 1]'(by rw [hL2]; omega) = xs[0]'h0Lt := by
          rw [listSwap_getElem_other xs1 (by rw [hL1]; omega) (by rw [hL1]; omega)
            (by rw [hL1]; omega) hMidNeEnd.symm h0NeEnd.symm, h1E]
        have hW2 : ∃ m : Nat, ∃ hm : m < xs2.length, 1 ≤ m ∧
            lt (xs2[m]'hm) (xs2[0]'(by omega)) = false :=
          ⟨n - 1, by rw [hL2]; omega, by omega, by rw [h2E, h20]; exact hc01⟩
        prog_pure_n 4; prog_term; prog_term
        rw [bv64_and1_eq_zero_iff hLm]
        cases leftmost with
        | false =>
          simp only [Bool.not_false, ↓reduceIte] at hCont ⊢
          exact hCont xs2 hP2 hW2
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCont ⊢
          prog_enter; prog_term; prog_term
          exact hCont xs2 hP2 hW2
  | true =>
    -- B17: xs[0] < xs[mid]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_pure_n 4; prog_term; prog_term
    rw [bv64_and1_eq_zero_iff hr12]
    cases hc12 : lt (xs[n - 1]'hEndLt) (xs[0]'h0Lt) with
    | false =>
      -- B35: swap (mid, 0) via Temp16, then cmp(xs1[n - 1], xs1[0])
      simp only [Bool.not_false, ↓reduceIte]
      prog_enter
      refine wpIntroOps_load_pod16_v128 (i := mid) hMidLt hBnd64 (by simp [envGet]) ?_
      prog_pure_n 2
      refine wp_slot2_store_temp16 (by simp [envGet]) (by simp [envGet]; rfl) ?_
      refine wpIntroOps_load_pod16_v128 (i := 0) h0Lt hBnd64 (by simp [envGet]) ?_
      refine wpIntroOps_store_pod16_v128 (i := mid) (v := xs[0]'h0Lt) hMidLt hBnd64
        (by simp [envGet]) (by simp [envGet]) ?_
      prog_pure_n 2
      refine wp_slot2_load_temp16 (by simp [envGet]) ?_
      refine wpIntroOps_store_pod16_v128 (i := 0) (v := xs[mid]'hMidLt) (by simp; omega)
        (by simp; omega) (by simp [envGet]) (by simp [envGet]) ?_
      rw [list_swap_set_set hMidLt h0Lt]
      let xs1 := listSwap xs mid 0
      rw [show listSwap xs mid 0 = xs1 from rfl]
      have hL1 : xs1.length = n := listSwap_length xs mid 0
      have hP1 : xs1.Perm xs := listSwap_perm xs mid 0
      have h10 : xs1[0]'(by rw [hL1]; omega) = xs[mid]'hMidLt := listSwap_getElem_right xs hMidLt h0Lt
      have h1E : xs1[n - 1]'(by rw [hL1]; omega) = xs[n - 1]'hEndLt :=
        listSwap_getElem_other xs hMidLt h0Lt hEndLt hMidNeEnd.symm h0NeEnd.symm
      prog_pure_n 2
      refine wpIntroOps_load_pod16_lo (i := n - 1) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet, hEndAddr]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_hi (i := n - 1) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet, hEndAddr]) ?_
      refine wp_slot3_load_u64 (by simp [envGet]) ?_
      refine wpIntroOps_load_pod16_lo (i := 0) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_hi (i := 0) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet, bv64_first_add_8_eq_idx0_hi]) ?_
      refine wp_slot4_cmp hBase.indCmp (a := xs1[n - 1]'(by rw [hL1]; omega))
        (b := xs1[0]'(by rw [hL1]; omega))
        (by simp [envGet]) (by simp [envGetList, envGet])
        (by rw [h1E]; exact hvEnd) (by rw [h10]; exact hvMid) fun r2 hr2 => ?_
      prog_pure_n 4; prog_term; prog_term
      rw [bv64_and1_eq_zero_iff hr2]
      cases hc2 : lt (xs1[n - 1]'(by rw [hL1]; omega)) (xs1[0]'(by rw [hL1]; omega)) with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact hB38 xs1 hP1 hc2
      | true =>
        -- B36 -> B37: swap (0, n - 1) via Temp16
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        prog_enter
        refine wpIntroOps_load_pod16_v128 (i := 0) (by rw [hL1]; omega) (by rw [hL1]; omega)
          (by simp [envGet]) ?_
        prog_pure_n 4
        refine wp_slot2_store_temp16 (by simp [envGet]) (by simp [envGet]; rfl) ?_
        refine wpIntroOps_load_pod16_v128 (i := n - 1) (by rw [hL1]; omega) (by rw [hL1]; omega)
          (by simp [envGet, hEndSub]) ?_
        refine wpIntroOps_store_pod16_v128 (i := 0) (v := xs1[n - 1]'(by rw [hL1]; omega))
          (by rw [hL1]; omega) (by rw [hL1]; omega) (by simp [envGet]) (by simp [envGet]) ?_
        prog_term; prog_term
        refine hB37 (xs1.set 0 (xs1[n - 1]'(by rw [hL1]; omega))) (xs1[0]'(by rw [hL1]; omega))
          (by simp [hL1]) ?_ ?_
        · rw [list_swap_set_set (show 0 < xs1.length by rw [hL1]; omega)
            (show n - 1 < xs1.length by rw [hL1]; omega)]
          exact (listSwap_perm xs1 0 (n - 1)).trans hP1
        · rw [List.getElem_set_ne h0NeEnd.symm, List.getElem_set_self]
          exact hord.asymm _ _ hc2
    | true =>
      -- B18 -> B37: swap (mid, n - 1) via Temp16
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      refine wpIntroOps_load_pod16_v128 (i := mid) hMidLt hBnd64 (by simp [envGet]) ?_
      prog_pure_n 4
      refine wp_slot2_store_temp16 (by simp [envGet]) (by simp [envGet]; rfl) ?_
      refine wpIntroOps_load_pod16_v128 (i := n - 1) hEndLt hBnd64 (by simp [envGet, hEndSub]) ?_
      refine wpIntroOps_store_pod16_v128 (i := mid) (v := xs[n - 1]'hEndLt) hMidLt hBnd64
        (by simp [envGet]) (by simp [envGet]) ?_
      prog_term; prog_term
      refine hB37 (xs.set mid (xs[n - 1]'hEndLt)) (xs[mid]'hMidLt) (by simp [n]) ?_ ?_
      · rw [list_swap_set_set hMidLt hEndLt]
        exact listSwap_perm xs mid (n - 1)
      · rw [List.getElem_set_ne h0NeEnd.symm, List.getElem_set_ne h0NeMid.symm]
        exact hord.asymm _ _ hc01

/-! ## 3. Tukey Ninther (`n ≥ 129`): Stage 1 (`B13` → `B29`) -/

/-- `B13` (`n ≥ 129`): `sort3 (0, mid, n - 1)` → `B29` (only permutation needed). -/
private theorem wpIntro_B13_sort3_a
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {cmpStack : Nat}
    {xs : List Pod16} {first last compSlot lmVal depthState : BitVec 64} {F : SepProp}
    (hBase : IntrosortIndBaseExt ext ab lt valid cmpMem dqComp cmpFn cmpStack)
    (hGe129 : 129 ≤ xs.length)
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hBound : 16 * xs.length ≤ 2 ^ 48)
    (hValid : ∀ x ∈ xs, valid x)
    (hCont : ∀ ys : List Pod16, ys.Perm xs →
      (ptsTo first .full (pod16ListBytes ys) ∗ Temp16 (ab 0 + 80#64) ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
        wpIntroBlk ext onExit ab post tailPost 29
          [.int .w64 compSlot, .int .w64 last, .int .w64 lmVal, .int .w64 first,
           .int .w64 (ab 0 + 96#64), .int .w64 (first + BitVec.ofNat 64 (16 * (xs.length / 2))),
           .int .w64 depthState]) :
    (ptsTo first .full (pod16ListBytes xs) ∗ Temp16 (ab 0 + 80#64) ∗
      ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
      wpIntroBlk ext onExit ab post tailPost 13
        [.int .w64 compSlot, .int .w64 last, .int .w64 lmVal, .int .w64 first,
         .int .w64 (ab 0 + 96#64), .int .w64 (first + BitVec.ofNat 64 (16 * (xs.length / 2))),
         .int .w64 cmpFn, .int .w64 depthState] := by
  let n := xs.length
  let mid := n / 2
  rw [show xs.length / 2 = mid from rfl]
  have hBnd64 : 16 * xs.length ≤ 2 ^ 64 := by omega
  have h0Lt : 0 < xs.length := by omega
  have hMidLt : mid < xs.length := by omega
  have hEndLt : n - 1 < xs.length := by omega
  have hEndAddr : last + 0xfffffffffffffff0#64 = first + BitVec.ofNat 64 (16 * (n - 1)) := by
    rw [hLast]; exact bv64_16_mul_add_neg16 first (by omega)
  have hEndSub : last - 16#64 = first + BitVec.ofNat 64 (16 * (n - 1)) := by
    rw [hLast, show 16 * xs.length = 16 * (n - 1) + 16 by omega]; bv_omega
  have hv0 : valid (xs[0]'h0Lt) := hValid _ (List.getElem_mem _)
  have hvMid : valid (xs[mid]'hMidLt) := hValid _ (List.getElem_mem _)
  have hvEnd : valid (xs[n - 1]'hEndLt) := hValid _ (List.getElem_mem _)
  -- Shared finish B28: load Temp16 -> store into n - 1 -> B29
  have hB28 : ∀ (ys : List Pod16) (v : Pod16),
      ys.length = n → (ys.set (n - 1) v).Perm xs →
      (ptsTo first .full (pod16ListBytes ys) ∗ ptsTo (ab 0 + 80#64) .full (pod16Bytes v) ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
        wpIntroBlk ext onExit ab post tailPost 28
          [.int .w64 compSlot, .int .w64 last, .int .w64 lmVal, .int .w64 first,
           .int .w64 (ab 0 + 96#64), .int .w64 (first + BitVec.ofNat 64 (16 * mid)),
           .int .w64 (last - 16#64), .int .w64 depthState] := by
    intro ys v hLy hP
    prog_enter; prog_pure_n 2
    refine wp_slot2_load_temp16 (by simp [envGet]) ?_
    refine wpIntroOps_store_pod16_v128 (i := n - 1) (v := v) (by omega) (by omega)
      (by simp [envGet, hEndSub]) (by simp [envGet]) ?_
    prog_term; prog_term
    exact hCont (ys.set (n - 1) v) hP
  -- B13: cmp(xs[mid], xs[0]) and cmp(xs[n - 1], xs[mid])
  prog_enter
  refine wpIntroOps_load_pod16_lo (i := mid) hMidLt hBnd64 (by simp [envGet]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_hi (i := mid) hMidLt hBnd64 (by simp [envGet]) ?_
  refine wpIntroOps_load_pod16_lo (i := 0) h0Lt hBnd64 (by simp [envGet]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_hi (i := 0) h0Lt hBnd64 (by simp [envGet, bv64_first_add_8_eq_idx0_hi]) ?_
  refine wp_slot4_cmp hBase.indCmp (a := xs[mid]'hMidLt) (b := xs[0]'h0Lt)
    (by simp [envGet]) (by simp [envGetList, envGet]) hvMid hv0 fun r01 hr01 => ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_lo (i := n - 1) hEndLt hBnd64 (by simp [envGet, hEndAddr]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_hi (i := n - 1) hEndLt hBnd64 (by simp [envGet, hEndAddr]) ?_
  prog_pure_n 4
  refine wpIntroOps_load_pod16_lo (i := mid) hMidLt hBnd64 (by simp [envGet]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_hi (i := mid) hMidLt hBnd64 (by simp [envGet]) ?_
  refine wp_slot3_load_u64 (by simp [envGet]) ?_
  prog_pure_n 2
  refine wp_slot4_cmp hBase.indCmp (a := xs[n - 1]'hEndLt) (b := xs[mid]'hMidLt)
    (by simp [envGet]) (by simp [envGetList, envGet]) hvEnd hvMid fun r12 hr12 => ?_
  prog_pure_n 4; prog_term; prog_term
  rw [bv64_zext_or0_trunc32_and1_zero hr01]
  cases lt (xs[mid]'hMidLt) (xs[0]'h0Lt) with
  | false =>
    -- B19
    simp only [Bool.not_false, ↓reduceIte]
    prog_enter; prog_pure_n 4; prog_term; prog_term
    rw [bv64_and1_eq_zero_iff hr12]
    cases lt (xs[n - 1]'hEndLt) (xs[mid]'hMidLt) with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact hCont xs (List.Perm.refl xs)
    | true =>
      -- B20: swap (mid, n - 1), cmp(xs1[mid], xs1[0])
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      refine wpIntroOps_load_pod16_v128 (i := mid) hMidLt hBnd64 (by simp [envGet]) ?_
      prog_pure_n 4
      refine wp_slot2_store_temp16 (by simp [envGet]) (by simp [envGet]; rfl) ?_
      refine wpIntroOps_load_pod16_v128 (i := n - 1) hEndLt hBnd64 (by simp [envGet, hEndSub]) ?_
      refine wpIntroOps_store_pod16_v128 (i := mid) (v := xs[n - 1]'hEndLt) hMidLt hBnd64
        (by simp [envGet]) (by simp [envGet]) ?_
      prog_pure_n 2
      refine wp_slot2_load_temp16 (by simp [envGet]) ?_
      refine wpIntroOps_store_pod16_v128 (i := n - 1) (v := xs[mid]'hMidLt) (by simp; omega)
        (by simp; omega) (by simp [envGet, hEndSub]) (by simp [envGet]) ?_
      rw [list_swap_set_set hMidLt hEndLt]
      let xs1 := listSwap xs mid (n - 1)
      rw [show listSwap xs mid (n - 1) = xs1 from rfl]
      have hL1 : xs1.length = n := listSwap_length xs mid (n - 1)
      have hP1 : xs1.Perm xs := listSwap_perm xs mid (n - 1)
      have hV1 := valid_of_perm_p hValid hP1
      refine wpIntroOps_load_pod16_lo (i := mid) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_hi (i := mid) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet]) ?_
      refine wp_slot3_load_u64 (by simp [envGet]) ?_
      refine wpIntroOps_load_pod16_lo (i := 0) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_hi (i := 0) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet, bv64_first_add_8_eq_idx0_hi]) ?_
      refine wp_slot4_cmp hBase.indCmp (a := xs1[mid]'(by rw [hL1]; omega))
        (b := xs1[0]'(by rw [hL1]; omega))
        (by simp [envGet]) (by simp [envGetList, envGet])
        (hV1 _ (List.getElem_mem _)) (hV1 _ (List.getElem_mem _)) fun r2 hr2 => ?_
      prog_pure_n 4; prog_term; prog_term
      rw [bv64_and1_eq_zero_iff hr2]
      cases lt (xs1[mid]'(by rw [hL1]; omega)) (xs1[0]'(by rw [hL1]; omega)) with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact hCont xs1 hP1
      | true =>
        -- B21: swap (0, mid) via Temp16 -> B29
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        prog_enter
        refine wpIntroOps_load_pod16_v128 (i := 0) (by rw [hL1]; omega) (by rw [hL1]; omega)
          (by simp [envGet]) ?_
        prog_pure_n 2
        refine wp_slot2_store_temp16 (by simp [envGet]) (by simp [envGet]; rfl) ?_
        refine wpIntroOps_load_pod16_v128 (i := mid) (by rw [hL1]; omega) (by rw [hL1]; omega)
          (by simp [envGet]) ?_
        refine wpIntroOps_store_pod16_v128 (i := 0) (v := xs1[mid]'(by rw [hL1]; omega))
          (by rw [hL1]; omega) (by rw [hL1]; omega) (by simp [envGet]) (by simp [envGet]) ?_
        prog_pure_n 2
        refine wp_slot2_load_temp16 (by simp [envGet]) ?_
        refine wpIntroOps_store_pod16_v128 (i := mid) (v := xs1[0]'(by rw [hL1]; omega))
          (by simp [hL1]; omega) (by simp [hL1]; omega) (by simp [envGet]) (by simp [envGet]) ?_
        prog_term; prog_term
        rw [list_swap_set_set (show 0 < xs1.length by rw [hL1]; omega)
          (show mid < xs1.length by rw [hL1]; omega)]
        exact hCont (listSwap xs1 0 mid) ((listSwap_perm xs1 0 mid).trans hP1)
  | true =>
    -- B14
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_pure_n 4; prog_term; prog_term
    rw [bv64_and1_eq_zero_iff hr12]
    cases lt (xs[n - 1]'hEndLt) (xs[mid]'hMidLt) with
    | false =>
      -- B26: swap (0, mid) via Temp16, cmp(xs1[n - 1], xs1[mid])
      simp only [Bool.not_false, ↓reduceIte]
      prog_enter
      refine wpIntroOps_load_pod16_v128 (i := 0) h0Lt hBnd64 (by simp [envGet]) ?_
      prog_pure_n 2
      refine wp_slot2_store_temp16 (by simp [envGet]) (by simp [envGet]; rfl) ?_
      refine wpIntroOps_load_pod16_v128 (i := mid) hMidLt hBnd64 (by simp [envGet]) ?_
      refine wpIntroOps_store_pod16_v128 (i := 0) (v := xs[mid]'hMidLt) h0Lt hBnd64
        (by simp [envGet]) (by simp [envGet]) ?_
      prog_pure_n 2
      refine wp_slot2_load_temp16 (by simp [envGet]) ?_
      refine wpIntroOps_store_pod16_v128 (i := mid) (v := xs[0]'h0Lt) (by simp; omega)
        (by simp; omega) (by simp [envGet]) (by simp [envGet]) ?_
      rw [list_swap_set_set h0Lt hMidLt]
      let xs1 := listSwap xs 0 mid
      rw [show listSwap xs 0 mid = xs1 from rfl]
      have hL1 : xs1.length = n := listSwap_length xs 0 mid
      have hP1 : xs1.Perm xs := listSwap_perm xs 0 mid
      have hV1 := valid_of_perm_p hValid hP1
      prog_pure_n 2
      refine wpIntroOps_load_pod16_lo (i := n - 1) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet, hEndAddr]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_hi (i := n - 1) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet, hEndAddr]) ?_
      refine wp_slot3_load_u64 (by simp [envGet]) ?_
      refine wpIntroOps_load_pod16_lo (i := mid) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_hi (i := mid) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet]) ?_
      refine wp_slot4_cmp hBase.indCmp (a := xs1[n - 1]'(by rw [hL1]; omega))
        (b := xs1[mid]'(by rw [hL1]; omega))
        (by simp [envGet]) (by simp [envGetList, envGet])
        (hV1 _ (List.getElem_mem _)) (hV1 _ (List.getElem_mem _)) fun r2 hr2 => ?_
      prog_pure_n 4; prog_term; prog_term
      rw [bv64_and1_eq_zero_iff hr2]
      cases lt (xs1[n - 1]'(by rw [hL1]; omega)) (xs1[mid]'(by rw [hL1]; omega)) with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact hCont xs1 hP1
      | true =>
        -- B27 -> B28: swap (mid, n - 1)
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        prog_enter
        refine wpIntroOps_load_pod16_v128 (i := mid) (by rw [hL1]; omega) (by rw [hL1]; omega)
          (by simp [envGet]) ?_
        prog_pure_n 4
        refine wp_slot2_store_temp16 (by simp [envGet]) (by simp [envGet]; rfl) ?_
        refine wpIntroOps_load_pod16_v128 (i := n - 1) (by rw [hL1]; omega) (by rw [hL1]; omega)
          (by simp [envGet, hEndSub]) ?_
        refine wpIntroOps_store_pod16_v128 (i := mid) (v := xs1[n - 1]'(by rw [hL1]; omega))
          (by rw [hL1]; omega) (by rw [hL1]; omega) (by simp [envGet]) (by simp [envGet]) ?_
        prog_term; prog_term
        refine hB28 (xs1.set mid (xs1[n - 1]'(by rw [hL1]; omega))) (xs1[mid]'(by rw [hL1]; omega))
          (by simp [hL1]) ?_
        rw [list_swap_set_set (show mid < xs1.length by rw [hL1]; omega)
          (show n - 1 < xs1.length by rw [hL1]; omega)]
        exact (listSwap_perm xs1 mid (n - 1)).trans hP1
    | true =>
      -- B15 -> B28: swap (0, n - 1)
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      refine wpIntroOps_load_pod16_v128 (i := 0) h0Lt hBnd64 (by simp [envGet]) ?_
      prog_pure_n 4
      refine wp_slot2_store_temp16 (by simp [envGet]) (by simp [envGet]; rfl) ?_
      refine wpIntroOps_load_pod16_v128 (i := n - 1) hEndLt hBnd64 (by simp [envGet, hEndSub]) ?_
      refine wpIntroOps_store_pod16_v128 (i := 0) (v := xs[n - 1]'hEndLt) h0Lt hBnd64
        (by simp [envGet]) (by simp [envGet]) ?_
      prog_term; prog_term
      refine hB28 (xs.set 0 (xs[n - 1]'hEndLt)) (xs[0]'h0Lt) (by simp [n]) ?_
      rw [list_swap_set_set h0Lt hEndLt]
      exact listSwap_perm xs 0 (n - 1)

/-! ## 4. Tukey Ninther: Stage 2 (`B29` → `B42`) -/

/-- `B29` (`n ≥ 129`): `sort3 (1, mid - 1, n - 2)` → `B42`. -/
private theorem wpIntro_B29_sort3_b
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {cmpStack : Nat}
    {xs : List Pod16} {first last compSlot lmVal depthState : BitVec 64} {F : SepProp}
    (hBase : IntrosortIndBaseExt ext ab lt valid cmpMem dqComp cmpFn cmpStack)
    (hGe129 : 129 ≤ xs.length)
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hBound : 16 * xs.length ≤ 2 ^ 48)
    (hValid : ∀ x ∈ xs, valid x)
    (hCont : ∀ ys : List Pod16, ys.Perm xs →
      (ptsTo first .full (pod16ListBytes ys) ∗ Temp16 (ab 0 + 80#64) ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
        wpIntroBlk ext onExit ab post tailPost 42
          [.int .w64 compSlot, .int .w64 last, .int .w64 lmVal, .int .w64 first,
           .int .w64 (ab 0 + 96#64), .int .w64 (first + BitVec.ofNat 64 (16 * (xs.length / 2))),
           .int .w64 depthState,
           .int .w64 (first + BitVec.ofNat 64 (16 * (xs.length / 2)) + 0xfffffffffffffff0#64)]) :
    (ptsTo first .full (pod16ListBytes xs) ∗ Temp16 (ab 0 + 80#64) ∗
      ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
      wpIntroBlk ext onExit ab post tailPost 29
        [.int .w64 compSlot, .int .w64 last, .int .w64 lmVal, .int .w64 first,
         .int .w64 (ab 0 + 96#64), .int .w64 (first + BitVec.ofNat 64 (16 * (xs.length / 2))),
         .int .w64 depthState] := by
  let n := xs.length
  let mid := n / 2
  rw [show xs.length / 2 = mid from rfl]
  have hBnd64 : 16 * xs.length ≤ 2 ^ 64 := by omega
  have h1Lt : 1 < xs.length := by omega
  have hMLt : mid - 1 < xs.length := by omega
  have hELt : n - 2 < xs.length := by omega
  have h1Addr : first + 16#64 = first + BitVec.ofNat 64 (16 * 1) := rfl
  have h1AddrHi : first + 24#64 = first + BitVec.ofNat 64 (16 * 1) + 8#64 := by
    rw [BitVec.add_assoc]; rfl
  have hMAddr : first + BitVec.ofNat 64 (16 * mid) + 0xfffffffffffffff0#64 =
      first + BitVec.ofNat 64 (16 * (mid - 1)) := bv64_16_mul_add_neg16 first (by omega)
  have hEAddr : last + 0xffffffffffffffe0#64 = first + BitVec.ofNat 64 (16 * (n - 2)) := by
    rw [hLast]; exact bv64_16_mul_add_neg32 first (by omega)
  have hESub : last - 32#64 = first + BitVec.ofNat 64 (16 * (n - 2)) := by
    rw [BitVec.sub_eq_add_neg]; exact hEAddr
  have hv1 : valid (xs[1]'h1Lt) := hValid _ (List.getElem_mem _)
  have hvM : valid (xs[mid - 1]'hMLt) := hValid _ (List.getElem_mem _)
  have hvE : valid (xs[n - 2]'hELt) := hValid _ (List.getElem_mem _)
  -- B29: cmp(xs[mid - 1], xs[1]) and cmp(xs[n - 2], xs[mid - 1])
  prog_enter; prog_pure_n 4
  refine wp_slot3_load_u64 (by simp [envGet]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_lo (i := 1) h1Lt hBnd64 (by simp [envGet, h1Addr]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_hi (i := 1) h1Lt hBnd64 (by simp [envGet, h1AddrHi]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_lo (i := mid - 1) hMLt hBnd64 (by simp [envGet, hMAddr]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_hi (i := mid - 1) hMLt hBnd64 (by simp [envGet, hMAddr]) ?_
  refine wp_slot4_cmp hBase.indCmp (a := xs[mid - 1]'hMLt) (b := xs[1]'h1Lt)
    (by simp [envGet]) (by simp [envGetList, envGet]) hvM hv1 fun r01 hr01 => ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_lo (i := n - 2) hELt hBnd64 (by simp [envGet, hEAddr]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_hi (i := n - 2) hELt hBnd64 (by simp [envGet, hEAddr]) ?_
  prog_pure_n 4
  refine wpIntroOps_load_pod16_lo (i := mid - 1) hMLt hBnd64 (by simp [envGet, hMAddr]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_hi (i := mid - 1) hMLt hBnd64 (by simp [envGet, hMAddr]) ?_
  refine wp_slot3_load_u64 (by simp [envGet]) ?_
  prog_pure_n 2
  refine wp_slot4_cmp hBase.indCmp (a := xs[n - 2]'hELt) (b := xs[mid - 1]'hMLt)
    (by simp [envGet]) (by simp [envGetList, envGet]) hvE hvM fun r12 hr12 => ?_
  prog_pure_n 4; prog_term; prog_term
  rw [bv64_zext_or0_trunc32_and1_zero hr01]
  cases lt (xs[mid - 1]'hMLt) (xs[1]'h1Lt) with
  | false =>
    -- B32
    simp only [Bool.not_false, ↓reduceIte]
    prog_enter; prog_pure_n 4; prog_term; prog_term
    rw [bv64_and1_eq_zero_iff hr12]
    cases lt (xs[n - 2]'hELt) (xs[mid - 1]'hMLt) with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact hCont xs (List.Perm.refl xs)
    | true =>
      -- B33: swap (mid - 1, n - 2), cmp(xs1[mid - 1], xs1[1])
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      refine wpIntroOps_load_pod16_v128 (i := mid - 1) hMLt hBnd64 (by simp [envGet, hMAddr]) ?_
      prog_pure_n 4
      refine wp_slot2_store_temp16 (by simp [envGet]) (by simp [envGet]; rfl) ?_
      refine wpIntroOps_load_pod16_v128 (i := n - 2) hELt hBnd64 (by simp [envGet, hESub]) ?_
      refine wpIntroOps_store_pod16_v128 (i := mid - 1) (v := xs[n - 2]'hELt) hMLt hBnd64
        (by simp [envGet, hMAddr]) (by simp [envGet]) ?_
      prog_pure_n 2
      refine wp_slot2_load_temp16 (by simp [envGet]) ?_
      refine wpIntroOps_store_pod16_v128 (i := n - 2) (v := xs[mid - 1]'hMLt) (by simp; omega)
        (by simp; omega) (by simp [envGet, hESub]) (by simp [envGet]) ?_
      rw [list_swap_set_set hMLt hELt]
      let xs1 := listSwap xs (mid - 1) (n - 2)
      rw [show listSwap xs (mid - 1) (n - 2) = xs1 from rfl]
      have hL1 : xs1.length = n := listSwap_length xs (mid - 1) (n - 2)
      have hP1 : xs1.Perm xs := listSwap_perm xs (mid - 1) (n - 2)
      have hV1 := valid_of_perm_p hValid hP1
      prog_pure_n 2
      refine wpIntroOps_load_pod16_lo (i := mid - 1) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet, hMAddr]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_hi (i := mid - 1) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet, hMAddr]) ?_
      refine wp_slot3_load_u64 (by simp [envGet]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_lo (i := 1) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet, h1Addr]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_hi (i := 1) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet, h1AddrHi]) ?_
      refine wp_slot4_cmp hBase.indCmp (a := xs1[mid - 1]'(by rw [hL1]; omega))
        (b := xs1[1]'(by rw [hL1]; omega))
        (by simp [envGet]) (by simp [envGetList, envGet])
        (hV1 _ (List.getElem_mem _)) (hV1 _ (List.getElem_mem _)) fun r2 hr2 => ?_
      prog_pure_n 4; prog_term; prog_term
      rw [bv64_and1_eq_zero_iff hr2]
      cases lt (xs1[mid - 1]'(by rw [hL1]; omega)) (xs1[1]'(by rw [hL1]; omega)) with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact hCont xs1 hP1
      | true =>
        -- B34: swap (1, mid - 1) with spill-only Temp16 store -> B42
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        prog_enter
        refine wpIntroOps_load_pod16_v128 (i := 1) (by rw [hL1]; omega) (by rw [hL1]; omega)
          (by simp [envGet, h1Addr]) ?_
        prog_pure_n 2
        refine wp_slot2_store_temp16_keep (v := xs1[1]'(by rw [hL1]; omega))
          (by simp [envGet]) (by simp [envGet]) ?_
        refine wpIntroOps_load_pod16_v128 (i := mid - 1) (by rw [hL1]; omega) (by rw [hL1]; omega)
          (by simp [envGet, hMAddr]) ?_
        refine wpIntroOps_store_pod16_v128 (i := 1) (v := xs1[mid - 1]'(by rw [hL1]; omega))
          (by rw [hL1]; omega) (by rw [hL1]; omega) (by simp [envGet, h1Addr]) (by simp [envGet]) ?_
        refine wpIntroOps_store_pod16_v128 (i := mid - 1) (v := xs1[1]'(by rw [hL1]; omega))
          (by simp [hL1]; omega) (by simp [hL1]; omega) (by simp [envGet, hMAddr]) (by simp [envGet]) ?_
        prog_term; prog_term
        rw [list_swap_set_set (show 1 < xs1.length by rw [hL1]; omega)
          (show mid - 1 < xs1.length by rw [hL1]; omega)]
        exact hCont (listSwap xs1 1 (mid - 1)) ((listSwap_perm xs1 1 (mid - 1)).trans hP1)
  | true =>
    -- B30
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_pure_n 4; prog_term; prog_term
    rw [bv64_and1_eq_zero_iff hr12]
    cases lt (xs[n - 2]'hELt) (xs[mid - 1]'hMLt) with
    | false =>
      -- B40: swap (1, mid - 1) (spill-only Temp16), cmp(xs1[n - 2], xs1[mid - 1])
      simp only [Bool.not_false, ↓reduceIte]
      prog_enter
      refine wpIntroOps_load_pod16_v128 (i := 1) h1Lt hBnd64 (by simp [envGet, h1Addr]) ?_
      prog_pure_n 2
      refine wp_slot2_store_temp16_keep (v := xs[1]'h1Lt) (by simp [envGet]) (by simp [envGet]) ?_
      refine wpIntroOps_load_pod16_v128 (i := mid - 1) hMLt hBnd64 (by simp [envGet, hMAddr]) ?_
      refine wpIntroOps_store_pod16_v128 (i := 1) (v := xs[mid - 1]'hMLt) h1Lt hBnd64
        (by simp [envGet, h1Addr]) (by simp [envGet]) ?_
      refine wpIntroOps_store_pod16_v128 (i := mid - 1) (v := xs[1]'h1Lt) (by simp; omega)
        (by simp; omega) (by simp [envGet, hMAddr]) (by simp [envGet]) ?_
      rw [list_swap_set_set h1Lt hMLt]
      let xs1 := listSwap xs 1 (mid - 1)
      rw [show listSwap xs 1 (mid - 1) = xs1 from rfl]
      have hL1 : xs1.length = n := listSwap_length xs 1 (mid - 1)
      have hP1 : xs1.Perm xs := listSwap_perm xs 1 (mid - 1)
      have hV1 := valid_of_perm_p hValid hP1
      prog_pure_n 2
      refine wpIntroOps_load_pod16_lo (i := n - 2) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet, hEAddr]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_hi (i := n - 2) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet, hEAddr]) ?_
      refine wp_slot3_load_u64 (by simp [envGet]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_lo (i := mid - 1) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet, hMAddr]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_hi (i := mid - 1) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet, hMAddr]) ?_
      refine wp_slot4_cmp hBase.indCmp (a := xs1[n - 2]'(by rw [hL1]; omega))
        (b := xs1[mid - 1]'(by rw [hL1]; omega))
        (by simp [envGet]) (by simp [envGetList, envGet])
        (hV1 _ (List.getElem_mem _)) (hV1 _ (List.getElem_mem _)) fun r2 hr2 => ?_
      prog_pure_n 4; prog_term; prog_term
      rw [bv64_and1_eq_zero_iff hr2]
      cases lt (xs1[n - 2]'(by rw [hL1]; omega)) (xs1[mid - 1]'(by rw [hL1]; omega)) with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact hCont xs1 hP1
      | true =>
        -- B41: swap (mid - 1, n - 2) via Temp16 -> B42
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        prog_enter
        refine wpIntroOps_load_pod16_v128 (i := mid - 1) (by rw [hL1]; omega) (by rw [hL1]; omega)
          (by simp [envGet, hMAddr]) ?_
        prog_pure_n 4
        refine wp_slot2_store_temp16 (by simp [envGet]) (by simp [envGet]; rfl) ?_
        refine wpIntroOps_load_pod16_v128 (i := n - 2) (by rw [hL1]; omega) (by rw [hL1]; omega)
          (by simp [envGet, hESub]) ?_
        refine wpIntroOps_store_pod16_v128 (i := mid - 1) (v := xs1[n - 2]'(by rw [hL1]; omega))
          (by rw [hL1]; omega) (by rw [hL1]; omega) (by simp [envGet, hMAddr]) (by simp [envGet]) ?_
        prog_pure_n 2
        refine wp_slot2_load_temp16 (by simp [envGet]) ?_
        refine wpIntroOps_store_pod16_v128 (i := n - 2) (v := xs1[mid - 1]'(by rw [hL1]; omega))
          (by simp [hL1]; omega) (by simp [hL1]; omega) (by simp [envGet, hESub]) (by simp [envGet]) ?_
        prog_term; prog_term
        rw [list_swap_set_set (show mid - 1 < xs1.length by rw [hL1]; omega)
          (show n - 2 < xs1.length by rw [hL1]; omega)]
        exact hCont (listSwap xs1 (mid - 1) (n - 2)) ((listSwap_perm xs1 (mid - 1) (n - 2)).trans hP1)
    | true =>
      -- B31: swap (1, n - 2) in registers -> B42
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_pure_n 2
      refine wpIntroOps_load_pod16_v128 (i := 1) h1Lt hBnd64 (by simp [envGet, h1Addr]) ?_
      refine wpIntroOps_load_pod16_v128 (i := n - 2) hELt hBnd64 (by simp [envGet, hESub]) ?_
      refine wpIntroOps_store_pod16_v128 (i := 1) (v := xs[n - 2]'hELt) h1Lt hBnd64
        (by simp [envGet, h1Addr]) (by simp [envGet]) ?_
      refine wpIntroOps_store_pod16_v128 (i := n - 2) (v := xs[1]'h1Lt) (by simp; omega)
        (by simp; omega) (by simp [envGet, hESub]) (by simp [envGet]) ?_
      prog_term; prog_term
      rw [list_swap_set_set h1Lt hELt]
      exact hCont (listSwap xs 1 (n - 2)) (listSwap_perm xs 1 (n - 2))

/-! ## 5. Tukey Ninther: Stage 3 (`B42` → `B50`) -/

/-- `B42` (`n ≥ 129`): `sort3 (2, mid + 1, n - 3)` → `B50`. -/
private theorem wpIntro_B42_sort3_c
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {cmpStack : Nat}
    {xs : List Pod16} {first last compSlot lmVal depthState : BitVec 64} {F : SepProp}
    (hBase : IntrosortIndBaseExt ext ab lt valid cmpMem dqComp cmpFn cmpStack)
    (hGe129 : 129 ≤ xs.length)
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hBound : 16 * xs.length ≤ 2 ^ 48)
    (hValid : ∀ x ∈ xs, valid x)
    (hCont : ∀ ys : List Pod16, ys.Perm xs →
      (ptsTo first .full (pod16ListBytes ys) ∗ Temp16 (ab 0 + 80#64) ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
        wpIntroBlk ext onExit ab post tailPost 50
          [.int .w64 compSlot, .int .w64 last, .int .w64 lmVal, .int .w64 first,
           .int .w64 (ab 0 + 96#64), .int .w64 (first + BitVec.ofNat 64 (16 * (xs.length / 2))),
           .int .w64 depthState,
           .int .w64 (first + BitVec.ofNat 64 (16 * (xs.length / 2)) + 0xfffffffffffffff0#64),
           .int .w64 (first + BitVec.ofNat 64 (16 * (xs.length / 2)) + 16#64)]) :
    (ptsTo first .full (pod16ListBytes xs) ∗ Temp16 (ab 0 + 80#64) ∗
      ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
      wpIntroBlk ext onExit ab post tailPost 42
        [.int .w64 compSlot, .int .w64 last, .int .w64 lmVal, .int .w64 first,
         .int .w64 (ab 0 + 96#64), .int .w64 (first + BitVec.ofNat 64 (16 * (xs.length / 2))),
         .int .w64 depthState,
         .int .w64 (first + BitVec.ofNat 64 (16 * (xs.length / 2)) + 0xfffffffffffffff0#64)] := by
  let n := xs.length
  let mid := n / 2
  rw [show xs.length / 2 = mid from rfl]
  have hBnd64 : 16 * xs.length ≤ 2 ^ 64 := by omega
  have h2Lt : 2 < xs.length := by omega
  have hPLt : mid + 1 < xs.length := by omega
  have hELt : n - 3 < xs.length := by omega
  have h2Addr : first + 32#64 = first + BitVec.ofNat 64 (16 * 2) := rfl
  have h2AddrHi : first + 40#64 = first + BitVec.ofNat 64 (16 * 2) + 8#64 := by
    rw [BitVec.add_assoc]; rfl
  have hPAddr : first + BitVec.ofNat 64 (16 * mid) + 16#64 =
      first + BitVec.ofNat 64 (16 * (mid + 1)) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 (16 * mid) + 16#64 =
      BitVec.ofNat 64 (16 * (mid + 1)) from by
        rw [← BitVec.ofNat_add, show 16 * mid + 16 = 16 * (mid + 1) by omega]]
  have hPAddrHi : first + BitVec.ofNat 64 (16 * mid) + 24#64 =
      first + BitVec.ofNat 64 (16 * (mid + 1)) + 8#64 := by
    rw [← hPAddr, BitVec.add_assoc (first + BitVec.ofNat 64 (16 * mid))]; rfl
  have hEAddr : last + 0xffffffffffffffd0#64 = first + BitVec.ofNat 64 (16 * (n - 3)) := by
    rw [hLast]; exact bv64_16_mul_add_neg48 first (by omega)
  have hESub : last - 48#64 = first + BitVec.ofNat 64 (16 * (n - 3)) := by
    rw [BitVec.sub_eq_add_neg]; exact hEAddr
  have hv2 : valid (xs[2]'h2Lt) := hValid _ (List.getElem_mem _)
  have hvP : valid (xs[mid + 1]'hPLt) := hValid _ (List.getElem_mem _)
  have hvE : valid (xs[n - 3]'hELt) := hValid _ (List.getElem_mem _)
  -- B42: cmp(xs[mid + 1], xs[2]) and cmp(xs[n - 3], xs[mid + 1])
  prog_enter; prog_pure_n 4
  refine wp_slot3_load_u64 (by simp [envGet]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_lo (i := 2) h2Lt hBnd64 (by simp [envGet, h2Addr]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_hi (i := 2) h2Lt hBnd64 (by simp [envGet, h2AddrHi]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_lo (i := mid + 1) hPLt hBnd64 (by simp [envGet, hPAddr]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_hi (i := mid + 1) hPLt hBnd64 (by simp [envGet, hPAddrHi]) ?_
  refine wp_slot4_cmp hBase.indCmp (a := xs[mid + 1]'hPLt) (b := xs[2]'h2Lt)
    (by simp [envGet]) (by simp [envGetList, envGet]) hvP hv2 fun r01 hr01 => ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_lo (i := n - 3) hELt hBnd64 (by simp [envGet, hEAddr]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_hi (i := n - 3) hELt hBnd64 (by simp [envGet, hEAddr]) ?_
  prog_pure_n 4
  refine wpIntroOps_load_pod16_lo (i := mid + 1) hPLt hBnd64 (by simp [envGet, hPAddr]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_hi (i := mid + 1) hPLt hBnd64 (by simp [envGet, hPAddrHi]) ?_
  refine wp_slot3_load_u64 (by simp [envGet]) ?_
  prog_pure_n 2
  refine wp_slot4_cmp hBase.indCmp (a := xs[n - 3]'hELt) (b := xs[mid + 1]'hPLt)
    (by simp [envGet]) (by simp [envGetList, envGet]) hvE hvP fun r12 hr12 => ?_
  prog_pure_n 4; prog_term; prog_term
  rw [bv64_zext_or0_trunc32_and1_zero hr01]
  cases lt (xs[mid + 1]'hPLt) (xs[2]'h2Lt) with
  | false =>
    -- B45
    simp only [Bool.not_false, ↓reduceIte]
    prog_enter; prog_pure_n 4; prog_term; prog_term
    rw [bv64_and1_eq_zero_iff hr12]
    cases lt (xs[n - 3]'hELt) (xs[mid + 1]'hPLt) with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact hCont xs (List.Perm.refl xs)
    | true =>
      -- B46: swap (mid + 1, n - 3), cmp(xs1[mid + 1], xs1[2])
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      refine wpIntroOps_load_pod16_v128 (i := mid + 1) hPLt hBnd64 (by simp [envGet, hPAddr]) ?_
      prog_pure_n 4
      refine wp_slot2_store_temp16 (by simp [envGet]) (by simp [envGet]; rfl) ?_
      refine wpIntroOps_load_pod16_v128 (i := n - 3) hELt hBnd64 (by simp [envGet, hESub]) ?_
      refine wpIntroOps_store_pod16_v128 (i := mid + 1) (v := xs[n - 3]'hELt) hPLt hBnd64
        (by simp [envGet, hPAddr]) (by simp [envGet]) ?_
      prog_pure_n 2
      refine wp_slot2_load_temp16 (by simp [envGet]) ?_
      refine wpIntroOps_store_pod16_v128 (i := n - 3) (v := xs[mid + 1]'hPLt) (by simp; omega)
        (by simp; omega) (by simp [envGet, hESub]) (by simp [envGet]) ?_
      rw [list_swap_set_set hPLt hELt]
      let xs1 := listSwap xs (mid + 1) (n - 3)
      rw [show listSwap xs (mid + 1) (n - 3) = xs1 from rfl]
      have hL1 : xs1.length = n := listSwap_length xs (mid + 1) (n - 3)
      have hP1 : xs1.Perm xs := listSwap_perm xs (mid + 1) (n - 3)
      have hV1 := valid_of_perm_p hValid hP1
      prog_pure_n 2
      refine wpIntroOps_load_pod16_lo (i := mid + 1) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet, hPAddr]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_hi (i := mid + 1) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet, hPAddrHi]) ?_
      refine wp_slot3_load_u64 (by simp [envGet]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_lo (i := 2) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet, h2Addr]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_hi (i := 2) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet, h2AddrHi]) ?_
      refine wp_slot4_cmp hBase.indCmp (a := xs1[mid + 1]'(by rw [hL1]; omega))
        (b := xs1[2]'(by rw [hL1]; omega))
        (by simp [envGet]) (by simp [envGetList, envGet])
        (hV1 _ (List.getElem_mem _)) (hV1 _ (List.getElem_mem _)) fun r2 hr2 => ?_
      prog_pure_n 4; prog_term; prog_term
      rw [bv64_and1_eq_zero_iff hr2]
      cases lt (xs1[mid + 1]'(by rw [hL1]; omega)) (xs1[2]'(by rw [hL1]; omega)) with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact hCont xs1 hP1
      | true =>
        -- B47: swap (2, mid + 1) (spill-only Temp16) -> B50
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        prog_enter
        refine wpIntroOps_load_pod16_v128 (i := 2) (by rw [hL1]; omega) (by rw [hL1]; omega)
          (by simp [envGet, h2Addr]) ?_
        prog_pure_n 2
        refine wp_slot2_store_temp16_keep (v := xs1[2]'(by rw [hL1]; omega))
          (by simp [envGet]) (by simp [envGet]) ?_
        refine wpIntroOps_load_pod16_v128 (i := mid + 1) (by rw [hL1]; omega) (by rw [hL1]; omega)
          (by simp [envGet, hPAddr]) ?_
        refine wpIntroOps_store_pod16_v128 (i := 2) (v := xs1[mid + 1]'(by rw [hL1]; omega))
          (by rw [hL1]; omega) (by rw [hL1]; omega) (by simp [envGet, h2Addr]) (by simp [envGet]) ?_
        refine wpIntroOps_store_pod16_v128 (i := mid + 1) (v := xs1[2]'(by rw [hL1]; omega))
          (by simp [hL1]; omega) (by simp [hL1]; omega) (by simp [envGet, hPAddr]) (by simp [envGet]) ?_
        prog_term; prog_term
        rw [list_swap_set_set (show 2 < xs1.length by rw [hL1]; omega)
          (show mid + 1 < xs1.length by rw [hL1]; omega)]
        exact hCont (listSwap xs1 2 (mid + 1)) ((listSwap_perm xs1 2 (mid + 1)).trans hP1)
  | true =>
    -- B43
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_pure_n 4; prog_term; prog_term
    rw [bv64_and1_eq_zero_iff hr12]
    cases lt (xs[n - 3]'hELt) (xs[mid + 1]'hPLt) with
    | false =>
      -- B48: swap (2, mid + 1) (spill-only Temp16), cmp(xs1[n - 3], xs1[mid + 1])
      simp only [Bool.not_false, ↓reduceIte]
      prog_enter
      refine wpIntroOps_load_pod16_v128 (i := 2) h2Lt hBnd64 (by simp [envGet, h2Addr]) ?_
      prog_pure_n 2
      refine wp_slot2_store_temp16_keep (v := xs[2]'h2Lt) (by simp [envGet]) (by simp [envGet]) ?_
      refine wpIntroOps_load_pod16_v128 (i := mid + 1) hPLt hBnd64 (by simp [envGet, hPAddr]) ?_
      refine wpIntroOps_store_pod16_v128 (i := 2) (v := xs[mid + 1]'hPLt) h2Lt hBnd64
        (by simp [envGet, h2Addr]) (by simp [envGet]) ?_
      refine wpIntroOps_store_pod16_v128 (i := mid + 1) (v := xs[2]'h2Lt) (by simp; omega)
        (by simp; omega) (by simp [envGet, hPAddr]) (by simp [envGet]) ?_
      rw [list_swap_set_set h2Lt hPLt]
      let xs1 := listSwap xs 2 (mid + 1)
      rw [show listSwap xs 2 (mid + 1) = xs1 from rfl]
      have hL1 : xs1.length = n := listSwap_length xs 2 (mid + 1)
      have hP1 : xs1.Perm xs := listSwap_perm xs 2 (mid + 1)
      have hV1 := valid_of_perm_p hValid hP1
      prog_pure_n 2
      refine wpIntroOps_load_pod16_lo (i := n - 3) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet, hEAddr]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_hi (i := n - 3) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet, hEAddr]) ?_
      refine wp_slot3_load_u64 (by simp [envGet]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_lo (i := mid + 1) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet, hPAddr]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_hi (i := mid + 1) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet, hPAddrHi]) ?_
      refine wp_slot4_cmp hBase.indCmp (a := xs1[n - 3]'(by rw [hL1]; omega))
        (b := xs1[mid + 1]'(by rw [hL1]; omega))
        (by simp [envGet]) (by simp [envGetList, envGet])
        (hV1 _ (List.getElem_mem _)) (hV1 _ (List.getElem_mem _)) fun r2 hr2 => ?_
      prog_pure_n 4; prog_term; prog_term
      rw [bv64_and1_eq_zero_iff hr2]
      cases lt (xs1[n - 3]'(by rw [hL1]; omega)) (xs1[mid + 1]'(by rw [hL1]; omega)) with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact hCont xs1 hP1
      | true =>
        -- B49: swap (mid + 1, n - 3) via Temp16 -> B50
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        prog_enter
        refine wpIntroOps_load_pod16_v128 (i := mid + 1) (by rw [hL1]; omega) (by rw [hL1]; omega)
          (by simp [envGet, hPAddr]) ?_
        prog_pure_n 4
        refine wp_slot2_store_temp16 (by simp [envGet]) (by simp [envGet]; rfl) ?_
        refine wpIntroOps_load_pod16_v128 (i := n - 3) (by rw [hL1]; omega) (by rw [hL1]; omega)
          (by simp [envGet, hESub]) ?_
        refine wpIntroOps_store_pod16_v128 (i := mid + 1) (v := xs1[n - 3]'(by rw [hL1]; omega))
          (by rw [hL1]; omega) (by rw [hL1]; omega) (by simp [envGet, hPAddr]) (by simp [envGet]) ?_
        prog_pure_n 2
        refine wp_slot2_load_temp16 (by simp [envGet]) ?_
        refine wpIntroOps_store_pod16_v128 (i := n - 3) (v := xs1[mid + 1]'(by rw [hL1]; omega))
          (by simp [hL1]; omega) (by simp [hL1]; omega) (by simp [envGet, hESub]) (by simp [envGet]) ?_
        prog_term; prog_term
        rw [list_swap_set_set (show mid + 1 < xs1.length by rw [hL1]; omega)
          (show n - 3 < xs1.length by rw [hL1]; omega)]
        exact hCont (listSwap xs1 (mid + 1) (n - 3)) ((listSwap_perm xs1 (mid + 1) (n - 3)).trans hP1)
    | true =>
      -- B44: swap (2, n - 3) in registers -> B50
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_pure_n 2
      refine wpIntroOps_load_pod16_v128 (i := 2) h2Lt hBnd64 (by simp [envGet, h2Addr]) ?_
      refine wpIntroOps_load_pod16_v128 (i := n - 3) hELt hBnd64 (by simp [envGet, hESub]) ?_
      refine wpIntroOps_store_pod16_v128 (i := 2) (v := xs[n - 3]'hELt) h2Lt hBnd64
        (by simp [envGet, h2Addr]) (by simp [envGet]) ?_
      refine wpIntroOps_store_pod16_v128 (i := n - 3) (v := xs[2]'h2Lt) (by simp; omega)
        (by simp; omega) (by simp [envGet, hESub]) (by simp [envGet]) ?_
      prog_term; prog_term
      rw [list_swap_set_set h2Lt hELt]
      exact hCont (listSwap xs 2 (n - 3)) (listSwap_perm xs 2 (n - 3))

/-! ## 6. Tukey Ninther: Stage 4 (`B50`–`B59` → `B60`/`B61`) -/

/-- `B50` (`n ≥ 129`): `sort3 (mid - 1, mid, mid + 1)` → `B59` swaps `(0, mid)` so
    `lt ys[mid + 1] ys[0] = false` (right-guard witness `m = mid + 1`), then branches to `B60`/`B61`. -/
private theorem wpIntro_B50_sort3_mid
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {cmpStack : Nat}
    {xs : List Pod16} {first last compSlot lmVal depthState : BitVec 64} {leftmost : Bool}
    {F : SepProp}
    (hord : StrictWeakOrder lt)
    (hBase : IntrosortIndBaseExt ext ab lt valid cmpMem dqComp cmpFn cmpStack)
    (hGe129 : 129 ≤ xs.length)
    (hBound : 16 * xs.length ≤ 2 ^ 48)
    (hLm : lmVal.getLsbD 0 = leftmost)
    (hValid : ∀ x ∈ xs, valid x)
    (hCont : ∀ ys : List Pod16, ys.Perm xs →
      (∃ m : Nat, ∃ hm : m < ys.length, 1 ≤ m ∧ lt (ys[m]'hm) (ys[0]'(by omega)) = false) →
      (ptsTo first .full (pod16ListBytes ys) ∗ Temp16 (ab 0 + 80#64) ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
        wpIntroBlk ext onExit ab post tailPost (if leftmost then 61 else 60)
          [.int .w64 compSlot, .int .w64 last, .int .w64 lmVal, .int .w64 first,
           .int .w64 (ab 0 + 96#64), .int .w64 depthState]) :
    (ptsTo first .full (pod16ListBytes xs) ∗ Temp16 (ab 0 + 80#64) ∗
      ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
      wpIntroBlk ext onExit ab post tailPost 50
        [.int .w64 compSlot, .int .w64 last, .int .w64 lmVal, .int .w64 first,
         .int .w64 (ab 0 + 96#64), .int .w64 (first + BitVec.ofNat 64 (16 * (xs.length / 2))),
         .int .w64 depthState,
         .int .w64 (first + BitVec.ofNat 64 (16 * (xs.length / 2)) + 0xfffffffffffffff0#64),
         .int .w64 (first + BitVec.ofNat 64 (16 * (xs.length / 2)) + 16#64)] := by
  let n := xs.length
  let mid := n / 2
  rw [show xs.length / 2 = mid from rfl]
  have hBnd64 : 16 * xs.length ≤ 2 ^ 64 := by omega
  have h0Lt : 0 < xs.length := by omega
  have hMLt : mid - 1 < xs.length := by omega
  have hMidLt : mid < xs.length := by omega
  have hPLt : mid + 1 < xs.length := by omega
  have hMAddr : first + BitVec.ofNat 64 (16 * mid) + 0xfffffffffffffff0#64 =
      first + BitVec.ofNat 64 (16 * (mid - 1)) := bv64_16_mul_add_neg16 first (by omega)
  have hPAddr : first + BitVec.ofNat 64 (16 * mid) + 16#64 =
      first + BitVec.ofNat 64 (16 * (mid + 1)) := by
    rw [show 16 * (mid + 1) = 16 * mid + 16 by omega]; bv_omega
  have hPAddrHi : first + BitVec.ofNat 64 (16 * mid) + 24#64 =
      first + BitVec.ofNat 64 (16 * (mid + 1)) + 8#64 := by
    rw [show 16 * (mid + 1) = 16 * mid + 16 by omega]; bv_omega
  have hvM : valid (xs[mid - 1]'hMLt) := hValid _ (List.getElem_mem _)
  have hvMid : valid (xs[mid]'hMidLt) := hValid _ (List.getElem_mem _)
  have hvP : valid (xs[mid + 1]'hPLt) := hValid _ (List.getElem_mem _)
  -- Shared B59: swap (0, mid) via Temp16, then branch on lmVal -> B61/B60
  have hB59 : ∀ ys : List Pod16, (hP : ys.Perm xs) →
      lt (ys[mid + 1]'(by rw [hP.length_eq]; omega))
        (ys[mid]'(by rw [hP.length_eq]; omega)) = false →
      (ptsTo first .full (pod16ListBytes ys) ∗ Temp16 (ab 0 + 80#64) ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
        wpIntroBlk ext onExit ab post tailPost 59
          [.int .w64 compSlot, .int .w64 last, .int .w64 lmVal, .int .w64 first,
           .int .w64 (ab 0 + 96#64), .int .w64 (first + BitVec.ofNat 64 (16 * mid)),
           .int .w64 depthState] := by
    intro ys hP hG
    have hLy : ys.length = n := hP.length_eq
    prog_enter
    refine wpIntroOps_load_pod16_v128 (i := 0) (by omega) (by omega) (by simp [envGet]) ?_
    prog_pure_n 2
    refine wp_slot2_store_temp16 (by simp [envGet]) (by simp [envGet]; rfl) ?_
    refine wpIntroOps_load_pod16_v128 (i := mid) (by omega) (by omega) (by simp [envGet]) ?_
    refine wpIntroOps_store_pod16_v128 (i := 0) (v := ys[mid]'(by omega)) (by omega) (by omega)
      (by simp [envGet]) (by simp [envGet]) ?_
    prog_pure_n 2
    refine wp_slot2_load_temp16 (by simp [envGet]) ?_
    refine wpIntroOps_store_pod16_v128 (i := mid) (v := ys[0]'(by omega)) (by simp; omega)
      (by simp; omega) (by simp [envGet]) (by simp [envGet]) ?_
    rw [list_swap_set_set (show 0 < ys.length by omega) (show mid < ys.length by omega)]
    let zs := listSwap ys 0 mid
    have hLz : zs.length = n := by rw [listSwap_length, hLy]
    have hPz : zs.Perm xs := (listSwap_perm ys 0 mid).trans hP
    have hZ0 : zs[0]'(by rw [hLz]; omega) = ys[mid]'(by omega) :=
      listSwap_getElem_left ys (by omega) (by omega)
    have hZP : zs[mid + 1]'(by rw [hLz]; omega) = ys[mid + 1]'(by omega) :=
      listSwap_getElem_other ys (by omega) (by omega) (by omega) (by omega) (by omega)
    have hWz : ∃ m : Nat, ∃ hm : m < zs.length, 1 ≤ m ∧ lt (zs[m]'hm) (zs[0]'(by omega)) = false :=
      ⟨mid + 1, by rw [hLz]; omega, by omega, by rw [hZP, hZ0]; exact hG⟩
    prog_pure_n 4; prog_term; prog_term
    rw [bv64_and1_ne_zero_iff hLm]
    cases leftmost with
    | true =>
      simp only [↓reduceIte] at hCont ⊢
      exact hCont zs hPz hWz
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hCont ⊢
      exact hCont zs hPz hWz
  -- Shared B58: load Temp16 -> store into mid + 1 -> B59
  have hB58 : ∀ (ys : List Pod16) (v : Pod16),
      (hLy : ys.length = n) → (ys.set (mid + 1) v).Perm xs →
      lt v ((ys.set (mid + 1) v)[mid]'(by simp [hLy]; omega)) = false →
      (ptsTo first .full (pod16ListBytes ys) ∗ ptsTo (ab 0 + 80#64) .full (pod16Bytes v) ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
        wpIntroBlk ext onExit ab post tailPost 58
          [.int .w64 compSlot, .int .w64 last, .int .w64 lmVal, .int .w64 first,
           .int .w64 (ab 0 + 96#64), .int .w64 (first + BitVec.ofNat 64 (16 * mid)),
           .int .w64 depthState,
           .int .w64 (first + BitVec.ofNat 64 (16 * mid) + 16#64)] := by
    intro ys v hLy hP hG
    prog_enter; prog_pure_n 2
    refine wp_slot2_load_temp16 (by simp [envGet]) ?_
    refine wpIntroOps_store_pod16_v128 (i := mid + 1) (v := v) (by omega) (by omega)
      (by simp [envGet, hPAddr]) (by simp [envGet]) ?_
    prog_term; prog_term
    exact hB59 (ys.set (mid + 1) v) hP (by simpa [List.getElem_set_self] using hG)
  -- B50: cmp(xs[mid], xs[mid - 1]) and cmp(xs[mid + 1], xs[mid])
  prog_enter
  refine wpIntroOps_load_pod16_lo (i := mid) hMidLt hBnd64 (by simp [envGet]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_hi (i := mid) hMidLt hBnd64 (by simp [envGet]) ?_
  refine wp_slot3_load_u64 (by simp [envGet]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_lo (i := mid - 1) hMLt hBnd64 (by simp [envGet, hMAddr]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_hi (i := mid - 1) hMLt hBnd64 (by simp [envGet, hMAddr]) ?_
  refine wp_slot4_cmp hBase.indCmp (a := xs[mid]'hMidLt) (b := xs[mid - 1]'hMLt)
    (by simp [envGet]) (by simp [envGetList, envGet]) hvMid hvM fun r01 hr01 => ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_lo (i := mid + 1) hPLt hBnd64 (by simp [envGet, hPAddr]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_hi (i := mid + 1) hPLt hBnd64 (by simp [envGet, hPAddrHi]) ?_
  prog_pure_n 4
  refine wpIntroOps_load_pod16_lo (i := mid) hMidLt hBnd64 (by simp [envGet]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_hi (i := mid) hMidLt hBnd64 (by simp [envGet]) ?_
  refine wp_slot3_load_u64 (by simp [envGet]) ?_
  prog_pure_n 2
  refine wp_slot4_cmp hBase.indCmp (a := xs[mid + 1]'hPLt) (b := xs[mid]'hMidLt)
    (by simp [envGet]) (by simp [envGetList, envGet]) hvP hvMid fun r12 hr12 => ?_
  prog_pure_n 4; prog_term; prog_term
  rw [bv64_zext_or0_trunc32_and1_zero hr01]
  cases hc01 : lt (xs[mid]'hMidLt) (xs[mid - 1]'hMLt) with
  | false =>
    -- B53: xs[mid - 1] ≤ xs[mid]
    simp only [Bool.not_false, ↓reduceIte]
    prog_enter; prog_pure_n 4; prog_term; prog_term
    rw [bv64_and1_eq_zero_iff hr12]
    cases hc12 : lt (xs[mid + 1]'hPLt) (xs[mid]'hMidLt) with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact hB59 xs (List.Perm.refl xs) hc12
    | true =>
      -- B54: interleaved swap (mid, mid + 1) + cmp(xs[mid + 1], xs[mid - 1])
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      refine wpIntroOps_load_pod16_v128 (i := mid) hMidLt hBnd64 (by simp [envGet]) ?_
      prog_pure_n 2
      refine wp_slot2_store_temp16 (by simp [envGet]) (by simp [envGet]; rfl) ?_
      refine wpIntroOps_load_pod16_v128 (i := mid + 1) hPLt hBnd64 (by simp [envGet, hPAddr]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_lo (i := mid - 1) hMLt hBnd64 (by simp [envGet, hMAddr]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_hi (i := mid - 1) hMLt hBnd64 (by simp [envGet, hMAddr]) ?_
      refine wpIntroOps_store_pod16_v128 (i := mid) (v := xs[mid + 1]'hPLt) hMidLt hBnd64
        (by simp [envGet]) (by simp [envGet]) ?_
      prog_pure_n 2
      refine wp_slot2_load_temp16 (by simp [envGet]) ?_
      refine wpIntroOps_load_pod16_lo (i := mid) (by simp; omega) (by simp; omega)
        (by simp [envGet]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_hi (i := mid) (by simp; omega) (by simp; omega)
        (by simp [envGet]) ?_
      refine wpIntroOps_store_pod16_v128 (i := mid + 1) (v := xs[mid]'hMidLt) (by simp; omega)
        (by simp; omega) (by simp [envGet, hPAddr]) (by simp [envGet]) ?_
      rw [list_swap_set_set hMidLt hPLt]
      let xs1 := listSwap xs mid (mid + 1)
      rw [show listSwap xs mid (mid + 1) = xs1 from rfl]
      have hL1 : xs1.length = n := listSwap_length xs mid (mid + 1)
      have hP1 : xs1.Perm xs := listSwap_perm xs mid (mid + 1)
      have h1M : xs1[mid - 1]'(by rw [hL1]; omega) = xs[mid - 1]'hMLt :=
        listSwap_getElem_other xs hMidLt hPLt hMLt (by omega) (by omega)
      have h1Mid : xs1[mid]'(by rw [hL1]; omega) = xs[mid + 1]'hPLt :=
        listSwap_getElem_left xs hMidLt hPLt
      have h1P : xs1[mid + 1]'(by rw [hL1]; omega) = xs[mid]'hMidLt :=
        listSwap_getElem_right xs hMidLt hPLt
      refine wp_slot3_load_u64 (by simp [envGet]) ?_
      refine wp_slot4_cmp hBase.indCmp (a := xs[mid + 1]'hPLt) (b := xs[mid - 1]'hMLt)
        (by simp [envGet]) (by simp [envGetList, envGet, List.getElem_set_self])
        hvP hvM fun r2 hr2 => ?_
      prog_pure_n 4; prog_term; prog_term
      rw [bv64_and1_eq_zero_iff hr2]
      cases lt (xs[mid + 1]'hPLt) (xs[mid - 1]'hMLt) with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact hB59 xs1 hP1 (by rw [h1P, h1Mid]; exact hord.asymm _ _ hc12)
      | true =>
        -- B55: swap (mid - 1, mid) via Temp16 -> B59
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        prog_enter
        refine wpIntroOps_load_pod16_v128 (i := mid - 1) (by rw [hL1]; omega) (by rw [hL1]; omega)
          (by simp [envGet, hMAddr]) ?_
        prog_pure_n 2
        refine wp_slot2_store_temp16 (by simp [envGet]) (by simp [envGet]; rfl) ?_
        refine wpIntroOps_load_pod16_v128 (i := mid) (by rw [hL1]; omega) (by rw [hL1]; omega)
          (by simp [envGet]) ?_
        refine wpIntroOps_store_pod16_v128 (i := mid - 1) (v := xs1[mid]'(by rw [hL1]; omega))
          (by rw [hL1]; omega) (by rw [hL1]; omega) (by simp [envGet, hMAddr]) (by simp [envGet]) ?_
        prog_pure_n 2
        refine wp_slot2_load_temp16 (by simp [envGet]) ?_
        refine wpIntroOps_store_pod16_v128 (i := mid) (v := xs1[mid - 1]'(by rw [hL1]; omega))
          (by simp [hL1]; omega) (by simp [hL1]; omega) (by simp [envGet]) (by simp [envGet]) ?_
        prog_term; prog_term
        rw [list_swap_set_set (show mid - 1 < xs1.length by rw [hL1]; omega)
          (show mid < xs1.length by rw [hL1]; omega)]
        let xs2 := listSwap xs1 (mid - 1) mid
        have hL2 : xs2.length = n := by rw [listSwap_length, hL1]
        have hP2 : xs2.Perm xs := (listSwap_perm xs1 (mid - 1) mid).trans hP1
        have h2Mid : xs2[mid]'(by rw [hL2]; omega) = xs[mid - 1]'hMLt := by
          rw [listSwap_getElem_right xs1 (by rw [hL1]; omega) (by rw [hL1]; omega), h1M]
        have h2P : xs2[mid + 1]'(by rw [hL2]; omega) = xs[mid]'hMidLt := by
          rw [listSwap_getElem_other xs1 (by rw [hL1]; omega) (by rw [hL1]; omega)
            (by rw [hL1]; omega) (by omega) (by omega), h1P]
        exact hB59 xs2 hP2 (by rw [h2P, h2Mid]; exact hc01)
  | true =>
    -- B51: xs[mid] < xs[mid - 1]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_pure_n 4; prog_term; prog_term
    rw [bv64_and1_eq_zero_iff hr12]
    cases hc12 : lt (xs[mid + 1]'hPLt) (xs[mid]'hMidLt) with
    | false =>
      -- B56: interleaved swap (mid - 1, mid) + cmp(xs[mid + 1], xs[mid - 1])
      simp only [Bool.not_false, ↓reduceIte]
      prog_enter
      refine wpIntroOps_load_pod16_v128 (i := mid - 1) hMLt hBnd64 (by simp [envGet, hMAddr]) ?_
      prog_pure_n 2
      refine wp_slot2_store_temp16 (by simp [envGet]) (by simp [envGet]; rfl) ?_
      refine wpIntroOps_load_pod16_v128 (i := mid) hMidLt hBnd64 (by simp [envGet]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_lo (i := mid + 1) hPLt hBnd64 (by simp [envGet, hPAddr]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_hi (i := mid + 1) hPLt hBnd64 (by simp [envGet, hPAddrHi]) ?_
      refine wpIntroOps_store_pod16_v128 (i := mid - 1) (v := xs[mid]'hMidLt) hMLt hBnd64
        (by simp [envGet, hMAddr]) (by simp [envGet]) ?_
      prog_pure_n 2
      refine wp_slot2_load_temp16 (by simp [envGet]) ?_
      refine wpIntroOps_store_pod16_v128 (i := mid) (v := xs[mid - 1]'hMLt) (by simp; omega)
        (by simp; omega) (by simp [envGet]) (by simp [envGet]) ?_
      rw [list_swap_set_set hMLt hMidLt]
      let xs1 := listSwap xs (mid - 1) mid
      rw [show listSwap xs (mid - 1) mid = xs1 from rfl]
      have hL1 : xs1.length = n := listSwap_length xs (mid - 1) mid
      have hP1 : xs1.Perm xs := listSwap_perm xs (mid - 1) mid
      have h1Mid : xs1[mid]'(by rw [hL1]; omega) = xs[mid - 1]'hMLt :=
        listSwap_getElem_right xs hMLt hMidLt
      have h1P : xs1[mid + 1]'(by rw [hL1]; omega) = xs[mid + 1]'hPLt :=
        listSwap_getElem_other xs hMLt hMidLt hPLt (by omega) (by omega)
      refine wpIntroOps_load_pod16_lo (i := mid) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_hi (i := mid) (by rw [hL1]; omega) (by rw [hL1]; omega)
        (by simp [envGet]) ?_
      refine wp_slot3_load_u64 (by simp [envGet]) ?_
      refine wp_slot4_cmp hBase.indCmp (a := xs1[mid + 1]'(by rw [hL1]; omega))
        (b := xs1[mid]'(by rw [hL1]; omega))
        (by simp [envGet]) (by simp [envGetList, envGet, h1P])
        (by rw [h1P]; exact hvP) (by rw [h1Mid]; exact hvM) fun r2 hr2 => ?_
      prog_pure_n 4; prog_term; prog_term
      rw [bv64_and1_eq_zero_iff hr2]
      cases hc2 : lt (xs1[mid + 1]'(by rw [hL1]; omega)) (xs1[mid]'(by rw [hL1]; omega)) with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact hB59 xs1 hP1 hc2
      | true =>
        -- B57 -> B58: swap (mid, mid + 1)
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        prog_enter
        refine wpIntroOps_load_pod16_v128 (i := mid) (by rw [hL1]; omega) (by rw [hL1]; omega)
          (by simp [envGet]) ?_
        prog_pure_n 2
        refine wp_slot2_store_temp16 (by simp [envGet]) (by simp [envGet]; rfl) ?_
        refine wpIntroOps_load_pod16_v128 (i := mid + 1) (by rw [hL1]; omega) (by rw [hL1]; omega)
          (by simp [envGet, hPAddr]) ?_
        refine wpIntroOps_store_pod16_v128 (i := mid) (v := xs1[mid + 1]'(by rw [hL1]; omega))
          (by rw [hL1]; omega) (by rw [hL1]; omega) (by simp [envGet]) (by simp [envGet]) ?_
        prog_term; prog_term
        refine hB58 (xs1.set mid (xs1[mid + 1]'(by rw [hL1]; omega))) (xs1[mid]'(by rw [hL1]; omega))
          (by simp [hL1]) ?_ ?_
        · rw [list_swap_set_set (show mid < xs1.length by rw [hL1]; omega)
            (show mid + 1 < xs1.length by rw [hL1]; omega)]
          exact (listSwap_perm xs1 mid (mid + 1)).trans hP1
        · rw [List.getElem_set_ne (by omega), List.getElem_set_self]
          exact hord.asymm _ _ hc2
    | true =>
      -- B52 -> B58: swap (mid - 1, mid + 1)
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      refine wpIntroOps_load_pod16_v128 (i := mid - 1) hMLt hBnd64 (by simp [envGet, hMAddr]) ?_
      prog_pure_n 2
      refine wp_slot2_store_temp16 (by simp [envGet]) (by simp [envGet]; rfl) ?_
      refine wpIntroOps_load_pod16_v128 (i := mid + 1) hPLt hBnd64 (by simp [envGet, hPAddr]) ?_
      refine wpIntroOps_store_pod16_v128 (i := mid - 1) (v := xs[mid + 1]'hPLt) hMLt hBnd64
        (by simp [envGet, hMAddr]) (by simp [envGet]) ?_
      prog_term; prog_term
      refine hB58 (xs.set (mid - 1) (xs[mid + 1]'hPLt)) (xs[mid - 1]'hMLt) (by simp [n]) ?_ ?_
      · rw [list_swap_set_set hMLt hPLt]
        exact listSwap_perm xs (mid - 1) (mid + 1)
      · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
        exact hord.asymm _ _ hc01

/-! ## 7. Top-Level Pivot Dispatcher (`B12` → `B60`/`B61`) -/

/-- `B12` (`n ≥ 24`): selects a pivot into `ys[0]` via median-of-3 (`n < 129`) or Tukey ninther
    (`n ≥ 129`) with a right-guard witness `∃ m ∈ [1, n), lt ys[m] ys[0] = false`, and jumps to
    `B60` (`leftmost = false`) or `B61` (`leftmost = true`). -/
public theorem wpIntro_B12_pivot
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {cmpStack : Nat}
    {xs : List Pod16} {first last compSlot lmVal depthState : BitVec 64} {leftmost : Bool}
    {F : SepProp}
    (hord : StrictWeakOrder lt)
    (hBase : IntrosortIndBaseExt ext ab lt valid cmpMem dqComp cmpFn cmpStack)
    (hGe24 : 24 ≤ xs.length)
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hBound : 16 * xs.length ≤ 2 ^ 48)
    (hLm : lmVal.getLsbD 0 = leftmost)
    (hValid : ∀ x ∈ xs, valid x)
    (hCont : ∀ ys : List Pod16, ys.Perm xs →
      (∃ m : Nat, ∃ hm : m < ys.length, 1 ≤ m ∧ lt (ys[m]'hm) (ys[0]'(by omega)) = false) →
      (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
        IntroAlloca ab (last - 16#64) ∗ F) ⊢
        wpIntroBlk ext onExit ab post tailPost (if leftmost then 61 else 60)
          [.int .w64 compSlot, .int .w64 last, .int .w64 lmVal, .int .w64 first,
           .int .w64 (ab 0 + 96#64), .int .w64 depthState]) :
    (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
      IntroAlloca ab (last - 16#64) ∗ F) ⊢
      wpIntroBlk ext onExit ab post tailPost 12
        [.int .w64 compSlot, .int .w64 last, .int .w64 lmVal, .int .w64 first,
         .int .w64 (ab 0 + 96#64), .int .w64 depthState,
         .int .w64 (BitVec.ofNat 64 xs.length)] := by
  let restA : SepProp :=
    ⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8 ∗
      ptsToU64 (ab 0 + 8#64) .full (last - 16#64) ∗ ptsToUninit (ab 0 + 16#64) 64
  have hUnpack : ∀ ys : List Pod16,
      (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
        IntroAlloca ab (last - 16#64) ∗ F) ⊢
      (ptsTo first .full (pod16ListBytes ys) ∗ Temp16 (ab 0 + 80#64) ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ (restA ∗ F)) := by
    intro ys; rw [introAlloca_frame_temp16]; dsimp only [restA]; sep_perm
  have hRepack : ∀ ys : List Pod16,
      (ptsTo first .full (pod16ListBytes ys) ∗ Temp16 (ab 0 + 80#64) ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ (restA ∗ F)) ⊢
      (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
        IntroAlloca ab (last - 16#64) ∗ F) := by
    intro ys; rw [introAlloca_frame_temp16]; dsimp only [restA]; sep_perm
  have hCont' : ∀ ys : List Pod16, ys.Perm xs →
      (∃ m : Nat, ∃ hm : m < ys.length, 1 ≤ m ∧ lt (ys[m]'hm) (ys[0]'(by omega)) = false) →
      (ptsTo first .full (pod16ListBytes ys) ∗ Temp16 (ab 0 + 80#64) ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ (restA ∗ F)) ⊢
        wpIntroBlk ext onExit ab post tailPost (if leftmost then 61 else 60)
          [.int .w64 compSlot, .int .w64 last, .int .w64 lmVal, .int .w64 first,
           .int .w64 (ab 0 + 96#64), .int .w64 depthState] :=
    fun ys hP hW => Entails.trans (hRepack ys) (hCont ys hP hW)
  refine Entails.trans (hUnpack xs) ?_
  prog_enter
  prog_pure_n 6
  refine wp_slot3_load_u64 (by simp [envGet]) ?_
  prog_pure_n 1; prog_term; prog_term
  rw [bv64_lshr1_ofNat xs.length (by omega), bv64_shl4_ofNat (xs.length / 2) (by omega),
    bv64_len_ult129 (by omega)]
  by_cases hSmall : xs.length < 129
  · simp only [hSmall, decide_true, ↓reduceIte]
    exact wpIntro_B16_med3 hord hBase hGe24 hLast hBound hLm hValid hCont'
  · simp only [decide_eq_false hSmall, Bool.false_eq_true, ↓reduceIte]
    have hGe129 : 129 ≤ xs.length := by omega
    refine wpIntro_B13_sort3_a hBase hGe129 hLast hBound hValid fun xs1 hP1 => ?_
    have hL1 : xs1.length = xs.length := hP1.length_eq
    have hLast1 : last = first + BitVec.ofNat 64 (16 * xs1.length) := by rw [hL1]; exact hLast
    have hV1 := valid_of_perm_p hValid hP1
    rw [← hL1]
    refine wpIntro_B29_sort3_b hBase (by omega) hLast1 (by omega) hV1 fun xs2 hP2 => ?_
    have hL2 : xs2.length = xs1.length := hP2.length_eq
    have hLast2 : last = first + BitVec.ofNat 64 (16 * xs2.length) := by rw [hL2]; exact hLast1
    have hV2 := valid_of_perm_p hV1 hP2
    rw [← hL2]
    refine wpIntro_B42_sort3_c hBase (by omega) hLast2 (by omega) hV2 fun xs3 hP3 => ?_
    have hL3 : xs3.length = xs2.length := hP3.length_eq
    have hV3 := valid_of_perm_p hV2 hP3
    rw [← hL3]
    refine wpIntro_B50_sort3_mid hord hBase (by omega) (by omega) hLm hV3 fun ys hPy hWy => ?_
    exact hCont' ys (hPy.trans (hP3.trans (hP2.trans hP1))) hWy

end VerifiedLibraries.Libcxx.Sort
