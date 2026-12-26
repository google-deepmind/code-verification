/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Qsort.Swap
import VerifiedLibraries.Musl.Proofs.Pure.QsortAlgo
import ProofLib.Arm64.V5

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open AtomSep ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 AsmCore.Process
open VerifiedLibraries.Musl.Pure

local macro "qsort_norm_env" : tactic =>
  `(tactic| dsimp only [envGetList, envGet, Val.asBool, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD])

/-! ## Pure & BitVector Helpers for Heapsort -/

private theorem listSwap_comm {α : Type} (l : List α) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) : listSwap l i j = listSwap l j i := by
  refine List.ext_getElem (by simp) fun k hk1 _ => ?_
  have hk : k < l.length := by simpa using hk1
  rw [listSwap_getElem l hi hj hk, listSwap_getElem l hj hi hk]
  by_cases h1 : k = j <;> by_cases h2 : k = i <;> simp_all

private theorem slicePerm_preserves_sorted_and_part {α : Type} {E : QsortElem α}
    {cur cur' : List α} {a hi b : Nat}
    (hsp : SlicePerm cur cur' a hi) (_hhi : hi ≤ b) (_hb : b ≤ cur.length)
    (hsr : SortedRange E cur hi b)
    (hpart : ∀ u v (hu : u < cur.length) (hv : v < cur.length),
      a ≤ u → u < hi → hi ≤ v → v < b → E.le (cur[u]'hu) (cur[v]'hv)) :
    SortedRange E cur' hi b ∧
    (∀ u v (hu : u < cur'.length) (hv : v < cur'.length),
      a ≤ u → u < hi → hi ≤ v → v < b → E.le (cur'[u]'hu) (cur'[v]'hv)) := by
  have hlen : cur'.length = cur.length := hsp.1.length_eq
  constructor
  · intro i j hi' hj' hi_lo hij hj_hi
    rw [hsp.2.1 i hi' (by omega) (Or.inr hi_lo), hsp.2.1 j hj' (by omega) (Or.inr (by omega))]
    exact hsr i j (by omega) (by omega) hi_lo hij hj_hi
  · intro u v hu hv hau huhi hhiv hvb
    rcases hsp.2.2 u hu hau huhi with ⟨u0, hu0, hau0, hu0hi, heq⟩
    rw [heq, hsp.2.1 v hv (by omega) (Or.inr hhiv)]
    exact hpart u0 v hu0 (by omega) hau0 hu0hi hhiv hvb

private theorem bit31_and_ne_zero (r : BitVec 64) :
    ((r &&& 0x80000000#64) != 0#64) = (r.truncate 32).slt 0#32 := by
  rw [← bit31_eq_slt_zero]
  have htr : (r.truncate 32).getLsbD 31 = r.getLsbD 31 := by simp
  rw [htr]
  cases h : r.getLsbD 31
  · have hzero : (r &&& 0x80000000#64) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi64; rw [BitVec.getLsbD_and]
      by_cases hi : i = 31
      · subst hi; rw [h]; rfl
      · have hmask : (0x80000000#64).getLsbD i = false := by revert i hi hi64; decide
        rw [hmask]; simp
    simp [hzero]
  · have hne : (r &&& 0x80000000#64) ≠ 0#64 := by
      intro heq; have h31 := congrArg (fun x : BitVec 64 => x.getLsbD 31) heq
      rw [BitVec.getLsbD_and, h] at h31; revert h31; decide
    simp [hne]

private theorem bv64_shl1_ofNat (d : Nat) :
    (BitVec.ofNat 64 d) <<< (1 : Nat) = BitVec.ofNat 64 (2 * d) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

private theorem bv64_lshr1_ofNat {d : Nat} (hd : d < 2 ^ 64) :
    (BitVec.ofNat 64 d) >>> (1 : Nat) = BitVec.ofNat 64 (d / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt hd, Nat.shiftRight_eq_div_pow]; omega

private theorem bv64_ofNat_sub {x y : Nat} (hyx : y ≤ x) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  have h1 : BitVec.ofNat 64 (x - y) + BitVec.ofNat 64 y = BitVec.ofNat 64 x := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel hyx]
  rw [← h1, BitVec.add_sub_cancel]

private theorem bv64_ofNat_ule_true {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x ≤ y) :
    (BitVec.ofNat 64 x).ule (BitVec.ofNat 64 y) = true := by
  rw [BitVec.ule]; simp [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, h]

private theorem bv64_ofNat_ule_false {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : y < x) :
    (BitVec.ofNat 64 x).ule (BitVec.ofNat 64 y) = false := by
  rw [BitVec.ule]; simp [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]; omega

private theorem bv64_ofNat_slt_zero_false {x : Nat} (hx : x < 2 ^ 63) :
    (BitVec.ofNat 64 x).slt 0#64 = false := by
  rw [BitVec.slt, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat, BitVec.toInt_zero, Nat.mod_eq_of_lt (by omega : x < 2 ^ 64)]
  simp [(by omega : 2 * x < 2 ^ 64)]

private theorem bv64_ofNat_sle_zero_self {x : Nat} (hx : x < 2 ^ 63) :
    (0#64 : BitVec 64).sle (BitVec.ofNat 64 x) = true := by
  rw [BitVec.sle, BitVec.toInt_zero, BitVec.toInt_eq_toNat_cond]
  simp [Nat.mod_eq_of_lt (by omega : x < 2 ^ 64), (by omega : 2 * x < 2 ^ 64)]

private theorem bv64_ofNat_ne_zero {x : Nat} (hpos : 0 < x) (hlt : x < 2 ^ 64) :
    BitVec.ofNat 64 x ≠ 0#64 := by
  intro h; have ht := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt hlt] at ht; omega

private theorem bv64_add_neg_elem (esPtr : BitVec 64) (s i : Nat) (hi : 1 ≤ i) :
    esPtr + BitVec.ofNat 64 (s * i) + (0#64 - BitVec.ofNat 64 s) =
      esPtr + BitVec.ofNat 64 (s * (i - 1)) := by
  rw [BitVec.add_assoc, BitVec.zero_sub, ← BitVec.sub_eq_add_neg, bv64_elem_sub_step s i hi]

private theorem swap_off_lt {α : Type} (E : QsortElem α) (cur : List α) {i j idx k : Nat}
    (hidx : idx < cur.length) (hk : k < E.elemSize) :
    E.elemSize * idx + k < (rowsBytesSwapPrefix E cur i j k).length := by
  rw [rowsBytesSwapPrefix_length]
  have : E.elemSize * idx + E.elemSize ≤ E.elemSize * cur.length := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hidx
  omega

private theorem dom_child_only_left {α : Type} {E : QsortElem α} {cur : List α}
    {a hi hole : Nat} (hleft_lt : a + 2 * (hole - a) + 1 < cur.length)
    (hright_ge : hi ≤ a + 2 * (hole - a) + 2) :
    ∀ ch (hch : ch < cur.length), ch < hi →
      (ch = a + 2 * (hole - a) + 1 ∨ ch = a + 2 * (hole - a) + 2) →
      E.le (cur[ch]'hch) (cur[a + 2 * (hole - a) + 1]'hleft_lt) := by
  intro ch hch hchi hcases; rcases hcases with rfl | rfl; exact E.le_refl _; omega

private theorem dom_child_of_cmp {α : Type} {E : QsortElem α} {cur : List α}
    {a hi hole : Nat} (hL : a + 2 * (hole - a) + 1 < cur.length)
    (hR : a + 2 * (hole - a) + 2 < cur.length) {isLt : Bool}
    (hcmp : isLt = E.lt (cur[a + 2 * (hole - a) + 1]'hL) (cur[a + 2 * (hole - a) + 2]'hR)) :
    let c := if isLt then a + 2 * (hole - a) + 2 else a + 2 * (hole - a) + 1
    have hc : c < cur.length := by cases isLt <;> assumption
    (c = a + 2 * (hole - a) + 1 ∨ c = a + 2 * (hole - a) + 2) ∧
    ∀ ch (hch : ch < cur.length), ch < hi →
      (ch = a + 2 * (hole - a) + 1 ∨ ch = a + 2 * (hole - a) + 2) →
      E.le (cur[ch]'hch) (cur[c]'hc) := by
  cases isLt with
  | true =>
    refine ⟨Or.inr rfl, fun ch hch _ hcases => ?_⟩
    rcases hcases with rfl | rfl; exact E.lt_imp_le hcmp.symm; exact E.le_refl _
  | false =>
    refine ⟨Or.inl rfl, fun ch hch _ hcases => ?_⟩
    rcases hcases with rfl | rfl; exact E.le_refl _; exact E.lt_false_imp_ge hcmp.symm

private theorem qsort_br {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {blkId tgt : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {argVars : List VarId} {env : List Val} {P : SepProp}
    (h : P ⊢ jump tgt (envGetList env argVars)) :
    P ⊢ wpTerm (progArch arm64V4Arch .erased MidProg.empty ext cfg onExit) .erased ext blkId
      jump post tailPost (.br tgt argVars) env :=
  ProofLib.V4.Tactics.wpTerm_br_erased
    (A := progArch arm64V4Arch .erased MidProg.empty ext cfg onExit) h

private theorem qsort_condBr_true {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {blkId tBlk eBlk : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {cond : VarId} {tArgs eArgs : List VarId}
    {env : List Val} {P : SepProp}
    (hTrue : (envGet env cond).asBool = true) (h : P ⊢ jump tBlk (envGetList env tArgs)) :
    P ⊢ wpTerm (progArch arm64V4Arch .erased MidProg.empty ext cfg onExit) .erased ext blkId
      jump post tailPost (.condBr cond tBlk tArgs eBlk eArgs) env :=
  ProofLib.V4.Tactics.wpTerm_condBr_true_erased
    (A := progArch arm64V4Arch .erased MidProg.empty ext cfg onExit) hTrue h

private theorem qsort_condBr_false {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {blkId tBlk eBlk : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {cond : VarId} {tArgs eArgs : List VarId}
    {env : List Val} {P : SepProp}
    (hFalse : (envGet env cond).asBool = false) (h : P ⊢ jump eBlk (envGetList env eArgs)) :
    P ⊢ wpTerm (progArch arm64V4Arch .erased MidProg.empty ext cfg onExit) .erased ext blkId
      jump post tailPost (.condBr cond tBlk tArgs eBlk eArgs) env :=
  ProofLib.V4.Tactics.wpTerm_condBr_false_erased
    (A := progArch arm64V4Arch .erased MidProg.empty ext cfg onExit) hFalse h

section HeapsortBody

variable {α : Type} (E : QsortElem α)
  {onExit : ProcessOutcome → Prop}
  {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
  {cmpRes : SepProp} {rows : List α}
  {cfg : Arm64CallCfg} {post : List Val → SepProp}

local notation "WPBLK" =>
  QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post

local notation "v64 " x:70 => Val.int W.w64 x

private theorem qsort_loop_gen (loopBlk : BlockId) (Inv : Nat → List Val → SepProp)
    (hStep : ∀ n args, (∀ m args', m < n → Inv m args' ⊢ WPBLK loopBlk args') →
      Inv n args ⊢ WPBLK loopBlk args) :
    ∀ n args, Inv n args ⊢ WPBLK loopBlk args :=
  fun n => Nat.strongRecOn n fun k ih args => hStep k args (fun m args' hm => ih m hm args')

/-! ## Phase 1: Floyd's Heap Construction (Blocks `213..225` → `232`) -/

set_option maxRecDepth 4096 in
private theorem phase1_swap_loop_wp {cur : List α} {a b lo hole c : Nat} {F : SepProp}
    (hHole : hole < cur.length) (hC : c < cur.length) (hElem_lt : E.elemSize < 2 ^ 64)
    (hCont : (ptsTo esPtr .full (E.rowsBytes (listSwap cur hole c)) ∗ F) ⊢
      WPBLK 224 [v64 (BitVec.ofNat 64 lo), v64 (BitVec.ofNat 64 E.elemSize),
        v64 (BitVec.ofNat 64 c), v64 (BitVec.ofNat 64 a),
        v64 esPtr, v64 (BitVec.ofNat 64 b), v64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ F) ⊢
      WPBLK 222 [v64 (BitVec.ofNat 64 lo), v64 (BitVec.ofNat 64 E.elemSize),
        v64 (BitVec.ofNat 64 c), v64 (BitVec.ofNat 64 a),
        v64 (esPtr + BitVec.ofNat 64 (E.elemSize * c)),
        v64 (esPtr + BitVec.ofNat 64 (E.elemSize * hole)),
        v64 esPtr, v64 (BitVec.ofNat 64 b), v64 cmpAddr] := by
  let Inv : Nat → List Val → SepProp := fun rem args =>
    ∃ₛ k : Nat, ⌜rem > 0 ∧ k + rem = E.elemSize ∧
      args = [v64 (BitVec.ofNat 64 rem), v64 (BitVec.ofNat 64 lo),
        v64 (BitVec.ofNat 64 E.elemSize), v64 (BitVec.ofNat 64 c), v64 (BitVec.ofNat 64 a),
        v64 (esPtr + BitVec.ofNat 64 (E.elemSize * c + k)),
        v64 (esPtr + BitVec.ofNat 64 (E.elemSize * hole + k)),
        v64 esPtr, v64 (BitVec.ofNat 64 b), v64 cmpAddr]⌝ ∗
      ptsTo esPtr .full (rowsBytesSwapPrefix E cur c hole k) ∗ F
  have hLoop : ∀ rem args, Inv rem args ⊢ WPBLK 223 args := by
    refine qsort_loop_gen E 223 Inv fun rem args ih => ?_
    refine sepExists_elim fun k => pure_sepConj_elim_left fun ⟨hrem_pos, hk_rem, hargs⟩ => ?_
    subst hargs
    have hk : k < E.elemSize := by omega
    have hOffH := swap_off_lt E cur (i := c) (j := hole) hHole hk
    have hOffC := swap_off_lt E cur (i := c) (j := hole) hC hk
    prog_enter; dsimp only [qsortBodyMidCtx]
    refine wpOps_load_rows_u8 (off := E.elemSize * hole + k) (hAddr := rfl) (hLt := hOffH)
      (hPre := Entails.rfl) ?_
    refine wpOps_load_rows_u8 (off := E.elemSize * c + k) (hAddr := rfl) (hLt := hOffC)
      (hPre := Entails.rfl) ?_
    prog_pure_n 4
    refine wpOps_store_rows_u8 (off := E.elemSize * c + k)
      (b := (rowsBytesSwapPrefix E cur c hole k)[E.elemSize * hole + k]'hOffH)
      (hAddr := rfl) (hVal := rfl) (hLt := hOffC) (hPre := Entails.rfl) ?_
    prog_pure_n 2
    have hOffH' : E.elemSize * hole + k <
        ((rowsBytesSwapPrefix E cur c hole k).set (E.elemSize * c + k)
          ((rowsBytesSwapPrefix E cur c hole k)[E.elemSize * hole + k]'hOffH)).length := by
      simpa using hOffH
    refine wpOps_store_rows_u8 (off := E.elemSize * hole + k)
      (b := (rowsBytesSwapPrefix E cur c hole k)[E.elemSize * c + k]'hOffC)
      (hAddr := rfl) (hVal := rfl) (hLt := hOffH') (hPre := Entails.rfl) ?_
    rw [ptsTo_swap_byte_step E esPtr cur hC hHole hk]
    prog_pure_n 1; dsimp only [wpOps]
    by_cases hrem1 : rem = 1
    · subst hrem1
      refine qsort_condBr_false (by qsort_norm_env; simp) ?_
      qsort_norm_env
      rw [(by omega : k + 1 = E.elemSize), rowsBytesSwapPrefix_full, listSwap_comm cur hC hHole]
      exact hCont
    · refine qsort_condBr_true ?_ ?_
      · qsort_norm_env
        have hne : BitVec.ofNat 64 rem ≠ 1#64 := fun heq => by
          have := congrArg BitVec.toNat heq
          simp [Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)] at this; omega
        simp [hne]
      · qsort_norm_env
        refine Entails.trans ?_ (ih (rem - 1) _ (by omega))
        refine Entails.trans ?_ (sepExists_intro _ (k + 1))
        refine pure_sepConj_intro_left ⟨by omega, by omega, ?_⟩ Entails.rfl
        have hsub : BitVec.ofNat 64 rem - 1#64 = BitVec.ofNat 64 (rem - 1) := bv64_ofNat_sub (by omega)
        have haddC : esPtr + BitVec.ofNat 64 (E.elemSize * c + k) + 1#64 =
            esPtr + BitVec.ofNat 64 (E.elemSize * c + (k + 1)) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
        have haddH : esPtr + BitVec.ofNat 64 (E.elemSize * hole + k) + 1#64 =
            esPtr + BitVec.ofNat 64 (E.elemSize * hole + (k + 1)) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
        simp [hsub, haddC, haddH]
  prog_enter; prog_pure_n 2; dsimp only [wpOps]; refine qsort_br ?_; qsort_norm_env
  refine Entails.trans ?_ (hLoop E.elemSize _)
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine pure_sepConj_intro_left ⟨E.elemSize_pos, by omega, by simp⟩ ?_
  rw [rowsBytesSwapPrefix_zero]; exact Entails.rfl

set_option maxRecDepth 4096 in
private theorem phase1_sift_down_wp {cur0 : List α} {a b lo : Nat} {F : SepProp}
    (hLen : rows.length < 2 ^ 62) (hb : b ≤ rows.length) (hal : a ≤ lo)
    (hPerm0 : cur0.Perm rows) (hElem_lt : E.elemSize < 2 ^ 64)
    (hbnd : esPtr.toNat + E.elemSize * rows.length ≤ 2 ^ 64)
    (hCont : ∀ cur', SlicePerm cur0 cur' a b → MaxHeapFrom E cur' a lo b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F) ⊢
        WPBLK 214 [v64 (BitVec.ofNat 64 lo), v64 (BitVec.ofNat 64 E.elemSize),
          v64 (BitVec.ofNat 64 a), v64 esPtr, v64 (BitVec.ofNat 64 b), v64 cmpAddr]) :
    ∀ cur hole, SlicePerm cur0 cur a b → lo ≤ hole → hole < b → HeapHoleInv E cur a lo b hole →
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
       ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F) ⊢
        WPBLK 218 [v64 (BitVec.ofNat 64 (hole - a)), v64 (BitVec.ofNat 64 lo),
          v64 (BitVec.ofNat 64 E.elemSize), v64 (BitVec.ofNat 64 hole),
          v64 (BitVec.ofNat 64 a), v64 esPtr, v64 (BitVec.ofNat 64 b), v64 cmpAddr] := by
  let Inv : Nat → List Val → SepProp := fun m args =>
    ∃ₛ cur : List α, ∃ₛ hole : Nat,
      ⌜SlicePerm cur0 cur a b ∧ lo ≤ hole ∧ hole < b ∧ m = b - hole ∧
        HeapHoleInv E cur a lo b hole ∧
        args = [v64 (BitVec.ofNat 64 (hole - a)), v64 (BitVec.ofNat 64 lo),
          v64 (BitVec.ofNat 64 E.elemSize), v64 (BitVec.ofNat 64 hole),
          v64 (BitVec.ofNat 64 a), v64 esPtr, v64 (BitVec.ofNat 64 b), v64 cmpAddr]⌝ ∗
      ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
      ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F
  have hLoop : ∀ m args, Inv m args ⊢ WPBLK 218 args := by
    refine qsort_loop_gen E 218 Inv fun m args ih => ?_
    refine sepExists_elim fun cur => sepExists_elim fun hole =>
      pure_sepConj_elim_left fun ⟨hSp, hlh, hhb, hm, hInv, hargs⟩ => ?_
    subst hargs
    have hPerm : cur.Perm rows := hSp.1.trans hPerm0
    have hcur_len : cur.length = rows.length := hPerm.length_eq
    have hbnd_cur : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64 := by rw [hcur_len]; exact hbnd
    have hHole_lt : hole < cur.length := by omega
    have h221 : ∀ (c : Nat) (hc_b : c < b),
        (c = a + 2 * (hole - a) + 1 ∨ c = a + 2 * (hole - a) + 2) →
        (∀ ch (hch : ch < cur.length), ch < b →
          (ch = a + 2 * (hole - a) + 1 ∨ ch = a + 2 * (hole - a) + 2) →
          E.le (cur[ch]'hch) (cur[c]'(by omega))) →
        (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
         ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F) ⊢
          WPBLK 221 [v64 (BitVec.ofNat 64 lo), v64 (BitVec.ofNat 64 E.elemSize),
            v64 (BitVec.ofNat 64 c), v64 (BitVec.ofNat 64 hole),
            v64 esPtr, v64 (BitVec.ofNat 64 b), v64 cmpAddr] := by
      intro c hc_b hc_child hdom_c
      have hc_lt : c < cur.length := by omega
      prog_enter; dsimp only [qsortBodyMidCtx]; prog_pure_n 8
      refine wpOps_qsortCmp E (i := c) (j := hole) (hTgt := rfl)
        (hArgs := by simp [bv64_mul_ofNat_comm]) (hPerm := hPerm) (hi := hc_lt)
        (hj := hHole_lt) (hbnd := hbnd_cur) (hPre := Entails.rfl) fun ret hRet => ?_
      prog_pure_n 1; prog_load; prog_pure_n 4; dsimp only [wpOps]
      have hCondEq : ((ret &&& 0x80000000#64) != 0#64) = E.lt (cur[c]'hc_lt) (cur[hole]'hHole_lt) := by
        rw [bit31_and_ne_zero, hRet]
      cases hLt : E.lt (cur[c]'hc_lt) (cur[hole]'hHole_lt)
      · refine qsort_condBr_false (by qsort_norm_env; simp [hCondEq, hLt]) ?_
        qsort_norm_env
        have hInv' := hInv.step_swap hal hlh hc_b (by omega) hc_child hdom_c (E.lt_false_imp_ge hLt)
        have hSp' := hSp.trans (SlicePerm.of_listSwap (by omega) hhb (by omega) hc_b (by omega))
        rw [bv64_mul_ofNat_comm E.elemSize c, bv64_mul_ofNat_comm E.elemSize hole]
        refine phase1_swap_loop_wp E (cur := cur)
          (F := cmpRes ∗ ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F)
          hHole_lt hc_lt hElem_lt ?_
        prog_enter; prog_pure_n 5; dsimp only [wpOps]
        have hsub : BitVec.ofNat 64 c - BitVec.ofNat 64 a = BitVec.ofNat 64 (c - a) :=
          bv64_ofNat_sub (by omega)
        refine qsort_condBr_true (by qsort_norm_env; rw [hsub]; exact bv64_ofNat_sle_zero_self (x := c - a) (by omega)) ?_
        qsort_norm_env
        refine Entails.trans ?_ (ih (b - c) _ (by omega))
        refine Entails.trans ?_ (sepExists_intro _ (listSwap cur hole c))
        refine Entails.trans ?_ (sepExists_intro _ c)
        exact pure_sepConj_intro_left ⟨hSp', by omega, hc_b, rfl, hInv', by simp [hsub]⟩ Entails.rfl
      · refine qsort_condBr_true (by qsort_norm_env; simp [hCondEq, hLt]) ?_
        qsort_norm_env
        exact hCont cur hSp (hInv.finish_dom hc_lt hHole_lt hdom_c (E.lt_imp_le hLt))
    prog_enter; prog_pure_n 6; dsimp only [wpOps]
    have hBase2 : BitVec.ofNat 64 a + (BitVec.ofNat 64 (hole - a) <<< (1 : Nat)) =
        BitVec.ofNat 64 (a + 2 * (hole - a)) := by rw [bv64_shl1_ofNat, ← BitVec.ofNat_add]
    have hChild : BitVec.ofNat 64 a + (BitVec.ofNat 64 (hole - a) <<< (1 : Nat)) + 1#64 =
        BitVec.ofNat 64 (a + 2 * (hole - a) + 1) := by rw [hBase2, ← BitVec.ofNat_add]
    by_cases hLeaf : b ≤ a + 2 * (hole - a) + 1
    · refine qsort_condBr_true (by qsort_norm_env; rw [hChild]; exact bv64_ofNat_ule_true (by omega) (by omega) hLeaf) ?_
      qsort_norm_env; exact hCont cur hSp (hInv.finish_leaf hLeaf)
    · have hLeft_b : a + 2 * (hole - a) + 1 < b := by omega
      have hLeft_lt : a + 2 * (hole - a) + 1 < cur.length := by omega
      refine qsort_condBr_false (by qsort_norm_env; rw [hChild]; exact bv64_ofNat_ule_false (by omega) (by omega) hLeft_b) ?_
      qsort_norm_env; rw [hChild, hBase2]
      prog_enter; prog_pure_n 3; dsimp only [wpOps]
      have hRight : BitVec.ofNat 64 (a + 2 * (hole - a)) + 2#64 =
          BitVec.ofNat 64 (a + 2 * (hole - a) + 2) := by rw [← BitVec.ofNat_add]
      by_cases hNoRight : b ≤ a + 2 * (hole - a) + 2
      · refine qsort_condBr_true (by qsort_norm_env; rw [hRight]; exact bv64_ofNat_ule_true (by omega) (by omega) hNoRight) ?_
        qsort_norm_env
        exact h221 (a + 2 * (hole - a) + 1) hLeft_b (Or.inl rfl) (dom_child_only_left hLeft_lt hNoRight)
      · have hRight_b : a + 2 * (hole - a) + 2 < b := by omega
        have hRight_lt : a + 2 * (hole - a) + 2 < cur.length := by omega
        refine qsort_condBr_false (by qsort_norm_env; rw [hRight]; exact bv64_ofNat_ule_false (by omega) (by omega) hRight_b) ?_
        qsort_norm_env; rw [hRight]
        prog_enter; prog_pure_n 4
        refine wpOps_qsortCmp E (i := a + 2 * (hole - a) + 1) (j := a + 2 * (hole - a) + 2)
          (hTgt := rfl) (hArgs := by simp [bv64_mul_ofNat_comm]) (hPerm := hPerm)
          (hi := hLeft_lt) (hj := hRight_lt) (hbnd := hbnd_cur) (hPre := Entails.rfl) fun ret hRet => ?_
        prog_pure_n 4; dsimp only [wpOps]; refine qsort_br ?_; qsort_norm_env
        have hdom := dom_child_of_cmp (hi := b) hLeft_lt hRight_lt hRet
        cases hCmp : (ret.truncate 32).slt 0#32
        · simp only [hCmp] at hdom ⊢; exact h221 (a + 2 * (hole - a) + 1) hLeft_b hdom.1 hdom.2
        · simp only [hCmp] at hdom ⊢; exact h221 (a + 2 * (hole - a) + 2) hRight_b hdom.1 hdom.2
  intro cur hole hSp hlh hhb hInv
  refine Entails.trans ?_ (hLoop (b - hole) _)
  refine Entails.trans ?_ (sepExists_intro _ cur)
  refine Entails.trans ?_ (sepExists_intro _ hole)
  exact pure_sepConj_intro_left ⟨hSp, hlh, hhb, rfl, hInv, rfl⟩ Entails.rfl

set_option maxRecDepth 4096 in
private theorem phase1_step_wp {cur0 cur : List α} {a b lo : Nat} {F : SepProp}
    (hLen : rows.length < 2 ^ 62) (hb : b ≤ rows.length) (hal : a < lo) (hlb : lo ≤ b)
    (hPerm0 : cur0.Perm rows) (hSp : SlicePerm cur0 cur a b)
    (hElem_lt : E.elemSize < 2 ^ 64) (hbnd : esPtr.toNat + E.elemSize * rows.length ≤ 2 ^ 64)
    (hHeap : MaxHeapFrom E cur a lo b)
    (hCont : ∀ cur', SlicePerm cur0 cur' a b → MaxHeapFrom E cur' a (lo - 1) b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F) ⊢
        WPBLK 214 [v64 (BitVec.ofNat 64 (lo - 1)), v64 (BitVec.ofNat 64 E.elemSize),
          v64 (BitVec.ofNat 64 a), v64 esPtr, v64 (BitVec.ofNat 64 b), v64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
     ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F) ⊢
      WPBLK 215 [v64 (BitVec.ofNat 64 lo), v64 (BitVec.ofNat 64 E.elemSize),
        v64 (BitVec.ofNat 64 a), v64 esPtr, v64 (BitVec.ofNat 64 b), v64 cmpAddr] := by
  have hsub1 : BitVec.ofNat 64 lo - 1#64 = BitVec.ofNat 64 (lo - 1) := bv64_ofNat_sub (by omega)
  have hsub2 : BitVec.ofNat 64 (lo - 1) - BitVec.ofNat 64 a = BitVec.ofNat 64 (lo - 1 - a) :=
    bv64_ofNat_sub (by omega)
  prog_enter; prog_pure_n 5; dsimp only [wpOps]
  refine qsort_condBr_false (by qsort_norm_env; rw [hsub1, hsub2]; exact bv64_ofNat_slt_zero_false (x := lo - 1 - a) (by omega)) ?_
  qsort_norm_env; rw [hsub1, hsub2]
  prog_enter; prog_pure_n 2; dsimp only [wpOps]
  refine qsort_condBr_false (by qsort_norm_env; simp [bv64_ofNat_ne_zero E.elemSize_pos hElem_lt]) ?_
  qsort_norm_env; prog_enter; prog_pure_n 2; dsimp only [wpOps]; refine qsort_br ?_; qsort_norm_env
  have hHeap' : MaxHeapFrom E cur a ((lo - 1) + 1) b := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ lo)] using hHeap
  exact phase1_sift_down_wp E hLen hb (by omega) hPerm0 hElem_lt hbnd hCont cur (lo - 1) hSp
    (Nat.le_refl _) (by omega) (HeapHoleInv.of_root (by omega) hHeap')

set_option maxRecDepth 4096 in
private theorem phase1_outer_loop_wp {cur0 : List α} {a b : Nat} {F : SepProp}
    (hLen : rows.length < 2 ^ 62) (hb : b ≤ rows.length) (hPerm0 : cur0.Perm rows)
    (hElem_lt : E.elemSize < 2 ^ 64) (hbnd : esPtr.toNat + E.elemSize * rows.length ≤ 2 ^ 64)
    (hCont : ∀ cur', SlicePerm cur0 cur' a b → MaxHeapFrom E cur' a a b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F) ⊢
        WPBLK 232 [v64 (BitVec.ofNat 64 E.elemSize), v64 (BitVec.ofNat 64 a),
          v64 esPtr, v64 (BitVec.ofNat 64 b), v64 cmpAddr]) :
    ∀ cur lo, SlicePerm cur0 cur a b → a ≤ lo → lo ≤ b → MaxHeapFrom E cur a lo b →
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
       ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F) ⊢
        WPBLK 214 [v64 (BitVec.ofNat 64 lo), v64 (BitVec.ofNat 64 E.elemSize),
          v64 (BitVec.ofNat 64 a), v64 esPtr, v64 (BitVec.ofNat 64 b), v64 cmpAddr] := by
  let Inv : Nat → List Val → SepProp := fun m args =>
    ∃ₛ cur : List α, ∃ₛ lo : Nat,
      ⌜SlicePerm cur0 cur a b ∧ a ≤ lo ∧ lo ≤ b ∧ m = lo - a ∧ MaxHeapFrom E cur a lo b ∧
        args = [v64 (BitVec.ofNat 64 lo), v64 (BitVec.ofNat 64 E.elemSize),
          v64 (BitVec.ofNat 64 a), v64 esPtr, v64 (BitVec.ofNat 64 b), v64 cmpAddr]⌝ ∗
      ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
      ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F
  have hLoop : ∀ m args, Inv m args ⊢ WPBLK 214 args := by
    refine qsort_loop_gen E 214 Inv fun m args ih => ?_
    refine sepExists_elim fun cur => sepExists_elim fun lo =>
      pure_sepConj_elim_left fun ⟨hSp, hal, hlb, hm, hHeap, hargs⟩ => ?_
    subst hargs; prog_enter; prog_pure_n 1; dsimp only [wpOps]
    by_cases hEq : lo = a
    · subst hEq
      refine qsort_condBr_true (by qsort_norm_env; exact bv64_ofNat_ule_true (by omega) (by omega) (Nat.le_refl _)) ?_
      qsort_norm_env; exact hCont cur hSp hHeap
    · refine qsort_condBr_false (by qsort_norm_env; exact bv64_ofNat_ule_false (by omega) (by omega) (by omega)) ?_
      qsort_norm_env
      refine phase1_step_wp E hLen hb (by omega) hlb hPerm0 hSp hElem_lt hbnd hHeap fun cur' hSp' hHeap' => ?_
      refine Entails.trans ?_ (ih (lo - 1 - a) _ (by omega))
      refine Entails.trans ?_ (sepExists_intro _ cur')
      refine Entails.trans ?_ (sepExists_intro _ (lo - 1))
      exact pure_sepConj_intro_left ⟨hSp', by omega, by omega, rfl, hHeap', rfl⟩ Entails.rfl
  intro cur lo hSp hal hlb hHeap
  refine Entails.trans ?_ (hLoop (lo - a) _)
  refine Entails.trans ?_ (sepExists_intro _ cur)
  refine Entails.trans ?_ (sepExists_intro _ lo)
  exact pure_sepConj_intro_left ⟨hSp, hal, hlb, rfl, hHeap, rfl⟩ Entails.rfl

set_option maxRecDepth 4096 in
private theorem phase1_entry_wp {cur : List α} {a b : Nat} {F : SepProp}
    (hLen : rows.length < 2 ^ 62) (hab : a + 2 ≤ b) (hb : b ≤ rows.length)
    (hPerm : cur.Perm rows) (hElem_lt : E.elemSize < 2 ^ 64)
    (hbnd : esPtr.toNat + E.elemSize * rows.length ≤ 2 ^ 64)
    (hCont : ∀ cur', SlicePerm cur cur' a b → MaxHeapFrom E cur' a a b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
       ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F) ⊢
        WPBLK 232 [v64 (BitVec.ofNat 64 E.elemSize), v64 (BitVec.ofNat 64 a),
          v64 esPtr, v64 (BitVec.ofNat 64 b), v64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
     ptsToUninit (sp1 + 0xc8#64) 8 ∗ ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F) ⊢
      WPBLK 213 [v64 (BitVec.ofNat 64 (b - a)), v64 (BitVec.ofNat 64 E.elemSize),
        v64 (BitVec.ofNat 64 a), v64 esPtr, v64 (BitVec.ofNat 64 b), v64 cmpAddr] := by
  prog_enter; prog_pure_n 6; prog_store; dsimp only [wpOps]; refine qsort_br ?_; qsort_norm_env
  have hLo0 : BitVec.ofNat 64 a + (BitVec.ofNat 64 (b - a) >>> (1 : Nat)) =
      BitVec.ofNat 64 (a + (b - a) / 2) := by rw [bv64_lshr1_ofNat (by omega), ← BitVec.ofNat_add]
  have hU64 : ptsTo (sp1 + 200#64) .full (Val.encodeLE .w64 (v64 (0#64 - BitVec.ofNat 64 E.elemSize))) =
      ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) := rfl
  rw [hLo0, hU64]
  exact Entails.trans (by sep_perm)
    (phase1_step_wp E (cur0 := cur)
      (F := ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗ F)
      hLen hb (by omega) (by omega) hPerm (SlicePerm.refl cur a b) hElem_lt hbnd
      (maxHeapFrom_high cur (by omega)) fun cur1 hSp1 hHeap1 =>
        phase1_outer_loop_wp E (cur0 := cur)
          (F := ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗ F)
          hLen hb hPerm hElem_lt hbnd (fun cur' hSp' hHeap' =>
            Entails.trans (by sep_perm) (hCont cur' hSp' hHeap'))
          cur1 (a + (b - a) / 2 - 1) hSp1 (by omega) (by omega) hHeap1)

/-! ## Phase 2: Extract-Max & Sift-Down (Blocks `232..245` → `203`) -/

set_option maxRecDepth 4096 in
private theorem phase2_extract_swap_wp {cur : List α} {a hi : Nat} {F : SepProp}
    (hA : a < cur.length) (hHi_pos : a < hi) (hHi_le : hi ≤ cur.length)
    (hElem_lt : E.elemSize < 2 ^ 64)
    (hCont : (ptsTo esPtr .full (E.rowsBytes (listSwap cur (hi - 1) a)) ∗ F) ⊢
      WPBLK 237 [v64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)), v64 (BitVec.ofNat 64 E.elemSize),
        v64 (esPtr + BitVec.ofNat 64 (E.elemSize * (hi - 1))), v64 (BitVec.ofNat 64 a),
        v64 esPtr, v64 (BitVec.ofNat 64 (hi - 1)), v64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ F) ⊢
      WPBLK 235 [v64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)), v64 (BitVec.ofNat 64 E.elemSize),
        v64 (esPtr + BitVec.ofNat 64 (E.elemSize * (hi - 1))), v64 (BitVec.ofNat 64 a),
        v64 esPtr, v64 (BitVec.ofNat 64 hi), v64 cmpAddr] := by
  have hHi1 : hi - 1 < cur.length := by omega
  let Inv : Nat → List Val → SepProp := fun rem args =>
    ∃ₛ k : Nat, ⌜rem > 0 ∧ k + rem = E.elemSize ∧
      args = [v64 (BitVec.ofNat 64 k), v64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
        v64 (BitVec.ofNat 64 E.elemSize), v64 (esPtr + BitVec.ofNat 64 (E.elemSize * (hi - 1))),
        v64 (BitVec.ofNat 64 a), v64 esPtr, v64 (BitVec.ofNat 64 (hi - 1)), v64 cmpAddr]⌝ ∗
      ptsTo esPtr .full (rowsBytesSwapPrefix E cur a (hi - 1) k) ∗ F
  have hLoop : ∀ rem args, Inv rem args ⊢ WPBLK 236 args := by
    refine qsort_loop_gen E 236 Inv fun rem args ih => ?_
    refine sepExists_elim fun k => pure_sepConj_elim_left fun ⟨hrem_pos, hk_rem, hargs⟩ => ?_
    subst hargs
    have hk : k < E.elemSize := by omega
    have hOffA := swap_off_lt E cur (i := a) (j := hi - 1) hA hk
    have hOffHi := swap_off_lt E cur (i := a) (j := hi - 1) hHi1 hk
    prog_enter; dsimp only [qsortBodyMidCtx]; prog_pure_n 1
    refine wpOps_load_rows_u8 (off := E.elemSize * (hi - 1) + k)
      (hAddr := bv64_elem_byte_addr esPtr E.elemSize (hi - 1) k) (hLt := hOffHi)
      (hPre := Entails.rfl) ?_
    prog_pure_n 1
    refine wpOps_load_rows_u8 (off := E.elemSize * a + k)
      (hAddr := bv64_elem_byte_addr esPtr E.elemSize a k) (hLt := hOffA) (hPre := Entails.rfl) ?_
    prog_pure_n 1
    refine wpOps_store_rows_u8 (off := E.elemSize * a + k)
      (b := (rowsBytesSwapPrefix E cur a (hi - 1) k)[E.elemSize * (hi - 1) + k]'hOffHi)
      (hAddr := bv64_elem_byte_addr esPtr E.elemSize a k) (hVal := rfl) (hLt := hOffA)
      (hPre := Entails.rfl) ?_
    prog_pure_n 1
    have hOffHi' : E.elemSize * (hi - 1) + k <
        ((rowsBytesSwapPrefix E cur a (hi - 1) k).set (E.elemSize * a + k)
          ((rowsBytesSwapPrefix E cur a (hi - 1) k)[E.elemSize * (hi - 1) + k]'hOffHi)).length := by
      simpa using hOffHi
    refine wpOps_store_rows_u8 (off := E.elemSize * (hi - 1) + k)
      (b := (rowsBytesSwapPrefix E cur a (hi - 1) k)[E.elemSize * a + k]'hOffA)
      (hAddr := bv64_elem_byte_addr esPtr E.elemSize (hi - 1) k) (hVal := rfl) (hLt := hOffHi')
      (hPre := Entails.rfl) ?_
    rw [ptsTo_swap_byte_step E esPtr cur hA hHi1 hk]
    prog_pure_n 3; dsimp only [wpOps]
    have hK1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by rw [← BitVec.ofNat_add]
    by_cases hrem1 : rem = 1
    · subst hrem1
      refine qsort_condBr_false (by qsort_norm_env; rw [hK1, (by omega : k + 1 = E.elemSize)]; simp) ?_
      qsort_norm_env
      rw [(by omega : k + 1 = E.elemSize), rowsBytesSwapPrefix_full, listSwap_comm cur hA hHi1]
      exact hCont
    · refine qsort_condBr_true ?_ ?_
      · qsort_norm_env; rw [hK1]
        have hne : BitVec.ofNat 64 E.elemSize ≠ BitVec.ofNat 64 (k + 1) := fun heq => by
          have := congrArg BitVec.toNat heq
          simp [Nat.mod_eq_of_lt hElem_lt, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at this
          omega
        simp [hne]
      · qsort_norm_env
        refine Entails.trans ?_ (ih (rem - 1) _ (by omega))
        refine Entails.trans ?_ (sepExists_intro _ (k + 1))
        exact pure_sepConj_intro_left ⟨by omega, by omega, by simp [hK1]⟩ Entails.rfl
  prog_enter; prog_pure_n 3; dsimp only [wpOps]; refine qsort_br ?_; qsort_norm_env
  rw [bv64_ofNat_sub (by omega : 1 ≤ hi)]
  refine Entails.trans ?_ (hLoop E.elemSize _)
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine pure_sepConj_intro_left ⟨E.elemSize_pos, by omega, rfl⟩ ?_
  rw [rowsBytesSwapPrefix_zero]; exact Entails.rfl

set_option maxRecDepth 4096 in
private theorem phase2_sift_swap_wp {cur : List α} {hi hole c : Nat} {pA pLast : BitVec 64}
    {F : SepProp} (hHole : hole < cur.length) (hC : c < cur.length) (hElem_lt : E.elemSize < 2 ^ 64)
    (hCont : (ptsTo esPtr .full (E.rowsBytes (listSwap cur hole c)) ∗ F) ⊢
      WPBLK 244 [v64 pA, v64 (BitVec.ofNat 64 E.elemSize), v64 pLast,
        v64 (BitVec.ofNat 64 c), v64 esPtr, v64 (BitVec.ofNat 64 hi), v64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ F) ⊢
      WPBLK 242 [v64 pA, v64 (BitVec.ofNat 64 E.elemSize), v64 pLast, v64 (BitVec.ofNat 64 c),
        v64 (esPtr + BitVec.ofNat 64 (E.elemSize * c)),
        v64 (esPtr + BitVec.ofNat 64 (E.elemSize * hole)),
        v64 esPtr, v64 (BitVec.ofNat 64 hi), v64 cmpAddr] := by
  let Inv : Nat → List Val → SepProp := fun rem args =>
    ∃ₛ k : Nat, ⌜rem > 0 ∧ k + rem = E.elemSize ∧
      args = [v64 (BitVec.ofNat 64 rem), v64 pA, v64 (BitVec.ofNat 64 E.elemSize), v64 pLast,
        v64 (BitVec.ofNat 64 c), v64 (esPtr + BitVec.ofNat 64 (E.elemSize * c + k)),
        v64 (esPtr + BitVec.ofNat 64 (E.elemSize * hole + k)),
        v64 esPtr, v64 (BitVec.ofNat 64 hi), v64 cmpAddr]⌝ ∗
      ptsTo esPtr .full (rowsBytesSwapPrefix E cur c hole k) ∗ F
  have hLoop : ∀ rem args, Inv rem args ⊢ WPBLK 243 args := by
    refine qsort_loop_gen E 243 Inv fun rem args ih => ?_
    refine sepExists_elim fun k => pure_sepConj_elim_left fun ⟨hrem_pos, hk_rem, hargs⟩ => ?_
    subst hargs
    have hk : k < E.elemSize := by omega
    have hOffH := swap_off_lt E cur (i := c) (j := hole) hHole hk
    have hOffC := swap_off_lt E cur (i := c) (j := hole) hC hk
    prog_enter; dsimp only [qsortBodyMidCtx]
    refine wpOps_load_rows_u8 (off := E.elemSize * hole + k) (hAddr := rfl) (hLt := hOffH)
      (hPre := Entails.rfl) ?_
    refine wpOps_load_rows_u8 (off := E.elemSize * c + k) (hAddr := rfl) (hLt := hOffC)
      (hPre := Entails.rfl) ?_
    prog_pure_n 4
    refine wpOps_store_rows_u8 (off := E.elemSize * c + k)
      (b := (rowsBytesSwapPrefix E cur c hole k)[E.elemSize * hole + k]'hOffH)
      (hAddr := rfl) (hVal := rfl) (hLt := hOffC) (hPre := Entails.rfl) ?_
    prog_pure_n 2
    have hOffH' : E.elemSize * hole + k <
        ((rowsBytesSwapPrefix E cur c hole k).set (E.elemSize * c + k)
          ((rowsBytesSwapPrefix E cur c hole k)[E.elemSize * hole + k]'hOffH)).length := by
      simpa using hOffH
    refine wpOps_store_rows_u8 (off := E.elemSize * hole + k)
      (b := (rowsBytesSwapPrefix E cur c hole k)[E.elemSize * c + k]'hOffC)
      (hAddr := rfl) (hVal := rfl) (hLt := hOffH') (hPre := Entails.rfl) ?_
    rw [ptsTo_swap_byte_step E esPtr cur hC hHole hk]
    prog_pure_n 1; dsimp only [wpOps]
    by_cases hrem1 : rem = 1
    · subst hrem1
      refine qsort_condBr_false (by qsort_norm_env; simp) ?_
      qsort_norm_env
      rw [(by omega : k + 1 = E.elemSize), rowsBytesSwapPrefix_full, listSwap_comm cur hC hHole]
      exact hCont
    · refine qsort_condBr_true ?_ ?_
      · qsort_norm_env
        have hne : BitVec.ofNat 64 rem ≠ 1#64 := fun heq => by
          have := congrArg BitVec.toNat heq
          simp [Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)] at this; omega
        simp [hne]
      · qsort_norm_env
        refine Entails.trans ?_ (ih (rem - 1) _ (by omega))
        refine Entails.trans ?_ (sepExists_intro _ (k + 1))
        refine pure_sepConj_intro_left ⟨by omega, by omega, ?_⟩ Entails.rfl
        have hsub : BitVec.ofNat 64 rem - 1#64 = BitVec.ofNat 64 (rem - 1) := bv64_ofNat_sub (by omega)
        have haddC : esPtr + BitVec.ofNat 64 (E.elemSize * c + k) + 1#64 =
            esPtr + BitVec.ofNat 64 (E.elemSize * c + (k + 1)) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
        have haddH : esPtr + BitVec.ofNat 64 (E.elemSize * hole + k) + 1#64 =
            esPtr + BitVec.ofNat 64 (E.elemSize * hole + (k + 1)) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
        simp [hsub, haddC, haddH]
  prog_enter; prog_pure_n 2; dsimp only [wpOps]; refine qsort_br ?_; qsort_norm_env
  refine Entails.trans ?_ (hLoop E.elemSize _)
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine pure_sepConj_intro_left ⟨E.elemSize_pos, by omega, by simp⟩ ?_
  rw [rowsBytesSwapPrefix_zero]; exact Entails.rfl

set_option maxRecDepth 4096 in
private theorem phase2_sift_down_wp {cur0 : List α} {a hi : Nat} {pA pLast : BitVec 64}
    {F : SepProp} (hLen : rows.length < 2 ^ 62) (hahi : a ≤ hi) (hhi : hi ≤ rows.length)
    (hPerm0 : cur0.Perm rows) (hElem_lt : E.elemSize < 2 ^ 64)
    (hbnd : esPtr.toNat + E.elemSize * rows.length ≤ 2 ^ 64)
    (hCont : ∀ cur', SlicePerm cur0 cur' a hi → (a < hi → MaxHeapFrom E cur' a a hi) →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F) ⊢
        WPBLK 234 [v64 pA, v64 (BitVec.ofNat 64 E.elemSize), v64 pLast,
          v64 esPtr, v64 (BitVec.ofNat 64 hi), v64 cmpAddr]) :
    ∀ cur hole, SlicePerm cur0 cur a hi → a ≤ hole →
      (a < hi → hole < hi ∧ HeapHoleInv E cur a a hi hole) → (hi = a → hole = a) →
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
       ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F) ⊢
        WPBLK 238 [v64 (BitVec.ofNat 64 (hole - a)), v64 pA, v64 (BitVec.ofNat 64 E.elemSize),
          v64 pLast, v64 (BitVec.ofNat 64 hole), v64 esPtr, v64 (BitVec.ofNat 64 hi), v64 cmpAddr] := by
  let Inv : Nat → List Val → SepProp := fun m args =>
    ∃ₛ cur : List α, ∃ₛ hole : Nat,
      ⌜SlicePerm cur0 cur a hi ∧ a ≤ hole ∧ m = hi - hole ∧
        (a < hi → hole < hi ∧ HeapHoleInv E cur a a hi hole) ∧ (hi = a → hole = a) ∧
        args = [v64 (BitVec.ofNat 64 (hole - a)), v64 pA, v64 (BitVec.ofNat 64 E.elemSize),
          v64 pLast, v64 (BitVec.ofNat 64 hole), v64 esPtr, v64 (BitVec.ofNat 64 hi), v64 cmpAddr]⌝ ∗
      ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
      ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F
  have hLoop : ∀ m args, Inv m args ⊢ WPBLK 238 args := by
    refine qsort_loop_gen E 238 Inv fun m args ih => ?_
    refine sepExists_elim fun cur => sepExists_elim fun hole =>
      pure_sepConj_elim_left fun ⟨hSp, hah, hm, hInv_gt, hEqA, hargs⟩ => ?_
    subst hargs
    have hPerm : cur.Perm rows := hSp.1.trans hPerm0
    have hcur_len : cur.length = rows.length := hPerm.length_eq
    have hbnd_cur : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64 := by rw [hcur_len]; exact hbnd
    prog_enter; prog_pure_n 1; prog_load; prog_pure_n 6; dsimp only [wpOps]
    have hBase2 : BitVec.ofNat 64 a + (BitVec.ofNat 64 (hole - a) <<< (1 : Nat)) =
        BitVec.ofNat 64 (a + 2 * (hole - a)) := by rw [bv64_shl1_ofNat, ← BitVec.ofNat_add]
    have hChild : BitVec.ofNat 64 a + (BitVec.ofNat 64 (hole - a) <<< (1 : Nat)) + 1#64 =
        BitVec.ofNat 64 (a + 2 * (hole - a) + 1) := by rw [hBase2, ← BitVec.ofNat_add]
    have hhole_le : hole ≤ hi := by
      by_cases hgt : a < hi
      · exact Nat.le_of_lt (hInv_gt hgt).1
      · have := hEqA (by omega); omega
    by_cases hLeaf : hi ≤ a + 2 * (hole - a) + 1
    · refine qsort_condBr_true (by qsort_norm_env; rw [hChild]; exact bv64_ofNat_ule_true (by omega) (by omega) hLeaf) ?_
      qsort_norm_env
      exact Entails.trans (by sep_perm) (hCont cur hSp (fun hgt => (hInv_gt hgt).2.finish_leaf hLeaf))
    · obtain ⟨hhhi, hInv⟩ := hInv_gt (by omega)
      have hHole_lt : hole < cur.length := by omega
      have hLeft_hi : a + 2 * (hole - a) + 1 < hi := by omega
      have hLeft_lt : a + 2 * (hole - a) + 1 < cur.length := by omega
      have h241 : ∀ (c : Nat) (hc_hi : c < hi),
          (c = a + 2 * (hole - a) + 1 ∨ c = a + 2 * (hole - a) + 2) →
          (∀ ch (hch : ch < cur.length), ch < hi →
            (ch = a + 2 * (hole - a) + 1 ∨ ch = a + 2 * (hole - a) + 2) →
            E.le (cur[ch]'hch) (cur[c]'(by omega))) →
          (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
           ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F) ⊢
            WPBLK 241 [v64 pA, v64 (BitVec.ofNat 64 E.elemSize), v64 pLast,
              v64 (BitVec.ofNat 64 c), v64 (BitVec.ofNat 64 hole),
              v64 esPtr, v64 (BitVec.ofNat 64 hi), v64 cmpAddr] := by
        intro c hc_hi hc_child hdom_c
        have hc_lt : c < cur.length := by omega
        prog_enter; dsimp only [qsortBodyMidCtx]; prog_pure_n 8
        refine wpOps_qsortCmp E (i := c) (j := hole) (hTgt := rfl)
          (hArgs := by simp [bv64_mul_ofNat_comm]) (hPerm := hPerm) (hi := hc_lt)
          (hj := hHole_lt) (hbnd := hbnd_cur) (hPre := Entails.rfl) fun ret hRet => ?_
        prog_pure_n 4; dsimp only [wpOps]
        have hCondEq : ((ret &&& 0x80000000#64) != 0#64) = E.lt (cur[c]'hc_lt) (cur[hole]'hHole_lt) := by
          rw [bit31_and_ne_zero, hRet]
        cases hLt : E.lt (cur[c]'hc_lt) (cur[hole]'hHole_lt)
        · refine qsort_condBr_false (by qsort_norm_env; simp [hCondEq, hLt]) ?_
          qsort_norm_env
          have hInv' := hInv.step_swap (Nat.le_refl _) hah hc_hi (by omega) hc_child hdom_c (E.lt_false_imp_ge hLt)
          have hSp' := hSp.trans (SlicePerm.of_listSwap hah hhhi (by omega) hc_hi (by omega))
          rw [bv64_mul_ofNat_comm E.elemSize c, bv64_mul_ofNat_comm E.elemSize hole]
          refine phase2_sift_swap_wp E (cur := cur)
            (F := cmpRes ∗ ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F)
            hHole_lt hc_lt hElem_lt ?_
          prog_enter; prog_pure_n 1; prog_load; prog_pure_n 5; dsimp only [wpOps]
          have hsub : BitVec.ofNat 64 c - BitVec.ofNat 64 a = BitVec.ofNat 64 (c - a) :=
            bv64_ofNat_sub (by omega)
          refine qsort_condBr_true (by qsort_norm_env; rw [hsub]; exact bv64_ofNat_sle_zero_self (x := c - a) (by omega)) ?_
          qsort_norm_env
          refine Entails.trans ?_ (ih (hi - c) _ (by omega))
          refine Entails.trans ?_ (sepExists_intro _ (listSwap cur hole c))
          refine Entails.trans ?_ (sepExists_intro _ c)
          exact pure_sepConj_intro_left ⟨hSp', by omega, rfl, fun _ => ⟨hc_hi, hInv'⟩,
            fun h => absurd h (by omega), by simp [hsub]⟩ (by sep_perm)
        · refine qsort_condBr_true (by qsort_norm_env; simp [hCondEq, hLt]) ?_
          qsort_norm_env
          exact hCont cur hSp (fun _ => hInv.finish_dom hc_lt hHole_lt hdom_c (E.lt_imp_le hLt))
      refine qsort_condBr_false (by qsort_norm_env; rw [hChild]; exact bv64_ofNat_ule_false (by omega) (by omega) hLeft_hi) ?_
      qsort_norm_env; rw [hChild, hBase2]
      refine Entails.trans (by sep_perm) ?_
      prog_enter; prog_pure_n 3; dsimp only [wpOps]
      have hRight : BitVec.ofNat 64 (a + 2 * (hole - a)) + 2#64 =
          BitVec.ofNat 64 (a + 2 * (hole - a) + 2) := by rw [← BitVec.ofNat_add]
      by_cases hNoRight : hi ≤ a + 2 * (hole - a) + 2
      · refine qsort_condBr_true (by qsort_norm_env; rw [hRight]; exact bv64_ofNat_ule_true (by omega) (by omega) hNoRight) ?_
        qsort_norm_env
        exact h241 (a + 2 * (hole - a) + 1) hLeft_hi (Or.inl rfl) (dom_child_only_left hLeft_lt hNoRight)
      · have hRight_hi : a + 2 * (hole - a) + 2 < hi := by omega
        have hRight_lt : a + 2 * (hole - a) + 2 < cur.length := by omega
        refine qsort_condBr_false (by qsort_norm_env; rw [hRight]; exact bv64_ofNat_ule_false (by omega) (by omega) hRight_hi) ?_
        qsort_norm_env; rw [hRight]
        prog_enter; prog_pure_n 4
        refine wpOps_qsortCmp E (i := a + 2 * (hole - a) + 1) (j := a + 2 * (hole - a) + 2)
          (hTgt := rfl) (hArgs := by simp [bv64_mul_ofNat_comm]) (hPerm := hPerm)
          (hi := hLeft_lt) (hj := hRight_lt) (hbnd := hbnd_cur) (hPre := Entails.rfl) fun ret hRet => ?_
        prog_pure_n 4; dsimp only [wpOps]; refine qsort_br ?_; qsort_norm_env
        have hdom := dom_child_of_cmp (hi := hi) hLeft_lt hRight_lt hRet
        cases hCmp : (ret.truncate 32).slt 0#32
        · simp only [hCmp] at hdom ⊢; exact h241 (a + 2 * (hole - a) + 1) hLeft_hi hdom.1 hdom.2
        · simp only [hCmp] at hdom ⊢; exact h241 (a + 2 * (hole - a) + 2) hRight_hi hdom.1 hdom.2
  intro cur hole hSp hah hInv_gt hEqA
  refine Entails.trans ?_ (hLoop (hi - hole) _)
  refine Entails.trans ?_ (sepExists_intro _ cur)
  refine Entails.trans ?_ (sepExists_intro _ hole)
  exact pure_sepConj_intro_left ⟨hSp, hah, rfl, hInv_gt, hEqA, rfl⟩ Entails.rfl

set_option maxRecDepth 4096 in
private theorem phase2_step_wp {cur0 cur : List α} {a hi b : Nat} {F : SepProp}
    (hLen : rows.length < 2 ^ 62) (hahi : a < hi) (hhib : hi ≤ b) (hb : b ≤ rows.length)
    (hPerm0 : cur0.Perm rows) (hSp : SlicePerm cur0 cur a b)
    (hElem_lt : E.elemSize < 2 ^ 64) (hbnd : esPtr.toNat + E.elemSize * rows.length ≤ 2 ^ 64)
    (hHeap : MaxHeapFrom E cur a a hi) (hSr : SortedRange E cur hi b)
    (hPart : ∀ u v (hu : u < cur.length) (hv : v < cur.length),
      a ≤ u → u < hi → hi ≤ v → v < b → E.le (cur[u]'hu) (cur[v]'hv))
    (hCont : ∀ cur', SlicePerm cur0 cur' a b → SortedRange E cur' (hi - 1) b →
      (∀ u v (hu : u < cur'.length) (hv : v < cur'.length),
        a ≤ u → u < hi - 1 → hi - 1 ≤ v → v < b → E.le (cur'[u]'hu) (cur'[v]'hv)) →
      (a < hi - 1 → MaxHeapFrom E cur' a a (hi - 1)) →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F) ⊢
        WPBLK 234 [v64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)), v64 (BitVec.ofNat 64 E.elemSize),
          v64 (esPtr + BitVec.ofNat 64 (E.elemSize * (hi - 1))), v64 esPtr,
          v64 (BitVec.ofNat 64 (hi - 1)), v64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
     ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F) ⊢
      WPBLK 235 [v64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)), v64 (BitVec.ofNat 64 E.elemSize),
        v64 (esPtr + BitVec.ofNat 64 (E.elemSize * (hi - 1))), v64 (BitVec.ofNat 64 a),
        v64 esPtr, v64 (BitVec.ofNat 64 hi), v64 cmpAddr] := by
  have hcur_len : cur.length = rows.length := (hSp.1.trans hPerm0).length_eq
  refine phase2_extract_swap_wp E (cur := cur)
    (F := cmpRes ∗ ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F)
    (by omega) hahi (by omega) hElem_lt ?_
  have hExt := extract_max_step hahi hhib (by omega) hHeap hSr hPart
  let cur1 := listSwap cur (hi - 1) a
  have hSp1 : SlicePerm cur0 cur1 a b :=
    hSp.trans (SlicePerm.of_listSwap (by omega) (by omega) (Nat.le_refl _) (by omega) (by omega))
  have hPerm1 : cur1.Perm rows := hSp1.1.trans hPerm0
  prog_enter; prog_pure_n 1; dsimp only [wpOps]; refine qsort_br ?_; qsort_norm_env
  rw [(by simp : (0#64 : BitVec 64) = BitVec.ofNat 64 (a - a))]
  refine phase2_sift_down_wp E (cur0 := cur1) (hi := hi - 1) hLen (by omega) (by omega) hPerm1
    hElem_lt hbnd (fun cur' hSp' hHeap' => ?_) cur1 a (SlicePerm.refl cur1 a (hi - 1))
    (Nat.le_refl _) (fun hgt => ⟨hgt, hExt.2.2 hgt⟩) (fun _ => rfl)
  have hPres := slicePerm_preserves_sorted_and_part hSp' (by omega) (by rw [hPerm1.length_eq]; omega)
    hExt.1 hExt.2.1
  exact hCont cur' (hSp1.trans (hSp'.widen (Nat.le_refl _) (by omega))) hPres.1 hPres.2 hHeap'

set_option maxRecDepth 4096 in
private theorem phase2_outer_loop_wp {cur0 : List α} {a b : Nat} {F : SepProp}
    (hLen : rows.length < 2 ^ 62) (hb : b ≤ rows.length) (hPerm0 : cur0.Perm rows)
    (hElem_lt : E.elemSize < 2 ^ 64) (hbnd : esPtr.toNat + E.elemSize * rows.length ≤ 2 ^ 64)
    (hCont : ∀ cur', SlicePerm cur0 cur' a b → SortedRange E cur' a b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
       ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F) ⊢
        WPBLK 203 [v64 (BitVec.ofNat 64 E.elemSize), v64 esPtr, v64 cmpAddr]) :
    ∀ cur hi, SlicePerm cur0 cur a b → a ≤ hi → hi ≤ b → SortedRange E cur hi b →
      (∀ u v (hu : u < cur.length) (hv : v < cur.length),
        a ≤ u → u < hi → hi ≤ v → v < b → E.le (cur[u]'hu) (cur[v]'hv)) →
      (a < hi → MaxHeapFrom E cur a a hi) →
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
       ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
       ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F) ⊢
        WPBLK 234 [v64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)), v64 (BitVec.ofNat 64 E.elemSize),
          v64 (esPtr + BitVec.ofNat 64 (E.elemSize * hi)), v64 esPtr,
          v64 (BitVec.ofNat 64 hi), v64 cmpAddr] := by
  let Inv : Nat → List Val → SepProp := fun m args =>
    ∃ₛ cur : List α, ∃ₛ hi : Nat,
      ⌜SlicePerm cur0 cur a b ∧ a ≤ hi ∧ hi ≤ b ∧ m = hi - a ∧ SortedRange E cur hi b ∧
        (∀ u v (hu : u < cur.length) (hv : v < cur.length),
          a ≤ u → u < hi → hi ≤ v → v < b → E.le (cur[u]'hu) (cur[v]'hv)) ∧
        (a < hi → MaxHeapFrom E cur a a hi) ∧
        args = [v64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)), v64 (BitVec.ofNat 64 E.elemSize),
          v64 (esPtr + BitVec.ofNat 64 (E.elemSize * hi)), v64 esPtr,
          v64 (BitVec.ofNat 64 hi), v64 cmpAddr]⌝ ∗
      ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
      ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
      ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F
  have hLoop : ∀ m args, Inv m args ⊢ WPBLK 234 args := by
    refine qsort_loop_gen E 234 Inv fun m args ih => ?_
    refine sepExists_elim fun cur => sepExists_elim fun hi =>
      pure_sepConj_elim_left fun ⟨hSp, hahi, hhib, hm, hSr, hPart, hHeap, hargs⟩ => ?_
    subst hargs
    prog_enter; prog_pure_n 1; prog_load; prog_pure_n 1; prog_load; prog_pure_n 2; dsimp only [wpOps]
    by_cases hEq : hi = a
    · subst hEq
      refine qsort_condBr_true (by qsort_norm_env; exact bv64_ofNat_ule_true (by omega) (by omega) (Nat.le_refl _)) ?_
      qsort_norm_env; exact Entails.trans (by sep_perm) (hCont cur hSp hSr)
    · refine qsort_condBr_false (by qsort_norm_env; exact bv64_ofNat_ule_false (by omega) (by omega) (by omega)) ?_
      qsort_norm_env; rw [bv64_add_neg_elem esPtr E.elemSize hi (by omega)]
      exact Entails.trans (by sep_perm)
        (phase2_step_wp E (cur0 := cur0)
          (F := ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗ F)
          hLen (by omega) hhib hb hPerm0 hSp hElem_lt hbnd (hHeap (by omega)) hSr hPart
          fun cur' hSp' hSr' hPart' hHeap' => by
            refine Entails.trans ?_ (ih (hi - 1 - a) _ (by omega))
            refine Entails.trans ?_ (sepExists_intro _ cur')
            refine Entails.trans ?_ (sepExists_intro _ (hi - 1))
            exact pure_sepConj_intro_left
              ⟨hSp', by omega, by omega, rfl, hSr', hPart', hHeap', rfl⟩ (by sep_perm))
  intro cur hi hSp hahi hhib hSr hPart hHeap
  refine Entails.trans ?_ (hLoop (hi - a) _)
  refine Entails.trans ?_ (sepExists_intro _ cur)
  refine Entails.trans ?_ (sepExists_intro _ hi)
  exact pure_sepConj_intro_left ⟨hSp, hahi, hhib, rfl, hSr, hPart, hHeap, rfl⟩ Entails.rfl

set_option maxRecDepth 4096 in
private theorem phase2_entry_wp {cur0 cur : List α} {a b : Nat} {F : SepProp}
    (hLen : rows.length < 2 ^ 62) (hab : a < b) (hb : b ≤ rows.length)
    (hPerm0 : cur0.Perm rows) (hSp : SlicePerm cur0 cur a b)
    (hElem_lt : E.elemSize < 2 ^ 64) (hbnd : esPtr.toNat + E.elemSize * rows.length ≤ 2 ^ 64)
    (hHeap : MaxHeapFrom E cur a a b)
    (hCont : ∀ cur', SlicePerm cur0 cur' a b → SortedRange E cur' a b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
       ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F) ⊢
        WPBLK 203 [v64 (BitVec.ofNat 64 E.elemSize), v64 esPtr, v64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
     ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
     ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F) ⊢
      WPBLK 232 [v64 (BitVec.ofNat 64 E.elemSize), v64 (BitVec.ofNat 64 a),
        v64 esPtr, v64 (BitVec.ofNat 64 b), v64 cmpAddr] := by
  prog_enter; prog_pure_n 2; dsimp only [wpOps]
  refine qsort_condBr_false (by qsort_norm_env; simp [bv64_ofNat_ne_zero E.elemSize_pos hElem_lt]) ?_
  qsort_norm_env; prog_enter; prog_pure_n 6; dsimp only [wpOps]; refine qsort_br ?_; qsort_norm_env
  have hMulB : BitVec.ofNat 64 E.elemSize * (BitVec.ofNat 64 b - 1#64) =
      BitVec.ofNat 64 (E.elemSize * (b - 1)) := by rw [bv64_ofNat_sub (by omega), bv64_mul_ofNat]
  rw [bv64_mul_ofNat_comm E.elemSize a, hMulB]
  exact Entails.trans (by sep_perm)
    (phase2_step_wp E (cur0 := cur0)
      (F := ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗ F)
      hLen hab (Nat.le_refl _) hb hPerm0 hSp hElem_lt hbnd hHeap
      (sortedRange_le_one E cur b b (by omega))
      (fun _ _ _ _ _ _ hv1 hv2 => absurd hv1 (by omega))
      fun cur1 hSp1 hSr1 hPart1 hHeap1 =>
        Entails.trans (by sep_perm)
          (phase2_outer_loop_wp E (cur0 := cur0) hLen hb hPerm0 hElem_lt hbnd hCont
            cur1 (b - 1) hSp1 (by omega) (by omega) hSr1 hPart1 hHeap1))

end HeapsortBody

/-! ## Public Region 2 Theorem: Fallback Heapsort (`213..259` → `203`) -/

/-- Continuation-passing ProofLib V5 theorem for Region 2 (fallback heapsort:
    blocks `213..259` of `qsortBodyFn`). Entered from block `16` when `limit == 0`
    (with `a + 2 ≤ b` and `[sp1 + 0xd8] = a`), runs Floyd's heap construction followed
    by extract-max sift-down, preserves arbitrary frame `F` (including `QsortConstOwn`,
    `QsortActiveOwn`, `QsortWorkstackOwn`, and all untouched scratch slots), and jumps
    to workstack-pop block `203` with `cur'` satisfying `SlicePerm cur cur' a b ∧
    SortedRange E cur' a b`. -/
public theorem qsort_heapsort_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α}
    {cfg : Arm64CallCfg} {post : List Val → SepProp}
    {a b : Nat} {F : SepProp}
    (hLen : cur.length < 2 ^ 62)
    (hab : a + 2 ≤ b) (hb : b ≤ cur.length)
    (hPerm : cur.Perm rows)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (hCont : ∀ (cur' : List α), SlicePerm cur cur' a b → SortedRange E cur' a b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
       ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          203 [.int .w64 (BitVec.ofNat 64 E.elemSize),
               .int .w64 esPtr,
               .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
     ptsToUninit (sp1 + 0xc8#64) 8 ∗
     ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        213 [.int .w64 (BitVec.ofNat 64 (b - a)),
             .int .w64 (BitVec.ofNat 64 E.elemSize),
             .int .w64 (BitVec.ofNat 64 a),
             .int .w64 esPtr,
             .int .w64 (BitVec.ofNat 64 b),
             .int .w64 cmpAddr] := by
  have hcur_eq : cur.length = rows.length := hPerm.length_eq
  have hLen' : rows.length < 2 ^ 62 := by omega
  have hb' : b ≤ rows.length := by omega
  have hbnd' : esPtr.toNat + E.elemSize * rows.length ≤ 2 ^ 64 := by rw [← hcur_eq]; exact hbnd
  have hElem_lt : E.elemSize < 2 ^ 64 := by
    have hmul : E.elemSize * 2 ≤ E.elemSize * cur.length := Nat.mul_le_mul_left _ (by omega)
    omega
  exact phase1_entry_wp E hLen' hab hb' hPerm hElem_lt hbnd' fun cur1 hSp1 hHeap1 =>
    phase2_entry_wp E (cur0 := cur) hLen' (by omega) hb' hPerm hSp1 hElem_lt hbnd' hHeap1 hCont

end VerifiedLibraries.Musl
