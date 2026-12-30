/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.Core.ObjUnit
public import ProofLib.Arm64.V5
public import VerifiedLibraries.Libcxx.Proofs.Pure.Introsort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64Defs
public import VerifiedLibraries.Libcxx.Generated.StdIntrosortU64NoBitsetDecomp
import ProofLib.Arm64.Sep.Tactics

/-!
# Shared V5 Tier-0 Infrastructure for `std::__1::__introsort<u64_struct*, false>`

Internal support module (imported privately by `U64NoBitsetIntrosort{Small,InsSort,Pivot,Part,Outer,}`;
never exported in `U64NoBitsetIntrosort`'s public cone):
- `nbIntrosortProg`, `nbIntrosortArch`, `wpNbBlk`, `wpNbOps`, `NbIntrosortExtCalls`
- `stdPartialSortImplU64VoidSpec` and `fnSpecAt_partialSort_to_void` (for the tail `.jump26` at `0x5b8`)
- `u64` array `wpOps` load/store rules (`wpNbOps_load_u64`, `wpNbOps_load_u64_elem`, `wpNbOps_store_u64`)
- VA bounds, pointer arithmetic, `BitVec 64` comparison helpers, permutation & array join lemmas.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.SortU64

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdIntrosortU64NoBitsetDecomp

/-! ## 1. `MidProg`, `wpNbBlk`, & Callee Contracts -/

/-- Single-function `MidProg` registering `stdIntrosortU64NoBitset_l2` at `sym := 1, cc := 2`
    (matching both top-level calls and self-recursive `Op.call 1 2` in `B82`). -/
@[expose] def nbIntrosortProg : MidProg :=
  MidProg.add MidProg.empty 1 { fn := stdIntrosortU64NoBitset_l2, cc := 2 }

/-- Depth-indexed Tier-0 `V4Arch` for `stdIntrosortU64NoBitset_l2`. -/
abbrev nbIntrosortArch (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop) (d : Nat) :
    V4Arch SepProp :=
  progArchN arm64V4Arch .erased nbIntrosortProg ext { tlsBase := 0#64 } (fun o _ => onExit o) d

/-- Shorthand for `wpBlockTerm` on `stdIntrosortU64NoBitset_l2` at depth `d`. -/
abbrev wpNbBlk (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop) (d : Nat)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (nbIntrosortArch ext onExit d) .erased ext { tlsBase := 0#64 }
    stdIntrosortU64NoBitset_l2 ab post post (fun o _ => onExit o) blkId args

/-- Shorthand for `wpOps` on `stdIntrosortU64NoBitset_l2` at depth `d`. -/
abbrev wpNbOps (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop) (d : Nat)
    (ab : AllocaId → BitVec 64) (ops : List Op) (env : List Val)
    (k : List Val → SepProp) : SepProp :=
  wpOps (nbIntrosortArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
    (fun o _ => onExit o) ops env k

/-- Void-return weakening of `stdPartialSortImplU64Spec` matching `Term.tailCall 2 3`
    (`ccId := 3`, `argLocs := [x0, x1, x2]`, `retLocs := []`). -/
@[expose, reducible] def stdPartialSortImplU64VoidSpec
    (xs : List (BitVec 64)) (mcs : Nat := 0) : CallSpec :=
  .fn3_void (stackNeed := mcs)
    (pre := fun first middle last =>
      ⌜middle = last ∧ last = first + BitVec.ofNat 64 (8 * xs.length)⌝ ∗
      ptsTo first .full (u64ListBytes xs))
    (post := fun first _ _ =>
      ∃ₛ sorted : List (BitVec 64),
        ⌜sorted.Perm xs ∧ sorted.Pairwise (· ≤ ·)⌝ ∗
        ptsTo first .full (u64ListBytes sorted))

/-- Weaken `FnSpecAt` from `.fn3` (`stdPartialSortImplU64Spec`) to `.fn3_void`
    (`stdPartialSortImplU64VoidSpec`), discarding `x0`. -/
theorem fnSpecAt_partialSort_to_void {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] (xs : List (BitVec 64)) (mcs : Nat)
    (h : ctx ⊢ FnSpecAt onExit entry (stdPartialSortImplU64Spec xs mcs)) :
    ctx ⊢ FnSpecAt onExit entry (stdPartialSortImplU64VoidSpec xs mcs) := by
  have hAbi := abiCallOk_of_fnSpecAt h
  refine fnSpecAt_of_abiCallOk_conseq (abi := (stdPartialSortImplU64Spec xs mcs).toAbiSpec)
    (spec := stdPartialSortImplU64VoidSpec xs mcs) (Nat.le_refl mcs) ?_ ?_ hAbi
  · intro rb
    exact Entails.refl _
  · intro rb rb' _
    dsimp only [CallSpec.toAbiSpec, stdPartialSortImplU64Spec, stdPartialSortImplU64VoidSpec,
      CallSpec.fn3, CallSpec.fn3_void]
    refine sepExists_elim fun sorted => ?_
    refine pure_sepConj_elim_left fun ⟨hPerm, hSort, _⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ sorted)
    exact pure_sepConj_intro_left ⟨hPerm, hSort⟩ (Entails.refl _)

/-- External callee contract bundle for `stdIntrosortU64NoBitset_l2`:
    - `sym 0, cc 1`: `__insertion_sort_incomplete` (`.fn2`, 2 args, 1 ret)
    - `sym 2, cc 3`: `__partial_sort_impl` (`.fn3_void`, 3 args, 0 rets, tail-called in `B127`) -/
structure NbIntrosortExtCalls (ext : Arm64EnvCtx) : Prop where
  hIns : ∀ ys : List (BitVec 64),
    ext.calls 0 1 (V4CallSpec.ofCallSpecExact 1 2 1 (stdInsertionSortIncompleteU64Spec ys 0))
  hPartial : ∀ ys : List (BitVec 64),
    ext.calls 2 3 (V4CallSpec.ofCallSpecExact 3 3 0 (stdPartialSortImplU64VoidSpec ys 0))

/-- Step `B171` (`ret []`) directly into `post []`. -/
theorem wpNb_B171 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {P : SepProp}
    (hPost : P ⊢ post []) :
    P ⊢ wpNbBlk ext onExit d ab post 171 [] := by
  prog_enter
  prog_steps_block
  exact hPost

/-! ## 2. Pure `u64ListBytes` Slice, VA Bounds, & Pointer Arithmetic -/

theorem nb_u64ListBytes_drop_take_eight (xs : List (BitVec 64)) {i : Nat} (hi : i < xs.length) :
    ((u64ListBytes xs).drop (8 * i)).take 8 = Arm64.leBytes64 xs[i] := by
  have hdecomp := u64List_decompose xs i hi
  have hlenTake : (u64ListBytes (xs.take i)).length = 8 * i := by
    rw [u64ListBytes_length, List.length_take]; omega
  conv => lhs; rw [hdecomp]
  rw [u64ListBytes_append, u64ListBytes_append, u64ListBytes_cons, u64ListBytes_nil,
    List.append_nil, List.append_assoc]
  rw [← hlenTake, List.drop_left]
  have hlen8 : (Arm64.leBytes64 xs[i]).length = 8 := rfl
  simp [hlen8]

theorem nb_ptsTo_u64List_va_bound (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 64)) :
    ptsTo base dq (u64ListBytes xs) ⊢ ⌜8 * xs.length ≤ 2 ^ 48⌝ := by
  cases xs with
  | nil => exact Entails.trans (affine_elim _) (pure_intro (by simp))
  | cons x tl =>
    have hne : u64ListBytes (x :: tl) ≠ [] := by simp [u64ListBytes_cons, Arm64.leBytes64]
    refine Entails.trans (ptsTo_va_bound hne) (pure_elim fun hva => pure_intro ?_)
    rw [u64ListBytes_length] at hva
    have hlim : USER_VA_LIMIT ≤ 2 ^ 48 := by decide
    omega

theorem nb_ptsTo_u64List_va_bound_full (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 64))
    (hne : xs ≠ []) :
    ptsTo base dq (u64ListBytes xs) ⊢
      ⌜base.toNat + 8 * xs.length ≤ 2 ^ 48⌝ ∗ ptsTo base dq (u64ListBytes xs) := by
  rw [← pers_and_eq_sepConj]
  refine sepAnd_intro ?_ (Entails.refl _)
  have hneBytes : u64ListBytes xs ≠ [] := by
    cases xs with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp [u64ListBytes_cons, Arm64.leBytes64]
  refine Entails.trans (ptsTo_va_bound hneBytes) (pure_elim fun hva => pure_intro ?_)
  rw [u64ListBytes_length] at hva
  have hlim : USER_VA_LIMIT ≤ 2 ^ 48 := by decide
  omega

theorem nb_ptsTo_u64List_len_bound (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 64)) :
    ptsTo base dq (u64ListBytes xs) ⊢
      ⌜8 * xs.length ≤ 2 ^ 48⌝ ∗ ptsTo base dq (u64ListBytes xs) := by
  rw [← pers_and_eq_sepConj]
  exact sepAnd_intro (nb_ptsTo_u64List_va_bound base dq xs) (Entails.refl _)

theorem nb_bv64_asr3_eight_mul (n : Nat) (hBound : 8 * n < 2 ^ 63) :
    (BitVec.ofNat 64 (8 * n)).sshiftRight 3 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sshiftRight]
  have hlt64 : 8 * n < 2 ^ 64 := by omega
  have hmsb : (BitVec.ofNat 64 (8 * n)).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    exact decide_eq_false (by omega)
  simp only [hmsb, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow]
  omega

theorem nb_bv64_eight_mul_add_eight (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 (8 * i) + 8#64 = base + BitVec.ofNat 64 (8 * (i + 1)) := by
  bv_omega

theorem nb_bv64_eight_mul_sub_eight (base : BitVec 64) {i : Nat} (hi : 0 < i) :
    base + BitVec.ofNat 64 (8 * i) - 8#64 = base + BitVec.ofNat 64 (8 * (i - 1)) := by
  have h : 8 * i = 8 * (i - 1) + 8 := by omega
  rw [h]
  bv_omega

theorem nb_bv64_eight_mul_add_off (base : BitVec 64) (i k : Nat) :
    base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 (8 * k) =
      base + BitVec.ofNat 64 (8 * (i + k)) := by
  bv_omega

theorem nb_bv64_ptr_toNat {base : BitVec 64} {n i : Nat}
    (hva : base.toNat + 8 * n ≤ 2 ^ 48) (hi : i ≤ n) :
    (base + BitVec.ofNat 64 (8 * i)).toNat = base.toNat + 8 * i := by
  have h1 : base.toNat + 8 * i < 2 ^ 64 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt h1]

theorem nb_bv64_ptr_ult_iff {base : BitVec 64} {n i j : Nat}
    (hva : base.toNat + 8 * n ≤ 2 ^ 48) (hi : i ≤ n) (hj : j ≤ n) :
    (base + BitVec.ofNat 64 (8 * i)).ult (base + BitVec.ofNat 64 (8 * j)) = decide (i < j) := by
  rw [BitVec.ult, nb_bv64_ptr_toNat hva hi, nb_bv64_ptr_toNat hva hj]
  by_cases h : i < j
  · have h' : base.toNat + 8 * i < base.toNat + 8 * j := by omega
    simp [h, h']
  · have h' : ¬ (base.toNat + 8 * i < base.toNat + 8 * j) := by omega
    simp [h, h']

theorem nb_bv64_ptr_uge_iff {base : BitVec 64} {n i j : Nat}
    (hva : base.toNat + 8 * n ≤ 2 ^ 48) (hi : i ≤ n) (hj : j ≤ n) :
    (!(base + BitVec.ofNat 64 (8 * i)).ult (base + BitVec.ofNat 64 (8 * j))) = decide (j ≤ i) := by
  rw [nb_bv64_ptr_ult_iff hva hi hj]
  by_cases h : i < j
  · simp [h, show ¬ j ≤ i by omega]
  · simp [h, show j ≤ i by omega]

theorem nb_bv64_ptr_ule_iff {base : BitVec 64} {n i j : Nat}
    (hva : base.toNat + 8 * n ≤ 2 ^ 48) (hi : i ≤ n) (hj : j ≤ n) :
    (base + BitVec.ofNat 64 (8 * i)).ule (base + BitVec.ofNat 64 (8 * j)) = decide (i ≤ j) := by
  rw [BitVec.ule, nb_bv64_ptr_toNat hva hi, nb_bv64_ptr_toNat hva hj]
  by_cases h : i ≤ j
  · have h' : base.toNat + 8 * i ≤ base.toNat + 8 * j := by omega
    simp [h, h']
  · have h' : ¬ (base.toNat + 8 * i ≤ base.toNat + 8 * j) := by omega
    simp [h, h']

theorem nb_bv64_ptr_eq_iff {base : BitVec 64} {n i j : Nat}
    (hva : base.toNat + 8 * n ≤ 2 ^ 48) (hi : i ≤ n) (hj : j ≤ n) :
    (base + BitVec.ofNat 64 (8 * i) == base + BitVec.ofNat 64 (8 * j)) = decide (i = j) := by
  by_cases h : i = j
  · subst h; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro hEq
    have hNat := congrArg BitVec.toNat hEq
    rw [nb_bv64_ptr_toNat hva hi, nb_bv64_ptr_toNat hva hj] at hNat
    omega

theorem nb_bv64_ptr_add_neg8 (base : BitVec 64) {i : Nat} (hi : 0 < i) :
    base + BitVec.ofNat 64 (8 * i) + 0xfffffffffffffff8#64 = base + BitVec.ofNat 64 (8 * (i - 1)) := by
  have h1 : (0xfffffffffffffff8#64 : BitVec 64) = -8#64 := by decide
  rw [h1, ← BitVec.sub_eq_add_neg]
  exact nb_bv64_eight_mul_sub_eight base hi

theorem nb_bv64_ptr_add_neg16 (base : BitVec 64) {i : Nat} (hi : 2 ≤ i) :
    base + BitVec.ofNat 64 (8 * i) + 0xfffffffffffffff0#64 = base + BitVec.ofNat 64 (8 * (i - 2)) := by
  have h : 8 * i = 8 * (i - 2) + 16 := by omega
  rw [h]
  bv_omega

theorem nb_bv64_ptr_add_neg24 (base : BitVec 64) {i : Nat} (hi : 3 ≤ i) :
    base + BitVec.ofNat 64 (8 * i) + 0xffffffffffffffe8#64 = base + BitVec.ofNat 64 (8 * (i - 3)) := by
  have h : 8 * i = 8 * (i - 3) + 24 := by omega
  rw [h]
  bv_omega

theorem nb_bv64_last_sub_drop (base : BitVec 64) {k n : Nat} (hk : k ≤ n) :
    base + BitVec.ofNat 64 (8 * n) =
      (base + BitVec.ofNat 64 (8 * k)) + BitVec.ofNat 64 (8 * (n - k)) := by
  have h : 8 * n = 8 * k + 8 * (n - k) := by omega
  rw [h, BitVec.ofNat_add, BitVec.add_assoc]

/-! ## 3. `uint64_t` Array `wpOps` Load & Store Rules -/

/-- Load `.w64` directly from `ptsTo base dq (u64ListBytes xs)` at element index `i`. -/
theorem wpNbOps_load_u64 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64}
    {ptrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {xs : List (BitVec 64)} {i : Nat} {F : SepProp}
    (hAddr : (envGet env ptrVar).as64 = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length)
    (hCont : (ptsTo base dq (u64ListBytes xs) ∗ F) ⊢
      wpOps (nbIntrosortArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest (.int .w64 (xs[i]'hi) :: env) k) :
    (ptsTo base dq (u64ListBytes xs) ∗ F) ⊢
      wpOps (nbIntrosortArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) (.load .w64 ptrVar :: rest) env k := by
  have hBound : 8 * i + MemW.w64.bytes ≤ (u64ListBytes xs).length := by
    rw [u64ListBytes_length]; simp [MemW.bytes]; omega
  refine wpOps_load_slice_erased (A := nbIntrosortArch ext onExit d) (w := .w64)
    (base := base) (dq := dq) (bs := u64ListBytes xs) (off := 8 * i) (F := F)
    hAddr hBound ?_
  have hTake : ((u64ListBytes xs).drop (8 * i)).take MemW.w64.bytes = Arm64.leBytes64 (xs[i]'hi) :=
    nb_u64ListBytes_drop_take_eight xs hi
  rw [hTake, val_decodeLE_w64]
  exact hCont

/-- Load `.w64` from a single `ptsTo addr dq (Arm64.leBytes64 v)` (e.g., left sentinel at
    `first - 8#64`). -/
theorem wpNbOps_load_u64_elem {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64}
    {ptrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {addr : BitVec 64} {dq : Dfrac} {v : BitVec 64} {F : SepProp}
    (hAddr : (envGet env ptrVar).as64 = addr)
    (hCont : (ptsTo addr dq (Arm64.leBytes64 v) ∗ F) ⊢
      wpOps (nbIntrosortArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest (.int .w64 v :: env) k) :
    (ptsTo addr dq (Arm64.leBytes64 v) ∗ F) ⊢
      wpOps (nbIntrosortArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) (.load .w64 ptrVar :: rest) env k := by
  refine wpOps_load_ptsTo_erased (A := nbIntrosortArch ext onExit d) (w := .w64)
    (a := addr) (dq := dq) (bs := Arm64.leBytes64 v) (F := F)
    hAddr (by simp [Arm64.leBytes64, MemW.bytes]) ?_
  rw [val_decodeLE_w64]
  exact hCont

/-- Store `.w64` directly into `ptsTo base .full (u64ListBytes xs)` at element index `i`. -/
theorem wpNbOps_store_u64 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64}
    {ptrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat} {v : BitVec 64} {F : SepProp}
    (hAddr : (envGet env ptrVar).as64 = base + BitVec.ofNat 64 (8 * i))
    (hVal : envGet env valVar = .int .w64 v)
    (hi : i < xs.length) (hBound : 8 * xs.length ≤ 2 ^ 64)
    (hCont : (ptsTo base .full (u64ListBytes (xs.set i v)) ∗ F) ⊢
      wpOps (nbIntrosortArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest env k) :
    (ptsTo base .full (u64ListBytes xs) ∗ F) ⊢
      wpOps (nbIntrosortArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) (.store .w64 ptrVar valVar :: rest) env k := by
  have hFocus := u64Array_focus_elem base .full xs i hi hBound
  refine Entails.trans (sepConj_mono_left F hFocus) ?_
  refine Entails.trans (by sep_perm) ?_
  refine wpOps_store_full_erased (A := nbIntrosortArch ext onExit d) (w := .w64)
    (a := base + BitVec.ofNat 64 (8 * i)) (oldBs := Arm64.leBytes64 (xs[i]'hi))
    (F := (∀ₛ v' : BitVec 64, ptsTo (base + BitVec.ofNat 64 (8 * i)) .full (Arm64.leBytes64 v') -∗
        ptsTo base .full (u64ListBytes (xs.set i v'))) ∗ F)
    hAddr (by simp [Arm64.leBytes64, MemW.bytes]) ?_
  rw [hVal, val_encodeLE_w64]
  refine Entails.trans (by sep_perm :
    ptsTo (base + BitVec.ofNat 64 (8 * i)) .full (Arm64.leBytes64 v) ∗
      ((∀ₛ v' : BitVec 64, ptsTo (base + BitVec.ofNat 64 (8 * i)) .full (Arm64.leBytes64 v') -∗
        ptsTo base .full (u64ListBytes (xs.set i v'))) ∗ F) ⊢
    (ptsTo (base + BitVec.ofNat 64 (8 * i)) .full (Arm64.leBytes64 v) ∗
      (∀ₛ v' : BitVec 64, ptsTo (base + BitVec.ofNat 64 (8 * i)) .full (Arm64.leBytes64 v') -∗
        ptsTo base .full (u64ListBytes (xs.set i v')))) ∗ F) ?_
  refine Entails.trans (sepConj_mono_left F
    (Entails.trans (sepConj_mono_right _ (sepForall_elim _ v)) (sepImp_mp_symm _ _))) hCont

/-! ## 4. `BitVec 64` Comparison, `ite`, Permutation, & Array-Join Helpers -/

theorem nb_bv64_ult_eq_u64Lt (a b : BitVec 64) : a.ult b = u64Lt a b := by
  simp only [u64Lt, BitVec.ult]
  by_cases h : a < b
  · have hlt : a.toNat < b.toNat := BitVec.lt_def.mp h
    simp [h, hlt]
  · have hge : ¬ a.toNat < b.toNat := fun hlt => h (BitVec.lt_def.mpr hlt)
    simp [h, hge]

theorem nb_bv64_uge_eq_not_u64Lt (a b : BitVec 64) : (!a.ult b) = !(u64Lt a b) := by
  rw [nb_bv64_ult_eq_u64Lt]

theorem nb_bv64_ule_eq_not_u64Lt (a b : BitVec 64) : a.ule b = !(u64Lt b a) := by
  rw [BitVec.ule_eq_not_ult, nb_bv64_ult_eq_u64Lt]

theorem nb_u64Lt_iff_lt (a b : BitVec 64) : u64Lt a b = true ↔ a < b :=
  u64Lt_eq_true_iff_lt a b

theorem nb_u64Lt_false_iff_le (a b : BitVec 64) : u64Lt a b = false ↔ b ≤ a :=
  u64Lt_eq_false_iff_le b a

theorem nb_bv64_ult_iff_lt (a b : BitVec 64) : a.ult b = true ↔ a < b := by
  rw [nb_bv64_ult_eq_u64Lt, u64Lt_eq_true_iff_lt]

theorem nb_bv64_ult_false_iff_le (a b : BitVec 64) : a.ult b = false ↔ b ≤ a := by
  rw [nb_bv64_ult_eq_u64Lt, u64Lt_eq_false_iff_le]

theorem nb_bv64_ule_iff_le (a b : BitVec 64) : a.ule b = true ↔ a ≤ b := by
  rw [nb_bv64_ule_eq_not_u64Lt, Bool.not_eq_true', u64Lt_eq_false_iff_le]

theorem nb_bv64_ule_false_iff_lt (a b : BitVec 64) : a.ule b = false ↔ b < a := by
  rw [nb_bv64_ule_eq_not_u64Lt, Bool.not_eq_false', u64Lt_eq_true_iff_lt]

theorem nb_entails_ite_true {P Q1 Q2 : SepProp} {c : Bool} (hc : c = true) (h : P ⊢ Q1) :
    P ⊢ (if c = true then Q1 else Q2) := by
  rw [hc]; exact h

theorem nb_entails_ite_false {P Q1 Q2 : SepProp} {c : Bool} (hc : c = false) (h : P ⊢ Q2) :
    P ⊢ (if c = true then Q1 else Q2) := by
  rw [hc]; exact h

theorem nb_sepExists_sepConj_elim_left {α : Sort _} {Φ : α → SepProp} {F Q : SepProp}
    (h : ∀ x, (Φ x ∗ F) ⊢ Q) :
    ((∃ₛ x, Φ x) ∗ F) ⊢ Q := by
  rw [sepExists_sepConj_left]; exact sepExists_elim h

theorem nb_bv64_and1_getLsbD (v : BitVec 64) :
    (v &&& 1#64) = if v.getLsbD 0 then 1#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  cases k with
  | zero =>
    cases h0 : v.getLsbD 0 <;>
    · simp only [h0, Bool.false_eq_true, ite_false, ite_true, BitVec.getLsbD_and]
      decide
  | succ m =>
    have hm : (1#64).getLsbD (m + 1) = false := by
      simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
    cases h0 : v.getLsbD 0 <;> simp [hm]

private theorem nb_list_count_set_eq (l : List (BitVec 64)) (idx : Nat) (hidx : idx < l.length)
    (v a : BitVec 64) :
    (l.set idx v).count a + (if l[idx]'hidx == a then 1 else 0) =
      l.count a + (if v == a then 1 else 0) := by
  have hdecomp := congrArg (List.count a) (u64List_decompose l idx hidx)
  have hset := congrArg (List.count a) (u64List_set_decompose l idx v hidx)
  simp only [List.count_append, List.count_singleton] at hdecomp hset
  omega

/-- General 2-element permutation on 2 distinct indices `(i, j)`. -/
theorem nb_set2_perm_of_perm2 {xs : List (BitVec 64)} {i j : Nat}
    {x' y' : BitVec 64}
    (hi : i < xs.length) (hj : j < xs.length) (hij : i ≠ j)
    (hp : [x', y'].Perm [xs[i]'hi, xs[j]'hj]) :
    ((xs.set i x').set j y').Perm xs := by
  rw [List.perm_iff_count]
  intro a
  have h1 := nb_list_count_set_eq (xs.set i x') j (by simp; exact hj) y' a
  have h2 := nb_list_count_set_eq xs i hi x' a
  have hgj : ((xs.set i x')[j]'(by simp; exact hj)) = xs[j]'hj := by
    rw [List.getElem_set_ne hij]
  rw [hgj] at h1
  have hpCount := (List.perm_iff_count.mp hp) a
  simp only [List.count_cons, List.count_nil] at hpCount
  omega

/-- General 3-element permutation on 3 distinct indices `(i, j, k)`. -/
theorem nb_set3_perm_of_perm3 {xs : List (BitVec 64)} {i j k : Nat}
    {x' y' z' : BitVec 64}
    (hi : i < xs.length) (hj : j < xs.length) (hk : k < xs.length)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hp : [x', y', z'].Perm [xs[i]'hi, xs[j]'hj, xs[k]'hk]) :
    (((xs.set i x').set j y').set k z').Perm xs := by
  rw [List.perm_iff_count]
  intro a
  have hL1 := nb_list_count_set_eq ((xs.set i x').set j y') k (by simp; exact hk) z' a
  have hL2 := nb_list_count_set_eq (xs.set i x') j (by simp; exact hj) y' a
  have hL3 := nb_list_count_set_eq xs i hi x' a
  have hgk : (((xs.set i x').set j y')[k]'(by simp; exact hk)) = xs[k]'hk := by
    rw [List.getElem_set_ne hjk, List.getElem_set_ne hik]
  have hgj : ((xs.set i x')[j]'(by simp; exact hj)) = xs[j]'hj := by
    rw [List.getElem_set_ne hij]
  rw [hgk] at hL1; rw [hgj] at hL2
  have hpCount := (List.perm_iff_count.mp hp) a
  simp only [List.count_cons, List.count_nil] at hpCount
  omega

/-- Swap two distinct elements `(i, j)` in `xs` via two `List.set`s gives a permutation. -/
theorem nb_swap_set_perm {xs : List (BitVec 64)} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (hij : i ≠ j) :
    ((xs.set i (xs[j]'hj)).set j (xs[i]'hi)).Perm xs :=
  nb_set2_perm_of_perm2 hi hj hij (List.Perm.swap _ _ [])

/-- Swap two (possibly equal) elements `(i, j)` in `xs` via two `List.set`s gives a permutation. -/
theorem nb_swap_set_perm' {xs : List (BitVec 64)} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    ((xs.set i (xs[j]'hj)).set j (xs[i]'hi)).Perm xs := by
  by_cases h : i = j
  · subst h
    simp [List.set_getElem_self]
  · exact nb_swap_set_perm hi hj h

theorem nb_u64Array_join2 (base : BitVec 64) (dq : Dfrac) (xs ys : List (BitVec 64))
    (hBound : 8 * (xs.length + ys.length) ≤ 2 ^ 64) :
    ptsTo base dq (u64ListBytes xs) ∗
      ptsTo (base + BitVec.ofNat 64 (8 * xs.length)) dq (u64ListBytes ys) =
      ptsTo base dq (u64ListBytes (xs ++ ys)) := by
  have h := u64Array_split_at base dq (xs ++ ys) xs.length (by simp) (by simp; omega)
  simp only [List.take_left', List.drop_left'] at h
  exact h.symm

theorem nb_u64Array_join3 (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 64))
    (p : BitVec 64) (ys : List (BitVec 64))
    (hBound : 8 * (xs.length + 1 + ys.length) ≤ 2 ^ 64) :
    ptsTo base dq (u64ListBytes xs) ∗
      ptsTo (base + BitVec.ofNat 64 (8 * xs.length)) dq (Arm64.leBytes64 p) ∗
      ptsTo (base + BitVec.ofNat 64 (8 * (xs.length + 1))) dq (u64ListBytes ys) =
      ptsTo base dq (u64ListBytes (xs ++ p :: ys)) := by
  have h := u64Array_split3 base dq (xs ++ p :: ys) xs.length (by simp) (by simp; omega)
  have htake : (xs ++ p :: ys).take xs.length = xs := by simp
  have hget : (xs ++ p :: ys)[xs.length]'(by simp) = p := by simp
  have hdrop : (xs ++ p :: ys).drop (xs.length + 1) = ys := by
    simp [List.drop_append]
  rw [htake, hget, hdrop] at h
  exact h.symm

end VerifiedLibraries.Libcxx.SortU64

end
