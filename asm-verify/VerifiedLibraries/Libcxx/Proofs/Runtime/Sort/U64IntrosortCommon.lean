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
public import VerifiedLibraries.Libcxx.Generated.StdIntrosortU64Decomp
import ProofLib.Arm64.Sep.Tactics

/-!
# Shared V5 Tier-0 Infrastructure for `std::__1::__introsort<uint64_t*, true>`

Internal support module (imported privately by `U64IntrosortSmall`, `U64IntrosortInsSort`,
`U64IntrosortPivot`, `U64IntrosortEqualPivot`, `U64IntrosortOuter`, and `U64Introsort`; never
exported in `U64Introsort`'s public cone):
- `introsortProg`, `introsortArch`, `wpIntrosortBlk`, `wpIntrosortOps`
- `u64` array `wpOps` load/store rules (`wpOps_load_u64`, `wpOps_store_u64`, `wpOps_load_u64_elem`)
- VA-bound extraction (`ptsTo_u64List_va_bound`, `ptsTo_u64List_va_bound_full`)
- `BitVec 64` comparison, pointer-order, `cswap2 u64Lt`, and permutation helpers.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.SortU64

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdIntrosortU64Decomp

/-! ## 1. `MidProg` & `wpIntrosortBlk` Definitions -/

/-- Single-function `MidProg` registering `stdIntrosortU64_l2` at `sym := 2, cc := 3`
    (matching both top-level calls and self-recursive `call sym2 cc3` in `B21`). -/
@[expose] def introsortProg : MidProg :=
  MidProg.add MidProg.empty 2 { fn := stdIntrosortU64_l2, cc := 3 }

/-- Depth-indexed Tier-0 `V4Arch` for `stdIntrosortU64_l2`. -/
abbrev introsortArch (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop) (d : Nat) :
    V4Arch SepProp :=
  progArchN arm64V4Arch .erased introsortProg ext { tlsBase := 0#64 } (fun o _ => onExit o) d

/-- Shorthand for `wpBlockTerm` on `stdIntrosortU64_l2` at depth `d`. -/
abbrev wpIntrosortBlk (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop) (d : Nat)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (introsortArch ext onExit d) .erased ext { tlsBase := 0#64 }
    stdIntrosortU64_l2 ab post post (fun o _ => onExit o) blkId args

/-- Shorthand for `wpOps` on `stdIntrosortU64_l2` at depth `d`. -/
abbrev wpIntrosortOps (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop) (d : Nat)
    (ab : AllocaId → BitVec 64) (ops : List Op) (env : List Val)
    (k : List Val → SepProp) : SepProp :=
  wpOps (introsortArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
    (fun o _ => onExit o) ops env k

/-! ## 2. Pure `u64ListBytes` Slice, VA Bounds, & Pointer Arithmetic -/

theorem u64ListBytes_drop_take_eight (xs : List (BitVec 64)) {i : Nat} (hi : i < xs.length) :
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

/-- Extract `8 * xs.length ≤ 2 ^ 48` from `ptsTo base dq (u64ListBytes xs)`. -/
theorem ptsTo_u64List_va_bound (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 64)) :
    ptsTo base dq (u64ListBytes xs) ⊢ ⌜8 * xs.length ≤ 2 ^ 48⌝ := by
  cases xs with
  | nil => exact Entails.trans (affine_elim _) (pure_intro (by simp))
  | cons x tl =>
    have hne : u64ListBytes (x :: tl) ≠ [] := by simp [u64ListBytes_cons, Arm64.leBytes64]
    refine Entails.trans (ptsTo_va_bound hne) (pure_elim fun hva => pure_intro ?_)
    rw [u64ListBytes_length] at hva
    have hlim : USER_VA_LIMIT ≤ 2 ^ 48 := by decide
    omega

/-- Non-empty `uint64_t` array VA bound: `first.toNat + 8 * xs.length ≤ 2 ^ 48`. -/
theorem ptsTo_u64List_va_bound_full (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 64))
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

/-- Always-available length bound: `8 * xs.length ≤ 2 ^ 48`. -/
theorem ptsTo_u64List_len_bound (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 64)) :
    ptsTo base dq (u64ListBytes xs) ⊢
      ⌜8 * xs.length ≤ 2 ^ 48⌝ ∗ ptsTo base dq (u64ListBytes xs) := by
  rw [← pers_and_eq_sepConj]
  exact sepAnd_intro (ptsTo_u64List_va_bound base dq xs) (Entails.refl _)

theorem bv64_asr3_eight_mul (n : Nat) (hBound : 8 * n < 2 ^ 63) :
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

theorem bv64_eight_mul_add_eight (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 (8 * i) + 8#64 = base + BitVec.ofNat 64 (8 * (i + 1)) := by
  bv_omega

theorem bv64_eight_mul_sub_eight (base : BitVec 64) {i : Nat} (hi : 0 < i) :
    base + BitVec.ofNat 64 (8 * i) - 8#64 = base + BitVec.ofNat 64 (8 * (i - 1)) := by
  have h : 8 * i = 8 * (i - 1) + 8 := by omega
  rw [h]
  bv_omega

theorem bv64_eight_mul_add_off (base : BitVec 64) (i k : Nat) :
    base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 (8 * k) =
      base + BitVec.ofNat 64 (8 * (i + k)) := by
  bv_omega

theorem bv64_ptr_toNat {base : BitVec 64} {n i : Nat}
    (hva : base.toNat + 8 * n ≤ 2 ^ 48) (hi : i ≤ n) :
    (base + BitVec.ofNat 64 (8 * i)).toNat = base.toNat + 8 * i := by
  have h1 : base.toNat + 8 * i < 2 ^ 64 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt h1]

theorem bv64_ptr_ult_iff {base : BitVec 64} {n i j : Nat}
    (hva : base.toNat + 8 * n ≤ 2 ^ 48) (hi : i ≤ n) (hj : j ≤ n) :
    (base + BitVec.ofNat 64 (8 * i)).ult (base + BitVec.ofNat 64 (8 * j)) = decide (i < j) := by
  rw [BitVec.ult, bv64_ptr_toNat hva hi, bv64_ptr_toNat hva hj]
  by_cases h : i < j
  · have h' : base.toNat + 8 * i < base.toNat + 8 * j := by omega
    simp [h, h']
  · have h' : ¬ (base.toNat + 8 * i < base.toNat + 8 * j) := by omega
    simp [h, h']

theorem bv64_ptr_uge_iff {base : BitVec 64} {n i j : Nat}
    (hva : base.toNat + 8 * n ≤ 2 ^ 48) (hi : i ≤ n) (hj : j ≤ n) :
    (!(base + BitVec.ofNat 64 (8 * i)).ult (base + BitVec.ofNat 64 (8 * j))) = decide (j ≤ i) := by
  rw [bv64_ptr_ult_iff hva hi hj]
  by_cases h : i < j
  · simp [h, show ¬ j ≤ i by omega]
  · simp [h, show j ≤ i by omega]

theorem bv64_ptr_ule_iff {base : BitVec 64} {n i j : Nat}
    (hva : base.toNat + 8 * n ≤ 2 ^ 48) (hi : i ≤ n) (hj : j ≤ n) :
    (base + BitVec.ofNat 64 (8 * i)).ule (base + BitVec.ofNat 64 (8 * j)) = decide (i ≤ j) := by
  rw [BitVec.ule, bv64_ptr_toNat hva hi, bv64_ptr_toNat hva hj]
  by_cases h : i ≤ j
  · have h' : base.toNat + 8 * i ≤ base.toNat + 8 * j := by omega
    simp [h, h']
  · have h' : ¬ (base.toNat + 8 * i ≤ base.toNat + 8 * j) := by omega
    simp [h, h']

theorem bv64_ptr_eq_iff {base : BitVec 64} {n i j : Nat}
    (hva : base.toNat + 8 * n ≤ 2 ^ 48) (hi : i ≤ n) (hj : j ≤ n) :
    (base + BitVec.ofNat 64 (8 * i) == base + BitVec.ofNat 64 (8 * j)) = decide (i = j) := by
  by_cases h : i = j
  · subst h; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro hEq
    have hNat := congrArg BitVec.toNat hEq
    rw [bv64_ptr_toNat hva hi, bv64_ptr_toNat hva hj] at hNat
    omega

theorem bv64_ptr_add_neg8 (base : BitVec 64) {i : Nat} (hi : 0 < i) :
    base + BitVec.ofNat 64 (8 * i) + 0xfffffffffffffff8#64 = base + BitVec.ofNat 64 (8 * (i - 1)) := by
  have h1 : (0xfffffffffffffff8#64 : BitVec 64) = -8#64 := by decide
  rw [h1, ← BitVec.sub_eq_add_neg]
  exact bv64_eight_mul_sub_eight base hi

theorem bv64_ptr_add_neg16 (base : BitVec 64) {i : Nat} (hi : 2 ≤ i) :
    base + BitVec.ofNat 64 (8 * i) + 0xfffffffffffffff0#64 = base + BitVec.ofNat 64 (8 * (i - 2)) := by
  have h : 8 * i = 8 * (i - 2) + 16 := by omega
  rw [h]
  bv_omega

theorem bv64_ptr_add_neg24 (base : BitVec 64) {i : Nat} (hi : 3 ≤ i) :
    base + BitVec.ofNat 64 (8 * i) + 0xffffffffffffffe8#64 = base + BitVec.ofNat 64 (8 * (i - 3)) := by
  have h : 8 * i = 8 * (i - 3) + 24 := by omega
  rw [h]
  bv_omega

/-! ## 3. `uint64_t` Array `wpOps` Load & Store Rules -/

/-- Load `.w64` directly from `ptsTo base dq (u64ListBytes xs)` at element index `i`. -/
theorem wpOps_load_u64 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64}
    {ptrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {xs : List (BitVec 64)} {i : Nat} {F : SepProp}
    (hAddr : (envGet env ptrVar).as64 = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length)
    (hCont : (ptsTo base dq (u64ListBytes xs) ∗ F) ⊢
      wpOps (introsortArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest (.int .w64 (xs[i]'hi) :: env) k) :
    (ptsTo base dq (u64ListBytes xs) ∗ F) ⊢
      wpOps (introsortArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) (.load .w64 ptrVar :: rest) env k := by
  have hBound : 8 * i + MemW.w64.bytes ≤ (u64ListBytes xs).length := by
    rw [u64ListBytes_length]; simp [MemW.bytes]; omega
  refine wpOps_load_slice_erased (A := introsortArch ext onExit d) (w := .w64)
    (base := base) (dq := dq) (bs := u64ListBytes xs) (off := 8 * i) (F := F)
    hAddr hBound ?_
  have hTake : ((u64ListBytes xs).drop (8 * i)).take MemW.w64.bytes = Arm64.leBytes64 (xs[i]'hi) :=
    u64ListBytes_drop_take_eight xs hi
  rw [hTake, val_decodeLE_w64]
  exact hCont

/-- Load `.w64` from a single `ptsTo addr dq (Arm64.leBytes64 v)` (e.g. left sentinel at
    `first - 8#64`). -/
theorem wpOps_load_u64_elem {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64}
    {ptrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {addr : BitVec 64} {dq : Dfrac} {v : BitVec 64} {F : SepProp}
    (hAddr : (envGet env ptrVar).as64 = addr)
    (hCont : (ptsTo addr dq (Arm64.leBytes64 v) ∗ F) ⊢
      wpOps (introsortArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest (.int .w64 v :: env) k) :
    (ptsTo addr dq (Arm64.leBytes64 v) ∗ F) ⊢
      wpOps (introsortArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) (.load .w64 ptrVar :: rest) env k := by
  refine wpOps_load_ptsTo_erased (A := introsortArch ext onExit d) (w := .w64)
    (a := addr) (dq := dq) (bs := Arm64.leBytes64 v) (F := F)
    hAddr (by simp [Arm64.leBytes64, MemW.bytes]) ?_
  rw [val_decodeLE_w64]
  exact hCont

/-- Store `.w64` directly into `ptsTo base .full (u64ListBytes xs)` at element index `i`. -/
theorem wpOps_store_u64 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64}
    {ptrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat} {v : BitVec 64} {F : SepProp}
    (hAddr : (envGet env ptrVar).as64 = base + BitVec.ofNat 64 (8 * i))
    (hVal : envGet env valVar = .int .w64 v)
    (hi : i < xs.length) (hBound : 8 * xs.length ≤ 2 ^ 64)
    (hCont : (ptsTo base .full (u64ListBytes (xs.set i v)) ∗ F) ⊢
      wpOps (introsortArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest env k) :
    (ptsTo base .full (u64ListBytes xs) ∗ F) ⊢
      wpOps (introsortArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) (.store .w64 ptrVar valVar :: rest) env k := by
  have hFocus := u64Array_focus_elem base .full xs i hi hBound
  refine Entails.trans (sepConj_mono_left F hFocus) ?_
  refine Entails.trans (by sep_perm) ?_
  refine wpOps_store_full_erased (A := introsortArch ext onExit d) (w := .w64)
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

/-! ## 4. `BitVec 64` Comparison & `cswap2 u64Lt` Lemmas -/

theorem bv64_ult_eq_u64Lt (a b : BitVec 64) : a.ult b = u64Lt a b := by
  simp only [u64Lt, BitVec.ult]
  by_cases h : a < b
  · have hlt : a.toNat < b.toNat := BitVec.lt_def.mp h
    simp [h, hlt]
  · have hge : ¬ a.toNat < b.toNat := fun hlt => h (BitVec.lt_def.mpr hlt)
    simp [h, hge]

theorem bv64_ugt_eq_u64Lt (a b : BitVec 64) : b.ult a = u64Lt b a :=
  bv64_ult_eq_u64Lt b a

theorem bv64_uge_eq_not_u64Lt (a b : BitVec 64) : (!a.ult b) = !(u64Lt a b) := by
  rw [bv64_ult_eq_u64Lt]

theorem bv64_ule_eq_not_u64Lt (a b : BitVec 64) : a.ule b = !(u64Lt b a) := by
  rw [BitVec.ule_eq_not_ult, bv64_ult_eq_u64Lt]

theorem bv64_cswap_max (a b : BitVec 64) :
    (if b.ult a = true then a else b) = (cswap2 u64Lt a b).2 := by
  rw [bv64_ult_eq_u64Lt]; dsimp [cswap2]; cases u64Lt b a <;> rfl

theorem bv64_cswap_min (a b : BitVec 64) :
    (if a.ult b = true then a else b) = (cswap2 u64Lt a b).1 := by
  rw [bv64_ult_eq_u64Lt]; dsimp [cswap2]
  by_cases h1 : a < b
  · have hlt : u64Lt a b = true := (u64Lt_eq_true_iff_lt a b).mpr h1
    have hgt : u64Lt b a = false := (u64Lt_eq_false_iff_le a b).mpr (BitVec.le_of_lt h1)
    simp [hlt, hgt]
  · by_cases h2 : b < a
    · have hlt : u64Lt a b = false := by
        rw [u64Lt_eq_false_iff_le]; exact BitVec.le_of_lt h2
      have hgt : u64Lt b a = true := (u64Lt_eq_true_iff_lt b a).mpr h2
      simp [hlt, hgt]
    · have heq : a = b := by
        have h1' : ¬ a.toNat < b.toNat := fun h => h1 (BitVec.lt_def.mpr h)
        have h2' : ¬ b.toNat < a.toNat := fun h => h2 (BitVec.lt_def.mpr h)
        exact BitVec.eq_of_toNat_eq (by omega)
      subst heq
      simp

theorem bv64_cswap_min' (a b : BitVec 64) :
    (if b.ult a = true then b else a) = (cswap2 u64Lt a b).1 := by
  rw [bv64_ult_eq_u64Lt]; dsimp [cswap2]; cases u64Lt b a <;> rfl

theorem bv64_cswap_max' (a b : BitVec 64) :
    (if a.ult b = true then b else a) = (cswap2 u64Lt a b).2 := by
  rw [bv64_ult_eq_u64Lt]; dsimp [cswap2]
  by_cases h1 : a < b
  · have hlt : u64Lt a b = true := (u64Lt_eq_true_iff_lt a b).mpr h1
    have hgt : u64Lt b a = false := (u64Lt_eq_false_iff_le a b).mpr (BitVec.le_of_lt h1)
    simp [hlt, hgt]
  · by_cases h2 : b < a
    · have hlt : u64Lt a b = false := by
        rw [u64Lt_eq_false_iff_le]; exact BitVec.le_of_lt h2
      have hgt : u64Lt b a = true := (u64Lt_eq_true_iff_lt b a).mpr h2
      simp [hlt, hgt]
    · have heq : a = b := by
        have h1' : ¬ a.toNat < b.toNat := fun h => h1 (BitVec.lt_def.mpr h)
        have h2' : ¬ b.toNat < a.toNat := fun h => h2 (BitVec.lt_def.mpr h)
        exact BitVec.eq_of_toNat_eq (by omega)
      subst heq
      simp

theorem cswap2_comm_fst (a b : BitVec 64) :
    (cswap2 u64Lt b a).1 = (cswap2 u64Lt a b).1 := by
  have h1 := bv64_cswap_min a b
  have h2 := bv64_cswap_min' b a
  exact (h1.symm.trans h2).symm

theorem cswap2_comm_snd (a b : BitVec 64) :
    (cswap2 u64Lt b a).2 = (cswap2 u64Lt a b).2 := by
  have h1 := bv64_cswap_max a b
  have h2 := bv64_cswap_max' b a
  exact (h1.symm.trans h2).symm

/-! ## 5. Conditional-Swap Array Permutation Helpers -/

/-- Conditional swap of two elements `i, j` in `xs` via `cswap2 u64Lt`. -/
@[expose] def cswapAt (xs : List (BitVec 64)) (i j : Nat) : List (BitVec 64) :=
  if h : i < xs.length ∧ j < xs.length then
    let p := cswap2 u64Lt (xs[i]'h.1) (xs[j]'h.2)
    (xs.set i p.1).set j p.2
  else xs

theorem cswapAt_length (xs : List (BitVec 64)) (i j : Nat) :
    (cswapAt xs i j).length = xs.length := by
  dsimp [cswapAt]; split <;> simp

theorem cswapAt_perm (xs : List (BitVec 64)) (i j : Nat) :
    (cswapAt xs i j).Perm xs := by
  dsimp [cswapAt]
  split
  · next h =>
    dsimp [cswap2]
    cases u64Lt (xs[j]'h.2) (xs[i]'h.1)
    · simp only [Bool.false_eq_true, ite_false, List.set_getElem_self]
      exact List.Perm.refl _
    · simp only [ite_true]
      rw [← listSwap_eq_set_set xs h.1 h.2]
      exact listSwap_perm xs i j
  · exact List.Perm.refl _

private theorem list_count_set_eq (l : List (BitVec 64)) (idx : Nat) (hidx : idx < l.length)
    (v a : BitVec 64) :
    (l.set idx v).count a + (if l[idx]'hidx == a then 1 else 0) =
      l.count a + (if v == a then 1 else 0) := by
  have hdecomp := congrArg (List.count a) (u64List_decompose l idx hidx)
  have hset := congrArg (List.count a) (u64List_set_decompose l idx v hidx)
  simp only [List.count_append, List.count_singleton] at hdecomp hset
  omega

/-- General 3-element permutation on 3 distinct indices `(i, j, k)`: writing any permutation
    `[x', y', z']` of `[xs[i], xs[j], xs[k]]` to `(i, j, k)` yields a permutation of `xs`. -/
theorem set3_perm_of_perm3 {xs : List (BitVec 64)} {i j k : Nat}
    {x' y' z' : BitVec 64}
    (hi : i < xs.length) (hj : j < xs.length) (hk : k < xs.length)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hp : [x', y', z'].Perm [xs[i]'hi, xs[j]'hj, xs[k]'hk]) :
    (((xs.set i x').set j y').set k z').Perm xs := by
  rw [List.perm_iff_count]
  intro a
  have hL1 := list_count_set_eq ((xs.set i x').set j y') k (by simp; exact hk) z' a
  have hL2 := list_count_set_eq (xs.set i x') j (by simp; exact hj) y' a
  have hL3 := list_count_set_eq xs i hi x' a
  have hgk : (((xs.set i x').set j y')[k]'(by simp; exact hk)) = xs[k]'hk := by
    rw [List.getElem_set_ne hjk, List.getElem_set_ne hik]
  have hgj : ((xs.set i x')[j]'(by simp; exact hj)) = xs[j]'hj := by
    rw [List.getElem_set_ne hij]
  rw [hgk] at hL1; rw [hgj] at hL2
  have hpCount := (List.perm_iff_count.mp hp) a
  simp only [List.count_cons, List.count_nil] at hpCount
  omega

/-- General 2-element permutation on 2 distinct indices `(i, j)`. -/
theorem set2_perm_of_perm2 {xs : List (BitVec 64)} {i j : Nat}
    {x' y' : BitVec 64}
    (hi : i < xs.length) (hj : j < xs.length) (hij : i ≠ j)
    (hp : [x', y'].Perm [xs[i]'hi, xs[j]'hj]) :
    ((xs.set i x').set j y').Perm xs := by
  rw [List.perm_iff_count]
  intro a
  have h1 := list_count_set_eq (xs.set i x') j (by simp; exact hj) y' a
  have h2 := list_count_set_eq xs i hi x' a
  have hgj : ((xs.set i x')[j]'(by simp; exact hj)) = xs[j]'hj := by
    rw [List.getElem_set_ne hij]
  rw [hgj] at h1
  have hpCount := (List.perm_iff_count.mp hp) a
  simp only [List.count_cons, List.count_nil] at hpCount
  omega

end VerifiedLibraries.Libcxx.SortU64

end
