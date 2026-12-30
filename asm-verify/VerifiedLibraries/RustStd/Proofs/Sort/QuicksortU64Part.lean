/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortDefs
public import VerifiedLibraries.RustStd.Generated.Sort.QuicksortU64Decomp
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.Pure.IpnsortPure
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortV5Helpers

/-!
# ProofLib V5 Partition Sub-CFG Proofs for `quicksort::<u64/usize>`

Proves the `choose_pivot` (`B25..B27`), dispatch (`B28..B29`), `equal_ancestor_partition`
(`B30..B34`, `B47..B50`), and `normal_partition` (`B35..B45`) sub-CFG of `quicksortU64_l2`
in ProofLib V5 Tier 0 `MidProg` (`progArchN`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open AtomSep
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Generated.Sort.QuicksortU64Decomp

/-! ## 1. Private Memory, BitVec, & List Helpers -/

private theorem ptsTo_u64List_ptr_va_bound (ptr : BitVec 64) (dq : Dfrac)
    (xs : List (BitVec 64)) (hne : 0 < xs.length) :
    ptsTo ptr dq (u64ListBytes xs) ⊢ ⌜ptr.toNat + 8 * xs.length ≤ 2 ^ 48⌝ := by
  have hbsNe : u64ListBytes xs ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    rw [u64ListBytes_length] at hlen
    simp at hlen
    omega
  have h := AtomSep.ptsTo_va_bound (addr := ptr) (dq := dq) (bs := u64ListBytes xs) hbsNe
  rw [u64ListBytes_length] at h
  exact h

private theorem wpOps_load_u64List
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {d : Nat}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {xs : List (BitVec 64)} {i : Nat} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length)
    (hCont : (ptsTo base dq (u64ListBytes xs) ∗ F) ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
        rest (.int .w64 xs[i] :: env) k) :
    (ptsTo base dq (u64ListBytes xs) ∗ F) ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
        (.load .w64 addrVar :: rest) env k := by
  have hBound : 8 * i + MemW.w64.bytes ≤ (u64ListBytes xs).length := by
    rw [u64ListBytes_length]; change 8 * i + 8 ≤ 8 * xs.length; omega
  have hDec : Val.decodeLE .w64 (((u64ListBytes xs).drop (8 * i)).take MemW.w64.bytes) =
      .int .w64 xs[i] := by
    change Val.decodeLE .w64 (((u64ListBytes xs).drop (8 * i)).take 8) = .int .w64 xs[i]
    rw [u64ListBytes_drop_take_eight xs hi, val_decodeLE_w64_leBytes64]
  have hStep := wpOps_load_slice_erased
    (A := progArchN arm64V4Arch .erased P ext cfg onExit d) (envCtx := ext) (cfg := cfg)
    (ab := ab) (onExit := onExit) (w := .w64) (addrVar := addrVar) (rest := rest)
    (env := env) (k := k) (base := base) (dq := dq) (bs := u64ListBytes xs)
    (off := 8 * i) (F := F) hAddr hBound
  rw [hDec] at hStep
  exact hStep hCont

private theorem wpOps_store_u64List
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {d : Nat}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat} {v : BitVec 64} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (8 * i))
    (hVal : envGet env valVar = .int .w64 v)
    (hi : i < xs.length) (hBound : 8 * xs.length ≤ 2 ^ 64)
    (hCont : (ptsTo base .full (u64ListBytes (xs.set i v)) ∗ F) ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
        rest env k) :
    (ptsTo base .full (u64ListBytes xs) ∗ F) ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
        (.store .w64 addrVar valVar :: rest) env k := by
  have hSplit1 := u64Array_split3 base .full xs i hi hBound
  have hLenSet : (xs.set i v).length = xs.length := List.length_set ..
  have hSplit2 := u64Array_split3 base .full (xs.set i v) i (by rw [hLenSet]; exact hi)
    (by rw [hLenSet]; exact hBound)
  have hTake : (xs.set i v).take i = xs.take i := by
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    have hji : j < i := by simp only [List.length_take] at hj2; omega
    simp only [List.getElem_take, List.getElem_set_ne (by omega : i ≠ j)]
  have hDrop : (xs.set i v).drop (i + 1) = xs.drop (i + 1) := by
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.getElem_drop, List.getElem_set_ne (by omega : i ≠ i + 1 + j)]
  have hElem : (xs.set i v)[i]'(by rw [hLenSet]; exact hi) = v := List.getElem_set_self ..
  rw [hTake, hDrop, hElem] at hSplit2
  have hPull : ptsTo base .full (u64ListBytes xs) ∗ F =
      ptsTo (base + BitVec.ofNat 64 (8 * i)) .full (Arm64.leBytes64 xs[i]) ∗
      (ptsTo base .full (u64ListBytes (xs.take i)) ∗
       ptsTo (base + BitVec.ofNat 64 (8 * (i + 1))) .full (u64ListBytes (xs.drop (i + 1))) ∗ F) := by
    rw [hSplit1]; sep_perm
  have hRejoin :
      ptsTo (base + BitVec.ofNat 64 (8 * i)) .full (Val.encodeLE .w64 (.int .w64 v)) ∗
      (ptsTo base .full (u64ListBytes (xs.take i)) ∗
       ptsTo (base + BitVec.ofNat 64 (8 * (i + 1))) .full (u64ListBytes (xs.drop (i + 1))) ∗ F) =
      ptsTo base .full (u64ListBytes (xs.set i v)) ∗ F := by
    rw [val_encodeLE_w64, hSplit2]; sep_perm
  have hStep := wpOps_store_full_pulled_erased
    (A := progArchN arm64V4Arch .erased P ext cfg onExit d) (envCtx := ext) (cfg := cfg)
    (ab := ab) (onExit := onExit) (w := .w64) (addrVar := addrVar) (valVar := valVar)
    (rest := rest) (env := env) (k := k)
    (P := ptsTo base .full (u64ListBytes xs) ∗ F)
    (F := ptsTo base .full (u64ListBytes (xs.take i)) ∗
      ptsTo (base + BitVec.ofNat 64 (8 * (i + 1))) .full (u64ListBytes (xs.drop (i + 1))) ∗ F)
    (a := base + BitVec.ofNat 64 (8 * i)) (oldBs := Arm64.leBytes64 xs[i]) (v := .int .w64 v)
  refine hStep hPull hAddr hVal (by simp [Arm64.leBytes64, MemW.bytes]) ?_
  change (ptsTo (base + BitVec.ofNat 64 (8 * i)) .full (Val.encodeLE .w64 (.int .w64 v)) ∗
    (ptsTo base .full (u64ListBytes (xs.take i)) ∗
     ptsTo (base + BitVec.ofNat 64 (8 * (i + 1))) .full (u64ListBytes (xs.drop (i + 1))) ∗ F)) ⊢ _
  rw [hRejoin]
  exact hCont

private theorem wpOps_load_u64_exact
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {d : Nat}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {p : BitVec 64} {dq : Dfrac} {v : BitVec 64} {Pre F : SepProp}
    (hPull : Pre = ptsTo p dq (Arm64.leBytes64 v) ∗ F)
    (hAddr : (envGet env addrVar).as64 = p)
    (hCont : Pre ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
        rest (.int .w64 v :: env) k) :
    Pre ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
        (.load .w64 addrVar :: rest) env k := by
  have hStep := wpOps_load_ptsTo_pulled_erased
    (A := progArchN arm64V4Arch .erased P ext cfg onExit d) (envCtx := ext) (cfg := cfg)
    (ab := ab) (onExit := onExit) (w := .w64) (addrVar := addrVar) (rest := rest)
    (env := env) (k := k) (P := Pre) (F := F) (a := p) (dq := dq) (bs := Arm64.leBytes64 v)
  refine hStep hPull hAddr (by simp [Arm64.leBytes64, MemW.bytes]) ?_
  rw [val_decodeLE_w64_leBytes64]
  exact hCont

private theorem set_set_eq_listSwap {α : Type} (xs : List α) {i : Nat}
    (h0 : 0 < xs.length) (hi : i < xs.length) :
    (xs.set 0 xs[i]).set i xs[0] = Pure.listSwap xs 0 i := by
  apply List.ext_getElem (by simp [Pure.listSwap_length])
  intro k hk1 hk2
  have hk : k < xs.length := by simpa using hk1
  rw [Pure.listSwap_getElem xs h0 hi hk]
  by_cases hki : k = i
  · subst hki; simp
  · rw [List.getElem_set_ne (Ne.symm hki)]
    by_cases hk0 : k = 0
    · subst hk0; simp [hki]
    · rw [List.getElem_set_ne (Ne.symm hk0)]; simp [hki, hk0]

private theorem bv64_add_ofNat_toNat {ptr : BitVec 64} {a : Nat}
    (h : ptr.toNat + a < 2 ^ 64) :
    (ptr + BitVec.ofNat 64 a).toNat = ptr.toNat + a := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have ha : a % 2 ^ 64 = a := Nat.mod_eq_of_lt (by omega)
  rw [ha, Nat.mod_eq_of_lt h]

private theorem bv64_add_ofNat_lt_iff {ptr : BitVec 64} {a b : Nat}
    (ha : ptr.toNat + a < 2 ^ 64) (hb : ptr.toNat + b < 2 ^ 64) :
    (ptr + BitVec.ofNat 64 a < ptr + BitVec.ofNat 64 b) ↔ a < b := by
  rw [BitVec.lt_def, bv64_add_ofNat_toNat ha, bv64_add_ofNat_toNat hb]
  omega

private theorem bv64_add_ofNat_eq_iff {ptr : BitVec 64} {a b : Nat}
    (ha : ptr.toNat + a < 2 ^ 64) (hb : ptr.toNat + b < 2 ^ 64) :
    (ptr + BitVec.ofNat 64 a = ptr + BitVec.ofNat 64 b) ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    rw [bv64_add_ofNat_toNat ha, bv64_add_ofNat_toNat hb] at h1
    omega
  · intro h; subst h; rfl

private theorem bv64_add_ofNat_add (ptr : BitVec 64) (a b : Nat) :
    ptr + BitVec.ofNat 64 a + BitVec.ofNat 64 b = ptr + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv64_add8 (ptr : BitVec 64) (r : Nat) :
    ptr + BitVec.ofNat 64 (8 * r) + 8#64 = ptr + BitVec.ofNat 64 (8 * (r + 1)) := by
  have h8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
  rw [h8, bv64_add_ofNat_add]
  have hEq : 8 * r + 8 = 8 * (r + 1) := by omega
  rw [hEq]

private theorem bv64_add16 (ptr : BitVec 64) (r : Nat) :
    ptr + BitVec.ofNat 64 (8 * r) + 16#64 = ptr + BitVec.ofNat 64 (8 * (r + 2)) := by
  have h16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
  rw [h16, bv64_add_ofNat_add]
  have hEq : 8 * r + 16 = 8 * (r + 2) := by omega
  rw [hEq]

private theorem bv64_add_neg8 (ptr : BitVec 64) {k : Nat} (hk : 1 ≤ k) :
    ptr + BitVec.ofNat 64 (8 * k) + 0xfffffffffffffff8#64 = ptr + BitVec.ofNat 64 (8 * (k - 1)) := by
  have hk8 : 8 * k = 8 * (k - 1) + 8 := by omega
  rw [hk8, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc]
  have h8 : (BitVec.ofNat 64 8 + 0xfffffffffffffff8#64 : BitVec 64) = 0#64 := by decide
  rw [h8, BitVec.add_zero]

private theorem bv64_add_sub8 (ptr : BitVec 64) {k : Nat} (hk : 1 ≤ k) :
    ptr + BitVec.ofNat 64 (8 * k) - 8#64 = ptr + BitVec.ofNat 64 (8 * (k - 1)) := by
  have hneg : (-8#64 : BitVec 64) = 0xfffffffffffffff8#64 := by decide
  rw [BitVec.sub_eq_add_neg, hneg]
  exact bv64_add_neg8 ptr hk

private theorem bv64_add_not_mid {len mid : Nat} (hmid : mid < len) (hlen : len < 2 ^ 64) :
    BitVec.ofNat 64 len + ~~~BitVec.ofNat 64 mid = BitVec.ofNat 64 (len - (mid + 1)) := by
  have hnot1 : (~~~BitVec.ofNat 64 mid : BitVec 64) + BitVec.ofNat 64 mid = 0xffffffffffffffff#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat]
    have hmod : mid % 2 ^ 64 = mid := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hsum : 2 ^ 64 - 1 - mid + mid = 2 ^ 64 - 1 := by omega
    rw [hsum]
    decide
  have hnot : (~~~BitVec.ofNat 64 mid : BitVec 64) + BitVec.ofNat 64 (mid + 1) = 0#64 := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, hnot1]; decide
  have hlenBv : BitVec.ofNat 64 len =
      BitVec.ofNat 64 (len - (mid + 1)) + BitVec.ofNat 64 (mid + 1) := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [hlenBv, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (mid + 1)), hnot, BitVec.add_zero]

private theorem bv64_cinc_le (piv elem : BitVec 64) (lt : Nat) :
    (if piv.ult elem = true then BitVec.ofNat 64 lt else BitVec.ofNat 64 lt + 1#64) =
      BitVec.ofNat 64 (lt + if decide (elem.toNat ≤ piv.toNat) then 1 else 0) := by
  by_cases h : elem.toNat ≤ piv.toNat
  · have hult : piv.ult elem = false := by
      cases hEq : piv.ult elem
      · rfl
      · have hlt := BitVec.lt_def.mp (BitVec.ult_iff_lt.mp hEq); omega
    simp [h, hult, BitVec.ofNat_add]
  · have hult : piv.ult elem = true := BitVec.ult_iff_lt.mpr (BitVec.lt_def.mpr (by omega))
    simp [h, hult]

private theorem bv64_cinc_lt (piv elem : BitVec 64) (lt : Nat) :
    (if piv.ule elem = true then BitVec.ofNat 64 lt else BitVec.ofNat 64 lt + 1#64) =
      BitVec.ofNat 64 (lt + if decide (elem.toNat < piv.toNat) then 1 else 0) := by
  by_cases h : elem.toNat < piv.toNat
  · have hule : piv.ule elem = false := by
      cases hEq : piv.ule elem
      · rfl
      · have hle := BitVec.le_def.mp (BitVec.ule_iff_le.mp hEq); omega
    simp [h, hule, BitVec.ofNat_add]
  · have hule : piv.ule elem = true := BitVec.ule_iff_le.mpr (BitVec.le_def.mpr (by omega))
    simp [h, hule]

private theorem bv64_ptr_sub_base (ptr : BitVec 64) (off : Nat) :
    (ptr + BitVec.ofNat 64 off) - ptr = BitVec.ofNat 64 off := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

private theorem bv64_sub_ofNat {a b : Nat} (hba : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have haEq : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [haEq, BitVec.add_sub_cancel]

private theorem bv64_ptr_plus8_plus_shl3 (ptr : BitVec 64) {lt : Nat} (hlt : 8 * lt < 2 ^ 64) :
    ptr + 8#64 + (BitVec.ofNat 64 lt <<< 3) = ptr + BitVec.ofNat 64 (8 * (1 + lt)) := by
  rw [bv64_ofNat_shl3 hlt]
  have h8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
  rw [h8, bv64_add_ofNat_add]
  congr 2; omega

private theorem sep_unpack_exists_pure {α : Sort _} {φ : α → Prop} {P : α → SepProp} {Q : SepProp}
    (h : ∀ a, φ a → P a ⊢ Q) : (∃ₛ a, ⌜φ a⌝ ∗ P a) ⊢ Q := by
  ipm enter as ⟨a, [pure hφ, hP]⟩
  ipm goal apply by h a hφ
  ipm frame!

private theorem sep_pack_exists_pure {α : Sort _} {φ : α → Prop} {P : α → SepProp} {Q : SepProp}
    (a : α) (hφ : φ a) (h : (∃ₛ x, ⌜φ x⌝ ∗ P x) ⊢ Q) : P a ⊢ Q := by
  ipm enter as hP
  ipm goal apply by h
  ipm goal exists a
  ipm goal split left []
  · ipm goal pure; exact hφ
  · ipm frame!

private theorem ptsTo_u64List_extract_va {ptr : BitVec 64} {dq : Dfrac} {xs : List (BitVec 64)}
    {F Q : SepProp} (hne : 0 < xs.length)
    (h : ptr.toNat + 8 * xs.length ≤ 2 ^ 48 → (ptsTo ptr dq (u64ListBytes xs) ∗ F) ⊢ Q) :
    (ptsTo ptr dq (u64ListBytes xs) ∗ F) ⊢ Q := by
  ipm enter as [hPts, hF]
  ipm have pure hVa borrowing hPts by ptsTo_u64List_ptr_va_bound ptr dq xs hne
  ipm goal apply by h hVa
  ipm frame!

/-! ## 2. Pivot Selection (`B25 → B28`) -/

/-- `choose_pivot` (`B25`, offset `0x4c0`): given `33 ≤ xs.length < 2 ^ 60` and a `median3_rec`
    spec for `len ≥ 64`, reaches `B28` (`0x51c`) with `x0 = ptr + 8 * pivIdx` (`pivIdx < xs.length`)
    and the slice completely unmodified. -/
public theorem quicksortU64_choose_pivot_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {d : Nat}
    {ptr isLess x22 x23 : BitVec 64} {xs : List (BitVec 64)} {F : SepProp}
    (hLen : 33 ≤ xs.length) (hLenBound : xs.length < 2 ^ 60)
    (hMed3 : 64 ≤ xs.length →
      ptsTo ptr .full (u64ListBytes xs) ⊢
        wpProgCallN arm64V4Arch .erased P ext cfg onExit d 1 21
          [.int .w64 ptr,
           .int .w64 (ptr + BitVec.ofNat 64 (8 * (4 * (xs.length / 8)))),
           .int .w64 (ptr + BitVec.ofNat 64 (8 * (7 * (xs.length / 8)))),
           .int .w64 (BitVec.ofNat 64 (xs.length / 8))]
          (fun rets =>
            ∃ₛ pivIdx : Nat,
              ⌜pivIdx < xs.length ∧ rets = [.int .w64 (ptr + BitVec.ofNat 64 (8 * pivIdx))]⌝ ∗
              ptsTo ptr .full (u64ListBytes xs)))
    (hCont : ∀ pivIdx : Nat, pivIdx < xs.length →
      (ptsTo ptr .full (u64ListBytes xs) ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          quicksortU64_l2 ab post tailPost onExit 28
          [.int .w64 (ptr + BitVec.ofNat 64 (8 * pivIdx)),
           .int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length),
           .int .w64 isLess, .int .w64 x22, .int .w64 x23, .int .w64 0x38#64]) :
    (ptsTo ptr .full (u64ListBytes xs) ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU64_l2 ab post tailPost onExit 25
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length),
         .int .w64 isLess, .int .w64 x22, .int .w64 x23, .int .w64 0x38#64] := by
  have hShift3 : BitVec.ofNat 64 xs.length >>> 3 = BitVec.ofNat 64 (xs.length / 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : xs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : xs.length / 8 < 2 ^ 64)]
    exact Nat.shiftRight_eq_div_pow xs.length 3
  have hMul56 : BitVec.ofNat 64 (xs.length / 8) * 0x38#64 =
      BitVec.ofNat 64 (8 * (7 * (xs.length / 8))) := by
    have h56 : (0x38#64 : BitVec 64) = BitVec.ofNat 64 56 := rfl
    rw [h56, ← BitVec.ofNat_mul]
    congr 1; omega
  have hShl5 : BitVec.ofNat 64 (xs.length / 8) <<< 5 =
      BitVec.ofNat 64 (8 * (4 * (xs.length / 8))) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : xs.length / 8 < 2 ^ 64), Nat.shiftLeft_eq]
    congr 1; omega
  prog_steps_block
  split
  · next hCond =>
    -- Branch `len ≥ 64`: B27 calls `median3_rec`
    have hGe64 : 64 ≤ xs.length := by
      have h1 : (0x40#64 : BitVec 64).toNat = 64 := by decide
      have h2 : (BitVec.ofNat 64 xs.length).toNat = xs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have h3 := BitVec.le_def.mp (BitVec.ule_iff_le.mp hCond)
      omega
    prog_steps_block
    rw [hShift3, hMul56, hShl5]
    refine wpProgOps_call_depth_lemma
      (P_callee := ptsTo ptr .full (u64ListBytes xs))
      (Q_callee := fun rets =>
        ∃ₛ pivIdx : Nat,
          ⌜pivIdx < xs.length ∧ rets = [.int .w64 (ptr + BitVec.ofNat 64 (8 * pivIdx))]⌝ ∗
          ptsTo ptr .full (u64ListBytes xs))
      (F := F) (hSpec := ?_) (hPre := arm64V4Arch.logic.entails_refl _) (hCont := ?_)
    · simpa [envGetList, envGet] using hMed3 hGe64
    · intro rets
      change ((∃ₛ pivIdx : Nat,
        ⌜pivIdx < xs.length ∧ rets = [.int .w64 (ptr + BitVec.ofNat 64 (8 * pivIdx))]⌝ ∗
        ptsTo ptr .full (u64ListBytes xs)) ∗ F) ⊢ _
      ipm enter as [⟨pivIdx, [pure hPure, hPts]⟩, hF]
      rcases hPure with ⟨hPivLt, hRets⟩
      subst hRets
      v5_ipm_do (dsimp only [wpOps]; prog_term)
      ipm goal apply by hCont pivIdx hPivLt
      ipm frame!
  · -- Branch `33 ≤ len < 64`: B26 inline median-of-3
    prog_enter
    have hi0 : 0 < xs.length := by omega
    have hiB : 4 * (xs.length / 8) < xs.length := by omega
    have hiC : 7 * (xs.length / 8) < xs.length := by omega
    refine wpOps_load_u64List (i := 0) (by simp [envGet]) hi0 ?_
    refine wpOps_load_u64List (i := 4 * (xs.length / 8))
      (by simp [envGet, hShift3, hShl5]) hiB ?_
    refine wpOps_load_u64List (i := 7 * (xs.length / 8))
      (by simp [envGet, hShift3, hMul56]) hiC ?_
    prog_pure_n 20
    dsimp only [wpOps]
    prog_term
    rw [hShift3, hMul56, hShl5]
    have hPick : ∀ {c1 c2 : Prop} [Decidable c1] [Decidable c2]
        (Q : BitVec 64 → Prop),
        Q ptr →
        Q (ptr + BitVec.ofNat 64 (8 * (7 * (xs.length / 8)))) →
        Q (ptr + BitVec.ofNat 64 (8 * (4 * (xs.length / 8)))) →
        Q (if c1 then ptr else if c2 then ptr + BitVec.ofNat 64 (8 * (7 * (xs.length / 8)))
           else ptr + BitVec.ofNat 64 (8 * (4 * (xs.length / 8)))) := by
      intro c1 c2 _ _ Q h1 h2 h3
      split
      · exact h1
      · split
        · exact h2
        · exact h3
    refine hPick (fun x0 => (ptsTo ptr .full (u64ListBytes xs) ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          quicksortU64_l2 ab post tailPost onExit 28
          [.int .w64 x0, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length),
           .int .w64 isLess, .int .w64 x22, .int .w64 x23, .int .w64 0x38#64]) ?_ ?_ ?_
    · simpa using hCont 0 hi0
    · exact hCont (7 * (xs.length / 8)) hiC
    · exact hCont (4 * (xs.length / 8)) hiB

/-! ## 3. Equal-Ancestor Partition (`B30 → B23`) -/

private theorem quicksortU64_eq_anc_finish_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {d : Nat}
    {ptr isLess lim' : BitVec 64} {xs0 cur : List (BitVec 64)} {piv gapVal : BitVec 64}
    {lt : Nat} {F : SepProp}
    (hLen : 2 ≤ xs0.length) (hVa : ptr.toNat + 8 * xs0.length ≤ 2 ^ 48)
    (hPivMin : ∀ x ∈ xs0, piv.toNat ≤ x.toNat)
    (hInv : Pure.LomutoCyclicInv (fun x : BitVec 64 => decide (x.toNat ≤ piv.toNat))
      xs0 cur piv gapVal lt cur.length)
    (hLoop : ∀ (ys : List (BitVec 64)) (splitIdx : Nat),
      ys.Perm xs0 →
      1 ≤ splitIdx → splitIdx ≤ xs0.length →
      (∀ x ∈ ys.take splitIdx, x = piv) →
      (∀ x ∈ ys.drop splitIdx, piv.toNat < x.toNat) →
      (ptsTo ptr .full (u64ListBytes ys) ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          quicksortU64_l2 ab post tailPost onExit 23
          [.int .w64 (ptr + BitVec.ofNat 64 (8 * splitIdx)),
           .int .w64 (BitVec.ofNat 64 (xs0.length - splitIdx)),
           .int .w64 isLess, .int .w64 lim', .int .w64 0#64, .int .w64 0x38#64]) :
    (ptsTo ptr .full (u64ListBytes cur) ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU64_l2 ab post tailPost onExit 49
        [.int .w64 (ptr + 8#64), .int .w64 gapVal, .int .w64 piv,
         .int .w64 (BitVec.ofNat 64 lt), .int .w64 (ptr + BitVec.ofNat 64 (8 * (xs0.length - 1))),
         .int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs0.length),
         .int .w64 isLess, .int .w64 lim', .int .w64 0x38#64] := by
  have hCurLen : cur.length = xs0.length := hInv.1
  have hLtLe : lt + 2 ≤ cur.length := hInv.2.2.2.1
  have hBound : 8 * cur.length ≤ 2 ^ 64 := by omega
  have h1lt : 1 + lt < cur.length := by omega
  have hLast : xs0.length - 1 < cur.length := by omega
  -- Enter B49
  prog_enter
  prog_pure_n 3
  refine wpOps_load_u64List (i := 1 + lt)
    (by simp [envGet, bv64_ptr_plus8_plus_shl3 ptr (by omega : 8 * lt < 2 ^ 64)]) h1lt ?_
  prog_pure_n 5
  refine wpOps_store_u64List (i := xs0.length - 1) (v := cur[1 + lt])
    (by simp [envGet]) (by simp [envGet]) hLast hBound ?_
  prog_pure_n 3
  have h1lt' : 1 + lt < (cur.set (xs0.length - 1) cur[1 + lt]).length := by simp; omega
  have hBound' : 8 * (cur.set (xs0.length - 1) cur[1 + lt]).length ≤ 2 ^ 64 := by simp; omega
  refine wpOps_store_u64List (i := 1 + lt) (v := gapVal)
    (by simp [envGet, bv64_ptr_plus8_plus_shl3 ptr (by omega : 8 * lt < 2 ^ 64)])
    (by simp [envGet]) h1lt' hBound' ?_
  dsimp only [wpOps]
  prog_term
  -- Finish lemma gives `mid < cur.length` and partitioned `ys`
  have hFin := Pure.lomutoCyclic_finish_swap (fun x : BitVec 64 => decide (x.toNat ≤ piv.toNat)) hInv
  let xs1 := (cur.set (cur.length - 1) cur[1 + lt]).set (1 + lt) gapVal
  let mid := lt + if decide (gapVal.toNat ≤ piv.toNat) then 1 else 0
  let ys := Pure.listSwap xs1 0 mid
  have hMidLt : mid < xs0.length := by rw [← hCurLen]; exact hFin.1
  have hCinc : (if piv.ult gapVal = true then BitVec.ofNat 64 lt else BitVec.ofNat 64 lt + 1#64) =
      BitVec.ofNat 64 mid := bv64_cinc_le piv gapVal lt
  rw [hCinc]
  have hNotGe : ¬ ((BitVec.ofNat 64 xs0.length).ule (BitVec.ofNat 64 mid) = true) := by
    intro hGe
    have h1 := BitVec.le_def.mp (BitVec.ule_iff_le.mp hGe)
    simp only [BitVec.toNat_ofNat] at h1
    rw [Nat.mod_eq_of_lt (by omega : xs0.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : mid < 2 ^ 64)] at h1
    omega
  split
  · next hGe => exact absurd hGe hNotGe
  · -- Enter B50: swap xs1[0] ↔ xs1[mid], update ptr/len/anc, jump to B23
    have hXs1Eq : (cur.set (xs0.length - 1) cur[1 + lt]).set (1 + lt) gapVal = xs1 := by
      simp only [xs1, hCurLen]
    rw [hXs1Eq]
    have hXs1Len : xs1.length = xs0.length := by simp [xs1, hCurLen]
    have hXs1Bound : 8 * xs1.length ≤ 2 ^ 64 := by omega
    have hMidLt1 : mid < xs1.length := by omega
    have h0Lt1 : 0 < xs1.length := by omega
    prog_enter
    prog_pure_n 3
    refine wpOps_load_u64List (i := mid)
      (by simp [envGet, bv64_ofNat_shl3 (by omega : 8 * mid < 2 ^ 64)]) hMidLt1 ?_
    refine wpOps_load_u64List (i := 0) (by simp [envGet]) h0Lt1 ?_
    prog_pure_n 4
    refine wpOps_store_u64List (i := 0) (v := xs1[mid])
      (by simp [envGet]) (by simp [envGet]) h0Lt1 hXs1Bound ?_
    prog_pure_n 3
    have hMidLt2 : mid < (xs1.set 0 xs1[mid]).length := by simp; omega
    have hBound2 : 8 * (xs1.set 0 xs1[mid]).length ≤ 2 ^ 64 := by simp; omega
    refine wpOps_store_u64List (i := mid) (v := xs1[0])
      (by simp [envGet, bv64_ofNat_shl3 (by omega : 8 * mid < 2 ^ 64)])
      (by simp [envGet]) hMidLt2 hBound2 ?_
    prog_pure_n 3
    dsimp only [wpOps]
    prog_term
    have hSwapEq : (xs1.set 0 xs1[mid]).set mid xs1[0] = ys :=
      set_set_eq_listSwap xs1 h0Lt1 hMidLt1
    rw [hSwapEq]
    have hSplitAdd : BitVec.ofNat 64 mid + 1#64 = BitVec.ofNat 64 (mid + 1) := by
      rw [← BitVec.ofNat_add]
    have hSplitShl : (BitVec.ofNat 64 mid + 1#64) <<< 3 = BitVec.ofNat 64 (8 * (mid + 1)) := by
      rw [hSplitAdd, bv64_ofNat_shl3 (by omega : 8 * (mid + 1) < 2 ^ 64)]
    have hSubLen : BitVec.ofNat 64 xs0.length - (BitVec.ofNat 64 mid + 1#64) =
        BitVec.ofNat 64 (xs0.length - (mid + 1)) := by
      rw [hSplitAdd, bv64_sub_ofNat (by omega)]
    rw [hSplitShl, hSubLen]
    rcases hFin with ⟨_, hYsLen, hYsPerm, hYsMid, hLtPred, hGtPred⟩
    refine hLoop ys (mid + 1) hYsPerm (by omega) (by omega) ?_ ?_
    · intro x hx
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨i, hi, rfl⟩
      simp only [List.getElem_take]
      have hiLen : i < ys.length := by simp only [List.length_take] at hi; omega
      have hiLe : i ≤ mid := by simp only [List.length_take] at hi; omega
      have hGePiv : piv.toNat ≤ ys[i].toNat := hPivMin ys[i] (hYsPerm.mem_iff.mp (List.getElem_mem hiLen))
      by_cases hEqMid : i = mid
      · subst hEqMid; exact hYsMid
      · have hLePiv : ys[i].toNat ≤ piv.toNat := by
          have hp := hLtPred i hiLen (by omega)
          exact of_decide_eq_true hp
        exact BitVec.eq_of_toNat_eq (by omega)
    · intro x hx
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨j, hj, rfl⟩
      simp only [List.getElem_drop]
      have hjLen : mid + 1 + j < ys.length := by simp only [List.length_drop] at hj; omega
      have hp := hGtPred (mid + 1 + j) hjLen (by omega)
      simp only [decide_eq_false_iff_not, Nat.not_le] at hp
      exact hp

private theorem quicksortU64_eq_anc_loop_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {d : Nat}
    {ptr isLess lim' : BitVec 64} {xs0 : List (BitVec 64)} {piv gapVal : BitVec 64}
    {F : SepProp}
    (hLen : 4 ≤ xs0.length) (hVa : ptr.toNat + 8 * xs0.length ≤ 2 ^ 48)
    (hPivMin : ∀ x ∈ xs0, piv.toNat ≤ x.toNat)
    (hLoop : ∀ (ys : List (BitVec 64)) (splitIdx : Nat),
      ys.Perm xs0 →
      1 ≤ splitIdx → splitIdx ≤ xs0.length →
      (∀ x ∈ ys.take splitIdx, x = piv) →
      (∀ x ∈ ys.drop splitIdx, piv.toNat < x.toNat) →
      (ptsTo ptr .full (u64ListBytes ys) ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          quicksortU64_l2 ab post tailPost onExit 23
          [.int .w64 (ptr + BitVec.ofNat 64 (8 * splitIdx)),
           .int .w64 (BitVec.ofNat 64 (xs0.length - splitIdx)),
           .int .w64 isLess, .int .w64 lim', .int .w64 0#64, .int .w64 0x38#64]) :
    ∀ (rem : Nat) (args : List Val),
      (∃ₛ st : List (BitVec 64) × Nat × Nat,
        ⌜rem = xs0.length - st.2.2 ∧ st.2.2 + 1 < xs0.length ∧
          Pure.LomutoCyclicInv (fun x : BitVec 64 => decide (x.toNat ≤ piv.toNat))
            xs0 st.1 piv gapVal st.2.1 st.2.2 ∧
          args = [.int .w64 (ptr + BitVec.ofNat 64 (8 * xs0.length)),
                  .int .w64 (ptr + 8#64), .int .w64 gapVal, .int .w64 piv,
                  .int .w64 (ptr + BitVec.ofNat 64 (8 * st.2.2)),
                  .int .w64 (BitVec.ofNat 64 st.2.1),
                  .int .w64 (ptr + BitVec.ofNat 64 (8 * (xs0.length - 1))),
                  .int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs0.length),
                  .int .w64 isLess, .int .w64 lim', .int .w64 0x38#64]⌝ ∗
        ptsTo ptr .full (u64ListBytes st.1) ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU64_l2 ab post tailPost onExit 32 args := by
  refine wpBlockTerm_loop_gen (A := progArchN arm64V4Arch .erased P ext cfg onExit d) 32
    (fun rem args =>
      ∃ₛ st : List (BitVec 64) × Nat × Nat,
        ⌜rem = xs0.length - st.2.2 ∧ st.2.2 + 1 < xs0.length ∧
          Pure.LomutoCyclicInv (fun x : BitVec 64 => decide (x.toNat ≤ piv.toNat))
            xs0 st.1 piv gapVal st.2.1 st.2.2 ∧
          args = [.int .w64 (ptr + BitVec.ofNat 64 (8 * xs0.length)),
                  .int .w64 (ptr + 8#64), .int .w64 gapVal, .int .w64 piv,
                  .int .w64 (ptr + BitVec.ofNat 64 (8 * st.2.2)),
                  .int .w64 (BitVec.ofNat 64 st.2.1),
                  .int .w64 (ptr + BitVec.ofNat 64 (8 * (xs0.length - 1))),
                  .int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs0.length),
                  .int .w64 isLess, .int .w64 lim', .int .w64 0x38#64]⌝ ∗
        ptsTo ptr .full (u64ListBytes st.1) ∗ F) ?_
  intro rem args ih
  refine sep_unpack_exists_pure fun ⟨cur, lt, r⟩ ⟨hRem, hR1, hInv, hArgs⟩ => ?_
  dsimp only at hRem hR1 hInv hArgs ⊢
  subst hArgs
  have hCurLen : cur.length = xs0.length := hInv.1
  have hr2 : 2 ≤ r := hInv.2.1
  have hLtLe : lt + 2 ≤ r := hInv.2.2.2.1
  have hBound : 8 * cur.length ≤ 2 ^ 64 := by omega
  have hrLt : r < cur.length := by omega
  have h1lt : 1 + lt < cur.length := by omega
  have hrm1 : r - 1 < cur.length := by omega
  -- Step 1 (`r`)
  let elem1 := cur[r]
  let disp1 := cur[1 + lt]
  let cur1 := (cur.set (r - 1) disp1).set (1 + lt) elem1
  let lt1 := lt + if decide (elem1.toNat ≤ piv.toNat) then 1 else 0
  have hInv1 : Pure.LomutoCyclicInv (fun x : BitVec 64 => decide (x.toNat ≤ piv.toNat))
      xs0 cur1 piv gapVal lt1 (r + 1) :=
    Pure.lomutoCyclic_step (fun x : BitVec 64 => decide (x.toNat ≤ piv.toNat)) hInv hrLt
  have hCur1Len : cur1.length = xs0.length := hInv1.1
  have hBound1 : 8 * cur1.length ≤ 2 ^ 64 := by omega
  have hr1Lt : r + 1 < cur1.length := by omega
  have h1lt1 : 1 + lt1 < cur1.length := by have := hInv1.2.2.2.1; omega
  -- Step 2 (`r + 1`)
  let elem2 := cur1[r + 1]
  let disp2 := cur1[1 + lt1]
  let cur2 := (cur1.set r disp2).set (1 + lt1) elem2
  let lt2 := lt1 + if decide (elem2.toNat ≤ piv.toNat) then 1 else 0
  have hInv2 : Pure.LomutoCyclicInv (fun x : BitVec 64 => decide (x.toNat ≤ piv.toNat))
      xs0 cur2 piv gapVal lt2 (r + 2) :=
    Pure.lomutoCyclic_step (fun x : BitVec 64 => decide (x.toNat ≤ piv.toNat)) hInv1 hr1Lt
  -- Step B32 (35 ops)
  prog_enter
  refine wpOps_load_u64List (i := r) (by simp [envGet]) hrLt ?_
  prog_pure_n 3
  refine wpOps_load_u64List (i := 1 + lt)
    (by simp [envGet, bv64_ptr_plus8_plus_shl3 ptr (by omega : 8 * lt < 2 ^ 64)]) h1lt ?_
  prog_pure_n 2
  refine wpOps_store_u64List (i := r - 1) (v := disp1)
    (by simp [envGet, bv64_add_neg8 ptr (by omega : 1 ≤ r)])
    (by simp [envGet, disp1]) hrm1 hBound ?_
  prog_pure_n 3
  have h1lt' : 1 + lt < (cur.set (r - 1) disp1).length := by simp; omega
  have hBound' : 8 * (cur.set (r - 1) disp1).length ≤ 2 ^ 64 := by simp; omega
  refine wpOps_store_u64List (i := 1 + lt) (v := elem1)
    (by simp [envGet, bv64_ptr_plus8_plus_shl3 ptr (by omega : 8 * lt < 2 ^ 64)])
    (by simp [envGet, elem1]) h1lt' hBound' ?_
  prog_pure_n 6
  have hCinc1 : (if piv.ult elem1 = true then BitVec.ofNat 64 lt else BitVec.ofNat 64 lt + 1#64) =
      BitVec.ofNat 64 lt1 := bv64_cinc_le piv elem1 lt
  change (ptsTo ptr .full (u64ListBytes cur1) ∗ F) ⊢ _
  refine wpOps_load_u64List (i := r + 1) (by simp [envGet, bv64_add8]) hr1Lt ?_
  prog_pure_n 3
  refine wpOps_load_u64List (i := 1 + lt1)
    (by simp [envGet, elem1, hCinc1, bv64_ptr_plus8_plus_shl3 ptr (by omega : 8 * lt1 < 2 ^ 64)])
    h1lt1 ?_
  prog_pure_n 2
  refine wpOps_store_u64List (i := r) (v := disp2)
    (by simp [envGet]) (by simp [envGet, disp2]) (by omega) hBound1 ?_
  prog_pure_n 7
  have h1lt1' : 1 + lt1 < (cur1.set r disp2).length := by simp; omega
  have hBound1' : 8 * (cur1.set r disp2).length ≤ 2 ^ 64 := by simp; omega
  refine wpOps_store_u64List (i := 1 + lt1) (v := elem2)
    (by simp [envGet, elem1, hCinc1, bv64_ptr_plus8_plus_shl3 ptr (by omega : 8 * lt1 < 2 ^ 64)])
    (by simp [envGet, elem2]) h1lt1' hBound1' ?_
  prog_pure
  dsimp only [wpOps]
  prog_term
  change (ptsTo ptr .full (u64ListBytes cur2) ∗ F) ⊢ _
  have hCinc2 : (if piv.ult elem2 = true then BitVec.ofNat 64 lt1 else BitVec.ofNat 64 lt1 + 1#64) =
      BitVec.ofNat 64 lt2 := bv64_cinc_le piv elem2 lt1
  rw [show cur[r] = elem1 from rfl, hCinc1, hCinc2, bv64_add16]
  split
  · next hCont =>
    have hR2Lt : r + 2 + 1 < xs0.length := by
      have hlt := BitVec.ult_iff_lt.mp hCont
      have hltNat := (bv64_add_ofNat_lt_iff (by omega) (by omega)).mp hlt
      omega
    exact sep_pack_exists_pure (cur2, lt2, r + 2) ⟨rfl, hR2Lt, hInv2, rfl⟩
      (ih (xs0.length - (r + 2)) _ (by omega))
  · next hExit =>
    have hR2Ge : xs0.length - 1 ≤ r + 2 :=
      Nat.le_of_not_lt fun hlt =>
        hExit (BitVec.ult_iff_lt.mpr ((bv64_add_ofNat_lt_iff (by omega) (by omega)).mpr (by omega)))
    -- Enter B33: `x14 = x12 - 8`; branch on `x12 ≠ x8` (i.e. `r + 2 = xs0.length - 1` vs `xs0.length`)
    prog_steps_block
    rw [bv64_add_sub8 ptr (by omega : 1 ≤ r + 2)]
    split
    · next hNe =>
      have hR2Eq : r + 2 = xs0.length - 1 := by
        have hNeBv : ptr + BitVec.ofNat 64 (8 * (r + 2)) ≠ ptr + BitVec.ofNat 64 (8 * xs0.length) := by
          simpa [bne_iff_ne] using hNe
        have hNeNat : 8 * (r + 2) ≠ 8 * xs0.length := fun h =>
          hNeBv ((bv64_add_ofNat_eq_iff (by omega) (by omega)).mpr h)
        omega
      -- B47: single scalar tail step at `r + 2 = xs0.length - 1`!
      have hCur2Len : cur2.length = xs0.length := hInv2.1
      have hBound2 : 8 * cur2.length ≤ 2 ^ 64 := by omega
      have hr2Lt : r + 2 < cur2.length := by omega
      have h1lt2 : 1 + lt2 < cur2.length := by have := hInv2.2.2.2.1; omega
      have hr2m1 : r + 2 - 1 < cur2.length := by omega
      let elem3 := cur2[r + 2]
      let disp3 := cur2[1 + lt2]
      let cur3 := (cur2.set (r + 2 - 1) disp3).set (1 + lt2) elem3
      let lt3 := lt2 + if decide (elem3.toNat ≤ piv.toNat) then 1 else 0
      have hInv3 : Pure.LomutoCyclicInv (fun x : BitVec 64 => decide (x.toNat ≤ piv.toNat))
          xs0 cur3 piv gapVal lt3 (r + 2 + 1) :=
        Pure.lomutoCyclic_step (fun x : BitVec 64 => decide (x.toNat ≤ piv.toNat)) hInv2 hr2Lt
      prog_enter
      prog_pure_n 7
      refine wpOps_load_u64List (i := 1 + lt2)
        (by simp [envGet, bv64_ptr_plus8_plus_shl3 ptr (by omega : 8 * lt2 < 2 ^ 64)]) h1lt2 ?_
      prog_pure_n 2
      refine wpOps_load_u64List (i := r + 2) (by simp [envGet]) hr2Lt ?_
      refine wpOps_store_u64List (i := r + 2 - 1) (v := disp3)
        (by simp [envGet]) (by simp [envGet, disp3]) hr2m1 hBound2 ?_
      prog_pure_n 3
      have h1lt2' : 1 + lt2 < (cur2.set (r + 2 - 1) disp3).length := by simp; omega
      have hBound2' : 8 * (cur2.set (r + 2 - 1) disp3).length ≤ 2 ^ 64 := by simp; omega
      refine wpOps_store_u64List (i := 1 + lt2) (v := elem3)
        (by simp [envGet, bv64_ptr_plus8_plus_shl3 ptr (by omega : 8 * lt2 < 2 ^ 64)])
        (by simp [envGet, elem3]) h1lt2' hBound2' ?_
      prog_pure_n 5
      dsimp only [wpOps]
      prog_term
      change (ptsTo ptr .full (u64ListBytes cur3) ∗ F) ⊢ _
      have hCinc3 : (if piv.ult elem3 = true then BitVec.ofNat 64 lt2 else BitVec.ofNat 64 lt2 + 1#64) =
          BitVec.ofNat 64 lt3 := bv64_cinc_le piv elem3 lt2
      have hAdd8End : ptr + BitVec.ofNat 64 (8 * (r + 2)) + 8#64 =
          ptr + BitVec.ofNat 64 (8 * xs0.length) := by
        have h8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
        rw [h8, bv64_add_ofNat_add]; congr 2; omega
      rw [hAdd8End, show cur2[r + 2] = elem3 from rfl, hCinc3]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      -- B48 → B49
      prog_enter
      prog_pure_n 2
      dsimp only [wpOps]
      prog_term
      rw [bv64_add_sub8 ptr (by omega : 1 ≤ xs0.length)]
      have hCur3Len : cur3.length = r + 2 + 1 := by have := hInv3.1; omega
      rw [← hCur3Len] at hInv3
      exact quicksortU64_eq_anc_finish_wp (by omega) hVa hPivMin hInv3 hLoop
    · next hEq =>
      have hR2Eq : r + 2 = xs0.length := by
        have hEqBv : ptr + BitVec.ofNat 64 (8 * (r + 2)) = ptr + BitVec.ofNat 64 (8 * xs0.length) := by
          simpa [bne_iff_ne] using hEq
        have hEqNat := (bv64_add_ofNat_eq_iff (by omega) (by omega)).mp hEqBv
        omega
      -- B34 → B49
      prog_enter
      dsimp only [wpOps]
      prog_term
      rw [hR2Eq]
      have hCur2Len : cur2.length = r + 2 := by have := hInv2.1; omega
      rw [← hCur2Len] at hInv2
      exact quicksortU64_eq_anc_finish_wp (by omega) hVa hPivMin hInv2 hLoop

/-- Equal-ancestor partition (`B30`, offset `0x540`): given `33 ≤ xs.length < 2 ^ 60` and
    `∀ x ∈ xs, xs[pivIdx] ≤ x`, runs cyclic Lomuto (`≤ piv`) and jumps to `B23` with
    `ys.take splitIdx` all equal to `xs[pivIdx]` (`1 ≤ splitIdx ≤ xs.length`) and
    `ys.drop splitIdx` all strictly greater than `xs[pivIdx]`. -/
public theorem quicksortU64_eq_anc_part_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {d : Nat}
    {ptr isLess lim' : BitVec 64} {xs : List (BitVec 64)} {pivIdx : Nat} {F : SepProp}
    (hLen : 33 ≤ xs.length) (hLenBound : xs.length < 2 ^ 60)
    (hPivLt : pivIdx < xs.length)
    (hPivMin : ∀ x ∈ xs, xs[pivIdx].toNat ≤ x.toNat)
    (hLoop : ∀ (ys : List (BitVec 64)) (splitIdx : Nat),
      ys.Perm xs →
      1 ≤ splitIdx → splitIdx ≤ xs.length →
      (∀ x ∈ ys.take splitIdx, x = xs[pivIdx]) →
      (∀ x ∈ ys.drop splitIdx, xs[pivIdx].toNat < x.toNat) →
      (ptsTo ptr .full (u64ListBytes ys) ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          quicksortU64_l2 ab post tailPost onExit 23
          [.int .w64 (ptr + BitVec.ofNat 64 (8 * splitIdx)),
           .int .w64 (BitVec.ofNat 64 (xs.length - splitIdx)),
           .int .w64 isLess, .int .w64 lim', .int .w64 0#64, .int .w64 0x38#64]) :
    (ptsTo ptr .full (u64ListBytes xs) ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU64_l2 ab post tailPost onExit 30
        [.int .w64 (ptr + BitVec.ofNat 64 (8 * xs.length)),
         .int .w64 xs[pivIdx], .int .w64 (BitVec.ofNat 64 (8 * pivIdx)),
         .int .w64 (xs[0]'(by omega)),
         .int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length),
         .int .w64 isLess, .int .w64 lim', .int .w64 0x38#64] := by
  refine ptsTo_u64List_extract_va (by omega) fun hVa => ?_
  have hBound : 8 * xs.length ≤ 2 ^ 64 := by omega
  have h0Lt : 0 < xs.length := by omega
  prog_enter
  refine wpOps_store_u64List (i := 0) (v := xs[pivIdx])
    (by simp [envGet]) (by simp [envGet]) h0Lt hBound ?_
  prog_pure_n 5
  have hPivLt1 : pivIdx < (xs.set 0 xs[pivIdx]).length := by simp; omega
  have hBound1 : 8 * (xs.set 0 xs[pivIdx]).length ≤ 2 ^ 64 := by simp; omega
  refine wpOps_store_u64List (i := pivIdx) (v := xs[0])
    (by simp [envGet]) (by simp [envGet]) hPivLt1 hBound1 ?_
  let xs1 := Pure.listSwap xs 0 pivIdx
  have hSwapEq : (xs.set 0 xs[pivIdx]).set pivIdx xs[0] = xs1 :=
    set_set_eq_listSwap xs h0Lt hPivLt
  rw [hSwapEq]
  have hXs1Len : xs1.length = xs.length := Pure.listSwap_length xs 0 pivIdx
  have hXs1Perm : xs1.Perm xs := Pure.listSwap_perm xs 0 pivIdx
  have hXs1_0 : xs1[0]'(by omega) = xs[pivIdx] := by
    rw [Pure.listSwap_getElem xs h0Lt hPivLt h0Lt]
    by_cases h0 : 0 = pivIdx
    · subst h0; simp
    · simp [h0]
  prog_pure_n 4
  refine wpOps_load_u64List (i := 1) (by simp [envGet]) (by omega) ?_
  refine wpOps_load_u64List (i := 0) (by simp [envGet]) (by omega) ?_
  prog_pure
  dsimp only [wpOps]
  prog_term
  rw [bv64_add_sub8 ptr (by omega : 1 ≤ xs.length)]
  have hNotGe : ¬ ((ptr + BitVec.ofNat 64 (8 * (xs.length - 1))).ule (ptr + 16#64) = true) := by
    intro hGe
    have h1 := BitVec.le_def.mp (BitVec.ule_iff_le.mp hGe)
    have h16 : (16#64 : BitVec 64) = BitVec.ofNat 64 (8 * 2) := rfl
    rw [h16, bv64_add_ofNat_toNat (by omega), bv64_add_ofNat_toNat (by omega)] at h1
    omega
  split
  · next hGe => exact absurd hGe hNotGe
  · -- B31 → B32
    prog_enter
    prog_pure
    dsimp only [wpOps]
    prog_term
    have hInit := Pure.lomutoCyclic_init (fun x : BitVec 64 => decide (x.toNat ≤ xs[pivIdx].toNat))
      hXs1Perm (by omega)
    rw [hXs1_0] at hInit ⊢
    have h16 : ptr + 16#64 = ptr + BitVec.ofNat 64 (8 * 2) := rfl
    rw [h16]
    have h2lt : 2 + 1 < xs.length := by omega
    exact sep_pack_exists_pure (xs1, 0, 2) ⟨rfl, h2lt, hInit, rfl⟩
      (quicksortU64_eq_anc_loop_wp (by omega) hVa hPivMin hLoop (xs.length - 2) _)

/-! ## 4. Normal Partition (`B36 → B45 → B23`) -/

private theorem bv64_zext_trunc_ofNat {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem bv64_zext_sub1 {x22 : BitVec 64} {limit : Nat}
    (hLim : 0 < limit) (hLimBound : limit < 2 ^ 32)
    (hX22 : x22.truncate 32 = BitVec.ofNat 32 limit) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 x22 - 1#32) = BitVec.ofNat 64 (limit - 1) := by
  rw [hX22]
  have hSub : BitVec.ofNat 32 limit - 1#32 = BitVec.ofNat 32 (limit - 1) := by
    have hEq : BitVec.ofNat 32 limit = BitVec.ofNat 32 (limit - 1) + 1#32 := by
      rw [← BitVec.ofNat_add]; congr 1; omega
    rw [hEq, BitVec.add_sub_cancel]
  rw [hSub]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : limit - 1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : limit - 1 < 2 ^ 64)]

private theorem ancPivotU64Res_extract_bound {anc : AncPivot 64} {xs : List (BitVec 64)}
    {x23 : BitVec 64} {P F Q : SepProp}
    (h : (∀ p dq v, anc = some (p, dq, v) → ∀ x ∈ xs, v.toNat ≤ x.toNat) →
      (P ∗ (ancPivotU64Res anc xs x23 ∗ F)) ⊢ Q) :
    (P ∗ (ancPivotU64Res anc xs x23 ∗ F)) ⊢ Q := by
  cases anc with
  | none =>
    exact h (fun _ _ _ hc => nomatch hc)
  | some p =>
    rcases p with ⟨pa, dq, v⟩
    ipm enter as [hP, [[pure hMeta, hAnc], hF]]
    ipm goal apply by (h (fun _ _ _ hEq => by cases hEq; exact hMeta.2.2))
    ipm goal split left [hP]
    · ipm frame!
    · ipm goal split left [hAnc]
      · ipm goal split left []
        · ipm goal pure; exact hMeta
        · ipm frame!
      · ipm frame!

private theorem ancPivotU64Res_retag {anc : AncPivot 64} {xs ys : List (BitVec 64)}
    {x23 : BitVec 64}
    (hBound : ∀ p dq v, anc = some (p, dq, v) → ∀ x ∈ ys, v.toNat ≤ x.toNat) :
    ancPivotU64Res anc xs x23 ⊢ ancPivotU64Res anc ys x23 := by
  cases anc with
  | none => exact Entails.refl _
  | some p =>
    rcases p with ⟨pa, dq, v⟩
    ipm enter as [pure hMeta, hAnc]
    ipm goal split left []
    · ipm goal pure; exact ⟨hMeta.1, hMeta.2.1, hBound pa dq v rfl⟩
    · ipm frame!

private theorem u64Array_rejoin_at (base : BitVec 64) (xs ys : List (BitVec 64))
    (hBound : 8 * (xs.length + ys.length) ≤ 2 ^ 64) :
    ptsTo base .full (u64ListBytes xs) ∗
      ptsTo (base + BitVec.ofNat 64 (8 * xs.length)) .full (u64ListBytes ys) =
    ptsTo base .full (u64ListBytes (xs ++ ys)) := by
  have h := u64Array_split_at base .full (xs ++ ys) xs.length (by simp) (by simp; omega)
  simp only [List.take_left, List.drop_left] at h
  exact h.symm

private theorem u64Array_rejoin3 (base : BitVec 64) (ls rs : List (BitVec 64)) (p : BitVec 64)
    (hBound : 8 * (ls.length + 1 + rs.length) ≤ 2 ^ 64) :
    ptsTo base .full (u64ListBytes ls) ∗
      ptsTo (base + BitVec.ofNat 64 (8 * ls.length)) .full (Arm64.leBytes64 p) ∗
      ptsTo (base + BitVec.ofNat 64 (8 * (ls.length + 1))) .full (u64ListBytes rs) =
    ptsTo base .full (u64ListBytes (ls ++ p :: rs)) := by
  have h := u64Array_split3 base .full (ls ++ p :: rs) ls.length (by simp) (by simp; omega)
  have hTake : (ls ++ p :: rs).take ls.length = ls := List.take_left
  have hDrop : (ls ++ p :: rs).drop (ls.length + 1) = rs := by
    rw [List.drop_append]
    simp
  have hElem : (ls ++ p :: rs)[ls.length]'(by simp) = p := by
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp
  rw [hTake, hDrop, hElem] at h
  exact h.symm

private theorem quicksortU64_normal_finish_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {d : Nat}
    {ptr isLess x23 : BitVec 64} {limit' : Nat} {anc : AncPivot 64}
    {xs0 cur : List (BitVec 64)} {piv gapVal : BitVec 64}
    {lt : Nat} {F : SepProp}
    (hLen : 2 ≤ xs0.length) (hVa : ptr.toNat + 8 * xs0.length ≤ 2 ^ 48)
    (hLimBound : limit' < 2 ^ 32)
    (hInv : Pure.LomutoCyclicInv (fun x : BitVec 64 => decide (x.toNat < piv.toNat))
      xs0 cur piv gapVal lt cur.length)
    (hRec : ∀ (ls : List (BitVec 64)),
      ls.length < xs0.length →
      (∀ x ∈ ls, x ∈ xs0) →
      (ptsTo ptr .full (u64ListBytes ls) ∗ ancPivotU64Res anc ls x23) ⊢
        wpProgCallN arm64V4Arch .erased P ext cfg onExit d 0 25
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 ls.length),
           .int .w64 x23, .int .w64 (BitVec.ofNat 64 limit'), .int .w64 isLess]
          (fun rets =>
            ⌜rets = []⌝ ∗
            ∃ₛ ls' : List (BitVec 64),
              ⌜Pure.UnstableSortedByKey BitVec.toNat ls ls'⌝ ∗
              ptsTo ptr .full (u64ListBytes ls') ∗
              ancPivotU64Res anc ls x23))
    (hLoop : ∀ (ptr' : BitVec 64) (xs' : List (BitVec 64)) (anc' : AncPivot 64) (x23' : BitVec 64)
        (R : SepProp),
      xs'.length < xs0.length →
      ((∃ₛ rs' : List (BitVec 64),
          ⌜Pure.UnstableSortedByKey BitVec.toNat xs' rs'⌝ ∗
          ptsTo ptr' .full (u64ListBytes rs') ∗
          ancPivotU64Res anc' xs' x23') ∗ R ⊢
        ∃ₛ ys : List (BitVec 64),
          ⌜Pure.UnstableSortedByKey BitVec.toNat xs0 ys⌝ ∗
          ptsTo ptr .full (u64ListBytes ys) ∗
          ancPivotU64Res anc xs0 x23) →
      (ptsTo ptr' .full (u64ListBytes xs') ∗ ancPivotU64Res anc' xs' x23') ∗ R ∗ F ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          quicksortU64_l2 ab post tailPost onExit 23
          [.int .w64 ptr', .int .w64 (BitVec.ofNat 64 xs'.length),
           .int .w64 isLess, .int .w64 (BitVec.ofNat 64 limit'),
           .int .w64 x23', .int .w64 0x38#64]) :
    (ptsTo ptr .full (u64ListBytes cur) ∗ (ancPivotU64Res anc xs0 x23 ∗ F)) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU64_l2 ab post tailPost onExit 44
        [.int .w64 (ptr + 8#64), .int .w64 gapVal, .int .w64 piv,
         .int .w64 (BitVec.ofNat 64 lt), .int .w64 (ptr + BitVec.ofNat 64 (8 * (xs0.length - 1))),
         .int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs0.length),
         .int .w64 isLess, .int .w64 (BitVec.ofNat 64 limit'), .int .w64 x23, .int .w64 0x38#64] := by
  have hCurLen : cur.length = xs0.length := hInv.1
  have hLtLe : lt + 2 ≤ cur.length := hInv.2.2.2.1
  have hBound : 8 * cur.length ≤ 2 ^ 64 := by omega
  have h1lt : 1 + lt < cur.length := by omega
  have hLast : xs0.length - 1 < cur.length := by omega
  -- Enter B44
  prog_enter
  prog_pure_n 4
  refine wpOps_load_u64List (i := 1 + lt)
    (by simp [envGet, bv64_ptr_plus8_plus_shl3 ptr (by omega : 8 * lt < 2 ^ 64)]) h1lt ?_
  prog_pure_n 4
  refine wpOps_store_u64List (i := xs0.length - 1) (v := cur[1 + lt])
    (by simp [envGet]) (by simp [envGet]) hLast hBound ?_
  prog_pure_n 3
  have h1lt' : 1 + lt < (cur.set (xs0.length - 1) cur[1 + lt]).length := by simp; omega
  have hBound' : 8 * (cur.set (xs0.length - 1) cur[1 + lt]).length ≤ 2 ^ 64 := by simp; omega
  refine wpOps_store_u64List (i := 1 + lt) (v := gapVal)
    (by simp [envGet, bv64_ptr_plus8_plus_shl3 ptr (by omega : 8 * lt < 2 ^ 64)])
    (by simp [envGet]) h1lt' hBound' ?_
  dsimp only [wpOps]
  prog_term
  have hFin := Pure.lomutoCyclic_finish_swap (fun x : BitVec 64 => decide (x.toNat < piv.toNat)) hInv
  let xs1 := (cur.set (cur.length - 1) cur[1 + lt]).set (1 + lt) gapVal
  let mid := lt + if decide (gapVal.toNat < piv.toNat) then 1 else 0
  let ys := Pure.listSwap xs1 0 mid
  have hMidLt : mid < xs0.length := by rw [← hCurLen]; exact hFin.1
  have hCinc : (if piv.ule gapVal = true then BitVec.ofNat 64 lt else BitVec.ofNat 64 lt + 1#64) =
      BitVec.ofNat 64 mid := bv64_cinc_lt piv gapVal lt
  rw [hCinc]
  have hNotGe : ¬ ((BitVec.ofNat 64 xs0.length).ule (BitVec.ofNat 64 mid) = true) := by
    intro hGe
    have h1 := BitVec.le_def.mp (BitVec.ule_iff_le.mp hGe)
    simp only [BitVec.toNat_ofNat] at h1
    rw [Nat.mod_eq_of_lt (by omega : xs0.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : mid < 2 ^ 64)] at h1
    omega
  split
  · next hGe => exact absurd hGe hNotGe
  · -- Enter B45: swap xs1[0] ↔ xs1[mid], call recursive quicksort on `[0..mid)`, jump to B23
    have hXs1Eq : (cur.set (xs0.length - 1) cur[1 + lt]).set (1 + lt) gapVal = xs1 := by
      simp only [xs1, hCurLen]
    rw [hXs1Eq]
    have hXs1Len : xs1.length = xs0.length := by simp [xs1, hCurLen]
    have hXs1Bound : 8 * xs1.length ≤ 2 ^ 64 := by omega
    have hMidLt1 : mid < xs1.length := by omega
    have h0Lt1 : 0 < xs1.length := by omega
    prog_enter
    prog_pure_n 3
    refine wpOps_load_u64List (i := 0) (by simp [envGet]) h0Lt1 ?_
    prog_pure_n 11
    refine wpOps_load_u64List (i := mid)
      (by simp [envGet, bv64_ofNat_shl3 (by omega : 8 * mid < 2 ^ 64)]) hMidLt1 ?_
    prog_pure_n 5
    refine wpOps_store_u64List (i := 0) (v := xs1[mid])
      (by simp [envGet]) (by simp [envGet]) h0Lt1 hXs1Bound ?_
    prog_pure_n 2
    have hMidLt2 : mid < (xs1.set 0 xs1[mid]).length := by simp; omega
    have hBound2 : 8 * (xs1.set 0 xs1[mid]).length ≤ 2 ^ 64 := by simp; omega
    refine wpOps_store_u64List (i := mid) (v := xs1[0])
      (by simp [envGet, bv64_ofNat_shl3 (by omega : 8 * mid < 2 ^ 64)])
      (by simp [envGet]) hMidLt2 hBound2 ?_
    have hSwapEq : (xs1.set 0 xs1[mid]).set mid xs1[0] = ys :=
      set_set_eq_listSwap xs1 h0Lt1 hMidLt1
    rw [hSwapEq]
    have hYsLen : ys.length = xs0.length := hFin.2.1
    have hYsPerm : ys.Perm xs0 := hFin.2.2.1
    have hYsMid : ys[mid]'(by omega) = piv := hFin.2.2.2.1
    have hLtPred : ∀ i (hi : i < ys.length), i < mid → decide (ys[i].toNat < piv.toNat) = true :=
      hFin.2.2.2.2.1
    have hGtPred : ∀ i (hi : i < ys.length), mid < i → decide (ys[i].toNat < piv.toNat) = false :=
      hFin.2.2.2.2.2
    let ls := ys.take mid
    let rs := ys.drop (mid + 1)
    have hLsLen : ls.length = mid := by simp [ls, hYsLen]; omega
    have hRsLen : rs.length = xs0.length - (mid + 1) := by simp [rs, hYsLen]
    have hDecomp : ys = ls ++ piv :: rs := by
      have h := list_decompose ys mid (by omega)
      simpa [ls, rs, hYsMid] using h
    have hSplitPerm : (ls ++ piv :: rs).Perm xs0 := hDecomp ▸ hYsPerm
    have hLsSub : ∀ x ∈ ls, x ∈ xs0 := fun x hx =>
      hYsPerm.mem_iff.mp (List.mem_of_mem_take hx)
    have hLsPiv : ∀ x ∈ ls, x.toNat ≤ piv.toNat := by
      intro x hx
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨i, hi, rfl⟩
      simp only [ls, List.getElem_take]
      have hiMid : i < mid := by simp only [ls, List.length_take] at hi; omega
      have hp := hLtPred i (by omega) hiMid
      have hlt : ys[i].toNat < piv.toNat := of_decide_eq_true hp
      omega
    have hRsPiv : ∀ x ∈ rs, piv.toNat ≤ x.toNat := by
      intro x hx
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨j, hj, rfl⟩
      simp only [rs, List.getElem_drop]
      have hjLen : mid + 1 + j < ys.length := by simp only [rs, List.length_drop] at hj; omega
      have hp := hGtPred (mid + 1 + j) hjLen (by omega)
      simp only [decide_eq_false_iff_not, Nat.not_lt] at hp
      exact hp
    have hSplit3 := u64Array_split3 ptr .full ys mid (by omega) (by omega)
    rw [hYsMid] at hSplit3
    have hNotMid : BitVec.ofNat 64 xs0.length + ~~~BitVec.ofNat 64 mid =
        BitVec.ofNat 64 (xs0.length - (mid + 1)) :=
      bv64_add_not_mid hMidLt (by omega)
    have hMidShl : BitVec.ofNat 64 mid <<< 3 = BitVec.ofNat 64 (8 * mid) :=
      bv64_ofNat_shl3 (by omega : 8 * mid < 2 ^ 64)
    have hPivPlus8 : ptr + BitVec.ofNat 64 (8 * mid) + 8#64 =
        ptr + BitVec.ofNat 64 (8 * (mid + 1)) := bv64_add8 ptr mid
    have hZextLim : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 limit')) =
        BitVec.ofNat 64 limit' := bv64_zext_trunc_ofNat hLimBound
    -- Extract original ancestor bound before stepping recursive call so we can retag back afterwards
    refine ancPivotU64Res_extract_bound fun hAncAll => ?_
    -- Step `Op.call 0 25` on `[ptr, mid, x23, limit', isLess]`
    refine wpProgOps_call_depth_lemma (A := arm64V4Arch) (lm := .erased)
      (P_callee := ptsTo ptr .full (u64ListBytes ls) ∗ ancPivotU64Res anc ls x23)
      (Q_callee := fun rets =>
        ⌜rets = []⌝ ∗
        ∃ₛ ls' : List (BitVec 64),
          ⌜Pure.UnstableSortedByKey BitVec.toNat ls ls'⌝ ∗
          ptsTo ptr .full (u64ListBytes ls') ∗
          ancPivotU64Res anc ls x23)
      (F := ptsTo (ptr + BitVec.ofNat 64 (8 * mid)) .full (Arm64.leBytes64 piv) ∗
            ptsTo (ptr + BitVec.ofNat 64 (8 * (mid + 1))) .full (u64ListBytes rs) ∗ F)
      (hSpec := ?_) (hPre := ?_) (hCont := ?_)
    · have hRecSpec := hRec ls (by omega) hLsSub
      have hZext32 : BitVec.setWidth 64 (BitVec.ofNat 32 limit') = BitVec.ofNat 64 limit' := by
        simpa [BitVec.zeroExtend, BitVec.truncate] using hZextLim
      simpa [envGetList, envGet, hLsLen, hZext32] using hRecSpec
    · change ptsTo ptr .full (u64ListBytes ys) ∗ (ancPivotU64Res anc xs0 x23 ∗ F) ⊢
        (ptsTo ptr .full (u64ListBytes ls) ∗ ancPivotU64Res anc ls x23) ∗
        (ptsTo (ptr + BitVec.ofNat 64 (8 * mid)) .full (Arm64.leBytes64 piv) ∗
         ptsTo (ptr + BitVec.ofNat 64 (8 * (mid + 1))) .full (u64ListBytes rs) ∗ F)
      rw [hSplit3]
      ipm enter as [[hLs, hPiv, hRs], [hAnc, hF]]
      ipm have hAnc' consuming hAnc by
        ancPivotU64Res_retag (fun p dq v hEq x hx => hAncAll p dq v hEq x (hLsSub x hx))
      ipm frame!
    · intro rets
      change ((⌜rets = []⌝ ∗ ∃ₛ ls' : List (BitVec 64),
          ⌜Pure.UnstableSortedByKey BitVec.toNat ls ls'⌝ ∗
          ptsTo ptr .full (u64ListBytes ls') ∗ ancPivotU64Res anc ls x23) ∗
        (ptsTo (ptr + BitVec.ofNat 64 (8 * mid)) .full (Arm64.leBytes64 piv) ∗
         ptsTo (ptr + BitVec.ofNat 64 (8 * (mid + 1))) .full (u64ListBytes rs) ∗ F)) ⊢ _
      ipm enter as [[pure hRets, ⟨ls', [pure hLsSort, hLs', hAncLs]⟩], [hPiv, hRs, hF]]
      subst hRets
      ipm have hAnc0 consuming hAncLs by ancPivotU64Res_retag hAncAll
      v5_ipm_do (prog_pure_n 4; dsimp only [wpOps]; prog_term)
      rw [hMidShl, hPivPlus8, hNotMid, ← hRsLen]
      have hLs'Len : ls'.length = mid := by
        rw [Pure.UnstableSortedByKey.length_eq hLsSort, hLsLen]
      by_cases hPivNull : ptr + BitVec.ofNat 64 (8 * mid) = 0#64
      · -- Edge case `ptr + 8 * mid = 0#64`: pass `anc' = none` and frame `hPiv`!
        let R := ptsTo ptr .full (u64ListBytes ls') ∗
                 ptsTo (ptr + BitVec.ofNat 64 (8 * mid)) .full (Arm64.leBytes64 piv) ∗
                 ancPivotU64Res anc xs0 x23
        have hRecon :
            (∃ₛ rs' : List (BitVec 64),
              ⌜Pure.UnstableSortedByKey BitVec.toNat rs rs'⌝ ∗
              ptsTo (ptr + BitVec.ofNat 64 (8 * (mid + 1))) .full (u64ListBytes rs') ∗
              ancPivotU64Res none rs (ptr + BitVec.ofNat 64 (8 * mid))) ∗ R ⊢
            ∃ₛ ys : List (BitVec 64),
              ⌜Pure.UnstableSortedByKey BitVec.toNat xs0 ys⌝ ∗
              ptsTo ptr .full (u64ListBytes ys) ∗
              ancPivotU64Res anc xs0 x23 := by
          ipm enter as [⟨rs', [pure hRsSort, hRs', pure _]⟩, [hL, hP, hA]]
          have hRs'Len : rs'.length = xs0.length - (mid + 1) := by
            rw [Pure.UnstableSortedByKey.length_eq hRsSort, hRsLen]
          have hJoin := u64Array_rejoin3 ptr ls' rs' piv (by omega)
          rw [hLs'Len] at hJoin
          have hTotSort : Pure.UnstableSortedByKey BitVec.toNat xs0 (ls' ++ piv :: rs') :=
            Pure.UnstableSortedByKey.of_partition_pivot hSplitPerm hLsPiv hRsPiv hLsSort hRsSort
          ipm goal exists (ls' ++ piv :: rs')
          ipm goal split left []
          · ipm goal pure; exact hTotSort
          · ipm goal split left [hL, hP, hRs']
            · rw [← hJoin]; ipm frame!
            · ipm frame!
        ipm goal apply by (hLoop (ptr + BitVec.ofNat 64 (8 * (mid + 1))) rs none
          (ptr + BitVec.ofNat 64 (8 * mid)) R (by omega) hRecon)
        ipm goal split left [hRs]
        · ipm goal split left [hRs]
          · ipm frame!
          · ipm goal pure; exact hPivNull
        · ipm goal split left [hLs', hPiv, hAnc0]
          · dsimp only [R]; ipm frame!
          · ipm frame!
      · -- Standard case `ptr + 8 * mid ≠ 0#64`: pass `anc' = some (ptr + 8 * mid, .full, piv)`
        let anc' : AncPivot 64 := some (ptr + BitVec.ofNat 64 (8 * mid), .full, piv)
        let R := ptsTo ptr .full (u64ListBytes ls') ∗ ancPivotU64Res anc xs0 x23
        have hRecon :
            (∃ₛ rs' : List (BitVec 64),
              ⌜Pure.UnstableSortedByKey BitVec.toNat rs rs'⌝ ∗
              ptsTo (ptr + BitVec.ofNat 64 (8 * (mid + 1))) .full (u64ListBytes rs') ∗
              ancPivotU64Res anc' rs (ptr + BitVec.ofNat 64 (8 * mid))) ∗ R ⊢
            ∃ₛ ys : List (BitVec 64),
              ⌜Pure.UnstableSortedByKey BitVec.toNat xs0 ys⌝ ∗
              ptsTo ptr .full (u64ListBytes ys) ∗
              ancPivotU64Res anc xs0 x23 := by
          ipm enter as [⟨rs', [pure hRsSort, hRs', [pure _, hP]]⟩, [hL, hA]]
          have hRs'Len : rs'.length = xs0.length - (mid + 1) := by
            rw [Pure.UnstableSortedByKey.length_eq hRsSort, hRsLen]
          have hJoin := u64Array_rejoin3 ptr ls' rs' piv (by omega)
          rw [hLs'Len] at hJoin
          have hTotSort : Pure.UnstableSortedByKey BitVec.toNat xs0 (ls' ++ piv :: rs') :=
            Pure.UnstableSortedByKey.of_partition_pivot hSplitPerm hLsPiv hRsPiv hLsSort hRsSort
          ipm goal exists (ls' ++ piv :: rs')
          ipm goal split left []
          · ipm goal pure; exact hTotSort
          · ipm goal split left [hL, hP, hRs']
            · rw [← hJoin]; ipm frame!
            · ipm frame!
        ipm goal apply by (hLoop (ptr + BitVec.ofNat 64 (8 * (mid + 1))) rs anc'
          (ptr + BitVec.ofNat 64 (8 * mid)) R (by omega) hRecon)
        ipm goal split left [hRs, hPiv]
        · ipm goal split left [hRs]
          · ipm frame!
          · ipm goal split left []
            · ipm goal pure; exact ⟨rfl, hPivNull, hRsPiv⟩
            · ipm frame!
        · ipm goal split left [hLs', hAnc0]
          · dsimp only [R]; ipm frame!
          · ipm frame!

private theorem quicksortU64_normal_loop_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {d : Nat}
    {ptr isLess x23 : BitVec 64} {limit' : Nat} {anc : AncPivot 64}
    {xs0 : List (BitVec 64)} {piv gapVal : BitVec 64}
    {F : SepProp}
    (hLen : 4 ≤ xs0.length) (hVa : ptr.toNat + 8 * xs0.length ≤ 2 ^ 48)
    (hLimBound : limit' < 2 ^ 32)
    (hRec : ∀ (ls : List (BitVec 64)),
      ls.length < xs0.length →
      (∀ x ∈ ls, x ∈ xs0) →
      (ptsTo ptr .full (u64ListBytes ls) ∗ ancPivotU64Res anc ls x23) ⊢
        wpProgCallN arm64V4Arch .erased P ext cfg onExit d 0 25
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 ls.length),
           .int .w64 x23, .int .w64 (BitVec.ofNat 64 limit'), .int .w64 isLess]
          (fun rets =>
            ⌜rets = []⌝ ∗
            ∃ₛ ls' : List (BitVec 64),
              ⌜Pure.UnstableSortedByKey BitVec.toNat ls ls'⌝ ∗
              ptsTo ptr .full (u64ListBytes ls') ∗
              ancPivotU64Res anc ls x23))
    (hLoop : ∀ (ptr' : BitVec 64) (xs' : List (BitVec 64)) (anc' : AncPivot 64) (x23' : BitVec 64)
        (R : SepProp),
      xs'.length < xs0.length →
      ((∃ₛ rs' : List (BitVec 64),
          ⌜Pure.UnstableSortedByKey BitVec.toNat xs' rs'⌝ ∗
          ptsTo ptr' .full (u64ListBytes rs') ∗
          ancPivotU64Res anc' xs' x23') ∗ R ⊢
        ∃ₛ ys : List (BitVec 64),
          ⌜Pure.UnstableSortedByKey BitVec.toNat xs0 ys⌝ ∗
          ptsTo ptr .full (u64ListBytes ys) ∗
          ancPivotU64Res anc xs0 x23) →
      (ptsTo ptr' .full (u64ListBytes xs') ∗ ancPivotU64Res anc' xs' x23') ∗ R ∗ F ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          quicksortU64_l2 ab post tailPost onExit 23
          [.int .w64 ptr', .int .w64 (BitVec.ofNat 64 xs'.length),
           .int .w64 isLess, .int .w64 (BitVec.ofNat 64 limit'),
           .int .w64 x23', .int .w64 0x38#64]) :
    ∀ (rem : Nat) (args : List Val),
      (∃ₛ st : List (BitVec 64) × Nat × Nat,
        ⌜rem = xs0.length - st.2.2 ∧ st.2.2 + 1 < xs0.length ∧
          Pure.LomutoCyclicInv (fun x : BitVec 64 => decide (x.toNat < piv.toNat))
            xs0 st.1 piv gapVal st.2.1 st.2.2 ∧
          args = [.int .w64 (ptr + BitVec.ofNat 64 (8 * xs0.length)),
                  .int .w64 (ptr + 8#64), .int .w64 gapVal, .int .w64 piv,
                  .int .w64 (ptr + BitVec.ofNat 64 (8 * st.2.2)),
                  .int .w64 (BitVec.ofNat 64 st.2.1),
                  .int .w64 (ptr + BitVec.ofNat 64 (8 * (xs0.length - 1))),
                  .int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs0.length),
                  .int .w64 isLess, .int .w64 (BitVec.ofNat 64 limit'),
                  .int .w64 x23, .int .w64 0x38#64]⌝ ∗
        ptsTo ptr .full (u64ListBytes st.1) ∗ (ancPivotU64Res anc xs0 x23 ∗ F)) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU64_l2 ab post tailPost onExit 38 args := by
  refine wpBlockTerm_loop_gen (A := progArchN arm64V4Arch .erased P ext cfg onExit d) 38
    (fun rem args =>
      ∃ₛ st : List (BitVec 64) × Nat × Nat,
        ⌜rem = xs0.length - st.2.2 ∧ st.2.2 + 1 < xs0.length ∧
          Pure.LomutoCyclicInv (fun x : BitVec 64 => decide (x.toNat < piv.toNat))
            xs0 st.1 piv gapVal st.2.1 st.2.2 ∧
          args = [.int .w64 (ptr + BitVec.ofNat 64 (8 * xs0.length)),
                  .int .w64 (ptr + 8#64), .int .w64 gapVal, .int .w64 piv,
                  .int .w64 (ptr + BitVec.ofNat 64 (8 * st.2.2)),
                  .int .w64 (BitVec.ofNat 64 st.2.1),
                  .int .w64 (ptr + BitVec.ofNat 64 (8 * (xs0.length - 1))),
                  .int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs0.length),
                  .int .w64 isLess, .int .w64 (BitVec.ofNat 64 limit'),
                  .int .w64 x23, .int .w64 0x38#64]⌝ ∗
        ptsTo ptr .full (u64ListBytes st.1) ∗ (ancPivotU64Res anc xs0 x23 ∗ F)) ?_
  intro rem args ih
  refine sep_unpack_exists_pure fun ⟨cur, lt, r⟩ ⟨hRem, hR1, hInv, hArgs⟩ => ?_
  dsimp only at hRem hR1 hInv hArgs ⊢
  subst hArgs
  have hCurLen : cur.length = xs0.length := hInv.1
  have hr2 : 2 ≤ r := hInv.2.1
  have hLtLe : lt + 2 ≤ r := hInv.2.2.2.1
  have hBound : 8 * cur.length ≤ 2 ^ 64 := by omega
  have hrLt : r < cur.length := by omega
  have h1lt : 1 + lt < cur.length := by omega
  have hrm1 : r - 1 < cur.length := by omega
  let elem1 := cur[r]
  let disp1 := cur[1 + lt]
  let cur1 := (cur.set (r - 1) disp1).set (1 + lt) elem1
  let lt1 := lt + if decide (elem1.toNat < piv.toNat) then 1 else 0
  have hInv1 : Pure.LomutoCyclicInv (fun x : BitVec 64 => decide (x.toNat < piv.toNat))
      xs0 cur1 piv gapVal lt1 (r + 1) :=
    Pure.lomutoCyclic_step (fun x : BitVec 64 => decide (x.toNat < piv.toNat)) hInv hrLt
  have hCur1Len : cur1.length = xs0.length := hInv1.1
  have hBound1 : 8 * cur1.length ≤ 2 ^ 64 := by omega
  have hr1Lt : r + 1 < cur1.length := by omega
  have h1lt1 : 1 + lt1 < cur1.length := by have := hInv1.2.2.2.1; omega
  let elem2 := cur1[r + 1]
  let disp2 := cur1[1 + lt1]
  let cur2 := (cur1.set r disp2).set (1 + lt1) elem2
  let lt2 := lt1 + if decide (elem2.toNat < piv.toNat) then 1 else 0
  have hInv2 : Pure.LomutoCyclicInv (fun x : BitVec 64 => decide (x.toNat < piv.toNat))
      xs0 cur2 piv gapVal lt2 (r + 2) :=
    Pure.lomutoCyclic_step (fun x : BitVec 64 => decide (x.toNat < piv.toNat)) hInv1 hr1Lt
  -- Step B38 (35 ops)
  prog_enter
  refine wpOps_load_u64List (i := r) (by simp [envGet]) hrLt ?_
  prog_pure_n 3
  refine wpOps_load_u64List (i := 1 + lt)
    (by simp [envGet, bv64_ptr_plus8_plus_shl3 ptr (by omega : 8 * lt < 2 ^ 64)]) h1lt ?_
  prog_pure_n 3
  refine wpOps_store_u64List (i := r - 1) (v := disp1)
    (by simp [envGet, bv64_add_neg8 ptr (by omega : 1 ≤ r)])
    (by simp [envGet, disp1]) hrm1 hBound ?_
  prog_pure_n 3
  have h1lt' : 1 + lt < (cur.set (r - 1) disp1).length := by simp; omega
  have hBound' : 8 * (cur.set (r - 1) disp1).length ≤ 2 ^ 64 := by simp; omega
  refine wpOps_store_u64List (i := 1 + lt) (v := elem1)
    (by simp [envGet, bv64_ptr_plus8_plus_shl3 ptr (by omega : 8 * lt < 2 ^ 64)])
    (by simp [envGet, elem1]) h1lt' hBound' ?_
  prog_pure_n 5
  have hCinc1 : (if piv.ule elem1 = true then BitVec.ofNat 64 lt else BitVec.ofNat 64 lt + 1#64) =
      BitVec.ofNat 64 lt1 := bv64_cinc_lt piv elem1 lt
  change (ptsTo ptr .full (u64ListBytes cur1) ∗ (ancPivotU64Res anc xs0 x23 ∗ F)) ⊢ _
  refine wpOps_load_u64List (i := r + 1) (by simp [envGet, bv64_add8]) hr1Lt ?_
  prog_pure_n 3
  refine wpOps_load_u64List (i := 1 + lt1)
    (by simp [envGet, elem1, hCinc1, bv64_ptr_plus8_plus_shl3 ptr (by omega : 8 * lt1 < 2 ^ 64)])
    h1lt1 ?_
  prog_pure_n 3
  refine wpOps_store_u64List (i := r) (v := disp2)
    (by simp [envGet]) (by simp [envGet, disp2]) (by omega) hBound1 ?_
  prog_pure_n 6
  have h1lt1' : 1 + lt1 < (cur1.set r disp2).length := by simp; omega
  have hBound1' : 8 * (cur1.set r disp2).length ≤ 2 ^ 64 := by simp; omega
  refine wpOps_store_u64List (i := 1 + lt1) (v := elem2)
    (by simp [envGet, elem1, hCinc1, bv64_ptr_plus8_plus_shl3 ptr (by omega : 8 * lt1 < 2 ^ 64)])
    (by simp [envGet, elem2]) h1lt1' hBound1' ?_
  prog_pure
  dsimp only [wpOps]
  prog_term
  change (ptsTo ptr .full (u64ListBytes cur2) ∗ (ancPivotU64Res anc xs0 x23 ∗ F)) ⊢ _
  have hCinc2 : (if piv.ule elem2 = true then BitVec.ofNat 64 lt1 else BitVec.ofNat 64 lt1 + 1#64) =
      BitVec.ofNat 64 lt2 := bv64_cinc_lt piv elem2 lt1
  rw [show cur[r] = elem1 from rfl, hCinc1, hCinc2, bv64_add16]
  split
  · next hCont =>
    have hR2Lt : r + 2 + 1 < xs0.length := by
      have hlt := BitVec.ult_iff_lt.mp hCont
      have hltNat := (bv64_add_ofNat_lt_iff (by omega) (by omega)).mp hlt
      omega
    exact sep_pack_exists_pure (cur2, lt2, r + 2) ⟨rfl, hR2Lt, hInv2, rfl⟩
      (ih (xs0.length - (r + 2)) _ (by omega))
  · next hExit =>
    have hR2Ge : xs0.length - 1 ≤ r + 2 :=
      Nat.le_of_not_lt fun hlt =>
        hExit (BitVec.ult_iff_lt.mpr ((bv64_add_ofNat_lt_iff (by omega) (by omega)).mpr (by omega)))
    -- B39: `x14 = x12 - 8`; branch on `x12 ≠ x8`
    prog_steps_block
    rw [bv64_add_sub8 ptr (by omega : 1 ≤ r + 2)]
    split
    · next hNe =>
      have hR2Eq : r + 2 = xs0.length - 1 := by
        have hNeBv : ptr + BitVec.ofNat 64 (8 * (r + 2)) ≠ ptr + BitVec.ofNat 64 (8 * xs0.length) := by
          simpa [bne_iff_ne] using hNe
        have hNeNat : 8 * (r + 2) ≠ 8 * xs0.length := fun h =>
          hNeBv ((bv64_add_ofNat_eq_iff (by omega) (by omega)).mpr h)
        omega
      -- B42: single scalar tail step at `r + 2 = xs0.length - 1`
      have hCur2Len : cur2.length = xs0.length := hInv2.1
      have hBound2 : 8 * cur2.length ≤ 2 ^ 64 := by omega
      have hr2Lt : r + 2 < cur2.length := by omega
      have h1lt2 : 1 + lt2 < cur2.length := by have := hInv2.2.2.2.1; omega
      have hr2m1 : r + 2 - 1 < cur2.length := by omega
      let elem3 := cur2[r + 2]
      let disp3 := cur2[1 + lt2]
      let cur3 := (cur2.set (r + 2 - 1) disp3).set (1 + lt2) elem3
      let lt3 := lt2 + if decide (elem3.toNat < piv.toNat) then 1 else 0
      have hInv3 : Pure.LomutoCyclicInv (fun x : BitVec 64 => decide (x.toNat < piv.toNat))
          xs0 cur3 piv gapVal lt3 (r + 2 + 1) :=
        Pure.lomutoCyclic_step (fun x : BitVec 64 => decide (x.toNat < piv.toNat)) hInv2 hr2Lt
      prog_enter
      prog_pure_n 7
      refine wpOps_load_u64List (i := 1 + lt2)
        (by simp [envGet, bv64_ptr_plus8_plus_shl3 ptr (by omega : 8 * lt2 < 2 ^ 64)]) h1lt2 ?_
      prog_pure_n 2
      refine wpOps_load_u64List (i := r + 2) (by simp [envGet]) hr2Lt ?_
      refine wpOps_store_u64List (i := r + 2 - 1) (v := disp3)
        (by simp [envGet]) (by simp [envGet, disp3]) hr2m1 hBound2 ?_
      prog_pure_n 4
      have h1lt2' : 1 + lt2 < (cur2.set (r + 2 - 1) disp3).length := by simp; omega
      have hBound2' : 8 * (cur2.set (r + 2 - 1) disp3).length ≤ 2 ^ 64 := by simp; omega
      refine wpOps_store_u64List (i := 1 + lt2) (v := elem3)
        (by simp [envGet, bv64_ptr_plus8_plus_shl3 ptr (by omega : 8 * lt2 < 2 ^ 64)])
        (by simp [envGet, elem3]) h1lt2' hBound2' ?_
      prog_pure_n 4
      dsimp only [wpOps]
      prog_term
      change (ptsTo ptr .full (u64ListBytes cur3) ∗ (ancPivotU64Res anc xs0 x23 ∗ F)) ⊢ _
      have hCinc3 : (if piv.ule elem3 = true then BitVec.ofNat 64 lt2 else BitVec.ofNat 64 lt2 + 1#64) =
          BitVec.ofNat 64 lt3 := bv64_cinc_lt piv elem3 lt2
      have hAdd8End : ptr + BitVec.ofNat 64 (8 * (r + 2)) + 8#64 =
          ptr + BitVec.ofNat 64 (8 * xs0.length) := by
        have h8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
        rw [h8, bv64_add_ofNat_add]; congr 2; omega
      rw [hAdd8End, show cur2[r + 2] = elem3 from rfl, hCinc3]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      -- B43 → B44
      prog_enter
      prog_pure_n 2
      dsimp only [wpOps]
      prog_term
      rw [bv64_add_sub8 ptr (by omega : 1 ≤ xs0.length)]
      have hCur3Len : cur3.length = r + 2 + 1 := by have := hInv3.1; omega
      rw [← hCur3Len] at hInv3
      exact quicksortU64_normal_finish_wp (by omega) hVa hLimBound hInv3 hRec hLoop
    · next hEq =>
      have hR2Eq : r + 2 = xs0.length := by
        have hEqBv : ptr + BitVec.ofNat 64 (8 * (r + 2)) = ptr + BitVec.ofNat 64 (8 * xs0.length) := by
          simpa [bne_iff_ne] using hEq
        have hEqNat := (bv64_add_ofNat_eq_iff (by omega) (by omega)).mp hEqBv
        omega
      -- B40 → B44
      prog_enter
      dsimp only [wpOps]
      prog_term
      rw [hR2Eq]
      have hCur2Len : cur2.length = r + 2 := by have := hInv2.1; omega
      rw [← hCur2Len] at hInv2
      exact quicksortU64_normal_finish_wp (by omega) hVa hLimBound hInv2 hRec hLoop

/-- Normal partition (`B36`, offset `0x5b8`): given `33 ≤ xs.length < 2 ^ 60`, runs cyclic
    Lomuto (`< piv`), places the pivot at `mid`, invokes recursive `quicksort` on `[0..mid)`,
    and jumps to `B23` on `[mid+1..len)` with ancestor pivot `ptr + 8 * mid` (or `none` if null). -/
public theorem quicksortU64_normal_part_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {d : Nat}
    {ptr isLess x23 : BitVec 64} {limit' : Nat} {anc : AncPivot 64}
    {xs : List (BitVec 64)} {pivIdx : Nat} {F : SepProp}
    (hLen : 33 ≤ xs.length) (hLenBound : xs.length < 2 ^ 60)
    (hLimBound : limit' < 2 ^ 32)
    (hPivLt : pivIdx < xs.length)
    (hRec : ∀ (ls : List (BitVec 64)),
      ls.length < xs.length →
      (∀ x ∈ ls, x ∈ xs) →
      (ptsTo ptr .full (u64ListBytes ls) ∗ ancPivotU64Res anc ls x23) ⊢
        wpProgCallN arm64V4Arch .erased P ext cfg onExit d 0 25
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 ls.length),
           .int .w64 x23, .int .w64 (BitVec.ofNat 64 limit'), .int .w64 isLess]
          (fun rets =>
            ⌜rets = []⌝ ∗
            ∃ₛ ls' : List (BitVec 64),
              ⌜Pure.UnstableSortedByKey BitVec.toNat ls ls'⌝ ∗
              ptsTo ptr .full (u64ListBytes ls') ∗
              ancPivotU64Res anc ls x23))
    (hLoop : ∀ (ptr' : BitVec 64) (xs' : List (BitVec 64)) (anc' : AncPivot 64) (x23' : BitVec 64)
        (R : SepProp),
      xs'.length < xs.length →
      ((∃ₛ rs' : List (BitVec 64),
          ⌜Pure.UnstableSortedByKey BitVec.toNat xs' rs'⌝ ∗
          ptsTo ptr' .full (u64ListBytes rs') ∗
          ancPivotU64Res anc' xs' x23') ∗ R ⊢
        ∃ₛ ys : List (BitVec 64),
          ⌜Pure.UnstableSortedByKey BitVec.toNat xs ys⌝ ∗
          ptsTo ptr .full (u64ListBytes ys) ∗
          ancPivotU64Res anc xs x23) →
      (ptsTo ptr' .full (u64ListBytes xs') ∗ ancPivotU64Res anc' xs' x23') ∗ R ∗ F ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          quicksortU64_l2 ab post tailPost onExit 23
          [.int .w64 ptr', .int .w64 (BitVec.ofNat 64 xs'.length),
           .int .w64 isLess, .int .w64 (BitVec.ofNat 64 limit'),
           .int .w64 x23', .int .w64 0x38#64]) :
    (ptsTo ptr .full (u64ListBytes xs) ∗ (ancPivotU64Res anc xs x23 ∗ F)) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU64_l2 ab post tailPost onExit 36
        [.int .w64 (ptr + BitVec.ofNat 64 (8 * xs.length)),
         .int .w64 xs[pivIdx], .int .w64 (BitVec.ofNat 64 (8 * pivIdx)),
         .int .w64 (xs[0]'(by omega)),
         .int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length),
         .int .w64 isLess, .int .w64 (BitVec.ofNat 64 limit'),
         .int .w64 x23, .int .w64 0x38#64] := by
  refine ptsTo_u64List_extract_va (by omega) fun hVa => ?_
  have hBound : 8 * xs.length ≤ 2 ^ 64 := by omega
  have h0Lt : 0 < xs.length := by omega
  prog_enter
  refine wpOps_store_u64List (i := 0) (v := xs[pivIdx])
    (by simp [envGet]) (by simp [envGet]) h0Lt hBound ?_
  prog_pure_n 5
  have hPivLt1 : pivIdx < (xs.set 0 xs[pivIdx]).length := by simp; omega
  have hBound1 : 8 * (xs.set 0 xs[pivIdx]).length ≤ 2 ^ 64 := by simp; omega
  refine wpOps_store_u64List (i := pivIdx) (v := xs[0])
    (by simp [envGet]) (by simp [envGet]) hPivLt1 hBound1 ?_
  let xs1 := Pure.listSwap xs 0 pivIdx
  have hSwapEq : (xs.set 0 xs[pivIdx]).set pivIdx xs[0] = xs1 :=
    set_set_eq_listSwap xs h0Lt hPivLt
  rw [hSwapEq]
  have hXs1Len : xs1.length = xs.length := Pure.listSwap_length xs 0 pivIdx
  have hXs1Perm : xs1.Perm xs := Pure.listSwap_perm xs 0 pivIdx
  have hXs1_0 : xs1[0]'(by omega) = xs[pivIdx] := by
    rw [Pure.listSwap_getElem xs h0Lt hPivLt h0Lt]
    by_cases h0 : 0 = pivIdx
    · subst h0; simp
    · simp [h0]
  prog_pure_n 4
  refine wpOps_load_u64List (i := 1) (by simp [envGet]) (by omega) ?_
  refine wpOps_load_u64List (i := 0) (by simp [envGet]) (by omega) ?_
  prog_pure
  dsimp only [wpOps]
  prog_term
  rw [bv64_add_sub8 ptr (by omega : 1 ≤ xs.length)]
  have hNotGe : ¬ ((ptr + BitVec.ofNat 64 (8 * (xs.length - 1))).ule (ptr + 16#64) = true) := by
    intro hGe
    have h1 := BitVec.le_def.mp (BitVec.ule_iff_le.mp hGe)
    have h16 : (16#64 : BitVec 64) = BitVec.ofNat 64 (8 * 2) := rfl
    rw [h16, bv64_add_ofNat_toNat (by omega), bv64_add_ofNat_toNat (by omega)] at h1
    omega
  split
  · next hGe => exact absurd hGe hNotGe
  · -- B37 → B38
    prog_enter
    prog_pure
    dsimp only [wpOps]
    prog_term
    have hInit := Pure.lomutoCyclic_init (fun x : BitVec 64 => decide (x.toNat < xs[pivIdx].toNat))
      hXs1Perm (by omega)
    rw [hXs1_0] at hInit ⊢
    have h16 : ptr + 16#64 = ptr + BitVec.ofNat 64 (8 * 2) := rfl
    rw [h16]
    have h2lt : 2 + 1 < xs.length := by omega
    exact sep_pack_exists_pure (xs1, 0, 2) ⟨rfl, h2lt, hInit, rfl⟩
      (quicksortU64_normal_loop_wp (by omega) hVa hLimBound hRec hLoop (xs.length - 2) _)

/-! ## 5. Combined Partition Step (`B25 → B23`) -/

/-- Full partition step (`B25 → B23`, offsets `0x4c0..0x738`): selects a pivot (inline median-of-3
    for `len < 64`, `median3_rec` for `len ≥ 64`), decrements `limit`, dispatches between the
    equal-ancestor partition (`B30..B50`) and normal partition + recursive left sort (`B35..B45`),
    and jumps back to the main loop header `B23` with a strictly shorter suffix and `limit - 1`. -/
public theorem quicksortU64_partition_step_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {d : Nat}
    {ptr isLess x22 x23 : BitVec 64} {limit : Nat} {anc : AncPivot 64}
    {xs : List (BitVec 64)} {F : SepProp}
    (hLen : 33 ≤ xs.length) (hLenBound : xs.length < 2 ^ 60)
    (hLim : 0 < limit) (hLimBound : limit < 2 ^ 32)
    (hX22 : x22.truncate 32 = BitVec.ofNat 32 limit)
    (hMed3 : 64 ≤ xs.length →
      ptsTo ptr .full (u64ListBytes xs) ⊢
        wpProgCallN arm64V4Arch .erased P ext cfg onExit d 1 21
          [.int .w64 ptr,
           .int .w64 (ptr + BitVec.ofNat 64 (8 * (4 * (xs.length / 8)))),
           .int .w64 (ptr + BitVec.ofNat 64 (8 * (7 * (xs.length / 8)))),
           .int .w64 (BitVec.ofNat 64 (xs.length / 8))]
          (fun rets =>
            ∃ₛ pivIdx : Nat,
              ⌜pivIdx < xs.length ∧ rets = [.int .w64 (ptr + BitVec.ofNat 64 (8 * pivIdx))]⌝ ∗
              ptsTo ptr .full (u64ListBytes xs)))
    (hRec : ∀ (ls : List (BitVec 64)),
      ls.length < xs.length →
      (∀ x ∈ ls, x ∈ xs) →
      (ptsTo ptr .full (u64ListBytes ls) ∗ ancPivotU64Res anc ls x23) ⊢
        wpProgCallN arm64V4Arch .erased P ext cfg onExit d 0 25
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 ls.length),
           .int .w64 x23, .int .w64 (BitVec.ofNat 64 (limit - 1)), .int .w64 isLess]
          (fun rets =>
            ⌜rets = []⌝ ∗
            ∃ₛ ls' : List (BitVec 64),
              ⌜Pure.UnstableSortedByKey BitVec.toNat ls ls'⌝ ∗
              ptsTo ptr .full (u64ListBytes ls') ∗
              ancPivotU64Res anc ls x23))
    (hLoop : ∀ (ptr' : BitVec 64) (xs' : List (BitVec 64)) (anc' : AncPivot 64) (x23' : BitVec 64)
        (R : SepProp),
      xs'.length < xs.length →
      ((∃ₛ rs' : List (BitVec 64),
          ⌜Pure.UnstableSortedByKey BitVec.toNat xs' rs'⌝ ∗
          ptsTo ptr' .full (u64ListBytes rs') ∗
          ancPivotU64Res anc' xs' x23') ∗ R ⊢
        ∃ₛ ys : List (BitVec 64),
          ⌜Pure.UnstableSortedByKey BitVec.toNat xs ys⌝ ∗
          ptsTo ptr .full (u64ListBytes ys) ∗
          ancPivotU64Res anc xs x23) →
      (ptsTo ptr' .full (u64ListBytes xs') ∗ ancPivotU64Res anc' xs' x23') ∗ R ∗ F ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          quicksortU64_l2 ab post tailPost onExit 23
          [.int .w64 ptr', .int .w64 (BitVec.ofNat 64 xs'.length),
           .int .w64 isLess, .int .w64 (BitVec.ofNat 64 (limit - 1)),
           .int .w64 x23', .int .w64 0x38#64]) :
    (ptsTo ptr .full (u64ListBytes xs) ∗ (ancPivotU64Res anc xs x23 ∗ F)) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU64_l2 ab post tailPost onExit 25
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length),
         .int .w64 isLess, .int .w64 x22, .int .w64 x23, .int .w64 0x38#64] := by
  refine quicksortU64_choose_pivot_wp hLen hLenBound hMed3 fun pivIdx hPivLt => ?_
  -- B28: compute `x8 = ptr + 8*len`, `lim' = limit - 1`, `x10 = 8*pivIdx`, branch on `x23 == 0`
  prog_steps_block
  rw [bv64_ofNat_shl3 (by omega : 8 * xs.length < 2 ^ 64),
      bv64_zext_sub1 hLim hLimBound hX22,
      bv64_ptr_sub_base ptr (8 * pivIdx)]
  split
  · next hNull =>
    -- B35 → B36 (normal partition, `x23 = 0`)
    prog_enter
    refine wpOps_load_u64List (i := 0) (by simp [envGet]) (by omega) ?_
    prog_pure
    refine wpOps_load_u64List (i := pivIdx) (by simp [envGet]) hPivLt ?_
    dsimp only [wpOps]
    prog_term
    exact quicksortU64_normal_part_wp hLen hLenBound (by omega) hPivLt hRec hLoop
  · next hNonNull =>
    -- B29: `x23 ≠ 0`, so `anc = some (p, dq, ancVal)`
    cases anc with
    | none =>
      ipm enter as [hPts, [pure hZero, hF]]
      exact absurd (by simp [hZero]) hNonNull
    | some p =>
      rcases p with ⟨pa, dq, ancVal⟩
      ipm enter as [hPts, [[pure hMeta, hAnc], hF]]
      rcases hMeta with ⟨hEqPa, hPaNe, hAncMin⟩
      subst hEqPa
      v5_ipm_do (prog_enter)
      -- Load `ancVal = [x23]`, `pivVal = [ptr + 8*pivIdx]`, `xs[0] = [ptr]`
      ipm exit
      rw [pers_emp, emp_sepConj]
      rw [show (F ∗ ptsTo ptr .full (u64ListBytes xs)) ∗ ptsTo x23 dq (Arm64.leBytes64 ancVal) =
        ptsTo ptr .full (u64ListBytes xs) ∗ ptsTo x23 dq (Arm64.leBytes64 ancVal) ∗ F by sep_perm]
      refine wpOps_load_u64_exact (p := x23) (dq := dq) (v := ancVal)
        (F := ptsTo ptr .full (u64ListBytes xs) ∗ F)
        (by sep_perm) (by simp [envGet]) ?_
      prog_pure
      refine wpOps_load_u64List (i := pivIdx) (by simp [envGet]) hPivLt ?_
      refine wpOps_load_u64List (i := 0) (by simp [envGet]) (by omega) ?_
      prog_pure
      dsimp only [wpOps]
      prog_term
      have hPackAnc :
          ptsTo ptr .full (u64ListBytes xs) ∗ ptsTo x23 dq (Arm64.leBytes64 ancVal) ∗ F ⊢
          ptsTo ptr .full (u64ListBytes xs) ∗
            (ancPivotU64Res (some (x23, dq, ancVal)) xs x23 ∗ F) := by
        ipm enter as [hPts, hAnc, hF]
        ipm goal split left [hPts]
        · ipm frame!
        · ipm goal split left [hAnc]
          · ipm goal split left []
            · ipm goal pure; exact ⟨rfl, hPaNe, hAncMin⟩
            · ipm frame!
          · ipm frame!
      split
      · -- `ancVal < pivVal` → B36 (normal partition)
        exact Entails.trans hPackAnc
          (quicksortU64_normal_part_wp hLen hLenBound (by omega) hPivLt hRec hLoop)
      · next hNotLt =>
        -- `pivVal ≤ ancVal` → `pivVal = ancVal` → B30 (equal-ancestor partition)
        have hPivEqAnc : xs[pivIdx] = ancVal := by
          have hGe : ancVal.toNat ≤ xs[pivIdx].toNat := hAncMin xs[pivIdx] (List.getElem_mem hPivLt)
          have hLe : xs[pivIdx].toNat ≤ ancVal.toNat :=
            Nat.le_of_not_lt fun hlt =>
              hNotLt (BitVec.ult_iff_lt.mpr (BitVec.lt_def.mpr hlt))
          exact BitVec.eq_of_toNat_eq (by omega)
        have hPivMin : ∀ x ∈ xs, xs[pivIdx].toNat ≤ x.toNat := by
          rw [hPivEqAnc]; exact hAncMin
        refine Entails.trans hPackAnc ?_
        refine quicksortU64_eq_anc_part_wp hLen hLenBound hPivLt hPivMin
          (fun ys splitIdx hPerm hS1 hSLe hEqTake hGtDrop => ?_)
        let eqs := ys.take splitIdx
        let rs := ys.drop splitIdx
        have hYsLen : ys.length = xs.length := hPerm.length_eq
        have hEqsLen : eqs.length = splitIdx := by simp [eqs, hYsLen]; omega
        have hRsLen : rs.length = xs.length - splitIdx := by simp [rs, hYsLen]
        have hSplitPerm : (eqs ++ rs).Perm xs := by
          rw [show eqs ++ rs = ys from List.take_append_drop splitIdx ys]; exact hPerm
        have hSplit := u64Array_split_at ptr .full ys splitIdx (by omega) (by omega)
        let R := ptsTo ptr .full (u64ListBytes eqs) ∗
                 ancPivotU64Res (some (x23, dq, ancVal)) xs x23
        have hRecon :
            (∃ₛ rs' : List (BitVec 64),
              ⌜Pure.UnstableSortedByKey BitVec.toNat rs rs'⌝ ∗
              ptsTo (ptr + BitVec.ofNat 64 (8 * splitIdx)) .full (u64ListBytes rs') ∗
              ancPivotU64Res none rs 0#64) ∗ R ⊢
            ∃ₛ ys : List (BitVec 64),
              ⌜Pure.UnstableSortedByKey BitVec.toNat xs ys⌝ ∗
              ptsTo ptr .full (u64ListBytes ys) ∗
              ancPivotU64Res (some (x23, dq, ancVal)) xs x23 := by
          ipm enter as [⟨rs', [pure hRsSort, hRs', pure _]⟩, [hEqs, hAnc']]
          have hRs'Len : rs'.length = xs.length - splitIdx := by
            rw [Pure.UnstableSortedByKey.length_eq hRsSort, hRsLen]
          have hJoin := u64Array_rejoin_at ptr eqs rs' (by omega)
          rw [hEqsLen] at hJoin
          have hTotSort : Pure.UnstableSortedByKey BitVec.toNat xs (eqs ++ rs') :=
            Pure.UnstableSortedByKey.of_partition_equal hSplitPerm
              (fun x hx => by rw [hEqTake x hx])
              (fun x hx => by have := hGtDrop x hx; omega)
              hRsSort
          ipm goal exists (eqs ++ rs')
          ipm goal split left []
          · ipm goal pure; exact hTotSort
          · ipm goal split left [hEqs, hRs']
            · rw [← hJoin]; ipm frame!
            · ipm frame!
        rw [← hRsLen, hSplit]
        ipm enter as [[hEqs, hRs], [hAnc, hF]]
        ipm goal apply by (hLoop (ptr + BitVec.ofNat 64 (8 * splitIdx)) rs none 0#64 R
          (by omega) hRecon)
        ipm goal split left [hRs]
        · ipm goal split left [hRs]
          · ipm frame!
          · ipm goal pure; rfl
        · ipm goal split left [hEqs, hAnc]
          · dsimp only [R]; ipm frame!
          · ipm frame!

end VerifiedLibraries.RustStd.Sort
