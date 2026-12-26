/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.V5
public import VerifiedLibraries.Libcxx.Proofs.Pure.Introsort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16Defs
import ProofLib.Arm64.IPM
import ProofLib.Arm64.Sep.Tactics

/-!
# Shared ProofLib V5 Helpers for 16-Byte POD `libc++` Sort Templates

Provides stride-16 `BitVec 64` pointer arithmetic, `MidProg` (`wpOps`) load/store helpers for
`Pod16` arrays (`lo`, `hi`, and 128-bit `ldr q`/`str q`), ramified-frame single-byte `ldrb`
stepping over `SliceBytesReader.mem` (polymorphic across `arm64V4Arch`, `progArch`, and
`progArchN`), and shared pure sorting/partitioning glue lemmas.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort

/-! ## 1. Stride-16 Pointer Arithmetic -/

theorem bv64_sub_base_16_mul (base : BitVec 64) {i : Nat} (hi : 16 * i < 2 ^ 64) :
    ((base + BitVec.ofNat 64 (16 * i)) - base).toNat = 16 * i := by
  have h1 : (base + BitVec.ofNat 64 (16 * i)) - base = BitVec.ofNat 64 (16 * i) := by bv_omega
  rw [h1, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hi

theorem bv64_asr4_16_mul (n : Nat) (hBound : 16 * n < 2 ^ 63) :
    (BitVec.ofNat 64 (16 * n)).sshiftRight 4 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sshiftRight]
  have hlt64 : 16 * n < 2 ^ 64 := by omega
  have hmsb : (BitVec.ofNat 64 (16 * n)).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    exact decide_eq_false (by omega)
  simp only [hmsb, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow]
  omega

theorem bv64_lsr4_16_mul (n : Nat) (hBound : 16 * n < 2 ^ 64) :
    (BitVec.ofNat 64 (16 * n)) >>> 4 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hBound, Nat.mod_eq_of_lt (by omega)]
  omega

theorem bv64_shl4_eq_16_mul (n : Nat) :
    (BitVec.ofNat 64 n) <<< 4 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  omega

theorem bv64_16_mul_add_16 (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 (16 * i) + 16#64 = base + BitVec.ofNat 64 (16 * (i + 1)) := by
  rw [BitVec.add_assoc]; congr 1; bv_omega

theorem bv64_16_mul_sub_16 (base : BitVec 64) {i : Nat} (hi : 0 < i) :
    base + BitVec.ofNat 64 (16 * i) - 16#64 = base + BitVec.ofNat 64 (16 * (i - 1)) := by
  have h1 : 16 * i = 16 * (i - 1) + 16 := by omega
  rw [h1]
  have h2 : BitVec.ofNat 64 (16 * (i - 1) + 16) = BitVec.ofNat 64 (16 * (i - 1)) + 16#64 := by
    bv_omega
  rw [h2]; bv_omega

theorem bv64_16_mul_add_off (base : BitVec 64) (i k : Nat) :
    base + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 (16 * k) =
      base + BitVec.ofNat 64 (16 * (i + k)) := by
  rw [BitVec.add_assoc]; congr 1; bv_omega

theorem bv64_16_mul_add_8 (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 (16 * i) + 8#64 = base + BitVec.ofNat 64 (16 * i + 8) := by
  rw [BitVec.add_assoc]; congr 1; bv_omega

theorem bv64_add_ofNat_succ (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 i + 1#64 = base + BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.add_assoc]; congr 1; bv_omega

theorem bv64_ptr_toNat_16 {base : BitVec 64} {n i : Nat}
    (hva : base.toNat + 16 * n ≤ 2 ^ 48) (hi : i ≤ n) :
    (base + BitVec.ofNat 64 (16 * i)).toNat = base.toNat + 16 * i := by
  have h1 : base.toNat + 16 * i < 2 ^ 64 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 16 * i < 2 ^ 64 by omega), Nat.mod_eq_of_lt h1]

theorem ptsTo_pod16List_len_bound (base : BitVec 64) (dq : Dfrac) (xs : List Pod16) :
    ptsTo base dq (pod16ListBytes xs) ⊢
      ⌜16 * xs.length ≤ 2 ^ 48⌝ ∗ ptsTo base dq (pod16ListBytes xs) := by
  rw [← pers_and_eq_sepConj]
  exact sepAnd_intro (ptsTo_pod16List_va_bound base dq xs) (Entails.refl _)

theorem ptsTo_pod16List_va_bound_full (base : BitVec 64) (dq : Dfrac) (xs : List Pod16)
    (hne : xs ≠ []) :
    ptsTo base dq (pod16ListBytes xs) ⊢
      ⌜base.toNat + 16 * xs.length ≤ 2 ^ 48⌝ ∗ ptsTo base dq (pod16ListBytes xs) := by
  rw [← pers_and_eq_sepConj]
  exact sepAnd_intro (ptsTo_pod16List_va_bound_ne base dq xs hne) (Entails.refl _)

/-! ## 2. `MidProg` (`wpOps`) Load/Store Helpers for `Pod16` Arrays & `SliceBytesReader` -/

private theorem sep_mono_l' {P Q F : SepProp} (h : P ⊢ Q) : P ∗ F ⊢ Q ∗ F := by
  ipm enter as [hp, hf]
  ipm have [hq] consuming hp by h
  ipm frame!

private theorem close_pod16_focus (base : BitVec 64) (dq : Dfrac) (xs : List Pod16)
    (i : Nat) (v : Pod16) :
    ptsTo (base + BitVec.ofNat 64 (16 * i)) dq (pod16Bytes v) ∗
    (∀ₛ w : Pod16, ptsTo (base + BitVec.ofNat 64 (16 * i)) dq (pod16Bytes w) -∗
      ptsTo base dq (pod16ListBytes (xs.set i w))) ⊢
    ptsTo base dq (pod16ListBytes (xs.set i v)) := by
  refine Entails.trans ?_
    (sepImp_mp_symm (ptsTo (base + BitVec.ofNat 64 (16 * i)) dq (pod16Bytes v)) _)
  ipm enter as [hElem, hWand]
  ipm frame [hElem]
  ipm have [hW] consuming hWand by sepForall_elim _ v
  ipm frame!

private theorem wpOps_load_exact_arm64 {A : V4Arch SepProp}
    (hLogic : A.logic = arm64V4Arch.logic := by rfl)
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {a : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = a) (hLen : bs.length = w.bytes)
    (hCont : (ptsTo a dq bs ∗ F) ⊢
      wpOps A .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k) :
    (ptsTo a dq bs ∗ F) ⊢
      wpOps A .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k := by
  cases A with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    dsimp only at hLogic; subst hLogic
    exact @wpOps_load_ptsTo_pulled_erased SepProp _ envCtx cfg ab onExit w addrVar rest env k _ F a dq bs rfl hAddr hLen hCont

private theorem wpOps_store_exact_arm64 {A : V4Arch SepProp}
    (hLogic : A.logic = arm64V4Arch.logic := by rfl)
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {a : BitVec 64} {oldBs : List (BitVec 8)} {v : Val} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = a) (hVal : envGet env valVar = v)
    (hLen : oldBs.length = w.bytes)
    (hCont : (ptsTo a .full (Val.encodeLE w v) ∗ F) ⊢
      wpOps A .erased envCtx cfg ab onExit rest env k) :
    (ptsTo a .full oldBs ∗ F) ⊢
      wpOps A .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  cases A with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    dsimp only at hLogic; subst hLogic
    exact @wpOps_store_full_pulled_erased SepProp _ envCtx cfg ab onExit w addrVar valVar rest env k _ F a oldBs v rfl hAddr hVal hLen hCont

/-- Step a `.w64` load of the low word (`+0`) of element `i` in `ptsTo base dq (pod16ListBytes xs)`. -/
theorem wpOps_load_pod16_lo {A : V4Arch SepProp}
    (hLogic : A.logic = arm64V4Arch.logic := by rfl)
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {xs : List Pod16} {i : Nat} {F : SepProp}
    (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (16 * i))
    (hCont : (ptsTo base dq (pod16ListBytes xs) ∗ F) ⊢
      wpOps A .erased envCtx cfg ab onExit rest (.int .w64 (xs[i]'hi).1 :: env) k) :
    (ptsTo base dq (pod16ListBytes xs) ∗ F) ⊢
      wpOps A .erased envCtx cfg ab onExit (.load .w64 addrVar :: rest) env k := by
  refine (sep_mono_l' (pod16Array_focus_elem base dq xs i hi hBound)).trans ?_
  rw [ptsToPod16_eq_pair64]
  refine Entails.trans (Q := ptsTo (base + BitVec.ofNat 64 (16 * i)) dq (Arm64.leBytes64 (xs[i]'hi).1) ∗
    (ptsToU64 (base + BitVec.ofNat 64 (16 * i) + 8#64) dq (xs[i]'hi).2 ∗
      (∀ₛ v : Pod16, ptsTo (base + BitVec.ofNat 64 (16 * i)) dq (pod16Bytes v) -∗
        ptsTo base dq (pod16ListBytes (xs.set i v))) ∗ F)) (by simp only [ptsToU64]; sep_perm) ?_
  refine wpOps_load_exact_arm64 hLogic hAddr (by simp [Arm64.leBytes64]) ?_
  rw [val_decodeLE_leBytes64]
  refine Entails.trans ?_ hCont
  have hPair : ptsTo (base + BitVec.ofNat 64 (16 * i)) dq (Arm64.leBytes64 (xs[i]'hi).1) ∗
      ptsToU64 (base + BitVec.ofNat 64 (16 * i) + 8#64) dq (xs[i]'hi).2 ⊢
      ptsTo (base + BitVec.ofNat 64 (16 * i)) dq (pod16Bytes (xs[i]'hi)) :=
    Entails.of_eq (ptsToPod16_eq_pair64 _ _ _).symm
  have hClose := close_pod16_focus base dq xs i (xs[i]'hi)
  rw [List.set_getElem_self] at hClose
  ipm enter as [hLo, hHi, hWand, hF]
  ipm have [hElem] consuming [hLo, hHi] by hPair
  ipm have [hArr] consuming [hElem, hWand] by hClose
  ipm frame!

/-- Step a `.w64` load of the high word (`+8`) of element `i` in `ptsTo base dq (pod16ListBytes xs)`. -/
theorem wpOps_load_pod16_hi {A : V4Arch SepProp}
    (hLogic : A.logic = arm64V4Arch.logic := by rfl)
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {xs : List Pod16} {i : Nat} {F : SepProp}
    (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (16 * i) + 8#64)
    (hCont : (ptsTo base dq (pod16ListBytes xs) ∗ F) ⊢
      wpOps A .erased envCtx cfg ab onExit rest (.int .w64 (xs[i]'hi).2 :: env) k) :
    (ptsTo base dq (pod16ListBytes xs) ∗ F) ⊢
      wpOps A .erased envCtx cfg ab onExit (.load .w64 addrVar :: rest) env k := by
  refine (sep_mono_l' (pod16Array_focus_elem base dq xs i hi hBound)).trans ?_
  rw [ptsToPod16_eq_pair64]
  refine Entails.trans (Q := ptsTo (base + BitVec.ofNat 64 (16 * i) + 8#64) dq (Arm64.leBytes64 (xs[i]'hi).2) ∗
    (ptsToU64 (base + BitVec.ofNat 64 (16 * i)) dq (xs[i]'hi).1 ∗
      (∀ₛ v : Pod16, ptsTo (base + BitVec.ofNat 64 (16 * i)) dq (pod16Bytes v) -∗
        ptsTo base dq (pod16ListBytes (xs.set i v))) ∗ F)) (by simp only [ptsToU64]; sep_perm) ?_
  refine wpOps_load_exact_arm64 hLogic hAddr (by simp [Arm64.leBytes64]) ?_
  rw [val_decodeLE_leBytes64]
  refine Entails.trans ?_ hCont
  have hPair : ptsToU64 (base + BitVec.ofNat 64 (16 * i)) dq (xs[i]'hi).1 ∗
      ptsTo (base + BitVec.ofNat 64 (16 * i) + 8#64) dq (Arm64.leBytes64 (xs[i]'hi).2) ⊢
      ptsTo (base + BitVec.ofNat 64 (16 * i)) dq (pod16Bytes (xs[i]'hi)) :=
    Entails.of_eq (ptsToPod16_eq_pair64 _ _ _).symm
  have hClose := close_pod16_focus base dq xs i (xs[i]'hi)
  rw [List.set_getElem_self] at hClose
  ipm enter as [hHi, hLo, hWand, hF]
  ipm have [hElem] consuming [hLo, hHi] by hPair
  ipm have [hArr] consuming [hElem, hWand] by hClose
  ipm frame!

/-- Step a `.w128` (`ldr q`) load of element `i` in `ptsTo base dq (pod16ListBytes xs)`. -/
theorem wpOps_load_pod16_v128 {A : V4Arch SepProp}
    (hLogic : A.logic = arm64V4Arch.logic := by rfl)
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {xs : List Pod16} {i : Nat} {F : SepProp}
    (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (16 * i))
    (hCont : (ptsTo base dq (pod16ListBytes xs) ∗ F) ⊢
      wpOps A .erased envCtx cfg ab onExit rest
        (.v128 (pod16ToU128 (xs[i]'hi)) :: env) k) :
    (ptsTo base dq (pod16ListBytes xs) ∗ F) ⊢
      wpOps A .erased envCtx cfg ab onExit (.load .w128 addrVar :: rest) env k := by
  refine (sep_mono_l' (pod16Array_focus_elem base dq xs i hi hBound)).trans ?_
  rw [← leBytes128_pod16ToU128 (xs[i]'hi)]
  refine Entails.trans (Q := ptsTo (base + BitVec.ofNat 64 (16 * i)) dq (Arm64.leBytes128 (pod16ToU128 (xs[i]'hi))) ∗
    ((∀ₛ v : Pod16, ptsTo (base + BitVec.ofNat 64 (16 * i)) dq (pod16Bytes v) -∗
      ptsTo base dq (pod16ListBytes (xs.set i v))) ∗ F)) (by sep_perm) ?_
  refine wpOps_load_exact_arm64 hLogic hAddr (by simp) ?_
  rw [val_decodeLE_leBytes128]
  refine Entails.trans ?_ hCont
  rw [leBytes128_pod16ToU128]
  have hClose := close_pod16_focus base dq xs i (xs[i]'hi)
  rw [List.set_getElem_self] at hClose
  ipm enter as [hElem, hWand, hF]
  ipm have [hArr] consuming [hElem, hWand] by hClose
  ipm frame!

/-- Step a `.w128` (`str q`) store of `pod16ToU128 v` to element `i` in
    `ptsTo base .full (pod16ListBytes xs)`, updating `xs` to `xs.set i v`. -/
theorem wpOps_store_pod16_v128 {A : V4Arch SepProp}
    (hLogic : A.logic = arm64V4Arch.logic := by rfl)
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {xs : List Pod16} {i : Nat} {v : Pod16} {F : SepProp}
    (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (16 * i))
    (hVal : envGet env valVar = .v128 (pod16ToU128 v))
    (hCont : (ptsTo base .full (pod16ListBytes (xs.set i v)) ∗ F) ⊢
      wpOps A .erased envCtx cfg ab onExit rest env k) :
    (ptsTo base .full (pod16ListBytes xs) ∗ F) ⊢
      wpOps A .erased envCtx cfg ab onExit (.store .w128 addrVar valVar :: rest) env k := by
  refine (sep_mono_l' (pod16Array_focus_elem base .full xs i hi hBound)).trans ?_
  refine Entails.trans (Q := ptsTo (base + BitVec.ofNat 64 (16 * i)) .full (pod16Bytes (xs[i]'hi)) ∗
    ((∀ₛ w : Pod16, ptsTo (base + BitVec.ofNat 64 (16 * i)) .full (pod16Bytes w) -∗
      ptsTo base .full (pod16ListBytes (xs.set i w))) ∗ F)) (by sep_perm) ?_
  refine wpOps_store_exact_arm64 hLogic hAddr hVal (by simp [pod16Bytes_length]) ?_
  have hEnc : Val.encodeLE .w128 (.v128 (pod16ToU128 v)) = pod16Bytes v := by
    simp [Val.encodeLE, leBytes128_pod16ToU128]
  rw [hEnc]
  refine Entails.trans ?_ hCont
  ipm enter as [hElem, hWand, hF]
  ipm have [hArr] consuming [hElem, hWand] by close_pod16_focus base .full xs i v
  ipm frame!

/-- Step a `.w64` store of the low word (`+0`) of element `i`, updating `xs` to
    `xs.set i (lo', (xs[i]'hi).2)`. -/
theorem wpOps_store_pod16_lo {A : V4Arch SepProp}
    (hLogic : A.logic = arm64V4Arch.logic := by rfl)
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {xs : List Pod16} {i : Nat} {lo' : BitVec 64} {F : SepProp}
    (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (16 * i))
    (hVal : envGet env valVar = .int .w64 lo')
    (hCont : (ptsTo base .full (pod16ListBytes (xs.set i (lo', (xs[i]'hi).2))) ∗ F) ⊢
      wpOps A .erased envCtx cfg ab onExit rest env k) :
    (ptsTo base .full (pod16ListBytes xs) ∗ F) ⊢
      wpOps A .erased envCtx cfg ab onExit (.store .w64 addrVar valVar :: rest) env k := by
  refine (sep_mono_l' (pod16Array_focus_elem base .full xs i hi hBound)).trans ?_
  rw [ptsToPod16_eq_pair64]
  refine Entails.trans (Q := ptsTo (base + BitVec.ofNat 64 (16 * i)) .full (Arm64.leBytes64 (xs[i]'hi).1) ∗
    (ptsToU64 (base + BitVec.ofNat 64 (16 * i) + 8#64) .full (xs[i]'hi).2 ∗
      (∀ₛ w : Pod16, ptsTo (base + BitVec.ofNat 64 (16 * i)) .full (pod16Bytes w) -∗
        ptsTo base .full (pod16ListBytes (xs.set i w))) ∗ F)) (by simp only [ptsToU64]; sep_perm) ?_
  refine wpOps_store_exact_arm64 hLogic hAddr hVal (by simp [Arm64.leBytes64]) ?_
  have hEnc : Val.encodeLE .w64 (.int .w64 lo') = Arm64.leBytes64 lo' := by simp [Val.encodeLE]
  rw [hEnc]
  refine Entails.trans ?_ hCont
  have hPair : ptsTo (base + BitVec.ofNat 64 (16 * i)) .full (Arm64.leBytes64 lo') ∗
      ptsToU64 (base + BitVec.ofNat 64 (16 * i) + 8#64) .full (xs[i]'hi).2 ⊢
      ptsTo (base + BitVec.ofNat 64 (16 * i)) .full (pod16Bytes (lo', (xs[i]'hi).2)) :=
    Entails.of_eq (ptsToPod16_eq_pair64 _ _ (lo', (xs[i]'hi).2)).symm
  ipm enter as [hLo, hHi, hWand, hF]
  ipm have [hElem] consuming [hLo, hHi] by hPair
  ipm have [hArr] consuming [hElem, hWand] by close_pod16_focus base .full xs i (lo', (xs[i]'hi).2)
  ipm frame!

/-- Step a `.w64` store of the high word (`+8`) of element `i`, updating `xs` to
    `xs.set i ((xs[i]'hi).1, hi')`. -/
theorem wpOps_store_pod16_hi {A : V4Arch SepProp}
    (hLogic : A.logic = arm64V4Arch.logic := by rfl)
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {xs : List Pod16} {i : Nat} {hi' : BitVec 64} {F : SepProp}
    (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (16 * i) + 8#64)
    (hVal : envGet env valVar = .int .w64 hi')
    (hCont : (ptsTo base .full (pod16ListBytes (xs.set i ((xs[i]'hi).1, hi'))) ∗ F) ⊢
      wpOps A .erased envCtx cfg ab onExit rest env k) :
    (ptsTo base .full (pod16ListBytes xs) ∗ F) ⊢
      wpOps A .erased envCtx cfg ab onExit (.store .w64 addrVar valVar :: rest) env k := by
  refine (sep_mono_l' (pod16Array_focus_elem base .full xs i hi hBound)).trans ?_
  rw [ptsToPod16_eq_pair64]
  refine Entails.trans (Q := ptsTo (base + BitVec.ofNat 64 (16 * i) + 8#64) .full (Arm64.leBytes64 (xs[i]'hi).2) ∗
    (ptsToU64 (base + BitVec.ofNat 64 (16 * i)) .full (xs[i]'hi).1 ∗
      (∀ₛ w : Pod16, ptsTo (base + BitVec.ofNat 64 (16 * i)) .full (pod16Bytes w) -∗
        ptsTo base .full (pod16ListBytes (xs.set i w))) ∗ F)) (by simp only [ptsToU64]; sep_perm) ?_
  refine wpOps_store_exact_arm64 hLogic hAddr hVal (by simp [Arm64.leBytes64]) ?_
  have hEnc : Val.encodeLE .w64 (.int .w64 hi') = Arm64.leBytes64 hi' := by simp [Val.encodeLE]
  rw [hEnc]
  refine Entails.trans ?_ hCont
  have hPair : ptsToU64 (base + BitVec.ofNat 64 (16 * i)) .full (xs[i]'hi).1 ∗
      ptsTo (base + BitVec.ofNat 64 (16 * i) + 8#64) .full (Arm64.leBytes64 hi') ⊢
      ptsTo (base + BitVec.ofNat 64 (16 * i)) .full (pod16Bytes ((xs[i]'hi).1, hi')) :=
    Entails.of_eq (ptsToPod16_eq_pair64 _ _ ((xs[i]'hi).1, hi')).symm
  ipm enter as [hHi, hLo, hWand, hF]
  ipm have [hElem] consuming [hLo, hHi] by hPair
  ipm have [hArr] consuming [hElem, hWand] by close_pod16_focus base .full xs i ((xs[i]'hi).1, hi')
  ipm frame!

/-- Step a read-only `.w8` (`ldrb`) load from `reader.mem` at `s.1 + i` via ramified single-byte
    focus, leaving `reader.mem` completely intact. -/
theorem wpOps_load_reader_byte {A : V4Arch SepProp}
    (hLogic : A.logic = arm64V4Arch.logic := by rfl)
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {reader : SliceBytesReader} {s : Pod16} {i : Nat} {F : SepProp}
    (hv : reader.valid s) (hi : i < s.2.toNat)
    (hAddr : (envGet env addrVar).as64 = s.1 + BitVec.ofNat 64 i)
    (hCont : (reader.mem ∗ F) ⊢
      wpOps A .erased envCtx cfg ab onExit rest
        (.int .w8 ((reader.bytesOf s)[i]'(by rw [reader.len_eq s hv]; exact hi)) :: env) k) :
    (reader.mem ∗ F) ⊢
      wpOps A .erased envCtx cfg ab onExit (.load .w8 addrVar :: rest) env k := by
  obtain ⟨dq, hFocus⟩ := reader.byte_read s i hi hv
  let b : BitVec 8 := (reader.bytesOf s)[i]'(by rw [reader.len_eq s hv]; exact hi)
  refine (sep_mono_l' hFocus).trans ?_
  refine Entails.trans (Q := ptsTo (s.1 + BitVec.ofNat 64 i) dq [b] ∗
    ((ptsTo (s.1 + BitVec.ofNat 64 i) dq [b] -∗ reader.mem) ∗ F)) (by sep_perm) ?_
  refine wpOps_load_exact_arm64 hLogic hAddr rfl ?_
  have hDec : Val.decodeLE .w8 [b] = .int .w8 b := by
    simp [Val.decodeLE]
  rw [hDec]
  refine Entails.trans ?_ hCont
  ipm enter as [hByte, hWand, hF]
  ipm have [hMem] consuming [hByte, hWand] by
    sepImp_mp_symm (ptsTo (s.1 + BitVec.ofNat 64 i) dq [b]) reader.mem
  ipm frame!

/-! ## 3. Shared Pure Sorting & Partitioning Glue -/

theorem valid_of_perm {α : Type} {valid : α → Prop} {xs xs' : List α}
    (hvalid : ∀ x ∈ xs, valid x) (hperm : xs'.Perm xs) :
    ∀ x ∈ xs', valid x :=
  fun x hx => hvalid x (hperm.subset hx)

theorem isPartitionedAt_of_partRight {α : Type} {lt : α → α → Bool}
    (hord : StrictWeakOrder lt) {xs : List α} {pivot : α} {k : Nat}
    (hk : k < xs.length) (hpiv : xs[k]'hk = pivot)
    (hpr : IsPartRightResult lt xs pivot k) :
    IsPartitionedAt lt xs k := by
  refine ⟨hk, ?_, ?_⟩
  · intro _ i hi hilt
    rw [hpiv]
    exact hord.le_of_lt (hpr.2.1 i hi hilt)
  · intro _ j hj hkj
    rw [hpiv]
    exact hpr.2.2 j hj (Nat.le_of_lt hkj)

/-- After `__partition_with_equals_on_left` when `pivot` equals the left sentinel `sentVal`,
    every element in `xs'.take r` is equivalent to `pivot` (hence already sorted), and every
    element in `xs'.drop r` is strictly greater than `pivot` (hence `pivot = xs'[r-1]` is a
    valid left sentinel for the right tail `xs'.drop r`). -/
theorem partLeft_sentinel_join {α : Type} {lt : α → α → Bool}
    (hord : StrictWeakOrder lt) {orig xs' rightS : List α} {sentVal pivot : α} {r : Nat}
    (hperm : xs'.Perm orig)
    (hsent : ∀ x ∈ orig, lt x sentVal = false)
    (hpiv_le : lt sentVal pivot = false)
    (hr2 : r ≤ xs'.length)
    (hpl : IsPartLeftResult lt xs' pivot r)
    (hR_perm : rightS.Perm (xs'.drop r))
    (hR_sort : SortedBy lt rightS) :
    (xs'.take r ++ rightS).Perm orig ∧ SortedBy lt (xs'.take r ++ rightS) := by
  have hPermOut : (xs'.take r ++ rightS).Perm orig := by
    have h1 : (xs'.take r ++ rightS).Perm (xs'.take r ++ xs'.drop r) :=
      List.Perm.append_left _ hR_perm
    rw [List.take_append_drop] at h1
    exact h1.trans hperm
  have hLeftEquiv : ∀ a ∈ xs'.take r, lt a pivot = false ∧ lt pivot a = false := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hiLen : i < xs'.length := by
      have : (xs'.take r).length = r := by simp [List.length_take]; omega
      omega
    have hir : i < r := by
      have : (xs'.take r).length = r := by simp [List.length_take]; omega
      omega
    rw [List.getElem_take]
    have hmemOrig : xs'[i]'hiLen ∈ orig := hperm.subset (List.getElem_mem hiLen)
    have hgeSent : lt (xs'[i]'hiLen) sentVal = false := hsent _ hmemOrig
    have hlePiv : lt pivot (xs'[i]'hiLen) = false := hpl.2.1 i hiLen hir
    have hgePiv : lt (xs'[i]'hiLen) pivot = false := hord.le_trans hpiv_le hgeSent
    exact ⟨hgePiv, hlePiv⟩
  have hLeftSort : SortedBy lt (xs'.take r) :=
    sortedBy_all_equiv hord hLeftEquiv
  have hCross : ∀ a ∈ xs'.take r, ∀ b ∈ rightS, lt b a = false := by
    intro a ha b hb
    have hbDrop : b ∈ xs'.drop r := hR_perm.subset hb
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hbDrop
    rw [List.getElem_drop]
    have hjLen : r + j < xs'.length := by
      have : (xs'.drop r).length = xs'.length - r := List.length_drop
      omega
    have hPivLtB : lt pivot (xs'[r + j]'hjLen) = true := hpl.2.2 (r + j) hjLen (by omega)
    have haLePiv : lt pivot a = false := (hLeftEquiv a ha).2
    have hALtB : lt a (xs'[r + j]'hjLen) = true := hord.lt_of_le_of_lt haLePiv hPivLtB
    exact hord.le_of_lt hALtB
  exact ⟨hPermOut, sortedBy_append_all_le hLeftSort hR_sort hCross⟩

theorem partLeft_right_sentinel {α : Type} {lt : α → α → Bool}
    (hord : StrictWeakOrder lt) {xs' : List α} {pivot : α} {r : Nat}
    (hpl : IsPartLeftResult lt xs' pivot r) :
    ∀ x ∈ xs'.drop r, lt x pivot = false := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  rw [List.getElem_drop]
  have hjLen : r + j < xs'.length := by
    have : (xs'.drop r).length = xs'.length - r := List.length_drop
    omega
  exact hord.le_of_lt (hpl.2.2 (r + j) hjLen (by omega))

end VerifiedLibraries.Libcxx.Sort

end
