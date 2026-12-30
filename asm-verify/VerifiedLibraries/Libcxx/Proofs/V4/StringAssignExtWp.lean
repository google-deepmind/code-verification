/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Generated.StringAssignExtDecomp
public import ProofLib.Arm64.V5
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.MuslRust.Proofs.Contracts

import ProofLib.Core.Pure.Bytes
import ProofLib.Arm64.Sep.Tactics

/-!
# ProofLib V5 Tier-0 (`MidProg`) WP Proof for `basic_string<char>::__assign_external(const char*, size_t)`

Proves the complete V5 `wpProgCall` body theorem for `stringAssignExt_l2` across all four
control-flow paths (SSO in-place, Long in-place, SSO heap growth, Long heap growth + `_ZdlPvm`),
together with shared `V4CallSpec` adapters (`_Znwm`, `memcpy`/`memmove`, `_ZdlPvm`) and pure
layout/capacity helpers reused by `StringAppendFillWp`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.CxxAbi VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx.Generated.StringAssignExtDecomp

/-! ## 1. Public `MidProg`, Materialized SSO Predicate, & V5 Callee Adapters -/

public section

/-- Single-function V5 `MidProg` containing `stringAssignExt_l2` at `sym = 4`, `cc = 0`. -/
@[expose] def assignExtProg : MidProg :=
  MidProg.add MidProg.empty 4 { fn := stringAssignExt_l2, cc := 0 }

/-- Materialized owning SSO representation of `std::string` at `strPtr` (`bs.length ≤ 22`,
    `slack.length = 22 - bs.length`), obtained by materializing the `ptsToUninit` slack bytes
    in `LibcxxStringSsoAt` at the `Reaches` boundary before entering `wpProgCall`. -/
@[expose] def LibcxxStringSsoMatAt (strPtr : BitVec 64) (bs slack : List (BitVec 8)) : SepProp :=
  ⌜bs.length ≤ 22 ∧ slack.length = 22 - bs.length⌝ ∗
  ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
  ptsTo (strPtr + 1#64) .full bs ∗
  ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
  ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack

/-- Materialized owning `std::string` at `strPtr` (either materialized SSO or Long). -/
@[expose] def LibcxxStringMatAt (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  (∃ₛ slack : List (BitVec 8), LibcxxStringSsoMatAt strPtr bs slack) ∨ₛ
  (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64, LibcxxStringLongAt block strPtr bs cap dataPtr)

/-- Shared `bupd` elimination step before a V5 `MidProg` `.call`. -/
theorem wpProgOps_call_bupd_step {P Q : SepProp} {P_prog : MidProg} {ext : arm64V4Arch.EnvCtx}
    {cfg : arm64V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (hUpd : P ⊢ |==> Q)
    (hCont : Q ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg onExit) .erased
      ext cfg ab onExit (.call sym cc argVars :: rest) env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg onExit) .erased
      ext cfg ab onExit (.call sym cc argVars :: rest) env k :=
  Entails.trans hUpd (Entails.trans (bupd_mono hCont)
    (instElimBupdWpOpsProgCall arm64V4Arch P_prog ext cfg ab onExit sym cc argVars rest env k).elim_bupd)

/-- Shared `bupd` elimination step before a V5 `MidProg` `.store`. -/
theorem wpProgOps_store_bupd_step {P Q : SepProp} {P_prog : MidProg} {ext : arm64V4Arch.EnvCtx}
    {cfg : arm64V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (hUpd : P ⊢ |==> Q)
    (hCont : Q ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg onExit) .erased
      ext cfg ab onExit (.store w addrVar valVar :: rest) env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg onExit) .erased
      ext cfg ab onExit (.store w addrVar valVar :: rest) env k :=
  Entails.trans hUpd (Entails.trans (bupd_mono hCont)
    (instElimBupdWpOpsStore (A := progArch arm64V4Arch .erased P_prog ext cfg onExit)
      ext cfg ab onExit w addrVar valVar rest env k).elim_bupd)

/-- V5 `V4CallSpec` for `operator new(size_t)` (`_Znwm`, `1` arg, `1` ret). -/
@[expose] def cxxNewV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 1 1
    (fun
      | [sz] =>
          let req := max sz.toNat 1
          ⌜req ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            Mallocng.Pure.mallocPhysCost req ≤ physAvail ∧
            Mallocng.Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
          heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun args rets =>
      match args, rets with
      | [sz], [ptr] =>
          let req := max sz.toNat 1
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
            ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr req ∗
          block ptr req ∗
          heap (physAvail - Mallocng.Pure.mallocPhysCost req)
            (slotsAvail - Mallocng.Pure.mallocSlotsCost req)
      | _, _ => ⌜False⌝)

/-- V5 `V4CallSpec` for disjoint `memcpy`/`memmove(dst, src, n)` (`3` args, `1` ret). -/
@[expose] def memcpyV4Spec (dq : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 2 3 1
    (fun
      | [dst, src, len] =>
          ⌜srcBs.length = len.toNat ∧
            dst.toNat + len.toNat ≤ 2 ^ 64 ∧
            src.toNat + len.toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit dst len.toNat ∗
          ptsTo src dq srcBs
      | _ => ⌜False⌝)
    (fun args rets =>
      match args, rets with
      | [dst, src, _], [rv] =>
          ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜rv = dst⌝
      | _, _ => ⌜False⌝)

/-- V5 `V4CallSpec` for `operator delete(ptr, size)` (`_ZdlPvm`, `2` args, `0` rets). -/
@[expose] def freeBlockV4Spec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (cap physAfter slotsAfter : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 3 2 0
    (fun
      | [p, _] =>
          ⌜p = ptr ∧ ptr ≠ 0#64⌝ ∗
          ptsToUninit ptr cap ∗
          block ptr cap ∗
          heap physAfter slotsAfter
      | _ => ⌜False⌝)
    (fun _ _ => heap (physAfter + Mallocng.Pure.freePhysRefund cap) slotsAfter)

theorem fnSpecAt_cxxNewV4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail newStack : Nat)
    (hOk : AbiCallOk onExit entry ctx (cxxNewNonOomSpec heap block physAvail slotsAvail newStack)) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 1 1 newStack .sysv)
        (cxxNewV4Spec heap block physAvail slotsAvail)) :=
  fnSpecAt_of_abiCallOk_gpr (nArgs := 1) (nRets := 1) (stackNeed := newStack)
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hOk

theorem fnSpecAt_memcpyV4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hOk : AbiCallOk onExit entry ctx (memcpyUninitSpec dq srcBs)) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) (memcpyV4Spec dq srcBs)) :=
  fnSpecAt_of_abiCallOk_gpr (nArgs := 3) (nRets := 1) (stackNeed := 0)
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hOk

theorem fnSpecAt_freeBlockV4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (cap physAfter slotsAfter deleteStack : Nat)
    (hOk : AbiCallOk onExit entry ctx
      (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 2 0 deleteStack .sysv)
        (freeBlockV4Spec heap block ptr cap physAfter slotsAfter)) :=
  fnSpecAt_of_abiCallOk_gpr (nArgs := 2) (nRets := 0) (stackNeed := deleteStack)
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hOk

/-! ## 2. Pure BitVec, Capacity, & Memory Layout Helpers -/

@[expose] def assignGrowCap (oldCap newLen : Nat) : Nat :=
  Pure.alignAllocSize (max newLen (2 * oldCap))

theorem assignGrowCap_eq {oldCap newLen : Nat} (hold : 22 ≤ oldCap) :
    assignGrowCap oldCap newLen = (max newLen (2 * oldCap) / 8 + 1) * 8 := by
  unfold assignGrowCap Pure.alignAllocSize Pure.alignUp8
  have hge : 44 ≤ max newLen (2 * oldCap) := by omega
  have hne : (max newLen (2 * oldCap) + 1 + 7) / 8 * 8 ≠ 24 := by omega
  rw [ite_eq_right hne]; omega

theorem assignGrowCap_ge_48 {oldCap newLen : Nat} (hold : 22 ≤ oldCap) :
    48 ≤ assignGrowCap oldCap newLen := by
  rw [assignGrowCap_eq hold]; omega

theorem assignGrowCap_even (oldCap newLen : Nat) :
    assignGrowCap oldCap newLen % 2 = 0 :=
  Pure.alignAllocSize_even _

theorem assignGrowCap_gt_newLen (oldCap newLen : Nat) :
    newLen < assignGrowCap oldCap newLen := by
  have := Pure.alignAllocSize_ge (max newLen (2 * oldCap))
  unfold assignGrowCap; omega

theorem assignGrowCap_le_bound {oldCap newLen : Nat} (hgt : oldCap < newLen) :
    assignGrowCap oldCap newLen ≤ Pure.alignAllocSize (2 * newLen) := by
  unfold assignGrowCap Pure.alignAllocSize Pure.alignUp8
  have hle : max newLen (2 * oldCap) ≤ 2 * newLen := by omega
  split <;> split <;> omega

theorem bv64_add_ofNat_assoc (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem bv64_add_1_comm (a : BitVec 64) (n : Nat) :
    a + 1#64 + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (n + 1) := by
  have h := bv64_add_ofNat_assoc a 1 n; rw [Nat.add_comm 1 n] at h; exact h

theorem bv64_and_not7_toNat (x : BitVec 64) :
    (x &&& 0xfffffffffffffff8#64).toNat = (x.toNat / 8) * 8 := by
  have hmask : (0xfffffffffffffff8#64 : BitVec 64) = ~~~7#64 := by decide
  rw [hmask]
  have h : (x &&& ~~~7#64) = (x >>> 3) <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight]
    match i with
    | 0 => simp [hi]
    | 1 => simp [hi]
    | 2 => simp [hi]
    | k + 3 =>
      have hk : (7#64 : BitVec 64).getLsbD (k + 3) = false := by
        simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 8 ≤ 2 ^ (k + 3) := by
          simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 3 ≤ k + 3)
        have hdiv : 7 % 2 ^ 64 / 2 ^ (k + 3) = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv]
      have hge : ¬ (k + 3 < 3) := by omega
      have hadd : k + 3 - 3 = k := by omega
      have hcomm : 3 + k = k + 3 := by omega
      simp [hi, hge, hadd, hcomm]; intro _; exact hk
  rw [h, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
  have hlt : (x.toNat / 8) * 8 < 2 ^ 64 := by have := x.isLt; omega
  simpa [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq] using Nat.mod_eq_of_lt hlt

theorem bv64_mask_even_long {cap : Nat} (heven : cap % 2 = 0) (hlt : cap < 2 ^ 64) :
    (BitVec.ofNat 64 cap ||| 1#64) &&& 0xfffffffffffffffe#64 = BitVec.ofNat 64 cap := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  match i with
  | 0 =>
    have h0 : (BitVec.ofNat 64 cap).getLsbD 0 = false := by
      rw [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.testBit_zero]
      simp [heven]
    rw [h0]; rfl
  | k + 1 =>
    have h1 : (1#64 : BitVec 64).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ≤ 2 ^ (k + 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ k + 1)
      have hdiv : 1 % 2 ^ 64 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
    have hm : (0xfffffffffffffffe#64 : BitVec 64).getLsbD (k + 1) = true := by
      have hne : (0xfffffffffffffffe#64 : BitVec 64) = ~~~1#64 := by decide
      rw [hne, BitVec.getLsbD_not]; simp [hi]
    simp [h1, hm]

theorem long_w0_and1 (cap : Nat) : (BitVec.ofNat 64 cap ||| 1#64) &&& 1#64 = 1#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases i with
  | zero => simp
  | succ k =>
    have h1 : (1#64 : BitVec 64).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ≤ 2 ^ (k + 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ k + 1)
      have hdiv : 1 % 2 ^ 64 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
    simp [h1]

theorem long_b0_and1 (cap : Nat) :
    ((BitVec.ofNat 64 cap ||| 1#64).truncate 8).zeroExtend 32 &&& 1#32 = 1#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or]
  cases i with
  | zero => simp
  | succ k =>
    have h1 : (1#32 : BitVec 32).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ≤ 2 ^ (k + 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ k + 1)
      have hdiv : 1 % 2 ^ 32 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
    simp [h1]

theorem sso_b0_and1 {len : Nat} (_hlen : len ≤ 22) :
    (BitVec.ofNat 8 (len * 2)).zeroExtend 32 &&& 1#32 = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
  have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
  rw [h1, h0, Nat.and_one_is_mod]; omega

theorem sso_b0_and1_64 {len : Nat} (_hlen : len ≤ 22) :
    (BitVec.ofNat 8 (len * 2)).zeroExtend 64 &&& 1#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
  rw [h1, h0, Nat.and_one_is_mod]; omega

theorem long_b0_and1_64 (cap : Nat) :
    ((BitVec.ofNat 64 cap ||| 1#64).truncate 8).zeroExtend 64 &&& 1#64 = 1#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or]
  cases i with
  | zero => simp
  | succ k =>
    have h1 : (1#64 : BitVec 64).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ≤ 2 ^ (k + 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ k + 1)
      have hdiv : 1 % 2 ^ 64 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
    simp [h1]

theorem sso_lsl1_byte {n : Nat} (_hle : n ≤ 22) :
    ((BitVec.ofNat 64 n).truncate 32 <<< 1).truncate 8 = BitVec.ofNat 8 (n * 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  omega

@[expose] def ssoBytes24 (bs slack : List (BitVec 8)) : List (BitVec 8) :=
  [BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slack

theorem ssoBytes24_length {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (ssoBytes24 bs slack).length = 24 := by
  simp only [ssoBytes24, List.length_append, List.length_singleton]; omega

theorem ssoBytes24_word0_trunc8 {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0).truncate 8 = BitVec.ofNat 8 (bs.length * 2) := by
  have h24 := ssoBytes24_length hlen hslack
  have hb0 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := ssoBytes24 bs slack) (off := 0) (by omega)
  have hhead : (Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0)).head? =
      (((ssoBytes24 bs slack).drop 0).take 8).head? := by rw [hb0]
  simp only [Arm64.leBytes64, ssoBytes24, List.head?_cons, List.drop_zero,
    List.take_succ_cons, List.cons_append, List.nil_append] at hhead
  exact Option.some.inj hhead

theorem ssoBytes24_word0_and1 {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0 &&& 1#64 = 0#64 := by
  have h24 := ssoBytes24_length hlen hslack
  have hlong := Pure.isLongWord_word64OfBytesLE (bs := ssoBytes24 bs slack) (by omega)
  have hb0 : (ssoBytes24 bs slack)[0]'(by omega) = BitVec.ofNat 8 (bs.length * 2) := by
    simp [ssoBytes24]
  rw [hb0] at hlong
  have hf : Pure.isLongTag (BitVec.ofNat 8 (bs.length * 2)) = false := by
    simpa [Pure.ssoHeaderByte] using Pure.isLongTag_ssoHeaderByte bs.length
  rw [hf] at hlong
  have hlsb : (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0).getLsbD 0 = false := by
    rw [← Pure.isLongWord_eq_getLsbD]; exact hlong
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and]
  cases i with
  | zero => rw [hlsb]; rfl
  | succ k =>
    have h1 : (1#64 : BitVec 64).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ≤ 2 ^ (k + 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ k + 1)
      have hdiv : 1 % 2 ^ 64 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
    simp [h1]

theorem ssoMat_eq_ptsTo24 (strPtr : BitVec 64) {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
      ptsTo (strPtr + 1#64) .full bs ∗
      ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
      ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) =
      ptsTo strPtr .full (ssoBytes24 bs slack) := by
  unfold ssoBytes24 ptsToU8
  rw [ptsTo_append (by simp; omega), ptsTo_append (by simp; omega), ptsTo_append (by simp; omega)]
  simp only [List.length_append, List.length_singleton]
  have h1 : strPtr + BitVec.ofNat 64 1 = strPtr + 1#64 := rfl
  have h2 : 1 + bs.length = bs.length + 1 := by omega
  have h3 : 1 + bs.length + 1 = bs.length + 2 := by omega
  rw [h1, h3, h2]
  exact Entails.antisymm (by sep_perm) (by sep_perm)

theorem ptsTo24_eq_three_u64 (strPtr : BitVec 64) {bs : List (BitVec 8)} (h24 : bs.length = 24) :
    ptsTo strPtr .full bs =
      (ptsToU64 strPtr .full (Arm64.word64OfBytesLE bs 0) ∗
       ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE bs 8) ∗
       ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE bs 16)) := by
  have hsp : bs = bs.take 8 ++ ((bs.drop 8).take 8 ++ bs.drop 16) := by
    have h1 := (List.take_append_drop 8 bs).symm
    have h2 := (List.take_append_drop 8 (bs.drop 8)).symm
    rw [List.drop_drop] at h2
    rw [h2] at h1; exact h1
  have hw0 : bs.take 8 = Arm64.leBytes64 (Arm64.word64OfBytesLE bs 0) := by
    simpa using (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)).symm
  have hw1 : (bs.drop 8).take 8 = Arm64.leBytes64 (Arm64.word64OfBytesLE bs 8) :=
    (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 8) (by omega)).symm
  have hw2 : bs.drop 16 = Arm64.leBytes64 (Arm64.word64OfBytesLE bs 16) := by
    have ht : (bs.drop 16).take 8 = bs.drop 16 := List.take_of_length_le (by simp [h24])
    rw [← ht]
    exact (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 16) (by omega)).symm
  have hlen1 : (bs.take 8).length = 8 := by rw [List.length_take, h24]; rfl
  have hlen2 : ((bs.drop 8).take 8).length = 8 := by rw [List.length_take, List.length_drop, h24]; rfl
  have hlen3 : (bs.drop 16).length = 8 := by rw [List.length_drop, h24]
  have h8 : strPtr + BitVec.ofNat 64 8 = strPtr + 8#64 := rfl
  have h16 : strPtr + 8#64 + BitVec.ofNat 64 8 = strPtr + 16#64 := bv64_add_ofNat_assoc strPtr 8 8
  calc ptsTo strPtr .full bs
      = ptsTo strPtr .full (bs.take 8 ++ ((bs.drop 8).take 8 ++ bs.drop 16)) :=
        congrArg (ptsTo strPtr .full) hsp
    _ = ptsTo strPtr .full (bs.take 8) ∗
        (ptsTo (strPtr + 8#64) .full ((bs.drop 8).take 8) ∗ ptsTo (strPtr + 16#64) .full (bs.drop 16)) := by
        rw [ptsTo_append (by simp [hlen1, hlen2, hlen3]), hlen1, h8,
            ptsTo_append (by omega), hlen2, h16]
    _ = _ := by rw [hw0, hw1, hw2]; unfold ptsToU64; exact Entails.antisymm (by sep_perm) (by sep_perm)

theorem ptsTo_merge_uninit {a b : BitVec 64} {xs : List (BitVec 8)} {m outCap : Nat}
    (haddr : a + BitVec.ofNat 64 xs.length = b) (hsum : xs.length + m = outCap)
    (h64 : outCap ≤ 2 ^ 64) :
    (ptsTo a .full xs ∗ ptsToUninit b m) ⊢ |==> ptsToUninit a outCap := by
  subst haddr hsum
  refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full a xs) (Entails.refl _)) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  rw [← ptsToUninit_add h64]; exact Entails.refl _

theorem uninit_split3 {ptr : BitVec 64} {len cap : Nat}
    (hlt : len < cap) (h64 : cap ≤ 2 ^ 64) :
    ptsToUninit ptr cap =
      (ptsToUninit ptr len ∗
       ptsToUninit (ptr + BitVec.ofNat 64 len) 1 ∗
       ptsToUninit (ptr + BitVec.ofNat 64 (len + 1)) (cap - (len + 1))) := by
  have h1 : cap = len + (cap - len) := by omega
  have h2 : cap - len = 1 + (cap - (len + 1)) := by omega
  calc ptsToUninit ptr cap
      = ptsToUninit ptr (len + (cap - len)) := congrArg (ptsToUninit ptr) h1
    _ = ptsToUninit ptr len ∗ ptsToUninit (ptr + BitVec.ofNat 64 len) (cap - len) :=
        ptsToUninit_add (by omega)
    _ = ptsToUninit ptr len ∗
        (ptsToUninit (ptr + BitVec.ofNat 64 len) 1 ∗
         ptsToUninit (ptr + BitVec.ofNat 64 (len + 1)) (cap - (len + 1))) := by
        congr 1
        calc ptsToUninit (ptr + BitVec.ofNat 64 len) (cap - len)
            = ptsToUninit (ptr + BitVec.ofNat 64 len) (1 + (cap - (len + 1))) :=
              congrArg (ptsToUninit _) h2
          _ = ptsToUninit (ptr + BitVec.ofNat 64 len) 1 ∗
              ptsToUninit (ptr + BitVec.ofNat 64 len + BitVec.ofNat 64 1) (cap - (len + 1)) :=
              ptsToUninit_add (by omega)
          _ = _ := by rw [bv64_add_ofNat_assoc]

theorem heap_pack_exists {heap : Nat → Nat → SepProp} (p s : Nat) :
    heap p s ⊢ (∃ₛ phys' slots', heap phys' slots') :=
  Entails.trans (sepExists_intro (fun s' => heap p s') s)
    (sepExists_intro (fun p' => ∃ₛ s', heap p' s') p)

theorem eval_grow_cap_bv {curCap newLen : Nat}
    (hcur_ge : 22 ≤ curCap) (hcur_lt : curCap < newLen)
    (hmax : Pure.alignAllocSize (2 * newLen) ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    let curBv := BitVec.ofNat 64 curCap
    let lenBv := BitVec.ofNat 64 newLen
    let dbl := curBv <<< 1
    let m := if dbl.ult lenBv then lenBv else dbl
    let rounded := (m &&& 0xfffffffffffffff8#64) + 8#64
    let hiMask := 0x7ffffffffffffff3#64
    let clamped := if hiMask.ult curBv then 0xfffffffffffffff8#64 else rounded
    (if clamped == 24#64 then 26#64 else clamped) =
      BitVec.ofNat 64 (assignGrowCap curCap newLen) := by
  dsimp only
  have hmax_num : Mallocng.Pure.MAX_MALLOC_REQ = 20 * (2 ^ 30) := rfl
  have hlen_lt_max : newLen ≤ Mallocng.Pure.MAX_MALLOC_REQ := by
    have := Pure.alignAllocSize_ge (2 * newLen); omega
  have hdbl : BitVec.ofNat 64 curCap <<< 1 = BitVec.ofNat 64 (2 * curCap) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.shiftLeft_eq]; omega
  rw [hdbl]
  have hm : (if (BitVec.ofNat 64 (2 * curCap)).ult (BitVec.ofNat 64 newLen)
      then BitVec.ofNat 64 newLen else BitVec.ofNat 64 (2 * curCap)) =
      BitVec.ofNat 64 (max newLen (2 * curCap)) := by
    rw [BitVec.ult]
    simp only [BitVec.toNat_ofNat]
    have h1 : 2 * curCap < 2 ^ 64 := by omega
    have h2 : newLen < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    by_cases h : 2 * curCap < newLen
    · simp [h, Nat.max_eq_left (by omega : 2 * curCap ≤ newLen)]
    · simp [h, Nat.max_eq_right (by omega : newLen ≤ 2 * curCap)]
  rw [hm]
  have hround : (BitVec.ofNat 64 (max newLen (2 * curCap)) &&& 0xfffffffffffffff8#64) + 8#64 =
      BitVec.ofNat 64 (assignGrowCap curCap newLen) := by
    rw [assignGrowCap_eq hcur_ge]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv64_and_not7_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hm_lt : max newLen (2 * curCap) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hm_lt, BitVec.toNat_ofNat]
    have hcap_lt : (max newLen (2 * curCap) / 8 + 1) * 8 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hcap_lt]
    omega
  rw [hround]
  have hnot_hi : (0x7ffffffffffffff3#64 : BitVec 64).ult (BitVec.ofNat 64 curCap) = false := by
    rw [BitVec.ult]
    have h1 : (0x7ffffffffffffff3#64 : BitVec 64).toNat = 0x7ffffffffffffff3 := rfl
    rw [h1, BitVec.toNat_ofNat]; simp; omega
  rw [hnot_hi]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hne24 : (BitVec.ofNat 64 (assignGrowCap curCap newLen) == 24#64) = false := by
    have hge := assignGrowCap_ge_48 (newLen := newLen) hcur_ge
    have hle := assignGrowCap_le_bound hcur_lt
    rw [beq_eq_false_iff_ne]
    intro h
    have hto := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at hto
    have h24 : (24#64 : BitVec 64).toNat = 24 := rfl
    omega
  rw [hne24]; rfl

end -- public section

private theorem bv8_zext64_trunc32 (b : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 b) = BitVec.zeroExtend 32 b := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]

private theorem bv32_zext64_trunc8 (x : BitVec 32) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 x) = BitVec.truncate 8 x := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]

private theorem bv64_ule_and_ne (a b : BitVec 64) :
    (a.ule b && !(b == a)) = a.ult b := by
  by_cases h : a.toNat < b.toNat
  · have hle : a.ule b = true := by simp [BitVec.ule]; omega
    have hne : (b == a) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; subst heq; omega
    have hlt : a.ult b = true := by simp [BitVec.ult]; omega
    simp [hle, hne, hlt]
  · have hlt : a.ult b = false := by simp [BitVec.ult]; omega
    by_cases heq : b = a
    · subst heq; simp [hlt]
    · have hle : a.ule b = false := by
        simp [BitVec.ule]
        have : b.toNat ≠ a.toNat := fun h' => heq (BitVec.eq_of_toNat_eq h')
        omega
      simp [hle, hlt]

private theorem bv64_sub_eq_zero_iff (a b : BitVec 64) :
    (a - b == 0#64) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : (a - b == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      exact h (by rw [← BitVec.sub_add_cancel a b, heq, BitVec.zero_add])
    simp [hne, beq_eq_false_iff_ne.mpr h]

/-! ## 3. V5 `MidProg` Body Proofs (`stringAssignExt_wpProgCall`) -/

private theorem assignExt_sso_wp
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (oldBs newBs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (strPtr srcPtr : BitVec 64)
    (hSrc64 : srcPtr.toNat + newBs.length ≤ 2 ^ 64) (hnewLen_lt64 : newBs.length < 2 ^ 64)
    (hguard : 22 < newBs.length →
      ∀ c : Nat, c ≤ Pure.alignAllocSize (2 * newBs.length) →
        c ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
        Mallocng.Pure.mallocPhysCost c ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost c ≤ slotsAvail)
    (hNew : arm64V4Arch.hasCall ext 0 1 (cxxNewV4Spec heap block physAvail slotsAvail))
    (hMemcpy : arm64V4Arch.hasCall ext 1 2 (memcpyV4Spec dq newBs))
    (hMemmove : arm64V4Arch.hasCall ext 3 2 (memcpyV4Spec dq newBs))
    (slack : List (BitVec 8)) :
    (LibcxxStringSsoMatAt strPtr oldBs slack ∗ ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail) ⊢
      wpFnTerm (progArch arm64V4Arch .erased assignExtProg ext cfg onExit) .erased ext cfg
        stringAssignExt_l2 ab
        (fun rets => |==> (emp ∗ matchGprList 1 rets fun
          | [rv] => ⌜rv = strPtr⌝ ∗ LibcxxStringAt block strPtr newBs ∗ ptsTo srcPtr dq newBs ∗
              (∃ₛ phys' slots', heap phys' slots')
          | _ => ⌜False⌝))
        (fun rets => |==> (emp ∗ matchGprList 1 rets fun
          | [rv] => ⌜rv = strPtr⌝ ∗ LibcxxStringAt block strPtr newBs ∗ ptsTo srcPtr dq newBs ∗
              (∃ₛ phys' slots', heap phys' slots')
          | _ => ⌜False⌝))
        onExit
        [.int .w64 strPtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 newBs.length)] := by
  let post : List Val → SepProp := fun rets => |==> (emp ∗ matchGprList 1 rets fun
    | [rv] => ⌜rv = strPtr⌝ ∗ LibcxxStringAt block strPtr newBs ∗ ptsTo srcPtr dq newBs ∗
        (∃ₛ phys' slots', heap phys' slots')
    | _ => ⌜False⌝)
  change _ ⊢ wpFnTerm (progArch arm64V4Arch .erased assignExtProg ext cfg onExit) .erased ext cfg
    stringAssignExt_l2 ab post post onExit _
  unfold LibcxxStringSsoMatAt
  refine Entails.trans (Q := ⌜oldBs.length ≤ 22 ∧ slack.length = 22 - oldBs.length⌝ ∗
      (ptsToU8 strPtr .full (BitVec.ofNat 8 (oldBs.length * 2)) ∗
        ptsTo (strPtr + 1#64) .full oldBs ∗
        ptsToU8 (strPtr + BitVec.ofNat 64 (oldBs.length + 1)) .full 0#8 ∗
        ptsTo (strPtr + BitVec.ofNat 64 (oldBs.length + 2)) .full slack ∗
        ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail))
    (by sep_perm) (pure_sepConj_elim_left fun ⟨holdLen, hslack⟩ => ?_)
  have h24 : (ssoBytes24 oldBs slack).length = 24 := ssoBytes24_length holdLen hslack
  have hSsoEq := ssoMat_eq_ptsTo24 strPtr holdLen hslack
  refine Entails.trans (Q := ptsTo strPtr .full (ssoBytes24 oldBs slack) ∗
      (ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail)) (by rw [← hSsoEq]; sep_perm) ?_
  have hStrVa : ptsTo strPtr .full (ssoBytes24 oldBs slack) ⊢
      ⌜strPtr.toNat + 24 ≤ USER_VA_LIMIT⌝ := by
    have hne : ssoBytes24 oldBs slack ≠ [] := by intro h; simp [h] at h24
    have := ptsTo_va_bound (addr := strPtr) (dq := .full) (bs := ssoBytes24 oldBs slack) hne
    rwa [h24] at this
  refine Entails.trans (sepConj_mono (assert_pure_left hStrVa) (Entails.refl _)) ?_
  refine Entails.trans (Q := ⌜strPtr.toNat + 24 ≤ USER_VA_LIMIT⌝ ∗
      (ptsTo strPtr .full (ssoBytes24 oldBs slack) ∗ ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail))
    (by sep_perm) (pure_sepConj_elim_left fun hStrVa => ?_)
  have hStr64 : strPtr.toNat + 24 ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hStrVa; omega
  let w0 := Arm64.word64OfBytesLE (ssoBytes24 oldBs slack) 0
  let w1 := Arm64.word64OfBytesLE (ssoBytes24 oldBs slack) 8
  let w2 := Arm64.word64OfBytesLE (ssoBytes24 oldBs slack) 16
  have hThree : ptsTo strPtr .full (ssoBytes24 oldBs slack) =
      (ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗
       ptsToU64 (strPtr + 16#64) .full w2) := ptsTo24_eq_three_u64 strPtr h24
  have hw0_t8 : w0.truncate 8 = BitVec.ofNat 8 (oldBs.length * 2) :=
    ssoBytes24_word0_trunc8 holdLen hslack
  have hw0_and1 : w0 &&& 1#64 = 0#64 := ssoBytes24_word0_and1 holdLen hslack
  have hb0_and1 : (BitVec.ofNat 8 (oldBs.length * 2)).zeroExtend 32 &&& 1#32 = 0#32 :=
    sso_b0_and1 holdLen
  have hlenEq : (BitVec.ofNat 64 newBs.length).toNat = newBs.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hnewLen_lt64
  rw [hThree]
  -- Block 0
  prog_steps_block
  rw [hw0_t8]
  simp only [hb0_and1, beq_self_eq_true, ↓reduceIte]
  have hFitsEq : (BitVec.ofNat 64 newBs.length).ule 22#64 = decide (newBs.length ≤ 22) := by
    rw [BitVec.ule, hlenEq]; rfl
  rw [hFitsEq]
  by_cases hnewLe22 : newBs.length ≤ 22
  · -- Block 5 (SSO fast path)
    simp only [decide_eq_true hnewLe22, ↓reduceIte]
    prog_steps_block
    -- Split `ssoBytes24` into byte0, `[1..1+newLen)`, `[1+newLen]`, `[2+newLen..24)`
    let all24 := ssoBytes24 oldBs slack
    have hall24 : all24.length = 24 := h24
    have hspAll : all24 = [all24[0]'(by omega)] ++ (all24.drop 1).take newBs.length ++
        [all24[newBs.length + 1]'(by omega)] ++ all24.drop (newBs.length + 2) := by
      have hA : all24 = all24.take 1 ++ all24.drop 1 := (List.take_append_drop 1 all24).symm
      have hB : all24.drop 1 = (all24.drop 1).take newBs.length ++ (all24.drop 1).drop newBs.length :=
        (List.take_append_drop newBs.length _).symm
      have hC : (all24.drop 1).drop newBs.length =
          ((all24.drop 1).drop newBs.length).take 1 ++ ((all24.drop 1).drop newBs.length).drop 1 :=
        (List.take_append_drop 1 _).symm
      have ht1 : all24.take 1 = [all24[0]'(by omega)] := by simp [all24, ssoBytes24]
      have ht2 : ((all24.drop 1).drop newBs.length).take 1 = [all24[newBs.length + 1]'(by omega)] := by
        rw [List.drop_drop]
        have hidx : newBs.length + 1 < all24.length := by omega
        have hne : all24.drop (1 + newBs.length) ≠ [] := by
          intro he; have := congrArg List.length he; simp [hall24] at this; omega
        match hdrop : all24.drop (1 + newBs.length) with
        | [] => exact (hne hdrop).elim
        | a :: t =>
          have ha : a = all24[newBs.length + 1]'(by omega) := by
            have := congrArg (fun l => l[0]?) hdrop
            simp [List.getElem?_drop, show 1 + newBs.length = newBs.length + 1 by omega,
              List.getElem?_eq_getElem hidx] at this
            exact this.symm
          simp [ha]
      rw [List.append_assoc, List.append_assoc]
      conv => lhs; rw [hA, ht1, hB, hC, ht2, List.drop_drop, List.drop_drop]
      simp only [show 1 + (newBs.length + 1) = newBs.length + 2 by omega]
    have hMidLen : ((all24.drop 1).take newBs.length).length = newBs.length := by
      rw [List.length_take, List.length_drop, hall24]; omega
    have hTailLen : (all24.drop (newBs.length + 2)).length = 22 - newBs.length := by
      rw [List.length_drop, hall24]; omega
    have hb0Eq : all24[0]'(by omega) = BitVec.ofNat 8 (oldBs.length * 2) := by
      simp [all24, ssoBytes24]
    have hSsoSplit : ptsTo strPtr .full all24 =
        (ptsToU8 strPtr .full (BitVec.ofNat 8 (oldBs.length * 2)) ∗
         ptsTo (strPtr + 1#64) .full ((all24.drop 1).take newBs.length) ∗
         ptsTo (strPtr + 1#64 + BitVec.ofNat 64 newBs.length) .full [all24[newBs.length + 1]'(by omega)] ∗
         ptsTo (strPtr + BitVec.ofNat 64 (newBs.length + 2)) .full (all24.drop (newBs.length + 2))) := by
      conv => lhs; rw [hspAll, hb0Eq]
      rw [ptsTo_append (by simp [hTailLen]; omega),
          ptsTo_append (by simp; omega),
          ptsTo_append (by simp; omega)]
      have hL1 : ([BitVec.ofNat 8 (oldBs.length * 2)]).length = 1 := rfl
      have hL2 : ([BitVec.ofNat 8 (oldBs.length * 2)] ++ (all24.drop 1).take newBs.length).length =
          newBs.length + 1 := by simp; omega
      have hL3 : ([BitVec.ofNat 8 (oldBs.length * 2)] ++ (all24.drop 1).take newBs.length ++
          [all24[newBs.length + 1]'(by omega)]).length = newBs.length + 2 := by
        simp; omega
      rw [hL1, hL2, hL3, ← bv64_add_1_comm strPtr newBs.length]
      unfold ptsToU8
      exact Entails.antisymm (by sep_perm) (by sep_perm)
    have hMidUninit : ptsTo (strPtr + 1#64) .full ((all24.drop 1).take newBs.length) ⊢
        |==> ptsToUninit (strPtr + 1#64) (BitVec.ofNat 64 newBs.length).toNat := by
      rw [hlenEq]
      simpa only [hMidLen] using ptsTo_uninit_of_full (strPtr + 1#64) ((all24.drop 1).take newBs.length)
    refine wpProgOps_call_bupd_step
      (by
        refine Entails.trans (by sep_perm : _ ⊢
          ((ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗ ptsToU64 (strPtr + 16#64) .full w2) ∗
           ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail)) ?_
        rw [← hThree, show ssoBytes24 oldBs slack = all24 from rfl, hSsoSplit]
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (strPtr + 1#64) .full ((all24.drop 1).take newBs.length) ∗
           (ptsToU8 strPtr .full (BitVec.ofNat 8 (oldBs.length * 2)) ∗
            ptsTo (strPtr + 1#64 + BitVec.ofNat 64 newBs.length) .full [all24[newBs.length + 1]'(by omega)] ∗
            ptsTo (strPtr + BitVec.ofNat 64 (newBs.length + 2)) .full (all24.drop (newBs.length + 2)) ∗
            ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail))) ?_
        exact Entails.trans (sepConj_mono_left _ hMidUninit) (bupd_frame_r _ _)) ?_
    simp only [hw0_and1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hdst64 : (strPtr + 1#64).toNat + (BitVec.ofNat 64 newBs.length).toNat ≤ 2 ^ 64 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    prog_ext_call! hMemmove => rv
    refine Entails.trans (by sep_perm : _ ⊢
      (⌜rv = strPtr + 1#64⌝ ∗
       (ptsToU8 strPtr .full (BitVec.ofNat 8 (oldBs.length * 2)) ∗
        ptsTo (strPtr + 1#64) .full newBs ∗ ptsTo srcPtr dq newBs ∗
        ptsTo (strPtr + 1#64 + BitVec.ofNat 64 newBs.length) .full [all24[newBs.length + 1]'(by omega)] ∗
        ptsTo (strPtr + BitVec.ofNat 64 (newBs.length + 2)) .full (all24.drop (newBs.length + 2)) ∗
        heap physAvail slotsAvail))) (pure_sepConj_elim_left fun _ => ?_)
    prog_steps_block
    simp only [sso_b0_and1_64 holdLen, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte]
    -- Block 6 (SSO length write) -> Block 8 (NUL write) -> Block 9 (ret)
    prog_steps_block
    prog_steps_block
    prog_steps_block
    -- Close SSO fast postcondition
    dsimp only [post, matchGprList]
    have hb0New : ((BitVec.ofNat 64 newBs.length).truncate 32 <<< 1).truncate 8 =
        BitVec.ofNat 8 (newBs.length * 2) := sso_lsl1_byte hnewLe22
    rw [hb0New, bv64_add_1_comm]
    have hTailUninit : ptsTo (strPtr + BitVec.ofNat 64 (newBs.length + 2)) .full
        (all24.drop (newBs.length + 2)) ⊢
        |==> ptsToUninit (strPtr + BitVec.ofNat 64 (newBs.length + 2)) (22 - newBs.length) := by
      simpa [hTailLen] using ptsTo_uninit_of_full (strPtr + BitVec.ofNat 64 (newBs.length + 2))
        (all24.drop (newBs.length + 2))
    refine Entails.trans (Q := ptsTo (strPtr + BitVec.ofNat 64 (newBs.length + 2)) .full
        (all24.drop (newBs.length + 2)) ∗
        (ptsToU8 strPtr .full (BitVec.ofNat 8 (newBs.length * 2)) ∗
         ptsToU8 (strPtr + BitVec.ofNat 64 (newBs.length + 1)) .full 0#8 ∗
         ptsTo (strPtr + 1#64) .full newBs ∗ ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail))
      (by dsimp only [ptsToU8, Val.encodeLE]; sep_perm)
      (Entails.trans (sepConj_mono hTailUninit (Entails.refl _))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
    rw [emp_sepConj]
    refine pure_sepConj_intro_left rfl ?_
    refine Entails.trans (Q := (ptsToU8 strPtr .full (BitVec.ofNat 8 (newBs.length * 2)) ∗
          ptsTo (strPtr + 1#64) .full newBs ∗
          ptsToU8 (strPtr + BitVec.ofNat 64 (newBs.length + 1)) .full 0#8 ∗
          ptsToUninit (strPtr + BitVec.ofNat 64 (newBs.length + 2)) (22 - newBs.length)) ∗
        ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail)
      (by sep_perm)
      (sepConj_mono ?_
        (sepConj_mono (Entails.refl _) (heap_pack_exists physAvail slotsAvail)))
    unfold LibcxxStringAt LibcxxStringSsoAt
    exact Entails.trans (pure_sepConj_intro_left hnewLe22 (by sep_perm)) (sepOr_intro_left _ _)
  · -- Block 1 (SSO grow path)
    simp only [decide_eq_false hnewLe22, Bool.false_eq_true, ↓reduceIte]
    have hnewGt22 : 22 < newBs.length := by omega
    have hmaxReq : Pure.alignAllocSize (2 * newBs.length) ≤ Mallocng.Pure.MAX_MALLOC_REQ :=
      (hguard hnewGt22 _ (Nat.le_refl _)).1
    have hcapLeBound : assignGrowCap 22 newBs.length ≤ Pure.alignAllocSize (2 * newBs.length) :=
      assignGrowCap_le_bound hnewGt22
    have ⟨hcapReq, hcapPhys, hcapSlots⟩ := hguard hnewGt22 _ hcapLeBound
    have hcapGe48 : 48 ≤ assignGrowCap 22 newBs.length := assignGrowCap_ge_48 (by omega)
    have hcapEven : assignGrowCap 22 newBs.length % 2 = 0 := assignGrowCap_even 22 newBs.length
    have hcapGtLen : newBs.length < assignGrowCap 22 newBs.length := assignGrowCap_gt_newLen 22 newBs.length
    have hmax_num : Mallocng.Pure.MAX_MALLOC_REQ = 20 * (2 ^ 30) := rfl
    have hCapEq := eval_grow_cap_bv (curCap := 22) (newLen := newBs.length) (by omega) hnewGt22 hmaxReq
    dsimp only at hCapEq
    have hNewCapMax : max (BitVec.ofNat 64 (assignGrowCap 22 newBs.length)).toNat 1 =
        assignGrowCap 22 newBs.length := by
      rw [BitVec.toNat_ofNat]; omega
    prog_steps_block
    have hovf : evalOvfPred .addU .w64 (BitVec.ofNat 64 newBs.length) 9#64 = false := by
      simp only [evalOvfPred, BitVec.toNat_ofNat, W.bits]
      simp; omega
    rw [hovf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- Block 2
    prog_steps_block
    simp only [hw0_and1, beq_self_eq_true, ↓reduceIte,
      hCapEq]
    prog_ext_call! hNew => newPtr
    · simp only [hNewCapMax]; exact ⟨hcapReq, hcapPhys, hcapSlots⟩
    simp only [hNewCapMax, sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hnpNe, _, hnpVa, hnp64⟩ => ?_
    prog_steps_block
    have hUninitEq : ptsToUninit newPtr newBs.length =
        ptsToUninit newPtr (BitVec.ofNat 64 newBs.length).toNat := by rw [hlenEq]
    rw [uninit_split3 hcapGtLen (by omega), hUninitEq]
    prog_ext_call! hMemcpy => rv
    refine Entails.trans (by sep_perm : _ ⊢
      (⌜rv = newPtr⌝ ∗
       (ptsTo newPtr .full newBs ∗ ptsTo srcPtr dq newBs ∗
        ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗ ptsToU64 (strPtr + 16#64) .full w2 ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 newBs.length) 1 ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (newBs.length + 1))
          (assignGrowCap 22 newBs.length - (newBs.length + 1)) ∗
        block newPtr (assignGrowCap 22 newBs.length) ∗
        heap (physAvail - Mallocng.Pure.mallocPhysCost (assignGrowCap 22 newBs.length))
          (slotsAvail - Mallocng.Pure.mallocSlotsCost (assignGrowCap 22 newBs.length)))))
      (pure_sepConj_elim_left fun _ => ?_)
    prog_steps_block
    simp only [hw0_and1, beq_self_eq_true, ↓reduceIte]
    -- Block 4 (write 3 Long header u64s) -> Block 9 (ret)
    prog_steps_block
    prog_steps_block
    -- Close SSO grow postcondition
    dsimp only [post, matchGprList]
    refine Entails.trans ?_ (bupd_intro _)
    rw [emp_sepConj]
    refine pure_sepConj_intro_left rfl ?_
    have hBuf : (ptsTo newPtr .full newBs ∗ ptsTo (newPtr + BitVec.ofNat 64 newBs.length) .full [0#8]) =
        ptsTo newPtr .full (newBs ++ [0#8]) := by rw [ptsTo_append (by simp; omega)]
    refine Entails.trans (Q := LibcxxStringLongAt block strPtr newBs (assignGrowCap 22 newBs.length) newPtr ∗
        ptsTo srcPtr dq newBs ∗
        heap (physAvail - Mallocng.Pure.mallocPhysCost (assignGrowCap 22 newBs.length))
          (slotsAvail - Mallocng.Pure.mallocSlotsCost (assignGrowCap 22 newBs.length)))
      ?_ (sepConj_mono (libcxxStringAt_of_long _ _ _ _ _)
          (sepConj_mono (Entails.refl _) (heap_pack_exists _ _)))
    refine Entails.trans (Q :=
        (ptsToU64 strPtr .full (BitVec.ofNat 64 (assignGrowCap 22 newBs.length) ||| 1#64) ∗
         ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 newBs.length) ∗
         ptsToU64 (strPtr + 16#64) .full newPtr ∗
         ptsTo newPtr .full (newBs ++ [0#8]) ∗
         ptsToUninit (newPtr + BitVec.ofNat 64 (newBs.length + 1))
           (assignGrowCap 22 newBs.length - (newBs.length + 1)) ∗
         block newPtr (assignGrowCap 22 newBs.length)) ∗
        ptsTo srcPtr dq newBs ∗
        heap (physAvail - Mallocng.Pure.mallocPhysCost (assignGrowCap 22 newBs.length))
          (slotsAvail - Mallocng.Pure.mallocSlotsCost (assignGrowCap 22 newBs.length)))
      (by rw [← hBuf]; unfold ptsToU64; sep_perm)
      (sepConj_mono (libcxxStringLongAt_of_alloc hcapEven (by omega) hcapGtLen hnpNe hnpVa)
        (Entails.refl _))

private theorem assignExt_long_wp
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (oldBs newBs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (strPtr srcPtr : BitVec 64)
    (hSrc64 : srcPtr.toNat + newBs.length ≤ 2 ^ 64) (hnewLen_lt64 : newBs.length < 2 ^ 64)
    (hguard : 22 < newBs.length →
      ∀ c : Nat, c ≤ Pure.alignAllocSize (2 * newBs.length) →
        c ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
        Mallocng.Pure.mallocPhysCost c ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost c ≤ slotsAvail)
    (hNew : arm64V4Arch.hasCall ext 0 1 (cxxNewV4Spec heap block physAvail slotsAvail))
    (hMemcpy : arm64V4Arch.hasCall ext 1 2 (memcpyV4Spec dq newBs))
    (hDel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      arm64V4Arch.hasCall ext 2 3 (freeBlockV4Spec heap block ptr cap physAfter slotsAfter))
    (hMemmove : arm64V4Arch.hasCall ext 3 2 (memcpyV4Spec dq newBs))
    (cap : Nat) (dataPtr : BitVec 64) :
    (LibcxxStringLongAt block strPtr oldBs cap dataPtr ∗ ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail) ⊢
      wpFnTerm (progArch arm64V4Arch .erased assignExtProg ext cfg onExit) .erased ext cfg
        stringAssignExt_l2 ab
        (fun rets => |==> (emp ∗ matchGprList 1 rets fun
          | [rv] => ⌜rv = strPtr⌝ ∗ LibcxxStringAt block strPtr newBs ∗ ptsTo srcPtr dq newBs ∗
              (∃ₛ phys' slots', heap phys' slots')
          | _ => ⌜False⌝))
        (fun rets => |==> (emp ∗ matchGprList 1 rets fun
          | [rv] => ⌜rv = strPtr⌝ ∗ LibcxxStringAt block strPtr newBs ∗ ptsTo srcPtr dq newBs ∗
              (∃ₛ phys' slots', heap phys' slots')
          | _ => ⌜False⌝))
        onExit
        [.int .w64 strPtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 newBs.length)] := by
  let post : List Val → SepProp := fun rets => |==> (emp ∗ matchGprList 1 rets fun
    | [rv] => ⌜rv = strPtr⌝ ∗ LibcxxStringAt block strPtr newBs ∗ ptsTo srcPtr dq newBs ∗
        (∃ₛ phys' slots', heap phys' slots')
    | _ => ⌜False⌝)
  change _ ⊢ wpFnTerm (progArch arm64V4Arch .erased assignExtProg ext cfg onExit) .erased ext cfg
    stringAssignExt_l2 ab post post onExit _
  unfold LibcxxStringLongAt
  refine Entails.trans (Q := ⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ oldBs.length < cap ∧ dataPtr ≠ 0#64 ∧
      dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
      (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 oldBs.length) ∗
        ptsToU64 (strPtr + 16#64) .full dataPtr ∗
        ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1)) ∗
        block dataPtr cap ∗ ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail))
    (by sep_perm)
    (pure_sepConj_elim_left fun ⟨hcapEven, hcapGe24, holdLenLt, hdataNe, hdataVa⟩ => ?_)
  have hcap64 : cap < 2 ^ 64 := by unfold USER_VA_LIMIT at hdataVa; omega
  have hdata64 : dataPtr.toNat + cap ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hdataVa; omega
  let w0 : BitVec 64 := BitVec.ofNat 64 cap ||| 1#64
  have hw0_and1 : (BitVec.ofNat 64 cap ||| 1#64) &&& 1#64 = 1#64 := long_w0_and1 cap
  have hb0_and1 : ((BitVec.ofNat 64 cap ||| 1#64).truncate 8).zeroExtend 32 &&& 1#32 = 1#32 := long_b0_and1 cap
  have hb0_and1_64 : ((BitVec.ofNat 64 cap ||| 1#64).truncate 8).zeroExtend 64 &&& 1#64 = 1#64 := long_b0_and1_64 cap
  have hcapMask : (BitVec.ofNat 64 cap ||| 1#64) &&& 0xfffffffffffffffe#64 = BitVec.ofNat 64 cap :=
    bv64_mask_even_long hcapEven hcap64
  have hcapSub1 : BitVec.ofNat 64 cap - 1#64 = BitVec.ofNat 64 (cap - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h1eq0_32 : ((1#32 == 0#32) = true) = False := by decide
  have h1eq0_64 : (1#64 == 0#64) = false := by decide
  have h1ne0_64 : ((1#64 != 0#64) = true) = True := by decide
  have hlenEq : (BitVec.ofNat 64 newBs.length).toNat = newBs.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hnewLen_lt64
  -- Block 0
  prog_steps_block
  simp only [hb0_and1, h1eq0_32, ↓reduceIte, hcapMask, hcapSub1]
  have hFitsEq : (BitVec.ofNat 64 newBs.length).ule (BitVec.ofNat 64 (cap - 1)) =
      decide (newBs.length < cap) := by
    rw [BitVec.ule, hlenEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap - 1 < 2 ^ 64)]
    exact decide_eq_decide.mpr (by omega)
  rw [hFitsEq]
  by_cases hnewLtCap : newBs.length < cap
  · -- Block 5 (Long fast path: `newBs.length < cap`)
    simp only [decide_eq_true hnewLtCap, ↓reduceIte]
    prog_steps_block
    have hSplitBuf : (ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1))) ⊢
        |==> (ptsToUninit dataPtr newBs.length ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 newBs.length) 1 ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 (newBs.length + 1)) (cap - (newBs.length + 1))) := by
      refine Entails.trans (ptsTo_merge_uninit (outCap := cap) (by simp) (by simp; omega) (by omega)) (bupd_mono ?_)
      rw [uninit_split3 hnewLtCap (by omega)]
      exact Entails.refl _
    refine wpProgOps_call_bupd_step
      (Entails.trans (by sep_perm : _ ⊢
        ((ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1))) ∗
         (ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 oldBs.length) ∗
          ptsToU64 (strPtr + 16#64) .full dataPtr ∗ block dataPtr cap ∗
          ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail)))
        (Entails.trans (sepConj_mono_left _ hSplitBuf) (bupd_frame_r _ _))) ?_
    simp only [hw0_and1, show (1#64 != 0#64) = true from rfl, ↓reduceIte]
    have hUninitEq : ptsToUninit dataPtr newBs.length =
        ptsToUninit dataPtr (BitVec.ofNat 64 newBs.length).toNat := by rw [hlenEq]
    rw [hUninitEq]
    prog_ext_call! hMemmove => rv
    refine Entails.trans (by sep_perm : _ ⊢
      (⌜rv = dataPtr⌝ ∗
       (ptsToU64 strPtr .full w0 ∗
        ptsTo dataPtr .full newBs ∗ ptsTo srcPtr dq newBs ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 oldBs.length) ∗
        ptsToU64 (strPtr + 16#64) .full dataPtr ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 newBs.length) 1 ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (newBs.length + 1)) (cap - (newBs.length + 1)) ∗
        block dataPtr cap ∗ heap physAvail slotsAvail)))
      (pure_sepConj_elim_left fun _ => ?_)
    prog_steps_block
    dsimp only [w0]
    simp only [hb0_and1_64, h1ne0_64, ↓reduceIte]
    -- Block 7 (store newLen at strPtr+8) -> Block 8 (store NUL) -> Block 9 (ret)
    prog_steps_block
    prog_steps_block
    prog_steps_block
    -- Close Long fast postcondition
    dsimp only [post, matchGprList]
    refine Entails.trans ?_ (bupd_intro _)
    rw [emp_sepConj]
    refine pure_sepConj_intro_left rfl ?_
    have hBuf : (ptsTo dataPtr .full newBs ∗ ptsTo (dataPtr + BitVec.ofNat 64 newBs.length) .full [0#8]) =
        ptsTo dataPtr .full (newBs ++ [0#8]) := by rw [ptsTo_append (by simp; omega)]
    refine Entails.trans (Q := LibcxxStringLongAt block strPtr newBs cap dataPtr ∗
        ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail)
      ?_ (sepConj_mono (libcxxStringAt_of_long _ _ _ _ _)
          (sepConj_mono (Entails.refl _) (heap_pack_exists _ _)))
    refine Entails.trans (Q :=
        (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
         ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 newBs.length) ∗
         ptsToU64 (strPtr + 16#64) .full dataPtr ∗
         ptsTo dataPtr .full (newBs ++ [0#8]) ∗
         ptsToUninit (dataPtr + BitVec.ofNat 64 (newBs.length + 1)) (cap - (newBs.length + 1)) ∗
         block dataPtr cap) ∗
        ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail)
      (by rw [← hBuf]; unfold ptsToU64; sep_perm)
      (sepConj_mono (libcxxStringLongAt_of_alloc hcapEven hcapGe24 hnewLtCap hdataNe hdataVa)
        (Entails.refl _))
  · -- Block 1 (Long grow path: `cap ≤ newBs.length`)
    simp only [decide_eq_false hnewLtCap, Bool.false_eq_true, ↓reduceIte]
    have hnewGt22 : 22 < newBs.length := by omega
    have hcurGe22 : 22 ≤ cap - 1 := by omega
    have hcurLtNew : cap - 1 < newBs.length := by omega
    have hmaxReq : Pure.alignAllocSize (2 * newBs.length) ≤ Mallocng.Pure.MAX_MALLOC_REQ :=
      (hguard hnewGt22 _ (Nat.le_refl _)).1
    have hcapLeBound : assignGrowCap (cap - 1) newBs.length ≤ Pure.alignAllocSize (2 * newBs.length) :=
      assignGrowCap_le_bound hcurLtNew
    have ⟨hcapReq, hcapPhys, hcapSlots⟩ := hguard hnewGt22 _ hcapLeBound
    have hcapGe48 : 48 ≤ assignGrowCap (cap - 1) newBs.length := assignGrowCap_ge_48 hcurGe22
    have hcapEven' : assignGrowCap (cap - 1) newBs.length % 2 = 0 := assignGrowCap_even (cap - 1) newBs.length
    have hcapGtLen : newBs.length < assignGrowCap (cap - 1) newBs.length := assignGrowCap_gt_newLen (cap - 1) newBs.length
    have hmax_num : Mallocng.Pure.MAX_MALLOC_REQ = 20 * (2 ^ 30) := rfl
    have hCapEq := eval_grow_cap_bv (curCap := cap - 1) (newLen := newBs.length) hcurGe22 hcurLtNew hmaxReq
    dsimp only at hCapEq
    have hNewCapMax : max (BitVec.ofNat 64 (assignGrowCap (cap - 1) newBs.length)).toNat 1 =
        assignGrowCap (cap - 1) newBs.length := by
      rw [BitVec.toNat_ofNat]; omega
    let physMid := physAvail - Mallocng.Pure.mallocPhysCost (assignGrowCap (cap - 1) newBs.length)
    let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost (assignGrowCap (cap - 1) newBs.length)
    prog_steps_block
    have hovf : evalOvfPred .addU .w64 (BitVec.ofNat 64 newBs.length) 9#64 = false := by
      simp only [evalOvfPred, BitVec.toNat_ofNat, W.bits]
      simp; omega
    rw [hovf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- Block 2
    prog_steps_block
    simp only [hw0_and1, h1eq0_64, Bool.false_eq_true, ↓reduceIte,
      hCapEq]
    prog_ext_call! hNew => newPtr
    · simp only [hNewCapMax]; exact ⟨hcapReq, hcapPhys, hcapSlots⟩
    simp only [hNewCapMax, sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hnpNe, _, hnpVa, hnp64⟩ => ?_
    prog_steps_block
    have hUninitEq : ptsToUninit newPtr newBs.length =
        ptsToUninit newPtr (BitVec.ofNat 64 newBs.length).toNat := by rw [hlenEq]
    rw [uninit_split3 hcapGtLen (by omega), hUninitEq]
    prog_ext_call! hMemcpy => rv
    refine Entails.trans (by sep_perm : _ ⊢
      (⌜rv = newPtr⌝ ∗
       (ptsTo newPtr .full newBs ∗ ptsTo srcPtr dq newBs ∗
        ptsToU64 strPtr .full w0 ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 oldBs.length) ∗
        ptsToU64 (strPtr + 16#64) .full dataPtr ∗
        ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1)) ∗
        block dataPtr cap ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 newBs.length) 1 ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (newBs.length + 1))
          (assignGrowCap (cap - 1) newBs.length - (newBs.length + 1)) ∗
        block newPtr (assignGrowCap (cap - 1) newBs.length) ∗
        heap physMid slotsMid)))
      (pure_sepConj_elim_left fun _ => ?_)
    prog_steps_block
    simp only [hw0_and1, h1eq0_64, Bool.false_eq_true, ↓reduceIte]
    -- Block 3: `_ZdlPvm(dataPtr, cap)`
    prog_steps_block
    have hOldBufUninit : (ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1))) ⊢
        |==> ptsToUninit dataPtr cap :=
      ptsTo_merge_uninit (by simp) (by simp; omega) (by omega)
    refine wpProgOps_call_bupd_step
      (Entails.trans (by sep_perm : _ ⊢
        ((ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1))) ∗
         (ptsToU64 strPtr .full w0 ∗
          ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 oldBs.length) ∗
          ptsToU64 (strPtr + 16#64) .full dataPtr ∗
          ptsTo newPtr .full newBs ∗
          ptsTo (newPtr + BitVec.ofNat 64 newBs.length) .full [0#8] ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 (newBs.length + 1))
            (assignGrowCap (cap - 1) newBs.length - (newBs.length + 1)) ∗
          block newPtr (assignGrowCap (cap - 1) newBs.length) ∗
          block dataPtr cap ∗ ptsTo srcPtr dq newBs ∗ heap physMid slotsMid)))
        (Entails.trans (sepConj_mono_left _ hOldBufUninit) (bupd_frame_r _ _))) ?_
    prog_ext_call! (hDel dataPtr cap physMid slotsMid) => _
    -- Block 4 (write 3 Long header u64s) -> Block 9 (ret)
    prog_steps_block
    prog_steps_block
    -- Close Long grow postcondition
    dsimp only [post, matchGprList]
    refine Entails.trans ?_ (bupd_intro _)
    rw [emp_sepConj]
    refine pure_sepConj_intro_left rfl ?_
    have hBuf : (ptsTo newPtr .full newBs ∗ ptsTo (newPtr + BitVec.ofNat 64 newBs.length) .full [0#8]) =
        ptsTo newPtr .full (newBs ++ [0#8]) := by rw [ptsTo_append (by simp; omega)]
    refine Entails.trans (Q := LibcxxStringLongAt block strPtr newBs (assignGrowCap (cap - 1) newBs.length) newPtr ∗
        ptsTo srcPtr dq newBs ∗
        heap (physMid + Mallocng.Pure.freePhysRefund cap) slotsMid)
      ?_ (sepConj_mono (libcxxStringAt_of_long _ _ _ _ _)
          (sepConj_mono (Entails.refl _) (heap_pack_exists _ _)))
    refine Entails.trans (Q :=
        (ptsToU64 strPtr .full (BitVec.ofNat 64 (assignGrowCap (cap - 1) newBs.length) ||| 1#64) ∗
         ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 newBs.length) ∗
         ptsToU64 (strPtr + 16#64) .full newPtr ∗
         ptsTo newPtr .full (newBs ++ [0#8]) ∗
         ptsToUninit (newPtr + BitVec.ofNat 64 (newBs.length + 1))
           (assignGrowCap (cap - 1) newBs.length - (newBs.length + 1)) ∗
         block newPtr (assignGrowCap (cap - 1) newBs.length)) ∗
        ptsTo srcPtr dq newBs ∗
        heap (physMid + Mallocng.Pure.freePhysRefund cap) slotsMid)
      (by rw [← hBuf]; unfold ptsToU64; sep_perm)
      (sepConj_mono (libcxxStringLongAt_of_alloc hcapEven' (by omega) hcapGtLen hnpNe hnpVa)
        (Entails.refl _))

public section

/-- Complete ProofLib V5 `wpProgCall` body proof for `stringAssignExt_l2`
    (`basic_string<char>::__assign_external(const char*, size_t)`), covering both SSO and Long
    strings on both the zero-allocation fast path and the heap-growth + `_ZdlPvm` path. -/
theorem stringAssignExt_wpProgCall
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (oldBs newBs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (strPtr srcPtr : BitVec 64)
    (hguard : 22 < newBs.length →
      ∀ c : Nat, c ≤ Pure.alignAllocSize (2 * newBs.length) →
        c ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
        Mallocng.Pure.mallocPhysCost c ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost c ≤ slotsAvail)
    (hNew : arm64V4Arch.hasCall ext 0 1 (cxxNewV4Spec heap block physAvail slotsAvail))
    (hMemcpy : arm64V4Arch.hasCall ext 1 2 (memcpyV4Spec dq newBs))
    (hDel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      arm64V4Arch.hasCall ext 2 3 (freeBlockV4Spec heap block ptr cap physAfter slotsAfter))
    (hMemmove : arm64V4Arch.hasCall ext 3 2 (memcpyV4Spec dq newBs)) :
    (LibcxxStringMatAt block strPtr oldBs ∗ ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail) ⊢
      wpProgCall arm64V4Arch .erased assignExtProg ext cfg onExit 4 0
        [.int .w64 strPtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 newBs.length)]
        (fun rets => matchGprList 1 rets fun
          | [rv] => ⌜rv = strPtr⌝ ∗ LibcxxStringAt block strPtr newBs ∗ ptsTo srcPtr dq newBs ∗
              (∃ₛ phys' slots', heap phys' slots')
          | _ => ⌜False⌝) := by
  have hSrcVa : (ptsTo srcPtr dq newBs) ⊢
      ⌜srcPtr.toNat + newBs.length ≤ 2 ^ 64 ∧ newBs.length < 2 ^ 64⌝ := by
    by_cases hne : newBs = []
    · rw [hne, List.length_nil, Nat.add_zero]
      exact pure_intro ⟨Nat.le_of_lt srcPtr.isLt, by decide⟩
    · refine Entails.trans (ptsTo_va_bound hne) (pure_elim fun h => pure_intro ?_)
      unfold USER_VA_LIMIT at h; omega
  refine Entails.trans
    (sepConj_mono (Entails.refl _) (sepConj_mono (assert_pure_left hSrcVa) (Entails.refl _))) ?_
  refine Entails.trans (Q := ⌜srcPtr.toNat + newBs.length ≤ 2 ^ 64 ∧ newBs.length < 2 ^ 64⌝ ∗
      (LibcxxStringMatAt block strPtr oldBs ∗ ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail))
    (by sep_perm) (pure_sepConj_elim_left fun ⟨hSrc64, hnewLen_lt64⟩ => ?_)
  refine wpProgCall_enter (A := arm64V4Arch) (P := assignExtProg) (sym := 4)
    (mf := { fn := stringAssignExt_l2, cc := 0 }) rfl rfl fun ab _ => ?_
  change ((LibcxxStringMatAt block strPtr oldBs ∗ ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail) ∗ emp) ⊢
    wpFnTerm (progArch arm64V4Arch .erased assignExtProg ext cfg onExit) .erased ext cfg stringAssignExt_l2 ab
      (fun rets => |==> (emp ∗ _)) (fun rets => |==> (emp ∗ _)) onExit _
  rw [sepConj_emp]
  unfold LibcxxStringMatAt
  rw [sepOr_sepConj_left]
  refine sepOr_elim ?_ ?_
  · rw [sepExists_sepConj_left]
    refine sepExists_elim fun slack =>
      assignExt_sso_wp heap block dq oldBs newBs physAvail slotsAvail strPtr srcPtr
        hSrc64 hnewLen_lt64 hguard hNew hMemcpy hMemmove slack
  · rw [sepExists_sepConj_left]
    refine sepExists_elim fun cap => ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun dataPtr =>
      assignExt_long_wp heap block dq oldBs newBs physAvail slotsAvail strPtr srcPtr
        hSrc64 hnewLen_lt64 hguard hNew hMemcpy hDel hMemmove cap dataPtr

end -- public section

end VerifiedLibraries.Libcxx
