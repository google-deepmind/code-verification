/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Proofs.V4.StringCoreV4
public import VerifiedLibraries.Libcxx.Generated.StringDtorDecomp
public import VerifiedLibraries.Libcxx.Generated.StringAssignCharDecomp
public import VerifiedLibraries.Libcxx.Generated.StringAtDecomp
public import VerifiedLibraries.Libcxx.Generated.StringAtConstDecomp
public import VerifiedLibraries.Libcxx.Generated.StringAssignPtrLenDecomp
public import VerifiedLibraries.Libcxx.Generated.StringResizeDecomp
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import ProofLib.Core.V5.MidProg.Semantics
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.Pure.Bytes
import ProofLib.Core.BV.Solve

/-!
# ProofLib V5 Tier 0 (`MidProg`) Body Proofs for `StringCore` (All 13 Atoms)

Proves `wpProgCall arm64V4Arch .erased ...` body theorems (`0 sorry`, `0 bv_decide`)
for all 13 `Runtime/StringCore.lean` atoms:
- 7 no-exceptions throw/abort helpers (`throwBadAlloc`, `throwLengthError`, `throwOutOfRange`,
  `commonThrowLengthError`, `commonThrowOutOfRange`, `strThrowLengthError`, `strThrowOutOfRange`)
- 6 `std::string` methods (`stringDtor`, `stringAssignChar`, `stringAt`/`stringAtConst`,
  `stringAssignPtrLen`, `stringResize` shrink & full shrink/grow).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Generated.StringDtorDecomp
open VerifiedLibraries.Libcxx.Generated.StringAssignCharDecomp
open VerifiedLibraries.Libcxx.Generated.StringAtDecomp
open VerifiedLibraries.Libcxx.Generated.StringAtConstDecomp
open VerifiedLibraries.Libcxx.Generated.StringAssignPtrLenDecomp
open VerifiedLibraries.Libcxx.Generated.StringResizeDecomp

/-! ## 1. Local Memory, Framing, & Bitvector Helpers -/

private theorem bv64_add_ofNat_add_wp (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem ptsTo_merge_uninit_wp {a b : BitVec 64} {xs : List (BitVec 8)} {m outCap : Nat}
    (haddr : a + BitVec.ofNat 64 xs.length = b) (hsum : xs.length + m = outCap)
    (h64 : outCap ≤ 2 ^ 64) :
    (ptsTo a .full xs ∗ ptsToUninit b m) ⊢ |==> ptsToUninit a outCap := by
  refine (sepConj_mono (ptsTo_uninit_of_full a xs) (Entails.refl _)).trans ?_
  refine (bupd_frame_r _ _).trans ?_
  rw [← haddr, ← ptsToUninit_add (by omega), hsum]
  exact Entails.refl _

private theorem sso_tail_to_uninit23_wp {strPtr : BitVec 64} {bs : List (BitVec 8)}
    (hlen : bs.length ≤ 22) :
    (ptsTo (strPtr + 1#64) .full bs ∗
     ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
     ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ⊢
      |==> ptsToUninit (strPtr + 1#64) 23 := by
  have h1 : (ptsTo (strPtr + 1#64) .full bs ∗
      ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8) =
      ptsTo (strPtr + 1#64) .full (bs ++ [0#8]) := by
    rw [ptsTo_append (by simp; omega)]
    have haddr : strPtr + 1#64 + BitVec.ofNat 64 bs.length =
        strPtr + BitVec.ofNat 64 (bs.length + 1) := by
      rw [bv64_add_ofNat_add_wp strPtr 1 bs.length, Nat.add_comm]
    rw [haddr, ptsToU8]
  rw [← sepConj_assoc, h1]
  apply ptsTo_merge_uninit_wp
  · simp only [List.length_append, List.length_singleton]
    rw [bv64_add_ofNat_add_wp strPtr 1 (bs.length + 1)]
    congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  · simp only [List.length_append, List.length_singleton]; omega
  · omega

private theorem long_buf_to_uninit_wp {dataPtr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat}
    (hlen : bs.length < cap) (hva : dataPtr.toNat + cap ≤ USER_VA_LIMIT) :
    (ptsTo dataPtr .full (bs ++ [0#8]) ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
      |==> ptsToUninit dataPtr cap := by
  apply ptsTo_merge_uninit_wp
  · simp only [List.length_append, List.length_singleton]
  · simp only [List.length_append, List.length_singleton]; omega
  · have : USER_VA_LIMIT ≤ 2 ^ 64 := by unfold USER_VA_LIMIT; omega
    omega

private theorem sso_shrink_prepare_wp {strPtr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length ≤ 22) (hn : n ≤ bs.length) :
    (ptsTo (strPtr + 1#64) .full bs ∗
     ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
     ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ⊢
      |==> (ptsTo (strPtr + 1#64) .full (bs.take n) ∗
            ptsToUninit (strPtr + 1#64 + BitVec.ofNat 64 n) 1 ∗
            ptsToUninit (strPtr + BitVec.ofNat 64 (n + 2)) (22 - n)) := by
  have htake : (bs.take n).length = n := by simp [hn]
  have hdrop : (bs.drop n).length = bs.length - n := by simp
  have hsplit : ptsTo (strPtr + 1#64) .full bs =
      (ptsTo (strPtr + 1#64) .full (bs.take n) ∗
       ptsTo (strPtr + 1#64 + BitVec.ofNat 64 n) .full (bs.drop n)) := by
    have h1 := ptsTo_append (addr := strPtr + 1#64) (dq := .full)
      (bs1 := bs.take n) (bs2 := bs.drop n) (by rw [htake, hdrop]; omega)
    rw [List.take_append_drop, htake] at h1
    exact h1
  have htail_eq :
      (ptsTo (strPtr + 1#64 + BitVec.ofNat 64 n) .full (bs.drop n) ∗
       ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8) =
      ptsTo (strPtr + 1#64 + BitVec.ofNat 64 n) .full (bs.drop n ++ [0#8]) := by
    rw [ptsTo_append (by simp [hdrop]; omega), hdrop, ptsToU8]
    have ha : strPtr + 1#64 + BitVec.ofNat 64 n + BitVec.ofNat 64 (bs.length - n) =
        strPtr + BitVec.ofNat 64 (bs.length + 1) := by
      rw [bv64_add_ofNat_add_wp, bv64_add_ofNat_add_wp]
      congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    rw [ha]
  have hmerge :
      (ptsTo (strPtr + 1#64 + BitVec.ofNat 64 n) .full (bs.drop n ++ [0#8]) ∗
       ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ⊢
      |==> ptsToUninit (strPtr + 1#64 + BitVec.ofNat 64 n) (1 + (22 - n)) := by
    apply ptsTo_merge_uninit_wp
    · simp only [List.length_append, List.length_singleton, hdrop]
      rw [bv64_add_ofNat_add_wp, bv64_add_ofNat_add_wp]
      congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    · simp only [List.length_append, List.length_singleton, hdrop]; omega
    · omega
  rw [hsplit, sepConj_assoc, ← sepConj_assoc (ptsTo (strPtr + 1#64 + BitVec.ofNat 64 n) .full (bs.drop n)), htail_eq]
  refine (sepConj_mono (Entails.refl _) hmerge).trans ?_
  refine (AtomSep.bupd_frame_l _ _).trans ?_
  rw [ptsToUninit_add (by omega)]
  have ha2 : strPtr + 1#64 + BitVec.ofNat 64 n + BitVec.ofNat 64 1 =
      strPtr + BitVec.ofNat 64 (n + 2) := by
    rw [bv64_add_ofNat_add_wp, bv64_add_ofNat_add_wp]
    congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  rw [ha2]
  exact Entails.refl _

private theorem long_shrink_prepare_wp {dataPtr : BitVec 64} {bs : List (BitVec 8)} {cap n : Nat}
    (hlen : bs.length < cap) (hn : n ≤ bs.length)
    (hva : dataPtr.toNat + cap ≤ USER_VA_LIMIT) :
    (ptsTo dataPtr .full (bs ++ [0#8]) ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
      |==> (ptsTo dataPtr .full (bs.take n) ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 n) 1 ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 (n + 1)) (cap - (n + 1))) := by
  have hcap64 : cap ≤ 2 ^ 64 := by
    have : USER_VA_LIMIT ≤ 2 ^ 64 := by unfold USER_VA_LIMIT; omega
    omega
  have htake : (bs.take n).length = n := by simp [hn]
  have hdrop : (bs.drop n).length = bs.length - n := by simp
  have hsplit : ptsTo dataPtr .full (bs ++ [0#8]) =
      (ptsTo dataPtr .full (bs.take n) ∗
       ptsTo (dataPtr + BitVec.ofNat 64 n) .full (bs.drop n ++ [0#8])) := by
    have h1 := ptsTo_append (addr := dataPtr) (dq := .full)
      (bs1 := bs.take n) (bs2 := bs.drop n ++ [0#8]) (by simp [htake, hdrop]; omega)
    rw [← List.append_assoc, List.take_append_drop, htake] at h1
    exact h1
  have hmerge :
      (ptsTo (dataPtr + BitVec.ofNat 64 n) .full (bs.drop n ++ [0#8]) ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
      |==> ptsToUninit (dataPtr + BitVec.ofNat 64 n) (1 + (cap - (n + 1))) := by
    apply ptsTo_merge_uninit_wp
    · simp only [List.length_append, List.length_singleton, hdrop]
      rw [bv64_add_ofNat_add_wp]
      congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    · simp only [List.length_append, List.length_singleton, hdrop]; omega
    · omega
  rw [hsplit, sepConj_assoc]
  refine (sepConj_mono (Entails.refl _) hmerge).trans ?_
  refine (AtomSep.bupd_frame_l _ _).trans ?_
  rw [ptsToUninit_add (by omega), bv64_add_ofNat_add_wp]
  exact Entails.refl _

private def ssoAllBytesWp (bs slack : List (BitVec 8)) : List (BitVec 8) :=
  [BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slack

private theorem sso_bytes24_borrow_hdr_wp {strPtr : BitVec 64} {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
     ptsTo (strPtr + 1#64) .full bs ∗
     ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
     ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) =
    (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
     ptsTo (strPtr + 1#64) .full (((ssoAllBytesWp bs slack).drop 1).take 7) ∗
     ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE (ssoAllBytesWp bs slack) 8) ∗
     ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoAllBytesWp bs slack) 16)) := by
  let all := ssoAllBytesWp bs slack
  let w1 := Arm64.word64OfBytesLE all 8
  let w2 := Arm64.word64OfBytesLE all 16
  have hall_len : all.length = 24 := by
    simp only [all, ssoAllBytesWp, List.length_append, List.length_singleton]; omega
  have hleft :
      ptsTo strPtr .full all =
      (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (strPtr + 1#64) .full bs ∗
       ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
       ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) := by
    have h1 : all = ([BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8]) ++ slack := rfl
    have h2 : ([BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8]) =
        ([BitVec.ofNat 8 (bs.length * 2)] ++ bs) ++ [0#8] := rfl
    rw [h1, ptsTo_append (by simp only [List.length_append, List.length_singleton]; omega)]
    rw [h2, ptsTo_append (by simp only [List.length_append, List.length_singleton]; omega)]
    rw [ptsTo_append (by simp only [List.length_singleton]; omega)]
    have ha1 : strPtr + BitVec.ofNat 64 ([BitVec.ofNat 8 (bs.length * 2)]).length = strPtr + 1#64 := rfl
    have ha2 : strPtr + BitVec.ofNat 64 ([BitVec.ofNat 8 (bs.length * 2)] ++ bs).length =
        strPtr + BitVec.ofNat 64 (bs.length + 1) := by
      simp only [List.length_append, List.length_singleton, Nat.add_comm]
    have ha3 : strPtr + BitVec.ofNat 64 ([BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8]).length =
        strPtr + BitVec.ofNat 64 (bs.length + 2) := by
      simp only [List.length_append, List.length_singleton]
      congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    rw [ha1, ha2, ha3]; simp only [ptsToU8]; sep_perm
  have hsplit_all :
      all = [BitVec.ofNat 8 (bs.length * 2)] ++ (all.drop 1).take 7 ++
        Arm64.leBytes64 w1 ++ Arm64.leBytes64 w2 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
        AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]
    have h0 : all.take 1 = [BitVec.ofNat 8 (bs.length * 2)] := by simp [all, ssoAllBytesWp]
    have h1 : all.take 1 ++ (all.drop 1).take 7 = all.take 8 := by rw [← List.take_add]
    have h2 : all.take 8 ++ (all.drop 8).take 8 = all.take 16 := by rw [← List.take_add]
    have h3 : all.take 16 ++ (all.drop 16).take 8 = all.take 24 := by rw [← List.take_add]
    rw [← h0, h1, h2, h3, List.take_of_length_le (by omega)]
  have hmid_len : ((all.drop 1).take 7).length = 7 := by simp [hall_len]
  have hw1_len : (Arm64.leBytes64 w1).length = 8 := AtomSep.Pure.leBytes64_length w1
  have hw2_len : (Arm64.leBytes64 w2).length = 8 := AtomSep.Pure.leBytes64_length w2
  have hright :
      ptsTo strPtr .full all =
      (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (strPtr + 1#64) .full ((all.drop 1).take 7) ∗
       ptsToU64 (strPtr + 8#64) .full w1 ∗
       ptsToU64 (strPtr + 16#64) .full w2) := by
    have h0 : ptsTo strPtr .full all =
        ptsTo strPtr .full ([BitVec.ofNat 8 (bs.length * 2)] ++ (all.drop 1).take 7 ++
          Arm64.leBytes64 w1 ++ Arm64.leBytes64 w2) := congrArg (ptsTo strPtr .full) hsplit_all
    rw [h0]
    rw [ptsTo_append (by simp only [List.length_append, List.length_singleton, hmid_len, hw1_len, hw2_len]; omega)]
    rw [ptsTo_append (by simp only [List.length_append, List.length_singleton, hmid_len, hw1_len]; omega)]
    rw [ptsTo_append (by simp only [List.length_singleton, hmid_len]; omega)]
    have hb1 : strPtr + BitVec.ofNat 64 ([BitVec.ofNat 8 (bs.length * 2)]).length = strPtr + 1#64 := rfl
    have hb8 : strPtr + BitVec.ofNat 64 ([BitVec.ofNat 8 (bs.length * 2)] ++ (all.drop 1).take 7).length =
        strPtr + 8#64 := by simp only [List.length_append, List.length_singleton, hmid_len]
    have hb16 : strPtr + BitVec.ofNat 64
        ([BitVec.ofNat 8 (bs.length * 2)] ++ (all.drop 1).take 7 ++ Arm64.leBytes64 w1).length =
        strPtr + 16#64 := by simp only [List.length_append, List.length_singleton, hmid_len, hw1_len]
    rw [hb1, hb8, hb16]; simp only [ptsToU8, ptsToU64]; sep_perm
  exact hleft.symm.trans hright

private theorem sepOr_sepConj_l {P Q R : SepProp} :
    ((P ∨ₛ Q) ∗ R) ⊢ ((P ∗ R) ∨ₛ (Q ∗ R)) :=
  Entails.trans (sepConj_mono
    (sepOr_elim (sepImp_intro (sepOr_intro_left (P ∗ R) (Q ∗ R)))
                (sepImp_intro (sepOr_intro_right (P ∗ R) (Q ∗ R))))
    (Entails.refl R)) (sepImp_elim (Entails.refl _))

private theorem leBytes16_pair_zero (b : BitVec 8) :
    AsmCore.leBytes16 (bvInsertBits 8 8 (b.zeroExtend 16) ((0#8).zeroExtend 16)) = [b, 0#8] := by
  simp only [bvInsertBits, AsmCore.leBytes16]
  congr 1
  · bv_solve
  · congr 1; bv_solve

private theorem sso_tag_and1_eq_zero {n : Nat} (hn : n ≤ 22) :
    ((BitVec.ofNat 8 (n * 2)).zeroExtend 64 &&& 1#64) = 0#64 := by
  bv_solve

private theorem sso_tag_and1_w32_eq_zero {n : Nat} (hn : n ≤ 22) :
    ((BitVec.ofNat 8 (n * 2)).zeroExtend 32 &&& 1#32) = 0#32 := by
  bv_solve

private theorem sso_tag_trunc32_and1_eq_zero {n : Nat} (hn : n ≤ 22) :
    (((BitVec.ofNat 8 (n * 2)).zeroExtend 64).truncate 32 &&& 1#32) = 0#32 := by
  bv_solve

private theorem sso_tag_lshr1_nat_eq {n : Nat} (hn : n ≤ 22) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 8 (n * 2)) >>> 1) = BitVec.ofNat 64 n := by
  bv_solve

private theorem long_tag_and1_eq_one (cap : Nat) :
    (((BitVec.ofNat 64 cap ||| 1#64).truncate 8).zeroExtend 64 &&& 1#64) = 1#64 := by
  bv_solve

private theorem long_tag_and1_w32_eq_one (cap : Nat) :
    (((BitVec.ofNat 64 cap ||| 1#64).truncate 8).zeroExtend 32 &&& 1#32) = 1#32 := by
  bv_solve

private theorem long_tag_trunc32_and1_eq_one (cap : Nat) :
    ((((BitVec.ofNat 64 cap ||| 1#64).truncate 8).zeroExtend 64).truncate 32 &&& 1#32) = 1#32 := by
  bv_solve

private theorem long_cap_clear_bit0 {cap : Nat} (heven : cap % 2 = 0) :
    ((BitVec.ofNat 64 cap ||| 1#64) &&& 0xfffffffffffffffe#64) = BitVec.ofNat 64 cap := by
  bv_solve

private theorem long_tag_and1_ne_zero (cap : Nat) :
    (BitVec.zeroExtend 64 ((BitVec.ofNat 64 cap ||| 1#64).truncate 8) &&& 1#64 != 0#64) = true := by
  rw [long_tag_and1_eq_one cap]; decide

private theorem sso_shl1_tag_wp {nBv : BitVec 64} (_hle : nBv.toNat ≤ 22) :
    (BitVec.truncate 8 (nBv.truncate 32 <<< 1)) = BitVec.ofNat 8 (nBv.toNat * 2) := by
  bv_solve

private theorem wpOps_store_elim_bupd {P_ : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P P' : SepProp}
    (h1 : P ⊢ |==> P')
    (h2 : P' ⊢ wpOps (progArch arm64V4Arch .erased P_ ext cfg onExit) .erased ext cfg ab onExit
      (.store w addrVar valVar :: rest) env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased P_ ext cfg onExit) .erased ext cfg ab onExit
      (.store w addrVar valVar :: rest) env k :=
  Entails.trans h1 (Entails.trans (bupd_mono h2)
    (instElimBupdWpOpsStore (progArch arm64V4Arch .erased P_ ext cfg onExit) ext cfg ab onExit w addrVar valVar rest env k).elim_bupd)

/-! ## 2. Shared Callee `V4CallSpec`s -/

public section

/-- Noreturn abort callee `V4CallSpec` (`post = False`). -/
@[expose] def v4AbortSpec (ccId : CallConvId) (abortPre : SepProp) : V4CallSpec SepProp where
  cc := ccId
  pre := fun _ => abortPre
  post := fun _ _ => ⌜False⌝

/-- `V4CallSpec` for `_ZdlPvm(ptr, cap)` (`operator delete(void*, size_t)`). -/
@[expose] def v4DeleteBlockSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    match args with
    | [.int .w64 ptr, .int .w64 capBv] =>
        ⌜ptr ≠ 0#64⌝ ∗ ptsToUninit ptr capBv.toNat ∗ block ptr capBv.toNat ∗ heapPre
    | _ => ⌜False⌝
  post := fun _ rets => ⌜rets = []⌝ ∗ heapPost

/-- `V4CallSpec` for `basic_string<char>::append(size_t count, char c)`. -/
@[expose] def v4AppendFillSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (countGuard : Nat → Prop) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    match args with
    | [.int .w64 strPtr, .int .w64 countBv, .int .w64 _cBv] =>
        ⌜countGuard countBv.toNat⌝ ∗ LibcxxStringAt block strPtr bs ∗ heapPre
    | _ => ⌜False⌝
  post := fun args rets =>
    match args with
    | [.int .w64 strPtr, .int .w64 countBv, .int .w64 cBv] =>
        ⌜rets = []⌝ ∗
        LibcxxStringAt block strPtr (bs ++ List.replicate countBv.toNat (cBv.truncate 8)) ∗
        heapPost
    | _ => ⌜False⌝

/-! ## 3. Seven No-Exceptions Throw/Abort Helper WP Theorems -/

/-- Shared V5 Tier 0 body theorem for all five 0-arg throw/abort helpers (`throwAbort0_l2`). -/
theorem throwAbort0_wp {ext : Arm64EnvCtx} {tp : BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post : List Val → SepProp} (abortPre : SepProp)
    (hCall : ext.calls 0 1 (v4AbortSpec 1 abortPre)) :
    abortPre ⊢
      wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty 2 { fn := throwAbort0_l2, cc := 0 })
        ext { tlsBase := tp } onExit 2 0 [] post := by
  refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (mf := { fn := throwAbort0_l2, cc := 0 }) rfl rfl rfl fun _ _ => ?_
  prog_steps
  refine wpProgOps_call_ext (A := arm64V4Arch)
    (P := MidProg.add MidProg.empty 2 { fn := throwAbort0_l2, cc := 0 })
    (spec := v4AbortSpec 1 abortPre) (F := emp) rfl hCall
    (by change abortPre ⊢ (abortPre ∗ emp); sep_perm) fun _ => by
      change (⌜False⌝ ∗ emp) ⊢ _
      exact pure_sepConj_elim_left False.elim

/-- Shared V5 Tier 0 body theorem for both 1-arg throw/abort helpers (`throwAbort1_l2`). -/
theorem throwAbort1_wp {ext : Arm64EnvCtx} {tp : BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post : List Val → SepProp} (abortPre : SepProp) (msg : BitVec 64)
    (hCall : ext.calls 0 3 (v4AbortSpec 3 abortPre)) :
    abortPre ⊢
      wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty 2 { fn := throwAbort1_l2, cc := 1 })
        ext { tlsBase := tp } onExit 2 1 [.int .w64 msg] post := by
  refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (mf := { fn := throwAbort1_l2, cc := 1 }) rfl rfl rfl fun _ _ => ?_
  prog_steps
  refine wpProgOps_call_ext (A := arm64V4Arch)
    (P := MidProg.add MidProg.empty 2 { fn := throwAbort1_l2, cc := 1 })
    (spec := v4AbortSpec 3 abortPre) (F := emp) rfl hCall
    (by change abortPre ⊢ (abortPre ∗ emp); sep_perm) fun _ => by
      change (⌜False⌝ ∗ emp) ⊢ _
      exact pure_sepConj_elim_left False.elim

/-! ## 4. `basic_string<char>::~basic_string()` D2 (`stringDtor_l2`) -/

theorem stringDtor_wp {ext : Arm64EnvCtx} {tp : BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8))
    (hDel : ext.calls 0 1 (v4DeleteBlockSpec heapPre heapPost block))
    (hHeap : heapPre ⊢ heapPost) :
    (LibcxxStringAt block strPtr bs ∗ heapPre) ⊢
      wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty 1 { fn := stringDtor_l2, cc := 0 })
        ext { tlsBase := tp } onExit 1 0 [.int .w64 strPtr]
        (fun rets => ⌜rets = []⌝ ∗ ptsToUninit strPtr 24 ∗ heapPost) := by
  let P := MidProg.add MidProg.empty 1 { fn := stringDtor_l2, cc := 0 }
  dsimp only [LibcxxStringAt]
  refine Entails.trans sepOr_sepConj_l (sepOr_elim ?_ ?_)
  · -- SSO branch
    dsimp only [LibcxxStringSsoAt]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hlen => ?_
    refine wpProgCall_enter (A := arm64V4Arch) (P := P) (mf := { fn := stringDtor_l2, cc := 0 }) rfl rfl fun ab _ => ?_
    change ((ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
        ptsTo (strPtr + 1#64) .full bs ∗
        ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
        ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ∗ heapPre) ∗ emp ⊢ _
    rw [sepConj_emp, sepConj_assoc, sepConj_assoc, sepConj_assoc]
    prog_steps_block
    have hTag : (BitVec.zeroExtend 64 (BitVec.ofNat 8 (bs.length * 2)) &&& 1#64 != 0#64) = false := by
      simp [sso_tag_and1_eq_zero hlen]
    simp only [hTag, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    change _ ⊢ |==> (emp ∗ (⌜([] : List Val) = []⌝ ∗ ptsToUninit strPtr 24 ∗ heapPost))
    have hUninit : (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
        ptsTo (strPtr + 1#64) .full bs ∗
        ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
        ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ⊢
        |==> ptsToUninit strPtr 24 := by
      refine Entails.trans ?_ (libcxxStringAt_sso_to_uninit24 (strPtr := strPtr) (bs := bs))
      dsimp only [LibcxxStringSsoAt]; sep_frame
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono hUninit hHeap) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
    sep_frame
  · -- Long branch
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun cap => ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun dataPtr => ?_
    dsimp only [LibcxxStringLongAt]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨heven, hcap, hlen, hne, hva⟩ => ?_
    refine wpProgCall_enter (A := arm64V4Arch) (P := P) (mf := { fn := stringDtor_l2, cc := 0 }) rfl rfl fun ab _ => ?_
    change ((ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (strPtr + 16#64) .full dataPtr ∗
        ptsTo dataPtr .full (bs ++ [0#8]) ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
        block dataPtr cap) ∗ heapPre) ∗ emp ⊢ _
    rw [sepConj_emp, sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc]
    prog_steps_block
    simp only [long_tag_and1_ne_zero cap, ↓reduceIte]
    prog_steps_block
    refine wpProgTerm_tailCall_ext_bupd (A := arm64V4Arch) (P := P)
      (spec := v4DeleteBlockSpec heapPre heapPost block)
      (F := ptsToUninit strPtr 24) rfl hDel ?_ (fun rets => ?_)
    · simp only [envGetList, List.map_cons, List.map_nil, 
        envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some,
        long_cap_clear_bit0 heven, v4DeleteBlockSpec]
      change _ ⊢ |==> ((⌜dataPtr ≠ 0#64⌝ ∗ ptsToUninit dataPtr (BitVec.ofNat 64 cap).toNat ∗
        block dataPtr (BitVec.ofNat 64 cap).toNat ∗ heapPre) ∗ ptsToUninit strPtr 24)
      have hcap64 : cap < 2 ^ 64 := by
        have : USER_VA_LIMIT < 2 ^ 64 := by unfold USER_VA_LIMIT; omega
        omega
      have hcapToNat : (BitVec.ofNat 64 cap).toNat = cap := by
        simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hcap64
      rw [hcapToNat]
      have hFree : (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
          ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (strPtr + 16#64) .full dataPtr ∗
          ptsTo dataPtr .full (bs ++ [0#8]) ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
          block dataPtr cap) ⊢
          |==> (ptsToUninit strPtr 24 ∗ ptsToUninit dataPtr cap ∗ block dataPtr cap) := by
        refine Entails.trans ?_
          ((libcxxStringAt_long_to_free_parts (block := block) (strPtr := strPtr)
            (bs := bs) (cap := cap) (dataPtr := dataPtr)).trans (bupd_mono (by sep_perm)))
        dsimp only [LibcxxStringLongAt]; sep_frame
      refine Entails.trans (Q := (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
          ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (strPtr + 16#64) .full dataPtr ∗
          ptsTo dataPtr .full (bs ++ [0#8]) ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
          block dataPtr cap) ∗ heapPre) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono hFree (Entails.refl heapPre)) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      sep_frame
    · change ((⌜rets = []⌝ ∗ heapPost) ∗ ptsToUninit strPtr 24) ⊢
        |==> (emp ∗ (⌜rets = []⌝ ∗ ptsToUninit strPtr 24 ∗ heapPost))
      refine Entails.trans ?_ (bupd_intro _)
      sep_perm

/-! ## 5. `basic_string<char>::operator=(char)` (`stringAssignChar_l2`) -/

theorem stringAssignChar_wp {ext : Arm64EnvCtx} {tp : BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (block : BitVec 64 → Nat → SepProp) (strPtr c : BitVec 64) (bs : List (BitVec 8)) :
    LibcxxStringAt block strPtr bs ⊢
      wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty 0 { fn := stringAssignChar_l2, cc := 0 })
        ext { tlsBase := tp } onExit 0 0 [.int .w64 strPtr, .int .w64 c]
        (fun rets => ⌜rets = [.int .w64 strPtr]⌝ ∗ LibcxxStringAt block strPtr [c.truncate 8]) := by
  let P := MidProg.add MidProg.empty 0 { fn := stringAssignChar_l2, cc := 0 }
  dsimp only [LibcxxStringAt]
  refine sepOr_elim ?_ ?_
  · -- SSO branch
    dsimp only [LibcxxStringSsoAt]
    refine pure_sepConj_elim_left fun hlen => ?_
    refine wpProgCall_enter (A := arm64V4Arch) (P := P) (mf := { fn := stringAssignChar_l2, cc := 0 }) rfl rfl fun ab _ => ?_
    change (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
        ptsTo (strPtr + 1#64) .full bs ∗
        ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
        ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ∗ emp ⊢ _
    rw [sepConj_emp]
    prog_steps_block
    have hTag : (BitVec.zeroExtend 64 (BitVec.ofNat 8 (bs.length * 2)) &&& 1#64 != 0#64) = false := by
      simp [sso_tag_and1_eq_zero hlen]
    simp only [hTag, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    prog_enter
    -- Prepare `ptsToUninit (strPtr + 1#64) 23` before the 16-bit store
    have hPrep : (ptsToU8 strPtr .full 2#8 ∗
        ptsTo (strPtr + 1#64) .full bs ∗
        ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
        ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ⊢
        |==> (ptsToUninit (strPtr + 1#64) 23 ∗ ptsToU8 strPtr .full 2#8) := by
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono (sso_tail_to_uninit23_wp hlen) (Entails.refl _)) (bupd_frame_r _ _))
    refine Entails.trans (by dsimp only [Val.encodeLE, Val.asInt, ptsToU8]; sep_perm) (wpOps_store_elim_bupd (h1 := hPrep) ?_)
    prog_steps_block
    change _ ⊢ |==> (emp ∗ (⌜[Val.int .w64 strPtr] = [Val.int .w64 strPtr]⌝ ∗ LibcxxStringAt block strPtr [c.truncate 8]))
    refine Entails.trans ?_ (bupd_intro _)
    dsimp only [W.bits]
    rw [leBytes16_pair_zero (c.truncate 8)]
    have h2b : ptsTo (strPtr + 1#64) .full [c.truncate 8, 0#8] =
        (ptsTo (strPtr + 1#64) .full [c.truncate 8] ∗ ptsToU8 (strPtr + 2#64) .full 0#8) := by
      have h := ptsTo_append (addr := strPtr + 1#64) (dq := .full)
        (bs1 := [c.truncate 8]) (bs2 := [0#8]) (by simp)
      have ha : strPtr + 1#64 + BitVec.ofNat 64 1 = strPtr + 2#64 := by bv_solve
      simpa [ptsToU8, ha] using h
    rw [h2b]
    have ha2 : strPtr + BitVec.ofNat 64 (1 + 1) = strPtr + 2#64 := by bv_solve
    have ha3 : strPtr + BitVec.ofNat 64 (1 + 2) = strPtr + 3#64 := by bv_solve
    have ha3' : strPtr + 1#64 + 2#64 = strPtr + 3#64 := by bv_solve
    rw [ha3']
    refine Entails.trans ?_ (sepConj_mono (Entails.refl emp)
      (sepConj_mono (Entails.refl _) (libcxxStringAt_of_sso block strPtr [c.truncate 8])))
    dsimp only [LibcxxStringSsoAt]
    simp only [List.length_singleton, ha2, ha3]
    sep_frame
  · -- Long branch
    refine sepExists_elim fun cap => sepExists_elim fun dataPtr => ?_
    dsimp only [LibcxxStringLongAt]
    refine pure_sepConj_elim_left fun ⟨heven, hcap24, hlen, hne, hva⟩ => ?_
    refine wpProgCall_enter (A := arm64V4Arch) (P := P) (mf := { fn := stringAssignChar_l2, cc := 0 }) rfl rfl fun ab _ => ?_
    change (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (strPtr + 16#64) .full dataPtr ∗
        ptsTo dataPtr .full (bs ++ [0#8]) ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
        block dataPtr cap) ∗ emp ⊢ _
    rw [sepConj_emp]
    prog_steps_block
    simp only [long_tag_and1_ne_zero cap, ↓reduceIte]
    prog_steps_block
    prog_enter
    have hPrep : (ptsTo dataPtr .full (bs ++ [0#8]) ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
        ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
        ptsToU64 (strPtr + 8#64) .full 1#64 ∗
        ptsToU64 (strPtr + 16#64) .full dataPtr ∗
        block dataPtr cap) ⊢
        |==> (ptsToUninit dataPtr cap ∗
          ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
          ptsToU64 (strPtr + 8#64) .full 1#64 ∗
          ptsToU64 (strPtr + 16#64) .full dataPtr ∗
          block dataPtr cap) := by
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono (long_buf_to_uninit_wp hlen hva) (Entails.refl _))
          (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
    refine Entails.trans (by dsimp only [Val.encodeLE, Val.asInt, ptsToU8]; sep_perm) (wpOps_store_elim_bupd (h1 := hPrep) ?_)
    have hcap64 : cap ≤ 2 ^ 64 := by
      have : USER_VA_LIMIT ≤ 2 ^ 64 := by unfold USER_VA_LIMIT; omega
      omega
    have hSplit : ptsToUninit dataPtr cap =
        (ptsToUninit dataPtr 2 ∗ ptsToUninit (dataPtr + 2#64) (cap - 2)) := by
      have h := ptsToUninit_add (addr := dataPtr) (m := 2) (n := cap - 2) (by omega)
      have hc : 2 + (cap - 2) = cap := by omega
      rw [hc] at h; exact h
    rw [hSplit]
    prog_steps_block
    change _ ⊢ |==> (emp ∗ (⌜[Val.int .w64 strPtr] = [Val.int .w64 strPtr]⌝ ∗ LibcxxStringAt block strPtr [c.truncate 8]))
    refine Entails.trans ?_ (bupd_intro _)
    simp only [evalCorePureOp, envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.encodeLE, Val.asInt, W.bits, ↓reduceDIte,
      leBytes16_pair_zero]
    refine Entails.trans ?_ (sepConj_mono (Entails.refl emp)
      (sepConj_mono (Entails.refl _) (libcxxStringAt_of_long block strPtr [c.truncate 8] cap dataPtr)))
    dsimp only [LibcxxStringLongAt]
    simp only [List.length_singleton]
    have ha2 : dataPtr + BitVec.ofNat 64 (1 + 1) = dataPtr + 2#64 := by bv_solve
    rw [ha2]
    sep_frame
    exact ⟨heven, hcap24, by omega, hne, hva⟩

/-! ## 6. `basic_string<char>::at(size_t)` Mutable & Const (`stringAt_l2` / `stringAtConst_l2`) -/

theorem stringAt_wp {ext : Arm64EnvCtx} {tp : BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (block : BitVec 64 → Nat → SepProp) (strPtr pos : BitVec 64) (bs : List (BitVec 8)) :
    (⌜pos.toNat < bs.length⌝ ∗ LibcxxStringAt block strPtr bs) ⊢
      wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty 0 { fn := stringAt_l2, cc := 0 })
        ext { tlsBase := tp } onExit 0 0 [.int .w64 strPtr, .int .w64 pos]
        (fun rets =>
          (⌜rets = [.int .w64 (strPtr + 1#64 + pos)]⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
          (∃ₛ cap dataPtr, ⌜rets = [.int .w64 (dataPtr + pos)]⌝ ∗ LibcxxStringLongAt block strPtr bs cap dataPtr)) := by
  let P := MidProg.add MidProg.empty 0 { fn := stringAt_l2, cc := 0 }
  refine pure_sepConj_elim_left fun hpos => ?_
  dsimp only [LibcxxStringAt]
  refine sepOr_elim ?_ ?_
  · -- SSO branch
    dsimp only [LibcxxStringSsoAt]
    refine pure_sepConj_elim_left fun hlen => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
      (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (strPtr + 1#64) .full bs ∗
       ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8))
      (wpProgCall_materialize_uninit arm64V4Arch .erased P ext { tlsBase := tp } onExit _ _ _ _ _ _ _ fun slack hslack => ?_)
    change (ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
       (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
        ptsTo (strPtr + 1#64) .full bs ∗
        ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8)) ⊢ _
    refine wpProgCall_enter (A := arm64V4Arch) (P := P) (mf := { fn := stringAt_l2, cc := 0 }) rfl rfl fun ab _ => ?_
    change ((ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
       (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
        ptsTo (strPtr + 1#64) .full bs ∗
        ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8)) ∗ emp) ⊢ _
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (strPtr + 1#64) .full bs ∗
       ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
       ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack)) ?_
    rw [sso_bytes24_borrow_hdr_wp hlen hslack]
    prog_steps_block
    have hCmp : (BitVec.ule (if (BitVec.zeroExtend 32 (BitVec.ofNat 8 (bs.length * 2)) &&& 1#32) == 0#32
        then BitVec.zeroExtend 64 (BitVec.ofNat 8 (bs.length * 2)) >>> 1
        else Arm64.word64OfBytesLE (ssoAllBytesWp bs slack) 8) pos) = false := by
      simp only [sso_tag_and1_w32_eq_zero hlen, beq_self_eq_true, ↓reduceIte,
        sso_tag_lshr1_nat_eq hlen, BitVec.ule_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat]
      omega
    simp only [hCmp, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    have hTag0 : (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 (bs.length * 2))) &&& 1#32 != 0#32) = false := by
      rw [sso_tag_trunc32_and1_eq_zero hlen]; decide
    simp only [hTag0, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (strPtr + 1#64) .full (((ssoAllBytesWp bs slack).drop 1).take 7) ∗
       ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE (ssoAllBytesWp bs slack) 8) ∗
       ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoAllBytesWp bs slack) 16))) ?_
    rw [← sso_bytes24_borrow_hdr_wp hlen hslack]
    have hSlackU : ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ⊢
        |==> ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) := by
      rw [← hslack]; exact ptsTo_uninit_of_full _ _
    refine Entails.trans (Q := ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
      (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (strPtr + 1#64) .full bs ∗
       ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8)) (by sep_perm) ?_
    refine Entails.trans (sepConj_mono hSlackU (Entails.refl _)) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    change _ ⊢ emp ∗ _
    refine Entails.trans ?_ (sepConj_mono (Entails.refl emp) (sepOr_intro_left _ _))
    sep_frame
  · -- Long branch
    refine sepExists_elim fun cap => sepExists_elim fun dataPtr => ?_
    dsimp only [LibcxxStringLongAt]
    refine pure_sepConj_elim_left fun ⟨heven, hcap24, hlen, hne, hva⟩ => ?_
    have hcap64 : cap < 2 ^ 64 := by
      have : USER_VA_LIMIT < 2 ^ 64 := by unfold USER_VA_LIMIT; omega
      omega
    refine wpProgCall_enter (A := arm64V4Arch) (P := P) (mf := { fn := stringAt_l2, cc := 0 }) rfl rfl fun ab _ => ?_
    change (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (strPtr + 16#64) .full dataPtr ∗
        ptsTo dataPtr .full (bs ++ [0#8]) ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
        block dataPtr cap) ∗ emp ⊢ _
    rw [sepConj_emp]
    prog_steps_block
    have hCmp : (BitVec.ule (if (BitVec.zeroExtend 32 ((BitVec.ofNat 64 cap ||| 1#64).truncate 8) &&& 1#32) == 0#32
        then BitVec.zeroExtend 64 ((BitVec.ofNat 64 cap ||| 1#64).truncate 8) >>> 1
        else BitVec.ofNat 64 bs.length) pos) = false := by
      rw [long_tag_and1_w32_eq_one cap]
      have hneq : (1#32 == 0#32) = false := by decide
      rw [hneq]
      simp only [Bool.false_eq_true, ↓reduceIte, BitVec.ule_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat]
      have hlt : bs.length < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    simp only [hCmp, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    have hTag1 : (BitVec.truncate 32 (BitVec.zeroExtend 64 ((BitVec.ofNat 64 cap ||| 1#64).truncate 8)) &&& 1#32 != 0#32) = true := by
      rw [long_tag_trunc32_and1_eq_one cap]; decide
    simp only [hTag1, ↓reduceIte]
    refine Entails.trans ?_ (bupd_intro _)
    change _ ⊢ emp ∗ _
    refine Entails.trans ?_ (sepConj_mono (Entails.refl emp) (sepOr_intro_right _ _))
    refine Entails.trans ?_ (sepConj_mono (Entails.refl emp)
      (sepExists_intro (fun c => ∃ₛ d, ⌜[Val.int .w64 (dataPtr + pos)] = [Val.int .w64 (d + pos)]⌝ ∗
        LibcxxStringLongAt block strPtr bs c d) cap))
    refine Entails.trans ?_ (sepConj_mono (Entails.refl emp)
      (sepExists_intro (fun d => ⌜[Val.int .w64 (dataPtr + pos)] = [Val.int .w64 (d + pos)]⌝ ∗
        LibcxxStringLongAt block strPtr bs cap d) dataPtr))
    dsimp only [LibcxxStringLongAt]
    sep_frame

/-! ## 7. `basic_string<char>::assign(const char*, size_t)` (`stringAssignPtrLen_l2`) -/

theorem stringAssignPtrLen_wp {ext : Arm64EnvCtx} {tp : BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (spec : V4CallSpec SepProp) (x0 x1 x2 : BitVec 64)
    (hCall : ext.calls 0 1 spec) :
    spec.pre [.int .w64 x0, .int .w64 x1, .int .w64 x2] ⊢
      wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty 1 { fn := stringAssignPtrLen_l2, cc := 0 })
        ext { tlsBase := tp } onExit 1 0 [.int .w64 x0, .int .w64 x1, .int .w64 x2]
        (spec.post [.int .w64 x0, .int .w64 x1, .int .w64 x2]) := by
  refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (mf := { fn := stringAssignPtrLen_l2, cc := 0 }) rfl rfl rfl fun _ _ => ?_
  prog_steps
  refine wpProgTerm_tailCall_ext (A := arm64V4Arch)
    (P := MidProg.add MidProg.empty 1 { fn := stringAssignPtrLen_l2, cc := 0 })
    (spec := spec) (F := emp) rfl hCall
    (by change spec.pre [.int .w64 x0, .int .w64 x1, .int .w64 x2] ⊢
          (spec.pre [.int .w64 x0, .int .w64 x1, .int .w64 x2] ∗ emp); sep_perm) fun rets => by
      change (spec.post [.int .w64 x0, .int .w64 x1, .int .w64 x2] rets ∗ emp) ⊢
        spec.post [.int .w64 x0, .int .w64 x1, .int .w64 x2] rets
      sep_perm

/-! ## 8. `basic_string<char>::resize(size_t, char)` (`stringResize_l2`: Shrink & Full) -/

private theorem stringResize_block4_long_wp {P : MidProg} {ext : Arm64EnvCtx} {tp : BitVec 64}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {strPtr nBv dataPtr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat} {F : SepProp}
    (hlen : bs.length < cap) (hle : nBv.toNat ≤ bs.length)
    (hva : dataPtr.toNat + cap ≤ USER_VA_LIMIT)
    (hPost : (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 (bs.take nBv.toNat).length) ∗
        ptsToU64 (strPtr + 16#64) .full dataPtr ∗
        ptsTo dataPtr .full (bs.take nBv.toNat ++ [0#8]) ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 ((bs.take nBv.toNat).length + 1))
          (cap - ((bs.take nBv.toNat).length + 1)) ∗ F) ⊢ post []) :
    (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
     ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
     ptsToU64 (strPtr + 16#64) .full dataPtr ∗
     ptsTo dataPtr .full (bs ++ [0#8]) ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := tp } onExit) .erased
        ext { tlsBase := tp } stringResize_l2 ab
        post tailPost onExit 4 [.int .w64 strPtr, .int .w64 nBv] := by
  prog_steps_block
  have hnBv : BitVec.ofNat 64 nBv.toNat = nBv := by simp
  have hPrep : (ptsTo dataPtr .full (bs ++ [0#8]) ∗
      ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
      ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
      ptsToU64 (strPtr + 8#64) .full nBv ∗
      ptsToU64 (strPtr + 16#64) .full dataPtr ∗ F) ⊢
      |==> (ptsToUninit (dataPtr + nBv) 1 ∗
        ptsTo dataPtr .full (bs.take nBv.toNat) ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (nBv.toNat + 1)) (cap - (nBv.toNat + 1)) ∗
        ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
        ptsToU64 (strPtr + 8#64) .full nBv ∗
        ptsToU64 (strPtr + 16#64) .full dataPtr ∗ F) := by
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (long_shrink_prepare_wp hlen hle hva) (Entails.refl _))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono (by rw [hnBv]; sep_perm))))
  refine Entails.trans (by dsimp only [Val.encodeLE, Val.asInt, ptsToU8]; sep_perm) (wpOps_store_elim_bupd (h1 := hPrep) ?_)
  prog_steps_block
  refine Entails.trans ?_ hPost
  have hcap64 : cap ≤ 2 ^ 64 := by
    have : USER_VA_LIMIT ≤ 2 ^ 64 := by unfold USER_VA_LIMIT; omega
    omega
  have htake : (bs.take nBv.toNat).length = nBv.toNat := by simp [hle]
  have hjoin : (ptsTo dataPtr .full (bs.take nBv.toNat) ∗ ptsTo (dataPtr + nBv) .full [0#8]) =
      ptsTo dataPtr .full (bs.take nBv.toNat ++ [0#8]) := by
    rw [ptsTo_append (by rw [htake]; simp; omega), htake, hnBv]
  rw [htake, hnBv]
  refine Entails.trans (Q := (ptsTo dataPtr .full (bs.take nBv.toNat) ∗ ptsTo (dataPtr + nBv) .full [0#8]) ∗
    (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
     ptsToU64 (strPtr + 8#64) .full nBv ∗
     ptsToU64 (strPtr + 16#64) .full dataPtr ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (nBv.toNat + 1)) (cap - (nBv.toNat + 1)) ∗ F)) (by sep_perm) ?_
  rw [hjoin]
  sep_perm

private theorem stringResize_sso_shrink_body {P : MidProg} {ext : Arm64EnvCtx} {tp : BitVec 64}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {strPtr nBv : BitVec 64} {bs slack : List (BitVec 8)} {F : SepProp}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) (hle : nBv.toNat ≤ bs.length)
    (hPost : (LibcxxStringSsoAt strPtr (bs.take nBv.toNat) ∗ F) ⊢ post []) :
    (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
     ptsTo (strPtr + 1#64) .full (((ssoAllBytesWp bs slack).drop 1).take 7) ∗
     ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE (ssoAllBytesWp bs slack) 8) ∗
     ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoAllBytesWp bs slack) 16) ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := tp } onExit) .erased
        ext { tlsBase := tp } stringResize_l2 ab
        post tailPost onExit 3 [.int .w64 strPtr, .int .w64 nBv] := by
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
     ptsTo (strPtr + 1#64) .full (((ssoAllBytesWp bs slack).drop 1).take 7) ∗
     ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE (ssoAllBytesWp bs slack) 8) ∗
     ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoAllBytesWp bs slack) 16)) ∗ F) ?_
  rw [← sso_bytes24_borrow_hdr_wp hlen hslack, sepConj_assoc, sepConj_assoc, sepConj_assoc]
  prog_steps_block
  have hnBv : BitVec.ofNat 64 nBv.toNat = nBv := by simp
  have hSlackU : ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ⊢
      |==> ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) := by
    rw [← hslack]; exact ptsTo_uninit_of_full _ _
  have hPrep : (ptsToU8 strPtr .full (BitVec.truncate 8 (nBv.truncate 32 <<< 1)) ∗
      ptsTo (strPtr + 1#64) .full bs ∗
      ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
      ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗ F) ⊢
      |==> (ptsToUninit (strPtr + 1#64 + nBv) 1 ∗
        ptsToU8 strPtr .full (BitVec.truncate 8 (nBv.truncate 32 <<< 1)) ∗
        ptsTo (strPtr + 1#64) .full (bs.take nBv.toNat) ∗
        ptsToUninit (strPtr + BitVec.ofNat 64 (nBv.toNat + 2)) (22 - nBv.toNat) ∗ F) := by
    refine Entails.trans (Q := ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
      (ptsToU8 strPtr .full (BitVec.truncate 8 (nBv.truncate 32 <<< 1)) ∗
       ptsTo (strPtr + 1#64) .full bs ∗
       ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗ F)) (by sep_perm) ?_
    refine Entails.trans (sepConj_mono hSlackU (Entails.refl _)) (Entails.trans (bupd_frame_r _ _) ?_)
    refine Entails.trans (bupd_mono (Q := (ptsTo (strPtr + 1#64) .full bs ∗
      ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
      ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ∗
      (ptsToU8 strPtr .full (BitVec.truncate 8 (nBv.truncate 32 <<< 1)) ∗ F)) (by sep_perm)) ?_
    refine Entails.trans (bupd_mono (sepConj_mono (sso_shrink_prepare_wp hlen hle) (Entails.refl _))) ?_
    refine Entails.trans (bupd_mono (bupd_frame_r _ _)) (by rw [bupd_trans]; exact bupd_mono (by rw [hnBv]; sep_perm))
  refine Entails.trans (by dsimp only [Val.encodeLE, Val.asInt, ptsToU8]; sep_perm) (wpOps_store_elim_bupd (h1 := hPrep) ?_)
  prog_steps_block
  refine Entails.trans ?_ hPost
  have htake : (bs.take nBv.toNat).length = nBv.toNat := by simp [hle]
  have ha1 : strPtr + 1#64 + nBv = strPtr + BitVec.ofNat 64 (nBv.toNat + 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  dsimp only [LibcxxStringSsoAt, ptsToU8]
  rw [htake, ha1, sso_shl1_tag_wp (by omega)]
  sep_frame

/-- Zero-callee shrink-only V5 WP proof for `resize(n, c)` (`n ≤ bs.length`). -/
theorem stringResize_shrink_wp {envCtx : Arm64EnvCtx} {tp : BitVec 64} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (block : BitVec 64 → Nat → SepProp) (strPtr nBv cBv : BitVec 64) (bs : List (BitVec 8)) :
    (⌜nBv.toNat ≤ bs.length⌝ ∗ LibcxxStringAt block strPtr bs) ⊢
      uninitBupd arm64V4Arch.logic
        (wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringResize_l2 ab
          (fun rets => |==> (allocaRes stringResize_l2.allocas ab ∗
            (⌜rets = []⌝ ∗ LibcxxStringAt block strPtr (bs.take nBv.toNat))))
          (fun rets => |==> (allocaRes stringResize_l2.allocas ab ∗
            (⌜rets = []⌝ ∗ LibcxxStringAt block strPtr (bs.take nBv.toNat))))
          onExit [.int .w64 strPtr, .int .w64 nBv, .int .w64 cBv]) := by
  refine pure_sepConj_elim_left fun hle => ?_
  dsimp only [LibcxxStringAt]
  refine sepOr_elim ?_ ?_
  · -- SSO shrink
    dsimp only [LibcxxStringSsoAt]
    refine pure_sepConj_elim_left fun hlen => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
      (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (strPtr + 1#64) .full bs ∗
       ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8))
      (uninitBupd_materialize arm64V4Arch.logic _ _ _ _ fun slack hslack => ?_)
    refine Entails.trans ?_ (uninitBupd_intro arm64V4Arch.logic _)
    change (ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
       (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
        ptsTo (strPtr + 1#64) .full bs ∗
        ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8)) ⊢ _
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (strPtr + 1#64) .full bs ∗
       ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
       ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack)) ?_
    rw [sso_bytes24_borrow_hdr_wp hlen hslack]
    prog_steps_block
    have hLe : (BitVec.ule nBv (if (BitVec.zeroExtend 32 (BitVec.ofNat 8 (bs.length * 2)) &&& 1#32) == 0#32
        then BitVec.zeroExtend 64 (BitVec.ofNat 8 (bs.length * 2)) >>> 1
        else Arm64.word64OfBytesLE (ssoAllBytesWp bs slack) 8)) = true := by
      simp only [sso_tag_and1_w32_eq_zero hlen, beq_self_eq_true, ↓reduceIte,
        sso_tag_lshr1_nat_eq hlen, BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat]
      omega
    simp only [hLe, ↓reduceIte]
    prog_steps_block
    have hTag0 : (BitVec.zeroExtend 64 (BitVec.ofNat 8 (bs.length * 2)) &&& 1#64 != 0#64) = false := by
      simp [sso_tag_and1_eq_zero hlen]
    simp only [hTag0, Bool.false_eq_true, ↓reduceIte]
    rw [← sso_bytes24_borrow_hdr_wp hlen hslack]
    prog_steps_block
    have hnBv : BitVec.ofNat 64 nBv.toNat = nBv := by simp
    have hSlackU : ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ⊢
        |==> ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) := by
      rw [← hslack]; exact ptsTo_uninit_of_full _ _
    have hPrep : (ptsToU8 strPtr .full (BitVec.truncate 8 (nBv.truncate 32 <<< 1)) ∗
        ptsTo (strPtr + 1#64) .full bs ∗
        ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
        ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) ⊢
        |==> (ptsToUninit (strPtr + 1#64 + nBv) 1 ∗
          ptsToU8 strPtr .full (BitVec.truncate 8 (nBv.truncate 32 <<< 1)) ∗
          ptsTo (strPtr + 1#64) .full (bs.take nBv.toNat) ∗
          ptsToUninit (strPtr + BitVec.ofNat 64 (nBv.toNat + 2)) (22 - nBv.toNat)) := by
      refine Entails.trans (Q := ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
        (ptsToU8 strPtr .full (BitVec.truncate 8 (nBv.truncate 32 <<< 1)) ∗
         ptsTo (strPtr + 1#64) .full bs ∗
         ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8)) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono hSlackU (Entails.refl _)) (Entails.trans (bupd_frame_r _ _) ?_)
      refine Entails.trans (bupd_mono (Q := (ptsTo (strPtr + 1#64) .full bs ∗
        ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
        ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ∗
        ptsToU8 strPtr .full (BitVec.truncate 8 (nBv.truncate 32 <<< 1))) (by sep_perm)) ?_
      refine Entails.trans (bupd_mono (sepConj_mono (sso_shrink_prepare_wp hlen hle) (Entails.refl _))) ?_
      refine Entails.trans (bupd_mono (bupd_frame_r _ _)) (by rw [bupd_trans]; exact bupd_mono (by rw [hnBv]; sep_perm))
    refine Entails.trans (by dsimp only [Val.encodeLE, Val.asInt, ptsToU8]; sep_perm)
      (Entails.trans hPrep (Entails.trans (bupd_mono ?_) (instElimBupdWpOpsStore arm64V4Arch _ _ _ _ _ _ _ _ _ _).elim_bupd))
    prog_steps_block
    refine Entails.trans ?_ (bupd_intro _)
    change _ ⊢ emp ∗ (⌜([] : List Val) = []⌝ ∗ LibcxxStringAt block strPtr (bs.take nBv.toNat))
    refine Entails.trans ?_ (sepConj_mono (Entails.refl emp)
      (sepConj_mono (Entails.refl _) (libcxxStringAt_of_sso block strPtr (bs.take nBv.toNat))))
    have htake : (bs.take nBv.toNat).length = nBv.toNat := by simp [hle]
    have ha1 : strPtr + 1#64 + nBv = strPtr + BitVec.ofNat 64 (nBv.toNat + 1) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    dsimp only [LibcxxStringSsoAt, ptsToU8]
    rw [htake, ha1, sso_shl1_tag_wp (by omega)]
    sep_frame
  · -- Long shrink
    refine sepExists_elim fun cap => sepExists_elim fun dataPtr => ?_
    dsimp only [LibcxxStringLongAt]
    refine pure_sepConj_elim_left fun ⟨heven, hcap24, hlen, hne, hva⟩ => ?_
    have hcap64 : cap < 2 ^ 64 := by
      have : USER_VA_LIMIT < 2 ^ 64 := by unfold USER_VA_LIMIT; omega
      omega
    refine Entails.trans ?_ (uninitBupd_intro arm64V4Arch.logic _)
    prog_steps_block
    have hLe : (BitVec.ule nBv (if (BitVec.zeroExtend 32 ((BitVec.ofNat 64 cap ||| 1#64).truncate 8) &&& 1#32) == 0#32
        then BitVec.zeroExtend 64 ((BitVec.ofNat 64 cap ||| 1#64).truncate 8) >>> 1
        else BitVec.ofNat 64 bs.length)) = true := by
      rw [long_tag_and1_w32_eq_one cap]
      have hneq : (1#32 == 0#32) = false := by decide
      rw [hneq]
      simp only [Bool.false_eq_true, ↓reduceIte, BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat]
      have hlt : bs.length < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    simp only [hLe, ↓reduceIte]
    prog_steps_block
    simp only [long_tag_and1_ne_zero cap, ↓reduceIte]
    prog_steps_block
    have hnBv : BitVec.ofNat 64 nBv.toNat = nBv := by simp
    have hPrep : (ptsTo dataPtr .full (bs ++ [0#8]) ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
        ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
        ptsToU64 (strPtr + 8#64) .full nBv ∗
        ptsToU64 (strPtr + 16#64) .full dataPtr ∗ block dataPtr cap) ⊢
        |==> (ptsToUninit (dataPtr + nBv) 1 ∗
          ptsTo dataPtr .full (bs.take nBv.toNat) ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 (nBv.toNat + 1)) (cap - (nBv.toNat + 1)) ∗
          ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
          ptsToU64 (strPtr + 8#64) .full nBv ∗
          ptsToU64 (strPtr + 16#64) .full dataPtr ∗ block dataPtr cap) := by
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono (long_shrink_prepare_wp hlen hle hva) (Entails.refl _))
          (Entails.trans (bupd_frame_r _ _) (bupd_mono (by rw [hnBv]; sep_perm))))
    refine Entails.trans (by sep_perm)
      (Entails.trans hPrep (Entails.trans (bupd_mono ?_) (instElimBupdWpOpsStore arm64V4Arch _ _ _ _ _ _ _ _ _ _).elim_bupd))
    prog_steps_block
    refine Entails.trans ?_ (bupd_intro _)
    change _ ⊢ emp ∗ (⌜([] : List Val) = []⌝ ∗ LibcxxStringAt block strPtr (bs.take nBv.toNat))
    refine Entails.trans ?_ (sepConj_mono (Entails.refl emp)
      (sepConj_mono (Entails.refl _) (libcxxStringAt_of_long block strPtr (bs.take nBv.toNat) cap dataPtr)))
    have htake : (bs.take nBv.toNat).length = nBv.toNat := by simp [hle]
    have hjoin : (ptsTo dataPtr .full (bs.take nBv.toNat) ∗ ptsTo (dataPtr + nBv) .full [0#8]) =
        ptsTo dataPtr .full (bs.take nBv.toNat ++ [0#8]) := by
      rw [ptsTo_append (by rw [htake]; simp; omega), htake, hnBv]
    dsimp only [LibcxxStringLongAt]
    rw [htake, hnBv]
    refine Entails.trans (Q := (ptsTo dataPtr .full (bs.take nBv.toNat) ∗ ptsTo (dataPtr + nBv) .full [0#8]) ∗
      (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
       ptsToU64 (strPtr + 8#64) .full nBv ∗
       ptsToU64 (strPtr + 16#64) .full dataPtr ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (nBv.toNat + 1)) (cap - (nBv.toNat + 1)) ∗ block dataPtr cap)) (by sep_perm) ?_
    rw [hjoin]
    sep_frame
    exact ⟨heven, hcap24, by omega, hne, hva⟩

/-- Full shrink + `append`-delegating grow V5 WP proof for `resize(n, c)`. -/
theorem stringResize_wp {ext : Arm64EnvCtx} {tp : BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (strPtr nBv cBv : BitVec 64) (bs : List (BitVec 8))
    (countGuard : Nat → Prop)
    (hAppend : ext.calls 0 1 (v4AppendFillSpec heapPre heapPost block bs countGuard))
    (hHeap : heapPre ⊢ heapPost) :
    (⌜bs.length < nBv.toNat → countGuard (nBv.toNat - bs.length)⌝ ∗
     LibcxxStringAt block strPtr bs ∗ heapPre) ⊢
      wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty 1 { fn := stringResize_l2, cc := 0 })
        ext { tlsBase := tp } onExit 1 0 [.int .w64 strPtr, .int .w64 nBv, .int .w64 cBv]
        (fun rets => ⌜rets = []⌝ ∗
          LibcxxStringAt block strPtr
            (if nBv.toNat ≤ bs.length then bs.take nBv.toNat
             else bs ++ List.replicate (nBv.toNat - bs.length) (cBv.truncate 8)) ∗ heapPost) := by
  let P := MidProg.add MidProg.empty 1 { fn := stringResize_l2, cc := 0 }
  refine pure_sepConj_elim_left fun hGuard => ?_
  dsimp only [LibcxxStringAt]
  refine Entails.trans sepOr_sepConj_l (sepOr_elim ?_ ?_)
  · -- SSO branch
    dsimp only [LibcxxStringSsoAt]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hlen => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
      (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (strPtr + 1#64) .full bs ∗
       ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗ heapPre))
      (wpProgCall_materialize_uninit arm64V4Arch .erased P ext { tlsBase := tp } onExit _ _ _ _ _ _ _ fun slack hslack => ?_)
    change (ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
       (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
        ptsTo (strPtr + 1#64) .full bs ∗
        ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗ heapPre)) ⊢ _
    refine wpProgCall_enter (A := arm64V4Arch) (P := P) (mf := { fn := stringResize_l2, cc := 0 }) rfl rfl fun ab _ => ?_
    change ((ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
       (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
        ptsTo (strPtr + 1#64) .full bs ∗
        ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗ heapPre)) ∗ emp) ⊢ _
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (strPtr + 1#64) .full bs ∗
       ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
       ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) ∗ heapPre) ?_
    rw [sso_bytes24_borrow_hdr_wp hlen hslack, sepConj_assoc, sepConj_assoc, sepConj_assoc]
    prog_steps_block
    by_cases hle : nBv.toNat ≤ bs.length
    · -- SSO shrink
      have hLe : (BitVec.ule nBv (if (BitVec.zeroExtend 32 (BitVec.ofNat 8 (bs.length * 2)) &&& 1#32) == 0#32
          then BitVec.zeroExtend 64 (BitVec.ofNat 8 (bs.length * 2)) >>> 1
          else Arm64.word64OfBytesLE (ssoAllBytesWp bs slack) 8)) = true := by
        simp only [sso_tag_and1_w32_eq_zero hlen, beq_self_eq_true, ↓reduceIte,
          sso_tag_lshr1_nat_eq hlen, BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat]
        omega
      simp only [hLe, ↓reduceIte]
      prog_steps_block
      have hTag0 : (BitVec.zeroExtend 64 (BitVec.ofNat 8 (bs.length * 2)) &&& 1#64 != 0#64) = false := by
        simp [sso_tag_and1_eq_zero hlen]
      simp only [hTag0, Bool.false_eq_true, ↓reduceIte]
      refine stringResize_sso_shrink_body hlen hslack hle ?_
      simp only [hle, ↓reduceIte]
      change _ ⊢ |==> (emp ∗ (⌜True⌝ ∗ LibcxxStringAt block strPtr (bs.take nBv.toNat) ∗ heapPost))
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans (by sep_perm : _ ⊢ emp ∗ (LibcxxStringSsoAt strPtr (bs.take nBv.toNat) ∗ heapPre)) ?_
      refine sepConj_mono (Entails.refl emp) (pure_sepConj_intro_left trivial ?_)
      exact sepConj_mono (libcxxStringAt_of_sso block strPtr (bs.take nBv.toNat)) hHeap
    · -- SSO grow (tail-call `append(nBv - bs.length, cBv)`)
      have hgt : bs.length < nBv.toNat := by omega
      have hLe : (BitVec.ule nBv (if (BitVec.zeroExtend 32 (BitVec.ofNat 8 (bs.length * 2)) &&& 1#32) == 0#32
          then BitVec.zeroExtend 64 (BitVec.ofNat 8 (bs.length * 2)) >>> 1
          else Arm64.word64OfBytesLE (ssoAllBytesWp bs slack) 8)) = false := by
        simp only [sso_tag_and1_w32_eq_zero hlen, beq_self_eq_true, ↓reduceIte,
          sso_tag_lshr1_nat_eq hlen, BitVec.ule_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat]
        omega
      have hdiff : (nBv - BitVec.ofNat 64 bs.length).toNat = nBv.toNat - bs.length := by
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        have : bs.length < 2 ^ 64 := by omega
        have : nBv.toNat < 2 ^ 64 := nBv.isLt
        omega
      simp only [hLe, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      refine wpProgTerm_tailCall_ext_bupd (A := arm64V4Arch) (P := P)
        (spec := v4AppendFillSpec heapPre heapPost block bs countGuard) (F := emp) rfl hAppend ?_ (fun rets => ?_)
      · simp only [envGetList, List.map_cons, List.map_nil, 
          envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some,
          sso_tag_and1_w32_eq_zero hlen, beq_self_eq_true, ↓reduceIte,
          sso_tag_lshr1_nat_eq hlen, v4AppendFillSpec, hdiff]
        change _ ⊢ |==> ((⌜countGuard (nBv.toNat - bs.length)⌝ ∗ LibcxxStringAt block strPtr bs ∗ heapPre) ∗ emp)
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
           ptsTo (strPtr + 1#64) .full (((ssoAllBytesWp bs slack).drop 1).take 7) ∗
           ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE (ssoAllBytesWp bs slack) 8) ∗
           ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoAllBytesWp bs slack) 16)) ∗ heapPre) ?_
        rw [← sso_bytes24_borrow_hdr_wp hlen hslack]
        have hSlackU : ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ⊢
            |==> ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) := by
          rw [← hslack]; exact ptsTo_uninit_of_full _ _
        refine Entails.trans (Q := ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
          (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
           ptsTo (strPtr + 1#64) .full bs ∗
           ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗ heapPre)) (by sep_perm) ?_
        refine Entails.trans (sepConj_mono hSlackU (Entails.refl _)) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
        have hSso : (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
            ptsTo (strPtr + 1#64) .full bs ∗
            ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
            ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ⊢
            LibcxxStringAt block strPtr bs := by
          refine Entails.trans ?_ (libcxxStringAt_of_sso block strPtr bs)
          dsimp only [LibcxxStringSsoAt]; sep_frame
        refine Entails.trans (Q := (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
            ptsTo (strPtr + 1#64) .full bs ∗
            ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
            ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ∗ heapPre)
          (by sep_perm) (Entails.trans (sepConj_mono hSso (Entails.refl heapPre)) ?_)
        have hcg := hGuard hgt
        sep_frame
      · simp only [envGetList, List.map_cons, List.map_nil, 
          envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some,
          sso_tag_and1_w32_eq_zero hlen, beq_self_eq_true, ↓reduceIte,
          sso_tag_lshr1_nat_eq hlen, v4AppendFillSpec, hdiff, hle, ↓reduceIte]
        change ((⌜rets = []⌝ ∗ LibcxxStringAt block strPtr
            (bs ++ List.replicate (nBv.toNat - bs.length) (cBv.truncate 8)) ∗ heapPost) ∗ emp) ⊢
          |==> (emp ∗ (⌜rets = []⌝ ∗ LibcxxStringAt block strPtr
            (bs ++ List.replicate (nBv.toNat - bs.length) (cBv.truncate 8)) ∗ heapPost))
        refine Entails.trans ?_ (bupd_intro _)
        sep_perm
  · -- Long branch
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun cap => ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun dataPtr => ?_
    dsimp only [LibcxxStringLongAt]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨heven, hcap24, hlen, hne, hva⟩ => ?_
    have hcap64 : cap < 2 ^ 64 := by
      have : USER_VA_LIMIT < 2 ^ 64 := by unfold USER_VA_LIMIT; omega
      omega
    have hneq : (1#32 == 0#32) = false := by decide
    refine wpProgCall_enter (A := arm64V4Arch) (P := P) (mf := { fn := stringResize_l2, cc := 0 }) rfl rfl fun ab _ => ?_
    change ((ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (strPtr + 16#64) .full dataPtr ∗
        ptsTo dataPtr .full (bs ++ [0#8]) ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
        block dataPtr cap) ∗ heapPre) ∗ emp ⊢ _
    rw [sepConj_emp, sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc]
    prog_steps_block
    by_cases hle : nBv.toNat ≤ bs.length
    · -- Long shrink
      have hLe : (BitVec.ule nBv (if (BitVec.zeroExtend 32 ((BitVec.ofNat 64 cap ||| 1#64).truncate 8) &&& 1#32) == 0#32
          then BitVec.zeroExtend 64 ((BitVec.ofNat 64 cap ||| 1#64).truncate 8) >>> 1
          else BitVec.ofNat 64 bs.length)) = true := by
        rw [long_tag_and1_w32_eq_one cap, hneq]
        simp only [Bool.false_eq_true, ↓reduceIte, BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat]
        have hlt : bs.length < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt hlt]
        omega
      simp only [hLe, ↓reduceIte]
      prog_steps_block
      simp only [long_tag_and1_ne_zero cap, ↓reduceIte]
      refine stringResize_block4_long_wp hlen hle hva ?_
      simp only [hle, ↓reduceIte]
      change _ ⊢ |==> (emp ∗ (⌜True⌝ ∗ LibcxxStringAt block strPtr (bs.take nBv.toNat) ∗ heapPost))
      refine Entails.trans ?_ (bupd_intro _)
      have hLong : (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
          ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 (bs.take nBv.toNat).length) ∗
          ptsToU64 (strPtr + 16#64) .full dataPtr ∗
          ptsTo dataPtr .full (bs.take nBv.toNat ++ [0#8]) ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 ((bs.take nBv.toNat).length + 1))
            (cap - ((bs.take nBv.toNat).length + 1)) ∗
          block dataPtr cap) ⊢ LibcxxStringAt block strPtr (bs.take nBv.toNat) := by
        refine Entails.trans ?_ (libcxxStringAt_of_long block strPtr (bs.take nBv.toNat) cap dataPtr)
        dsimp only [LibcxxStringLongAt]
        have htake : (bs.take nBv.toNat).length = nBv.toNat := by simp [hle]
        sep_frame
        exact ⟨heven, hcap24, by omega, hne, hva⟩
      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hLong hHeap) ?_)
      sep_frame
    · -- Long grow (tail-call `append(nBv - bs.length, cBv)`)
      have hgt : bs.length < nBv.toNat := by omega
      have hLe : (BitVec.ule nBv (if (BitVec.zeroExtend 32 ((BitVec.ofNat 64 cap ||| 1#64).truncate 8) &&& 1#32) == 0#32
          then BitVec.zeroExtend 64 ((BitVec.ofNat 64 cap ||| 1#64).truncate 8) >>> 1
          else BitVec.ofNat 64 bs.length)) = false := by
        rw [long_tag_and1_w32_eq_one cap, hneq]
        simp only [Bool.false_eq_true, ↓reduceIte, BitVec.ule_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat]
        have hlt : bs.length < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt hlt]
        omega
      have hdiff : (nBv - BitVec.ofNat 64 bs.length).toNat = nBv.toNat - bs.length := by
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        have : bs.length < 2 ^ 64 := by omega
        have : nBv.toNat < 2 ^ 64 := nBv.isLt
        omega
      simp only [hLe, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      refine wpProgTerm_tailCall_ext (A := arm64V4Arch) (P := P)
        (spec := v4AppendFillSpec heapPre heapPost block bs countGuard) (F := emp) rfl hAppend ?_ (fun rets => ?_)
      · simp only [envGetList, List.map_cons, List.map_nil, 
          envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some,
          long_tag_and1_w32_eq_one cap, hneq, Bool.false_eq_true, ↓reduceIte,
          v4AppendFillSpec, hdiff]
        change _ ⊢ ((⌜countGuard (nBv.toNat - bs.length)⌝ ∗ LibcxxStringAt block strPtr bs ∗ heapPre) ∗ emp)
        have hLong : (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
            ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsToU64 (strPtr + 16#64) .full dataPtr ∗
            ptsTo dataPtr .full (bs ++ [0#8]) ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
            block dataPtr cap) ⊢ LibcxxStringAt block strPtr bs := by
          refine Entails.trans ?_ (libcxxStringAt_of_long block strPtr bs cap dataPtr)
          dsimp only [LibcxxStringLongAt]; sep_frame
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hLong (Entails.refl heapPre)) ?_)
        have hcg := hGuard hgt
        sep_frame
      · simp only [envGetList, List.map_cons, List.map_nil, 
          envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some,
          long_tag_and1_w32_eq_one cap, hneq, Bool.false_eq_true, ↓reduceIte,
          v4AppendFillSpec, hdiff, hle, ↓reduceIte]
        change ((⌜rets = []⌝ ∗ LibcxxStringAt block strPtr
            (bs ++ List.replicate (nBv.toNat - bs.length) (cBv.truncate 8)) ∗ heapPost) ∗ emp) ⊢
          |==> (emp ∗ (⌜rets = []⌝ ∗ LibcxxStringAt block strPtr
            (bs ++ List.replicate (nBv.toNat - bs.length) (cBv.truncate 8)) ∗ heapPost))
        refine Entails.trans ?_ (bupd_intro _)
        sep_perm

/-! ## 9. Generated-Atom Lowering Adapters (`stringAt` live-veneers & `stringResize` shrink-only) -/

private theorem atomLiveVeneersLoaded_of_all_dead {ctx : SepProp} {atom : CodeAtom}
    {hints : Arm64AtomHints} {pl : LinkPlacement}
    (hDead : atom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        hints.blocks.all (fun b => b.dead || decide (r.offset < b.off) || decide (b.off + b.insnsLen * 4 ≤ r.offset))
      else true) = true := by decide) :
    ctx ⊢ AtomLiveVeneersLoaded atom hints pl := by
  have hEmp : emp ⊢ AtomLiveVeneersLoaded atom hints pl :=
    atomLiveVeneersLoaded_of_relocs fun r hr hk hLive => by
      exfalso
      have hr' := (List.all_eq_true.mp hDead) r hr
      have hk' : (r.kind == .call26 || r.kind == .jump26) = true := by
        rcases hk with h | h <;> simp [h]
      simp only [hk', ↓reduceIte] at hr'
      rcases hLive with ⟨b, hb, hnd, hlo, hhi⟩
      have hb' := (List.all_eq_true.mp hr') b hb
      simp only [hnd, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hb'
      omega
  exact Entails.trans (by sep_perm : ctx ⊢ emp ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hEmp) (sepConj_elim_left _ _))

private def maskSingleJumpVeneer (pl : LinkPlacement) (atomId : AtomId) (deadOff : Nat)
    (deadSym : String) : LinkPlacement :=
  { pl with
    symAddr := fun name =>
      if name == deadSym then (pl.veneerAt atomId deadOff).getD (pl.symAddr deadSym)
      else pl.symAddr name
    veneerAt := fun id off =>
      if id == atomId && off == deadOff then none
      else pl.veneerAt id off }

private theorem singleReloc_maskSingleJumpVeneer (atom : CodeAtom) (pl : LinkPlacement)
    (deadOff : Nat) (deadSym : String) (deadWeak : Bool)
    (hRelocs : atom.relocs = [{ offset := deadOff, kind := .jump26, target := .sym deadSym deadWeak, addend := 0 }])
    (pc : BitVec 64) (off : Nat) (w0 wElf0 : BitVec 32) :
    (match relocSiteAt atom.relocs off with
     | none => wElf0 == w0
     | some r => singleRelocRealizesWord atom.id (maskSingleJumpVeneer pl atom.id deadOff deadSym) pc off w0 wElf0 r) =
    (match relocSiteAt atom.relocs off with
     | none => wElf0 == w0
     | some r => singleRelocRealizesWord atom.id pl pc off w0 wElf0 r) := by
  unfold relocSiteAt
  rw [hRelocs]
  by_cases hOff : deadOff == off
  · have hEq : deadOff = off := beq_iff_eq.mp hOff
    subst hEq
    simp only [List.find?, beq_self_eq_true, singleRelocRealizesWord,
      maskSingleJumpVeneer, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
      LinkPlacement.isUndefWeakTarget, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      Bool.and_self, ↓reduceIte, Option.getD_none]
  · simp [hOff]

private theorem codeAtomRealizesWords_maskSingleJumpVeneer (atom : CodeAtom) (pl : LinkPlacement)
    (deadOff : Nat) (deadSym : String) (deadWeak : Bool)
    (hRelocs : atom.relocs = [{ offset := deadOff, kind := .jump26, target := .sym deadSym deadWeak, addend := 0 }]) :
    ∀ (base : BitVec 64) (n off : Nat) (aRest sRest : List (BitVec 8)),
      codeAtomRealizesWords atom (maskSingleJumpVeneer pl atom.id deadOff deadSym) base n off aRest sRest =
      codeAtomRealizesWords atom pl base n off aRest sRest := by
  intro base n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro off aRest sRest
    match n with
    | 0 => rfl
    | 1 =>
      simp only [codeAtomRealizesWords]
      exact singleReloc_maskSingleJumpVeneer atom pl deadOff deadSym deadWeak hRelocs _ _ _ _
    | k' + 2 =>
      have hNoAdrp : relaxableAdrpAddAt atom off = none := by
        unfold relaxableAdrpAddAt relocSiteAt; rw [hRelocs]; simp only [List.find?]
        cases deadOff == off <;> simp
      have hNoGot : relaxableGotPairAt atom off = none := by
        unfold relaxableGotPairAt relocSiteAt; rw [hRelocs]; simp only [List.find?]
        cases deadOff == off <;> simp
      have hNoTls : relaxableTlsIePairAt atom off = none := by
        unfold relaxableTlsIePairAt relocSiteAt; rw [hRelocs]; simp only [List.find?]
        cases deadOff == off <;> simp
      simp only [codeAtomRealizesWords, hNoAdrp, hNoGot, hNoTls]
      congr 1
      · exact singleReloc_maskSingleJumpVeneer atom pl deadOff deadSym deadWeak hRelocs _ _ _ _
      · exact ih (k' + 1) (by omega) (off + 4) (aRest.drop 4) (sRest.drop 4)

private theorem codeAtomLoaded_maskSingleJumpVeneer {ctx : SepProp}
    (atom : CodeAtom) (pl : LinkPlacement)
    (deadOff : Nat) (deadSym : String) (deadWeak : Bool)
    (hRelocs : atom.relocs = [{ offset := deadOff, kind := .jump26, target := .sym deadSym deadWeak, addend := 0 }])
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    ctx ⊢ CodeAtomLoaded atom (maskSingleJumpVeneer pl atom.id deadOff deadSym) := by
  refine Entails.trans hCode (sepExists_elim fun slice => ?_)
  refine Entails.trans ?_ (sepExists_intro _ slice)
  have hEq : codeAtomRealizesSlice atom (maskSingleJumpVeneer pl atom.id deadOff deadSym) slice =
      codeAtomRealizesSlice atom pl slice := by
    unfold codeAtomRealizesSlice
    dsimp only [maskSingleJumpVeneer]
    congr 1
    exact codeAtomRealizesWords_maskSingleJumpVeneer atom pl deadOff deadSym deadWeak hRelocs
      (pl.atomAddr atom.id) (atom.bytes.length / 4) 0 atom.bytes slice
  rw [hEq]
  exact Entails.refl _

private theorem atomVeneersLoaded_maskSingleJumpVeneer {ctx : SepProp}
    (atom : CodeAtom) (pl : LinkPlacement)
    (deadOff : Nat) (deadSym : String) (deadWeak : Bool)
    (hRelocs : atom.relocs = [{ offset := deadOff, kind := .jump26, target := .sym deadSym deadWeak, addend := 0 }]) :
    ctx ⊢ AtomVeneersLoaded atom (maskSingleJumpVeneer pl atom.id deadOff deadSym) := by
  have hEmp : emp ⊢ AtomVeneersLoaded atom (maskSingleJumpVeneer pl atom.id deadOff deadSym) :=
    atomVeneersLoaded_of_relocs fun r hr _ => by
      rw [hRelocs] at hr
      simp only [List.mem_singleton] at hr
      subst hr
      simp [maskSingleJumpVeneer]
  exact Entails.trans (by sep_perm : ctx ⊢ emp ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hEmp) (sepConj_elim_left _ _))

/-- Live-veneer-only lowering for generated `stringAt_l2` (dead throw call at offset 0x38 needs no veneer). -/
theorem stringAt_lower_live {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded std_1_basic_string_atAtom pl) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr std_1_basic_string_atAtom.id) ctx envCtx
      stringAt_cc 0 .sysv stringAt_l2 := by
  have hLower1 := arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers
    onExit std_1_basic_string_atAtom pl ctx stringAt_ccTable stringAt_cc
    stringAt_hints stringAt_l1 envCtx
    rfl (fun _ h => h) (by decide) hCode atomLiveVeneersLoaded_of_all_dead stringAt_atom_ok
    (by intro _ _ _ _ hMem; simp [stringAt_hints] at hMem)
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stringAt_l2 stringAt_l1 :=
    ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx
      (inferInstance : SepPersistent ctx) stringAt_l1 ProofLib.V4.L2.L2Hints.default
      (by simp [ProofLib.V4.L2.RodataCtxOk, ProofLib.V4.L2.L2Hints.default])
      (by simp [ProofLib.V4.L2.RawTableConsistent, ProofLib.V4.L2.rawTableLookup, ProofLib.V4.L2.L2Hints.default])
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := stringAt_l2) (fnLo := stringAt_l1)
    rfl (Entails.refl _) hRef hLower1

/-- Live-veneer-only lowering for generated `stringAtConst_l2` (dead throw call at offset 0x38 needs no veneer). -/
theorem stringAtConst_lower_live {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_atAtom pl) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr string_std_1_basic_string_atAtom.id) ctx envCtx
      stringAt_cc 0 .sysv stringAt_l2 := by
  have hLower1 := arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers
    onExit string_std_1_basic_string_atAtom pl ctx stringAtConst_ccTable stringAtConst_cc
    stringAtConst_hints stringAtConst_l1 envCtx
    rfl (fun _ h => h) (by decide) hCode atomLiveVeneersLoaded_of_all_dead stringAtConst_atom_ok
    (by intro _ _ _ _ hMem; simp [stringAtConst_hints] at hMem)
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stringAtConst_l2 stringAtConst_l1 :=
    ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx
      (inferInstance : SepPersistent ctx) stringAtConst_l1 ProofLib.V4.L2.L2Hints.default
      (by simp [ProofLib.V4.L2.RodataCtxOk, ProofLib.V4.L2.L2Hints.default])
      (by simp [ProofLib.V4.L2.RawTableConsistent, ProofLib.V4.L2.rawTableLookup, ProofLib.V4.L2.L2Hints.default])
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := stringAtConst_l2) (fnLo := stringAtConst_l1)
    rfl (Entails.refl _) hRef hLower1

/-- Zero-stack, zero-callee lowering for generated `stringResize_l2` on shrink-only paths. -/
theorem stringResize_lower_noCall {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hNoCalls : ∀ s c spec, ¬ envCtx.calls s c spec)
    (hCode : ctx ⊢ CodeAtomLoaded std_1_basic_string_resizeAtom pl) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr std_1_basic_string_resizeAtom.id) ctx envCtx
      stringResize_cc 0 .sysv stringResize_l2 := by
  let deadSym := "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc"
  let pl' := maskSingleJumpVeneer pl std_1_basic_string_resizeAtom.id 0x20 deadSym
  have hRel : std_1_basic_string_resizeAtom.relocs =
      [{ offset := 0x20, kind := .jump26, target := .sym deadSym true, addend := 0 }] := by decide
  have hCode' : ctx ⊢ CodeAtomLoaded std_1_basic_string_resizeAtom pl' :=
    codeAtomLoaded_maskSingleJumpVeneer std_1_basic_string_resizeAtom pl 0x20 deadSym true hRel hCode
  have hVen' : ctx ⊢ AtomVeneersLoaded std_1_basic_string_resizeAtom pl' :=
    atomVeneersLoaded_maskSingleJumpVeneer std_1_basic_string_resizeAtom pl 0x20 deadSym true hRel
  exact stringResize_lowerSound onExit pl' ctx envCtx hCode' hVen'
    (by intro _ _ _ _ _ _ _ hCall; exact False.elim (hNoCalls _ _ _ hCall))

end -- public section

end VerifiedLibraries.Libcxx
