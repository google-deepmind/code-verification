/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.RatchetClone0

/-!
# Shared SIMD Pair & `SessionStructure` Helpers (`Cli.RatchetEncrypt3`)

Provides shared byte-slice, 128-bit pair, `Reaches` framing, and `SessionStructureOwn`
capacity-peek lemmas used across `Cli.RatchetEncrypt*`, `Cli.RatchetDecrypt*`, and
`Cli.Handshake*` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.RatchetEncrypt3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Entails Reaches SepProp emp emp_sepConj ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append pure_sepConj_elim_left sepConj_assoc sepConj_emp sepConj_mono sepConj_mono_left
  sepExists_elim sepExists_intro sepExists_sepConj_left sepImp_intro
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoSessionData RustVecU8Own SessionStructureOwn
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pack_rustVecU8Src pure_eq_emp)

@[local simp]
theorem readSlice_zero_leBytes128_pair (a b : BitVec 128) :
    AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32 = leBytes128 a ++ leBytes128 b := by
  unfold AtomSep.Pure.readSlice leBytes128; rfl

@[local simp]
theorem word128OfBytesLE_leBytes128_pair_0 (a b : BitVec 128) :
    word128OfBytesLE (leBytes128 a ++ leBytes128 b) 0 = a := by
  have h : leBytes128 (word128OfBytesLE (leBytes128 a ++ leBytes128 b) 0) = leBytes128 a := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128] using
    congrArg (fun bs => word128OfBytesLE bs 0) h

@[local simp]
theorem word128OfBytesLE_leBytes128_pair_16 (a b : BitVec 128) :
    word128OfBytesLE (leBytes128 a ++ leBytes128 b) 16 = b := by
  have h : leBytes128 (word128OfBytesLE (leBytes128 a ++ leBytes128 b) 16) = leBytes128 b := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp),
      List.drop_append_of_le_length (by simp)]
    change (List.drop 0 (leBytes128 b)).take 16 = leBytes128 b
    rw [List.drop_zero, List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128] using
    congrArg (fun bs => word128OfBytesLE bs 0) h

theorem ptsToU128_pair_eq (addr : BitVec 64) (a b : BitVec 128) :
    (ptsToU128 addr .full a ∗ ptsToU128 (addr + 16#64) .full b) =
      ptsTo addr .full (leBytes128 a ++ leBytes128 b) :=
  (ptsTo_append (addr := addr) (dq := .full)
    (bs1 := leBytes128 a) (bs2 := leBytes128 b) (by simp)).symm

theorem reaches_apply_sub {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B R : SepProp} {post : BitVec 64 → SepProp}
    (hab : A ⊢ B) (hframe : P ⊢ A ∗ R) (hk : Reaches onExit pc (B ∗ R) post) :
    Reaches onExit pc P post :=
  AtomSep.Reaches.mono_pre (AtomSep.Entails.trans hframe (sepConj_mono_left R hab)) hk

theorem ss_cap_ne_neg1 {cap : Nat} (h63 : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by
  intro heq
  have h1 : (BitVec.ofNat 64 cap).toNat = (0#64 - 1#64 : BitVec 64).toNat := by
    rw [show BitVec.ofNat 64 cap = 0#64 - 1#64 by bv_omega]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
  change cap = 18446744073709551615 at h1; omega

theorem word64OfBytesLE_append_prefix {xs ys : List (BitVec 8)} (h : 8 ≤ xs.length) :
    word64OfBytesLE (xs ++ ys) 0 = word64OfBytesLE xs 0 := by
  have h1 : leBytes64 (word64OfBytesLE (xs ++ ys) 0) = (xs ++ ys).take 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp; omega), List.drop_zero]
  have h2 : leBytes64 (word64OfBytesLE xs 0) = xs.take 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE h, List.drop_zero]
  have h3 : (xs ++ ys).take 8 = xs.take 8 := List.take_append_of_le_length h
  have heq : leBytes64 (word64OfBytesLE (xs ++ ys) 0) = leBytes64 (word64OfBytesLE xs 0) := by
    rw [h1, h3, ← h2]
  simpa only [AtomSep.Pure.word64OfBytesLE_leBytes64] using
    congrArg (fun b => word64OfBytesLE b 0) heq

/-- Expose the first word (`localIdentityPublic` capacity) of `SessionStructureOwn` without opening
all five `RustVecU8Own` fields. -/
theorem sessionStructure_peek_cap {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (sd : ProtoSessionData) :
    SessionStructureOwn block p .full sd ⊢
      ∃ₛ cap : Nat, ∃ₛ Rest : SepProp,
        ⌜cap < 2 ^ 63⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
        Rest ∗
        ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ Rest) -∗ SessionStructureOwn block p .full sd) := by
  dsimp only [SessionStructureOwn]
  refine pure_sepConj_elim_left fun hp344 => ?_
  let Tail12 : SepProp :=
    RustVecU8Own block (p + 0x18#64) .full sd.remoteIdentityPublic ∗
    RustVecU8Own block (p + 0x30#64) .full sd.rootKey ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.VecProtoChainOwn block (p + 0x48#64) .full sd.receiverChains ∗
    RustVecU8Own block (p + 0x60#64) .full sd.aliceBaseKey ∗
    RustVecU8Own block (p + 0x78#64) .full sd.pqRatchetState ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.OptProtoChainOwn block (p + 0x90#64) .full sd.senderChain ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.OptPendingPreKeyOwn block (p + 0xf8#64) .full sd.pendingPreKey ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.OptPendingKyberOwn block (p + 0x128#64) .full sd.pendingKyberPreKey ∗
    ptsToU32 (p + 0x148#64) .full sd.sessionVersion ∗
    ptsToU32 (p + 0x14c#64) .full sd.previousCounter ∗
    ptsToU32 (p + 0x150#64) .full sd.remoteRegistrationId ∗
    ptsToU32 (p + 0x154#64) .full sd.localRegistrationId
  change RustVecU8Own block p .full sd.localIdentityPublic ∗ Tail12 ⊢ _
  dsimp only [RustVecU8Own]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
  rw [sepConj_assoc, sepConj_assoc, sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hp24, hle, hc63, hne, hbnd⟩ => ?_
  let Rest : SepProp :=
    ptsToU64 (p + 8#64) .full bufPtr ∗
    ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
    (if cap = 0 then emp
     else ptsTo bufPtr .full sd.localIdentityPublic ∗
       (if AtomSep.Dfrac.full = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 sd.localIdentityPublic.length)
            (cap - sd.localIdentityPublic.length) ∗ block bufPtr cap
        else emp)) ∗
    Tail12
  refine AtomSep.Entails.trans ?_ (sepExists_intro _ cap)
  refine AtomSep.Entails.trans ?_ (sepExists_intro _ Rest)
  rw [pure_eq_emp hc63, emp_sepConj]
  have hwand : emp ⊢
      ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ Rest) -∗ SessionStructureOwn block p .full sd) := by
    refine sepImp_intro ?_; rw [emp_sepConj]
    dsimp only [Rest]
    have hpack := pack_rustVecU8Src (block := block) (ptr := p) (bufPtr := bufPtr)
      (dq := .full) (cap := cap) (bs := sd.localIdentityPublic) ⟨hp24, hle, hc63, hne, hbnd⟩
    have h1 : (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (p + 8#64) .full bufPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        (if cap = 0 then emp
         else ptsTo bufPtr .full sd.localIdentityPublic ∗
           (if AtomSep.Dfrac.full = .full then
              ptsToUninit (bufPtr + BitVec.ofNat 64 sd.localIdentityPublic.length)
                (cap - sd.localIdentityPublic.length) ∗ block bufPtr cap
            else emp)) ∗
        Tail12) ⊢ RustVecU8Own block p .full sd.localIdentityPublic ∗ Tail12 := by
      sep_rw [hpack]; exact AtomSep.Entails.rfl
    refine AtomSep.Entails.trans h1 ?_
    dsimp only [SessionStructureOwn, Tail12]
    rw [pure_eq_emp hp344, emp_sepConj]; exact AtomSep.Entails.rfl
  refine AtomSep.Entails.trans ?_ (AtomSep.Entails.of_eq (sepConj_assoc _ Rest _))
  exact AtomSep.Entails.trans (AtomSep.Entails.of_eq (sepConj_emp _).symm)
    (sepConj_mono (by dsimp only [Rest]; sep_perm) hwand)

end LibsignalBinary.Proofs.Cli.RatchetEncrypt3
