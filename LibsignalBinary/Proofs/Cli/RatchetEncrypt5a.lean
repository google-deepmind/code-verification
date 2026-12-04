/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt3 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt4
import GeneratedLean.CliAtoms

/-!
# `libsignal_cli_ratchet::encrypt` Trust Check, Save/Apply/Store, & OTR Call Bridge (`Cli.RatchetEncrypt5`)

Proves `split_sessionStructure_localReg`, `encrypt_trust_and_finish` (`+0xa8c`), and
`reaches_otr_encrypt_at_entry` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetEncrypt5a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Qp Reaches ReachesAt SepPersistent SepProp StackBelow assert_pure_left emp emp_sepConj fdCredit fsEntries pers_dup ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToU8 ptsToUninit ptsToUninit_add ptsTo_agree ptsTo_append ptsTo_split_own pure_elim pure_intro pure_sepConj_elim_left pure_sepConj_intro_left pure_sepConj_pure regsOwn sepConj sepConj_assoc sepConj_emp sepConj_left_comm sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_congr sepExists_elim sepExists_intro sepExists_sepConj_left sepExists_sepConj_right sepImp_intro sepImp_mp)
open Carbon.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (ShaCompress IdentityKey SignalMessage OutgoingTripleRatchet)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1 spqrDeps spqrHkdfWith sendPanicsB)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word speTagBaseWord SignalProtocolErrorOwn SignalProtocolErrorAnyOwn SignalMessageOwn SignalMessageResultOwn RustVecU8Own RustVecVecU8Own IdentityKeyAt ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn VecProtoMessageKeyOwn ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn OptProtoChainOwn ProtoPendingPreKeyData OptPendingPreKeyOwn ProtoPendingKyberData OptPendingKyberOwn ProtoSessionData SessionStructureOwn OutgoingTripleRatchetOwn)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx reaches_of_sampleNttStuck)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (addressTextBytes CliAddressRef CiphertextMessageVal CiphertextMessageOwn PollReadyCiphertextResultOwn DirOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (applyOtrProto otrApplyToSessionStateSpec_frameX16 otrApplyToSessionStateSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (sessionStoreVtAtom identityStoreVtAtom saveIdentityFutVtAtom isTrustedIdentityFutVtAtom DynFutureVtableLoaded StoresTraitVtablesLoaded stores_trait_vtables_of_hrm_ctx dirUpsert DirValidRead identitiesDirBytes evalPeerIdentity)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (otrEncryptCoinsAtom coinsTapePad spqrSendTapeAfter spqrSendNextPtrAfter otrEncryptPure otrEncryptCoinsSpec_frameX16 otrEncryptCoinsSpec_frameX30 CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.RatchetDefs (encryptAtom ctx_encrypt_code aesHwStorageInv_of_ptsTo ratchetEncFinish mallocPhysCost_le_linear mallocSlotsCost_le_const)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (dealloc_no_refund_in_hrm_ctx reaches_bind_framed reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (SavedRegs96 split_ptsTo_word64 split_ptsTo_word128 reaches_materialize_uninit reaches_ptsTo_lt_pow64 reaches_blr_call relocAt_of_relocHead relocHead_vecU8 relocHead_speAny relocHead_otr)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (Words192At ptsTo_eq_words192 spe_withString_own stringCloneVecSpec_frameX16 stringCloneVecSpec_frameX30 string_clone_vec_ok reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_boxed32Ptr3 reaches_forget_boxed32Trust)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq reaches_apply_sub OptOtrSlotOwn EncryptLocals EncryptPollSlots encrypt_drop_cm_cleanup_err)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt4 (simdCsEq_trans_cs reaches_pers_extract reaches_clean_ctx vt_slot_save_identity pollReadyBool_some word64_truncate8_cons applyOtrProto_otrSessionAfter neg2_add2_ne_zero_iff neg3_add3_ne_zero_iff sepImp_mp_swap split_ptsTo_40_off8 reaches_forget_poll48 reaches_forget_pair24 reaches_opt_drop_d90 encrypt_store_session_from_e04)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom)

attribute [local simp]
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  otrApplyToSessionStateSpec_frameX16 otrApplyToSessionStateSpec_frameX30
  stringCloneVecSpec_frameX16 stringCloneVecSpec_frameX30 otrEncryptCoinsSpec_frameX16 otrEncryptCoinsSpec_frameX30

/-! ## 1. Fractional Halving (`SessionStructureOwn`), Vtable Slots, Word Splits, & `bc0` Drop -/

theorem ptsTo_half_split (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs = (ptsTo addr (.own Qp.half) bs ∗ ptsTo addr (.own Qp.half) bs) := by
  change ptsTo addr (.own Qp.full) bs = _; rw [Qp.full_eq_half_add_half, ptsTo_split_own]

private theorem own_half_ne_full : Dfrac.own Qp.half ≠ Dfrac.full := fun h => by
  have hq := congrArg (fun d => match d with | .own q => q.val | .discarded => 0) h
  dsimp only [Qp.half, Qp.full] at hq; grind

private class Halveable (F : Dfrac → SepProp) where
  halve : F .full ⊢ F (.own Qp.half) ∗ (F (.own Qp.half) -∗ F .full)

private instance halve_emp : Halveable (fun _ => emp) :=
  ⟨by rw [emp_sepConj]; exact sepImp_intro (by rw [emp_sepConj]; exact Entails.rfl)⟩

private instance halve_pure {φ : Prop} : Halveable (fun _ => ⌜φ⌝) :=
  ⟨pure_elim fun h => by rw [pure_eq_emp h]; exact halve_emp.halve⟩

private instance halve_ptsTo {p : BitVec 64} {bs : List (BitVec 8)} : Halveable (fun dq => ptsTo p dq bs) :=
  ⟨by rw [ptsTo_half_split]; exact sepConj_mono_right _ (sepImp_intro Entails.rfl)⟩

private instance halve_u8 {p : BitVec 64} {v : BitVec 8} : Halveable (fun dq => ptsToU8 p dq v) := halve_ptsTo
private instance halve_u32 {p : BitVec 64} {v : BitVec 32} : Halveable (fun dq => ptsToU32 p dq v) := halve_ptsTo
private instance halve_u64 {p : BitVec 64} {v : BitVec 64} : Halveable (fun dq => ptsToU64 p dq v) := halve_ptsTo

private instance (priority := 100) halve_ite_full {P : SepProp} : Halveable (fun dq => if dq = .full then P else emp) :=
  ⟨by simp only [↓reduceIte, eq_false own_half_ne_full, emp_sepConj]; exact sepImp_intro (by rw [sepConj_emp]; exact Entails.rfl)⟩

private instance (priority := 50) halve_ite_const {c : Prop} [Decidable c] {F G : Dfrac → SepProp} [hf : Halveable F] [hg : Halveable G] :
    Halveable (fun dq => if c then F dq else G dq) :=
  ⟨by by_cases hc : c <;> simp only [hc, ↓reduceIte]; exacts [hf.halve, hg.halve]⟩

private instance halve_sep {F G : Dfrac → SepProp} [hf : Halveable F] [hg : Halveable G] : Halveable (fun dq => F dq ∗ G dq) :=
  ⟨Entails.trans (sepConj_mono hf.halve hg.halve) (by
    have hp : ((F (.own Qp.half) ∗ (F (.own Qp.half) -∗ F .full)) ∗ (G (.own Qp.half) ∗ (G (.own Qp.half) -∗ G .full))) =
        ((F (.own Qp.half) ∗ G (.own Qp.half)) ∗ ((F (.own Qp.half) -∗ F .full) ∗ (G (.own Qp.half) -∗ G .full))) := by sep_perm
    rw [hp]; refine sepConj_mono_right _ (sepImp_intro ?_)
    have hp2 : (((F (.own Qp.half) -∗ F .full) ∗ (G (.own Qp.half) -∗ G .full)) ∗ (F (.own Qp.half) ∗ G (.own Qp.half))) =
        (((F (.own Qp.half) -∗ F .full) ∗ F (.own Qp.half)) ∗ ((G (.own Qp.half) -∗ G .full) ∗ G (.own Qp.half))) := by sep_perm
    rw [hp2]; exact sepConj_mono (sepImp_mp _ _) (sepImp_mp _ _))⟩

private theorem halve_exists_det {α : Sort _} {G H : α → Dfrac → SepProp}
    (hsplit : ∀ x, G x .full = (G x (.own Qp.half) ∗ G x (.own Qp.half)))
    (hagree : ∀ x y, (G x (.own Qp.half) ∗ G y (.own Qp.half)) ⊢ ⌜x = y⌝)
    [hh : ∀ x, Halveable (H x)] : Halveable (fun dq => ∃ₛ x, G x dq ∗ H x dq) :=
  ⟨sepExists_elim fun x => by
    rw [hsplit x]; refine Entails.trans (sepConj_mono_right _ (hh x).halve) ?_
    have hp1 : ((G x (.own Qp.half) ∗ G x (.own Qp.half)) ∗ (H x (.own Qp.half) ∗ (H x (.own Qp.half) -∗ H x .full))) =
        ((G x (.own Qp.half) ∗ H x (.own Qp.half)) ∗ (G x (.own Qp.half) ∗ (H x (.own Qp.half) -∗ H x .full))) := by sep_perm
    rw [hp1]; refine sepConj_mono (sepExists_intro (fun y => G y (.own Qp.half) ∗ H y (.own Qp.half)) x) (sepImp_intro ?_)
    rw [sepExists_sepConj_right]; refine sepExists_elim fun y => ?_
    have hp2 : ((G x (.own Qp.half) ∗ (H x (.own Qp.half) -∗ H x .full)) ∗ (G y (.own Qp.half) ∗ H y (.own Qp.half))) =
        ((G x (.own Qp.half) ∗ G y (.own Qp.half)) ∗ ((H x (.own Qp.half) -∗ H x .full) ∗ H y (.own Qp.half))) := by sep_perm
    rw [hp2]; refine Entails.trans (sepConj_mono_left _ (assert_pure_left (hagree x y))) ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hxy => ?_; subst hxy
    rw [← hsplit x]; exact Entails.trans (sepConj_mono_right _ (sepImp_mp _ _)) (sepExists_intro (fun z => G z .full ∗ H z .full) x)⟩

private theorem halve_ex_pad (p : BitVec 64) (k : Nat) (H : List (BitVec 8) → Dfrac → SepProp) [∀ b, Halveable (H b)] :
    Halveable (fun dq => ∃ₛ b : List (BitVec 8), (⌜b.length = k⌝ ∗ ptsTo p dq b) ∗ H b dq) :=
  halve_exists_det
    (fun b => by
      have hp : (⌜b.length = k⌝ : SepProp) = (⌜b.length = k⌝ ∗ ⌜b.length = k⌝) := by
        rw [pure_sepConj_pure, and_self]
      rw [ptsTo_half_split]; conv_lhs => rw [hp]
      sep_perm)
    (fun b1 b2 => by rw [sepConj_assoc]; refine pure_sepConj_elim_left fun h1 => ?_; rw [sepConj_left_comm]; exact pure_sepConj_elim_left fun h2 => ptsTo_agree (h1.trans h2.symm))

private theorem halve_ex_u64 (p : BitVec 64) (H : BitVec 64 → Dfrac → SepProp) [∀ w, Halveable (H w)] :
    Halveable (fun dq => ∃ₛ w : BitVec 64, ptsToU64 p dq w ∗ H w dq) :=
  halve_exists_det (fun w => ptsTo_half_split p (leBytes64 w)) (fun w1 w2 =>
    Entails.trans (ptsTo_agree (by simp)) (pure_elim fun h => pure_intro (by simpa using congrArg (fun bs => word64OfBytesLE bs 0) h)))

private theorem halve_ex_cap (p : BitVec 64) (H : Nat → Dfrac → SepProp) [∀ c, Halveable (H c)] :
    Halveable (fun dq => ∃ₛ c : Nat, (⌜c < 2 ^ 63⌝ ∗ ptsToU64 p dq (BitVec.ofNat 64 c)) ∗ H c dq) :=
  halve_exists_det
    (fun c => by
      have hp : (⌜c < 2 ^ 63⌝ : SepProp) = (⌜c < 2 ^ 63⌝ ∗ ⌜c < 2 ^ 63⌝) := by
        rw [pure_sepConj_pure, and_self]
      rw [show ptsToU64 p .full (BitVec.ofNat 64 c) =
          (ptsToU64 p (.own Qp.half) (BitVec.ofNat 64 c) ∗ ptsToU64 p (.own Qp.half) (BitVec.ofNat 64 c))
        from ptsTo_half_split p _]
      conv_lhs => rw [hp]
      sep_perm)
    (fun c1 c2 => by
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun h1 => ?_; rw [sepConj_left_comm]; refine pure_sepConj_elim_left fun h2 => ?_
      refine Entails.trans (ptsTo_agree (by simp)) (pure_elim fun h => pure_intro ?_)
      have hn := congrArg BitVec.toNat (show BitVec.ofNat 64 c1 = BitVec.ofNat 64 c2 by simpa using congrArg (fun bs => word64OfBytesLE bs 0) h)
      simp only [BitVec.toNat_ofNat] at hn; omega)

private theorem halve_vec_hdr (p : BitVec 64) (len : Nat) (φ : Nat → BitVec 64 → Prop) (Body : Nat → BitVec 64 → Dfrac → SepProp)
    (hcap : ∀ c bp, φ c bp → c < 2 ^ 63) [hb : ∀ c bp, Halveable (Body c bp)] :
    Halveable (fun dq => ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64, ⌜φ cap bufPtr⌝ ∗
      ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) dq bufPtr ∗ ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 len) ∗ Body cap bufPtr dq) := by
  have heq : ∀ dq, (∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64, ⌜φ cap bufPtr⌝ ∗ ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) dq bufPtr ∗
      ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 len) ∗ Body cap bufPtr dq) =
      (∃ₛ cap : Nat, (⌜cap < 2 ^ 63⌝ ∗ ptsToU64 p dq (BitVec.ofNat 64 cap)) ∗ ∃ₛ bufPtr : BitVec 64, ptsToU64 (p + 8#64) dq bufPtr ∗
        (⌜φ cap bufPtr⌝ ∗ ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 len) ∗ Body cap bufPtr dq)) := by
    intro dq; apply sepExists_congr; intro cap; rw [sepExists_sepConj_right]; apply sepExists_congr; intro bp
    have hp : (⌜φ cap bp⌝ : SepProp) = (⌜cap < 2 ^ 63⌝ ∗ ⌜φ cap bp⌝) := by
      rw [pure_sepConj_pure]; exact congrArg Carbon.pure (propext ⟨fun h => ⟨hcap cap bp h, h⟩, And.right⟩)
    conv_lhs => rw [hp]
    sep_perm
  simp only [heq]; exact @halve_ex_cap p _ fun _ => @halve_ex_u64 (p + 8#64) _ _

private instance halve_vecU8 {block : BitVec 64 → Nat → SepProp} {p : BitVec 64} {bs : List (BitVec 8)} : Halveable (fun dq => RustVecU8Own block p dq bs) :=
  halve_vec_hdr p bs.length _ _ fun _ _ ⟨_, _, h, _⟩ => h

private instance halve_msgKey {block : BitVec 64 → Nat → SepProp} {p : BitVec 64} {mk : ProtoMessageKeyData} : Halveable (fun dq => ProtoMessageKeyOwn block p dq mk) := by
  have heq : ∀ dq, ProtoMessageKeyOwn block p dq mk = ∃ₛ pad, (⌜pad.length = 4⌝ ∗ ptsTo (p + 100#64) dq pad) ∗
      (⌜p.toNat + 104 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block p dq mk.cipherKey ∗ RustVecU8Own block (p + 24#64) dq mk.macKey ∗
        RustVecU8Own block (p + 48#64) dq mk.iv ∗ RustVecU8Own block (p + 72#64) dq mk.seed ∗ ptsToU32 (p + 96#64) dq mk.index) := by
    intro dq; unfold ProtoMessageKeyOwn; apply sepExists_congr; intro pad; rw [← pure_sepConj_pure]; sep_perm
  simp only [heq]; exact halve_ex_pad (p + 100#64) 4 _

private instance halve_msgKeySlice {block : BitVec 64 → Nat → SepProp} (p : BitVec 64) (mks : List ProtoMessageKeyData) :
    Halveable (fun dq => ProtoMessageKeySliceOwn block p dq mks) := by
  induction mks generalizing p with
  | nil => dsimp only [ProtoMessageKeySliceOwn]; infer_instance
  | cons _ _ ih => dsimp only [ProtoMessageKeySliceOwn]; have := ih (p + 104#64); infer_instance

private instance halve_vecMsgKey {block : BitVec 64 → Nat → SepProp} {p : BitVec 64} {mks : List ProtoMessageKeyData} :
    Halveable (fun dq => VecProtoMessageKeyOwn block p dq mks) :=
  halve_vec_hdr p mks.length _ _ fun _ _ ⟨_, _, h, _⟩ => h

private instance halve_optChainKey {block : BitVec 64 → Nat → SepProp} {p : BitVec 64} {opt : Option ProtoChainKeyData} :
    Halveable (fun dq => OptProtoChainKeyOwn block p dq opt) := by
  cases opt with
  | none =>
    have heq : ∀ dq, OptProtoChainKeyOwn block p dq none = ∃ₛ t, (⌜t.length = 24⌝ ∗ ptsTo (p + 8#64) dq t) ∗ (⌜p.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToU64 p dq vecNoneNicheWord) := by
      intro dq; unfold OptProtoChainKeyOwn; apply sepExists_congr; intro t; rw [← pure_sepConj_pure]; sep_perm
    simp only [heq]; exact halve_ex_pad (p + 8#64) 24 _
  | some ck =>
    have heq : ∀ dq, OptProtoChainKeyOwn block p dq (some ck) = ∃ₛ pad, (⌜pad.length = 4⌝ ∗ ptsTo (p + 28#64) dq pad) ∗
        (⌜p.toNat + 32 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block p dq ck.key ∗ ptsToU32 (p + 24#64) dq ck.index) := by
      intro dq; unfold OptProtoChainKeyOwn; apply sepExists_congr; intro pad; rw [← pure_sepConj_pure]; sep_perm
    simp only [heq]; exact halve_ex_pad (p + 28#64) 4 _

private instance halve_chain {block : BitVec 64 → Nat → SepProp} {p : BitVec 64} {ch : ProtoChainData} :
    Halveable (fun dq => ProtoChainOwn block p dq ch) := by unfold ProtoChainOwn; infer_instance

private instance halve_chainSlice {block : BitVec 64 → Nat → SepProp} (p : BitVec 64) (chs : List ProtoChainData) :
    Halveable (fun dq => ProtoChainSliceOwn block p dq chs) := by
  induction chs generalizing p with
  | nil => dsimp only [ProtoChainSliceOwn]; infer_instance
  | cons _ _ ih => dsimp only [ProtoChainSliceOwn]; have := ih (p + 104#64); infer_instance

private instance halve_vecChain {block : BitVec 64 → Nat → SepProp} {p : BitVec 64} {chs : List ProtoChainData} :
    Halveable (fun dq => VecProtoChainOwn block p dq chs) :=
  halve_vec_hdr p chs.length _ _ fun _ _ ⟨_, _, h, _⟩ => h

private instance halve_optChain {block : BitVec 64 → Nat → SepProp} {p : BitVec 64} {opt : Option ProtoChainData} :
    Halveable (fun dq => OptProtoChainOwn block p dq opt) := by
  cases opt with
  | none =>
    have heq : ∀ dq, OptProtoChainOwn block p dq none = ∃ₛ t, (⌜t.length = 96⌝ ∗ ptsTo (p + 8#64) dq t) ∗ (⌜p.toNat + 104 ≤ 2 ^ 64⌝ ∗ ptsToU64 p dq vecNoneNicheWord) := by
      intro dq; unfold OptProtoChainOwn; apply sepExists_congr; intro t; rw [← pure_sepConj_pure]; sep_perm
    simp only [heq]; exact halve_ex_pad (p + 8#64) 96 _
  | some _ => dsimp only [OptProtoChainOwn]; infer_instance

private instance halve_optPreKey {block : BitVec 64 → Nat → SepProp} {p : BitVec 64} {opt : Option ProtoPendingPreKeyData} :
    Halveable (fun dq => OptPendingPreKeyOwn block p dq opt) := by
  cases opt with
  | none =>
    have heq : ∀ dq, OptPendingPreKeyOwn block p dq none = ∃ₛ t, (⌜t.length = 40⌝ ∗ ptsTo (p + 8#64) dq t) ∗ (⌜p.toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToU64 p dq vecNoneNicheWord) := by
      intro dq; unfold OptPendingPreKeyOwn; apply sepExists_congr; intro t; rw [← pure_sepConj_pure]; sep_perm
    simp only [heq]; exact halve_ex_pad (p + 8#64) 40 _
  | some pk =>
    cases hid : pk.preKeyId with
    | none =>
      have heq : ∀ dq, OptPendingPreKeyOwn block p dq (some pk) = ∃ₛ padEnd, (⌜padEnd.length = 4⌝ ∗ ptsTo (p + 44#64) dq padEnd) ∗
          ∃ₛ padId, (⌜padId.length = 4⌝ ∗ ptsTo (p + 28#64) dq padId) ∗ (⌜p.toNat + 48 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block p dq pk.baseKey ∗
            ptsToU32 (p + 24#64) dq 0#32 ∗ ptsToU64 (p + 32#64) dq pk.timestamp ∗ ptsToU32 (p + 40#64) dq pk.signedPreKeyId) := by
        intro dq; unfold OptPendingPreKeyOwn; simp only [hid]
        apply sepExists_congr; intro padEnd
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        apply sepExists_congr; intro padId
        rw [← pure_sepConj_pure]; sep_perm
      simp only [heq]; exact @halve_ex_pad (p + 44#64) 4 _ fun _ => @halve_ex_pad (p + 28#64) 4 _ _
    | some id =>
      have heq : ∀ dq, OptPendingPreKeyOwn block p dq (some pk) = ∃ₛ padEnd, (⌜padEnd.length = 4⌝ ∗ ptsTo (p + 44#64) dq padEnd) ∗
          (⌜p.toNat + 48 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block p dq pk.baseKey ∗
            ptsToU32 (p + 24#64) dq 1#32 ∗ ptsToU32 (p + 28#64) dq id ∗
            ptsToU64 (p + 32#64) dq pk.timestamp ∗ ptsToU32 (p + 40#64) dq pk.signedPreKeyId) := by
        intro dq; unfold OptPendingPreKeyOwn; simp only [hid]
        apply sepExists_congr; intro padEnd
        rw [← pure_sepConj_pure]; sep_perm
      simp only [heq]; exact halve_ex_pad (p + 44#64) 4 _

private instance halve_optKyber {block : BitVec 64 → Nat → SepProp} {p : BitVec 64} {opt : Option ProtoPendingKyberData} :
    Halveable (fun dq => OptPendingKyberOwn block p dq opt) := by
  cases opt with
  | none =>
    have heq : ∀ dq, OptPendingKyberOwn block p dq none = ∃ₛ t, (⌜t.length = 24⌝ ∗ ptsTo (p + 8#64) dq t) ∗ (⌜p.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToU64 p dq vecNoneNicheWord) := by
      intro dq; unfold OptPendingKyberOwn; apply sepExists_congr; intro t; rw [← pure_sepConj_pure]; sep_perm
    simp only [heq]; exact halve_ex_pad (p + 8#64) 24 _
  | some pk =>
    have heq : ∀ dq, OptPendingKyberOwn block p dq (some pk) = ∃ₛ pad, (⌜pad.length = 4⌝ ∗ ptsTo (p + 28#64) dq pad) ∗
        (⌜p.toNat + 32 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block p dq pk.ciphertext ∗ ptsToU32 (p + 24#64) dq pk.preKeyId) := by
      intro dq; unfold OptPendingKyberOwn; apply sepExists_congr; intro pad; rw [← pure_sepConj_pure]; sep_perm
    simp only [heq]; exact halve_ex_pad (p + 28#64) 4 _

theorem split_sessionStructure_localReg (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (sd : ProtoSessionData) :
    SessionStructureOwn block ptr .full sd ⊢ SessionStructureOwn block ptr (.own Qp.half) sd ∗
      ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId ∗
      ((SessionStructureOwn block ptr (.own Qp.half) sd ∗ ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId) -∗
       SessionStructureOwn block ptr .full sd) := by
  let Pre : Dfrac → SepProp := fun dq =>
    ⌜ptr.toNat + 344 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block ptr dq sd.localIdentityPublic ∗
    RustVecU8Own block (ptr + 0x18#64) dq sd.remoteIdentityPublic ∗ RustVecU8Own block (ptr + 0x30#64) dq sd.rootKey ∗
    VecProtoChainOwn block (ptr + 0x48#64) dq sd.receiverChains ∗ RustVecU8Own block (ptr + 0x60#64) dq sd.aliceBaseKey ∗
    RustVecU8Own block (ptr + 0x78#64) dq sd.pqRatchetState ∗ OptProtoChainOwn block (ptr + 0x90#64) dq sd.senderChain ∗
    OptPendingPreKeyOwn block (ptr + 0xf8#64) dq sd.pendingPreKey ∗ OptPendingKyberOwn block (ptr + 0x128#64) dq sd.pendingKyberPreKey ∗
    ptsToU32 (ptr + 0x148#64) dq sd.sessionVersion ∗ ptsToU32 (ptr + 0x14c#64) dq sd.previousCounter ∗
    ptsToU32 (ptr + 0x150#64) dq sd.remoteRegistrationId
  have hss : ∀ dq, SessionStructureOwn block ptr dq sd = (Pre dq ∗ ptsToU32 (ptr + 0x154#64) dq sd.localRegistrationId) := by
    intro dq; unfold SessionStructureOwn; dsimp only [Pre]; sep_perm
  have hpre : Halveable Pre := by dsimp only [Pre]; infer_instance
  have hreg : ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId =
      (ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId ∗ ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId) :=
    ptsTo_half_split _ _
  rw [hss .full, hss (.own Qp.half), hreg]; refine Entails.trans (sepConj_mono_left _ hpre.halve) ?_
  have hp1 : ((Pre (.own Qp.half) ∗ (Pre (.own Qp.half) -∗ Pre .full)) ∗
      (ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId ∗ ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId)) =
      ((Pre (.own Qp.half) ∗ ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId) ∗
       ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId ∗ (Pre (.own Qp.half) -∗ Pre .full)) := by sep_perm
  rw [hp1]; refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
  have hp2 : ((Pre (.own Qp.half) -∗ Pre .full) ∗ ((Pre (.own Qp.half) ∗ ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId) ∗
       ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId)) =
      (((Pre (.own Qp.half) -∗ Pre .full) ∗ Pre (.own Qp.half)) ∗
       (ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId ∗ ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId)) := by sep_perm
  rw [hp2, ← hreg]; exact sepConj_mono_left _ (sepImp_mp _ _)

theorem vt_slot_load_session {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x18#64) .discarded (pl.symAddr ExtDepsStoresLayout.loadSessionSym) :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx hctx)
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem vt_slot_is_trusted_id {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x30#64) .discarded (pl.symAddr ExtDepsStoresLayout.isTrustedIdentitySym) :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx hctx)
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem ptsTo_eq_words192_u64 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 200) :
    ptsTo p .full bs = (Words192At p (bs.take 192) ∗ ptsToU64 (p + 0xc0#64) .full (word64OfBytesLE (bs.drop 192) 0)) := by
  have hbs : bs = bs.take 192 ++ bs.drop 192 := (List.take_append_drop 192 bs).symm
  have happ := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 192) (bs2 := bs.drop 192) (by simp [hl])
  rw [← hbs, show BitVec.ofNat 64 (bs.take 192).length = 0xc0#64 by simp [hl]] at happ
  rw [happ, ptsTo_eq_words192 p (by simp [hl]), split_ptsTo_word64 (p + 0xc0#64) (n := 0) (by simp [hl])]
  have hnil : (bs.drop 192).drop 8 = [] := by apply List.eq_nil_of_length_eq_zero; simp [hl]
  rw [hnil, Carbon.ptsTo_nil, sepConj_emp]

theorem split_ptsTo_48_hdr (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 48) :
    ptsTo p .full bs = (ptsToU64 p .full (word64OfBytesLE bs 0) ∗ ptsToU64 (p + 0x08#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
      ptsToU64 (p + 0x10#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗ ptsToU128 (p + 0x18#64) .full (word128OfBytesLE (bs.drop 24) 0) ∗
      ptsToU64 (p + 0x28#64) .full (word64OfBytesLE (bs.drop 40) 0)) := by
  rw [split_ptsTo_word64 p (n := 40) hl, split_ptsTo_word64 (p + 8#64) (n := 32) (by simp [hl]),
    split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 24) (by simp [hl]), split_ptsTo_word128 (((p + 8#64) + 8#64) + 8#64) (n := 8) (by simp [hl]),
    split_ptsTo_word64 ((((p + 8#64) + 8#64) + 8#64) + 16#64) (n := 0) (by simp [hl])]
  have hnil : (((((bs.drop 8).drop 8).drop 8).drop 16).drop 8) = [] := by apply List.eq_nil_of_length_eq_zero; simp [hl]
  rw [hnil, Carbon.ptsTo_nil, sepConj_emp]; simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

theorem split_ptsTo_112 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 112) :
    ptsTo p .full bs = (ptsTo p .full (bs.take 48) ∗ ptsToU128 (p + 0x30#64) .full (word128OfBytesLE (bs.drop 48) 0) ∗
      ptsToU128 (p + 0x40#64) .full (word128OfBytesLE (bs.drop 64) 0) ∗ ptsToU128 (p + 0x50#64) .full (word128OfBytesLE (bs.drop 80) 0) ∗
      ptsToU128 (p + 0x60#64) .full (word128OfBytesLE (bs.drop 96) 0)) := by
  have hbs : bs = bs.take 48 ++ bs.drop 48 := (List.take_append_drop 48 bs).symm
  have happ := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 48) (bs2 := bs.drop 48) (by simp [hl])
  rw [← hbs, show BitVec.ofNat 64 (bs.take 48).length = 0x30#64 by simp [hl]] at happ
  rw [happ, split_ptsTo_word128 (p + 0x30#64) (n := 48) (by simp [hl]), split_ptsTo_word128 ((p + 0x30#64) + 16#64) (n := 32) (by simp [hl]),
    split_ptsTo_word128 (((p + 0x30#64) + 16#64) + 16#64) (n := 16) (by simp [hl]), split_ptsTo_word128 ((((p + 0x30#64) + 16#64) + 16#64) + 16#64) (n := 0) (by simp [hl])]
  have hnil : (((((bs.drop 48).drop 16).drop 16).drop 16).drop 16) = [] := by apply List.eq_nil_of_length_eq_zero; simp [hl]
  rw [hnil, Carbon.ptsTo_nil, sepConj_emp]; simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

theorem split_ptsTo_240 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 240) :
    ptsTo p .full bs = (ptsTo p .full (bs.take 48) ∗ Words192At (p + 0x30#64) (bs.drop 48)) := by
  have hbs : bs = bs.take 48 ++ bs.drop 48 := (List.take_append_drop 48 bs).symm
  have happ := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 48) (bs2 := bs.drop 48) (by simp [hl])
  rw [← hbs, show BitVec.ofNat 64 (bs.take 48).length = 0x30#64 by simp [hl]] at happ
  rw [happ, ptsTo_eq_words192 (p + 0x30#64) (by simp [hl])]

theorem reaches_opt_drop_bc0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx P Frame : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {dropFn : BitVec 64} {rem : Nat} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hdrop : AbiCallOk onExit dropFn ctx ExtDepsStoresLayout.noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn) (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' → Reaches onExit (pl.atomAddr encryptAtom.id + 0xbcc#64) (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr encryptAtom.id + 0xbc0#64) P post := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; refine Reaches.mono_pre hpre ?_
  have hr : rb = { rb with x8 := dropFn } := by cases rb; dsimp only at hx8 ⊢; rw [hx8]
  rw [hr]; sym_branch hdz
  · sym_bind_regs r0; exact hcont r0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · sym_steps; sym_step; sym_bind_regs rC
    refine reaches_blr_call (Frame := Frame) (rb := rC) (cap := rem) (nextPc := pl.atomAddr encryptAtom.id + 0xbcc#64) hdrop (by dsimp only [rC]; exact hsp) rfl (Nat.zero_le rem)
      (by dsimp only [ExtDepsStoresLayout.noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
      fun rb' hcs => Reaches.mono_pre (by dsimp only [ExtDepsStoresLayout.noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; exact Entails.rfl)
        (hcont rb' (Carbon.CalleeSavedPreserved.trans (b := rC) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hcs))


end LibsignalBinary.Proofs.Cli.RatchetEncrypt5a
