/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64.V5 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDrop2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDrop3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt2 -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt4

/-!
# `libsignal_cli_ratchet::encrypt` V5 External Environment & Pure/SL Helpers (`Cli.RatchetEncrypt5`)

Provides the ProofLib V5 `Arm64EnvCtx` (`ratchetEncEnv`), incoming/outgoing stack-argument
`Arm64ExtSoundAtSp` soundness (`ratchetEnc_extSound`), read-only context bundle (`RatchetEncRoCtx`),
divergent `otr_encrypt_coins_{panic,stuck}` `AbiCallOk` wrappers, `SessionStructure` halving, and
pure/separation-logic helpers for `Cli.RatchetEncrypt` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetEncrypt5

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails MachineRegs Qp Reaches SepPersistent SepProp
  assert_pure_left emp emp_sepConj fsTreeOwn pers_dup ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToU8
  ptsToUninit ptsTo_agree ptsTo_append ptsTo_split_own pure_elim pure_intro
  pure_sepConj_elim_left pure_sepConj_pure sepConj_assoc sepConj_comm sepConj_emp
  sepConj_left_comm sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_congr
  sepExists_elim sepExists_intro sepExists_sepConj_left sepExists_sepConj_right
  sepImp_intro sepImp_mp
)
open AtomSep.ObjLink (LinkPlacement TargetRef)
open ProofLib.V4 (CallConv CallConvId CallConvTable SymId V4CallSpec)
open ProofLib.Arm64.V4 (Arm64EnvCtx Arm64Loc aapcs64CallConv aapcs64Sret)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5 (
  Arm64ExtSoundAtSp aapcs64GprVals arm64ExtSoundAtSp_empty fnSpecAt_of_abiCallOk_gpr
  fnSpecAt_of_abiCallOk_sret mkV4SretSpec
)
open CryptoGames.LibsignalSession (
  IdentityKey OutgoingTripleRatchet PublicKey ShaCompress SignalMessage
)
open CryptoGames.LibsignalSessionApi (KyberPayload)
open CryptoVerification.LibsignalSpqrV1 (MlKem sendPanicsB spqrDeps spqrHkdfWith spqrV1)
open CryptoVerification.LibsignalTripleRatchetRepr (UuidParser addrBytes serviceIdParse uuidTryParse)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open LibsignalBinary.Proofs.Runtime.Defs (
  TimespecVal durationSinceOkSpec openatCap systemTimeAddSpec
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  IdentityKeyAt OptPendingKyberOwn OptPendingPreKeyOwn OptProtoChainKeyOwn
  OptProtoChainOwn OutgoingTripleRatchetOwn ProtoChainData ProtoChainKeyData ProtoChainOwn
  ProtoChainSliceOwn ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn
  ProtoPendingKyberData ProtoPendingPreKeyData ProtoSessionData RustVecU8Own SessionStructureOwn
  VecProtoChainOwn VecProtoMessageKeyOwn resultOkNeg2Word vecNoneNicheWord
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmLoadedCtx CliHrmPlacement SampleNttExcuseCtx reaches_of_sampleNttStuck
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CiphertextMessageVal CliAddressOwn CliHwStorageInv DirOwn OptPreKeyIdAt
  PollReadyCiphertextResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (pksmNewSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionStateRemoteIkSpec sessionStateUnackItemsSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  otrApplyToSessionStateSpec otrFromSessionStateSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (serializeProtocolAddresses)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  DynFutureVtableLoaded StoresTraitVtablesLoaded cliDropGlueGetIdentityClosureAtom
  identityStoreVtAtom isTrustedIdentityFutVtAtom isTrustedIdentityPollAtom isTrustedIdentitySym
  loadSessionFutVtAtom loadSessionPollAtom loadSessionSym noopRetSpec
  saveIdentityFutVtAtom saveIdentityPollAtom saveIdentitySym
  sessionStoreVtAtom storeSessionFutVtAtom storeSessionPollAtom storeSessionSym
  stores_trait_vtables_of_hrm_ctx
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  isTrustedIdentityPollSpec isTrustedIdentitySpec loadSessionPollSpec loadSessionSpec
  saveIdentityPollSpec saveIdentitySpec storeSessionPollSpec storeSessionSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (
  CliExtStoresSpqr CliStoresSpqrOps OtrValidAddrs coinsTapePad otrEncryptCoinsSpec
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (encryptAtom ratchetEncFinish)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (memcpy_in_hrm pure_eq_emp reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  dealloc_no_refund_in_hrm_ctx freeBlockNoRefundSpec optMapKyberSpec opt_map_kyber_atom_ok
)
open LibsignalBinary.Proofs.Cli.RatchetDrop2 (
  dropGlueCiphertextSpec drop_glue_ciphertext_atom_ok
)
open LibsignalBinary.Proofs.Cli.RatchetDrop3 (
  dropGlueSessionStructureSpec drop_glue_session_structure_atom_ok
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  IsVecCapWord reaches_ptsTo_lt_pow64 split_ptsTo_word128 split_ptsTo_word64
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (stringCloneVecSpec string_clone_vec_ok)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (word64OfBytesLE_append_prefix)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt4 (reaches_pers_extract)
open LibsignalBinary.Generated.Cli (
  cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_122AtomId
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_88AtomId
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8AtomId
  rINvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB3_21OutgoingTripleRatchet7encryptNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1vAtomId
  rINvMNtCs2kXltWtc1W_4core6optionINtB3_6OptionTNtNtNtCsaH01afIOROt_18libsignal_protocol5state12kyber_prekey13KyberPreKeyIdRShEE3mapNtNtBO_8protocol12KyberPayloadNCNCINvNtBO_18session_management15message_encryptNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0s0_0EB3nAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol17CiphertextMessageECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId
)

/-! ## 1. Pure & Separation-Logic Helpers -/

theorem isVecCapWord_add_one_ne_zero {w : BitVec 64} (hw : IsVecCapWord w) : w + 1#64 ≠ 0#64 :=
  fun heq => hw.1 (by dsimp only [vecNoneNicheWord]; bv_omega)

theorem neg2_add2_ne_zero_iff {w : BitVec 64} (hne : w ≠ resultOkNeg2Word) : w + 2#64 ≠ 0#64 := by
  intro heq; apply hne; dsimp only [resultOkNeg2Word]; bv_omega

theorem neg3_add3_ne_zero_iff {w : BitVec 64} (hne : w ≠ (-3#64 : BitVec 64)) : w + 3#64 ≠ 0#64 := by
  intro heq; apply hne; bv_omega

theorem sepImp_mp_swap (P Q : SepProp) : P ∗ (P -∗ Q) ⊢ Q :=
  Entails.trans (Entails.of_eq (sepConj_comm P (P -∗ Q))) (sepImp_mp P Q)

theorem split_ptsTo_word16 (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hl : bs.length = 2 + n) (hbnd : 2 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes16 (word16OfBytesLE bs 0)) ∗ ptsTo (p + 2#64) .full (bs.drop 2)) := by
  have hbs : bs = bs.take 2 ++ bs.drop 2 := (List.take_append_drop 2 bs).symm
  have hle : leBytes16 (word16OfBytesLE bs 0) = bs.take 2 := by
    rw [AtomSep.Pure.leBytes16_word16OfBytesLE (by omega), List.drop_zero]
  have happ := ptsTo_append (addr := p) (dq := .full)
    (bs1 := bs.take 2) (bs2 := bs.drop 2) (by simp [hl]; omega)
  rw [← hbs, show (bs.take 2).length = 2 by simp [hl], ← hle] at happ; exact happ

theorem split_ptsTo_word32 (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hl : bs.length = 4 + n) (hbnd : 4 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p .full bs =
      (ptsToU32 p .full (word32OfBytesLE bs 0) ∗ ptsTo (p + 4#64) .full (bs.drop 4)) := by
  have hbs : bs = bs.take 4 ++ bs.drop 4 := (List.take_append_drop 4 bs).symm
  have hle : leBytes32 (word32OfBytesLE bs 0) = bs.take 4 := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero]
  have happ := ptsTo_append (addr := p) (dq := .full)
    (bs1 := bs.take 4) (bs2 := bs.drop 4) (by simp [hl]; omega)
  unfold ptsToU32; rw [← hbs, show (bs.take 4).length = 4 by simp [hl], ← hle] at happ; exact happ

theorem ptsTo_eq_u64 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 8) :
    ptsTo p .full bs = ptsToU64 p .full (word64OfBytesLE bs 0) := by
  rw [split_ptsTo_word64 p (n := 0) hl,
    show bs.drop 8 = [] by apply List.eq_nil_of_length_eq_zero; simp [hl],
    AtomSep.ptsTo_nil, sepConj_emp]

theorem ptsTo_eq_u128 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 16) :
    ptsTo p .full bs = ptsToU128 p .full (word128OfBytesLE bs 0) := by
  rw [split_ptsTo_word128 p (n := 0) hl,
    show bs.drop 16 = [] by apply List.eq_nil_of_length_eq_zero; simp [hl],
    AtomSep.ptsTo_nil, sepConj_emp]

theorem bs40_pad_words (w0 w1 : BitVec 64) {pad16 pad8 : List (BitVec 8)}
    (h16 : pad16.length = 16) (h8 : pad8.length = 8) :
    let bs40 := leBytes64 w0 ++ leBytes64 w1 ++ pad16 ++ pad8
    bs40.length = 40 ∧ word64OfBytesLE bs40 0 = w0 ∧ word64OfBytesLE (bs40.drop 8) 0 = w1 ∧
    word128OfBytesLE (bs40.drop 16) 0 = word128OfBytesLE pad16 0 ∧
    word64OfBytesLE (bs40.drop 32) 0 = word64OfBytesLE pad8 0 := by
  intro bs40
  have hb16 : word128OfBytesLE (bs40.drop 16) 0 = word128OfBytesLE pad16 0 := by
    have hd16 : bs40.drop 16 = pad16 ++ pad8 := by
      rw [show bs40 = (leBytes64 w0 ++ leBytes64 w1) ++ (pad16 ++ pad8) by simp [bs40, List.append_assoc],
        List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp), List.nil_append]
    have hle : leBytes128 (word128OfBytesLE (bs40.drop 16) 0) = leBytes128 (word128OfBytesLE pad16 0) := by
      rw [hd16, AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [h16, h8]),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [h16])]
      simp only [List.drop_zero, List.take_append_of_le_length (by simp [h16] : 16 ≤ pad16.length)]
    simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128] using
      congrArg (fun bs => word128OfBytesLE bs 0) hle
  have hb32 : word64OfBytesLE (bs40.drop 32) 0 = word64OfBytesLE pad8 0 := by
    rw [show bs40 = (leBytes64 w0 ++ leBytes64 w1 ++ pad16) ++ pad8 by simp [bs40, List.append_assoc],
      List.drop_append_of_le_length (by simp [h16]), List.drop_eq_nil_of_le (by simp [h16]), List.nil_append]
  refine ⟨by simp [bs40, h16, h8], ?_, ?_, hb16, hb32⟩
  · rw [show bs40 = leBytes64 w0 ++ (leBytes64 w1 ++ pad16 ++ pad8) by simp [bs40, List.append_assoc],
      word64OfBytesLE_append_prefix (by simp), AtomSep.Pure.word64OfBytesLE_leBytes64]
  · rw [show bs40.drop 8 = leBytes64 w1 ++ (pad16 ++ pad8) by simp [bs40, List.drop_append, List.append_assoc],
      word64OfBytesLE_append_prefix (by simp), AtomSep.Pure.word64OfBytesLE_leBytes64]

theorem split_idKey32_rik (p : BitVec 64) (ik : IdentityKey) :
    let bs := ik.publicKey.bytes.toList
    ptsTo p .full bs =
      (ptsToU32 p .full (word32OfBytesLE bs 0) ∗
       ptsTo (p + 0x04#64) .full (leBytes16 (word16OfBytesLE (bs.drop 4) 0)) ∗
       ptsToU64 (p + 0x06#64) .full (word64OfBytesLE (bs.drop 6) 0) ∗
       ptsToU64 (p + 0x0e#64) .full (word64OfBytesLE (bs.drop 14) 0) ∗
       ptsToU64 (p + 0x16#64) .full (word64OfBytesLE (bs.drop 22) 0) ∗
       ptsTo (p + 0x1e#64) .full (leBytes16 (word16OfBytesLE (bs.drop 30) 0))) := by
  intro bs; have hl : bs.length = 32 := ik.publicKey.bytes.property
  rw [split_ptsTo_word32 p (n := 28) hl, split_ptsTo_word16 (p + 4#64) (n := 26) (by simp [hl]),
    split_ptsTo_word64 ((p + 4#64) + 2#64) (n := 18) (by simp [hl]),
    split_ptsTo_word64 (((p + 4#64) + 2#64) + 8#64) (n := 10) (by simp [hl]),
    split_ptsTo_word64 ((((p + 4#64) + 2#64) + 8#64) + 8#64) (n := 2) (by simp [hl]),
    split_ptsTo_word16 (((((p + 4#64) + 2#64) + 8#64) + 8#64) + 8#64) (n := 0) (by simp [hl]),
    show (((((bs.drop 4).drop 2).drop 8).drop 8).drop 8).drop 2 = [] by
      apply List.eq_nil_of_length_eq_zero; simp [hl],
    AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

theorem optPreKeyId_as_u32_pair (p : BitVec 64) (opt : Option (BitVec 32)) :
    OptPreKeyIdAt p .full opt ⊢
      ∃ₛ wId : BitVec 32, ⌜match opt with | none => True | some id => wId = id⌝ ∗
        ptsToU32 p .full (if opt.isSome then 1#32 else 0#32) ∗ ptsToU32 (p + 4#64) .full wId := by
  cases opt with
  | none =>
    dsimp only [OptPreKeyIdAt, Option.isSome]
    refine sepExists_elim fun tail4 => pure_sepConj_elim_left fun ⟨_, hl4⟩ => ?_
    rw [split_ptsTo_word32 (p + 4#64) (n := 0) hl4,
      show tail4.drop 4 = [] by apply List.eq_nil_of_length_eq_zero; simp [hl4],
      AtomSep.ptsTo_nil, sepConj_emp]
    refine Entails.trans ?_ (sepExists_intro _ (word32OfBytesLE tail4 0))
    rw [pure_eq_emp trivial, emp_sepConj]; exact Entails.rfl
  | some id =>
    dsimp only [OptPreKeyIdAt, Option.isSome]
    refine pure_sepConj_elim_left fun _ => Entails.trans ?_ (sepExists_intro _ id)
    rw [pure_eq_emp rfl, emp_sepConj]; exact Entails.rfl

theorem add_2592000_pos {tvSec : BitVec 64} (h0 : 0 ≤ tvSec.toInt) (hlt : tvSec.toInt + 2592000 < 2 ^ 63) :
    (tvSec + 2592000#64).slt 0#64 = false ∧ tvSec + 2592000#64 ≠ 0#64 := by
  have h1 := tvSec.toInt_eq_toNat_cond
  have h2 := (tvSec + 2592000#64).toInt_eq_toNat_cond
  have h3 := tvSec.isLt
  have hadd : (tvSec + 2592000#64).toNat = tvSec.toNat + 2592000 := by
    rw [BitVec.toNat_add, show (2592000#64 : BitVec 64).toNat = 2592000 from rfl,
      Nat.mod_eq_of_lt (by split at h1 <;> omega)]
  rw [BitVec.slt_eq_decide]; simp only [decide_eq_false_iff_not, not_lt, BitVec.toInt_zero]
  exact ⟨by split at h1 <;> split at h2 <;> omega,
    fun heq => by have h := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at h; omega⟩

theorem serializeProtocolAddresses_len_le_64 (u : UuidParser)
    (sN : List (BitVec 8)) (sD : BitVec 32) (rN : List (BitVec 8)) (rD : BitVec 32)
    (a : List (BitVec 8)) (h : serializeProtocolAddresses u sN sD rN rD = some a) :
    a.length ≤ 64 := by
  unfold serializeProtocolAddresses at h
  cases hs : serviceIdParse u sN
  · rw [hs] at h; cases h
  · rename_i s; cases hr : serviceIdParse u rN
    · rw [hs, hr] at h; cases h
    · rename_i r; rw [hs, hr] at h; injection h with ha; subst ha; simp [addrBytes]

theorem ratchetEncFinish_isPanic_false (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (rName : List (BitVec 8)) (rDev : BitVec 8)
    (c1 c2 c3 : DirChanges) (prev : List (List (BitVec 8))) (sd : ProtoSessionData)
    (cm : CiphertextMessageVal) (ik : IdentityKey) (otr' : OutgoingTripleRatchet (List (BitVec 8))) :
    (ratchetEncFinish sops entries rName rDev c1 c2 c3 prev sd cm ik otr').isPanic = false := by
  dsimp only [ratchetEncFinish]
  cases LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalPeerIdentity entries c2 rName with
  | none => rfl
  | some p =>
    cases p <;> dsimp only <;> split <;> try rfl
    all_goals (cases sops.sessEnc prev (some _) <;> rfl)

theorem otrSessionAfter_props {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress}
    {K : MlKem} {pops : CliProtocolModelOps} {abortPre : SepProp}
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre) (sd : ProtoSessionData) :
    (pops.otrSessionAfter sd).localRegistrationId = sd.localRegistrationId ∧
    pops.unackEval (pops.otrSessionAfter sd) = pops.unackEval sd ∧
    (pops.otrSessionAfter sd).pendingPreKey = sd.pendingPreKey := by
  rcases hproto.otr_session_after_eq sd with h | h <;> rw [h]
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, hproto.unackEval_clear_pqr sd, rfl⟩

theorem enc_pa_bounds {callP sessPollP pollP otrP hrmP pa paL mc : Nat}
    (h1 : 48000000 + 6 * callP + otrP + 2 * sessPollP + 2 * pollP ≤ hrmP)
    (hpa_in : hrmP ≤ pa) (hpc : mc ≤ 1081344 + 24) (hpaL : pa - mc - sessPollP ≤ paL) :
    1093620 ≤ paL ∧ (∀ p, paL - 1093620 ≤ p → pa - hrmP ≤ p) ∧
    6630000 + 2 * callP + sessPollP + 2 * pollP + otrP ≤ paL ∧
    pa - hrmP ≤ paL - (6630000 + 2 * callP + sessPollP + 2 * pollP + otrP) := by
  have hmp : mc + sessPollP ≤ pa := by clear hpaL; omega
  have heq : (pa - hrmP) + hrmP = (pa - (mc + sessPollP)) + (mc + sessPollP) :=
    (Nat.sub_add_cancel hpa_in).trans (Nat.sub_add_cancel hmp).symm
  rw [Nat.sub_sub] at hpaL
  generalize pa - hrmP = q at heq ⊢; generalize pa - (mc + sessPollP) = d at heq hpaL
  refine ⟨by omega, fun p hp => ?_, by omega, Nat.le_sub_of_add_le (by omega)⟩
  have hp' := Nat.le_add_of_sub_le hp; clear hp; omega

theorem enc_sa_bounds {callS sessPollS pollS otrS hrmS sa saL ms : Nat}
    (h1 : 18000 + 6 * callS + otrS + 2 * sessPollS + 2 * pollS ≤ hrmS)
    (hsa_in : hrmS ≤ sa) (hsc : ms ≤ 64) (hsaL : sa - ms - sessPollS ≤ saL) :
    64 ≤ saL ∧ (∀ s, saL - 64 ≤ s → sa - hrmS ≤ s) ∧
    384 + 2 * callS + sessPollS + 2 * pollS + otrS ≤ saL ∧
    sa - hrmS ≤ saL - (384 + 2 * callS + sessPollS + 2 * pollS + otrS) := by
  have hmp : ms + sessPollS ≤ sa := by clear hsaL; omega
  have heq : (sa - hrmS) + hrmS = (sa - (ms + sessPollS)) + (ms + sessPollS) :=
    (Nat.sub_add_cancel hsa_in).trans (Nat.sub_add_cancel hmp).symm
  rw [Nat.sub_sub] at hsaL
  generalize sa - hrmS = q at heq ⊢; generalize sa - (ms + sessPollS) = d at heq hsaL
  refine ⟨by omega, fun s hs => ?_, by omega, Nat.le_sub_of_add_le (by omega)⟩
  have hs' := Nat.le_add_of_sub_le hs; clear hs; omega

/-! ## 2. `SessionStructureOwn` Half-Split (`split_sessionStructure_localReg`) -/

private theorem ptsTo_half_split (addr : BitVec 64) (bs : List (BitVec 8)) :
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
private instance halve_ptsTo {p : BitVec 64} {bs : List (BitVec 8)} :
    Halveable (fun dq => ptsTo p dq bs) :=
  ⟨by rw [ptsTo_half_split]; exact sepConj_mono_right _ (sepImp_intro Entails.rfl)⟩
private instance halve_u8 {p : BitVec 64} {v : BitVec 8} :
    Halveable (fun dq => ptsToU8 p dq v) := halve_ptsTo
private instance halve_u32 {p : BitVec 64} {v : BitVec 32} :
    Halveable (fun dq => ptsToU32 p dq v) := halve_ptsTo
private instance halve_u64 {p : BitVec 64} {v : BitVec 64} :
    Halveable (fun dq => ptsToU64 p dq v) := halve_ptsTo
private instance (priority := 100) halve_ite_full {P : SepProp} :
    Halveable (fun dq => if dq = .full then P else emp) :=
  ⟨by simp only [↓reduceIte, eq_false own_half_ne_full, emp_sepConj]; exact sepImp_intro (by rw [sepConj_emp]; exact Entails.rfl)⟩
private instance (priority := 50) halve_ite_const {c : Prop} [Decidable c] {F G : Dfrac → SepProp}
    [hf : Halveable F] [hg : Halveable G] :
    Halveable (fun dq => if c then F dq else G dq) :=
  ⟨by by_cases hc : c <;> simp only [hc, ↓reduceIte]; exacts [hf.halve, hg.halve]⟩
private instance halve_sep {F G : Dfrac → SepProp} [hf : Halveable F] [hg : Halveable G] :
    Halveable (fun dq => F dq ∗ G dq) :=
  ⟨Entails.trans (sepConj_mono hf.halve hg.halve) (by
    have hp : ((F (.own Qp.half) ∗ (F (.own Qp.half) -∗ F .full)) ∗
        (G (.own Qp.half) ∗ (G (.own Qp.half) -∗ G .full))) =
        ((F (.own Qp.half) ∗ G (.own Qp.half)) ∗
          ((F (.own Qp.half) -∗ F .full) ∗ (G (.own Qp.half) -∗ G .full))) := by sep_perm
    rw [hp]; refine sepConj_mono_right _ (sepImp_intro ?_)
    have hp2 : (((F (.own Qp.half) -∗ F .full) ∗ (G (.own Qp.half) -∗ G .full)) ∗
        (F (.own Qp.half) ∗ G (.own Qp.half))) =
        (((F (.own Qp.half) -∗ F .full) ∗ F (.own Qp.half)) ∗
          ((G (.own Qp.half) -∗ G .full) ∗ G (.own Qp.half))) := by sep_perm
    rw [hp2]; exact sepConj_mono (sepImp_mp _ _) (sepImp_mp _ _))⟩

private theorem halve_exists_det {α : Sort _} {G H : α → Dfrac → SepProp}
    (hsplit : ∀ x, G x .full = (G x (.own Qp.half) ∗ G x (.own Qp.half)))
    (hagree : ∀ x y, (G x (.own Qp.half) ∗ G y (.own Qp.half)) ⊢ ⌜x = y⌝)
    [hh : ∀ x, Halveable (H x)] : Halveable (fun dq => ∃ₛ x, G x dq ∗ H x dq) :=
  ⟨sepExists_elim fun x => by
    rw [hsplit x]; refine Entails.trans (sepConj_mono_right _ (hh x).halve) ?_
    have hp1 : ((G x (.own Qp.half) ∗ G x (.own Qp.half)) ∗
        (H x (.own Qp.half) ∗ (H x (.own Qp.half) -∗ H x .full))) =
        ((G x (.own Qp.half) ∗ H x (.own Qp.half)) ∗
          (G x (.own Qp.half) ∗ (H x (.own Qp.half) -∗ H x .full))) := by sep_perm
    rw [hp1]
    refine sepConj_mono (sepExists_intro (fun y => G y (.own Qp.half) ∗ H y (.own Qp.half)) x)
      (sepImp_intro ?_)
    rw [sepExists_sepConj_right]; refine sepExists_elim fun y => ?_
    have hp2 : ((G x (.own Qp.half) ∗ (H x (.own Qp.half) -∗ H x .full)) ∗
        (G y (.own Qp.half) ∗ H y (.own Qp.half))) =
        ((G x (.own Qp.half) ∗ G y (.own Qp.half)) ∗
          ((H x (.own Qp.half) -∗ H x .full) ∗ H y (.own Qp.half))) := by sep_perm
    rw [hp2]; refine Entails.trans (sepConj_mono_left _ (assert_pure_left (hagree x y))) ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hxy => ?_; subst hxy
    rw [← hsplit x]
    exact Entails.trans (sepConj_mono_right _ (sepImp_mp _ _))
      (sepExists_intro (fun z => G z .full ∗ H z .full) x)⟩

private theorem halve_ex_pad (p : BitVec 64) (k : Nat) (H : List (BitVec 8) → Dfrac → SepProp)
    [∀ b, Halveable (H b)] :
    Halveable (fun dq => ∃ₛ b : List (BitVec 8), (⌜b.length = k⌝ ∗ ptsTo p dq b) ∗ H b dq) :=
  halve_exists_det
    (fun b => by
      have hp : (⌜b.length = k⌝ : SepProp) = (⌜b.length = k⌝ ∗ ⌜b.length = k⌝) := by
        rw [pure_sepConj_pure, and_self]
      rw [ptsTo_half_split]; conv_lhs => rw [hp]
      sep_perm)
    (fun b1 b2 => by
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun h1 => ?_
      rw [sepConj_left_comm]
      exact pure_sepConj_elim_left fun h2 => ptsTo_agree (h1.trans h2.symm))

private theorem halve_ex_u64 (p : BitVec 64) (H : BitVec 64 → Dfrac → SepProp)
    [∀ w, Halveable (H w)] :
    Halveable (fun dq => ∃ₛ w : BitVec 64, ptsToU64 p dq w ∗ H w dq) :=
  halve_exists_det (fun w => ptsTo_half_split p (leBytes64 w)) (fun w1 w2 =>
    Entails.trans (ptsTo_agree (by simp))
      (pure_elim fun h => pure_intro (by simpa using congrArg (fun bs => word64OfBytesLE bs 0) h)))

private theorem halve_ex_cap (p : BitVec 64) (H : Nat → Dfrac → SepProp) [∀ c, Halveable (H c)] :
    Halveable (fun dq => ∃ₛ c : Nat, (⌜c < 2 ^ 63⌝ ∗ ptsToU64 p dq (BitVec.ofNat 64 c)) ∗ H c dq) :=
  halve_exists_det
    (fun c => by
      have hp : (⌜c < 2 ^ 63⌝ : SepProp) = (⌜c < 2 ^ 63⌝ ∗ ⌜c < 2 ^ 63⌝) := by
        rw [pure_sepConj_pure, and_self]
      rw [show ptsToU64 p .full (BitVec.ofNat 64 c) =
        (ptsToU64 p (.own Qp.half) (BitVec.ofNat 64 c) ∗
          ptsToU64 p (.own Qp.half) (BitVec.ofNat 64 c)) from ptsTo_half_split p _]
      conv_lhs => rw [hp]
      sep_perm)
    (fun c1 c2 => by
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun h1 => ?_
      rw [sepConj_left_comm]; refine pure_sepConj_elim_left fun h2 => ?_
      refine Entails.trans (ptsTo_agree (by simp)) (pure_elim fun h => pure_intro ?_)
      have hn := congrArg BitVec.toNat (show BitVec.ofNat 64 c1 = BitVec.ofNat 64 c2 by
        simpa using congrArg (fun bs => word64OfBytesLE bs 0) h)
      simp only [BitVec.toNat_ofNat] at hn; omega)

private theorem halve_vec_hdr (p : BitVec 64) (len : Nat) (φ : Nat → BitVec 64 → Prop)
    (Body : Nat → BitVec 64 → Dfrac → SepProp) (hcap : ∀ c bp, φ c bp → c < 2 ^ 63)
    [hb : ∀ c bp, Halveable (Body c bp)] :
    Halveable (fun dq => ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64, ⌜φ cap bufPtr⌝ ∗
      ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) dq bufPtr ∗
      ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 len) ∗ Body cap bufPtr dq) := by
  have heq : ∀ dq, (∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64, ⌜φ cap bufPtr⌝ ∗
      ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) dq bufPtr ∗
      ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 len) ∗ Body cap bufPtr dq) =
      (∃ₛ cap : Nat, (⌜cap < 2 ^ 63⌝ ∗ ptsToU64 p dq (BitVec.ofNat 64 cap)) ∗
        ∃ₛ bufPtr : BitVec 64, ptsToU64 (p + 8#64) dq bufPtr ∗
          (⌜φ cap bufPtr⌝ ∗ ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 len) ∗ Body cap bufPtr dq)) := by
    intro dq; apply sepExists_congr; intro cap; rw [sepExists_sepConj_right]
    apply sepExists_congr; intro bp
    have hp : (⌜φ cap bp⌝ : SepProp) = (⌜cap < 2 ^ 63⌝ ∗ ⌜φ cap bp⌝) := by
      rw [pure_sepConj_pure]; exact congrArg AtomSep.pure (propext ⟨fun h => ⟨hcap cap bp h, h⟩, And.right⟩)
    conv_lhs => rw [hp]
    sep_perm
  simp only [heq]; exact @halve_ex_cap p _ fun _ => @halve_ex_u64 (p + 8#64) _ _

private instance halve_vecU8 {block : BitVec 64 → Nat → SepProp} {p : BitVec 64} {bs : List (BitVec 8)} :
    Halveable (fun dq => RustVecU8Own block p dq bs) :=
  halve_vec_hdr p bs.length _ _ fun _ _ ⟨_, _, h, _⟩ => h

private instance halve_msgKey {block : BitVec 64 → Nat → SepProp} {p : BitVec 64} {mk : ProtoMessageKeyData} :
    Halveable (fun dq => ProtoMessageKeyOwn block p dq mk) := by
  have heq : ∀ dq, ProtoMessageKeyOwn block p dq mk =
      ∃ₛ pad, (⌜pad.length = 4⌝ ∗ ptsTo (p + 100#64) dq pad) ∗
        (⌜p.toNat + 104 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block p dq mk.cipherKey ∗
          RustVecU8Own block (p + 24#64) dq mk.macKey ∗ RustVecU8Own block (p + 48#64) dq mk.iv ∗
          RustVecU8Own block (p + 72#64) dq mk.seed ∗ ptsToU32 (p + 96#64) dq mk.index) := by
    intro dq; unfold ProtoMessageKeyOwn; apply sepExists_congr; intro pad; rw [← pure_sepConj_pure]; sep_perm
  simp only [heq]; exact halve_ex_pad (p + 100#64) 4 _

private instance halve_msgKeySlice {block : BitVec 64 → Nat → SepProp} (p : BitVec 64)
    (mks : List ProtoMessageKeyData) : Halveable (fun dq => ProtoMessageKeySliceOwn block p dq mks) := by
  induction mks generalizing p with
  | nil => dsimp only [ProtoMessageKeySliceOwn]; infer_instance
  | cons _ _ ih => dsimp only [ProtoMessageKeySliceOwn]; have := ih (p + 104#64); infer_instance

private instance halve_vecMsgKey {block : BitVec 64 → Nat → SepProp} {p : BitVec 64}
    {mks : List ProtoMessageKeyData} : Halveable (fun dq => VecProtoMessageKeyOwn block p dq mks) :=
  halve_vec_hdr p mks.length _ _ fun _ _ ⟨_, _, h, _⟩ => h

private instance halve_optChainKey {block : BitVec 64 → Nat → SepProp} {p : BitVec 64}
    {opt : Option ProtoChainKeyData} : Halveable (fun dq => OptProtoChainKeyOwn block p dq opt) := by
  cases opt with
  | none =>
    have heq : ∀ dq, OptProtoChainKeyOwn block p dq none =
        ∃ₛ t, (⌜t.length = 24⌝ ∗ ptsTo (p + 8#64) dq t) ∗
          (⌜p.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToU64 p dq vecNoneNicheWord) := by
      intro dq; unfold OptProtoChainKeyOwn; apply sepExists_congr; intro t; rw [← pure_sepConj_pure]; sep_perm
    simp only [heq]; exact halve_ex_pad (p + 8#64) 24 _
  | some ck =>
    have heq : ∀ dq, OptProtoChainKeyOwn block p dq (some ck) =
        ∃ₛ pad, (⌜pad.length = 4⌝ ∗ ptsTo (p + 28#64) dq pad) ∗
          (⌜p.toNat + 32 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block p dq ck.key ∗ ptsToU32 (p + 24#64) dq ck.index) := by
      intro dq; unfold OptProtoChainKeyOwn; apply sepExists_congr; intro pad; rw [← pure_sepConj_pure]; sep_perm
    simp only [heq]; exact halve_ex_pad (p + 28#64) 4 _

private instance halve_chain {block : BitVec 64 → Nat → SepProp} {p : BitVec 64} {ch : ProtoChainData} :
    Halveable (fun dq => ProtoChainOwn block p dq ch) := by unfold ProtoChainOwn; infer_instance

private instance halve_chainSlice {block : BitVec 64 → Nat → SepProp} (p : BitVec 64)
    (chs : List ProtoChainData) : Halveable (fun dq => ProtoChainSliceOwn block p dq chs) := by
  induction chs generalizing p with
  | nil => dsimp only [ProtoChainSliceOwn]; infer_instance
  | cons _ _ ih => dsimp only [ProtoChainSliceOwn]; have := ih (p + 104#64); infer_instance

private instance halve_vecChain {block : BitVec 64 → Nat → SepProp} {p : BitVec 64}
    {chs : List ProtoChainData} : Halveable (fun dq => VecProtoChainOwn block p dq chs) :=
  halve_vec_hdr p chs.length _ _ fun _ _ ⟨_, _, h, _⟩ => h

private instance halve_optChain {block : BitVec 64 → Nat → SepProp} {p : BitVec 64}
    {opt : Option ProtoChainData} : Halveable (fun dq => OptProtoChainOwn block p dq opt) := by
  cases opt with
  | none =>
    have heq : ∀ dq, OptProtoChainOwn block p dq none =
        ∃ₛ t, (⌜t.length = 96⌝ ∗ ptsTo (p + 8#64) dq t) ∗
          (⌜p.toNat + 104 ≤ 2 ^ 64⌝ ∗ ptsToU64 p dq vecNoneNicheWord) := by
      intro dq; unfold OptProtoChainOwn; apply sepExists_congr; intro t; rw [← pure_sepConj_pure]; sep_perm
    simp only [heq]; exact halve_ex_pad (p + 8#64) 96 _
  | some _ => dsimp only [OptProtoChainOwn]; infer_instance

private instance halve_optPreKey {block : BitVec 64 → Nat → SepProp} {p : BitVec 64}
    {opt : Option ProtoPendingPreKeyData} : Halveable (fun dq => OptPendingPreKeyOwn block p dq opt) := by
  cases opt with
  | none =>
    have heq : ∀ dq, OptPendingPreKeyOwn block p dq none =
        ∃ₛ t, (⌜t.length = 40⌝ ∗ ptsTo (p + 8#64) dq t) ∗
          (⌜p.toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToU64 p dq vecNoneNicheWord) := by
      intro dq; unfold OptPendingPreKeyOwn; apply sepExists_congr; intro t; rw [← pure_sepConj_pure]; sep_perm
    simp only [heq]; exact halve_ex_pad (p + 8#64) 40 _
  | some pk =>
    cases hid : pk.preKeyId with
    | none =>
      have heq : ∀ dq, OptPendingPreKeyOwn block p dq (some pk) =
          ∃ₛ padEnd, (⌜padEnd.length = 4⌝ ∗ ptsTo (p + 44#64) dq padEnd) ∗
            ∃ₛ padId, (⌜padId.length = 4⌝ ∗ ptsTo (p + 28#64) dq padId) ∗
              (⌜p.toNat + 48 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block p dq pk.baseKey ∗
                ptsToU32 (p + 24#64) dq 0#32 ∗ ptsToU64 (p + 32#64) dq pk.timestamp ∗
                ptsToU32 (p + 40#64) dq pk.signedPreKeyId) := by
        intro dq; unfold OptPendingPreKeyOwn; simp only [hid]; apply sepExists_congr; intro padEnd
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]; apply sepExists_congr
        intro padId; rw [← pure_sepConj_pure]; sep_perm
      simp only [heq]; exact @halve_ex_pad (p + 44#64) 4 _ fun _ => @halve_ex_pad (p + 28#64) 4 _ _
    | some id =>
      have heq : ∀ dq, OptPendingPreKeyOwn block p dq (some pk) =
          ∃ₛ padEnd, (⌜padEnd.length = 4⌝ ∗ ptsTo (p + 44#64) dq padEnd) ∗
            (⌜p.toNat + 48 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block p dq pk.baseKey ∗
              ptsToU32 (p + 24#64) dq 1#32 ∗ ptsToU32 (p + 28#64) dq id ∗
              ptsToU64 (p + 32#64) dq pk.timestamp ∗ ptsToU32 (p + 40#64) dq pk.signedPreKeyId) := by
        intro dq; unfold OptPendingPreKeyOwn; simp only [hid]; apply sepExists_congr
        intro padEnd; rw [← pure_sepConj_pure]; sep_perm
      simp only [heq]; exact halve_ex_pad (p + 44#64) 4 _

private instance halve_optKyber {block : BitVec 64 → Nat → SepProp} {p : BitVec 64}
    {opt : Option ProtoPendingKyberData} : Halveable (fun dq => OptPendingKyberOwn block p dq opt) := by
  cases opt with
  | none =>
    have heq : ∀ dq, OptPendingKyberOwn block p dq none =
        ∃ₛ t, (⌜t.length = 24⌝ ∗ ptsTo (p + 8#64) dq t) ∗
          (⌜p.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToU64 p dq vecNoneNicheWord) := by
      intro dq; unfold OptPendingKyberOwn; apply sepExists_congr; intro t; rw [← pure_sepConj_pure]; sep_perm
    simp only [heq]; exact halve_ex_pad (p + 8#64) 24 _
  | some pk =>
    have heq : ∀ dq, OptPendingKyberOwn block p dq (some pk) =
        ∃ₛ pad, (⌜pad.length = 4⌝ ∗ ptsTo (p + 28#64) dq pad) ∗
          (⌜p.toNat + 32 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block p dq pk.ciphertext ∗
            ptsToU32 (p + 24#64) dq pk.preKeyId) := by
      intro dq; unfold OptPendingKyberOwn; apply sepExists_congr; intro pad; rw [← pure_sepConj_pure]; sep_perm
    simp only [heq]; exact halve_ex_pad (p + 28#64) 4 _

theorem split_sessionStructure_localReg (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (sd : ProtoSessionData) :
    SessionStructureOwn block ptr .full sd ⊢
      SessionStructureOwn block ptr (.own Qp.half) sd ∗
      ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId ∗
      ((SessionStructureOwn block ptr (.own Qp.half) sd ∗
        ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId) -∗
       SessionStructureOwn block ptr .full sd) := by
  let Pre : Dfrac → SepProp := fun dq =>
    ⌜ptr.toNat + 344 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block ptr dq sd.localIdentityPublic ∗
    RustVecU8Own block (ptr + 0x18#64) dq sd.remoteIdentityPublic ∗
    RustVecU8Own block (ptr + 0x30#64) dq sd.rootKey ∗
    VecProtoChainOwn block (ptr + 0x48#64) dq sd.receiverChains ∗
    RustVecU8Own block (ptr + 0x60#64) dq sd.aliceBaseKey ∗
    RustVecU8Own block (ptr + 0x78#64) dq sd.pqRatchetState ∗
    OptProtoChainOwn block (ptr + 0x90#64) dq sd.senderChain ∗
    OptPendingPreKeyOwn block (ptr + 0xf8#64) dq sd.pendingPreKey ∗
    OptPendingKyberOwn block (ptr + 0x128#64) dq sd.pendingKyberPreKey ∗
    ptsToU32 (ptr + 0x148#64) dq sd.sessionVersion ∗
    ptsToU32 (ptr + 0x14c#64) dq sd.previousCounter ∗
    ptsToU32 (ptr + 0x150#64) dq sd.remoteRegistrationId
  have hss : ∀ dq, SessionStructureOwn block ptr dq sd =
      (Pre dq ∗ ptsToU32 (ptr + 0x154#64) dq sd.localRegistrationId) := by
    intro dq; unfold SessionStructureOwn; dsimp only [Pre]; sep_perm
  have hpre : Halveable Pre := by dsimp only [Pre]; infer_instance
  have hreg : ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId =
      (ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId ∗
       ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId) :=
    ptsTo_half_split _ _
  rw [hss .full, hss (.own Qp.half), hreg]
  refine Entails.trans (sepConj_mono_left _ hpre.halve) ?_
  have hp1 : ((Pre (.own Qp.half) ∗ (Pre (.own Qp.half) -∗ Pre .full)) ∗
      (ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId ∗
        ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId)) =
      ((Pre (.own Qp.half) ∗ ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId) ∗
        ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId ∗
        (Pre (.own Qp.half) -∗ Pre .full)) := by sep_perm
  rw [hp1]; refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
  have hp2 : ((Pre (.own Qp.half) -∗ Pre .full) ∗
      ((Pre (.own Qp.half) ∗ ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId) ∗
        ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId)) =
      (((Pre (.own Qp.half) -∗ Pre .full) ∗ Pre (.own Qp.half)) ∗
        (ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId ∗
          ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId)) := by sep_perm
  rw [hp2, ← hreg]; exact sepConj_mono_left _ (sepImp_mp _ _)

/-! ## 3. Shared Model & Postcondition Predicates (`FsTree`) -/

@[expose] def ratchetEncFromUnack
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (ptext : List (BitVec 8))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8))
    (sd : ProtoSessionData) (otr : OutgoingTripleRatchet (List (BitVec 8))) (remoteIk : IdentityKey) :
    HrmEval (CiphertextMessageVal × DirChanges × DirChanges × DirChanges) :=
  let padded := coinsTapePad tape
  match pops.unackEval sd with
  | none => .err
  | some none =>
    if otr.senderChainKey.index == BitVec.allOnes 32 ||
        sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState padded then .panic
    else match sops.otrEncryptEval F K otr ptext none padded with
      | .error _ => .err
      | .ok (sm, otr') =>
        ratchetEncFinish sops entries rName rDev chIdOwn chIdPeers chSess [] sd
          (.signal sm sm.addresses) remoteIk otr'
  | some (some (opkId, kpkId, tvSec, _tvNsec, bk, kyberCtOpt, spkId)) =>
    if (tvSec + 2592000#64).slt 0#64 then .err
    else
      let kyberOpt : Option KyberPayload :=
        match kpkId, kyberCtOpt with | some id, some bs => some ⟨id, bs⟩ | _, _ => none
      let serAddrs := serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32)
      if otr.senderChainKey.index == BitVec.allOnes 32 ||
          sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState padded then .panic
      else match sops.otrEncryptEval F K otr ptext serAddrs padded with
        | .error _ => .err
        | .ok (sm, otr') =>
          match pops.pksmBuild otr'.sessionVersion sd.localRegistrationId opkId spkId kyberOpt bk otr'.localIdentityKey sm with
          | .error _ => .err
          | .ok pm =>
            ratchetEncFinish sops entries rName rDev chIdOwn chIdPeers chSess [] sd
              (.preKey pm sm.addresses) remoteIk otr'

theorem isPanic_unack_some_none (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (ptext rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8) (c1 c2 c3 : DirChanges) (tape : List (BitVec 8))
    (sd : ProtoSessionData) (otr : OutgoingTripleRatchet (List (BitVec 8))) (ik : IdentityKey)
    (hun : pops.unackEval sd = some none) :
    (ratchetEncFromUnack F K pops sops entries ptext rName rDev lName lDev c1 c2 c3 tape sd otr ik).isPanic =
      (otr.senderChainKey.index == BitVec.allOnes 32 ||
        sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)) := by
  dsimp only [ratchetEncFromUnack]; rw [hun]; dsimp only
  split
  · rename_i h; rw [h]; rfl
  · rename_i h; rw [Bool.eq_false_iff.mpr h]
    cases sops.otrEncryptEval F K otr ptext none (coinsTapePad tape) with
    | error _ => rfl
    | ok v => exact ratchetEncFinish_isPanic_false _ _ _ _ _ _ _ _ _ _ _ v.2

theorem isPanic_unack_prekey (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (ptext rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8) (c1 c2 c3 : DirChanges) (tape : List (BitVec 8))
    (sd : ProtoSessionData) (otr : OutgoingTripleRatchet (List (BitVec 8))) (ik : IdentityKey)
    {opkId kpkId : Option (BitVec 32)} {tvSec : BitVec 64} {tvNsec : BitVec 32}
    {bk : PublicKey} {kyberCtOpt : Option (List (BitVec 8))} {spkId : BitVec 32}
    (hun : pops.unackEval sd = some (some (opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId)))
    (hslt : (tvSec + 2592000#64).slt 0#64 = false) :
    (ratchetEncFromUnack F K pops sops entries ptext rName rDev lName lDev c1 c2 c3 tape sd otr ik).isPanic =
      (otr.senderChainKey.index == BitVec.allOnes 32 ||
        sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)) := by
  dsimp only [ratchetEncFromUnack]; rw [hun]; dsimp only; rw [hslt]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h; rw [h]; rfl
  · rename_i h; rw [Bool.eq_false_iff.mpr h]
    cases sops.otrEncryptEval F K otr ptext _ (coinsTapePad tape) with
    | error _ => rfl
    | ok v =>
      rcases v with ⟨sm, otr'⟩; dsimp only
      cases pops.pksmBuild otr'.sessionVersion sd.localRegistrationId opkId spkId _ bk otr'.localIdentityKey sm with
      | error _ => rfl
      | ok pm => exact ratchetEncFinish_isPanic_false _ _ _ _ _ _ _ _ _ _ _ otr'

abbrev StoresDirSep {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (idPtr sessPtr : BitVec 64)
    (chIdOwn chIdPeers chSess : DirChanges) : SepProp :=
  DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
  DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
  DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ openatCap

@[expose] def EncryptEvalHwand {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (paOrig saOrig : Nat)
    (sretPtr ptPtr remotePtr localPtr sessPtr idPtr : BitVec 64)
    (dqPt dqR dqL dqFs dqTape : Dfrac) (tree : FsTree)
    (ptext rName lName : List (BitVec 8)) (rDev lDev : BitVec 8)
    (Frame Out : SepProp)
    (ev : HrmEval (CiphertextMessageVal × DirChanges × DirChanges × DirChanges)) : Prop :=
  match ev with
  | .panic => False
  | .err => ∀ (pa2 sa2 : Nat) (c1 c2 c3 : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8)),
      paOrig ≤ pa2 → saOrig ≤ sa2 →
      PollReadyCiphertextResultOwn m.Block sretPtr none ∗ ptsTo ptPtr dqPt ptext ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full c1 ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗ CoinsState pl dqTape np' tp' ∗
      CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2 ∗ Frame ⊢ Out
  | .ok (cmOut, c1, c2, c3) => ∀ (pa2 sa2 : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
      paOrig ≤ pa2 → saOrig ≤ sa2 →
      PollReadyCiphertextResultOwn m.Block sretPtr (some cmOut) ∗ ptsTo ptPtr dqPt ptext ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full c1 ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗ CoinsState pl dqTape np' tp' ∗
      CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2 ∗ Frame ⊢ Out

/-! ## 4. V5 `Arm64EnvCtx` Combinators & Incoming/Outgoing Stack-Arg Soundness -/

/-- Eliminate a persistent read-only precondition `RO` implied by `ctx` from an `AbiCallOk`. -/
theorem abiCallOk_elim_pers_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx RO : SepProp} [SepPersistent ctx] {spec : AbiSpec} {flavor : AtomSep.AbiFlavor}
    (hro : ctx ⊢ RO)
    (hok : AbiCallOk onExit entry ctx { spec with pre := fun rb => RO ∗ spec.pre rb } flavor) :
    AbiCallOk onExit entry ctx spec flavor := by
  rw [AbiCallOk.def_iff] at hok ⊢
  intro rb cap hsp hcap
  have h1 := hok rb cap hsp hcap
  dsimp only at h1
  exact reaches_pers_extract hro (Reaches.mono_pre (by sep_perm) h1)

/-- Register a family of indirect call specifications `(tgt, cc, spec i)` in `Arm64EnvCtx`. -/
@[expose] def withCallIndFam {ι : Type _} (env : Arm64EnvCtx) (tgt : BitVec 64) (cc : CallConvId)
    (spec : ι → V4CallSpec SepProp) : Arm64EnvCtx :=
  { env with callsInd := fun a c sp => (a = tgt ∧ c = cc ∧ ∃ i, sp = spec i) ∨ env.callsInd a c sp }

@[expose] def regsOfGpr : List (BitVec 64) → MachineRegs
  | [] => default
  | [x0] => { (default : MachineRegs) with x0 }
  | [x0, x1] => { (default : MachineRegs) with x0, x1 }
  | [x0, x1, x2] => { (default : MachineRegs) with x0, x1, x2 }
  | [x0, x1, x2, x3] => { (default : MachineRegs) with x0, x1, x2, x3 }
  | [x0, x1, x2, x3, x4] => { (default : MachineRegs) with x0, x1, x2, x3, x4 }
  | [x0, x1, x2, x3, x4, x5] => { (default : MachineRegs) with x0, x1, x2, x3, x4, x5 }
  | [x0, x1, x2, x3, x4, x5, x6] => { (default : MachineRegs) with x0, x1, x2, x3, x4, x5, x6 }
  | [x0, x1, x2, x3, x4, x5, x6, x7] =>
    { (default : MachineRegs) with x0, x1, x2, x3, x4, x5, x6, x7 }
  | _ => default

@[expose] def gprPre (abi : AbiSpec) (xs : List (BitVec 64)) : SepProp :=
  abi.pre (regsOfGpr xs)

@[expose] def gprPost0 (abi : AbiSpec) (xs _rs : List (BitVec 64)) : SepProp :=
  abi.post (regsOfGpr xs) default

@[expose] def gprPost1 (abi : AbiSpec) (xs rs : List (BitVec 64)) : SepProp :=
  abi.post (regsOfGpr xs)
    { (default : MachineRegs) with x0 := match rs with | r0 :: _ => r0 | [] => 0#64 }

@[expose] def gprPost2 (abi : AbiSpec) (xs rs : List (BitVec 64)) : SepProp :=
  abi.post (regsOfGpr xs)
    { (default : MachineRegs) with
      x0 := match rs with | r0 :: _ => r0 | [] => 0#64
      x1 := match rs with | _ :: r1 :: _ => r1 | _ => 0#64 }

@[expose] def sretPre (abi : AbiSpec) (x8 : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  abi.pre { regsOfGpr xs with x8 := x8 }

@[expose] def sretPost (abi : AbiSpec) (x8 : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  abi.post { regsOfGpr xs with x8 := x8 } default

@[expose] def sretPreAtSp (abi : AbiSpec) (callerSp x8 : BitVec 64)
    (xs : List (BitVec 64)) : SepProp :=
  abi.pre { regsOfGpr xs with x8 := x8, sp := callerSp }

@[expose] def sretPostAtSp (abi : AbiSpec) (callerSp x8 : BitVec 64)
    (xs : List (BitVec 64)) : SepProp :=
  abi.post { regsOfGpr xs with x8 := x8, sp := callerSp } default

theorem arm64ExtSoundAtSp_withCallFam_gpr
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {callerSp : BitVec 64}
    {ι : Type _} {sym : SymId} {ccId : CallConvId} {nArgs nRets : Nat}
    {abiSpec : ι → AbiSpec}
    (preFn : ι → List (BitVec 64) → SepProp)
    (postFn : ι → List (BitVec 64) → List (BitVec 64) → SepProp)
    (hPrev : Arm64ExtSoundAtSp onExit ctx ext stackOf callerSp .sysv)
    (hCc : ext.callConvs.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hStack : ∀ i, (abiSpec i).stackNeed ≤ stackOf sym)
    (hPre : ∀ i (rb : MachineRegs), preFn i (aapcs64GprVals nArgs rb) ⊢ (abiSpec i).pre rb)
    (hPost : ∀ i (rb rb' : MachineRegs),
      (abiSpec i).post rb rb' ⊢ postFn i (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb'))
    (hOk : ∀ i, AbiCallOk onExit (ext.symAddr sym) ctx (abiSpec i) .sysv)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    Arm64ExtSoundAtSp onExit ctx
      (ext.withCallFam sym ccId (fun i => mkV4GprSpec ccId nArgs nRets (preFn i) (postFn i)))
      stackOf callerSp .sysv := by
  intro s cId c sig sp hCall hLk hSig
  rcases hCall with ⟨rfl, rfl, i, rfl⟩ | hOld
  · change ext.callConvs.lookup cId = some c at hLk
    rw [hCc] at hLk; cases hLk
    have hSig0 := ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C nArgs nRets (stackOf s) .sysv hA hR
    rw [hSig0] at hSig; cases hSig
    exact Entails.trans
      (fnSpecAt_of_abiCallOk_gpr (ccId := cId) (nArgs := nArgs) (nRets := nRets)
        (stackNeed := stackOf s) (hStack i) (hPre i) (hPost i) (hOk i) hA hR)
      ProofLib.Arm64.V4.FnSpecAt.toCallSpecAtSp_of_toCallSpec
  · exact hPrev s cId c sig sp hOld hLk hSig

theorem arm64ExtSoundAtSp_withCallFam_sret
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {callerSp : BitVec 64}
    {ι : Type _} {sym : SymId} {ccId : CallConvId} {nArgs : Nat}
    {abiSpec : ι → AbiSpec}
    (preFn postFn : ι → BitVec 64 → List (BitVec 64) → SepProp)
    (hPrev : Arm64ExtSoundAtSp onExit ctx ext stackOf callerSp .sysv)
    (hCc : ext.callConvs.lookup ccId = some (aapcs64Sret nArgs))
    (hStack : ∀ i, (abiSpec i).stackNeed ≤ stackOf sym)
    (hPre : ∀ i (rb : MachineRegs), preFn i rb.x8 (aapcs64GprVals nArgs rb) ⊢ (abiSpec i).pre rb)
    (hPost : ∀ i (rb rb' : MachineRegs),
      (abiSpec i).post rb rb' ⊢ postFn i rb.x8 (aapcs64GprVals nArgs rb))
    (hOk : ∀ i, AbiCallOk onExit (ext.symAddr sym) ctx (abiSpec i) .sysv)
    (hA : nArgs ≤ 8 := by omega) :
    Arm64ExtSoundAtSp onExit ctx
      (ext.withCallFam sym ccId (fun i => mkV4SretSpec ccId nArgs (preFn i) (postFn i)))
      stackOf callerSp .sysv := by
  intro s cId c sig sp hCall hLk hSig
  rcases hCall with ⟨rfl, rfl, i, rfl⟩ | hOld
  · change ext.callConvs.lookup cId = some c at hLk
    rw [hCc] at hLk; cases hLk
    have hSig0 := ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64Sret nArgs (stackOf s) .sysv hA
    rw [hSig0] at hSig; cases hSig
    exact Entails.trans
      (fnSpecAt_of_abiCallOk_sret (ccId := cId) (nArgs := nArgs)
        (stackNeed := stackOf s) (hStack i) (hPre i) (hPost i) (hOk i) hA)
      ProofLib.Arm64.V4.FnSpecAt.toCallSpecAtSp_of_toCallSpec
  · exact hPrev s cId c sig sp hOld hLk hSig

theorem arm64ExtSoundAtSp_withCallFam_sretWithSp
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {callerSp : BitVec 64}
    {ι : Type _} {sym : SymId} {ccId : CallConvId} {nArgs : Nat}
    {abiSpec : ι → AbiSpec}
    (preFn postFn : ι → BitVec 64 → List (BitVec 64) → BitVec 64 → SepProp)
    (hPrev : Arm64ExtSoundAtSp onExit ctx ext stackOf callerSp .sysv)
    (hCc : ext.callConvs.lookup ccId = some (aapcs64Sret nArgs))
    (hStack : ∀ i, (abiSpec i).stackNeed ≤ stackOf sym)
    (hPre : ∀ i (rb : MachineRegs),
      preFn i rb.x8 (aapcs64GprVals nArgs rb) rb.sp ⊢ (abiSpec i).pre rb)
    (hPost : ∀ i (rb rb' : MachineRegs),
      (abiSpec i).post rb rb' ⊢ postFn i rb.x8 (aapcs64GprVals nArgs rb) rb.sp)
    (hOk : ∀ i, AbiCallOk onExit (ext.symAddr sym) ctx (abiSpec i) .sysv)
    (hA : nArgs ≤ 8 := by omega) :
    Arm64ExtSoundAtSp onExit ctx
      (ext.withCallFam sym ccId (fun i =>
        mkV4SretSpec ccId nArgs
          (fun x8 xs => preFn i x8 xs callerSp)
          (fun x8 xs => postFn i x8 xs callerSp)))
      stackOf callerSp .sysv := by
  intro s cId c sig sp hCall hLk hSig
  rcases hCall with ⟨rfl, rfl, i, rfl⟩ | hOld
  · change ext.callConvs.lookup cId = some c at hLk
    rw [hCc] at hLk; cases hLk
    have hSig0 := ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64Sret nArgs (stackOf s) .sysv hA
    rw [hSig0] at hSig; cases hSig
    exact ProofLib.Arm64.V4.fnSpecAt_toCallSpecAtSp_of_abiCallOk hSig0 (hStack i) (hOk i)
      (fun rb hSp => by
        dsimp only [mkV4SretSpec, mkV4GprSpec]
        rcases hN : nArgs with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          [skip; skip; skip; skip; skip; skip; skip; skip; skip; omega] <;>
        · rw [← hSp]
          simpa [ProofLib.Arm64.V4.readCallConvArgs, ProofLib.Arm64.V4.aapcs64Sret,
            ProofLib.Arm64.V4.aapcs64CallConv, ProofLib.Arm64.V4.mkArm64CallConv,
            ProofLib.Arm64.V4.aapcs64GprLocs, ProofLib.Arm64.V4.aapcs64VecLocs,
            ProofLib.Arm64.V4.Bridges.matchGprList, Arm64Loc.readMachineRegs,
            MachineRegs.readGpr, aapcs64GprVals, hN] using hPre i rb)
      (fun rb rb' hSp _ => by
        dsimp only [mkV4SretSpec, mkV4GprSpec]
        rcases hN : nArgs with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          [skip; skip; skip; skip; skip; skip; skip; skip; skip; omega] <;>
        · rw [← hSp]
          simpa [ProofLib.Arm64.V4.readCallConvArgs, ProofLib.Arm64.V4.readCallConvRets,
            ProofLib.Arm64.V4.aapcs64Sret, ProofLib.Arm64.V4.aapcs64CallConv,
            ProofLib.Arm64.V4.mkArm64CallConv, ProofLib.Arm64.V4.aapcs64GprLocs,
            ProofLib.Arm64.V4.aapcs64VecLocs, ProofLib.Arm64.V4.Bridges.matchGprList,
            Arm64Loc.readMachineRegs, MachineRegs.readGpr, aapcs64GprVals, hN] using hPost i rb rb')
  · exact hPrev s cId c sig sp hOld hLk hSig

/-! ## 5. Divergent `AbiCallOk` Wrappers for `otr_encrypt_coins_{panic,stuck}` -/

@[expose] def otrEncryptCoinsPanicSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (sops : CliStoresSpqrOps) (abortPre : SepProp)
    (sr sfp ptp lap rap np : BitVec 64) (dqp dqt : Dfrac)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (pt : List (BitVec 8))
    (ao : SepProp) (saOpt : Option (List (BitVec 8))) (tape : List (BitVec 8))
    (pa sa : Nat) : AbiSpec where
  stackNeed := sops.otrStack
  pre := fun rb =>
    ⌜rb.x0 = sr ∧ rb.x1 = sfp ∧ rb.x2 = ptp ∧ rb.x3 = BitVec.ofNat 64 pt.length ∧
      rb.x4 = lap ∧ rb.x5 = rap ∧
      sr.toNat % 8 = 0 ∧ sr.toNat + 120 ≤ 2 ^ 64 ∧
      sfp.toNat % 8 = 0 ∧ sfp.toNat + 200 ≤ 2 ^ 64 ∧
      pt.length < 2 ^ 30 ∧ otr.pqrState.length ≤ 300000 ∧
      sops.otrPqrValid otr.pqrState ∧ sops.spqrSendTerminates otr.pqrState (coinsTapePad tape) ∧
      (sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨
        (((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true ∧
          otr.senderChainKey.index = BitVec.allOnes 32)) ∧
      sops.otrSendPre otr pt saOpt (coinsTapePad tape) ∧
      sops.otrPhys pt.length ≤ pa ∧ sops.otrSlots pt.length ≤ sa⌝ ∗
    ptsToUninit sr 120 ∗ OutgoingTripleRatchetOwn m.Block sfp .full otr ∗
    ptsTo ptp dqp pt ∗ ao ∗ CoinsState pl dqt np tape ∗
    CliHwStorageInv pl ∗ m.Heap pa sa ∗ abortPre
  post := fun _ _ => ⌜False⌝

@[expose] def otrEncryptCoinsStuckSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sops : CliStoresSpqrOps)
    (sr sfp ptp lap rap np : BitVec 64) (dqp dqt : Dfrac)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (pt : List (BitVec 8))
    (ao : SepProp) (tape : List (BitVec 8)) (pa sa : Nat) : AbiSpec where
  stackNeed := sops.otrStack
  pre := fun rb =>
    ⌜rb.x0 = sr ∧ rb.x1 = sfp ∧ rb.x2 = ptp ∧ rb.x3 = BitVec.ofNat 64 pt.length ∧
      rb.x4 = lap ∧ rb.x5 = rap ∧
      sr.toNat % 8 = 0 ∧ sr.toNat + 120 ≤ 2 ^ 64 ∧
      sfp.toNat % 8 = 0 ∧ sfp.toNat + 200 ≤ 2 ^ 64 ∧
      pt.length < 2 ^ 30 ∧ otr.pqrState.length ≤ 300000 ∧
      sops.otrPqrValid otr.pqrState ∧ ¬ sops.spqrSendTerminates otr.pqrState (coinsTapePad tape) ∧
      sops.otrPhys pt.length ≤ pa ∧ sops.otrSlots pt.length ≤ sa⌝ ∗
    ptsToUninit sr 120 ∗ OutgoingTripleRatchetOwn m.Block sfp .full otr ∗
    ptsTo ptp dqp pt ∗ ao ∗ CoinsState pl dqt np tape ∗
    CliHwStorageInv pl ∗ m.Heap pa sa
  post := fun _ _ => ⌜False⌝

private theorem otr_encrypt_coins_panic_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre : SepProp}
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (sr sfp ptp lap rap np : BitVec 64) (dqp dqt : Dfrac)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (pt : List (BitVec 8))
    (ao : SepProp) (saOpt : Option (List (BitVec 8))) (tape : List (BitVec 8))
    (pa sa : Nat) (haddr : OtrValidAddrs m.Block lap rap saOpt ao) :
    AbiCallOk onExit
      (pl.atomAddr rINvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB3_21OutgoingTripleRatchet7encryptNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1vAtomId)
      ctx (otrEncryptCoinsPanicSpec m F K sops abortPre sr sfp ptp lap rap np dqp dqt otr pt ao saOpt tape pa sa) := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [otrEncryptCoinsPanicSpec]
  refine reaches_pure_4th fun h => ?_
  rcases h with ⟨hx0, hx1, hx2, hx3, hx4, hx5, hsrAl, hsr120, hsfAl, hsf200, hptLt, hpqrLe,
    hvalid, hterm, hpan, hsendPre, hpa, hsa⟩
  refine reaches_ptsTo_lt_pow64 (ptr := ptp) (bs := pt) (by sep_frame; exact Entails.rfl) fun hptPow => ?_
  have hcall := hs.otr_encrypt_coins_panic rb sr sfp ptp lap rap np dqp dqt otr pt ao saOpt tape
    pa sa cap haddr hsp hcap hx0 hx1 hx2 hx3 hx4 hx5 hsrAl hsr120 hsfAl hsf200
    hptPow hptLt hpqrLe hvalid hterm hpan hsendPre hpa hsa
  exact Reaches.mono_post (fun _ => pure_elim False.elim)
    (Reaches.mono_pre (by sep_perm) hcall)

private theorem otr_encrypt_coins_stuck_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre : SepProp}
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hexc : pops.allowSampleNttExcuse)
    (sr sfp ptp lap rap np : BitVec 64) (dqp dqt : Dfrac)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (pt : List (BitVec 8))
    (ao : SepProp) (tape : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit
      (pl.atomAddr rINvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB3_21OutgoingTripleRatchet7encryptNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1vAtomId)
      ctx (otrEncryptCoinsStuckSpec m sops sr sfp ptp lap rap np dqp dqt otr pt ao tape pa sa) := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [otrEncryptCoinsStuckSpec]
  refine reaches_pure_4th fun h => ?_
  rcases h with ⟨hx0, hx1, hx2, hx3, hx4, hx5, hsrAl, hsr120, hsfAl, hsf200, hptLt, hpqrLe,
    hvalid, hnterm, hpa, hsa⟩
  refine reaches_ptsTo_lt_pow64 (ptr := ptp) (bs := pt) (by sep_frame; exact Entails.rfl) fun hptPow => ?_
  refine Reaches.mono_pre (by sep_perm) (reaches_pers_extract (hproto.excuseCtx hexc) ?_)
  have hcall := hs.otr_encrypt_coins_stuck hexc rb sr sfp ptp lap rap np dqp dqt otr pt ao tape
    pa sa cap hsp hcap hx0 hx1 hx2 hx3 hx4 hx5 hsrAl hsr120 hsfAl hsf200
    hptPow hptLt hpqrLe hvalid hnterm hpa hsa
  exact Reaches.bind
    (Reaches.mono_pre (by sep_perm) (Reaches.frame (SampleNttExcuseCtx onExit pl) hcall))
    fun _ => reaches_of_sampleNttStuck (pl := pl) (by sep_frame; exact Entails.rfl)

/-! ## 6. `cliRatchetEncrypt` V5 External Environment & `Arm64ExtSoundAtSp` -/

@[expose] def encTargetRef : SymId → TargetRef
  | 0 => .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8AtomId 0
  | 1 => .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false
  | 2 => .sym "memcpy" false
  | 3 => .sym "_RNvXs4_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core5clone5Clone5clone" false
  | 4 => .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_122AtomId 0
  | 5 => .sym "_RNvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB2_21OutgoingTripleRatchet18from_session_state" false
  | 6 => .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_key" false
  | 7 => .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36unacknowledged_pre_key_message_items" false
  | 8 => .atom rINvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB3_21OutgoingTripleRatchet7encryptNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1vAtomId 0
  | 9 => .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false
  | 10 => .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0
  | 11 => .sym "_RNvMs5_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTime14duration_since" false
  | 12 => .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_88AtomId 0
  | 13 => .sym "_RNvXs6_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTimeINtNtNtCs2kXltWtc1W_4core3ops5arith3AddNtNtBS_4time8DurationE3add" false
  | 14 => .atom rINvMNtCs2kXltWtc1W_4core6optionINtB3_6OptionTNtNtNtCsaH01afIOROt_18libsignal_protocol5state12kyber_prekey13KyberPreKeyIdRShEE3mapNtNtBO_8protocol12KyberPayloadNCNCINvNtBO_18session_management15message_encryptNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0s0_0EB3nAtomId 0
  | 15 => .sym "_RNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3new" false
  | 16 => .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol17CiphertextMessageECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0
  | 17 => .sym "_RNvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB2_21OutgoingTripleRatchet22apply_to_session_state" false
  | _ => .atom encryptAtom.id 0

@[expose] def encSymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  pl.resolveTarget (encTargetRef s) 0

@[expose] def encMaxCalleeStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  13344 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack + sops.otrStack

/-- Persistent read-only vtable and log-filter atoms read by `cliRatchetEncrypt`. -/
@[expose] def RatchetEncRoCtx (pl : LinkPlacement) : SepProp :=
  ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x18#64) .discarded (pl.symAddr loadSessionSym) ∗
  ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x20#64) .discarded (pl.symAddr storeSessionSym) ∗
  ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x28#64) .discarded (pl.symAddr saveIdentitySym) ∗
  ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x30#64) .discarded (pl.symAddr isTrustedIdentitySym) ∗
  DynFutureVtableLoaded pl loadSessionFutVtAtom loadSessionPollAtom 24 ∗
  DynFutureVtableLoaded pl isTrustedIdentityFutVtAtom isTrustedIdentityPollAtom 32 ∗
  DynFutureVtableLoaded pl saveIdentityFutVtAtom saveIdentityPollAtom 32 ∗
  DynFutureVtableLoaded pl storeSessionFutVtAtom storeSessionPollAtom 32 ∗
  MaxLogOffCtx pl

theorem ratchetEncRoCtx_of_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre : SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) :
    ctx ⊢ RatchetEncRoCtx pl := by
  have hvt := stores_trait_vtables_of_hrm_ctx hctx
  have hload : ctx ⊢ ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x18#64) .discarded (pl.symAddr loadSessionSym) :=
    Entails.trans hvt (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun _ => by sep_cancel)
  have hstore : ctx ⊢ ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x20#64) .discarded (pl.symAddr storeSessionSym) :=
    Entails.trans hvt (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun _ => by sep_cancel)
  have hsave : ctx ⊢ ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x28#64) .discarded (pl.symAddr saveIdentitySym) :=
    Entails.trans hvt (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun _ => by sep_cancel)
  have htrust : ctx ⊢ ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x30#64) .discarded (pl.symAddr isTrustedIdentitySym) :=
    Entails.trans hvt (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun _ => by sep_cancel)
  have hcomb : ∀ A B : SepProp, (ctx ⊢ A) → (ctx ⊢ B) → (ctx ⊢ A ∗ B) := fun A B hA hB =>
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hA hB)
  unfold RatchetEncRoCtx
  exact hcomb _ _ hload (hcomb _ _ hstore (hcomb _ _ hsave (hcomb _ _ htrust
    (hcomb _ _ hs.vt_load_session (hcomb _ _ hs.vt_is_trusted_id
      (hcomb _ _ hs.vt_save_identity (hcomb _ _ hs.vt_store_session hproto.maxLogOff)))))))

/-- Complete ProofLib V5 external environment for `cliRatchetEncrypt` at call-site stack pointer
`callerSp` (binding all 14 direct callees including outgoing-stack-arg `PreKeySignalMessage::new`
and all indirect trait-method / `Future::poll` / `noop` drop callees). -/
@[expose] def ratchetEncEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ccTable : CallConvTable Arm64Loc)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortPre : SepProp)
    (callerSp : BitVec 64) : Arm64EnvCtx :=
  let e0 := Arm64EnvCtx.empty (encSymAddr pl) ccTable
  let e1 := e0.withCallFam 1 4 fun (p : BitVec 64 × Nat × Nat × Nat) =>
    let abi := freeBlockNoRefundSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 m.freeStackNeed
    mkV4GprSpec 4 3 0 (gprPre abi) (gprPost0 abi)
  let e2 := e1.withCallFam 2 5 fun (p : Dfrac × List (BitVec 8)) =>
    let abi := memcpyUninitSpec p.1 p.2
    mkV4GprSpec 5 3 1 (gprPre abi) (gprPost1 abi)
  let e3 := e2.withCallFam 3 6 fun (p : BitVec 64 × BitVec 64 × Dfrac × List (BitVec 8) × Nat × Nat) =>
    let abi := stringCloneVecSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 m.mallocStackNeed
    mkV4SretSpec 6 1 (sretPre abi) (sretPost abi)
  let e5 := e3.withCallFam 5 6 fun (p : BitVec 64 × BitVec 64 × ProtoSessionData × Nat × Nat) =>
    let abi := otrFromSessionStateSpec m.Heap m.Block pops.otrExtract pops.otrSessionAfter
      p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 pops.callPhys pops.callSlots pops.callStack
    mkV4SretSpec 6 1 (sretPre abi) (sretPost abi)
  let e6 := e5.withCallFam 6 6 fun (p : BitVec 64 × BitVec 64 × Dfrac × ProtoSessionData) =>
    let abi := sessionStateRemoteIkSpec m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 pops.callStack
    mkV4SretSpec 6 1 (sretPre abi) (sretPost abi)
  let e7 := e6.withCallFam 7 6 fun (p : BitVec 64 × BitVec 64 × Dfrac × ProtoSessionData) =>
    let abi := sessionStateUnackItemsSpec m.Block pops.unackEval p.1 p.2.1 p.2.2.1 p.2.2.2 pops.callStack
    mkV4SretSpec 6 1 (sretPre abi) (sretPost abi)
  let e8a := e7.withCallFam 8 7 fun
      (p : Σ (saOpt : Option (List (BitVec 8))) (ao : SepProp) (lap rap : BitVec 64),
        PLift (OtrValidAddrs m.Block lap rap saOpt ao) ×
        BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac ×
        OutgoingTripleRatchet (List (BitVec 8)) × List (BitVec 8) × List (BitVec 8) × Nat × Nat) =>
    let ⟨saOpt, ao, lap, rap, _, sr, sfp, ptp, np, dqp, dqt, otr, pt, tape, pa, sa⟩ := p
    let abi := otrEncryptCoinsSpec pl F K sops.otrPqrValid sops.spqrSendTerminates m.Heap m.Block
      sr sfp ptp lap rap np dqp dqt otr pt ao saOpt tape pa sa
      (sops.otrPhys pt.length) (sops.otrSlots pt.length) sops.otrStack
      sops.otrEncryptEval sops.otrSendPre
    mkV4GprSpec 7 6 0 (gprPre abi) (gprPost0 abi)
  let e8b := e8a.withCallFam 8 7 fun
      (p : Σ (saOpt : Option (List (BitVec 8))) (ao : SepProp) (lap rap : BitVec 64),
        PLift (OtrValidAddrs m.Block lap rap saOpt ao) ×
        BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac ×
        OutgoingTripleRatchet (List (BitVec 8)) × List (BitVec 8) × List (BitVec 8) × Nat × Nat) =>
    let ⟨saOpt, ao, lap, rap, _, sr, sfp, ptp, np, dqp, dqt, otr, pt, tape, pa, sa⟩ := p
    let abi := otrEncryptCoinsPanicSpec m F K sops abortPre sr sfp ptp lap rap np dqp dqt otr pt ao saOpt tape pa sa
    mkV4GprSpec 7 6 0 (gprPre abi) (gprPost0 abi)
  let e8c := e8b.withCallFam 8 7 fun
      (p : PLift pops.allowSampleNttExcuse × SepProp ×
        BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac ×
        OutgoingTripleRatchet (List (BitVec 8)) × List (BitVec 8) × List (BitVec 8) × Nat × Nat) =>
    let ⟨_, ao, sr, sfp, ptp, lap, rap, np, dqp, dqt, otr, pt, tape, pa, sa⟩ := p
    let abi := otrEncryptCoinsStuckSpec m sops sr sfp ptp lap rap np dqp dqt otr pt ao tape pa sa
    mkV4GprSpec 7 6 0 (gprPre abi) (gprPost0 abi)
  let e10 := e8c.withCallFam 10 8 fun (p : BitVec 64 × ProtoSessionData × Nat × Nat) =>
    let abi := dropGlueSessionStructureSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 m.freeStackNeed
    mkV4GprSpec 8 1 0 (gprPre abi) (gprPost0 abi)
  let e11 := e10.withCallFam 11 9 fun (p : BitVec 64 × BitVec 64 × Dfrac × TimespecVal × TimespecVal) =>
    let abi := durationSinceOkSpec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
    mkV4SretSpec 9 3 (sretPre abi) (sretPost abi)
  let e13 := e11.withCallFam 13 10 fun (p : TimespecVal × BitVec 64 × BitVec 32) =>
    let abi := systemTimeAddSpec p.1 p.2.1 p.2.2
    mkV4GprSpec 10 5 2 (gprPre abi) (gprPost2 abi)
  let e14 := e13.withCallFam 14 11 fun
      (p : BitVec 64 × BitVec 64 × Dfrac × Dfrac × Option (BitVec 32 × BitVec 64 × List (BitVec 8)) × Nat × Nat) =>
    let abi := optMapKyberSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 m.mallocStackNeed
    mkV4GprSpec 11 2 1 (gprPre abi) (gprPost1 abi)
  let e15 := e14.withCallFam 15 12 fun
      (p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac ×
        BitVec 8 × BitVec 32 × Option (BitVec 32) × BitVec 32 × Option KyberPayload ×
        PublicKey × IdentityKey × SignalMessage × Option (List (BitVec 8)) × Nat × Nat) =>
    let ⟨sret, kp, bk, ik, sm, dqBk, dqIk, ver, regId, opkId, spkId, kyberOpt, bkV, ikV, smV, addrs, pa, sa⟩ := p
    let abi := pksmNewSpec m.Heap m.Block pops.pksmBuild sret kp bk ik sm dqBk dqIk
      ver regId opkId spkId kyberOpt bkV ikV smV addrs pa sa pops.callPhys pops.callSlots pops.callStack
    mkV4SretSpec 12 8 (sretPreAtSp abi callerSp) (sretPostAtSp abi callerSp)
  let e16 := e15.withCallFam 16 8 fun (p : BitVec 64 × CiphertextMessageVal × Nat × Nat) =>
    let abi := dropGlueCiphertextSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 m.freeStackNeed
    mkV4GprSpec 8 1 0 (gprPre abi) (gprPost0 abi)
  let e17 := e16.withCallFam 17 16 fun
      (p : BitVec 64 × BitVec 64 × OutgoingTripleRatchet (List (BitVec 8)) × ProtoSessionData × Nat × Nat) =>
    let abi := otrApplyToSessionStateSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
      m.mallocStackNeed m.freeStackNeed
    mkV4GprSpec 16 2 0 (gprPre abi) (gprPost0 abi)
  let i1 := withCallIndFam e17 (pl.symAddr loadSessionSym) 1 fun (p : BitVec 64 × BitVec 64 × Nat × Nat) =>
    let abi := loadSessionSpec m p.1 p.2.1 p.2.2.1 p.2.2.2
    mkV4GprSpec 1 2 2 (gprPre abi) (gprPost2 abi)
  let i2 := withCallIndFam i1 (pl.atomAddr loadSessionPollAtom.id) 2 fun
      (p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac × Dfrac ×
        FsTree × DirChanges × List (BitVec 8) × BitVec 8 × Nat × Nat) =>
    let ⟨sr, fp, sp, ap, d1, d2, d3, tr, ch, nm, dv, pa, sa⟩ := p
    let abi := loadSessionPollSpec m sops.sessDec sops.sessDeserBounded sr fp sp ap d1 d2 d3 tr ch nm dv
      pa sa sops.sessPollPhys sops.sessPollSlots sops.pollStack
    mkV4SretSpec 2 2 (sretPre abi) (sretPost abi)
  let i3 := withCallIndFam i2 (pl.symAddr isTrustedIdentitySym) 13 fun
      (p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 8 × Nat × Nat) =>
    let ⟨s, a, k, d, pa, sa⟩ := p
    let abi := isTrustedIdentitySpec m s a k d pa sa
    mkV4GprSpec 13 4 2 (gprPre abi) (gprPost2 abi)
  let i4 := withCallIndFam i3 (pl.atomAddr isTrustedIdentityPollAtom.id) 2 fun
      (p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 8 ×
        Dfrac × Dfrac × Dfrac × Dfrac × FsTree × DirChanges × List (BitVec 8) × BitVec 8 ×
        IdentityKey × Nat × Nat) =>
    let ⟨sr, fp, sp, ap, kp, dr, d1, d2, d3, d4, tr, ch, nm, dv, ik, pa, sa⟩ := p
    let abi := isTrustedIdentityPollSpec m sr fp sp ap kp dr d1 d2 d3 d4 tr ch nm dv ik
      pa sa sops.pollPhys sops.pollSlots sops.pollStack
    mkV4SretSpec 2 2 (sretPre abi) (sretPost abi)
  let i5 := withCallIndFam i4 (pl.symAddr saveIdentitySym) 15 fun
      (p : BitVec 64 × BitVec 64 × BitVec 64 × Nat × Nat) =>
    let ⟨s, a, k, pa, sa⟩ := p
    let abi := saveIdentitySpec m s a k pa sa
    mkV4GprSpec 15 3 2 (gprPre abi) (gprPost2 abi)
  let i6 := withCallIndFam i5 (pl.atomAddr saveIdentityPollAtom.id) 2 fun
      (p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
        Dfrac × Dfrac × Dfrac × FsTree × DirChanges × List (BitVec 8) × BitVec 8 ×
        IdentityKey × Nat × Nat) =>
    let ⟨sr, fp, sp, ap, kp, d1, d2, d3, tr, ch, nm, dv, ik, pa, sa⟩ := p
    let abi := saveIdentityPollSpec m sr fp sp ap kp d1 d2 d3 tr ch nm dv ik
      pa sa sops.pollPhys sops.pollSlots sops.pollStack
    mkV4SretSpec 2 2 (sretPre abi) (sretPost abi)
  let i7 := withCallIndFam i6 (pl.symAddr storeSessionSym) 15 fun
      (p : BitVec 64 × BitVec 64 × BitVec 64 × Nat × Nat) =>
    let ⟨s, a, r, pa, sa⟩ := p
    let abi := storeSessionSpec m s a r pa sa
    mkV4GprSpec 15 3 2 (gprPre abi) (gprPost2 abi)
  let i8 := withCallIndFam i7 (pl.atomAddr storeSessionPollAtom.id) 2 fun
      (p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
        Dfrac × Dfrac × DirChanges × List (BitVec 8) × BitVec 8 ×
        List (List (BitVec 8)) × Option ProtoSessionData × Nat × Nat) =>
    let ⟨sr, fp, sp, ap, rp, d1, d2, ch, nm, dv, pr, cu, pa, sa⟩ := p
    let abi := storeSessionPollSpec m sops.sessEnc sops.sessSerBounded sr fp sp ap rp d1 d2 ch nm dv pr cu
      pa sa sops.sessPollPhys sops.sessPollSlots sops.pollStack
    mkV4SretSpec 2 2 (sretPre abi) (sretPost abi)
  let i9 := withCallIndFam i8 (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) 3 fun (_ : Unit) =>
    mkV4GprSpec 3 1 1 (gprPre noopRetSpec) (gprPost1 noopRetSpec)
  withCallIndFam i9 (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) 14 fun (_ : Unit) =>
    mkV4GprSpec 14 1 0 (gprPre noopRetSpec) (gprPost0 noopRetSpec)

theorem ratchetEnc_extSound
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc)
    (hcc4 : ccTable.lookup 4 = some (aapcs64CallConv 3 0 0 0 false))
    (hcc5 : ccTable.lookup 5 = some (aapcs64CallConv 3 1 0 0 false))
    (hcc6 : ccTable.lookup 6 = some (aapcs64Sret 1))
    (hcc7 : ccTable.lookup 7 = some (aapcs64CallConv 6 0 0 0 false))
    (hcc8 : ccTable.lookup 8 = some (aapcs64CallConv 1 0 0 0 false))
    (hcc9 : ccTable.lookup 9 = some (aapcs64Sret 3))
    (hcc10 : ccTable.lookup 10 = some (aapcs64CallConv 5 2 0 0 false))
    (hcc11 : ccTable.lookup 11 = some (aapcs64CallConv 2 1 0 0 false))
    (hcc12 : ccTable.lookup 12 = some (aapcs64Sret 8))
    (hcc16 : ccTable.lookup 16 = some (aapcs64CallConv 2 0 0 0 false))
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortPre : SepProp)
    (callerSp : BitVec 64)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) :
    Arm64ExtSoundAtSp onExit ctx
      (ratchetEncEnv ccTable m F K pops sops abortPre callerSp)
      (fun _ => encMaxCalleeStack m pops sops) callerSp .sysv := by
  have h1 : Arm64ExtSoundAtSp onExit ctx (Arm64EnvCtx.empty (encSymAddr pl) ccTable)
      (fun _ => encMaxCalleeStack m pops sops) callerSp .sysv :=
    arm64ExtSoundAtSp_empty _ _ _ _
  suffices hDir : Arm64ExtSoundAtSp onExit ctx
      { (ratchetEncEnv ccTable m F K pops sops abortPre callerSp) with callsInd := fun _ _ _ => False }
      (fun _ => encMaxCalleeStack m pops sops) callerSp .sysv by
    exact hDir
  dsimp only [ratchetEncEnv, withCallIndFam]
  refine arm64ExtSoundAtSp_withCallFam_gpr (nArgs := 2) (nRets := 0)
    (abiSpec := fun p : BitVec 64 × BitVec 64 × OutgoingTripleRatchet (List (BitVec 8)) × ProtoSessionData × Nat × Nat =>
      otrApplyToSessionStateSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 m.mallocStackNeed m.freeStackNeed)
    _ _ ?_ hcc16
    (fun _ => by dsimp only [otrApplyToSessionStateSpec, encMaxCalleeStack]; omega)
    (fun _ rb => by dsimp only [gprPre, regsOfGpr, aapcs64GprVals, otrApplyToSessionStateSpec]; exact Entails.rfl)
    (fun _ _ _ => by dsimp only [gprPost0, regsOfGpr, aapcs64GprVals, otrApplyToSessionStateSpec]; exact Entails.rfl)
    (fun p => by
      change AbiCallOk onExit (encSymAddr pl 17) _ _
      rw [encSymAddr, encTargetRef, LinkPlacement.resolveTarget_sym_zero]
      exact hproto.otr_apply_to_session_ok p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
  refine arm64ExtSoundAtSp_withCallFam_gpr (nArgs := 1) (nRets := 0)
    (abiSpec := fun p : BitVec 64 × CiphertextMessageVal × Nat × Nat =>
      dropGlueCiphertextSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 m.freeStackNeed)
    _ _ ?_ hcc8
    (fun _ => by dsimp only [dropGlueCiphertextSpec, encMaxCalleeStack]; omega)
    (fun _ rb => by dsimp only [gprPre, regsOfGpr, aapcs64GprVals, dropGlueCiphertextSpec]; exact Entails.rfl)
    (fun _ _ _ => by dsimp only [gprPost0, regsOfGpr, aapcs64GprVals, dropGlueCiphertextSpec]; exact Entails.rfl)
    (fun p => by
      change AbiCallOk onExit (encSymAddr pl 16) _ _
      rw [encSymAddr, encTargetRef, LinkPlacement.resolveTarget_atom_zero]
      exact drop_glue_ciphertext_atom_ok m p.1 p.2.1 p.2.2.1 p.2.2.2 hpl hctx hs.runtimeCtx hm)
  refine arm64ExtSoundAtSp_withCallFam_sretWithSp (nArgs := 8)
    (abiSpec := fun p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac ×
        BitVec 8 × BitVec 32 × Option (BitVec 32) × BitVec 32 × Option KyberPayload ×
        PublicKey × IdentityKey × SignalMessage × Option (List (BitVec 8)) × Nat × Nat =>
      let ⟨sret, kp, bk, ik, sm, dqBk, dqIk, ver, regId, opkId, spkId, kyberOpt, bkV, ikV, smV, addrs, pa, sa⟩ := p
      pksmNewSpec m.Heap m.Block pops.pksmBuild sret kp bk ik sm dqBk dqIk
        ver regId opkId spkId kyberOpt bkV ikV smV addrs pa sa pops.callPhys pops.callSlots pops.callStack)
    (fun p x8 xs sp =>
      let ⟨sret, kp, bk, ik, sm, dqBk, dqIk, ver, regId, opkId, spkId, kyberOpt, bkV, ikV, smV, addrs, pa, sa⟩ := p
      sretPreAtSp (pksmNewSpec m.Heap m.Block pops.pksmBuild sret kp bk ik sm dqBk dqIk
        ver regId opkId spkId kyberOpt bkV ikV smV addrs pa sa pops.callPhys pops.callSlots pops.callStack) sp x8 xs)
    (fun p x8 xs sp =>
      let ⟨sret, kp, bk, ik, sm, dqBk, dqIk, ver, regId, opkId, spkId, kyberOpt, bkV, ikV, smV, addrs, pa, sa⟩ := p
      sretPostAtSp (pksmNewSpec m.Heap m.Block pops.pksmBuild sret kp bk ik sm dqBk dqIk
        ver regId opkId spkId kyberOpt bkV ikV smV addrs pa sa pops.callPhys pops.callSlots pops.callStack) sp x8 xs)
    ?_ hcc12
    (fun _ => by dsimp only [pksmNewSpec, encMaxCalleeStack]; omega)
    (fun p rb => by
      rcases p with ⟨sret, kp, bk, ik, sm, dqBk, dqIk, ver, regId, opkId, spkId, kyberOpt, bkV, ikV, smV, addrs, pa, sa⟩
      dsimp only [sretPreAtSp, regsOfGpr, aapcs64GprVals, pksmNewSpec]; exact Entails.rfl)
    (fun p rb _ => by
      rcases p with ⟨sret, kp, bk, ik, sm, dqBk, dqIk, ver, regId, opkId, spkId, kyberOpt, bkV, ikV, smV, addrs, pa, sa⟩
      dsimp only [sretPostAtSp, regsOfGpr, aapcs64GprVals, pksmNewSpec]; exact Entails.rfl)
    (fun p => by
      rcases p with ⟨sret, kp, bk, ik, sm, dqBk, dqIk, ver, regId, opkId, spkId, kyberOpt, bkV, ikV, smV, addrs, pa, sa⟩
      change AbiCallOk onExit (encSymAddr pl 15) _ _
      rw [encSymAddr, encTargetRef, LinkPlacement.resolveTarget_sym_zero]
      exact hproto.pksm_new_ok sret kp bk ik sm dqBk dqIk ver regId opkId spkId kyberOpt bkV ikV smV addrs pa sa)
  refine arm64ExtSoundAtSp_withCallFam_gpr (nArgs := 2) (nRets := 1)
    (abiSpec := fun p : BitVec 64 × BitVec 64 × Dfrac × Dfrac × Option (BitVec 32 × BitVec 64 × List (BitVec 8)) × Nat × Nat =>
      optMapKyberSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 m.mallocStackNeed)
    _ _ ?_ hcc11
    (fun _ => by dsimp only [optMapKyberSpec, encMaxCalleeStack]; omega)
    (fun _ rb => by dsimp only [gprPre, regsOfGpr, aapcs64GprVals, optMapKyberSpec]; exact Entails.rfl)
    (fun _ _ _ => by dsimp only [gprPost1, regsOfGpr, aapcs64GprVals, optMapKyberSpec]; exact Entails.rfl)
    (fun p => by
      change AbiCallOk onExit (encSymAddr pl 14) _ _
      rw [encSymAddr, encTargetRef, LinkPlacement.resolveTarget_atom_zero]
      exact opt_map_kyber_atom_ok m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 hpl hctx hs.runtimeCtx hm)
  refine arm64ExtSoundAtSp_withCallFam_gpr (nArgs := 5) (nRets := 2)
    (abiSpec := fun p : TimespecVal × BitVec 64 × BitVec 32 => systemTimeAddSpec p.1 p.2.1 p.2.2)
    _ _ ?_ hcc10
    (fun _ => by dsimp only [systemTimeAddSpec, encMaxCalleeStack]; omega)
    (fun _ rb => by dsimp only [gprPre, regsOfGpr, aapcs64GprVals, systemTimeAddSpec]; exact Entails.rfl)
    (fun _ _ _ => by dsimp only [gprPost2, regsOfGpr, aapcs64GprVals, systemTimeAddSpec]; exact Entails.rfl)
    (fun p => by
      change AbiCallOk onExit (encSymAddr pl 13) _ _
      rw [encSymAddr, encTargetRef, LinkPlacement.resolveTarget_sym_zero]
      exact hs.runtime.system_time_add_ok (onExit := onExit) p.1 p.2.1 p.2.2 hs.runtimeCtx)
  refine arm64ExtSoundAtSp_withCallFam_sret (nArgs := 3)
    (abiSpec := fun p : BitVec 64 × BitVec 64 × Dfrac × TimespecVal × TimespecVal =>
      durationSinceOkSpec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    _ _ ?_ hcc9
    (fun _ => by dsimp only [durationSinceOkSpec, encMaxCalleeStack]; omega)
    (fun _ rb => by dsimp only [sretPre, regsOfGpr, aapcs64GprVals, durationSinceOkSpec]; exact Entails.rfl)
    (fun _ _ _ => by dsimp only [sretPost, regsOfGpr, aapcs64GprVals, durationSinceOkSpec]; exact Entails.rfl)
    (fun p => by
      change AbiCallOk onExit (encSymAddr pl 11) _ _
      rw [encSymAddr, encTargetRef, LinkPlacement.resolveTarget_sym_zero]
      exact hs.runtime.duration_since_ok_ok (onExit := onExit) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 hs.runtimeCtx)
  refine arm64ExtSoundAtSp_withCallFam_gpr (nArgs := 1) (nRets := 0)
    (abiSpec := fun p : BitVec 64 × ProtoSessionData × Nat × Nat =>
      dropGlueSessionStructureSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 m.freeStackNeed)
    _ _ ?_ hcc8
    (fun _ => by dsimp only [dropGlueSessionStructureSpec, encMaxCalleeStack]; omega)
    (fun _ rb => by dsimp only [gprPre, regsOfGpr, aapcs64GprVals, dropGlueSessionStructureSpec]; exact Entails.rfl)
    (fun _ _ _ => by dsimp only [gprPost0, regsOfGpr, aapcs64GprVals, dropGlueSessionStructureSpec]; exact Entails.rfl)
    (fun p => by
      change AbiCallOk onExit (encSymAddr pl 10) _ _
      rw [encSymAddr, encTargetRef, LinkPlacement.resolveTarget_atom_zero]
      exact drop_glue_session_structure_atom_ok m p.1 p.2.1 p.2.2.1 p.2.2.2 hpl hctx hs.runtimeCtx hm)
  refine arm64ExtSoundAtSp_withCallFam_gpr (nArgs := 6) (nRets := 0)
    (abiSpec := fun p : PLift pops.allowSampleNttExcuse × SepProp ×
        BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac ×
        OutgoingTripleRatchet (List (BitVec 8)) × List (BitVec 8) × List (BitVec 8) × Nat × Nat =>
      let ⟨_, ao, sr, sfp, ptp, lap, rap, np, dqp, dqt, otr, pt, tape, pa, sa⟩ := p
      otrEncryptCoinsStuckSpec m sops sr sfp ptp lap rap np dqp dqt otr pt ao tape pa sa)
    _ _ ?_ hcc7
    (fun _ => by dsimp only [otrEncryptCoinsStuckSpec, encMaxCalleeStack]; omega)
    (fun p rb => by
      rcases p with ⟨_, ao, sr, sfp, ptp, lap, rap, np, dqp, dqt, otr, pt, tape, pa, sa⟩
      dsimp only [gprPre, regsOfGpr, aapcs64GprVals, otrEncryptCoinsStuckSpec]; exact Entails.rfl)
    (fun p _ _ => by
      rcases p with ⟨_, ao, sr, sfp, ptp, lap, rap, np, dqp, dqt, otr, pt, tape, pa, sa⟩
      dsimp only [gprPost0, regsOfGpr, aapcs64GprVals, otrEncryptCoinsStuckSpec]; exact Entails.rfl)
    (fun p => by
      rcases p with ⟨hexc, ao, sr, sfp, ptp, lap, rap, np, dqp, dqt, otr, pt, tape, pa, sa⟩
      change AbiCallOk onExit (encSymAddr pl 8) _ _
      rw [encSymAddr, encTargetRef, LinkPlacement.resolveTarget_atom_zero]
      exact otr_encrypt_coins_stuck_abi_ok hproto hs hexc.down sr sfp ptp lap rap np dqp dqt otr pt ao tape pa sa)
  refine arm64ExtSoundAtSp_withCallFam_gpr (nArgs := 6) (nRets := 0)
    (abiSpec := fun p : Σ (saOpt : Option (List (BitVec 8))) (ao : SepProp) (lap rap : BitVec 64),
        PLift (OtrValidAddrs m.Block lap rap saOpt ao) ×
        BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac ×
        OutgoingTripleRatchet (List (BitVec 8)) × List (BitVec 8) × List (BitVec 8) × Nat × Nat =>
      let ⟨saOpt, ao, lap, rap, _, sr, sfp, ptp, np, dqp, dqt, otr, pt, tape, pa, sa⟩ := p
      otrEncryptCoinsPanicSpec m F K sops abortPre sr sfp ptp lap rap np dqp dqt otr pt ao saOpt tape pa sa)
    _ _ ?_ hcc7
    (fun _ => by dsimp only [otrEncryptCoinsPanicSpec, encMaxCalleeStack]; omega)
    (fun p rb => by
      rcases p with ⟨saOpt, ao, lap, rap, _, sr, sfp, ptp, np, dqp, dqt, otr, pt, tape, pa, sa⟩
      dsimp only [gprPre, regsOfGpr, aapcs64GprVals, otrEncryptCoinsPanicSpec]; exact Entails.rfl)
    (fun p _ _ => by
      rcases p with ⟨saOpt, ao, lap, rap, _, sr, sfp, ptp, np, dqp, dqt, otr, pt, tape, pa, sa⟩
      dsimp only [gprPost0, regsOfGpr, aapcs64GprVals, otrEncryptCoinsPanicSpec]; exact Entails.rfl)
    (fun p => by
      rcases p with ⟨saOpt, ao, lap, rap, haddr, sr, sfp, ptp, np, dqp, dqt, otr, pt, tape, pa, sa⟩
      change AbiCallOk onExit (encSymAddr pl 8) _ _
      rw [encSymAddr, encTargetRef, LinkPlacement.resolveTarget_atom_zero]
      exact otr_encrypt_coins_panic_abi_ok hs sr sfp ptp lap rap np dqp dqt otr pt ao saOpt tape pa sa haddr.down)
  refine arm64ExtSoundAtSp_withCallFam_gpr (nArgs := 6) (nRets := 0)
    (abiSpec := fun p : Σ (saOpt : Option (List (BitVec 8))) (ao : SepProp) (lap rap : BitVec 64),
        PLift (OtrValidAddrs m.Block lap rap saOpt ao) ×
        BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac ×
        OutgoingTripleRatchet (List (BitVec 8)) × List (BitVec 8) × List (BitVec 8) × Nat × Nat =>
      let ⟨saOpt, ao, lap, rap, _, sr, sfp, ptp, np, dqp, dqt, otr, pt, tape, pa, sa⟩ := p
      otrEncryptCoinsSpec pl F K sops.otrPqrValid sops.spqrSendTerminates m.Heap m.Block
        sr sfp ptp lap rap np dqp dqt otr pt ao saOpt tape pa sa
        (sops.otrPhys pt.length) (sops.otrSlots pt.length) sops.otrStack
        sops.otrEncryptEval sops.otrSendPre)
    _ _ ?_ hcc7
    (fun _ => by dsimp only [otrEncryptCoinsSpec, encMaxCalleeStack]; omega)
    (fun p rb => by
      rcases p with ⟨saOpt, ao, lap, rap, _, sr, sfp, ptp, np, dqp, dqt, otr, pt, tape, pa, sa⟩
      dsimp only [gprPre, regsOfGpr, aapcs64GprVals, otrEncryptCoinsSpec]; exact Entails.rfl)
    (fun p _ _ => by
      rcases p with ⟨saOpt, ao, lap, rap, _, sr, sfp, ptp, np, dqp, dqt, otr, pt, tape, pa, sa⟩
      dsimp only [gprPost0, regsOfGpr, aapcs64GprVals, otrEncryptCoinsSpec]; exact Entails.rfl)
    (fun p => by
      rcases p with ⟨saOpt, ao, lap, rap, haddr, sr, sfp, ptp, np, dqp, dqt, otr, pt, tape, pa, sa⟩
      change AbiCallOk onExit (encSymAddr pl 8) _ _
      rw [encSymAddr, encTargetRef, LinkPlacement.resolveTarget_atom_zero]
      exact hs.otr_encrypt_coins_ok sr sfp ptp lap rap np dqp dqt otr pt ao saOpt tape pa sa haddr.down)
  refine arm64ExtSoundAtSp_withCallFam_sret (nArgs := 1)
    (abiSpec := fun p : BitVec 64 × BitVec 64 × Dfrac × ProtoSessionData =>
      sessionStateUnackItemsSpec m.Block pops.unackEval p.1 p.2.1 p.2.2.1 p.2.2.2 pops.callStack)
    _ _ ?_ hcc6
    (fun _ => by dsimp only [sessionStateUnackItemsSpec, encMaxCalleeStack]; omega)
    (fun _ rb => by dsimp only [sretPre, regsOfGpr, aapcs64GprVals, sessionStateUnackItemsSpec]; exact Entails.rfl)
    (fun _ _ _ => by dsimp only [sretPost, regsOfGpr, aapcs64GprVals, sessionStateUnackItemsSpec]; exact Entails.rfl)
    (fun p => by
      change AbiCallOk onExit (encSymAddr pl 7) _ _
      rw [encSymAddr, encTargetRef, LinkPlacement.resolveTarget_sym_zero]
      exact hproto.session_state_unack_items_ok p.1 p.2.1 p.2.2.1 p.2.2.2)
  refine arm64ExtSoundAtSp_withCallFam_sret (nArgs := 1)
    (abiSpec := fun p : BitVec 64 × BitVec 64 × Dfrac × ProtoSessionData =>
      sessionStateRemoteIkSpec m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 pops.callStack)
    _ _ ?_ hcc6
    (fun _ => by dsimp only [sessionStateRemoteIkSpec, encMaxCalleeStack]; omega)
    (fun _ rb => by dsimp only [sretPre, regsOfGpr, aapcs64GprVals, sessionStateRemoteIkSpec]; exact Entails.rfl)
    (fun _ _ _ => by dsimp only [sretPost, regsOfGpr, aapcs64GprVals, sessionStateRemoteIkSpec]; exact Entails.rfl)
    (fun p => by
      change AbiCallOk onExit (encSymAddr pl 6) _ _
      rw [encSymAddr, encTargetRef, LinkPlacement.resolveTarget_sym_zero]
      exact hproto.session_state_remote_ik_ok p.1 p.2.1 p.2.2.1 p.2.2.2)
  refine arm64ExtSoundAtSp_withCallFam_sret (nArgs := 1)
    (abiSpec := fun p : BitVec 64 × BitVec 64 × ProtoSessionData × Nat × Nat =>
      otrFromSessionStateSpec m.Heap m.Block pops.otrExtract pops.otrSessionAfter
        p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 pops.callPhys pops.callSlots pops.callStack)
    _ _ ?_ hcc6
    (fun _ => by dsimp only [otrFromSessionStateSpec, encMaxCalleeStack]; omega)
    (fun _ rb => by dsimp only [sretPre, regsOfGpr, aapcs64GprVals, otrFromSessionStateSpec]; exact Entails.rfl)
    (fun _ _ _ => by dsimp only [sretPost, regsOfGpr, aapcs64GprVals, otrFromSessionStateSpec]; exact Entails.rfl)
    (fun p => by
      change AbiCallOk onExit (encSymAddr pl 5) _ _
      rw [encSymAddr, encTargetRef, LinkPlacement.resolveTarget_sym_zero]
      exact hproto.otr_from_session_ok p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  refine arm64ExtSoundAtSp_withCallFam_sret (nArgs := 1)
    (abiSpec := fun p : BitVec 64 × BitVec 64 × Dfrac × List (BitVec 8) × Nat × Nat =>
      stringCloneVecSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 m.mallocStackNeed)
    _ _ ?_ hcc6
    (fun _ => by dsimp only [stringCloneVecSpec, encMaxCalleeStack]; omega)
    (fun _ rb => by dsimp only [sretPre, regsOfGpr, aapcs64GprVals, stringCloneVecSpec]; exact Entails.rfl)
    (fun _ _ _ => by dsimp only [sretPost, regsOfGpr, aapcs64GprVals, stringCloneVecSpec]; exact Entails.rfl)
    (fun p => by
      change AbiCallOk onExit (encSymAddr pl 3) _ _
      rw [encSymAddr, encTargetRef, LinkPlacement.resolveTarget_sym_zero]
      exact string_clone_vec_ok m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 hs.runtime hs.runtimeCtx hm)
  refine arm64ExtSoundAtSp_withCallFam_gpr (nArgs := 3) (nRets := 1)
    (abiSpec := fun p : Dfrac × List (BitVec 8) => memcpyUninitSpec p.1 p.2)
    _ _ ?_ hcc5
    (fun _ => by dsimp only [memcpyUninitSpec, encMaxCalleeStack]; omega)
    (fun _ rb => by dsimp only [gprPre, regsOfGpr, aapcs64GprVals, memcpyUninitSpec]; exact Entails.rfl)
    (fun _ _ _ => by dsimp only [gprPost1, regsOfGpr, aapcs64GprVals, memcpyUninitSpec]; exact Entails.rfl)
    (fun p => by
      change AbiCallOk onExit (encSymAddr pl 2) _ _
      rw [encSymAddr, encTargetRef, LinkPlacement.resolveTarget_sym_zero]
      exact memcpy_in_hrm p.1 p.2 hpl hctx)
  refine arm64ExtSoundAtSp_withCallFam_gpr (nArgs := 3) (nRets := 0)
    (abiSpec := fun p : BitVec 64 × Nat × Nat × Nat =>
      freeBlockNoRefundSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 m.freeStackNeed)
    _ _ h1 hcc4
    (fun _ => by dsimp only [freeBlockNoRefundSpec, encMaxCalleeStack]; omega)
    (fun _ rb => by dsimp only [gprPre, regsOfGpr, aapcs64GprVals, freeBlockNoRefundSpec]; exact Entails.rfl)
    (fun _ _ _ => by dsimp only [gprPost0, regsOfGpr, aapcs64GprVals, freeBlockNoRefundSpec]; exact Entails.rfl)
    (fun p => by
      change AbiCallOk onExit (encSymAddr pl 1) _ _
      rw [encSymAddr, encTargetRef, LinkPlacement.resolveTarget_sym_zero]
      exact dealloc_no_refund_in_hrm_ctx m p.1 p.2.1 p.2.2.1 p.2.2.2 hpl hs.runtimeCtx hm)

end LibsignalBinary.Proofs.Cli.RatchetEncrypt5
