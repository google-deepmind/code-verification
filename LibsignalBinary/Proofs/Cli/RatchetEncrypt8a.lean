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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt6a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt4
import LibsignalBinary.Proofs.Cli.RatchetEncrypt5a
import LibsignalBinary.Proofs.Cli.RatchetEncrypt6b
import LibsignalBinary.Proofs.Cli.RatchetEncrypt6
import LibsignalBinary.Proofs.Cli.RatchetEncrypt7
import GeneratedLean.CliAtoms

/-!
# `libsignal_cli_ratchet::encrypt` `unack` Dispatch & `remote_identity_key` (`Cli.RatchetEncrypt8a`)

Proves `ratchetEncFullDom`, byte/word splitters (`split_ptsTo_48_q3`, `split_ptsTo_192_otr`),
`encrypt_unack_dispatch_348` (`+0x348..exit`), and `encrypt_remote_ik_from_2cc` (`+0x2cc..+0x348`)
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetEncrypt8a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (CalleeSavedPreserved Dfrac Entails MachineRegs Qp Reaches SepPersistent SepProp StackBelow emp emp_sepConj fdCredit fsEntries ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToUninit ptsToUninit_add ptsTo_append regsOwn sepConj sepConj_assoc sepConj_emp sepConj_mono_right sepImp_intro sepImp_mp)
open Carbon.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (IdentityKey OutgoingTripleRatchet PublicKey ShaCompress)
open CryptoGames.LibsignalSessionApi (KyberPayload)
open CryptoVerification.LibsignalTripleRatchetRepr (UuidParser addrBytes serviceIdParse uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (MlKem sendPanicsB spqrDeps spqrHkdfWith spqrV1)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Protocol.DefsLayout (IdentityKeyAt OutgoingTripleRatchetOwn ProtoSessionData PublicKeyAt RustVecVecU8Own SessionStructureOwn SignalProtocolErrorAnyOwn speTagBaseWord)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CiphertextMessageVal CliAddressOwn DirOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (PksmNewBounded)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (sessionStateRemoteIkSpec_frameX16 sessionStateRemoteIkSpec_frameX30 sessionStateUnackItemsSpec_frameX16 sessionStateUnackItemsSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (applyOtrProto)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (RemoteIkResultOwn decodeIdentityKey serializeProtocolAddresses)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (DirValidRead evalLoadSession evalPeerIdentity identitiesDirBytes)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr CliStoresSpqrOps coinsTapePad otrEncryptPure)
open LibsignalBinary.Proofs.Cli.RatchetDefs (ctx_encrypt_code encryptAtom ratchetEncDom ratchetEncFinish)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq ptsToU64_pair_eq pure_eq_emp simdCsEq_step simdCsEq_v8_15)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (SavedRegs96 reaches_materialize_uninit split_ptsTo_word128 split_ptsTo_word64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8 spe_copy_tag_own)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (EncryptLocals EncryptPollSlots OptOtrSlotOwn encrypt_cleanup_err reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt4 (simdCsEq_trans_cs)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt5a (split_sessionStructure_localReg)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt5 (EncryptExitPost)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt6a (EncryptEvalHwand add_2592000_pos encrypt_unack_none_branch reaches_forget_u32 ratchetEncFromUnack split_ptsTo_word32)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt6b (add_off encrypt_unack_some_none_branch otrSessionAfter_props)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt6 (encrypt_prekey_prep_to_8cc)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt7 (bs40_pad_words encrypt_prekey_from_8cc split_ptsTo_word16)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom)
attribute [local irreducible] CliHwStorageInv

attribute [local simp]
  sessionStateRemoteIkSpec_frameX16 sessionStateRemoteIkSpec_frameX30
  sessionStateUnackItemsSpec_frameX16 sessionStateUnackItemsSpec_frameX30

/-! ## 0. Domain Refinement & Byte/Word Splitters -/

/-- Full domain predicate for `libsignal_cli_ratchet::encrypt`: `ratchetEncDom` plus the `SPQR`
non-silent-`Err` alignment when `senderChainKey.index == u32::MAX`. -/
@[expose] def ratchetEncFullDom
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (ptext : List (BitVec 8))
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8)) : Prop :=
  ratchetEncDom F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape ∧
  ∀ prev sd otr,
    evalLoadSession sops.sessDec entries chSess rName rDev = some (some (prev, some sd)) →
    pops.otrExtract sd = .ok otr →
    sops.otrPqrValid otr.pqrState ∧
    (otr.senderChainKey.index = BitVec.allOnes 32 →
      sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨
        ((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true)

private theorem serializeProtocolAddresses_len_le_64 (u : UuidParser)
    (sN : List (BitVec 8)) (sD : BitVec 32) (rN : List (BitVec 8)) (rD : BitVec 32)
    (a : List (BitVec 8))
    (h : serializeProtocolAddresses u sN sD rN rD = some a) : a.length ≤ 64 := by
  unfold serializeProtocolAddresses at h
  cases hs : serviceIdParse u sN
  · rw [hs] at h; cases h
  · rename_i s; cases hr : serviceIdParse u rN
    · rw [hs, hr] at h; cases h
    · rename_i r; rw [hs, hr] at h; injection h with ha; subst ha; simp [addrBytes]

private theorem ratchetEncFinish_isPanic_false (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (rName : List (BitVec 8)) (rDev : BitVec 8)
    (c1 c2 c3 : DirChanges) (prev : List (List (BitVec 8))) (sd : ProtoSessionData)
    (cm : CiphertextMessageVal) (ik : IdentityKey) (otr' : OutgoingTripleRatchet (List (BitVec 8))) :
    (ratchetEncFinish sops entries rName rDev c1 c2 c3 prev sd cm ik otr').isPanic = false := by
  dsimp only [ratchetEncFinish]
  cases evalPeerIdentity entries c2 rName with
  | none => rfl
  | some p =>
    cases p <;> dsimp only <;> split <;> try rfl
    all_goals (cases sops.sessEnc prev (some _) <;> rfl)

private theorem isPanic_unack_some_none (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (ptext : List (BitVec 8))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (c1 c2 c3 : DirChanges) (tape : List (BitVec 8))
    (sd : ProtoSessionData) (otr : OutgoingTripleRatchet (List (BitVec 8))) (ik : IdentityKey)
    (hun : pops.unackEval sd = some none) :
    (ratchetEncFromUnack F K pops sops entries ptext rName rDev lName lDev c1 c2 c3 tape sd otr ik).isPanic =
      (otr.senderChainKey.index == BitVec.allOnes 32 ||
        sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)) := by
  dsimp only [ratchetEncFromUnack]; rw [hun]; dsimp only
  split
  · rename_i h; rw [h]; rfl
  · rename_i h; rw [Bool.eq_false_iff.mpr h]
    cases otrEncryptPure F K otr ptext none (coinsTapePad tape) with
    | error _ => rfl
    | ok v => exact ratchetEncFinish_isPanic_false _ _ _ _ _ _ _ _ _ _ _ v.2

private theorem isPanic_unack_prekey (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (ptext : List (BitVec 8))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (c1 c2 c3 : DirChanges) (tape : List (BitVec 8))
    (sd : ProtoSessionData) (otr : OutgoingTripleRatchet (List (BitVec 8))) (ik : IdentityKey)
    {opkId kpkId : Option (BitVec 32)} {tvSec : BitVec 64} {tvNsec : BitVec 32}
    {bk : PublicKey} {kyberCtOpt : Option (List (BitVec 8))} {spkId : BitVec 32}
    (hun : pops.unackEval sd = some (some (opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId)))
    (hslt : (tvSec + 2592000#64).slt 0#64 = false) :
    (ratchetEncFromUnack F K pops sops entries ptext rName rDev lName lDev c1 c2 c3 tape sd otr ik).isPanic =
      (otr.senderChainKey.index == BitVec.allOnes 32 ||
        sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)) := by
  dsimp only [ratchetEncFromUnack]; rw [hun]; dsimp only; rw [hslt]; simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h; rw [h]; rfl
  · rename_i h; rw [Bool.eq_false_iff.mpr h]
    cases otrEncryptPure F K otr ptext _ (coinsTapePad tape) with
    | error _ => rfl
    | ok v =>
      rcases v with ⟨sm, otr'⟩; dsimp only
      cases pops.pksmBuild otr'.sessionVersion sd.localRegistrationId opkId spkId _ bk otr'.localIdentityKey sm with
      | error _ => rfl
      | ok pm => exact ratchetEncFinish_isPanic_false _ _ _ _ _ _ _ _ _ _ _ otr'

private theorem split_idKey32_rik (p : BitVec 64) (ik : IdentityKey) :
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
    split_ptsTo_word16 (((((p + 4#64) + 2#64) + 8#64) + 8#64) + 8#64) (n := 0) (by simp [hl])]
  have hnil : ((((((bs.drop 4).drop 2).drop 8).drop 8).drop 8).drop 2) = [] := by
    apply List.eq_nil_of_length_eq_zero; simp [hl]
  rw [hnil, Carbon.ptsTo_nil, sepConj_emp]; simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

theorem split_ptsTo_48_q3 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 48) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
       ptsToU128 (p + 0x10#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗
       ptsToU128 (p + 0x20#64) .full (word128OfBytesLE (bs.drop 32) 0)) := by
  rw [split_ptsTo_word128 p (n := 32) hl, split_ptsTo_word128 (p + 16#64) (n := 16) (by simp [hl]),
    split_ptsTo_word128 ((p + 16#64) + 16#64) (n := 0) (by simp [hl])]
  have hnil : (((bs.drop 16).drop 16).drop 16) = [] := by apply List.eq_nil_of_length_eq_zero; simp [hl]
  rw [hnil, Carbon.ptsTo_nil, sepConj_emp]; simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

theorem split_ptsTo_192_otr (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 192) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
       ptsToU64 (p + 0x10#64) .full (word64OfBytesLE (bs.drop 0x10) 0) ∗
       ptsToU128 (p + 0x18#64) .full (word128OfBytesLE (bs.drop 0x18) 0) ∗
       ptsToU64 (p + 0x28#64) .full (word64OfBytesLE (bs.drop 0x28) 0) ∗
       ptsToU128 (p + 0x30#64) .full (word128OfBytesLE (bs.drop 0x30) 0) ∗
       ptsToU128 (p + 0x40#64) .full (word128OfBytesLE (bs.drop 0x40) 0) ∗
       ptsToU128 (p + 0x50#64) .full (word128OfBytesLE (bs.drop 0x50) 0) ∗
       ptsToU128 (p + 0x60#64) .full (word128OfBytesLE (bs.drop 0x60) 0) ∗
       ptsToU128 (p + 0x70#64) .full (word128OfBytesLE (bs.drop 0x70) 0) ∗
       ptsToU128 (p + 0x80#64) .full (word128OfBytesLE (bs.drop 0x80) 0) ∗
       ptsToU128 (p + 0x90#64) .full (word128OfBytesLE (bs.drop 0x90) 0) ∗
       ptsToU128 (p + 0xa0#64) .full (word128OfBytesLE (bs.drop 0xa0) 0) ∗
       ptsToU128 (p + 0xb0#64) .full (word128OfBytesLE (bs.drop 0xb0) 0)) := by
  have hbs : bs = bs.take 48 ++ bs.drop 48 := (List.take_append_drop 48 bs).symm
  have happ := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 48) (bs2 := bs.drop 48) (by simp [hl])
  rw [← hbs, show BitVec.ofNat 64 (bs.take 48).length = 0x30#64 by simp [hl]] at happ
  rw [happ, split_ptsTo_word128 p (n := 32) (by simp [hl]),
    split_ptsTo_word64 (p + 16#64) (n := 24) (by simp [hl]),
    split_ptsTo_word128 ((p + 16#64) + 8#64) (n := 8) (by simp [hl]),
    split_ptsTo_word64 (((p + 16#64) + 8#64) + 16#64) (n := 0) (by simp [hl])]
  have hn0 : ((((bs.take 48).drop 16).drop 8).drop 16).drop 8 = [] := by apply List.eq_nil_of_length_eq_zero; simp
  rw [hn0, Carbon.ptsTo_nil, sepConj_emp]
  rw [split_ptsTo_word128 (p + 0x30#64) (n := 128) (by simp [hl]),
    split_ptsTo_word128 ((p + 0x30#64) + 16#64) (n := 112) (by simp [hl]),
    split_ptsTo_word128 (((p + 0x30#64) + 16#64) + 16#64) (n := 96) (by simp [hl]),
    split_ptsTo_word128 ((((p + 0x30#64) + 16#64) + 16#64) + 16#64) (n := 80) (by simp [hl]),
    split_ptsTo_word128 (((((p + 0x30#64) + 16#64) + 16#64) + 16#64) + 16#64) (n := 64) (by simp [hl]),
    split_ptsTo_word128 ((((((p + 0x30#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (n := 48) (by simp [hl]),
    split_ptsTo_word128 (((((((p + 0x30#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (n := 32) (by simp [hl]),
    split_ptsTo_word128 ((((((((p + 0x30#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (n := 16) (by simp [hl]),
    split_ptsTo_word128 (((((((((p + 0x30#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (n := 0) (by simp [hl])]
  have hn1 : ((((((((((bs.drop 48).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) = [] := by
    apply List.eq_nil_of_length_eq_zero; simp [hl]
  rw [hn1, Carbon.ptsTo_nil, sepConj_emp]
  have ht0 : word128OfBytesLE (bs.take 48) 0 = word128OfBytesLE bs 0 := by
    have h1 := Carbon.Pure.leBytes128_word128OfBytesLE (xs := bs.take 48) (off := 0) (by simp [hl])
    have h2 := Carbon.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by simp [hl])
    have hrhs : List.take 16 (List.drop 0 (bs.take 48)) = List.take 16 (List.drop 0 bs) := by
      rw [List.drop_zero, List.drop_zero, List.take_take]; rfl
    simpa only [Carbon.Pure.word128OfBytesLE_leBytes128] using congrArg (fun x => word128OfBytesLE x 0) (h1.trans (hrhs.trans h2.symm))
  have ht16 : word64OfBytesLE ((bs.take 48).drop 16) 0 = word64OfBytesLE (bs.drop 16) 0 := by
    have h1 := Carbon.Pure.leBytes64_word64OfBytesLE (xs := (bs.take 48).drop 16) (off := 0) (by simp [hl])
    have h2 := Carbon.Pure.leBytes64_word64OfBytesLE (xs := bs.drop 16) (off := 0) (by simp [hl])
    have hrhs : List.take 8 (List.drop 0 ((bs.take 48).drop 16)) = List.take 8 (List.drop 0 (bs.drop 16)) := by
      rw [List.drop_zero, List.drop_zero, List.drop_take, List.take_take]; rfl
    simpa only [Carbon.Pure.word64OfBytesLE_leBytes64] using congrArg (fun x => word64OfBytesLE x 0) (h1.trans (hrhs.trans h2.symm))
  have ht24 : word128OfBytesLE (((bs.take 48).drop 16).drop 8) 0 = word128OfBytesLE (bs.drop 24) 0 := by
    simp only [List.drop_drop]
    have h1 := Carbon.Pure.leBytes128_word128OfBytesLE (xs := (bs.take 48).drop 24) (off := 0) (by simp [hl])
    have h2 := Carbon.Pure.leBytes128_word128OfBytesLE (xs := bs.drop 24) (off := 0) (by simp [hl])
    have hrhs : List.take 16 (List.drop 0 ((bs.take 48).drop 24)) = List.take 16 (List.drop 0 (bs.drop 24)) := by
      rw [List.drop_zero, List.drop_zero, List.drop_take, List.take_take]; rfl
    simpa only [Carbon.Pure.word128OfBytesLE_leBytes128] using congrArg (fun x => word128OfBytesLE x 0) (h1.trans (hrhs.trans h2.symm))
  have ht40 : word64OfBytesLE ((((bs.take 48).drop 16).drop 8).drop 16) 0 = word64OfBytesLE (bs.drop 40) 0 := by
    simp only [List.drop_drop]
    have h1 := Carbon.Pure.leBytes64_word64OfBytesLE (xs := (bs.take 48).drop 40) (off := 0) (by simp [hl])
    have h2 := Carbon.Pure.leBytes64_word64OfBytesLE (xs := bs.drop 40) (off := 0) (by simp [hl])
    have hrhs : List.take 8 (List.drop 0 ((bs.take 48).drop 40)) = List.take 8 (List.drop 0 (bs.drop 40)) := by
      rw [List.drop_zero, List.drop_zero, List.drop_take, List.take_take]; rfl
    simpa only [Carbon.Pure.word64OfBytesLE_leBytes64] using congrArg (fun x => word64OfBytesLE x 0) (h1.trans (hrhs.trans h2.symm))
  rw [ht0, ht16, ht24, ht40]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

/-! ## 1. `unacknowledged_pre_key_message_items` Dispatch (`+0x348..exit`) -/

set_option maxHeartbeats 400000 in
private theorem encrypt_unack_dispatch_348 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa paOrig saOrig : Nat}
    {sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr futPtr0 futVt0 wakerVt : BitVec 64}
    {dqPt dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {ptext rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges} {tape : List (BitVec 8)}
    {sd : ProtoSessionData} {otr : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack + sops.otrStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hloc_ne : localPtr ≠ 0#64) (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64)
    (hpt_lt : ptext.length < 2 ^ 30) (hpqr_le : otr.pqrState.length ≤ 300000)
    (hrName_le : rName.length ≤ 8180) (hlName_le : lName.length ≤ 8180)
    (hval_id : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hppk_ts : ∀ p, sd.pendingPreKey = some p → p.timestamp.toNat < 2 ^ 63)
    (hotr_post : ∀ serAddrs sm otr',
      otrEncryptPure F K otr ptext serAddrs (coinsTapePad tape) = .ok (sm, otr') →
      sops.sessSerBounded [] (some (applyOtrProto otr' sd)) ∧
      ∀ opkId kpkId tvSec tvNsec bk kyberCtOpt spkId,
        pops.unackEval sd = some (some (opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId)) →
        (∀ a, serAddrs = some a → a.length ≤ 64) →
        PksmNewBounded (match kpkId, kyberCtOpt with | some id, some bs => some ⟨id, bs⟩ | _, _ => none) sm)
    (hpan_dom : sops.otrPqrValid otr.pqrState ∧ (otr.senderChainKey.index = BitVec.allOnes 32 →
      sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨
      ((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true))
    (hunack_dom : ∀ opkId kpkId tvSec tvNsec bk kyberCtOpt spkId,
      pops.unackEval sd = some (some (opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId)) →
      0 ≤ tvSec.toInt ∧ tvSec.toInt + 2592000 < 2 ^ 63 ∧ tvNsec.toNat < 1000000000 ∧ (∀ bs, kyberCtOpt = some bs → bs.length ≤ 65536))
    (hpa : 6630000 + pops.callPhys + sops.sessPollPhys + 2 * sops.pollPhys + sops.otrPhys ptext.length ≤ pa)
    (hsa : 384 + pops.callSlots + sops.sessPollSlots + 2 * sops.pollSlots + sops.otrSlots ptext.length ≤ sa)
    (hpa_orig : paOrig ≤ pa - (6630000 + pops.callPhys + sops.sessPollPhys + 2 * sops.pollPhys + sops.otrPhys ptext.length))
    (hsa_orig : saOrig ≤ sa - (384 + pops.callSlots + sops.sessPollSlots + 2 * sops.pollSlots + sops.otrSlots ptext.length))
    (hsp : rb.sp = rb0.sp - 3040#64) (hx0 : rb.x0 = (rb0.sp - 3040#64) + 0x128#64) (hx8 : rb.x8 = (rb0.sp - 3040#64) + 0x580#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64) (hx22 : rb.x22 = (rb0.sp - 3040#64) + 0x8b8#64)
    (hx23 : rb.x23 = (rb0.sp - 3040#64) + 0x58#64) (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64)
    (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx27 : rb.x27 = (rb0.sp - 3040#64) + 0xc0#64)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : (ratchetEncFromUnack F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd otr remoteIk).isPanic = false →
      EncryptEvalHwand m paOrig saOrig sretPtr ptPtr remotePtr localPtr sessPtr idPtr dqPt dqR dqL dqFs dqTape entries ptext rName lName rDev lDev Frame Out
      (ratchetEncFromUnack F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd otr remoteIk)) :
    let spF := rb0.sp - 3040#64
    let ev := ratchetEncFromUnack F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd otr remoteIk
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x348#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x50 ∗
        ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗ EncryptLocals pl spF ptPtr (BitVec.ofNat 64 ptext.length) remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗ SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗
        ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗ OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr ∗
        IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗ ptsToUninit (spF + 0x370#64) 248 ∗
        EncryptPollSlots spF 1#8 futPtr0 futVt0 wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗
        ptsToUninit (spF + 0x578#64) 8 ∗ ptsToUninit (spF + 0x580#64) 0x600 ∗
        SavedRegs96 (spF + 0xb80#64) rb0 ∗ ptsTo ptPtr dqPt ptext ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ CoinsState pl dqTape nextPtr tape ∗
        CliHwStorageInv pl ∗ fdCredit 1 ∗ m.Heap pa sa ∗ (if ev.isPanic then abortPre else fsEntries dqFs entries) ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hven := hpl.no_veneers encryptAtom.id 0x348
  have _ := hcode; have _ := hven; have _ := hlName_le; intro spF ev
  have ⟨hreg_eq, hunack_eq, hppk_eq⟩ := otrSessionAfter_props hproto sd
  have hppk_ts' : ∀ p, (pops.otrSessionAfter sd).pendingPreKey = some p → p.timestamp.toNat < 2 ^ 63 := hppk_eq ▸ hppk_ts
  have hs580_al : ((rb0.sp - 3040#64) + 0x580#64).toNat % 8 = 0 := by clear * - hsp0 hf_le; bv_omega
  have _ := hppk_ts'; have _ := hs580_al
  have h580_sp : ptsToUninit (spF + 0x580#64) 0x600 = (ptsToUninit (spF + 0x580#64) 0x58 ∗ ptsToUninit (spF + 0x5d8#64) 0x5a8) := by
    rw [ptsToUninit_add (m := 0x58) (n := 0x5a8) (by decide), add_off spF 0x580#64 0x58#64 0x5d8#64]
  refine reaches_apply_sub (Entails.of_eq h580_sp) (by sep_frame; exact Entails.rfl) ?_
  have hr : rb = { rb with
      sp := spF, x0 := spF + 0x128#64, x8 := spF + 0x580#64, x19 := sretPtr, x20 := spF + 0x58#64,
      x22 := spF + 0x8b8#64, x23 := spF + 0x58#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x27 := spF + 0xc0#64, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 } := by
    cases rb; dsimp only at hsp hx0 hx8 hx19 hx20 hx22 hx23 hx25 hx26 hx27 hx28 hx29 ⊢
    rw [hsp, hx0, hx8, hx19, hx20, hx22, hx23, hx25, hx26, hx27, hx28, hx29]
  rw [hr]
  cases hun : pops.unackEval sd with
  | none =>
    have hev_p : ev.isPanic = false := by dsimp only [ev, ratchetEncFromUnack]; rw [hun]; rfl
    have hwand := hwand hev_p
    dsimp only [ratchetEncFromUnack] at hwand; rw [hun] at hwand; dsimp only [EncryptEvalHwand] at hwand
    rw [hev_p]; simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [spF]
    sym_call (hproto.session_state_unack_items_ok ((rb0.sp - 3040#64) + 0x580#64) ((rb0.sp - 3040#64) + 0x128#64) .full (pops.otrSessionAfter sd))
    have hcs := ‹CalleeSavedPreserved _ _›; sym_bind_regs r34c
    rw [hunack_eq, hun]; dsimp only
    exact Reaches.mono_pre (by sep_frame)
      (encrypt_unack_none_branch (rb0 := rb0) (rb := r34c) (rem := rem) (pa := pa) (sa := sa)
        (ptPtr := ptPtr) (ptLen := BitVec.ofNat 64 ptext.length) (remotePtr := remotePtr) (localPtr := localPtr)
        (sessPtr := sessPtr) (idPtr := idPtr) (futPtr0 := futPtr0) (futVt0 := futVt0) (wakerVt := wakerVt)
        (sdCur := pops.otrSessionAfter sd) (otr := otr) (remoteIk := remoteIk)
        (Frame := ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
          DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ CoinsState pl dqTape nextPtr tape ∗
          CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ Frame)
        hpl hctx hs.runtimeCtx hm hsp0 hf_le (by omega) hsret_al hsret_248 rfl rfl rfl rfl
        (by dsimp only [SimdCsEq, r34c]; exact simdCsEq_trans_cs hsimd hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (Entails.trans (by sep_perm) (hwand pa sa chIdOwn chIdPeers chSess nextPtr tape (by omega) (by omega))))
  | some opt =>
    cases opt with
    | none =>
      have hev_p := isPanic_unack_some_none F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd otr remoteIk hun
      have hwand' : (otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)) = false →
          EncryptEvalHwand m paOrig saOrig sretPtr ptPtr remotePtr localPtr sessPtr idPtr dqPt dqR dqL dqFs dqTape entries ptext rName lName rDev lDev Frame Out
          (if otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) then .panic
           else match otrEncryptPure F K otr ptext none (coinsTapePad tape) with | .error _ => .err | .ok (sm, otr') => ratchetEncFinish sops entries rName rDev chIdOwn chIdPeers chSess [] sd (.signal sm none) remoteIk otr') := by
        intro hp; have hw := hwand (hev_p.trans hp); dsimp only [ratchetEncFromUnack] at hw; rw [hun] at hw; exact hw
      dsimp only [ev]; rw [hev_p]
      dsimp only [spF]
      sym_call (hproto.session_state_unack_items_ok ((rb0.sp - 3040#64) + 0x580#64) ((rb0.sp - 3040#64) + 0x128#64) .full (pops.otrSessionAfter sd))
      have hcs := ‹CalleeSavedPreserved _ _›; sym_bind_regs r34c
      rw [hunack_eq, hun]; dsimp only
      exact Reaches.mono_pre (by sep_frame)
        (encrypt_unack_some_none_branch (rb0 := rb0) (rb := r34c) (rem := rem) (pa := pa) (sa := sa) (paOrig := paOrig) (saOrig := saOrig)
          (sretPtr := sretPtr) (ptPtr := ptPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
          (nextPtr := nextPtr) (futPtr0 := futPtr0) (futVt0 := futVt0) (wakerVt := wakerVt)
          (sd := sd) (otr := otr) (remoteIk := remoteIk) (Frame := Frame)
          hpl hctx hm hproto hs hsp0 hf_le (by omega) hsret_al hsret_248 hrem_ne hrem_al hid_80 hpt_lt hpqr_le hrName_le
          hval_id hch_peers hch_sess (fun sm otr' h => (hotr_post none sm otr' h).1) hpan_dom (by omega) (by omega) (by omega) (by omega)
          rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by dsimp only [SimdCsEq, r34c]; exact simdCsEq_trans_cs hsimd hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hwand')
    | some items =>
      rcases items with ⟨opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId⟩
      obtain ⟨htv0, htv_lt, htv_ns, hct_le⟩ := hunack_dom opkId kpkId tvSec tvNsec bk kyberCtOpt spkId hun
      have hslt := (add_2592000_pos htv0 htv_lt).1
      have hev_p := isPanic_unack_prekey F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd otr remoteIk hun hslt
      dsimp only [ev]; rw [hev_p]
      have hwand_raw : (otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)) = false →
          EncryptEvalHwand m paOrig saOrig sretPtr ptPtr remotePtr localPtr sessPtr idPtr dqPt dqR dqL dqFs dqTape entries ptext rName lName rDev lDev Frame Out
          (ratchetEncFromUnack F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd otr remoteIk) :=
        fun hp => hwand (hev_p.trans hp)
      refine reaches_apply_sub (split_sessionStructure_localReg m.Block (spF + 0x128#64) (pops.otrSessionAfter sd))
        (by sep_frame; exact Entails.rfl) ?_
      rw [hreg_eq, add_off spF 0x128#64 0x154#64 0x27c#64]
      dsimp only [spF]
      sym_call (hproto.session_state_unack_items_ok ((rb0.sp - 3040#64) + 0x580#64) ((rb0.sp - 3040#64) + 0x128#64) (.own Qp.half) (pops.otrSessionAfter sd))
      have hcs := ‹CalleeSavedPreserved _ _›; sym_bind_regs r34c
      rw [hunack_eq, hun]
      let p0 := rb0.sp - 3040#64
      have hsimd_c : SimdCsEq rb0 r34c := by dsimp only [SimdCsEq, r34c]; exact simdCsEq_trans_cs hsimd hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      cases kyberCtOpt with
      | none =>
        dsimp only
        have hct_n : SessionStructureOwn m.Block (p0 + 0x128#64) (.own Qp.half) (pops.otrSessionAfter sd) ⊢
            emp ∗ (emp -∗ SessionStructureOwn m.Block (p0 + 0x128#64) (.own Qp.half) (pops.otrSessionAfter sd)) :=
          Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_right _ (sepImp_intro (Entails.of_eq (sepConj_emp _))))
        refine reaches_apply_sub hct_n (by dsimp only [p0]; sep_frame; exact Entails.rfl) ?_
        refine Reaches.mono_pre (by dsimp only [p0]; sep_frame; exact Entails.rfl)
          (encrypt_prekey_prep_to_8cc (rb0 := rb0) (rb := r34c) (rem := rem) (pa := pa) (sa := sa)
            (sretPtr := sretPtr) (ptPtr := ptPtr) (ptLen := BitVec.ofNat 64 ptext.length) (remotePtr := remotePtr) (localPtr := localPtr)
            (sessPtr := sessPtr) (idPtr := idPtr) (futPtr0 := futPtr0) (futVt0 := futVt0) (wakerVt := wakerVt) (dqCt := .full)
            (sd := sd) (otr := otr) (remoteIk := remoteIk) (opkId := opkId) (kpkId := kpkId) (tvSec := tvSec) (tvNsec := tvNsec)
            (bk := bk) (kyberCtOpt := none) (ctSlice := none) (spkId := spkId) (SliceBorrow := emp)
            hpl hctx hm hproto hs hsp0 hf_le (by omega) htv0 htv_lt htv_ns hct_le ⟨rfl, rfl⟩ (by omega) (by omega)
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd_c ?_)
        intro rb8 wOpkId pa1 sa1 hpa1 hsa1 hwOpkId fsp fx19 fx20 fx22 fx24 fx25 fx26 fx27 fx28 fx29 fsimd spF2 kyberOpt2
        exact Reaches.mono_pre (by dsimp only [spF2, kyberOpt2]; cases kpkId <;> dsimp only <;> sep_frame)
          (encrypt_prekey_from_8cc (rb0 := rb0) (rb := rb8) (rem := rem) (pa1 := pa1) (sa1 := sa1) (paOrig := paOrig) (saOrig := saOrig)
            (nextPtr := nextPtr) (futPtr0 := futPtr0) (futVt0 := futVt0) (wakerVt := wakerVt) (sd := sd) (otr := otr) (remoteIk := remoteIk)
            (opkId := opkId) (spkId := spkId) (wOpkId := wOpkId) (kyberOpt := none) (bk := bk) (Frame := Frame)
            hpl hctx hm hproto hs hsp0 hf_le (by omega) hsret_al hsret_248 hrem_ne hrem_al hloc_ne hid_80 hpt_lt hpqr_le hrName_le
            hval_id hch_peers hch_sess
            (fun sm otr' h => by
              have ⟨hser, hpk⟩ := hotr_post _ sm otr' h
              refine ⟨?_, hser⟩; have hp := hpk opkId kpkId tvSec tvNsec bk none spkId hun (serializeProtocolAddresses_len_le_64 _ _ _ _ _)
              cases kpkId <;> exact hp)
            hwOpkId hpan_dom (by omega) (by omega) (by omega) (by omega)
            fsp fx19 fx20 fx22 fx24 fx25 fx26 fx28 fx29 fsimd
            fun hp => by
              have hw := hwand_raw hp; dsimp only [ratchetEncFromUnack] at hw; rw [hun] at hw; dsimp only at hw
              rw [hslt] at hw; simp only [Bool.false_eq_true, ↓reduceIte] at hw; rw [hp] at hw ⊢
              revert hw
              cases kpkId <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (
                cases otrEncryptPure F K otr ptext (serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32)) (coinsTapePad tape) with
                | error _ => exact id
                | ok pair =>
                  rcases pair with ⟨sm, otr'⟩; dsimp only
                  cases pops.pksmBuild otr'.sessionVersion sd.localRegistrationId opkId spkId _ bk otr'.localIdentityKey sm <;> exact id))
      | some ctBs =>
        dsimp only; sym_open_inv as ⟨ctPtr, dqCt, restore⟩
        have hct_s : restore ∗ ((ptsTo ctPtr dqCt ctBs ∗ restore) -∗ SessionStructureOwn m.Block (p0 + 0x128#64) (.own Qp.half) (pops.otrSessionAfter sd)) ⊢
            (ptsTo ctPtr dqCt ctBs -∗ SessionStructureOwn m.Block (p0 + 0x128#64) (.own Qp.half) (pops.otrSessionAfter sd)) :=
          sepImp_intro (Entails.trans (by sep_perm) (sepImp_mp (ptsTo ctPtr dqCt ctBs ∗ restore) _))
        refine reaches_apply_sub hct_s (by dsimp only [p0]; sep_frame; exact Entails.rfl) ?_
        refine Reaches.mono_pre (by dsimp only [p0]; sep_frame; exact Entails.rfl)
          (encrypt_prekey_prep_to_8cc (rb0 := rb0) (rb := r34c) (rem := rem) (pa := pa) (sa := sa)
            (sretPtr := sretPtr) (ptPtr := ptPtr) (ptLen := BitVec.ofNat 64 ptext.length) (remotePtr := remotePtr) (localPtr := localPtr)
            (sessPtr := sessPtr) (idPtr := idPtr) (futPtr0 := futPtr0) (futVt0 := futVt0) (wakerVt := wakerVt) (dqCt := dqCt)
            (sd := sd) (otr := otr) (remoteIk := remoteIk) (opkId := opkId) (kpkId := kpkId) (tvSec := tvSec) (tvNsec := tvNsec)
            (bk := bk) (kyberCtOpt := some ctBs) (ctSlice := some (ctPtr, ctBs)) (spkId := spkId) (SliceBorrow := ptsTo ctPtr dqCt ctBs)
            hpl hctx hm hproto hs hsp0 hf_le (by omega) htv0 htv_lt htv_ns hct_le ⟨ctPtr, rfl, rfl⟩ (by omega) (by omega)
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd_c ?_)
        intro rb8 wOpkId pa1 sa1 hpa1 hsa1 hwOpkId fsp fx19 fx20 fx22 fx24 fx25 fx26 fx27 fx28 fx29 fsimd spF2 kyberOpt2
        exact Reaches.mono_pre (by dsimp only [spF2, kyberOpt2]; cases kpkId <;> dsimp only <;> sep_frame)
          (encrypt_prekey_from_8cc (rb0 := rb0) (rb := rb8) (rem := rem) (pa1 := pa1) (sa1 := sa1) (paOrig := paOrig) (saOrig := saOrig)
            (nextPtr := nextPtr) (futPtr0 := futPtr0) (futVt0 := futVt0) (wakerVt := wakerVt) (sd := sd) (otr := otr) (remoteIk := remoteIk)
            (opkId := opkId) (spkId := spkId) (wOpkId := wOpkId)
            (kyberOpt := match kpkId with | some id => some ⟨id, ctBs⟩ | none => none) (bk := bk) (Frame := Frame)
            hpl hctx hm hproto hs hsp0 hf_le (by omega) hsret_al hsret_248 hrem_ne hrem_al hloc_ne hid_80 hpt_lt hpqr_le hrName_le
            hval_id hch_peers hch_sess
            (fun sm otr' h => by
              have ⟨hser, hpk⟩ := hotr_post _ sm otr' h
              refine ⟨?_, hser⟩; have hp := hpk opkId kpkId tvSec tvNsec bk (some ctBs) spkId hun (serializeProtocolAddresses_len_le_64 _ _ _ _ _)
              cases kpkId <;> exact hp)
            hwOpkId hpan_dom (by omega) (by omega) (by omega) (by omega)
            fsp fx19 fx20 fx22 fx24 fx25 fx26 fx28 fx29 fsimd
            fun hp => by
              have hw := hwand_raw hp; dsimp only [ratchetEncFromUnack] at hw; rw [hun] at hw; dsimp only at hw
              rw [hslt] at hw; simp only [Bool.false_eq_true, ↓reduceIte] at hw; rw [hp] at hw ⊢
              revert hw
              cases kpkId <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (
                cases otrEncryptPure F K otr ptext (serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32)) (coinsTapePad tape) with
                | error _ => exact id
                | ok pair =>
                  rcases pair with ⟨sm, otr'⟩; dsimp only
                  cases pops.pksmBuild otr'.sessionVersion sd.localRegistrationId opkId spkId _ bk otr'.localIdentityKey sm <;> exact id))

/-! ## 2. `remote_identity_key` Step (`+0x2cc..+0x348`) -/

set_option maxHeartbeats 400000 in
theorem encrypt_remote_ik_from_2cc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa paOrig saOrig : Nat}
    {sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr futPtr0 futVt0 wakerVt : BitVec 64}
    {dqPt dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {ptext rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges} {tape : List (BitVec 8)}
    {sd : ProtoSessionData} {otr : OutgoingTripleRatchet (List (BitVec 8))}
    {evTop : HrmEval (CiphertextMessageVal × DirChanges × DirChanges × DirChanges)}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack + sops.otrStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hloc_ne : localPtr ≠ 0#64) (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64)
    (hpt_lt : ptext.length < 2 ^ 30) (hpqr_le : otr.pqrState.length ≤ 300000)
    (hrName_le : rName.length ≤ 8180) (hlName_le : lName.length ≤ 8180)
    (hval_id : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hrik_lt : sd.remoteIdentityPublic.length < 2 ^ 63) (hrik_ne : ¬ sd.remoteIdentityPublic.isEmpty)
    (hppk_ts : ∀ p, sd.pendingPreKey = some p → p.timestamp.toNat < 2 ^ 63)
    (hotr_post : ∀ serAddrs sm otr',
      otrEncryptPure F K otr ptext serAddrs (coinsTapePad tape) = .ok (sm, otr') →
      sops.sessSerBounded [] (some (applyOtrProto otr' sd)) ∧
      ∀ opkId kpkId tvSec tvNsec bk kyberCtOpt spkId,
        pops.unackEval sd = some (some (opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId)) →
        (∀ a, serAddrs = some a → a.length ≤ 64) →
        PksmNewBounded (match kpkId, kyberCtOpt with | some id, some bs => some ⟨id, bs⟩ | _, _ => none) sm)
    (hpan_dom : sops.otrPqrValid otr.pqrState ∧ (otr.senderChainKey.index = BitVec.allOnes 32 →
      sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨
      ((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true))
    (hunack_dom : ∀ opkId kpkId tvSec tvNsec bk kyberCtOpt spkId,
      pops.unackEval sd = some (some (opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId)) →
      0 ≤ tvSec.toInt ∧ tvSec.toInt + 2592000 < 2 ^ 63 ∧ tvNsec.toNat < 1000000000 ∧ (∀ bs, kyberCtOpt = some bs → bs.length ≤ 65536))
    (hev_eq : evTop = match decodeIdentityKey sd.remoteIdentityPublic with
      | .error _ => .err
      | .ok remoteIk => ratchetEncFromUnack F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd otr remoteIk)
    (hpa : 6630000 + pops.callPhys + sops.sessPollPhys + 2 * sops.pollPhys + sops.otrPhys ptext.length ≤ pa)
    (hsa : 384 + pops.callSlots + sops.sessPollSlots + 2 * sops.pollSlots + sops.otrSlots ptext.length ≤ sa)
    (hpa_orig : paOrig ≤ pa - (6630000 + pops.callPhys + sops.sessPollPhys + 2 * sops.pollPhys + sops.otrPhys ptext.length))
    (hsa_orig : saOrig ≤ sa - (384 + pops.callSlots + sops.sessPollSlots + 2 * sops.pollSlots + sops.otrSlots ptext.length))
    (hsp : rb.sp = rb0.sp - 3040#64) (hx0 : rb.x0 = (rb0.sp - 3040#64) + 0x128#64) (hx8 : rb.x8 = (rb0.sp - 3040#64) + 0x580#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64) (hx22 : rb.x22 = (rb0.sp - 3040#64) + 0x8b8#64)
    (hx23 : rb.x23 = (rb0.sp - 3040#64) + 0x58#64) (hx24 : rb.x24 = (rb0.sp - 3040#64) + 0x58#64)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64)
    (hx27 : rb.x27 = (rb0.sp - 3040#64) + 0xc0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64)
    (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : evTop.isPanic = false → EncryptEvalHwand m paOrig saOrig sretPtr ptPtr remotePtr localPtr sessPtr idPtr dqPt dqR dqL dqFs dqTape entries ptext rName lName rDev lDev Frame Out evTop) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x2cc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x50 ∗
        ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗ EncryptLocals pl spF ptPtr (BitVec.ofNat 64 ptext.length) remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗ SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗
        ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗ OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr ∗
        ptsToUninit (spF + 0x350#64) 280 ∗ EncryptPollSlots spF 1#8 futPtr0 futVt0 wakerVt ∗
        ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗ ptsToUninit (spF + 0x580#64) 0x600 ∗
        SavedRegs96 (spF + 0xb80#64) rb0 ∗ ptsTo ptPtr dqPt ptext ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ CoinsState pl dqTape nextPtr tape ∗
        CliHwStorageInv pl ∗ fdCredit 1 ∗ m.Heap pa sa ∗ (if evTop.isPanic then abortPre else fsEntries dqFs entries) ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hven := hpl.no_veneers encryptAtom.id 0x2cc; have _ := hcode; have _ := hven; intro spF
  have hrik_eq : (pops.otrSessionAfter sd).remoteIdentityPublic = sd.remoteIdentityPublic := by
    rcases hproto.otr_session_after_eq sd with h | h <;> rw [h]
  have hrik_lt' : (pops.otrSessionAfter sd).remoteIdentityPublic.length < 2 ^ 63 := hrik_eq ▸ hrik_lt
  have hs580_al : ((rb0.sp - 3040#64) + 0x580#64).toNat % 8 = 0 := by clear * - hsp0 hf_le; bv_omega
  have _ := hrik_lt'; have _ := hs580_al
  have h580_sp : ptsToUninit (spF + 0x580#64) 0x600 = (ptsToUninit (spF + 0x580#64) 56 ∗ ptsToUninit (spF + 0x5b8#64) 0x5c8) := by
    rw [ptsToUninit_add (m := 56) (n := 0x5c8) (by decide), add_off spF 0x580#64 56#64 0x5b8#64]
  refine reaches_apply_sub (Entails.of_eq h580_sp) (by sep_frame; exact Entails.rfl) ?_
  have hr : rb = { rb with
      sp := spF, x0 := spF + 0x128#64, x8 := spF + 0x580#64, x19 := sretPtr, x20 := spF + 0x58#64,
      x22 := spF + 0x8b8#64, x23 := spF + 0x58#64, x24 := spF + 0x58#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64,
      x27 := spF + 0xc0#64, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 } := by
    cases rb; dsimp only at hsp hx0 hx8 hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 ⊢
    rw [hsp, hx0, hx8, hx19, hx20, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29]
  rw [hr]; dsimp only [spF]
  sym_call (hproto.session_state_remote_ik_ok ((rb0.sp - 3040#64) + 0x580#64) ((rb0.sp - 3040#64) + 0x128#64) .full (pops.otrSessionAfter sd))
  have hcs := ‹CalleeSavedPreserved _ _›
  have hsimd_c := simdCsEq_trans_cs hsimd hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hrik_eq, Bool.eq_false_iff.mpr hrik_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
  let p0 := rb0.sp - 3040#64
  cases hdec : decodeIdentityKey sd.remoteIdentityPublic with
  | error err =>
    rw [hev_eq] at hwand ⊢; rw [hdec] at hwand ⊢; have hwand := hwand rfl; dsimp only [EncryptEvalHwand] at hwand
    simp only [HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Except.map, RemoteIkResultOwn]; sym_open_inv as ⟨pad7, tail32, w0, w1, _, hpad7, hlTail32⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have h5b8_sp : ptsToUninit (p0 + 0x5b8#64) 0x5c8 =
        (ptsToUninit (p0 + 0x5b8#64) 0x418 ∗ ptsToUninit (p0 + 0x9d0#64) 16 ∗ ptsToUninit (p0 + 0x9e0#64) 8 ∗
         ptsToUninit (p0 + 0x9e8#64) 192 ∗ ptsToUninit (p0 + 0xaa8#64) 0xd8) := by
      rw [ptsToUninit_add (m := 0x418) (n := 0x1b0) (by decide), add_off p0 0x5b8#64 0x418#64 0x9d0#64,
        ptsToUninit_add (addr := p0 + 0x9d0#64) (m := 16) (n := 0x1a0) (by decide), add_off p0 0x9d0#64 16#64 0x9e0#64,
        ptsToUninit_add (addr := p0 + 0x9e0#64) (m := 8) (n := 0x198) (by decide), add_off p0 0x9e0#64 8#64 0x9e8#64,
        ptsToUninit_add (addr := p0 + 0x9e8#64) (m := 192) (n := 0xd8) (by decide), add_off p0 0x9e8#64 192#64 0xaa8#64]
    refine reaches_apply_sub (Entails.of_eq h5b8_sp) (by dsimp only [p0]; sep_frame; exact Entails.rfl) ?_
    refine reaches_materialize_uninit (p0 + 0x9d0#64) 16 (by sep_frame; exact Entails.rfl) fun pad16 hpad16 => ?_
    refine reaches_materialize_uninit (p0 + 0x9e0#64) 8 (by sep_frame; exact Entails.rfl) fun pad8 hpad8 => ?_
    have hp9d0 : ptsTo (p0 + 0x9d0#64) .full pad16 = ptsToU128 (p0 + 0x9d0#64) .full (word128OfBytesLE pad16 0) := by
      rw [split_ptsTo_word128 (p0 + 0x9d0#64) (n := 0) hpad16]
      rw [show pad16.drop 16 = [] by apply List.eq_nil_of_length_eq_zero; simp [hpad16], Carbon.ptsTo_nil, sepConj_emp]
    have hp9e0 : ptsTo (p0 + 0x9e0#64) .full pad8 = ptsToU64 (p0 + 0x9e0#64) .full (word64OfBytesLE pad8 0) := by
      rw [split_ptsTo_word64 (p0 + 0x9e0#64) (n := 0) hpad8]
      rw [show pad8.drop 8 = [] by apply List.eq_nil_of_length_eq_zero; simp [hpad8], Carbon.ptsTo_nil, sepConj_emp]
    refine reaches_apply_sub (Entails.of_eq hp9d0) (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub (Entails.of_eq hp9e0) (by sep_frame; exact Entails.rfl) ?_)
    unfold EncryptExitPost; dsimp only [p0]; sym_steps to 0x474; sym_bind_regs r474
    refine reaches_forget_u8 ((rb0.sp - 3040#64) + 0x580#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x581#64) 7 hpad7 (by sep_frame; exact Entails.rfl)
        (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x588#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x590#64) _ (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x598#64) 32 hlTail32 (by sep_frame; exact Entails.rfl) ?_))))
    refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 8 1 (by decide) (by rw [add_off _ 0x578#64 8#64 0x580#64]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 9 7 (by decide) (by rw [add_off _ 0x578#64 9#64 0x581#64]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 16 8 (by decide) (by rw [add_off _ 0x578#64 16#64 0x588#64]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 24 8 (by decide) (by rw [add_off _ 0x578#64 24#64 0x590#64]; sep_frame; exact Entails.rfl)
            (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 32 32 (by decide) (by rw [add_off _ 0x578#64 32#64 0x598#64]; sep_frame; exact Entails.rfl)
              (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 64 0x418 (by decide) (by rw [add_off _ 0x578#64 64#64 0x5b8#64]; sep_frame; exact Entails.rfl) ?_)))))
    simp only [Nat.reduceAdd]
    let bs40 := leBytes64 w0 ++ leBytes64 w1 ++ pad16 ++ pad8
    obtain ⟨hl40, hb0, hb8, hb16, hb32⟩ := bs40_pad_words w0 w1 hpad16 hpad8
    have hspe : (ptsToU64 (sretPtr + 8#64) .full r474.x27 ∗ ptsTo (sretPtr + 16#64) .full bs40) ∗ emp ⊢
        SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full := by
      have hx27_eq : r474.x27 = speTagBaseWord + BitVec.ofNat 64 20 := by dsimp only [r474, speTagBaseWord]; decide
      rw [sepConj_emp, hx27_eq, show sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 by bv_omega]
      exact spe_copy_tag_own m.Block (sretPtr + 8#64) 20 (by bv_omega) (by decide) hl40
    exact Reaches.mono_pre (by rw [← hb16, ← hb32]; dsimp only [OptOtrSlotOwn, ptsToU128, ptsToU64]; simp only [Option.isSome_some, ↓reduceIte]; sep_cancel)
      (encrypt_cleanup_err (m := m) (rb := r474) (pa := pa) (sa := sa) (ptPtr := ptPtr) (ptLen := BitVec.ofNat 64 ptext.length)
        (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (futPtr := futPtr0) (futVt := futVt0)
        (wakerVt := wakerVt) (w280 := (rb0.sp - 3040#64) + 0x128#64) (sdCur := pops.otrSessionAfter sd) (otrOpt := some otr) (bs40 := bs40)
        (SpeHeap := emp) (Frame := ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          CliAddressOwn m.Block localPtr dqL lName lDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
          DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ CoinsState pl dqTape nextPtr tape ∗
          CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ Frame)
        hpl hctx hs.runtimeCtx hm hsp0 hf_le (by omega) hsret_al hsret_248 hl40 rfl rfl rfl rfl hb0.symm hb8.symm
        (by dsimp only [SimdCsEq, r474]; exact hsimd_c) hspe
        (Entails.trans (by sep_frame) (hwand pa sa chIdOwn chIdPeers chSess nextPtr tape (by omega) (by omega))))
  | ok remoteIk =>
    rw [hev_eq] at hwand ⊢; rw [hdec] at hwand ⊢
    dsimp only [Except.map, RemoteIkResultOwn, IdentityKeyAt, PublicKeyAt]
    sym_open_inv as ⟨pad22, _, hpad22, _⟩
    refine reaches_apply_sub (Entails.of_eq (split_idKey32_rik (p0 + 0x582#64) remoteIk))
      (by dsimp only [p0]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    have h350_sp : ptsToUninit (p0 + 0x350#64) 280 =
        (ptsToUninit (p0 + 0x350#64) 4 ∗ ptsToUninit (p0 + 0x354#64) 2 ∗ ptsToUninit (p0 + 0x356#64) 16 ∗
         ptsToUninit (p0 + 0x366#64) 8 ∗ ptsToUninit (p0 + 0x36e#64) 2 ∗ ptsToUninit (p0 + 0x370#64) 248) := by
      rw [ptsToUninit_add (m := 4) (n := 276) (by decide), add_off p0 0x350#64 4#64 0x354#64,
        ptsToUninit_add (addr := p0 + 0x354#64) (m := 2) (n := 274) (by decide), add_off p0 0x354#64 2#64 0x356#64,
        ptsToUninit_add (addr := p0 + 0x356#64) (m := 16) (n := 258) (by decide), add_off p0 0x356#64 16#64 0x366#64,
        ptsToUninit_add (addr := p0 + 0x366#64) (m := 8) (n := 250) (by decide), add_off p0 0x366#64 8#64 0x36e#64,
        ptsToUninit_add (addr := p0 + 0x36e#64) (m := 2) (n := 248) (by decide), add_off p0 0x36e#64 2#64 0x370#64]
    have h5b8_sp : ptsToUninit (p0 + 0x5b8#64) 0x5c8 =
        (ptsToUninit (p0 + 0x5b8#64) 0x2b0 ∗ ptsToUninit (p0 + 0x868#64) 4 ∗ ptsToUninit (p0 + 0x86c#64) 2 ∗
         ptsToUninit (p0 + 0x86e#64) 0x292 ∗ ptsToUninit (p0 + 0xb00#64) 8 ∗ ptsToUninit (p0 + 0xb08#64) 2 ∗
         ptsToUninit (p0 + 0xb0a#64) 0x76) := by
      rw [ptsToUninit_add (m := 0x2b0) (n := 0x318) (by decide), add_off p0 0x5b8#64 0x2b0#64 0x868#64,
        ptsToUninit_add (addr := p0 + 0x868#64) (m := 4) (n := 0x314) (by decide), add_off p0 0x868#64 4#64 0x86c#64,
        ptsToUninit_add (addr := p0 + 0x86c#64) (m := 2) (n := 0x312) (by decide), add_off p0 0x86c#64 2#64 0x86e#64,
        ptsToUninit_add (addr := p0 + 0x86e#64) (m := 0x292) (n := 0x80) (by decide), add_off p0 0x86e#64 0x292#64 0xb00#64,
        ptsToUninit_add (addr := p0 + 0xb00#64) (m := 8) (n := 0x78) (by decide), add_off p0 0xb00#64 8#64 0xb08#64,
        ptsToUninit_add (addr := p0 + 0xb08#64) (m := 2) (n := 0x76) (by decide), add_off p0 0xb08#64 2#64 0xb0a#64]
    refine reaches_apply_sub (Entails.of_eq h350_sp) (by dsimp only [p0]; sep_frame; exact Entails.rfl)
      (reaches_apply_sub (Entails.of_eq h5b8_sp) (by dsimp only [p0]; sep_frame; exact Entails.rfl) ?_)
    dsimp only [p0]; sym_steps to 0x348; sym_bind_regs r348
    refine reaches_apply_sub (Entails.of_eq (ptsToU64_pair_eq ((rb0.sp - 3040#64) + 0x356#64) _ _).symm)
      (by simp (config := { failIfUnchanged := false }) only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    have hpack_350 : (ptsToU32 ((rb0.sp - 3040#64) + 0x350#64) .full (word32OfBytesLE remoteIk.publicKey.bytes.toList 0) ∗
        ptsTo ((rb0.sp - 3040#64) + 0x354#64) .full (leBytes16 (word16OfBytesLE (remoteIk.publicKey.bytes.toList.drop 4) 0)) ∗
        ptsToU64 ((rb0.sp - 3040#64) + 0x356#64) .full (word64OfBytesLE (remoteIk.publicKey.bytes.toList.drop 6) 0) ∗
        ptsToU64 ((rb0.sp - 3040#64) + 0x35e#64) .full (word64OfBytesLE (remoteIk.publicKey.bytes.toList.drop 14) 0) ∗
        ptsToU64 ((rb0.sp - 3040#64) + 0x366#64) .full (word64OfBytesLE (remoteIk.publicKey.bytes.toList.drop 22) 0) ∗
        ptsTo ((rb0.sp - 3040#64) + 0x36e#64) .full (leBytes16 (word16OfBytesLE (remoteIk.publicKey.bytes.toList.drop 30) 0))) ⊢
        IdentityKeyAt ((rb0.sp - 3040#64) + 0x350#64) .full remoteIk := by
      have hsym := (split_idKey32_rik ((rb0.sp - 3040#64) + 0x350#64) remoteIk).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsym
      dsimp only [IdentityKeyAt, PublicKeyAt]
      rw [pure_eq_emp (by clear * - hf_le; bv_omega), emp_sepConj, hsym]; exact Entails.rfl
    have hpack_582 : (ptsToU32 ((rb0.sp - 3040#64) + 0x582#64) .full (word32OfBytesLE remoteIk.publicKey.bytes.toList 0) ∗
        ptsTo ((rb0.sp - 3040#64) + 0x586#64) .full (leBytes16 (word16OfBytesLE (remoteIk.publicKey.bytes.toList.drop 4) 0)) ∗
        ptsToU64 ((rb0.sp - 3040#64) + 0x588#64) .full (word64OfBytesLE (remoteIk.publicKey.bytes.toList.drop 6) 0) ∗
        ptsToU64 ((rb0.sp - 3040#64) + 0x590#64) .full (word64OfBytesLE (remoteIk.publicKey.bytes.toList.drop 14) 0) ∗
        ptsToU64 ((rb0.sp - 3040#64) + 0x598#64) .full (word64OfBytesLE (remoteIk.publicKey.bytes.toList.drop 22) 0) ∗
        ptsTo ((rb0.sp - 3040#64) + 0x5a0#64) .full (leBytes16 (word16OfBytesLE (remoteIk.publicKey.bytes.toList.drop 30) 0))) ⊢
        ptsTo ((rb0.sp - 3040#64) + 0x582#64) .full remoteIk.publicKey.bytes.toList := by
      have hsym := (split_idKey32_rik ((rb0.sp - 3040#64) + 0x582#64) remoteIk).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsym
      exact Entails.of_eq hsym
    refine reaches_apply_sub hpack_350 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
      (reaches_apply_sub hpack_582 (by sep_frame; exact Entails.rfl) ?_)
    refine reaches_forget_u8 ((rb0.sp - 3040#64) + 0x580#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u8 ((rb0.sp - 3040#64) + 0x581#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x582#64) 32 remoteIk.publicKey.bytes.property (by dsimp only [List.Vector.toList]; sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x5a2#64) 22 hpad22 (by sep_frame; exact Entails.rfl)
            (reaches_forget_u32 ((rb0.sp - 3040#64) + 0x868#64) _ (by sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x86c#64) 2 rfl (by sep_frame; exact Entails.rfl)
                (reaches_forget_u64 ((rb0.sp - 3040#64) + 0xb00#64) _ (by sep_frame; exact Entails.rfl)
                  (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0xb08#64) 2 rfl (by sep_frame; exact Entails.rfl) ?_)))))))
    refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 1 1 (by decide) (by sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 2 32 (by decide) (by rw [add_off _ 0x580#64 2#64 0x582#64]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 34 22 (by decide) (by rw [add_off _ 0x580#64 34#64 0x5a2#64]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 56 0x2b0 (by decide) (by rw [add_off _ 0x580#64 56#64 0x5b8#64]; sep_frame; exact Entails.rfl)
            (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x2e8 4 (by decide) (by rw [add_off _ 0x580#64 0x2e8#64 0x868#64]; sep_frame; exact Entails.rfl)
              (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x2ec 2 (by decide) (by rw [add_off _ 0x580#64 0x2ec#64 0x86c#64]; sep_frame; exact Entails.rfl)
                (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x2ee 0x292 (by decide) (by rw [add_off _ 0x580#64 0x2ee#64 0x86e#64]; sep_frame; exact Entails.rfl)
                  (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x580 8 (by decide) (by rw [add_off _ 0x580#64 0x580#64 0xb00#64]; sep_frame; exact Entails.rfl)
                    (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x588 2 (by decide) (by rw [add_off _ 0x580#64 0x588#64 0xb08#64]; sep_frame; exact Entails.rfl)
                      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x58a 0x76 (by decide) (by rw [add_off _ 0x580#64 0x58a#64 0xb0a#64]; sep_frame; exact Entails.rfl) ?_)))))))))
    simp only [Nat.reduceAdd]
    exact Reaches.mono_pre (by sep_frame)
      (encrypt_unack_dispatch_348 (rb0 := rb0) (rb := r348) (rem := rem) (pa := pa) (sa := sa) (paOrig := paOrig) (saOrig := saOrig)
        (sretPtr := sretPtr) (ptPtr := ptPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
        (nextPtr := nextPtr) (futPtr0 := futPtr0) (futVt0 := futVt0) (wakerVt := wakerVt)
        (sd := sd) (otr := otr) (remoteIk := remoteIk) (Frame := Frame)
        hpl hctx hm hproto hs hsp0 hf_le hrem hsret_al hsret_248 hrem_ne hrem_al hloc_ne hid_80 hpt_lt hpqr_le hrName_le hlName_le
        hval_id hch_peers hch_sess hppk_ts hotr_post hpan_dom hunack_dom hpa hsa hpa_orig hsa_orig
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, r348]; exact hsimd_c) hwand)


end LibsignalBinary.Proofs.Cli.RatchetEncrypt8a
