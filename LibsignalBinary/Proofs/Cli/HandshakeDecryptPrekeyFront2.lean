/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2f -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2d
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2e
import ProofLib.Core.V5
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecomp
import LibsignalBinary.Proofs.Common.IpmBalance
import LibsignalBinary.Proofs.Common.FastSep

/-! # `message_decrypt_prekey` Stage A Part 2 (`Cli.HandshakeDecryptPrekeyFront2`, ProofLib V5)

Proves `get_local_registration_id` polling (`b120`), `SessionRecord::promote_state` (`b138`),
`KemKeyPair` cleanup (`b139..b142 -> b235`), and full Stage-A Part-2 composition
`mdp_front_process_prekey_from_b103` (`b103 -> b243 / retPost []`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64 (FsTree leBytes32 word32OfBytesLE word64OfBytesLE)
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit fsTreeOwn
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
  sepImp_intro sepImp_mp
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (AllocaId Val wpOps)
open ProofLib.Arm64.V4 (arm64V4Arch)
open ProofLib.Core.V5 (MidProg progArch)
open ProofLib.Arm64.V5 (aapcs64GprVals)
open GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecomp (
  cliHsMsgDecryptPrekey_l1 cliHsMsgDecryptPrekey_hints
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.LibsignalSession (IdentityKey KeyPair)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoGames.LibsignalSession (ShaCompress)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word SignalProtocolErrorAnyOwn RustBoxSliceOwn KeyPairAt
  KemKeyPairOwn ProtoSessionData SessionStructureOwn SessionRecordRawOwn SignalMessageOwn
)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureSpec)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  decimalBytes CliAddressOwn OptPreKeyIdAt OptKyberPayloadOwn PreKeySignalMessageOwn
  PollReadyVecResultOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  signedPreKeyStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom kyberPreKeyStoreVtAtom
  getLocalRegistrationIdFutVtAtom cliDropGlueGetIdentityClosureAtom
  DynFutureVtableLoaded noopRetSpec DirValidRead SpkFileBounded
  signedPreKeysDirBytes oneTimePreKeysDirBytes oneTimeKyberDirBytes lastResortKyberDirBytes
  idKeyPairFileBytes regIdFileBytes evalPeerIdentity evalGetSignedPreKey evalGetPreKey
  evalGetKyberPreKey evalGetIdentityKeyPair evalGetLocalRegId
  PollReadyU32ResultOwn BoxedFuture16SelfOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed16SelfTraitSpec boxed24AddrTraitSpec boxed32Ptr3TraitSpec getLocalRegistrationIdPollSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey curveKeyPairDecode)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (kemKeyPairOpt isSameAccountBool)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (sessionRecordPromoteStateSpec)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp reloc_sessionStructure)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (relocHead_speAny split_ptsTo_word64)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  BoxedFutRawOwn boxedFut16Self_to_raw handshakeProcessPrekeyEval
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpArgs MdpArgsValid MdpEnv MdpHab mdpMcs mdpSymAddr mdpEnvCtx mdpWpBlock mdpWpOps
  mdpCheckCalleeGpr mdpCheckCalleeSret mdpCheckIndGpr mdpCheckIndSret mdpRegsOfGprs mdpRegsOfSret
  ab0_bound ab0_mod8 mdp_envs_rhs mdp_wp_abi_0 mdp_wp_abi_1 mdp_wp_abi_2 mdp_wp_abi_sret
  mdp_wp_ind_0 mdp_wp_ind_1 mdp_wp_ind_2 mdp_wp_ind_sret
  u_split u_split_ab u_reclaim8 forget_ptsTo_len mdp_wpBlock_elimBupd_of_pures_load
  instMdpElimUninitWpOpsLoad sepImp_mp_swap leBytes32_word32_exact split_ptsTo_word32
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (MdpArgsBlock)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b (u_reclaim4)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpPpiEnv MdpPpiFutErrOwn HeldCtx peerTrustedBool u_reclaim1 split_tail40_words5
  word64_append_left mdp_ppi_ok_from_b235
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (
  MdpPko20Match pair32_word64_bytes pko20_words mdp_front_promote_matching_b103
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b (
  rustBoxSlice_ptr_lens u_reclaim_keyPair heldCtx_proj mdp_front_get_spk_b173
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2d (mdp_front_kpk_opk_b114)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2e (mdp_ppi_err_drop_kem_b224)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2f (mdp_ppi_id_kp_and_bob_b97)

/-! ## 1. Pure & Spatial Helpers -/

local instance instMdpElimBupdWpOpsStore {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {w : ProofLib.V4.MemW} {addrVar valVar : ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
        { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
        { tlsBase := 0#64 } ab (fun o _ => onExit o) (.store w addrVar valVar :: rest) env k) :=
  ProofLib.Arm64.V5.instElimBupdArm64WpOpsStore MidProg.empty
    (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } ab (fun o _ => onExit o)
    w addrVar valVar rest env k

private theorem uninit_merge_0 (p : BitVec 64) (m n k : Nat)
    (h : m + n = k := by decide) (hbnd : k ≤ 2 ^ 64 := by decide) :
    (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) = ptsToUninit p k := by
  have h0 := uninit_merge_off p 0 m n m k (by omega) h (by omega)
  simpa using h0

private theorem sessionStructure_regIds_lens (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sd : ProtoSessionData) (remReg locReg : BitVec 32) :
    SessionStructureOwn block ptr .full sd ⊢
      ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
      ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId ∗
      ((ptsToU32 (ptr + 0x150#64) .full remReg ∗ ptsToU32 (ptr + 0x154#64) .full locReg) -∗
        SessionStructureOwn block ptr .full
          { sd with remoteRegistrationId := remReg, localRegistrationId := locReg }) := by
  unfold SessionStructureOwn
  refine pure_sepConj_elim_left fun hbnd => ?_
  let Rest :=
    LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own block ptr .full sd.localIdentityPublic ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.VecProtoChainOwn block (ptr + 0x48#64) .full sd.receiverChains ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey ∗
    ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
    ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter
  refine Entails.trans (by dsimp only [Rest]; sep_perm :
      _ ⊢ ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId ∗ Rest)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  dsimp only [Rest]; rw [pure_eq_emp hbnd, emp_sepConj]; sep_perm

private theorem optPreKeyId_pair_lens_u32 (ptr : BitVec 64) (dq : Dfrac) (opt : Option (BitVec 32)) :
    OptPreKeyIdAt ptr dq opt ⊢
      ∃ₛ d0 d1 : BitVec 32,
        ⌜match opt with | none => d0 = 0#32 | some id => d0 = 1#32 ∧ d1 = id⌝ ∗
        ptsToU32 ptr dq d0 ∗ ptsToU32 (ptr + 4#64) dq d1 ∗
        ((ptsToU32 ptr dq d0 ∗ ptsToU32 (ptr + 4#64) dq d1) -∗ OptPreKeyIdAt ptr dq opt) := by
  cases opt with
  | none =>
    unfold OptPreKeyIdAt
    refine sepExists_elim fun tail4 => pure_sepConj_elim_left fun ⟨hp8, hl4⟩ => ?_
    let d1 := word32OfBytesLE tail4 0
    have ht : leBytes32 d1 = tail4 := leBytes32_word32_exact hl4
    refine Entails.trans ?_ (sepExists_intro _ 0#32)
    refine Entails.trans ?_ (sepExists_intro _ d1)
    rw [pure_eq_emp rfl, emp_sepConj]
    have hpt : ptsTo (ptr + 4#64) dq tail4 = ptsToU32 (ptr + 4#64) dq d1 := by
      dsimp only [ptsToU32]; rw [ht]
    rw [hpt]
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
      (Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))
    rw [emp_sepConj, ← hpt]
    refine Entails.trans ?_ (sepExists_intro _ tail4)
    rw [pure_eq_emp ⟨hp8, hl4⟩, emp_sepConj]; exact Entails.rfl
  | some id =>
    unfold OptPreKeyIdAt
    refine pure_sepConj_elim_left fun hp8 => ?_
    refine Entails.trans ?_ (sepExists_intro _ 1#32)
    refine Entails.trans ?_ (sepExists_intro _ id)
    rw [pure_eq_emp ⟨rfl, rfl⟩, emp_sepConj]
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
      (Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))
    dsimp only; rw [emp_sepConj, pure_eq_emp hp8, emp_sepConj]; exact Entails.rfl

private theorem sepExists_mul_elim {α : Type _} {P : α → SepProp} {R Q : SepProp}
    (h : ∀ x, P x ∗ R ⊢ Q) : (∃ₛ x, P x) ∗ R ⊢ Q :=
  Entails.trans (sepConj_mono_left R (sepExists_elim fun x => sepImp_intro (h x))) (sepImp_mp R Q)

private theorem pure_mul_elim {φ : Prop} {P R Q : SepProp} (h : φ → P ∗ R ⊢ Q) : (⌜φ⌝ ∗ P) ∗ R ⊢ Q :=
  Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left h)

private theorem pksm_pko_lens (block : BitVec 64 → Nat → SepProp) (ctPtr : BitVec 64)
    (dqCt : Dfrac) (pm : PreKeySignalMessage) (kp : KyberPayload)
    (innerAddrs : Option (List (BitVec 8))) (hkp : pm.kyberPayload = some kp) :
    PreKeySignalMessageOwn block ctPtr dqCt pm innerAddrs ⊢
      ∃ₛ (d0 d1 : BitVec 32) (kpCtPtr : BitVec 64),
        ⌜kpCtPtr ≠ 0#64 ∧
          (match pm.preKeyId with | none => d0 = 0#32 | some id => d0 = 1#32 ∧ d1 = id)⌝ ∗
        ptsToU32 (ctPtr + 0x78#64) dqCt d0 ∗
        ptsToU32 (ctPtr + 0x7c#64) dqCt d1 ∗
        ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
        ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
        ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
        ((ptsToU32 (ctPtr + 0x78#64) dqCt d0 ∗
          ptsToU32 (ctPtr + 0x7c#64) dqCt d1 ∗
          ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
          ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
          ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
          ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId) -∗
          PreKeySignalMessageOwn block ctPtr dqCt pm innerAddrs) := by
  unfold PreKeySignalMessageOwn
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨h248, hl7⟩ => ?_
  rw [hkp]
  refine Entails.trans (by sep_frame; exact Entails.rfl :
    _ ⊢ OptKyberPayloadOwn block (ctPtr + 0x90#64) dqCt (some kp) ∗ _) ?_
  dsimp only [OptKyberPayloadOwn]
  refine sepExists_mul_elim fun pad4 => pure_mul_elim fun ⟨h24, hl4⟩ => ?_
  sep_rw [optPreKeyId_pair_lens_u32 (ctPtr + 0x78#64) dqCt pm.preKeyId]
  refine sepExists_mul_elim fun d0 => sepExists_mul_elim fun d1 => pure_mul_elim fun hd01 => ?_
  sep_rw [rustBoxSlice_ptr_lens block (ctPtr + 0x90#64) dqCt kp.ciphertext]
  refine sepExists_mul_elim fun kpCtPtr => pure_mul_elim fun hne => ?_
  refine Entails.trans ?_ (sepExists_intro _ d0)
  refine Entails.trans ?_ (sepExists_intro _ d1)
  refine Entails.trans ?_ (sepExists_intro _ kpCtPtr)
  rw [pure_eq_emp ⟨hne, hd01⟩, emp_sepConj,
      show (ctPtr + 0x78#64) + 4#64 = ctPtr + 0x7c#64 by bv_omega,
      show (ctPtr + 0x90#64) + 16#64 = ctPtr + 0xa0#64 by bv_omega]
  let Rest :=
    SignalMessageOwn block ctPtr dqCt pm.message innerAddrs ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn block (ctPtr + 0x80#64) dqCt pm.serialized ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (ctPtr + 0xa8#64) dqCt pm.baseKey ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (ctPtr + 0xc8#64) dqCt pm.identityKey ∗
    ptsToU8 (ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
    ptsTo (ctPtr + 0xf1#64) dqCt pad7 ∗
    ptsTo (ctPtr + 0x90#64 + 20#64) dqCt pad4 ∗
    ((ptsToU32 (ctPtr + 0x78#64) dqCt d0 ∗ ptsToU32 (ctPtr + 0x7c#64) dqCt d1) -∗
      OptPreKeyIdAt (ctPtr + 0x78#64) dqCt pm.preKeyId) ∗
    (ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr -∗
      RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext)
  refine Entails.trans (by dsimp only [Rest]; sep_perm :
      _ ⊢ ptsToU32 (ctPtr + 0x78#64) dqCt d0 ∗
        ptsToU32 (ctPtr + 0x7c#64) dqCt d1 ∗
        ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
        ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
        ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗ Rest)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))))))
  dsimp only [Rest]
  refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToU32 (ctPtr + 0x78#64) dqCt d0 ∗ ptsToU32 (ctPtr + 0x7c#64) dqCt d1) ∗
          ((ptsToU32 (ctPtr + 0x78#64) dqCt d0 ∗ ptsToU32 (ctPtr + 0x7c#64) dqCt d1) -∗
            OptPreKeyIdAt (ctPtr + 0x78#64) dqCt pm.preKeyId)) ∗
        (ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
          (ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr -∗
            RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (sepImp_mp_swap _ _))
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (sepImp_mp_swap _ _))) ?_)
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  rw [pure_eq_emp ⟨h248, hl7⟩, emp_sepConj]
  have h160 : ctPtr + 0x90#64 + 16#64 = ctPtr + 0xa0#64 := by bv_omega
  rw [← h160]
  have hkyb :
      (RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext ∗
       ptsToU32 (ctPtr + 0x90#64 + 16#64) dqCt kp.preKeyId ∗
       ptsTo (ctPtr + 0x90#64 + 20#64) dqCt pad4) ⊢
      ∃ₛ pad4', ⌜(ctPtr + 0x90#64).toNat + 24 ≤ 2 ^ 64 ∧ pad4'.length = 4⌝ ∗
        RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext ∗
        ptsToU32 (ctPtr + 0x90#64 + 16#64) dqCt kp.preKeyId ∗
        ptsTo (ctPtr + 0x90#64 + 20#64) dqCt pad4' := by
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    rw [pure_eq_emp ⟨h24, hl4⟩, emp_sepConj]; exact Entails.rfl
  sep_rw [hkyb]; sep_perm

private theorem split_tail36_u32_qwords4 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 36) :
    ptsTo p .full bs =
      (ptsToU32 p .full (word32OfBytesLE bs 0) ∗
       ptsToU64 (p + 4#64) .full (word64OfBytesLE (bs.drop 4) 0) ∗
       ptsToU64 (p + 12#64) .full (word64OfBytesLE (bs.drop 12) 0) ∗
       ptsToU64 (p + 20#64) .full (word64OfBytesLE (bs.drop 20) 0) ∗
       ptsToU64 (p + 28#64) .full (word64OfBytesLE (bs.drop 28) 0)) := by
  rw [split_ptsTo_word32 p (n := 32) hl,
      split_ptsTo_word64 (p + 4#64) (n := 24) (by simp [hl]),
      split_ptsTo_word64 ((p + 4#64) + 8#64) (n := 16) (by simp [hl]),
      split_ptsTo_word64 (((p + 4#64) + 8#64) + 8#64) (n := 8) (by simp [hl]),
      split_ptsTo_word64 ((((p + 4#64) + 8#64) + 8#64) + 8#64) (n := 0) (by simp [hl])]
  have hd : bs.drop 36 = [] := List.drop_eq_nil_of_le (by omega)
  simp only [List.drop_drop, Nat.reduceAdd, hd, AtomSep.ptsTo_nil, sepConj_emp,
             BitVec.add_assoc, BitVec.reduceAdd]

private theorem eval_at_b97 {pops : CliProtocolModelOps} {entries : Arm64.FsPath → Option Arm64.FsEntry}
    {pm : PreKeySignalMessage} {rName lName : List (BitVec 8)}
    {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk : DirChanges}
    {curr curr' : Option ProtoSessionData} {peerOpt : Option IdentityKey}
    {spkRec} {ourSpkKp : KeyPair} {kp : KyberPayload}
    {kpkRec kpkPub kpkSec} {ourOpkKp : Option KeyPair}
    (heval : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (htrust : peerTrustedBool peerOpt pm.identityKey = true)
    (hpm : pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize = some (false, [], curr'))
    (hver_f : (pm.messageVersion == 3#8) = false)
    (hspk : evalGetSignedPreKey entries chSpk pm.signedPreKeyId = some spkRec)
    (hspkDec : curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .ok ourSpkKp)
    (hkp : pm.kyberPayload = some kp)
    (hkpk : evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId = some kpkRec)
    (hkpkDec : kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec))
    (hopkRes : (pm.preKeyId = none ∧ ourOpkKp = none) ∨
      ∃ opkId opkRec kp0, pm.preKeyId = some opkId ∧
        evalGetPreKey entries chOpk opkId = some opkRec ∧
        curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey = .ok kp0 ∧
        ourOpkKp = some kp0) :
    handshakeProcessPrekeyEval pops entries pm rName lName chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr =
      (match evalGetIdentityKeyPair entries chIdOwn with
       | none => none
       | some (ourIk, ourIdSk) =>
         match pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
           kpkPub kpkSec kp.ciphertext ourOpkKp
           (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp with
         | .error _ => none
         | .ok bobSd0 =>
           match evalGetLocalRegId entries chIdOwn with
           | none => none
           | some localRegId =>
             some (pops.promotePrev [] curr',
               { bobSd0 with
                 remoteRegistrationId := pm.registrationId
                 localRegistrationId := localRegId },
               some (kp.preKeyId, pm.signedPreKeyId), pm.preKeyId)) := by
  unfold handshakeProcessPrekeyEval; rw [heval]; dsimp only
  refine Eq.trans (ite_eq_right (by
    revert htrust; clear heval
    cases peerOpt with
    | none => intro _ h; cases h
    | some _ => intro htr h; dsimp only [peerTrustedBool] at htr h; rw [htr] at h; cases h)) ?_
  rw [hpm]; dsimp only; refine Eq.trans (ite_eq_right (Bool.eq_false_iff.mp hver_f)) ?_
  rw [hspk]; dsimp only; rw [hspkDec]; dsimp only; rw [hkp]; dsimp only
  rw [hkpk]; dsimp only; rw [hkpkDec]; dsimp only
  rcases hopkRes with ⟨hno, rfl⟩ | ⟨opkId, opkRec, kp0, hso, hopk, hopkD, rfl⟩
  · rw [hno]; rfl
  · rw [hso]; dsimp only; rw [hopk]; dsimp only; rw [hopkD]; rfl

/-! ## 2. `get_local_registration_id` Poll + `SessionRecord::promote_state` (`b120 -> b243 / retPost []`) -/

private theorem mdp_drop_local_reg_fut_b134_b137 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {ab : AllocaId → BitVec 64} (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) (localRegFut v27 v22 v23 : BitVec 64) (paR saR : Nat) :
    (HeldCtx ctx ∗
     BoxedFuture16SelfOwn m.Block localRegFut a.identityStorePtr 1#8 ∗
     m.Heap paR saR ∗
     ((HeldCtx ctx ∗ m.Heap paR saR) -∗
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 137
        [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
         .int .w64 v27, .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
         .int .w64 v22, .int .w64 v23, .int .w64 (a.futPtr + 0x4f2#64)])) ⊢
    if (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id == 0#64) = true then
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 135
        [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
         .int .w64 v27, .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
         .int .w64 (pl.atomAddr getLocalRegistrationIdFutVtAtom.id),
         .int .w64 localRegFut, .int .w64 v22, .int .w64 v23,
         .int .w64 (a.futPtr + 0x4f2#64)]
    else
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 134
        [.int .w64 (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id),
         .int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
         .int .w64 v27, .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
         .int .w64 (pl.atomAddr getLocalRegistrationIdFutVtAtom.id),
         .int .w64 localRegFut, .int .w64 v22, .int .w64 v23,
         .int .w64 (a.futPtr + 0x4f2#64)] := by
  ipm enter as [hctx_d, hbf_d, hh_d, hk_d]
  cases hdz : (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id == 0#64) with
  | true =>
    simp only [↓reduceIte]
    ipm have [hctx_d, hvt_d] consuming [hctx_d] by heldCtx_proj E.hs.vt_get_local_reg
    dsimp only [DynFutureVtableLoaded]
    ipm have [_hp, _hvt0, hvt8, _hvt10, _hvt18] from hyp hvt_d
    v5_ipm_do (prog_enter; prog_steps_block)
    ipm have [hctx_d, hvt_d2] consuming [hctx_d] by heldCtx_proj E.hs.vt_get_local_reg
    dsimp only [DynFutureVtableLoaded]
    ipm have [_hp2, _hvt02, _hvt82, hvt102, _hvt182] from hyp hvt_d2
    v5_ipm_do (prog_enter; prog_steps)
    ipm update hraw consuming [hbf_d] by boxedFut16Self_to_raw m.Block localRegFut a.identityStorePtr 1#8
    dsimp only [BoxedFutRawOwn]
    ipm have [pure hne_fut, hfu16, hfblk16] from hyp hraw
    mdp_exec 1, 5, 3, 0, E.deallocOk localRegFut 16 paR saR, freeBlockNoRefundSpec,
      [hfu16, hfblk16, hh_d] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, hne_fut.1⟩
      ipm frame
    ipm intro hh_d'
    dsimp only [wpOps]; v5_ipm_do prog_term
    ipm goal apply hyp hk_d; ipm frame
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do (prog_enter; prog_steps)
    mdp_ind 6, 1, 0, E.hs.fut_drop_noop_ok, noopRetSpec, [] by
      ipm goal pure
    ipm intro _
    dsimp only [wpOps]; v5_ipm_do prog_term
    ipm have [hctx_d, hvt_d] consuming [hctx_d] by heldCtx_proj E.hs.vt_get_local_reg
    dsimp only [DynFutureVtableLoaded]
    ipm have [_hp, _hvt0, hvt8, _hvt10, _hvt18] from hyp hvt_d
    v5_ipm_do (prog_enter; prog_steps_block)
    ipm have [hctx_d, hvt_d2] consuming [hctx_d] by heldCtx_proj E.hs.vt_get_local_reg
    dsimp only [DynFutureVtableLoaded]
    ipm have [_hp2, _hvt02, _hvt82, hvt102, _hvt182] from hyp hvt_d2
    v5_ipm_do (prog_enter; prog_steps)
    ipm update hraw consuming [hbf_d] by boxedFut16Self_to_raw m.Block localRegFut a.identityStorePtr 1#8
    dsimp only [BoxedFutRawOwn]
    ipm have [pure hne_fut, hfu16, hfblk16] from hyp hraw
    mdp_exec 1, 5, 3, 0, E.deallocOk localRegFut 16 paR saR, freeBlockNoRefundSpec,
      [hfu16, hfblk16, hh_d] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, hne_fut.1⟩
      ipm frame
    ipm intro hh_d'
    dsimp only [wpOps]; v5_ipm_do prog_term
    ipm goal apply hyp hk_d; ipm frame

set_option maxHeartbeats 800000 in
/-- Steps `b138..b142 -> b235` (`mdp_ppi_ok_from_b235`) -> `b243`: sets `localRegistrationId` and
`remoteRegistrationId`, copies `SessionStructure` to `ab 0 + 0x3f0`, calls `SessionRecord::promote_state`,
reads `PreKeyOffsets` fields from `PreKeySignalMessageOwn`, deallocates `KemKeyPairOwn (a.futPtr + 0x718)`,
and exits into Stage B `b243`. -/
private theorem mdp_b138_promote_to_b243 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) {pa sa : Nat} {dqCt : Dfrac} {localRegId : BitVec 32}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {ourSpkKp : KeyPair} {kpkPub kpkSec : List (BitVec 8)}
    {bobSd0 : ProtoSessionData} {curr' : Option ProtoSessionData} {Frame : SepProp}
    {w88 wB0 wD0 : BitVec 64}
    (ha : MdpArgsValid a)
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa)
    (hacb : pops.archiveCurrBounded curr')
    (hkp : pm.kyberPayload = some kp)
    (hok : ∀ (paP saP : Nat) (pko20 : List (BitVec 8)),
      MdpPko20Match (some (kp.preKeyId, pm.signedPreKeyId)) pm.preKeyId pko20 →
      pa - pops.callPhys ≤ paP → sa - pops.callSlots ≤ saP →
      ctx ∗
        ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full (pops.promotePrev [] curr')
          (some { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId }) ∗
        ptsToUninit (a.futPtr + 0x250#64) 8 ∗
        ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
        ptsToUninit (a.futPtr + 0x26c#64) 0x2c ∗
        ptsToUninit (a.futPtr + 0x298#64) 20 ∗
        ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        ptsToUninit (ab 0) 0xb0 ∗
        ptsToU64 (ab 0 + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToUninit (ab 0 + 0xb8#64) 0xbc8 ∗
        m.Heap paP saP ∗ Frame ⊢
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 243
        [.int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64), .int .w64 a.remoteAddrPtr,
         .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64), .int .w64 0#64,
         .int .w64 resultOkNeg2Word, .int .w64 a.pollSretPtr]) :
    (ctx ∗
     ptsToUninit a.pollSretPtr 48 ∗
     ptsToUninit a.futPtr 0x70 ∗
     MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
     SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗
     ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
     ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
     ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
     MdpPpiEnv pl a ∗
     KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
     ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
     ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
     ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
     ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
     ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
     SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd0 ∗
     ptsToU64 (a.futPtr + 0x650#64) .full (a.futPtr + 0x4f8#64) ∗
     ptsToUninit (a.futPtr + 0x658#64) 0xc0 ∗
     KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec ∗
     ptsToUninit (a.futPtr + 0x738#64) 0xa0 ∗
     PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
     ptsToUninit (ab 0) 0x88 ∗
     ptsToU64 (ab 0 + 0x88#64) .full w88 ∗
     ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
     ptsToUninit (ab 0 + 0x98#64) 0x18 ∗
     ptsToU64 (ab 0 + 0xb0#64) .full wB0 ∗
     ptsToUninit (ab 0 + 0xb8#64) 0x18 ∗
     ptsToU64 (ab 0 + 0xd0#64) .full wD0 ∗
     ptsToUninit (ab 0 + 0xd8#64) 0xba8 ∗
     m.Heap pa sa ∗ Frame) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 138
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
       .int .w64 (localRegId.zeroExtend 64), .int .w64 (a.futPtr + 0x4f2#64)] := by
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hfut_ne : a.futPtr + 0xe0#64 ≠ 0#64 := by
    have h1 := ha.2.2.2.1; have h2 := ha.2.2.2.2.2.1; bv_omega
  have hfut_al : (a.futPtr + 0xe0#64).toNat % 8 = 0 := by
    have h1 := ha.2.2.2.2.1; have h2 := ha.2.2.2.2.2.1; bv_omega
  have h3f0_344 : (ab 0 + 0x3f0#64).toNat + 344 ≤ 2 ^ 64 := ab0_bound hab (off := 0x3f0) (len := 344) (by omega)
  ipm enter as [hctx, hsret, hf0, hargs, hrec, h250, h2c0, h2c1, henv, hspk, h3d8,
                h488, h4f1, h4f2, h4f3, hss, hf650, hf658, hkem, hf738, hpm,
                hu00_88, hs88, hs90, hu98_18, hsb0, hub8_18, hsd0, hud8, hheap, hframe]
  dsimp only [MdpPpiEnv]
  ipm have [he0, he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11, he12, he13, he14, he15, he16] from hyp henv
  -- Borrow regIds from SessionStructureOwn and pko fields from PreKeySignalMessageOwn
  let bobSd1 : ProtoSessionData :=
    { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId }
  ipm have [hrem_reg, hloc_reg, hss_reg_w] consuming [hss] by
    sessionStructure_regIds_lens m.Block (a.futPtr + 0x4f8#64) bobSd0 pm.registrationId localRegId
  ipm have ⟨pure d0, pure d1, pure kpCtPtr, pure hpko_p, hd0, hd1, hkp_ct, hkp_id, hpm_reg, hpm_spk, hpm_w⟩ consuming [hpm] by
    pksm_pko_lens m.Block a.ctPtr dqCt pm kp innerAddrs hkp
  -- Reclaim hrem_reg and hloc_reg for b138 stores (str w23, [x8, #0x154] and str w8, [x19, #0x648])
  ipm have hrem_reg consuming [hrem_reg] by
    Entails.of_eq (congrArg (fun p => ptsToU32 p .full _) (by bv_omega : (a.futPtr + 0x4f8#64) + 0x150#64 = a.futPtr + 0x648#64))
  -- Step b138 up to `bl memcpy` (sym=0 cc=3 3->1)!
  v5_ipm_do (prog_enter; prog_steps)
  -- Stores: H (a.futPtr + 0x648 = pm.registrationId), H1 ((a.futPtr + 0x4f8) + 0x154 = localRegId)
  ipm have hrem_reg' consuming [H] by
    Entails.of_eq (show ptsTo (a.futPtr + 0x648#64) .full (Val.encodeLE .w32 (.int .w32 pm.registrationId)) =
        ptsToU32 ((a.futPtr + 0x4f8#64) + 0x150#64) .full pm.registrationId by
      rw [show a.futPtr + 0x648#64 = (a.futPtr + 0x4f8#64) + 0x150#64 by bv_omega]; rfl)
  ipm have hloc_reg' consuming [H1] by
    (show ptsTo ((a.futPtr + 0x4f8#64) + 0x154#64) .full (leBytes32 localRegId) ⊢
        ptsToU32 ((a.futPtr + 0x4f8#64) + 0x154#64) .full localRegId from Entails.rfl)
  have hreg_re :
      (ptsToU32 ((a.futPtr + 0x4f8#64) + 0x150#64) .full pm.registrationId ∗
       ptsToU32 ((a.futPtr + 0x4f8#64) + 0x154#64) .full localRegId ∗
       ((ptsToU32 ((a.futPtr + 0x4f8#64) + 0x150#64) .full pm.registrationId ∗
         ptsToU32 ((a.futPtr + 0x4f8#64) + 0x154#64) .full localRegId) -∗
         SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd1)) ⊢
      SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd1 :=
    Entails.trans (by sep_perm)
      (sepImp_mp_swap (ptsToU32 ((a.futPtr + 0x4f8#64) + 0x150#64) .full pm.registrationId ∗
        ptsToU32 ((a.futPtr + 0x4f8#64) + 0x154#64) .full localRegId) _)
  ipm have hss1 consuming [hrem_reg', hloc_reg', hss_reg_w] by hreg_re
  -- Relocate bobSd1 (a.futPtr + 0x4f8 -> ab 0 + 0x3f0) and run memcpy!
  ipm have ⟨pure bs344, pure hbs344, hss_bs, hss_reloc_w⟩ consuming [hss1] by
    reloc_sessionStructure m.Block .full bobSd1 (a.futPtr + 0x4f8#64) (ab 0 + 0x3f0#64) h3f0_344
  ipm have [hud8_318, hu3f0_r] consuming [hud8] by u_split_ab (ab 0) 0xd8 0x318 0x890 0x3f0
  ipm have [hu3f0_344, hu548_738] consuming [hu3f0_r] by u_split_ab (ab 0) 0x3f0 344 0x738 0x548
  mdp_exec 0, 3, 3, 1, E.memcpyOk .full bs344,
    memcpyUninitSpec, [hu3f0_344, hss_bs] by
    ipm goal split left []
    · ipm goal pure; exact ⟨hbs344, h3f0_344, by bv_omega⟩
    ipm frame
  ipm intro pure _rMc; ipm intro [hss_dst_bs, hss_src_bs, pure _]
  ipm have hss_dst consuming [hss_dst_bs, hss_reloc_w] by sepImp_mp_swap _ _
  -- Step to `bl SessionRecord::promote_state` (sym=12 cc=14 2->1)!
  v5_ipm_do prog_steps
  mdp_exec 12, 14, 2, 1,
    E.hproto.session_record_promote_state_ok (a.futPtr + 0xe0#64) (ab 0 + 0x3f0#64) [] curr' bobSd1 pa sa,
    sessionRecordPromoteStateSpec, [hrec, hss_dst, hheap] by
    ipm goal split left []
    · ipm goal pure; exact ⟨rfl, rfl, hfut_ne, hfut_al, hacb, hpa, hsa⟩
    ipm frame
  ipm intro pure _rPs; ipm intro ⟨pure paP, pure saP, pure hpaP, hrec', hu3f0_344', hheap'⟩
  -- Unpack KemKeyPairOwn (a.futPtr + 0x718) for b138..b141 deallocs!
  dsimp only [KemKeyPairOwn, RustBoxSliceOwn]
  ipm have [pure hkem_p, hek_box, hdk_box] from hyp hkem
  ipm have ⟨pure ekPtr, pure hek_p, hek_p0, hek_l0, hek_body⟩ from hyp hek_box
  ipm have ⟨pure dkPtr, pure hdk_p, hdk_p0, hdk_l0, hdk_body⟩ from hyp hdk_box
  have hek_b_eq :
      (if kpkPub.length = 0 then emp else ptsTo ekPtr .full kpkPub ∗ if Dfrac.full = Dfrac.full then m.Block ekPtr kpkPub.length else emp) =
      (ptsTo ekPtr .full kpkPub ∗ m.Block ekPtr 1568) := by
    simp only [hkem_p.2.1, show (1568 : Nat) ≠ 0 by decide, ↓reduceIte]
  have hdk_b_eq :
      (if kpkSec.length = 0 then emp else ptsTo dkPtr .full kpkSec ∗ if Dfrac.full = Dfrac.full then m.Block dkPtr kpkSec.length else emp) =
      (ptsTo dkPtr .full kpkSec ∗ m.Block dkPtr 3168) := by
    simp only [hkem_p.2.2, show (3168 : Nat) ≠ 0 by decide, ↓reduceIte]
  ipm have [hek_bs, hek_blk] consuming [hek_body] by Entails.of_eq hek_b_eq
  ipm have [hdk_bs, hdk_blk] consuming [hdk_body] by Entails.of_eq hdk_b_eq
  ipm have hek_l0' consuming [hek_l0] by
    Entails.of_eq (show ptsToU64 ((a.futPtr + 0x718#64) + 8#64) .full (BitVec.ofNat 64 kpkPub.length) =
        ptsToU64 (a.futPtr + 0x720#64) .full 1568#64 by
      rw [show (a.futPtr + 0x718#64) + 8#64 = a.futPtr + 0x720#64 by bv_omega, hkem_p.2.1])
  ipm have hdk_p0' consuming [hdk_p0] by
    Entails.of_eq (show ptsToU64 ((a.futPtr + 0x718#64) + 16#64) .full dkPtr =
        ptsToU64 (a.futPtr + 0x728#64) .full dkPtr by
      rw [show (a.futPtr + 0x718#64) + 16#64 = a.futPtr + 0x728#64 by bv_omega])
  ipm have hdk_l0' consuming [hdk_l0] by
    Entails.of_eq (show ptsToU64 (((a.futPtr + 0x718#64) + 16#64) + 8#64) .full (BitVec.ofNat 64 kpkSec.length) =
        ptsToU64 (a.futPtr + 0x730#64) .full 3168#64 by
      rw [show ((a.futPtr + 0x718#64) + 16#64) + 8#64 = a.futPtr + 0x730#64 by bv_omega, hkem_p.2.2])
  -- Reclaim hs88 (overwritten at b138 +0xb78) and hsd0 (overwritten at b140 +0xb90)
  v5_ipm_do (repeat prog_pure)
  ipm update hu88_8 consuming [hs88] by u_reclaim8 _ _
  ipm update hud0_8 consuming [hsd0] by u_reclaim8 _ _
  -- Finish b138 (reads pko fields, stores `cset ne` = 1#64 at sp+0x88, cbz 1568 -> false -> b139)!
  v5_ipm_do prog_steps_block
  ipm have hs88' consuming [H] by
    Entails.of_eq (show ptsTo (ab 0 + 0x88#64) .full
        (Val.encodeLE .w64 (.int .w64 (BitVec.zeroExtend 64 (if (kpCtPtr == 0#64) = true then 0#32 else 1#32)))) =
        ptsToU64 (ab 0 + 0x88#64) .full 1#64 by
      have h0 : (kpCtPtr == 0#64) = false := beq_false_of_ne hpko_p.1
      rw [h0]; rfl)
  -- b139: rust_dealloc(ekPtr, 1568, 1) -> b140
  v5_ipm_do (prog_enter; prog_steps)
  ipm update hek_u consuming [hek_bs] by forget_ptsTo_len ekPtr kpkPub 1568 hkem_p.2.1
  mdp_exec 1, 5, 3, 0, E.deallocOk ekPtr 1568 paP saP, freeBlockNoRefundSpec,
    [hek_u, hek_blk, hheap'] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, hek_p.2.2.1⟩
    ipm frame
  ipm intro hheap'
  dsimp only [wpOps]; v5_ipm_do prog_term
  -- b140: str x21, [sp, #0xd0]; cbz 3168 -> false -> b141
  v5_ipm_do (prog_enter; prog_steps_block)
  ipm have hsd0' consuming [H] by (show _ ⊢ ptsToU64 (ab 0 + 0xd0#64) .full (pm.signedPreKeyId.zeroExtend 64) from Entails.rfl)
  -- b141: rust_dealloc(dkPtr, 3168, 1) -> b142
  v5_ipm_do (prog_enter; prog_steps)
  ipm update hdk_u consuming [hdk_bs] by forget_ptsTo_len dkPtr kpkSec 3168 hkem_p.2.2
  mdp_exec 1, 5, 3, 0, E.deallocOk dkPtr 3168 paP saP, freeBlockNoRefundSpec,
    [hdk_u, hdk_blk, hheap'] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, hdk_p.2.2.1⟩
    ipm frame
  ipm intro hheap'
  dsimp only [wpOps]; v5_ipm_do prog_term
  -- Step b142 (overwrites a.futPtr + 0x4f1 with 0#8) -> b235!
  v5_ipm_do (prog_enter; prog_steps_block)
  ipm have h4f1' consuming [H] by (show _ ⊢ ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 from Entails.rfl)
  -- Now at b235! Reassemble PreKeySignalMessageOwn, reclaim futPtr + 0x398..0x7d8 and stack 0x88, apply mdp_ppi_ok_from_b235!
  have : ∀ args, AtomSep.IPM.ElimBupd
      (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
        { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
        { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 235 args) :=
    fun _ => ⟨ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (fuel := 16) (by decide +kernel)⟩
  have hpm_re :
      (ptsToU32 (a.ctPtr + 0x78#64) dqCt d0 ∗
       ptsToU32 (a.ctPtr + 0x7c#64) dqCt d1 ∗
       ptsToU64 (a.ctPtr + 0x90#64) dqCt kpCtPtr ∗
       ptsToU32 (a.ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
       ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
       ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
       ((ptsToU32 (a.ctPtr + 0x78#64) dqCt d0 ∗
         ptsToU32 (a.ctPtr + 0x7c#64) dqCt d1 ∗
         ptsToU64 (a.ctPtr + 0x90#64) dqCt kpCtPtr ∗
         ptsToU32 (a.ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
         ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
         ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId) -∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs)) ⊢
      PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs :=
    Entails.trans (by sep_perm)
      (sepImp_mp_swap (ptsToU32 (a.ctPtr + 0x78#64) dqCt d0 ∗
        ptsToU32 (a.ctPtr + 0x7c#64) dqCt d1 ∗
        ptsToU64 (a.ctPtr + 0x90#64) dqCt kpCtPtr ∗
        ptsToU32 (a.ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
        ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId) _)
  ipm have hpm_back consuming [hd0, hd1, hkp_ct, hkp_id, hpm_reg, hpm_spk, hpm_w] by hpm_re
  ipm update u398 consuming [hspk] by u_reclaim_keyPair (a.futPtr + 0x398#64) ourSpkKp
  ipm have u398_60 consuming [u398, h3d8] by Entails.of_eq (uninit_merge_off a.futPtr 0x398 0x40 0x20 0x3d8 0x60)
  ipm update u4f1 consuming [h4f1'] by u_reclaim1 _ _
  ipm have u488_6a consuming [h488, u4f1] by Entails.of_eq (uninit_merge_off a.futPtr 0x488 0x69 1 0x4f1 0x6a)
  ipm update u4f8 consuming [hss_src_bs] by forget_ptsTo_len (a.futPtr + 0x4f8#64) bs344 344 hbs344
  ipm update u650 consuming [hf650] by u_reclaim8 _ _
  ipm update u718 consuming [hek_p0] by u_reclaim8 _ _
  ipm update u720 consuming [hek_l0'] by u_reclaim8 _ _
  ipm update u728 consuming [hdk_p0'] by u_reclaim8 _ _
  ipm update u730 consuming [hdk_l0'] by u_reclaim8 _ _
  ipm have uf_a consuming [h4f3, u4f8] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 5 344 0x4f8 0x15d)
  ipm have uf_b consuming [uf_a, u650] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 0x15d 8 0x650 0x165)
  ipm have uf_c consuming [uf_b, hf658] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 0x165 0xc0 0x658 0x225)
  ipm have uf_d consuming [uf_c, u718] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 0x225 8 0x718 0x22d)
  ipm have uf_e consuming [uf_d, u720] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 0x22d 8 0x720 0x235)
  ipm have uf_f consuming [uf_e, u728] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 0x235 8 0x728 0x23d)
  ipm have uf_g consuming [uf_f, u730] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 0x23d 8 0x730 0x245)
  ipm have u4f3_all consuming [uf_g, hf738] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 0x245 0xa0 0x738 0x2e5)
  ipm update u88 consuming [hs88'] by u_reclaim8 _ _
  ipm have hu00_90 consuming [hu00_88, u88] by Entails.of_eq (uninit_merge_0 (ab 0) 0x88 8 0x90)
  ipm have hud8_470 consuming [hud8_318, hu3f0_344'] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x318 344 0x3f0 0x470)
  ipm have hud8_ba8 consuming [hud8_470, hu548_738] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x470 0x738 0x548 0xba8)
  -- Construct pko20 and prove MdpPko20Match + word equations for mdp_ppi_ok_from_b235!
  let pko20 : List (BitVec 8) :=
    leBytes32 d0 ++ (leBytes32 d1 ++ (leBytes32 1#32 ++ (leBytes32 kp.preKeyId ++ leBytes32 pm.signedPreKeyId)))
  obtain ⟨hpko_len, hpko0, hpko1, hpko2, hpko3, hpko4⟩ := pko20_words d0 d1 1#32 kp.preKeyId pm.signedPreKeyId
  have hw01 : word64OfBytesLE pko20 0 =
      (d0.zeroExtend 64 ||| (d1.zeroExtend 64 <<< 32)) := by
    dsimp only [pko20]
    rw [← List.append_assoc, ← (pair32_word64_bytes d0 d1).2.2, word64_append_left]
  have hw23 : word64OfBytesLE (pko20.drop 8) 0 =
      ((1#32 : BitVec 32).zeroExtend 64 ||| (kp.preKeyId.zeroExtend 64 <<< 32)) := by
    have hd8 : pko20.drop 8 = leBytes32 1#32 ++ (leBytes32 kp.preKeyId ++ leBytes32 pm.signedPreKeyId) := by
      dsimp only [pko20]; rw [← List.append_assoc, List.drop_left' (by simp)]
    rw [hd8, ← List.append_assoc, ← (pair32_word64_bytes 1#32 kp.preKeyId).2.2, word64_append_left]
  have hpko_match : MdpPko20Match (some (kp.preKeyId, pm.signedPreKeyId)) pm.preKeyId pko20 := by
    refine ⟨hpko_len, ?_, hpko2, hpko3, hpko4⟩
    cases hpre : pm.preKeyId with
    | none => rw [hpre] at hpko_p; rw [hpko0, hpko_p.2]
    | some id => rw [hpre] at hpko_p; exact ⟨by rw [hpko0, hpko_p.2.1], by rw [hpko1, hpko_p.2.2]⟩
  have h235 := mdp_ppi_ok_from_b235 E ab retPost tailPost a (pops.promotePrev [] curr') (some bobSd1)
    0#64 (kp.preKeyId.zeroExtend 64) 0#64 (d1.zeroExtend 64) (d0.zeroExtend 64) 1#64 wB0 (pm.signedPreKeyId.zeroExtend 64)
    (pko20 := pko20) hpko_len
    (by rw [hw01]; bv_solve) (by rw [hw01]; bv_solve)
    (by rw [hw23]; bv_solve) (by rw [hw23]; bv_solve)
    (by rw [hpko4]; bv_solve)
  dsimp only [mdpWpBlock, MdpPpiFutErrOwn, MdpPpiEnv] at h235
  ipm goal apply by h235
  ipm goal split left [hf0, hargs, hrec', h250, h2c0, h2c1,
                       he0, he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11, he12, he13, he14, he15, he16,
                       u398_60, u488_6a, h4f2, u4f3_all]; · ipm frame
  ipm goal split left [hu00_90]; · ipm goal exact hu00_90
  ipm goal split left [hs90]; · ipm goal exact hs90
  ipm goal split left [hu98_18]; · ipm goal exact hu98_18
  ipm goal split left [hsb0]; · ipm goal exact hsb0
  ipm goal split left [hub8_18]; · ipm goal exact hub8_18
  ipm goal split left [hsd0']; · ipm goal exact hsd0'
  ipm goal split left [hud8_ba8]; · ipm goal exact hud8_ba8
  ipm intro [o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13]
  have h243 := hok paP saP pko20 hpko_match hpaP.1 hpaP.2
  dsimp only [mdpWpBlock] at h243
  ipm goal apply by h243
  ipm frame

set_option maxHeartbeats 800000 in
/-- Steps `b120` (`+0x0994`): polls `get_local_registration_id` (`localRegFut`), drops/frees the
future (`b133..b136`), and routes:
- `evalGetLocalRegId = none` -> `b196` (`drop_glue<SessionStructure>`) -> `b224` (`mdp_ppi_err_drop_kem_b224`) -> `retPost []`;
- `evalGetLocalRegId = some localRegId` -> `b138..b142 -> b235` -> `b243`. -/
theorem mdp_ppi_local_reg_and_promote_b120 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) {pa sa : Nat} {localRegFut : BitVec 64} {dqCt dqIdOwn dqFs : Dfrac}
    {tree : FsTree} {chIdOwn : DirChanges}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {ourSpkKp : KeyPair} {kpkPub kpkSec : List (BitVec 8)}
    {bobSd0 : ProtoSessionData} {curr' : Option ProtoSessionData} {Frame : SepProp}
    (ha : MdpArgsValid a)
    (hpa : pops.callPhys + sops.pollPhys ≤ pa) (hsa : pops.callSlots + sops.pollSlots ≤ sa)
    (hacb : pops.archiveCurrBounded curr')
    (hkp : pm.kyberPayload = some kp)
    (hv_reg : DirValidRead tree [] chIdOwn regIdFileBytes)
    (herr : ∀ (paE saE : Nat),
      evalGetLocalRegId tree.entries chIdOwn = none →
      pa - sops.pollPhys ≤ paE → sa - sops.pollSlots ≤ saE →
      PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
        ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit (ab 0) 3200 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap paE saE ∗ Frame ⊢ retPost [])
    (hok : ∀ (localRegId : BitVec 32) (paP saP : Nat) (pko20 : List (BitVec 8)),
      evalGetLocalRegId tree.entries chIdOwn = some localRegId →
      MdpPko20Match (some (kp.preKeyId, pm.signedPreKeyId)) pm.preKeyId pko20 →
      pa - (pops.callPhys + sops.pollPhys) ≤ paP → sa - (pops.callSlots + sops.pollSlots) ≤ saP →
      ctx ∗
        ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full (pops.promotePrev [] curr')
          (some { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId }) ∗
        ptsToUninit (a.futPtr + 0x250#64) 8 ∗
        ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
        ptsToUninit (a.futPtr + 0x26c#64) 0x2c ∗
        ptsToUninit (a.futPtr + 0x298#64) 20 ∗
        ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗
        ptsToUninit (ab 0) 0xb0 ∗
        ptsToU64 (ab 0 + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToUninit (ab 0 + 0xb8#64) 0xbc8 ∗
        m.Heap paP saP ∗ Frame ⊢
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 243
        [.int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64), .int .w64 a.remoteAddrPtr,
         .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64), .int .w64 0#64,
         .int .w64 resultOkNeg2Word, .int .w64 a.pollSretPtr]) :
    (ctx ∗
     ptsToUninit a.pollSretPtr 48 ∗
     ptsToUninit a.futPtr 0x70 ∗
     MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
     SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗
     ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
     ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
     ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
     MdpPpiEnv pl a ∗
     KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
     ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
     ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
     ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
     ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
     ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
     SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd0 ∗
     ptsToU64 (a.futPtr + 0x650#64) .full (a.futPtr + 0x4f8#64) ∗
     ptsToUninit (a.futPtr + 0x658#64) 0xc0 ∗
     KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec ∗
     ptsToUninit (a.futPtr + 0x738#64) 0x50 ∗
     ptsToU64 (a.futPtr + 0x788#64) .full localRegFut ∗
     ptsToU64 (a.futPtr + 0x790#64) .full (pl.atomAddr getLocalRegistrationIdFutVtAtom.id) ∗
     ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗
     BoxedFuture16SelfOwn m.Block localRegFut a.identityStorePtr 0#8 ∗
     PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
     DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
     openatCap ∗ fsTreeOwn dqFs tree ∗
     ptsToUninit (ab 0) 0x90 ∗
     ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
     ptsToUninit (ab 0 + 0x98#64) 0x10 ∗
     ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
     ptsToUninit (ab 0 + 0xb0#64) 8 ∗
     ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
     ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
     ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
     ptsToUninit (ab 0 + 0xd0#64) 8 ∗
     ptsToUninit (ab 0 + 0xd8#64) 0xba8 ∗
     m.Heap pa sa ∗ Frame) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 120
      [.int .w64 localRegFut, .int .w64 (pl.atomAddr getLocalRegistrationIdFutVtAtom.id),
       .int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
       .int .w64 (a.futPtr + 0x390#64), .int .w64 (a.futPtr + 0x4f2#64)] := by
  have h3f0_al : (ab 0 + 0x3f0#64).toNat % 8 = 0 := ab0_mod8 hab (by decide) (by omega)
  have h3f0_48 : (ab 0 + 0x3f0#64).toNat + 48 ≤ 2 ^ 64 := ab0_bound hab (off := 0x3f0) (len := 48) (by omega)
  ipm enter as [hctx, hsret, hf0, hargs, hrec, h250, h2c0, h2c1, henv, hspk, h3d8,
                h488, h4f1, h4f2, h4f3, hss, hf650, hf658, hkem, hf738, hf788, hf790, hf798, hbf,
                hpm, hdirId, hopen, hfs,
                hu00_90, hs90, hu98_10, hsa8, hub0_8, hsb8, hsc0, hsc8, hud0_8, hud8, hheap, hframe]
  ipm have hctx_h consuming [hctx] by (show ctx ⊢ HeldCtx ctx from Entails.rfl)
  ipm have [hctx_h, hvt] consuming [hctx_h] by heldCtx_proj E.hs.vt_get_local_reg
  dsimp only [DynFutureVtableLoaded]
  ipm have [_hp, _hvt0, _hvt8, _hvt10, hvt18] from hyp hvt
  -- Split ab 0 + 0xd8 (0xba8) -> 0x318 + 48 (at 0x3f0) + 0x860 (at 0x420)
  ipm have [hud8_318, hu3f0_r] consuming [hud8] by u_split_ab (ab 0) 0xd8 0x318 0x890 0x3f0
  ipm have [hu3f0_48, hu420_860] consuming [hu3f0_r] by u_split_ab (ab 0) 0x3f0 48 0x860 0x420
  -- Poll localRegFut at b120!
  v5_ipm_do (prog_enter; prog_steps)
  mdp_ind_sret 1, 2,
    E.hs.poll_get_local_reg_ok (ab 0 + 0x3f0#64) localRegFut a.identityStorePtr dqIdOwn dqFs tree chIdOwn pa sa,
    getLocalRegistrationIdPollSpec, [hu3f0_48, hbf, hdirId, hopen, hfs, hheap] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, h3f0_al, h3f0_48, hv_reg, by omega, by omega⟩
    ipm frame
  ipm intro ⟨pure paR, pure saR, pure hpR, hres, hbf, hdirId, hopen, hfs, hheap⟩
  -- Split ab 0 (0x90) -> 0x70 + 8 + 0x10 + 8, reclaim hs90/hsb8 (overwritten by stp in b133)
  ipm have [hu00_70, hu70_r] consuming [hu00_90] by u_split (p := ab 0) (k := 0x90) (m := 0x70) (n := 0x20) (by decide) rfl
  ipm have [hu70_8, hu78_r] consuming [hu70_r] by u_split_ab (ab 0) 0x70 8 0x18 0x78
  ipm have [hu78_10, hu88_8] consuming [hu78_r] by u_split_ab (ab 0) 0x78 0x10 8 0x88
  v5_ipm_do (repeat prog_pure)
  ipm update hu90_8 consuming [hs90] by u_reclaim8 _ _
  ipm update hub8_8 consuming [hsb8] by u_reclaim8 _ _
  cases hlr : evalGetLocalRegId tree.entries chIdOwn with
  | none =>
    dsimp only [PollReadyU32ResultOwn]
    ipm have ⟨pure w0, pure tail40, pure hw0, hspe_w0, hspe_t40, hspe_w⟩ consuming [hres] by
      relocHead_speAny m.Block (ab 0 + 0x3f0#64) (a.futPtr + 0x250#64)
        (by have hlt := ha.2.2.2.2.2.1; bv_omega)
    -- Step b120 branch (w0 + 3 == 0 -> false -> b133)
    v5_ipm_do prog_steps_block
    have hne3 : (w0 + 3#64 == 0#64) = false := by
      cases h0 : (w0 + 3#64 == 0#64)
      · rfl
      · exfalso; have heq : w0 + 3#64 = 0#64 := LawfulBEq.eq_of_beq h0; apply hw0.1.2; bv_omega
    rw [hne3]; simp only [Bool.not_false, ↓reduceIte]
    -- Split tail40 for b133 loads: u32 @ 0x3f8, u32 @ 0x3fc, u64 @ 0x400, 0x408, 0x410, 0x418
    have h40_sp := split_tail40_words5 ((ab 0 + 0x3f0#64) + 8#64) hw0.2
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40_sp
    ipm have hspe_t40 consuming [hspe_t40] by
      Entails.of_eq (congrArg (fun p => ptsTo p .full tail40) (by bv_omega : (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64))
    ipm have [ht0, ht1, ht2, ht3, ht4] consuming [hspe_t40] by Entails.of_eq h40_sp
    have ht0_sp : ptsToU64 (ab 0 + 0x3f8#64) .full (word64OfBytesLE tail40 0) =
        (ptsToU32 (ab 0 + 0x3f8#64) .full ((word64OfBytesLE tail40 0).truncate 32) ∗
         ptsToU32 (ab 0 + 0x3fc#64) .full ((word64OfBytesLE tail40 0 >>> 32).truncate 32)) := by
      have h1 := (pair32_word64_bytes ((word64OfBytesLE tail40 0).truncate 32) ((word64OfBytesLE tail40 0 >>> 32).truncate 32)).2.2
      have hw : (((word64OfBytesLE tail40 0).truncate 32).zeroExtend 64 |||
          (((word64OfBytesLE tail40 0 >>> 32).truncate 32).zeroExtend 64 <<< 32)) = word64OfBytesLE tail40 0 := by bv_solve
      rw [hw] at h1
      dsimp only [ptsToU64, ptsToU32]
      rw [h1, AtomSep.ptsTo_append (addr := ab 0 + 0x3f8#64) (dq := .full) (by simp),
          show BitVec.ofNat 64 (leBytes32 _).length = 4#64 from rfl,
          show (ab 0 + 0x3f8#64) + 4#64 = ab 0 + 0x3fc#64 by bv_omega]
    ipm have [ht0_lo, ht0_hi] consuming [ht0] by Entails.of_eq ht0_sp
    -- Project vtable[0] and step b133!
    ipm have [hctx_h, hvt'] consuming [hctx_h] by heldCtx_proj E.hs.vt_get_local_reg
    dsimp only [DynFutureVtableLoaded]
    ipm have [_hp', hvt0', _hvt8', _hvt10', _hvt18'] from hyp hvt'
    v5_ipm_do (prog_enter; prog_steps_block)
    -- Stores in reverse: H (0xd0, t2), H1 (0xb8, futPtr+0x390), H11 (0xb0, t4),
    -- H111 (0x90, futPtr+0x398), H1111 (0x88, t1), H11111 (0x70, w0)
    ipm have hs_d0 consuming [H] by (show _ ⊢ ptsToU64 (ab 0 + 0xd0#64) .full (word64OfBytesLE (tail40.drop 16) 0) from Entails.rfl)
    ipm have hs_b8 consuming [H1] by (show _ ⊢ ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) from Entails.rfl)
    ipm have hs_b0 consuming [H11] by (show _ ⊢ ptsToU64 (ab 0 + 0xb0#64) .full (word64OfBytesLE (tail40.drop 32) 0) from Entails.rfl)
    ipm have hs_90 consuming [H111] by (show _ ⊢ ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) from Entails.rfl)
    ipm have hs_88 consuming [H1111] by (show _ ⊢ ptsToU64 (ab 0 + 0x88#64) .full (word64OfBytesLE (tail40.drop 8) 0) from Entails.rfl)
    ipm have hs_70 consuming [H11111] by (show _ ⊢ ptsToU64 (ab 0 + 0x70#64) .full w0 from Entails.rfl)
    -- Drop & free localRegFut (b134? -> b135 -> b136 -> b137)!
    have hdrop := mdp_drop_local_reg_fut_b134_b137 E (ab := ab) retPost tailPost a localRegFut
      (word64OfBytesLE (tail40.drop 24) 0)
      (((word64OfBytesLE tail40 0 >>> 32).truncate 32).zeroExtend 64)
      (((word64OfBytesLE tail40 0).truncate 32).zeroExtend 64) paR saR
    dsimp only [mdpWpBlock] at hdrop
    ipm goal apply by hdrop
    ipm goal split left [hctx_h]; · ipm goal exact hctx_h
    ipm goal split left [hbf]; · ipm goal exact hbf
    ipm goal split left [hheap]; · ipm goal exact hheap
    ipm intro [hctx_h, hheap]
    -- Step b137 (cmn w0, #2 -> false -> b196) -> b196 (drop_glue<SessionStructure> sym=2 cc=9 1->1) -> b224!
    v5_ipm_do (prog_enter; prog_steps_block)
    have hne2 : (w0 + 2#64 == 0#64) = false := by
      cases h0 : (w0 + 2#64 == 0#64)
      · rfl
      · exfalso; have heq : w0 + 2#64 = 0#64 := LawfulBEq.eq_of_beq h0; apply hw0.1.1; dsimp only [resultOkNeg2Word]; bv_omega
    rw [hne2]; simp only [Bool.not_false, ↓reduceIte]
    v5_ipm_do (prog_enter; prog_steps)
    mdp_exec 2, 9, 1, 1, E.dropGlueSSOk (a.futPtr + 0x4f8#64) bobSd0 paR saR,
      dropGlueSessionStructureSpec, [hss, hheap] by
      ipm goal split left []; · ipm goal pure; exact rfl
      ipm frame
    ipm intro pure _rDg; ipm intro [hu4f8_344, hheap']
    dsimp only [wpOps]; v5_ipm_do prog_term
    -- Now at b224! Reclaim futPtr + 0x4f3..0x718, 0x738..0x7d8, stack 0x3f0..0x420, 0xa8/0xb8/0xc0/0xc8!
    have : ∀ args, AtomSep.IPM.ElimBupd
        (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
          { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
          { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 224 args) :=
      fun _ => mdp_wpBlock_elimBupd_of_pures_load
        [(.const .w64 1824#64, []), (.bin .add .w64, [9, 0])] .w64 0 _ (by rfl) (by rfl)
    ipm update u650 consuming [hf650] by u_reclaim8 _ _
    ipm have uf_a consuming [h4f3, hu4f8_344] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 5 344 0x4f8 0x15d)
    ipm have uf_b consuming [uf_a, u650] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 0x15d 8 0x650 0x165)
    ipm have uf4f3_225 consuming [uf_b, hf658] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 0x165 0xc0 0x658 0x225)
    ipm update u788 consuming [hf788] by u_reclaim8 _ _
    ipm update u790 consuming [hf790] by u_reclaim8 _ _
    ipm have uf738_a consuming [hf738, u788] by Entails.of_eq (uninit_merge_off a.futPtr 0x738 0x50 8 0x788 0x58)
    ipm have uf738_b consuming [uf738_a, u790] by Entails.of_eq (uninit_merge_off a.futPtr 0x738 0x58 8 0x790 0x60)
    ipm have uf738_a0 consuming [uf738_b, hf798] by Entails.of_eq (uninit_merge_off a.futPtr 0x738 0x60 0x40 0x798 0xa0)
    ipm update ua8 consuming [hsa8] by u_reclaim8 _ _
    ipm update ub8 consuming [hs_b8] by u_reclaim8 _ _
    ipm update uc0 consuming [hsc0] by u_reclaim8 _ _
    ipm update uc8 consuming [hsc8] by u_reclaim8 _ _
    ipm have hu98_18 consuming [hu98_10, ua8] by Entails.of_eq (uninit_merge_off (ab 0) 0x98 0x10 8 0xa8 0x18)
    ipm have hub8_10 consuming [ub8, uc0] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 8 8 0xc0 0x10)
    ipm have hub8_18 consuming [hub8_10, uc8] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 0x10 8 0xc8 0x18)
    ipm update u3f0 consuming [hspe_w0] by u_reclaim8 _ _
    ipm update u3f8 consuming [ht0_lo] by u_reclaim4 _ _
    ipm update u3fc consuming [ht0_hi] by u_reclaim4 _ _
    ipm update u400 consuming [ht1] by u_reclaim8 _ _
    ipm update u408 consuming [ht2] by u_reclaim8 _ _
    ipm update u410 consuming [ht3] by u_reclaim8 _ _
    ipm update u418 consuming [ht4] by u_reclaim8 _ _
    ipm have s0 consuming [hud8_318, u3f0] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x318 8 0x3f0 0x320)
    ipm have s1 consuming [s0, u3f8] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x320 4 0x3f8 0x324)
    ipm have s2 consuming [s1, u3fc] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x324 4 0x3fc 0x328)
    ipm have s3 consuming [s2, u400] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x328 8 0x400 0x330)
    ipm have s4 consuming [s3, u408] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x330 8 0x408 0x338)
    ipm have s5 consuming [s4, u410] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x338 8 0x410 0x340)
    ipm have s6 consuming [s5, u418] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x340 8 0x418 0x348)
    ipm have hud8_ba8 consuming [s6, hu420_860] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x348 0x860 0x420 0xba8)
    have h224 := mdp_ppi_err_drop_kem_b224 E ab retPost tailPost a (pa := paR) (sa := saR)
      (w0 := w0)
      (v22 := ((word64OfBytesLE tail40 0 >>> 32).truncate 32).zeroExtend 64)
      (v23 := ((word64OfBytesLE tail40 0).truncate 32).zeroExtend 64)
      (tail40 := tail40) (prev := []) (curr := curr') (ourSpkKp := ourSpkKp)
      (kpkPub := kpkPub) (kpkSec := kpkSec)
      (Frame := PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗ Frame)
      ha hw0.1.2 hw0.1.1 hw0.2 (by bv_omega) (by bv_omega)
    dsimp only [mdpWpBlock] at h224
    ipm goal apply by h224
    ipm goal split left [hctx_h]; · dsimp only [HeldCtx]; ipm goal exact hctx_h
    ipm goal split left [hsret]; · ipm goal exact hsret
    ipm goal split left [hf0]; · ipm goal exact hf0
    ipm goal split left [hargs]; · ipm goal exact hargs
    ipm goal split left [hrec]; · ipm goal exact hrec
    ipm goal split left [h250]; · ipm goal exact h250
    ipm goal split left [h2c0]; · ipm goal exact h2c0
    ipm goal split left [h2c1]; · ipm goal exact h2c1
    ipm goal split left [henv]; · ipm goal exact henv
    ipm goal split left [hspk]; · ipm goal exact hspk
    ipm goal split left [h3d8]; · ipm goal exact h3d8
    ipm goal split left [h488]; · ipm goal exact h488
    ipm goal split left [h4f1]; · ipm goal exact h4f1
    ipm goal split left [h4f2]; · ipm goal exact h4f2
    ipm goal split left [uf4f3_225]; · ipm goal exact uf4f3_225
    ipm goal split left [hkem]; · ipm goal exact hkem
    ipm goal split left [uf738_a0]; · ipm goal exact uf738_a0
    ipm goal split left [hu00_70]; · ipm goal exact hu00_70
    ipm goal split left [hs_70]; · ipm goal exact hs_70
    ipm goal split left [hu78_10]; · ipm goal exact hu78_10
    ipm goal split left [hs_88]; · ipm goal exact hs_88
    ipm goal split left [hs_90]; · ipm goal exact hs_90
    ipm goal split left [hu98_18]; · ipm goal exact hu98_18
    ipm goal split left [hs_b0]; · ipm goal exact hs_b0
    ipm goal split left [hub8_18]; · ipm goal exact hub8_18
    ipm goal split left [hs_d0]; · ipm goal exact hs_d0
    ipm goal split left [hud8_ba8]; · ipm goal exact hud8_ba8
    ipm goal split left [hheap']; · ipm goal exact hheap'
    ipm goal split left [hspe_w]; ·
      ipm have hspe_w consuming [hspe_w] by
        Entails.of_eq (congrArg (fun p => (ptsToU64 (a.futPtr + 0x250#64) .full w0 ∗ ptsTo p .full tail40) -∗
          SignalProtocolErrorAnyOwn m.Block (a.futPtr + 0x250#64) .full)
          (by bv_omega : a.futPtr + 0x250#64 + 8#64 = a.futPtr + 0x258#64))
      ipm goal exact hspe_w
    ipm goal split left [hpm, hdirId, hopen, hfs, hframe]; · ipm frame
    ipm intro [e1, e2, e3, e4, e5, e6, e7]
    ipm have [e7a, e7b, e7c, e7d, e7e] from hyp e7
    ipm goal apply by herr paR saR hlr hpR.1 hpR.2
    ipm frame
  | some localRegId =>
    dsimp only [PollReadyU32ResultOwn]
    ipm have ⟨pure tail36, pure ht36, htag_neg2, hreg_u32, htail36⟩ from hyp hres
    -- Step b120 branch (!(resultOkNeg2Word + 3 == 0) -> true -> b133)
    v5_ipm_do prog_steps_block
    simp only [show (!resultOkNeg2Word + 3#64 == 0#64) = true by decide, ↓reduceIte]
    -- Split tail36 at ab 0 + 0x3fc for b133 loads!
    ipm have hreg_u32 consuming [hreg_u32] by
      Entails.of_eq (congrArg (fun p => ptsToU32 p .full localRegId) (by bv_omega : (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64))
    ipm have htail36 consuming [htail36] by
      Entails.of_eq (congrArg (fun p => ptsTo p .full tail36) (by bv_omega : (ab 0 + 0x3f0#64) + 12#64 = ab 0 + 0x3fc#64))
    have ht36_sp := split_tail36_u32_qwords4 (ab 0 + 0x3fc#64) ht36.2
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht36_sp
    ipm have [ht_w32, ht_q0, ht_q1, ht_q2, ht_q3] consuming [htail36] by Entails.of_eq ht36_sp
    -- Project vtable[0] and step b133!
    ipm have [hctx_h, hvt'] consuming [hctx_h] by heldCtx_proj E.hs.vt_get_local_reg
    dsimp only [DynFutureVtableLoaded]
    ipm have [_hp', hvt0', _hvt8', _hvt10', _hvt18'] from hyp hvt'
    v5_ipm_do (prog_enter; prog_steps_block)
    ipm have hs_d0 consuming [H] by (show _ ⊢ ptsToU64 (ab 0 + 0xd0#64) .full (word64OfBytesLE (tail36.drop 12) 0) from Entails.rfl)
    ipm have hs_b8 consuming [H1] by (show _ ⊢ ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) from Entails.rfl)
    ipm have hs_b0 consuming [H11] by (show _ ⊢ ptsToU64 (ab 0 + 0xb0#64) .full (word64OfBytesLE (tail36.drop 28) 0) from Entails.rfl)
    ipm have hs_90 consuming [H111] by (show _ ⊢ ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) from Entails.rfl)
    ipm have hs_88 consuming [H1111] by (show _ ⊢ ptsToU64 (ab 0 + 0x88#64) .full (word64OfBytesLE (tail36.drop 4) 0) from Entails.rfl)
    ipm have hs_70 consuming [H11111] by (show _ ⊢ ptsToU64 (ab 0 + 0x70#64) .full resultOkNeg2Word from Entails.rfl)
    -- Drop & free localRegFut (b134? -> b135 -> b136 -> b137)!
    have hdrop := mdp_drop_local_reg_fut_b134_b137 E (ab := ab) retPost tailPost a localRegFut
      (word64OfBytesLE (tail36.drop 20) 0) ((word32OfBytesLE tail36 0).zeroExtend 64)
      (localRegId.zeroExtend 64) paR saR
    dsimp only [mdpWpBlock] at hdrop
    ipm goal apply by hdrop
    ipm goal split left [hctx_h]; · ipm goal exact hctx_h
    ipm goal split left [hbf]; · ipm goal exact hbf
    ipm goal split left [hheap]; · ipm goal exact hheap
    ipm intro [hctx_h, hheap]
    -- Step b137 (!(cmn -2, #2) -> false -> b138)!
    v5_ipm_do (prog_enter; prog_steps_block)
    simp only [show (!resultOkNeg2Word + 2#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
    -- Reclaim futPtr + 0x788/0x790, stack 0x70/0xa8/0xb8/0xc0/0xc8/0x3f0..0x420, then apply mdp_b138_promote_to_b243!
    have : ∀ args, AtomSep.IPM.ElimBupd
        (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
          { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
          { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 138 args) :=
      fun _ => mdp_wpBlock_elimBupd_of_pures_load
        [(.const .w64 1616#64, []), (.bin .add .w64, [7, 0])] .w64 0 _ (by rfl) (by rfl)
    ipm update u788 consuming [hf788] by u_reclaim8 _ _
    ipm update u790 consuming [hf790] by u_reclaim8 _ _
    ipm have uf738_a consuming [hf738, u788] by Entails.of_eq (uninit_merge_off a.futPtr 0x738 0x50 8 0x788 0x58)
    ipm have uf738_b consuming [uf738_a, u790] by Entails.of_eq (uninit_merge_off a.futPtr 0x738 0x58 8 0x790 0x60)
    ipm have uf738_a0 consuming [uf738_b, hf798] by Entails.of_eq (uninit_merge_off a.futPtr 0x738 0x60 0x40 0x798 0xa0)
    ipm update u70 consuming [hs_70] by u_reclaim8 _ _
    ipm have m0 consuming [hu00_70, u70] by Entails.of_eq (uninit_merge_0 (ab 0) 0x70 8 0x78)
    ipm have hu00_88 consuming [m0, hu78_10] by Entails.of_eq (uninit_merge_0 (ab 0) 0x78 0x10 0x88)
    ipm update ua8 consuming [hsa8] by u_reclaim8 _ _
    ipm update ub8 consuming [hs_b8] by u_reclaim8 _ _
    ipm update uc0 consuming [hsc0] by u_reclaim8 _ _
    ipm update uc8 consuming [hsc8] by u_reclaim8 _ _
    ipm have hu98_18 consuming [hu98_10, ua8] by Entails.of_eq (uninit_merge_off (ab 0) 0x98 0x10 8 0xa8 0x18)
    ipm have hub8_10 consuming [ub8, uc0] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 8 8 0xc0 0x10)
    ipm have hub8_18 consuming [hub8_10, uc8] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 0x10 8 0xc8 0x18)
    ipm update u3f0 consuming [htag_neg2] by u_reclaim8 _ _
    ipm update u3f8 consuming [hreg_u32] by u_reclaim4 _ _
    ipm update u3fc consuming [ht_w32] by u_reclaim4 _ _
    ipm update u400 consuming [ht_q0] by u_reclaim8 _ _
    ipm update u408 consuming [ht_q1] by u_reclaim8 _ _
    ipm update u410 consuming [ht_q2] by u_reclaim8 _ _
    ipm update u418 consuming [ht_q3] by u_reclaim8 _ _
    ipm have s0 consuming [hud8_318, u3f0] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x318 8 0x3f0 0x320)
    ipm have s1 consuming [s0, u3f8] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x320 4 0x3f8 0x324)
    ipm have s2 consuming [s1, u3fc] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x324 4 0x3fc 0x328)
    ipm have s3 consuming [s2, u400] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x328 8 0x400 0x330)
    ipm have s4 consuming [s3, u408] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x330 8 0x408 0x338)
    ipm have s5 consuming [s4, u410] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x338 8 0x410 0x340)
    ipm have s6 consuming [s5, u418] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x340 8 0x418 0x348)
    ipm have hud8_ba8 consuming [s6, hu420_860] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x348 0x860 0x420 0xba8)
    have h138 := mdp_b138_promote_to_b243 E hab retPost tailPost a (pa := paR) (sa := saR)
      (dqCt := dqCt) (localRegId := localRegId) (pm := pm) (kp := kp) (innerAddrs := innerAddrs)
      (ourSpkKp := ourSpkKp) (kpkPub := kpkPub) (kpkSec := kpkSec) (bobSd0 := bobSd0) (curr' := curr')
      (Frame := DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ Frame)
      (w88 := word64OfBytesLE (tail36.drop 4) 0) (wB0 := word64OfBytesLE (tail36.drop 28) 0)
      (wD0 := word64OfBytesLE (tail36.drop 12) 0)
      ha (by have := hpR.1; omega) (by have := hpR.2; omega) hacb hkp
      (fun paP saP pko20 hpko hpaP hsaP => by
        ipm enter as [c01, c02, c03, c04, c05, c06, c07, c08, c09, c10, c11, c12, c13, c14, c15, c16, c17, c18]
        ipm have [f1, f2, f3, f4] from hyp c18
        have h243 := hok localRegId paP saP pko20 hlr hpko (by have := hpR.1; omega) (by have := hpR.2; omega)
        dsimp only [mdpWpBlock] at h243
        ipm goal apply by h243
        ipm frame)
    dsimp only [mdpWpBlock] at h138
    ipm goal apply by h138
    dsimp only [HeldCtx]; ipm frame

/-! ## 3. Full `b103 -> b243 / retPost []` `process_prekey` Composition -/

set_option maxHeartbeats 1200000 in
/-- Composes `mdp_ppi_id_kp_and_bob_b97` (`b97 -> b120 / retPost []`) with
`mdp_ppi_local_reg_and_promote_b120` (`b120 -> b243 / retPost []`). -/
private theorem mdp_front_b97_to_b243 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) {pa sa : Nat} {idKpFut wB0 wD0 : BitVec 64}
    {dqCt dqLoc dqRem dqIdOwn dqOpk dqSpk dqKpkOt dqKpkLr dqFs : Dfrac} {tree : FsTree}
    {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk : DirChanges}
    {lName rName : List (BitVec 8)} {lDev rDev : BitVec 8}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {ourSpkKp : KeyPair} {ourOpkKp : Option KeyPair} {kpkPub kpkSec : List (BitVec 8)}
    {curr curr' : Option ProtoSessionData} {Frame : SepProp}
    (ha : MdpArgsValid a)
    (hpa : 200000 + 2 * pops.callPhys + sops.keyPollPhys + sops.pollPhys ≤ pa)
    (hsa : 64 + 2 * pops.callSlots + sops.keyPollSlots + sops.pollSlots ≤ sa)
    (hkp : pm.kyberPayload = some kp)
    (hprom_bnd : pops.archiveCurrBounded curr')
    (hdec_ok : pops.allowSampleNttExcuse ∨ Kyber1024DecapsTerminates kpkSec)
    (hbobPre : ∀ ourIk ourIdSk, evalGetIdentityKeyPair tree.entries chIdOwn = some (ourIk, ourIdSk) →
      pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kp.ciphertext ourOpkKp)
    (hv_id : DirValidRead tree [] chIdOwn idKeyPairFileBytes)
    (hv_reg : DirValidRead tree [] chIdOwn regIdFileBytes)
    (heval97 :
      handshakeProcessPrekeyEval pops tree.entries pm rName lName chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr =
        (match evalGetIdentityKeyPair tree.entries chIdOwn with
         | none => none
         | some (ourIk, ourIdSk) =>
           match pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec
               kp.ciphertext ourOpkKp (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp with
           | .error _ => none
           | .ok bobSd0 =>
             match evalGetLocalRegId tree.entries chIdOwn with
             | none => none
             | some localRegId =>
               some (pops.promotePrev [] curr',
                 { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId },
                 some (kp.preKeyId, pm.signedPreKeyId), pm.preKeyId)))
    (herr : ∀ (paE saE : Nat),
      handshakeProcessPrekeyEval pops tree.entries pm rName lName chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr = none →
      pa - (200000 + 2 * pops.callPhys + sops.keyPollPhys + sops.pollPhys) ≤ paE →
      sa - (64 + 2 * pops.callSlots + sops.keyPollSlots + sops.pollSlots) ≤ saE →
      (PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
       ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
       ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
       ptsToUninit (ab 0) 3200 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
       DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
       DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗
       DirOwn m.Block a.signedPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
       DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗
       DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗
       openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap paE saE ∗ Frame) ⊢ retPost [])
    (hok : ∀ (prevFinal : List (List (BitVec 8))) (sd : ProtoSessionData)
        (kyberUsedOpt : Option (BitVec 32 × BitVec 32)) (opkUsedOpt : Option (BitVec 32))
        (paOk saOk : Nat) (pko20 : List (BitVec 8)),
      handshakeProcessPrekeyEval pops tree.entries pm rName lName chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr =
        some (prevFinal, sd, kyberUsedOpt, opkUsedOpt) →
      MdpPko20Match kyberUsedOpt opkUsedOpt pko20 →
      pa - (200000 + 2 * pops.callPhys + sops.keyPollPhys + sops.pollPhys) ≤ paOk →
      sa - (64 + 2 * pops.callSlots + sops.keyPollSlots + sops.pollSlots) ≤ saOk →
      ctx ∗
        ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prevFinal (some sd) ∗
        ptsToUninit (a.futPtr + 0x250#64) 8 ∗
        ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
        ptsToUninit (a.futPtr + 0x26c#64) 0x2c ∗
        ptsToUninit (a.futPtr + 0x298#64) 20 ∗
        ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
        DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗
        DirOwn m.Block a.signedPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
        DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗
        DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗
        ptsToUninit (ab 0) 0xb0 ∗
        ptsToU64 (ab 0 + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToUninit (ab 0 + 0xb8#64) 0xbc8 ∗
        m.Heap paOk saOk ∗ Frame ⊢
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 243
        [.int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64), .int .w64 a.remoteAddrPtr,
         .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64), .int .w64 0#64,
         .int .w64 resultOkNeg2Word, .int .w64 a.pollSretPtr]) :
    (ctx ∗
     ptsToUninit a.pollSretPtr 48 ∗
     ptsToUninit a.futPtr 0x70 ∗
     MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
     SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗
     ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
     ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
     ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
     MdpPpiEnv pl a ∗
     KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
     KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗
     ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗
     ptsToUninit (a.futPtr + 0x490#64) 0x20 ∗
     LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKeyPairAt (a.futPtr + 0x4b0#64) .full ourOpkKp ∗
     ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗
     ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
     ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
     ptsToU64 (a.futPtr + 0x4f8#64) .full idKpFut ∗
     ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.getIdentityKeyPairFutVtAtom.id) ∗
     ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
     BoxedFuture16SelfOwn m.Block idKpFut a.identityStorePtr 0#8 ∗
     PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
     CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
     CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
     DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
     DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗
     DirOwn m.Block a.signedPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
     DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗
     DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗
     openatCap ∗ fsTreeOwn dqFs tree ∗
     ptsToUninit (ab 0) 0x90 ∗
     ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
     ptsToUninit (ab 0 + 0x98#64) 0x10 ∗
     ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
     ptsToU64 (ab 0 + 0xb0#64) .full wB0 ∗
     ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
     ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
     ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
     ptsToU64 (ab 0 + 0xd0#64) .full wD0 ∗
     ptsToUninit (ab 0 + 0xd8#64) 0xba8 ∗
     m.Heap pa sa ∗ Frame) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 97
      [.int .w64 idKpFut, .int .w64 (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.getIdentityKeyPairFutVtAtom.id),
       .int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
       .int .w64 (a.futPtr + 0x2c8#64), .int .w64 (a.futPtr + 0x390#64), .int .w64 (a.futPtr + 0x4f2#64)] := by
  let F97 :=
    DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗
    DirOwn m.Block a.signedPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
    DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗
    DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗
    Frame
  have h97 := mdp_ppi_id_kp_and_bob_b97 E hab retPost tailPost a (pa := pa) (sa := sa)
    (idKpFut := idKpFut) (wB0 := wB0) (wD0 := wD0)
    (dqCt := dqCt) (dqLoc := dqLoc) (dqRem := dqRem) (dqIdOwn := dqIdOwn) (dqFs := dqFs)
    (tree := tree) (chIdOwn := chIdOwn) (lName := lName) (rName := rName) (lDev := lDev) (rDev := rDev)
    (pm := pm) (kp := kp) (innerAddrs := innerAddrs)
    (ourSpkKp := ourSpkKp) (ourOpkKp := ourOpkKp) (kpkPub := kpkPub) (kpkSec := kpkSec) (curr' := curr')
    (Frame := F97)
    ha (by omega) (by omega) hkp hdec_ok hbobPre hv_id
    (fun paE saE herrI hpaE hsaE => by
      ipm enter as [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]
      dsimp only [F97]
      ipm have [r1, r2, r3, r4, r5] from hyp e13
      have hnone : handshakeProcessPrekeyEval pops tree.entries pm rName lName chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr = none := by
        rw [heval97]; rcases herrI with h0 | ⟨ourIk, ourIdSk, err, h1, h2⟩
        · rw [h0]
        · rw [h1]; dsimp only; rw [h2]
      ipm goal apply by herr paE saE hnone (by omega) (by omega)
      ipm frame)
    (fun ourIk ourIdSk bobSd0 localRegFut paL saL hid hbob hpaL hsaL => by
      ipm enter as [l01, l02, l03, l04, l05, l06, l07, l08, l09, l10, l11, l12, l13, l14, l15,
                    l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29, l30,
                    l31, l32, l33, l34, l35, l36, l37, l38, l39, l40, l41, l42]
      dsimp only [F97]
      ipm have [r1, r2, r3, r4, r5] from hyp l42
      let F120 :=
        CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
        DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗
        DirOwn m.Block a.signedPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
        DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗
        DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗
        Frame
      have h120 := mdp_ppi_local_reg_and_promote_b120 E hab retPost tailPost a (pa := paL) (sa := saL)
        (localRegFut := localRegFut) (dqCt := dqCt) (dqIdOwn := dqIdOwn) (dqFs := dqFs)
        (tree := tree) (chIdOwn := chIdOwn) (pm := pm) (kp := kp) (innerAddrs := innerAddrs)
        (ourSpkKp := ourSpkKp) (kpkPub := kpkPub) (kpkSec := kpkSec) (bobSd0 := bobSd0) (curr' := curr')
        (Frame := F120)
        ha (by omega) (by omega) hprom_bnd hkp hv_reg
        (fun paE saE hlr hpaE hsaE => by
          ipm enter as [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
          dsimp only [F120]
          ipm have [q1, q2, q3, q4, q5, q6, q7] from hyp e11
          have hnone : handshakeProcessPrekeyEval pops tree.entries pm rName lName chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr = none := by
            rw [heval97, hid]; dsimp only; rw [hbob]; dsimp only; rw [hlr]
          ipm goal apply by herr paE saE hnone (by omega) (by omega)
          ipm frame)
        (fun localRegId paP saP pko20 hlr hpko hpaP hsaP => by
          ipm enter as [p01, p02, p03, p04, p05, p06, p07, p08, p09, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20]
          dsimp only [F120]
          ipm have [q1, q2, q3, q4, q5, q6, q7] from hyp p20
          have hsome : handshakeProcessPrekeyEval pops tree.entries pm rName lName chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr =
              some (pops.promotePrev [] curr',
                { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId },
                some (kp.preKeyId, pm.signedPreKeyId), pm.preKeyId) := by
            rw [heval97, hid]; dsimp only; rw [hbob]; dsimp only; rw [hlr]
          have h243 := hok _ _ _ _ paP saP pko20 hsome hpko (by omega) (by omega)
          dsimp only [mdpWpBlock] at h243
          ipm goal apply by h243
          ipm frame)
      dsimp only [mdpWpBlock] at h120
      ipm goal apply by h120
      dsimp only [F120]; ipm frame)
  refine Entails.trans ?_ h97
  dsimp only [F97]; sep_perm

set_option maxHeartbeats 1200000 in
/-- Composes `Front2a` (`b103`), `Front2b` (`b173`), `Front2d` (`b114`), `Front2f` (`b97`),
and `mdp_ppi_local_reg_and_promote_b120` (`b120`) against `handshakeProcessPrekeyEval`
(`b103 -> b243` on `some`, `retPost []` on `none`). -/
theorem mdp_front_process_prekey_from_b103 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) {pa sa : Nat} {wB0 wD0 : BitVec 64}
    {dqCt dqLoc dqRem dqIdOwn dqOpk dqSpk dqKpkOt dqKpkLr dqFs : Dfrac}
    {tree : FsTree} {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk : DirChanges}
    {lName rName : List (BitVec 8)} {lDev rDev : BitVec 8}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {peerOpt : Option IdentityKey} {curr : Option ProtoSessionData} {Frame : SepProp}
    (ha : MdpArgsValid a) (hkpk_80 : a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hpa : 6500000 + 3 * pops.callPhys + sops.spkPollPhys + sops.kpkPollPhys + 2 * sops.keyPollPhys + sops.pollPhys ≤ pa)
    (hsa : 512 + 3 * pops.callSlots + sops.spkPollSlots + sops.kpkPollSlots + 2 * sops.keyPollSlots + sops.pollSlots ≤ sa)
    (heval_peer : evalPeerIdentity tree.entries chIdPeers rName = some peerOpt)
    (htrust : peerTrustedBool peerOpt pm.identityKey = true)
    (hpm_bnd : pops.promoteMatchingBounded [] curr)
    (hdom_pm : ∀ matched prev' curr',
      pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize = some (matched, prev', curr') →
      prev' = [] ∧ (matched = true → ∃ sd, curr' = some sd) ∧ (matched = false → pops.archiveCurrBounded curr'))
    (hv_spk : DirValidRead tree signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat))
    (hb_spk : SpkFileBounded tree.entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat))
    (hv_opk : ∀ opkId, pm.preKeyId = some opkId →
      DirValidRead tree oneTimePreKeysDirBytes chOpk (decimalBytes opkId.toNat))
    (hv_kpk : ∀ kp, pm.kyberPayload = some kp →
      DirValidRead tree oneTimeKyberDirBytes chKpkOt (decimalBytes kp.preKeyId.toNat) ∧
      SpkFileBounded tree.entries oneTimeKyberDirBytes chKpkOt (decimalBytes kp.preKeyId.toNat) ∧
      DirValidRead tree lastResortKyberDirBytes chKpkLr (decimalBytes kp.preKeyId.toNat) ∧
      SpkFileBounded tree.entries lastResortKyberDirBytes chKpkLr (decimalBytes kp.preKeyId.toNat))
    (hv_id : DirValidRead tree [] chIdOwn idKeyPairFileBytes)
    (hv_reg : DirValidRead tree [] chIdOwn regIdFileBytes)
    (hdec_ok : pops.allowSampleNttExcuse ∨
      ∀ kp kpkRec kpkPub kpkSec,
        pm.kyberPayload = some kp →
        evalGetKyberPreKey tree.entries chKpkOt chKpkLr kp.preKeyId = some kpkRec →
        kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec) →
        Kyber1024DecapsTerminates kpkSec)
    (hbobPre : ∀ ourIk ourIdSk ourSpkKp kp kpkRec kpkPub kpkSec ourOpkKp,
      evalGetIdentityKeyPair tree.entries chIdOwn = some (ourIk, ourIdSk) →
      (∃ spkRec, evalGetSignedPreKey tree.entries chSpk pm.signedPreKeyId = some spkRec ∧
        curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .ok ourSpkKp) →
      pm.kyberPayload = some kp →
      evalGetKyberPreKey tree.entries chKpkOt chKpkLr kp.preKeyId = some kpkRec →
      kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec) →
      ((pm.preKeyId = none ∧ ourOpkKp = none) ∨
        ∃ opkId opkRec kp0, pm.preKeyId = some opkId ∧
          evalGetPreKey tree.entries chOpk opkId = some opkRec ∧
          curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey = .ok kp0 ∧
          ourOpkKp = some kp0) →
      pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kp.ciphertext ourOpkKp)
    (herr : ∀ (paE saE : Nat),
      handshakeProcessPrekeyEval pops tree.entries pm rName lName chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr = none →
      pa - (6500000 + 3 * pops.callPhys + sops.spkPollPhys + sops.kpkPollPhys + 2 * sops.keyPollPhys + sops.pollPhys) ≤ paE →
      sa - (512 + 3 * pops.callSlots + sops.spkPollSlots + sops.kpkPollSlots + 2 * sops.keyPollSlots + sops.pollSlots) ≤ saE →
      PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
        ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit (ab 0) 3200 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
        DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗
        DirOwn m.Block a.signedPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
        DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗
        DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap paE saE ∗ Frame ⊢ retPost [])
    (hok : ∀ (prevFinal : List (List (BitVec 8))) (sd : ProtoSessionData)
        (kyberUsedOpt : Option (BitVec 32 × BitVec 32)) (opkUsedOpt : Option (BitVec 32))
        (paOk saOk : Nat) (pko20 : List (BitVec 8)),
      handshakeProcessPrekeyEval pops tree.entries pm rName lName chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr =
        some (prevFinal, sd, kyberUsedOpt, opkUsedOpt) →
      MdpPko20Match kyberUsedOpt opkUsedOpt pko20 →
      pa - (6500000 + 3 * pops.callPhys + sops.spkPollPhys + sops.kpkPollPhys + 2 * sops.keyPollPhys + sops.pollPhys) ≤ paOk →
      sa - (512 + 3 * pops.callSlots + sops.spkPollSlots + sops.kpkPollSlots + 2 * sops.keyPollSlots + sops.pollSlots) ≤ saOk →
      ctx ∗
        ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prevFinal (some sd) ∗
        ptsToUninit (a.futPtr + 0x250#64) 8 ∗
        ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
        ptsToUninit (a.futPtr + 0x26c#64) 0x2c ∗
        ptsToUninit (a.futPtr + 0x298#64) 20 ∗
        ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
        DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗
        DirOwn m.Block a.signedPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
        DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗
        DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗
        ptsToUninit (ab 0) 0xb0 ∗
        ptsToU64 (ab 0 + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToUninit (ab 0 + 0xb8#64) 0xbc8 ∗
        m.Heap paOk saOk ∗ Frame ⊢
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 243
        [.int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64), .int .w64 a.remoteAddrPtr,
         .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64), .int .w64 0#64,
         .int .w64 resultOkNeg2Word, .int .w64 a.pollSretPtr]) :
    (ctx ∗
     ptsToUninit a.pollSretPtr 48 ∗
     ptsToUninit a.futPtr 0x70 ∗
     MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
     SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr ∗
     ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
     ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
     ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
     ptsToUninit (a.futPtr + 0x2c8#64) 0x68 ∗
     ptsToU64 (a.futPtr + 0x330#64) .full a.remoteAddrPtr ∗
     ptsToUninit (a.futPtr + 0x338#64) 0x50 ∗
     ptsToU64 (a.futPtr + 0x388#64) .full (a.ctPtr + 200#64) ∗
     ptsToU8 (a.futPtr + 0x390#64) .full 0#8 ∗
     ptsToUninit (a.futPtr + 0x391#64) 0x161 ∗
     ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
     ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
     PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
     CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
     CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
     DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
     DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗
     DirOwn m.Block a.signedPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
     DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗
     DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗
     openatCap ∗ fsTreeOwn dqFs tree ∗
     ptsToUninit (ab 0) 0xa8 ∗
     ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
     ptsToU64 (ab 0 + 0xb0#64) .full wB0 ∗
     ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
     ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
     ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
     ptsToU64 (ab 0 + 0xd0#64) .full wD0 ∗
     ptsToUninit (ab 0 + 0xd8#64) 0xba8 ∗
     m.Heap pa sa ∗ Frame) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 103
      [.int .w64 a.kyberPreKeyStorePtr, .int .w64 a.futPtr, .int .w64 a.pollSretPtr,
       .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
       .int .w64 (pl.atomAddr signedPreKeyStoreVtAtom.id),
       .int .w64 a.signedPreKeyStorePtr, .int .w64 (a.futPtr + 0xe0#64),
       .int .w64 a.ctPtr, .int .w64 (pl.atomAddr kyberPreKeyStoreVtAtom.id),
       .int .w64 a.preKeyStorePtr, .int .w64 a.remoteAddrPtr,
       .int .w64 (pl.atomAddr preKeyStoreVtAtom.id), .int .w64 a.localAddrPtr,
       .int .w64 a.identityStorePtr, .int .w64 (pl.atomAddr identityStoreVtAtom.id)] := by
  let StoresRest : SepProp :=
    CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
    CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
    DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
    DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗
    DirOwn m.Block a.signedPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
    DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗
    DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗ Frame
  ipm enter as [hctx, hsret, hf0, hargs, hrec, h250, h2c0, h2c1, u2c8, h330, u338, h388, h390,
                u391, h4f2, h4f3, hpm, hloc, hrem, hdirId, hdirOpk, hdirSpk, hdirKot, hdirKlr,
                hopen, hfs, hu00_a8, hsa8, hsb0, hsb8, hsc0, hsc8, hsd0, hud8, hheap, hframe]
  have h103 := mdp_front_promote_matching_b103 E hab retPost tailPost a (pa := pa) (sa := sa)
    (wB0 := wB0) (wD0 := wD0) (dqCt := dqCt) (pm := pm) (innerAddrs := innerAddrs)
    (curr := curr) (Frame := StoresRest)
    ha (by omega) (by omega) hpm_bnd
    (fun m0 p0 c0 h => ⟨(hdom_pm m0 p0 c0 h).1, (hdom_pm m0 p0 c0 h).2.1⟩)
  dsimp only [mdpWpBlock] at h103
  ipm goal apply by h103
  ipm goal split left [hctx]; · ipm goal exact hctx
  ipm goal split left [hsret]; · ipm goal exact hsret
  ipm goal split left [hf0]; · ipm goal exact hf0
  ipm goal split left [hargs]; · ipm goal exact hargs
  ipm goal split left [hrec]; · ipm goal exact hrec
  ipm goal split left [h250]; · ipm goal exact h250
  ipm goal split left [h2c0]; · ipm goal exact h2c0
  ipm goal split left [h2c1]; · ipm goal exact h2c1
  ipm goal split left [u2c8]; · ipm goal exact u2c8
  ipm goal split left [h330]; · ipm goal exact h330
  ipm goal split left [u338]; · ipm goal exact u338
  ipm goal split left [h388]; · ipm goal exact h388
  ipm goal split left [h390]; · ipm goal exact h390
  ipm goal split left [u391]; · ipm goal exact u391
  ipm goal split left [h4f2]; · ipm goal exact h4f2
  ipm goal split left [h4f3]; · ipm goal exact h4f3
  ipm goal split left [hpm]; · ipm goal exact hpm
  ipm goal split left [hu00_a8]; · ipm goal exact hu00_a8
  ipm goal split left [hsa8]; · ipm goal exact hsa8
  ipm goal split left [hsb0]; · ipm goal exact hsb0
  ipm goal split left [hsb8]; · ipm goal exact hsb8
  ipm goal split left [hsc0]; · ipm goal exact hsc0
  ipm goal split left [hsc8]; · ipm goal exact hsc8
  ipm goal split left [hsd0]; · ipm goal exact hsd0
  ipm goal split left [hud8]; · ipm goal exact hud8
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm goal split left [hloc, hrem, hdirId, hdirOpk, hdirSpk, hdirKot, hdirKlr, hopen, hfs, hframe]; ·
    dsimp only [StoresRest]; ipm frame
  -- Branch 1: promote_matching error / v3 / matched identity mismatch
  ipm goal split left []
  · ipm intro pure paE; ipm intro pure saE; ipm intro pure hpE; ipm intro hex
    ipm have [e1, e2, e3, e4, e5, e6, e7, e8] from hyp hex
    dsimp only [StoresRest]
    ipm have [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10] from hyp e8
    have hnone : handshakeProcessPrekeyEval pops tree.entries pm rName lName chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr = none := by
      unfold handshakeProcessPrekeyEval; rw [heval_peer]; dsimp only
      cases hpo : peerOpt with
      | none =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rcases hpE.1 with h0 | ⟨curr', h1, hv3⟩ | ⟨sd, h2, hremE⟩
        · rw [h0]
        · rw [h1]; dsimp only; rw [hv3]; rfl
        · rw [h2]; dsimp only
          rcases hremE with ⟨e, he⟩ | hnoneR | ⟨remIk, hsomeR, hfalse⟩
          · rw [he]
          · rw [hnoneR]
          · rw [hsomeR]; dsimp only; rw [hfalse]; rfl
      | some known =>
        rw [hpo] at htrust; dsimp only [peerTrustedBool] at htrust
        simp only [htrust, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rcases hpE.1 with h0 | ⟨curr', h1, hv3⟩ | ⟨sd, h2, hremE⟩
        · rw [h0]
        · rw [h1]; dsimp only; rw [hv3]; rfl
        · rw [h2]; dsimp only
          rcases hremE with ⟨e, he⟩ | hnoneR | ⟨remIk, hsomeR, hfalse⟩
          · rw [he]
          · rw [hnoneR]
          · rw [hsomeR]; dsimp only; rw [hfalse]; rfl
    ipm goal apply by herr paE saE hnone (by omega) (by omega)
    ipm frame
  -- Branch 2: matched session ok -> b243
  ipm goal split left []
  · ipm intro pure sd; ipm intro pure remIk; ipm intro pure pko20; ipm intro pure paM; ipm intro pure saM
    ipm intro pure hpM; ipm intro hm_in
    ipm have [m01, m02, m03, m04, m05, m06, m07, m08, m09, m10, m11, m12, m13, m14, m15, m16, m17, m18] from hyp hm_in
    dsimp only [StoresRest]
    ipm have [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10] from hyp m18
    have hsome : handshakeProcessPrekeyEval pops tree.entries pm rName lName chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr =
        some ([], sd, none, none) := by
      unfold handshakeProcessPrekeyEval; rw [heval_peer]; dsimp only
      cases hpo : peerOpt with
      | none =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hpM.1]; dsimp only; rw [hpM.2.1]; dsimp only; rw [hpM.2.2.1]; rfl
      | some known =>
        rw [hpo] at htrust; dsimp only [peerTrustedBool] at htrust
        simp only [htrust, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hpM.1]; dsimp only; rw [hpM.2.1]; dsimp only; rw [hpM.2.2.1]; rfl
    have h243 := hok [] sd none none paM saM pko20 hsome hpM.2.2.2.1 (by omega) (by omega)
    dsimp only [mdpWpBlock] at h243
    ipm goal apply by h243
    ipm frame
  -- Branch 3: unmatched & ver ≠ 3 -> b173 (Front2b -> Front2d -> Front2f -> b120)!
  · ipm intro pure curr'; ipm intro pure paU; ipm intro pure saU; ipm intro pure hpU; ipm intro hu_in
    ipm have [u01, u02, u03, u04, u05, u06, u07, u08, u09, u10, u11, u12, u13, u14, u15, u16] from hyp hu_in
    dsimp only [StoresRest]
    ipm have [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10] from hyp u16
    have hver_f : (pm.messageVersion == 3#8) = false := beq_false_of_ne hpU.2.1
    have h173 := mdp_front_get_spk_b173 E hab retPost tailPost a (pa := paU) (sa := saU)
      (wB0 := wB0) (wD0 := wD0) (dqCt := dqCt) (dqSpk := dqSpk) (dqFs := dqFs)
      (tree := tree) (chSpk := chSpk) (pm := pm) (innerAddrs := innerAddrs) (curr' := curr')
      (Frame := CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
        DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗
        DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗
        DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗
        Frame)
      ha (by omega) (by omega) hv_spk hb_spk
    dsimp only [mdpWpBlock] at h173
    ipm goal apply by h173
    ipm goal split left [u01]; · ipm goal exact u01
    ipm goal split left [u02]; · ipm goal exact u02
    ipm goal split left [u03]; · ipm goal exact u03
    ipm goal split left [u04]; · ipm goal exact u04
    ipm goal split left [s5]; · ipm goal exact s5
    ipm goal split left [s8]; · ipm goal exact s8
    ipm goal split left [s9]; · ipm goal exact s9
    ipm goal split left [u05]; · ipm goal exact u05
    ipm goal split left [u06]; · ipm goal exact u06
    ipm goal split left [u07]; · ipm goal exact u07
    ipm goal split left [u08]; · ipm goal exact u08
    ipm goal split left [u09]; · ipm goal exact u09
    ipm goal split left [u10]; · ipm goal exact u10
    ipm goal split left [u11]; · ipm goal exact u11
    ipm goal split left [u12]; · ipm goal exact u12
    ipm goal split left [u13]; · ipm goal exact u13
    ipm goal split left [u14]; · ipm goal exact u14
    ipm goal split left [u15]; · ipm goal exact u15
    ipm goal split left [s1, s2, s3, s4, s6, s7, s10]; · ipm frame
    -- Branch 3a: get_spk error / decode error / missing kyberPayload
    ipm goal split left []
    · ipm intro pure paE; ipm intro pure saE; ipm intro pure hpE; ipm intro hex
      ipm have [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] from hyp hex
      ipm have [f1, f2, f3, f4, f5, f6, f7] from hyp e11
      have hnone : handshakeProcessPrekeyEval pops tree.entries pm rName lName chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr = none := by
        unfold handshakeProcessPrekeyEval; rw [heval_peer]; dsimp only
        cases hpo : peerOpt with
        | none =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [hpU.1]; dsimp only; simp only [hver_f, Bool.false_eq_true, ↓reduceIte]
          rcases hpE.1 with h0 | ⟨spkRec, err, h1, h2⟩ | ⟨spkRec, ourSpkKp, h1, h2, h3⟩
          · rw [h0]
          · rw [h1]; dsimp only; rw [h2]
          · rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
        | some known =>
          rw [hpo] at htrust; dsimp only [peerTrustedBool] at htrust
          simp only [htrust, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [hpU.1]; dsimp only; simp only [hver_f, Bool.false_eq_true, ↓reduceIte]
          rcases hpE.1 with h0 | ⟨spkRec, err, h1, h2⟩ | ⟨spkRec, ourSpkKp, h1, h2, h3⟩
          · rw [h0]
          · rw [h1]; dsimp only; rw [h2]
          · rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
      ipm goal apply by herr paE saE hnone (by omega) (by omega)
      ipm frame
    -- Branch 3b: get_spk ok & kyberPayload = some kp -> b114 (Front2d -> Front2f -> b120)!
    · ipm intro pure spkRec; ipm intro pure ourSpkKp; ipm intro pure kp
      ipm intro pure kpkFut; ipm intro pure wB0'; ipm intro pure wD0'; ipm intro pure paO; ipm intro pure saO
      ipm intro pure hpO; ipm intro h114_in
      ipm have [k01, k02, k03, k04, k05, k06, k07, k08, k09, k10, k11, k12, k13, k14, k15, k16,
                k17, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31, k32, k33, k34] from hyp h114_in
      ipm have [f1, f2, f3, f4, f5, f6, f7] from hyp k34
      obtain ⟨hv_kot, hb_kot, hv_klr, hb_klr⟩ := hv_kpk kp hpO.2.2.1
      have h114 := mdp_front_kpk_opk_b114 E hab retPost tailPost a (pa := paO) (sa := saO)
        (kpkFut := kpkFut) (wB0 := wB0') (wD0 := wD0')
        (dqCt := dqCt) (dqOpk := dqOpk) (dqKpkOt := dqKpkOt) (dqKpkLr := dqKpkLr) (dqFs := dqFs)
        (tree := tree) (chOpk := chOpk) (chKpkOt := chKpkOt) (chKpkLr := chKpkLr)
        (pm := pm) (kp := kp) (innerAddrs := innerAddrs) (ourSpkKp := ourSpkKp) (curr' := curr')
        (Frame := CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
          DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
          DirOwn m.Block a.signedPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
          Frame)
        ha hkpk_80 (by omega) (by omega) hpO.2.2.1 hv_kot hv_klr hb_kot hb_klr hv_opk
        (fun paE saE herrKO hpaE hsaE => by
          ipm enter as [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]
          ipm have [g1, g2, g3, g4, g5] from hyp e13
          have hnone : handshakeProcessPrekeyEval pops tree.entries pm rName lName chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr = none := by
            unfold handshakeProcessPrekeyEval; rw [heval_peer]; dsimp only
            cases hpo : peerOpt with
            | none =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [hpU.1]; dsimp only; simp only [hver_f, Bool.false_eq_true, ↓reduceIte]
              rw [hpO.1]; dsimp only; rw [hpO.2.1]; dsimp only; rw [hpO.2.2.1]; dsimp only
              rcases herrKO with (h0 | ⟨kpkRec, h1, h2⟩) | ⟨kpkRec, kpkPub, kpkSec, opkId, h1, h2, h3, h4⟩
              · rw [h0]
              · rw [h1]; dsimp only; rw [h2]
              · rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]; dsimp only
                rcases h4 with h4a | ⟨opkRec, err, h4a, h4b⟩
                · rw [h4a]
                · rw [h4a]; dsimp only; rw [h4b]; rfl
            | some known =>
              rw [hpo] at htrust; dsimp only [peerTrustedBool] at htrust
              simp only [htrust, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [hpU.1]; dsimp only; simp only [hver_f, Bool.false_eq_true, ↓reduceIte]
              rw [hpO.1]; dsimp only; rw [hpO.2.1]; dsimp only; rw [hpO.2.2.1]; dsimp only
              rcases herrKO with (h0 | ⟨kpkRec, h1, h2⟩) | ⟨kpkRec, kpkPub, kpkSec, opkId, h1, h2, h3, h4⟩
              · rw [h0]
              · rw [h1]; dsimp only; rw [h2]
              · rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]; dsimp only
                rcases h4 with h4a | ⟨opkRec, err, h4a, h4b⟩
                · rw [h4a]
                · rw [h4a]; dsimp only; rw [h4b]; rfl
          ipm goal apply by herr paE saE hnone (by omega) (by omega)
          ipm frame)
        (fun kpkRec kpkPub kpkSec ourOpkKp idKpFut wB1 wD1 paN saN hkpk hkpkDec hopkRes hpaN hsaN => by
          ipm enter as [n01, n02, n03, n04, n05, n06, n07, n08, n09, n10, n11, n12, n13, n14, n15,
                        n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30,
                        n31, n32, n33, n34, n35, n36, n37, n38, n39]
          ipm have [g1, g2, g3, g4, g5] from hyp n39
          have heval97 := eval_at_b97 (lName := lName) (chIdOwn := chIdOwn)
            heval_peer htrust hpU.1 hver_f hpO.1 hpO.2.1 hpO.2.2.1 hkpk hkpkDec hopkRes
          have h97 := mdp_front_b97_to_b243 E hab retPost tailPost a (pa := paN) (sa := saN)
            (idKpFut := idKpFut) (wB0 := wB1) (wD0 := wD1)
            (dqCt := dqCt) (dqLoc := dqLoc) (dqRem := dqRem) (dqIdOwn := dqIdOwn)
            (dqOpk := dqOpk) (dqSpk := dqSpk) (dqKpkOt := dqKpkOt) (dqKpkLr := dqKpkLr) (dqFs := dqFs)
            (tree := tree) (chIdOwn := chIdOwn) (chIdPeers := chIdPeers) (chSpk := chSpk)
            (chKpkOt := chKpkOt) (chKpkLr := chKpkLr) (chOpk := chOpk)
            (lName := lName) (rName := rName) (lDev := lDev) (rDev := rDev)
            (pm := pm) (kp := kp) (innerAddrs := innerAddrs)
            (ourSpkKp := ourSpkKp) (ourOpkKp := ourOpkKp) (kpkPub := kpkPub) (kpkSec := kpkSec)
            (curr := curr) (curr' := curr') (Frame := Frame)
            ha (by omega) (by omega) hpO.2.2.1 ((hdom_pm false [] curr' hpU.1).2.2 rfl)
            (hdec_ok.imp_right fun h => h kp kpkRec kpkPub kpkSec hpO.2.2.1 hkpk hkpkDec)
            (fun ourIk ourIdSk hid => hbobPre ourIk ourIdSk ourSpkKp kp kpkRec kpkPub kpkSec ourOpkKp hid ⟨spkRec, hpO.1, hpO.2.1⟩ hpO.2.2.1 hkpk hkpkDec hopkRes)
            hv_id hv_reg heval97
            (fun paE saE hnone hpaE hsaE => herr paE saE hnone (by omega) (by omega))
            (fun prevF sd kU oU paOk saOk pko20 hsome hpko hpaOk hsaOk =>
              hok prevF sd kU oU paOk saOk pko20 hsome hpko (by omega) (by omega))
          dsimp only [mdpWpBlock] at h97
          ipm goal apply by h97
          ipm frame)
      dsimp only [mdpWpBlock] at h114
      ipm goal apply by h114
      ipm frame

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2
