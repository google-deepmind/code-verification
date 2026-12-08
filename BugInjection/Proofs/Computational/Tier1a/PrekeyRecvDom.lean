/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Crypto.Top
public import LibsignalBinary.Proofs.Crypto.Curve25519.Edwards
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
public import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
public import LibsignalBinary.Proofs.Protocol.CryptoHmac
public import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
public import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
public import LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a
public import LibsignalBinary.Proofs.Protocol.Pqxdh4a
public import LibsignalBinary.Proofs.Cli.Spec
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
public import LibsignalBinary.Proofs.Cli.LinkBudgets
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol
public import LibsignalBinary.Proofs.Cli.LinkPureLaws
public import LibsignalBinary.Proofs.Cli.MainBridge3
public import LibsignalBinary.Proofs.Cli.MainBridge5
public import LibsignalBinary.Proofs.Cli.MainBridge8
public import BugInjection.Proofs.Computational.Tier1a.KyberFacts
public import BugInjection.Proofs.Computational.Tier1a.SpqrRecvNoDecaps
public import BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant
public import BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail
public import BugInjection.Proofs.Computational.Tier1a.Bug03And31Accept
public import BugInjection.Proofs.Computational.Tier1a.Bug02Accept
public import BugInjection.Proofs.Computational.Tier1a.SmallSubgroupAccept
public import BugInjection.Proofs.Computational.Tier1a.Bug19CreateChain
public import BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMk
public import BugInjection.Proofs.Computational.Tier1a.RecvMutPure
public import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec
public import BugInjection.Proofs.Computational.Tier1a.Witnesses
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.SessionBuild5
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.DoubleRatchet1
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.RatchetKeys2

/-!
# Zero-Excuse Fresh-Bob PreKey Domain, Evaluator, & `CliExtProtocol` Bridges

Bridges `PrekeyRecvExec` + `RecvMutPure` + `Hooks v2`'s
`cliExtProtocol_of_ratchetCore` for all 7 Tier 1a fresh-Bob PreKey receive
mutants (`Bug03`, `SmallSubgroup`, `Bug31`, `Bug02`, `Bug19`, `Bug22`, `Bug33`)
and provides the clean zero-excuse `CliExtProtocol` constructor reused by
`Historical/WeakState`. Zero `LibsignalBinary/` edits, zero `SampleNttExcuseCtx`.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom

open Arm64
open Arm64.Process (ProcessOutcome bytesOfString initFsState)
open AtomSep (
  AbiCallOk Dfrac Entails GName SepPersistent SepProp emp pure_elim pure_intro
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_elim_left
  sepConj_elim_right sepConj_mono_left sepExists_elim sepExists_intro
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open CryptoGames (Party)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.HMAC (hmacWith keyToBytes32)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey KeyPair MessageKeyGenerator MessageType PrivateKey
  PublicKey RatchetState ReceiverChain ShaCompress SignalMessage
  SignalProtocolError TripleRatchet
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates kyber1024Decaps)
open CryptoVerification.E2E (PreKeyMessageFields wirePrekey)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Params recv recvKeyToSalt? spqrDeps spqrHkdfWith spqrV1
)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (
  Cmd Inputs Outcome OutcomeMatchesProcess PqParty PqxdhPartyInSpecDomain
  cliProcessInputs filesOf markKyberUsed partyAddress
  pqRecvInputs realCrypto realPEParams realPqxdhPrims removeOpk
  sessionFile stdinCapBytes
)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (pksmParse)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PANIC_HOOK_STACK)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  TopStateTight topStateTight_init topStateTight_length_le topStateTight_recv
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolCodecsCtx ProtocolCoreCtx ProtocolCryptoCtx ProtocolPqxdhCanonCtx
  ProtocolPqxdhCanonPlacement ProtocolRatchetPqxdhCtx
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (
  EdwardsTorsionFreeCtx EdwardsTorsionFreePlacement
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (
  protocolCodecsCtx_to_core
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolConsumeMkCtx ProtocolFindRecvChainCtx
  ProtocolHandshakeKeysDeriveCtx ProtocolInitBobSessionCtx ProtocolMkgGenCtx
  ProtocolPqxdhAcceptCtx ProtocolRootKeyCreateChainCtx ProtocolSetSessionStateCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoChainData ProtoChainKeyData ProtoSessionData
)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  initializeBobSessionSym pqxdhAcceptSym pqxdhDeriveKeys
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (initializeBobSessionAtom)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)
open LibsignalBinary.Proofs.Protocol.Pqxdh4a (
  initBobPostAcceptPhysNeed initBobPostAcceptSlotsNeed
  initBobPostAcceptSubStack
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (
  ratchetConsumeMkPhysNeed ratchetConsumeMkSlotsNeed ratchetConsumeMkStackNeed
)
open LibsignalBinary.Proofs.Cli.Spec (pkToE?)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor addrOfParty pqInputsFor pqRecvInputsFor
  pqRecvInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey serializeProtocolAddresses
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  applyTrProto consumeMessageKey_seed_len_lt evalMkgGenerateKeys
  initializeBobSessionSpec ratchetConsumeMessageKeySpec rootKeyCreateChainSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps HrmEval)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  TryDecryptWithStateBounded evalDhRatchetStep evalIsSelfSend
  evalTryDecryptWithState
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  SessionTargetReady handshakeDecPrekeyDom handshakeDecPrekeyEval
  handshakeProcessPrekeyEval
)
open LibsignalBinary.Proofs.Cli.MainDeps (hrmStackMax)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (CliStartupPlacement)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortPre CliAbortTidEnv CliMainStartupCtx
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliProtocolOps cliSpqrInitB2A cliStoresSpqrOps
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliStartupPlacement_of_full cli_memcpy_uninit_of_nonProtocol
  cli_memset_uninit_of_nonProtocol nonProtocol_to_protocolExtRo
  nonProtocol_to_runtime
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  CliRuntimeFmtCtx CliRuntimeFmtPlacement
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool (
  cli_spqr_initial_state_b2a_bounded_of_nonProtocol
  cli_spqr_initial_state_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cli_sha256_compress_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  ConsumeMkHook ProtocolCoreSubCtxs cliExtProtocol_of_nonProtocol
  cliExtProtocol_of_ratchetCore cliProtocolOpsWith
  cli_handshake_keys_derive_of_ctx
  cli_initialize_bob_session_of_ctxs cli_mkg_generate_keys_of_ctx
  cli_pksm_try_from_of_ctx cli_ratchet_consume_mk_of_ctxs
  cli_ratchet_find_recv_ck_of_ctx cli_root_key_create_chain_of_ctx
  cli_set_session_state_of_ctx cli_signal_msg_try_from_of_ctx
  cli_signal_msg_verify_mac_of_ctx
)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.MainBridge2 (validCliAddress_of_pair)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  RcsSeedInv SessionDataBounded SessionDataParts chainsOk_of_hsEvalDhRatchetStep
  chainsOk_of_rcsSeedInv dirValidRead_pqInputsFor sessionDataBounded_of_parts
  sessionDataParts_hsTryDecrypt spkFileBounded_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  commit_prekey_recv_fsView_for pksmParse_bounds
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  bundleFlat_nil cliExecEval cliExecPre cliExec_prekey_of_hrm_for
  nil_dirs_bundle pkToE?_inv
)
open BugInjection.Proofs.Computational.Tier1a.KyberFacts (
  kyber1024DecapsTerminates_compSk
)
open BugInjection.Proofs.Computational.Tier1a.SpqrRecvNoDecaps (
  SpqrRecvNoHdrDom cli_spqr_recv_noHdr_pool_of_nonProtocol
)
open BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant (
  initialize_bob_session_mutant_ok pqxdhAcceptSpecOf pqxdhBobEvalOf
)
open BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail (
  pqxdhPatchAcceptEval pqxdhPatchPreDecapsOk
)
open BugInjection.Proofs.Computational.Tier1a.Bug03And31Accept (
  PatchKind pqxdh_patch_accept_ok
)
open BugInjection.Proofs.Computational.Tier1a.Bug02Accept (
  Bug02HappyDom bug02AcceptEval bug02_accept_ok
)
open BugInjection.Proofs.Computational.Tier1a.SmallSubgroupAccept (
  SmallSubgroupHappyDom smallSubgroupAcceptEval small_subgroup_accept_ok
)
open BugInjection.Proofs.Computational.Tier1a.Bug19CreateChain (
  bug19CreateChainAtom bug19CreateChainEval bug19_root_key_create_chain_atom_ok
)
open BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMk (
  bug22ConsumeMkEval bug22_consume_message_key_eq_idx_ok
)
open BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMkDecomp (
  bug22ConsumeMkAtom
)
open BugInjection.Proofs.Computational.Tier1a.RecvMutPure (
  aliceAddrDev aliceAddrName aliceIk0 bobAddrDev bobAddrName bobIdSk0 bobIk0
  bobOpkKp0 bobSpkKp0 bug02TryFast bug03TryFast bug19TryFast bug22SessBytesFast
  bug31TryFast bug33TryFast cleanPksm0 cleanPksm0_eq cleanPksmOpk0
  cleanPksmOpk0_eq evalBobFast evalIsSelfSend_false_of_iks highBitPksm
  highBitPksm_eq mkBobSd smallSubgroupTryFast spqrInitB2AFast
  spqrInitB2AFast_eq
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec (
  recvMutStoresSpqrOps recvPrekeyOnlyHrmOps spqrRecvNoHdrDomBool
  spqrRecvNoHdrDom_of_bool_true
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  bobMe bobSt0 bobSt0Opk cleanMsg0 cleanMsgOpk0 highBitMsg0 kpk9 opk3Priv
  recvCoins0 spk7Priv spk7Sig
)

/-! ## 1. Pure `SessionDataParts`, `Bug22`, & Zero-Excuse `SessionTargetReady` -/

/-- Domain predicate for `Natural/Bug22`'s `consume_message_key` contract. -/
def bug22ConsumeMkDom (theirEk : PublicKey) (ck : ChainKey) (counter : BitVec 32)
    (_msgType : MessageType) (rs : RatchetState) : Prop :=
  counter = ck.index ∧
  ∃ idx, rs.receiverChains.findIdx? (fun c => c.senderRatchetKey == theirEk) =
    some idx

theorem bug22ConsumeMk_seed_len_lt (F : ShaCompress) (theirEk : PublicKey)
    (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType)
    {rs rs' : RatchetState} {mkg : MessageKeyGenerator}
    (hseed : ∀ rc ∈ rs.receiverChains, ∀ g ∈ rc.messageKeys,
      g.seed.length < 2 ^ 61)
    (hok : bug22ConsumeMkEval F theirEk ck counter msgType rs =
      (.ok mkg, rs')) : mkg.seed.length < 2 ^ 61 := by
  unfold bug22ConsumeMkEval at hok
  split_ifs at hok with hEq
  · cases hf : rs.receiverChains.findIdx? (fun c => c.senderRatchetKey == theirEk) with
    | none =>
      rw [hf] at hok
      exact consumeMessageKey_seed_len_lt F theirEk ck counter msgType hseed hok
    | some idx =>
      rw [hf] at hok; dsimp only at hok
      cases hg : rs.receiverChains[idx]? with
      | none =>
        rw [hg] at hok
        exact consumeMessageKey_seed_len_lt F theirEk ck counter msgType hseed hok
      | some rc =>
        rw [hg] at hok; injection hok with h1 _; injection h1 with h2
        rw [← h2]
        simp only [ChainKey.messageKeys, CryptoGames.Ratchet.chainHmac,
          LibsignalBinary.Proofs.Protocol.CryptoHmacInit.hmacWith_length]
        decide
  · exact consumeMessageKey_seed_len_lt F theirEk ck counter msgType hseed hok

private theorem mem_set_or {α : Type} :
    ∀ (l : List α) (i : Nat) (v y : α), y ∈ l.set i v → y = v ∨ y ∈ l
  | [], _, _, _, h => by simp at h
  | _ :: xs, 0, v, y, h =>
    (List.mem_cons.mp h).elim Or.inl fun hy => Or.inr (List.mem_cons_of_mem _ hy)
  | x :: xs, i + 1, v, y, h =>
    (List.mem_cons.mp h).elim (fun hy => Or.inr (hy ▸ List.mem_cons_self ..))
      fun hy => (mem_set_or xs i v y hy).elim Or.inl
        fun hm => Or.inr (List.mem_cons_of_mem x hm)

private theorem mem_drop_imp {α : Type} :
    ∀ (n : Nat) (l : List α) (y : α), y ∈ l.drop n → y ∈ l
  | 0, _, _, h => h
  | _ + 1, [], _, h => by cases h
  | n + 1, _ :: xs, y, h => List.mem_cons_of_mem _ (mem_drop_imp n xs y h)

private theorem rcsSeedInv_evalDhRatchetStep {pops : CliProtocolModelOps}
    {rs rs1 : RatchetState} {theirEk : PublicKey} {tape : List (BitVec 8)}
    {ck : ChainKey} (hinv : RcsSeedInv rs.receiverChains)
    (hstep : evalDhRatchetStep pops rs theirEk tape = some (rs1, ck))
    (hevict : pops.dhRatchetEvict = true := by rfl) :
    RcsSeedInv rs1.receiverChains := by
  unfold evalDhRatchetStep at hstep
  rw [hevict] at hstep; simp only [↓reduceIte] at hstep
  rcases hsc : rs.senderChain with _ | oldSc
  · rw [hsc] at hstep; cases hstep
  · rw [hsc] at hstep; dsimp only at hstep
    rcases hc1 : pops.createChainEval (keyToBytes32 rs.rootKey) theirEk
        oldSc.ratchetKey.privateKey with _ | ⟨rk1Bs, recvCk⟩
    · rw [hc1] at hstep; cases hstep
    · rw [hc1] at hstep; dsimp only at hstep; rw [dite_eq_iff] at hstep
      rcases hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
      · rcases hc2 : pops.createChainEval rk1Bs theirEk _ with _ | ⟨rk2Bs, sendCk⟩
        · rw [hc2] at hstep; cases hstep
        · rw [hc2] at hstep; dsimp only at hstep
          injection hstep with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
          refine ⟨by simp [List.length_drop]; omega, fun rc hrc => ?_⟩
          have hm := mem_drop_imp _ _ rc hrc
          rw [List.mem_append, List.mem_singleton] at hm
          exact hm.elim (hinv.2 rc) fun he => ⟨by simp [he], fun _ h => by rw [he] at h; cases h⟩
      · cases hstep

private theorem bug22ConsumeMk_preserves_rcsSeedInv {F : ShaCompress}
    {theirEk : PublicKey} {ck : ChainKey} {counter : BitVec 32}
    {msgType : MessageType} {rs rs' : RatchetState} {mkg : MessageKeyGenerator}
    (hinv : RcsSeedInv rs.receiverChains)
    (hdom : bug22ConsumeMkDom theirEk ck counter msgType rs)
    (hok : bug22ConsumeMkEval F theirEk ck counter msgType rs = (.ok mkg, rs')) :
    RcsSeedInv rs'.receiverChains := by
  rcases hdom with ⟨hEq, idx, hidx⟩
  have hlt : idx < rs.receiverChains.length :=
    LibsignalBinary.Proofs.Protocol.DoubleRatchet1a.findIdx_lt_length hidx
  have hget : rs.receiverChains[idx]? = some (rs.receiverChains[idx]'hlt) :=
    List.getElem?_eq_getElem hlt
  unfold bug22ConsumeMkEval at hok
  simp only [hEq, ↓reduceIte] at hok; rw [hidx] at hok; dsimp only at hok; rw [hget] at hok
  injection hok with _ hrs; subst hrs
  refine ⟨by simpa using hinv.1, fun rc hrc => ?_⟩
  rcases mem_set_or _ _ _ _ hrc with rfl | hm
  · exact hinv.2 (rs.receiverChains[idx]'hlt) (List.getElem_mem hlt)
  · exact hinv.2 rc hm

theorem sessionDataParts_hsTryDecrypt_bug22 {pops : CliProtocolModelOps}
    {sd sd'' : ProtoSessionData} {sm : SignalMessage} {msgType : MessageType}
    {sName rName : List (BitVec 8)} {sDev32 rDev32 : BitVec 32}
    {tape pt : List (BitVec 8)}
    (hp : SessionDataParts sd)
    (htr_inv : ∀ selfS tr, pops.trExtract sd selfS = .ok tr →
      RcsSeedInv tr.ratchet.receiverChains ∧
      TopStateTight realCrypto.F realPqxdhPrims.K tr.pqrState)
    (hafter : ∀ tr, applyTrProto tr (pops.trSessionAfter sd) = applyTrProto tr sd)
    (hcmk : pops.consumeMkEval = bug22ConsumeMkEval)
    (hcmk_dom : ∀ selfS tr, pops.trExtract sd selfS = .ok tr →
      (∀ ck, (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption =
          some (some ck) →
        bug22ConsumeMkDom sm.senderRatchetKey ck sm.counter msgType tr.ratchet) ∧
      ((tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption =
          some none →
        ∀ rs1 ck, evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape =
            some (rs1, ck) →
          bug22ConsumeMkDom sm.senderRatchetKey ck sm.counter msgType rs1))
    (hev : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops sd sm
      msgType sName sDev32 rName rDev32 tape = .ok (pt, sd''))
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl) :
    SessionDataParts sd'' := by
  have tail : ∀ {tr : TripleRatchet (List (BitVec 8))} {rs1 : RatchetState}
      {ck : ChainKey},
      RcsSeedInv rs1.receiverChains →
      TopStateTight realCrypto.F realPqxdhPrims.K tr.pqrState →
      bug22ConsumeMkDom sm.senderRatchetKey ck sm.counter msgType rs1 →
      (let (mkRes, rs2) := bug22ConsumeMkEval realCrypto.F sm.senderRatchetKey
          ck sm.counter msgType rs1
        match mkRes with
        | .error .panic => HrmEval.panic | .error _ => .err
        | .ok mkg =>
          match recv (spqrDeps realCrypto.F realPqxdhPrims.K)
              (spqrHkdfWith realCrypto.F) tr.pqrState sm.pqRatchet with
          | .error (.panic _) => .panic | .error (.err _) => .err
          | .ok spqrOut =>
            match recvKeyToSalt? spqrOut.key with
            | none => .panic | some salt =>
              let mks := evalMkgGenerateKeys realCrypto.F (.seed mkg) salt
              let serAddrs := serializeProtocolAddresses uuidTryParse
                sName sDev32 rName rDev32
              if !pops.verifyMacEval realCrypto.F sm serAddrs
                  tr.remoteIdentityKey tr.localIdentityKey mks.macKey then .err
              else match CryptoGames.LibsignalSession.aesCbcDecrypt
                  CryptoGames.AES256.aes256Dec
                  (CryptoVerification.LibsignalAesCbc.bytesToKey
                    (keyToBytes32 mks.cipherKey))
                  (CryptoGames.CBC.bytesToBlock
                    (CryptoGames.CBC.blockToBytesLE mks.iv))
                  sm.ciphertext with
                | none => .err
                | some pt' => .ok (pt',
                    let baseSd := applyTrProto
                      { tr with ratchet := rs2, pqrState := spqrOut.state }
                      (pops.trSessionAfter sd)
                    { baseSd with pendingPreKey := none, pendingKyberPreKey := none })) =
        .ok (pt, sd'') → SessionDataParts sd'' := by
    intro tr rs1 ck hrs1 htight hdom htail
    dsimp only at htail
    rcases hmk : bug22ConsumeMkEval realCrypto.F sm.senderRatchetKey ck
        sm.counter msgType rs1 with ⟨e_mk | mkg, rs2⟩
    · rw [hmk] at htail; cases e_mk <;> cases htail
    · rw [hmk] at htail; dsimp only at htail
      rcases hrv : recv (spqrDeps realCrypto.F realPqxdhPrims.K)
          (spqrHkdfWith realCrypto.F) tr.pqrState sm.pqRatchet with e_rv | spqrOut
      · rw [hrv] at htail; cases e_rv <;> cases htail
      · rw [hrv] at htail; dsimp only at htail
        rcases hsalt : recvKeyToSalt? spqrOut.key with _ | salt
        · rw [hsalt] at htail; cases htail
        · rw [hsalt] at htail; dsimp only at htail; split_ifs at htail
          rcases hdec : CryptoGames.LibsignalSession.aesCbcDecrypt
              CryptoGames.AES256.aes256Dec _ _ sm.ciphertext with _ | pt'
          · rw [hdec] at htail; cases htail
          · rw [hdec] at htail; injection htail with h'
            have hsd_eq := (Prod.mk.inj h').2
            rw [← hsd_eq, hafter]
            have hrs2 := bug22ConsumeMk_preserves_rcsSeedInv hrs1 hdom hmk
            have hrv_m : (spqrV1 realCrypto.F realPqxdhPrims.K).recv
                tr.pqrState sm.pqRatchet = .ok (spqrOut.state, salt) := by
              unfold spqrV1 CryptoVerification.LibsignalSpqrV1.spqrV1Assembled
                CryptoVerification.LibsignalSpqrV1.toSpqrModel
              dsimp only; rw [hrv]; dsimp only; rw [hsalt]
            have hpq2 := topStateTight_length_le realCrypto.F realPqxdhPrims.K
              (topStateTight_recv realCrypto.F realPqxdhPrims.K htight hrv_m)
            refine ⟨hp.1, hp.2.1, by simp [applyTrProto, keyToBytes32], hp.2.2.2.1,
              hpq2, fun sc hsc => ?_, ⟨rs2.receiverChains, rfl, hrs2⟩,
              (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
            dsimp only [applyTrProto] at hsc
            cases hsc0 : rs2.senderChain with
            | none => simp [hsc0] at hsc
            | some msc =>
              rw [hsc0] at hsc; injection hsc with hsc'; subst hsc'
              dsimp only [ProtoChainData.ofSenderChain]
              refine ⟨Or.inr (by simp [PublicKey.serialize]),
                Or.inr msc.ratchetKey.privateKey.bytes.toList_length,
                fun ck' hck => ?_, rfl⟩
              injection hck with hck'; subst hck'
              simp [ProtoChainKeyData.ofChainKey, keyToBytes32]
  unfold evalTryDecryptWithState at hev; rw [hcmk, hcommit] at hev
  simp only [↓reduceIte] at hev
  rcases htr : pops.trExtract sd (evalIsSelfSend sd rName sName) with _ | tr
  · rw [htr] at hev; cases hev
  · rw [htr] at hev; dsimp only at hev
    obtain ⟨hr_inv0, htight0⟩ := htr_inv _ tr htr
    obtain ⟨hdom_hit, hdom_step⟩ := hcmk_dom _ tr htr
    rcases hf : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption with
        _ | (_ | ck0)
    · rw [hf] at hev; cases hev
    · rw [hf] at hev; dsimp only at hev
      rcases hs : evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape with
          _ | ⟨rs1, ck⟩
      · rw [hs] at hev; cases hev
      · rw [hs] at hev
        exact tail (rcsSeedInv_evalDhRatchetStep hr_inv0 hs hevict) htight0
          (hdom_step hf rs1 ck hs) hev
    · rw [hf] at hev
      exact tail hr_inv0 htight0 (hdom_hit ck0 hf) hev

theorem sessionDataParts_of_pqxdhBobEval {acc :
      PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8))}
    {ourIk theirIk : IdentityKey} {ourIdSk : PrivateKey}
    {ourSpkKp ourRatchetKp : KeyPair} {theirEk : PublicKey}
    {kpkPub kpkSec ctBs : List (BitVec 8)} {ourOpkKp : Option KeyPair}
    {sd0 : ProtoSessionData} {rReg lReg : BitVec 32}
    (hbob : pqxdhBobEvalOf acc cliSpqrInitB2A ourIk ourIdSk ourSpkKp theirIk
      theirEk kpkPub kpkSec ctBs ourOpkKp false ourRatchetKp = .ok sd0)
    (hlen : ∀ rk ck pqrKey,
      acc ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp =
        .ok (rk, ck, pqrKey) →
      rk.length = 32 ∧ pqrKey.length = 32) :
    let sd := { sd0 with remoteRegistrationId := rReg, localRegistrationId := lReg }
    SessionDataParts sd ∧
    TopStateTight realCrypto.F realPqxdhPrims.K sd.pqRatchetState ∧
    sd.sessionVersion = 4#32 ∧
    sd.receiverChains = [] ∧
    sd.localIdentityPublic = ourIk.serialize ∧
    sd.remoteIdentityPublic = theirIk.serialize := by
  unfold pqxdhBobEvalOf at hbob
  cases hacc : acc ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp with
  | error e => rw [hacc] at hbob; cases hbob
  | ok trip =>
    rcases trip with ⟨rk, ck, pqrKey⟩
    rw [hacc] at hbob; injection hbob with hsd0; subst hsd0
    obtain ⟨hrk32, hpqr32⟩ := hlen rk ck pqrKey hacc
    have hspqr_eq : cliSpqrInitB2A false pqrKey =
        CryptoVerification.LibsignalSpqrV1.spqrV1Init realCrypto.F
          realPqxdhPrims.K .b2a (bytesToKey32 pqrKey) := by
      have h1 := LibsignalBinary.Proofs.Cli.LinkBudgets.cliSpqrInitB2A_initialState_ok
        false pqrKey
      unfold CryptoVerification.LibsignalSpqrV1.spqrV1Init
        CryptoVerification.LibsignalSpqrV1.spqrV1InitialStateFor
      rw [h1]
    have htight : TopStateTight realCrypto.F realPqxdhPrims.K
        (cliSpqrInitB2A false pqrKey) := by
      rw [hspqr_eq]
      exact topStateTight_init realCrypto.F realPqxdhPrims.K .b2a (bytesToKey32 pqrKey)
    dsimp only [LibsignalBinary.Proofs.Protocol.SessionBuild1.protoSessionNew]
    refine ⟨⟨by simp [IdentityKey.serialize, PublicKey.serialize],
      by simp [IdentityKey.serialize, PublicKey.serialize],
      hrk32, by simp [PublicKey.serialize],
      topStateTight_length_le realCrypto.F realPqxdhPrims.K htight,
      fun sc hsc => ?_, ⟨[], rfl, ⟨Nat.zero_le 5, nofun⟩⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
      htight, rfl, rfl, rfl, rfl⟩
    injection hsc with hsc'; subst hsc'
    refine ⟨Or.inr (by simp [PublicKey.serialize]),
      Or.inr ourRatchetKp.privateKey.bytes.toList_length,
      fun ck' hck => ?_, rfl⟩
    injection hck with hck'; subst hck'
    simp [ProtoChainKeyData.ofChainKey, keyToBytes32]

theorem pqxdhDeriveKeys_lengths (F : ShaCompress) (secrets : List (BitVec 8)) :
    (pqxdhDeriveKeys F secrets).1.length = 32 ∧
    (pqxdhDeriveKeys F secrets).2.2.length = 32 := by
  unfold pqxdhDeriveKeys CryptoGames.HKDF.hkdf
  have h96 : (CryptoGames.HKDF.hkdfExpand F
      (CryptoGames.HKDF.hkdfExtract F none secrets)
      LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhInfoBytes 96).length = 96 :=
    LibsignalBinary.Proofs.Protocol.Pqxdh1a.hkdfExpand_96_length F _ _
  exact ⟨by simp [h96], by simp [h96]⟩

/-- Zero-excuse generalization of `MainBridge8.sessionTargetReady_and_post_of_parts_for`
using `Or.inr hspqr_term` (`SpqrRecvNoHdrDom`) and arbitrary `consumeMkEval`. -/
theorem sessionTargetReady_and_post_of_parts_noExcuse
    {pops : CliProtocolModelOps} {body : List (BitVec 8)}
    {pm : PreKeySignalMessage} (sd : ProtoSessionData) (rc : BitVec 256)
    (hp : SessionDataParts sd)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes)
    (hparse : pksmParse body = some pm)
    (hver : pops.allowSignalMsgVerifyMac)
    (hfmt : pops.allowAllocFormat)
    (hcmk : pops.allowConsumeMk)
    (hset : pops.allowSetSessionState)
    (hevict : pops.dhRatchetEvict = true)
    (htry : ∀ sd_ sm mt rn rd ln ld tp,
      pops.tryDecryptPred sd_ sm mt rn rd ln ld tp)
    (htr_pqr : ∀ pqr, TopStateTight realCrypto.F realPqxdhPrims.K pqr →
      pops.trPqrValid pqr)
    (htr_inv : ∀ selfS tr, pops.trExtract sd selfS = .ok tr →
      RcsSeedInv tr.ratchet.receiverChains ∧
      TopStateTight realCrypto.F realPqxdhPrims.K tr.pqrState ∧
      (selfS = false → tr.ratchet.maxForwardJumps ≤ 25000))
    (hspqr_term : ∀ selfS tr, pops.trExtract sd selfS = .ok tr →
      pops.spqrRecvTerminates tr.pqrState pm.message.pqRatchet)
    (hcmk_dom_hit : ∀ selfS tr, pops.trExtract sd selfS = .ok tr →
      ∀ ck mt, (tr.ratchet.findReceiverChainKey pm.message.senderRatchetKey).toOption =
          some (some ck) →
        pops.consumeMkDom pm.message.senderRatchetKey ck pm.message.counter mt
          tr.ratchet)
    (hcmk_dom_step : ∀ selfS tr, pops.trExtract sd selfS = .ok tr →
      (tr.ratchet.findReceiverChainKey pm.message.senderRatchetKey).toOption =
        some none →
      ∀ rs1 ck mt,
        evalDhRatchetStep pops tr.ratchet pm.message.senderRatchetKey
          (keyToBytes32 rc) = some (rs1, ck) →
        pops.consumeMkDom pm.message.senderRatchetKey ck pm.message.counter mt
          rs1)
    (hpost : ∀ pt sd'',
      evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops sd pm.message
        .preKey aliceAddrName (aliceAddrDev.zeroExtend 32) bobAddrName
        (bobAddrDev.zeroExtend 32) (keyToBytes32 rc) = .ok (pt, sd'') →
      SessionDataBounded sd'') :
    SessionTargetReady realCrypto.F realPqxdhPrims.K pops sd pm
      aliceAddrName aliceAddrDev bobAddrName bobAddrDev (keyToBytes32 rc) ∧
    (∀ pt sd'',
      evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops sd pm.message
        .preKey aliceAddrName (aliceAddrDev.zeroExtend 32) bobAddrName
        (bobAddrDev.zeroExtend 32) (keyToBytes32 rc) = .ok (pt, sd'') →
      SessionDataBounded sd'') := by
  have hpair := validAddressPair_partyAddress
  have hbd := sessionDataBounded_of_parts hp
  have hcap_val : stdinCapBytes = 2 ^ 20 := rfl
  obtain ⟨_, _, _, hser_ge, hser_lt, hct_lt, hpq_lt, _⟩ := pksmParse_bounds hparse
  have htd_bnd : TryDecryptWithStateBounded realCrypto.F realPqxdhPrims.K pops
      sd pm.message aliceAddrName bobAddrName (keyToBytes32 rc) := by
    refine ⟨by rw [hp.1]; decide, by rw [hp.2.1]; decide, by decide,
      LibsignalBinary.Proofs.Cli.MainBridge2.serviceIdParse_validCliName
        (validCliAddress_of_pair hpair .A),
      LibsignalBinary.Proofs.Cli.MainBridge2.serviceIdParse_validCliName
        (validCliAddress_of_pair hpair .B),
      by omega, by simp only [List.length_cons] at hcap; omega,
      by simp only [List.length_cons] at hcap; omega,
      by simp only [List.length_cons] at hcap; unfold MAX_MALLOC_REQ; omega,
      fun selfS tr htr => ?_⟩
    obtain ⟨hrc_inv, htight, hmfj⟩ := htr_inv selfS tr htr
    obtain ⟨rcs, hrcs_eq, _⟩ := hp.2.2.2.2.2.2.1
    have hpq_le := topStateTight_length_le realCrypto.F realPqxdhPrims.K htight
    exact ⟨⟨rcs, hrcs_eq⟩, chainsOk_of_rcsSeedInv hrc_inv,
      fun hself => hmfj (by
        rw [hself]; unfold evalIsSelfSend
        cases decodeIdentityKey sd.localIdentityPublic
        · rfl
        · split_ifs
          · rfl
          · cases decodeIdentityKey sd.remoteIdentityPublic
            · rfl
            · exact LibsignalBinary.Proofs.Cli.MainBridge2.isSameAccountBool_validPair
                hpair .B _ _),
      fun rs1 ck hs =>
        (chainsOk_of_hsEvalDhRatchetStep (chainsOk_of_rcsSeedInv hrc_inv) hs hevict).2,
      by omega, htr_pqr _ htight, by have := hrc_inv.1; omega,
      fun rc' hr' g hg => by have := (hrc_inv.2 rc' hr').2 g hg; omega,
      fun _ => by simp [keyToBytes32],
      Or.inr (hspqr_term selfS tr htr), hver, hfmt, hcmk,
      hcmk_dom_hit selfS tr htr, hcmk_dom_step selfS tr htr⟩
  refine ⟨⟨hbd.1, hbd.2.2.2.2.2.2.2.2.1, hbd.2.1, hbd.2.2.1, htd_bnd,
    htry _ _ _ _ _ _ _ _, hset,
    fun selfS tr htr rc' hr' => chainsOk_of_rcsSeedInv (htr_inv selfS tr htr).1 rc' hr',
    fun pt sd'' hev => ?_⟩, hpost⟩
  have hb' := hpost pt sd'' hev
  refine ⟨hb'.1, hb'.2.2.2.2.2.2.2.2.1, fun ch hch => ?_, fun ch hch => ?_⟩
  · obtain ⟨_, _, _, hlen, hmk_ok⟩ := hb'.2.2.2.2.2.2.2.2.2.1 ch hch
    refine ⟨hlen, fun mk hmk => ?_⟩
    obtain ⟨e1, e2, e3, h4⟩ := hmk_ok mk hmk; simp [e1, e2, e3, h4]
  · rw [(hb'.2.2.2.2.2.2.2.2.2.2.1 ch hch).2.2.2]; exact ⟨Nat.zero_le _, nofun⟩

/-! ## 2. Turnkey Zero-Excuse `CliExtProtocol` Builders (`Hooks v2`) -/

/-- Zero-excuse clean `CliProtocolModelOps` (`allowSampleNttExcuse := False`,
`spqrRecvTerminates := SpqrRecvNoHdrDom`). -/
noncomputable def recvCleanOps : CliProtocolModelOps :=
  cliProtocolOpsWith False True SpqrRecvNoHdrDom (allowSetUnack := False)

/-- Zero-excuse `Pqxdh::accept` mutant `CliProtocolModelOps` (`Bug03`,
`SmallSubgroup`, `Bug31`, `Bug02`). -/
noncomputable def recvPqxdhMutOps
    (preDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey →
      PublicKey → List (BitVec 8) → Option KeyPair → Bool)
    (bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey →
      PublicKey → List (BitVec 8) → Option KeyPair → Prop)
    (acc : PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8))) :
    CliProtocolModelOps :=
  { cliProtocolOpsWith False True SpqrRecvNoHdrDom True True True true
      cliProtocolOps.tryDecryptPred bobPre (pqxdhBobEvalOf acc cliSpqrInitB2A)
      cliProtocolOps.createChainEval
      ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩
      cliProtocolOps.consumeMkDom cliProtocolOps.verifyMacEval
      cliProtocolOps.deriveKeys (allowSetUnack := False) with
    bobPreDecapsOk := preDecapsOk }

/-- Zero-excuse `Natural/Bug19` `CliProtocolModelOps`. -/
noncomputable def recvBug19Ops : CliProtocolModelOps :=
  cliProtocolOpsWith False True SpqrRecvNoHdrDom True True True true
    cliProtocolOps.tryDecryptPred cliProtocolOps.bobPre cliProtocolOps.bobEval
    (bug19CreateChainEval realCrypto.F)
    ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩
    cliProtocolOps.consumeMkDom cliProtocolOps.verifyMacEval
    cliProtocolOps.deriveKeys (allowSetUnack := False)

/-- Zero-excuse `Natural/Bug22` `CliProtocolModelOps`. -/
noncomputable def recvBug22Ops : CliProtocolModelOps :=
  cliProtocolOpsWith False True SpqrRecvNoHdrDom True True True true
    cliProtocolOps.tryDecryptPred cliProtocolOps.bobPre cliProtocolOps.bobEval
    cliProtocolOps.createChainEval
    ⟨bug22ConsumeMkEval, bug22ConsumeMk_seed_len_lt⟩ bug22ConsumeMkDom
    cliProtocolOps.verifyMacEval cliProtocolOps.deriveKeys
    (allowSetUnack := False)

private theorem mainCtx_to_loaded {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {m : MallocngIface onExit pl}
    {LoadedCtx P : SepProp} {sp0 phdrAddr entryAddr tp : BitVec 64}
    {i : Inputs} {phnum : Nat} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (h : LoadedCtx ⊢ P) :
    CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 i phdrAddr entryAddr tp phnum
      lseFlag featWord ⊢ P :=
  Entails.trans (by unfold CliMainStartupCtx; sep_cancel) h

private theorem mainCtx_to_mCtx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {m : MallocngIface onExit pl}
    {LoadedCtx : SepProp} {sp0 phdrAddr entryAddr tp : BitVec 64}
    {i : Inputs} {phnum : Nat} {lseFlag : BitVec 8} {featWord : BitVec 64} :
    CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 i phdrAddr entryAddr tp phnum
      lseFlag featWord ⊢ m.Ctx := by
  unfold CliMainStartupCtx; sep_cancel

private theorem mainCtx_to_maxLogOff {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {m : MallocngIface onExit pl}
    {LoadedCtx : SepProp} {sp0 phdrAddr entryAddr tp : BitVec 64}
    {i : Inputs} {phnum : Nat} {lseFlag : BitVec 8} {featWord : BitVec 64} :
    CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 i phdrAddr entryAddr tp phnum
      lseFlag featWord ⊢
      LibsignalBinary.Proofs.Protocol.DefsSpecsWire.MaxLogOffCtx pl := by
  unfold CliMainStartupCtx; sep_cancel

private theorem mainCtx_to_lse {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    {m : MallocngIface onExit pl}
    {LoadedCtx : SepProp} {sp0 phdrAddr tp : BitVec 64}
    {i : Inputs} {phnum : Nat} {lseFlag : BitVec 8} {featWord : BitVec 64} :
    CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 i phdrAddr entryAddr tp phnum
      lseFlag featWord ⊢
      AtomSep.ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics")
        .discarded lseFlag :=
  LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.mainCtx_to_lse hfull

theorem cliRecvProtocolExtSupp {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {ctx : SepProp} [SepPersistent ctx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hwire : WireSatisfiesModule pl)
    (hstat : ctx ⊢
      CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.ProtocolExtSupplement
      onExit pl ctx kyber1024Decaps := by
  have cf := LibsignalBinary.Proofs.Crypto.Top.crypto_full_satisfies
    hfull.cryptoFull
  have hcfull :=
    LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.nonProtocol_to_cryptoFull hstat
  exact
    { subtle_black_box_dalek_ok :=
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl)
          (fun _ _ => Entails.rfl)
          (cf.curve25519.subtle_black_box_u8_ok
            (Entails.trans hcfull
              (LibsignalBinary.Proofs.Crypto.BundleSpec.cryptoFullLoadedCtx_curve25519 pl)))
      subtle_black_box_hpke_ok :=
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl)
          (fun _ _ => Entails.rfl)
          (hwire.subtle_black_box_u8_ok
            (LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.nonProtocol_to_wire hstat))
      kyber_decaps_term_ok := fun dkPtr ctPtr sretPtr dqDk dqCt dk ct =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl)
          (fun _ _ => Entails.rfl)
          (cf.mlkem.kyber1024_decaps_term_ok
            (Entails.trans hcfull
              (LibsignalBinary.Proofs.Crypto.BundleSpec.cryptoFullLoadedCtx_mlkem pl))
            65536 dkPtr ctPtr sretPtr dqDk dqCt dk ct
            (by decide : 36096 ≤ 65536)) }

private theorem roData_ptsTo {atom : AtomSep.ObjLink.ObjDataAtom} {pl : LinkPlacement}
    (hrel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by rfl) :
    RODataAtomLoaded atom pl ⊢
      AtomSep.ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  simpa [List.take_of_length_le (Nat.le_of_eq hlen)] using
    AtomSep.roDataAtomLoaded_extract_slice (atom := atom) (pl := pl) (off := 0)
      (len := atom.size) (by omega) hrel hlen

/-- Zero-excuse clean `CliExtProtocol` constructor (`Bug33` & `WeakState`). -/
theorem cliExtProtocol_recv_clean {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes
      tdataBytes)
    (hload : LoadedCtx ⊢
      CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hrat_full : LoadedCtx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hset_ctx : LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (hfind_ctx : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hroLoc : LoadedCtx ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx pl)
    (hcodecs : LoadedCtx ⊢ ProtocolCodecsCtx pl)
    (hfmt_load : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hcanonCtx : LoadedCtx ⊢ ProtocolPqxdhCanonCtx pl)
    (htfCtx : LoadedCtx ⊢ EdwardsTorsionFreeCtx pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl := by exact {})
    (hplTf : EdwardsTorsionFreePlacement pl := by exact {}) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i P
      phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 i phdrAddr
      entryAddr tp phnum lseFlag featWord
    let abortPre := CliAbortPre (CliAbortTidEnv pl P tp tdataBytes)
    CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K
      recvCleanOps abortPre :=
  let hpl := cliStartupPlacement_of_full hfull
  let hcodecsCore := Entails.trans hcodecs protocolCodecsCtx_to_core
  cliExtProtocol_of_ratchetCore (ExtraCtx := emp)
    (allowExcuse := False) (allowVerifyMac := True)
    (spqrRecvTerm := SpqrRecvNoHdrDom) (allowSetUnack := False)
    hpl hplFmt hrt hwire rfl hload hprot (fun _ => hfmt_load)
    (fun hf => False.elim hf)
    (fun sretPtr slicePtr dq bs pa sa _ =>
      cli_signal_msg_try_from_of_ctx (ExtraCtx := emp) hpl hrt hwire hload
        hprot hcodecsCore sretPtr slicePtr dq bs pa sa)
    (fun _ =>
      cli_pksm_try_from_of_ctx (ExtraCtx := emp) hpl hrt hwire hload hprot
        hcodecsCore)
    (fun hf => False.elim hf)
    (fun _ => cli_set_session_state_of_ctx (ExtraCtx := emp) hpl hload hprot
      hset_ctx)
    (fun _ => cli_signal_msg_verify_mac_of_ctx (ExtraCtx := emp) hpl hrt hwire
      hload hprot hcodecs)
    (cli_handshake_keys_derive_of_ctx (ExtraCtx := emp) hpl hload hprot
      (Entails.trans hrat_full
        LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.protocolRatchetPqxdhCtx_to_handshakeKeysDerive))
    (cli_initialize_bob_session_of_ctxs (ExtraCtx := emp)
      (bobPre := cliProtocolOps.bobPre) hpl hrt hwire hplCanon hplTf hload hprot
      (Entails.trans hrat_full
        LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.protocolRatchetPqxdhCtx_to_pqxdhAccept)
      (Entails.trans hrat_full
        LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.protocolRatchetPqxdhCtx_to_initBobSession)
      hcanonCtx htfCtx
      (fun p a sr dqP dqA unauth ak pa sa =>
        cli_spqr_initial_state_b2a_bounded_of_nonProtocol hfull hrt i P sp0 γ
          (mainCtx_to_loaded hload) mainCtx_to_maxLogOff mainCtx_to_mCtx
          1572864 384 (by decide) (by decide) p a sr dqP dqA unauth ak pa sa))
    (fun hf => False.elim hf)
    (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) hpl hrt hwire hload
      hprot
      (Entails.trans hrat_full
        LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.protocolRatchetPqxdhCtx_to_rootKeyCreateChain))
    (fun _ => cli_mkg_generate_keys_of_ctx (ExtraCtx := emp) hpl hload hprot
      (Entails.trans hrat_full
        LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.protocolRatchetPqxdhCtx_to_mkgGen))
    (cli_ratchet_find_recv_ck_of_ctx (ExtraCtx := emp) hpl hwire hload hprot
      hfind_ctx)
    (fun _ => cli_ratchet_consume_mk_of_ctxs (ExtraCtx := emp)
      (consumeMkDom := cliProtocolOps.consumeMkDom)
      hpl hrt hwire htls rfl hload hprot hfind_ctx
      (Entails.trans hrat_full
        LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.protocolRatchetPqxdhCtx_to_consumeMk)
      hroLoc)
    (fun p a sr dqP dqK params ePre pa sa =>
      cli_spqr_initial_state_of_nonProtocol hfull hrt i P sp0 γ
        (mainCtx_to_loaded hload) mainCtx_to_maxLogOff mainCtx_to_mCtx
        p a sr dqP dqK params ePre pa sa)
    (fun stP msgP srP dqS dqM stB msgB pa sa =>
      cli_spqr_recv_noHdr_pool_of_nonProtocol hfull hrt hplFmt i P sp0 γ lseFlag
        (mainCtx_to_loaded hload) (mainCtx_to_loaded hfmt_load) (mainCtx_to_lse hfull)
        mainCtx_to_maxLogOff mainCtx_to_mCtx stP msgP srP dqS dqM stB msgB pa sa)
    (fun hf => False.elim hf)

/-- Zero-excuse `Pqxdh::accept` mutant `CliExtProtocol` constructor (`Bug03`,
`SmallSubgroup`, `Bug31`, `Bug02`), taking any `haccept_ok` matching
`pqxdhAcceptSpecOf`. -/
theorem cliExtProtocol_recv_pqxdhMut {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (preDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey →
      PublicKey → List (BitVec 8) → Option KeyPair → Bool)
    (bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey →
      PublicKey → List (BitVec 8) → Option KeyPair → Prop)
    (acc : PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)))
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes
      tdataBytes)
    (hload : LoadedCtx ⊢
      CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hset_ctx : LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (hfind_ctx : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hcodecs : LoadedCtx ⊢ ProtocolCodecsCtx pl)
    (hderive_ctx : LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx pl)
    (hbob_ctx : LoadedCtx ⊢ ProtocolInitBobSessionCtx pl)
    (hrc_ctx : LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx pl)
    (hmkg_ctx : LoadedCtx ⊢ ProtocolMkgGenCtx pl)
    (hcmk_ctx : LoadedCtx ⊢ ProtocolConsumeMkCtx pl)
    (hroLoc : LoadedCtx ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx pl)
    (hfmt_load : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (haccept_ok :
      let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i P
        phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 i phdrAddr
        entryAddr tp phnum lseFlag featWord
      ∀ sretAccPtr paramsPtr ctBoxPtr dqP dqCt oIk oSk oSpk tIk tEk kPub kSec
        ctBs oOpk selfS pa sa,
        bobPre oIk oSk oSpk tIk tEk ctBs oOpk →
        kSec.length = 3168 →
        AbiCallOk onExit (pl.symAddr pqxdhAcceptSym) mainCtx
          (pqxdhAcceptSpecOf (preDecapsOk oIk oSk oSpk tIk tEk ctBs oOpk)
            (acc oSk oSpk tIk tEk kSec ctBs oOpk) m.Heap m.Block sretAccPtr
            paramsPtr ctBoxPtr dqP dqCt oIk oSk oSpk tIk tEk kPub kSec ctBs
            oOpk selfS pa sa pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed
            (4944 + pqxdhAcceptSubStack m))) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i P
      phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 i phdrAddr
      entryAddr tp phnum lseFlag featWord
    let abortPre := CliAbortPre (CliAbortTidEnv pl P tp tdataBytes)
    CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K
      (recvPqxdhMutOps preDecapsOk bobPre acc) abortPre := by
  intro onExit tp m mainCtx abortPre
  let hpl := cliStartupPlacement_of_full hfull
  have hspqr_init_b2a : ∀ p a sr dqP dqA unauth ak pa sa,
      AbiCallOk onExit
        (pl.symAddr LibsignalBinary.Proofs.Protocol.Placement.spqrInitialStateSym)
        mainCtx
        (LibsignalBinary.Proofs.Protocol.DefsSpecsWire.spqrInitialStateB2ACallSpec
          cliSpqrInitB2A m.Heap m.Block
          (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) 1572864 384
          p a sr dqP dqA unauth ak pa sa) :=
    fun p a sr dqP dqA unauth ak pa sa =>
      cli_spqr_initial_state_b2a_bounded_of_nonProtocol hfull hrt i P sp0 γ
        (mainCtx_to_loaded hload) mainCtx_to_maxLogOff mainCtx_to_mCtx
        1572864 384 (by decide) (by decide) p a sr dqP dqA unauth ak pa sa
  have hbase : CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K
      (cliProtocolOpsWith False True SpqrRecvNoHdrDom True True True true
        cliProtocolOps.tryDecryptPred (fun _ _ _ _ _ _ _ => False)
        (pqxdhBobEvalOf acc cliSpqrInitB2A) cliProtocolOps.createChainEval
        ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩
        cliProtocolOps.consumeMkDom cliProtocolOps.verifyMacEval
        cliProtocolOps.deriveKeys (allowSetUnack := False)) abortPre :=
    cliExtProtocol_of_ratchetCore (ExtraCtx := emp)
      (sp0 := sp0) (tp := tp) (i := i) (P := P) (phnum := phnum) (γ := γ)
      (lseFlag := lseFlag) (featWord := featWord)
      (allowExcuse := False) (allowVerifyMac := True)
      (spqrRecvTerm := SpqrRecvNoHdrDom)
      (allowSetSessionState := True) (allowAllocFormat := True)
      (allowConsumeMk := True) (dhRatchetEvict := true)
      (tryDecryptPred := cliProtocolOps.tryDecryptPred)
      (bobPre := fun _ _ _ _ _ _ _ => False)
      (bobEval := pqxdhBobEvalOf acc cliSpqrInitB2A)
      (createChainEval := cliProtocolOps.createChainEval)
      (consumeMk := ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩)
      (consumeMkDom := cliProtocolOps.consumeMkDom)
      (verifyMacEval := cliProtocolOps.verifyMacEval)
      (deriveKeys := cliProtocolOps.deriveKeys)
      (commitSpqrState := true)
      (allowSetUnack := False)
      hpl hplFmt hrt hwire rfl hload hprot (fun _ => hfmt_load)
      (fun hf => False.elim hf)
      (fun sretPtr slicePtr dq bs pa sa _ =>
        cli_signal_msg_try_from_of_ctx (ExtraCtx := emp) hpl hrt hwire hload
          hprot (Entails.trans hcodecs protocolCodecsCtx_to_core) sretPtr
          slicePtr dq bs pa sa)
      (fun _ =>
        cli_pksm_try_from_of_ctx (ExtraCtx := emp) hpl hrt hwire hload hprot
          (Entails.trans hcodecs protocolCodecsCtx_to_core))
      (fun hf => False.elim hf)
      (fun _ => cli_set_session_state_of_ctx (ExtraCtx := emp) hpl hload hprot
        hset_ctx)
      (fun _ => cli_signal_msg_verify_mac_of_ctx (ExtraCtx := emp) hpl hrt hwire
        hload hprot hcodecs)
      (cli_handshake_keys_derive_of_ctx (ExtraCtx := emp) hpl hload hprot
        hderive_ctx)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        AtomSep.Reaches.assert_pure (φ := False)
          (by dsimp only [initializeBobSessionSpec]
              exact (sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans
                ((sepConj_elim_right _ _).trans ((sepConj_elim_left _ _).trans
                  (pure_elim fun h => pure_intro h.2.2.2.2.2.2.1)))))
          False.elim)
      (fun hf => False.elim hf)
      (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) hpl hrt hwire hload
        hprot hrc_ctx)
      (fun _ => cli_mkg_generate_keys_of_ctx (ExtraCtx := emp) hpl hload hprot
        hmkg_ctx)
      (cli_ratchet_find_recv_ck_of_ctx (ExtraCtx := emp) hpl hwire hload hprot
        hfind_ctx)
      (fun _ => cli_ratchet_consume_mk_of_ctxs (ExtraCtx := emp)
        (consumeMkDom := cliProtocolOps.consumeMkDom)
        hpl hrt hwire htls rfl hload hprot hfind_ctx hcmk_ctx hroLoc)
      (fun p a sr dqP dqK params ePre pa sa =>
        cli_spqr_initial_state_of_nonProtocol hfull hrt i P sp0 γ
          (mainCtx_to_loaded hload) mainCtx_to_maxLogOff mainCtx_to_mCtx
          p a sr dqP dqK params ePre pa sa)
      (fun stP msgP srP dqS dqM stB msgB pa sa =>
        cli_spqr_recv_noHdr_pool_of_nonProtocol hfull hrt hplFmt i P sp0 γ lseFlag
          (mainCtx_to_loaded hload) (mainCtx_to_loaded hfmt_load) (mainCtx_to_lse hfull)
          mainCtx_to_maxLogOff mainCtx_to_mCtx stP msgP srP dqS dqM stB msgB pa sa)
      (fun hf => False.elim hf)
  have hbob_mut : ∀ sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk
      tIk tEk kPub kSec ctBs oOpk selfS rKp pa sa,
      AbiCallOk onExit (pl.symAddr initializeBobSessionSym) mainCtx
        (initializeBobSessionSpec m.Heap m.Block preDecapsOk
          (pqxdhBobEvalOf acc cliSpqrInitB2A) sretPtr pPtr ctBoxPtr rKpPtr
          dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS rKp
          pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots
          cliProtocolOps.callStack bobPre) := by
    intro sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk
      kPub kSec ctBs oOpk selfS rKp pa sa rb cap hsp hneed
    refine AtomSep.Reaches.assert_pure
        (φ := bobPre oIk oSk oSpk tIk tEk ctBs oOpk ∧ kSec.length = 3168) ?_
        fun ⟨hbp, hk3168⟩ => ?_
    · dsimp only [initializeBobSessionSpec,
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.RecipientParamsOwn,
        LibsignalBinary.Proofs.Protocol.DefsLayout.KemKeyPairOwn]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜rb.x8 = sretPtr ∧ rb.x0 = pPtr ∧ rb.x1 = rKpPtr ∧
          sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
          (preDecapsOk oIk oSk oSpk tIk tEk ctBs oOpk = true →
            Kyber1024DecapsTerminates kSec) ∧
          bobPre oIk oSk oSpk tIk tEk ctBs oOpk ∧
          cliProtocolOps.callPhys ≤ pa ∧ cliProtocolOps.callSlots ≤ sa⌝ ∗
        (AtomSep.sepExists fun pad6 : List (BitVec 8) =>
          ⌜pPtr.toNat + 304 ≤ 2 ^ 64 ∧ pad6.length = 6⌝ ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyPairAt pPtr dqP oIk oSk ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.KeyPairAt (pPtr + 64#64) dqP oSpk ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (pPtr + 128#64) dqP tIk ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (pPtr + 160#64) dqP tEk ∗
          (⌜(pPtr + 192#64).toNat + 32 ≤ 2 ^ 64 ∧ kPub.length = 1568 ∧
              kSec.length = 3168⌝ ∗
            LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (pPtr + 192#64) dqP kPub ∗
            LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (pPtr + 192#64 + 16#64) dqP kSec) ∗
          AtomSep.ptsToU64 (pPtr + 224#64) dqP ctBoxPtr ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKeyPairAt (pPtr + 232#64) dqP oOpk ∗
          AtomSep.ptsToU8 (pPtr + 297#64) dqP (if selfS = true then 1#8 else 0#8) ∗
          AtomSep.ptsTo (pPtr + 298#64) dqP pad6) ∗ _) ?_
      refine pure_sepConj_elim_left fun h1 =>
        (sepConj_elim_left _ _).trans (sepExists_elim fun _ =>
          (sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans
            ((sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans
              ((sepConj_elim_right _ _).trans ((sepConj_elim_left _ _).trans
                ((sepConj_elim_left _ _).trans
                  (pure_elim fun h2 => pure_intro ⟨h1.2.2.2.2.2.2.1, h2.2.2⟩))))))))
    have hms : m.mallocStackNeed = 4880 := rfl
    have hrs : m.reallocStackNeed = 4960 := rfl
    have hfs : m.freeStackNeed = 1680 := rfl
    have hbob_ctx_m := mainCtx_to_loaded (m := m) (sp0 := sp0) (i := i)
      (phdrAddr := phdrAddr) (entryAddr := entryAddr) (tp := tp) (phnum := phnum)
      (lseFlag := lseFlag) (featWord := featWord) hbob_ctx
    have hro480_m : mainCtx ⊢ AtomSep.ptsTo
        (pl.atomAddr LibsignalBinary.Generated.Protocol.cst16_off480AtomId)
        .discarded LibsignalBinary.Generated.Protocol.cst16_off480Atom.bytes :=
      Entails.trans (Entails.trans (mainCtx_to_loaded hprot.session)
        (by unfold LibsignalBinary.Proofs.Protocol.Placement.ProtocolSessionCoreCtx; sep_cancel))
        (Entails.trans (LibsignalBinary.Proofs.Protocol.Placement.ro_alias_cst16_off480
          hfull.protocolFull.core)
          (roData_ptsTo (atom := LibsignalBinary.Generated.Protocol.cst16_off480Atom)))
    have hok := initialize_bob_session_mutant_ok preDecapsOk acc cliSpqrInitB2A m
      sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub
      kSec ctBs oOpk selfS rKp pa sa cliProtocolOps.callPhys
      cliProtocolOps.callSlots cliProtocolOps.callStack
      pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed (4944 + pqxdhAcceptSubStack m)
      hfull.protocolFull.core.sym_50
      (fun off => hfull.protocolFull.core.no_veneers initializeBobSessionAtom.id off)
      (Entails.trans hbob_ctx_m (by unfold ProtocolInitBobSessionCtx; sep_cancel))
      (Entails.trans (Entails.trans hbob_ctx_m
        (by unfold ProtocolInitBobSessionCtx; sep_cancel))
        (roData_ptsTo (atom := LibsignalBinary.Generated.Protocol.cst16_off470Atom)))
      hro480_m
      (Entails.trans (Entails.trans hbob_ctx_m
        (by unfold ProtocolInitBobSessionCtx; sep_cancel))
        (roData_ptsTo (atom := LibsignalBinary.Generated.Protocol.cst16_off490Atom)))
      hrt (nonProtocol_to_runtime (mainCtx_to_loaded hload)) mainCtx_to_mCtx
      hspqr_init_b2a
      (fun sretP selfP kpP ckP dqKp sd kp ck pa' sa' =>
        LibsignalBinary.Proofs.Protocol.SessionBuild5.session_state_with_sender_chain_sym_ok
          m sretP selfP kpP ckP dqKp .full sd kp ck pa' sa'
          LibsignalBinary.Proofs.Protocol.SessionBuild5a.sessionStateWithSenderChainPhysNeed
          LibsignalBinary.Proofs.Protocol.SessionBuild5a.sessionStateWithSenderChainSlotsNeed
          (LibsignalBinary.Proofs.Protocol.SessionBuild5a.sessionStateWithSenderChainStackNeed m)
          hfull.protocolFull.core hrt (mainCtx_to_loaded hprot.core)
          (mainCtx_to_loaded hprot.session) (mainCtx_to_loaded hprot.allocDrop)
          (nonProtocol_to_runtime (mainCtx_to_loaded hload)) mainCtx_to_mCtx
          (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
      (fun pkP pk pa' sa' =>
        LibsignalBinary.Proofs.Protocol.CoreCurve.public_key_serialize_sym_ok
          m pkP dqP pk pa' sa' hfull.protocolFull.core hrt
          (mainCtx_to_loaded hprot.core)
          (nonProtocol_to_runtime (mainCtx_to_loaded hload)) mainCtx_to_mCtx)
      (fun sretAccPtr =>
        haccept_ok sretAccPtr pPtr ctBoxPtr dqP dqCt oIk oSk oSpk tIk tEk kPub
          kSec ctBs oOpk selfS pa sa hbp hk3168)
      (by dsimp only [cliProtocolOps, pqxdhAcceptPhysNeed,
            initBobPostAcceptPhysNeed]; decide)
      (by dsimp only [cliProtocolOps, pqxdhAcceptSlotsNeed,
            initBobPostAcceptSlotsNeed]; decide)
      (by dsimp only [cliProtocolOps, pqxdhAcceptSubStack,
            initBobPostAcceptSubStack,
            LibsignalBinary.Proofs.Protocol.SessionBuild5a.sessionStateWithSenderChainStackNeed]
          rw [hms, hrs, hfs]; decide)
    exact (hok.conseq (Nat.le_refl cliProtocolOps.callStack)
      (fun _ => by
        dsimp only [initializeBobSessionSpec,
          LibsignalBinary.Proofs.Protocol.Pqxdh4a.initializeBobSessionSpec]
        exact sepConj_mono_left _ (pure_elim fun
          ⟨h1, h2, h3, h4, h5, h6, _, h8, h9⟩ =>
          pure_intro ⟨h1, h2, h3, h4, h5, h6, trivial, h8, h9⟩))
      (fun _ _ => by
        dsimp only [initializeBobSessionSpec,
          LibsignalBinary.Proofs.Protocol.Pqxdh4a.initializeBobSessionSpec]
        exact Entails.rfl)) rb cap hsp hneed
  exact
    { hbase with
      initialize_bob_session_ok := fun _ => hbob_mut
      initialize_bob_session_stuck := fun hf => False.elim hf }

/-- Zero-excuse `Natural/Bug19` `CliExtProtocol` constructor. -/
theorem cliExtProtocol_recv_bug19 {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes
      tdataBytes)
    (hload : LoadedCtx ⊢
      CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hset_ctx : LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (hfind_ctx : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hcodecs : LoadedCtx ⊢ ProtocolCodecsCtx pl)
    (hderive_ctx : LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx pl)
    (hpqxdh_ctx : LoadedCtx ⊢ ProtocolPqxdhAcceptCtx pl)
    (hbob_ctx : LoadedCtx ⊢ ProtocolInitBobSessionCtx pl)
    (hmkg_ctx : LoadedCtx ⊢ ProtocolMkgGenCtx pl)
    (hcmk_ctx : LoadedCtx ⊢ ProtocolConsumeMkCtx pl)
    (hroLoc : LoadedCtx ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx pl)
    (hfmt_load : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hcode19 : LoadedCtx ⊢ CodeAtomLoaded bug19CreateChainAtom pl)
    (hro180 : LoadedCtx ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom
      pl)
    (hsym19 : pl.symAddr
        LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.rootKeyCreateChainSym =
      pl.atomAddr bug19CreateChainAtom.id)
    (hnoVen19 : ∀ off, pl.veneerAt bug19CreateChainAtom.id off = none)
    (hcanonCtx : LoadedCtx ⊢ ProtocolPqxdhCanonCtx pl)
    (htfCtx : LoadedCtx ⊢ EdwardsTorsionFreeCtx pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl := by exact {})
    (hplTf : EdwardsTorsionFreePlacement pl := by exact {}) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i P
      phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 i phdrAddr
      entryAddr tp phnum lseFlag featWord
    let abortPre := CliAbortPre (CliAbortTidEnv pl P tp tdataBytes)
    CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K
      recvBug19Ops abortPre := by
  intro onExit tp m mainCtx abortPre
  let hpl := cliStartupPlacement_of_full hfull
  have hspqr_init_b2a : ∀ p a sr dqP dqA unauth ak pa sa,
      AbiCallOk onExit
        (pl.symAddr LibsignalBinary.Proofs.Protocol.Placement.spqrInitialStateSym)
        mainCtx
        (LibsignalBinary.Proofs.Protocol.DefsSpecsWire.spqrInitialStateB2ACallSpec
          cliSpqrInitB2A m.Heap m.Block
          (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) 1572864 384
          p a sr dqP dqA unauth ak pa sa) :=
    fun p a sr dqP dqA unauth ak pa sa =>
      cli_spqr_initial_state_b2a_bounded_of_nonProtocol hfull hrt i P sp0 γ
        (mainCtx_to_loaded hload) mainCtx_to_maxLogOff mainCtx_to_mCtx
        1572864 384 (by decide) (by decide) p a sr dqP dqA unauth ak pa sa
  have _ := tlsIdx
  refine cliExtProtocol_of_ratchetCore (ExtraCtx := emp)
    (allowExcuse := False) (allowVerifyMac := True)
    (spqrRecvTerm := SpqrRecvNoHdrDom)
    (allowSetSessionState := True) (allowAllocFormat := True)
    (allowConsumeMk := True) (dhRatchetEvict := true)
    (tryDecryptPred := cliProtocolOps.tryDecryptPred)
    (bobPre := cliProtocolOps.bobPre) (bobEval := cliProtocolOps.bobEval)
    (createChainEval := bug19CreateChainEval realCrypto.F)
    (consumeMk := ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩)
    (consumeMkDom := cliProtocolOps.consumeMkDom)
    (verifyMacEval := cliProtocolOps.verifyMacEval)
    (deriveKeys := cliProtocolOps.deriveKeys)
    (commitSpqrState := true)
    (allowSetUnack := False)
    hpl hplFmt hrt hwire rfl hload hprot (fun _ => hfmt_load)
    (fun hf => False.elim hf)
    (fun sretPtr slicePtr dq bs pa sa _ =>
      cli_signal_msg_try_from_of_ctx (ExtraCtx := emp) hpl hrt hwire hload hprot
        (Entails.trans hcodecs protocolCodecsCtx_to_core) sretPtr slicePtr dq bs
        pa sa)
    (fun _ =>
      cli_pksm_try_from_of_ctx (ExtraCtx := emp) hpl hrt hwire hload hprot
        (Entails.trans hcodecs protocolCodecsCtx_to_core))
    (fun hf => False.elim hf)
    (fun _ => cli_set_session_state_of_ctx (ExtraCtx := emp) hpl hload hprot
      hset_ctx)
    (fun _ => cli_signal_msg_verify_mac_of_ctx (ExtraCtx := emp) hpl hrt hwire
      hload hprot hcodecs)
    (cli_handshake_keys_derive_of_ctx (ExtraCtx := emp) hpl hload hprot
      hderive_ctx)
    (cli_initialize_bob_session_of_ctxs (ExtraCtx := emp)
      (bobPre := cliProtocolOps.bobPre) hpl hrt hwire hplCanon hplTf hload hprot
      hpqxdh_ctx hbob_ctx hcanonCtx htfCtx hspqr_init_b2a)
    (fun hf => False.elim hf) ?_
    (fun _ => cli_mkg_generate_keys_of_ctx (ExtraCtx := emp) hpl hload hprot
      hmkg_ctx)
    (cli_ratchet_find_recv_ck_of_ctx (ExtraCtx := emp) hpl hwire hload hprot
      hfind_ctx)
    (fun _ => cli_ratchet_consume_mk_of_ctxs (ExtraCtx := emp)
      (consumeMkDom := cliProtocolOps.consumeMkDom)
      hpl hrt hwire htls rfl hload hprot hfind_ctx hcmk_ctx hroLoc)
    (fun p a sr dqP dqK params ePre pa sa =>
      cli_spqr_initial_state_of_nonProtocol hfull hrt i P sp0 γ
        (mainCtx_to_loaded hload) mainCtx_to_maxLogOff mainCtx_to_mCtx
        p a sr dqP dqK params ePre pa sa)
    (fun stP msgP srP dqS dqM stB msgB pa sa =>
      cli_spqr_recv_noHdr_pool_of_nonProtocol hfull hrt hplFmt i P sp0 γ lseFlag
        (mainCtx_to_loaded hload) (mainCtx_to_loaded hfmt_load) (mainCtx_to_lse hfull)
        mainCtx_to_maxLogOff mainCtx_to_mCtx stP msgP srP dqS dqM stB msgB pa sa)
    (fun hf => False.elim hf)
  dsimp only
  intro sretPtr rkPtr tRkPtr oPrivPtr dqRk dqT dqP rk tRk oPriv pa sa
  rw [hsym19]
  have hms : m.mallocStackNeed = 4880 := rfl
  have hfs : m.freeStackNeed = 1680 := rfl
  have hnp := mainCtx_to_loaded (m := m) (sp0 := sp0) (i := i)
    (phdrAddr := phdrAddr) (entryAddr := entryAddr) (tp := tp) (phnum := phnum)
    (lseFlag := lseFlag) (featWord := featWord) hload
  have hsha := cli_sha256_compress_of_nonProtocol hfull i P sp0 γ hnp mainCtx_to_mCtx
  have hmc := cli_memcpy_uninit_of_nonProtocol (onExit := onExit) hfull hnp
  have hms_ := cli_memset_uninit_of_nonProtocol (onExit := onExit) hfull hnp
  have hcrypto := LibsignalBinary.Proofs.Cli.LinkExtSpqrSend.cliProtocolExtCrypto_of_nonProtocol
    hfull i P sp0 γ hnp mainCtx_to_mCtx
  have hsupp := cliRecvProtocolExtSupp (onExit := onExit) hfull hwire hnp
  have hok := bug19_root_key_create_chain_atom_ok m realCrypto.F sretPtr rkPtr
    tRkPtr oPrivPtr dqRk dqT dqP rk tRk oPriv pa sa cliProtocolOps.callPhys
    cliProtocolOps.callSlots cliProtocolOps.callStack
    (by dsimp only [cliProtocolOps]; decide)
    (by dsimp only [cliProtocolOps]; decide)
    (by dsimp only [cliProtocolOps]; rw [hms, hfs]; decide)
    (mainCtx_to_loaded hcode19) (mainCtx_to_loaded hro180) hnoVen19
    (fun ptr =>
      LibsignalBinary.Proofs.Protocol.SessionMutators1.dealloc_no_refund_in_runtime_ctx
        m ptr 32 (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)
        hfull.protocolFull.core (nonProtocol_to_runtime hnp) mainCtx_to_mCtx)
    (fun dst =>
      LibsignalBinary.Proofs.Protocol.CoreCurve.private_key_calculate_agreement_sym_ok
        m dst oPrivPtr tRkPtr dqP dqT oPriv tRk pa sa hfull.protocolFull.core hrt
        hcrypto (mainCtx_to_loaded hprot.core)
        (LibsignalBinary.Proofs.Protocol.BundleLoadedCtx.protocolExtRoCtx_to_mergedRo
          (nonProtocol_to_protocolExtRo hnp))
        (nonProtocol_to_runtime hnp) mainCtx_to_mCtx
        hsupp.subtle_black_box_dalek_ok)
    (fun op dp =>
      LibsignalBinary.Proofs.Protocol.CryptoHkdf1.hkdf_extract_atom_ok
        realCrypto.F (m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
        op 0#64 dp .full .full none _ (mainCtx_to_loaded hprot.crypto)
        hfull.protocolFull.core.no_veneers (hsha _ _) hmc hms_)
    (fun hp ip op =>
      LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand.hkdf_expand_multi_info_atom_ok
        realCrypto.F (m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
        hp ip
        (pl.atomAddr
          LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom.id)
        op .full .full .discarded _ _ 64 (mainCtx_to_loaded hprot.crypto)
        hfull.protocolFull.core.no_veneers (hsha _ _) hmc hms_)
  exact hok.conseq (Nat.le_refl cliProtocolOps.callStack)
    (fun _ => by
      dsimp only [rootKeyCreateChainSpec,
        LibsignalBinary.Proofs.Protocol.RatchetKeys2.rootKeyCreateChainSpec]
      exact sepConj_mono_left _ (pure_elim fun h =>
        pure_intro ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1,
          h.2.2.2.2.2.2⟩))
    (fun _ _ => by
      dsimp only [rootKeyCreateChainSpec,
        LibsignalBinary.Proofs.Protocol.RatchetKeys2.rootKeyCreateChainSpec]
      exact Entails.rfl)

/-- Zero-excuse `Natural/Bug22` `CliExtProtocol` constructor. -/
theorem cliExtProtocol_recv_bug22 {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢
      CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hset_ctx : LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (hfind_ctx : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hcodecs : LoadedCtx ⊢ ProtocolCodecsCtx pl)
    (hderive_ctx : LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx pl)
    (hpqxdh_ctx : LoadedCtx ⊢ ProtocolPqxdhAcceptCtx pl)
    (hbob_ctx : LoadedCtx ⊢ ProtocolInitBobSessionCtx pl)
    (hrc_ctx : LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx pl)
    (hmkg_ctx : LoadedCtx ⊢ ProtocolMkgGenCtx pl)
    (hfmt_load : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hcode22 : LoadedCtx ⊢ CodeAtomLoaded bug22ConsumeMkAtom pl)
    (hsym22 : pl.symAddr
        LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.ratchetConsumeMessageKeySym =
      pl.atomAddr bug22ConsumeMkAtom.id)
    (hnoVen22 : ∀ off, pl.veneerAt bug22ConsumeMkAtom.id off = none)
    (hcanonCtx : LoadedCtx ⊢ ProtocolPqxdhCanonCtx pl)
    (htfCtx : LoadedCtx ⊢ EdwardsTorsionFreeCtx pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl := by exact {})
    (hplTf : EdwardsTorsionFreePlacement pl := by exact {}) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i P
      phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 i phdrAddr
      entryAddr tp phnum lseFlag featWord
    let abortPre := CliAbortPre (CliAbortTidEnv pl P tp tdataBytes)
    CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K
      recvBug22Ops abortPre := by
  intro onExit tp m mainCtx abortPre
  let hpl := cliStartupPlacement_of_full hfull
  have hspqr_init_b2a : ∀ p a sr dqP dqA unauth ak pa sa,
      AbiCallOk onExit
        (pl.symAddr LibsignalBinary.Proofs.Protocol.Placement.spqrInitialStateSym)
        mainCtx
        (LibsignalBinary.Proofs.Protocol.DefsSpecsWire.spqrInitialStateB2ACallSpec
          cliSpqrInitB2A m.Heap m.Block
          (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) 1572864 384
          p a sr dqP dqA unauth ak pa sa) :=
    fun p a sr dqP dqA unauth ak pa sa =>
      cli_spqr_initial_state_b2a_bounded_of_nonProtocol hfull hrt i P sp0 γ
        (mainCtx_to_loaded hload) mainCtx_to_maxLogOff mainCtx_to_mCtx
        1572864 384 (by decide) (by decide) p a sr dqP dqA unauth ak pa sa
  have _ := tlsIdx
  refine cliExtProtocol_of_ratchetCore (ExtraCtx := emp)
    (allowExcuse := False) (allowVerifyMac := True)
    (spqrRecvTerm := SpqrRecvNoHdrDom)
    (allowSetSessionState := True) (allowAllocFormat := True)
    (allowConsumeMk := True) (dhRatchetEvict := true)
    (tryDecryptPred := cliProtocolOps.tryDecryptPred)
    (bobPre := cliProtocolOps.bobPre) (bobEval := cliProtocolOps.bobEval)
    (createChainEval := cliProtocolOps.createChainEval)
    (consumeMk := ⟨bug22ConsumeMkEval, bug22ConsumeMk_seed_len_lt⟩)
    (consumeMkDom := bug22ConsumeMkDom)
    (verifyMacEval := cliProtocolOps.verifyMacEval)
    (deriveKeys := cliProtocolOps.deriveKeys)
    (commitSpqrState := true)
    (allowSetUnack := False)
    hpl hplFmt hrt hwire rfl hload hprot (fun _ => hfmt_load)
    (fun hf => False.elim hf)
    (fun sretPtr slicePtr dq bs pa sa _ =>
      cli_signal_msg_try_from_of_ctx (ExtraCtx := emp) hpl hrt hwire hload hprot
        (Entails.trans hcodecs protocolCodecsCtx_to_core) sretPtr slicePtr dq bs
        pa sa)
    (fun _ =>
      cli_pksm_try_from_of_ctx (ExtraCtx := emp) hpl hrt hwire hload hprot
        (Entails.trans hcodecs protocolCodecsCtx_to_core))
    (fun hf => False.elim hf)
    (fun _ => cli_set_session_state_of_ctx (ExtraCtx := emp) hpl hload hprot
      hset_ctx)
    (fun _ => cli_signal_msg_verify_mac_of_ctx (ExtraCtx := emp) hpl hrt hwire
      hload hprot hcodecs)
    (cli_handshake_keys_derive_of_ctx (ExtraCtx := emp) hpl hload hprot
      hderive_ctx)
    (cli_initialize_bob_session_of_ctxs (ExtraCtx := emp)
      (bobPre := cliProtocolOps.bobPre) hpl hrt hwire hplCanon hplTf hload hprot
      hpqxdh_ctx hbob_ctx hcanonCtx htfCtx hspqr_init_b2a)
    (fun hf => False.elim hf)
    (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) hpl hrt hwire hload
      hprot hrc_ctx)
    (fun _ => cli_mkg_generate_keys_of_ctx (ExtraCtx := emp) hpl hload hprot
      hmkg_ctx)
    (cli_ratchet_find_recv_ck_of_ctx (ExtraCtx := emp) hpl hwire hload hprot
      hfind_ctx)
    (fun _ => ?_)
    (fun p a sr dqP dqK params ePre pa sa =>
      cli_spqr_initial_state_of_nonProtocol hfull hrt i P sp0 γ
        (mainCtx_to_loaded hload) mainCtx_to_maxLogOff mainCtx_to_mCtx
        p a sr dqP dqK params ePre pa sa)
    (fun stP msgP srP dqS dqM stB msgB pa sa =>
      cli_spqr_recv_noHdr_pool_of_nonProtocol hfull hrt hplFmt i P sp0 γ lseFlag
        (mainCtx_to_loaded hload) (mainCtx_to_loaded hfmt_load) (mainCtx_to_lse hfull)
        mainCtx_to_maxLogOff mainCtx_to_mCtx stP msgP srP dqS dqM stB msgB pa sa)
    (fun hf => False.elim hf)
  dsimp only
  intro sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr
    pa sa rb cap hsp hneed
  refine AtomSep.Reaches.assert_pure
      (φ := dqCk = .full ∧ bug22ConsumeMkDom ek ck ctr mt rs ∧
        rs.maxForwardJumps ≤ 25000) ?_ fun ⟨hdq, hdom, hmj⟩ => ?_
  · dsimp only [ratchetConsumeMessageKeySpec]
    refine (sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans
      ((sepConj_elim_right _ _).trans ((sepConj_elim_left _ _).trans
        (pure_elim fun h =>
          pure_intro ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.1,
            h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩))))
  subst hdq
  rw [hsym22]
  have hms : m.mallocStackNeed = 4880 := rfl
  have hrs : m.reallocStackNeed = 4960 := rfl
  have hfs : m.freeStackNeed = 1680 := rfl
  have hnp := mainCtx_to_loaded (m := m) (sp0 := sp0) (i := i)
    (phdrAddr := phdrAddr) (entryAddr := entryAddr) (tp := tp) (phnum := phnum)
    (lseFlag := lseFlag) (featWord := featWord) hload
  have hsha := cli_sha256_compress_of_nonProtocol hfull i P sp0 γ hnp mainCtx_to_mCtx
  have hmc := cli_memcpy_uninit_of_nonProtocol (onExit := onExit) hfull hnp
  have hms_ := cli_memset_uninit_of_nonProtocol (onExit := onExit) hfull hnp
  have hok := bug22_consume_message_key_eq_idx_ok realCrypto.F m PANIC_HOOK_STACK
    sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqA rs ek ck ctr mt addr pa sa
    hdom.1 hdom.2 (mainCtx_to_loaded hcode22) hnoVen22
    (fun pa' sa' => hrt.rust_alloc_ok m pa' sa' (nonProtocol_to_runtime hnp)
      mainCtx_to_mCtx)
    (fun ptr sz pa' sa' =>
      LibsignalBinary.Proofs.Protocol.SessionMutators1.dealloc_no_refund_in_runtime_ctx
        m ptr sz pa' sa' hfull.protocolFull.core (nonProtocol_to_runtime hnp)
        mainCtx_to_mCtx)
    (hrt.rust_no_alloc_shim_ok (onExit := onExit) (nonProtocol_to_runtime hnp))
    (fun bufP tP dqR dqE rcs tEk =>
      LibsignalBinary.Proofs.Protocol.DoubleRatchet1a.find_receiver_chain_index_atom_ok
        m.Block bufP tP dqR dqE rcs tEk hfull.protocolFull.core
        (mainCtx_to_loaded hprot.core) (mainCtx_to_loaded hfind_ctx)
        (LibsignalBinary.Proofs.Protocol.BundleLoadedCtx.protocolExtRoCtx_to_mergedRo
          (nonProtocol_to_protocolExtRo hnp))
        mainCtx_to_maxLogOff
        (cliRecvProtocolExtSupp (onExit := onExit) hfull hwire hnp).subtle_black_box_dalek_ok
        hfull.protocolFull.log_align hfull.protocolFull.log_bnd)
    (fun pa' sa' srP kP dP dqK dqD k d =>
      LibsignalBinary.Proofs.Protocol.CryptoHmac.hmac_sha256_atom_ok
        realCrypto.F (m.Heap pa' sa') srP kP dP dqK dqD k d
        (mainCtx_to_loaded hprot.crypto)
        hfull.protocolFull.core.no_veneers (hsha pa' sa') hmc hms_)
  have hok_eval : (bug22ConsumeMkEval realCrypto.F ek ck ctr mt rs).1 =
      .ok (ck.messageKeys realCrypto.F) := by
    rcases hdom with ⟨hEq, idx, hidx⟩
    have hlt := LibsignalBinary.Proofs.Protocol.DoubleRatchet1a.findIdx_lt_length hidx
    unfold bug22ConsumeMkEval
    simp only [hEq, ↓reduceIte]; rw [hidx]; dsimp only; rw [List.getElem?_eq_getElem hlt]
  have hphys_le : ratchetConsumeMkPhysNeed rs ck ctr ≤
      cliProtocolOps.consumeMkPhys := by
    unfold ratchetConsumeMkPhysNeed cliProtocolOps
    rw [hdom.1]
    simp only [BitVec.lt_irrefl, BitVec.sub_self, BitVec.toNat_ofNat,
      Nat.zero_mod, ↓reduceIte, Nat.not_lt_zero, Nat.zero_add]
    dsimp only [LibsignalBinary.Proofs.Protocol.PoolAllocRatchet.CONSUME_MK_POOL_PHYS,
      mallocPhysCost, VerifiedLibraries.Mallocng.Pure.reallocPhysCost]
    decide
  have hslots_le : ratchetConsumeMkSlotsNeed rs ck ctr ≤
      cliProtocolOps.consumeMkSlots := by
    unfold ratchetConsumeMkSlotsNeed cliProtocolOps
    rw [hdom.1]
    simp only [BitVec.lt_irrefl, BitVec.sub_self, BitVec.toNat_ofNat,
      Nat.zero_mod, ↓reduceIte, Nat.not_lt_zero, Nat.zero_add]
    dsimp only [LibsignalBinary.Proofs.Protocol.PoolAllocRatchet.CONSUME_MK_POOL_SLOTS,
      mallocSlotsCost, VerifiedLibraries.Mallocng.Pure.reallocSlotsCost]
    decide
  have hstk_le : ratchetConsumeMkStackNeed m PANIC_HOOK_STACK ≤
      cliProtocolOps.callStack := by
    dsimp only [cliProtocolOps, ratchetConsumeMkStackNeed, PANIC_HOOK_STACK]
    rw [hms, hrs, hfs]; decide
  exact (hok.conseq hstk_le
    (fun _ => by
      dsimp only [ratchetConsumeMessageKeySpec,
        Bug22ConsumeMk.ratchetConsumeMessageKeySpecOf]
      rw [hok_eval]; simp only [reduceCtorEq, ↓reduceIte, AtomSep.sepConj_emp]
      exact sepConj_mono_left _ (pure_elim fun
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, _, _, _, h17, h18⟩ =>
        pure_intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
          Nat.le_trans hphys_le h17, Nat.le_trans hslots_le h18⟩))
    (fun _ _ => by
      dsimp only [ratchetConsumeMessageKeySpec,
        Bug22ConsumeMk.ratchetConsumeMessageKeySpecOf]
      cases hres : bug22ConsumeMkEval realCrypto.F ek ck ctr mt rs with
      | mk r rs' =>
        have hr : r = .ok (ck.messageKeys realCrypto.F) := by
          have := congrArg Prod.fst hres; rw [hok_eval] at this; exact this.symm
        rw [hr]; simp only [reduceCtorEq, ↓reduceIte]
        refine sepExists_elim fun pa' => sepExists_elim fun sa' => ?_
        refine Entails.trans ?_ (sepExists_intro _ pa')
        refine Entails.trans ?_ (sepExists_intro _ sa')
        exact sepConj_mono_left _ (pure_elim fun ⟨h1, h2⟩ =>
          pure_intro ⟨by omega, by omega⟩)))
    rb cap hsp hneed

/-! ## 3. Fresh-Bob `handshakeDecPrekey` Domain & Evaluation Bridge -/

private theorem clampScalarBytes_eq_ratchet (sk : List.Vector (BitVec 8) 32) :
    VerifiedLibraries.Common.clampScalarBytes sk.toList =
      (CryptoGames.Ratchet.clampScalar sk).toList := by
  rcases sk with ⟨s, hs⟩
  rcases s with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (exfalso; simp at hs; done)
  rfl

private theorem curveKeyPairDecode_keyPairOf (sk : List.Vector (BitVec 8) 32) :
    LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.curveKeyPairDecode
      (CryptoVerification.E2E.djbKey
        (CryptoVerification.E2E.keyPairOf realCrypto sk).publicKey.bytes)
      sk.toList = .ok (CryptoVerification.E2E.keyPairOf realCrypto sk) := by
  unfold LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.curveKeyPairDecode
  rw [LibsignalBinary.Proofs.Cli.MainBridge5.deserialize_djbKey]
  simp only [sk.toList_length, ↓reduceDIte, Except.ok.injEq]
  unfold CryptoVerification.E2E.keyPairOf; dsimp only; congr 2
  exact Subtype.ext (clampScalarBytes_eq_ratchet sk)

private theorem kemKeyPairOpt_kyberKey (pub : List.Vector (BitVec 8) 1568)
    (sec : List.Vector (BitVec 8) 3168) :
    LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.kemKeyPairOpt
      (CryptoVerification.E2E.kyberKey pub) (0x08#8 :: sec.toList) =
      some (pub.toList, sec.toList) := by
  unfold LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.kemKeyPairOpt
    CryptoVerification.E2E.kyberKey
  simp [pub.toList_length, sec.toList_length]

def spk7Rec : CryptoVerification.SignalSession.PqSignedKey :=
  ⟨spk7Priv, spk7Sig, 0#64⟩

/-- Fresh-Bob (`st.session = none`, `st.peerId = none`, last-resort `kpk9`)
PreKey receive bridge: discharges `cliExecPre` AND evaluates `cliExecEval` to
the exact mutant outcome for all 6 clean-HRM PreKey receive bugs (`Bug03`,
`SmallSubgroup`, `Bug31`, `Bug02`, `Bug19`, `Bug22`). -/
theorem cliExec_freshBob_prekey_bridge {pops : CliProtocolModelOps}
    {st : PqParty} (hparty : st.party = .B) (hsess : st.session = none)
    (hpeer : st.peerId = none) (hme : st.me = bobMe)
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (hspk : List.lookup 7#32 st.signed = some spk7Rec)
    (hkot : List.lookup 9#32 st.kyberOneTime = none)
    (hklr : List.lookup 9#32 st.kyberLastResort = some (kpk9, []))
    {body : List (BitVec 8)} {pm : PreKeySignalMessage}
    {m : PreKeyMessageFields} (rc : BitVec 256)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes)
    (hparse : pksmParse body = some pm) (hpk : pkToE? pm = some m)
    (hm_id : m.idPub = Witnesses.aliceIdPub)
    (hm_reg : m.regId = 1111#32)
    (hm_spk : m.spkId = 7#32) (hm_kpk : m.kpkId = 9#32)
    (hmv_inner : pm.message.messageVersion = 4#8)
    (hopk_st : ∀ j, m.opkId = some j →
      List.lookup j st.oneTime = some (some opk3Priv))
    (hop_ver : pops.allowSignalMsgVerifyMac)
    (hop_fmt : pops.allowAllocFormat)
    (hop_cmk : pops.allowConsumeMk)
    (hop_set : pops.allowSetSessionState)
    (hop_evict : pops.dhRatchetEvict = true)
    (hop_try : ∀ sd_ sm mt rn rd ln ld tp,
      pops.tryDecryptPred sd_ sm mt rn rd ln ld tp)
    (hop_pm : pops.promoteMatch = cliProtocolOps.promoteMatch)
    (hop_pp : pops.promotePrev = cliProtocolOps.promotePrev)
    (hop_arch : pops.archiveCurrBounded = cliProtocolOps.archiveCurrBounded)
    (hop_pmb : pops.promoteMatchingBounded = cliProtocolOps.promoteMatchingBounded)
    (hop_trEx : pops.trExtract = cliProtocolOps.trExtract)
    (hop_trPqr : ∀ pqr, TopStateTight realCrypto.F realPqxdhPrims.K pqr →
      pops.trPqrValid pqr)
    (hop_bobPre : pops.bobPre bobIk0 bobIdSk0 bobSpkKp0 aliceIk0 ⟨m.baseKey⟩
      (8#8 :: m.kyberCt.toList)
      (m.opkId.map fun _ => bobOpkKp0))
    {bobSd : ProtoSessionData}
    (hbob_eq : (pops.bobEval bobIk0 bobIdSk0 bobSpkKp0 aliceIk0 ⟨m.baseKey⟩
      kpk9.pub.toList kpk9.sec.toList (8#8 :: m.kyberCt.toList)
      (m.opkId.map fun _ => bobOpkKp0) false bobSpkKp0).map mkBobSd = .ok bobSd)
    (hbob_parts : SessionDataParts bobSd ∧
      TopStateTight realCrypto.F realPqxdhPrims.K bobSd.pqRatchetState ∧
      bobSd.sessionVersion = 4#32 ∧ bobSd.receiverChains = [])
    (hspqr_term : ∀ selfS tr, pops.trExtract bobSd selfS = .ok tr →
      pops.spqrRecvTerminates tr.pqrState pm.message.pqRatchet)
    (hcmk_hit : ∀ selfS tr, pops.trExtract bobSd selfS = .ok tr →
      ∀ ck mt, (tr.ratchet.findReceiverChainKey pm.message.senderRatchetKey).toOption =
          some (some ck) →
        pops.consumeMkDom pm.message.senderRatchetKey ck pm.message.counter mt
          tr.ratchet)
    (hcmk_step : ∀ selfS tr, pops.trExtract bobSd selfS = .ok tr →
      (tr.ratchet.findReceiverChainKey pm.message.senderRatchetKey).toOption =
        some none →
      ∀ rs1 ck mt,
        evalDhRatchetStep pops tr.ratchet pm.message.senderRatchetKey
          (keyToBytes32 rc) = some (rs1, ck) →
        pops.consumeMkDom pm.message.senderRatchetKey ck pm.message.counter mt
          rs1)
    (hpost : ∀ pt sd'',
      evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops bobSd pm.message
        .preKey aliceAddrName (aliceAddrDev.zeroExtend 32) bobAddrName
        (bobAddrDev.zeroExtend 32) (keyToBytes32 rc) = .ok (pt, sd'') →
      SessionDataBounded sd'') :
    let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := recvPrekeyOnlyHrmOps pops recvMutStoresSpqrOps
      (handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops
        recvMutStoresSpqrOps)
      (handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops
        recvMutStoresSpqrOps)
      (hrmStackMax pops recvMutStoresSpqrOps)
    let tryRes := evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops
      bobSd pm.message .preKey aliceAddrName (aliceAddrDev.zeroExtend 32)
      bobAddrName (bobAddrDev.zeroExtend 32) (keyToBytes32 rc)
    cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
      fs0.entries (keyToBytes32 rc) (wirePrekey :: body) ∧
    (match tryRes with
     | .err =>
       cliExecEval (cliRunEval hops) (.recv (partyAddress .A)) fs0
         (keyToBytes32 rc) (wirePrekey :: body) =
         .exited 1 [] (filesOf inp.files)
     | .ok (pt, sd'') =>
       ∃ serBs,
         LibsignalBinary.Proofs.Protocol.SessionEncode1.sessEnc [] (some sd'') =
           some serBs ∧
         cliExecEval (cliRunEval hops) (.recv (partyAddress .A)) fs0
           (keyToBytes32 rc) (wirePrekey :: body) =
           .exited 0 pt (CryptoVerification.SignalSession.fsView { fs0 with
             entries := LibsignalBinary.Proofs.Cli.MainExecDefs.commitStoresEntries
               fs0.entries
               { identityPeers := [(aliceAddrName, aliceIk0.publicKey.serialize)]
                 kyberLastResort := [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes 9 ++
                   LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.baseKeysSuffixBytes,
                   Arm64.leBytes32 7#32 ++ pm.baseKey.serialize)]
                 oneTime := match m.opkId with
                   | some j => [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes j.toNat, [])]
                   | none => []
                 sessions := [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.addressTextBytes
                   aliceAddrName aliceAddrDev, serBs)] } }) ∧
         (CryptoVerification.SignalSession.fsView { fs0 with
           entries := LibsignalBinary.Proofs.Cli.MainExecDefs.commitStoresEntries
             fs0.entries
             { identityPeers := [(aliceAddrName, aliceIk0.publicKey.serialize)]
               kyberLastResort := [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes 9 ++
                 LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.baseKeysSuffixBytes,
                 Arm64.leBytes32 7#32 ++ pm.baseKey.serialize)]
               oneTime := match m.opkId with
                 | some j => [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes j.toNat, [])]
                 | none => []
               sessions := [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.addressTextBytes
                 aliceAddrName aliceAddrDev, serBs)] } })
           (sessionFile (partyAddress .A)) = some serBs
     | .panic => True) := by
  intro inp fs0 hops tryRes
  have hpair := validAddressPair_partyAddress
  have hdom' : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A)
      (partyAddress .B) st :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom
  have hinp_eq : inp = pqRecvInputsFor realPEParams (partyAddress .A)
      (partyAddress .B) st (wirePrekey :: body) rc :=
    (pqRecvInputsFor_partyAddress realPEParams st (wirePrekey :: body) rc).symm
  have hother : addrOfParty (partyAddress .A) (partyAddress .B) st.party.other =
      partyAddress .A := by rw [hparty]; rfl
  have hme_addr : addrOfParty (partyAddress .A) (partyAddress .B) st.party =
      partyAddress .B := by rw [hparty]; rfl
  have hlaws := cliProtocolFullLawsFor_holds
  obtain ⟨hmv4, hreg_eq, hopk_eq, hspk_eq, hkyb_eq, hbk_eq, hik_eq, _⟩ :=
    pkToE?_inv hpk
  obtain ⟨hser, _, _, h9, hsm_lt, hct_lt, hpq_lt, hkp_lt⟩ := pksmParse_bounds hparse
  have hst_ev := LibsignalBinary.Proofs.Cli.MainBridge5.storesEval_pqInputsFor
    hpair hdom' (cmd := .recv (partyAddress .A)) (coins := keyToBytes32 rc)
    (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := st)
    (cmd := .recv (partyAddress .A)) (coins := keyToBytes32 rc)
    (stdin := wirePrekey :: body) hpair nil_dirs_bundle bundleFlat_nil
  have hspk_b := spkFileBounded_pqInputsFor hpair hdom'
    (cmd := .recv (partyAddress .A)) (coins := keyToBytes32 rc)
    (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil
  have hload := LibsignalBinary.Proofs.Cli.MainBridge5.evalLoadSession_pqInputsFor
    hlaws hpair hdom' (cmd := .recv (partyAddress .A)) (coins := keyToBytes32 rc)
    (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil
  have hload_none : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
      recvMutStoresSpqrOps.sessDec fs0.entries [] aliceAddrName aliceAddrDev =
      some none := by
    have h1 : recvMutStoresSpqrOps.sessDec = cliStoresSpqrOps.sessDec := rfl
    rw [h1]; dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
    rw [hother, aliceAddrName, aliceAddrDev]
    simpa [hsess, hother] using hload
  have hfs_idKp : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetIdentityKeyPair
      fs0.entries [] = some (bobIk0, bobIdSk0) := by
    dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; rw [hother]
    have h1 := hst_ev.2.1
    rw [hme] at h1
    change LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetIdentityKeyPair _ [] =
      some (⟨(CryptoVerification.E2E.keyPairOf realCrypto Witnesses.bobIdPriv).publicKey⟩,
        (CryptoVerification.E2E.keyPairOf realCrypto Witnesses.bobIdPriv).privateKey) at h1
    rw [RecvMutPure.keyPairOf_bobIdPriv] at h1
    exact h1
  have hfs_reg : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetLocalRegId
      fs0.entries [] = some 2222#32 := by
    dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; rw [hother]
    have h1 := hst_ev.2.2.1; rw [hme] at h1; exact h1
  have hfs_peer : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalPeerIdentity
      fs0.entries [] aliceAddrName = some none := by
    dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; rw [hother, aliceAddrName]
    have h1 := hst_ev.2.2.2.1; rw [hother, hpeer] at h1; exact h1
  have hfs_spk : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetSignedPreKey
      fs0.entries [] 7#32 =
      some ⟨7#32, CryptoVerification.E2E.djbKey
        (CryptoVerification.E2E.keyPairOf realCrypto spk7Priv).publicKey.bytes,
        spk7Priv.toList, spk7Sig.toList, 0#64⟩ := by
    dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; rw [hother]
    have h1 := hst_ev.2.2.2.2.1 7#32; rw [hspk] at h1; exact h1
  have hfs_kpk : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetKyberPreKey
      fs0.entries [] [] 9#32 =
      some ⟨9#32, CryptoVerification.E2E.kyberKey kpk9.pub,
        0x08#8 :: kpk9.sec.toList, kpk9.sig.toList, kpk9.timestamp⟩ := by
    dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; rw [hother]
    have h1 := hst_ev.2.2.2.2.2.2 9#32; rw [hkot, hklr] at h1; exact h1
  have hfs_opk : ∀ j, m.opkId = some j →
      LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetPreKey fs0.entries [] j =
      some ⟨⟨j, CryptoVerification.E2E.djbKey
        (CryptoVerification.E2E.keyPairOf realCrypto opk3Priv).publicKey.bytes,
        opk3Priv.toList⟩⟩ := by
    intro j hj
    dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; rw [hother]
    have h1 := hst_ev.2.2.2.2.2.1 j; rw [hopk_st j hj] at h1; exact h1
  have hbob_un : ∃ bobSd0,
      pops.bobEval bobIk0 bobIdSk0 bobSpkKp0 aliceIk0 ⟨m.baseKey⟩
        kpk9.pub.toList kpk9.sec.toList (8#8 :: m.kyberCt.toList)
        (m.opkId.map fun _ => bobOpkKp0) false bobSpkKp0 = .ok bobSd0 ∧
      mkBobSd bobSd0 = bobSd := by
    cases hb : pops.bobEval bobIk0 bobIdSk0 bobSpkKp0 aliceIk0 ⟨m.baseKey⟩
        kpk9.pub.toList kpk9.sec.toList (8#8 :: m.kyberCt.toList)
        (m.opkId.map fun _ => bobOpkKp0) false bobSpkKp0 with
    | error e => rw [hb] at hbob_eq; cases hbob_eq
    | ok sd0 =>
      rw [hb] at hbob_eq; injection hbob_eq with h'; exact ⟨sd0, rfl, h'⟩
  obtain ⟨bobSd0, hbob_sd0, hmk_bobSd⟩ := hbob_un
  have hproc_eq : handshakeProcessPrekeyEval pops fs0.entries pm aliceAddrName
      bobAddrName [] [] [] [] [] [] none =
      some ([], bobSd, some (9#32, 7#32), m.opkId) := by
    unfold handshakeProcessPrekeyEval
    rw [hfs_peer]; dsimp only
    rw [hop_pm, hlaws.promoteMatch_none]; dsimp only
    rw [hmv4]; simp only [show ((4#8 : BitVec 8) == 3#8) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    rw [hspk_eq, hm_spk, hfs_spk]; dsimp only
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [curveKeyPairDecode_keyPairOf]
    dsimp only
    rw [hkyb_eq, hm_kpk]; dsimp only
    rw [hfs_kpk]; dsimp only
    rw [kemKeyPairOpt_kyberKey]; dsimp only
    rw [hopk_eq]
    cases hm_opk : m.opkId with
    | none =>
      dsimp only
      rw [hfs_idKp]; dsimp only
      rw [hik_eq, hm_id, hbk_eq, hreg_eq, hm_reg]
      have hself_f : isSameAccountBool bobIk0 bobAddrName aliceIk0 aliceAddrName =
          false :=
        LibsignalBinary.Proofs.Cli.MainBridge2.isSameAccountBool_validPair
          hpair .B bobIk0 aliceIk0
      change (match pops.bobEval bobIk0 bobIdSk0
          (CryptoVerification.E2E.keyPairOf realCrypto spk7Priv) aliceIk0
          ⟨m.baseKey⟩ kpk9.pub.toList kpk9.sec.toList (8#8 :: m.kyberCt.toList)
          none
          (isSameAccountBool bobIk0 bobAddrName aliceIk0 aliceAddrName)
          (CryptoVerification.E2E.keyPairOf realCrypto spk7Priv) with
        | .error _ => none
        | .ok bobSd0 => _) = _
      rw [hm_opk] at hbob_sd0
      change pops.bobEval bobIk0 bobIdSk0 bobSpkKp0 aliceIk0 ⟨m.baseKey⟩
        kpk9.pub.toList kpk9.sec.toList (8#8 :: m.kyberCt.toList) none false
        bobSpkKp0 = .ok bobSd0 at hbob_sd0
      rw [hself_f, RecvMutPure.keyPairOf_spk7Priv, hbob_sd0]; dsimp only
      rw [hfs_reg]; dsimp only
      rw [hop_pp, hlaws.promotePrev_nil_none, ← hmk_bobSd]; rfl
    | some j =>
      dsimp only
      rw [hfs_opk j hm_opk]; dsimp only
      rw [curveKeyPairDecode_keyPairOf, RecvMutPure.keyPairOf_opk3Priv]
      rw [hfs_idKp]; dsimp only
      rw [hik_eq, hm_id, hbk_eq, hreg_eq, hm_reg]
      have hself_f : isSameAccountBool bobIk0 bobAddrName aliceIk0 aliceAddrName =
          false :=
        LibsignalBinary.Proofs.Cli.MainBridge2.isSameAccountBool_validPair
          hpair .B bobIk0 aliceIk0
      change (match pops.bobEval bobIk0 bobIdSk0
          (CryptoVerification.E2E.keyPairOf realCrypto spk7Priv) aliceIk0
          ⟨m.baseKey⟩ kpk9.pub.toList kpk9.sec.toList (8#8 :: m.kyberCt.toList)
          (some bobOpkKp0)
          (isSameAccountBool bobIk0 bobAddrName aliceIk0 aliceAddrName)
          (CryptoVerification.E2E.keyPairOf realCrypto spk7Priv) with
        | .error _ => none
        | .ok bobSd0 => _) = _
      rw [hm_opk] at hbob_sd0
      change pops.bobEval bobIk0 bobIdSk0 bobSpkKp0 aliceIk0 ⟨m.baseKey⟩
        kpk9.pub.toList kpk9.sec.toList (8#8 :: m.kyberCt.toList)
        (some bobOpkKp0) false bobSpkKp0 = .ok bobSd0 at hbob_sd0
      rw [hself_f, RecvMutPure.keyPairOf_spk7Priv, hbob_sd0]; dsimp only
      rw [hfs_reg]; dsimp only
      rw [hop_pp, hlaws.promotePrev_nil_none, ← hmk_bobSd]; rfl
  have htr_inv_bob : ∀ selfS tr, pops.trExtract bobSd selfS = .ok tr →
      RcsSeedInv tr.ratchet.receiverChains ∧
      TopStateTight realCrypto.F realPqxdhPrims.K tr.pqrState ∧
      (selfS = false → tr.ratchet.maxForwardJumps ≤ 25000) := by
    intro selfS tr htr
    rw [hop_trEx] at htr
    change LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trExtract bobSd selfS =
      .ok tr at htr
    unfold LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trExtract at htr
    rcases hbob_parts with ⟨_, htight, _, hrcs_nil⟩
    split_ifs at htr with h32
    · cases hsc : LibsignalBinary.Proofs.Protocol.TripleRatchet10a.protoOptSenderChainDecode
          bobSd.senderChain with
      | error _ => rw [hsc] at htr; cases htr
      | ok optSc =>
        rw [hsc] at htr; dsimp only at htr
        cases hl : LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.decodeIdentityKey
            bobSd.localIdentityPublic with
        | error _ => rw [hl] at htr; cases htr
        | ok localIk =>
          rw [hl] at htr; dsimp only at htr
          cases hr : LibsignalBinary.Proofs.Protocol.TripleRatchet4.protoRemoteIkDecode
              bobSd.remoteIdentityPublic with
          | error _ => rw [hr] at htr; cases htr
          | ok optR =>
            rw [hr] at htr
            cases optR with
            | none => cases htr
            | some remoteIk =>
              injection htr with htr'; subst htr'
              refine ⟨⟨by simp [hrcs_nil], fun _ h => by simp [hrcs_nil] at h⟩,
                htight, fun hf => by
                  subst hf
                  dsimp only [LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trMaxForwardJumps]
                  decide⟩
  have hready := sessionTargetReady_and_post_of_parts_noExcuse bobSd rc
    hbob_parts.1 hcap hparse hop_ver hop_fmt hop_cmk hop_set hop_evict hop_try
    hop_trPqr htr_inv_bob hspqr_term hcmk_hit hcmk_step hpost
  have hdom_pk : handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops
      recvMutStoresSpqrOps fs0.entries pm aliceAddrName aliceAddrDev
      bobAddrName bobAddrDev [] [] [] [] [] [] [] (keyToBytes32 rc) := by
    have hcap_val : stdinCapBytes = 1048576 := rfl
    simp only [List.length_cons] at hcap
    have hdvr' := hdvr
    have hspk_b' := hspk_b
    dsimp only [fs0]
    rw [hinp_eq]; unfold pqRecvInputsFor; rw [hother]
    refine ⟨by decide, by decide,
      LibsignalBinary.Proofs.Cli.MainBridge2.serviceIdParse_validCliName
        (validCliAddress_of_pair hpair .A),
      LibsignalBinary.Proofs.Cli.MainBridge2.serviceIdParse_validCliName
        (validCliAddress_of_pair hpair .B),
      by omega, by omega, by rw [hser]; omega,
      by rw [hser]; unfold MAX_MALLOC_REQ; omega,
      by omega, by unfold MAX_MALLOC_REQ; omega, by rw [hser]; omega,
      fun kp hkp => ⟨by have := hkp_lt kp hkp; omega,
        by have := hkp_lt kp hkp; unfold MAX_MALLOC_REQ; omega⟩,
      LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirValidRead_nil _ _ _ ▸
        hdvr'.2.2.2.2.1 (partyAddress .A) (validCliAddress_of_pair hpair .A) [] nofun,
      LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirValidRead_nil _ _ _ ▸
        hdvr'.2.2.2.1 (partyAddress .A) (validCliAddress_of_pair hpair .A) [] nofun,
      LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirValidRead_nil _ _ _ ▸
        hdvr'.2.1 [] nofun,
      LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirValidRead_nil _ _ _ ▸
        hdvr'.2.2.1 [] nofun,
      LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirValidRead_nil _ _ _ ▸
        hdvr'.2.2.2.2.2.1 pm.signedPreKeyId [] nofun,
      (LibsignalBinary.Proofs.Cli.MainBridge5.ext_spkFileBounded_nil _ _ _).mpr
        (hspk_b'.1 pm.signedPreKeyId),
      fun opkId _ => LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirValidRead_nil _ _ _ ▸
        hdvr'.2.2.2.2.2.2.1 opkId [] nofun,
      fun kp _ => ⟨
        LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirValidRead_nil _ _ _ ▸
          hdvr'.2.2.2.2.2.2.2.1 kp.preKeyId [] nofun,
        (LibsignalBinary.Proofs.Cli.MainBridge5.ext_spkFileBounded_nil _ _ _).mpr
          (hspk_b'.2.1 kp.preKeyId [] nofun),
        LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirValidRead_nil _ _ _ ▸
          hdvr'.2.2.2.2.2.2.2.2.1 kp.preKeyId [] nofun,
        (LibsignalBinary.Proofs.Cli.MainBridge5.ext_spkFileBounded_nil _ _ _).mpr
          (hspk_b'.2.2 kp.preKeyId [] rfl),
        LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirValidRead_nil _ _ _ ▸
          hdvr'.2.2.2.2.2.2.2.2.2 kp.preKeyId [] nofun⟩,
      by decide, by decide, by decide, by decide, by decide,
      fun bs hg hne => by
        have hg' : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt
            (initFsState (cliProcessInputs (pqInputsFor realPEParams
              (partyAddress .A) (partyAddress .B) st (.recv (partyAddress .A))
              [] (keyToBytes32 rc) (wirePrekey :: body)))).entries
            LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.sessionsDirBytes []
            (LibsignalBinary.Proofs.Cli.ExtDepsTypes.addressTextBytes
              (bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B) st.party.other).name)
              (BitVec.ofNat 8 (addrOfParty (partyAddress .A) (partyAddress .B) st.party.other).device)) =
            some bs := by
          rw [hother]; exact hg
        exact LibsignalBinary.Proofs.Cli.MainBridge8.sessDeserBounded_pqInputsFor
          hlaws hpair hdom' (cmd := .recv (partyAddress .A))
          (coins := keyToBytes32 rc) (stdin := wirePrekey :: body)
          nil_dirs_bundle bundleFlat_nil hg' hne,
      ?_, ?_, Or.inr ?_, ?_⟩
    · intro prev curr hls
      have h1 : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
          recvMutStoresSpqrOps.sessDec
          (initFsState (cliProcessInputs (pqInputsFor realPEParams
            (partyAddress .A) (partyAddress .B) st (.recv (partyAddress .A))
            [] (keyToBytes32 rc) (wirePrekey :: body)))).entries
          [] aliceAddrName aliceAddrDev = some none := by
        simpa [fs0, hinp_eq, pqRecvInputsFor, hother] using hload_none
      rw [h1] at hls; cases hls
    · intro curr hcurr
      have h1 : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
          recvMutStoresSpqrOps.sessDec
          (initFsState (cliProcessInputs (pqInputsFor realPEParams
            (partyAddress .A) (partyAddress .B) st (.recv (partyAddress .A))
            [] (keyToBytes32 rc) (wirePrekey :: body)))).entries
          [] aliceAddrName aliceAddrDev = some none := by
        simpa [fs0, hinp_eq, pqRecvInputsFor, hother] using hload_none
      have hc_none : curr = none := by
        rcases hcurr with ⟨_, rfl⟩ | ⟨_, hls⟩
        · rfl
        · rw [h1] at hls; cases hls
      subst hc_none
      refine ⟨?_, ?_, ?_⟩
      · rw [hop_pmb]
        exact hlaws.promoteMatchingBounded_nil none hlaws.archiveCurrBounded_none
      · intro matched prev' curr' hpm
        rw [hop_pm, hlaws.promoteMatch_none] at hpm
        injection hpm with h'; rcases Prod.mk.inj h' with ⟨rfl, h''⟩
        rcases Prod.mk.inj h'' with ⟨rfl, rfl⟩
        exact ⟨rfl, nofun, fun _ => ⟨by rw [hop_arch]; exact hlaws.archiveCurrBounded_none,
          by rw [hop_pp, hlaws.promotePrev_nil_none]; decide,
          by rw [hop_pp, hlaws.promotePrev_nil_none]; nofun⟩⟩
      · intro prevFinal sd kyberUsedOpt opkUsedOpt hpr
        have hpr' : handshakeProcessPrekeyEval pops
            (initFsState (cliProcessInputs (pqInputsFor realPEParams
              (partyAddress .A) (partyAddress .B) st (.recv (partyAddress .A))
              [] (keyToBytes32 rc) (wirePrekey :: body)))).entries
            pm aliceAddrName bobAddrName [] [] [] [] [] [] none =
            some ([], bobSd, some (9#32, 7#32), m.opkId) := by
          simpa [fs0, hinp_eq, pqRecvInputsFor, hother] using hproc_eq
        rw [hpr'] at hpr; injection hpr with h'
        rcases Prod.mk.inj h' with ⟨rfl, h''⟩
        rcases Prod.mk.inj h'' with ⟨rfl, _⟩
        exact ⟨hready.1, fun pt sd'' hev =>
          hlaws.sessSerBounded_of_bounded [] sd'' (Nat.zero_le _) nofun
            (hready.2 pt sd'' hev),
          Or.inl rfl⟩
    · intro kp kpkRec kpkPub kpkSec hkp hkRec hkOpt
      rw [hkyb_eq, hm_kpk] at hkp; injection hkp with hkp'; subst hkp'
      have hk1 : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetKyberPreKey
          (initFsState (cliProcessInputs (pqInputsFor realPEParams
            (partyAddress .A) (partyAddress .B) st (.recv (partyAddress .A))
            [] (keyToBytes32 rc) (wirePrekey :: body)))).entries
          [] [] 9#32 =
          some ⟨9#32, CryptoVerification.E2E.kyberKey kpk9.pub,
            0x08#8 :: kpk9.sec.toList, kpk9.sig.toList, kpk9.timestamp⟩ := by
        simpa [fs0, hinp_eq, pqRecvInputsFor, hother] using hfs_kpk
      rw [hk1] at hkRec; injection hkRec with hr'; subst hr'
      rw [kemKeyPairOpt_kyberKey] at hkOpt
      injection hkOpt with hk'; rcases Prod.mk.inj hk' with ⟨_, rfl⟩
      exact kyber1024DecapsTerminates_compSk
    · intro ourIk ourIdSk ourSpkKp kp kpkRec kpkPub kpkSec ourOpkKp
        hid hspkE hkp hkRec hkOpt hopkE
      have hid1 : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetIdentityKeyPair
          (initFsState (cliProcessInputs (pqInputsFor realPEParams
            (partyAddress .A) (partyAddress .B) st (.recv (partyAddress .A))
            [] (keyToBytes32 rc) (wirePrekey :: body)))).entries [] =
          some (bobIk0, bobIdSk0) := by
        simpa [fs0, hinp_eq, pqRecvInputsFor, hother] using hfs_idKp
      rw [hid1] at hid; injection hid with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
      rcases hspkE with ⟨spkRec, hsRec, hsDec⟩
      rw [hspk_eq, hm_spk] at hsRec
      have hsp1 : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetSignedPreKey
          (initFsState (cliProcessInputs (pqInputsFor realPEParams
            (partyAddress .A) (partyAddress .B) st (.recv (partyAddress .A))
            [] (keyToBytes32 rc) (wirePrekey :: body)))).entries [] 7#32 =
          some ⟨7#32, CryptoVerification.E2E.djbKey
            (CryptoVerification.E2E.keyPairOf realCrypto spk7Priv).publicKey.bytes,
            spk7Priv.toList, spk7Sig.toList, 0#64⟩ := by
        simpa [fs0, hinp_eq, pqRecvInputsFor, hother] using hfs_spk
      rw [hsp1] at hsRec; injection hsRec with hs'; subst hs'
      rw [curveKeyPairDecode_keyPairOf, RecvMutPure.keyPairOf_spk7Priv] at hsDec
      injection hsDec with hkpS; subst hkpS
      rw [hkyb_eq, hm_kpk] at hkp; injection hkp with hkp'; subst hkp'
      have hopk_eq' : ourOpkKp = m.opkId.map fun _ => bobOpkKp0 := by
        rcases hopkE with ⟨hn, rfl⟩ | ⟨opkId, opkRec, kp0, hs, hget, hdec, rfl⟩
        · rw [hopk_eq] at hn; rw [hn]; rfl
        · rw [hopk_eq] at hs
          have ho1 : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetPreKey
              (initFsState (cliProcessInputs (pqInputsFor realPEParams
                (partyAddress .A) (partyAddress .B) st (.recv (partyAddress .A))
                [] (keyToBytes32 rc) (wirePrekey :: body)))).entries [] opkId =
              some ⟨⟨opkId, CryptoVerification.E2E.djbKey
                (CryptoVerification.E2E.keyPairOf realCrypto opk3Priv).publicKey.bytes,
                opk3Priv.toList⟩⟩ := by
            simpa [fs0, hinp_eq, pqRecvInputsFor, hother] using hfs_opk opkId hs
          rw [ho1] at hget; injection hget with ho'; subst ho'
          rw [curveKeyPairDecode_keyPairOf, RecvMutPure.keyPairOf_opk3Priv] at hdec
          injection hdec with hkp0; subst hkp0; rw [hs]; rfl
      rw [hopk_eq', hik_eq, hm_id, hbk_eq]
      exact hop_bobPre
  have hmk_kyb : markKyberUsed st m =
      some { st with kyberLastResort := st.kyberLastResort.map fun (i, k, seen) =>
        if i = 9#32 then (i, k, seen ++ [(m.spkId, m.baseKey)])
        else (i, k, seen) } := by
    unfold markKyberUsed; rw [hm_kpk, hkot, hklr]; simp
  have heval_pk : handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops
      recvMutStoresSpqrOps fs0.entries pm aliceAddrName aliceAddrDev
      bobAddrName bobAddrDev [] [] [] [] [] [] [] (keyToBytes32 rc) =
      match tryRes with
      | .panic => .panic
      | .err => .err
      | .ok (pt, sd'') =>
        match LibsignalBinary.Proofs.Protocol.SessionEncode1.sessEnc [] (some sd'') with
        | none => .err
        | some serBs =>
          .ok (pt, [], [(aliceAddrName, aliceIk0.publicKey.serialize)], [],
            [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes 9 ++
              LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.baseKeysSuffixBytes,
              Arm64.leBytes32 7#32 ++ pm.baseKey.serialize)],
            (match m.opkId with
             | some j => [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes j.toNat, [])]
             | none => []),
            [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.addressTextBytes
              aliceAddrName aliceAddrDev, serBs)]) := by
    unfold handshakeDecPrekeyEval
    rw [hload_none]; dsimp only
    rw [hproc_eq]; dsimp only
    have hver_eq : ((if bobSd.sessionVersion == 0#32 then 2#32 else bobSd.sessionVersion) !=
        pm.message.messageVersion.zeroExtend 32) = false := by
      rw [hbob_parts.2.2.1, hmv_inner]; decide
    rw [hver_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
    change (match tryRes with
      | .panic => HrmEval.panic | .err => .err
      | .ok (pt, sd'') => _) = _
    cases htr : tryRes with
    | panic => rfl
    | err => rfl
    | ok res =>
      rcases res with ⟨pt, sd''⟩
      dsimp only
      have hk_mark : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalMarkKyberUsed
          fs0.entries [] [] 9#32 7#32 pm.baseKey =
          (true, [], [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes 9 ++
            LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.baseKeysSuffixBytes,
            Arm64.leBytes32 7#32 ++ pm.baseKey.serialize)]) := by
        unfold LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalMarkKyberUsed
        have hd_all : _ := LibsignalBinary.Proofs.Cli.MainBridge3.dirGetOpt_pqInputsFor
          (W := realPEParams) (aA := partyAddress .A) (aB := partyAddress .B)
          (st := st) (cmd := .recv (partyAddress .A)) (coins := keyToBytes32 rc)
          (stdin := wirePrekey :: body) hpair hdom' nil_dirs_bundle bundleFlat_nil
        have hkot_fs : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt fs0.entries
            LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.oneTimeKyberDirBytes []
            (LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes 9) = some [] := by
          dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; rw [hother]
          have h2 := hd_all.2.2.2.2.2.2.2.1 9#32; rw [hkot] at h2; exact h2
        have hklr_fs : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt fs0.entries
            LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.lastResortKyberDirBytes []
            (LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes 9 ++
              LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.baseKeysSuffixBytes) =
            some [] := by
          dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; rw [hother]
          have h2 := hd_all.2.2.2.2.2.2.2.2.2 9#32; rw [hklr] at h2; exact h2
        rw [show (9#32 : BitVec 32).toNat = 9 from rfl]
        dsimp only
        rw [hkot_fs, hklr_fs]
        simp [LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.hasChunk37,
          LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirUpsert]
      rw [hk_mark]; simp only [↓reduceIte]
      rw [hik_eq, hm_id]
      have hopk_del : (match m.opkId with
          | none => []
          | some opkId => LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirUpsert []
              (LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes opkId.toNat) []) =
          (match m.opkId with
           | some j => [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes j.toNat, [])]
           | none => []) := by
        cases m.opkId <;> rfl
      change (match LibsignalBinary.Proofs.Protocol.SessionEncode1.sessEnc [] (some sd'') with
        | none => HrmEval.err
        | some serBs => HrmEval.ok (pt, [],
            LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirUpsert [] aliceAddrName
              aliceIk0.publicKey.serialize, [],
            [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes 9 ++
              LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.baseKeysSuffixBytes,
              Arm64.leBytes32 7#32 ++ pm.baseKey.serialize)],
            (match m.opkId with
             | none => []
             | some opkId => LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirUpsert []
                 (LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes opkId.toNat) []),
            LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirUpsert []
              (LibsignalBinary.Proofs.Cli.ExtDepsTypes.addressTextBytes
                aliceAddrName aliceAddrDev) serBs)) = _
      cases LibsignalBinary.Proofs.Protocol.SessionEncode1.sessEnc [] (some sd'') with
      | none => rfl
      | some serBs => dsimp only; rw [hopk_del]; rfl
  have hser_of_ok : ∀ pt sd'', tryRes = .ok (pt, sd'') →
      ∃ serBs,
        LibsignalBinary.Proofs.Protocol.SessionEncode1.sessEnc [] (some sd'') =
          some serBs ∧ serBs.length ≤ Arm64.FS_SAFE_MAX_FILESIZE := by
    intro pt sd'' hok
    have hbd := hready.2 pt sd'' hok
    have hsb := hlaws.sessSerBounded_of_bounded [] sd'' (Nat.zero_le _) nofun hbd
    exact ⟨_, rfl, Nat.le_trans hsb.2.2.2.1 (by
      unfold LibsignalBinary.Proofs.Protocol.SessionRecord1.FILE_CAP
        Arm64.FS_SAFE_MAX_FILESIZE
      decide)⟩
  have hkyb_ch :
      (∃ k, List.lookup m.kpkId st.kyberOneTime = some (some k) ∧
        (([] : List (List (BitVec 8) × List (BitVec 8))),
         [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes 9 ++
           LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.baseKeysSuffixBytes,
           Arm64.leBytes32 7#32 ++ pm.baseKey.serialize)]) =
        ([(LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes m.kpkId.toNat, [])], [])) ∨
      ((∀ k, List.lookup m.kpkId st.kyberOneTime ≠ some (some k)) ∧
        ∃ k seen, List.lookup m.kpkId st.kyberLastResort = some (k, seen) ∧
          37 * seen.length ≤ CryptoVerification.SignalSession.fileCapBytes ∧
          (m.spkId, m.baseKey) ∉ seen ∧
          (([] : List (List (BitVec 8) × List (BitVec 8))),
           [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes 9 ++
             LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.baseKeysSuffixBytes,
             Arm64.leBytes32 7#32 ++ pm.baseKey.serialize)]) =
          ([], [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes m.kpkId.toNat ++
            LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.baseKeysSuffixBytes,
            CryptoVerification.SignalSession.baseKeysBytes (seen ++ [(m.spkId, m.baseKey)]))])) := by
    refine Or.inr ⟨(fun k hk => by rw [hm_kpk, hkot] at hk; cases hk),
      kpk9, [], (by rw [hm_kpk]; exact hklr), (by decide), (by simp), ?_⟩
    rw [hm_kpk, hm_spk, hbk_eq]
    unfold CryptoVerification.SignalSession.baseKeysBytes
      CryptoVerification.E2E.djbKey CryptoGames.LibsignalSession.PublicKey.serialize
    simp [show (9#32 : BitVec 32).toNat = 9 from rfl,
      show CryptoVerification.SignalSession.le32 7#32 = Arm64.leBytes32 7#32 by decide,
      show CryptoGames.LibsignalSession.djbType = 5#8 from rfl]
  have hmain := cliExec_prekey_of_hrm_for (pops := pops) (sops := recvMutStoresSpqrOps)
    (LibsignalBinary.Proofs.Cli.HandshakeInitiate0.handshakeInitPhys pops recvMutStoresSpqrOps)
    (LibsignalBinary.Proofs.Cli.HandshakeInitiate0.handshakeInitSlots pops recvMutStoresSpqrOps)
    (fun n => Nat.max (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyPhys pops recvMutStoresSpqrOps n)
      (LibsignalBinary.Proofs.Cli.RatchetDefs.ratchetPhys pops recvMutStoresSpqrOps n))
    (fun n => Nat.max (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeySlots pops recvMutStoresSpqrOps n)
      (LibsignalBinary.Proofs.Cli.RatchetDefs.ratchetSlots pops recvMutStoresSpqrOps n))
    (hrmStackMax pops recvMutStoresSpqrOps) hpair hdom' rc hcap hparse
    (by simpa [fs0, hinp_eq, pqRecvInputsFor, hother, hme_addr, aliceAddrName,
          aliceAddrDev, bobAddrName, bobAddrDev] using hdom_pk)
    (by
      intro st' out hok
      have hev' := heval_pk
      dsimp only [fs0] at hev'
      rw [hinp_eq] at hev'
      rw [hother, hme_addr] at hok
      rw [show bytesOfString (partyAddress .A).name = aliceAddrName from rfl,
          show BitVec.ofNat 8 (partyAddress .A).device = aliceAddrDev from rfl,
          show bytesOfString (partyAddress .B).name = bobAddrName from rfl,
          show BitVec.ofNat 8 (partyAddress .B).device = bobAddrDev from rfl,
          hev'] at hok
      cases htr : tryRes with
      | panic => rw [htr] at hok; cases hok
      | err => rw [htr] at hok; cases hok
      | ok res =>
        rcases res with ⟨pt, sd''⟩
        obtain ⟨serBs, hser_eq, hser_le⟩ := hser_of_ok pt sd'' htr
        rw [htr] at hok; dsimp only at hok
        rw [hser_eq] at hok
        injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
        have hcv := (commit_prekey_recv_fsView_for (W := realPEParams)
          (aA := partyAddress .A) (aB := partyAddress .B) (st := st)
          (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) (m := m)
          (idA := aliceIk0)
          (x' := CryptoVerification.E2E.responderRecordExtras st.me m)
          (g' := ⟨.B, CryptoGames.LibsignalSession.SessionState.new 4#8 bobIk0 aliceIk0
            0#256 [], 1, [1]⟩)
          (serBs := serBs) hpair hdom' hmk_kyb hkyb_ch
          (fun j hj => ⟨opk3Priv, hopk_st j hj⟩) hser_le).1
        rw [hother] at hcv
        exact hcv)
  have hhops_pre : cliExecPre (cliRunDom hops) (cliRunEval hops)
      (.recv (partyAddress .A)) fs0.entries (keyToBytes32 rc) (wirePrekey :: body) := by
    have hpre1 := hmain.1
    rw [hother] at hpre1
    rw [← hinp_eq] at hpre1
    intro pn pd hp hc hw hns
    obtain ⟨hd, hcom⟩ := hpre1 pn pd hp hc hw hns
    refine ⟨?_, ?_⟩
    · dsimp only [LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
        LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput, cliRunDom, hops,
        recvPrekeyOnlyHrmOps] at hd ⊢
      exact hd
    · intro st' out hok
      apply hcom st' out
      dsimp only [LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
        LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput, cliRunEval, hops,
        recvPrekeyOnlyHrmOps] at hok ⊢
      exact hok
  refine ⟨hhops_pre, ?_⟩
  have hev_main := hmain.2
  rw [hother, hme_addr] at hev_main
  rw [← hinp_eq] at hev_main
  have hev_hops : cliExecEval (cliRunEval hops) (.recv (partyAddress .A)) fs0
      (keyToBytes32 rc) (wirePrekey :: body) =
      cliExecEval (cliRunEval (LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps
        pops recvMutStoresSpqrOps
        (LibsignalBinary.Proofs.Cli.HandshakeInitiate0.handshakeInitPhys pops recvMutStoresSpqrOps)
        (LibsignalBinary.Proofs.Cli.HandshakeInitiate0.handshakeInitSlots pops recvMutStoresSpqrOps)
        (fun n => Nat.max (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyPhys pops recvMutStoresSpqrOps n)
          (LibsignalBinary.Proofs.Cli.RatchetDefs.ratchetPhys pops recvMutStoresSpqrOps n))
        (fun n => Nat.max (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeySlots pops recvMutStoresSpqrOps n)
          (LibsignalBinary.Proofs.Cli.RatchetDefs.ratchetSlots pops recvMutStoresSpqrOps n))
        (hrmStackMax pops recvMutStoresSpqrOps)))
        (.recv (partyAddress .A)) fs0 (keyToBytes32 rc) (wirePrekey :: body) := by
    unfold cliExecEval; dsimp only [LibsignalBinary.Proofs.Cli.MainBridge8.cmdAddrBytes]
    have hpa : LibsignalBinary.Proofs.Cli.ExtDepsTypes.parseCliAddress uuidTryParse
        (bytesOfString (partyAddress .A).text) = some (aliceAddrName, aliceAddrDev) :=
      LibsignalBinary.Proofs.Cli.MainBridge2.parseCliAddress_validCliAddress
        (validCliAddress_of_pair hpair .A)
    rw [hpa]
    rfl
  rw [hev_hops, hev_main,
      show bytesOfString (partyAddress .A).name = aliceAddrName from rfl,
      show BitVec.ofNat 8 (partyAddress .A).device = aliceAddrDev from rfl,
      show bytesOfString (partyAddress .B).name = bobAddrName from rfl,
      show BitVec.ofNat 8 (partyAddress .B).device = bobAddrDev from rfl,
      heval_pk]
  cases htr : tryRes with
  | panic => trivial
  | err => rfl
  | ok res =>
    rcases res with ⟨pt, sd''⟩
    obtain ⟨serBs, hser_eq, hser_le⟩ := hser_of_ok pt sd'' htr
    dsimp only
    rw [hser_eq]
    refine ⟨serBs, rfl, rfl, ?_⟩
    have hfv := (commit_prekey_recv_fsView_for (W := realPEParams)
      (aA := partyAddress .A) (aB := partyAddress .B) (st := st)
      (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) (m := m)
      (idA := aliceIk0)
      (x' := CryptoVerification.E2E.responderRecordExtras st.me m)
      (g' := ⟨.B, CryptoGames.LibsignalSession.SessionState.new 4#8 bobIk0 aliceIk0
        0#256 [], 1, [1]⟩)
      (serBs := serBs) hpair hdom' hmk_kyb hkyb_ch
      (fun j hj => ⟨opk3Priv, hopk_st j hj⟩) hser_le).2.1
    rw [hother] at hfv
    dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; rw [hother]
    exact hfv

/-! ## 4. Certified Concrete `SpqrRecvNoHdrDom` Witnesses (`decide +kernel`) -/

theorem spqrRecvNoHdrDom_of_bobSd {sd : ProtoSessionData}
    {msgBs : List (BitVec 8)}
    (hbool : spqrRecvNoHdrDomBool sd.pqRatchetState msgBs = true) :
    ∀ selfS tr, cliProtocolOps.trExtract sd selfS = .ok tr →
      SpqrRecvNoHdrDom tr.pqrState msgBs := by
  intro selfS tr htr
  change LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trExtract sd selfS =
    .ok tr at htr
  unfold LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trExtract at htr
  split_ifs at htr with h32
  · cases hsc : LibsignalBinary.Proofs.Protocol.TripleRatchet10a.protoOptSenderChainDecode
        sd.senderChain with
    | error _ => rw [hsc] at htr; cases htr
    | ok optSc =>
      rw [hsc] at htr; dsimp only at htr
      cases hl : LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.decodeIdentityKey
          sd.localIdentityPublic with
      | error _ => rw [hl] at htr; cases htr
      | ok localIk =>
        rw [hl] at htr; dsimp only at htr
        cases hr : LibsignalBinary.Proofs.Protocol.TripleRatchet4.protoRemoteIkDecode
            sd.remoteIdentityPublic with
        | error _ => rw [hr] at htr; cases htr
        | ok optR =>
          rw [hr] at htr
          cases optR with
          | none => cases htr
          | some remoteIk =>
            injection htr with htr'; subst htr'
            exact spqrRecvNoHdrDom_of_bool_true hbool

theorem bug03_spqrRecvNoHdrDom_bool :
    (match evalBobFast (RecvMutPure.pqxdhPatchAcceptEvalFast true false)
        ⟨Witnesses.highBitBaseKey0⟩
        (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0)
        none with
     | .ok sd => spqrRecvNoHdrDomBool sd.pqRatchetState highBitPksm.message.pqRatchet
     | .error _ => false) = true := by
  decide +kernel

theorem smallSubgroup_spqrRecvNoHdrDom_bool :
    (match evalBobFast RecvMutPure.smallSubgroupAcceptEvalFast
        ⟨Witnesses.highBitBaseKey0⟩
        (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0)
        none with
     | .ok sd => spqrRecvNoHdrDomBool sd.pqRatchetState highBitPksm.message.pqRatchet
     | .error _ => false) = true := by
  decide +kernel

theorem bug31_spqrRecvNoHdrDom_bool :
    (match evalBobFast (RecvMutPure.pqxdhPatchAcceptEvalFast false true)
        ⟨Witnesses.baseKey0⟩
        (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0)
        (some bobOpkKp0) with
     | .ok sd => spqrRecvNoHdrDomBool sd.pqRatchetState cleanPksmOpk0.message.pqRatchet
     | .error _ => false) = true := by
  decide +kernel

theorem bug02_spqrRecvNoHdrDom_bool :
    (match evalBobFast RecvMutPure.bug02AcceptEvalFast
        ⟨Witnesses.baseKey0⟩
        (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0)
        none with
     | .ok sd => spqrRecvNoHdrDomBool sd.pqRatchetState cleanPksm0.message.pqRatchet
     | .error _ => false) = true := by
  decide +kernel

theorem cleanMsg0_spqrRecvNoHdrDom_bool :
    (match evalBobFast RecvMutPure.pqxdhAcceptEvalFast
        ⟨Witnesses.baseKey0⟩
        (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0)
        none with
     | .ok sd => spqrRecvNoHdrDomBool sd.pqRatchetState cleanPksm0.message.pqRatchet
     | .error _ => false) = true := by
  decide +kernel

theorem cleanMsgOpk0_spqrRecvNoHdrDom_bool :
    (match evalBobFast RecvMutPure.pqxdhAcceptEvalFast
        ⟨Witnesses.baseKey0⟩
        (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0)
        (some bobOpkKp0) with
     | .ok sd => spqrRecvNoHdrDomBool sd.pqRatchetState cleanPksmOpk0.message.pqRatchet
     | .error _ => false) = true := by
  decide +kernel

end BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom