/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2i
public import LibsignalBinary.Proofs.Crypto.Curve25519.Edwards
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
public import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
public import LibsignalBinary.Proofs.Cli.MainExecStartup
public import LibsignalBinary.Proofs.Cli.MainExecStartup2
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.MainBridge8
public import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom
public import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec
public import BugInjection.Proofs.Computational.Tier1a.SingleCallExec
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey
public import BugInjection.Proofs.Computational.Tier1a.Witnesses
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import LibsignalBinary.Proofs.ConsumeMessageKey.ModelProofs.AdvanceAndFrame
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2h
import LibsignalBinary.Proofs.Protocol.PoolAlloc3
import LibsignalBinary.Proofs.Protocol.PoolAlloc4a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a
import LibsignalBinary.Proofs.Protocol.Pqxdh1a
import LibsignalBinary.Proofs.Protocol.RatchetKeys1
import LibsignalBinary.Proofs.Protocol.RatchetKeys1a
import LibsignalBinary.Proofs.Protocol.SessionBuild6a
import LibsignalBinary.Proofs.Protocol.SessionEncode1
import LibsignalBinary.Proofs.Protocol.SessionRecord1
import LibsignalBinary.Proofs.Protocol.TripleRatchet4
import LibsignalBinary.Proofs.Protocol.TripleRatchet10a
import LibsignalBinary.Proofs.Spqr.PoolAlloc1
import LibsignalBinary.Proofs.Cli.AddressParamDefs
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0
import LibsignalBinary.Proofs.Cli.HandshakeInitiate0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
import LibsignalBinary.Proofs.Cli.LinkPureLaws
import LibsignalBinary.Proofs.Cli.MainBridge1
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge3
import LibsignalBinary.Proofs.Cli.MainBridge5
import LibsignalBinary.Proofs.Cli.MainDeps
import LibsignalBinary.Proofs.Cli.MainExecDefs
import LibsignalBinary.Proofs.Cli.MainRun
import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0
import LibsignalBinary.Proofs.Cli.Spec
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.StoresDefs
import BugInjection.Proofs.Computational.Tier1b.MutantStartup
import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey4
import BugInjection.Proofs.Computational.Tier1a.CryptoFast
import BugInjection.Proofs.Computational.Tier1a.FastPEParams
import BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant
import BugInjection.Proofs.Computational.Tier1a.KyberFacts
import BugInjection.Proofs.Computational.Tier1a.RecvMutPure
import BugInjection.Proofs.Computational.Tier1a.SpqrRecvNoDecaps
import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase
import BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr1
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkem

/-!
# Image-Free Leaf Driver & Pure Bridge for `Historical/WeakState` (`WeakStateLeaf`)

Zero `GeneratedLean.BugInjectionMutant*`, zero `Symbolic.*`, zero `bv_decide`,
and zero `CliHrmLoadedCtx`:
1. `wsConsumeMkDom`, `recvWeakStateOps` (`consumeMkPhys := 12500000`,
   `consumeMkSlots := 512`), and `cliExtProtocol_recv_weakState` overriding only
   `ratchet_consume_mk_ok` on `PrekeyRecvDom.cliExtProtocol_recv_clean` via
   `DoubleRatchet2.ratchet_consume_message_key_valid_sym_ok`.
2. `wsPrekeyOnlyHrmOps`, `.gib2` budget bounds (`ws_mainValidPhys_le`,
   `ws_mainValidSlots_le`), `ws_decrypt_prekey_runEnv_ok`, and the whole-process
   live-ELF driver `cli_ws_recv_prekey_runsTo`.
3. Certified `ws_prekey_bridge` on `bobStSkipped + splicedMsgWeak + recvCoinsWeak`,
   proving `cliExecPre` and `cliExecEval = .exited 0 out fs` for
   `Witnesses.refute_splicedMsgWeak_accept`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 400000

namespace BugInjection.Proofs.Computational.Tier1a.WeakStateLeaf

open Arm64
open Arm64.Process (
  ElfImage ProcessOutcome STACK_BASE_MIN bytesOfString initFsState
)
open AtomSep (
  AbiCallOk Dfrac Entails GName SepPersistent SepProp emp
  pure_elim pure_intro pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_elim_left sepConj_mono_left sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
  reallocPhysCost reallocSlotsCost
)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey KeyPair MessageType PrivateKey PublicKey RatchetState
  ReceiverChain ShaCompress SignalMessage SignalProtocolError
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoGames.MLKEM (kyber1024Decaps)
open CryptoVerification.E2E (PreKeyMessageFields wirePrekey)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem recv recvKeyToSalt? spqrDeps spqrHkdfWith
)
open CryptoVerification.SignalSession (
  Cmd Inputs Outcome OutcomeMatchesProcess PqParty PqxdhPartyInSpecDomain
  cliProcessInputs cliRun fsView partyAddress pqRecvInputs realCrypto
  realPEParams realPqxdhPrims stdinCapBytes
)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx CliStoresTraitSymPlacement LibsignalCliFullPlacement
  LibsignalCliStaticWritable
)
open LibsignalBinary.Proofs.Runtime.Spec (
  RuntimeLoadedCtx RuntimeSatisfiesModule
)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx WireSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (
  EdwardsTorsionFreeCtx EdwardsTorsionFreePlacement
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolCodecsCtx ProtocolPqxdhCanonCtx ProtocolPqxdhCanonPlacement
  ProtocolRatchetPqxdhCtx
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCtx ProtocolSessionSerializeCtx
  ProtocolSetSessionStateCtx protocolRatchetPqxdhCtx_to_consumeMk
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoChainData ProtoMessageKeyData ProtoSessionData
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (sessEnc)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (clearPending)
open LibsignalBinary.Proofs.Protocol.TripleRatchet10a (
  protoReceiverChainDecode? trExtract
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement handshakeDecryptPrekeySym
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (
  CliExtProtocol CliProtocolModelOps
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (
  CliExtStoresSpqr CliStoresSpqrOps
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  handshakeInitPhys handshakeInitSlots
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (
  HandshakeSmallPool handshakeSmallPool_withFrame
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  ProtoChainSmall64Bounded SessionStructureArchiveBounded
  sessionDecodePhys sessionDecodeSlots
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmContracts CliHrmModelOps DirChanges HrmEval handshakeDecryptPrekeySpec
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  cliRunDom cliRunEval cliRunPhys cliRunSlots
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (mainValidPhys mainValidSlots)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortPre CliAbortRunEnv CliAbortTidEnv CliMainStartupCtx
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliMkMallocngGib2 cliMkMallocngGib2Raw cliShaHwStorageInv
)
open LibsignalBinary.Proofs.Cli.MainDeps (hrmStackMax hrmStack_bounds)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  bundleFlat_nil cliExecEval cliExecPre cliExec_valid_of_run nil_dirs_bundle
  pkToE?_inv pqCmd_argv_valid_for pqInputsFor_coins_entry
  pqInputsFor_files_loadable pqInputs_dirs_loadable
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor addrOfParty pqInputsFor pqRecvInputsFor
  pqxdhPartyInSpecDomainFor_partyAddress_iff validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliProtocolOps cliStoresSpqrOps cli_stack_main_le
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  CliRuntimeFmtCtx CliRuntimeFmtPlacement
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  ProtocolCoreSubCtxs cli_decode_varint_slow_of_nonProtocol
  cli_protocolExtWire_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliStartupPlacement_of_full cli_memset_uninit_of_nonProtocol
  nonProtocol_to_core nonProtocol_to_memmove_memcpy nonProtocol_to_protocolExtRo
  nonProtocol_to_runtime nonProtocol_to_wire
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  cliAllLoadedCtx_to_mutantStartupCli
)
open BugInjection.Proofs.Computational.Tier1a.FastPEParams (
  partyAddrsAB sha256CompressFast sha256CompressFast_eq
)
open BugInjection.Proofs.Computational.Tier1a.KyberFacts (
  kyber1024DecapsTerminates_compSk
)
open BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant (
  pqxdhBobEvalOf
)
open BugInjection.Proofs.Computational.Tier1a.SingleCallExec (
  cli_mutant_single_call_runsTo_gib2 mutantStartupPlacement_of_startup
  vacuous_decrypt_signal_ok vacuous_encrypt_ok vacuous_initiate_ok
)
open BugInjection.Proofs.Computational.Tier1a.SpqrRecvNoDecaps (
  SpqrRecvNoHdrDom
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec (
  cli_recv_stores_spqr_of_nonProtocol recvMutStoresSpqrOps
  spqrRecvNoHdrDomBool spqrRecvNoHdrDom_of_bool_true
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom (
  cliExtProtocol_recv_clean cliRecvProtocolExtSupp pqxdhDeriveKeys_lengths
  recvCleanOps sessionDataParts_of_pqxdhBobEval spqrRecvNoHdrDom_of_bobSd
)
open BugInjection.Proofs.Computational.Tier1a.RecvMutPure (
  abSendAddrs_eq_partyAddrsAB aliceAddrDev aliceAddrName aliceIk0 bobAddrDev
  bobAddrName bobIdSk0 bobIk0 bobSkippedSd0 bobSpkKp0 createChainEvalFast
  createChainEvalFast_eq evalBobFast evalIsSelfSend_false_of_iks
  evalTryDecryptHsFast evalTryDecryptHsFast_eq mkBobSd pqxdhAcceptEvalFast
  pqxdhAcceptEvalFast_eq splicedPksmWeak splicedPksmWeak_eq spqrInitB2AFast_eq
  wsOldTryFast wsOldTryFast_isOk wsPromoteMatch_eq
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey4 (
  Bug33FreshBobSd
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase (
  weakStatePlacement_of_hrm ws_handshakeSmallPool_of_mkMallocngIface
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr1 (
  TryDecryptMacFailPath
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey (
  WeakStateDecryptLoadedCtx wsDecPrekeyDom wsDecPrekeyEval
  wsDecPrekeyEval_isPanic_false wsDecPrekeyPhys wsDecPrekeySlots
  ws_decrypt_prekey_ok
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  baseKey1 baseKeyWeak bobSkippedTriple bobStSkipped bobStSkipped_inSpecDomain
  kpk9 recvCoinsWeak splicedMsgWeak spk7Priv spk7Sig
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkem (
  mlkem768Hybrid mlkem768Hybrid_eq
)

/-! ## 1. Tight `wsConsumeMkDom`, `recvWeakStateOps`, & `cliExtProtocol_recv_weakState` -/

/-- Tight `consume_message_key` domain for `Historical/WeakState`: `counter ≤ ck.index`
(covers both Attempt 1 `0 = 0` after DH ratchet step and Attempt 2 cached skipped
key `0 < 2`), `counter ≠ allOnes 32`, and receiver chain present. Guarantees
zero panics and `≤ 12.5 MB / 512 slots` heap usage (enabling two decrypt attempts
within the `1 GiB` `.gib2` budget). -/
def wsConsumeMkDom (theirEk : PublicKey) (ck : ChainKey) (counter : BitVec 32)
    (_msgType : MessageType) (rs : RatchetState) : Prop :=
  counter ≤ ck.index ∧ counter ≠ BitVec.allOnes 32 ∧
  rs.findReceiverChainIndex theirEk ≠ none

/-- `CliProtocolModelOps` for `Historical/WeakState`: identical to `recvCleanOps`
except with tight `wsConsumeMkDom` and `12.5 MB / 512 slots` `consume_message_key`
budget. -/
noncomputable def recvWeakStateOps : CliProtocolModelOps :=
  { recvCleanOps with
    consumeMkDom := wsConsumeMkDom
    consumeMkPhys := 12500000
    consumeMkSlots := 512 }

private theorem wsConsumeMk_bounds {rs : RatchetState} {ek : PublicKey}
    {ck : ChainKey} {ctr : BitVec 32} {mt : MessageType}
    (hdom : wsConsumeMkDom ek ck ctr mt rs) :
    (RatchetState.consumeMessageKey realCrypto.F ek ck ctr mt rs).1 ≠
      .error .panic ∧
    LibsignalBinary.Proofs.Protocol.DoubleRatchet2a.ratchetConsumeMkPhysNeed
      rs ck ctr ≤ 12500000 ∧
    LibsignalBinary.Proofs.Protocol.DoubleRatchet2a.ratchetConsumeMkSlotsNeed
      rs ck ctr ≤ 512 := by
  refine ⟨?_, ?_, ?_⟩
  · intro hp
    obtain ⟨_, _, hbad⟩ :=
      (CryptoVerification.SessionModel.AdvanceAndFrame.consumeMessageKey_panic_iff_thm
        realCrypto.F rs ek ck ctr mt).mp hp
    rcases hbad with hones | hnone
    · exact hdom.2.1 hones
    · exact hdom.2.2 hnone
  · unfold LibsignalBinary.Proofs.Protocol.DoubleRatchet2a.ratchetConsumeMkPhysNeed
    split
    · exact Nat.zero_le _
    · rename_i hlt
      dsimp only
      have heq : ctr = ck.index := by
        apply BitVec.eq_of_toNat_eq
        have h1 := BitVec.le_def.mp hdom.1
        have h2 : ¬ (ctr.toNat < ck.index.toNat) := fun h => hlt (BitVec.lt_def.mpr h)
        omega
      subst heq
      have hsub : (ck.index - ck.index).toNat = 0 := by simp
      rw [hsub]
      split
      · decide
      · decide
  · unfold LibsignalBinary.Proofs.Protocol.DoubleRatchet2a.ratchetConsumeMkSlotsNeed
    split
    · exact Nat.zero_le _
    · rename_i hlt
      dsimp only
      have heq : ctr = ck.index := by
        apply BitVec.eq_of_toNat_eq
        have h1 := BitVec.le_def.mp hdom.1
        have h2 : ¬ (ctr.toNat < ck.index.toNat) := fun h => hlt (BitVec.lt_def.mpr h)
        omega
      subst heq
      have hsub : (ck.index - ck.index).toNat = 0 := by simp
      rw [hsub]
      split
      · decide
      · decide

/-- Zero-excuse `Historical/WeakState` `CliExtProtocol` constructor, overriding
only `ratchet_consume_mk_ok` on `cliExtProtocol_recv_clean`. -/
theorem cliExtProtocol_recv_weakState {pl : LinkPlacement}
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
      recvWeakStateOps abortPre := by
  intro onExit tp m mainCtx abortPre
  have hclean := cliExtProtocol_recv_clean (sp0 := sp0) (i := i) (P := P)
    (γ := γ) (lseFlag := lseFlag) (featWord := featWord) hfull hplFmt hrt hwire
    htls hload hprot hrat_full hset_ctx hfind_ctx hroLoc hcodecs hfmt_load
    hcanonCtx htfCtx hplCanon hplTf
  have hload_proj : mainCtx ⊢ LoadedCtx := by
    dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hnp : mainCtx ⊢
      CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
    Entails.trans hload_proj hload
  have hm_ctx : mainCtx ⊢ m.Ctx := by
    dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hlog : mainCtx ⊢
      LibsignalBinary.Proofs.Protocol.DefsSpecsWire.MaxLogOffCtx pl := by
    dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hcrypto :=
    LibsignalBinary.Proofs.Cli.LinkExtSpqrSend.cliProtocolExtCrypto_of_nonProtocol
      hfull i P sp0 γ hnp hm_ctx
  have hsupp := cliRecvProtocolExtSupp (onExit := onExit) hfull hwire hnp
  have hmemset := cli_memset_uninit_of_nonProtocol (onExit := onExit) hfull hnp
  have hmemmove : ∀ b bs d s,
      AbiCallOk onExit (pl.symAddr "memmove") mainCtx
        (VerifiedLibraries.MuslRust.memmoveInBufSpec b bs d s) := fun b bs d s =>
    LibsignalBinary.Proofs.Protocol.SessionBuild6a.memmove_in_buf_in_ctx
      b bs d s hfull.protocolFull.core (nonProtocol_to_runtime hnp)
      (Entails.trans (nonProtocol_to_memmove_memcpy hnp) (sepConj_elim_left _ _))
      hfull.protocolFull.sym_memmove hfull.ndef_memcpy
  have hstk :
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2a.ratchetConsumeMkStackNeed m 0 ≤
        recvWeakStateOps.callStack := by
    dsimp only [LibsignalBinary.Proofs.Protocol.DoubleRatchet2a.ratchetConsumeMkStackNeed,
      recvWeakStateOps, recvCleanOps,
      LibsignalBinary.Proofs.Cli.LinkExtProtocol.cliProtocolOpsWith,
      cliProtocolOps, m, cliMkMallocngGib2, cliMkMallocngGib2Raw,
      LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a.mallocngWithFrame,
      VerifiedLibraries.Mallocng.mkMallocngIfaceGib2]
    decide
  exact
    { hclean with
      ratchet_consume_mk_ok := fun _ sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk
          dqA rs ek ck ctr mt addr pa sa => by
        refine AbiCallOk.def_iff.mpr fun rb cap hsp hcap => ?_
        dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.ratchetConsumeMessageKeySpec]
        refine LibsignalBinary.Proofs.Cli.HandshakeBase.reaches_pure_4th fun
            ⟨hx8, hx0, hx1, hx2, hw3, hw4, hx5, hx6, hsret_al, hsret_58, haddr63,
             haddr_bnd, hdqCk, hchains, hmfj, hdom, hpa, hsa⟩ => ?_
        obtain ⟨hvalid, hphys, hslots⟩ := wsConsumeMk_bounds hdom
        have hok :=
          LibsignalBinary.Proofs.Protocol.DoubleRatchet2.ratchet_consume_message_key_valid_sym_ok
            m realCrypto.F sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek
            ck ctr mt addr pa sa 12500000 512 recvWeakStateOps.callStack hdqCk
            hchains (by omega) hvalid hphys hslots hstk hfull.protocolFull.core
            (Entails.trans hload_proj hprot.allocDrop)
            (Entails.trans hload_proj hprot.core)
            (Entails.trans hload_proj hprot.crypto)
            (Entails.trans hload_proj hprot.session)
            (Entails.trans hload_proj hfind_ctx)
            (Entails.trans hload_proj
              (Entails.trans hrat_full protocolRatchetPqxdhCtx_to_consumeMk))
            (LibsignalBinary.Proofs.Protocol.BundleLoadedCtx.protocolExtRoCtx_to_mergedRo
              (nonProtocol_to_protocolExtRo hnp))
            (nonProtocol_to_runtime hnp) hm_ctx hlog hcrypto
            hsupp.subtle_black_box_dalek_ok hmemset hmemmove
            hfull.protocolFull.log_align hfull.protocolFull.log_bnd
        have hrun := AbiCallOk.def_iff.mp hok rb cap hsp hcap
        dsimp only [LibsignalBinary.Proofs.Protocol.DoubleRatchet2a.ratchetConsumeMessageKeySpec] at hrun
        have hres_eq : (recvWeakStateOps.consumeMkEval realCrypto.F ek ck ctr mt rs).1 ≠
            .error .panic := hvalid
        simp only [hres_eq, ↓reduceIte, AtomSep.sepConj_emp]
        refine AtomSep.Reaches.conseq ?_ (fun _ => ?_) hrun
        · refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
          exact pure_sepConj_intro_left
            ⟨hx8, hx0, hx1, hx2, hw3, hw4, hx5, hx6, hsret_al, hsret_58,
             haddr63, haddr_bnd, hpa, hsa⟩ Entails.rfl
        · obtain ⟨res, rs', hres⟩ :
              ∃ res rs', RatchetState.consumeMessageKey realCrypto.F ek ck ctr mt rs = (res, rs') :=
            ⟨_, _, Prod.mk.eta.symm⟩
          have hres' : recvWeakStateOps.consumeMkEval realCrypto.F ek ck ctr mt rs = (res, rs') :=
            hres
          have hown :
              LibsignalBinary.Proofs.Protocol.DoubleRatchet1a.ConsumeMessageKeyResultOwn m.Block
                sretPtr .full
                (Except.map LibsignalBinary.Proofs.Protocol.RatchetKeys1a.MessageKeyGenVal.seed res) =
              LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.ConsumeMessageKeyResultOwn m.Block
                sretPtr .full
                (Except.map LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.MessageKeyGenVal.seed res) := by
            cases res <;> rfl
          simp only [hres, hres', hown, show recvWeakStateOps.consumeMkPhys = 12500000 from rfl,
            show recvWeakStateOps.consumeMkSlots = 512 from rfl]
          exact Entails.rfl }

/-! ## 2. `wsPrekeyOnlyHrmOps`, `.gib2` Budget Bounds, & Whole-Process Driver -/

/-- `CliHrmModelOps` tailored to `Historical/WeakState`'s two-attempt PreKey
fallback budget (`wsDecPrekeyPhys` / `wsDecPrekeySlots`). -/
noncomputable def wsPrekeyOnlyHrmOps (pops : CliProtocolModelOps)
    (sops : CliStoresSpqrOps)
    (decDom : (FsPath → Option FsEntry) → PreKeySignalMessage →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
      DirChanges → DirChanges → DirChanges → DirChanges → DirChanges →
      DirChanges → DirChanges → List (BitVec 8) → Prop)
    (decEval : (FsPath → Option FsEntry) → PreKeySignalMessage →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
      DirChanges → DirChanges → DirChanges → DirChanges → DirChanges →
      DirChanges → DirChanges → List (BitVec 8) →
      HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges ×
        DirChanges × DirChanges × DirChanges))
    (hrmStack : Nat) : CliHrmModelOps where
  initDom := fun _ _ _ _ _ _ _ _ _ _ => False
  initEval := fun _ _ _ _ _ _ _ _ _ _ => .err
  decPrekeyDom := decDom
  decPrekeyEval := decEval
  encDom := fun _ _ _ _ _ _ _ _ _ _ => False
  encEval := fun _ _ _ _ _ _ _ _ _ _ => .err
  decSignalDom := fun _ _ _ _ _ _ _ _ _ _ => False
  decSignalEval := fun _ _ _ _ _ _ _ _ _ _ => .err
  initPhys := handshakeInitPhys pops sops
  initSlots := handshakeInitSlots pops sops
  hrmPhys := fun n => wsDecPrekeyPhys pops sops n
  hrmSlots := fun _ => wsDecPrekeySlots pops sops
  hrmStack := hrmStack

private theorem ws_mainValidPhys_le
    (decDom : (FsPath → Option FsEntry) → PreKeySignalMessage →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
      DirChanges → DirChanges → DirChanges → DirChanges → DirChanges →
      DirChanges → DirChanges → List (BitVec 8) → Prop)
    (decEval : (FsPath → Option FsEntry) → PreKeySignalMessage →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
      DirChanges → DirChanges → DirChanges → DirChanges → DirChanges →
      DirChanges → DirChanges → List (BitVec 8) →
      HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges ×
        DirChanges × DirChanges × DirChanges))
    (stdinLen : Nat) :
    mainValidPhys
      (cliRunPhys recvWeakStateOps
        (wsPrekeyOnlyHrmOps recvWeakStateOps recvMutStoresSpqrOps decDom decEval
          (hrmStackMax recvWeakStateOps recvMutStoresSpqrOps)))
      stdinLen ≤ 2 ^ 30 := by
  have hk : Nat.min LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP stdinLen ≤ 1048576 :=
    Nat.le_trans (Nat.min_le_left _ _) (by decide)
  dsimp only [mainValidPhys, cliRunPhys,
    LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunInitPhys,
    LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunSendPhys,
    LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunRecvPhys,
    wsPrekeyOnlyHrmOps, wsDecPrekeyPhys, handshakeInitPhys,
    recvWeakStateOps, recvCleanOps,
    LibsignalBinary.Proofs.Cli.LinkExtProtocol.cliProtocolOpsWith,
    cliProtocolOps, recvMutStoresSpqrOps, cliStoresSpqrOps,
    LibsignalBinary.Proofs.Cli.MainDeps.concreteStoresSpqrOps,
    LibsignalBinary.Proofs.Cli.IoDefs.IO_STEP_PHYS,
    LibsignalBinary.Proofs.Cli.IoDefs.IO_CALL_PHYS,
    LibsignalBinary.Proofs.Cli.MainExecDefs.COMMIT_PHYS,
    LibsignalBinary.Proofs.Cli.MainExecDefs.COMMIT_ENTRY_PHYS,
    LibsignalBinary.Proofs.Cli.MainRunDefs.CLI_RUN_FIXED_PHYS,
    LibsignalBinary.Proofs.Cli.StoresDefs.DIR_GET_PHYS,
    LibsignalBinary.Proofs.Cli.StoresDefs.PATH_PHYS,
    LibsignalBinary.Proofs.Cli.Stores1.storesSessPollPhys,
    LibsignalBinary.Proofs.Cli.Stores1.storesKeyPollPhys,
    LibsignalBinary.Proofs.Cli.Stores1.STORES_POLL_FIXED_PHYS,
    LibsignalBinary.Proofs.Cli.Stores1.STORES_SPK_POLL_PHYS,
    LibsignalBinary.Proofs.Cli.Stores1.STORES_KPK_POLL_PHYS,
    LibsignalBinary.Proofs.Cli.LinkBudgets.cliSessCodecPhys,
    LibsignalBinary.Proofs.Cli.LinkBudgets.cliKeyCodecPhys,
    LibsignalBinary.Proofs.Protocol.PoolAlloc3.CODEC_POOL_PHYS,
    LibsignalBinary.Proofs.Protocol.PoolAlloc4a.KEY_CODEC_POOL_PHYS,
    LibsignalBinary.Proofs.Protocol.PoolAlloc4a.TRY_FROM_POOL_PHYS,
    LibsignalBinary.Proofs.Spqr.PoolAlloc1.SPQR_RECV_POOL_PHYS]
  simp only [show ∀ a b : Nat, Nat.max a b = max a b from fun _ _ => rfl]
  omega

private theorem ws_mainValidSlots_le
    (decDom : (FsPath → Option FsEntry) → PreKeySignalMessage →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
      DirChanges → DirChanges → DirChanges → DirChanges → DirChanges →
      DirChanges → DirChanges → List (BitVec 8) → Prop)
    (decEval : (FsPath → Option FsEntry) → PreKeySignalMessage →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
      DirChanges → DirChanges → DirChanges → DirChanges → DirChanges →
      DirChanges → DirChanges → List (BitVec 8) →
      HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges ×
        DirChanges × DirChanges × DirChanges))
    (stdinLen : Nat) :
    mainValidSlots
      (cliRunSlots recvWeakStateOps
        (wsPrekeyOnlyHrmOps recvWeakStateOps recvMutStoresSpqrOps decDom decEval
          (hrmStackMax recvWeakStateOps recvMutStoresSpqrOps)))
      stdinLen ≤ 130800 := by
  dsimp only [mainValidSlots, cliRunSlots,
    LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunInitSlots,
    LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunMsgSlots,
    wsPrekeyOnlyHrmOps, wsDecPrekeySlots, handshakeInitSlots,
    recvWeakStateOps, recvCleanOps,
    LibsignalBinary.Proofs.Cli.LinkExtProtocol.cliProtocolOpsWith,
    cliProtocolOps, recvMutStoresSpqrOps, cliStoresSpqrOps,
    LibsignalBinary.Proofs.Cli.MainDeps.concreteStoresSpqrOps,
    LibsignalBinary.Proofs.Cli.IoDefs.IO_STEP_SLOTS,
    LibsignalBinary.Proofs.Cli.IoDefs.IO_CALL_SLOTS,
    LibsignalBinary.Proofs.Cli.MainExecDefs.COMMIT_SLOTS,
    LibsignalBinary.Proofs.Cli.MainExecDefs.COMMIT_ENTRY_SLOTS,
    LibsignalBinary.Proofs.Cli.MainRunDefs.CLI_RUN_FIXED_SLOTS,
    LibsignalBinary.Proofs.Cli.StoresDefs.DIR_GET_SLOTS,
    LibsignalBinary.Proofs.Cli.StoresDefs.PATH_SLOTS,
    LibsignalBinary.Proofs.Cli.Stores1.storesSessPollSlots,
    LibsignalBinary.Proofs.Cli.Stores1.storesKeyPollSlots,
    LibsignalBinary.Proofs.Cli.Stores1.STORES_POLL_FIXED_SLOTS,
    LibsignalBinary.Proofs.Cli.Stores1.STORES_SPK_POLL_SLOTS,
    LibsignalBinary.Proofs.Cli.Stores1.STORES_KPK_POLL_SLOTS,
    LibsignalBinary.Proofs.Cli.LinkBudgets.cliSessCodecSlots,
    LibsignalBinary.Proofs.Cli.LinkBudgets.cliKeyCodecSlots,
    LibsignalBinary.Proofs.Protocol.PoolAlloc3.CODEC_POOL_SLOTS,
    LibsignalBinary.Proofs.Protocol.PoolAlloc4a.KEY_CODEC_POOL_SLOTS,
    LibsignalBinary.Proofs.Protocol.PoolAlloc4a.TRY_FROM_POOL_SLOTS,
    LibsignalBinary.Proofs.Spqr.PoolAlloc1.SPQR_RECV_POOL_SLOTS]
  simp only [show ∀ a b : Nat, Nat.max a b = max a b from fun _ _ => rfl]
  omega

/-- Wrapper around `ws_decrypt_prekey_ok` switching `abortEnv` from `abortPre`
to `abortEnv'` (`CliAbortRunEnv`), justified by `wsDecPrekeyEval_isPanic_false`. -/
theorem ws_decrypt_prekey_runEnv_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (hops : CliHrmModelOps) (abortPre abortEnv' : SepProp)
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac)
    (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hplHrm : CliHrmPlacement pl)
    (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ WeakStateDecryptLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrts : RuntimeSatisfiesModule pl)
    (hwire : LibsignalBinary.Proofs.Protocol.DefsSpecsWire.ProtocolExtWire onExit pl ctx m)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hslow : ∀ p s d dqO dqD b pa sa,
      AbiCallOk onExit
        (pl.symAddr LibsignalBinary.Proofs.Protocol.Placement.decodeVarintSlowSym) ctx
        (LibsignalBinary.Proofs.Protocol.DefsSpecsWire.decodeVarintSlowCallSpec
          (96 + m.mallocStackNeed) p s d dqO dqD b
          (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
          (fun k bp =>
            LibsignalBinary.Proofs.Protocol.DefsLayout.ProstDecodeErrorInnerOwn m.Block bp k 0 [] ∗
            m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (hdom : hops.decPrekeyDom = wsDecPrekeyDom F K pops sops := by rfl)
    (heval : hops.decPrekeyEval = wsDecPrekeyEval F K pops sops := by rfl)
    (hphys : wsDecPrekeyPhys pops sops pm.serialized.length ≤
      hops.hrmPhys pm.serialized.length)
    (hslots : wsDecPrekeySlots pops sops ≤ hops.hrmSlots pm.serialized.length)
    (hstack :
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyStack
        m pops sops ≤ hops.hrmStack := by omega)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m hops abortEnv' sretPtr ctPtr remotePtr
        localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr dqCt dqR dqL dqSpk
        dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev chIdOwn
        chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) := by
  have hbase := ws_decrypt_prekey_ok m hpool F K pops sops hops abortPre sretPtr
    ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr dqCt
    dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail
    slotsAvail hplHrm hndef_mc hctx hrt hm hrts hwire hp hs hslow hdom heval
    hphys hslots hstack hevict hcommit hmlkem
  refine AbiCallOk.conseq
    (by dsimp only [handshakeDecryptPrekeySpec]; exact Nat.le_refl _)
    (fun rb => ?_) (fun _ _ => ?_) hbase
  · dsimp only [handshakeDecryptPrekeySpec]
    have hnp : (hops.decPrekeyEval entries pm rName rDev lName lDev chIdOwn
        chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape).isPanic = false := by
      rw [heval]; exact wsDecPrekeyEval_isPanic_false
    simp only [hnp, Bool.false_eq_true, ↓reduceIte]
    exact Entails.rfl
  · dsimp only [handshakeDecryptPrekeySpec]; exact Entails.rfl

/-- Whole-process `.gib2` live-ELF PreKey `recv` driver for `Historical/WeakState`
(zero `CliHrmLoadedCtx`, zero `SampleNttExcuseCtx`). -/
theorem cli_ws_recv_prekey_runsTo {elf : ElfImage} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl) (hsyms : CliStoresTraitSymPlacement pl)
    (hndef_mc : pl.undefWeak "memcpy" = false := by decide)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes
      tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56)
    (hphnum : elf.phnum = phnum) (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (st : PqParty) (hparty : st.party = .B)
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (body : List (BitVec 8)) (rc : BitVec 256)
    (hpre :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let hops := wsPrekeyOnlyHrmOps recvWeakStateOps recvMutStoresSpqrOps
        (wsDecPrekeyDom realCrypto.F realPqxdhPrims.K recvWeakStateOps
          recvMutStoresSpqrOps)
        (wsDecPrekeyEval realCrypto.F realPqxdhPrims.K recvWeakStateOps
          recvMutStoresSpqrOps)
        (hrmStackMax recvWeakStateOps recvMutStoresSpqrOps)
      cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
        fs0.entries (keyToBytes32 rc) (wirePrekey :: body))
    (hcarve : ∀ s0 : State,
      elf.loadState (cliProcessInputs
        (pqRecvInputs realPEParams st (wirePrekey :: body) rc)) = .ok s0 →
      AtomSep.memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hloaded_np : LoadedCtx ⊢
      CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_dirPut : LoadedCtx ⊢
      LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx pl)
    (hloaded_prot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hloaded_ser : LoadedCtx ⊢ ProtocolSessionSerializeCtx pl)
    (hloaded_fmt : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hloaded_rat : LoadedCtx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hloaded_set : LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (hloaded_find : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hloaded_roLoc : LoadedCtx ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx pl)
    (hloaded_codecs : LoadedCtx ⊢ ProtocolCodecsCtx pl)
    (hloaded_canon : LoadedCtx ⊢ ProtocolPqxdhCanonCtx pl)
    (hloaded_tf : LoadedCtx ⊢ EdwardsTorsionFreeCtx pl)
    (hloaded_ws : (LoadedCtx ∗
      LibsignalBinary.Proofs.Protocol.DefsSpecsWire.MaxLogOffCtx pl) ⊢
      WeakStateDecryptLoadedCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl := by exact {})
    (hplTf : EdwardsTorsionFreePlacement pl := by exact {}) :
    let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := wsPrekeyOnlyHrmOps recvWeakStateOps recvMutStoresSpqrOps
      (wsDecPrekeyDom realCrypto.F realPqxdhPrims.K recvWeakStateOps
        recvMutStoresSpqrOps)
      (wsDecPrekeyEval realCrypto.F realPqxdhPrims.K recvWeakStateOps
        recvMutStoresSpqrOps)
      (hrmStackMax recvWeakStateOps recvMutStoresSpqrOps)
    let o := cliExecEval (cliRunEval hops) (.recv (partyAddress .A))
      fs0 (keyToBytes32 rc) (wirePrekey :: body)
    CryptoVerification.SignalSession.CliRunsTo elf inp o ∧
    cliRun elf inp = some o := by
  intro inp fs0 hops o
  let pops := recvWeakStateOps
  let sops := recvMutStoresSpqrOps
  let cmd := Cmd.recv (partyAddress .A)
  have hpair := validAddressPair_partyAddress
  have hdom' : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A)
      (partyAddress .B) st :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom
  have hother : st.party.other = .A := by rw [hparty]; rfl
  have hinp_raw : inp = pqInputsFor realPEParams (partyAddress .A)
      (partyAddress .B) st cmd [] (keyToBytes32 rc) (wirePrekey :: body) := by
    have h1 := LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvInputsFor_partyAddress
      realPEParams st (wirePrekey :: body) rc
    have hA : addrOfParty (partyAddress .A) (partyAddress .B) st.party.other =
        partyAddress .A := by rw [hother]; rfl
    change pqRecvInputs realPEParams st (wirePrekey :: body) rc = _
    rw [← h1]; unfold pqRecvInputsFor; rw [hA]
  have hargv_ok := pqCmd_argv_valid_for
    (LibsignalBinary.Proofs.Cli.MainBridge2.validCliAddress_of_pair hpair .A)
    cmd (Or.inr (Or.inr rfl))
  have hdirs_ok := pqInputs_dirs_loadable realPEParams st cmd []
    (keyToBytes32 rc) (wirePrekey :: body) nil_dirs_bundle
  have hfiles_ok := by
    have hrc_len : (keyToBytes32 rc).length = 32 := by simp [keyToBytes32]
    have hf := pqInputsFor_files_loadable hpair hdom' (cmd := cmd) (extra := [])
      (coins := keyToBytes32 rc) (stdin := wirePrekey :: body)
      (by intro _ h; cases h) (by rw [hrc_len]; decide)
    rwa [← hinp_raw] at hf
  have hcoins_ok :
      (initFsState (cliProcessInputs inp)).entries
        (normalizePath (AtomSep.cStringOfBytes
          LibsignalBinary.Proofs.Cli.MainExecDefs.coinsPathBytes)) =
        some (.file (keyToBytes32 rc)) := by
    rw [hinp_raw]
    exact pqInputsFor_coins_entry realPEParams hpair st cmd bundleFlat_nil
      (keyToBytes32 rc) (wirePrekey :: body)
  have hstdin : inp.stdin = wirePrekey :: body := by rw [hinp_raw]; rfl
  have hargv : inp.argv = cmd.argv := by rw [hinp_raw]; rfl
  have hpa_ok : mainValidPhys (cliRunPhys pops hops) inp.stdin.length ≤ 2 ^ 30 :=
    ws_mainValidPhys_le _ _ inp.stdin.length
  have hsa_ok : mainValidSlots (cliRunSlots pops hops) inp.stdin.length ≤ 130800 :=
    ws_mainValidSlots_le _ _ inp.stdin.length
  have hstack_main : 143152 + pops.callStack + hops.hrmStack ≤ 6283264 := by
    dsimp only [hops, wsPrekeyOnlyHrmOps, hrmStackMax, pops, recvWeakStateOps,
      recvCleanOps, LibsignalBinary.Proofs.Cli.LinkExtProtocol.cliProtocolOpsWith,
      sops, recvMutStoresSpqrOps]
    exact cli_stack_main_le
  have hpre_inp : cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries
      (keyToBytes32 rc) inp.stdin := by
    rw [hstdin]; exact hpre
  have hplStart := cliStartupPlacement_of_full hfull
  have hplMut := mutantStartupPlacement_of_startup hplStart
  have hloaded_cli : LoadedCtx ⊢ CliAllLoadedCtx pl :=
    Entails.trans hloaded_np (by unfold CliNonProtocolLoaded; sep_cancel)
  have hruns := cli_mutant_single_call_runsTo_gib2 (i := inp) hplMut htls
    hwf hentry hphdr hphent hphnum hbrk cmd
    (fun _ _ h => by dsimp only [cmd] at h; cases h)
    hargv (hargv ▸ hargv_ok.1) (hargv ▸ hargv_ok.2.1) hdirs_ok hfiles_ok hcoins_ok
    pops hops hpa_ok hsa_ok hstack_main hpre_inp hcarve
    (nonProtocol_to_core hloaded_np)
    (Entails.trans hloaded_cli cliAllLoadedCtx_to_mutantStartupCli)
    hwritable fun s0 _ γ lseFlag featWord _ => by
      dsimp only
      rw [hstdin]
      let onExit := fun out => ∃ o', o' = o ∧ OutcomeMatchesProcess o' out
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      let m := cliMkMallocngGib2 hplStart s0.sp inp (· = o) phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp inp phdrAddr
        entryAddr tp phnum lseFlag featWord
      let abortTidEnv := CliAbortTidEnv pl (· = o) tp tdataBytes
      let abortPre := CliAbortPre abortTidEnv
      have hload_proj : mainCtx ⊢ LoadedCtx := by
        dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
      have hcli_ctx : mainCtx ⊢ CliAllLoadedCtx pl :=
        Entails.trans hload_proj hloaded_cli
      have hnp_ctx : mainCtx ⊢
          CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
        Entails.trans hload_proj hloaded_np
      have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx pl :=
        nonProtocol_to_runtime hnp_ctx
      have hw_ctx : mainCtx ⊢ WireLoadedCtx pl :=
        nonProtocol_to_wire hnp_ctx
      have hm_ctx : mainCtx ⊢ m.Ctx := by
        dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
      have hws_ctx : mainCtx ⊢ WeakStateDecryptLoadedCtx pl :=
        Entails.trans
          (by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel :
            mainCtx ⊢ LoadedCtx ∗
              LibsignalBinary.Proofs.Protocol.DefsSpecsWire.MaxLogOffCtx pl)
          hloaded_ws
      have hws_w : mainCtx ⊢
          BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms.WeakStateDecryptPrekeyCtx pl :=
        Entails.trans hws_ctx (by unfold WeakStateDecryptLoadedCtx; sep_cancel)
      have hproto := cliExtProtocol_recv_weakState (sp0 := s0.sp) (i := inp)
        (P := (· = o)) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
        hfull hplFmt hrt hwire htls hloaded_np hloaded_prot hloaded_rat
        hloaded_set hloaded_find hloaded_roLoc hloaded_codecs hloaded_fmt
        hloaded_canon hloaded_tf hplCanon hplTf
      obtain ⟨hs, hleaf⟩ := cli_recv_stores_spqr_of_nonProtocol (phnum := phnum)
        hfull hplFmt hsyms hrt hwire inp (· = o) s0.sp tp γ lseFlag featWord
        hloaded_np hloaded_dirPut hloaded_prot hloaded_ser hloaded_fmt pops abortPre
        (fun hf => hf) rfl rfl rfl rfl
      have hpool_ws : HandshakeSmallPool onExit pl mainCtx m :=
        handshakeSmallPool_withFrame
          (ws_handshakeSmallPool_of_mkMallocngIface hplStart.full.mallocng
            _ _ _ _ _ 0#8 γ (weakStatePlacement_of_hrm hplStart.cliAll.hrm)
            hwire hws_w hw_ctx hrt_ctx hm_ctx)
          (cliShaHwStorageInv pl) hplStart.cliAll.hrm hwire hw_ctx hrt_ctx
      have hpwire := cli_protocolExtWire_of_nonProtocol (ExtraCtx := emp)
        (sp0 := s0.sp) (tp := tp) (i := inp) (P := (· = o)) (phnum := phnum)
        (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
        hplStart hrt hwire hloaded_np hloaded_prot.core
      have hpslow := cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp)
        (sp0 := s0.sp) (tp := tp) (i := inp) (P := (· = o)) (phnum := phnum)
        (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
        hplStart hrt hwire hloaded_np hloaded_prot.core
      obtain ⟨_, hstk_dec, _⟩ := hrmStack_bounds m pops sops
      have hrm : CliHrmContracts onExit pl mainCtx m hops
          (CliAbortRunEnv abortTidEnv) :=
        { initiate_ok := vacuous_initiate_ok m hops
            (fun _ _ _ _ _ _ _ _ _ _ h => h)
          decrypt_prekey_ok := fun sr ct r l s id opk spk kpk nx dqC dqR dqL dqSk
              dqF dqT dqSp ent pm iA rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp_ pa sa =>
            ws_decrypt_prekey_runEnv_ok m hpool_ws realCrypto.F realPqxdhPrims.K
              pops sops hops abortPre (CliAbortRunEnv abortTidEnv) sr ct r l s id
              opk spk kpk nx dqC dqR dqL dqSk dqF dqT dqSp ent pm iA rn rd ln ld
              c1 c2 c3 c4 c5 c6 c7 tp_ pa sa hplStart.cliAll.hrm hndef_mc hws_ctx
              hrt_ctx hm_ctx hrt hpwire hproto hs hpslow rfl rfl (Nat.le_refl _)
              (Nat.le_refl _) hstk_dec rfl rfl
          encrypt_ok := vacuous_encrypt_ok m hops
            (fun _ _ _ _ _ _ _ _ _ _ h => h)
          decrypt_signal_ok := vacuous_decrypt_signal_ok m hops
            (fun _ _ _ _ _ _ _ _ _ _ h => h) }
      exact
        { placement := hplStart.cliAll
          loadedCtx := hcli_ctx
          mainCode := Entails.trans (nonProtocol_to_core hnp_ctx)
            (by unfold LibsignalBinary.Proofs.LinkBase.LibsignalCliCoreLoaded
                  LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel)
          runtime := hrt
          runtimeCtx := hrt_ctx
          mallocCtx := hm_ctx
          address_ok := hleaf.cli_address_ok
          run_ok := fun sr cp sp ip np di df dt ent c st_ inp_ tp_ pa sa =>
            LibsignalBinary.Proofs.Cli.MainRun.cli_run_ok m pops hops hproto
              hleaf hrm hplStart.cliAll hcli_ctx hrt_ctx hm_ctx
              sr cp sp ip np di df dt ent c st_ inp_ tp_ pa sa
              (fun _ => trivial) rfl trivial }
  rw [hstdin] at hruns
  exact hruns

/-! ## 3. Pure Witness Checkers & Bridge for `bobStSkipped + splicedMsgWeak` -/

private theorem preKeyMsg_bytes_len_le (m : PreKeyMessageFields)
    (h1 : (CryptoGames.LibsignalSessionApi.Prost.uint32Field 1 m.opkId).length ≤ 16)
    (h5 : (CryptoGames.LibsignalSessionApi.Prost.uint32Field 5 (some m.regId)).length ≤ 16)
    (h6 : (CryptoGames.LibsignalSessionApi.Prost.uint32Field 6 (some m.spkId)).length ≤ 16)
    (h7 : (CryptoGames.LibsignalSessionApi.Prost.uint32Field 7 (some m.kpkId)).length ≤ 16)
    (h4 : (CryptoGames.LibsignalSessionApi.Prost.varint m.inner.length).length ≤ 16)
    (hin : m.inner.length ≤ 100000) :
    (wirePrekey :: m.bytes).length ≤ stdinCapBytes := by
  simp only [PreKeyMessageFields.bytes,
    CryptoGames.LibsignalSessionApi.ProtoPreKeySignalMessage.encode,
    CryptoGames.LibsignalSessionApi.Prost.bytesField,
    CryptoVerification.E2E.djbKey, CryptoVerification.E2E.kyberKey,
    List.length_cons, List.length_append, List.Vector.toList_length]
  have hk2 : (CryptoGames.LibsignalSessionApi.Prost.key 2 2).length +
      (CryptoGames.LibsignalSessionApi.Prost.varint (32 + 1)).length ≤ 16 := by
    decide +kernel
  have hk3 : (CryptoGames.LibsignalSessionApi.Prost.key 3 2).length +
      (CryptoGames.LibsignalSessionApi.Prost.varint (32 + 1)).length ≤ 16 := by
    decide +kernel
  have hk4 : (CryptoGames.LibsignalSessionApi.Prost.key 4 2).length ≤ 16 := by
    decide +kernel
  have hk8 : (CryptoGames.LibsignalSessionApi.Prost.key 8 2).length +
      (CryptoGames.LibsignalSessionApi.Prost.varint (1568 + 1)).length ≤ 16 := by
    decide +kernel
  have hcap : stdinCapBytes = 1048576 := rfl
  omega

private theorem splicedPksmWeak_meta :
    LibsignalBinary.Proofs.Cli.Spec.pkToE? splicedPksmWeak = some splicedMsgWeak ∧
    splicedPksmWeak.message.messageVersion = 4#8 ∧
    (wirePrekey :: splicedMsgWeak.bytes).length ≤ stdinCapBytes := by
  have hinner : (match CryptoGames.LibsignalSession.SignalMessage.tryFrom
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec
      splicedMsgWeak.inner with
    | .ok sm => sm.messageVersion == 4#8
    | .error _ => false) = true := by
    decide +kernel
  cases htry : CryptoGames.LibsignalSession.SignalMessage.tryFrom
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec
      splicedMsgWeak.inner with
  | error _ => rw [htry] at hinner; cases hinner
  | ok inner =>
    rw [htry] at hinner; simp only [beq_iff_eq] at hinner
    obtain ⟨pm', hparse', hpk', hmsg', _⟩ :=
      (LibsignalBinary.Proofs.Cli.MainBridge5.pksmParse_canonical_bytes
        splicedMsgWeak (by decide)).2 inner htry
    have hpm : pm' = splicedPksmWeak :=
      Option.some.inj (hparse'.symm.trans splicedPksmWeak_eq)
    subst hpm
    exact ⟨hpk', by rw [hmsg']; exact hinner,
      preKeyMsg_bytes_len_le splicedMsgWeak (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)⟩

private theorem splicedPksmWeak_ctr_zero :
    splicedPksmWeak.message.counter = 0#32 := by
  decide +kernel

private theorem ite_err_eq_ok {α β : Type} {p : Prop} [Decidable p]
    {e : α} {t : Except α β} {x : β}
    (h : (if p then .error e else t) = .ok x) : t = .ok x := by
  by_cases hp : p
  · simp [hp] at h
  · simpa [hp] using h

private theorem pqxdhAcceptEval_lengths {oSk : PrivateKey} {oSpk : KeyPair}
    {tIk : IdentityKey} {tEk : PublicKey} {kSec ctBs : List (BitVec 8)}
    {oOpk : Option KeyPair} {rk : List (BitVec 8)} {ck : ChainKey}
    {pqr : List (BitVec 8)}
    (h : LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhAcceptEval realCrypto.F
        kyber1024Decaps oSk oSpk tIk tEk kSec ctBs oOpk = .ok (rk, ck, pqr)) :
    rk.length = 32 ∧ pqr.length = 32 := by
  unfold LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhAcceptEval at h
  have h := ite_err_eq_ok h; have h := ite_err_eq_ok h
  have h := ite_err_eq_ok h; have h := ite_err_eq_ok h
  have hder : ∀ secrets,
      LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhDeriveKeys realCrypto.F
        secrets = (rk, ck, pqr) → rk.length = 32 ∧ pqr.length = 32 := by
    intro s hs; have hl := pqxdhDeriveKeys_lengths realCrypto.F s
    rw [hs] at hl; exact hl
  cases oOpk with
  | none =>
    dsimp only at h
    cases ctBs with
    | nil => cases h
    | cons _ _ =>
      dsimp only at h
      have h := ite_err_eq_ok h; have h := ite_err_eq_ok h
      injection h with h'; exact hder _ h'
  | some opk =>
    dsimp only at h
    split at h
    · cases h
    · cases ctBs with
      | nil => cases h
      | cons _ _ =>
        dsimp only at h
        have h := ite_err_eq_ok h; have h := ite_err_eq_ok h
        injection h with h'; exact hder _ h'

private theorem ws_bobSd_spqr_bool :
    (match evalBobFast pqxdhAcceptEvalFast ⟨baseKeyWeak⟩
        (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt2)
        none with
     | .ok sd => spqrRecvNoHdrDomBool sd.pqRatchetState splicedPksmWeak.message.pqRatchet
     | .error _ => false) = true := by
  decide +kernel

private theorem ws_bobSd_pqLen_bool :
    (match evalBobFast pqxdhAcceptEvalFast ⟨baseKeyWeak⟩
        (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt2)
        none with
     | .ok sd => decide (1 ≤ sd.pqRatchetState.length ∧ sd.pqRatchetState.length ≤ 262144)
     | .error _ => false) = true := by
  decide +kernel

private theorem ws_bobSd_encLen_bool :
    (match evalBobFast pqxdhAcceptEvalFast ⟨baseKeyWeak⟩
        (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt2)
        none with
     | .ok sd =>
       decide ((LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeSessionStructure
         (clearPending sd)).length ≤ 2097152)
     | .error _ => false) = true := by
  decide +kernel

private theorem ws_bobSd_cleanAccept :
    ∃ bobSd0 bobSd,
      pqxdhBobEvalOf
        (LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhAcceptEval realCrypto.F
          kyber1024Decaps)
        LibsignalBinary.Proofs.Cli.LinkBudgets.cliSpqrInitB2A
        bobIk0 bobIdSk0 bobSpkKp0 aliceIk0 ⟨baseKeyWeak⟩ kpk9.pub.toList
        kpk9.sec.toList
        (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt2)
        none false bobSpkKp0 = .ok bobSd0 ∧
      mkBobSd bobSd0 = bobSd ∧
      (LibsignalBinary.Proofs.Cli.MainBridge3.SessionDataParts bobSd ∧
        LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight.TopStateTight
          realCrypto.F realPqxdhPrims.K bobSd.pqRatchetState ∧
        bobSd.sessionVersion = 4#32 ∧ bobSd.receiverChains = []) ∧
      bobSd.localIdentityPublic = bobIk0.serialize ∧
      bobSd.remoteIdentityPublic = aliceIk0.serialize ∧
      spqrRecvNoHdrDomBool bobSd.pqRatchetState splicedPksmWeak.message.pqRatchet = true ∧
      evalBobFast pqxdhAcceptEvalFast ⟨baseKeyWeak⟩
        (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt2)
        none = .ok bobSd := by
  have hbool := ws_bobSd_spqr_bool
  cases hbob : evalBobFast pqxdhAcceptEvalFast ⟨baseKeyWeak⟩
      (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt2)
      none with
  | error e => rw [hbob] at hbool; cases hbool
  | ok bobSd =>
    rw [hbob] at hbool
    have hbob_real : (pqxdhBobEvalOf
        (LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhAcceptEval realCrypto.F
          kyber1024Decaps)
        LibsignalBinary.Proofs.Cli.LinkBudgets.cliSpqrInitB2A
        bobIk0 bobIdSk0 bobSpkKp0 aliceIk0 ⟨baseKeyWeak⟩ kpk9.pub.toList
        kpk9.sec.toList
        (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt2)
        none false bobSpkKp0).map mkBobSd = .ok bobSd := by
      have h1 := hbob; unfold evalBobFast at h1
      rw [pqxdhAcceptEvalFast_eq,
        funext (fun u => funext (fun k => spqrInitB2AFast_eq u k))] at h1
      exact h1
    cases hraw : pqxdhBobEvalOf
        (LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhAcceptEval realCrypto.F
          kyber1024Decaps)
        LibsignalBinary.Proofs.Cli.LinkBudgets.cliSpqrInitB2A
        bobIk0 bobIdSk0 bobSpkKp0 aliceIk0 ⟨baseKeyWeak⟩ kpk9.pub.toList
        kpk9.sec.toList
        (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt2)
        none false bobSpkKp0 with
    | error e => rw [hraw] at hbob_real; cases hbob_real
    | ok sd0 =>
      rw [hraw] at hbob_real; injection hbob_real with hmk
      obtain ⟨hp, ht, hv, hrc, hlik, hrik⟩ :=
        sessionDataParts_of_pqxdhBobEval (rReg := 1111#32) (lReg := 2222#32) hraw
          (fun _ _ _ h => pqxdhAcceptEval_lengths h)
      refine ⟨sd0, bobSd, rfl, hmk, ?_, ?_, ?_, hbool, rfl⟩
      · subst hmk; exact ⟨hp, ht, hv, hrc⟩
      · subst hmk; exact hlik
      · subst hmk; exact hrik

/-- Fast certified boolean checker for `TryDecryptMacFailPath` on Attempt 1 (`bobSd`). -/
private noncomputable def wsMacFailCheckBoolAux (F : ShaCompress) (K : MlKem)
    (cc : List (BitVec 8) → PublicKey → PrivateKey →
      Except SignalProtocolError (List (BitVec 8) × ChainKey))
    (xpub : List (BitVec 8) → List (BitVec 8))
    (sd : ProtoSessionData) (sm : SignalMessage) (tape : List (BitVec 8)) : Bool :=
  match trExtract sd false with
  | .error _ => false
  | .ok tr =>
    decide (tr.ratchet.receiverChains.length < 5) &&
    match (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption with
    | some none =>
      match tr.ratchet.senderChain with
      | none => false
      | some oldSc =>
        match cc (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey
            oldSc.ratchetKey.privateKey with
        | .error _ => false
        | .ok (rk1, recvCk) =>
          if h32 : (tape.take 32).length = 32 then
            let clamped := CryptoGames.Ratchet.clampScalar ⟨tape.take 32, h32⟩
            match cc rk1 sm.senderRatchetKey ⟨clamped⟩ with
            | .error _ => false
            | .ok (rk2, sendCk) =>
              if hpub : (xpub clamped.toList).length = 32 then
                let prevCtr : BitVec 32 :=
                  if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
                let appended := tr.ratchet.receiverChains ++ [⟨sm.senderRatchetKey, some recvCk, []⟩]
                let trimmed := appended.drop (appended.length - 5)
                let newPub : PublicKey := ⟨⟨xpub clamped.toList, hpub⟩⟩
                let rs' : RatchetState :=
                  { tr.ratchet with
                    rootKey := CryptoGames.HKDF.bytesToKey32 rk2
                    senderChain := some ⟨⟨newPub, ⟨clamped⟩⟩, sendCk⟩
                    receiverChains := trimmed
                    previousCounter := prevCtr }
                match RatchetState.consumeMessageKey F sm.senderRatchetKey recvCk
                    sm.counter .preKey rs' with
                | (.ok mkg, _) =>
                  match recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet with
                  | .ok spqrOut =>
                    match recvKeyToSalt? spqrOut.key with
                    | some salt =>
                      !(sm.verifyMacWithAddresses F
                        partyAddrsAB tr.remoteIdentityKey tr.localIdentityKey
                        (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys F
                          (.seed mkg) salt).macKey)
                    | none => false
                  | .error _ => false
                | (.error _, _) => false
              else false
          else false
    | _ => false

private def x25519PubkeyFast (s : List (BitVec 8)) : List (BitVec 8) :=
  BugInjection.Proofs.Computational.Tier1a.CryptoFast.x25519Fast s
    CryptoGames.RFC7748.x25519Basepoint

private theorem x25519PubkeyFast_eq (s : List (BitVec 8)) :
    x25519PubkeyFast s = CryptoGames.RFC7748.x25519Pubkey s :=
  BugInjection.Proofs.Computational.Tier1a.CryptoFast.x25519Fast_eq s _

private theorem ws_bobSd_macFail_bool :
    (match evalBobFast pqxdhAcceptEvalFast ⟨baseKeyWeak⟩
        (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt2)
        none with
     | .ok sd =>
       wsMacFailCheckBoolAux sha256CompressFast mlkem768Hybrid
         createChainEvalFast x25519PubkeyFast sd
         splicedPksmWeak.message (keyToBytes32 recvCoinsWeak)
     | .error _ => false) = true := by
  decide +kernel

private theorem ws_macFailPath_of_bool {sd : ProtoSessionData}
    (hlik : sd.localIdentityPublic = bobIk0.serialize)
    (hrik : sd.remoteIdentityPublic = aliceIk0.serialize)
    (hspqr : spqrRecvNoHdrDomBool sd.pqRatchetState splicedPksmWeak.message.pqRatchet = true)
    (hbool : wsMacFailCheckBoolAux sha256CompressFast mlkem768Hybrid
      createChainEvalFast x25519PubkeyFast sd
      splicedPksmWeak.message (keyToBytes32 recvCoinsWeak) = true)
    (rDev32 lDev32 : BitVec 32)
    (hr : rDev32.truncate 8 = aliceAddrDev) (hl : lDev32.truncate 8 = bobAddrDev) :
    TryDecryptMacFailPath realCrypto.F realPqxdhPrims.K recvWeakStateOps sd
      splicedPksmWeak.message .preKey aliceAddrName rDev32 bobAddrName lDev32
      (keyToBytes32 recvCoinsWeak) := by
  have hxpub : x25519PubkeyFast = CryptoGames.RFC7748.x25519Pubkey :=
    funext x25519PubkeyFast_eq
  have hcc : createChainEvalFast = recvWeakStateOps.createChainEval :=
    createChainEvalFast_eq
  have hbool' : wsMacFailCheckBoolAux realCrypto.F realPqxdhPrims.K
      recvWeakStateOps.createChainEval CryptoGames.RFC7748.x25519Pubkey sd
      splicedPksmWeak.message (keyToBytes32 recvCoinsWeak) = true := by
    have h1 := hbool
    simp only [sha256CompressFast_eq, mlkem768Hybrid_eq, hcc, hxpub] at h1
    exact h1
  unfold wsMacFailCheckBoolAux at hbool'
  have hself : LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalIsSelfSend sd
      bobAddrName aliceAddrName = false := (evalIsSelfSend_false_of_iks hlik hrik).symm
  have hlik_dec : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
      sd.localIdentityPublic = .ok bobIk0 := by
    rw [hlik]; exact LibsignalBinary.Proofs.Protocol.TripleRatchet4.decodeIdentityKey_serialize _
  have hrik_ne : sd.remoteIdentityPublic.isEmpty = false := by
    rw [hrik]; decide
  have hrik_dec : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
      sd.remoteIdentityPublic = .ok aliceIk0 := by
    rw [hrik]; exact LibsignalBinary.Proofs.Protocol.TripleRatchet4.decodeIdentityKey_serialize _
  have haddrs : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.serializeProtocolAddresses
      CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse
      aliceAddrName rDev32 bobAddrName lDev32 = partyAddrsAB := by
    rw [abSendAddrs_eq_partyAddrsAB]
    unfold LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.serializeProtocolAddresses
    have h1 : (aliceAddrDev.zeroExtend 32).truncate 8 = aliceAddrDev := by decide
    have h2 : (bobAddrDev.zeroExtend 32).truncate 8 = bobAddrDev := by decide
    rw [hr, hl, h1, h2]
  cases htr : trExtract sd false with
  | error _ => rw [htr] at hbool'; cases hbool'
  | ok tr =>
    rw [htr] at hbool'; dsimp only at hbool'
    rw [Bool.and_eq_true, decide_eq_true_eq] at hbool'
    rcases hbool' with ⟨hlt5, hrest⟩
    cases hfind : (tr.ratchet.findReceiverChainKey splicedPksmWeak.message.senderRatchetKey).toOption with
    | none => rw [hfind] at hrest; cases hrest
    | some optCk =>
      rw [hfind] at hrest
      cases optCk with
      | some _ => cases hrest
      | none =>
        dsimp only at hrest
        cases hsc : tr.ratchet.senderChain with
        | none => rw [hsc] at hrest; cases hrest
        | some oldSc =>
          rw [hsc] at hrest; dsimp only at hrest
          cases hcc1 : recvWeakStateOps.createChainEval (keyToBytes32 tr.ratchet.rootKey)
              splicedPksmWeak.message.senderRatchetKey oldSc.ratchetKey.privateKey with
          | error _ => rw [hcc1] at hrest; cases hrest
          | ok p1 =>
            rcases p1 with ⟨rk1, recvCk⟩
            rw [hcc1] at hrest; dsimp only at hrest
            have h32 : ((keyToBytes32 recvCoinsWeak).take 32).length = 32 := by
              simp [keyToBytes32]
            simp only [h32, ↓reduceDIte] at hrest
            cases hcc2 : recvWeakStateOps.createChainEval rk1
                splicedPksmWeak.message.senderRatchetKey
                ⟨CryptoGames.Ratchet.clampScalar ⟨(keyToBytes32 recvCoinsWeak).take 32, h32⟩⟩ with
            | error _ => rw [hcc2] at hrest; cases hrest
            | ok p2 =>
              rcases p2 with ⟨rk2, sendCk⟩
              rw [hcc2] at hrest; dsimp only at hrest
              have hpub : (CryptoGames.RFC7748.x25519Pubkey
                  (CryptoGames.Ratchet.clampScalar ⟨(keyToBytes32 recvCoinsWeak).take 32, h32⟩).toList).length = 32 :=
                LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.hs_x25519Pubkey_len _
              simp only [hpub, ↓reduceDIte] at hrest
              set rs' : RatchetState :=
                { tr.ratchet with
                  rootKey := CryptoGames.HKDF.bytesToKey32 rk2
                  senderChain := some
                    ⟨⟨⟨⟨CryptoGames.RFC7748.x25519Pubkey
                          (CryptoGames.Ratchet.clampScalar ⟨(keyToBytes32 recvCoinsWeak).take 32, h32⟩).toList,
                        hpub⟩⟩,
                      ⟨CryptoGames.Ratchet.clampScalar ⟨(keyToBytes32 recvCoinsWeak).take 32, h32⟩⟩⟩,
                     sendCk⟩
                  receiverChains :=
                    (tr.ratchet.receiverChains ++
                      [ReceiverChain.mk splicedPksmWeak.message.senderRatchetKey (some recvCk) []]).drop
                      ((tr.ratchet.receiverChains ++
                        [ReceiverChain.mk splicedPksmWeak.message.senderRatchetKey (some recvCk) []]).length - 5)
                  previousCounter :=
                    if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32 }
              cases hcmk : RatchetState.consumeMessageKey realCrypto.F
                  splicedPksmWeak.message.senderRatchetKey recvCk
                  splicedPksmWeak.message.counter .preKey rs' with
              | mk res rs2 =>
                rw [hcmk] at hrest
                cases res with
                | error _ => cases hrest
                | ok mkg =>
                  dsimp only at hrest
                  cases hrv : recv (spqrDeps realCrypto.F realPqxdhPrims.K)
                      (spqrHkdfWith realCrypto.F) tr.pqrState
                      splicedPksmWeak.message.pqRatchet with
                  | error _ => rw [hrv] at hrest; cases hrest
                  | ok spqrOut =>
                    rw [hrv] at hrest; dsimp only at hrest
                    cases hsalt : recvKeyToSalt? spqrOut.key with
                    | none => rw [hsalt] at hrest; cases hrest
                    | some salt =>
                      rw [hsalt] at hrest
                      simp only [Bool.not_eq_true'] at hrest
                      have hdh : LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalDhRatchetStep
                          recvWeakStateOps tr.ratchet splicedPksmWeak.message.senderRatchetKey
                          (keyToBytes32 recvCoinsWeak) = some (rs', recvCk) := by
                        unfold LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalDhRatchetStep
                        rw [hsc]; dsimp only
                        rw [hcc1]; dsimp only
                        simp only [h32, ↓reduceDIte]
                        rw [hcc2]; dsimp only
                        have hev : recvWeakStateOps.dhRatchetEvict = true := rfl
                        rw [hev]; rfl
                      have hspqr_ok : recvWeakStateOps.spqrRecvTerminates tr.pqrState
                          splicedPksmWeak.message.pqRatchet :=
                        spqrRecvNoHdrDom_of_bobSd hspqr false tr htr
                      refine ⟨bobIk0, aliceIk0, tr, oldSc, rk1, recvCk, h32, rk2,
                        sendCk, rs', mkg, rs2, spqrOut, salt, hlik_dec, hrik_ne,
                        hrik_dec, by rw [hself]; exact htr, hlt5, hfind, hsc, hcc1,
                        hcc2, hdh, hcmk, hrv, hspqr_ok, hsalt, ?_⟩
                      rw [haddrs]; exact hrest

private theorem bug33FreshBobSd_of_bobEval
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {theirIk : IdentityKey} {theirEk : PublicKey}
    {kPub kSec ctBs : List (BitVec 8)} {oOpk : Option KeyPair}
    {selfS : Bool} {ourRKp : KeyPair} {sd0 bobSd : ProtoSessionData}
    (hraw : pqxdhBobEvalOf
      (LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhAcceptEval realCrypto.F
        kyber1024Decaps)
      LibsignalBinary.Proofs.Cli.LinkBudgets.cliSpqrInitB2A
      ourIk ourIdSk ourSpkKp theirIk theirEk kPub kSec ctBs oOpk selfS ourRKp =
      .ok sd0)
    (hmk : mkBobSd sd0 = bobSd)
    (hp : LibsignalBinary.Proofs.Cli.MainBridge3.SessionDataParts bobSd)
    (hpq : 1 ≤ bobSd.pqRatchetState.length ∧ bobSd.pqRatchetState.length ≤ 262144) :
    Bug33FreshBobSd bobSd 4#8 := by
  unfold pqxdhBobEvalOf at hraw
  cases hacc : LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhAcceptEval
      realCrypto.F kyber1024Decaps ourIdSk ourSpkKp theirIk theirEk kSec ctBs
      oOpk with
  | error _ => rw [hacc] at hraw; cases hraw
  | ok val =>
    rcases val with ⟨rk, ck, pqrKey⟩
    rw [hacc] at hraw; injection hraw with hsd0
    have hbob : bobSd = mkBobSd sd0 := hmk.symm
    rw [← hsd0] at hbob
    have hsc_eq : bobSd.senderChain = some
        { senderRatchetKey := ourRKp.publicKey.serialize
          senderRatchetKeyPrivate := ourRKp.privateKey.bytes.toList
          messageKeys := []
          chainKey := some (.ofChainKey ck) } := by
      rw [hbob]; rfl
    have hrc_eq : bobSd.receiverChains = [] := by rw [hbob]; rfl
    have hppk_eq : bobSd.pendingPreKey = none := by rw [hbob]; rfl
    have hpkp_eq : bobSd.pendingKyberPreKey = none := by rw [hbob]; rfl
    have hver_eq : bobSd.sessionVersion = 4#32 := by rw [hbob]; rfl
    rcases hp with ⟨hlik, hrik, hrk, habk, _⟩
    refine ⟨⟨_, hsc_eq,
      by simp [CryptoGames.LibsignalSession.PublicKey.serialize],
      by simp [List.Vector.toList_length],
      fun ck' hck' => by
        injection hck' with h'; subst h'
        simp [LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainKeyData.ofChainKey,
          keyToBytes32],
      rfl⟩, hrc_eq, hppk_eq, hpkp_eq,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, hpq.1, hpq.2, by rw [hver_eq]; decide⟩

private def wsOldCmkCheckBool (rcs : List ReceiverChain) (ek : PublicKey)
    (ctr : BitVec 32) : Bool :=
  let rs : RatchetState := ⟨0#256, none, rcs, 0#32, 25000⟩
  match rs.findReceiverChainKey ek with
  | .ok (some ck) =>
    decide (ctr ≤ ck.index) && (ctr != BitVec.allOnes 32) &&
    (rs.findReceiverChainIndex ek).isSome
  | _ => false

private theorem ws_oldSd_spqr_bool :
    spqrRecvNoHdrDomBool bobSkippedSd0.pqRatchetState
      splicedPksmWeak.message.pqRatchet = true := by
  decide +kernel

private theorem ws_oldSd_cmk_bool :
    wsOldCmkCheckBool
      (bobSkippedSd0.receiverChains.filterMap protoReceiverChainDecode?)
      splicedPksmWeak.message.senderRatchetKey
      splicedPksmWeak.message.counter = true := by
  decide +kernel

private theorem ws_oldSd_ids_ok :
    bobSkippedSd0.localIdentityPublic = bobIk0.serialize ∧
    bobSkippedSd0.remoteIdentityPublic = aliceIk0.serialize ∧
    bobSkippedSd0.sessionVersion = 4#32 ∧
    bobSkippedSd0.pendingPreKey = none ∧
    bobSkippedSd0.pendingKyberPreKey = none := by
  decide +kernel

private def chainSmall64Check (ch : ProtoChainData) (maxMks : Nat) : Bool :=
  decide (ch.senderRatchetKey.length ≤ 64) &&
  decide (ch.senderRatchetKeyPrivate.length ≤ 64) &&
  (match ch.chainKey with | none => true | some ck => decide (ck.key.length ≤ 64)) &&
  decide (ch.messageKeys.length ≤ maxMks) &&
  ch.messageKeys.all fun mk =>
    mk.cipherKey.isEmpty && mk.macKey.isEmpty && mk.iv.isEmpty &&
    decide (mk.seed.length ≤ 64)

private def wsArchiveCheckBool (sd : ProtoSessionData) : Bool :=
  sd.pendingPreKey.isNone && sd.pendingKyberPreKey.isNone &&
  decide (sd.localIdentityPublic.length ≤ 64) &&
  decide (sd.remoteIdentityPublic.length ≤ 64) &&
  decide (sd.rootKey.length ≤ 64) &&
  decide (sd.aliceBaseKey.length ≤ 64) &&
  decide (sd.pqRatchetState.length ≤ 300000) &&
  decide (sd.receiverChains.length ≤ 1) &&
  (match sd.senderChain with | none => true | some ch => chainSmall64Check ch 0) &&
  sd.receiverChains.all (fun ch => chainSmall64Check ch 4) &&
  decide ((LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeSessionStructure sd).length ≤ 2 ^ 21)

private theorem ws_oldSd_archive_bool :
    wsArchiveCheckBool bobSkippedSd0 = true := by
  decide +kernel

private theorem chainSmall64_of_check {ch : ProtoChainData} {maxMks : Nat}
    (hmax : maxMks ≤ 2000) (h : chainSmall64Check ch maxMks = true) :
    ProtoChainSmall64Bounded ch ∧ ch.messageKeys.length ≤ maxMks := by
  unfold chainSmall64Check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, hck⟩, hlen⟩, hall⟩
  refine ⟨⟨h1, h2, fun ck hsome => ?_, Nat.le_trans hlen hmax, fun mk hmem => ?_⟩, hlen⟩
  · rw [hsome] at hck; exact of_decide_eq_true hck
  · have hm := hall mk hmem
    simp only [List.isEmpty_iff] at hm
    exact ⟨hm.1.1.1, hm.1.1.2, hm.1.2, hm.2⟩

private theorem ws_archiveBounded_and_decode_le (pops : CliProtocolModelOps)
    {sd : ProtoSessionData} (h : wsArchiveCheckBool sd = true) :
    SessionStructureArchiveBounded sd ∧
    sessionDecodePhys pops sd ≤ 10000000 + 6 * pops.callPhys ∧
    sessionDecodeSlots pops sd ≤ 8000 + 6 * pops.callSlots := by
  unfold wsArchiveCheckBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Option.isNone_iff_eq_none] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hppk, hpkp⟩, hl1⟩, hl2⟩, hl3⟩, hl4⟩, hpq⟩, hrc1⟩, hsc⟩, hrcs⟩, henc⟩
  have hsc_ok : ∀ ch, sd.senderChain = some ch →
      ProtoChainSmall64Bounded ch ∧ ch.messageKeys = [] := by
    intro ch hch; rw [hch] at hsc
    obtain ⟨hb, hl0⟩ := chainSmall64_of_check (by decide) hsc
    exact ⟨hb, List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl0)⟩
  have hrc_ok : ∀ ch ∈ sd.receiverChains,
      ProtoChainSmall64Bounded ch ∧ ch.messageKeys.length ≤ 4 := fun ch hmem =>
    chainSmall64_of_check (by decide) (hrcs ch hmem)
  have harch : SessionStructureArchiveBounded sd :=
    ⟨hppk, hpkp, hl1, hl2, hl3, hl4, hpq, by omega, hsc_ok,
     fun ch hm => (hrc_ok ch hm).1, henc⟩
  have hmp300 : ∀ {r : Nat}, r ≤ 300000 →
      mallocPhysCost r ≤ 1081344 ∧ mallocSlotsCost r ≤ 32 := by
    intro r hr
    refine ⟨?_, by unfold mallocSlotsCost; split <;> omega⟩
    unfold mallocPhysCost
    by_cases hlt : r < MMAP_THRESHOLD
    · simp only [hlt, ↓reduceIte]; exact Nat.min_le_left _ _
    · simp only [hlt, ↓reduceIte]
      unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
  have hp3b : ∀ {bs : List (BitVec 8)}, bs.length ≤ 300000 →
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.proto3BytesDecodePhys bs ≤ 2162688 ∧
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.proto3BytesDecodeSlots bs ≤ 64 := by
    intro bs hbs
    unfold LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.proto3BytesDecodePhys
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.proto3BytesDecodeSlots
    split
    · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · unfold LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.bytesMergeFreshPhys
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.bytesMergeFreshSlots
      have hcap : VerifiedLibraries.RustStd.Pure.rawVecGrowCap 0 bs.length ≤ 300000 := by
        unfold VerifiedLibraries.RustStd.Pure.rawVecGrowCap
          VerifiedLibraries.RustStd.Pure.MIN_NON_ZERO_CAP_U8
        simp only [Nat.max_def]; split <;> split <;> omega
      obtain ⟨p1, s1⟩ := hmp300 hbs
      obtain ⟨p2, s2⟩ := hmp300 hcap
      exact ⟨by omega, by omega⟩
  have hp3b64 : ∀ {bs : List (BitVec 8)}, bs.length ≤ 64 →
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.proto3BytesDecodePhys bs ≤ 270000 ∧
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.proto3BytesDecodeSlots bs ≤ 64 := by
    intro bs hbs
    unfold LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.proto3BytesDecodePhys
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.proto3BytesDecodeSlots
    split
    · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · unfold LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.bytesMergeFreshPhys
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.bytesMergeFreshSlots
      have hcap : VerifiedLibraries.RustStd.Pure.rawVecGrowCap 0 bs.length ≤ 64 := by
        unfold VerifiedLibraries.RustStd.Pure.rawVecGrowCap
          VerifiedLibraries.RustStd.Pure.MIN_NON_ZERO_CAP_U8
        simp only [Nat.max_def]; split <;> split <;> omega
      have hmp64 : ∀ {r : Nat}, r ≤ 64 → mallocPhysCost r ≤ 135000 ∧ mallocSlotsCost r ≤ 32 := by
        intro r hr
        refine ⟨?_, by unfold mallocSlotsCost; split <;> omega⟩
        unfold mallocPhysCost MMAP_THRESHOLD
        have hlt : r < 131052 := by omega
        simp only [hlt, ↓reduceIte]
        rw [show ∀ a b : Nat, Nat.min a b = min a b from fun _ _ => rfl]
        omega
      obtain ⟨p1, s1⟩ := hmp64 hbs
      obtain ⟨p2, s2⟩ := hmp64 hcap
      exact ⟨by omega, by omega⟩
  have hmk_le : ∀ {mks : List ProtoMessageKeyData}, mks.length ≤ 4 →
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.messageKeyListDecodePhys mks ≤ 70784 ∧
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.messageKeyListDecodeSlots mks ≤ 64 := by
    intro mks hm
    have hall : ∀ (xs : List ProtoMessageKeyData),
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.messageKeyListDecodePhys xs ≤
          17696 * xs.length ∧
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.messageKeyListDecodeSlots xs ≤
          16 * xs.length := by
      intro xs; induction xs with
      | nil => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      | cons x rest ih =>
        have hx : ∀ bs,
            LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.small64BytesDecodePhys bs ≤ 4424 ∧
            LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.small64BytesDecodeSlots bs ≤ 4 := by
          intro bs; unfold LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.small64BytesDecodePhys
            LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.small64BytesDecodeSlots
          split <;> exact ⟨by omega, by omega⟩
        obtain ⟨p1, s1⟩ := hx x.cipherKey
        obtain ⟨p2, s2⟩ := hx x.macKey
        obtain ⟨p3, s3⟩ := hx x.iv
        obtain ⟨p4, s4⟩ := hx x.seed
        simp only [LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.messageKeyListDecodePhys,
          LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.messageKeyListDecodeSlots,
          LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.messageKeyDecodePhys,
          LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.messageKeyDecodeSlots,
          List.length_cons]
        exact ⟨by omega, by omega⟩
    obtain ⟨hp1, hs1⟩ := hall mks
    exact ⟨by omega, by omega⟩
  have hgrow4 : ∀ {n : Nat}, n ≤ 4 →
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.mkListGrowPhys n 0 0 ≤ 200000 ∧
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.mkListGrowSlots n 0 0 ≤ 64 := by
    intro n hn
    have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide
  have hch_le : ∀ {ch : ProtoChainData}, ch.messageKeys.length ≤ 4 →
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.chainDecodePhys pops ch ≤ 600000 ∧
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.chainDecodeSlots pops ch ≤ 300 := by
    intro ch hcl
    obtain ⟨mp, ms⟩ := hmk_le hcl
    obtain ⟨gp, gs⟩ := hgrow4 hcl
    have hs64 : ∀ bs,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.small64BytesDecodePhys bs ≤ 4424 ∧
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.small64BytesDecodeSlots bs ≤ 4 := by
      intro bs; unfold LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.small64BytesDecodePhys
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.small64BytesDecodeSlots
      split <;> exact ⟨by omega, by omega⟩
    have hck : LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.optChainKeyDecodePhys ch.chainKey ≤ 4424 ∧
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.optChainKeyDecodeSlots ch.chainKey ≤ 4 := by
      cases ch.chainKey with | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩ | some ck => exact hs64 ck.key
    obtain ⟨p1, s1⟩ := hs64 ch.senderRatchetKey
    obtain ⟨p2, s2⟩ := hs64 ch.senderRatchetKeyPrivate
    unfold LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.chainDecodePhys
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.chainDecodeSlots
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.chainInnerDecodePhys
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.chainInnerDecodeSlots
    exact ⟨by omega, by omega⟩
  have hsc_b : LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.optChainDecodePhys pops sd.senderChain ≤ 600000 ∧
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.optChainDecodeSlots pops sd.senderChain ≤ 300 := by
    cases hsc0 : sd.senderChain with
    | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | some ch =>
      have h0 := (hsc_ok ch hsc0).2
      exact hch_le (by rw [h0]; decide)
  have hrcs_b : LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.chainListDecodePhys pops sd.receiverChains ≤ 600000 ∧
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.chainListDecodeSlots pops sd.receiverChains ≤ 300 := by
    cases hr : sd.receiverChains with
    | nil => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | cons ch rest =>
      have hrest : rest = [] := by rw [hr] at hrc1; simp at hrc1; exact hrc1
      subst hrest
      obtain ⟨cp, cs⟩ := hch_le (hrc_ok ch (by rw [hr]; exact List.mem_cons_self ..)).2
      simp only [LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.chainListDecodePhys,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.chainListDecodeSlots]
      exact ⟨by omega, by omega⟩
  obtain ⟨b1p, b1s⟩ := hp3b64 hl1
  obtain ⟨b2p, b2s⟩ := hp3b64 hl2
  obtain ⟨b3p, b3s⟩ := hp3b64 hl3
  obtain ⟨b4p, b4s⟩ := hp3b64 hl4
  obtain ⟨bpqp, bpqs⟩ := hp3b hpq
  have h72 : mallocPhysCost 72 ≤ 135168 ∧ mallocSlotsCost 72 ≤ 32 := by decide
  have hmul_p : sd.receiverChains.length * pops.callPhys ≤ 6 * pops.callPhys :=
    Nat.mul_le_mul_right _ (by omega)
  have hmul_s : sd.receiverChains.length * pops.callSlots ≤ 6 * pops.callSlots :=
    Nat.mul_le_mul_right _ (by omega)
  unfold sessionDecodePhys sessionDecodeSlots
  exact ⟨harch, by omega, by omega⟩

private theorem trExtract_rcs_eq {sd : ProtoSessionData} {selfS : Bool}
    {tr : CryptoGames.LibsignalSession.TripleRatchet (List (BitVec 8))}
    (htr : trExtract sd selfS = .ok tr) :
    tr.ratchet.receiverChains =
      sd.receiverChains.filterMap protoReceiverChainDecode? := by
  unfold trExtract at htr
  split_ifs at htr with h32
  · cases hsc : LibsignalBinary.Proofs.Protocol.TripleRatchet10a.protoOptSenderChainDecode
        sd.senderChain with
    | error _ => rw [hsc] at htr; cases htr
    | ok _ =>
      rw [hsc] at htr; dsimp only at htr
      cases hl : LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.decodeIdentityKey
          sd.localIdentityPublic with
      | error _ => rw [hl] at htr; cases htr
      | ok _ =>
        rw [hl] at htr; dsimp only at htr
        cases hr : LibsignalBinary.Proofs.Protocol.TripleRatchet4.protoRemoteIkDecode
            sd.remoteIdentityPublic with
        | error _ => rw [hr] at htr; cases htr
        | ok optR =>
          rw [hr] at htr
          cases optR with
          | none => cases htr
          | some _ => injection htr with h'; subst h'; rfl

private theorem ws_oldCmkDom_of_check {rs : RatchetState} {ek : PublicKey}
    {ctr : BitVec 32} (hb : wsOldCmkCheckBool rs.receiverChains ek ctr = true) :
    (∀ ck mt, (rs.findReceiverChainKey ek).toOption = some (some ck) →
      wsConsumeMkDom ek ck ctr mt rs) ∧
    (rs.findReceiverChainKey ek).toOption ≠ some none ∧
    ∃ ck0, (rs.findReceiverChainKey ek).toOption = some (some ck0) := by
  unfold wsOldCmkCheckBool at hb; dsimp only at hb
  have hfeq : (RatchetState.mk 0#256 none rs.receiverChains 0#32 25000).findReceiverChainKey ek =
      rs.findReceiverChainKey ek := rfl
  have hidx_eq : (RatchetState.mk 0#256 none rs.receiverChains 0#32 25000).findReceiverChainIndex ek =
      rs.findReceiverChainIndex ek := rfl
  rw [hfeq, hidx_eq] at hb
  cases hf : rs.findReceiverChainKey ek with
  | error _ => rw [hf] at hb; cases hb
  | ok optCk =>
    rw [hf] at hb
    cases optCk with
    | none => cases hb
    | some ck0 =>
      dsimp only at hb
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
        Option.isSome_iff_ne_none] at hb
      rcases hb with ⟨⟨hle, hne⟩, hidx⟩
      refine ⟨fun ck _ hhit => ?_, by simp [Except.toOption], ck0, rfl⟩
      simp only [Except.toOption, Option.some.injEq] at hhit
      subst hhit
      exact ⟨hle, hne, hidx⟩

private theorem evalTryDecryptWithState_tape_indep
    {sd : ProtoSessionData} {sm : SignalMessage} {mt : MessageType}
    {sN rN : List (BitVec 8)} {sD rD : BitVec 32} (tp1 tp2 : List (BitVec 8))
    (hhit : ∀ tr, recvWeakStateOps.trExtract sd
        (LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalIsSelfSend sd rN sN) = .ok tr →
      (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption ≠ some none) :
    LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
      realCrypto.F realPqxdhPrims.K recvWeakStateOps sd sm mt sN sD rN rD tp1 =
    LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
      realCrypto.F realPqxdhPrims.K recvWeakStateOps sd sm mt sN sD rN rD tp2 := by
  unfold LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
  dsimp only
  cases htr : recvWeakStateOps.trExtract sd
      (LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalIsSelfSend sd rN sN) with
  | error _ => rfl
  | ok tr =>
    dsimp only
    have hne := hhit tr htr
    cases hf : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption with
    | none => rfl
    | some optCk =>
      cases optCk with
      | none => exact absurd hf hne
      | some ck => rfl

private theorem ws_oldSd_tryDecrypt_ok_aux
    (sd0 : ProtoSessionData) (sm : SignalMessage)
    (hclear : clearPending sd0 = sd0)
    (h1 : evalTryDecryptHsFast createChainEvalFast
        recvWeakStateOps.consumeMkEval sd0 sm .preKey partyAddrsAB false
        (keyToBytes32 recvCoinsWeak) =
      LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
        realCrypto.F realPqxdhPrims.K recvWeakStateOps sd0 sm .preKey
        aliceAddrName (aliceAddrDev.zeroExtend 32) bobAddrName
        (bobAddrDev.zeroExtend 32) (keyToBytes32 recvCoinsWeak))
    (h2 : RecvMutPure.hrmIsOk (evalTryDecryptHsFast createChainEvalFast
        RatchetState.consumeMessageKey (clearPending sd0) sm .preKey
        partyAddrsAB false (keyToBytes32 recvCoinsWeak)) = true)
    (hchk : wsOldCmkCheckBool (sd0.receiverChains.filterMap protoReceiverChainDecode?)
        sm.senderRatchetKey sm.counter = true) :
    ∃ pt oldSd',
      (∀ tp', LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
        realCrypto.F realPqxdhPrims.K recvWeakStateOps sd0 sm .preKey
        aliceAddrName (aliceAddrDev.zeroExtend 32) bobAddrName
        (bobAddrDev.zeroExtend 32) tp' = .ok (pt, oldSd')) := by
  rw [hclear] at h2
  have hcmk_fn : recvWeakStateOps.consumeMkEval = RatchetState.consumeMessageKey := rfl
  rw [hcmk_fn] at h1
  cases hres : evalTryDecryptHsFast createChainEvalFast
      RatchetState.consumeMessageKey sd0 sm .preKey partyAddrsAB false
      (keyToBytes32 recvCoinsWeak) with
  | err => rw [hres] at h2; cases h2
  | panic => rw [hres] at h2; cases h2
  | ok v =>
    rcases v with ⟨pt, oldSd'⟩
    have hbase : LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
        realCrypto.F realPqxdhPrims.K recvWeakStateOps sd0 sm .preKey
        aliceAddrName (aliceAddrDev.zeroExtend 32) bobAddrName
        (bobAddrDev.zeroExtend 32) (keyToBytes32 recvCoinsWeak) = .ok (pt, oldSd') := by
      rw [← h1, hres]
    refine ⟨pt, oldSd', fun tp' => ?_⟩
    rw [evalTryDecryptWithState_tape_indep tp' (keyToBytes32 recvCoinsWeak)
      (fun tr htr => by
        have htr_fn : recvWeakStateOps.trExtract = trExtract := rfl
        rw [htr_fn] at htr
        have hrcs := trExtract_rcs_eq htr
        have hchk' := hchk
        rw [← hrcs] at hchk'
        exact (ws_oldCmkDom_of_check hchk').2.1)]
    exact hbase

private theorem ws_oldSd_tryDecrypt_ok :
    ∃ pt oldSd',
      (∀ tp', LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
        realCrypto.F realPqxdhPrims.K recvWeakStateOps bobSkippedSd0
        splicedPksmWeak.message .preKey aliceAddrName
        (aliceAddrDev.zeroExtend 32) bobAddrName (bobAddrDev.zeroExtend 32) tp' =
        .ok (pt, oldSd')) := by
  have hclear : clearPending bobSkippedSd0 = bobSkippedSd0 := by
    cases hsd : bobSkippedSd0 with
    | mk _ _ _ _ _ _ _ ppk pkp _ _ _ _ =>
      have ⟨h1, h2⟩ : ppk = none ∧ pkp = none := by
        have := ws_oldSd_ids_ok.2.2.2; rw [hsd] at this; exact this
      subst h1; subst h2; rfl
  exact ws_oldSd_tryDecrypt_ok_aux bobSkippedSd0 splicedPksmWeak.message hclear
    (evalTryDecryptHsFast_eq (pops := recvWeakStateOps) rfl rfl
      createChainEvalFast_eq rfl rfl rfl rfl bobSkippedSd0 splicedPksmWeak.message
      .preKey aliceAddrName (aliceAddrDev.zeroExtend 32) bobAddrName
      (bobAddrDev.zeroExtend 32) abSendAddrs_eq_partyAddrsAB
      (evalIsSelfSend_false_of_iks ws_oldSd_ids_ok.1 ws_oldSd_ids_ok.2.1)
      (keyToBytes32 recvCoinsWeak))
    wsOldTryFast_isOk ws_oldSd_cmk_bool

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

private theorem applyTrProto_trSessionAfter_ws
    (tr : CryptoGames.LibsignalSession.TripleRatchet (List (BitVec 8)))
    (sd : ProtoSessionData) :
    LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto tr
      (recvWeakStateOps.trSessionAfter sd) =
    LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto tr sd := by
  change LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto tr
    (LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trSessionAfter sd) = _
  unfold LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trSessionAfter
  split_ifs
  · cases LibsignalBinary.Proofs.Protocol.TripleRatchet10a.protoOptSenderChainDecode
      sd.senderChain <;> rfl
  · rfl

private theorem ws_bobSd_tryDecryptBounded
    {bobSd : ProtoSessionData}
    (hp : LibsignalBinary.Proofs.Cli.MainBridge3.SessionDataParts bobSd)
    (ht : LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight.TopStateTight
      realCrypto.F realPqxdhPrims.K bobSd.pqRatchetState)
    (hrc : bobSd.receiverChains = [])
    (hspqr : spqrRecvNoHdrDomBool bobSd.pqRatchetState splicedPksmWeak.message.pqRatchet = true) :
    LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.TryDecryptWithStateBounded
      realCrypto.F realPqxdhPrims.K recvWeakStateOps bobSd
      splicedPksmWeak.message aliceAddrName bobAddrName
      (keyToBytes32 recvCoinsWeak) := by
  have hpair := validAddressPair_partyAddress
  obtain ⟨hser, _, _, h9, hsm_lt, hct_lt, hpq_lt, _⟩ :=
    LibsignalBinary.Proofs.Cli.MainBridge5.pksmParse_bounds splicedPksmWeak_eq
  have hcap : (wirePrekey :: splicedMsgWeak.bytes).length ≤ stdinCapBytes :=
    splicedPksmWeak_meta.2.2
  simp only [List.length_cons] at hcap
  have hcap_v : stdinCapBytes = 1048576 := rfl
  have hlen_msg : splicedPksmWeak.message.serialized.length ≤ stdinCapBytes := by
    omega
  have hlik_lt : bobSd.localIdentityPublic.length < 2 ^ 63 := by
    have := hp.1; omega
  have hrik_lt : bobSd.remoteIdentityPublic.length < 2 ^ 63 := by
    have := hp.2.1; omega
  refine ⟨hlik_lt, hrik_lt, by decide,
    LibsignalBinary.Proofs.Cli.MainBridge2.serviceIdParse_validCliName
      (LibsignalBinary.Proofs.Cli.MainBridge2.validCliAddress_of_pair hpair .A),
    LibsignalBinary.Proofs.Cli.MainBridge2.serviceIdParse_validCliName
      (LibsignalBinary.Proofs.Cli.MainBridge2.validCliAddress_of_pair hpair .B),
    by omega, by omega, by omega, by unfold MAX_MALLOC_REQ; omega, ?_⟩
  intro selfS tr htr
  have hrcs_tr : tr.ratchet.receiverChains = [] := by
    have h := trExtract_rcs_eq htr; rw [hrc] at h; exact h
  have hpqr_tr : tr.pqrState = bobSd.pqRatchetState := by
    change trExtract bobSd selfS = .ok tr at htr
    unfold trExtract at htr; split_ifs at htr
    cases hsc : LibsignalBinary.Proofs.Protocol.TripleRatchet10a.protoOptSenderChainDecode bobSd.senderChain with
    | error _ => rw [hsc] at htr; cases htr
    | ok _ =>
      rw [hsc] at htr; dsimp only at htr
      cases hl : LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.decodeIdentityKey bobSd.localIdentityPublic with
      | error _ => rw [hl] at htr; cases htr
      | ok _ =>
        rw [hl] at htr; dsimp only at htr
        cases hr : LibsignalBinary.Proofs.Protocol.TripleRatchet4.protoRemoteIkDecode bobSd.remoteIdentityPublic with
        | error _ => rw [hr] at htr; cases htr
        | ok optR =>
          rw [hr] at htr; cases optR with
          | none => cases htr
          | some _ => injection htr with h'; subst h'; rfl
  have hmfj : selfS = LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalIsSelfSend bobSd
      bobAddrName aliceAddrName → tr.ratchet.maxForwardJumps ≤ 25000 := by
    intro hself
    have hfalse : selfS = false := by
      rw [hself]
      unfold LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalIsSelfSend
      cases LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey bobSd.localIdentityPublic
      · rfl
      · split_ifs
        · rfl
        · cases LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey bobSd.remoteIdentityPublic
          · rfl
          · exact LibsignalBinary.Proofs.Cli.MainBridge2.isSameAccountBool_validPair hpair .B _ _
    subst hfalse
    change trExtract bobSd false = .ok tr at htr
    unfold trExtract at htr; split_ifs at htr
    cases hsc : LibsignalBinary.Proofs.Protocol.TripleRatchet10a.protoOptSenderChainDecode bobSd.senderChain with
    | error _ => rw [hsc] at htr; cases htr
    | ok _ =>
      rw [hsc] at htr; dsimp only at htr
      cases hl : LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.decodeIdentityKey bobSd.localIdentityPublic with
      | error _ => rw [hl] at htr; cases htr
      | ok _ =>
        rw [hl] at htr; dsimp only at htr
        cases hr : LibsignalBinary.Proofs.Protocol.TripleRatchet4.protoRemoteIkDecode bobSd.remoteIdentityPublic with
        | error _ => rw [hr] at htr; cases htr
        | ok optR =>
          rw [hr] at htr; cases optR with
          | none => cases htr
          | some _ =>
            injection htr with h'; subst h'
            dsimp only [LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trMaxForwardJumps]
            decide
  have hok_tr : CryptoVerification.SessionModel.ChainsOk tr.ratchet := by
    intro rc hrc_m; rw [hrcs_tr] at hrc_m; cases hrc_m
  have hpq_le := LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight.topStateTight_length_le
    realCrypto.F realPqxdhPrims.K ht
  refine ⟨⟨[], by rw [hrc]; rfl⟩, hok_tr, hmfj,
    fun rs1 ck hs =>
      (LibsignalBinary.Proofs.Cli.MainBridge3.chainsOk_of_hsEvalDhRatchetStep
        hok_tr hs rfl).2,
    by rw [hpqr_tr]; omega,
    by rw [hpqr_tr]; exact ht,
    by rw [hrcs_tr]; decide,
    (fun rc hrc_m => by rw [hrcs_tr] at hrc_m; cases hrc_m),
    (fun _ => by simp [keyToBytes32]),
    Or.inr (spqrRecvNoHdrDom_of_bobSd hspqr selfS tr htr),
    trivial, trivial, trivial, ?_, ?_⟩
  · intro ck _ hhit
    have hnone : (tr.ratchet.findReceiverChainKey
        splicedPksmWeak.message.senderRatchetKey).toOption = some none := by
      unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex
      rw [hrcs_tr]; rfl
    rw [hnone] at hhit; cases hhit
  · intro _ rs1 ck _ hstep
    unfold LibsignalBinary.Proofs.Cli.RatchetDefs.evalDhRatchetStep at hstep
    cases hsc : tr.ratchet.senderChain with
    | none => rw [hsc] at hstep; cases hstep
    | some oldSc =>
      rw [hsc] at hstep; dsimp only at hstep
      cases hcc1 : recvWeakStateOps.createChainEval (keyToBytes32 tr.ratchet.rootKey)
          splicedPksmWeak.message.senderRatchetKey oldSc.ratchetKey.privateKey with
      | error _ => rw [hcc1] at hstep; cases hstep
      | ok p1 =>
        rcases p1 with ⟨rk1, recvCk⟩
        rw [hcc1] at hstep; dsimp only at hstep
        have h32 : ((keyToBytes32 recvCoinsWeak).take 32).length = 32 := by
          simp [keyToBytes32]
        simp only [h32, ↓reduceDIte] at hstep
        cases hcc2 : recvWeakStateOps.createChainEval rk1
            splicedPksmWeak.message.senderRatchetKey
            ⟨CryptoGames.Ratchet.clampScalar ⟨(keyToBytes32 recvCoinsWeak).take 32, h32⟩⟩ with
        | error _ => rw [hcc2] at hstep; cases hstep
        | ok p2 =>
          rw [hcc2] at hstep; injection hstep with hp'; rcases Prod.mk.inj hp' with ⟨hrs1, hck⟩
          subst hrs1; subst hck
          have hck0 : recvCk.index = 0#32 := by
            change LibsignalBinary.Proofs.Protocol.RatchetKeys1.createChainEval realCrypto.F _ _ _ = _ at hcc1
            unfold LibsignalBinary.Proofs.Protocol.RatchetKeys1.createChainEval at hcc1
            dsimp only at hcc1
            have hcc1 := ite_err_eq_ok hcc1
            injection hcc1 with h'; rcases Prod.mk.inj h' with ⟨_, hck'⟩
            rw [← hck']
          have hrcs1 : (tr.ratchet.receiverChains ++
              [ReceiverChain.mk splicedPksmWeak.message.senderRatchetKey (some recvCk) []]).drop
              ((tr.ratchet.receiverChains ++
                [ReceiverChain.mk splicedPksmWeak.message.senderRatchetKey (some recvCk) []]).length - 5) =
              [ReceiverChain.mk splicedPksmWeak.message.senderRatchetKey (some recvCk) []] := by
            rw [hrcs_tr]; rfl
          refine ⟨by rw [splicedPksmWeak_ctr_zero, hck0]; decide,
            by rw [splicedPksmWeak_ctr_zero]; decide, ?_⟩
          unfold RatchetState.findReceiverChainIndex
          dsimp only
          have hev : recvWeakStateOps.dhRatchetEvict = true := rfl
          rw [hev, hrcs1]
          simp [List.findIdx?, List.findIdx?.go]

private theorem ws_oldSd_tryDecryptBounded
    (st : PqParty) (x : CryptoVerification.E2E.RecordExtras)
    (g : CryptoGames.LibsignalSession.GhostState (List (BitVec 8)))
    (oldSd : ProtoSessionData)
    (_hst_p : st.party = .B) (hsess_st : st.session = some (x, g))
    (hsd : oldSd = ProtoSessionData.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g))
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (hspqr : spqrRecvNoHdrDomBool oldSd.pqRatchetState splicedPksmWeak.message.pqRatchet = true)
    (hcmk : wsOldCmkCheckBool (oldSd.receiverChains.filterMap protoReceiverChainDecode?)
      splicedPksmWeak.message.senderRatchetKey splicedPksmWeak.message.counter = true)
    (tp' : List (BitVec 8)) :
    LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.TryDecryptWithStateBounded
      realCrypto.F realPqxdhPrims.K recvWeakStateOps oldSd
      splicedPksmWeak.message aliceAddrName bobAddrName tp' ∧
    (∀ pt oldSd',
      LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
        realCrypto.F realPqxdhPrims.K recvWeakStateOps oldSd
        splicedPksmWeak.message .preKey aliceAddrName
        (aliceAddrDev.zeroExtend 32) bobAddrName (bobAddrDev.zeroExtend 32) tp' =
        .ok (pt, oldSd') →
      LibsignalBinary.Proofs.Cli.MainBridge3.SessionDataBounded oldSd') := by
  have hpair := validAddressPair_partyAddress
  have hdom' := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom
  obtain ⟨⟨g0, hR, _, hsess⟩, _, _⟩ := hdom'.1 x g hsess_st
  have hb := LibsignalBinary.Proofs.Cli.MainBridge3.reachPqFor_session_clone_bounds hR hsess
  have inv := LibsignalBinary.Proofs.Cli.MainBridge2.reachPqFor_invCli hR
  have hp_old : LibsignalBinary.Proofs.Cli.MainBridge3.SessionDataParts oldSd :=
    hsd.symm ▸ LibsignalBinary.Proofs.Cli.MainBridge3.sessionDataParts_reachPqFor hR hsess
  have hlaws := LibsignalBinary.Proofs.Cli.LinkPureLaws.cliProtocolFullLawsFor_holds
  obtain ⟨hser, _, _, h9, hsm_lt, hct_lt, hpq_lt, _⟩ :=
    LibsignalBinary.Proofs.Cli.MainBridge5.pksmParse_bounds splicedPksmWeak_eq
  have hcap := splicedPksmWeak_meta.2.2
  simp only [List.length_cons] at hcap
  have hcap_v : stdinCapBytes = 1048576 := rfl
  have htr_inv : ∀ selfS tr, recvWeakStateOps.trExtract oldSd selfS = .ok tr →
      LibsignalBinary.Proofs.Cli.MainBridge3.RcsSeedInv tr.ratchet.receiverChains ∧
      LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight.TopStateTight
        realCrypto.F realPqxdhPrims.K tr.pqrState := fun selfS tr htr => by
    obtain ⟨_, hpqr_tr, hrcs_tr, _⟩ := hlaws.trExtract_ok x g selfS tr (hsd ▸ htr)
    exact ⟨⟨hrcs_tr ▸ hsess ▸ inv.receiverChains_len, fun rc_c hrc_c => by
        rw [hrcs_tr, ← hsess] at hrc_c
        exact ⟨(inv.receiverChains_inv rc_c hrc_c).2.2.1,
          (inv.receiverChains_inv rc_c hrc_c).2.2.2⟩⟩,
      hpqr_tr ▸ hsess ▸
        LibsignalBinary.Proofs.Cli.MainBridge2.reachPqFor_topStateTight hR⟩
  refine ⟨⟨by have := hp_old.1; omega,
    by have := hp_old.2.1; omega, by decide,
    LibsignalBinary.Proofs.Cli.MainBridge2.serviceIdParse_validCliName
      (LibsignalBinary.Proofs.Cli.MainBridge2.validCliAddress_of_pair hpair .A),
    LibsignalBinary.Proofs.Cli.MainBridge2.serviceIdParse_validCliName
      (LibsignalBinary.Proofs.Cli.MainBridge2.validCliAddress_of_pair hpair .B),
    by omega, by omega,
    by omega, by unfold MAX_MALLOC_REQ; omega, fun selfS tr htr => ?_⟩,
    fun pt oldSd' hev =>
      LibsignalBinary.Proofs.Cli.MainBridge3.sessionDataBounded_of_parts
        (LibsignalBinary.Proofs.Cli.MainBridge3.sessionDataParts_hsTryDecrypt hp_old
          htr_inv (fun tr' => applyTrProto_trSessionAfter_ws tr' oldSd) rfl hev rfl)⟩
  obtain ⟨_, hpqr_tr, hrcs_tr, hmfj⟩ := hlaws.trExtract_ok x g selfS tr (hsd ▸ htr)
  have hok_tr := LibsignalBinary.Proofs.Cli.MainBridge3.chainsOk_of_rcsSeedInv
    (htr_inv selfS tr htr).1
  have hlen5 : tr.ratchet.receiverChains.length ≤ 5 :=
    hrcs_tr ▸ hsess ▸ inv.receiverChains_len
  have hcmk_tr := ws_oldCmkDom_of_check (by rw [trExtract_rcs_eq htr]; exact hcmk)
  refine ⟨⟨g.session.receiverChains, by rw [hsd]; rfl⟩, hok_tr,
    fun hself => hmfj (by
      rw [hself]
      unfold LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalIsSelfSend
      cases LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey oldSd.localIdentityPublic
      · rfl
      · split_ifs
        · rfl
        · cases LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey oldSd.remoteIdentityPublic
          · rfl
          · exact LibsignalBinary.Proofs.Cli.MainBridge2.isSameAccountBool_validPair hpair .B _ _),
    fun rs1 ck hs =>
      (LibsignalBinary.Proofs.Cli.MainBridge3.chainsOk_of_hsEvalDhRatchetStep
        hok_tr hs rfl).2,
    by have h286 : g.session.pqRatchetState.length ≤ 286196 := hb.2.2.2.1
       rw [hpqr_tr]; omega,
    (htr_inv selfS tr htr).2, by omega,
    fun rc_c hrc_c mkg hmkg => by
      rw [hrcs_tr, ← hsess] at hrc_c
      have := (inv.receiverChains_inv rc_c hrc_c).2.2.2 mkg hmkg; omega,
    fun hnone => absurd hnone hcmk_tr.2.1,
    Or.inr (spqrRecvNoHdrDom_of_bobSd hspqr selfS tr htr),
    trivial, trivial, trivial,
    hcmk_tr.1, fun hnone => absurd hnone hcmk_tr.2.1⟩

private theorem cliRun_recv_3 (hops : CliHrmModelOps)
    (entries : FsPath → Option FsEntry)
    (rName lName : List (BitVec 8)) (rDev lDev : BitVec 8)
    (body tape : List (BitVec 8))
    (hres : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress?
      entries [] = some (lName, lDev)) :
    cliRunDom hops entries (.recv rName rDev) {} (3#8 :: body) tape =
      (LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.DirValidRead entries [] []
        LibsignalBinary.Proofs.Cli.MainRunDefs.addressFileBytes ∧
        ∀ pm, CryptoVerification.SignalSession.Cli.RunProofs.Pksm.pksmParse
            body = some pm →
          hops.decPrekeyDom entries pm rName rDev lName lDev
            [] [] [] [] [] [] [] tape) ∧
    cliRunEval hops entries (.recv rName rDev) {} (3#8 :: body) tape =
      (match CryptoVerification.SignalSession.Cli.RunProofs.Pksm.pksmParse
          body with
       | none => .err
       | some pm =>
         match hops.decPrekeyEval entries pm rName rDev lName lDev
             [] [] [] [] [] [] [] tape with
         | .panic => .panic | .err => .err
         | .ok (pt, c1, c2, c3, c4, c5, c6) =>
           .ok ({ identityOwn := c1, identityPeers := c2, kyberOneTime := c3,
                  kyberLastResort := c4, oneTime := c5, sessions := c6 }, pt)) := by
  unfold cliRunDom cliRunEval; rw [hres]; exact ⟨rfl, rfl⟩

/-- `Historical/WeakState`: certifies `cliExecPre` and that the mutant accepts
`splicedMsgWeak` (`exit 0`) on `bobStSkipped` via old-session fallback. -/
theorem ws_prekey_bridge :
    let inp := pqRecvInputs realPEParams bobStSkipped
      (wirePrekey :: splicedMsgWeak.bytes) recvCoinsWeak
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := wsPrekeyOnlyHrmOps recvWeakStateOps recvMutStoresSpqrOps
      (wsDecPrekeyDom realCrypto.F realPqxdhPrims.K recvWeakStateOps
        recvMutStoresSpqrOps)
      (wsDecPrekeyEval realCrypto.F realPqxdhPrims.K recvWeakStateOps
        recvMutStoresSpqrOps)
      (hrmStackMax recvWeakStateOps recvMutStoresSpqrOps)
    cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
      fs0.entries (keyToBytes32 recvCoinsWeak)
      (wirePrekey :: splicedMsgWeak.bytes) ∧
    ∃ out fs,
      cliExecEval (cliRunEval hops) (.recv (partyAddress .A)) fs0
        (keyToBytes32 recvCoinsWeak) (wirePrekey :: splicedMsgWeak.bytes) =
        .exited 0 out fs := by
  intro inp fs0 hops
  have hpair := validAddressPair_partyAddress
  have hdom' := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr
    bobStSkipped_inSpecDomain
  have hinp_eq : inp = pqRecvInputsFor realPEParams (partyAddress .A)
      (partyAddress .B) bobStSkipped (wirePrekey :: splicedMsgWeak.bytes)
      recvCoinsWeak :=
    (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvInputsFor_partyAddress
      realPEParams bobStSkipped (wirePrekey :: splicedMsgWeak.bytes)
      recvCoinsWeak).symm
  have hlaws := LibsignalBinary.Proofs.Cli.LinkPureLaws.cliProtocolFullLawsFor_holds
  obtain ⟨hmv4, hreg_eq, hopk_eq, hspk_eq, hkyb_eq, hbk_eq, hik_eq, _⟩ :=
    pkToE?_inv splicedPksmWeak_meta.1
  obtain ⟨hpm_ser, _, _, _, _, _, _, _⟩ :=
    LibsignalBinary.Proofs.Cli.MainBridge5.pksmParse_bounds splicedPksmWeak_eq
  obtain ⟨bobSd0, bobSd, hbob_sd0, hmk_bobSd, hbob_parts, hlik, hrik, hspqr_b,
      hbob_fast⟩ := ws_bobSd_cleanAccept
  have hpq_bnd : 1 ≤ bobSd.pqRatchetState.length ∧
      bobSd.pqRatchetState.length ≤ 262144 := by
    have hb := ws_bobSd_pqLen_bool
    rw [hbob_fast] at hb; exact of_decide_eq_true hb
  have hfresh : Bug33FreshBobSd bobSd splicedPksmWeak.message.messageVersion := by
    rw [splicedPksmWeak_meta.2.1]
    exact bug33FreshBobSd_of_bobEval hbob_sd0 hmk_bobSd hbob_parts.1 hpq_bnd
  have hmac_fail : ∀ rDev32 lDev32,
      rDev32.truncate 8 = aliceAddrDev → lDev32.truncate 8 = bobAddrDev →
      TryDecryptMacFailPath realCrypto.F realPqxdhPrims.K recvWeakStateOps bobSd
        splicedPksmWeak.message .preKey aliceAddrName rDev32 bobAddrName lDev32
        (keyToBytes32 recvCoinsWeak) := by
    have hb := ws_bobSd_macFail_bool; rw [hbob_fast] at hb
    exact ws_macFailPath_of_bool hlik hrik hspqr_b hb
  have htry1_bnd := ws_bobSd_tryDecryptBounded hbob_parts.1 hbob_parts.2.1
    hbob_parts.2.2.2 hspqr_b
  obtain ⟨harch_old, hdec_p, hdec_s⟩ :=
    ws_archiveBounded_and_decode_le recvWeakStateOps ws_oldSd_archive_bool
  obtain ⟨pt, oldSd', htry2_ok⟩ := ws_oldSd_tryDecrypt_ok
  have htry2_all := fun tp' => ws_oldSd_tryDecryptBounded bobStSkipped
    bobSkippedTriple.1 bobSkippedTriple.2.1 bobSkippedSd0 rfl rfl rfl
    bobStSkipped_inSpecDomain ws_oldSd_spqr_bool ws_oldSd_cmk_bool tp'
  have holdSd'_bnd := (htry2_all []).2 pt oldSd' (htry2_ok [])
  have hbobSd_bnd := LibsignalBinary.Proofs.Cli.MainBridge3.sessionDataBounded_of_parts
    hbob_parts.1
  have hprev_after_eq :
      recvWeakStateOps.promoteOld
        [LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeSessionStructure bobSkippedSd0]
        (some bobSd) 0 =
      [LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeSessionStructure
        (clearPending bobSd)] := rfl
  have hprev_len_le :
      (LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeSessionStructure
        (clearPending bobSd)).length ≤ 2097152 := by
    have hb := ws_bobSd_encLen_bool
    rw [hbob_fast] at hb; exact of_decide_eq_true hb
  have hser_bnd : recvMutStoresSpqrOps.sessSerBounded
      (recvWeakStateOps.promoteOld
        [LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeSessionStructure bobSkippedSd0]
        (some bobSd) 0)
      (some oldSd') := by
    rw [hprev_after_eq]
    exact hlaws.sessSerBounded_of_bounded _ oldSd' (Nat.le_refl 1)
      (fun v hv => by rw [List.mem_singleton] at hv; subst hv; exact hprev_len_le)
      holdSd'_bnd
  set prevAfter := recvWeakStateOps.promoteOld
    [LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeSessionStructure bobSkippedSd0]
    (some bobSd) 0
  set serBs := LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeRecordStructure
    prevAfter (some oldSd')
  have hser_eq : recvMutStoresSpqrOps.sessEnc prevAfter (some oldSd') = some serBs := rfl
  have hser_le : serBs.length ≤ FS_SAFE_MAX_FILESIZE :=
    Nat.le_trans hser_bnd.2.2.2.1 (by
      unfold LibsignalBinary.Proofs.Protocol.SessionRecord1.FILE_CAP
        FS_SAFE_MAX_FILESIZE
      decide)
  have hst_ev := LibsignalBinary.Proofs.Cli.MainBridge5.storesEval_pqInputsFor
    hpair hdom' (cmd := .recv (partyAddress .A))
    (coins := keyToBytes32 recvCoinsWeak)
    (stdin := wirePrekey :: splicedMsgWeak.bytes) nil_dirs_bundle bundleFlat_nil
  have hdvr := LibsignalBinary.Proofs.Cli.MainBridge3.dirValidRead_pqInputsFor
    (W := realPEParams) (aA := partyAddress .A) (aB := partyAddress .B)
    (st := bobStSkipped) (cmd := .recv (partyAddress .A))
    (coins := keyToBytes32 recvCoinsWeak)
    (stdin := wirePrekey :: splicedMsgWeak.bytes) hpair nil_dirs_bundle bundleFlat_nil
  have hspk_b := LibsignalBinary.Proofs.Cli.MainBridge3.spkFileBounded_pqInputsFor
    hpair hdom' (cmd := .recv (partyAddress .A))
    (coins := keyToBytes32 recvCoinsWeak)
    (stdin := wirePrekey :: splicedMsgWeak.bytes) nil_dirs_bundle bundleFlat_nil
  have hload := LibsignalBinary.Proofs.Cli.MainBridge5.evalLoadSession_pqInputsFor
    hlaws hpair hdom' (cmd := .recv (partyAddress .A))
    (coins := keyToBytes32 recvCoinsWeak)
    (stdin := wirePrekey :: splicedMsgWeak.bytes) nil_dirs_bundle bundleFlat_nil
  have hload_some : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
      recvMutStoresSpqrOps.sessDec fs0.entries [] aliceAddrName aliceAddrDev =
      some (some ([], some bobSkippedSd0)) := by
    have hsd : recvMutStoresSpqrOps.sessDec = cliStoresSpqrOps.sessDec := rfl
    rw [hsd]
    have h1 : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
        cliStoresSpqrOps.sessDec fs0.entries []
        (bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B)
          bobStSkipped.party.other).name)
        (BitVec.ofNat 8 (addrOfParty (partyAddress .A) (partyAddress .B)
          bobStSkipped.party.other).device) =
        some (Option.map
          (fun p => ([], some (ProtoSessionData.ofSession
            (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf p.1 p.2))))
          bobStSkipped.session) := by
      dsimp only [fs0]; rw [hinp_eq]; exact hload
    have hss : bobStSkipped.session =
        some (bobSkippedTriple.1, bobSkippedTriple.2.1) := rfl
    have hnm : bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B)
        bobStSkipped.party.other).name = aliceAddrName := rfl
    have hdv : BitVec.ofNat 8 (addrOfParty (partyAddress .A) (partyAddress .B)
        bobStSkipped.party.other).device = aliceAddrDev := rfl
    have hbob : ProtoSessionData.ofSession
        (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf bobSkippedTriple.1
          bobSkippedTriple.2.1) = bobSkippedSd0 := rfl
    rw [hss, hnm, hdv] at h1; dsimp only [Option.map] at h1; rw [hbob] at h1
    exact h1
  have hfs_idKp : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetIdentityKeyPair
      fs0.entries [] = some (bobIk0, bobIdSk0) := by
    dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
    have h1 := hst_ev.2.1
    change LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetIdentityKeyPair _ [] =
      some (⟨(CryptoVerification.E2E.keyPairOf realCrypto Witnesses.bobIdPriv).publicKey⟩,
        (CryptoVerification.E2E.keyPairOf realCrypto Witnesses.bobIdPriv).privateKey) at h1
    rw [RecvMutPure.keyPairOf_bobIdPriv] at h1; exact h1
  have hfs_reg : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetLocalRegId
      fs0.entries [] = some 2222#32 := by
    dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; exact hst_ev.2.2.1
  have hfs_peer : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalPeerIdentity
      fs0.entries [] aliceAddrName = some (some aliceIk0) := by
    have hp1 : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalPeerIdentity
        fs0.entries []
        (bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B)
          bobStSkipped.party.other).name) = some bobStSkipped.peerId := by
      dsimp only [fs0]; rw [hinp_eq]; exact hst_ev.2.2.2.1
    have hnm : bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B)
        bobStSkipped.party.other).name = aliceAddrName := rfl
    have hpid : bobStSkipped.peerId = some aliceIk0 := rfl
    rw [hnm, hpid] at hp1; exact hp1
  have hfs_spk : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetSignedPreKey
      fs0.entries [] 7#32 =
      some ⟨7#32, CryptoVerification.E2E.djbKey
        (CryptoVerification.E2E.keyPairOf realCrypto spk7Priv).publicKey.bytes,
        spk7Priv.toList, spk7Sig.toList, 0#64⟩ := by
    dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
    simpa [addrOfParty, bobStSkipped,
      show realPEParams.C = realCrypto from rfl] using hst_ev.2.2.2.2.1 7#32
  have hfs_kpk : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetKyberPreKey
      fs0.entries [] [] 9#32 =
      some ⟨9#32, CryptoVerification.E2E.kyberKey kpk9.pub,
        0x08#8 :: kpk9.sec.toList, kpk9.sig.toList, kpk9.timestamp⟩ := by
    dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
    simpa [addrOfParty, bobStSkipped] using hst_ev.2.2.2.2.2.2 9#32
  set klrBytesNew : List (BitVec 8) :=
    CryptoVerification.SignalSession.baseKeysBytes [(7#32, baseKey1)] ++
    (Arm64.leBytes32 7#32 ++ splicedPksmWeak.baseKey.serialize)
  have hk_mark : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalMarkKyberUsed
      fs0.entries [] [] 9#32 7#32 splicedPksmWeak.baseKey =
      (true, [], [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes 9 ++
        LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.baseKeysSuffixBytes,
        klrBytesNew)]) := by
    unfold LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalMarkKyberUsed
    have hd_all := LibsignalBinary.Proofs.Cli.MainBridge3.dirGetOpt_pqInputsFor
      (W := realPEParams) (aA := partyAddress .A) (aB := partyAddress .B)
      (st := bobStSkipped) (cmd := .recv (partyAddress .A))
      (coins := keyToBytes32 recvCoinsWeak)
      (stdin := wirePrekey :: splicedMsgWeak.bytes) hpair hdom'
      nil_dirs_bundle bundleFlat_nil
    have hkot_fs : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt
        fs0.entries LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.oneTimeKyberDirBytes
        [] (LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes 9) = some [] := by
      dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
      change LibsignalBinary.Proofs.Cli.StoresDefs.dirGetOpt _
        LibsignalBinary.Proofs.Cli.StoresDefs.oneTimeKyberDirBytes [] _ = some []
      simpa [addrOfParty, bobStSkipped] using hd_all.2.2.2.2.2.2.2.1 9#32
    have hklr_fs : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt
        fs0.entries LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.lastResortKyberDirBytes
        [] (LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes 9 ++
          LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.baseKeysSuffixBytes) =
        some (CryptoVerification.SignalSession.baseKeysBytes [(7#32, baseKey1)]) := by
      dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
      change LibsignalBinary.Proofs.Cli.StoresDefs.dirGetOpt _
        LibsignalBinary.Proofs.Cli.StoresDefs.lastResortKyberDirBytes []
        (_ ++ LibsignalBinary.Proofs.Cli.StoresDefs.baseKeysSuffixBytes) =
        some (CryptoVerification.SignalSession.baseKeysBytes [(7#32, baseKey1)])
      have hraw := hd_all.2.2.2.2.2.2.2.2.2 9#32
      have hcap37 : 37 ≤ CryptoVerification.SignalSession.fileCapBytes := by decide
      simpa [addrOfParty, bobStSkipped, hcap37] using hraw
    rw [show (9#32 : BitVec 32).toNat = 9 from rfl]
    dsimp only; rw [hkot_fs, hklr_fs]
    have hlen37 : ((CryptoVerification.SignalSession.baseKeysBytes
        [(7#32, baseKey1)]).length % 37 != 0) = false := by decide
    have hhas : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.hasChunk37
        (CryptoVerification.SignalSession.baseKeysBytes [(7#32, baseKey1)])
        (Arm64.leBytes32 7#32 ++ splicedPksmWeak.baseKey.serialize) = false := by
      rw [hbk_eq]; decide +kernel
    simp only [hlen37, hhas, Bool.false_eq_true, ↓reduceIte,
      LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirUpsert, klrBytesNew]
  have hself_f : LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool
      bobIk0 bobAddrName aliceIk0 aliceAddrName = false :=
    LibsignalBinary.Proofs.Cli.MainBridge2.isSameAccountBool_validPair
      hpair .B bobIk0 aliceIk0
  have hbob_eval_ok : recvWeakStateOps.bobEval bobIk0 bobIdSk0 bobSpkKp0
      splicedPksmWeak.identityKey splicedPksmWeak.baseKey kpk9.pub.toList
      kpk9.sec.toList (8#8 :: splicedMsgWeak.kyberCt.toList) none
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool
        bobIk0 bobAddrName splicedPksmWeak.identityKey aliceAddrName) bobSpkKp0 =
      .ok bobSd0 := by
    rw [hik_eq, hbk_eq]
    change recvWeakStateOps.bobEval bobIk0 bobIdSk0 bobSpkKp0 aliceIk0
      ⟨baseKeyWeak⟩ kpk9.pub.toList kpk9.sec.toList
      (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt2)
      none
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool
        bobIk0 bobAddrName aliceIk0 aliceAddrName) bobSpkKp0 = .ok bobSd0
    rw [hself_f]; exact hbob_sd0
  have harch_old_bnd : recvWeakStateOps.archiveCurrBounded (some bobSkippedSd0) := by
    have h1 := LibsignalBinary.Proofs.Cli.MainBridge3.sessionDataBounded_of_parts
      (by
        obtain ⟨⟨g0, hR, _, hsess⟩, _, _⟩ := hdom'.1 bobSkippedTriple.1 bobSkippedTriple.2.1 rfl
        exact LibsignalBinary.Proofs.Cli.MainBridge3.sessionDataParts_reachPqFor hR hsess)
    exact hlaws.archiveCurrBounded_of_bounded bobSkippedSd0 h1
  have harch_bob_bnd : recvWeakStateOps.archiveCurrBounded (some bobSd) :=
    hlaws.archiveCurrBounded_of_bounded bobSd hbobSd_bnd
  have hprom_prev_old : recvWeakStateOps.promotePrev [] (some bobSkippedSd0) =
      [LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeSessionStructure bobSkippedSd0] := by
    have hclear : clearPending bobSkippedSd0 = bobSkippedSd0 := by
      cases hsd : bobSkippedSd0 with
      | mk _ _ _ _ _ _ _ ppk pkp _ _ _ _ =>
        have ⟨h1, h2⟩ : ppk = none ∧ pkp = none := by
          have := ws_oldSd_ids_ok.2.2.2; rw [hsd] at this; exact this
        subst h1; subst h2; rfl
    change LibsignalBinary.Proofs.Protocol.SessionRecord1.promotePrev [] (some bobSkippedSd0) = _
    unfold LibsignalBinary.Proofs.Protocol.SessionRecord1.promotePrev
    dsimp only; rw [hclear]; rfl
  have hmk_eq : ({ bobSd0 with
      remoteRegistrationId := splicedPksmWeak.registrationId
      localRegistrationId := 2222#32 } : ProtoSessionData) = bobSd := by
    rw [hreg_eq]; exact hmk_bobSd
  have hpm_fn : recvWeakStateOps.promoteMatch =
      LibsignalBinary.Proofs.Protocol.SessionRecord1.promoteMatch := rfl
  have hprom_match : recvWeakStateOps.promoteMatch [] (some bobSkippedSd0)
      splicedPksmWeak.messageVersion.toNat splicedPksmWeak.baseKey.serialize =
      some (false, [], some bobSkippedSd0) := by
    rw [hpm_fn, hmv4]; exact wsPromoteMatch_eq
  have hdom_ws : wsDecPrekeyDom realCrypto.F realPqxdhPrims.K recvWeakStateOps
      recvMutStoresSpqrOps fs0.entries splicedPksmWeak aliceAddrName aliceAddrDev
      bobAddrName bobAddrDev [] [] [] [] [] [] [] (keyToBytes32 recvCoinsWeak) := by
    have hds_sess : ∀ bs, LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt
        fs0.entries LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.sessionsDirBytes
        [] (LibsignalBinary.Proofs.Cli.ExtDepsTypes.addressTextBytes
          aliceAddrName aliceAddrDev) = some bs → bs ≠ [] →
        recvMutStoresSpqrOps.sessDeserBounded bs := by
      intro bs hg hne
      dsimp only [fs0] at hg; rw [hinp_eq] at hg; unfold pqRecvInputsFor at hg
      exact LibsignalBinary.Proofs.Cli.MainBridge8.sessDeserBounded_pqInputsFor
        hlaws hpair hdom' (cmd := .recv (partyAddress .A))
        (coins := keyToBytes32 recvCoinsWeak)
        (stdin := wirePrekey :: splicedMsgWeak.bytes) nil_dirs_bundle
        bundleFlat_nil hg hne
    refine ⟨by decide, by rw [hpm_ser]; omega, by decide, by decide, by decide, by decide,
      by dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
         exact LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirValidRead_nil _ _ _ ▸
           hdvr.2.2.2.2.1 (partyAddress .A)
             (LibsignalBinary.Proofs.Cli.MainBridge2.validCliAddress_of_pair hpair .A) [] nofun,
      hds_sess, bobSkippedSd0, hload_some,
      by dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
         exact LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirValidRead_nil _ _ _ ▸
           hdvr.2.2.2.1 (partyAddress .A)
             (LibsignalBinary.Proofs.Cli.MainBridge2.validCliAddress_of_pair hpair .A) [] nofun,
      ⟨some aliceIk0, hfs_peer, by rw [hik_eq]; decide⟩,
      hlaws.promoteMatchingBounded_nil (some bobSkippedSd0) harch_old_bnd,
      hprom_match,
      by rw [hmv4]; decide,
      ⟨9#32, 8#8 :: splicedMsgWeak.kyberCt.toList⟩,
      ⟨7#32, CryptoVerification.E2E.djbKey
        (CryptoVerification.E2E.keyPairOf realCrypto spk7Priv).publicKey.bytes,
        spk7Priv.toList, spk7Sig.toList, 0#64⟩,
      bobSpkKp0,
      ⟨9#32, CryptoVerification.E2E.kyberKey kpk9.pub,
        0x08#8 :: kpk9.sec.toList, kpk9.sig.toList, kpk9.timestamp⟩,
      kpk9.pub.toList, kpk9.sec.toList,
      bobIk0, bobIdSk0, bobSd0, 2222#32, pt, oldSd', [],
      [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes 9 ++
        LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.baseKeysSuffixBytes,
        klrBytesNew)], serBs,
      hkyb_eq, hopk_eq,
      by dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; rw [hspk_eq]
         exact LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirValidRead_nil _ _ _ ▸
           hdvr.2.2.2.2.2.1 7#32 [] nofun,
      by dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; rw [hspk_eq]
         exact (LibsignalBinary.Proofs.Cli.MainBridge5.ext_spkFileBounded_nil _ _ _).mpr
           (hspk_b.1 7#32),
      by rw [hspk_eq]; exact hfs_spk,
      by rw [curveKeyPairDecode_keyPairOf, RecvMutPure.keyPairOf_spk7Priv],
      by dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
         exact LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirValidRead_nil _ _ _ ▸
           hdvr.2.2.2.2.2.2.2.1 9#32 [] nofun,
      by dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
         exact LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirValidRead_nil _ _ _ ▸
           hdvr.2.2.2.2.2.2.2.2.1 9#32 [] nofun,
      by dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
         exact (LibsignalBinary.Proofs.Cli.MainBridge5.ext_spkFileBounded_nil _ _ _).mpr
           (hspk_b.2.1 9#32 [] nofun),
      by dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
         exact (LibsignalBinary.Proofs.Cli.MainBridge5.ext_spkFileBounded_nil _ _ _).mpr
           (hspk_b.2.2 9#32 [] rfl),
      hfs_kpk, kemKeyPairOpt_kyberKey _ _,
      by dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
         exact LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirValidRead_nil _ _ _ ▸
           hdvr.2.1 [] nofun,
      hfs_idKp, kyber1024DecapsTerminates_compSk, trivial, hbob_eval_ok,
      harch_old_bnd, hprom_prev_old,
      by dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
         exact LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirValidRead_nil _ _ _ ▸
           hdvr.2.2.1 [] nofun,
      hfs_reg,
      by rw [hmk_eq]; exact hfresh,
      ws_oldSd_ids_ok.2.2.1, by rw [splicedPksmWeak_meta.2.1]; decide,
      harch_old, hdec_p, hdec_s,
      by rw [hmk_eq]; exact htry1_bnd,
      by intro rD lD hr hl; rw [hmk_eq]; exact hmac_fail rD lD hr hl,
      fun tp' => (htry2_all tp').1,
      fun _ => trivial,
      htry2_ok,
      by rw [hmk_eq]; exact harch_bob_bnd,
      by rw [hmk_eq]; change 1 ≤ prevAfter.length; rw [hprev_after_eq]; exact Nat.le_refl 1,
      by dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
         exact LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirValidRead_nil _ _ _ ▸
           hdvr.2.2.2.2.2.2.2.2.2 9#32 [] nofun,
      by rw [hspk_eq]; exact hk_mark,
      by rw [hmk_eq]; exact hser_bnd,
      by rw [hmk_eq]; exact hser_eq⟩
  have heval_ws : wsDecPrekeyEval realCrypto.F realPqxdhPrims.K recvWeakStateOps
      recvMutStoresSpqrOps fs0.entries splicedPksmWeak aliceAddrName aliceAddrDev
      bobAddrName bobAddrDev [] [] [] [] [] [] [] (keyToBytes32 recvCoinsWeak) =
      .ok (pt, [], [(aliceAddrName, aliceIk0.publicKey.serialize)], [],
        [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes 9 ++
          LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.baseKeysSuffixBytes,
          klrBytesNew)], [],
        [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.addressTextBytes
          aliceAddrName aliceAddrDev, serBs)]) := by
    unfold wsDecPrekeyEval
    rw [hload_some, hkyb_eq, hopk_eq, show splicedMsgWeak.opkId = none from rfl]; dsimp only
    rw [hspk_eq, show splicedMsgWeak.spkId = 7#32 from rfl, hfs_spk]; dsimp only
    rw [curveKeyPairDecode_keyPairOf, RecvMutPure.keyPairOf_spk7Priv]; dsimp only
    rw [show splicedMsgWeak.kpkId = 9#32 from rfl, hfs_kpk]; dsimp only
    rw [kemKeyPairOpt_kyberKey]; dsimp only
    rw [hfs_idKp]; dsimp only
    rw [hbob_eval_ok]; dsimp only
    rw [hfs_reg, hreg_eq]; dsimp only
    rw [htry2_ok []]; dsimp only
    rw [hk_mark]; simp only [↓reduceIte]
    change (match recvMutStoresSpqrOps.sessEnc
        (recvWeakStateOps.promoteOld
          [LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeSessionStructure bobSkippedSd0]
          (some (mkBobSd bobSd0)) 0) (some oldSd') with
      | some bs =>
        HrmEval.ok (pt, [],
          LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirUpsert [] aliceAddrName
            splicedPksmWeak.identityKey.publicKey.serialize,
          [], [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes 9 ++
            LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.baseKeysSuffixBytes,
            klrBytesNew)], [],
          LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirUpsert []
            (LibsignalBinary.Proofs.Cli.ExtDepsTypes.addressTextBytes
              aliceAddrName aliceAddrDev) bs)
      | none => HrmEval.err) = _
    rw [hmk_bobSd, hser_eq, hik_eq]; rfl
  let stStores : LibsignalBinary.Proofs.Cli.ExtDepsTypes.StoresState :=
    { identityOwn := [], signed := [], kyberOneTime := [], oneTime := [], pubDir := [],
      identityPeers := [(aliceAddrName, aliceIk0.publicKey.serialize)],
      kyberLastResort := [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes 9 ++
        LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.baseKeysSuffixBytes,
        klrBytesNew)],
      sessions := [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.addressTextBytes
        aliceAddrName aliceAddrDev, serBs)] }
  have hflat : LibsignalBinary.Proofs.Cli.MainBridge1.FlatTwoTierFiles
      (cliProcessInputs inp).files := by
    rw [hinp_eq]; unfold pqRecvInputsFor
    exact LibsignalBinary.Proofs.Cli.MainBridge2.flatTwoTierFiles_pqInputsFor
      realPEParams hpair bobStSkipped (.recv (partyAddress .A)) bundleFlat_nil
      (keyToBytes32 recvCoinsWeak) (wirePrekey :: splicedMsgWeak.bytes)
  have hklr_len : klrBytesNew.length ≤ FS_SAFE_MAX_FILESIZE := by
    have h1 : klrBytesNew.length = 74 := by
      dsimp only [klrBytesNew]; rw [hbk_eq]; decide
    unfold FS_SAFE_MAX_FILESIZE; omega
  have hst_bnd : LibsignalBinary.Proofs.Cli.MainBridge1.StoresCommitBounded stStores := by
    refine ⟨rfl, rfl, rfl,
      by simp [stStores, LibsignalBinary.Proofs.Cli.MainExecDefs.totalStoresEntries],
      fun kv hkv => ?_, nofun, fun kv hkv => ?_, nofun, fun kv hkv => ?_⟩
    · simp only [stStores, List.mem_singleton] at hkv; subst hkv
      exact ⟨LibsignalBinary.Proofs.Cli.MainBridge2.validStoreKey_validCliName
          (LibsignalBinary.Proofs.Cli.MainBridge2.validCliAddress_of_pair hpair .A),
        by simp [CryptoGames.LibsignalSession.PublicKey.serialize, FS_SAFE_MAX_FILESIZE]⟩
    · simp only [stStores, List.mem_singleton] at hkv; subst hkv
      exact ⟨LibsignalBinary.Proofs.Cli.MainBridge2.validStoreKey_baseKeys_u32 9#32, hklr_len⟩
    · simp only [stStores, List.mem_singleton] at hkv; subst hkv
      exact ⟨LibsignalBinary.Proofs.Cli.MainBridge2.validStoreKey_validCliAddr
          (LibsignalBinary.Proofs.Cli.MainBridge2.validCliAddress_of_pair hpair .A), hser_le⟩
  obtain ⟨hcv, _, _⟩ := LibsignalBinary.Proofs.Cli.MainBridge1.commitStoresValid_and_fsView
    (extraDirs := []) (by rw [hinp_eq]; rfl) nofun hflat hst_bnd
  obtain ⟨hdom3, hev3⟩ := cliRun_recv_3 hops fs0.entries
    (bytesOfString (partyAddress .A).name)
    (bytesOfString (partyAddress .B).name)
    (BitVec.ofNat 8 (partyAddress .A).device)
    (BitVec.ofNat 8 (partyAddress .B).device)
    splicedMsgWeak.bytes (keyToBytes32 recvCoinsWeak)
    (by dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; exact hst_ev.1)
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run (rd := cliRunDom hops)
    (re := cliRunEval hops) (.recv (partyAddress .A)) (partyAddress .A) fs0
    (keyToBytes32 recvCoinsWeak) (wirePrekey :: splicedMsgWeak.bytes)
    (LibsignalBinary.Proofs.Cli.MainBridge2.validCliAddress_of_pair hpair .A)
    rfl (by decide)
    (by
      dsimp only [LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap]
      exact decide_eq_true splicedPksmWeak_meta.2.2)
    (by simp [LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend])
    (by
      dsimp only [LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
        LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput, wirePrekey]
      rw [hdom3, splicedPksmWeak_eq]
      refine ⟨by dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
                 exact hdvr.1 [] nofun,
              fun pm' hpm' => Option.some.inj hpm' ▸ hdom_ws⟩)
    (by
      intro st' out' hok
      dsimp only [LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
        LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput, wirePrekey] at hok
      rw [hev3, splicedPksmWeak_eq] at hok
      change (match wsDecPrekeyEval realCrypto.F realPqxdhPrims.K recvWeakStateOps
          recvMutStoresSpqrOps fs0.entries splicedPksmWeak aliceAddrName aliceAddrDev
          bobAddrName bobAddrDev [] [] [] [] [] [] [] (keyToBytes32 recvCoinsWeak) with
        | .panic => HrmEval.panic | .err => .err
        | .ok (pt', c1, c2, c3, c4, c5, c6) =>
          HrmEval.ok ({ identityOwn := c1, identityPeers := c2, kyberOneTime := c3,
                        kyberLastResort := c4, oneTime := c5, sessions := c6 }, pt')) =
        HrmEval.ok (st', out') at hok
      rw [heval_ws] at hok
      injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
      exact hcv)
  refine ⟨hpre, pt, fsView { fs0 with entries :=
      LibsignalBinary.Proofs.Cli.MainExecDefs.commitStoresEntries fs0.entries stStores }, ?_⟩
  rw [hev]
  dsimp only [LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
    LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput, wirePrekey]
  rw [hev3, splicedPksmWeak_eq]
  dsimp only
  change (match (match wsDecPrekeyEval realCrypto.F realPqxdhPrims.K recvWeakStateOps
      recvMutStoresSpqrOps fs0.entries splicedPksmWeak aliceAddrName aliceAddrDev
      bobAddrName bobAddrDev [] [] [] [] [] [] [] (keyToBytes32 recvCoinsWeak) with
    | .panic => HrmEval.panic | .err => .err
    | .ok (pt', c1, c2, c3, c4, c5, c6) =>
      HrmEval.ok (({ identityOwn := c1, identityPeers := c2, kyberOneTime := c3,
                     kyberLastResort := c4, oneTime := c5, sessions := c6 } :
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.StoresState), pt')) with
    | .panic => Outcome.aborted | .err => Outcome.exited 1 [] (fsView fs0)
    | .ok (st', out) =>
      Outcome.exited 0 out
        (fsView
          { fs0 with
            entries :=
              LibsignalBinary.Proofs.Cli.MainExecDefs.commitStoresEntries fs0.entries st' })) = _
  rw [heval_ws]

end BugInjection.Proofs.Computational.Tier1a.WeakStateLeaf
