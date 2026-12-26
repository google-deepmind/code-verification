/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.InitApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17InitBob
import BugInjection.Proofs.Computational.SynPqxdh.SpqrRecvNoDecaps
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import LibsignalBinary.Proofs.Protocol.TripleRatchet4
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a
import LibsignalBinary.Proofs.SpqrV1.Top.StateSize
import LibsignalBinary.Proofs.SpqrV1Sync.InSyncCalib
import LibsignalBinary.Proofs.SpqrV1Sync.TopInSync
import LibsignalBinary.Proofs.SpqrV1Sync.Codec.PbState
import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx
import LibsignalBinary.Proofs.Spqr.ChainNew
import LibsignalBinary.Proofs.Spqr.ChainFromVn
import LibsignalBinary.Proofs.Spqr.ChainNewCore
import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon
import LibsignalBinary.Proofs.Spqr.StatesIntoPbBase
import LibsignalBinary.Proofs.Spqr.StatesRecvDefs
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase
import LibsignalBinary.Proofs.Spqr.TopApiDefs
import LibsignalBinary.Proofs.Spqr.TopApi
import LibsignalBinary.Proofs.Spqr.PoolAlloc1a
import LibsignalBinary.Proofs.Spqr.PoolAlloc2c
import LibsignalBinary.Proofs.Spqr.PoolAlloc4
import LibsignalBinary.Proofs.Spqr.PoolAlloc4b
import LibsignalBinary.Proofs.Spqr.PoolAlloc5a1
import LibsignalBinary.Proofs.Spqr.PoolAlloc5a
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt

/-!
# Excuse-Free Pooled `spqr::recv` on `Natural/Bug17` V0 Downgrade (`SynPqxdh.NaturalBug17SpqrRecv`)

Proves:
1. Pure SPQR evaluations on empty downgrade payload `msgBs = []`:
   - `natBug17_spqrRecv_v0Downgrade`: mutated Bob initial state (`minVersion = V0`) accepts `[]`
     and returns `.ok { state := [], key := none }`.
   - `clean_spqrRecv_empty_err`: clean Bob initial state (`minVersion = V1`) rejects `[]` with
     `.error (.err .minimumVersion)`.
2. `cli_spqr_recv_v0Downgrade_pool_of_nonProtocol`: excuse-free pooled `.gib2` `spqr::recv`
   contract restricted to `(natBug17SpqrInitB2A false (keyToBytes32 pqr0), [])`, using
   `spqr_decode_state_canonical_shared_sym_ok` directly on the canonical V0-minVersion state and
   discharging `states_recv_ok` vacuously (never entered on V0 downgrade) (`0-sorry`).
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17SpqrRecv

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac Entails GName Reaches SepPersistent SepProp StackBelow
  emp pers_dup ptsToU8 ptsToUninit pure_sepConj_elim_left pure_sepConj_intro_left
  regsOwn sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro sepExists_sepConj_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (Gib2IfacePred MallocngBlock MallocngHeapPAt MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator Chain Direction MlKem PqRatchetState PqRatchetStatePB States V1State
  Version VersionNegotiationPB chainFrom decodeState initInner libsignalChainParams
  msgPreamble pbToPqRatchetState recv spqrAuthApi spqrDeps spqrHkdfWith spqrPolyApi
  spqrV1Init stateVersion
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeState spqrDecodeState)
open CryptoVerification.SignalSession (
  Inputs Outcome OutcomeMatchesProcess realCrypto realPqxdhPrims
)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (DESER_WARMUP_PHYS)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (mallocngWithFrame)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn spqrDecodeStateSym spqrRecvSym
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrFullPlacement SpqrFullLoadedCtx SpqrExtRoCtx)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SpqrMaxLogOffCtx)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (RecvResultOwn spqrRecvSpec)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (
  SpqrTopApiDeps recvBranchCost recvPhysNeed recvSlotsNeed recvStackNeed
)
open LibsignalBinary.Proofs.Spqr.TopApi (spqr_recv_sym_ok)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1a (
  SPQR_RECV_POOL_PHYS SPQR_RECV_POOL_SLOTS SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS
  SpqrPoolEnv enter_spqrSharedPool exit_spqrSharedPool
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc4 (
  spqr_decode_state_canonical_shared_sym_ok
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc4b (
  PqStateCanonicalOk pqStatePoolPhys pqStatePoolSlots6400
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a1 (
  SpqrPoolExtDeps SpqrPooledSiblingDeps abiCallOk_frame_conseq
  mSharedOnce mSharedOnce_block mSharedOnce_heap mSharedOnce_heap_le_max
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a (mkSpqrTopApiDepsOnce)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliShaHwStorageInv cliMkMallocngGib2 cliMkMallocngGib2Raw
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (CliRuntimeFmtPlacement CliRuntimeFmtCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliStartupPlacement_of_full nonProtocol_to_spqrFull
  nonProtocol_to_spqrExtRo nonProtocol_to_wire cli_memset_of_nonProtocol
  cli_memmove_of_nonProtocol
)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17InitBob (
  natBug17SpqrParams natBug17SpqrInitB2A natBug17SpqrInitB2A_initialState_ok
)
open BugInjection.Proofs.Computational.SynPqxdh.SpqrRecvNoDecaps (
  poolEnv poolExtDepsNoDecaps poolSibDeps poolDeps_sn_le statesRecv_nonNoHdr_vacuous
)

/-! ## 1. Pure Structure, Canonical Decode, & V0-Downgrade Evaluation -/

/-- Initial Bob V1 state (`NoHeaderReceived`, epoch `1`, empty `receiving_hdr` decoder). -/
@[expose] def natBug17St0 (F : ShaCompress) (pqr0 : BitVec 256) :
    States spqrPolyApi (spqrAuthApi F) :=
  .noHeaderReceived
    { uc := { epoch := 1#64, auth := Authenticator.new F (keyToBytes32 pqr0) 1#64 }
      receiving_hdr := CryptoVerification.SpqrV1Sync.InSync.freshDec 96 }

/-- Mutated Bob `VersionNegotiationPB` (`minVersion = Version.v0 = 0#32`). -/
@[expose] def natBug17Vn0 (pqr0 : BitVec 256) : VersionNegotiationPB :=
  { authKey := keyToBytes32 pqr0
    direction := Direction.b2a.toI32
    minVersion := Version.v0.toI32
    chainParams := some (libsignalChainParams false).intoPb }

/-- Mutated Bob initial `PqRatchetStatePB V1State`. -/
@[expose] def natBug17TopPb (F : ShaCompress) (pqr0 : BitVec 256) : PqRatchetStatePB V1State :=
  { inner := some (natBug17St0 F pqr0).into_pb
    versionNegotiation := some (natBug17Vn0 pqr0)
    chain := none }

/-- Mutated Bob initial `PqRatchetState` (`pbToPqRatchetState`). -/
@[expose] def natBug17PqState (F : ShaCompress) (pqr0 : BitVec 256) : PqRatchetState :=
  pbToPqRatchetState (natBug17TopPb F pqr0)

private theorem init_b_eq_st0 (F : ShaCompress) (pqr0 : BitVec 256) :
    CryptoVerification.LibsignalSpqrV1.States.init_b spqrPolyApi (spqrAuthApi F)
      (keyToBytes32 pqr0) = .ok (natBug17St0 F pqr0) := by
  have hdec : ∀ n, n = 96 →
      spqrPolyApi.decoder_new n = .ok (.ok (CryptoVerification.SpqrV1Sync.InSync.freshDec 96)) := by
    rintro n rfl
    simp only [spqrPolyApi,
      CryptoVerification.SpqrV1Sync.InSync.decoderNew_eq 96 (by decide), Except.mapError]
  simp only [CryptoVerification.LibsignalSpqrV1.States.init_b,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.new, natBug17St0]
  rw [hdec]
  all_goals rfl

theorem natBug17SpqrInitB2A_eq_encodeState (pqr0 : BitVec 256) :
    natBug17SpqrInitB2A false (keyToBytes32 pqr0) =
      (spqrDeps realCrypto.F realPqxdhPrims.K).encodeState (natBug17TopPb realCrypto.F pqr0) := by
  have hok := natBug17SpqrInitB2A_initialState_ok false (keyToBytes32 pqr0)
  have hbytes : CryptoGames.HKDF.bytesToKey32 (keyToBytes32 pqr0) = pqr0 :=
    LibsignalBinary.Proofs.Protocol.TripleRatchet4.bytesToKey32_keyToBytes32 pqr0
  have hb := init_b_eq_st0 realCrypto.F pqr0
  simp only [CryptoVerification.LibsignalSpqrV1.initialState, natBug17SpqrParams,
    CryptoVerification.LibsignalSpqrV1.libsignalSpqrParams, hbytes,
    CryptoVerification.LibsignalSpqrV1.Direction.ofSpqrDirection,
    initInner, spqrDeps, hb, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofPanic] at hok
  exact (Except.ok.inj hok).symm

theorem natBug17SpqrInitB2A_eq_encodeRaw (pqr0 : BitVec 256) :
    natBug17SpqrInitB2A false (keyToBytes32 pqr0) =
      PqRatchetState.encodeRaw (natBug17PqState realCrypto.F pqr0) := by
  rw [natBug17SpqrInitB2A_eq_encodeState pqr0]; rfl

theorem natBug17SpqrInitB2A_length_le (pqr0 : BitVec 256) :
    (natBug17SpqrInitB2A false (keyToBytes32 pqr0)).length ≤ 2000 := by
  rw [natBug17SpqrInitB2A_eq_encodeState pqr0]
  have hlen := CryptoVerification.SpqrV1.Top.StateSize.encodeState_length_le_rawPqState
    (natBug17PqState realCrypto.F pqr0)
  have hinner := CryptoVerification.SpqrV1.Top.StateSize.initInner_spqrDeps_raw_le
    (F := realCrypto.F) (K := realPqxdhPrims.K) (v := .v1) (dir := .b2a)
    (authKey := keyToBytes32 pqr0) (inner? := some (natBug17St0 realCrypto.F pqr0).into_pb)
    (by
      dsimp only [initInner, spqrDeps]
      rw [init_b_eq_st0 realCrypto.F pqr0]; rfl)
  have hraw : CryptoVerification.SpqrV1.Top.StateSize.rawPqState
        (natBug17PqState realCrypto.F pqr0) =
      (keyToBytes32 pqr0).length + 0 +
      CryptoVerification.SpqrV1.Top.StateSize.optRaw
        CryptoVerification.SpqrV1.Top.StateSize.rawPqInner
        (some (PqRatchetState.Inner.v1 (natBug17St0 realCrypto.F pqr0).into_pb)) :=
    rfl
  have hk32 : (keyToBytes32 pqr0).length = 32 := by simp [keyToBytes32]
  simp only [Option.map] at hinner
  change (encodeState (natBug17PqState realCrypto.F pqr0)).length ≤ 2000
  omega

theorem natBug17_decodeState (pqr0 : BitVec 256) :
    decodeState (spqrDeps realCrypto.F realPqxdhPrims.K)
      (natBug17SpqrInitB2A false (keyToBytes32 pqr0)) =
      .ok (natBug17TopPb realCrypto.F pqr0) := by
  have hlen := natBug17SpqrInitB2A_length_le pqr0
  rw [natBug17SpqrInitB2A_eq_encodeState pqr0] at hlen ⊢
  exact CryptoVerification.SpqrV1Sync.Codec.decodeState_spqrDeps_encodeState
    realCrypto.F realPqxdhPrims.K (natBug17TopPb realCrypto.F pqr0) (by omega)

theorem natBug17_spqrDecodeState (pqr0 : BitVec 256) :
    spqrDecodeState (natBug17SpqrInitB2A false (keyToBytes32 pqr0)) =
      .ok (natBug17PqState realCrypto.F pqr0) := by
  rw [LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase.spqrDecodeState_eq_map_decodeState_spqrDeps
        realCrypto.F realPqxdhPrims.K,
      natBug17_decodeState pqr0]
  rfl

private theorem natBug17_canonical (pqr0 : BitVec 256) :
    PqStateCanonicalOk (natBug17PqState realCrypto.F pqr0) where
  chain_links_le _ h := by cases h
  v1_some :=
    ⟨(natBug17St0 realCrypto.F pqr0).into_pb,
      .noHeaderReceived
        { uc := some { epoch := 1#64, auth := some ((spqrAuthApi realCrypto.F).into_pb
            (Authenticator.new realCrypto.F (keyToBytes32 pqr0) 1#64)) }
          receivingHdr := some (spqrPolyApi.decoder_into_pb
            (CryptoVerification.SpqrV1Sync.InSync.freshDec 96)) },
      rfl, rfl, fun d hd => by
        injection hd with hd'; subst hd'; decide⟩

private theorem authenticator_new_lengths (F : ShaCompress) (ak : List (BitVec 8)) (ep : BitVec 64) :
    (Authenticator.new F ak ep).rootKey.length = 32 ∧
    (Authenticator.new F ak ep).macKey.length = 32 := by
  have hr : (Authenticator.new F ak ep).rootKey.length = 32 := by
    simp [Authenticator.new, Authenticator.update,
      CryptoVerification.LibsignalSpqrV1.hkdfToVecUnchecked,
      CryptoVerification.LibsignalSpqrV1.hkdfToSliceUnchecked,
      CryptoVerification.LibsignalSpqrV1.length_hkdfExpand]
  exact ⟨hr, CryptoVerification.SpqrV1Sync.InSync.authWf_new F ak ep⟩

private theorem natBug17_pool_budget (pqr0 : BitVec 256) :
    pqStatePoolPhys (natBug17PqState realCrypto.F pqr0) ≤ 3500000 ∧
    (pqStatePoolSlots6400 (natBug17PqState realCrypto.F pqr0) + 6399) / 6400 ≤ 512 := by
  have hk32 : (keyToBytes32 pqr0).length = 32 := by simp [keyToBytes32]
  have ⟨hr32, hm32⟩ := authenticator_new_lengths realCrypto.F (keyToBytes32 pqr0) 1#64
  dsimp only [pqStatePoolPhys, pqStatePoolSlots6400, natBug17PqState, natBug17TopPb,
    natBug17Vn0, natBug17St0, pbToPqRatchetState, CryptoVerification.SpqrV1.Top.StateSize.optRaw,
    LibsignalBinary.Proofs.Spqr.PoolAlloc4b.vnPoolPhys,
    LibsignalBinary.Proofs.Spqr.PoolAlloc4b.vnPoolSlots6400,
    LibsignalBinary.Proofs.Spqr.PoolAlloc4b.v1PoolPhys,
    LibsignalBinary.Proofs.Spqr.PoolAlloc4b.v1PoolSlots6400,
    LibsignalBinary.Proofs.Spqr.PoolAlloc4b.innerStatePoolPhys,
    LibsignalBinary.Proofs.Spqr.PoolAlloc4b.innerStatePoolSlots6400,
    LibsignalBinary.Proofs.Spqr.PoolAlloc4b.authPoolPhys,
    LibsignalBinary.Proofs.Spqr.PoolAlloc4b.authPoolSlots6400,
    LibsignalBinary.Proofs.Spqr.PoolAlloc4b.polyDecPoolPhys,
    LibsignalBinary.Proofs.Spqr.PoolAlloc4b.polyDecPoolSlots6400,
    CryptoVerification.LibsignalSpqrV1.States.into_pb,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.into_pb,
    Option.map, Authenticator.intoPb, spqrAuthApi]
  rw [hk32, hr32, hm32]
  exact ⟨by decide, by decide⟩

theorem msgPreamble_nil :
    msgPreamble [] = .ok { version := 0#8, epoch := 0#64, index := 0#32, remaining := [] } := rfl

private theorem natBug17_chainFrom_eq (F : ShaCompress) (pqr0 : BitVec 256) :
    ∃ ch : Chain, chainFrom (spqrHkdfWith F) none (some (natBug17Vn0 pqr0)) = .ok ch ∧
      ch.links.length = 1 := by
  refine ⟨_, rfl, rfl⟩

/-- On `Natural/Bug17`'s `minVersion = V0` initial Bob state, `spqr::recv` accepts an empty
payload `[]`, downgrades to V0, and returns `.ok { state := [], key := none }`. -/
theorem natBug17_spqrRecv_v0Downgrade (pqr0 : BitVec 256) :
    recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
      (natBug17SpqrInitB2A false (keyToBytes32 pqr0)) [] =
      .ok { state := [], key := none } := by
  obtain ⟨ch, hch, _⟩ := natBug17_chainFrom_eq realCrypto.F pqr0
  unfold recv
  rw [msgPreamble_nil, natBug17_decodeState pqr0]
  dsimp only [CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError,
    Bind.bind, Except.bind, Pure.pure, Except.pure,
    natBug17TopPb, natBug17Vn0, stateVersion, Version.toU8, Version.toI32]
  have hlt : ¬ ((0#8 : BitVec 8) < (0#32 : BitVec 32).truncate 8) := by decide
  have hne : ((0#8 : BitVec 8) != 1#8 && !true) = false := by decide
  have hz : ((1#8 : BitVec 8) == 0#8) = false := by decide
  have hgt : ¬ ((0#8 : BitVec 8) > 1#8) := by decide
  have heq : ((0#8 : BitVec 8) == 1#8) = false := by decide
  have hgt0 : (!(decide ((1#8 : BitVec 8) > 0#8) && true)) = false := by decide
  simp only [hlt, hne, hz, hgt, heq, Bool.false_eq_true, ↓reduceIte]
  rw [hgt0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hdir : Direction.fromI32? Direction.b2a.toI32 = some .b2a := rfl
  have hver : Version.fromU8? 0#8 = some .v0 := rfl
  have hinit0 : initInner (spqrDeps realCrypto.F realPqxdhPrims.K) .v0 .b2a (keyToBytes32 pqr0) =
      .ok none := rfl
  rw [hver]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [hdir]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [hinit0]
  dsimp only [CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofPanic,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hch' : chainFrom (spqrHkdfWith realCrypto.F) none
      (some (VersionNegotiationPB.mk (keyToBytes32 pqr0) Direction.b2a.toI32 0#32
        (some (libsignalChainParams false).intoPb))) = .ok ch := hch
  rw [hch']

/-- On clean Bob's `minVersion = V1` initial state (`spqrV1Init .b2a pqr0`), `spqr::recv` rejects
an empty payload `[]` with `.error (.err .minimumVersion)`. -/
theorem clean_spqrRecv_empty_err (pqr0 : BitVec 256) :
    recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
      (spqrV1Init realCrypto.F realPqxdhPrims.K .b2a pqr0) [] =
      .error (.err .minimumVersion) := by
  let st0 := natBug17St0 realCrypto.F pqr0
  let vn0 := CryptoVerification.SpqrV1Sync.TopSync.vnOf .b2a (keyToBytes32 pqr0)
  have htb : spqrV1Init realCrypto.F realPqxdhPrims.K .b2a pqr0 =
      CryptoVerification.SpqrV1Sync.TopSync.topBytes realCrypto.F realPqxdhPrims.K
        st0 (some vn0) none := by
    have hb := init_b_eq_st0 realCrypto.F pqr0
    simp only [spqrV1Init, CryptoVerification.LibsignalSpqrV1.spqrV1InitialStateFor,
      CryptoVerification.LibsignalSpqrV1.initialState,
      CryptoVerification.LibsignalSpqrV1.libsignalSpqrParams,
      CryptoVerification.LibsignalSpqrV1.libsignalChainParams_false,
      CryptoVerification.LibsignalSpqrV1.Direction.ofSpqrDirection,
      initInner, spqrDeps, hb, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofPanic,
      CryptoVerification.SpqrV1Sync.TopSync.topBytes,
      CryptoVerification.SpqrV1Sync.TopSync.topPb,
      CryptoVerification.SpqrV1Sync.TopSync.vnOf,
      CryptoVerification.SpqrV1Sync.ChainSync.dparams, st0, vn0]
    rfl
  have hdec : decodeState (spqrDeps realCrypto.F realPqxdhPrims.K)
      (spqrV1Init realCrypto.F realPqxdhPrims.K .b2a pqr0) =
      .ok (CryptoVerification.SpqrV1Sync.TopSync.topPb st0 (some vn0) none) := by
    have hlen_c := LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight.topStateTight_length_le
      realCrypto.F realPqxdhPrims.K
      (LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight.topStateTight_init
        realCrypto.F realPqxdhPrims.K .b2a pqr0)
    rw [htb] at hlen_c ⊢
    exact CryptoVerification.SpqrV1Sync.TopSync.decodeState_topBytes
      realCrypto.F realPqxdhPrims.K st0 (some vn0) none (by omega)
  unfold recv
  rw [msgPreamble_nil, hdec]
  dsimp only [CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError,
    Bind.bind, Except.bind, CryptoVerification.SpqrV1Sync.TopSync.topPb,
    CryptoVerification.SpqrV1Sync.TopSync.vnOf, vn0, stateVersion,
    Version.toU8, Version.toI32]
  have hlt : (0#8 : BitVec 8) < (1#32 : BitVec 32).truncate 8 := by decide
  simp only [hlt, ↓reduceIte]

/-! ## 2. Excuse-Free Pooled `.gib2` `spqr::recv` on V0 Downgrade -/

private noncomputable def natBug17DecodePhys (bs : List (BitVec 8)) : Nat :=
  @ite _ (∃ pqr0, bs = natBug17SpqrInitB2A false (keyToBytes32 pqr0))
    (Classical.propDecidable _) 3500000 (MAX_MALLOC_REQ + 1)

private def natBug17DecodeSlots (_bs : List (BitVec 8)) : Nat := 512

private theorem natBug17DecodePhys_eq (pqr0 : BitVec 256) :
    natBug17DecodePhys (natBug17SpqrInitB2A false (keyToBytes32 pqr0)) = 3500000 := by
  unfold natBug17DecodePhys
  split
  · rfl
  · rename_i h; exact False.elim (h ⟨pqr0, rfl⟩)

private theorem natBug17_decode_state_once_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (gid0 ma0 m0 paFloor saFloor : Nat)
    (vecPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let env := poolEnv hfull i Q sp0 γ hstat hm
    let mO := mSharedOnce env (cliShaHwStorageInv pl) gid0 ma0 m0 paFloor saFloor
    AbiCallOk onExit (pl.symAddr spqrDecodeStateSym) ctx
      (LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.spqrDecodeStateSpec mO.Heap mO.Block
        vecPtr sretPtr dq bs pa sa (natBug17DecodePhys bs) (natBug17DecodeSlots bs) 7824) := by
  intro onExit env mO
  by_cases hmatch : ∃ pqr0, bs = natBug17SpqrInitB2A false (keyToBytes32 pqr0)
  · rcases hmatch with ⟨pqr0, rfl⟩
    rw [natBug17DecodePhys_eq pqr0]
    dsimp only [natBug17DecodeSlots]
    have hbud := natBug17_pool_budget pqr0
    have hbase := spqr_decode_state_canonical_shared_sym_ok
      { env := env, hpl := hfull.spqrFull, hctx := nonProtocol_to_spqrFull hstat,
        hro := nonProtocol_to_spqrExtRo hstat, hplW := hfull.wire,
        hwctx := nonProtocol_to_wire hstat }
      gid0 ma0 m0 paFloor saFloor vecPtr sretPtr dq
      (natBug17SpqrInitB2A false (keyToBytes32 pqr0)) (natBug17PqState realCrypto.F pqr0)
      pa sa 3500000 512 7824
      (natBug17SpqrInitB2A_eq_encodeRaw pqr0)
      (Nat.le_trans (natBug17SpqrInitB2A_length_le pqr0) (by decide))
      (natBug17_spqrDecodeState pqr0) (natBug17_canonical pqr0)
      hbud.1 hbud.2 (Nat.le_refl 7824)
    refine abiCallOk_frame_conseq (SpqrOnceStorageInv pl ∗ cliShaHwStorageInv pl) hbase
      (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
    · dsimp only [LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.spqrDecodeStateSpec,
        mO, mSharedOnce_heap, mSharedOnce_block]; sep_perm
    · dsimp only [LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.spqrDecodeStateSpec,
        mO, mSharedOnce_heap, mSharedOnce_block]
      rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
      refine Entails.trans ?_ (sepExists_intro _ pa')
      refine Entails.trans ?_ (sepExists_intro _ sa'); sep_perm
  · intro rb cap _ _
    have hnot : natBug17DecodePhys bs = MAX_MALLOC_REQ + 1 := by
      simp only [natBug17DecodePhys, hmatch, ↓reduceIte]
    have hmax := mSharedOnce_heap_le_max env (cliShaHwStorageInv pl) gid0 ma0 m0 paFloor saFloor pa sa
    dsimp only [LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.spqrDecodeStateSpec]
    refine Reaches.mono_pre
      (P' := ⌜MAX_MALLOC_REQ + 1 ≤ pa ∧ pa ≤ MAX_MALLOC_REQ⌝ ∗ emp)
      ?_ (Reaches.pure_left fun ⟨h1, h2⟩ => False.elim (by omega))
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜rb.x0 = vecPtr ∧ rb.x8 = sretPtr ∧
        vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ vecPtr.toNat % 8 = 0 ∧
        sretPtr.toNat + 0x160 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
        bs.length < 2 ^ 62 ∧ natBug17DecodePhys bs ≤ pa ∧ natBug17DecodeSlots bs ≤ sa⌝ ∗
      (mO.Heap pa sa ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToUninit sretPtr 0x160 ∗ SpqrByteVecOwn mO.Block vecPtr dq bs))) ?_
    refine pure_sepConj_elim_left fun ⟨_, _, _, _, _, _, _, hge, _⟩ => ?_
    rw [hnot] at hge
    refine Entails.trans (AtomSep.sepConj_elim_left (mO.Heap pa sa) _) ?_
    refine Entails.trans hmax ?_
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    exact pure_sepConj_elim_left fun hle => pure_sepConj_intro_left ⟨hge, hle⟩ Entails.rfl

private theorem natBug17_recv_budget_le {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrTopApiDeps realCrypto.F realPqxdhPrims.K onExit pl ctx m)
    (pqr0 : BitVec 256)
    (hdp : d.decodePhys (natBug17SpqrInitB2A false (keyToBytes32 pqr0)) = 3500000)
    (hds : d.decodeSlots (natBug17SpqrInitB2A false (keyToBytes32 pqr0)) = 512)
    (hiip : d.initInnerPhys .v0 .b2a (keyToBytes32 pqr0) = 0)
    (hiis : d.initInnerSlots .v0 .b2a (keyToBytes32 pqr0) = 0)
    (hcfp : d.chainFromPhys none (some (natBug17Vn0 pqr0)) =
      LibsignalBinary.Proofs.Spqr.ChainNew.chainFromPhysCost none (some (natBug17Vn0 pqr0)))
    (hcfs : d.chainFromSlots none (some (natBug17Vn0 pqr0)) =
      LibsignalBinary.Proofs.Spqr.ChainNew.chainFromSlotsCost none (some (natBug17Vn0 pqr0)))
    (hcip : ∀ ch : Chain, d.chainIntoPbPhys ch =
      LibsignalBinary.Proofs.Spqr.StatesFromPbBase.optAllocPhysCost (112 * ch.links.length))
    (hcis : ∀ ch : Chain, d.chainIntoPbSlots ch =
      LibsignalBinary.Proofs.Spqr.StatesFromPbBase.optAllocSlotsCost (112 * ch.links.length)) :
    recvPhysNeed d (natBug17SpqrInitB2A false (keyToBytes32 pqr0)) [] ≤ SPQR_SHARED_MARGINAL_PHYS ∧
    recvSlotsNeed d (natBug17SpqrInitB2A false (keyToBytes32 pqr0)) [] ≤ SPQR_SHARED_MARGINAL_SLOTS := by
  obtain ⟨ch, hch, hlen1⟩ := natBug17_chainFrom_eq realCrypto.F pqr0
  have hlt : ¬ ((0#8 : BitVec 8) < (0#32 : BitVec 32).truncate 8) := by decide
  have hne : ((0#8 : BitVec 8) != 1#8 && !true) = false := by decide
  have hz : ((1#8 : BitVec 8) == 0#8) = false := by decide
  have hgt : ¬ ((0#8 : BitVec 8) > 1#8) := by decide
  have heq : ((0#8 : BitVec 8) == 1#8) = false := by decide
  have hvn_p : LibsignalBinary.Proofs.Spqr.ChainNew.chainFromPhysCost none
        (some (natBug17Vn0 pqr0)) ≤ 2000000 := by
    dsimp only [LibsignalBinary.Proofs.Spqr.ChainNew.chainFromPhysCost,
      LibsignalBinary.Proofs.Spqr.ChainFromVn.chainFromVnPhysCost, natBug17Vn0]
    simp only [show Direction.fromI32? Direction.b2a.toI32 = some .b2a from rfl,
      Option.isSome_some, Bool.and_self, ↓reduceIte]
    decide
  have hvn_s : LibsignalBinary.Proofs.Spqr.ChainNew.chainFromSlotsCost none
        (some (natBug17Vn0 pqr0)) ≤ 200 := by
    dsimp only [LibsignalBinary.Proofs.Spqr.ChainNew.chainFromSlotsCost,
      LibsignalBinary.Proofs.Spqr.ChainFromVn.chainFromVnSlotsCost, natBug17Vn0]
    simp only [show Direction.fromI32? Direction.b2a.toI32 = some .b2a from rfl,
      Option.isSome_some, Bool.and_self, ↓reduceIte]
    decide
  have hinit0 : initInner (spqrDeps realCrypto.F realPqxdhPrims.K) .v0 .b2a (keyToBytes32 pqr0) =
      .ok none := rfl
  constructor
  · dsimp only [recvPhysNeed, recvBranchCost]
    rw [msgPreamble_nil, natBug17_decodeState pqr0]
    dsimp only [natBug17TopPb, natBug17Vn0, stateVersion, Version.toU8, Version.toI32]
    simp only [hlt, hne, hz, hgt, heq, Bool.false_eq_true, ↓reduceIte]
    change d.decodePhys (natBug17SpqrInitB2A false (keyToBytes32 pqr0)) +
      (d.initInnerPhys .v0 .b2a (keyToBytes32 pqr0) +
       d.chainFromPhys none (some (natBug17Vn0 pqr0)) +
       match initInner (spqrDeps realCrypto.F realPqxdhPrims.K) .v0 .b2a (keyToBytes32 pqr0),
             chainFrom (spqrHkdfWith realCrypto.F) none (some (natBug17Vn0 pqr0)) with
       | .ok inner', .ok ch' => d.chainIntoPbPhys ch' + _
       | _, _ => 0) ≤ SPQR_SHARED_MARGINAL_PHYS
    rw [hinit0, hch]
    dsimp only [LibsignalBinary.Proofs.Spqr.TopApiDefs.recvV1CoreCost]
    rw [hdp, hiip, hcfp, hcip ch, hlen1, Nat.add_zero]
    have hopt : LibsignalBinary.Proofs.Spqr.StatesFromPbBase.optAllocPhysCost (112 * 1) ≤ 200000 := by
      decide
    have hmarg : SPQR_SHARED_MARGINAL_PHYS = 41943040 := rfl
    omega
  · dsimp only [recvSlotsNeed, recvBranchCost]
    rw [msgPreamble_nil, natBug17_decodeState pqr0]
    dsimp only [natBug17TopPb, natBug17Vn0, stateVersion, Version.toU8, Version.toI32]
    simp only [hlt, hne, hz, hgt, heq, Bool.false_eq_true, ↓reduceIte]
    change d.decodeSlots (natBug17SpqrInitB2A false (keyToBytes32 pqr0)) +
      (d.initInnerSlots .v0 .b2a (keyToBytes32 pqr0) +
       d.chainFromSlots none (some (natBug17Vn0 pqr0)) +
       match initInner (spqrDeps realCrypto.F realPqxdhPrims.K) .v0 .b2a (keyToBytes32 pqr0),
             chainFrom (spqrHkdfWith realCrypto.F) none (some (natBug17Vn0 pqr0)) with
       | .ok inner', .ok ch' => d.chainIntoPbSlots ch' + _
       | _, _ => 0) ≤ SPQR_SHARED_MARGINAL_SLOTS
    rw [hinit0, hch]
    dsimp only [LibsignalBinary.Proofs.Spqr.TopApiDefs.recvV1CoreCost]
    rw [hds, hiis, hcfs, hcis ch, hlen1, Nat.add_zero]
    have hopt : LibsignalBinary.Proofs.Spqr.StatesFromPbBase.optAllocSlotsCost (112 * 1) ≤ 64 := by
      decide
    have hmarg : SPQR_SHARED_MARGINAL_SLOTS = 15872 := rfl
    omega

private theorem natBug17_recvStackNeed_le {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {shaInv : SepProp}
    (env : SpqrPoolEnv onExit pl ctx γ) (hpl : SpqrFullPlacement pl)
    (hctx : ctx ⊢ SpqrFullLoadedCtx pl) (hro : ctx ⊢ SpqrExtRoCtx pl)
    (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (sib : SpqrPooledSiblingDeps env shaInv)
    (ext : SpqrPoolExtDeps realCrypto.F realPqxdhPrims.K env shaInv)
    (hmemset : ∀ oldBs, AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Spqr.Defs.extMemsetSym)
      ctx (VerifiedLibraries.MuslRust.memsetSpec oldBs))
    (hmemmove : ∀ dstBs srcBs, AbiCallOk onExit (pl.symAddr "memmove") ctx
      (VerifiedLibraries.MuslRust.memmoveSpec .full dstBs srcBs))
    (g m1 m2 pf sf : Nat)
    (hsn : sib.encFromPbSN ≤ 10000 ∧ sib.decFromPbSN ≤ 10000 ∧
      sib.encIntoPbSN ≤ 10000 ∧ sib.decIntoPbSN ≤ 10000 ∧
      ext.compressSN = 208 ∧ ext.fmtSN = 16384 ∧ ext.allocZeroedSN = 4928 ∧
      ext.hmacSN = 5152 ∧ ext.authUpdateSN = 13088)
    (d : SpqrTopApiDeps realCrypto.F realPqxdhPrims.K onExit pl ctx
      (mSharedOnce env shaInv g m1 m2 pf sf))
    (hd :
      let d0 := mkSpqrTopApiDepsOnce realCrypto.F realPqxdhPrims.K env hpl hctx hro hlog sib ext
        hmemset hmemmove g m1 m2 pf sf
      d.deallocSN = d0.deallocSN ∧ d.decodeSN = 7824 ∧ d.encSN = d0.encSN ∧
      d.initInnerSN = d0.initInnerSN ∧ d.msgDeserSN = d0.msgDeserSN ∧
      d.statesFromPbSN = d0.statesFromPbSN ∧ d.statesRecvSN = 0 ∧
      d.statesIntoPbSN = d0.statesIntoPbSN ∧ d.chainFromPbSN = d0.chainFromPbSN ∧
      d.chainNewSN = d0.chainNewSN ∧ d.chainFromSN = d0.chainFromSN ∧
      d.chainIntoPbSN = d0.chainIntoPbSN ∧ d.chainAddEpochSN = d0.chainAddEpochSN ∧
      d.chainRecvKeySN = d0.chainRecvKeySN ∧ d.dropChainSN = d0.dropChainSN ∧
      d.dropPbInnerSN = d0.dropPbInnerSN ∧ d.dropStatesSN = d0.dropStatesSN ∧
      d.dropPqSN = d0.dropPqSN) :
    recvStackNeed d ≤ cliProtocolOps.callStack := by
  rcases hsn with ⟨h5, h6, h7, h8, h9, h12, h13, h14, h15⟩
  rcases hd with ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15,
    hd16, hd17, hd18⟩
  dsimp only [recvStackNeed]
  rw [hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15, hd16, hd17,
    hd18]
  dsimp only [mkSpqrTopApiDepsOnce,
    LibsignalBinary.Proofs.Spqr.PoolAlloc5a.mkSpqrStatesFromPbDepsOnce,
    LibsignalBinary.Proofs.Spqr.PoolAlloc5a.mkSpqrInitApiDepsOnce,
    LibsignalBinary.Proofs.Spqr.StatesFromPbCommon.statesFromPbStackNeed,
    LibsignalBinary.Proofs.Spqr.StatesFromPbCommon.statesSubStackNeed,
    LibsignalBinary.Proofs.Spqr.StatesIntoPbBase.statesIntoPbStackNeed,
    LibsignalBinary.Proofs.Spqr.InitApiDefs.initInnerStackNeed,
    LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase.pqRatchetEncodeStackNeed,
    LibsignalBinary.Proofs.Spqr.PoolAlloc2c.chainRecvKeyPoolSN,
    cliProtocolOps]
  simp only [h9, h12, h13, h15]
  have hx : sib.encIntoPbSN.max sib.decIntoPbSN ≤ 10000 := Nat.max_le.mpr ⟨h7, h8⟩
  have hy : max sib.encFromPbSN sib.decFromPbSN ≤ 10000 := max_le h5 h6
  have ha' : (sib.encIntoPbSN.max sib.decIntoPbSN).max (Nat.max 4880 1680) ≤ 10000 :=
    Nat.max_le.mpr ⟨hx, by decide⟩
  have hb' : max (max 4880 1680) (max sib.encFromPbSN sib.decFromPbSN) ≤ 10000 :=
    max_le (by decide) hy
  have h1 : 1520 + Nat.max 16 ((sib.encIntoPbSN.max sib.decIntoPbSN).max (Nat.max 4880 1680)) ≤
      20000 := by
    have : Nat.max 16 ((sib.encIntoPbSN.max sib.decIntoPbSN).max (Nat.max 4880 1680)) ≤ 10000 :=
      Nat.max_le.mpr ⟨by decide, ha'⟩
    omega
  have h2 : 1040 + max 16 (max 4880 (max (96 + Nat.max 4928 ((Nat.max 13088
      (1392 + 4880 + 4928 + 208 + 1680)).max 1680))
      (1520 + Nat.max 16 ((sib.encIntoPbSN.max sib.decIntoPbSN).max (Nat.max 4880 1680))))) ≤
      30000 := by
    have : max 16 (max 4880 (max (96 + Nat.max 4928 ((Nat.max 13088
      (1392 + 4880 + 4928 + 208 + 1680)).max 1680))
      (1520 + Nat.max 16 ((sib.encIntoPbSN.max sib.decIntoPbSN).max (Nat.max 4880 1680))))) ≤
      20000 := max_le (by decide) (max_le (by decide) (max_le (by decide) h1))
    omega
  have h3 : 2432 + max (max (max (max 4880 1680) (max sib.encFromPbSN sib.decFromPbSN))
      (max (176 + max (max (64 + 4880) 1680) (32 + 1680)) (144 + max (64 + 4880) 1680)))
      (max (max (32 + 1680) (max (32 + 1680) (48 + 1680)))
        (max (32 + 1680) (max (32 + 1680) (32 + 1680)))) ≤ 20000 := by
    have : max (max (max (max 4880 1680) (max sib.encFromPbSN sib.decFromPbSN))
        (max (176 + max (max (64 + 4880) 1680) (32 + 1680)) (144 + max (64 + 4880) 1680)))
        (max (max (32 + 1680) (max (32 + 1680) (48 + 1680)))
          (max (32 + 1680) (max (32 + 1680) (32 + 1680)))) ≤ 10000 :=
      max_le (max_le hb' (by decide)) (by decide)
    omega
  refine Nat.le_trans (Nat.add_le_add_left ?_ 4992) (by decide : 4992 + 30000 ≤ 262144)
  exact Nat.max_le.mpr ⟨by decide, Nat.max_le.mpr ⟨by decide, Nat.max_le.mpr ⟨by decide,
    Nat.max_le.mpr ⟨by decide, Nat.max_le.mpr ⟨by decide, Nat.max_le.mpr ⟨h2,
      Nat.max_le.mpr ⟨by decide, Nat.max_le.mpr ⟨Nat.le_trans h3 (by decide),
        Nat.max_le.mpr ⟨by decide, Nat.max_le.mpr ⟨Nat.le_trans h1 (by decide),
          by decide⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Excuse-free pooled `.gib2` `spqr::recv` contract restricted to `Natural/Bug17`'s V0 downgrade
input `(natBug17SpqrInitB2A false (keyToBytes32 pqr0), [])` (`0-sorry`). -/
theorem cli_spqr_recv_v0Downgrade_pool_of_nonProtocol {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (hplRtFmt : CliRuntimeFmtPlacement pl) (i : Inputs) (Q : Outcome → Prop)
    (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hctxRtFmt : ctx ⊢ CliRuntimeFmtCtx pl)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrRecvSpec
        realCrypto.F realPqxdhPrims.K (fun _ => True)
        (fun s m => m = [] ∧ ∃ pqr0, s = natBug17SpqrInitB2A false (keyToBytes32 pqr0))
        m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs
        (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl)
        pa sa cliProtocolOps.spqrRecvPhys cliProtocolOps.spqrRecvSlots cliProtocolOps.callStack) := by
  intro onExit m rb cap hsp hcap
  let env := poolEnv hfull i Q sp0 γ hstat hm
  let sib := poolSibDeps hfull i Q sp0 γ hstat hm lseFlag hlse
  let ext := poolExtDepsNoDecaps hfull i Q sp0 γ hstat hm hrt hplRtFmt hctxRtFmt
  let hspqr := nonProtocol_to_spqrFull hstat
  let hro := nonProtocol_to_spqrExtRo hstat
  have htopApi : ctx ⊢ LibsignalBinary.Proofs.Spqr.TopApiSpecs.SpqrTopApiCodeCtx pl :=
    Entails.trans (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hspqr hro))
      (by extract_loaded_ctx)
  dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrRecvSpec,
    m, cliMkMallocngGib2, cliMkMallocngGib2Raw, mallocngWithFrame,
    VerifiedLibraries.Mallocng.mkMallocngIfaceGib2]
  have hvec : RustVecU8Own = SpqrByteVecOwn := rfl
  have hres : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.SpqrRecvResultOwn = RecvResultOwn :=
    rfl
  rw [hvec, hres]
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = stPtr ∧ rb.x1 = msgPtr ∧ rb.x8 = sretPtr ∧
        stPtr ≠ 0#64 ∧ stPtr.toNat % 8 = 0 ∧ stPtr.toNat + 24 ≤ 2 ^ 64 ∧
        msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 24 ≤ 2 ^ 64 ∧
        sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
        stBs.length ≤ 300000 ∧ True ∧ msgBs.length ≤ 2097152 ∧
        !(recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) stBs msgBs).isPanic ∧
        (msgBs = [] ∧ ∃ pqr0, stBs = natBug17SpqrInitB2A false (keyToBytes32 pqr0)) ∧
        cliProtocolOps.spqrRecvPhys ≤ pa ∧ cliProtocolOps.spqrRecvSlots ≤ sa⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x30 ∗
        SpqrByteVecOwn (MallocngBlock γ) stPtr dqSt stBs ∗
        SpqrByteVecOwn (MallocngBlock γ) msgPtr dqMsg msgBs ∗
        MallocngHeapPAt .gib2 Gib2IfacePred γ pl pa sa ∗
        (SpqrOnceStorageInv pl ∗ cliShaHwStorageInv pl)))
    (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx8, hst_nz, hst_al, hst24, hmsg_nz, hmsg_al, hmsg24,
    hsr_nz, hsr_al, hsr48, hst300k, _, hmsg2m, hnoP, ⟨hmsg_eq, pqr0, hst_eq⟩, hpa, hsa⟩ => ?_
  have hpc : SPQR_RECV_POOL_PHYS ≤ cliProtocolOps.spqrRecvPhys := by decide
  have hsc : SPQR_RECV_POOL_SLOTS ≤ cliProtocolOps.spqrRecvSlots := by decide
  have hpa_pool : SPQR_RECV_POOL_PHYS ≤ pa := Nat.le_trans hpc hpa
  have hsa_pool : SPQR_RECV_POOL_SLOTS ≤ sa := Nat.le_trans hsc hsa
  have henter := enter_spqrSharedPool env (physAvail := pa) (slotsAvail := sa)
    (paFloor := pa - SPQR_RECV_POOL_PHYS) (saFloor := sa - SPQR_RECV_POOL_SLOTS)
    (pa := SPQR_SHARED_MARGINAL_PHYS) (sa := SPQR_SHARED_MARGINAL_SLOTS)
    (by unfold DESER_WARMUP_PHYS SPQR_RECV_POOL_PHYS SPQR_SHARED_MARGINAL_PHYS at *; omega)
    (by unfold SPQR_RECV_POOL_SLOTS SPQR_SHARED_MARGINAL_SLOTS at *; omega)
  refine Reaches.mono_pre
    (P' := (∃ₛ gid0 ma0 m0 : Nat,
        (env.mShared gid0 ma0 m0 (pa - SPQR_RECV_POOL_PHYS) (sa - SPQR_RECV_POOL_SLOTS)).Heap
          SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x30 ∗
        SpqrByteVecOwn (MallocngBlock γ) stPtr dqSt stBs ∗
        SpqrByteVecOwn (MallocngBlock γ) msgPtr dqMsg msgBs ∗
        (SpqrOnceStorageInv pl ∗ cliShaHwStorageInv pl)))
    (by sep_rw [henter]; sep_frame) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun gid0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun ma0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun m0 => ?_
  let paFloor := pa - SPQR_RECV_POOL_PHYS
  let saFloor := sa - SPQR_RECV_POOL_SLOTS
  let hheapMax := mSharedOnce_heap_le_max env (cliShaHwStorageInv pl) gid0 ma0 m0 paFloor saFloor
  let d0 := mkSpqrTopApiDepsOnce realCrypto.F realPqxdhPrims.K env hfull.spqrFull hspqr hro hlog
    sib ext (cli_memset_of_nonProtocol hfull hstat) (cli_memmove_of_nonProtocol hfull hstat .full)
    gid0 ma0 m0 paFloor saFloor
  let d : SpqrTopApiDeps realCrypto.F realPqxdhPrims.K onExit pl ctx
      (mSharedOnce env (cliShaHwStorageInv pl) gid0 ma0 m0 paFloor saFloor) :=
    { d0 with
      decodeSN := 7824
      decodePhys := natBug17DecodePhys
      decodeSlots := natBug17DecodeSlots
      decode_state_ok :=
        natBug17_decode_state_once_ok hfull i Q sp0 γ hstat hm gid0 ma0 m0 paFloor saFloor
      statesRecvSN := 0
      statesRecvPhys := fun _ _ => MAX_MALLOC_REQ + 1
      statesRecvSlots := fun _ _ => 0
      states_recv_ok := fun oP sP mP dqM st msg pa' sa' _ =>
        statesRecv_nonNoHdr_vacuous hheapMax oP sP mP dqM st msg pa' sa' 0 }
  have hdp_val : d.decodePhys (natBug17SpqrInitB2A false (keyToBytes32 pqr0)) = 3500000 :=
    natBug17DecodePhys_eq pqr0
  have hbud := natBug17_recv_budget_le d pqr0 hdp_val rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
  have hp_need : recvPhysNeed d stBs msgBs ≤ SPQR_SHARED_MARGINAL_PHYS := by
    rw [hst_eq, hmsg_eq]; exact hbud.1
  have hs_need : recvSlotsNeed d stBs msgBs ≤ SPQR_SHARED_MARGINAL_SLOTS := by
    rw [hst_eq, hmsg_eq]; exact hbud.2
  have hstk_need : recvStackNeed d ≤ cliProtocolOps.callStack :=
    natBug17_recvStackNeed_le env hfull.spqrFull hspqr hro hlog sib ext
      (cli_memset_of_nonProtocol hfull hstat) (cli_memmove_of_nonProtocol hfull hstat .full)
      gid0 ma0 m0 paFloor saFloor
      (poolDeps_sn_le hfull i Q sp0 γ hstat hm hrt hplRtFmt hctxRtFmt lseFlag hlse) d
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmax : SPQR_SHARED_MARGINAL_PHYS ≤ MAX_MALLOC_REQ := by
    unfold SPQR_SHARED_MARGINAL_PHYS MAX_MALLOC_REQ; omega
  have hcall := spqr_recv_sym_ok realCrypto.F realPqxdhPrims.K
    (mSharedOnce env (cliShaHwStorageInv pl) gid0 ma0 m0 paFloor saFloor) d
    stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs emp
    SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS
    hfull.spqrFull.topApi htopApi hlog (by omega) hmax rb cap hsp (Nat.le_trans hstk_need hcap)
  refine Reaches.mono_post (fun _ => ?_) (Reaches.mono_pre ?_ hcall)
  · dsimp only [spqrRecvSpec, mSharedOnce_heap, mSharedOnce_block]
    refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine sepExists_elim fun pa0 => sepExists_elim fun sa0 => pure_sepConj_elim_left fun _ => ?_
    have hexit := exit_spqrSharedPool env gid0 ma0 m0 paFloor saFloor pa0 sa0
    refine Entails.trans ?_ (sepExists_intro _ (paFloor + pa0))
    refine Entails.trans ?_ (sepExists_intro _ (saFloor + sa0))
    refine pure_sepConj_intro_left ⟨by dsimp only [paFloor]; omega, by dsimp only [saFloor]; omega⟩ ?_
    rw [sepConj_emp]; sep_rw [hexit]; sep_perm
  · dsimp only [spqrRecvSpec, mSharedOnce_heap, mSharedOnce_block]; rw [sepConj_emp]
    refine Entails.trans ?_
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨hx0, hx1, hx8, hst_nz, hst_al, hst24, hmsg_nz, hmsg_al, hmsg24,
          hsr_nz, hsr_al, hsr48, by omega, by omega, hnoP, hp_need, hs_need⟩ Entails.rfl))))
    sep_perm

/-- Panic-branch discharge for `spqr::recv` on `Natural/Bug17` V0 downgrade: vacuous because
`natBug17_spqrRecv_v0Downgrade` proves `recv` returns `.ok`, never `.panic` (`0-sorry`). -/
theorem spqr_recv_v0Downgrade_not_panic {stBs msgBs : List (BitVec 8)}
    (hterm : msgBs = [] ∧ ∃ pqr0, stBs = natBug17SpqrInitB2A false (keyToBytes32 pqr0))
    (hpan : (recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
      stBs msgBs).isPanic = true) : False := by
  rcases hterm with ⟨rfl, pqr0, rfl⟩
  rw [natBug17_spqrRecv_v0Downgrade pqr0] at hpan
  cases hpan

end BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17SpqrRecv
