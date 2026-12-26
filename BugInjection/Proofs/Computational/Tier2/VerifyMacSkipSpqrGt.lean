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
public import LibsignalBinary.Proofs.Spqr.Gf16Accel
public import LibsignalBinary.Proofs.Spqr.InitApiDefs
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
public import LibsignalBinary.Proofs.Cli.MainExecStartup
public import LibsignalBinary.Proofs.Cli.LinkBudgets
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
public import BugInjection.Proofs.Computational.Tier2.VerifyMacSkipSpec
import ProofLib.Arm64.V5
import ProofLib.Arm64.IPM
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import LibsignalBinary.Proofs.SpqrV1.InitFacts
import LibsignalBinary.Proofs.SpqrV1Sync.Codec.PbState
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx
import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.ChainNewCore
import LibsignalBinary.Proofs.Spqr.Chain
import LibsignalBinary.Proofs.Spqr.KdfAuthDefs
import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.ProtoDrop
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase
import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesRecvDefs
import LibsignalBinary.Proofs.Spqr.TopApiSpecs
import LibsignalBinary.Proofs.Spqr.TopApiDefs
import LibsignalBinary.Proofs.Spqr.TopApiJoin
import LibsignalBinary.Proofs.Spqr.TopApiReloc
import LibsignalBinary.Proofs.Spqr.TopApiV1Pure
import LibsignalBinary.Proofs.Spqr.TopApiV1Reloc
import LibsignalBinary.Proofs.Spqr.TopApiVDecBase
import LibsignalBinary.Proofs.Spqr.TopApiVDecCleanup
import LibsignalBinary.Proofs.Spqr.TopApiVDecPreamble
import LibsignalBinary.Proofs.Spqr.TopApiVDecNegotiate
import LibsignalBinary.Proofs.Spqr.PoolAlloc1a
import LibsignalBinary.Proofs.Spqr.PoolAlloc2
import LibsignalBinary.Proofs.Spqr.PoolAlloc2c
import LibsignalBinary.Proofs.Spqr.PoolAlloc4
import LibsignalBinary.Proofs.Spqr.PoolAlloc5a1
import LibsignalBinary.Proofs.Spqr.PoolAlloc5a2
import LibsignalBinary.Proofs.Spqr.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import GeneratedLean.VDec.SpqrV5TopRecvDecomp

/-!
# Zero-Excuse `spqr::recv` Machine-Code Proof on `forgedPqRatchet` (`VerifyMacSkipSpqrGt`)

Proves `cli_spqr_recv_forged_no_excuse_of_nonProtocol`: a completely `SampleNttExcuseCtx`-free
pooled `.gib2` contract for `spqr::recv` restricted to freshly initialized `.a2b` SPQR states
(`spqrV1Init realCrypto.F realPqxdhPrims.K .a2b pqrKey`) and `forgedPqRatchet = [2#8, 1#8, 0#8]`.

On that input, `spqrTopRecv_l2` takes the `Ordering::Greater` chain-only fast path
(`B0..B17 → B19 → B20 → B21 → B22 → B23 → B24 → B72 → B101 → B27 → B77 → B51`), invoking only
7 ML-KEM-free callees (`decode_state`, `memcpy`, `Chain::new`, `Chain::recv_key`,
`Chain::into_pb`, `encode_to_vec`, `drop_glue<PqRatchetState>`) and never touching `States::recv`
or `SampleNTT`. This powers the unconditional (`0`-excuse) Tier 1a binary refinement refutation
`BinaryRefinementRefuted mutantCliElfBytes`.
-/

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier2.VerifyMacSkipSpqrGt

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Qp GName Entails Reaches StackBelow
  emp regsOwn ptsTo ptsToU32 ptsToU64 ptsToUninit
  pers_dup sepConj_assoc sepConj_emp emp_sepConj sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append bupd_sepConj bupd_mono sepImp_mp_symm
)
open AtomSep.Pure (leBytes64_length leBytes128_length leBytes128_word128OfBytesLE word128OfBytesLE_leBytes128)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface MallocngBlock Gib2IfacePred MallocngHeapPAt freeBlockBudgetSpec mkMallocngIfaceGib2)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.E2E (pqxdhSpqrSession)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess realCrypto realPEParams realPqxdhPrims)
open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.LibsignalSpqrV1.Proto (encodeState)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement)
open LibsignalBinary.Proofs.Runtime.AllocShims
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (DESER_WARMUP_PHYS)
open LibsignalBinary.Proofs.Spqr.Defs
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.KdfPure (sha256CompressSpec)
open LibsignalBinary.Proofs.Spqr.KdfAuthDefs
open LibsignalBinary.Proofs.Spqr.ChainDefs (chainNewAtom chainRecvKeyAtom)
open LibsignalBinary.Proofs.Spqr.ChainNewCore (chainNewPhysCost chainNewSlotsCost)
open LibsignalBinary.Proofs.Spqr.Chain (ChainExtDeps)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (spqrDecodeStateSpec pqRatchetEncodeToVecSpec)
open LibsignalBinary.Proofs.Spqr.ProtoDrop (drop_glue_pq_ratchet_state_pb_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (reserveStepPhys)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrRecvAtom spqrRecvSpec RecvResultOwn)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (pqRatchetEncodeToVecAtom dropGluePqRatchetStatePbAtom optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs
open LibsignalBinary.Proofs.Spqr.TopApiDefs
open LibsignalBinary.Proofs.Spqr.TopApiJoin
open LibsignalBinary.Proofs.Spqr.TopApiReloc
open LibsignalBinary.Proofs.Spqr.TopApiV1Pure
open LibsignalBinary.Proofs.Spqr.TopApiV1Reloc
open LibsignalBinary.Proofs.Spqr.TopApiVDecBase
open LibsignalBinary.Proofs.Spqr.TopApiVDecCleanup
open LibsignalBinary.Proofs.Spqr.TopApiVDecPreamble
open LibsignalBinary.Proofs.Spqr.TopApiVDecNegotiate
open LibsignalBinary.Proofs.Spqr.PoolAlloc1a
open LibsignalBinary.Proofs.Spqr.PoolAlloc2
open LibsignalBinary.Proofs.Spqr.PoolAlloc2c
open LibsignalBinary.Proofs.Spqr.PoolAlloc4
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a1
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a2
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (SpqrRecvResultOwn)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliShaHwStorageInv cliMkMallocngGib2Raw cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (cliInputs0 cliMuslAllocDepsGib2)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (transparentAuxvEntries transparentRandomAddr)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
open GeneratedLean.VDec.SpqrV5TopRecvDecomp
open ProofLib.V4 (AllocaId BlockId CallConvId Op SymId Val V4CallSpec envGet envGetList wpBlockTerm wpOps wpTerm)
open ProofLib.Arm64.V4 (Arm64EnvCtx arm64V4Arch)
open ProofLib.Core.V5 (MidBlockCtx MidProg wpProgCall progArch midAllocaRes)
open ProofLib.Arm64.V5
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt)
open BugInjection.Proofs.Computational.Tier2.VerifyMacSkipSpec (forgedPqRatchet)

private abbrev Bytes := List (BitVec 8)

/-! ## 1. Termination Predicate & Pure Unpacking on `spqrV1Init` + `forgedPqRatchet` -/

/-- Exact `spqrRecvTerminates` predicate for the zero-excuse Tier 1a witness: freshly initialized
`.a2b` SPQR V1 states paired with `forgedPqRatchet = [2#8, 1#8, 0#8]`. -/
@[expose] public def spqrRecvTermForged (stBs msgBs : List (BitVec 8)) : Prop :=
  (∃ pqrKey : BitVec 256, stBs = (pqxdhSpqrSession realPEParams).init .a2b pqrKey) ∧
  msgBs = forgedPqRatchet

private structure ForgedSpqrWitness (F : ShaCompress) (K : MlKem) (pqrKey : BitVec 256) where
  v1pb : V1State
  ch0 : Chain
  vn : VersionNegotiationPB
  pb0 : PqRatchetStatePB (spqrDeps F K).V1StatePB
  stOut : PqRatchetState
  hvn_eq : vn = { authKey := keyToBytes32 pqrKey, direction := Direction.a2b.toI32
                  minVersion := Version.v1.toI32, chainParams := some (libsignalChainParams false).intoPb }
  hpb0_eq : pb0 = { inner := some v1pb, chain := none, versionNegotiation := some vn }
  hstOut_eq : stOut = { chain := some ch0.intoPb, versionNegotiation := some vn, inner := some (.v1 v1pb) }
  hdec : decodeState (spqrDeps F K) (spqrV1Init F K .a2b pqrKey) = .ok pb0
  hch0 : Chain.new (spqrHkdfWith F) vn.authKey .a2b (libsignalChainParams false).intoPb = .ok ch0
  hrk : ch0.recvKey (spqrHkdfWith F) 0#64 0#32 = .ok (ch0, [])
  hrecv : recv (spqrDeps F K) (spqrHkdfWith F) (spqrV1Init F K .a2b pqrKey) forgedPqRatchet =
    .ok { state := encodeState stOut, key := some [] }
  hlinks_len : ch0.links.length = 1
  hsmall : chainRecvKeySmallB ch0 = true
  htight_out : TopStateTight F K (encodeState stOut)

private theorem mkForgedSpqrWitness (F : ShaCompress) (K : MlKem) (pqrKey : BitVec 256) :
    Nonempty (ForgedSpqrWitness F K pqrKey) := by
  obtain ⟨stInit, hinit_eq, hst0, _⟩ := spqrV1Init_eq F K .a2b pqrKey
  have ⟨v1pb, hv1⟩ : ∃ v1pb : V1State,
      (spqrDeps F K).initV1Inner .a2b (keyToBytes32 pqrKey) = .ok v1pb := by
    unfold spqrDeps States.init_a Chunked.SendEk.KeysUnsampled.new
      Unchunked.SendEk.KeysUnsampled.new spqrAuthApi
    exact ⟨_, rfl⟩
  let vn : VersionNegotiationPB :=
    { authKey := keyToBytes32 pqrKey, direction := Direction.a2b.toI32
      minVersion := Version.v1.toI32, chainParams := some (libsignalChainParams false).intoPb }
  let pb0 : PqRatchetStatePB (spqrDeps F K).V1StatePB :=
    { inner := some v1pb, chain := none, versionNegotiation := some vn }
  have hst_enc : stInit = (spqrDeps F K).encodeState pb0 := by
    unfold initialState libsignalSpqrParams Direction.ofSpqrDirection initInner SpqrApiResult.ofPanic at hinit_eq
    dsimp only at hinit_eq; rw [hv1] at hinit_eq; exact (Except.ok.inj hinit_eq).symm
  have htight := topStateTight_init F K .a2b pqrKey
  have hdec : decodeState (spqrDeps F K) (spqrV1Init F K .a2b pqrKey) = .ok pb0 := by
    have hlt := topStateTight_length_le F K htight; rw [hst0] at hlt
    rw [hst0, hst_enc]
    exact CryptoVerification.SpqrV1Sync.Codec.decodeState_spqrDeps_encodeState F K pb0 (hst_enc ▸ by omega)
  have ⟨ch0, hch0, hlinks_len, hsmall⟩ : ∃ ch0 : Chain,
      Chain.new (spqrHkdfWith F) vn.authKey .a2b (libsignalChainParams false).intoPb = .ok ch0 ∧
      ch0.links.length = 1 ∧ chainRecvKeySmallB ch0 = true := by
    unfold Chain.new; refine ⟨_, rfl, rfl, ?_⟩
    unfold chainRecvKeySmallB
    simp only [decide_eq_true_eq, List.mem_singleton, forall_eq, Chain.cedForDirection,
      ChainEpochDirection.new, KeyHistory.new, List.length_nil]
    exact ⟨by decide, by decide, by decide⟩
  have hrk : ch0.recvKey (spqrHkdfWith F) 0#64 0#32 = .ok (ch0, []) := rfl
  let stOut : PqRatchetState :=
    { chain := some ch0.intoPb, versionNegotiation := some vn, inner := some (.v1 v1pb) }
  have hrecv : recv (spqrDeps F K) (spqrHkdfWith F) (spqrV1Init F K .a2b pqrKey) forgedPqRatchet =
      .ok { state := encodeState stOut, key := some [] } := by
    unfold recv
    rw [show msgPreamble forgedPqRatchet = .ok { version := 2#8, epoch := 1#64, index := 0#32, remaining := [] } from rfl, hdec]
    dsimp only [pb0, vn, stateVersion, Option.isSome, Bind.bind, Except.bind, Pure.pure, Except.pure,
      SpqrApiResult.ofError, SpqrApiResult.ofChainResult]
    simp only [show ¬ ((2#8 : BitVec 8) < Version.v1.toI32.truncate 8) by decide,
      show (Version.v1.toU8 == 0#8) = false by decide,
      show ((2#8 : BitVec 8) == Version.v1.toU8) = false by decide, ↓reduceIte, Bool.false_eq_true]
    rw [show chainFrom (spqrHkdfWith F) none (some vn) = .ok ch0 from hch0]
    dsimp only [Bind.bind, Except.bind]; rw [hrk]; rfl
  have htight_out : TopStateTight F K (encodeState stOut) :=
    topStateTight_recv F K htight (by unfold spqrV1 spqrV1Assembled toSpqrModel; dsimp only; rw [hrecv]; rfl)
  exact ⟨{ v1pb, ch0, vn, pb0, stOut, hvn_eq := rfl, hpb0_eq := rfl, hstOut_eq := rfl,
           hdec, hch0, hrk, hrecv, hlinks_len, hsmall, htight_out }⟩

/-- `spqr::recv` never panics on `spqrRecvTermForged` inputs (so `spqr_recv_panic` is vacuous). -/
public theorem spqr_recv_forged_not_panic {stBs msgBs : List (BitVec 8)}
    (hterm : spqrRecvTermForged stBs msgBs) :
    (recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) stBs msgBs).isPanic = false := by
  rcases hterm with ⟨⟨pqrKey, rfl⟩, rfl⟩
  obtain ⟨w⟩ := mkForgedSpqrWitness realCrypto.F realPqxdhPrims.K pqrKey
  change (recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
    (spqrV1Init realCrypto.F realPqxdhPrims.K .a2b pqrKey) forgedPqRatchet).isPanic = false
  rw [w.hrecv]; rfl

/-- Model-level SPQR result on `spqrV1Init` + `forgedPqRatchet`: never panics and yields `salt = none`. -/
public theorem pqxdhSpqrSession_recv_forged_ok (W : CryptoVerification.E2E.PEParams) (pqrKey : BitVec 256) :
    (pqxdhSpqrSession W).recvPanics
        ((pqxdhSpqrSession W).init .a2b pqrKey) forgedPqRatchet = false ∧
    ∃ st',
      recv (spqrDeps W.C.F W.Q.K) (spqrHkdfWith W.C.F)
        ((pqxdhSpqrSession W).init .a2b pqrKey) forgedPqRatchet =
        .ok { state := st', key := some [] } ∧
      (pqxdhSpqrSession W).recv
        ((pqxdhSpqrSession W).init .a2b pqrKey) forgedPqRatchet = .ok (st', none) := by
  obtain ⟨w⟩ := mkForgedSpqrWitness W.C.F W.Q.K pqrKey
  unfold pqxdhSpqrSession spqrV1Session CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith
    spqrV1 spqrV1Assembled toSpqrModel recvPanicsB
  dsimp only
  exact ⟨by rw [w.hrecv], encodeState w.stOut, w.hrecv, by rw [w.hrecv]; rfl⟩

/-! ## 2. Minimal 7-Callee `SpqrGtDeps` & `gtCallees` (Zero `States::recv`, Zero ML-KEM) -/

private noncomputable abbrev spqrF : ShaCompress := realCrypto.F
private noncomputable abbrev spqrK : MlKem := realPqxdhPrims.K
private noncomputable abbrev spqrInit (k : BitVec 256) : Bytes := spqrV1Init spqrF spqrK .a2b k
private abbrev gtMP : Nat := SPQR_SHARED_MARGINAL_PHYS
private abbrev gtMS : Nat := SPQR_SHARED_MARGINAL_SLOTS
private abbrev gtDecSN : Nat := spqrDecodeStatePoolSN
private abbrev gtCnSN : Nat := 368 + (1232 + 208) + 4880 + 4960
private abbrev gtCrkSN : Nat := chainRecvKeyPoolSN (1232 + 208)
private abbrev gtCipSN : Nat := 352 + 4880 + 1680
private abbrev gtEncSN : Nat := pqRatchetEncodeStackNeed 4880
private abbrev gtDropSN : Nat := 96 + 1680
private abbrev gtMcs : Nat :=
  Nat.max 16 (Nat.max gtDecSN (Nat.max gtCnSN (Nat.max gtCrkSN (Nat.max gtCipSN (Nat.max gtEncSN gtDropSN)))))
private abbrev gtStackNeed : Nat := 0x1380 + gtMcs
private abbrev gtCrkP (ch : Chain) : Nat := chainRecvKeyPoolPhys ch 0#64 0#32
private abbrev gtCrkS (ch : Chain) : Nat := chainRecvKeyPoolSlots ch 0#64 0#32
private abbrev gtCipP (ch : Chain) : Nat := optAllocPhysCost (112 * ch.links.length)
private abbrev gtCipS (ch : Chain) : Nat := optAllocSlotsCost (112 * ch.links.length)
private noncomputable abbrev gtB24P {k : BitVec 256} (w : ForgedSpqrWitness spqrF spqrK k) : Nat :=
  chainNewPhysCost + gtCrkP w.ch0 + gtCipP w.ch0 + pqRatchetEncodePhysNeed w.stOut
private noncomputable abbrev gtB24S {k : BitVec 256} (w : ForgedSpqrWitness spqrF spqrK k) : Nat :=
  chainNewSlotsCost + gtCrkS w.ch0 + gtCipS w.ch0 + pqRatchetEncodeSlotsNeed w.stOut

private structure SpqrGtDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl) where
  memcpy_ok : ∀ (dq : Dfrac) (src : Bytes),
    AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq src)
  decode_state_ok : ∀ (vp sp : BitVec 64) (dq : Dfrac) (bs : Bytes) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr spqrDecodeStateSym) ctx
      (spqrDecodeStateSpec m.Heap m.Block vp sp dq bs
        pa sa (spqrDecodeStatePoolPhys spqrF spqrK bs) (spqrDecodeStatePoolSlots spqrF spqrK bs) gtDecSN)
  chain_new_ok : ∀ (sp akp : BitVec 64) (dqAk : Dfrac)
      (ak : Bytes) (dir : Direction) (cp : ChainParamsPB) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr chainNewAtom.id) ctx
      (chainNewSpec spqrF m.Heap m.Block sp akp dqAk ak dir cp pa sa chainNewPhysCost chainNewSlotsCost gtCnSN)
  chain_recv_key_ok : ∀ (sp sfp : BitVec 64) (ch : Chain) (ep : Epoch) (idx : BitVec 32) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx
      (chainRecvKeySpec spqrF m.Heap m.Block sp sfp ch ep idx
        pa sa (chainRecvKeyPoolPhys ch ep idx) (chainRecvKeyPoolSlots ch ep idx) gtCrkSN)
  chain_into_pb_ok : ∀ (sfp sp : BitVec 64) (ch : Chain) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr spqrChainIntoPbSym) ctx
      (chainIntoPbCallSpec m.Heap m.Block sfp sp ch pa sa (gtCipP ch) (gtCipS ch) gtCipSN)
  encode_to_vec_ok : ∀ (ovp sfp : BitVec 64) (dq : Dfrac) (st : PqRatchetState) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id) ctx
      (pqRatchetEncodeToVecSpec m.Heap m.Block ovp sfp dq st
        pa sa (pqRatchetEncodePhysNeed st) (pqRatchetEncodeSlotsNeed st) gtEncSN)
  drop_pq_state_ok : ∀ (p : BitVec 64) (st : PqRatchetState) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropGluePqRatchetStatePbAtom.id) ctx
      (dropGlueSpec m.Heap p 0x160 (PqRatchetStatePBOwn m.Block p .full st) pa sa gtDropSN)

section GtCalleeDefs

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {m : MallocngIface onExit pl}

private def gtStackOf (sym : SymId) : Nat :=
  if sym = topApiEntrySym then gtStackNeed
  else match sym with
  | 1 => gtDecSN
  | 2 => 16
  | 4 => gtCrkSN
  | 14 => gtCipSN
  | 19 => gtEncSN
  | 20 => gtDropSN
  | 22 => gtCnSN
  | _ => 0

private def gtCalls (m : MallocngIface onExit pl)
    (sym : SymId) (cc : CallConvId) (s : V4CallSpec SepProp) : Prop :=
  match sym with
  | 1 => cc = 1 ∧ ∃ (vp sp : BitVec 64) (dq : Dfrac) (bs : Bytes) (pa sa : Nat),
      s = topApiV4Sret1Spec (spqrDecodeStateSpec m.Heap m.Block vp sp dq bs pa sa
        (spqrDecodeStatePoolPhys spqrF spqrK bs) (spqrDecodeStatePoolSlots spqrF spqrK bs) gtDecSN)
  | 2 => cc = 2 ∧ ∃ (dq : Dfrac) (src : Bytes),
      s = topApiV4GprSpec 2 3 1 (memcpyUninitSpec dq src)
  | 4 => cc = 3 ∧ ∃ (sp sfp : BitVec 64) (ch : Chain) (ep : Epoch) (idx : BitVec 32) (pa sa : Nat),
      s = topApiV4GprSpec 3 4 0 (chainRecvKeySpec spqrF m.Heap m.Block sp sfp ch ep idx pa sa
        (chainRecvKeyPoolPhys ch ep idx) (chainRecvKeyPoolSlots ch ep idx) gtCrkSN)
  | 14 => cc = 1 ∧ ∃ (sfp sp : BitVec 64) (ch : Chain) (pa sa : Nat),
      s = topApiV4Sret1Spec (chainIntoPbCallSpec m.Heap m.Block sfp sp ch pa sa
        (gtCipP ch) (gtCipS ch) gtCipSN)
  | 19 => cc = 6 ∧ ∃ (ovp sfp : BitVec 64) (dq : Dfrac) (st : PqRatchetState) (pa sa : Nat),
      s = topApiV4GprSpec 6 2 0 (pqRatchetEncodeToVecSpec m.Heap m.Block ovp sfp dq st pa sa
        (pqRatchetEncodePhysNeed st) (pqRatchetEncodeSlotsNeed st) gtEncSN)
  | 20 => cc = 4 ∧ ∃ (p : BitVec 64) (st : PqRatchetState) (pa sa : Nat),
      s = topApiV4GprSpec 4 1 0 (dropGlueSpec m.Heap p 0x160
        (PqRatchetStatePBOwn m.Block p .full st) pa sa gtDropSN)
  | 22 => cc = 11 ∧ ∃ (sp akp : BitVec 64) (dqAk : Dfrac) (ak : Bytes) (dir : Direction)
        (cp : ChainParamsPB) (pa sa : Nat),
      s = topApiV4GprSpec 11 6 1 (chainNewSpec spqrF m.Heap m.Block sp akp dqAk ak dir cp pa sa
        chainNewPhysCost chainNewSlotsCost gtCnSN)
  | _ => False

private def gtExt (pl : LinkPlacement) (m : MallocngIface onExit pl) : Arm64EnvCtx :=
  { symAddr := topApiSymAddr pl
    callConvs := spqrTopRecv_ccTable
    calls := gtCalls m
    callsInd := fun _ _ _ => False }

private theorem gtExt_decodeState (vp sp : BitVec 64) (dq : Dfrac) (bs : Bytes) (pa sa : Nat) :
    (gtExt pl m).calls 1 1 (topApiV4Sret1Spec (spqrDecodeStateSpec m.Heap m.Block vp sp dq bs pa sa
      (spqrDecodeStatePoolPhys spqrF spqrK bs) (spqrDecodeStatePoolSlots spqrF spqrK bs) gtDecSN)) :=
  ⟨rfl, vp, sp, dq, bs, pa, sa, rfl⟩

private theorem gtExt_memcpy (dq : Dfrac) (src : Bytes) :
    (gtExt pl m).calls 2 2 (topApiV4GprSpec 2 3 1 (memcpyUninitSpec dq src)) :=
  ⟨rfl, dq, src, rfl⟩

private theorem gtExt_chainRecvKey (sp sfp : BitVec 64) (ch : Chain) (ep : Epoch) (idx : BitVec 32)
    (pa sa : Nat) :
    (gtExt pl m).calls 4 3 (topApiV4GprSpec 3 4 0 (chainRecvKeySpec spqrF m.Heap m.Block sp sfp ch ep idx
      pa sa (chainRecvKeyPoolPhys ch ep idx) (chainRecvKeyPoolSlots ch ep idx) gtCrkSN)) :=
  ⟨rfl, sp, sfp, ch, ep, idx, pa, sa, rfl⟩

private theorem gtExt_chainIntoPb (sfp sp : BitVec 64) (ch : Chain) (pa sa : Nat) :
    (gtExt pl m).calls 14 1 (topApiV4Sret1Spec (chainIntoPbCallSpec m.Heap m.Block sfp sp ch pa sa
      (gtCipP ch) (gtCipS ch) gtCipSN)) :=
  ⟨rfl, sfp, sp, ch, pa, sa, rfl⟩

private theorem gtExt_encodeToVec (ovp sfp : BitVec 64) (dq : Dfrac) (st : PqRatchetState) (pa sa : Nat) :
    (gtExt pl m).calls 19 6 (topApiV4GprSpec 6 2 0 (pqRatchetEncodeToVecSpec m.Heap m.Block ovp sfp dq st
      pa sa (pqRatchetEncodePhysNeed st) (pqRatchetEncodeSlotsNeed st) gtEncSN)) :=
  ⟨rfl, ovp, sfp, dq, st, pa, sa, rfl⟩

private theorem gtExt_dropPqState (p : BitVec 64) (st : PqRatchetState) (pa sa : Nat) :
    (gtExt pl m).calls 20 4 (topApiV4GprSpec 4 1 0 (dropGlueSpec m.Heap p 0x160
      (PqRatchetStatePBOwn m.Block p .full st) pa sa gtDropSN)) :=
  ⟨rfl, p, st, pa, sa, rfl⟩

private theorem gtExt_chainNew (sp akp : BitVec 64) (dqAk : Dfrac) (ak : Bytes) (dir : Direction)
    (cp : ChainParamsPB) (pa sa : Nat) :
    (gtExt pl m).calls 22 11 (topApiV4GprSpec 11 6 1 (chainNewSpec spqrF m.Heap m.Block sp akp dqAk ak
      dir cp pa sa chainNewPhysCost chainNewSlotsCost gtCnSN)) :=
  ⟨rfl, sp, akp, dqAk, ak, dir, cp, pa, sa, rfl⟩

private theorem gtExtSound [SepPersistent ctx] (d : SpqrGtDeps onExit pl ctx m) :
    Arm64ExtSound onExit ctx (gtExt pl m) gtStackOf .sysv := by
  intro sym ccId cc sig spec hCalls hLookup hSig
  dsimp only [gtExt, gtCalls] at hCalls hLookup ⊢
  match sym with
  | 1 =>
    rcases hCalls with ⟨rfl, vp, sp, dq, bs, pa, sa, rfl⟩
    dsimp only [spqrTopRecv_ccTable, spqrTopRecv_ccEntries, ProofLib.V4.CallConvTable.lookup, List.lookup] at hLookup
    cases hLookup
    dsimp only [gtStackOf, ProofLib.Arm64.V4.callConvToCallSig?, topApiEntrySym] at hSig
    cases hSig
    exact FnSpecAt.ofAbiCallOk_sret (ccId := 1) (nArgs := 1) (stackNeed := gtDecSN) (Nat.le_refl _)
      (fun rb => by dsimp only [spqrDecodeStateSpec, topApiRegsOf, aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by dsimp only [spqrDecodeStateSpec, topApiRegsOf, aapcs64GprVals]; exact Entails.rfl)
      (d.decode_state_ok vp sp dq bs pa sa)
  | 2 =>
    rcases hCalls with ⟨rfl, dq, src, rfl⟩
    dsimp only [spqrTopRecv_ccTable, spqrTopRecv_ccEntries, ProofLib.V4.CallConvTable.lookup, List.lookup] at hLookup
    cases hLookup
    dsimp only [gtStackOf, ProofLib.Arm64.V4.callConvToCallSig?, topApiEntrySym] at hSig
    cases hSig
    exact FnSpecAt.ofAbiCallOk (ccId := 2) (nArgs := 3) (nRets := 1) (stackNeed := 16)
      (by dsimp only [memcpyUninitSpec]; decide)
      (fun rb => by dsimp only [memcpyUninitSpec, topApiRegsOf, aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by dsimp only [memcpyUninitSpec, topApiRegsOf, aapcs64GprVals]; exact Entails.rfl)
      (d.memcpy_ok dq src)
  | 4 =>
    rcases hCalls with ⟨rfl, sp, sfp, ch, ep, idx, pa, sa, rfl⟩
    dsimp only [spqrTopRecv_ccTable, spqrTopRecv_ccEntries, ProofLib.V4.CallConvTable.lookup, List.lookup] at hLookup
    cases hLookup
    dsimp only [gtStackOf, ProofLib.Arm64.V4.callConvToCallSig?, topApiEntrySym] at hSig
    cases hSig
    exact FnSpecAt.ofAbiCallOk (ccId := 3) (nArgs := 4) (nRets := 0) (stackNeed := gtCrkSN) (Nat.le_refl _)
      (fun rb => by dsimp only [chainRecvKeySpec, topApiRegsOf, aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by dsimp only [chainRecvKeySpec, topApiRegsOf, aapcs64GprVals]; exact Entails.rfl)
      (d.chain_recv_key_ok sp sfp ch ep idx pa sa)
  | 14 =>
    rcases hCalls with ⟨rfl, sfp, sp, ch, pa, sa, rfl⟩
    dsimp only [spqrTopRecv_ccTable, spqrTopRecv_ccEntries, ProofLib.V4.CallConvTable.lookup, List.lookup] at hLookup
    cases hLookup
    dsimp only [gtStackOf, ProofLib.Arm64.V4.callConvToCallSig?, topApiEntrySym] at hSig
    cases hSig
    exact FnSpecAt.ofAbiCallOk_sret (ccId := 1) (nArgs := 1) (stackNeed := gtCipSN) (Nat.le_refl _)
      (fun rb => by dsimp only [chainIntoPbCallSpec, topApiRegsOf, aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by dsimp only [chainIntoPbCallSpec, topApiRegsOf, aapcs64GprVals]; exact Entails.rfl)
      (d.chain_into_pb_ok sfp sp ch pa sa)
  | 19 =>
    rcases hCalls with ⟨rfl, ovp, sfp, dq, st, pa, sa, rfl⟩
    dsimp only [spqrTopRecv_ccTable, spqrTopRecv_ccEntries, ProofLib.V4.CallConvTable.lookup, List.lookup] at hLookup
    cases hLookup
    dsimp only [gtStackOf, ProofLib.Arm64.V4.callConvToCallSig?, topApiEntrySym] at hSig
    cases hSig
    exact FnSpecAt.ofAbiCallOk (ccId := 6) (nArgs := 2) (nRets := 0) (stackNeed := gtEncSN) (Nat.le_refl _)
      (fun rb => by dsimp only [pqRatchetEncodeToVecSpec, topApiRegsOf, aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by dsimp only [pqRatchetEncodeToVecSpec, topApiRegsOf, aapcs64GprVals]; exact Entails.rfl)
      (d.encode_to_vec_ok ovp sfp dq st pa sa)
  | 20 =>
    rcases hCalls with ⟨rfl, p, st, pa, sa, rfl⟩
    dsimp only [spqrTopRecv_ccTable, spqrTopRecv_ccEntries, ProofLib.V4.CallConvTable.lookup, List.lookup] at hLookup
    cases hLookup
    dsimp only [gtStackOf, ProofLib.Arm64.V4.callConvToCallSig?, topApiEntrySym] at hSig
    cases hSig
    exact FnSpecAt.ofAbiCallOk (ccId := 4) (nArgs := 1) (nRets := 0) (stackNeed := gtDropSN) (Nat.le_refl _)
      (fun rb => by dsimp only [dropGlueSpec, topApiRegsOf, aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by dsimp only [dropGlueSpec, topApiRegsOf, aapcs64GprVals]; exact Entails.rfl)
      (d.drop_pq_state_ok p st pa sa)
  | 22 =>
    rcases hCalls with ⟨rfl, sp, akp, dqAk, ak, dir, cp, pa, sa, rfl⟩
    dsimp only [spqrTopRecv_ccTable, spqrTopRecv_ccEntries, ProofLib.V4.CallConvTable.lookup, List.lookup] at hLookup
    cases hLookup
    dsimp only [gtStackOf, ProofLib.Arm64.V4.callConvToCallSig?, topApiEntrySym] at hSig
    cases hSig
    exact FnSpecAt.ofAbiCallOk (ccId := 11) (nArgs := 6) (nRets := 1) (stackNeed := gtCnSN) (Nat.le_refl _)
      (fun rb => by dsimp only [chainNewSpec, topApiRegsOf, aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by dsimp only [chainNewSpec, topApiRegsOf, aapcs64GprVals]; exact Entails.rfl)
      (d.chain_new_ok sp akp dqAk ak dir cp pa sa)
  | 0 | 3 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 15 | 16 | 17 | 18 | 21 | _ + 23 =>
    exact hCalls.elim

private theorem gtProgLinked [SepPersistent ctx] (d : SpqrGtDeps onExit pl ctx m)
    (hpl : SpqrTopApiPlacement pl) (hcode : ctx ⊢ SpqrTopApiCodeCtx pl) :
    Arm64ProgLinked onExit ctx topApiProg (gtExt pl m) gtStackOf .sysv := by
  unfold topApiProg
  refine (arm64ProgLinked_empty (gtExtSound d)).add (cc := spqrTopRecv_cc) rfl ?_
  intro envCtx hSym hInd hCc hCalls
  have hcode_recv : ctx ⊢ CodeAtomLoaded spqrRecvAtom pl :=
    Entails.trans hcode (AtomSep.sepConj_elim_left _ _)
  have hven := topApiLiveVeneers_of_placement (ctx := ctx) hpl
  have hNoTls : ProofLib.Arm64.V4.fnUsesTlsBase spqrTopRecv_l1 = false := by decide +kernel
  have hlowL1 := ProofLib.Arm64.V4.arm64AtomBridge_abiLowerSoundTermNoTpidrWith_minSp_liveVeneers
    onExit spqrRecvAtom pl ctx spqrTopRecv_ccTable spqrTopRecv_cc spqrTopRecv_hints spqrTopRecv_l1
    envCtx gtMcs (fun desc => gtStackOf desc.sym)
    rfl (by intro l hl; simp only [ProofLib.Arm64.V4.Arm64Loc.aapcs64Preserved, spqrTopRecv_cc, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢; exact hl)
    hNoTls hcode_recv hven spqrTopRecv_atom_ok
    (by intro desc hmem; fin_cases hmem <;> (dsimp only [gtStackOf, topApiEntrySym, gtMcs, gtDecSN, gtCnSN, gtCrkSN, gtCipSN, gtEncSN, gtDropSN, spqrDecodeStatePoolSN, chainRecvKeyPoolSN, pqRatchetEncodeStackNeed]; decide))
    (by
      intro desc calleeCc sig spec hmem hLook hSig hCall
      fin_cases hmem <;> (
        refine ⟨rfl, ?_⟩
        have hFn := hCalls _ _ calleeCc sig spec hLook hSig hCall
        simp only [LinkPlacement.resolveTarget_atom_zero, LinkPlacement.resolveTarget_sym_zero]
        exact hFn))
    (by
      intro desc hmem
      rw [hSym]
      fin_cases hmem <;> (
        simp only [LinkPlacement.resolveTarget_atom_zero, LinkPlacement.resolveTarget_sym_zero]
        change _ + 0#64 = _
        rw [BitVec.add_zero]; rfl))
  have hPersEmp : arm64V4Arch.logic.Persistent emp :=
    (@AtomSep.IPM.instIsPersistentEmp SepProp arm64V4Arch.logic).1
  have hlowL2 := hlowL1.of_refines (fnHi := spqrTopRecv_l2)
    (ctxRef := emp) (hPers := hPersEmp)
    (ProofLib.V4.L2.raiseFn_meta .erased spqrTopRecv_l1 .default).2.2
    (by sep_perm)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased emp hPersEmp
      spqrTopRecv_l1 .default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch emp)
      (by intro _ _ h; dsimp only [ProofLib.V4.L2.rawTableLookup, ProofLib.V4.L2.L2Hints.default] at h; cases h))
  have hEntry : (gtExt pl m).symAddr topApiEntrySym = pl.atomAddr spqrRecvAtom.id := rfl
  have hStk : gtStackOf topApiEntrySym = spqrTopRecv_hints.frameSize + gtMcs := rfl
  rw [hEntry, hStk]
  have hlowMin : ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidrWithMin onExit
      (pl.atomAddr spqrRecvAtom.id) ctx envCtx spqrTopRecv_cc
      (spqrTopRecv_hints.frameSize + gtMcs) .sysv TopApiAbOk spqrTopRecv_l2 := by
    unfold ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidrWithMin at hlowL2 ⊢
    intro tp rb cap post tailPost hsp hcap hspMin
    obtain ⟨ab, hLay, hReach⟩ := hlowL2 tp rb cap post tailPost hsp hcap hspMin
    refine ⟨ab, ?_, hReach⟩
    unfold ProofLib.Arm64.V4.FrameChunksAbLayoutMin at hLay
    obtain ⟨sp0, hsp0_al, hsp0_min, hab_eq⟩ := hLay
    unfold TopApiAbOk
    have hab0 : ab 0 = sp0 - 4992#64 := by
      rw [hab_eq]
      change sp0 + 0xffffffffffffec80#64 = sp0 - 4992#64
      bv_solve
    rw [hab0]
    have hsp0_ge : 4992 + gtMcs ≤ sp0.toNat := hsp0_min (by decide)
    have hgtPos : 0 < gtMcs := by decide
    refine ⟨?_, ?_, ?_⟩ <;> bv_solve
  exact hlowMin.to_with ⟨fun _ => 0x10000#64, by unfold TopApiAbOk; decide⟩

end GtCalleeDefs

/-! ## 3. Local Pure Byte-Splitting Helpers -/

private theorem ptsTo_split_len {p : BitVec 64} {bs : Bytes} (k : Nat) (hk : k ≤ bs.length)
    (hlen : bs.length ≤ 2 ^ 64) :
    ptsTo p .full bs = (ptsTo p .full (bs.take k) ∗ ptsTo (p + BitVec.ofNat 64 k) .full (bs.drop k)) := by
  have heq : bs = bs.take k ++ bs.drop k := (List.take_append_drop k bs).symm
  have hkt : (bs.take k).length = k := by simp [List.length_take]; omega
  conv_lhs => rw [heq]
  rw [ptsTo_append (by rw [← List.length_append, ← heq]; exact hlen), hkt]

private theorem ptsTo_take16_eq_leBytes128 {bs : Bytes} (h : bs.length = 16) :
    bs = leBytes128 (word128OfBytesLE bs 0) := by
  have h1 := leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)
  simp only [List.drop_zero, List.take_of_length_le (Nat.le_of_eq h)] at h1; exact h1.symm

private def ptsTo16Chain (base : BitVec 64) (off : Nat) (bs : Bytes) : Nat → SepProp
  | 0 => emp
  | 1 => ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE bs 0))
  | n + 2 => ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
      ptsTo16Chain base (off + 16) (bs.drop 16) (n + 1)

private theorem ptsTo_split16_chain (base : BitVec 64) :
    ∀ (n off : Nat) (bs : Bytes), 0 < n → 16 * n ≤ 2 ^ 64 → bs.length = 16 * n →
      ptsTo (base + BitVec.ofNat 64 off) .full bs = ptsTo16Chain base off bs n
  | 0, _, _, h, _, _ => absurd h (by omega)
  | 1, off, bs, _, _, hlen => by simp only [ptsTo16Chain]; rw [← ptsTo_take16_eq_leBytes128 (by omega)]
  | n + 2, off, bs, _, hmax, hlen => by
      simp only [ptsTo16Chain]
      rw [ptsTo_split_len 16 (by omega) (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
        ← ptsTo_take16_eq_leBytes128 (bs := bs.take 16) (by simp; omega),
        ptsTo_split16_chain base (n + 1) (off + 16) (bs.drop 16) (by omega) (by omega)
          (by rw [List.length_drop, hlen]; omega)]

private def uninitChain (base : BitVec 64) (off : Nat) : List Nat → SepProp
  | [] => emp
  | [s] => ptsToUninit (base + BitVec.ofNat 64 off) s
  | s :: ss => ptsToUninit (base + BitVec.ofNat 64 off) s ∗ uninitChain base (off + s) ss

private theorem uninit_split_chain (base : BitVec 64) (off : Nat) :
    ∀ (ss : List Nat), ss ≠ [] → ss.sum ≤ 2 ^ 64 →
      ptsToUninit (base + BitVec.ofNat 64 off) ss.sum ⊢ uninitChain base off ss
  | [], h, _ => absurd rfl h
  | [_], _, _ => by simp only [List.sum_cons, List.sum_nil, Nat.add_zero, uninitChain]; exact Entails.rfl
  | s :: s2 :: ss, _, hsum => by
      dsimp only [uninitChain, List.sum_cons] at hsum ⊢
      exact Entails.trans (uninit_split_off base off s (s2 + ss.sum) hsum)
        (sepConj_mono_right _ (uninit_split_chain base (off + s) (s2 :: ss)
          (List.cons_ne_nil _ _) (by dsimp only [List.sum_cons]; omega)))

private theorem uninit_merge_chain (base : BitVec 64) (off : Nat) :
    ∀ (ss : List Nat), ss ≠ [] → ss.sum ≤ 2 ^ 64 →
      uninitChain base off ss ⊢ ptsToUninit (base + BitVec.ofNat 64 off) ss.sum
  | [], h, _ => absurd rfl h
  | [_], _, _ => by simp only [List.sum_cons, List.sum_nil, Nat.add_zero, uninitChain]; exact Entails.rfl
  | s :: s2 :: ss, _, hsum => by
      dsimp only [uninitChain, List.sum_cons] at hsum ⊢
      exact Entails.trans (sepConj_mono_right _ (uninit_merge_chain base (off + s) (s2 :: ss)
        (List.cons_ne_nil _ _) (by dsimp only [List.sum_cons]; omega)))
        (uninit_merge_off base off s (s2 + ss.sum) hsum)

private theorem uninit_split_chain0 (base : BitVec 64) (ss : List Nat) (h : ss ≠ []) (hsum : ss.sum ≤ 2 ^ 64) :
    ptsToUninit base ss.sum ⊢ uninitChain base 0 ss := by
  have h0 := uninit_split_chain base 0 ss h hsum
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h0

private theorem uninit_merge_chain0 (base : BitVec 64) (ss : List Nat) (h : ss ≠ []) (hsum : ss.sum ≤ 2 ^ 64) :
    uninitChain base 0 ss ⊢ ptsToUninit base ss.sum := by
  have h0 := uninit_merge_chain base 0 ss h hsum
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h0

private theorem forget_2_q128_u64 (base : BitVec 64) (off : Nat) (w16 : BitVec 128) (w8 : BitVec 64) :
    (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 w16) ∗
      ptsToU64 (base + BitVec.ofNat 64 (off + 16)) .full w8) ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 off) 24 :=
  Entails.trans (sepConj_mono (forget_q128 _ w16) (forget_u64 _ w8))
    (Entails.trans (bupd_sepConj _ _) (bupd_mono (uninit_merge_off base off 16 8 (by decide))))

private theorem forget_3_u64_q128_u64 (base : BitVec 64) (off : Nat)
    (w0 : BitVec 64) (w16 : BitVec 128) (w8 : BitVec 64) :
    (ptsToU64 (base + BitVec.ofNat 64 off) .full w0 ∗
      ptsTo (base + BitVec.ofNat 64 (off + 8)) .full (leBytes128 w16) ∗
      ptsToU64 (base + BitVec.ofNat 64 (off + 24)) .full w8) ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 off) 32 :=
  Entails.trans (sepConj_mono (forget_u64 _ w0) (forget_2_q128_u64 base (off + 8) w16 w8))
    (Entails.trans (bupd_sepConj _ _) (bupd_mono (uninit_merge_off base off 8 24 (by decide))))

private theorem forget_3_q128 (base : BitVec 64) (off : Nat) (a b c : BitVec 128) :
    (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 a) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 16)) .full (leBytes128 b) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 32)) .full (leBytes128 c)) ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 off) 48 :=
  Entails.trans
    (sepConj_mono (forget_q128 _ a)
      (Entails.trans (sepConj_mono (forget_q128 _ b) (forget_q128 _ c))
        (Entails.trans (bupd_sepConj _ _) (bupd_mono (uninit_merge_off base (off + 16) 16 16 (by decide))))))
    (Entails.trans (bupd_sepConj _ _) (bupd_mono (uninit_merge_off base off 16 32 (by decide))))

local macro "v5_uninit_apply" h:term : tactic =>
  `(tactic| (have h_u := $h (by decide) (by decide)
             dsimp only [uninitChain, List.sum_cons, List.sum_nil] at h_u
             simp only [Nat.add_zero, Nat.reduceAdd, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h_u
             refine Entails.trans (by sep_apply h_u; sep_perm) ?_; clear h_u))
local macro "v5_uninit_split" b:term "," o:term "," ss:term : tactic => `(tactic| v5_uninit_apply uninit_split_chain $b $o $ss)
local macro "v5_uninit_split0" b:term "," ss:term : tactic => `(tactic| v5_uninit_apply uninit_split_chain0 $b $ss)
local macro "v5_uninit_merge" b:term "," o:term "," ss:term : tactic => `(tactic| v5_uninit_apply uninit_merge_chain $b $o $ss)
local macro "v5_uninit_merge0" b:term "," ss:term : tactic => `(tactic| v5_uninit_apply uninit_merge_chain0 $b $ss)

private theorem spqrByteVec_split_16_8 (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (bs : Bytes) :
    SpqrByteVecOwn block ptr .full bs ⊢
      ∃ₛ (w16 : BitVec 128) (w8 : BitVec 64) (H : SepProp),
        ⌜(∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
          (ptsTo dst .full (leBytes128 w16) ∗ ptsToU64 (dst + 16#64) .full w8 ∗ H) ⊢
            SpqrByteVecOwn block dst .full bs)⌝ ∗
        ptsTo ptr .full (leBytes128 w16) ∗ ptsToU64 (ptr + 16#64) .full w8 ∗ H := by
  unfold SpqrByteVecOwn
  refine sepExists_elim fun cap => sepExists_elim fun buf => pure_sepConj_elim_left fun ⟨hb, hle, hcap, hnz, hbb⟩ => ?_
  let b16 : Bytes := leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 buf
  let w16 : BitVec 128 := word128OfBytesLE b16 0
  have hw16 : leBytes128 w16 = b16 := (ptsTo_take16_eq_leBytes128 (by simp [b16, leBytes64_length])).symm
  let H := if cap = 0 then emp else ptsTo buf .full bs ∗
    ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap
  refine Entails.trans ?_ (sepExists_intro _ w16)
  refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 bs.length))
  refine Entails.trans ?_ (sepExists_intro _ H)
  refine pure_sepConj_intro_left (fun dst hdst => ?_) ?_
  · refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ buf)
    refine pure_sepConj_intro_left ⟨hdst, hle, hcap, hnz, hbb⟩ ?_
    rw [hw16, ptsTo_append (by simp [leBytes64_length]), leBytes64_length]
    change (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full buf) ∗
      ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ H ⊢ _
    simp only [H, ↓reduceIte]; sep_frame
  · rw [hw16, ptsTo_append (by simp [leBytes64_length]), leBytes64_length]
    simp only [H, ↓reduceIte]; sep_frame

/-! ## 4. Straight-Line V5 Proof of `spqr::recv` on `spqrV1Init` + `forgedPqRatchet` -/

private structure GtEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl) (pqrKey : BitVec 256) where
  ab : AllocaId → BitVec 64
  hab : TopApiAbOk ab
  stateVecPtr : BitVec 64
  msgVecPtr : BitVec 64
  sretPtr : BitVec 64
  dqSt : Dfrac
  dqMsg : Dfrac
  hst_al : stateVecPtr.toNat % 8 = 0
  hst_bnd : stateVecPtr.toNat + 24 ≤ 2 ^ 64
  hsret_bnd : sretPtr.toNat + 0x30 ≤ 2 ^ 64
  hstate_lt32 : (spqrInit pqrKey).length < 2 ^ 32
  hrel : RecvRelocFacts spqrF m.Block

section GtVDec

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {m : MallocngIface onExit pl} {pqrKey : BitVec 256}

private abbrev GtEnv.ab0 (e : GtEnv (ctx := ctx) m pqrKey) : BitVec 64 := e.ab 0

private noncomputable def GtEnv.frame (e : GtEnv (ctx := ctx) m pqrKey) : SepProp :=
  ctx ∗ SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt (spqrInit pqrKey) ∗
  SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg forgedPqRatchet

private noncomputable def GtEnv.frameNoMsg (e : GtEnv (ctx := ctx) m pqrKey) : SepProp :=
  ctx ∗ SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt (spqrInit pqrKey)

private noncomputable def GtEnv.post (e : GtEnv (ctx := ctx) m pqrKey) : SepProp :=
  e.frame ∗
  RecvResultOwn m.Block e.sretPtr .full
    (recv (spqrDeps spqrF spqrK) (spqrHkdfWith spqrF) (spqrInit pqrKey) forgedPqRatchet) ∗
  (∃ₛ pa' sa' : Nat, ⌜gtMP - gtMP ≤ pa' ∧ gtMS - gtMS ≤ sa'⌝ ∗ m.Heap pa' sa')

private noncomputable abbrev GtEnv.retPost (e : GtEnv (ctx := ctx) m pqrKey) : List Val → SepProp :=
  fun rets => |==> (⌜rets = []⌝ ∗ e.post ∗ midAllocaRes arm64V4Arch.logic spqrTopRecv_l2.allocas e.ab)

private noncomputable abbrev GtEnv.ctxBlock (e : GtEnv (ctx := ctx) m pqrKey) :
    MidBlockCtx arm64V4Arch .erased :=
  { prog := topApiProg
    ext := gtExt pl m
    cfg := {}
    onExit := fun o _ => onExit o
    fn := spqrTopRecv_l2
    ab := e.ab
    post := e.retPost
    tailPost := e.retPost }

private noncomputable abbrev GtWP (e : GtEnv (ctx := ctx) m pqrKey)
    (b : BlockId) (args : List Val) : SepProp :=
  e.ctxBlock.wpBlk b args

private theorem GtEnv.ab0_ok (e : GtEnv (ctx := ctx) m pqrKey) :
    e.ab0 ≠ 0#64 ∧ e.ab0.toNat % 8 = 0 ∧ e.ab0.toNat + 4896 < 2 ^ 64 :=
  ⟨e.hab.1, by dsimp only [GtEnv.ab0]; have := e.hab.2.1; omega, e.hab.2.2⟩

private theorem GtEnv.ab0_bnd (e : GtEnv (ctx := ctx) m pqrKey) : e.ab0.toNat + 4896 ≤ 2 ^ 64 := by
  have h := e.ab0_ok.2.2; omega

private theorem GtEnv.ab0_off_nz (e : GtEnv (ctx := ctx) m pqrKey) (off : Nat) (h : off ≤ 4896 := by decide) :
    e.ab0 + BitVec.ofNat 64 off ≠ 0#64 := by
  have ⟨hnz, _, hb⟩ := e.ab0_ok
  intro heq
  have h0 : (e.ab0 + BitVec.ofNat 64 off).toNat = 0 := by rw [heq]; rfl
  have hnz' : 0 < e.ab0.toNat := Nat.pos_of_ne_zero fun hz =>
    hnz (BitVec.eq_of_toNat_eq (by simpa using hz))
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h0; omega

private theorem GtEnv.ab0_off_al8 (e : GtEnv (ctx := ctx) m pqrKey) (off : Nat)
    (hal : off % 8 = 0 := by decide) (h : off ≤ 4896 := by decide) :
    (e.ab0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have ⟨_, ha, hb⟩ := e.ab0_ok
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := off) (by omega),
    Nat.mod_eq_of_lt (a := e.ab0.toNat + off) (by omega)]; omega

private theorem GtEnv.ab0_off_bnd (e : GtEnv (ctx := ctx) m pqrKey) (off sz : Nat)
    (h : off + sz ≤ 4896 := by decide) :
    (e.ab0 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have ⟨_, _, hb⟩ := e.ab0_ok
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem gt_exit_b51_bupd (e : GtEnv (ctx := ctx) m pqrKey) {P : SepProp} (pa' sa' : Nat)
    (h : P ⊢ |==> (e.frame ∗ ptsToUninit e.ab0 4896 ∗
      RecvResultOwn m.Block e.sretPtr .full
        (recv (spqrDeps spqrF spqrK) (spqrHkdfWith spqrF) (spqrInit pqrKey) forgedPqRatchet) ∗
      m.Heap pa' sa')) : P ⊢ GtWP e 51 [] := by
  prog_enter
  prog_steps_block
  dsimp only [GtEnv.retPost, GtEnv.post, midAllocaRes]
  rw [spqrTopRecv_l2_allocas]
  dsimp only [ProofLib.Core.V5.midAllocaResAux, arm64V4Arch]
  refine Entails.trans h (bupd_mono ?_)
  change _ ⊢ ⌜([] : List Val) = []⌝ ∗ _ ∗ (⌜(e.ab 0).toNat + 4896 ≤ 2 ^ 64⌝ ∗ ptsToUninit (e.ab 0) 4896 ∗ emp)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepConj_mono
    (sepConj_mono_right _ (sepConj_mono_right _
      (Entails.trans (pure_sepConj_intro_left (⟨by omega, by omega⟩ : gtMP - gtMP ≤ pa' ∧ gtMS - gtMS ≤ sa') Entails.rfl)
        (Entails.trans
          (sepExists_intro (fun sa' => ⌜gtMP - gtMP ≤ pa' ∧ gtMS - gtMS ≤ sa'⌝ ∗ m.Heap pa' sa') sa')
          (sepExists_intro (fun pa' => ∃ₛ sa', ⌜gtMP - gtMP ≤ pa' ∧ gtMS - gtMS ≤ sa'⌝ ∗ m.Heap pa' sa') pa')))))
    (pure_sepConj_intro_left e.ab0_bnd (by rw [sepConj_emp]; exact Entails.rfl)))
  sep_perm

private theorem mid32_split_eq (st8 rk8 : BitVec 64) (rk16 : BitVec 128) (p : BitVec 64) :
    let mid32 : Bytes := leBytes64 st8 ++ leBytes128 rk16 ++ leBytes64 rk8
    (ptsToU64 p .full st8 ∗ ptsTo (p + 8#64) .full (leBytes128 rk16) ∗ ptsToU64 (p + 24#64) .full rk8) =
    (ptsTo p .full (leBytes128 (word128OfBytesLE (mid32.take 16) 0)) ∗
      ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE (mid32.drop 16) 0))) := by
  intro mid32
  have hmid32 : mid32.length = 32 := by simp [mid32, leBytes64_length, leBytes128_length]
  have hj : (ptsToU64 p .full st8 ∗ ptsTo (p + 8#64) .full (leBytes128 rk16) ∗
      ptsToU64 (p + 24#64) .full rk8) = ptsTo p .full mid32 := by
    dsimp only [mid32, ptsToU64]
    rw [ptsTo_append (by simp [leBytes64_length, leBytes128_length]),
      ptsTo_append (by simp [leBytes64_length, leBytes128_length]),
      List.length_append, leBytes64_length, leBytes128_length, sepConj_assoc]
  rw [hj, ptsTo_split_len 16 (by omega) (by omega),
    ← ptsTo_take16_eq_leBytes128 (bs := mid32.take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := mid32.drop 16) (by simp; omega)]

private theorem gt_sret_pack (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (hsret : sretPtr.toNat + 0x30 ≤ 2 ^ 64) (encOut : Bytes)
    (st16 rk16 : BitVec 128) (st8 rk8 : BitVec 64) (H_st H_rk : SepProp)
    (hstPack : ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full (leBytes128 st16) ∗ ptsToU64 (dst + 16#64) .full st8 ∗ H_st) ⊢
        SpqrByteVecOwn block dst .full encOut)
    (hrkPack : ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full (leBytes128 rk16) ∗ ptsToU64 (dst + 16#64) .full rk8 ∗ H_rk) ⊢
        SpqrByteVecOwn block dst .full []) :
    (ptsTo sretPtr .full (leBytes128 st16) ∗
      ptsTo (sretPtr + 0x10#64) .full (leBytes128 (word128OfBytesLE ((leBytes64 st8 ++ leBytes128 rk16 ++ leBytes64 rk8).take 16) 0)) ∗
      ptsTo (sretPtr + 0x20#64) .full (leBytes128 (word128OfBytesLE ((leBytes64 st8 ++ leBytes128 rk16 ++ leBytes64 rk8).drop 16) 0)) ∗
      H_st ∗ H_rk) ⊢
    RecvResultOwn block sretPtr .full (.ok { state := encOut, key := some [] }) := by
  let mid32 : Bytes := leBytes64 st8 ++ leBytes128 rk16 ++ leBytes64 rk8
  have h16_mid :
      (ptsTo (sretPtr + 0x10#64) .full (leBytes128 (word128OfBytesLE (mid32.take 16) 0)) ∗
        ptsTo (sretPtr + 0x20#64) .full (leBytes128 (word128OfBytesLE (mid32.drop 16) 0))) =
      (ptsToU64 (sretPtr + 16#64) .full st8 ∗ ptsTo (sretPtr + 0x18#64) .full (leBytes128 rk16) ∗
        ptsToU64 (sretPtr + 0x28#64) .full rk8) := by
    have h := (mid32_split_eq st8 rk8 rk16 (sretPtr + 0x10#64)).symm
    simp only [BitVec.add_assoc] at h; exact h
  have ha_28 : (sretPtr + 0x18#64) + 16#64 = sretPtr + 0x28#64 := by rw [BitVec.add_assoc]; rfl
  have hsbnd2 : (sretPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine Entails.trans (by
    change (ptsTo sretPtr .full (leBytes128 st16) ∗
      ptsTo (sretPtr + 0x10#64) .full (leBytes128 (word128OfBytesLE (mid32.take 16) 0)) ∗
      ptsTo (sretPtr + 0x20#64) .full (leBytes128 (word128OfBytesLE (mid32.drop 16) 0)) ∗ H_st ∗ H_rk) ⊢ _
    rw [ha_28, ← sepConj_assoc (ptsTo (sretPtr + 0x10#64) _ _), h16_mid]; sep_perm : _ ⊢
    (ptsTo sretPtr .full (leBytes128 st16) ∗ ptsToU64 (sretPtr + 16#64) .full st8 ∗ H_st) ∗
    (ptsTo (sretPtr + 0x18#64) .full (leBytes128 rk16) ∗ ptsToU64 ((sretPtr + 0x18#64) + 16#64) .full rk8 ∗ H_rk)) ?_
  exact Entails.trans (sepConj_mono (hstPack sretPtr (by omega)) (hrkPack (sretPtr + 0x18#64) hsbnd2))
    (pack_recvResult_ok_full block sretPtr encOut (some []) hsret)

local macro "v5_sep_apply" h:term : tactic =>
  `(tactic| refine Entails.trans (by sep_apply $h; exact Entails.rfl) ?_)

local macro "v5_ex" x:ident : tactic =>
  `(tactic| (refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) ?_
             refine sepExists_elim fun $x => ?_))

local macro "v5_pure" h:ident : tactic =>
  `(tactic| (refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
             refine pure_sepConj_elim_left fun $h => ?_))

private theorem entails_bupd_elim_of_sep {A B F Q : SepProp} [hE : AtomSep.IPM.ElimBupd Q]
    (h : A ⊢ |==> B) (hQ : (B ∗ F) ⊢ Q) : (A ∗ F) ⊢ Q := by
  exact Entails.trans (sepConj_mono_left F h)
    (Entails.trans (AtomSep.bupd_frame_r B F)
      (Entails.trans (bupd_mono hQ) hE.elim_bupd))

local macro "v5_bupd_apply" h:term : tactic =>
  `(tactic| (refine Entails.trans (by sep_frame; exact Entails.rfl) (entails_bupd_elim_of_sep $h ?_)))

section
set_option maxHeartbeats 400000
private theorem gt_b77 (e : GtEnv (ctx := ctx) m pqrKey) (w : ForgedSpqrWitness spqrF spqrK pqrKey)
    {preVnWord : BitVec 64} {pa sa : Nat}
    {rk16 : BitVec 128} {rk8 : BitVec 64} {H_rk : SepProp}
    (hrkPack : ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full (leBytes128 rk16) ∗ ptsToU64 (dst + 16#64) .full rk8 ∗ H_rk) ⊢
        SpqrByteVecOwn m.Block dst .full [])
    (hpa : gtCipP w.ch0 + pqRatchetEncodePhysNeed w.stOut ≤ pa)
    (hsa : gtCipS w.ch0 + pqRatchetEncodeSlotsNeed w.stOut ≤ sa) (hpa_le : pa ≤ gtMP) :
    (e.frame ∗ OptVnWordOwn m.Block (e.ab 0) preVnWord (some w.vn) ∗
      ptsToUninit (e.ab 0 + 0x30#64) 0x50 ∗ V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full w.v1pb ∗
      ptsToUninit (e.ab 0 + 0x160#64) 0x160 ∗ ChainOwn m.Block (e.ab 0 + 0x2c0#64) .full w.ch0 ∗
      ptsToUninit (e.ab 0 + 0x318#64) 0x478 ∗
      ptsToU64 (e.ab 0 + 0x790#64) .full 0#64 ∗ ptsTo (e.ab 0 + 0x798#64) .full (leBytes128 rk16) ∗
      ptsToU64 (e.ab 0 + 0x7a8#64) .full rk8 ∗ ptsToUninit (e.ab 0 + 0x7b0#64) 0x3a0 ∗
      ptsTo (e.ab 0 + 0xb50#64) .full (leBytes128 rk16) ∗ ptsToU64 (e.ab 0 + 0xb60#64) .full rk8 ∗ H_rk ∗
      ptsToUninit (e.ab 0 + 0xb68#64) 0x7b8 ∗ ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) ⊢
    GtWP e 77 [.int .w64 e.sretPtr, .int .w64 (e.ab 0 + 1936#64), .int .w64 (e.ab 0 + 2896#64)] := by
  prog_enter
  v5_bupd_apply (forget_3_u64_q128_u64 (e.ab 0) 0x790 0#64 rk16 rk8)
  v5_uninit_split (e.ab 0), 0x318, [0x58, 0x10, 0x8, 0x408]
  v5_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x20 0x3a0 (by decide))
  v5_uninit_split (e.ab 0), 0x790, [0x30, 0x50, 0xe0, 0x260]
  prog_steps_block
  v5_bupd_apply (forget_2_q128_u64 (e.ab 0) 0xb50 rk16 rk8)
  v5_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x18 0x7b8 (by decide))
  have hch_max : 112 * w.ch0.links.length ≤ MAX_MALLOC_REQ :=
    opt_req_le_max_of_phys_avail (pa := gtMP) (by dsimp only [gtCipP] at hpa; omega)
      (by unfold gtMP SPQR_SHARED_MARGINAL_PHYS MAX_MALLOC_REQ; omega)
  have hCipCall := gtExt_chainIntoPb (pl := pl) (m := m) (e.ab 0 + 0x2c0#64) (e.ab 0 + 0x7c0#64) w.ch0 pa sa
  dsimp only [topApiV4Sret1Spec] at hCipCall
  prog_ext_call! hCipCall => _
  · exact ⟨rfl, rfl, e.ab0_off_bnd 0x2c0 0x58, e.ab0_off_al8 0x2c0,
      e.ab0_off_bnd 0x7c0 0x50, e.ab0_off_al8 0x7c0, hch_max, by omega, by omega⟩
  v5_ex pa1; v5_ex sa1; v5_pure hpa1_hsa1
  obtain ⟨hpa1, hsa1⟩ := hpa1_hsa1
  v5_sep_apply (optVnWord_to_pb m.Block (e.ab 0) preVnWord (some w.vn))
  v5_sep_apply (e.hrel.reloc_vn (some w.vn) (e.ab 0) (by have h := e.ab0_bnd; dsimp only [GtEnv.ab0] at h; omega))
  v5_ex vnBs; v5_ex H_vn; v5_pure hvn_all
  obtain ⟨hvnLen, hvnRepack⟩ := hvn_all
  v5_sep_apply (e.hrel.reloc_v1_pb w.v1pb (e.ab 0 + 0x80#64) (e.ab0_off_bnd 0x80 0xe0))
  v5_ex v1Bs; v5_ex H_v1; v5_pure hv1_all
  obtain ⟨hv1Len, hv1Repack⟩ := hv1_all
  have hvn_base : ptsTo (e.ab 0) .full vnBs = ptsTo (e.ab 0 + BitVec.ofNat 64 0) .full vnBs := by
    simp only [BitVec.add_zero]
  have h48 : ∀ off : Nat, ptsTo (e.ab 0 + BitVec.ofNat 64 off) .full vnBs = ptsTo16Chain (e.ab 0) off vnBs 3 :=
    fun off => ptsTo_split16_chain (e.ab 0) 3 off vnBs (by decide) (by decide) hvnLen
  have h224 : ∀ off : Nat, ptsTo (e.ab 0 + BitVec.ofNat 64 off) .full v1Bs = ptsTo16Chain (e.ab 0) off v1Bs 14 :=
    fun off => ptsTo_split16_chain (e.ab 0) 14 off v1Bs (by decide) (by decide) hv1Len
  have hs0 := h48 0; have hs80 := h224 0x80
  simp only [ptsTo16Chain, List.drop_drop, Nat.reduceAdd] at hs0 hs80
  conv_lhs => rw [hvn_base, hs0, hs80]
  v5_uninit_split (e.ab 0), 0x790, [0x10, 0x10, 0x10]
  v5_uninit_split (e.ab 0), 0x810,
    [0x10, 0x10, 0x10, 0x10, 0x10, 0x10, 0x10, 0x10, 0x10, 0x10, 0x10, 0x10, 0x10, 0x10]
  prog_steps_block
  conv_lhs => dsimp only [Val.encodeLE]
  have hr0 : ptsTo16Chain (e.ab 0) 0 vnBs 3 ⊢ ptsTo (e.ab 0) .full vnBs :=
    Entails.of_eq (by rw [← h48 0, hvn_base])
  have hr790 : ptsTo16Chain (e.ab 0) 0x790 vnBs 3 ⊢ ptsTo (e.ab 0 + 0x790#64) .full vnBs :=
    Entails.of_eq (h48 0x790).symm
  have hr80 : ptsTo16Chain (e.ab 0) 0x80 v1Bs 14 ⊢ ptsTo (e.ab 0 + 0x80#64) .full v1Bs :=
    Entails.of_eq (h224 0x80).symm
  have hr810 : ptsTo16Chain (e.ab 0) 0x810 v1Bs 14 ⊢ ptsTo (e.ab 0 + 0x810#64) .full v1Bs :=
    Entails.of_eq (h224 0x810).symm
  simp only [ptsTo16Chain, List.drop_drop, Nat.reduceAdd] at hr0 hr790 hr80 hr810
  v5_sep_apply hr0; v5_sep_apply hr790; v5_sep_apply hr80; v5_sep_apply hr810
  v5_bupd_apply (forget_ptsTo hvnLen (p := e.ab 0))
  v5_bupd_apply (forget_ptsTo hv1Len (p := e.ab 0 + 0x80#64))
  v5_sep_apply (hvnRepack (e.ab 0 + 0x790#64) (e.ab0_off_bnd 0x790 48))
  v5_sep_apply (hv1Repack (e.ab 0 + 0x810#64) (e.ab0_off_bnd 0x810 0xe0))
  v5_uninit_merge0 (e.ab 0), [0x30, 0x50, 0xe0, 0x160, 0x58, 0x58]
  have hpack_pq :
      (OptVersionNegotiationPBOwn m.Block (e.ab 0 + 0x790#64) .full (some w.vn) ∗
        ChainPBOwn m.Block (e.ab 0 + 0x7c0#64) .full w.ch0.intoPb ∗
        V1StatePBOwn m.Block (e.ab 0 + 0x810#64) .full w.v1pb) ⊢
      PqRatchetStatePBOwn m.Block (e.ab 0 + 0x790#64) .full w.stOut := by
    refine Entails.trans ?_ (pqRatchetState_pack_3 m.Block (e.ab 0 + 0x790#64) w.stOut (e.ab0_off_bnd 0x790 0x160))
    rw [w.hstOut_eq]; simp only [OptChainPBOwn, OptPqRatchetInnerPBOwn, BitVec.add_assoc]; exact Entails.rfl
  v5_sep_apply hpack_pq
  v5_uninit_split (e.ab 0), 0xb50, [0x18, 0x10, 0x8, 0x7a0]
  have henc_len : (encodeState w.stOut).length < 2 ^ 62 := recv_encode_len_lt spqrF spqrK e.hstate_lt32 w.hrecv
  have hEncCall := gtExt_encodeToVec (pl := pl) (m := m) (e.ab 0 + 0xb50#64) (e.ab 0 + 0x790#64) .full w.stOut pa1 sa1
  dsimp only [topApiV4GprSpec] at hEncCall
  prog_ext_call! hEncCall => _
  · exact ⟨rfl, rfl, e.ab0_off_bnd 0xb50 24, e.ab0_off_al8 0xb50,
      e.ab0_off_bnd 0x790 0x160, e.ab0_off_al8 0x790, henc_len, by omega, by omega⟩
  v5_ex pa2; v5_ex sa2; v5_pure hpa2_hsa2
  obtain ⟨_, _⟩ := hpa2_hsa2
  v5_sep_apply (spqrByteVec_split_16_8 m.Block (e.ab 0 + 0xb50#64) (encodeState w.stOut))
  v5_ex st16; v5_ex st8; v5_ex H_st; v5_pure hstPack
  conv_lhs => simp only [BitVec.add_assoc]
  prog_steps_block
  conv_lhs => dsimp only [Val.encodeLE]
  let mid32 : Bytes := leBytes64 st8 ++ leBytes128 rk16 ++ leBytes64 rk8
  have hmid_eq :
      (ptsToU64 (e.ab 0 + 0xb60#64) .full st8 ∗
        ptsTo (e.ab 0 + 0xb68#64) .full (leBytes128 rk16) ∗
        ptsToU64 (e.ab 0 + 0xb78#64) .full rk8) =
      (ptsTo (e.ab 0 + 0xb60#64) .full (leBytes128 (word128OfBytesLE (mid32.take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xb70#64) .full (leBytes128 (word128OfBytesLE (mid32.drop 16) 0))) := by
    have h := mid32_split_eq st8 rk8 rk16 (e.ab 0 + 0xb60#64)
    simp only [BitVec.add_assoc] at h
    exact h
  v5_sep_apply (Entails.of_eq hmid_eq)
  v5_uninit_split0 e.sretPtr, [0x10, 0x10, 0x10]
  prog_steps_block
  have hDropCall := gtExt_dropPqState (pl := pl) (m := m) (e.ab 0 + 0x790#64) w.stOut pa2 sa2
  prog_ext_call hDropCall
  · dsimp only [topApiV4GprSpec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
      ProofLib.Arm64.V4.Bridges.matchGprList, dropGlueSpec, topApiRegsOf,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
    refine Entails.trans (by sep_perm : _ ⊢
      (PqRatchetStatePBOwn m.Block (e.ab 0 + 0x790#64) .full w.stOut ∗ m.Heap pa2 sa2) ∗ _) ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, e.ab0_off_bnd 0x790 0x160⟩ Entails.rfl)
  intro rets
  conv_lhs =>
    dsimp only [topApiV4GprSpec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
      ProofLib.Arm64.V4.Bridges.matchGprList]
  refine Entails.trans (sepConj_mono_left _ ProofLib.Arm64.V5.matchGprList_0_elim) ?_
  v5_pure hrets; subst hrets
  conv_lhs => dsimp only [dropGlueSpec]
  v5_ex pa3; v5_pure _hpa3
  conv_rhs => dsimp only [wpOps, wpTerm, envGetList, List.map]
  conv_lhs => dsimp only [Val.encodeLE, Val.as128]
  v5_sep_apply (gt_sret_pack m.Block e.sretPtr e.hsret_bnd (encodeState w.stOut)
    st16 rk16 st8 rk8 H_st H_rk hstPack hrkPack)
  conv_lhs => rw [← w.hrecv]
  refine gt_exit_b51_bupd e pa3 sa2 ?_
  have hf1 : (ptsTo (e.ab 0 + 0x370#64) .full (leBytes128 rk16) ∗
      ptsTo (e.ab 0 + 0x380#64) .full (leBytes64 rk8)) ⊢ |==> ptsToUninit (e.ab 0 + 0x370#64) 0x18 :=
    forget_2_q128_u64 (e.ab 0) 0x370 rk16 rk8
  have hf2 := forget_3_q128 (e.ab 0) 0xb50 st16
    (word128OfBytesLE (mid32.take 16) 0) (word128OfBytesLE (mid32.drop 16) 0)
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
      ((ptsTo (e.ab 0 + 0x370#64) .full (leBytes128 rk16) ∗ ptsTo (e.ab 0 + 0x380#64) .full (leBytes64 rk8)) ∗
       (ptsTo (e.ab 0 + 0xb50#64) .full (leBytes128 st16) ∗
        ptsTo (e.ab 0 + 0xb60#64) .full (leBytes128 (word128OfBytesLE (mid32.take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xb70#64) .full (leBytes128 (word128OfBytesLE (mid32.drop 16) 0)))) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono hf1 hf2) (bupd_sepConj _ _))) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)
  v5_uninit_merge0 (e.ab 0), [0x370, 0x18, 0x408, 0x160, 0x260, 0x30, 0x7a0]
  dsimp only [GtEnv.ab0]
  sep_perm
end

private theorem gt_b27 (e : GtEnv (ctx := ctx) m pqrKey) (w : ForgedSpqrWitness spqrF spqrK pqrKey)
    {chW0 preVnWord : BitVec 64} {pa sa : Nat}
    (hpa : gtCrkP w.ch0 + gtCipP w.ch0 + pqRatchetEncodePhysNeed w.stOut ≤ pa)
    (hsa : gtCrkS w.ch0 + gtCipS w.ch0 + pqRatchetEncodeSlotsNeed w.stOut ≤ sa) (hpa_le : pa ≤ gtMP)
    {chTail : Bytes} {H_ch : SepProp} (hchTail : chTail.length = 80)
    (hchRepack : ∀ dst : BitVec 64, dst.toNat + 0x58 ≤ 2 ^ 64 →
      (ptsToU64 dst .full chW0 ∗ ptsTo (dst + 8#64) .full chTail ∗ H_ch) ⊢ ChainOwn m.Block dst .full w.ch0) :
    (e.frame ∗ OptVnWordOwn m.Block (e.ab 0) preVnWord (some w.vn) ∗
      ptsToUninit (e.ab 0 + 0x30#64) 0x50 ∗ V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full w.v1pb ∗
      ptsToUninit (e.ab 0 + 0x160#64) 0x9f0 ∗ ptsToU64 (e.ab 0 + 0xb50#64) .full chW0 ∗
      ptsTo (e.ab 0 + 0xb58#64) .full chTail ∗
      H_ch ∗ ptsToUninit (e.ab 0 + 0xba8#64) 0x778 ∗ ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) ⊢
    GtWP e 27 [.int .w64 chW0, .int .w64 e.sretPtr, .int .w64 (e.ab 0 + 4896#64),
        .int .w64 (BitVec.zeroExtend 64 0#32), .int .w64 (e.ab 0 + 2896#64),
        .int .w64 preVnWord, .int .w64 (e.ab 0 + 1936#64), .int .w64 (e.ab 0 + 704#64)] := by
  prog_enter
  conv_lhs => rw [ptsTo_80_split5_off (e.ab 0) 0xb58 chTail hchTail]
  v5_uninit_split (e.ab 0), 0x160, [0x160, 0x8, 0x10, 0x8, 0x10, 0x10, 0x10, 0x8, 0x478, 0x20, 0x3a0]
  v5_uninit_split (e.ab 0), 0xba8, [0x748, 0x10, 0x20]
  prog_steps_block
  conv_lhs => dsimp only [Val.encodeLE]
  v5_sep_apply (ptsTo_80_rejoin5_off (e.ab 0) 0x2c8 chTail hchTail)
  v5_bupd_apply (forget_u64 (e.ab 0 + 0xb50#64) chW0)
  v5_bupd_apply (ptsTo_80_forget5_off (e.ab 0) 0xb58 chTail hchTail)
  v5_bupd_apply (forget_q128 (e.ab 0 + 0x12f0#64) (word128OfBytesLE (chTail.take 16) 0))
  v5_uninit_merge (e.ab 0), 0xb50, [0x8, 0x50, 0x748, 0x10, 0x20]
  have ha2c8 : (e.ab 0 + 0x2c0#64) + 8#64 = e.ab 0 + 0x2c8#64 := by bv_solve
  v5_sep_apply (show (ptsToU64 (e.ab 0 + 0x2c0#64) .full chW0 ∗ ptsTo (e.ab 0 + 0x2c8#64) .full chTail ∗ H_ch) ⊢
      ChainOwn m.Block (e.ab 0 + 0x2c0#64) .full w.ch0 by
    rw [← ha2c8]; exact hchRepack (e.ab 0 + 0x2c0#64) (e.ab0_off_bnd 0x2c0 0x58))
  have hnp_rk : !(SpqrApiResult.ofChainResult (w.ch0.recvKey (spqrHkdfWith spqrF) 0#64 0#32)).isPanic = true := by
    rw [w.hrk]; rfl
  have hCrkCall := gtExt_chainRecvKey (pl := pl) (m := m) (e.ab 0 + 0x790#64) (e.ab 0 + 0x2c0#64) w.ch0 0#64 0#32 pa sa
  dsimp only [topApiV4GprSpec] at hCrkCall
  prog_ext_call! hCrkCall => _
  · exact ⟨rfl, rfl, rfl, rfl,
      e.ab0_off_nz 0x790, e.ab0_off_al8 0x790, e.ab0_off_bnd 0x790 0x20,
      e.ab0_off_nz 0x2c0, e.ab0_off_al8 0x2c0, e.ab0_off_bnd 0x2c0 0x58, hnp_rk,
      by dsimp only [gtCrkP] at hpa; omega, by dsimp only [gtCrkS] at hsa; omega⟩
  v5_ex pa1; v5_ex sa1; v5_pure hpa1_hsa1
  obtain ⟨hpa1, hsa1⟩ := hpa1_hsa1
  v5_uninit_split (e.ab 0), 0xb50, [0x10, 0x8, 0x7b8]
  conv_lhs => rw [w.hrk]; dsimp only [SpqrApiResult.ofChainResult, ChainRecvKeyPostOwn, ByteVecResultOwn]
  v5_sep_apply (spqrByteVec_split_16_8 m.Block (e.ab 0 + 0x790#64 + 8#64) [])
  v5_ex rk16; v5_ex rk8; v5_ex H_rk; v5_pure hrkPack
  conv_lhs => simp only [BitVec.add_assoc]
  prog_steps_block
  have hrk_enc :
      (ptsTo (e.ab 0 + 2896#64) .full (Val.encodeLE .w128 (.v128 rk16)) ∗
       ptsTo (e.ab 0 + 2912#64) .full (Val.encodeLE .w64 (.int .w64 rk8))) =
      (ptsTo (e.ab 0 + 0xb50#64) .full (leBytes128 rk16) ∗
       ptsToU64 (e.ab 0 + 0xb60#64) .full rk8) := rfl
  v5_sep_apply (Entails.of_eq hrk_enc)
  v5_sep_apply (m.Heap_mono hpa1 hsa1)
  have h1944 : (1936#64 + 8#64 : BitVec 64) = 0x798#64 := rfl
  have h1960 : (1936#64 + (8#64 + 16#64) : BitVec 64) = 0x7a8#64 := rfl
  conv_lhs => rw [h1944, h1960]
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ⌜(e.ab 0 + 1936#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  exact Entails.trans (by dsimp only [gtCrkP, gtCrkS]; sep_perm)
    (gt_b77 e w (preVnWord := preVnWord) hrkPack (pa := pa - gtCrkP w.ch0) (sa := sa - gtCrkS w.ch0)
      (by omega) (by omega) (by omega))

private theorem gt_b24 (e : GtEnv (ctx := ctx) m pqrKey) (w : ForgedSpqrWitness spqrF spqrK pqrKey)
    {preVnWord : BitVec 64} {pa sa : Nat}
    (hpa : gtB24P w ≤ pa) (hsa : gtB24S w ≤ sa) (hpa_le : pa ≤ gtMP) :
    (e.frame ∗ OptVnWordOwn m.Block (e.ab 0) preVnWord (some w.vn) ∗
      OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full none ∗ V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full w.v1pb ∗
      ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗ ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) ⊢
    GtWP e 24 [.int .w64 e.sretPtr, .int .w64 (e.ab 0 + 4896#64),
        .int .w64 (BitVec.zeroExtend 64 0#32), .int .w64 preVnWord,
        .int .w64 (e.ab 0 + 1936#64), .int .w64 (e.ab 0 + 704#64)] := by
  v5_sep_apply (optChainPB_unpack_word0 m.Block (e.ab 0 + 0x30#64) none)
  v5_ex chW0; v5_ex H_och; v5_pure hchW0_all
  obtain ⟨hchW0, hrepack_och⟩ := hchW0_all
  prog_enter
  prog_steps_block
  conv_rhs => rw [ite_eq_left ((add1_beq_zero_iff chW0).mpr (hchW0.mpr rfl))]
  v5_sep_apply hrepack_och
  have hforget_none : OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full none ⊢ |==> ptsToUninit (e.ab 0 + 0x30#64) 0x50 := by
    unfold OptChainPBOwn; refine sepExists_elim fun t => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
    have h2 : ptsTo (e.ab 0 + 0x30#64 + 8#64) .full t ⊢ |==> ptsToUninit (e.ab 0 + 0x38#64) 72 := by
      rw [BitVec.add_assoc]; exact forget_ptsTo ht
    exact Entails.trans (sepConj_mono (forget_u64 _ _) h2)
      (Entails.trans (bupd_sepConj _ _) (bupd_mono (uninit_merge_off (e.ab 0) 0x30 8 72 (by decide))))
  prog_enter
  v5_bupd_apply hforget_none
  v5_sep_apply (optVnSome_unpack_fields m.Block (e.ab 0) preVnWord w.vn)
  v5_ex cap; v5_ex buf; v5_ex pad; v5_pure hvn_p
  let cp := (libsignalChainParams false).intoPb
  have hdir0 : w.vn.direction = 0#32 := by rw [w.hvn_eq]; rfl
  have hcp_eq : w.vn.chainParams = some cp := by rw [w.hvn_eq]
  prog_steps_block
  conv_rhs => rw [ite_eq_right (by rw [hdir0]; decide)]
  v5_sep_apply (show OptChainParamsPBOwn (e.ab 0 + 24#64) .full w.vn.chainParams ⊢
    OptChainParamsPBOwn (e.ab 0 + 24#64) .full (some cp) by rw [hcp_eq]; exact Entails.rfl)
  conv_lhs => dsimp only [OptChainParamsPBOwn]
  v5_pure hcp_b
  prog_enter
  prog_steps_block
  prog_enter
  let cpW64 : BitVec 64 := cp.maxOooKeys ++ cp.maxJump
  have hcp_join : (ptsToU32 (e.ab 0 + 24#64 + 4#64) .full cp.maxJump ∗
      ptsToU32 (e.ab 0 + 24#64 + 8#64) .full cp.maxOooKeys) = ptsToU64 (e.ab 0 + 0x1c#64) .full cpW64 := by
    have ha1 : e.ab 0 + 24#64 + 4#64 = e.ab 0 + 0x1c#64 := by rw [BitVec.add_assoc]; rfl
    have ha2 : (e.ab 0 + 0x1c#64) + BitVec.ofNat 64 4 = e.ab 0 + 24#64 + 8#64 := by
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    rw [ha1]; unfold ptsToU32 ptsToU64
    rw [← ha2, ← AtomSep.Pure.leBytes32_length cp.maxJump,
      ← ptsTo_append (by simp [AtomSep.Pure.leBytes32_length]), AtomSep.leBytes64_eq_append32,
      show cpW64.extractLsb' 0 32 = cp.maxJump by decide, show cpW64.extractLsb' 32 32 = cp.maxOooKeys by decide]
  conv_lhs => rw [hcp_join]
  v5_uninit_split (e.ab 0), 0x160, [0x9f0, 0x58, 0x778]
  let H_ak : SepProp := if cap = 0 then emp else ptsTo buf .full w.vn.authKey ∗
    ptsToUninit (buf + BitVec.ofNat 64 w.vn.authKey.length) (cap - w.vn.authKey.length) ∗ m.Block buf cap
  have hbuf_split : H_ak ⊢
      ptsTo buf (.own Qp.half) w.vn.authKey ∗ (ptsTo buf (.own Qp.half) w.vn.authKey -∗ H_ak) := by
    dsimp only [H_ak]; by_cases hc0 : cap = 0
    · subst hc0; have hnil : w.vn.authKey = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp only [↓reduceIte, hnil, AtomSep.ptsTo_nil]
      exact Entails.trans (by rw [emp_sepConj]; exact Entails.rfl)
        (sepConj_mono_right _ (AtomSep.sepImp_intro (by rw [emp_sepConj]; exact Entails.rfl)))
    · simp only [hc0, ↓reduceIte]
      rw [show Dfrac.full = .own (Qp.half + Qp.half) from congrArg Dfrac.own Qp.full_eq_half_add_half,
        AtomSep.ptsTo_split_own]
      exact Entails.trans (by sep_perm : _ ⊢ ptsTo buf (.own Qp.half) w.vn.authKey ∗ _)
        (sepConj_mono_right _ (AtomSep.sepImp_intro (by sep_perm)))
  v5_sep_apply hbuf_split
  prog_steps_block
  have hCnCall := gtExt_chainNew (pl := pl) (m := m) (e.ab 0 + 0xb50#64) buf (.own Qp.half) w.vn.authKey .a2b cp pa sa
  dsimp only [topApiV4GprSpec] at hCnCall
  prog_ext_call! hCnCall
  · exact ⟨rfl, rfl, rfl, by rw [hdir0]; rfl,
      by simp only [topApiRegsOf, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; dsimp only [cpW64, cp]; decide,
      by simp only [topApiRegsOf, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; dsimp only [cpW64, cp]; decide,
      e.ab0_off_nz 0xb50, e.ab0_off_al8 0xb50, e.ab0_off_bnd 0xb50 0x58, hvn_p.2.2.2.2.2.1,
      by rw [w.hvn_eq]; simp [keyToBytes32], by omega,
      by dsimp only [gtB24P] at hpa; omega, by dsimp only [gtB24S] at hsa; omega⟩
  intro rets
  conv_lhs =>
    dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
  refine Entails.trans (sepConj_mono_left _ ProofLib.Arm64.V5.matchGprList_1_elim) ?_
  v5_ex r0; v5_pure hrets; subst hrets
  conv_rhs => dsimp only [List.reverse, List.append]
  conv_lhs => dsimp only [chainNewSpec]
  v5_ex pa1; v5_ex sa1; v5_pure hpa1_hsa1
  obtain ⟨hpa1, hsa1⟩ := hpa1_hsa1
  v5_sep_apply (sepImp_mp_symm (ptsTo buf (.own Qp.half) w.vn.authKey) H_ak)
  conv_lhs => dsimp only [H_ak]; rw [← hcp_join]
  v5_sep_apply (show (ptsToU32 (e.ab 0 + 24#64) .full 1#32 ∗ ptsToU32 (e.ab 0 + 24#64 + 4#64) .full cp.maxJump ∗
      ptsToU32 (e.ab 0 + 24#64 + 8#64) .full cp.maxOooKeys) ⊢ OptChainParamsPBOwn (e.ab 0 + 24#64) .full w.vn.chainParams by
    rw [hcp_eq]; exact pure_sepConj_intro_left hcp_b Entails.rfl)
  v5_sep_apply (optVnSome_repack_fields m.Block (e.ab 0) preVnWord w.vn cap buf pad hvn_p)
  conv_lhs => rw [w.hch0]; dsimp only [ChainResultOwn]
  v5_sep_apply (chainOwn_unpack_word0 m.Block (e.ab 0 + 0xb50#64) w.ch0)
  v5_ex cW0; v5_ex cTail; v5_ex H_ch; v5_pure hc_all
  obtain ⟨_, hcW0_ne, hcTail, hcRepack⟩ := hc_all
  prog_steps_block
  have hbr_cn : (cW0 + 1#64 != 0#64) = true := by
    by_contra h
    exact hcW0_ne ((add1_beq_zero_iff cW0).mp (by bv_solve))
  conv_rhs => rw [ite_eq_left hbr_cn]
  conv_lhs => simp only [BitVec.add_assoc]
  v5_sep_apply (m.Heap_mono hpa1 hsa1)
  exact Entails.trans (by sep_perm)
    (gt_b27 e w (pa := pa - chainNewPhysCost) (sa := sa - chainNewSlotsCost)
      (by dsimp only [gtB24P] at hpa; omega) (by dsimp only [gtB24S] at hsa; omega)
      (by omega) hcTail hcRepack)

private theorem gt_b17 (e : GtEnv (ctx := ctx) m pqrKey) (w : ForgedSpqrWitness spqrF spqrK pqrKey)
    {remPtr : BitVec 64} {msgRest : SepProp}
    (hrepack_msg : (ptsTo remPtr e.dqMsg [] ∗ msgRest) ⊢
      SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg forgedPqRatchet)
    (hpa_tot : spqrDecodeStatePoolPhys spqrF spqrK (spqrInit pqrKey) + gtB24P w ≤ gtMP)
    (hsa_tot : spqrDecodeStatePoolSlots spqrF spqrK (spqrInit pqrKey) + gtB24S w ≤ gtMS) :
    (e.frameNoMsg ∗ ptsToUninit (e.ab 0) 4896 ∗ ptsToUninit e.sretPtr 0x30 ∗
      ptsTo remPtr e.dqMsg [] ∗ msgRest ∗ m.Heap gtMP gtMS) ⊢
    GtWP e 17
      [.int .w64 e.stateVecPtr, .int .w64 e.sretPtr, .int .w64 (e.ab 0 + 4896#64),
       .int .w64 (BitVec.zeroExtend 64 0#32), .int .w64 1#64, .int .w64 (BitVec.ofNat 64 0),
       .int .w64 remPtr, .int .w64 (BitVec.zeroExtend 64 2#8)] := by
  prog_enter
  v5_uninit_split0 (e.ab 0), [0x790, 0x160, 0x260, 0x10, 0x8, 0x7b8]
  prog_steps_block
  refine Entails.trans (by unfold GtEnv.frameNoMsg; sep_perm) ?_
  have hDecCall := gtExt_decodeState (pl := pl) (m := m) e.stateVecPtr (e.ab 0 + 0x790#64) e.dqSt
    (spqrInit pqrKey) gtMP gtMS
  dsimp only [topApiV4Sret1Spec] at hDecCall
  prog_ext_call! hDecCall => _
  · exact ⟨rfl, rfl, e.hst_bnd, e.hst_al, e.ab0_off_bnd 0x790 0x160,
      e.ab0_off_al8 0x790, Nat.lt_trans e.hstate_lt32 (by decide), by omega, by omega⟩
  v5_ex pa1; v5_ex sa1; v5_pure hpa1_hsa1
  obtain ⟨hpa1, hsa1⟩ := hpa1_hsa1
  conv_lhs => rw [spqrDecodeState_eq_map spqrF spqrK (spqrInit pqrKey), w.hdec]
  conv_lhs => dsimp only [Functor.map, Except.map, PqRatchetStateResultOwn]
  v5_sep_apply (pqRatchetState_split_3 m.Block (e.ab 0 + 0x790#64) (pbToPqRatchetState w.pb0))
  conv_lhs => simp only [pbToPqRatchetState, BitVec.add_assoc]
  v5_sep_apply (optVnPB_unpack_b17 m.Block (e.ab 0 + 0x790#64) w.pb0.versionNegotiation (e.ab0_off_bnd 0x790 48))
  v5_ex vnW0; v5_ex vnW16; v5_ex vnW8; v5_ex vnTail16; v5_ex H_vn; v5_pure hvn_all
  obtain ⟨hvnW0_ne2, hvnW0_none, hvnTail16, hvnRepack⟩ := hvn_all
  v5_sep_apply (e.hrel.reloc_opt_chain_pb w.pb0.chain (e.ab 0 + 0x7c0#64) (e.ab0_off_bnd 0x7c0 0x50))
  v5_ex chBs; v5_ex H_ch; v5_pure hch_all
  obtain ⟨hchLen, hchRepack⟩ := hch_all
  v5_sep_apply (e.hrel.reloc_opt_inner_pb (w.pb0.inner.map PqRatchetState.Inner.v1)
    (e.ab 0 + 0x810#64) (e.ab0_off_bnd 0x810 0xe0))
  v5_ex inBs; v5_ex H_in; v5_pure hin_all
  obtain ⟨hinLen, hinRepack⟩ := hin_all
  conv_lhs => simp only [BitVec.add_assoc]
  prog_steps_block
  have hbr_ne2 : (vnW0 + 2#64 != 0#64) = true := by
    by_contra h
    have h0 : vnW0 + 2#64 = 0#64 := by bv_solve
    exact hvnW0_ne2 (by unfold nicheMinus2Word; bv_solve)
  conv_rhs => rw [ite_eq_left hbr_ne2]
  let tail320 : Bytes := vnTail16 ++ chBs ++ inBs
  have htail320 : tail320.length = 320 := by simp [tail320, hvnTail16, hchLen, hinLen]
  have htail_eq : ∀ p : BitVec 64,
      (ptsTo p .full vnTail16 ∗ ptsTo (p + 16#64) .full chBs ∗ ptsTo (p + 96#64) .full inBs) = ptsTo p .full tail320 := fun p => by
    dsimp only [tail320]
    rw [ptsTo_append (by simp [hvnTail16, hchLen, hinLen]), ptsTo_append (by simp [hvnTail16, hchLen]),
      List.length_append, hvnTail16, hchLen, sepConj_assoc]
  v5_sep_apply (Entails.of_eq (by have h := htail_eq (e.ab 0 + 0x7b0#64); simp only [BitVec.add_assoc] at h; exact h))
  prog_enter
  v5_uninit_split0 (e.ab 0), [0x20, 0x140, 0x630]
  prog_steps_block
  have hMcCall := gtExt_memcpy (pl := pl) (m := m) .full tail320
  prog_ext_call hMcCall
  · dsimp only [topApiV4GprSpec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
      ProofLib.Arm64.V4.Bridges.matchGprList, memcpyUninitSpec, topApiRegsOf,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (e.ab 0 + 32#64) 320 ∗ ptsTo (e.ab 0 + 1968#64) .full tail320) ∗ _) ?_
    refine sepConj_mono_left _
      (pure_sepConj_intro_left ⟨by rw [htail320]; rfl, e.ab0_off_bnd 0x20 320, e.ab0_off_bnd 0x7b0 320⟩ Entails.rfl)
  intro rets
  conv_lhs =>
    dsimp only [topApiV4GprSpec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
      ProofLib.Arm64.V4.Bridges.matchGprList]
  refine Entails.trans (sepConj_mono_left _ ProofLib.Arm64.V5.matchGprList_1_elim) ?_
  v5_ex r0; v5_pure hrets; subst hrets
  conv_lhs =>
    dsimp only [memcpyUninitSpec, topApiRegsOf]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, sepConj_assoc]
  conv_rhs => dsimp only [List.reverse, List.append]
  have hsplit_dst := (htail_eq (e.ab 0 + 0x20#64)).symm; simp only [BitVec.add_assoc] at hsplit_dst
  v5_sep_apply (Entails.of_eq hsplit_dst)
  v5_sep_apply (hchRepack (e.ab 0 + 0x30#64) (e.ab0_off_bnd 0x30 0x50))
  v5_sep_apply (hinRepack (e.ab 0 + 0x80#64) (e.ab0_off_bnd 0x80 0xe0))
  v5_sep_apply (optPqInner_unpack_word0 m.Block (e.ab 0 + 0x80#64) (w.pb0.inner.map PqRatchetState.Inner.v1)
    (e.ab0_off_bnd 0x80 0xe0))
  v5_ex innerW0; v5_ex inTail216; v5_ex H_in2; v5_pure hin2_all
  obtain ⟨_, hinnerW, hinRepack2⟩ := hin2_all
  v5_uninit_split0 (e.ab 0), [0x8, 0x10, 0x8]
  prog_steps_block
  have hvn_some : w.pb0.versionNegotiation = some w.vn := by rw [w.hpb0_eq]
  have hch_none : w.pb0.chain = none := by rw [w.hpb0_eq]
  have hin_some : w.pb0.inner = some w.v1pb := by rw [w.hpb0_eq]; rfl
  have hvn_ne : (vnW0 + 1#64 == 0#64) = false := by
    cases hc : (vnW0 + 1#64 == 0#64) with
    | false => rfl
    | true => have h := hvnW0_none.mp ((add1_beq_zero_iff vnW0).mp hc); rw [hvn_some] at h; cases h
  have hin_ne : (innerW0 + 3#64 == 0#64) = false := by
    cases hc : (innerW0 + 3#64 == 0#64) with
    | false => rfl
    | true => have h := hinnerW.mp ((add3_beq_zero_iff innerW0).mp hc); rw [hin_some] at h; cases h
  conv_rhs => rw [ite_eq_right (by rw [hvn_ne]; decide), ite_eq_right (by rw [hin_ne]; decide)]
  have hvn_enc :
      (ptsTo (e.ab 0) .full (Val.encodeLE .w64 (.int .w64 vnW0)) ∗
       ptsTo (e.ab 0 + 8#64) .full (Val.encodeLE .w128 (.v128 vnW16)) ∗
       ptsTo (e.ab 0 + 24#64) .full (Val.encodeLE .w64 (.int .w64 vnW8))) =
      (ptsToU64 (e.ab 0) .full vnW0 ∗
       ptsTo (e.ab 0 + 8#64) .full (leBytes128 vnW16) ∗
       ptsToU64 (e.ab 0 + 24#64) .full vnW8) := rfl
  v5_sep_apply (Entails.of_eq hvn_enc)
  v5_sep_apply (hvnRepack (e.ab 0) (by have h := e.ab0_bnd; dsimp only [GtEnv.ab0] at h; omega))
  v5_sep_apply (hinRepack2 (e.ab 0 + 0x80#64) (e.ab0_off_bnd 0x80 0xe0))
  prog_enter
  v5_bupd_apply (forget_3_u64_q128_u64 (e.ab 0) 0x790 vnW0 vnW16 vnW8)
  v5_bupd_apply (forget_ptsTo htail320 (p := e.ab 0 + 0x7b0#64))
  v5_bupd_apply (forget_2_q128_u64 (e.ab 0) 0xb50 vnW16 vnW8)
  v5_uninit_merge (e.ab 0), 0x160, [0x630, 0x20, 0x140, 0x260, 0x18, 0x7b8]
  v5_sep_apply (m.Heap_mono hpa1 hsa1)
  conv_lhs => rw [hvn_some, hch_none, hin_some]; dsimp only [Option.map, OptPqRatchetInnerPBOwn]
  v5_sep_apply (optVnSome_unpack_fields m.Block (e.ab 0) vnW0 w.vn)
  v5_ex cap; v5_ex buf; v5_ex pad; v5_pure hvn_p
  conv_lhs => rw [ptsToU32_split_b0 (e.ab 0 + 40#64) w.vn.minVersion]
  have hmin1 : w.vn.minVersion.truncate 8 = 1#8 := by rw [w.hvn_eq]; rfl
  prog_steps_block
  conv_rhs => rw [ite_eq_right (by rw [hmin1]; decide)]
  conv_lhs => rw [← ptsToU32_split_b0 (e.ab 0 + 40#64) w.vn.minVersion]
  v5_sep_apply (optVnSome_repack_fields m.Block (e.ab 0) vnW0 w.vn cap buf pad hvn_p)
  prog_enter
  prog_steps_block
  conv_rhs => rw [ite_eq_right (by rw [hin_ne]; decide)]
  prog_enter
  prog_steps_block
  conv_rhs => rw [ite_eq_right (by decide)]
  prog_enter
  prog_steps_block
  conv_rhs => rw [ite_eq_right (by decide)]
  v5_sep_apply hrepack_msg
  exact Entails.trans (by unfold GtEnv.frame; sep_perm)
    (gt_b24 e w (pa := gtMP - spqrDecodeStatePoolPhys spqrF spqrK (spqrInit pqrKey))
      (sa := gtMS - spqrDecodeStatePoolSlots spqrF spqrK (spqrInit pqrKey))
      (by omega) (by omega) (Nat.sub_le _ _))

private theorem spqr_recv_forged_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (d : SpqrGtDeps onExit pl ctx m)
    (pqrKey : BitVec 256) (stateVecPtr msgVecPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (hpl : SpqrTopApiPlacement pl) (hcode : ctx ⊢ SpqrTopApiCodeCtx pl)
    (hbudget : ∀ w : ForgedSpqrWitness spqrF spqrK pqrKey,
      spqrDecodeStatePoolPhys spqrF spqrK (spqrInit pqrKey) + gtB24P w ≤ gtMP ∧
      spqrDecodeStatePoolSlots spqrF spqrK (spqrInit pqrKey) + gtB24S w ≤ gtMS) :
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (spqrRecvSpec spqrF spqrK m.Heap m.Block stateVecPtr msgVecPtr sretPtr dqSt dqMsg
        (spqrInit pqrKey) forgedPqRatchet emp emp gtMP gtMS gtMP gtMS gtStackNeed) := by
  let spec := spqrRecvSpec spqrF spqrK m.Heap m.Block stateVecPtr msgVecPtr sretPtr dqSt dqMsg
    (spqrInit pqrKey) forgedPqRatchet emp emp gtMP gtMS gtMP gtMS gtStackNeed
  rw [hpl.sym_recv]
  refine abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := topApiEntrySym) (ccId := 0) (cc := spqrTopRecv_cc) (nArgs := 2)
    (gtProgLinked d hpl hcode) rfl (by dsimp only [gtStackOf, spec, spqrRecvSpec]; exact Nat.le_refl _)
    (fun sr xs => spec.pre (topApiRegsOf xs sr)) (fun sr xs => spec.post (topApiRegsOf xs sr) {})
    (fun rb => by dsimp only [spec, spqrRecvSpec, topApiRegsOf, aapcs64GprVals]; exact Entails.rfl)
    (fun rb rb' => by dsimp only [spec, spqrRecvSpec, topApiRegsOf, aapcs64GprVals]; exact Entails.rfl)
    ?_
  intro sr xs hLen
  match xs, hLen with
  | [x0, x1], _ =>
    prog_inline
    intro ab hab
    have hPreUnpack : ∀ (Q : SepProp),
        (x0 = stateVecPtr → x1 = msgVecPtr → sr = sretPtr →
          stateVecPtr.toNat % 8 = 0 → stateVecPtr.toNat + 24 ≤ 2 ^ 64 →
          sretPtr.toNat + 0x30 ≤ 2 ^ 64 → forgedPqRatchet.length < 2 ^ 61 →
          (ctx ∗ m.Heap gtMP gtMS ∗ ptsToUninit sretPtr 0x30 ∗
            SpqrByteVecOwn m.Block stateVecPtr dqSt (spqrInit pqrKey) ∗
            SpqrByteVecOwn m.Block msgVecPtr dqMsg forgedPqRatchet ∗
            ptsToUninit (ab 0) 4896) ⊢ Q) →
        ((ctx ∗ spec.pre (topApiRegsOf [x0, x1] sr)) ∗
          midAllocaRes arm64V4Arch.logic spqrTopRecv_l2.allocas ab) ⊢ Q := by
      intro Q hQ
      dsimp only [spec, spqrRecvSpec, topApiRegsOf, midAllocaRes]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      rw [spqrTopRecv_l2_allocas]
      dsimp only [ProofLib.Core.V5.midAllocaResAux, arm64V4Arch]
      change (ctx ∗ (⌜_⌝ ∗ _)) ∗ (⌜_⌝ ∗ ptsToUninit (ab 0) 4896 ∗ emp) ⊢ Q
      rw [AtomSep.sepConj_comm ctx, sepConj_assoc, sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx8, _, hst_al, hst_bnd, _, _, _, _, _, hsret_bnd, _, hmsg_lt61, _, _, _⟩ => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 4896 ≤ 2 ^ 64⌝ ∗
          (ctx ∗ m.Heap gtMP gtMS ∗ ptsToUninit sretPtr 0x30 ∗
            SpqrByteVecOwn m.Block stateVecPtr dqSt (spqrInit pqrKey) ∗
            SpqrByteVecOwn m.Block msgVecPtr dqMsg forgedPqRatchet ∗
            ptsToUninit (ab 0) 4896)) ?_
      refine pure_sepConj_elim_left fun _ => hQ hx0 hx1 hx8 hst_al hst_bnd hsret_bnd hmsg_lt61
    refine hPreUnpack _ fun hx0 hx1 hx8 hst_al hst_bnd hsret_bnd hmsg_lt61 => ?_
    rcases hx0.symm with rfl; rcases hx1.symm with rfl; rcases hx8.symm with rfl
    obtain ⟨w⟩ := mkForgedSpqrWitness spqrF spqrK pqrKey
    have hst32 : (spqrInit pqrKey).length < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (topStateTight_length_le spqrF spqrK (topStateTight_init spqrF spqrK .a2b pqrKey)) (by decide)
    let e : GtEnv (ctx := ctx) m pqrKey :=
      { ab, hab, stateVecPtr, msgVecPtr, sretPtr, dqSt, dqMsg,
        hst_al, hst_bnd, hsret_bnd, hstate_lt32 := hst32, hrel := recvRelocFacts_ok spqrF m.Block }
    have hmp0 : msgPreamble forgedPqRatchet =
        .ok { version := 2#8, epoch := 1#64, index := 0#32, remaining := [] } := rfl
    have ⟨hbudP, hbudS⟩ := hbudget w
    have hPostEnt : e.post ⊢ spec.post (topApiRegsOf [stateVecPtr, msgVecPtr] sretPtr) {} := by
      dsimp only [e, GtEnv.post, GtEnv.frame, spec, spqrRecvSpec, topApiRegsOf]
      refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ pa' sa' : Nat, ⌜gtMP - gtMP ≤ pa' ∧ gtMS - gtMS ≤ sa'⌝ ∗ m.Heap pa' sa') ∗
          (ctx ∗ SpqrByteVecOwn m.Block stateVecPtr dqSt (spqrInit pqrKey) ∗
            SpqrByteVecOwn m.Block msgVecPtr dqMsg forgedPqRatchet ∗
            RecvResultOwn m.Block sretPtr .full
              (recv (spqrDeps spqrF spqrK) (spqrHkdfWith spqrF) (spqrInit pqrKey) forgedPqRatchet))) ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ⌜gtMP - gtMP ≤ pa' ∧ gtMS - gtMS ≤ sa'⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun hpa' => ?_
      refine Entails.trans ?_ (sepExists_intro _ pa')
      refine Entails.trans ?_ (sepExists_intro _ sa')
      exact pure_sepConj_intro_left hpa' (by sep_perm)
    have hRetEnt : ∀ rets : List Val, e.retPost rets ⊢
        |==> (midAllocaRes arm64V4Arch.logic spqrTopRecv_l2.allocas ab ∗
          matchGprList 0 rets fun _ => spec.post (topApiRegsOf [stateVecPtr, msgVecPtr] sretPtr) {}) := by
      intro rets
      dsimp only [e, GtEnv.retPost]
      refine bupd_mono ?_
      refine pure_sepConj_elim_left fun hrets => ?_
      subst hrets
      dsimp only [matchGprList]
      exact Entails.trans (sepConj_mono_left _ hPostEnt) (by sep_perm)
    refine Entails.trans ?_
      (wpBlockTerm_mono_sep (post1 := e.retPost) (tailPost1 := e.retPost) hRetEnt hRetEnt)
    refine Entails.trans (by dsimp only [e, GtEnv.frameNoMsg]; sep_perm)
      (preamble_b0_gen e.ctxBlock rfl m.Block
        e.stateVecPtr e.msgVecPtr e.sretPtr e.dqMsg forgedPqRatchet hmsg_lt61
        (e.frameNoMsg ∗ ptsToUninit e.sretPtr 0x30 ∗ m.Heap gtMP gtMS)
        (fun hmp_err => by rw [hmp0] at hmp_err; cases hmp_err)
        (fun mp remPtr msgRest hmp _ _ hrepack => by
          rw [hmp0] at hmp; injection hmp with hEq; subst hEq
          exact Entails.trans (by sep_perm) (gt_b17 e w hrepack hbudP hbudS)))

end GtVDec

/-! ## 5. Pooled `.gib2` Zero-Excuse CLI Wrapper (`cli_spqr_recv_forged_no_excuse_of_nonProtocol`) -/

private theorem to_topApi {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ SpqrFullLoadedCtx pl) (hro : ctx ⊢ SpqrExtRoCtx pl) : ctx ⊢ SpqrTopApiCodeCtx pl :=
  Entails.trans (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hctx hro)) (by extract_loaded_ctx)

private theorem reserveStepPhys_mono {a b : Nat} (h : a ≤ b) :
    reserveStepPhys a ≤ reserveStepPhys b := by
  unfold reserveStepPhys Arm64.Process.pageAlignUp Arm64.Obj.pageSize
  exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega))) _)
      (Nat.le_max_right _ _)⟩

private theorem sepExists_pa_sa_frame {F : SepProp} {P Q : Nat → Nat → SepProp}
    (h : ∀ pa sa, P pa sa ∗ F ⊢ Q pa sa) :
    (∃ₛ pa sa : Nat, P pa sa) ∗ F ⊢ ∃ₛ pa sa : Nat, Q pa sa := by
  rw [sepExists_sepConj_left]; refine sepExists_elim fun pa => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun sa => ?_
  exact Entails.trans (h pa sa) (Entails.trans (sepExists_intro _ sa) (sepExists_intro (fun pa => ∃ₛ sa, Q pa sa) pa))

private theorem mkGtPoolDeps {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum : Nat} {phdrBytes tdataBytes : Bytes}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (env : SpqrPoolEnv (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl ctx γ)
    (gid0 ma0 m0 paFloor saFloor : Nat) :
    SpqrGtDeps (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl ctx
      (mSharedOnce env (cliShaHwStorageInv pl) gid0 ma0 m0 paFloor saFloor) := by
  let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
  let shaInv := cliShaHwStorageInv pl
  let mOnce := mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor
  let mSha := mSharedSha env shaInv gid0 ma0 m0 paFloor saFloor
  let hspqr := nonProtocol_to_spqrFull hstat
  let hro := nonProtocol_to_spqrExtRo hstat
  let hchLoaded := chain_loaded_of_full hspqr
  let hkdfCtx := spqrLoaded_to_kdfAuthCodeCtx hspqr hro
  let ⟨hcalloc_c, hallzerop_c⟩ := nonProtocol_to_calloc_allzerop hstat
  let hmemset := cli_memset_of_nonProtocol (onExit := onExit) hfull hstat
  let hcomp := LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3.cli_sha256_compress_spqr_ok hfull i Q sp0 γ hstat hm
  let hde := dealloc_once_ok env shaInv gid0 ma0 m0 paFloor saFloor
  let hal := alloc_once_ok env shaInv gid0 ma0 m0 paFloor saFloor
  let haz := rust_alloc_zeroed_callout_mShared_ok env hfull.cliAll.mallocngExt
    hcalloc_c hallzerop_c (cli_memset_uninit_of_nonProtocol (onExit := onExit) hfull hstat) gid0 ma0 m0 paFloor saFloor
  let mkChainDeps (m' : MallocngIface onExit pl) (hkdf' : SpqrKdfAuthExtDeps spqrF onExit pl ctx m' 4880 4928 1680 208)
      (hal' : ∀ a s, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m'.Heap m'.Block a s 4880))
      (hre' : ∀ p bs r a s, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx (rdlReallocGrowSpec m'.Heap m'.Block p bs r a s 4960))
      (hde' : ∀ p r a s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m'.Heap m'.Block p r a s 1680)) :
      ChainExtDeps onExit pl ctx spqrF m' 4976 (1232 + 208) 4880 4960 1680 :=
    { ro_cst32 := Entails.trans hro (by extract_loaded_ctx), ro_cst16_100 := Entails.trans hro (by extract_loaded_ctx)
      slice_concat_ok := slice_concat2_chain_ok (by decide) hfull.spqrFull.kdfAuth hkdfCtx hkdf'
      hkdf_ok := hkdf_to_slice_chain_ok (Nat.le_refl _) hfull.spqrFull.kdfAuth hkdfCtx hkdf'
      shim_ok := shim_once_ok env, alloc_ok := hal', realloc_ok := hre', dealloc_ok := hde'
      memcpy_ok := fun srcBs => memcpy_ctx_ok env .full srcBs
      memmove_ok := cli_memmove_of_nonProtocol (onExit := onExit) hfull hstat .full }
  let hmSha : ctx ⊢ mSha.Ctx := env.hmShared gid0 ma0 m0 paFloor saFloor
  let halSha a s := by have h := rust_alloc_in_runtime_ctx mSha a s env.hplR env.hrt hmSha; rwa [mSharedSha_mallocStackNeed] at h
  let hdeSha p r a s := by have h := rust_dealloc_block_in_runtime_ctx mSha p r a s env.hplR env.hrt hmSha; rwa [mSharedSha_freeStackNeed] at h
  let hreSha p bs r a s := by have h := rust_realloc_in_runtime_ctx mSha p bs r a s env.hplR env.hrt hmSha; rwa [mSharedSha_reallocStackNeed] at h
  let hdec := spqr_decode_state_shared_sym_ok spqrF spqrK
    { env, hpl := hfull.spqrFull, hctx := hspqr, hro, hplW := hfull.wire, hwctx := nonProtocol_to_wire hstat }
    gid0 ma0 m0 paFloor saFloor
  exact
    { memcpy_ok := memcpy_ctx_ok env
      decode_state_ok := fun vP srP dq bs pa' sa' =>
        abiCallOk_frame_conseq (SpqrOnceStorageInv pl ∗ shaInv) (hdec vP srP dq bs pa' sa') (Nat.le_refl _)
          (fun _ => by unfold spqrDecodeStateSpec; dsimp only [mOnce, mSharedOnce_heap, mSharedOnce_block]; sep_perm)
          (fun _ _ => by unfold spqrDecodeStateSpec; dsimp only [mOnce, mSharedOnce_heap, mSharedOnce_block]; exact sepExists_pa_sa_frame fun _ _ => by sep_perm)
      chain_new_ok := chain_new_top_ok mOnce hfull.spqrFull hchLoaded (mkChainDeps mOnce
        { shim_ok := shim_once_ok env, alloc_ok := hal
          alloc_zeroed_ok := fun a s => abiCallOk_frame_conseq (SpqrOnceStorageInv pl ∗ shaInv) (haz a s) (Nat.le_refl _)
            (fun _ => by dsimp only [rdlAllocZeroedSpec, mOnce, mSharedOnce_heap, mSharedOnce_block]; sep_perm)
            (fun _ _ => by dsimp only [rdlAllocZeroedSpec, mOnce, mSharedOnce_heap, mSharedOnce_block]; sep_perm)
          dealloc_ok := hde, memcpy_ok := memcpy_ctx_ok env, memset_ok := hmemset
          compress_ok := fun pa' sa' stP blkP dq st bs =>
            abiCallOk_frame_conseq ((env.mShared gid0 ma0 m0 paFloor saFloor).Heap pa' sa' ∗ SpqrOnceStorageInv pl)
              (hcomp stP blkP dq st bs) (Nat.le_refl _)
              (fun _ => by dsimp only [sha256CompressSpec, mOnce, mSharedOnce_heap]; sep_perm)
              (fun _ _ => by dsimp only [sha256CompressSpec, mOnce, mSharedOnce_heap]; sep_perm) }
        hal (realloc_once_ok env shaInv gid0 ma0 m0 paFloor saFloor) hde)
      chain_recv_key_ok := fun srP selfP ch ep idx pa' sa' =>
        abiCallOk_frame_conseq (SpqrOnceStorageInv pl)
          (chain_recv_key_shared_ok spqrF env shaInv gid0 ma0 m0 paFloor saFloor
            hfull.spqrFull.chain hfull.spqrFull.rawVec
            (Entails.trans hspqr (by extract_loaded_ctx)) (Entails.trans hspqr (by extract_loaded_ctx))
            (Entails.trans hspqr (by extract_loaded_ctx))
            hfull.spqrFull.kdfAuth.ven_cat_shim hfull.spqrFull.kdfAuth.ven_cat_alloc
            hfull.spqrFull.kdfAuth.ven_cat_mc0 hfull.spqrFull.kdfAuth.ven_cat_mc1 (memcpy_ctx_ok env)
            (mkChainDeps mSha
              { shim_ok := shim_once_ok env, alloc_ok := halSha
                alloc_zeroed_ok := fun a s => abiCallOk_frame_conseq shaInv (haz a s) (Nat.le_refl _)
                  (fun _ => by dsimp only [rdlAllocZeroedSpec, mSha, mSharedSha_heap, mSharedSha_block]; sep_perm)
                  (fun _ _ => by dsimp only [rdlAllocZeroedSpec, mSha, mSharedSha_heap, mSharedSha_block]; sep_perm)
                dealloc_ok := hdeSha, memcpy_ok := memcpy_ctx_ok env, memset_ok := hmemset
                compress_ok := compress_mSharedSha_ok env shaInv hcomp gid0 ma0 m0 paFloor saFloor }
              halSha hreSha hdeSha)
            (hkdf_to_slice_sha_chain_ok (hkdfSN := 1232 + 208) shaInv (Nat.le_refl _)
              hfull.spqrFull.kdfAuth hkdfCtx (memcpy_ctx_ok env) hmemset hcomp)
            srP selfP ch ep idx pa' sa') (Nat.le_refl _)
          (fun _ => by unfold chainRecvKeySpec; dsimp only [mOnce, mSharedOnce_heap, mSharedOnce_block, mSharedSha_heap]; sep_perm)
          (fun _ _ => by unfold chainRecvKeySpec; dsimp only [mOnce, mSharedOnce_heap, mSharedOnce_block, mSharedSha_heap]; exact sepExists_pa_sa_frame fun _ _ => by sep_perm)
      chain_into_pb_ok := chain_into_pb_top_ok mOnce hfull.spqrFull hchLoaded 4880 1680 (shim_once_ok env) hal hde
      encode_to_vec_ok := encode_to_vec_once_ok env shaInv hfull.spqrFull hspqr gid0 ma0 m0 paFloor saFloor
      drop_pq_state_ok := fun p st pa' sa' =>
        drop_glue_pq_ratchet_state_pb_ok mOnce p st pa' sa' 1680 hfull.spqrFull.protoDrop (spqrLoaded_to_protoDropCodeCtx hspqr) hde }

private theorem gtPoolBudgets_ok (pqrKey : BitVec 256) (w : ForgedSpqrWitness spqrF spqrK pqrKey) :
    spqrDecodeStatePoolPhys spqrF spqrK (spqrInit pqrKey) + gtB24P w ≤ gtMP ∧
    spqrDecodeStatePoolSlots spqrF spqrK (spqrInit pqrKey) + gtB24S w ≤ gtMS := by
  have hdecP := spqrDecodeStatePoolPhys_eq_of_tight _ _ (topStateTight_init spqrF spqrK .a2b pqrKey)
  have hdecS : spqrDecodeStatePoolSlots spqrF spqrK (spqrInit pqrKey) = 512 := rfl
  have hrkP : gtCrkP w.ch0 = CHAIN_RECV_KEY_POOL_PHYS := by dsimp only [gtCrkP, chainRecvKeyPoolPhys]; rw [w.hsmall]; rfl
  have hrkS : gtCrkS w.ch0 = CHAIN_RECV_KEY_POOL_SLOTS := by dsimp only [gtCrkS, chainRecvKeyPoolSlots]; rw [w.hsmall]; rfl
  have hencP : pqRatchetEncodePhysNeed w.stOut ≤ reserveStepPhys 300000 :=
    Nat.le_trans (pqRatchetEncodePhysNeed_le_reserveStepPhys w.stOut)
      (reserveStepPhys_mono (Nat.le_trans (topStateTight_length_le _ _ w.htight_out) (by decide)))
  have hencS := pqRatchetEncodeSlotsNeed_le_32 w.stOut
  have hboundP : 3500000 + chainNewPhysCost + CHAIN_RECV_KEY_POOL_PHYS +
      optAllocPhysCost 112 + reserveStepPhys 300000 ≤ gtMP := by decide
  have hboundS : 512 + chainNewSlotsCost + CHAIN_RECV_KEY_POOL_SLOTS +
      optAllocSlotsCost 112 + 32 ≤ gtMS := by decide
  dsimp only [gtB24P, gtB24S, gtCipP, gtCipS, gtMP, gtMS] at hboundP hboundS ⊢
  rw [hdecP, hdecS, hrkP, hrkS, w.hlinks_len, Nat.mul_one]
  exact ⟨by omega, by omega⟩

/-- Zero-excuse (`0` `SampleNttExcuseCtx`, `0` ML-KEM) pooled `.gib2` `spqr::recv` contract
restricted to `spqrRecvTermForged`, matching `CliExtProtocol.spqr_recv_ok`. -/
public theorem cli_spqr_recv_forged_no_excuse_of_nonProtocol
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac) (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrRecvSpec
        realCrypto.F realPqxdhPrims.K cliProtocolOps.trPqrValid spqrRecvTermForged
        m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs
        (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl)
        pa sa cliProtocolOps.spqrRecvPhys cliProtocolOps.spqrRecvSlots cliProtocolOps.callStack) := by
  intro onExit m rb cap hsp hcap
  let env : SpqrPoolEnv onExit pl ctx γ :=
    { hplM := hfull.mallocng, muslDeps := cliMuslAllocDepsGib2 _ hfull.cliAll hfull.extra.sym_errno
      auxvPtr := AtomSep.Process.execveAuxvPtr sp0 (cliInputs0 i)
      pairs := transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr
      randPtr := transparentRandomAddr (cliInputs0 i), rand16 := (cliInputs0 i).init.auxv.randomBytes
      secureByte := 0#8, hplR := hfull.runtime, hrt := nonProtocol_to_runtime hstat, hm := hm }
  dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrRecvSpec]
  rw [show RustVecU8Own = SpqrByteVecOwn from rfl, show SpqrRecvResultOwn = RecvResultOwn from rfl]
  let core (s1 s2 : Bytes) := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x30 ∗
    SpqrByteVecOwn (MallocngBlock γ) stPtr dqSt s1 ∗ SpqrByteVecOwn (MallocngBlock γ) msgPtr dqMsg s2 ∗
    (SpqrOnceStorageInv pl ∗ cliShaHwStorageInv pl)
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = stPtr ∧ rb.x1 = msgPtr ∧ rb.x8 = sretPtr ∧
        stPtr ≠ 0#64 ∧ stPtr.toNat % 8 = 0 ∧ stPtr.toNat + 24 ≤ 2 ^ 64 ∧
        msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 24 ≤ 2 ^ 64 ∧
        sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
        stBs.length ≤ 300000 ∧ cliProtocolOps.trPqrValid stBs ∧ msgBs.length ≤ 2097152 ∧
        !(recv (spqrDeps spqrF spqrK) (spqrHkdfWith spqrF) stBs msgBs).isPanic ∧ spqrRecvTermForged stBs msgBs ∧
        cliProtocolOps.spqrRecvPhys ≤ pa ∧ cliProtocolOps.spqrRecvSlots ≤ sa⌝ ∗
      (MallocngHeapPAt .gib2 Gib2IfacePred γ pl pa sa ∗ core stBs msgBs))
    (by dsimp only [core, m, cliMkMallocngGib2, cliMkMallocngGib2Raw,
          LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a.mallocngWithFrame, mkMallocngIfaceGib2]; sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx8, hst_nz, hst_al, hst24, hmsg_nz, hmsg_al, hmsg24,
    hsr_nz, hsr_al, hsr48, hst300k, _, hmsg2m, hnoP, ⟨⟨pqrKey, hst_eq⟩, hmsg_eq⟩, hpa, hsa⟩ => ?_
  subst hst_eq; subst hmsg_eq; change (spqrInit pqrKey).length ≤ 300000 at hst300k
  let paFloor := pa - SPQR_RECV_POOL_PHYS; let saFloor := sa - SPQR_RECV_POOL_SLOTS
  have henter := enter_spqrSharedPool env (physAvail := pa) (slotsAvail := sa)
    (paFloor := paFloor) (saFloor := saFloor) (pa := gtMP) (sa := gtMS)
    (by dsimp only [paFloor, cliProtocolOps] at hpa ⊢; unfold DESER_WARMUP_PHYS SPQR_RECV_POOL_PHYS gtMP SPQR_SHARED_MARGINAL_PHYS at *; omega)
    (by dsimp only [saFloor, cliProtocolOps] at hsa ⊢; unfold SPQR_RECV_POOL_SLOTS gtMS SPQR_SHARED_MARGINAL_SLOTS at *; omega)
  refine Reaches.mono_pre
    (P' := (∃ₛ gid0 ma0 m0 : Nat, (env.mShared gid0 ma0 m0 paFloor saFloor).Heap gtMP gtMS) ∗ core (spqrInit pqrKey) forgedPqRatchet)
    (by sep_rw [henter]; sep_frame) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun gid0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun ma0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun m0 => ?_
  let mOnce := mSharedOnce env (cliShaHwStorageInv pl) gid0 ma0 m0 paFloor saFloor
  have hstk : gtStackNeed ≤ cliProtocolOps.callStack := by
    dsimp only [gtStackNeed, gtMcs, gtDecSN, gtCnSN, gtCrkSN, gtCipSN, gtEncSN, gtDropSN,
      spqrDecodeStatePoolSN, chainRecvKeyPoolSN, pqRatchetEncodeStackNeed, cliProtocolOps]; decide
  have hcall := spqr_recv_forged_sym_ok mOnce
    (mkGtPoolDeps hfull i Q sp0 γ hstat hm env gid0 ma0 m0 paFloor saFloor) pqrKey
    stPtr msgPtr sretPtr dqSt dqMsg hfull.spqrFull.topApi
    (to_topApi (nonProtocol_to_spqrFull hstat) (nonProtocol_to_spqrExtRo hstat))
    (gtPoolBudgets_ok pqrKey) rb cap hsp (Nat.le_trans hstk hcap)
  refine Reaches.mono_post (fun _ => ?_) (Reaches.mono_pre ?_ hcall)
  · dsimp only [spqrRecvSpec, mOnce, mSharedOnce_heap, mSharedOnce_block,
      m, cliMkMallocngGib2, cliMkMallocngGib2Raw,
      LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a.mallocngWithFrame, mkMallocngIfaceGib2]
    refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine sepExists_elim fun pa0 => sepExists_elim fun sa0 => pure_sepConj_elim_left fun _ => ?_
    refine Entails.trans ?_ (sepExists_intro _ (paFloor + pa0))
    refine Entails.trans ?_ (sepExists_intro _ (saFloor + sa0))
    refine pure_sepConj_intro_left ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩ ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (Entails.trans (sepConj_mono_left _ (sepConj_mono_left _
        (exit_spqrSharedPool env gid0 ma0 m0 paFloor saFloor pa0 sa0))) (by sep_perm))))
  · dsimp only [core, spqrRecvSpec, mOnce, mSharedOnce_heap, mSharedOnce_block]; rw [sepConj_emp]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨hx0, hx1, hx8, hst_nz, hst_al, hst24, hmsg_nz, hmsg_al, hmsg24,
        hsr_nz, hsr_al, hsr48, by omega, by omega, hnoP, Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl))))
    sep_perm

end BugInjection.Proofs.Computational.Tier2.VerifyMacSkipSpqrGt
