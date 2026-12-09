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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh4a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.InitApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.FnSound
import ProofLib.VDec.Lift.AbiBridge
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.SpqrV1.Top.StateSize
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.KdfConcat
import LibsignalBinary.Proofs.Spqr.KdfAuthDefs
import LibsignalBinary.Proofs.Spqr.KdfAuthUpdate
import LibsignalBinary.Proofs.Spqr.StatesRecvDefs
import LibsignalBinary.Proofs.Spqr.Top
import LibsignalBinary.Proofs.Spqr.PoolAlloc5a2
import LibsignalBinary.Proofs.Spqr.StatesIntoPbBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CodecsPksm2a
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.Protocol.SessionBuild5
import LibsignalBinary.Proofs.Protocol.SessionBuild5a
import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPoolInit
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoInitBobSessionDecomp

/-!
# `Natural/Bug17` `ratchet::initialize_bob_session` with `min_version = V0` (`SynPqxdh.NaturalBug17InitBob`)

Proves the terminating `AbiCallOk` contract for `Natural/Bug17`'s `initialize_bob_session`
(whose machine code is byte-identical to clean `Protocol.initialize_bob_sessionAtom` while
`.rodata.cst16.off470` flips `min_version` from `Version::V1` (`1#32`) to `Version::V0` (`0#32`)),
plus the `.gib2` `spqr::initial_state` contract on `natBug17SpqrParams` (`0-sorry`).
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17InitBob

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac GName Entails MachineRegs AbiSpec AbiCallOk Reaches
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full
  emp_sepConj sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_mono pure_sepConj_elim_left pure_sepConj_intro_left bupd_intro
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey
)
open CryptoVerification.LibsignalSpqrV1 (
  Params initialState libsignalSpqrParams spqrDeps
)
open CryptoVerification.SignalSession (
  Inputs Outcome OutcomeMatchesProcess realCrypto realPqxdhPrims
)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolCoreCtx
  ProtocolSessionCtx ro_alias_cst16_off480
  spqrInitialStateSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own RustBoxSliceOwn PublicKeyAt IdentityKeyAt KeyPairAt
  IdentityKeyPairAt ChainKeyAt OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  VecProtoChainOwn SessionStructureOwn SignalProtocolErrorOwn SignalProtocolErrorValOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (SpqrRawParamsOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (sessionStateWithSenderChainSpec)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn publicKeySerializeSpec public_key_serialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2a (reloc_speVal_and_ne_neg2)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (
  protoSessionNew sessionStateNewPhysNeed sessionStateNewSlotsNeed
)
open LibsignalBinary.Proofs.Protocol.SessionBuild5 (session_state_with_sender_chain_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionBuild5a (
  sessionStateWithSenderChainPhysNeed sessionStateWithSenderChainSlotsNeed
  sessionStateWithSenderChainStackNeed
)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  pqxdhAcceptSym initializeBobSessionSym
  HandshakeKeysAt RecipientParamsOwn SessionStructureResultOwn
  pqxdhBobPreDecapsOk pqxdhAcceptEval pqxdhBobEval
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  initializeBobSessionAtom PqxdhAcceptResultOwn pqxdhAcceptSpec
  leBytes128_pair_of_len32
)
open LibsignalBinary.Proofs.Protocol.Pqxdh4a (
  initBobPostAcceptPhysNeed initBobPostAcceptSlotsNeed initBobPostAcceptSubStack
  initializeBobSessionSpec
)
open LibsignalBinary.Proofs.Spqr.Defs (ParamsOwn SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (
  SpqrMaxLogOffCtx initPqRatchetState
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliStartupPlacement_of_full nonProtocol_to_runtime
  nonProtocol_to_spqrFull nonProtocol_to_spqrExtRo nonProtocol_to_memcpy
  cli_memcpy_uninit_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPoolInit (
  spqrInitialStateNoNullSpec spqr_initial_state_noNull_sym_ok
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cliGib2_heap_le_max cliSpqrKdfAuthExtDeps
  cli_poly_encoder_into_pb_gib2_ok cli_poly_decoder_into_pb_gib2_ok
  unpooledEncIntoPbPhys unpooledEncIntoPbSlots
  unpooledDecIntoPbPhys unpooledDecIntoPbSlots
)
open LibsignalBinary.Generated.Protocol (
  cst16_off470AtomId cst16_off480Atom cst16_off480AtomId
  cst16_off490Atom cst16_off490AtomId
)
open GeneratedLean.VDec.ProtoInitBobSessionDecomp (
  protoInitBobSessionMachCFG protoInitBobSessionHints protoInitBobSessionIR
  protoInitBobSession_ir_0 protoInitBobSession_ir_1 protoInitBobSession_ir_2
  protoInitBobSession_ir_4 protoInitBobSession_ir_5 protoInitBobSession_ir_6
  protoInitBobSession_decompiled protoInitBobSession_all64 protoInitBobSession_noVen
)
open VDec.IR (CalleeEnv IRReaches)
open VDec.Lift (
  calleeEnvOfList abiCallSpec abiCallSpecSret abiCallPostSret abiCallOk_conseq_bupd_ctx
  calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_sret calleeEntryOk_data
  calleeEntryOk_falsePre irFnOkWith_abiSret2
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
)

/-! ## 1. Mutated `.rodata` Constant & V0-Downgradeable Bob SPQR Params -/

/-- Mutated `16`-byte `.rodata.cst16.off470` in `Natural/Bug17`:
`maxOooKeys = 2000`, `direction = 1 (B2A)`, `version = 1 (V1)`, `minVersion = 0 (V0)`. -/
@[expose] def natBug17Cst470Bytes : List (BitVec 8) :=
  leBytes32 2000#32 ++ (leBytes32 1#32 ++ (leBytes32 1#32 ++ leBytes32 0#32))

/-- Mutated Bob SPQR parameters in `Natural/Bug17`: `minVersion := .v0`. -/
@[expose] def natBug17SpqrParams (unauth : Bool) (authKey : List (BitVec 8)) : Params :=
  { libsignalSpqrParams unauth .b2a (bytesToKey32 authKey) with minVersion := .v0 }

/-- Mutated Bob initial SPQR state bytes (`minVersion = V0`). -/
@[expose] noncomputable def natBug17SpqrInitB2A (unauth : Bool) (authKey : List (BitVec 8)) :
    List (BitVec 8) :=
  match initialState (spqrDeps realCrypto.F realPqxdhPrims.K)
      (natBug17SpqrParams unauth authKey) with
  | .ok st => st
  | .error _ => []

theorem natBug17SpqrInitB2A_initialState_ok (unauth : Bool) (authKey : List (BitVec 8)) :
    initialState (spqrDeps realCrypto.F realPqxdhPrims.K)
      (natBug17SpqrParams unauth authKey) =
      .ok (natBug17SpqrInitB2A unauth authKey) := by
  have hinit : ∃ v1pb, (spqrDeps realCrypto.F realPqxdhPrims.K).initV1Inner .b2a
      (keyToBytes32 (bytesToKey32 authKey)) = .ok v1pb := by
    unfold spqrDeps CryptoVerification.LibsignalSpqrV1.States.init_b
      CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.new
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.new
      CryptoVerification.LibsignalSpqrV1.spqrAuthApi
      CryptoVerification.LibsignalSpqrV1.spqrPolyApi
      CryptoVerification.LibsignalSpqrV1.PolyDecoder.new
      CryptoVerification.LibsignalSpqrV1.PolyDecoder.newWithPolyCount
    exact ⟨_, rfl⟩
  obtain ⟨v1pb, hv1⟩ := hinit
  have hok : ∃ st, initialState (spqrDeps realCrypto.F realPqxdhPrims.K)
      (natBug17SpqrParams unauth authKey) = .ok st := by
    unfold initialState natBug17SpqrParams libsignalSpqrParams
      CryptoVerification.LibsignalSpqrV1.Direction.ofSpqrDirection
      CryptoVerification.LibsignalSpqrV1.initInner
      CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofPanic
    dsimp only
    rw [hv1]
    exact ⟨_, rfl⟩
  obtain ⟨st, hok⟩ := hok
  unfold natBug17SpqrInitB2A
  rw [hok]

/-- `spqr::initial_state` spec for `Natural/Bug17`'s Bob params (`minVer = 0#32`). -/
@[expose] def spqrInitialStateB2AV0CallSpec
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stackNeed physBudget slotsBudget : Nat)
    (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqParams dqKey : Dfrac)
    (unauth : Bool) (authKey : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let maxJump : BitVec 32 := if unauth then 0xffffffff#32 else 25000#32
    ⌜rb.x0 = paramsPtr ∧ rb.x8 = sretPtr ∧ authKey.length = 32 ∧
      paramsPtr.toNat % 8 = 0 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
      physBudget ≤ physAvail ∧ slotsBudget ≤ slotsAvail⌝ ∗
    SpqrRawParamsOwn paramsPtr authKeyPtr dqParams dqKey authKey
      maxJump 2000#32 1#32 1#32 0#32 ∗
    ptsToUninit sretPtr 32 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let maxJump : BitVec 32 := if unauth then 0xffffffff#32 else 25000#32
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physBudget ≤ physAfter ∧ slotsAvail - slotsBudget ≤ slotsAfter⌝ ∗
      SpqrRawParamsOwn paramsPtr authKeyPtr dqParams dqKey authKey
        maxJump 2000#32 1#32 1#32 0#32 ∗
      ptsToU64 sretPtr .full 0#64 ∗
      RustVecU8Own block (sretPtr + 8#64) .full (spqrInitB2A unauth authKey) ∗
      heap physAfter slotsAfter

/-! ## 2. `.gib2` Discharge of `spqrInitialStateB2AV0CallSpec` -/

private theorem mallocPhysCost_tiny {req : Nat} (h : req ≤ 19797) :
    mallocPhysCost req = 131072 + 48 * req := by
  unfold mallocPhysCost MMAP_THRESHOLD
  simp only [show req < 131052 by omega, ↓reduceIte]
  exact Nat.min_eq_right (by omega)

private theorem optAllocPhysCost_le_tiny {req cap : Nat} (h : req ≤ cap) (hc : cap ≤ 19797) :
    LibsignalBinary.Proofs.Spqr.KdfConcat.optAllocPhysCost req ≤ 131072 + 48 * cap := by
  unfold LibsignalBinary.Proofs.Spqr.KdfConcat.optAllocPhysCost
  split <;> [omega; (rw [mallocPhysCost_tiny (by omega)]; omega)]

private theorem optAllocSlotsCost_le_32 (req : Nat) :
    LibsignalBinary.Proofs.Spqr.KdfConcat.optAllocSlotsCost req ≤ 32 := by
  unfold LibsignalBinary.Proofs.Spqr.KdfConcat.optAllocSlotsCost mallocSlotsCost
  split <;> [omega; (split <;> omega)]

private theorem spqrRawParamsOwn_eq_paramsOwn_b2a_v0
    (ptr authKeyPtr : BitVec 64) (dqParams dqKey : Dfrac)
    (unauth : Bool) (authKey : List (BitVec 8)) (hlen : authKey.length = 32) :
    SpqrRawParamsOwn ptr authKeyPtr dqParams dqKey authKey
      (if unauth then 0xffffffff#32 else 25000#32) 2000#32 1#32 1#32 0#32 =
    ParamsOwn ptr authKeyPtr dqParams dqKey (natBug17SpqrParams unauth authKey) := by
  unfold SpqrRawParamsOwn ParamsOwn natBug17SpqrParams libsignalSpqrParams
    CryptoVerification.LibsignalSpqrV1.libsignalChainParams
    CryptoVerification.LibsignalSpqrV1.Direction.ofSpqrDirection
    CryptoVerification.LibsignalSpqrV1.Direction.toI32
    CryptoVerification.LibsignalSpqrV1.Version.toI32
  dsimp only
  rw [LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv.keyToBytes32_bytesToKey32
    hlen]
  cases unauth <;> rfl

private def natBug17SpqrInitApiDeps {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    LibsignalBinary.Proofs.Spqr.InitApiDefs.SpqrInitApiDeps realCrypto.F onExit pl ctx m :=
  let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
  let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
  let hrt_ctx := nonProtocol_to_runtime hstat
  let hspqr := nonProtocol_to_spqrFull hstat
  let updSN := 1392 + m.mallocStackNeed + 4928 + 208 + m.freeStackNeed
  let encSN := 224 + max m.mallocStackNeed (32 + m.freeStackNeed)
  let decSN := 160 + max m.mallocStackNeed (32 + m.freeStackNeed)
  { allocSN := m.mallocStackNeed
    authNewSN := 96 + Nat.max 4928 (Nat.max updSN m.freeStackNeed)
    intoPbSN := LibsignalBinary.Proofs.Spqr.StatesIntoPbBase.statesIntoPbStackNeed
      encSN decSN m.mallocStackNeed m.freeStackNeed
    encSN := LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase.pqRatchetEncodeStackNeed
      m.mallocStackNeed
    dropPqSN := 96 + m.freeStackNeed
    authNewPhys := LibsignalBinary.Proofs.Spqr.KdfAuthDefs.authNewPhysNeed
    authNewSlots := LibsignalBinary.Proofs.Spqr.KdfAuthDefs.authNewSlotsNeed
    intoPbPhys := LibsignalBinary.Proofs.Spqr.StatesIntoPbBase.statesIntoPbPhysNeed
      unpooledEncIntoPbPhys unpooledDecIntoPbPhys
    intoPbSlots := LibsignalBinary.Proofs.Spqr.StatesIntoPbBase.statesIntoPbSlotsNeed
      unpooledEncIntoPbSlots unpooledDecIntoPbSlots
    encPhys := LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase.pqRatchetEncodePhysNeed
    encSlots := LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase.pqRatchetEncodeSlotsNeed
    shim_ok := hrt.rust_no_alloc_shim_ok hrt_ctx
    alloc_ok := fun pa sa => hrt.rust_alloc_ok m pa sa hrt_ctx hm
    memcpy_ok := cli_memcpy_uninit_of_nonProtocol (onExit := onExit) hfull hstat
    auth_new_ok := fun outP vecP rk pa sa ho1 ho2 ho3 hv1 hv2 hv3 =>
      (LibsignalBinary.Proofs.Spqr.Top.spqr_full_satisfies hfull.spqrFull).auth_new_for_init_ok
        outP vecP rk pa sa hspqr (nonProtocol_to_spqrExtRo hstat)
        (cliSpqrKdfAuthExtDeps hfull hrt i Q sp0 γ hstat hm)
        (fun p s => Entails.trans (cliGib2_heap_le_max hfull i Q sp0 γ p s) (by
          rw [← AtomSep.sepConj_emp ⌜p ≤ MAX_MALLOC_REQ⌝,
              ← AtomSep.sepConj_emp ⌜p ≤ VerifiedLibraries.Mallocng.Pure.MAX_HEAP_PHYS_INIT⌝]
          exact pure_sepConj_elim_left fun hp =>
            pure_sepConj_intro_left (Nat.le_trans hp (by decide)) Entails.rfl))
        (Nat.le_refl updSN) (Nat.le_refl _) ho1 ho2 ho3 hv1 hv2 hv3
    states_into_pb_ok := fun selfP sretP st pa sa _ _ _ _ =>
      LibsignalBinary.Proofs.Spqr.PoolAlloc5a2.states_into_pb_heapMax_ok m hfull.spqrFull hspqr
        unpooledEncIntoPbPhys unpooledEncIntoPbSlots unpooledDecIntoPbPhys unpooledDecIntoPbSlots
        encSN decSN m.mallocStackNeed m.freeStackNeed
        (cli_memcpy_uninit_of_nonProtocol hfull hstat .full) (hrt.rust_no_alloc_shim_ok hrt_ctx)
        (fun a s => hrt.rust_alloc_ok m a s hrt_ctx hm)
        (fun p r a s => hrt.rust_dealloc_block_ok m p r a s hrt_ctx hm)
        (fun oP sP enc a s _ _ _ _ =>
          cli_poly_encoder_into_pb_gib2_ok hfull hrt i Q sp0 γ hstat hm oP sP enc a s)
        (fun oP sP dec a s _ _ _ _ =>
          cli_poly_decoder_into_pb_gib2_ok hfull hrt i Q sp0 γ hstat hm oP sP dec a s)
        (cliGib2_heap_le_max hfull i Q sp0 γ) selfP sretP st pa sa
    encode_to_vec_ok := fun outP selfP dq st pa sa _ _ _ _ =>
      LibsignalBinary.Proofs.Spqr.Top.pq_ratchet_encode_to_vec_heapMax_ok m hfull.spqrFull
        m.mallocStackNeed hspqr (nonProtocol_to_memcpy hstat)
        (hrt.rust_no_alloc_shim_ok hrt_ctx) (fun a s => hrt.rust_alloc_ok m a s hrt_ctx hm)
        (cliGib2_heap_le_max hfull i Q sp0 γ) outP selfP dq st pa sa
    drop_pq_state_ok := fun ptr st pa sa _ _ =>
      (LibsignalBinary.Proofs.Spqr.Top.spqr_full_satisfies hfull.spqrFull).drop_pq_ratchet_state_pb_ok
        m ptr st pa sa m.freeStackNeed hspqr
        (fun p r a s => hrt.rust_dealloc_block_ok m p r a s hrt_ctx hm) }

/-- `.gib2` `spqr::initial_state` contract for `Natural/Bug17`'s `minVersion = V0` Bob params. -/
theorem natBug17_spqr_initial_state_b2a_v0_of_nonProtocol {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqParams dqKey : Dfrac)
    (unauth : Bool) (authKey : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrInitialStateSym) ctx
      (spqrInitialStateB2AV0CallSpec natBug17SpqrInitB2A m.Heap m.Block
        (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) 1572864 384
        paramsPtr authKeyPtr sretPtr dqParams dqKey unauth authKey physAvail slotsAvail) := by
  intro onExit m rb cap hsp hneed
  refine AtomSep.Reaches.assert_pure (φ := authKey.length = 32)
    (by dsimp only [spqrInitialStateB2AV0CallSpec]; sep_frame) fun hlen32 => ?_
  let params := natBug17SpqrParams unauth authKey
  let deps := natBug17SpqrInitApiDeps hfull hrt i Q sp0 γ hstat hm
  have hlen_p : params.authKey.length = 32 := by
    simp [params, natBug17SpqrParams, libsignalSpqrParams, keyToBytes32]
  have hres : LibsignalBinary.Proofs.Spqr.StatesRecvDefs.initialStateRes
      realCrypto.F realPqxdhPrims.K params = .ok (natBug17SpqrInitB2A unauth authKey) := by
    unfold LibsignalBinary.Proofs.Spqr.StatesRecvDefs.initialStateRes
    rw [natBug17SpqrInitB2A_initialState_ok unauth authKey]
  have hstk : LibsignalBinary.Proofs.Spqr.InitApiDefs.initialStateStackNeed
      deps.allocSN deps.authNewSN deps.intoPbSN deps.encSN deps.dropPqSN ≤
      65536 + Nat.max m.mallocStackNeed m.reallocStackNeed := by
    have ⟨hms, hfs, hrs⟩ : m.mallocStackNeed = 4880 ∧ m.freeStackNeed = 1680 ∧
        m.reallocStackNeed = 4960 := ⟨rfl, rfl, rfl⟩
    dsimp only [deps, natBug17SpqrInitApiDeps]
    rw [hms, hfs, hrs]; decide
  have hbud :
      LibsignalBinary.Proofs.Spqr.InitApiDefs.initialStatePhysNeed
        realCrypto.F realPqxdhPrims.K deps.authNewPhys deps.intoPbPhys deps.encPhys params ≤
        1572864 ∧
      LibsignalBinary.Proofs.Spqr.InitApiDefs.initialStateSlotsNeed
        realCrypto.F realPqxdhPrims.K deps.authNewSlots deps.intoPbSlots deps.encSlots params ≤
        384 := by
    have hver : params.version = .v1 := rfl
    have hdir : params.direction = .b2a := rfl
    dsimp only [deps, natBug17SpqrInitApiDeps,
      LibsignalBinary.Proofs.Spqr.InitApiDefs.initialStatePhysNeed,
      LibsignalBinary.Proofs.Spqr.InitApiDefs.initialStateSlotsNeed]
    rw [hver]
    dsimp only [LibsignalBinary.Proofs.Spqr.InitApiDefs.initInnerPhysNeed,
      LibsignalBinary.Proofs.Spqr.InitApiDefs.initInnerSlotsNeed,
      LibsignalBinary.Proofs.Spqr.KdfAuthDefs.authNewPhysNeed,
      LibsignalBinary.Proofs.Spqr.KdfAuthDefs.authNewSlotsNeed,
      LibsignalBinary.Proofs.Spqr.KdfAuthUpdate.authUpdatePhysNeed,
      LibsignalBinary.Proofs.Spqr.KdfAuthUpdate.authUpdateSlotsNeed]
    simp only [show 32 + params.authKey.length ≤ MAX_MALLOC_REQ by
      unfold MAX_MALLOC_REQ; omega, ↓reduceIte]
    have hp_cl : LibsignalBinary.Proofs.Spqr.InitApiDefs.optAllocPhysCost params.authKey.length ≤
        131072 + 48 * 32 := optAllocPhysCost_le_tiny (by omega) (by omega)
    have hp_ak32 := optAllocPhysCost_le_tiny (req := 32 + params.authKey.length)
      (cap := 64) (by omega) (by omega)
    have hp_into : LibsignalBinary.Proofs.Spqr.StatesIntoPbBase.statesIntoPbPhysNeed
        unpooledEncIntoPbPhys unpooledDecIntoPbPhys
        (LibsignalBinary.Proofs.Spqr.InitApiDefs.initInnerInitState
          realCrypto.F params.direction params.authKey) ≤ 149504 := by
      rw [hdir]
      simp only [LibsignalBinary.Proofs.Spqr.InitApiDefs.initInnerInitState,
        LibsignalBinary.Proofs.Spqr.StatesIntoPbBase.statesIntoPbPhysNeed]
      decide
    have hs_into : LibsignalBinary.Proofs.Spqr.StatesIntoPbBase.statesIntoPbSlotsNeed
        unpooledEncIntoPbSlots unpooledDecIntoPbSlots
        (LibsignalBinary.Proofs.Spqr.InitApiDefs.initInnerInitState
          realCrypto.F params.direction params.authKey) ≤ 32 := by
      rw [hdir]
      simp only [LibsignalBinary.Proofs.Spqr.InitApiDefs.initInnerInitState,
        LibsignalBinary.Proofs.Spqr.StatesIntoPbBase.statesIntoPbSlotsNeed]
      decide
    have henc_len : (CryptoVerification.LibsignalSpqrV1.Proto.encodeState
        (initPqRatchetState realCrypto.F realPqxdhPrims.K params)).length ≤ 1208 := by
      have hinner_le := CryptoVerification.SpqrV1.Top.StateSize.initInner_spqrDeps_raw_le
        (F := realCrypto.F) (K := realPqxdhPrims.K) (v := .v1)
        (dir := .b2a) (authKey := params.authKey)
        (inner? := some (LibsignalBinary.Proofs.Spqr.InitApiDefs.initInnerInitState
          realCrypto.F .b2a params.authKey).into_pb) rfl
      have hlen_e := CryptoVerification.SpqrV1.Top.StateSize.encodeState_length_le_rawPqState
        (initPqRatchetState realCrypto.F realPqxdhPrims.K params)
      have hraw : CryptoVerification.SpqrV1.Top.StateSize.rawPqState
          (initPqRatchetState realCrypto.F realPqxdhPrims.K params) =
          params.authKey.length + 0 +
          CryptoVerification.SpqrV1.Top.StateSize.optRaw
            CryptoVerification.SpqrV1.Top.StateSize.rawPqInner
            (LibsignalBinary.Proofs.Spqr.StatesRecvDefs.initInnerPbVal
              realCrypto.F realPqxdhPrims.K .v1 .b2a params.authKey) := rfl
      rw [LibsignalBinary.Proofs.Spqr.InitApiDefs.initInnerPbVal_v1] at hraw
      simp only [Option.map] at hinner_le; omega
    have hp_enc : LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase.pqRatchetEncodePhysNeed
        (initPqRatchetState realCrypto.F realPqxdhPrims.K params) ≤ 131072 + 48 * 1208 := by
      unfold LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase.pqRatchetEncodePhysNeed
      split <;> [omega; (rw [mallocPhysCost_tiny (by omega)]; omega)]
    have hs_enc := LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase.pqRatchetEncodeSlotsNeed_le_32
      (initPqRatchetState realCrypto.F realPqxdhPrims.K params)
    have ⟨hs_cl, hs_ak32⟩ :
        LibsignalBinary.Proofs.Spqr.InitApiDefs.optAllocSlotsCost params.authKey.length ≤ 32 ∧
        LibsignalBinary.Proofs.Spqr.KdfConcat.optAllocSlotsCost (32 + params.authKey.length) ≤ 32 :=
      ⟨optAllocSlotsCost_le_32 _, optAllocSlotsCost_le_32 _⟩
    have ⟨ep32, ep53, ep64, es32, es53, es64⟩ :
        mallocPhysCost 32 = 132608 ∧ mallocPhysCost 53 = 133616 ∧ mallocPhysCost 64 = 134144 ∧
        mallocSlotsCost 32 = 32 ∧ mallocSlotsCost 53 = 32 ∧ mallocSlotsCost 64 = 32 := by decide
    exact ⟨by rw [ep32, ep53, ep64]; omega, by rw [es32, es53, es64]; omega⟩
  have hcore := spqr_initial_state_noNull_sym_ok realCrypto.F realPqxdhPrims.K m deps
    paramsPtr authKeyPtr sretPtr dqParams dqKey params emp physAvail slotsAvail
    hfull.spqrFull.initApi
    (Entails.trans (nonProtocol_to_spqrFull hstat) (by extract_loaded_ctx))
    hlog (Or.inl (by unfold MAX_MALLOC_REQ; omega))
  refine LibsignalBinary.Proofs.Protocol.PoolAlloc4d.abiCallOk_conseq
    (spec' := spqrInitialStateB2AV0CallSpec natBug17SpqrInitB2A m.Heap m.Block
      (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) 1572864 384
      paramsPtr authKeyPtr sretPtr dqParams dqKey unauth authKey physAvail slotsAvail)
    hcore hstk
    (fun _ => by
      dsimp only [spqrInitialStateB2AV0CallSpec, spqrInitialStateNoNullSpec]
      refine pure_sepConj_elim_left fun ⟨hx0, hx8, _, _, hs_al, hs_bnd, hpa, hsa⟩ => ?_
      rw [spqrRawParamsOwn_eq_paramsOwn_b2a_v0 _ _ _ _ unauth authKey hlen32]
      exact pure_sepConj_intro_left
        ⟨hx0, hx8, hs_al, hs_bnd, by rw [hlen_p]; decide,
         Nat.le_trans hbud.1 hpa, Nat.le_trans hbud.2 hsa⟩ (by sep_perm))
    (fun _ _ => by
      dsimp only [spqrInitialStateB2AV0CallSpec, spqrInitialStateNoNullSpec]
      rw [hres]
      dsimp only [LibsignalBinary.Proofs.Spqr.Defs.ByteVecResultOwn]
      have hvec_eq : SpqrByteVecOwn m.Block (sretPtr + 8#64) .full
            (natBug17SpqrInitB2A unauth authKey) =
          RustVecU8Own m.Block (sretPtr + 8#64) .full (natBug17SpqrInitB2A unauth authKey) := rfl
      rw [hvec_eq, spqrRawParamsOwn_eq_paramsOwn_b2a_v0 _ _ _ _ unauth authKey hlen32]
      refine sepExists_mono fun pa' => sepExists_mono fun sa' =>
        pure_sepConj_elim_left fun ⟨hpa', hsa'⟩ =>
          pure_sepConj_intro_left
            ⟨Nat.le_trans (Nat.sub_le_sub_left hbud.1 physAvail) hpa',
             Nat.le_trans (Nat.sub_le_sub_left hbud.2 slotsAvail) hsa'⟩ ?_
      rw [sepConj_assoc, sepConj_assoc, AtomSep.sepConj_emp]
      exact pure_sepConj_elim_left fun _ => by dsimp only [params]; sep_perm)
    rb cap hsp hneed

/-! ## 3. Separation-Logic Helpers for `ProtoInitBobSessionDecomp` with `minVer = 0#32` -/

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

private theorem hq_idem (w : BitVec 128) : word128OfBytesLE (leBytes128 w) 0 = w := by simp

private theorem ptsTo_to_uninit {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst hlen; exact ptsTo_uninit_of_full p bs

private theorem split32_16 {p : BitVec 64} {bs : List (BitVec 8)} (h : bs.length = 32) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) := by
  conv_lhs => rw [← leBytes128_pair_of_len32 h]
  rw [ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]),
      show (leBytes128 (word128OfBytesLE bs 0)).length = 16 by
        simp [AtomSep.Pure.leBytes128_length]]

private theorem split48_16 {p : BitVec 64} {bs : List (BitVec 8)} (h : bs.length = 48) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
        ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32))) := by
  have c0 : leBytes128 (word128OfBytesLE bs 0) = (bs.drop 0).take 16 :=
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
  have c1 : leBytes128 (word128OfBytesLE bs 16) = (bs.drop 16).take 16 :=
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
  have c2 : leBytes128 (word128OfBytesLE bs 32) = (bs.drop 32).take 16 :=
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
  have hcat : leBytes128 (word128OfBytesLE bs 0) ++
      (leBytes128 (word128OfBytesLE bs 16) ++ leBytes128 (word128OfBytesLE bs 32)) = bs := by
    rw [c0, c1, c2, List.drop_zero,
        List.take_of_length_le (show (bs.drop 32).length ≤ 16 by simp [h]),
        show bs.drop 32 = (bs.drop 16).drop 16 by rw [List.drop_drop],
        List.take_append_drop, List.take_append_drop]
  conv_lhs => rw [← hcat]
  rw [ptsTo_append (by simp),
      show (leBytes128 (word128OfBytesLE bs 0)).length = 16 by simp,
      ptsTo_append (by simp),
      show (leBytes128 (word128OfBytesLE bs 16)).length = 16 by simp]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem pack_spqr_params_v0 (p authPtr : BitVec 64) (pqrKey pad4 : List (BitVec 8))
    (maxJump : BitVec 32) (hp : p.toNat + 0x28 ≤ 2 ^ 64) (hpad4 : pad4.length = 4)
    (haNe : authPtr ≠ 0#64) (haBnd : authPtr.toNat + 32 ≤ 2 ^ 64) (hpqr32 : pqrKey.length = 32) :
    (ptsToU64 p .full authPtr ∗
      ptsToU64 (p + 8#64) .full (BitVec.zeroExtend 64 (32#32 : BitVec 32)) ∗
      ptsToU32 (p + 16#64) .full maxJump ∗
      ptsTo (p + 20#64) .full (leBytes128 (word128OfBytesLE natBug17Cst470Bytes 0)) ∗
      ptsTo (p + 36#64) .full pad4 ∗
      ptsTo authPtr .full pqrKey) ⊢
    SpqrRawParamsOwn p authPtr .full .full pqrKey maxJump 2000#32 1#32 1#32 0#32 := by
  have hcst470 : leBytes128 (word128OfBytesLE natBug17Cst470Bytes 0) =
      leBytes32 2000#32 ++ (leBytes32 1#32 ++ (leBytes32 1#32 ++ leBytes32 0#32)) := by decide
  have hw32 : BitVec.zeroExtend 64 (32#32 : BitVec 32) = BitVec.ofNat 64 pqrKey.length := by
    rw [hpqr32]; rfl
  rw [hcst470, hw32,
      ptsTo_append (by simp), show (leBytes32 2000#32).length = 4 by simp,
      ptsTo_append (by simp), show (leBytes32 1#32).length = 4 by simp,
      ptsTo_append (by simp), show (leBytes32 1#32).length = 4 by simp]
  dsimp only [SpqrRawParamsOwn, ptsToU64, ptsToU32]
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  rw [pure_eq_emp ⟨hp, hpad4, haNe, by omega, by omega⟩, emp_sepConj]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem forget_spqr_params_v0 (p authPtr : BitVec 64) (pqrKey : List (BitVec 8))
    (maxJump : BitVec 32) (hpqr32 : pqrKey.length = 32) :
    SpqrRawParamsOwn p authPtr .full .full pqrKey maxJump 2000#32 1#32 1#32 0#32 ⊢
      |==> (ptsToUninit p 40 ∗ ptsToUninit authPtr 32) := by
  dsimp only [SpqrRawParamsOwn, ptsToU64, ptsToU32]
  apply AtomSep.sepExists_elim; intro pad4
  apply AtomSep.pure_sepConj_elim_left; intro ⟨_, hpad4, _, _, _⟩
  sep_rw [ptsTo_uninit_of_full p (leBytes64 authPtr),
          ptsTo_uninit_of_full (p + 8#64) (leBytes64 (BitVec.ofNat 64 pqrKey.length)),
          ptsTo_uninit_of_full (p + 0x10#64) (leBytes32 maxJump),
          ptsTo_uninit_of_full (p + 0x14#64) (leBytes32 2000#32),
          ptsTo_uninit_of_full (p + 0x18#64) (leBytes32 1#32),
          ptsTo_uninit_of_full (p + 0x1c#64) (leBytes32 1#32),
          ptsTo_uninit_of_full (p + 0x20#64) (leBytes32 0#32),
          ptsTo_to_uninit (p := p + 0x24#64) (n := 4) hpad4,
          ptsTo_to_uninit (p := authPtr) (n := 32) hpqr32]
  simp only [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length]
  have hm : (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 0x10#64) 4 ∗
      ptsToUninit (p + 0x14#64) 4 ∗ ptsToUninit (p + 0x18#64) 4 ∗ ptsToUninit (p + 0x1c#64) 4 ∗
      ptsToUninit (p + 0x20#64) 4 ∗ ptsToUninit (p + 0x24#64) 4) ⊢ ptsToUninit p 40 := by
    rw [show (40 : Nat) = 36 + 4 from rfl, ptsToUninit_add (by decide),
        show (36 : Nat) = 32 + 4 from rfl, ptsToUninit_add (by decide),
        show (32 : Nat) = 28 + 4 from rfl, ptsToUninit_add (by decide),
        show (28 : Nat) = 24 + 4 from rfl, ptsToUninit_add (by decide),
        show (24 : Nat) = 20 + 4 from rfl, ptsToUninit_add (by decide),
        show (20 : Nat) = 16 + 4 from rfl, ptsToUninit_add (by decide),
        show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide)]
    sep_cancel
  refine Entails.trans ?_ (bupd_intro _); sep_rw [hm]; sep_cancel

private theorem pack_rustVecU8_fixed {block : BitVec 64 → Nat → SepProp}
    {hdrPtr bufPtr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hlen : bs.length = n) (hn : 0 < n) (hn63 : n < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + n ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 n) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 n) ∗
      ptsTo bufPtr .full bs ∗ block bufPtr n) ⊢ RustVecU8Own block hdrPtr .full bs := by
  dsimp only [RustVecU8Own]
  refine Entails.trans ?_ (sepExists_intro _ n)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [hlen, show n ≠ 0 by omega, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
  rw [pure_eq_emp ⟨hhdr, Nat.le_refl n, hn63, hne, hbnd⟩, emp_sepConj]; sep_perm

private theorem pack_sd0 {block : BitVec 64 → Nat → SepProp}
    {base oikBuf tikBuf rkBuf ekBuf pqBuf : BitVec 64} {pqCap : Nat}
    {ourIk theirIk : IdentityKey} {rk : List (BitVec 8)} {theirEk : PublicKey}
    {pqState scTail ppkTail pkbTail : List (BitVec 8)}
    (hbase344 : base.toNat + 344 ≤ 2 ^ 64)
    (hoik33 : ourIk.serialize.length = 33) (hoikNe : oikBuf ≠ 0#64)
    (hoikBnd : oikBuf.toNat + 33 ≤ 2 ^ 64)
    (htik33 : theirIk.serialize.length = 33) (htikNe : tikBuf ≠ 0#64)
    (htikBnd : tikBuf.toNat + 33 ≤ 2 ^ 64)
    (hrk32 : rk.length = 32) (hrkNe : rkBuf ≠ 0#64) (hrkBnd : rkBuf.toNat + 32 ≤ 2 ^ 64)
    (hek33 : theirEk.serialize.length = 33) (hekNe : ekBuf ≠ 0#64)
    (hekBnd : ekBuf.toNat + 33 ≤ 2 ^ 64)
    (hpqLe : pqState.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63) (hpqNe : pqBuf ≠ 0#64)
    (hpqBnd : pqBuf.toNat + pqCap ≤ 2 ^ 64)
    (hscTail : scTail.length = 96) (hppkTail : ppkTail.length = 40)
    (hpkbTail : pkbTail.length = 24) :
    (ptsToU64 base .full 33#64 ∗ ptsToU64 (base + 8#64) .full oikBuf ∗
      ptsToU64 (base + 0x10#64) .full 33#64 ∗ ptsToU64 (base + 0x18#64) .full 33#64 ∗
      ptsToU64 (base + 0x20#64) .full tikBuf ∗ ptsToU64 (base + 0x28#64) .full 33#64 ∗
      ptsToU64 (base + 0x30#64) .full 32#64 ∗ ptsToU64 (base + 0x38#64) .full rkBuf ∗
      ptsTo (base + 0x40#64) .full (leBytes128 (word128OfBytesLE cst16_off480Atom.bytes 0)) ∗
      ptsToU64 (base + 0x50#64) .full 8#64 ∗ ptsToU64 (base + 0x58#64) .full 0#64 ∗
      ptsToU64 (base + 0x60#64) .full 33#64 ∗ ptsToU64 (base + 0x68#64) .full ekBuf ∗
      ptsToU64 (base + 0x70#64) .full 33#64 ∗
      ptsTo (base + 0x78#64) .full (leBytes128 (pqBuf ++ BitVec.ofNat 64 pqCap)) ∗
      ptsToU64 (base + 0x88#64) .full (BitVec.ofNat 64 pqState.length) ∗
      ptsToU64 (base + 0x90#64) .full vecNoneNicheWord ∗
      ptsTo (base + 0x98#64) .full scTail ∗
      ptsToU64 (base + 0xf8#64) .full vecNoneNicheWord ∗
      ptsTo (base + 0x100#64) .full ppkTail ∗
      ptsToU64 (base + 0x128#64) .full vecNoneNicheWord ∗
      ptsTo (base + 0x130#64) .full pkbTail ∗
      ptsTo (base + 0x148#64) .full (leBytes128 (word128OfBytesLE cst16_off490Atom.bytes 0)) ∗
      ptsTo oikBuf .full ourIk.serialize ∗ block oikBuf 33 ∗
      ptsTo tikBuf .full theirIk.serialize ∗ block tikBuf 33 ∗
      ptsTo rkBuf .full rk ∗ block rkBuf 32 ∗
      ptsTo ekBuf .full theirEk.serialize ∗ block ekBuf 33 ∗
      (if pqCap = 0 then emp
       else ptsTo pqBuf .full pqState ∗
         ptsToUninit (pqBuf + BitVec.ofNat 64 pqState.length) (pqCap - pqState.length) ∗
         block pqBuf pqCap)) ⊢
    SessionStructureOwn block base .full (protoSessionNew 4#8 ourIk theirIk rk theirEk pqState) := by
  have hcst480 : leBytes128 (word128OfBytesLE cst16_off480Atom.bytes 0) =
      leBytes64 32#64 ++ leBytes64 0#64 := by decide
  have hcst490 : leBytes128 (word128OfBytesLE cst16_off490Atom.bytes 0) =
      leBytes32 4#32 ++ (leBytes32 0#32 ++ (leBytes32 0#32 ++ leBytes32 0#32)) := by decide
  have hsplit490 :
      ptsTo (base + 0x148#64) .full (leBytes128 (word128OfBytesLE cst16_off490Atom.bytes 0)) =
      (ptsToU32 (base + 0x148#64) .full 4#32 ∗ ptsToU32 (base + 0x14c#64) .full 0#32 ∗
        ptsToU32 (base + 0x150#64) .full 0#32 ∗ ptsToU32 (base + 0x154#64) .full 0#32) := by
    rw [hcst490, ptsTo_append (by simp), show (leBytes32 4#32).length = 4 by simp,
        ptsTo_append (by simp), show (leBytes32 0#32).length = 4 by simp,
        ptsTo_append (by simp), show (leBytes32 0#32).length = 4 by simp]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; rfl
  rw [hcst480, AtomSep.Pure.leBytes128_append, hsplit490,
      ← ptsToU64_pair_eq (base + 0x40#64), ← ptsToU64_pair_eq (base + 0x78#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hoik := pack_rustVecU8_fixed (block := block) (hdrPtr := base) (n := 33)
    (by omega) hoik33 (by decide) (by decide) hoikNe hoikBnd
  have htik := pack_rustVecU8_fixed (block := block) (hdrPtr := base + 0x18#64) (n := 33)
    (by bv_omega) htik33 (by decide) (by decide) htikNe htikBnd
  have hrk := pack_rustVecU8_fixed (block := block) (hdrPtr := base + 0x30#64) (n := 32)
    (by bv_omega) hrk32 (by decide) (by decide) hrkNe hrkBnd
  have hek := pack_rustVecU8_fixed (block := block) (hdrPtr := base + 0x60#64) (n := 33)
    (by bv_omega) hek33 (by decide) (by decide) hekNe hekBnd
  have hrc : (ptsToU64 (base + 0x48#64) .full 0#64 ∗ ptsToU64 (base + 0x50#64) .full 8#64 ∗
      ptsToU64 (base + 0x58#64) .full 0#64) ⊢ VecProtoChainOwn block (base + 0x48#64) .full [] := by
    dsimp only [VecProtoChainOwn]; refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ 8#64)
    simp only [List.length_nil, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, Nat.le_refl 0, by decide, by decide, by decide, by decide,
      by decide⟩, emp_sepConj]; sep_perm
  have hpq : (ptsToU64 (base + 0x78#64) .full (BitVec.ofNat 64 pqCap) ∗
      ptsToU64 (base + 0x80#64) .full pqBuf ∗
      ptsToU64 (base + 0x88#64) .full (BitVec.ofNat 64 pqState.length) ∗
      (if pqCap = 0 then emp else ptsTo pqBuf .full pqState ∗
        ptsToUninit (pqBuf + BitVec.ofNat 64 pqState.length) (pqCap - pqState.length) ∗
        block pqBuf pqCap)) ⊢ RustVecU8Own block (base + 0x78#64) .full pqState := by
    dsimp only [RustVecU8Own]; refine Entails.trans ?_ (sepExists_intro _ pqCap)
    refine Entails.trans ?_ (sepExists_intro _ pqBuf)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, hpqLe, hpq63, hpqNe, hpqBnd⟩, emp_sepConj]; sep_perm
  have hsc : (ptsToU64 (base + 0x90#64) .full vecNoneNicheWord ∗
      ptsTo (base + 0x98#64) .full scTail) ⊢ OptProtoChainOwn block (base + 0x90#64) .full none := by
    dsimp only [OptProtoChainOwn]; refine Entails.trans ?_ (sepExists_intro _ scTail)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, hscTail⟩, emp_sepConj]; sep_perm
  have hppk : (ptsToU64 (base + 0xf8#64) .full vecNoneNicheWord ∗
      ptsTo (base + 0x100#64) .full ppkTail) ⊢
      OptPendingPreKeyOwn block (base + 0xf8#64) .full none := by
    dsimp only [OptPendingPreKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ ppkTail)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, hppkTail⟩, emp_sepConj]; sep_perm
  have hpkb : (ptsToU64 (base + 0x128#64) .full vecNoneNicheWord ∗
      ptsTo (base + 0x130#64) .full pkbTail) ⊢
      OptPendingKyberOwn block (base + 0x128#64) .full none := by
    dsimp only [OptPendingKyberOwn]; refine Entails.trans ?_ (sepExists_intro _ pkbTail)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, hpkbTail⟩, emp_sepConj]; sep_perm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hoik htik hrk hek
  dsimp only [SessionStructureOwn, protoSessionNew]
  rw [show (4#8 : BitVec 8).zeroExtend 32 = 4#32 from rfl, pure_eq_emp hbase344, emp_sepConj]
  sep_rw [hoik, htik, hrk, hrc, hek, hpq, hsc, hppk, hpkb]; sep_cancel

/-! ## 4. `CalleeEnv` and Terminating `AbiCallOk` for `Natural/Bug17` `initialize_bob_session` -/

private def initBobCalleesV0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed : Nat) : CalleeEnv :=
  calleeEnvOfList pl protoInitBobSessionMachCFG.symSigs [
    fun s => ∃ pa sa, s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun s => ∃ pPtr aPtr sretPtr unauth aKey pa sa,
      s = abiCallSpecSret 1 0 (spqrInitialStateB2AV0CallSpec spqrInitB2A m.Heap m.Block
        (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) 1572864 384
        pPtr aPtr sretPtr .full .full unauth aKey pa sa),
    fun s => ∃ sretPtr selfPtr kpPtr ckPtr dqKp sd kp ck pa sa,
      s = abiCallSpecSret 3 0 (sessionStateWithSenderChainSpec m.Heap m.Block
        sretPtr selfPtr kpPtr ckPtr dqKp .full sd kp ck pa sa
        sessionStateWithSenderChainPhysNeed sessionStateWithSenderChainSlotsNeed
        (sessionStateWithSenderChainStackNeed m)),
    fun s => ∃ pkPtr pk pa sa,
      s = abiCallSpec 1 2 (publicKeySerializeSpec m pkPtr dqP pk pa sa),
    fun _ => False,
    fun s => ∃ sretAccPtr,
      s = abiCallSpecSret 1 0 (pqxdhAcceptSpec F kyberDecaps m.Heap m.Block
        sretAccPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed),
    fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False
  ]

private theorem csinv_maxJump (selfSess : Bool) :
    (if ConditionHolds .EQ
        (AtomSep.subPState (BitVec.zeroExtend 32 (if selfSess then 1#8 else 0#8)) 0#32) then
      25000#32 else ~~~0#32) = (if selfSess then 0xffffffff#32 else 25000#32) := by
  cases selfSess <;> decide

set_option maxHeartbeats 800000 in
/-- Terminating `AbiCallOk` contract for `Natural/Bug17`'s `ratchet::initialize_bob_session`
(`minVersion = V0`, `rfl`-identical to `Cli.ExtDepsProtocol3.initializeBobSessionSpec`). -/
theorem natBug17_initialize_bob_session_of_ctx_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (acceptPhysNeed acceptSlotsNeed acceptStackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded initializeBobSessionAtom pl)
    (hro470 : ctx ⊢ ptsTo (pl.atomAddr cst16_off470AtomId) .discarded natBug17Cst470Bytes)
    (hro490 : ctx ⊢ ptsTo (pl.atomAddr cst16_off490AtomId) .discarded cst16_off490Atom.bytes)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hspqr_v0 : ∀ pPtr aPtr srPtr dqParams dqKey unauth aKey pa sa,
      AbiCallOk onExit (pl.symAddr spqrInitialStateSym) ctx
        (spqrInitialStateB2AV0CallSpec spqrInitB2A m.Heap m.Block
          (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) 1572864 384
          pPtr aPtr srPtr dqParams dqKey unauth aKey pa sa))
    (haccept_ok : ∀ sretAccPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr pqxdhAcceptSym) ctx
        (pqxdhAcceptSpec F kyberDecaps m.Heap m.Block sretAccPtr paramsPtr ctBoxPtr dqP dqCt
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
          physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed))
    (hpn : acceptPhysNeed + initBobPostAcceptPhysNeed ≤ physNeed := by omega)
    (hsln : acceptSlotsNeed + initBobPostAcceptSlotsNeed ≤ slotsNeed := by omega)
    (hsn : 768 + Nat.max acceptStackNeed (initBobPostAcceptSubStack m) ≤ stackNeed := by omega)
    (bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Prop := fun _ _ _ _ _ _ _ => True) :
    AbiCallOk onExit (pl.symAddr initializeBobSessionSym) ctx
      (initializeBobSessionSpec m.Heap m.Block pqxdhBobPreDecapsOk
        (pqxdhBobEval F kyberDecaps spqrInitB2A)
        sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
        ourOpkKp selfSess ourRatchetKp
        physAvail slotsAvail physNeed slotsNeed stackNeed bobPre) := by
  unfold initializeBobSessionSym; rw [hpl.sym_50]
  have hro480 : ctx ⊢ ptsTo (pl.atomAddr cst16_off480AtomId) .discarded cst16_off480Atom.bytes :=
    Entails.trans hsess (Entails.trans (by unfold ProtocolSessionCtx; sep_cancel)
      (Entails.trans (ro_alias_cst16_off480 hpl)
        (AtomSep.ObjLink.roDataAtomLoaded_noRelocs (atom := cst16_off480Atom)
          (by decide) (by decide))))
  let roCtx : SepProp :=
    ptsTo (pl.atomAddr cst16_off470AtomId) .discarded natBug17Cst470Bytes ∗
    ptsTo (pl.atomAddr cst16_off480AtomId) .discarded cst16_off480Atom.bytes ∗
    ptsTo (pl.atomAddr cst16_off490AtomId) .discarded cst16_off490Atom.bytes
  let spec := initializeBobSessionSpec m.Heap m.Block pqxdhBobPreDecapsOk
    (pqxdhBobEval F kyberDecaps spqrInitB2A) sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr
    dqP dqCt dqRkp ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
    ourOpkKp selfSess ourRatchetKp physAvail slotsAvail physNeed slotsNeed stackNeed bobPre
  let specC : AbiSpec :=
    { stackNeed := spec.stackNeed
      pre := fun rb => roCtx ∗ spec.pre rb
      post := fun rb rb' => |==> spec.post rb rb' }
  refine abiCallOk_conseq_bupd_ctx (spec := specC) (Nat.le_refl _)
    (fun _ => by
      have hro : ctx ⊢ roCtx := by
        dsimp only [roCtx]
        exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (AtomSep.sepConj_mono hro470
          (Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (AtomSep.sepConj_mono hro480 hro490)))
      exact Entails.trans (sepConj_mono_left _ hro) Entails.rfl)
    (fun _ _ => Entails.rfl) ?_
  let subStack := stackNeed - 768
  let callees := initBobCalleesV0 F kyberDecaps spqrInitB2A m paramsPtr ctBoxPtr dqP dqCt
    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
    physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed
  have hnoVen : ∀ {t : AtomSep.ObjLink.TargetRef} (r : AtomSep.ObjLink.RelocSite),
      r ∈ initializeBobSessionAtom.relocs → (r.kind = .call26 ∨ r.kind = .jump26) → r.target = t →
      pl.veneerAt initializeBobSessionAtom.id r.offset = none :=
    fun r hr hk ht => protoInitBobSession_noVen pl
      (fun off _ => hpl.no_veneers initializeBobSessionAtom.id off) r hr hk ht
  have hsub_all : acceptStackNeed ≤ subStack ∧ initBobPostAcceptSubStack m ≤ subStack := by
    have hle : acceptStackNeed.max (initBobPostAcceptSubStack m) ≤ subStack := by
      dsimp only [subStack]; omega
    exact ⟨Nat.le_trans (Nat.le_max_left _ _) hle, Nat.le_trans (Nat.le_max_right _ _) hle⟩
  have hsub_acc : acceptStackNeed ≤ subStack := hsub_all.1
  have hsub_post : initBobPostAcceptSubStack m ≤ subStack := hsub_all.2
  have hsub_spqr : 65536 + Nat.max m.mallocStackNeed m.reallocStackNeed ≤ subStack :=
    Nat.le_trans (Nat.le_max_left _ _) hsub_post
  have hsub_wsc : sessionStateWithSenderChainStackNeed m ≤ subStack :=
    Nat.le_trans (Nat.le_max_right _ _) hsub_post
  have hsub_malloc : m.mallocStackNeed ≤ subStack :=
    Nat.le_trans (Nat.le_add_left _ 65536)
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) 65536) hsub_spqr)
  have hsub_pkser : 32 + m.mallocStackNeed ≤ subStack := by
    have hm := Nat.le_trans
      (Nat.add_le_add_left (Nat.le_max_left m.mallocStackNeed m.reallocStackNeed) 65536) hsub_spqr
    omega
  have hcallees : VDec.Lift.CalleeAbiEnv onExit initializeBobSessionAtom pl ctx subStack
      protoInitBobSessionMachCFG.symSigs callees protoInitBobSessionMachCFG.sretSyms :=
    calleeAbiEnv_ofList fun i _ h => match i with
      | 0 => by
        cases h; exact calleeEntryOk_abi rfl (fun r hr hk ht => hnoVen r hr hk ht)
          fun _ ⟨pa, sa, hs⟩ =>
          ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [rdlAllocSpec]; omega,
            rt.rust_alloc_ok m pa sa hrt hm⟩
      | 1 => by
        cases h; exact calleeEntryOk_abi rfl (fun r hr hk ht => hnoVen r hr hk ht) fun _ hs =>
          ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [rustNoAllocShimSpec]; omega,
            rt.rust_no_alloc_shim_ok hrt⟩
      | 2 => by
        cases h; exact calleeEntryOk_abi_sret rfl (fun r hr hk ht => hnoVen r hr hk ht)
          fun _ ⟨pPtr, aPtr, sretP, unauth, aKey, pa, sa, hs⟩ =>
          ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [spqrInitialStateB2AV0CallSpec]; omega,
            hspqr_v0 pPtr aPtr sretP .full .full unauth aKey pa sa⟩
      | 3 => by
        cases h; exact calleeEntryOk_abi_sret rfl (fun r hr hk ht => hnoVen r hr hk ht)
          fun _ ⟨sretP, selfP, kpP, ckP, dqKp, sd, kp, ck, pa, sa, hs⟩ =>
          ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [sessionStateWithSenderChainSpec]; omega,
            session_state_with_sender_chain_sym_ok m sretP selfP kpP ckP dqKp .full sd kp ck pa sa
              sessionStateWithSenderChainPhysNeed sessionStateWithSenderChainSlotsNeed
              (sessionStateWithSenderChainStackNeed m) hpl rt hcore
              (hsess.trans LibsignalBinary.Proofs.Protocol.Placement.protocolSessionCtx_to_core)
              hdrop hrt hm
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)⟩
      | 4 => by
        cases h; exact calleeEntryOk_abi rfl (fun r hr hk ht => hnoVen r hr hk ht)
          fun _ ⟨pkP, pk, pa, sa, hs⟩ =>
          ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [publicKeySerializeSpec]; omega,
            public_key_serialize_sym_ok m pkP dqP pk pa sa hpl rt hcore hrt hm⟩
      | 5 => by cases h; exact calleeEntryOk_falsePre fun _ hf => False.elim hf
      | 6 => by
        cases h; exact calleeEntryOk_abi_sret rfl (fun r hr hk ht => hnoVen r hr hk ht)
          fun _ ⟨sretAccP, hs⟩ =>
          ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [pqxdhAcceptSpec]; omega,
            haccept_ok sretAccP⟩
      | 7 | 8 | 10 | 11 | 12 => by cases h; exact calleeEntryOk_data
      | 9 => by cases h; exact calleeEntryOk_falsePre fun _ hf => False.elim hf
      | n + 13 => by cases h
  have hsym7 : callees.symAddr 7 = pl.atomAddr cst16_off470AtomId := by
    simp [callees, initBobCalleesV0, calleeEnvOfList, VDec.Lift.symAddrOfSigs,
      protoInitBobSessionMachCFG]
  have hsym11 : callees.symAddr 11 = pl.atomAddr cst16_off480AtomId := by
    simp [callees, initBobCalleesV0, calleeEnvOfList, VDec.Lift.symAddrOfSigs,
      protoInitBobSessionMachCFG]
  have hsym12 : callees.symAddr 12 = pl.atomAddr cst16_off490AtomId := by
    simp [callees, initBobCalleesV0, calleeEnvOfList, VDec.Lift.symAddrOfSigs,
      protoInitBobSessionMachCFG]
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16 initializeBobSessionAtom
    protoInitBobSessionMachCFG protoInitBobSessionHints protoInitBobSessionIR callees specC 2 0
    subStack hcode protoInitBobSession_decompiled protoInitBobSession_all64 rfl rfl rfl
    (by dsimp [specC, spec, initializeBobSessionSpec, protoInitBobSessionHints, subStack]; omega)
    ⟨fun _ => rfl, fun _ _ => rfl⟩ hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by omega))
  refine irFnOkWith_abiSret2 fun ab sretA a0 a1 hab => ?_
  have hab0_bnd : (ab 0).toNat + 672 ≤ 2 ^ 64 := by
    have h := (hab.1 0 672 (by simp [protoInitBobSessionIR])).2
    dsimp [Arm64.USER_VA_LIMIT] at h; omega
  have hab0_al : (ab 0).toNat % 16 = 0 := hab.2.mod16 (i := 0) (off := 0) (by decide)
  rw [show VDec.IR.allocasUninit ab protoInitBobSessionIR.allocas 0 =
      ptsToUninit (ab 0) 672 ∗ emp from rfl]
  dsimp only [specC, spec, initializeBobSessionSpec, roCtx]
  ir_pure_left ⟨hsret_eq, ha0_eq, ha1_eq, hsretAl, hsret344, hterm, _, hphys, hslots⟩
  subst sretA a0 a1
  have hab_sp0 : ptsToUninit (ab 0) 672 =
      (ptsToUninit (ab 0) 280 ∗ ptsToUninit (ab 0 + 280#64) 104 ∗
        ptsToUninit (ab 0 + 384#64) 288) := by
    rw [show (672 : Nat) = 384 + 288 from rfl, ptsToUninit_add (by decide),
        show (384 : Nat) = 280 + 104 from rfl, ptsToUninit_add (by decide)]
    simp only [sepConj_assoc]
  ir_sep_rw [hab_sp0]
  ir_blk protoInitBobSession_ir_0
  ir_call (abiCallSpecSret 1 0 (pqxdhAcceptSpec F kyberDecaps m.Heap m.Block (ab 0 + 280#64)
    paramsPtr ctBoxPtr dqP dqCt
    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
    physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed))
  rotate_left 1; · exact ⟨ab 0 + 280#64, rfl⟩
  · exact ⟨by bv_omega, rfl, by bv_omega, by bv_omega, hterm, by omega, by omega⟩
  ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1_lo, hsa1_lo⟩
  dsimp only [pqxdhBobEval]
  cases hacc : pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs
      ourOpkKp with
  | error err =>
    dsimp only [PqxdhAcceptResultOwn, SignalProtocolErrorOwn]
    ir_exists pad4; ir_exists pad48; ir_pure_left ⟨_, hpad4, hpad48⟩
    ir_exists rv; ir_pure_left hrvMatch
    ir_steps
    ir_branch hb0; · exfalso; simp at hb0
    ir_sep_apply (reloc_speVal_and_ne_neg2 m.Block rv (ab 0 + 280#64 + 8#64) (sretPtr + 8#64)
      (by bv_omega))
    ir_exists errBs; ir_pure_left ⟨herrBsLen, _⟩
    ir_sep_rw [split48_16 herrBsLen]
    have hab_err_sp : ptsToUninit (ab 0) 280 = (ptsToUninit (ab 0) 4 ∗
        ptsToUninit (ab 0 + 4#64) 16 ∗ ptsToUninit (ab 0 + 20#64) 16 ∗
        ptsToUninit (ab 0 + 36#64) 16 ∗ ptsToUninit (ab 0 + 52#64) 228) := by
      rw [show (280 : Nat) = 52 + 228 from rfl, ptsToUninit_add (by decide),
          show (52 : Nat) = 36 + 16 from rfl, ptsToUninit_add (by decide),
          show (36 : Nat) = 20 + 16 from rfl, ptsToUninit_add (by decide),
          show (20 : Nat) = 4 + 16 from rfl, ptsToUninit_add (by decide)]
      simp only [sepConj_assoc]
    ir_sep_rw [hab_err_sp]
    have hsret_sp : ptsToUninit sretPtr 344 = (ptsToUninit sretPtr 8 ∗
        ptsToUninit (sretPtr + 8#64) 16 ∗ ptsToUninit (sretPtr + 24#64) 16 ∗
        ptsToUninit (sretPtr + 40#64) 16 ∗ ptsToUninit (sretPtr + 56#64) 288) := by
      rw [show (344 : Nat) = 8 + 336 from rfl, ptsToUninit_add (by decide),
          show (336 : Nat) = 16 + 320 from rfl, ptsToUninit_add (by decide),
          show (320 : Nat) = 16 + 304 from rfl, ptsToUninit_add (by decide),
          show (304 : Nat) = 16 + 288 from rfl, ptsToUninit_add (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_sep_rw [hsret_sp]
    ir_blk protoInitBobSession_ir_1
    simp only [hq_idem, BitVec.add_assoc]
    have hre48 : (ptsTo (sretPtr + 8#64) .full (leBytes128 (word128OfBytesLE errBs 0)) ∗
        ptsTo (sretPtr + 24#64) .full (leBytes128 (word128OfBytesLE errBs 16)) ∗
        ptsTo (sretPtr + 40#64) .full (leBytes128 (word128OfBytesLE errBs 32))) =
        ptsTo (sretPtr + 8#64) .full errBs := by
      rw [split48_16 herrBsLen]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hf_ab : (ptsToUninit (ab 0) 4 ∗
        ptsTo (ab 0 + 4#64) .full (leBytes128 (word128OfBytesLE errBs 0)) ∗
        ptsTo (ab 0 + 20#64) .full (leBytes128 (word128OfBytesLE errBs 16)) ∗
        ptsTo (ab 0 + 36#64) .full (leBytes128 (word128OfBytesLE errBs 32)) ∗
        ptsToUninit (ab 0 + 52#64) 228 ∗
        ptsToU32 (ab 0 + 280#64) .full 1#32 ∗ ptsTo (ab 0 + 284#64) .full pad4 ∗
        ptsTo (ab 0 + 288#64) .full (leBytes128 (word128OfBytesLE errBs 0)) ∗
        ptsTo (ab 0 + 304#64) .full (leBytes128 (word128OfBytesLE errBs 16)) ∗
        ptsTo (ab 0 + 320#64) .full (leBytes128 (word128OfBytesLE errBs 32)) ∗
        ptsTo (ab 0 + 336#64) .full pad48 ∗ ptsToUninit (ab 0 + 384#64) 288) ⊢
        |==> ptsToUninit (ab 0) 672 := by
      dsimp only [ptsToU32]
      sep_rw [
        ptsTo_to_uninit (p := ab 0 + 4#64) (n := 16)
          (AtomSep.Pure.leBytes128_length (word128OfBytesLE errBs 0)),
        ptsTo_to_uninit (p := ab 0 + 20#64) (n := 16)
          (AtomSep.Pure.leBytes128_length (word128OfBytesLE errBs 16)),
        ptsTo_to_uninit (p := ab 0 + 36#64) (n := 16)
          (AtomSep.Pure.leBytes128_length (word128OfBytesLE errBs 32)),
        ptsTo_to_uninit (p := ab 0 + 280#64) (n := 4) (AtomSep.Pure.leBytes32_length 1#32),
        ptsTo_to_uninit (p := ab 0 + 284#64) (n := 4) hpad4,
        ptsTo_to_uninit (p := ab 0 + 288#64) (n := 16)
          (AtomSep.Pure.leBytes128_length (word128OfBytesLE errBs 0)),
        ptsTo_to_uninit (p := ab 0 + 304#64) (n := 16)
          (AtomSep.Pure.leBytes128_length (word128OfBytesLE errBs 16)),
        ptsTo_to_uninit (p := ab 0 + 320#64) (n := 16)
          (AtomSep.Pure.leBytes128_length (word128OfBytesLE errBs 32)),
        ptsTo_to_uninit (p := ab 0 + 336#64) (n := 48) hpad48]
      refine Entails.trans ?_ (bupd_intro _)
      conv_rhs =>
        rw [show (672 : Nat) = 384 + 288 from rfl, ptsToUninit_add (by decide),
            show (384 : Nat) = 336 + 48 from rfl, ptsToUninit_add (by decide),
            show (336 : Nat) = 320 + 16 from rfl, ptsToUninit_add (by decide),
            show (320 : Nat) = 304 + 16 from rfl, ptsToUninit_add (by decide),
            show (304 : Nat) = 288 + 16 from rfl, ptsToUninit_add (by decide),
            show (288 : Nat) = 284 + 4 from rfl, ptsToUninit_add (by decide),
            show (284 : Nat) = 280 + 4 from rfl, ptsToUninit_add (by decide),
            show (280 : Nat) = 52 + 228 from rfl, ptsToUninit_add (by decide),
            show (52 : Nat) = 36 + 16 from rfl, ptsToUninit_add (by decide),
            show (36 : Nat) = 20 + 16 from rfl, ptsToUninit_add (by decide),
            show (20 : Nat) = 4 + 16 from rfl, ptsToUninit_add (by decide)]
      sep_cancel
    ir_sep_rw [hre48]
    ir_sep_apply (AtomSep.sepImp_mp (ptsTo (sretPtr + 8#64) .full errBs)
      (SignalProtocolErrorValOwn m.Block (sretPtr + 8#64) .full rv))
    ir_materialize_uninit (sretPtr + 56#64), tail288, htail288
    ir_sep_apply hf_ab
    ir_blk protoInitBobSession_ir_6
    dsimp only [abiCallPostSret, specC, spec, initializeBobSessionSpec,
      SessionStructureResultOwn, SignalProtocolErrorOwn]
    refine Entails.trans (by sep_cancel : _ ⊢
      ((ptsToU64 sretPtr .full 0xffffffffffffffff#64 ∗
        SignalProtocolErrorValOwn m.Block (sretPtr + 8#64) .full rv ∗
        ptsTo (sretPtr + 56#64) .full tail288 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
        m.Heap pa1 sa1) ∗ (ptsToUninit (ab 0) 672 ∗ emp))) (sepConj_mono_left _ ?_)
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ pa1)
    refine Entails.trans ?_ (sepExists_intro _ sa1)
    refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ tail288))
    refine Entails.trans ?_
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hsret344, htail288⟩ Entails.rfl))
    refine Entails.trans ?_
      (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ rv))))
    refine Entails.trans ?_
      (sepConj_mono_left _ (sepConj_mono_right _
        (sepConj_mono_left _ (pure_sepConj_intro_left hrvMatch Entails.rfl))))
    have hniche : (0xffffffffffffffff#64 : BitVec 64) = vecNoneNicheWord := rfl
    rw [hniche]; sep_cancel
  | ok keys =>
    rcases keys with ⟨rk, ck, pqrKey⟩
    dsimp only [PqxdhAcceptResultOwn, HandshakeKeysAt, ChainKeyAt]
    ir_pure_left _
    ir_pure_left ⟨_, hrk32, hpqr32⟩
    ir_pure_left _
    have hck32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
    ir_steps
    ir_branch hb0; swap; · exfalso; simp at hb0
    simp only [BitVec.add_assoc]
    ir_sep_rw [split32_16 hrk32, split32_16 hpqr32, split32_16 hck32]
    simp only [BitVec.add_assoc]
    have hab_ok_sp : ptsToUninit (ab 0) 280 = (ptsToUninit (ab 0) 32 ∗
        ptsToUninit (ab 0 + 32#64) 32 ∗ ptsToUninit (ab 0 + 64#64) 32 ∗
        ptsToUninit (ab 0 + 96#64) 4 ∗ ptsToUninit (ab 0 + 100#64) 12 ∗
        ptsToUninit (ab 0 + 112#64) 32 ∗ ptsToUninit (ab 0 + 144#64) 32 ∗
        ptsToUninit (ab 0 + 176#64) 4 ∗ ptsToUninit (ab 0 + 180#64) 12 ∗
        ptsToUninit (ab 0 + 192#64) 32 ∗ ptsToUninit (ab 0 + 224#64) 56) := by
      have h64 : ptsToUninit (ab 0) 64 =
          (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 32) :=
        ptsToUninit_add (addr := ab 0) (m := 32) (n := 32) (by decide)
      rw [show (280 : Nat) = 224 + 56 from rfl, ptsToUninit_add (by decide),
          show (224 : Nat) = 192 + 32 from rfl, ptsToUninit_add (by decide),
          show (192 : Nat) = 180 + 12 from rfl, ptsToUninit_add (by decide),
          show (180 : Nat) = 176 + 4 from rfl, ptsToUninit_add (by decide),
          show (176 : Nat) = 144 + 32 from rfl, ptsToUninit_add (by decide),
          show (144 : Nat) = 112 + 32 from rfl, ptsToUninit_add (by decide),
          show (112 : Nat) = 100 + 12 from rfl, ptsToUninit_add (by decide),
          show (100 : Nat) = 96 + 4 from rfl, ptsToUninit_add (by decide),
          show (96 : Nat) = 64 + 32 from rfl, ptsToUninit_add (by decide), h64]
      simp only [sepConj_assoc]
    ir_sep_rw [hab_ok_sp]
    dsimp only [RecipientParamsOwn, IdentityKeyPairAt]
    ir_exists pad6; ir_pure_left ⟨hp304, hpad6⟩; ir_pure_left hpair64
    ir_blk protoInitBobSession_ir_2
    simp only [hq_idem, BitVec.add_assoc]
    have hf_acc_all : (ptsToU32 (ab 0 + 280#64) .full 0#32 ∗
        ptsTo (ab 0 + 284#64) .full (leBytes128 (word128OfBytesLE rk 0)) ∗
        ptsTo (ab 0 + 300#64) .full (leBytes128 (word128OfBytesLE rk 16)) ∗
        ptsTo (ab 0 + 316#64) .full (leBytes128 (word128OfBytesLE pqrKey 0)) ∗
        ptsTo (ab 0 + 332#64) .full (leBytes128 (word128OfBytesLE pqrKey 16)) ∗
        ptsTo (ab 0 + 348#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 ck.key) 0)) ∗
        ptsTo (ab 0 + 364#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 ck.key) 16)) ∗
        ptsToU32 (ab 0 + 380#64) .full ck.index) ⊢
        |==> (ptsToUninit (ab 0 + 280#64) 16 ∗ ptsToUninit (ab 0 + 296#64) 4 ∗
              ptsToUninit (ab 0 + 300#64) 16 ∗ ptsToUninit (ab 0 + 316#64) 4 ∗
              ptsToUninit (ab 0 + 320#64) 64) := by
      dsimp only [ptsToU32]
      sep_rw [
        ptsTo_to_uninit (p := ab 0 + 280#64) (n := 4) (AtomSep.Pure.leBytes32_length 0#32),
        ptsTo_to_uninit (p := ab 0 + 284#64) (n := 16)
          (AtomSep.Pure.leBytes128_length (word128OfBytesLE rk 0)),
        ptsTo_to_uninit (p := ab 0 + 300#64) (n := 16)
          (AtomSep.Pure.leBytes128_length (word128OfBytesLE rk 16)),
        ptsTo_to_uninit (p := ab 0 + 316#64) (n := 16)
          (AtomSep.Pure.leBytes128_length (word128OfBytesLE pqrKey 0)),
        ptsTo_to_uninit (p := ab 0 + 332#64) (n := 16)
          (AtomSep.Pure.leBytes128_length (word128OfBytesLE pqrKey 16)),
        ptsTo_to_uninit (p := ab 0 + 348#64) (n := 16)
          (AtomSep.Pure.leBytes128_length (word128OfBytesLE (keyToBytes32 ck.key) 0)),
        ptsTo_to_uninit (p := ab 0 + 364#64) (n := 16)
          (AtomSep.Pure.leBytes128_length (word128OfBytesLE (keyToBytes32 ck.key) 16)),
        ptsTo_to_uninit (p := ab 0 + 380#64) (n := 4) (AtomSep.Pure.leBytes32_length ck.index)]
      refine Entails.trans ?_ (bupd_intro _)
      have ha : (ptsToUninit (ab 0 + 280#64) 4 ∗ ptsToUninit (ab 0 + 284#64) 16 ∗
          ptsToUninit (ab 0 + 300#64) 16 ∗ ptsToUninit (ab 0 + 316#64) 16 ∗
          ptsToUninit (ab 0 + 332#64) 16 ∗ ptsToUninit (ab 0 + 348#64) 16 ∗
          ptsToUninit (ab 0 + 364#64) 16 ∗ ptsToUninit (ab 0 + 380#64) 4) ⊢
          ptsToUninit (ab 0 + 280#64) 104 := by
        rw [show (104 : Nat) = 100 + 4 from rfl, ptsToUninit_add (by decide),
            show (100 : Nat) = 84 + 16 from rfl, ptsToUninit_add (by decide),
            show (84 : Nat) = 68 + 16 from rfl, ptsToUninit_add (by decide),
            show (68 : Nat) = 52 + 16 from rfl, ptsToUninit_add (by decide),
            show (52 : Nat) = 36 + 16 from rfl, ptsToUninit_add (by decide),
            show (36 : Nat) = 20 + 16 from rfl, ptsToUninit_add (by decide),
            show (20 : Nat) = 4 + 16 from rfl, ptsToUninit_add (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
      have hb : ptsToUninit (ab 0 + 280#64) 104 ⊢
          (ptsToUninit (ab 0 + 280#64) 16 ∗ ptsToUninit (ab 0 + 296#64) 4 ∗
           ptsToUninit (ab 0 + 300#64) 16 ∗ ptsToUninit (ab 0 + 316#64) 4 ∗
           ptsToUninit (ab 0 + 320#64) 64) := by
        rw [show (104 : Nat) = 40 + 64 from rfl, ptsToUninit_add (by decide),
            show (40 : Nat) = 36 + 4 from rfl, ptsToUninit_add (by decide),
            show (36 : Nat) = 20 + 16 from rfl, ptsToUninit_add (by decide),
            show (20 : Nat) = 16 + 4 from rfl, ptsToUninit_add (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
      exact Entails.trans (by sep_perm) (Entails.trans ha hb)
    ir_sep_apply hf_acc_all
    ir_steps
    rw [hsym7]
    simp only [hq_idem, BitVec.add_assoc]
    ir_sep_rw [(split32_16 (p := ab 0) hrk32).symm,
               (split32_16 (p := ab 0 + 112#64) hrk32).symm,
               (split32_16 (p := ab 0 + 144#64) hck32).symm,
               (split32_16 (p := ab 0 + 192#64) hpqr32).symm]
    ir_sep_apply (ptsTo_to_uninit (p := ab 0) (n := 32) hrk32)
    ir_materialize_uninit (ab 0 + 316#64), pad4_spqr, hpad4_spqr
    rw [csinv_maxJump selfSess, show BitVec.ofInt 64 192 = 192#64 from rfl]
    have hpack_spqr := pack_spqr_params_v0 (ab 0 + 280#64) (ab 0 + 192#64) pqrKey pad4_spqr
      (if selfSess then 0xffffffff#32 else 25000#32)
      (by bv_omega) hpad4_spqr (by bv_omega) (by bv_omega) hpqr32
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_spqr
    ir_sep_apply hpack_spqr
    ir_call (abiCallSpecSret 1 0 (spqrInitialStateB2AV0CallSpec spqrInitB2A m.Heap m.Block
      (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) 1572864 384
      (ab 0 + 280#64) (ab 0 + 192#64) (ab 0) .full .full selfSess pqrKey pa1 sa1))
    rotate_left 1; · exact ⟨ab 0 + 280#64, ab 0 + 192#64, ab 0, selfSess, pqrKey, pa1, sa1, rfl⟩
    · exact ⟨by bv_omega, by bv_omega, hpqr32, by bv_omega, by bv_omega, by bv_omega,
        by dsimp only [initBobPostAcceptPhysNeed] at hpn; omega,
        by dsimp only [initBobPostAcceptSlotsNeed] at hsln; omega⟩
    ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2_lo, hsa2_lo⟩
    ir_steps
    ir_branch hb2; swap; · exfalso; simp at hb2
    set pqState := spqrInitB2A selfSess pqrKey
    dsimp only [RustVecU8Own]
    ir_exists pqCap; ir_exists pqBuf; ir_pure_left ⟨_, hpqLe, hpq63, hpqNe, hpqBnd⟩
    have hpq_pair : (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 pqCap) ∗
        ptsToU64 (ab 0 + 16#64) .full pqBuf) =
        ptsTo (ab 0 + 8#64) .full (leBytes128 (pqBuf ++ BitVec.ofNat 64 pqCap)) := by
      rw [AtomSep.Pure.leBytes128_append, ← ptsToU64_pair_eq (ab 0 + 8#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_sep_rw [hpq_pair]
    ir_blk protoInitBobSession_ir_4
    simp only [hq_idem]
    ir_sep_apply (ptsTo_to_uninit (p := ab 0 + 24#64) (n := 8)
      (AtomSep.Pure.leBytes64_length (BitVec.ofNat 64 pqState.length)))
    dsimp only [IdentityKeyAt]
    have hpa2_bd : sessionStateNewPhysNeed + sessionStateWithSenderChainPhysNeed ≤ pa2 := by
      dsimp only [initBobPostAcceptPhysNeed] at hpn; omega
    have hsa2_bd : sessionStateNewSlotsNeed + sessionStateWithSenderChainSlotsNeed ≤ sa2 := by
      dsimp only [initBobPostAcceptSlotsNeed] at hsln; omega
    have hssn_p : sessionStateNewPhysNeed = 3 * mallocPhysCost 33 + mallocPhysCost 32 := rfl
    have hssn_s : sessionStateNewSlotsNeed = 3 * mallocSlotsCost 33 + mallocSlotsCost 32 := rfl
    ir_call (publicKeySerializeSpec m paramsPtr dqP ourIk.publicKey pa2 sa2) with oikBuf oikLen
    rotate_left 1; · exact ⟨paramsPtr, ourIk.publicKey, pa2, sa2, rfl⟩
    · exact ⟨rfl, by omega, by omega⟩
    dsimp only [BoxSliceRegsOwn]
    have hoik33 : ourIk.publicKey.serialize.length = 33 := by
      simp [PublicKey.serialize, ourIk.publicKey.bytes.toList_length]
    ir_pure_left ⟨_, hoikNe, hoikBnd, hoikLen⟩
    rw [hoik33] at hoikBnd hoikLen ⊢
    simp only [show ¬(33 = 0) by decide, ↓reduceIte]; subst oikLen
    ir_steps
    ir_call (publicKeySerializeSpec m (paramsPtr + 128#64) dqP theirIk.publicKey
      (pa2 - mallocPhysCost 33) (sa2 - mallocSlotsCost 33)) with tikBuf tikLen
    rotate_left 1
    · exact ⟨paramsPtr + 128#64, theirIk.publicKey,
        pa2 - mallocPhysCost 33, sa2 - mallocSlotsCost 33, rfl⟩
    · exact ⟨rfl, by omega, by omega⟩
    dsimp only [BoxSliceRegsOwn]
    have htik33 : theirIk.publicKey.serialize.length = 33 := by
      simp [PublicKey.serialize, theirIk.publicKey.bytes.toList_length]
    ir_pure_left ⟨_, htikNe, htikBnd, htikLen⟩
    rw [htik33] at htikBnd htikLen ⊢
    simp only [show ¬(33 = 0) by decide, ↓reduceIte]; subst tikLen
    ir_steps; ir_call rustNoAllocShimSpec; rotate_left 1; · rfl
    ir_steps
    set pa4 := pa2 - mallocPhysCost 33 - mallocPhysCost 33
    set sa4 := sa2 - mallocSlotsCost 33 - mallocSlotsCost 33
    ir_call (rdlAllocSpec m.Heap m.Block pa4 sa4 m.mallocStackNeed) with rkBuf
    rotate_left 1; · exact ⟨pa4, sa4, rfl⟩
    · exact ⟨by decide, by decide, by decide, by decide,
        by change mallocPhysCost 32 ≤ pa4; dsimp only [pa4]; omega,
        by change mallocSlotsCost 32 ≤ sa4; dsimp only [sa4]; omega⟩
    ir_pure_left ⟨hrkNe, _, _, hrkBnd⟩
    rw [show (BitVec.zeroExtend 64 (32#32 : BitVec 32)).toNat = 32 from rfl] at hrkBnd ⊢
    ir_steps; ir_branch hoom; · exfalso; simp [hrkNe] at hoom
    ir_sep_apply (forget_spqr_params_v0 (ab 0 + 280#64) (ab 0 + 192#64) pqrKey
      (if selfSess then 0xffffffff#32 else 25000#32) hpqr32)
    have hsp392 : (ptsToUninit (ab 0 + 280#64) 40 ∗ ptsToUninit (ab 0 + 320#64) 64 ∗
        ptsToUninit (ab 0 + 384#64) 288) ⊢
        (ptsToUninit (ab 0 + 280#64) 16 ∗ ptsToUninit (ab 0 + 296#64) 16 ∗
         ptsToUninit (ab 0 + 312#64) 16 ∗ ptsToUninit (ab 0 + 328#64) 16 ∗
         ptsToUninit (ab 0 + 344#64) 16 ∗ ptsToUninit (ab 0 + 360#64) 16 ∗
         ptsToUninit (ab 0 + 376#64) 16 ∗ ptsToUninit (ab 0 + 392#64) 8 ∗
         ptsToUninit (ab 0 + 400#64) 16 ∗ ptsToUninit (ab 0 + 416#64) 16 ∗
         ptsToUninit (ab 0 + 432#64) 96 ∗ ptsToUninit (ab 0 + 528#64) 8 ∗
         ptsToUninit (ab 0 + 536#64) 40 ∗ ptsToUninit (ab 0 + 576#64) 8 ∗
         ptsToUninit (ab 0 + 584#64) 24 ∗ ptsToUninit (ab 0 + 608#64) 16 ∗
         ptsToUninit (ab 0 + 624#64) 48) := by
      have hm : (ptsToUninit (ab 0 + 280#64) 40 ∗ ptsToUninit (ab 0 + 320#64) 64 ∗
          ptsToUninit (ab 0 + 384#64) 288) = ptsToUninit (ab 0 + 280#64) 392 := by
        rw [show (392 : Nat) = 104 + 288 from rfl, ptsToUninit_add (by decide),
            show (104 : Nat) = 40 + 64 from rfl, ptsToUninit_add (by decide)]
        simp only [BitVec.add_assoc, show BitVec.ofNat 64 (40 + 64) = 104#64 from rfl,
          BitVec.reduceAdd, sepConj_assoc]
      have h64 : ptsToUninit (ab 0 + 280#64) 64 =
          (ptsToUninit (ab 0 + 280#64) 48 ∗ ptsToUninit (ab 0 + 280#64 + 48#64) 16) :=
        ptsToUninit_add (addr := ab 0 + 280#64) (m := 48) (n := 16) (by decide)
      rw [hm]
      conv_lhs =>
        rw [show (392 : Nat) = 344 + 48 from rfl, ptsToUninit_add (by decide),
            show (344 : Nat) = 328 + 16 from rfl, ptsToUninit_add (by decide),
            show (328 : Nat) = 304 + 24 from rfl, ptsToUninit_add (by decide),
            show (304 : Nat) = 296 + 8 from rfl, ptsToUninit_add (by decide),
            show (296 : Nat) = 256 + 40 from rfl, ptsToUninit_add (by decide),
            show (256 : Nat) = 248 + 8 from rfl, ptsToUninit_add (by decide),
            show (248 : Nat) = 152 + 96 from rfl, ptsToUninit_add (by decide),
            show (152 : Nat) = 136 + 16 from rfl, ptsToUninit_add (by decide),
            show (136 : Nat) = 120 + 16 from rfl, ptsToUninit_add (by decide),
            show (120 : Nat) = 112 + 8 from rfl, ptsToUninit_add (by decide),
            show (112 : Nat) = 96 + 16 from rfl, ptsToUninit_add (by decide),
            show (96 : Nat) = 80 + 16 from rfl, ptsToUninit_add (by decide),
            show (80 : Nat) = 64 + 16 from rfl, ptsToUninit_add (by decide), h64,
            show (48 : Nat) = 32 + 16 from rfl, ptsToUninit_add (by decide),
            show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
    ir_sep_apply hsp392
    ir_sep_rw [split32_16 (p := ab 0 + 112#64) hrk32]
    simp only [BitVec.add_assoc]
    ir_blk protoInitBobSession_ir_5
    set pa5 := pa4 - mallocPhysCost 32
    set sa5 := sa4 - mallocSlotsCost 32
    ir_call (publicKeySerializeSpec m (paramsPtr + 160#64) dqP theirEk pa5 sa5) with ekBuf ekLen
    rotate_left 1; · exact ⟨paramsPtr + 160#64, theirEk, pa5, sa5, rfl⟩
    · exact ⟨rfl, by dsimp only [pa5, pa4]; omega, by dsimp only [sa5, sa4]; omega⟩
    dsimp only [BoxSliceRegsOwn]
    have hek33 : theirEk.serialize.length = 33 := by
      simp [PublicKey.serialize, theirEk.bytes.toList_length]
    ir_pure_left ⟨_, hekNe, hekBnd, hekLen⟩
    rw [hek33] at hekBnd hekLen ⊢
    simp only [show ¬(33 = 0) by decide, ↓reduceIte]; subst ekLen
    ir_steps; rw [hsym11, hsym12]
    have hw64_idem : ∀ w : BitVec 64, word64OfBytesLE (leBytes64 w) 0 = w := fun w => by simp
    simp only [hq_idem, hw64_idem, BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
    ir_sep_rw [(split32_16 (p := rkBuf) hrk32).symm]
    ir_materialize_uninit (ab 0 + 432#64), scTail, hscTail
    ir_materialize_uninit (ab 0 + 536#64), ppkTail, hppkTail
    ir_materialize_uninit (ab 0 + 584#64), pkbTail, hpkbTail
    have hpack_s := pack_sd0 (block := m.Block) (base := ab 0 + 280#64) (oikBuf := oikBuf)
      (tikBuf := tikBuf) (rkBuf := rkBuf) (ekBuf := ekBuf) (pqBuf := pqBuf) (pqCap := pqCap)
      (ourIk := ourIk) (theirIk := theirIk) (rk := rk) (theirEk := theirEk) (pqState := pqState)
      (scTail := scTail) (ppkTail := ppkTail) (pkbTail := pkbTail)
      (by bv_omega) hoik33 hoikNe hoikBnd htik33 htikNe htikBnd hrk32 hrkNe hrkBnd
      hek33 hekNe hekBnd hpqLe hpq63 hpqNe hpqBnd hscTail hppkTail hpkbTail
    simp only [BitVec.add_assoc, BitVec.reduceAdd, vecNoneNicheWord] at hpack_s
    rw [show BitVec.zeroExtend 64 (32#32 : BitVec 32) = 32#64 from rfl,
        show BitVec.zeroExtend 64 (8#32 : BitVec 32) = 8#64 from rfl]
    ir_sep_apply hpack_s
    have hpack_ck : (ptsTo (ab 0 + 144#64) .full (keyToBytes32 ck.key) ∗
        ptsToU32 (ab 0 + 176#64) .full ck.index) ⊢ ChainKeyAt (ab 0 + 144#64) .full ck := by
      dsimp only [ChainKeyAt]; rw [pure_eq_emp (by bv_omega), emp_sepConj]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
    ir_sep_apply hpack_ck
    set pa6 := pa5 - mallocPhysCost 33
    set sa6 := sa5 - mallocSlotsCost 33
    ir_call (abiCallSpecSret 3 0 (sessionStateWithSenderChainSpec m.Heap m.Block sretPtr
      (ab 0 + 280#64) ourRatchetKpPtr (ab 0 + 144#64) dqRkp .full
      (protoSessionNew 4#8 ourIk theirIk rk theirEk pqState) ourRatchetKp ck pa6 sa6
      sessionStateWithSenderChainPhysNeed sessionStateWithSenderChainSlotsNeed
      (sessionStateWithSenderChainStackNeed m)))
    rotate_left 1
    · exact ⟨sretPtr, ab 0 + 280#64, ourRatchetKpPtr, ab 0 + 144#64, dqRkp, _, ourRatchetKp,
        ck, pa6, sa6, rfl⟩
    · exact ⟨rfl, by bv_omega, rfl, by bv_omega, hsretAl, hsret344,
        by dsimp only [pa6, pa5, pa4, initBobPostAcceptPhysNeed, sessionStateNewPhysNeed]
            at hpn ⊢; omega,
        by dsimp only [sa6, sa5, sa4, initBobPostAcceptSlotsNeed, sessionStateNewSlotsNeed]
            at hsln ⊢; omega⟩
    ir_exists pa7; ir_exists sa7; ir_pure_left ⟨hpa7_lo, hsa7_lo⟩
    ir_steps
    dsimp only [ChainKeyAt]; ir_pure_left _
    have hf_ok_ab : (ptsTo (ab 0) .full (leBytes128 (pqBuf ++ BitVec.ofNat 64 pqCap)) ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 pqState.length) ∗
        ptsToUninit (ab 0 + 24#64) 8 ∗
        ptsTo (ab 0 + 32#64) .full (leBytes128 (word128OfBytesLE pqrKey 0)) ∗
        ptsTo (ab 0 + 48#64) .full (leBytes128 (word128OfBytesLE pqrKey 16)) ∗
        ptsTo (ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 ck.key) 0)) ∗
        ptsTo (ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 ck.key) 16)) ∗
        ptsToU32 (ab 0 + 96#64) .full ck.index ∗ ptsToUninit (ab 0 + 100#64) 12 ∗
        ptsTo (ab 0 + 112#64) .full (leBytes128 (word128OfBytesLE rk 0)) ∗
        ptsTo (ab 0 + 128#64) .full (leBytes128 (word128OfBytesLE rk 16)) ∗
        ptsTo (ab 0 + 144#64) .full (keyToBytes32 ck.key) ∗
        ptsToU32 (ab 0 + 176#64) .full ck.index ∗ ptsToUninit (ab 0 + 180#64) 12 ∗
        ptsToUninit (ab 0 + 192#64) 32 ∗ ptsToUninit (ab 0 + 224#64) 56 ∗
        ptsToUninit (ab 0 + 280#64) 344 ∗ ptsToUninit (ab 0 + 624#64) 48) ⊢
        |==> ptsToUninit (ab 0) 672 := by
      dsimp only [ptsToU64, ptsToU32]
      sep_rw [
        ptsTo_to_uninit (p := ab 0) (n := 16)
          (AtomSep.Pure.leBytes128_length (pqBuf ++ BitVec.ofNat 64 pqCap)),
        ptsTo_to_uninit (p := ab 0 + 16#64) (n := 8)
          (AtomSep.Pure.leBytes64_length (BitVec.ofNat 64 pqState.length)),
        ptsTo_to_uninit (p := ab 0 + 32#64) (n := 16)
          (AtomSep.Pure.leBytes128_length (word128OfBytesLE pqrKey 0)),
        ptsTo_to_uninit (p := ab 0 + 48#64) (n := 16)
          (AtomSep.Pure.leBytes128_length (word128OfBytesLE pqrKey 16)),
        ptsTo_to_uninit (p := ab 0 + 64#64) (n := 16)
          (AtomSep.Pure.leBytes128_length (word128OfBytesLE (keyToBytes32 ck.key) 0)),
        ptsTo_to_uninit (p := ab 0 + 80#64) (n := 16)
          (AtomSep.Pure.leBytes128_length (word128OfBytesLE (keyToBytes32 ck.key) 16)),
        ptsTo_to_uninit (p := ab 0 + 96#64) (n := 4) (AtomSep.Pure.leBytes32_length ck.index),
        ptsTo_to_uninit (p := ab 0 + 112#64) (n := 16)
          (AtomSep.Pure.leBytes128_length (word128OfBytesLE rk 0)),
        ptsTo_to_uninit (p := ab 0 + 128#64) (n := 16)
          (AtomSep.Pure.leBytes128_length (word128OfBytesLE rk 16)),
        ptsTo_to_uninit (p := ab 0 + 144#64) (n := 32) hck32,
        ptsTo_to_uninit (p := ab 0 + 176#64) (n := 4) (AtomSep.Pure.leBytes32_length ck.index)]
      refine Entails.trans ?_ (bupd_intro _)
      have h64 : ptsToUninit (ab 0) 64 =
          (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
            ptsToUninit (ab 0 + 48#64) 16) := by
        rw [ptsToUninit_add (addr := ab 0) (m := 32) (n := 32) (by decide),
            ptsToUninit_add (addr := ab 0 + 32#64) (m := 16) (n := 16) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have h32_64 : ptsToUninit (ab 0 + 64#64) 32 =
          (ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 80#64) 16) := by
        rw [ptsToUninit_add (addr := ab 0 + 64#64) (m := 16) (n := 16) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      conv_rhs =>
        rw [show (672 : Nat) = 624 + 48 from rfl, ptsToUninit_add (by decide),
            show (624 : Nat) = 280 + 344 from rfl, ptsToUninit_add (by decide),
            show (280 : Nat) = 224 + 56 from rfl, ptsToUninit_add (by decide),
            show (224 : Nat) = 192 + 32 from rfl, ptsToUninit_add (by decide),
            show (192 : Nat) = 180 + 12 from rfl, ptsToUninit_add (by decide),
            show (180 : Nat) = 176 + 4 from rfl, ptsToUninit_add (by decide),
            show (176 : Nat) = 144 + 32 from rfl, ptsToUninit_add (by decide),
            show (144 : Nat) = 128 + 16 from rfl, ptsToUninit_add (by decide),
            show (128 : Nat) = 112 + 16 from rfl, ptsToUninit_add (by decide),
            show (112 : Nat) = 100 + 12 from rfl, ptsToUninit_add (by decide),
            show (100 : Nat) = 96 + 4 from rfl, ptsToUninit_add (by decide),
            show (96 : Nat) = 64 + 32 from rfl, ptsToUninit_add (by decide), h32_64, h64,
            show (32 : Nat) = 24 + 8 from rfl, ptsToUninit_add (by decide),
            show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide)]
      sep_cancel
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_sep_apply hf_ok_ab
    ir_blk protoInitBobSession_ir_6
    dsimp only [abiCallPostSret, specC, spec, initializeBobSessionSpec,
      SessionStructureResultOwn]
    refine Entails.trans (by sep_cancel : _ ⊢
      ((SessionStructureOwn m.Block sretPtr .full _ ∗
        (PublicKeyAt paramsPtr dqP ourIk.publicKey ∗
         LibsignalBinary.Proofs.Protocol.DefsLayout.PrivateKeyAt (paramsPtr + 32#64) dqP ourIdSk ∗
         KeyPairAt (paramsPtr + 64#64) dqP ourSpkKp ∗
         PublicKeyAt (paramsPtr + 128#64) dqP theirIk.publicKey ∗
         PublicKeyAt (paramsPtr + 160#64) dqP theirEk ∗
         LibsignalBinary.Proofs.Protocol.DefsLayout.KemKeyPairOwn m.Block (paramsPtr + 192#64) dqP
           kpkPub kpkSec ∗
         ptsToU64 (paramsPtr + 224#64) dqP ctBoxPtr ∗
         LibsignalBinary.Proofs.Protocol.Pqxdh1a.OptKeyPairAt (paramsPtr + 232#64) dqP ourOpkKp ∗
         ptsToU8 (paramsPtr + 297#64) dqP (if selfSess then 1#8 else 0#8) ∗
         ptsTo (paramsPtr + 298#64) dqP pad6) ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
        m.Heap pa7 sa7) ∗ (ptsToUninit (ab 0) 672 ∗ emp))) (sepConj_mono_left _ ?_)
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ pa7)
    refine Entails.trans ?_ (sepExists_intro _ sa7)
    refine pure_sepConj_intro_left
      ⟨by dsimp only [pa6, pa5, pa4, initBobPostAcceptPhysNeed, sessionStateNewPhysNeed]
            at hpa7_lo hpn ⊢; omega,
       by dsimp only [sa6, sa5, sa4, initBobPostAcceptSlotsNeed, sessionStateNewSlotsNeed]
            at hsa7_lo hsln ⊢; omega⟩ ?_
    refine Entails.trans ?_
      (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ pad6)))
    refine Entails.trans ?_
      (sepConj_mono_right _ (sepConj_mono_left _
        (pure_sepConj_intro_left ⟨hp304, hpad6⟩ Entails.rfl)))
    refine Entails.trans ?_
      (sepConj_mono_right _ (sepConj_mono_left _
        (sepConj_mono_left _ (pure_sepConj_intro_left hpair64 Entails.rfl))))
    sep_cancel

end BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17InitBob
