/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiSpecs -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.InitApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.MsgCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1.Top.StateSizeBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SpqrV1.Top.StateSize
import LibsignalBinary.Proofs.Spqr.RelocOwn

/-!
# SPQR v1.6.0 `spqr::recv` Dependency Bundle, Budgets, & Pure/Packing Helpers (`TopApiDefs`)

Defines `SpqrTopApiDeps`, branch-exact `recvPhysNeed` / `recvSlotsNeed` / `recvStackNeed` budgets,
`StateSize` arithmetic bridges, `.rodata` constant lemmas, and `RecvResultOwn` packing helpers in
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiDefs

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp Dfrac Entails
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  ptsTo_append sepConj_mono_left sepConj_mono_right sepExists_intro
  pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Version Direction Epoch EpochSecret ChainParamsPB ChainEpochPB ChainPB Chain
  VersionNegotiationPB PqRatchetState V1State States Message Error
  MsgPreamble PqRatchetStatePB
  spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith
  msgPreamble stateVersion decodeState chainFrom recv
  pbToPqRatchetState
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeState)
open CryptoVerification.SpqrV1.Top.StateSize (
  rawChain rawChainEpoch recv_state_len_lt
)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrDecodeStateSym spqrStatesFromPbSym spqrStatesIntoPbSym
  spqrChainFromPbSym spqrChainIntoPbSym spqrChainAddEpochSym
  extMemcpySym vecNoneNicheWord
  SpqrOptByteVecOwn ChainOwn spqrErrorTag SpqrErrorBytesMatch SpqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainNewAtom chainFromAtom chainRecvKeyAtom
  dropChainAtom dropOptChainPbAtom dropSliceEpochPbAtom
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb (
  dropSliceEpochPbSpec dropOptChainPbSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  V1StatePBOwn PqRatchetStatePBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (
  spqrDecodeStateSpec pqRatchetEncodeToVecSpec
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesOwn dropGlueSpec statesFromPbSpec statesIntoPbSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom spqrInitInnerAtom
  RecvResultOwn spqrInitInnerSpec
)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (
  pqRatchetEncodeToVecAtom dropGluePqRatchetStatePbAtom
  optAllocPhysCost req_le_max_of_phys_avail
  ptsToU64_pair_eq pack_cloned_byteVec
)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (
  messageDeserializeCt1AckByteSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (StatesWf)
open LibsignalBinary.Proofs.Spqr.StatesRecv (statesRecvCt1AckByteSpec)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (
  msgDeserializeAtom dropGluePbInnerStateAtom dropGlueStatesAtom
  chainFromPbSpec chainNewSpec chainFromSpec
  chainIntoPbCallSpec chainAddEpochSpec chainRecvKeySpec
)
open LibsignalBinary.Generated.Spqr (cst16_offa0Atom cst16_offb0Atom)

/-! ## 1. Callee Dependency Bundle (`SpqrTopApiDeps`) & Exact Branch Budgets -/

@[simp]
theorem messageDeserializeCt1AckByteSpec_frameX16 (heap : Nat → Nat → SepProp)
    (outPtr remPtr : BitVec 64) (dqRem : Dfrac) (epoch : Epoch) (rem : List (BitVec 8))
    (pa sa pn sn stn : Nat) :
    (messageDeserializeCt1AckByteSpec heap outPtr remPtr dqRem epoch rem pa sa pn sn stn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem messageDeserializeCt1AckByteSpec_frameX30 (heap : Nat → Nat → SepProp)
    (outPtr remPtr : BitVec 64) (dqRem : Dfrac) (epoch : Epoch) (rem : List (BitVec 8))
    (pa sa pn sn stn : Nat) :
    (messageDeserializeCt1AckByteSpec heap outPtr remPtr dqRem epoch rem pa sa pn sn stn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Parameterized dependency bundle of all external and SPQR callees invoked by `spqr::recv`. -/
structure SpqrTopApiDeps (F : ShaCompress) (K : MlKem)
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl) where
  deallocSN : Nat
  decodeSN : Nat
  encSN : Nat
  initInnerSN : Nat
  msgDeserSN : Nat
  statesFromPbSN : Nat
  statesRecvSN : Nat
  statesIntoPbSN : Nat
  chainFromPbSN : Nat
  chainNewSN : Nat
  chainFromSN : Nat
  chainIntoPbSN : Nat
  chainAddEpochSN : Nat
  chainRecvKeySN : Nat
  dropChainSN : Nat
  dropPbInnerSN : Nat
  dropStatesSN : Nat
  dropPqSN : Nat
  decodePhys : List (BitVec 8) → Nat
  decodeSlots : List (BitVec 8) → Nat
  encPhys : PqRatchetState → Nat
  encSlots : PqRatchetState → Nat
  initInnerPhys : Version → Direction → List (BitVec 8) → Nat
  initInnerSlots : Version → Direction → List (BitVec 8) → Nat
  msgDeserPhys : Epoch → List (BitVec 8) → Nat
  msgDeserSlots : Epoch → List (BitVec 8) → Nat
  statesFromPbPhys : V1State → Nat
  statesFromPbSlots : V1State → Nat
  statesRecvPhys : States spqrPolyApi (spqrAuthApi F) → Message spqrPolyApi → Nat
  statesRecvSlots : States spqrPolyApi (spqrAuthApi F) → Message spqrPolyApi → Nat
  statesIntoPbPhys : States spqrPolyApi (spqrAuthApi F) → Nat
  statesIntoPbSlots : States spqrPolyApi (spqrAuthApi F) → Nat
  chainFromPbPhys : ChainPB → Nat
  chainFromPbSlots : ChainPB → Nat
  chainNewPhys : List (BitVec 8) → Direction → ChainParamsPB → Nat
  chainNewSlots : List (BitVec 8) → Direction → ChainParamsPB → Nat
  chainFromPhys : Option ChainPB → Option VersionNegotiationPB → Nat
  chainFromSlots : Option ChainPB → Option VersionNegotiationPB → Nat
  chainIntoPbPhys : Chain → Nat
  chainIntoPbSlots : Chain → Nat
  chainAddEpochPhys : Chain → EpochSecret → Nat
  chainAddEpochSlots : Chain → EpochSecret → Nat
  chainRecvKeyPhys : Chain → Epoch → BitVec 32 → Nat
  chainRecvKeySlots : Chain → Epoch → BitVec 32 → Nat
  memcpy_ok : ∀ (dq : Dfrac) (src : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq src)
  dealloc_ok : ∀ (ptr : BitVec 64) (req pa sa : Nat),
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa deallocSN)
  decode_state_ok : ∀ (vecPtr sretPtr : BitVec 64) (dq : Dfrac)
      (bs : List (BitVec 8)) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr spqrDecodeStateSym) ctx
      (spqrDecodeStateSpec m.Heap m.Block vecPtr sretPtr dq bs
        pa sa (decodePhys bs) (decodeSlots bs) decodeSN)
  encode_to_vec_ok : ∀ (outVecPtr selfPtr : BitVec 64) (dq : Dfrac)
      (st : PqRatchetState) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id) ctx
      (pqRatchetEncodeToVecSpec m.Heap m.Block outVecPtr selfPtr dq st
        pa sa (encPhys st) (encSlots st) encSN)
  init_inner_ok : ∀ (outPtr akPtr : BitVec 64) (dqKey : Dfrac)
      (v : Version) (d : Direction) (ak : List (BitVec 8)) (pa sa : Nat),
    (ak.length ≤ MAX_MALLOC_REQ ∨ pa ≤ MAX_MALLOC_REQ) →
    AbiCallOk onExit (pl.atomAddr spqrInitInnerAtom.id) ctx
      (spqrInitInnerSpec F K m.Heap m.Block outPtr akPtr dqKey v d ak emp emp
        pa sa (initInnerPhys v d ak) (initInnerSlots v d ak) initInnerSN)
  msg_deserialize_ok : ∀ (outPtr remPtr : BitVec 64) (dqRem : Dfrac)
      (ep : Epoch) (rem : List (BitVec 8)) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr msgDeserializeAtom.id) ctx
      (messageDeserializeCt1AckByteSpec m.Heap outPtr remPtr dqRem ep rem
        pa sa (msgDeserPhys ep rem) (msgDeserSlots ep rem) msgDeserSN)
  states_from_pb_ok : ∀ (pbPtr sretPtr : BitVec 64) (pb : V1State) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr spqrStatesFromPbSym) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb
        pa sa (statesFromPbPhys pb) (statesFromPbSlots pb) statesFromPbSN)
  states_recv_ok : ∀ (outPtr selfPtr msgPtr : BitVec 64) (dqMsg : Dfrac)
      (st : States spqrPolyApi (spqrAuthApi F)) (msg : Message spqrPolyApi) (pa sa : Nat),
    StatesWf st →
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvCt1AckByteSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg st msg emp emp
        pa sa (statesRecvPhys st msg) (statesRecvSlots st msg) statesRecvSN)
  states_into_pb_ok : ∀ (selfPtr sretPtr : BitVec 64)
      (st : States spqrPolyApi (spqrAuthApi F)) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr spqrStatesIntoPbSym) ctx
      (statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st
        pa sa (statesIntoPbPhys st) (statesIntoPbSlots st) statesIntoPbSN)
  chain_from_pb_ok : ∀ (pbPtr sretPtr : BitVec 64) (pb : ChainPB) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr spqrChainFromPbSym) ctx
      (chainFromPbSpec m.Heap m.Block pbPtr sretPtr pb
        pa sa (chainFromPbPhys pb) (chainFromPbSlots pb) chainFromPbSN)
  chain_new_ok : ∀ (sretPtr akPtr : BitVec 64) (dqAk : Dfrac)
      (ak : List (BitVec 8)) (dir : Direction) (cp : ChainParamsPB) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr chainNewAtom.id) ctx
      (chainNewSpec F m.Heap m.Block sretPtr akPtr dqAk ak dir cp
        pa sa (chainNewPhys ak dir cp) (chainNewSlots ak dir cp) chainNewSN)
  chain_from_ok : ∀ (sretPtr optChainPtr optVnPtr : BitVec 64) (dqVn : Dfrac)
      (optChain : Option ChainPB) (optVn : Option VersionNegotiationPB) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr chainFromAtom.id) ctx
      (chainFromSpec F m.Heap m.Block sretPtr optChainPtr optVnPtr dqVn optChain optVn
        pa sa (chainFromPhys optChain optVn) (chainFromSlots optChain optVn) chainFromSN)
  chainIntoPb_phys_ge : ∀ ch : Chain,
    optAllocPhysCost (112 * ch.links.length) ≤ chainIntoPbPhys ch
  chain_into_pb_ok : ∀ (selfPtr sretPtr : BitVec 64) (ch : Chain) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr spqrChainIntoPbSym) ctx
      (chainIntoPbCallSpec m.Heap m.Block selfPtr sretPtr ch
        pa sa (chainIntoPbPhys ch) (chainIntoPbSlots ch) chainIntoPbSN)
  chain_add_epoch_ok : ∀ (selfPtr esPtr : BitVec 64) (ch ch' : Chain)
      (es : EpochSecret) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr spqrChainAddEpochSym) ctx
      (chainAddEpochSpec F m.Heap m.Block selfPtr esPtr ch ch' es
        pa sa (chainAddEpochPhys ch es) (chainAddEpochSlots ch es) chainAddEpochSN)
  chain_recv_key_ok : ∀ (sretPtr selfPtr : BitVec 64) (ch : Chain)
      (ep : Epoch) (idx : BitVec 32) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx
      (chainRecvKeySpec F m.Heap m.Block sretPtr selfPtr ch ep idx
        pa sa (chainRecvKeyPhys ch ep idx) (chainRecvKeySlots ch ep idx) chainRecvKeySN)
  drop_chain_ok : ∀ (ptr : BitVec 64) (ch : Chain) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropChainAtom.id) ctx
      (dropGlueSpec m.Heap ptr 88 (ChainOwn m.Block ptr .full ch) pa sa dropChainSN)
  drop_opt_chain_pb_ok : ∀ (ptr : BitVec 64) (opt : Option ChainPB) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropOptChainPbAtom.id) ctx
      (dropOptChainPbSpec m.Heap m.Block ptr opt pa sa deallocSN)
  drop_slice_epoch_pb_ok : ∀ (basePtr : BitVec 64) (es : List ChainEpochPB) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropSliceEpochPbAtom.id) ctx
      (dropSliceEpochPbSpec m.Heap m.Block basePtr es pa sa deallocSN)
  drop_pb_inner_ok : ∀ (ptr : BitVec 64) (pb : V1State) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropGluePbInnerStateAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0xe0 (V1StatePBOwn m.Block ptr .full pb)
        pa sa dropPbInnerSN)
  drop_states_ok : ∀ (ptr : BitVec 64)
      (st : States spqrPolyApi (spqrAuthApi F)) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropGlueStatesAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x3a0 (StatesOwn m.Block ptr .full st) pa sa dropStatesSN)
  drop_pq_state_ok : ∀ (ptr : BitVec 64) (st : PqRatchetState) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropGluePqRatchetStatePbAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x160 (PqRatchetStatePBOwn m.Block ptr .full st) pa sa dropPqSN)

/-- Stack budget of `spqr::recv` (`0x1380 = 4992` B frame + max callee stack). -/
@[expose] def recvStackNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrTopApiDeps F K onExit pl ctx m) : Nat :=
  0x1380 + Nat.max 16 (Nat.max d.deallocSN
    (Nat.max (80 + d.deallocSN)
      (Nat.max d.decodeSN
        (Nat.max d.encSN
          (Nat.max d.initInnerSN
            (Nat.max d.msgDeserSN
              (Nat.max d.statesFromPbSN
                (Nat.max d.statesRecvSN
                  (Nat.max d.statesIntoPbSN
                    (Nat.max d.chainFromPbSN
                      (Nat.max d.chainNewSN
                        (Nat.max d.chainFromSN
                          (Nat.max d.chainIntoPbSN
                            (Nat.max d.chainAddEpochSN
                              (Nat.max d.chainRecvKeySN
                                (Nat.max d.dropChainSN
                                  (Nat.max d.dropPbInnerSN
                                    (Nat.max d.dropStatesSN d.dropPqSN))))))))))))))))))

/-- V1 post-negotiation core budget (`+0x604` onwards) parameterized by `(phys/slots)` projections. -/
@[expose] def recvV1CoreCost (F : ShaCompress) (K : MlKem)
    (msgDeserCost : Epoch → List (BitVec 8) → Nat)
    (statesFromPbCost : V1State → Nat)
    (statesRecvCost : States spqrPolyApi (spqrAuthApi F) → Message spqrPolyApi → Nat)
    (chainFromCost : Option ChainPB → Option VersionNegotiationPB → Nat)
    (chainAddEpochCost : Chain → EpochSecret → Nat)
    (chainRecvKeyCost : Chain → Epoch → BitVec 32 → Nat)
    (statesIntoPbCost : States spqrPolyApi (spqrAuthApi F) → Nat)
    (chainIntoPbCost : Chain → Nat)
    (encCost : PqRatchetState → Nat)
    (mp : MsgPreamble) (statePb : PqRatchetStatePB V1State) : Nat :=
  match statePb.inner with
  | none => 0
  | some pb =>
    msgDeserCost mp.epoch mp.remaining +
    match Message.deserialize spqrPolyApi mp.epoch mp.remaining with
    | .error _ => 0
    | .ok sckaMsg =>
      statesFromPbCost pb +
      match States.from_pb spqrPolyApi (spqrAuthApi F) pb with
      | .error _ => 0
      | .ok st0 =>
        statesRecvCost st0 sckaMsg +
        match st0.recv K sckaMsg with
        | .error _ => 0
        | .ok rOut =>
          if mp.epoch == 0#64 then 0
          else
            chainFromCost statePb.chain statePb.versionNegotiation +
            match chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
            | .error _ => 0
            | .ok ch0 =>
              let addCost := match rOut.key with
                | none => 0
                | some es => chainAddEpochCost ch0 es
              addCost +
              let ch1Res : Except _ Chain := match rOut.key with
                | none => .ok ch0
                | some es => ch0.addEpoch (spqrHkdfWith F) es
              match ch1Res with
              | .error _ => 0
              | .ok ch1 =>
                chainRecvKeyCost ch1 (mp.epoch - 1#64) mp.index +
                match ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index with
                | .error _ => 0
                | .ok (ch2, _) =>
                  statesIntoPbCost rOut.state +
                  chainIntoPbCost ch2 +
                  encCost (pbToPqRatchetState {
                    inner := some rOut.state.into_pb
                    versionNegotiation := none
                    chain := some ch2.intoPb
                  })

/-- Total branch-exact resource cost (`physNeed` or `slotsNeed`) of `spqr::recv`. -/
@[expose] def recvBranchCost (F : ShaCompress) (K : MlKem)
    (decodeCost : List (BitVec 8) → Nat)
    (encCost : PqRatchetState → Nat)
    (initInnerCost : Version → Direction → List (BitVec 8) → Nat)
    (msgDeserCost : Epoch → List (BitVec 8) → Nat)
    (statesFromPbCost : V1State → Nat)
    (statesRecvCost : States spqrPolyApi (spqrAuthApi F) → Message spqrPolyApi → Nat)
    (statesIntoPbCost : States spqrPolyApi (spqrAuthApi F) → Nat)
    (chainFromPbCost : ChainPB → Nat)
    (chainNewCost : List (BitVec 8) → Direction → ChainParamsPB → Nat)
    (chainFromCost : Option ChainPB → Option VersionNegotiationPB → Nat)
    (chainIntoPbCost : Chain → Nat)
    (chainAddEpochCost : Chain → EpochSecret → Nat)
    (chainRecvKeyCost : Chain → Epoch → BitVec 32 → Nat)
    (stateBs msgBs : List (BitVec 8)) : Nat :=
  match msgPreamble msgBs with
  | .error _ => 0
  | .ok mp =>
    decodeCost stateBs +
    match decodeState (spqrDeps F K) stateBs with
    | .error _ => 0
    | .ok pre =>
      let curVer : BitVec 8 := (stateVersion pre).toU8
      let (minVer, stillNeg) : BitVec 8 × Bool :=
        match pre.versionNegotiation with
        | some vn => (vn.minVersion.truncate 8, true)
        | none => (curVer, curVer == 0#8)
      if mp.version < minVer then 0
      else if mp.version != curVer && !stillNeg then 0
      else if curVer == 0#8 then 0
      else if mp.version > curVer then
        let c0Cost := match pre.chain with
          | some cpb => chainFromPbCost cpb
          | none =>
            match pre.versionNegotiation with
            | none => 0
            | some vn =>
              match Direction.fromI32? vn.direction, vn.chainParams with
              | some dir, some cp => chainNewCost vn.authKey dir cp
              | _, _ => 0
        c0Cost +
        match chainFrom (spqrHkdfWith F) pre.chain pre.versionNegotiation with
        | .error _ => 0
        | .ok ch0 =>
          chainRecvKeyCost ch0 0#64 mp.index +
          match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
          | .error _ => 0
          | .ok (ch1, _) =>
            chainIntoPbCost ch1 +
            encCost (pbToPqRatchetState {
              chain := some ch1.intoPb
              versionNegotiation := pre.versionNegotiation
              inner := pre.inner
            })
      else if mp.version == curVer then
        recvV1CoreCost F K msgDeserCost statesFromPbCost statesRecvCost chainFromCost
          chainAddEpochCost chainRecvKeyCost statesIntoPbCost chainIntoPbCost encCost mp pre
      else
        match pre.versionNegotiation, Version.fromU8? mp.version with
        | some vn, some v =>
          match Direction.fromI32? vn.direction with
          | none => 0
          | some dir =>
            initInnerCost v dir vn.authKey +
            chainFromCost pre.chain (some vn) +
            match CryptoVerification.LibsignalSpqrV1.initInner (spqrDeps F K) v dir vn.authKey,
                  chainFrom (spqrHkdfWith F) pre.chain (some vn) with
            | .ok inner', .ok ch' =>
              chainIntoPbCost ch' +
              recvV1CoreCost F K msgDeserCost statesFromPbCost statesRecvCost chainFromCost
                chainAddEpochCost chainRecvKeyCost statesIntoPbCost chainIntoPbCost encCost mp
                { inner := inner', versionNegotiation := none, chain := some ch'.intoPb }
            | _, _ => 0
        | _, _ => 0

@[expose] def recvPhysNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrTopApiDeps F K onExit pl ctx m) (stateBs msgBs : List (BitVec 8)) : Nat :=
  recvBranchCost F K d.decodePhys d.encPhys d.initInnerPhys d.msgDeserPhys
    d.statesFromPbPhys d.statesRecvPhys d.statesIntoPbPhys d.chainFromPbPhys
    d.chainNewPhys d.chainFromPhys d.chainIntoPbPhys d.chainAddEpochPhys d.chainRecvKeyPhys
    stateBs msgBs

@[expose] def recvSlotsNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrTopApiDeps F K onExit pl ctx m) (stateBs msgBs : List (BitVec 8)) : Nat :=
  recvBranchCost F K d.decodeSlots d.encSlots d.initInnerSlots d.msgDeserSlots
    d.statesFromPbSlots d.statesRecvSlots d.statesIntoPbSlots d.chainFromPbSlots
    d.chainNewSlots d.chainFromSlots d.chainIntoPbSlots d.chainAddEpochSlots d.chainRecvKeySlots
    stateBs msgBs

/-! ## 2. Pure `StateSize` Arithmetic, `.rodata` Constants, & `RecvResultOwn` Helpers -/

theorem rawChain_ge_links200 (pb : ChainPB) :
    200 * pb.links.length ≤ rawChain pb := by
  unfold rawChain
  have hrec : ∀ ls : List ChainEpochPB,
      200 * ls.length ≤ (ls.map (fun ep => rawChainEpoch ep + 200)).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  have := hrec pb.links
  omega

theorem opt_req_le_max_of_phys_avail {req pa : Nat}
    (hcost : optAllocPhysCost req ≤ pa)
    (hmax : pa ≤ MAX_MALLOC_REQ) :
    req ≤ MAX_MALLOC_REQ := by
  by_cases h0 : req = 0
  · omega
  · dsimp only [optAllocPhysCost] at hcost
    simp only [h0, ↓reduceIte] at hcost
    exact req_le_max_of_phys_avail hcost (Or.inr hmax)

theorem recv_encode_len_lt (F : ShaCompress) (K : MlKem)
    {stateBs msgBs : List (BitVec 8)} {st : PqRatchetState} {k : Option (List (BitVec 8))}
    (hs : stateBs.length < 2 ^ 32)
    (hrecv : recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs =
      .ok { state := encodeState st, key := k }) :
    (encodeState st).length < 2 ^ 62 := by
  have hb := recv_state_len_lt F K (spqrHkdfWith F) stateBs msgBs
    { state := encodeState st, key := k } hs hrecv
  exact Nat.lt_trans hb.1 (by decide)

theorem cst16_offa0_w128_eq :
    leBytes128 (word128OfBytesLE cst16_offa0Atom.bytes 0) =
      leBytes64 vecNoneNicheWord ++ leBytes64 2#64 := by decide

theorem cst16_offb0_w128_eq :
    leBytes128 (word128OfBytesLE cst16_offb0Atom.bytes 0) =
      leBytes64 0#64 ++ leBytes64 vecNoneNicheWord := by decide

/-- No-refund consequence of `freeBlockBudgetSpec` (`rustDeallocSym`) keeping `(pa, sa)` fixed. -/
@[expose] def freeBlockNoRefundSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (req physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 req ∧
      rb.x2 = 1#64 ∧ ptr ≠ 0#64 ∧ 1 ≤ req ∧ req ≤ MAX_MALLOC_REQ⌝ ∗
    ptsToUninit ptr req ∗ block ptr req ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail

@[simp]
theorem freeBlockNoRefundSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) :
    (freeBlockNoRefundSpec heap block ptr req pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem freeBlockNoRefundSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) :
    (freeBlockNoRefundSpec heap block ptr req pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Pack `RecvResultOwn` for a tag-only `Error` variant (`.msgDecode` `2#8`, `.minimumVersion` `8#8`,
`.versionMismatch` `7#8`, `.stateDecode` `0#8`, `.chainNotAvailable` `15#8`). -/
theorem pack_recvResult_err_tag (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (err : Error) (errTail resTail : List (BitVec 8))
    (hsret_bnd : sretPtr.toNat + 0x30 ≤ 2 ^ 64)
    (herrTail : errTail.length = 23)
    (hresTail : resTail.length = 16)
    (htag_only : match err with
      | .stateDecode | .msgDecode | .versionMismatch
      | .minimumVersion | .chainNotAvailable => True
      | _ => False) :
    (ptsToU64 sretPtr .full vecNoneNicheWord ∗
      ptsToU8 (sretPtr + 8#64) .full (spqrErrorTag err) ∗
      ptsTo (sretPtr + 9#64) .full errTail ∗
      ptsTo (sretPtr + 0x20#64) .full resTail) ⊢
    RecvResultOwn block sretPtr .full (.error (.err err)) := by
  have ha9 : sretPtr + 9#64 = (sretPtr + 8#64) + 1#64 := by rw [BitVec.add_assoc]; rfl
  have hjoin :
      (ptsToU8 (sretPtr + 8#64) .full (spqrErrorTag err) ∗
        ptsTo (sretPtr + 9#64) .full errTail) =
      ptsTo (sretPtr + 8#64) .full (spqrErrorTag err :: errTail) := by
    rw [ha9]
    unfold ptsToU8
    exact (ptsTo_append (addr := sretPtr + 8#64) (bs1 := [spqrErrorTag err]) (bs2 := errTail)
      (by rw [List.length_singleton, herrTail]; decide)).symm
  sep_rw [hjoin]
  have hsret8_bnd : (sretPtr + 8#64).toNat + 0x18 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 8) (n2 := 24) (by omega)
  unfold RecvResultOwn SpqrErrorOwn
  refine Entails.trans ?_ (sepExists_intro _ resTail)
  refine pure_sepConj_intro_left ⟨hsret_bnd, hresTail⟩ ?_
  refine Entails.trans (by sep_perm :
    (ptsTo (sretPtr + 8#64) .full (spqrErrorTag err :: errTail) ∗
      ptsToU64 sretPtr .full vecNoneNicheWord ∗
      ptsTo (sretPtr + 0x20#64) .full resTail) ⊢
    (ptsToU64 sretPtr .full vecNoneNicheWord ∗
      ptsTo (sretPtr + 8#64) .full (spqrErrorTag err :: errTail) ∗
      ptsTo (sretPtr + 0x20#64) .full resTail)) ?_
  refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
  refine Entails.trans ?_ (sepExists_intro _ (spqrErrorTag err :: errTail))
  cases err with
  | stateDecode | msgDecode | versionMismatch | minimumVersion | chainNotAvailable =>
    dsimp only
    refine pure_sepConj_intro_left ⟨hsret8_bnd, ⟨by simp [herrTail], rfl, trivial⟩⟩ ?_
    sep_cancel
  | _ => exact False.elim htag_only

/-- Pack `RecvResultOwn` for `Ok { state := [], key := none }` written via `cst16_offb0Atom`. -/
theorem pack_recvResult_ok_empty (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (keyTail : List (BitVec 8))
    (hsret_bnd : sretPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hkeyTail : keyTail.length = 16) :
    (ptsTo sretPtr .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
      ptsTo (sretPtr + 0x10#64) .full (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) ∗
      ptsTo (sretPtr + 0x20#64) .full keyTail) ⊢
    RecvResultOwn block sretPtr .full (.ok { state := [], key := none }) := by
  rw [← ptsToU64_pair_eq sretPtr 0#64 1#64,
      ← ptsToU64_pair_eq (sretPtr + 0x10#64) 0#64 vecNoneNicheWord]
  have ha18 : (sretPtr + 0x10#64) + 8#64 = sretPtr + 0x18#64 := by rw [BitVec.add_assoc]; rfl
  have ha20 : sretPtr + 0x20#64 = (sretPtr + 0x18#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha18, ha20]
  have hsret_bnd24 : sretPtr.toNat + 24 ≤ 2 ^ 64 := by omega
  have hsret18_bnd24 : (sretPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 24) (n2 := 24) hsret_bnd
  have hpv := pack_cloned_byteVec block sretPtr 1#64 []
    hsret_bnd24 (by decide) (by decide) (by decide)
  simp only [List.length_nil, ↓reduceIte] at hpv
  sep_rw [hpv]
  unfold RecvResultOwn SpqrOptByteVecOwn
  dsimp only
  refine pure_sepConj_intro_left hsret_bnd ?_
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (sepExists_intro _ keyTail)
  refine pure_sepConj_intro_left ⟨hsret18_bnd24, hkeyTail⟩ ?_
  sep_cancel

end LibsignalBinary.Proofs.Spqr.TopApiDefs
