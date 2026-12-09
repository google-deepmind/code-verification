/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec.IR.Tactics
public import ProofLib.VDec.IR.Ergonomics
public import ProofLib.VDec.Lift.AbiBridge
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiJoin -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkSpqrPanicsEkCt2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkSpqrPanics1 -- proof-setup: allow-public-import
public import GeneratedLean.VDec.SpqrTopRecvDecomp -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesRecv
import LibsignalBinary.Proofs.Spqr.MsgCodecDefs
import LibsignalBinary.Proofs.Spqr.TopApiV1Pure
import LibsignalBinary.Proofs.Spqr.TopApiV1Reloc
import LibsignalBinary.Proofs.Spqr.TopApiV1Helpers
import LibsignalBinary.Proofs.Spqr.TopApiVDecBase
import LibsignalBinary.Proofs.Spqr.TopApiVDecCleanup
import LibsignalBinary.Proofs.Spqr.TopApiVDecNegotiate
import LibsignalBinary.Proofs.SpqrV1Sync.ChainSync
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TopRecv

/-!
# SPQR `spqr::recv` VDec Panic Infrastructure & V1 Path (`Cli.LinkSpqrPanics2`)

VDec callee environment (`topApiPanicCallees` / `topApiPanicCallees_ok`), `TopApiPanicEnv`,
and V1 panic path (`B63..B70`) on `spqrTopRecvIR` for `spqrRecvAtom` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkSpqrPanics2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac Entails Qp SepPersistent SepProp
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full
  emp_sepConj sepConj_assoc sepConj_mono_left sepConj_mono_right sepImp_mp_symm
)
open AtomSep.Pure (
  leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE
  word64OfBytesLE_leBytes64 word128OfBytesLE_leBytes128
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Bytes Chain ChainPB ChainParamsPB Direction Epoch EpochSecret Message MlKem MsgPreamble
  States V1Recv V1State VersionNegotiationPB
  chainFrom spqrAuthApi spqrDeps spqrHkdfWith spqrPolyApi
)
open CryptoVerification.SpqrV1Sync.ChainSync (ChainOk)
open CryptoVerification.SpqrV1Sync.SendTotal (BOk RecvSmallTight)
open CryptoVerification.SpqrV1Sync.TopSync (topPb)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrDecodeStateSym spqrStatesFromPbSym spqrChainFromPbSym spqrChainAddEpochSym extMemcpySym
  vecNoneNicheWord SpqrByteVecOwn OptChainPBOwn ChainOwn ChainResultOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (V1StatePBOwn PqRatchetStatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (spqrDecodeStateSpec)
open LibsignalBinary.Proofs.Spqr.StatesDefs (StatesOwn StatesResultOwn statesFromPbSpec)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (
  MessageOwnCt1AckByte MessageDeserializeOutOwnCt1AckByte messageDeserializeCt1AckByteSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  spqrRecvAtom statesRecvAtom StatesRecvResultOwn OptEpochSecretOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecv (statesRecvCt1AckByteSpec)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainNewAtom chainFromAtom chainRecvKeyAtom EpochSecretOwn
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (StatesWf)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (
  SpqrTopApiPlacement OptVnRefOwn msgDeserializeAtom
  chainFromPbSpec chainNewSpec chainFromSpec chainAddEpochSpec
)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (SpqrTopApiDeps)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (OptVnWordOwn)
open LibsignalBinary.Proofs.Spqr.TopApiV1Reloc (
  messageOwnCt1AckByte_unpack_tag_tail39 messageOwn_to_uninit
  chainOwn_unpack_word0 statesOwn_unpack_word0
)
open LibsignalBinary.Proofs.Spqr.TopApiV1Pure (
  OptEpochResidualOwn optEpochSecretOwn_unpack optEpochResidual_repack_some
)
open LibsignalBinary.Proofs.Spqr.TopApiV1Helpers (
  OptVnHalfResidualOwn optVnWordOwn_split_ref optVnWordOwn_rejoin_ref
)
open LibsignalBinary.Proofs.Spqr.TopApiVDecBase (
  topApiLiveCallOffs topApi_noVen_live uninit_split uninit_merge uninit_split_off uninit_merge_off
)
open LibsignalBinary.Proofs.Spqr.TopApiVDecCleanup (forget_u64 add1_beq_zero_iff)
open LibsignalBinary.Proofs.Spqr.TopApiVDecNegotiate (forget_ptsTo forget_q128 ptsTo_80_split5_off)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopWitness)
open LibsignalBinary.Proofs.Cli.LinkSpqrPanicsEkCt2 (
  statesWf_of_bok statesRecvCt1AckBytePanicSpec
)
open LibsignalBinary.Proofs.Cli.LinkSpqrPanics1 (
  TopRecvPanicCase chainRecvKeyPanicBudgetSpec spqrRecvPanicStackNeed
)
open GeneratedLean.VDec.SpqrTopRecvDecomp (
  spqrTopRecvMachCFG spqrTopRecvHints spqrTopRecvIR spqrTopRecv_noVen_at
)
open VDec.IR (CalleeEnv IRReaches AllocaId AllocaBaseOk Val)
open VDec.Lift (
  calleeEnvOfList calleeAbiEnv_ofList CalleeAbiEnv
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_abi_sret calleeEntryOk_data
  abiCallSpec abiCallSpecSret
)

/-! ## 1. Panic Stack Budget & Callee Environment -/

/-- Max callee stack budget of `spqr::recv` on reachable panic paths. -/
@[expose] def topApiPanicMcs {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrTopApiDeps F K onExit pl ctx m) (statesPanicSN rkPanicSN : Nat) : Nat :=
  spqrRecvPanicStackNeed d statesPanicSN rkPanicSN - 0x1380

theorem topApiPanicMcs_pos {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrTopApiDeps F K onExit pl ctx m) (statesPanicSN rkPanicSN : Nat) :
    0 < topApiPanicMcs d statesPanicSN rkPanicSN := by
  dsimp only [topApiPanicMcs, spqrRecvPanicStackNeed]
  rw [Nat.add_sub_cancel_left]
  exact Nat.lt_of_lt_of_le (by decide : 0 < 16) (Nat.le_max_left 16 _)

theorem topApiPanic_stackNeed_eq {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrTopApiDeps F K onExit pl ctx m) (statesPanicSN rkPanicSN : Nat) :
    spqrRecvPanicStackNeed d statesPanicSN rkPanicSN =
      spqrTopRecvHints.layout.frameSize + topApiPanicMcs d statesPanicSN rkPanicSN := by
  dsimp only [topApiPanicMcs, spqrRecvPanicStackNeed, spqrTopRecvHints]; omega

/-- Callee environment for `spqrTopRecvIR` on reachable panic paths. -/
@[expose] def topApiPanicCallees (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    {ctx : SepProp} (m : MallocngIface onExit pl)
    (d : SpqrTopApiDeps F K onExit pl ctx m)
    (statesPanicPhys statesPanicSlots : States spqrPolyApi (spqrAuthApi F) → Message spqrPolyApi → Nat)
    (rkPanicPhys rkPanicSlots : Chain → Epoch → BitVec 32 → Nat)
    (statesPanicSN rkPanicSN : Nat) (abortPre : SepProp) : CalleeEnv :=
  calleeEnvOfList pl spqrTopRecvMachCFG.symSigs [
    -- 0: dealloc (unused on panic paths)
    fun _ => False,
    -- 1: decode_state (sret: 1, 0)
    fun s => ∃ (vecPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat),
      s = abiCallSpecSret 1 0
        (spqrDecodeStateSpec m.Heap m.Block vecPtr sretPtr dq bs pa sa
          (d.decodePhys bs) (d.decodeSlots bs) d.decodeSN),
    -- 2: States::from_pb (sret: 7, 0)
    fun s => ∃ (pbPtr sretPtr : BitVec 64) (pb : V1State) (pa sa : Nat),
      s = abiCallSpecSret 7 0
        (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb pa sa
          (d.statesFromPbPhys pb) (d.statesFromPbSlots pb) d.statesFromPbSN),
    -- 3: States::into_pb (unused)
    fun _ => False,
    -- 4: Chain::from_pb (sret: 1, 0)
    fun s => ∃ (pbPtr sretPtr : BitVec 64) (pb : ChainPB) (pa sa : Nat),
      s = abiCallSpecSret 1 0
        (chainFromPbSpec m.Heap m.Block pbPtr sretPtr pb pa sa
          (d.chainFromPbPhys pb) (d.chainFromPbSlots pb) d.chainFromPbSN),
    -- 5: Chain::into_pb (unused)
    fun _ => False,
    -- 6: Chain::add_epoch (2, 1)
    fun s => ∃ (selfPtr esPtr : BitVec 64) (ch ch' : Chain) (es : EpochSecret) (pa sa : Nat),
      s = abiCallSpec 2 1
        (chainAddEpochSpec F m.Heap m.Block selfPtr esPtr ch ch' es pa sa
          (d.chainAddEpochPhys ch es) (d.chainAddEpochSlots ch es) d.chainAddEpochSN),
    -- 7: log (unused)
    fun _ => False,
    -- 8: memcpy (3, 1)
    fun s => ∃ (dq : Dfrac) (bs : List (BitVec 8)),
      s = abiCallSpec 3 1 (memcpyUninitSpec dq bs),
    -- 9..15: drop / log / data (unused)
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False,
    -- 16: chain_from (3, 0)
    fun s => ∃ (sretPtr optChPtr optVnPtr : BitVec 64) (dqVn : Dfrac)
        (optCh : Option ChainPB) (optVn : Option VersionNegotiationPB) (pa sa : Nat),
      s = abiCallSpec 3 0
        (chainFromSpec F m.Heap m.Block sretPtr optChPtr optVnPtr dqVn optCh optVn pa sa
          (d.chainFromPhys optCh optVn) (d.chainFromSlots optCh optVn) d.chainFromSN),
    -- 17: init_inner (unused)
    fun _ => False,
    -- 18: States::recv (3, 0) — ok or panic
    fun s =>
      (∃ (outPtr selfPtr msgPtr : BitVec 64) (dqMsg : Dfrac)
          (st : States spqrPolyApi (spqrAuthApi F)) (msg : Message spqrPolyApi) (pa sa : Nat),
        StatesWf st ∧
        s = abiCallSpec 3 0
          (statesRecvCt1AckByteSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg st msg
            emp emp pa sa (d.statesRecvPhys st msg) (d.statesRecvSlots st msg) d.statesRecvSN)) ∨
      (∃ (outPtr selfPtr msgPtr : BitVec 64) (dqMsg : Dfrac)
          (st : States spqrPolyApi (spqrAuthApi F)) (msg : Message spqrPolyApi) (pa sa : Nat),
        BOk st ∧ (st.recv K msg).isPanic = true ∧
        s = abiCallSpec 3 0
          (statesRecvCt1AckBytePanicSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg st msg
            abortPre pa sa (statesPanicPhys st msg) (statesPanicSlots st msg) statesPanicSN)),
    -- 19: Message::deserialize (4, 2)
    fun s => ∃ (outPtr remPtr : BitVec 64) (dqRem : Dfrac) (ep : Epoch) (rem : List (BitVec 8))
        (pa sa : Nat),
      s = abiCallSpec 4 2
        (messageDeserializeCt1AckByteSpec m.Heap outPtr remPtr dqRem ep rem pa sa
          (d.msgDeserPhys ep rem) (d.msgDeserSlots ep rem) d.msgDeserSN),
    -- 20: Chain::new (6, 1)
    fun s => ∃ (sretPtr akPtr : BitVec 64) (dqAk : Dfrac) (ak : List (BitVec 8))
        (dir : Direction) (cp : ChainParamsPB) (pa sa : Nat),
      s = abiCallSpec 6 1
        (chainNewSpec F m.Heap m.Block sretPtr akPtr dqAk ak dir cp pa sa
          (d.chainNewPhys ak dir cp) (d.chainNewSlots ak dir cp) d.chainNewSN),
    -- 21: Chain::recv_key (4, 0) — panic
    fun s => ∃ (ak : Bytes) (dir : Direction) (sec : Nat → Bytes) (sCtr : Nat → Nat) (rSet : Nat → Finset Nat)
        (sretPtr selfPtr : BitVec 64) (ch : Chain) (ep : Epoch) (idx : BitVec 32) (pa sa : Nat),
      ChainOk F ak dir sec sCtr rSet ch ∧ RecvSmallTight ch ∧
      s = abiCallSpec 4 0
        (chainRecvKeyPanicBudgetSpec F m.Heap m.Block sretPtr selfPtr ch ep idx abortPre pa sa
          (rkPanicPhys ch ep idx) (rkPanicSlots ch ep idx) rkPanicSN),
    -- 22..31: encode_to_vec / .rodata / data (unused)
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False
  ]

theorem topApiPanicCallees_ok (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (statesPanicPhys statesPanicSlots : States spqrPolyApi (spqrAuthApi F) → Message spqrPolyApi → Nat)
    (rkPanicPhys rkPanicSlots : Chain → Epoch → BitVec 32 → Nat)
    (statesPanicSN rkPanicSN : Nat) (abortPre : SepProp)
    (hpl : SpqrTopApiPlacement pl)
    (hstates_panic : ∀ outPtr selfPtr msgPtr dqM st msg pa sa,
      BOk st → (st.recv K msg).isPanic = true →
      AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
        (statesRecvCt1AckBytePanicSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqM st msg abortPre
          pa sa (statesPanicPhys st msg) (statesPanicSlots st msg) statesPanicSN))
    (hchain_recv_panic : ∀ {ak dir sec sCtr rSet} sretP selfP ch ep idx pa sa,
      ChainOk F ak dir sec sCtr rSet ch → RecvSmallTight ch →
      AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx
        (chainRecvKeyPanicBudgetSpec F m.Heap m.Block sretP selfP ch ep idx abortPre
          pa sa (rkPanicPhys ch ep idx) (rkPanicSlots ch ep idx) rkPanicSN)) :
    CalleeAbiEnv onExit spqrRecvAtom pl ctx (topApiPanicMcs d statesPanicSN rkPanicSN)
      spqrTopRecvMachCFG.symSigs
      (topApiPanicCallees F K pl m d statesPanicPhys statesPanicSlots rkPanicPhys rkPanicSlots
        statesPanicSN rkPanicSN abortPre)
      spqrTopRecvMachCFG.sretSyms := by
  have hlive := topApi_noVen_live hpl
  have hmcs : ∀ x : Nat,
      (x ≤ 16 ∨ x ≤ d.decodeSN ∨ x ≤ d.msgDeserSN ∨ x ≤ d.statesFromPbSN ∨
        x ≤ d.statesRecvSN ∨ x ≤ d.chainFromPbSN ∨ x ≤ d.chainNewSN ∨
        x ≤ d.chainFromSN ∨ x ≤ d.chainAddEpochSN ∨ x ≤ statesPanicSN ∨ x ≤ rkPanicSN) →
      x ≤ topApiPanicMcs d statesPanicSN rkPanicSN := by
    intro x hx
    dsimp only [topApiPanicMcs, spqrRecvPanicStackNeed]
    rw [Nat.add_sub_cancel_left]
    have hstep : ∀ {a b : Nat}, (x ≤ a ∨ x ≤ b) → x ≤ Nat.max a b := fun h =>
      h.elim (fun ha => Nat.le_trans ha (Nat.le_max_left _ _))
        (fun hb => Nat.le_trans hb (Nat.le_max_right _ _))
    repeat (
      first
      | exact hstep (hx.imp_right fun h => h)
      | refine hstep (hx.imp_right fun hx => ?_))
  apply calleeAbiEnv_ofList; intro i sym hget
  match i with
  | 1 =>
    cases hget
    exact calleeEntryOk_abi_sret (symId := 1) (symName := spqrDecodeStateSym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨vp, sp, dq, bs, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [spqrDecodeStateSpec]), d.decode_state_ok vp sp dq bs pa sa⟩
  | 2 =>
    cases hget
    exact calleeEntryOk_abi_sret (symId := 2) (symName := spqrStatesFromPbSym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨pbp, sp, pb, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [statesFromPbSpec]), d.states_from_pb_ok pbp sp pb pa sa⟩
  | 4 =>
    cases hget
    exact calleeEntryOk_abi_sret (symId := 4) (symName := spqrChainFromPbSym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨pbp, sp, pb, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [chainFromPbSpec]), d.chain_from_pb_ok pbp sp pb pa sa⟩
  | 6 =>
    cases hget
    exact calleeEntryOk_abi (symId := 6) (symName := spqrChainAddEpochSym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨sfp, esp, ch, ch', es, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [chainAddEpochSpec]), d.chain_add_epoch_ok sfp esp ch ch' es pa sa⟩
  | 8 =>
    cases hget
    exact calleeEntryOk_abi (symId := 8) (symName := extMemcpySym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨dq, bs, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [memcpyUninitSpec]), d.memcpy_ok dq bs⟩
  | 16 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 16) (calleeId := chainFromAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨sp, ocp, ovp, dqv, oc, ov, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [chainFromSpec]), d.chain_from_ok sp ocp ovp dqv oc ov pa sa⟩
  | 18 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 18) (calleeId := statesRecvAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ h => h.elim
        (fun ⟨op, sfp, mp, dqm, st, msg, pa, sa, hwf, hs⟩ =>
          ⟨_, hs, {}, hmcs _ (by simp [statesRecvCt1AckByteSpec]),
            d.states_recv_ok op sfp mp dqm st msg pa sa hwf⟩)
        (fun ⟨op, sfp, mp, dqm, st, msg, pa, sa, hbok, hpan, hs⟩ =>
          ⟨_, hs, {}, hmcs _ (by simp [statesRecvCt1AckBytePanicSpec]),
            hstates_panic op sfp mp dqm st msg pa sa hbok hpan⟩)
  | 19 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 19) (calleeId := msgDeserializeAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨op, rp, dqr, ep, rem, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [messageDeserializeCt1AckByteSpec]),
          d.msg_deserialize_ok op rp dqr ep rem pa sa⟩
  | 20 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 20) (calleeId := chainNewAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨sp, akp, dqa, ak, dir, cp, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [chainNewSpec]), d.chain_new_ok sp akp dqa ak dir cp pa sa⟩
  | 21 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 21) (calleeId := chainRecvKeyAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨_, _, _, _, _, sp, sfp, ch, ep, idx, pa, sa, hok, hsm, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [chainRecvKeyPanicBudgetSpec]),
          hchain_recv_panic sp sfp ch ep idx pa sa hok hsm⟩
  | 0 | 3 | 5 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 17
  | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => cases hget; exact calleeEntryOk_data
  | _ + 32 => cases hget

/-! ## 2. Panic VDec Environment & Pure Helpers -/

/-- Ambient proof context for `spqrTopRecvIR` on reachable panic paths. -/
structure TopApiPanicEnv (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl)
    (d : SpqrTopApiDeps F K onExit pl ctx m) where
  ab : AllocaId → BitVec 64
  hab : AllocaBaseOk spqrTopRecvIR.allocas ab
  statesPanicPhys : States spqrPolyApi (spqrAuthApi F) → Message spqrPolyApi → Nat
  statesPanicSlots : States spqrPolyApi (spqrAuthApi F) → Message spqrPolyApi → Nat
  rkPanicPhys : Chain → Epoch → BitVec 32 → Nat
  rkPanicSlots : Chain → Epoch → BitVec 32 → Nat
  statesPanicSN : Nat
  rkPanicSN : Nat
  abortPre : SepProp
  retPost : List Val → SepProp
  tailPost : List Val → SepProp
  stateVecPtr : BitVec 64
  msgVecPtr : BitVec 64
  sretPtr : BitVec 64
  dqSt : Dfrac
  dqMsg : Dfrac
  stateBs : List (BitVec 8)
  msgBs : List (BitVec 8)
  hmsg_lt61 : msgBs.length < 2 ^ 61

section PanicEnvHelpers

variable {F : ShaCompress} {K : MlKem}
  {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {m : MallocngIface onExit pl}
  {d : SpqrTopApiDeps F K onExit pl ctx m}

abbrev TopApiPanicEnv.callees (e : TopApiPanicEnv F K m d) : CalleeEnv :=
  topApiPanicCallees F K pl m d e.statesPanicPhys e.statesPanicSlots
    e.rkPanicPhys e.rkPanicSlots e.statesPanicSN e.rkPanicSN e.abortPre

abbrev PanicReaches (e : TopApiPanicEnv F K m d) (b : Nat) (args : List Val) (P : SepProp) : Prop :=
  IRReaches spqrTopRecvIR e.callees e.ab e.retPost b args P e.tailPost

theorem TopApiPanicEnv.ab0_ok (e : TopApiPanicEnv F K m d) :
    e.ab 0 ≠ 0#64 ∧ (e.ab 0).toNat % 8 = 0 ∧ (e.ab 0).toNat + 4896 ≤ Arm64.USER_VA_LIMIT :=
  e.hab 0 4896 rfl

theorem TopApiPanicEnv.ab0_off_nz (e : TopApiPanicEnv F K m d) (off : Nat) (h : off ≤ 4896) :
    e.ab 0 + BitVec.ofNat 64 off ≠ 0#64 := by
  have ⟨hnz, _, hb⟩ := e.ab0_ok; dsimp only [Arm64.USER_VA_LIMIT] at hb
  intro heq
  have h0 : (e.ab 0 + BitVec.ofNat 64 off).toNat = 0 := by rw [heq]; rfl
  have hnz' : 0 < (e.ab 0).toNat := Nat.pos_of_ne_zero fun hz =>
    hnz (BitVec.eq_of_toNat_eq (by simpa using hz))
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h0; omega

theorem TopApiPanicEnv.ab0_off_al8 (e : TopApiPanicEnv F K m d) (off : Nat)
    (hal : off % 8 = 0) (h : off ≤ 4896) :
    (e.ab 0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have ⟨_, ha, hb⟩ := e.ab0_ok; dsimp only [Arm64.USER_VA_LIMIT] at hb
  have h1 : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat]; omega
  have hsum : (e.ab 0 + BitVec.ofNat 64 off).toNat = (e.ab 0).toNat + off := by
    rw [BitVec.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  rw [hsum]; omega

theorem TopApiPanicEnv.ab0_off_bnd (e : TopApiPanicEnv F K m d) (off sz : Nat)
    (h : off + sz ≤ 4896) :
    (e.ab 0 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have ⟨_, _, hb⟩ := e.ab0_ok; dsimp only [Arm64.USER_VA_LIMIT] at hb
  have h1 : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat]; omega
  have hsum : (e.ab 0 + BitVec.ofNat 64 off).toNat = (e.ab 0).toNat + off := by
    rw [BitVec.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  rw [hsum]; omega

private theorem ptsTo_920_split (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 920) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
        ptsToU64 (p + 16#64) .full (word64OfBytesLE ((bs.drop 16).take 8) 0) ∗
        ptsTo (p + 24#64) .full (bs.drop 24)) := by
  have h1 : leBytes128 (word128OfBytesLE (bs.take 16) 0) = bs.take 16 := by
    rw [leBytes128_word128OfBytesLE (by simp [h]), List.drop_zero, List.take_of_length_le (by simp [h])]
  have h2 : leBytes64 (word64OfBytesLE ((bs.drop 16).take 8) 0) = (bs.drop 16).take 8 := by
    rw [leBytes64_word64OfBytesLE (by simp [h]), List.drop_zero, List.take_of_length_le (by simp [h])]
  have hcat : bs = bs.take 16 ++ ((bs.drop 16).take 8 ++ bs.drop 24) := by
    have hd : (bs.drop 16).drop 8 = bs.drop 24 := by rw [List.drop_drop]
    rw [← hd, List.take_append_drop 8 (bs.drop 16), List.take_append_drop 16 bs]
  have ha : (p + 16#64) + 8#64 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
  conv_lhs => rw [hcat]
  rw [h1, ptsTo_append (by simp [h]), show (bs.take 16).length = 16 by simp [h],
    ptsTo_append (by simp [h]), show ((bs.drop 16).take 8).length = 8 by simp [h], ha]
  unfold ptsToU64; rw [h2]

/-! ## 3. V1 Panic Path (`B63..B70`) -/

private theorem panic_v1_b67 (e : TopApiPanicEnv F K m d)
    {w : TopWitness F} {mp : MsgPreamble} {rOut : V1Recv spqrPolyApi (spqrAuthApi F)}
    {ch1 : Chain} {secret1 : Nat → Bytes}
    {curVnWord dropFlag preVnWord esW0 esW1 : BitVec 64} {esQ2 : BitVec 128}
    {R : SepProp} {pa sa : Nat}
    (hes_tag : (esW0 = vecNoneNicheWord ↔ rOut.key = none))
    (hcf : chainFrom (spqrHkdfWith F) (w.ch?.map Chain.intoPb) w.vn? = .ok w.chE)
    (hadd : (match rOut.key with | some es => w.chE.addEpoch (spqrHkdfWith F) es | none => .ok w.chE) = .ok ch1)
    (hok1 : ChainOk F w.authKey w.dir secret1 w.sendCtr w.recvSet ch1)
    (hsmall1 : RecvSmallTight ch1)
    (hpan : (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index).isPanic = true)
    (hpa : d.chainFromPhys (w.ch?.map Chain.intoPb) w.vn? +
      ((match rOut.key with | some es => d.chainAddEpochPhys w.chE es | none => 0) +
        e.rkPanicPhys ch1 (mp.epoch - 1#64) mp.index) ≤ pa)
    (hsa : d.chainFromSlots (w.ch?.map Chain.intoPb) w.vn? +
      ((match rOut.key with | some es => d.chainAddEpochSlots w.chE es | none => 0) +
        e.rkPanicSlots ch1 (mp.epoch - 1#64) mp.index) ≤ sa) :
    PanicReaches e 67
      [.i64 e.sretPtr, .i64 esW0, .i64 dropFlag, .i64 mp.epoch,
       .i64 esW1, .i64 (BitVec.zeroExtend 64 mp.index), .i64 preVnWord]
      (OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord w.vn? ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full (w.ch?.map Chain.intoPb) ∗
        ptsTo (e.ab 0 + 0x3c0#64) .full (leBytes128 esQ2) ∗
        ptsToUninit (e.ab 0 + 0x770#64) 0xbb0 ∗
        OptEpochResidualOwn m.Block esW0 esW1 esQ2 rOut.key ∗
        m.Heap pa sa ∗ e.abortPre ∗ R) := by
  apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_67) rfl
  dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_67, List.reverse]
  ir_open_inv (optVnWordOwn_split_ref m.Block (e.ab 0 + 0x160#64) curVnWord w.vn?
    (e.ab0_off_nz 0x160 (by decide)) (e.ab0_off_al8 0x160 (by decide) (by decide)))
    as [optVnPtr, hvn_iff, hvn_ptr]
  ir_steps
  ir_sep_apply (sepImp_mp_symm (ptsToU64 (e.ab 0 + 0x160#64) (.own Qp.half) curVnWord)
    (OptVnRefOwn m.Block optVnPtr (.own Qp.half) w.vn? ∗
      OptVnHalfResidualOwn m.Block (e.ab 0 + 0x160#64) curVnWord w.vn?))
  have hcsel_vn : (if ConditionHolds .EQ (AtomSep.addPState curVnWord 1#64) = true
      then 0#64 else e.ab 0 + 0x160#64) = optVnPtr := by
    rw [hvn_ptr]
    have hcond : ConditionHolds .EQ (AtomSep.addPState curVnWord 1#64) = (curVnWord + 1#64 == 0#64) := by
      unfold ConditionHolds AtomSep.addPState AtomSep.AddWithCarry; bv_solve
    rw [hcond]
    by_cases h : curVnWord = vecNoneNicheWord
    · simp only [h, ↓reduceIte]; rfl
    · have hf : (curVnWord + 1#64 == 0#64) = false := by
        cases hb : (curVnWord + 1#64 == 0#64)
        · rfl
        · exact absurd ((add1_beq_zero_iff curVnWord).mp hb) h
      simp only [hf, h, ↓reduceIte]; rfl
  ir_sep_apply (uninit_split_off (e.ab 0) 0x770 0x20 0xb90 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x790 0x58 0xb38 (by decide))
  ir_call (show e.callees.hasCall 16 (abiCallSpec 3 0 (chainFromSpec F m.Heap m.Block (e.ab 0 + 0x790#64)
      (e.ab 0 + 0x190#64) optVnPtr (.own Qp.half) (w.ch?.map Chain.intoPb) w.vn? pa sa
      (d.chainFromPhys (w.ch?.map Chain.intoPb) w.vn?)
      (d.chainFromSlots (w.ch?.map Chain.intoPb) w.vn?) d.chainFromSN)) from ⟨_, _, _, _, _, _, _, _, rfl⟩)
  swap
  · exact ⟨rfl, rfl, hcsel_vn,
      e.ab0_off_nz 0x790 (by decide), e.ab0_off_al8 0x790 (by decide) (by decide), e.ab0_off_bnd 0x790 0x58 (by decide),
      e.ab0_off_nz 0x190 (by decide), e.ab0_off_al8 0x190 (by decide) (by decide), e.ab0_off_bnd 0x190 0x50 (by decide),
      by omega, by omega⟩
  ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
  ir_sep_apply (optVnWordOwn_rejoin_ref m.Block (e.ab 0 + 0x160#64) optVnPtr curVnWord w.vn? hvn_ptr)
  ir_sep_apply (uninit_split_off (e.ab 0) 0x7e8 0x368 0x7d0 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0xb50 0x10 0x7c0 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0xb60 0x8 0x7b8 (by decide))
  rw [hcf]; dsimp only [ChainResultOwn]
  ir_open_inv (chainOwn_unpack_word0 m.Block (e.ab 0 + 0x790#64) w.chE)
    as [chW0, chBs, H_ch, _, hchW0_ne, hchBs, hchRepack]
  have hch_sp := ptsTo_80_split5_off (e.ab 0) 0x798 chBs hchBs
  simp only [BitVec.add_assoc] at hch_sp ⊢
  ir_sep_rw [hch_sp]
  ir_steps; ir_branch_bv hbr_cf
  · exfalso; exact hchW0_ne ((add1_beq_zero_iff chW0).mp hbr_cf)
  · simp only [word128OfBytesLE_leBytes128]
    -- `B68`: relocate `ChainOwn` to `0x1298`, branch on `rOut.key`
    apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_68) rfl
    dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_68, List.reverse]
    ir_sep_apply (uninit_split_off (e.ab 0) 0xb68 0x730 0x88 (by decide))
    ir_sep_apply (uninit_split_off (e.ab 0) 0x1298 0x8 0x80 (by decide))
    ir_sep_apply (uninit_split_off (e.ab 0) 0x12a0 0x10 0x70 (by decide))
    ir_sep_apply (uninit_split_off (e.ab 0) 0x12b0 0x8 0x68 (by decide))
    ir_sep_apply (uninit_split_off (e.ab 0) 0x12b8 0x20 0x48 (by decide))
    ir_sep_apply (uninit_split_off (e.ab 0) 0x12d8 0x10 0x38 (by decide))
    ir_sep_apply (uninit_split_off (e.ab 0) 0x12e8 0x8 0x30 (by decide))
    ir_steps
    simp only [word128OfBytesLE_leBytes128]
    have hch_pack :
        (ptsToU64 (e.ab 0 + 0x1298#64) .full chW0 ∗
          ptsTo (e.ab 0 + 0x12a0#64) .full (leBytes128 (word128OfBytesLE (chBs.take 16) 0)) ∗
          ptsToU64 (e.ab 0 + 0x12b0#64) .full (word64OfBytesLE ((chBs.drop 16).take 8) 0) ∗
          ptsTo (e.ab 0 + 0x12b8#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 24).take 16) 0)) ∗
          ptsTo (e.ab 0 + 0x12b8#64 + 16#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 40).take 16) 0)) ∗
          ptsTo (e.ab 0 + 0x12d8#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 56).take 16) 0)) ∗
          ptsToU64 (e.ab 0 + 0x12e8#64) .full (word64OfBytesLE (chBs.drop 72) 0) ∗ H_ch) ⊢
        ChainOwn m.Block (e.ab 0 + 0x1298#64) .full w.chE := by
      have hs := ptsTo_80_split5_off (e.ab 0) 0x12a0 chBs hchBs
      have hjoin :
          (ptsTo (e.ab 0 + 0x12a0#64) .full (leBytes128 (word128OfBytesLE (chBs.take 16) 0)) ∗
            ptsToU64 (e.ab 0 + 0x12b0#64) .full (word64OfBytesLE ((chBs.drop 16).take 8) 0) ∗
            ptsTo (e.ab 0 + 0x12b8#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 24).take 16) 0)) ∗
            ptsTo (e.ab 0 + 0x12b8#64 + 16#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 40).take 16) 0)) ∗
            ptsTo (e.ab 0 + 0x12d8#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 56).take 16) 0)) ∗
            ptsToU64 (e.ab 0 + 0x12e8#64) .full (word64OfBytesLE (chBs.drop 72) 0)) ⊢
          ptsTo ((e.ab 0 + 0x1298#64) + 8#64) .full chBs := by
        have ha1 : (e.ab 0 + 0x1298#64) + 8#64 = e.ab 0 + 0x12a0#64 := by rw [BitVec.add_assoc]; rfl
        have ha2 : (e.ab 0 + 0x12b8#64) + 16#64 = e.ab 0 + 0x12c8#64 := by rw [BitVec.add_assoc]; rfl
        rw [ha1, ha2, hs]; exact Entails.rfl
      refine Entails.trans ?_ (hchRepack (e.ab 0 + 0x1298#64) (e.ab0_off_bnd 0x1298 0x58 (by decide)))
      refine sepConj_mono_right _ (Entails.trans ?_ (sepConj_mono_left _ hjoin))
      sep_frame
    have hidx_tr : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 mp.index))).truncate 32 =
        mp.index := by bv_solve
    have hb70 : ∀ {pa2 sa2 : Nat} (R2 : SepProp),
        e.rkPanicPhys ch1 (mp.epoch - 1#64) mp.index ≤ pa2 →
        e.rkPanicSlots ch1 (mp.epoch - 1#64) mp.index ≤ sa2 →
        PanicReaches e 70
          [.i64 (mp.epoch - 1#64), .i64 (BitVec.zeroExtend 64 mp.index),
           .i64 dropFlag, .i64 e.sretPtr, .i64 curVnWord, .i64 preVnWord]
          (ChainOwn m.Block (e.ab 0 + 0x1298#64) .full ch1 ∗
            ptsToUninit (e.ab 0 + 0x790#64) 0x20 ∗ m.Heap pa2 sa2 ∗ e.abortPre ∗ R2) := by
      intro pa2 sa2 R2 hpa2 hsa2
      apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_70) rfl
      dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_70, List.reverse]
      ir_steps
      have hcall_rk : e.callees.hasCall 21
          (abiCallSpec 4 0 (chainRecvKeyPanicBudgetSpec F m.Heap m.Block (e.ab 0 + 0x790#64)
            (e.ab 0 + 0x1298#64) ch1 (mp.epoch - 1#64) mp.index e.abortPre pa2 sa2
            (e.rkPanicPhys ch1 (mp.epoch - 1#64) mp.index)
            (e.rkPanicSlots ch1 (mp.epoch - 1#64) mp.index) e.rkPanicSN)) :=
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, hok1, hsmall1, rfl⟩
      ir_call hcall_rk
      swap
      · exact ⟨rfl, rfl, by simp, hidx_tr,
          e.ab0_off_nz 0x790 (by decide), e.ab0_off_al8 0x790 (by decide) (by decide), e.ab0_off_bnd 0x790 0x20 (by decide),
          e.ab0_off_nz 0x1298 (by decide), e.ab0_off_al8 0x1298 (by decide) (by decide), e.ab0_off_bnd 0x1298 0x58 (by decide),
          hpan, hpa2, hsa2⟩
      ir_pure_left h; exact h.elim
    ir_branch_bv hbr_es
    · ir_sep_apply hch_pack
      ir_sep_apply (forget_u64 (e.ab 0 + 0x790#64) chW0)
      ir_sep_apply (forget_q128 (e.ab 0 + 0x798#64) (word128OfBytesLE (chBs.take 16) 0))
      ir_sep_apply (forget_u64 (e.ab 0 + 0x7a8#64) (word64OfBytesLE ((chBs.drop 16).take 8) 0))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x798 0x10 0x8 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x8 0x18 (by decide))
      have hnone : rOut.key = none := hes_tag.mp ((add1_beq_zero_iff esW0).mp hbr_es)
      rw [hnone] at hadd hpa hsa; injection hadd with hch_eq; subst hch_eq
      exact IRReaches.conseq (by sep_frame)
        (hb70 (OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord w.vn? ∗
          ptsToUninit (e.ab 0 + 0x190#64) 0x50 ∗
          ptsTo (e.ab 0 + 0x3c0#64) .full (leBytes128 esQ2) ∗
          ptsToUninit (e.ab 0 + 0x770#64) 0x20 ∗
          ptsTo (e.ab 0 + 0x7b0#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 24).take 16) 0)) ∗
          ptsTo (e.ab 0 + 0x7c0#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 40).take 16) 0)) ∗
          ptsTo (e.ab 0 + 0x7d0#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 56).take 16) 0)) ∗
          ptsToU64 (e.ab 0 + 0x7e0#64) .full (word64OfBytesLE (chBs.drop 72) 0) ∗
          ptsToUninit (e.ab 0 + 0x7e8#64) 0x368 ∗
          ptsTo (e.ab 0 + 0xb50#64) .full (leBytes128 (word128OfBytesLE (chBs.take 16) 0)) ∗
          ptsToU64 (e.ab 0 + 0xb60#64) .full (word64OfBytesLE ((chBs.drop 16).take 8) 0) ∗
          ptsToUninit (e.ab 0 + 0xb68#64) 0x730 ∗
          ptsToUninit (e.ab 0 + 0x12f0#64) 0x30 ∗
          OptEpochResidualOwn m.Block esW0 esW1 esQ2 rOut.key ∗ R) (by omega) (by omega))
    · ir_sep_apply hch_pack
      ir_sep_apply (forget_u64 (e.ab 0 + 0x790#64) chW0)
      ir_sep_apply (forget_q128 (e.ab 0 + 0x798#64) (word128OfBytesLE (chBs.take 16) 0))
      ir_sep_apply (forget_u64 (e.ab 0 + 0x7a8#64) (word64OfBytesLE ((chBs.drop 16).take 8) 0))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x798 0x10 0x8 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x8 0x18 (by decide))
      cases hkey : rOut.key with
      | none => exfalso; exact absurd ((add1_beq_zero_iff esW0).mpr (hes_tag.mpr hkey)) (by rw [hbr_es]; decide)
      | some es =>
        rw [hkey] at hadd hpa hsa
        dsimp only at hadd hpa hsa
        apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_69) rfl
        dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_69, List.reverse]
        ir_sep_apply (uninit_split_off (e.ab 0) 0x790 0x8 0x18 (by decide))
        ir_sep_apply (uninit_split_off (e.ab 0) 0x798 0x8 0x10 (by decide))
        ir_steps
        simp only [word128OfBytesLE_leBytes128]
        ir_sep_apply (show (ptsToU64 (e.ab 0 + 0x790#64) .full esW0 ∗
            ptsToU64 (e.ab 0 + 0x798#64) .full esW1 ∗
            ptsTo (e.ab 0 + 0x7a0#64) .full (leBytes128 esQ2) ∗
            OptEpochResidualOwn m.Block esW0 esW1 esQ2 (some es)) ⊢
            EpochSecretOwn m.Block (e.ab 0 + 0x790#64) .full es by
          have h := optEpochResidual_repack_some m.Block (e.ab 0 + 0x790#64) esW0 esW1 esQ2 es
            (e.ab0_off_bnd 0x790 0x20 (by decide))
          simp only [BitVec.add_assoc] at h; exact h)
        ir_call (show e.callees.hasCall 6 (abiCallSpec 2 1 (chainAddEpochSpec F m.Heap m.Block (e.ab 0 + 0x1298#64)
            (e.ab 0 + 0x790#64) w.chE ch1 es pa1 sa1 (d.chainAddEpochPhys w.chE es) (d.chainAddEpochSlots w.chE es)
            d.chainAddEpochSN)) from ⟨_, _, _, _, _, _, _, rfl⟩)
        swap
        · exact ⟨rfl, rfl,
            e.ab0_off_nz 0x1298 (by decide), e.ab0_off_al8 0x1298 (by decide) (by decide), e.ab0_off_bnd 0x1298 0x58 (by decide),
            e.ab0_off_nz 0x790 (by decide), e.ab0_off_al8 0x790 (by decide) (by decide), e.ab0_off_bnd 0x790 0x20 (by decide),
            hadd, by omega, by omega⟩
        ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2, hsa2⟩
        ir_steps
        exact IRReaches.conseq (by sep_frame)
          (hb70 (pa2 := pa2) (sa2 := sa2) (OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord w.vn? ∗
            ptsToUninit (e.ab 0 + 0x190#64) 0x50 ∗
            ptsTo (e.ab 0 + 0x3c0#64) .full (leBytes128 esQ2) ∗
            ptsToUninit (e.ab 0 + 0x770#64) 0x20 ∗
            ptsTo (e.ab 0 + 0x7b0#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 24).take 16) 0)) ∗
            ptsTo (e.ab 0 + 0x7c0#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 40).take 16) 0)) ∗
            ptsTo (e.ab 0 + 0x7d0#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 56).take 16) 0)) ∗
            ptsToU64 (e.ab 0 + 0x7e0#64) .full (word64OfBytesLE (chBs.drop 72) 0) ∗
            ptsToUninit (e.ab 0 + 0x7e8#64) 0x368 ∗
            ptsTo (e.ab 0 + 0xb50#64) .full (leBytes128 (word128OfBytesLE (chBs.take 16) 0)) ∗
            ptsToU64 (e.ab 0 + 0xb60#64) .full (word64OfBytesLE ((chBs.drop 16).take 8) 0) ∗
            ptsToUninit (e.ab 0 + 0xb68#64) 0x730 ∗
            ptsToUninit (e.ab 0 + 0x12f0#64) 0x30 ∗ R) (by omega) (by omega))

private theorem panic_v1_b65 (e : TopApiPanicEnv F K m d)
    {w : TopWitness F} {mp : MsgPreamble} {sckaMsg : Message spqrPolyApi}
    {stW0 dropFlag preVnWord curVnWord : BitVec 64} {stBs : List (BitVec 8)} {H_st R : SepProp}
    {pa sa : Nat}
    (hbok : BOk w.st)
    (hst_len : stBs.length = 920)
    (hst_repack : ∀ dst : BitVec 64, dst.toNat + 0x3a0 ≤ 2 ^ 64 →
      (ptsToU64 dst .full stW0 ∗ ptsTo (dst + 8#64) .full stBs ∗ H_st) ⊢ StatesOwn m.Block dst .full w.st)
    (hcase :
      ((w.st.recv K sckaMsg).isPanic = true ∧
        e.statesPanicPhys w.st sckaMsg ≤ pa ∧ e.statesPanicSlots w.st sckaMsg ≤ sa) ∨
      (∃ (rOut : V1Recv spqrPolyApi (spqrAuthApi F)) (ch1 : Chain) (secret1 : Nat → Bytes),
        w.st.recv K sckaMsg = .ok rOut ∧ mp.epoch ≠ 0#64 ∧
        chainFrom (spqrHkdfWith F) (w.ch?.map Chain.intoPb) w.vn? = .ok w.chE ∧
        (match rOut.key with | some es => w.chE.addEpoch (spqrHkdfWith F) es | none => .ok w.chE) = .ok ch1 ∧
        ChainOk F w.authKey w.dir secret1 w.sendCtr w.recvSet ch1 ∧ RecvSmallTight ch1 ∧
        (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index).isPanic = true ∧
        d.statesRecvPhys w.st sckaMsg +
          (d.chainFromPhys (w.ch?.map Chain.intoPb) w.vn? +
            ((match rOut.key with | some es => d.chainAddEpochPhys w.chE es | none => 0) +
              e.rkPanicPhys ch1 (mp.epoch - 1#64) mp.index)) ≤ pa ∧
        d.statesRecvSlots w.st sckaMsg +
          (d.chainFromSlots (w.ch?.map Chain.intoPb) w.vn? +
            ((match rOut.key with | some es => d.chainAddEpochSlots w.chE es | none => 0) +
              e.rkPanicSlots ch1 (mp.epoch - 1#64) mp.index)) ≤ sa)) :
    PanicReaches e 65 [.i64 dropFlag, .i64 stW0, .i64 e.sretPtr, .i64 mp.epoch,
        .i64 (BitVec.zeroExtend 64 mp.index), .i64 preVnWord]
      (OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord w.vn? ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full (w.ch?.map Chain.intoPb) ∗
        ptsToUninit (e.ab 0 + 0x1e0#64) 0x190 ∗
        MessageOwnCt1AckByte (e.ab 0 + 0x370#64) .full sckaMsg ∗
        ptsToUninit (e.ab 0 + 0x3a0#64) 0x7d0 ∗
        ptsTo (e.ab 0 + 0xb70#64) .full (stBs.drop 24) ∗
        ptsToUninit (e.ab 0 + 0xef0#64) 0x400 ∗
        ptsTo (e.ab 0 + 0x12f0#64) .full (leBytes128 (word128OfBytesLE (stBs.take 16) 0)) ∗
        ptsToU64 (e.ab 0 + 0x1300#64) .full (word64OfBytesLE ((stBs.drop 16).take 8) 0) ∗
        ptsToUninit (e.ab 0 + 0x1308#64) 0x18 ∗
        H_st ∗ m.Heap pa sa ∗ e.abortPre ∗ R) := by
  apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_65) rfl
  dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_65, List.reverse]
  ir_sep_apply (uninit_split_off (e.ab 0) 0xef0 0x8 0x3f8 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0xef8 0x8 0x3f0 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0xf00 0x10 0x3e0 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0xf10 0x8 0x3d8 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0xf18 0x380 0x58 (by decide))
  ir_steps
  ir_call (show e.callees.hasCall 8 (abiCallSpec 3 1 (memcpyUninitSpec .full (stBs.drop 24))) from ⟨_, _, rfl⟩)
  swap
  · exact ⟨by simp [hst_len], e.ab0_off_bnd 0xf18 0x380 (by decide), e.ab0_off_bnd 0xb70 0x380 (by decide)⟩
  ir_pure_left _
  ir_steps
  simp only [word128OfBytesLE_leBytes128]
  have hst_pack :
      (ptsToU64 (e.ab 0 + 0xef8#64) .full stW0 ∗
        ptsTo (e.ab 0 + 0xf00#64) .full (leBytes128 (word128OfBytesLE (stBs.take 16) 0)) ∗
        ptsToU64 (e.ab 0 + 0xf10#64) .full (word64OfBytesLE ((stBs.drop 16).take 8) 0) ∗
        ptsTo (e.ab 0 + 0xf18#64) .full (stBs.drop 24) ∗ H_st) ⊢
      StatesOwn m.Block (e.ab 0 + 0xef8#64) .full w.st := by
    have hs := ptsTo_920_split (e.ab 0 + 0xf00#64) stBs hst_len
    simp only [BitVec.add_assoc] at hs
    have ha1 : (e.ab 0 + 0xef8#64) + 8#64 = e.ab 0 + 0xf00#64 := by rw [BitVec.add_assoc]; rfl
    refine Entails.trans ?_ (hst_repack (e.ab 0 + 0xef8#64) (e.ab0_off_bnd 0xef8 0x3a0 (by decide)))
    rw [ha1, hs]; sep_frame
  ir_sep_apply hst_pack
  ir_sep_apply (uninit_split_off (e.ab 0) 0x3a0 0x3d0 0x400 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x770 0x10 0x3f0 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x780 0x8 0x3e8 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x788 0x8 0x3e0 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x790 0x3c0 0x20 (by decide))
  rcases hcase with ⟨hpan, hpa_p, hsa_p⟩ | ⟨rOut, ch1, secret1, hsr, hep_nz, hcf, hadd, hok1, hsmall1, hpan, hpa_c, hsa_c⟩
  · -- `v1States`: `States::recv` panics -> `False`!
    have hcall_sp : e.callees.hasCall 18
        (abiCallSpec 3 0 (statesRecvCt1AckBytePanicSpec F K m.Heap m.Block (e.ab 0 + 0x790#64)
          (e.ab 0 + 0xef8#64) (e.ab 0 + 0x370#64) .full w.st sckaMsg e.abortPre pa sa
          (e.statesPanicPhys w.st sckaMsg) (e.statesPanicSlots w.st sckaMsg) e.statesPanicSN)) :=
      Or.inr ⟨_, _, _, _, _, _, _, _, hbok, hpan, rfl⟩
    ir_call hcall_sp
    swap
    · exact ⟨rfl, rfl, rfl,
        e.ab0_off_nz 0x790 (by decide), e.ab0_off_al8 0x790 (by decide) (by decide), e.ab0_off_bnd 0x790 0x3c0 (by decide),
        e.ab0_off_nz 0xef8 (by decide), e.ab0_off_al8 0xef8 (by decide) (by decide), e.ab0_off_bnd 0xef8 0x3a0 (by decide),
        e.ab0_off_nz 0x370 (by decide), e.ab0_off_al8 0x370 (by decide) (by decide), e.ab0_off_bnd 0x370 0x30 (by decide),
        hbok, hpan, hpa_p, hsa_p⟩
    ir_pure_left h; exact h.elim
  · -- `v1Chain`: `States::recv` succeeds -> `B66 -> B67 -> B68 -> (B69) -> B70`
    have hwf := statesWf_of_bok hbok
    have hcall_sr : e.callees.hasCall 18
        (abiCallSpec 3 0 (statesRecvCt1AckByteSpec F K m.Heap m.Block (e.ab 0 + 0x790#64)
          (e.ab 0 + 0xef8#64) (e.ab 0 + 0x370#64) .full w.st sckaMsg emp emp pa sa
          (d.statesRecvPhys w.st sckaMsg) (d.statesRecvSlots w.st sckaMsg) d.statesRecvSN)) :=
      Or.inl ⟨_, _, _, _, _, _, _, _, hwf, rfl⟩
    ir_call hcall_sr
    swap
    · exact ⟨rfl, rfl, rfl,
        e.ab0_off_nz 0x790 (by decide), e.ab0_off_al8 0x790 (by decide) (by decide), e.ab0_off_bnd 0x790 0x3c0 (by decide),
        e.ab0_off_nz 0xef8 (by decide), e.ab0_off_al8 0xef8 (by decide) (by decide), e.ab0_off_bnd 0xef8 0x3a0 (by decide),
        e.ab0_off_nz 0x370 (by decide), e.ab0_off_al8 0x370 (by decide) (by decide), e.ab0_off_bnd 0x370 0x30 (by decide),
        by rw [hsr]; rfl, by omega, by omega⟩
    ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
    -- Forget dead `0xb70..0xef0`, `0x12f0..0x1308`, `0x370..0x3a0` and merge `0x1e0..0x770` + `0xb50..0x1320`
    ir_sep_apply (forget_ptsTo (show (stBs.drop 24).length = 896 by simp [hst_len]))
    ir_sep_apply (forget_q128 (e.ab 0 + 0x12f0#64) (word128OfBytesLE (stBs.take 16) 0))
    ir_sep_apply (forget_u64 (e.ab 0 + 0x1300#64) (word64OfBytesLE ((stBs.drop 16).take 8) 0))
    ir_sep_apply (messageOwn_to_uninit (e.ab 0 + 0x370#64) sckaMsg)
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x370 0x30 0x3d0 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x1e0 0x190 0x400 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x1300 0x8 0x18 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x12f0 0x10 0x20 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x1298 0x58 0x30 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0xef8 0x3a0 0x88 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0xef0 0x8 0x428 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0xb70 0x380 0x430 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x20 0x7b0 (by decide))
    rw [hsr]; dsimp only [StatesRecvResultOwn]
    ir_open_inv (statesOwn_unpack_word0 m.Block (e.ab 0 + 0x790#64) rOut.state)
      as [stW0', stBs', H_st', _, hstW0'_ne, hstBs', _]
    have hsp' := ptsTo_920_split (e.ab 0 + 0x798#64) stBs' hstBs'
    simp only [BitVec.add_assoc] at hsp' ⊢
    ir_sep_rw [hsp']
    ir_steps; ir_branch_bv hbr_sr
    · exfalso; exact hstW0'_ne ((add1_beq_zero_iff stW0').mp hbr_sr)
    · simp only [word128OfBytesLE_leBytes128]
      -- `B66`: copy `rOut.state`, unpack `OptEpochSecretOwn`, branch `mp.epoch ≠ 0`, enter `B67`
      apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_66) rfl
      dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_66, List.reverse]
      ir_sep_apply (uninit_split_off (e.ab 0) 0x1e0 0x1e0 0x3b0 (by decide))
      ir_sep_apply (uninit_split_off (e.ab 0) 0x3c0 0x10 0x3a0 (by decide))
      ir_sep_apply (uninit_split_off (e.ab 0) 0x3d0 0x8 0x398 (by decide))
      ir_sep_apply (uninit_split_off (e.ab 0) 0x3d8 0x10 0x388 (by decide))
      ir_sep_apply (uninit_split_off (e.ab 0) 0x3e8 0x8 0x380 (by decide))
      ir_steps
      ir_call (show e.callees.hasCall 8 (abiCallSpec 3 1 (memcpyUninitSpec .full (stBs'.drop 24))) from ⟨_, _, rfl⟩)
      swap
      · exact ⟨by simp [hstBs'], e.ab0_off_bnd 0x3f0 0x380 (by decide), e.ab0_off_bnd 0x7b0 0x380 (by decide)⟩
      ir_pure_left _
      ir_open_inv (optEpochSecretOwn_unpack m.Block (e.ab 0 + 0xb30#64) rOut.key)
        as [esW0, esW1, esQ2, hes_tag]
      simp only [BitVec.add_assoc]
      ir_steps; ir_branch_bv h0
      · exact absurd (beq_iff_eq.mp h0) hep_nz
      · simp only [word128OfBytesLE_leBytes128]
        -- Forget `0x770..0xb50` and merge `0x770..0x1320` (`0xbb0`)
        ir_sep_apply (forget_q128 (e.ab 0 + 0x770#64) (word128OfBytesLE (stBs'.take 16) 0))
        ir_sep_apply (forget_u64 (e.ab 0 + 0x780#64) (word64OfBytesLE ((stBs'.drop 16).take 8) 0))
        ir_sep_apply (forget_u64 (e.ab 0 + 0x790#64) stW0')
        ir_sep_apply (forget_q128 (e.ab 0 + 0x798#64) (word128OfBytesLE (stBs'.take 16) 0))
        ir_sep_apply (forget_u64 (e.ab 0 + 0x7a8#64) (word64OfBytesLE ((stBs'.drop 16).take 8) 0))
        ir_sep_apply (forget_ptsTo (p := e.ab 0 + 0x7b0#64) (show (stBs'.drop 24).length = 896 by simp [hstBs']))
        ir_sep_apply (forget_u64 (e.ab 0 + 0xb30#64) esW0)
        ir_sep_apply (forget_u64 (e.ab 0 + 0xb38#64) esW1)
        ir_sep_apply (forget_q128 (e.ab 0 + 0xb40#64) esQ2)
        ir_sep_apply (uninit_merge_off (e.ab 0) 0xb38 0x8 0x10 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0xb30 0x8 0x18 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0xb30 0x20 0x7d0 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x7b0 0x380 0x7f0 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x798 0x10 0x8 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x8 0x18 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x788 0x8 0x20 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x788 0x28 0xb70 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x780 0x8 0xb98 (by decide))
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x770 0x10 0xba0 (by decide))
        exact IRReaches.conseq (by sep_frame)
          (panic_v1_b67 e (R := ptsToUninit (e.ab 0 + 0x1e0#64) 0x1e0 ∗
            ptsToU64 (e.ab 0 + 0x3d0#64) .full stW0' ∗
            ptsTo (e.ab 0 + 0x3d8#64) .full (leBytes128 (word128OfBytesLE (stBs'.take 16) 0)) ∗
            ptsToU64 (e.ab 0 + 0x3e8#64) .full (word64OfBytesLE ((stBs'.drop 16).take 8) 0) ∗
            ptsTo (e.ab 0 + 0x3f0#64) .full (stBs'.drop 24) ∗ H_st' ∗ R)
            hes_tag hcf hadd hok1 hsmall1 hpan (by omega) (by omega))

/-- V1 panic entry `B63 -> B64 -> B65 -> ... -> False`. -/
theorem panic_v1_b63 (e : TopApiPanicEnv F K m d)
    {w : TopWitness F} {mp : MsgPreamble} {sckaMsg : Message spqrPolyApi}
    {remPtr curVnWord dropFlag preVnWord : BitVec 64} {R : SepProp} {pa sa : Nat}
    (hbok : BOk w.st)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) w.st.into_pb = .ok w.st)
    (hrem_lt : mp.remaining.length < 2 ^ 63)
    (hrem_ne : mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64)
    (hpa_md : d.msgDeserPhys mp.epoch mp.remaining + d.statesFromPbPhys w.st.into_pb ≤ pa)
    (hsa_md : d.msgDeserSlots mp.epoch mp.remaining + d.statesFromPbSlots w.st.into_pb ≤ sa)
    (hcase :
      ((w.st.recv K sckaMsg).isPanic = true ∧
        e.statesPanicPhys w.st sckaMsg ≤
          pa - d.msgDeserPhys mp.epoch mp.remaining - d.statesFromPbPhys w.st.into_pb ∧
        e.statesPanicSlots w.st sckaMsg ≤
          sa - d.msgDeserSlots mp.epoch mp.remaining - d.statesFromPbSlots w.st.into_pb) ∨
      (∃ (rOut : V1Recv spqrPolyApi (spqrAuthApi F)) (ch1 : Chain) (secret1 : Nat → Bytes),
        w.st.recv K sckaMsg = .ok rOut ∧ mp.epoch ≠ 0#64 ∧
        chainFrom (spqrHkdfWith F) (w.ch?.map Chain.intoPb) w.vn? = .ok w.chE ∧
        (match rOut.key with | some es => w.chE.addEpoch (spqrHkdfWith F) es | none => .ok w.chE) = .ok ch1 ∧
        ChainOk F w.authKey w.dir secret1 w.sendCtr w.recvSet ch1 ∧ RecvSmallTight ch1 ∧
        (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index).isPanic = true ∧
        d.statesRecvPhys w.st sckaMsg +
          (d.chainFromPhys (w.ch?.map Chain.intoPb) w.vn? +
            ((match rOut.key with | some es => d.chainAddEpochPhys w.chE es | none => 0) +
              e.rkPanicPhys ch1 (mp.epoch - 1#64) mp.index)) ≤
          pa - d.msgDeserPhys mp.epoch mp.remaining - d.statesFromPbPhys w.st.into_pb ∧
        d.statesRecvSlots w.st sckaMsg +
          (d.chainFromSlots (w.ch?.map Chain.intoPb) w.vn? +
            ((match rOut.key with | some es => d.chainAddEpochSlots w.chE es | none => 0) +
              e.rkPanicSlots ch1 (mp.epoch - 1#64) mp.index)) ≤
          sa - d.msgDeserSlots mp.epoch mp.remaining - d.statesFromPbSlots w.st.into_pb)) :
    PanicReaches e 63 [.i64 mp.epoch, .i64 remPtr, .i64 (BitVec.ofNat 64 mp.remaining.length),
        .i64 e.sretPtr, .i64 dropFlag, .i64 preVnWord, .i64 (BitVec.zeroExtend 64 mp.index)]
      (ptsTo remPtr e.dqMsg mp.remaining ∗
        OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord w.vn? ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full (w.ch?.map Chain.intoPb) ∗
        V1StatePBOwn m.Block (e.ab 0 + 0x1e0#64) .full w.st.into_pb ∗
        ptsToUninit (e.ab 0 + 0x2c0#64) 0x1060 ∗
        m.Heap pa sa ∗ e.abortPre ∗ R) := by
  apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_63) rfl
  dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_63, List.reverse]
  ir_sep_apply (uninit_split_off (e.ab 0) 0x2c0 0x4d0 0xb90 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x790 0x30 0xb60 (by decide))
  ir_steps
  ir_call (show e.callees.hasCall 19 (abiCallSpec 4 2 (messageDeserializeCt1AckByteSpec m.Heap (e.ab 0 + 0x790#64)
      remPtr e.dqMsg mp.epoch mp.remaining pa sa
      (d.msgDeserPhys mp.epoch mp.remaining) (d.msgDeserSlots mp.epoch mp.remaining) d.msgDeserSN))
      from ⟨_, _, _, _, _, _, _, rfl⟩)
  swap
  · exact ⟨rfl, rfl, rfl, rfl,
      e.ab0_off_nz 0x790 (by decide), e.ab0_off_al8 0x790 (by decide) (by decide), e.ab0_off_bnd 0x790 0x30 (by decide),
      hrem_lt, hrem_ne, by omega, by omega⟩
  ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
  rw [hdes]; dsimp only [MessageDeserializeOutOwnCt1AckByte]
  ir_open_inv (messageOwnCt1AckByte_unpack_tag_tail39 (e.ab 0 + 0x790#64) sckaMsg)
    as [tag, tail39, _, htag_ne, htail39, hmsg_repack]
  simp only [BitVec.add_assoc]
  ir_steps; ir_branch_bv hbr_des
  · exfalso
    have hff : tag = 0xff#8 := by
      have h := congrArg BitVec.toNat (beq_iff_eq.mp hbr_des)
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
      exact BitVec.eq_of_toNat_eq (by have := tag.isLt; simp only [BitVec.toNat_ofNat]; omega)
    exact htag_ne hff
  · -- `B64`: relocate `MessageOwnCt1AckByte` to `0x370`, call `States::from_pb`, jump to `B65`
    let t0 := tail39.take 15
    let b15 := (tail39.drop 15).take 1
    let t1 := (tail39.drop 16).take 15
    let t2 := tail39.drop 31
    have ht0 : t0.length = 15 := by simp [t0, htail39]
    have hb15 : b15.length = 1 := by simp [b15, htail39]
    have ht1 : t1.length = 15 := by simp [t1, htail39]
    have ht2 : t2.length = 8 := by simp [t2, htail39]
    have htail_eq : tail39 = t0 ++ b15 ++ t1 ++ t2 := by
      dsimp only [t0, b15, t1, t2]
      have h1 : (tail39.drop 16).take 15 ++ tail39.drop 31 = tail39.drop 16 := by
        have := List.take_append_drop 15 (tail39.drop 16); simp only [List.drop_drop] at this; exact this
      have h2 : (tail39.drop 15).take 1 ++ tail39.drop 16 = tail39.drop 15 := by
        have := List.take_append_drop 1 (tail39.drop 15); simp only [List.drop_drop] at this; exact this
      rw [List.append_assoc, List.append_assoc, h1, h2, List.take_append_drop]
    let w10 := word128OfBytesLE (b15 ++ t1) 0
    let w14 := word128OfBytesLE (t0 ++ b15) 0
    let w22 := word64OfBytesLE t2 0
    have hw10 : leBytes128 w10 = b15 ++ t1 := by
      dsimp only [w10]; rw [leBytes128_word128OfBytesLE (by simp [hb15, ht1]), List.drop_zero,
        List.take_of_length_le (by simp [hb15, ht1])]
    have hw14 : leBytes128 w14 = t0 ++ b15 := by
      dsimp only [w14]; rw [leBytes128_word128OfBytesLE (by simp [ht0, hb15]), List.drop_zero,
        List.take_of_length_le (by simp [ht0, hb15])]
    have hw22 : leBytes64 w22 = t2 := by
      dsimp only [w22]; rw [leBytes64_word64OfBytesLE (by omega), List.drop_zero,
        List.take_of_length_le (by omega)]
    apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_64) rfl
    dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_64, List.reverse]
    ir_sep_apply (uninit_split_off (e.ab 0) 0x2c0 0xb0 0x420 (by decide))
    ir_sep_apply (uninit_split_off (e.ab 0) 0x370 0x8 0x418 (by decide))
    ir_sep_apply (uninit_split_off (e.ab 0) 0x378 0x1 0x417 (by decide))
    ir_sep_apply (uninit_split_off (e.ab 0) 0x379 0x10 0x407 (by decide))
    ir_sep_apply (uninit_split_off (e.ab 0) 0x389 0xf 0x3f8 (by decide))
    ir_sep_apply (uninit_split_off (e.ab 0) 0x398 0x8 0x3f0 (by decide))
    ir_sep_apply (uninit_split_off (e.ab 0) 0x3a0 0xf 0x3e1 (by decide))
    ir_sep_apply (uninit_split_off (e.ab 0) 0x3af 0x10 0x3d1 (by decide))
    have hsrc_split1 : ptsTo (e.ab 0 + 0x799#64) .full tail39 =
        (ptsTo (e.ab 0 + 0x799#64) .full t0 ∗
          ptsTo (e.ab 0 + 0x7a8#64) .full (leBytes128 w10) ∗
          ptsToU64 (e.ab 0 + 0x7b8#64) .full w22) := by
      rw [htail_eq, show t0 ++ b15 ++ t1 ++ t2 = t0 ++ ((b15 ++ t1) ++ t2) by simp [List.append_assoc],
        ptsTo_append (by simp [ht0, hb15, ht1, ht2]),
        ptsTo_append (by simp [hb15, ht1, ht2]),
        ht0, show (b15 ++ t1).length = 16 by simp [hb15, ht1], ← hw10, ← hw22]
      unfold ptsToU64; simp only [BitVec.add_assoc]; rfl
    have hsrc_split2 :
        (ptsTo (e.ab 0 + 0x799#64) .full t0 ∗ ptsTo (e.ab 0 + 0x7a8#64) .full (leBytes128 w10)) =
        (ptsTo (e.ab 0 + 0x799#64) .full (leBytes128 w14) ∗ ptsTo (e.ab 0 + 0x7a9#64) .full t1) := by
      rw [hw10, hw14, ptsTo_append (by simp [hb15, ht1]), ptsTo_append (by simp [ht0, hb15]), ht0, hb15]
      simp only [BitVec.add_assoc, sepConj_assoc]; rfl
    ir_sep_rw [hsrc_split1]; ir_steps
    ir_sep_rw [hsrc_split2]; ir_steps
    have hdrop1_w10 : List.drop 1 (leBytes128 w10) = t1 := by rw [hw10]; simp [hb15]
    have h3a0_reas :
        (ptsTo (e.ab 0 + 0x3a0#64) .full (leBytes128 w14) ∗ ptsTo (e.ab 0 + 0x3b0#64) .full t1) =
        (ptsTo (e.ab 0 + 0x3a0#64) .full t0 ∗ ptsTo (e.ab 0 + 0x3af#64) .full (leBytes128 w10)) := by
      rw [hw14, hw10, ptsTo_append (by simp [ht0, hb15]), ptsTo_append (by simp [hb15, ht1]), ht0, hb15]
      simp only [BitVec.add_assoc, sepConj_assoc]; rfl
    simp only [word128OfBytesLE_leBytes128, hdrop1_w10]
    ir_sep_rw [h3a0_reas]; ir_steps
    have htake15_w14 : List.take 15 (leBytes128 w14) = t0 := by rw [hw14]; simp [ht0]
    have ha_388 : e.ab 0 + BitVec.ofInt 64 704 + 0xc8#64 = e.ab 0 + 0x388#64 := by bv_solve
    have ha_379 : e.ab 0 + BitVec.ofInt 64 704 + 0xb9#64 = e.ab 0 + 0x379#64 := by bv_solve
    have ha_3af : e.ab 0 + BitVec.ofInt 64 704 + 0xef#64 = e.ab 0 + 0x3af#64 := by bv_solve
    simp only [word128OfBytesLE_leBytes128, htake15_w14, ha_388, ha_379, ha_3af]
    have htag_trunc : BitVec.truncate 8 (BitVec.zeroExtend 64 tag) = tag := by bv_solve
    have hmsg_pack :
        (ptsToU64 (e.ab 0 + 0x370#64) .full sckaMsg.epoch ∗
          ptsToU8 (e.ab 0 + 0x378#64) .full (BitVec.truncate 8 (BitVec.zeroExtend 64 tag)) ∗
          ptsTo (e.ab 0 + 0x379#64) .full t0 ∗
          ptsTo (e.ab 0 + 0x388#64) .full (leBytes128 w10) ∗
          ptsToU64 (e.ab 0 + 0x398#64) .full w22) ⊢
        MessageOwnCt1AckByte (e.ab 0 + 0x370#64) .full sckaMsg := by
      rw [htag_trunc]
      have hjoin :
          (ptsTo (e.ab 0 + 0x379#64) .full t0 ∗ ptsTo (e.ab 0 + 0x388#64) .full (leBytes128 w10) ∗
            ptsToU64 (e.ab 0 + 0x398#64) .full w22) =
          ptsTo ((e.ab 0 + 0x370#64) + 9#64) .full tail39 := by
        have ha1 : (e.ab 0 + 0x370#64) + 9#64 = e.ab 0 + 0x379#64 := by rw [BitVec.add_assoc]; rfl
        rw [ha1, htail_eq, show t0 ++ b15 ++ t1 ++ t2 = t0 ++ ((b15 ++ t1) ++ t2) by simp [List.append_assoc],
          ptsTo_append (by simp [ht0, hb15, ht1, ht2]),
          ptsTo_append (by simp [hb15, ht1, ht2]),
          ht0, show (b15 ++ t1).length = 16 by simp [hb15, ht1], ← hw10, ← hw22]
        unfold ptsToU64; simp only [BitVec.add_assoc]; rfl
      have ha378 : (e.ab 0 + 0x370#64) + 8#64 = e.ab 0 + 0x378#64 := by rw [BitVec.add_assoc]; rfl
      refine Entails.trans ?_ (hmsg_repack (e.ab 0 + 0x370#64) (e.ab0_off_bnd 0x370 0x30 (by decide)))
      refine sepConj_mono_right _ (Entails.trans ?_ (sepConj_mono_right _ (Entails.of_eq hjoin)))
      exact sepConj_mono_left _ (Entails.of_eq (congrArg (fun p => ptsToU8 p .full tag) ha378.symm))
    ir_sep_apply hmsg_pack
    -- Forget `0x3a0..0x3bf` and `0x790..0x7c0`, merge `0x3a0..0x1320` (`0xf80`) and split `0xb50` (`0x3a0`)
    ir_sep_apply (forget_ptsTo ht0 (p := e.ab 0 + 0x3a0#64))
    ir_sep_apply (forget_q128 (e.ab 0 + 0x3af#64) w10)
    ir_sep_apply (forget_u64 (e.ab 0 + 0x790#64) sckaMsg.epoch)
    ir_sep_apply (forget_ptsTo (show ([tag] : List (BitVec 8)).length = 1 from rfl) (p := e.ab 0 + 0x798#64))
    ir_sep_apply (forget_q128 (e.ab 0 + 0x799#64) w14)
    ir_sep_apply (forget_ptsTo ht1 (p := e.ab 0 + 0x7a9#64))
    ir_sep_apply (forget_u64 (e.ab 0 + 0x7b8#64) w22)
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x3af 0x10 0x3d1 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x3a0 0xf 0x3e1 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x7a9 0xf 0x8 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x799 0x10 0x17 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x798 0x1 0x27 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x8 0x28 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x30 0xb60 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x3a0 0x3f0 0xb90 (by decide))
    ir_sep_apply (uninit_split_off (e.ab 0) 0x3a0 0x7b0 0x7d0 (by decide))
    ir_sep_apply (uninit_split_off (e.ab 0) 0xb50 0x3a0 0x430 (by decide))
    ir_undef u1; ir_undef u2; ir_undef u3; ir_undef u4; ir_undef u5
    ir_call (show e.callees.hasCall 2 (abiCallSpecSret 7 0 (statesFromPbSpec F m.Heap m.Block (e.ab 0 + 0x1e0#64)
        (e.ab 0 + 0xb50#64) w.st.into_pb pa1 sa1 (d.statesFromPbPhys w.st.into_pb)
        (d.statesFromPbSlots w.st.into_pb) d.statesFromPbSN)) from ⟨_, _, _, _, _, rfl⟩)
    swap
    · exact ⟨rfl, rfl,
        e.ab0_off_bnd 0x1e0 0xe0 (by decide), e.ab0_off_al8 0x1e0 (by decide) (by decide),
        e.ab0_off_bnd 0xb50 0x3a0 (by decide), e.ab0_off_al8 0xb50 (by decide) (by decide),
        by omega, by omega⟩
    ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2, hsa2⟩
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x1e0 0xe0 0xb0 (by decide))
    ir_sep_apply (uninit_split_off (e.ab 0) 0xef0 0x400 0x30 (by decide))
    ir_sep_apply (uninit_split_off (e.ab 0) 0x12f0 0x10 0x20 (by decide))
    ir_sep_apply (uninit_split_off (e.ab 0) 0x1300 0x8 0x18 (by decide))
    rw [hfp]; dsimp only [StatesResultOwn]
    ir_open_inv (statesOwn_unpack_word0 m.Block (e.ab 0 + 0xb50#64) w.st)
      as [stW0, stBs, H_st, _, hstW0_ne, hstBs, hstRepack]
    have hsp := ptsTo_920_split (e.ab 0 + 0xb58#64) stBs hstBs
    simp only [BitVec.add_assoc] at hsp ⊢
    ir_sep_rw [hsp]
    ir_steps; ir_branch_bv hbr_fp
    · exfalso; exact hstW0_ne ((add1_beq_zero_iff stW0).mp hbr_fp)
    · simp only [word128OfBytesLE_leBytes128]
      -- Forget `0xb50..0xb70` and merge `0x3a0..0xb70` (`0x7d0`)
      ir_sep_apply (forget_u64 (e.ab 0 + 0xb50#64) stW0)
      ir_sep_apply (forget_q128 (e.ab 0 + 0xb58#64) (word128OfBytesLE (stBs.take 16) 0))
      ir_sep_apply (forget_u64 (e.ab 0 + 0xb68#64) (word64OfBytesLE ((stBs.drop 16).take 8) 0))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0xb58 0x10 0x8 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x8 0x18 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x3a0 0x7b0 0x20 (by decide))
      have hcase' :
          ((w.st.recv K sckaMsg).isPanic = true ∧
            e.statesPanicPhys w.st sckaMsg ≤ pa2 ∧ e.statesPanicSlots w.st sckaMsg ≤ sa2) ∨
          (∃ (rOut : V1Recv spqrPolyApi (spqrAuthApi F)) (ch1 : Chain) (secret1 : Nat → Bytes),
            w.st.recv K sckaMsg = .ok rOut ∧ mp.epoch ≠ 0#64 ∧
            chainFrom (spqrHkdfWith F) (w.ch?.map Chain.intoPb) w.vn? = .ok w.chE ∧
            (match rOut.key with | some es => w.chE.addEpoch (spqrHkdfWith F) es | none => .ok w.chE) = .ok ch1 ∧
            ChainOk F w.authKey w.dir secret1 w.sendCtr w.recvSet ch1 ∧ RecvSmallTight ch1 ∧
            (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index).isPanic = true ∧
            d.statesRecvPhys w.st sckaMsg +
              (d.chainFromPhys (w.ch?.map Chain.intoPb) w.vn? +
                ((match rOut.key with | some es => d.chainAddEpochPhys w.chE es | none => 0) +
                  e.rkPanicPhys ch1 (mp.epoch - 1#64) mp.index)) ≤ pa2 ∧
            d.statesRecvSlots w.st sckaMsg +
              (d.chainFromSlots (w.ch?.map Chain.intoPb) w.vn? +
                ((match rOut.key with | some es => d.chainAddEpochSlots w.chE es | none => 0) +
                  e.rkPanicSlots ch1 (mp.epoch - 1#64) mp.index)) ≤ sa2) := by
        rcases hcase with ⟨h1, h2, h3⟩ | ⟨rOut, ch1, sec1, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        · exact Or.inl ⟨h1, by omega, by omega⟩
        · exact Or.inr ⟨rOut, ch1, sec1, h1, h2, h3, h4, h5, h6, h7, Nat.le_trans h8 (by omega), Nat.le_trans h9 (by omega)⟩
      exact IRReaches.conseq (by sep_frame)
        (panic_v1_b65 e (R := ptsTo remPtr e.dqMsg mp.remaining ∗ R) hbok hstBs hstRepack hcase')

end PanicEnvHelpers

end LibsignalBinary.Proofs.Cli.LinkSpqrPanics2
