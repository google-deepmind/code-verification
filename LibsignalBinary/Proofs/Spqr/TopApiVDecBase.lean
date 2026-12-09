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
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Spqr.TopApiSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiJoin -- proof-setup: allow-public-import
public import GeneratedLean.VDec.SpqrTopRecvDecomp -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `spqr::recv` VDec Shared Infrastructure (`TopApiVDecBase`)

Callee environment (`topApiCallees` / `topApiCallees_ok`), `TopApiVDecEnv`, stack-alloca offset
bounds, persistent `.rodata`/log-filter extraction, and shared `IRReaches` exit/relocation helpers
for `GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecvIR` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiVDecBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  pers_dup
  sepConj_assoc sepConj_emp emp_sepConj sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Version Direction Epoch EpochSecret ChainParamsPB ChainEpochPB ChainPB Chain
  VersionNegotiationPB PqRatchetState V1State States Message
  spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith recv
)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrDecodeStateSym spqrStatesFromPbSym spqrStatesIntoPbSym
  spqrChainFromPbSym spqrChainIntoPbSym spqrChainAddEpochSym
  extMemcpySym extMaxLogLevelFilterSym SpqrByteVecOwn ChainOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainNewAtom chainFromAtom chainRecvKeyAtom
  dropChainAtom dropOptChainPbAtom dropSliceEpochPbAtom roDataAtomLoaded_ptsTo_bounds
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb (dropSliceEpochPbSpec dropOptChainPbSpec)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (V1StatePBOwn PqRatchetStatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (spqrDecodeStateSpec pqRatchetEncodeToVecSpec)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesOwn dropGlueSpec statesFromPbSpec statesIntoPbSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  spqrRecvAtom spqrRecvSpec statesRecvAtom spqrInitInnerAtom RecvResultOwn spqrInitInnerSpec
)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (
  SpqrMaxLogOffCtx pqRatchetEncodeToVecAtom dropGluePqRatchetStatePbAtom
)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (messageDeserializeCt1AckByteSpec)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (StatesWf)
open LibsignalBinary.Proofs.Spqr.StatesRecv (statesRecvCt1AckByteSpec)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (
  SpqrTopApiPlacement SpqrTopApiCodeCtx msgDeserializeAtom dropGluePbInnerStateAtom
  dropGlueStatesAtom chainFromPbSpec chainNewSpec chainFromSpec chainIntoPbCallSpec
  chainAddEpochSpec chainRecvKeySpec
)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (
  SpqrTopApiDeps recvStackNeed recvPhysNeed recvSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (RecvRelocFacts)
open LibsignalBinary.Generated.Spqr (cst16_offa0Atom cst16_offb0Atom)
open GeneratedLean.VDec.SpqrTopRecvDecomp (
  spqrTopRecvMachCFG spqrTopRecvHints spqrTopRecvIR
  spqrTopRecv_decompiled spqrTopRecv_all64 spqrTopRecv_noVen_at
)
open VDec.IR (CalleeEnv IRReaches AllocaId AllocaBaseOk Val allocasUninit)
open VDec.Lift (
  calleeEnvOfList calleeAbiEnv_ofList CalleeAbiEnv
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_abi_sret calleeEntryOk_data
  abiCallSpec abiCallSpecSret abiCallPostSret
)

/-! ## 1. Stack Budget, No-Refund Dealloc, & Live-Offset Veneer Lemma -/

/-- Max callee stack budget of `spqr::recv` (`recvStackNeed d - 0x1380`). -/
@[expose] def topApiMcs {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrTopApiDeps F K onExit pl ctx m) : Nat :=
  recvStackNeed d - 0x1380

theorem topApiMcs_pos {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrTopApiDeps F K onExit pl ctx m) :
    0 < topApiMcs d := by
  dsimp only [topApiMcs, recvStackNeed]
  rw [Nat.add_sub_cancel_left]
  exact Nat.lt_of_lt_of_le (by decide : 0 < 16) (Nat.le_max_left 16 _)

theorem topApi_stackNeed_eq {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrTopApiDeps F K onExit pl ctx m) :
    recvStackNeed d = spqrTopRecvHints.layout.frameSize + topApiMcs d := by
  dsimp only [topApiMcs, recvStackNeed, spqrTopRecvHints]; omega

/-- All 45 live call-site offsets in `spqrRecvAtom` (covered by `SpqrTopApiPlacement`). -/
@[expose] def topApiLiveCallOffs : List Nat :=
  [0x144, 0x194, 0x208, 0x2a4, 0x2e0, 0x324, 0x360, 0x36c, 0x3bc, 0x3d4, 0x3ec, 0x400, 0x414,
   0x518, 0x52c, 0x594, 0x618, 0x66c, 0x6a8, 0x6d0, 0x700, 0x748, 0x7bc, 0x7d4, 0x804, 0x80c,
   0x83c, 0x8a8, 0x924, 0x950, 0x9a8, 0x9e0, 0x9ec, 0xa08, 0xa2c, 0xa4c, 0xa64, 0xa78, 0xa84,
   0xb08, 0xb48, 0xb50, 0xb68, 0xb7c]

theorem topApi_noVen_live {pl : LinkPlacement} (hpl : SpqrTopApiPlacement pl) :
    ∀ off ∈ topApiLiveCallOffs, pl.veneerAt spqrRecvAtom.id off = none := by
  intro off hoff
  dsimp only [topApiLiveCallOffs] at hoff
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hpl.ven_0x144
  · exact hpl.ven_0x194
  · exact hpl.ven_0x208
  · exact hpl.ven_0x2a4
  · exact hpl.ven_0x2e0
  · exact hpl.ven_0x324
  · exact hpl.ven_0x360
  · exact hpl.ven_0x36c
  · exact hpl.ven_0x3bc
  · exact hpl.ven_0x3d4
  · exact hpl.ven_0x3ec
  · exact hpl.ven_0x400
  · exact hpl.ven_0x414
  · exact hpl.ven_0x518
  · exact hpl.ven_0x52c
  · exact hpl.ven_0x594
  · exact hpl.ven_0x618
  · exact hpl.ven_0x66c
  · exact hpl.ven_0x6a8
  · exact hpl.ven_0x6d0
  · exact hpl.ven_0x700
  · exact hpl.ven_0x748
  · exact hpl.ven_0x7bc
  · exact hpl.ven_0x7d4
  · exact hpl.ven_0x804
  · exact hpl.ven_0x80c
  · exact hpl.ven_0x83c
  · exact hpl.ven_0x8a8
  · exact hpl.ven_0x924
  · exact hpl.ven_0x950
  · exact hpl.ven_0x9a8
  · exact hpl.ven_0x9e0
  · exact hpl.ven_0x9ec
  · exact hpl.ven_0xa08
  · exact hpl.ven_0xa2c
  · exact hpl.ven_0xa4c
  · exact hpl.ven_0xa64
  · exact hpl.ven_0xa78
  · exact hpl.ven_0xa84
  · exact hpl.ven_0xb08
  · exact hpl.ven_0xb48
  · exact hpl.ven_0xb50
  · exact hpl.ven_0xb68
  · exact hpl.ven_0xb7c

/-! ## 2. VDec Callee Environment (`topApiCallees` & `topApiCallees_ok`) -/

/-- `CalleeEnv` binding all 32 `spqrTopRecvMachCFG.symSigs` entries (21 live callees + 11
dead/data entries). -/
@[expose] def topApiCallees (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    {ctx : SepProp} (m : MallocngIface onExit pl)
    (d : SpqrTopApiDeps F K onExit pl ctx m) : CalleeEnv :=
  calleeEnvOfList pl spqrTopRecvMachCFG.symSigs [
    -- 0: ___rust_dealloc (3, 0)
    fun s => ∃ (ptr : BitVec 64) (req pa sa : Nat),
      s = abiCallSpec 3 0 (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa d.deallocSN),
    -- 1: decode_state (sret 1, 0)
    fun s => ∃ (vecPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat),
      s = abiCallSpecSret 1 0
        (spqrDecodeStateSpec m.Heap m.Block vecPtr sretPtr dq bs pa sa
          (d.decodePhys bs) (d.decodeSlots bs) d.decodeSN),
    -- 2: States::from_pb (sret 7, 0)
    fun s => ∃ (pbPtr sretPtr : BitVec 64) (pb : V1State) (pa sa : Nat),
      s = abiCallSpecSret 7 0
        (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb pa sa
          (d.statesFromPbPhys pb) (d.statesFromPbSlots pb) d.statesFromPbSN),
    -- 3: States::into_pb (sret 1, 0)
    fun s => ∃ (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F)) (pa sa : Nat),
      s = abiCallSpecSret 1 0
        (statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st pa sa
          (d.statesIntoPbPhys st) (d.statesIntoPbSlots st) d.statesIntoPbSN),
    -- 4: Chain::from_pb (sret 1, 0)
    fun s => ∃ (pbPtr sretPtr : BitVec 64) (pb : ChainPB) (pa sa : Nat),
      s = abiCallSpecSret 1 0
        (chainFromPbSpec m.Heap m.Block pbPtr sretPtr pb pa sa
          (d.chainFromPbPhys pb) (d.chainFromPbSlots pb) d.chainFromPbSN),
    -- 5: Chain::into_pb (sret 1, 0)
    fun s => ∃ (selfPtr sretPtr : BitVec 64) (ch : Chain) (pa sa : Nat),
      s = abiCallSpecSret 1 0
        (chainIntoPbCallSpec m.Heap m.Block selfPtr sretPtr ch pa sa
          (d.chainIntoPbPhys ch) (d.chainIntoPbSlots ch) d.chainIntoPbSN),
    -- 6: Chain::add_epoch (2, 1)
    fun s => ∃ (selfPtr esPtr : BitVec 64) (ch ch' : Chain) (es : EpochSecret) (pa sa : Nat),
      s = abiCallSpec 2 1
        (chainAddEpochSpec F m.Heap m.Block selfPtr esPtr ch ch' es pa sa
          (d.chainAddEpochPhys ch es) (d.chainAddEpochSlots ch es) d.chainAddEpochSN),
    -- 7: format_inner (dead)
    fun _ => False,
    -- 8: memcpy (3, 1)
    fun s => ∃ (dq : Dfrac) (src : List (BitVec 8)),
      s = abiCallSpec 3 1 (memcpyUninitSpec dq src),
    -- 9: drop_glue<Option<proto::Chain>> (1, 0)
    fun s => ∃ (ptr : BitVec 64) (opt : Option ChainPB) (pa sa : Nat),
      s = abiCallSpec 1 0 (dropOptChainPbSpec m.Heap m.Block ptr opt pa sa d.deallocSN),
    -- 10: drop_glue<Option<v1_state::InnerState>> (1, 0)
    fun s => ∃ (ptr : BitVec 64) (pb : V1State) (pa sa : Nat),
      s = abiCallSpec 1 0
        (dropGlueSpec m.Heap ptr 0xe0 (V1StatePBOwn m.Block ptr .full pb) pa sa d.dropPbInnerSN),
    -- 11: drop_glue<Chain> (1, 0)
    fun s => ∃ (ptr : BitVec 64) (ch : Chain) (pa sa : Nat),
      s = abiCallSpec 1 0
        (dropGlueSpec m.Heap ptr 88 (ChainOwn m.Block ptr .full ch) pa sa d.dropChainSN),
    -- 12: drop_glue<PqRatchetState> (1, 0)
    fun s => ∃ (ptr : BitVec 64) (st : PqRatchetState) (pa sa : Nat),
      s = abiCallSpec 1 0
        (dropGlueSpec m.Heap ptr 0x160 (PqRatchetStatePBOwn m.Block ptr .full st) pa sa d.dropPqSN),
    -- 13: drop_glue<States> (1, 0)
    fun s => ∃ (ptr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F)) (pa sa : Nat),
      s = abiCallSpec 1 0
        (dropGlueSpec m.Heap ptr 0x3a0 (StatesOwn m.Block ptr .full st) pa sa d.dropStatesSN),
    -- 14: drop_glue<[Epoch]> (2, 0)
    fun s => ∃ (basePtr : BitVec 64) (es : List ChainEpochPB) (pa sa : Nat),
      s = abiCallSpec 2 0 (dropSliceEpochPbSpec m.Heap m.Block basePtr es pa sa d.deallocSN),
    -- 15: log_impl (dead)
    fun _ => False,
    -- 16: chain_from (3, 0)
    fun s => ∃ (sretPtr optChainPtr optVnPtr : BitVec 64) (dqVn : Dfrac)
        (optChain : Option ChainPB) (optVn : Option VersionNegotiationPB) (pa sa : Nat),
      s = abiCallSpec 3 0
        (chainFromSpec F m.Heap m.Block sretPtr optChainPtr optVnPtr dqVn optChain optVn pa sa
          (d.chainFromPhys optChain optVn) (d.chainFromSlots optChain optVn) d.chainFromSN),
    -- 17: init_inner (5, 0)
    fun s => ∃ (outPtr akPtr : BitVec 64) (dqKey : Dfrac) (v : Version) (dir : Direction)
        (ak : List (BitVec 8)) (pa sa : Nat),
      (ak.length ≤ MAX_MALLOC_REQ ∨ pa ≤ MAX_MALLOC_REQ) ∧
      s = abiCallSpec 5 0
        (spqrInitInnerSpec F K m.Heap m.Block outPtr akPtr dqKey v dir ak emp emp pa sa
          (d.initInnerPhys v dir ak) (d.initInnerSlots v dir ak) d.initInnerSN),
    -- 18: States::recv (3, 0)
    fun s => ∃ (outPtr selfPtr msgPtr : BitVec 64) (dqMsg : Dfrac)
        (st : States spqrPolyApi (spqrAuthApi F)) (msg : Message spqrPolyApi) (pa sa : Nat),
      StatesWf st ∧
      s = abiCallSpec 3 0
        (statesRecvCt1AckByteSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg st msg emp emp
          pa sa (d.statesRecvPhys st msg) (d.statesRecvSlots st msg) d.statesRecvSN),
    -- 19: Message::deserialize (4, 2)
    fun s => ∃ (outPtr remPtr : BitVec 64) (dqRem : Dfrac)
        (ep : Epoch) (rem : List (BitVec 8)) (pa sa : Nat),
      s = abiCallSpec 4 2
        (messageDeserializeCt1AckByteSpec m.Heap outPtr remPtr dqRem ep rem pa sa
          (d.msgDeserPhys ep rem) (d.msgDeserSlots ep rem) d.msgDeserSN),
    -- 20: Chain::new (6, 1)
    fun s => ∃ (sretPtr akPtr : BitVec 64) (dqAk : Dfrac) (ak : List (BitVec 8))
        (dir : Direction) (cp : ChainParamsPB) (pa sa : Nat),
      s = abiCallSpec 6 1
        (chainNewSpec F m.Heap m.Block sretPtr akPtr dqAk ak dir cp pa sa
          (d.chainNewPhys ak dir cp) (d.chainNewSlots ak dir cp) d.chainNewSN),
    -- 21: Chain::recv_key (4, 0)
    fun s => ∃ (sretPtr selfPtr : BitVec 64) (ch : Chain) (ep : Epoch) (idx : BitVec 32)
        (pa sa : Nat),
      s = abiCallSpec 4 0
        (chainRecvKeySpec F m.Heap m.Block sretPtr selfPtr ch ep idx pa sa
          (d.chainRecvKeyPhys ch ep idx) (d.chainRecvKeySlots ch ep idx) d.chainRecvKeySN),
    -- 22: encode_to_vec (2, 0)
    fun s => ∃ (outVecPtr selfPtr : BitVec 64) (dq : Dfrac) (st : PqRatchetState) (pa sa : Nat),
      s = abiCallSpec 2 0
        (pqRatchetEncodeToVecSpec m.Heap m.Block outVecPtr selfPtr dq st pa sa
          (d.encPhys st) (d.encSlots st) d.encSN),
    -- 23..31: .rodata / data symbols
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False
  ]

theorem topApiCallees_ok (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (hpl : SpqrTopApiPlacement pl) :
    CalleeAbiEnv onExit spqrRecvAtom pl ctx (topApiMcs d)
      spqrTopRecvMachCFG.symSigs (topApiCallees F K pl m d) spqrTopRecvMachCFG.sretSyms := by
  have hlive := topApi_noVen_live hpl
  have hmcs : ∀ x : Nat,
      (x ≤ 16 ∨ x ≤ d.deallocSN ∨ x ≤ 80 + d.deallocSN ∨ x ≤ d.decodeSN ∨ x ≤ d.encSN ∨
        x ≤ d.initInnerSN ∨ x ≤ d.msgDeserSN ∨ x ≤ d.statesFromPbSN ∨ x ≤ d.statesRecvSN ∨
        x ≤ d.statesIntoPbSN ∨ x ≤ d.chainFromPbSN ∨ x ≤ d.chainNewSN ∨ x ≤ d.chainFromSN ∨
        x ≤ d.chainIntoPbSN ∨ x ≤ d.chainAddEpochSN ∨ x ≤ d.chainRecvKeySN ∨
        x ≤ d.dropChainSN ∨ x ≤ d.dropPbInnerSN ∨ x ≤ d.dropStatesSN ∨ x ≤ d.dropPqSN) →
      x ≤ topApiMcs d := by
    intro x hx
    dsimp only [topApiMcs, recvStackNeed]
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
  | 0 =>
    cases hget
    exact calleeEntryOk_abi (symId := 0) (symName := rustDeallocSym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨ptr, req, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [freeBlockBudgetSpec]), d.dealloc_ok ptr req pa sa⟩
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
  | 3 =>
    cases hget
    exact calleeEntryOk_abi_sret (symId := 3) (symName := spqrStatesIntoPbSym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨sfp, sp, st, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [statesIntoPbSpec]), d.states_into_pb_ok sfp sp st pa sa⟩
  | 4 =>
    cases hget
    exact calleeEntryOk_abi_sret (symId := 4) (symName := spqrChainFromPbSym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨pbp, sp, pb, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [chainFromPbSpec]), d.chain_from_pb_ok pbp sp pb pa sa⟩
  | 5 =>
    cases hget
    exact calleeEntryOk_abi_sret (symId := 5) (symName := spqrChainIntoPbSym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨sfp, sp, ch, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [chainIntoPbCallSpec]), d.chain_into_pb_ok sfp sp ch pa sa⟩
  | 6 =>
    cases hget
    exact calleeEntryOk_abi (symId := 6) (symName := spqrChainAddEpochSym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨sfp, ep, ch, ch', es, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [chainAddEpochSpec]), d.chain_add_epoch_ok sfp ep ch ch' es pa sa⟩
  | 7 => cases hget; exact calleeEntryOk_data
  | 8 =>
    cases hget
    exact calleeEntryOk_abi (symId := 8) (symName := extMemcpySym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨dq, src, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [memcpyUninitSpec]), d.memcpy_ok dq src⟩
  | 9 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 9) (calleeId := dropOptChainPbAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨ptr, opt, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [dropOptChainPbSpec]), d.drop_opt_chain_pb_ok ptr opt pa sa⟩
  | 10 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 10) (calleeId := dropGluePbInnerStateAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨ptr, pb, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [dropGlueSpec]), d.drop_pb_inner_ok ptr pb pa sa⟩
  | 11 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 11) (calleeId := dropChainAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨ptr, ch, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [dropGlueSpec]), d.drop_chain_ok ptr ch pa sa⟩
  | 12 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 12) (calleeId := dropGluePqRatchetStatePbAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨ptr, st, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [dropGlueSpec]), d.drop_pq_state_ok ptr st pa sa⟩
  | 13 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 13) (calleeId := dropGlueStatesAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨ptr, st, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [dropGlueSpec]), d.drop_states_ok ptr st pa sa⟩
  | 14 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 14) (calleeId := dropSliceEpochPbAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨bp, es, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [dropSliceEpochPbSpec]), d.drop_slice_epoch_pb_ok bp es pa sa⟩
  | 15 => cases hget; exact calleeEntryOk_data
  | 16 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 16) (calleeId := chainFromAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨sp, ocp, ovp, dqv, oc, ov, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [chainFromSpec]), d.chain_from_ok sp ocp ovp dqv oc ov pa sa⟩
  | 17 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 17) (calleeId := spqrInitInnerAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨op, akp, dqk, v, dir, ak, pa, sa, hlen, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [spqrInitInnerSpec]), d.init_inner_ok op akp dqk v dir ak pa sa hlen⟩
  | 18 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 18) (calleeId := statesRecvAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨op, sfp, mp, dqm, st, msg, pa, sa, hwf, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [statesRecvCt1AckByteSpec]), d.states_recv_ok op sfp mp dqm st msg pa sa hwf⟩
  | 19 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 19) (calleeId := msgDeserializeAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨op, rp, dqr, ep, rem, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [messageDeserializeCt1AckByteSpec]), d.msg_deserialize_ok op rp dqr ep rem pa sa⟩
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
      fun _ ⟨sp, sfp, ch, ep, idx, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [chainRecvKeySpec]), d.chain_recv_key_ok sp sfp ch ep idx pa sa⟩
  | 22 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 22) (calleeId := pqRatchetEncodeToVecAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨ovp, sfp, dq, st, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [pqRatchetEncodeToVecSpec]), d.encode_to_vec_ok ovp sfp dq st pa sa⟩
  | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => cases hget; exact calleeEntryOk_data
  | _ + 32 => cases hget

/-! ## 3. Shared VDec Environment, Frame Postcondition, & Alloca Helpers -/

/-- Ambient proof context for `spqrTopRecvIR` (`spqr::recv`). -/
structure TopApiVDecEnv (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl)
    (d : SpqrTopApiDeps F K onExit pl ctx m) where
  ab : AllocaId → BitVec 64
  hab : AllocaBaseOk spqrTopRecvIR.allocas ab
  stateVecPtr : BitVec 64
  msgVecPtr : BitVec 64
  sretPtr : BitVec 64
  dqSt : Dfrac
  dqMsg : Dfrac
  stateBs : List (BitVec 8)
  msgBs : List (BitVec 8)
  extraPre : SepProp
  physAvail : Nat
  slotsAvail : Nat
  hpl : SpqrTopApiPlacement pl
  hcode : ctx ⊢ SpqrTopApiCodeCtx pl
  hlog : ctx ⊢ SpqrMaxLogOffCtx pl
  hst_nz : stateVecPtr ≠ 0#64
  hst_al : stateVecPtr.toNat % 8 = 0
  hst_bnd : stateVecPtr.toNat + 24 ≤ 2 ^ 64
  hmsg_nz : msgVecPtr ≠ 0#64
  hmsg_al : msgVecPtr.toNat % 8 = 0
  hmsg_bnd : msgVecPtr.toNat + 24 ≤ 2 ^ 64
  hsret_nz : sretPtr ≠ 0#64
  hsret_al : sretPtr.toNat % 8 = 0
  hsret_bnd : sretPtr.toNat + 0x30 ≤ 2 ^ 64
  hstate_lt32 : stateBs.length < 2 ^ 32
  hmsg_lt61 : msgBs.length < 2 ^ 61
  hno_panic : !(recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs).isPanic
  hphys : recvPhysNeed d stateBs msgBs ≤ physAvail
  hslots : recvSlotsNeed d stateBs msgBs ≤ slotsAvail
  hmax : physAvail ≤ MAX_MALLOC_REQ
  hrel : RecvRelocFacts F m.Block

section EnvHelpers

variable {F : ShaCompress} {K : MlKem}
  {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {m : MallocngIface onExit pl}
  {d : SpqrTopApiDeps F K onExit pl ctx m}

/-- Shorthand for the single 4896-byte stack alloca base `e.ab 0`. -/
abbrev TopApiVDecEnv.ab0 (e : TopApiVDecEnv F K m d) : BitVec 64 := e.ab 0

theorem topApiCallees_symAddr_23 :
    (topApiCallees F K pl m d).symAddr 23 = pl.atomAddr cst16_offa0Atom.id := by
  simp [topApiCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, spqrTopRecvMachCFG,
    AtomSep.ObjLink.LinkPlacement.targetBase, cst16_offa0Atom]

theorem topApiCallees_symAddr_24 :
    (topApiCallees F K pl m d).symAddr 24 = pl.atomAddr cst16_offb0Atom.id := by
  simp [topApiCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, spqrTopRecvMachCFG,
    AtomSep.ObjLink.LinkPlacement.targetBase, cst16_offb0Atom]

theorem topApiCallees_symAddr_27 :
    (topApiCallees F K pl m d).symAddr 27 = pl.symAddr extMaxLogLevelFilterSym := rfl

/-- Target `spqrRecvSpec` instantiated with `e`. -/
@[expose] def TopApiVDecEnv.spec (e : TopApiVDecEnv F K m d) : AbiSpec :=
  spqrRecvSpec F K m.Heap m.Block e.stateVecPtr e.msgVecPtr e.sretPtr e.dqSt e.dqMsg
    e.stateBs e.msgBs e.extraPre e.extraPre e.physAvail e.slotsAvail
    (recvPhysNeed d e.stateBs e.msgBs) (recvSlotsNeed d e.stateBs e.msgBs) (recvStackNeed d)

/-- `tailPost` for `spqrTopRecvIR`. -/
@[expose] def TopApiVDecEnv.tailPost (e : TopApiVDecEnv F K m d) : List Val → SepProp :=
  abiCallPostSret e.spec [.i64 e.sretPtr, .i64 e.stateVecPtr, .i64 e.msgVecPtr] 0

/-- `retPost` for `spqrTopRecvIR` (`tailPost ∗ ptsToUninit (e.ab 0) 4896 ∗ emp`). -/
@[expose] def TopApiVDecEnv.retPost (e : TopApiVDecEnv F K m d) : List Val → SepProp :=
  fun rv => e.tailPost rv ∗ allocasUninit e.ab spqrTopRecvIR.allocas 0

/-- Persistent + framed caller state carried across all blocks of `spqr::recv`. -/
@[expose] def TopApiVDecEnv.frame (e : TopApiVDecEnv F K m d) : SepProp :=
  ctx ∗
  SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
  SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
  e.extraPre

/-- `IRReaches` shorthand pinned to `spqrTopRecvIR`, `topApiCallees`, and `e`. -/
abbrev TopApiReaches (e : TopApiVDecEnv F K m d)
    (b : Nat) (args : List Val) (P : SepProp) : Prop :=
  IRReaches spqrTopRecvIR (topApiCallees F K pl m d) e.ab e.retPost b args P e.tailPost

theorem TopApiVDecEnv.ab0_ok (e : TopApiVDecEnv F K m d) :
    e.ab0 ≠ 0#64 ∧ e.ab0.toNat % 8 = 0 ∧ e.ab0.toNat + 4896 ≤ Arm64.USER_VA_LIMIT :=
  e.hab 0 4896 rfl

theorem TopApiVDecEnv.ab0_bnd (e : TopApiVDecEnv F K m d) :
    e.ab0.toNat + 4896 ≤ 2 ^ 64 := by
  have h := e.ab0_ok.2.2; dsimp only [Arm64.USER_VA_LIMIT] at h; omega

theorem TopApiVDecEnv.ab0_off_nz (e : TopApiVDecEnv F K m d) (off : Nat) (h : off ≤ 4896) :
    e.ab0 + BitVec.ofNat 64 off ≠ 0#64 := by
  have ⟨hnz, _, hb⟩ := e.ab0_ok; dsimp only [Arm64.USER_VA_LIMIT] at hb
  intro heq
  have h0 : (e.ab0 + BitVec.ofNat 64 off).toNat = 0 := by rw [heq]; rfl
  have hnz' : 0 < e.ab0.toNat := Nat.pos_of_ne_zero fun hz =>
    hnz (BitVec.eq_of_toNat_eq (by simpa using hz))
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h0
  omega

theorem TopApiVDecEnv.ab0_off_al8 (e : TopApiVDecEnv F K m d) (off : Nat)
    (hal : off % 8 = 0) (h : off ≤ 4896) :
    (e.ab0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have ⟨_, ha, hb⟩ := e.ab0_ok; dsimp only [Arm64.USER_VA_LIMIT] at hb
  have h1 : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat]; omega
  have hsum : (e.ab0 + BitVec.ofNat 64 off).toNat = e.ab0.toNat + off := by
    rw [BitVec.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  rw [hsum]; omega

theorem TopApiVDecEnv.ab0_off_bnd (e : TopApiVDecEnv F K m d) (off sz : Nat)
    (h : off + sz ≤ 4896) :
    (e.ab0 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have ⟨_, _, hb⟩ := e.ab0_ok; dsimp only [Arm64.USER_VA_LIMIT] at hb
  have h1 : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat]; omega
  have hsum : (e.ab0 + BitVec.ofNat 64 off).toNat = e.ab0.toNat + off := by
    rw [BitVec.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  rw [hsum]; omega

theorem TopApiVDecEnv.ctx_ro_a0 [SepPersistent ctx] (e : TopApiVDecEnv F K m d) :
    ctx ⊢ ctx ∗ ptsTo (pl.atomAddr cst16_offa0Atom.id) .discarded cst16_offa0Atom.bytes := by
  have hro : ctx ⊢ RODataAtomLoaded cst16_offa0Atom pl :=
    Entails.trans e.hcode (Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.sepConj_elim_left _ _))
  have hpts : RODataAtomLoaded cst16_offa0Atom pl ⊢
      ptsTo (pl.atomAddr cst16_offa0Atom.id) .discarded cst16_offa0Atom.bytes :=
    Entails.trans roDataAtomLoaded_ptsTo_bounds (AtomSep.sepConj_elim_right _ _)
  exact Entails.trans (by rw [← pers_dup ctx]; exact Entails.rfl)
    (sepConj_mono_right ctx (Entails.trans hro hpts))

theorem TopApiVDecEnv.ctx_ro_b0 [SepPersistent ctx] (e : TopApiVDecEnv F K m d) :
    ctx ⊢ ctx ∗ ptsTo (pl.atomAddr cst16_offb0Atom.id) .discarded cst16_offb0Atom.bytes := by
  have hro : ctx ⊢ RODataAtomLoaded cst16_offb0Atom pl :=
    Entails.trans e.hcode (Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.sepConj_elim_right _ _))
  have hpts : RODataAtomLoaded cst16_offb0Atom pl ⊢
      ptsTo (pl.atomAddr cst16_offb0Atom.id) .discarded cst16_offb0Atom.bytes :=
    Entails.trans roDataAtomLoaded_ptsTo_bounds (AtomSep.sepConj_elim_right _ _)
  exact Entails.trans (by rw [← pers_dup ctx]; exact Entails.rfl)
    (sepConj_mono_right ctx (Entails.trans hro hpts))

theorem TopApiVDecEnv.ctx_max_log_off [SepPersistent ctx] (e : TopApiVDecEnv F K m d) :
    ctx ⊢ ctx ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) .discarded 0#64 :=
  Entails.trans (by rw [← pers_dup ctx]; exact Entails.rfl) (sepConj_mono_right ctx e.hlog)

theorem TopApiVDecEnv.frame_ro_a0 [SepPersistent ctx] (e : TopApiVDecEnv F K m d) :
    e.frame ⊢ e.frame ∗ ptsTo (pl.atomAddr cst16_offa0Atom.id) .discarded cst16_offa0Atom.bytes := by
  unfold TopApiVDecEnv.frame
  refine Entails.trans (sepConj_mono_left _ e.ctx_ro_a0) ?_
  sep_perm

theorem TopApiVDecEnv.frame_ro_b0 [SepPersistent ctx] (e : TopApiVDecEnv F K m d) :
    e.frame ⊢ e.frame ∗ ptsTo (pl.atomAddr cst16_offb0Atom.id) .discarded cst16_offb0Atom.bytes := by
  unfold TopApiVDecEnv.frame
  refine Entails.trans (sepConj_mono_left _ e.ctx_ro_b0) ?_
  sep_perm

theorem TopApiVDecEnv.frame_max_log_off [SepPersistent ctx] (e : TopApiVDecEnv F K m d) :
    e.frame ⊢ e.frame ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) .discarded 0#64 := by
  unfold TopApiVDecEnv.frame
  refine Entails.trans (sepConj_mono_left _ e.ctx_max_log_off) ?_
  sep_perm

/-- Address-folding helper: `(p + a) + b = p + (a + b)`. -/
theorem bv64_add_fold (p a b : BitVec 64) : (p + a) + b = p + (a + b) :=
  BitVec.add_assoc p a b

/-- Split a `ptsToUninit p (n1 + n2)` into `ptsToUninit p n1 ∗ ptsToUninit (p + n1) n2`. -/
theorem uninit_split (p : BitVec 64) (n1 n2 : Nat) (h : n1 + n2 ≤ 2 ^ 64) :
    ptsToUninit p (n1 + n2) ⊢ ptsToUninit p n1 ∗ ptsToUninit (p + BitVec.ofNat 64 n1) n2 := by
  rw [ptsToUninit_add h]; exact Entails.rfl

/-- Merge `ptsToUninit p n1 ∗ ptsToUninit (p + n1) n2` into `ptsToUninit p (n1 + n2)`. -/
theorem uninit_merge (p : BitVec 64) (n1 n2 : Nat) (h : n1 + n2 ≤ 2 ^ 64) :
    (ptsToUninit p n1 ∗ ptsToUninit (p + BitVec.ofNat 64 n1) n2) ⊢ ptsToUninit p (n1 + n2) := by
  rw [ptsToUninit_add h]; exact Entails.rfl

/-- Re-index a `ptsToUninit (base + a) n` when `a + n1 = b`. -/
theorem uninit_split_off (base : BitVec 64) (a n1 n2 : Nat) (h : n1 + n2 ≤ 2 ^ 64) :
    ptsToUninit (base + BitVec.ofNat 64 a) (n1 + n2) ⊢
      ptsToUninit (base + BitVec.ofNat 64 a) n1 ∗
      ptsToUninit (base + BitVec.ofNat 64 (a + n1)) n2 := by
  have heq : (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 n1 = base + BitVec.ofNat 64 (a + n1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [← heq]
  exact uninit_split (base + BitVec.ofNat 64 a) n1 n2 h

theorem uninit_merge_off (base : BitVec 64) (a n1 n2 : Nat) (h : n1 + n2 ≤ 2 ^ 64) :
    (ptsToUninit (base + BitVec.ofNat 64 a) n1 ∗
      ptsToUninit (base + BitVec.ofNat 64 (a + n1)) n2) ⊢
    ptsToUninit (base + BitVec.ofNat 64 a) (n1 + n2) := by
  have heq : (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 n1 = base + BitVec.ofNat 64 (a + n1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [← heq]
  exact uninit_merge (base + BitVec.ofNat 64 a) n1 n2 h

/-- Finish at block `B51` (`.ret []`) once `RecvResultOwn`, reclaimed `ptsToUninit e.ab0 4896`,
`m.Heap pa' sa'`, and `e.frame` are assembled. -/
theorem exit_b51 (e : TopApiVDecEnv F K m d) {pa' sa' : Nat}
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa')
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa') :
    TopApiReaches e 51 []
      (e.frame ∗ ptsToUninit e.ab0 4896 ∗
        RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        m.Heap pa' sa') := by
  ir_enter
  dsimp only [TopApiVDecEnv.retPost, TopApiVDecEnv.tailPost, TopApiVDecEnv.spec,
    TopApiVDecEnv.frame, abiCallPostSret, spqrRecvSpec,
    spqrTopRecvIR, allocasUninit]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pa'))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ sa'))
  have hp : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa' ∧
      e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa' := ⟨hpa, hsa⟩
  sep_frame

end EnvHelpers

end LibsignalBinary.Proofs.Spqr.TopApiVDecBase
