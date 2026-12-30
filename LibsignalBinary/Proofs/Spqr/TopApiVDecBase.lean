/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import ProofLib.Core.V5.MidProg.Rules
public import ProofLib.Arm64.V4.Arm64Abi
public import ProofLib.Arm64.V4.Arm64AtomBridge
public import ProofLib.Arm64.V4.Arm64ErasedBridges
public import ProofLib.Arm64.V5.Arm64Bridge
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Spqr.TopApiSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiJoin -- proof-setup: allow-public-import
public import GeneratedLean.VDec.SpqrV5TopRecvDecomp -- proof-setup: allow-public-import
import ProofLib.Arm64.V5

/-!
# SPQR v1.6.0 `spqr::recv` ProofLib V5 Shared Infrastructure (`TopApiVDecBase`)

Callee environment (`topApiExt` / `topApiExtSound`), `MidProg` linking (`topApiProg` /
`topApiProgLinked`), `TopApiVDecEnv`, stack-alloca offset bounds (`TopApiAbOk`), persistent
`.rodata`/log-filter extraction, and shared `TopApiReaches` exit/uninit helpers for
`GeneratedLean.VDec.SpqrV5TopRecvDecomp.spqrTopRecv_l2` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiVDecBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  MachineRegs AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  pers_dup
  sepConj_assoc sepConj_emp emp_sepConj sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.ABI.V2 (CallSig FnSpecAt)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open ProofLib.V4 (
  Val Ty W BlockId AllocaId SymId CallConvId CallConv CallConvTable V4Fn V4CallSpec
)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx Arm64AtomHints Arm64AtomCalleeDesc FrameChunk
  FrameChunksAbLayout FrameChunksAbLayoutMin AtomLiveVeneersLoaded
  Arm64AbiLowerSoundTermNoTpidrWith Arm64AbiLowerSoundTermNoTpidrWithMin
  arm64V4Arch allocaRes callConvToCallSig? readCallConvArgs readCallConvRets
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_minSp_liveVeneers
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg MidBlockCtx)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  fnSpecAt_of_abiCallOk_seam mkV4SretSpec
)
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
open GeneratedLean.VDec.SpqrV5TopRecvDecomp (
  spqrTopRecv_cc spqrTopRecv_ccTable spqrTopRecv_hints spqrTopRecv_l1 spqrTopRecv_l2
  spqrTopRecv_atom_ok
)

/-! ## 1. Entry Symbol, Stack Budget, Alloca Invariant, & Live Veneers -/

/-- `MidProg` entry symbol for `spqr::recv` (`spqrTopRecv_l2`), disjoint from callees `0..23`. -/
@[expose] def topApiEntrySym : SymId := 100

/-- Stack-alloca base invariant for `spqr::recv`'s single 4896-byte local slot (`ab 0`). -/
@[expose] def TopApiAbOk (ab : AllocaId → BitVec 64) : Prop :=
  ab 0 ≠ 0#64 ∧ (ab 0).toNat % 16 = 0 ∧ (ab 0).toNat + 4896 < 2 ^ 64

/-- `MidProg` registering `spqrTopRecv_l2` at `topApiEntrySym` (`cc 0`). -/
@[expose] def topApiProg : MidProg :=
  MidProg.empty.add topApiEntrySym
    { cc := 0, fn := spqrTopRecv_l2, abPred := TopApiAbOk }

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
    recvStackNeed d = spqrTopRecv_hints.frameSize + topApiMcs d := by
  dsimp only [topApiMcs, recvStackNeed, spqrTopRecv_hints]; omega

/-- All 44 live call-site offsets in `spqrRecvAtom` (covered by `SpqrTopApiPlacement`). -/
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

private theorem topApi_live_relocs_in_liveCallOffs :
    spqrRecvAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if spqrTopRecv_hints.blocks.any (fun b =>
            !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then topApiLiveCallOffs.contains r.offset
        else true
      else true) = true := by
  decide +kernel

theorem topApiLiveVeneers_of_placement {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : SpqrTopApiPlacement pl) :
    ctx ⊢ AtomLiveVeneersLoaded spqrRecvAtom spqrTopRecv_hints pl := by
  have hlive := topApi_noVen_live hpl
  have hall := List.all_eq_true.mp topApi_live_relocs_in_liveCallOffs
  refine Entails.trans (by sep_frame : ctx ⊢ emp) ?_
  refine ProofLib.Arm64.V4.atomLiveVeneersLoaded_of_relocs fun r hr hkind hisLive => ?_
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  have hb : spqrTopRecv_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hisLive with ⟨b, hbMem, hbDead, hbLo, hbHi⟩
    exact List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hbLo, hbHi]⟩
  have hcheck := hall r hr
  simp only [hk, hb, ↓reduceIte] at hcheck
  exact hlive r.offset (List.contains_iff_mem.mp hcheck)

/-! ## 2. V5 External Callee Environment (`topApiExt` & `topApiExtSound`) -/

/-- Pack GPR arguments `x0..x7` (and optional `x8`) into a `MachineRegs` record. -/
@[expose] def topApiRegsOf (xs : List (BitVec 64)) (x8 : BitVec 64 := 0#64) : MachineRegs :=
  { x0 := xs.getD 0 0#64, x1 := xs.getD 1 0#64, x2 := xs.getD 2 0#64, x3 := xs.getD 3 0#64,
    x4 := xs.getD 4 0#64, x5 := xs.getD 5 0#64, x6 := xs.getD 6 0#64, x7 := xs.getD 7 0#64,
    x8 := x8 }

/-- Lift a GPR-only `AbiSpec` (`[x0..x(nArgs-1)] -> [x0..x(nRets-1)]`) into `V4CallSpec SepProp`. -/
@[expose] def topApiV4GprSpec (ccId nArgs nRets : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4GprSpec ccId nArgs nRets
    (fun xs => abi.pre (topApiRegsOf xs))
    (fun xs rs => abi.post (topApiRegsOf xs) (topApiRegsOf rs))

/-- Lift an `x8`-sret + 1-GPR-arg (`[x0, x8] -> []`, `ccId = 1`) `AbiSpec` into `V4CallSpec SepProp`. -/
@[expose] def topApiV4Sret1Spec (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4SretSpec 1 1
    (fun sretPtr xs => abi.pre (topApiRegsOf xs sretPtr))
    (fun sretPtr xs => abi.post (topApiRegsOf xs sretPtr) {})

/-- Lift `statesFromPbSpec` (`ccId = 9`, `[x0..x6, x8, v0..v4] -> []`) into `V4CallSpec SepProp`. -/
@[expose] def topApiV4StatesFromPbSpec (abi : AbiSpec) : V4CallSpec SepProp where
  cc := 9
  pre := fun args =>
    match args with
    | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3,
       .int .w64 x4, .int .w64 x5, .int .w64 x6, .int .w64 x8,
       _, _, _, _, _] =>
      abi.pre (topApiRegsOf [x0, x1, x2, x3, x4, x5, x6] x8)
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3,
       .int .w64 x4, .int .w64 x5, .int .w64 x6, .int .w64 x8,
       _, _, _, _, _], [] =>
      abi.post (topApiRegsOf [x0, x1, x2, x3, x4, x5, x6] x8) {}
    | _, _ => ⌜False⌝

/-- Lift `statesRecvCt1AckByteSpec` (`ccId = 12`, `[x0, x1, x2, v0..v3] -> []`) into `V4CallSpec SepProp`. -/
@[expose] def topApiV4StatesRecvSpec (abi : AbiSpec) : V4CallSpec SepProp where
  cc := 12
  pre := fun args =>
    match args with
    | [.int .w64 x0, .int .w64 x1, .int .w64 x2, _, _, _, _] =>
      abi.pre (topApiRegsOf [x0, x1, x2])
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 x0, .int .w64 x1, .int .w64 x2, _, _, _, _], [] =>
      abi.post (topApiRegsOf [x0, x1, x2]) {}
    | _, _ => ⌜False⌝

/-- Symbol address table for `spqrTopRecv_l2` (`dataRefs`, 21 live callees, and `topApiEntrySym`). -/
@[expose] def topApiSymAddrLo (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr cst16_offa0Atom.id
  | 1 => pl.symAddr spqrDecodeStateSym
  | 2 => pl.symAddr extMemcpySym
  | 3 => pl.symAddr spqrChainFromPbSym
  | 4 => pl.atomAddr chainRecvKeyAtom.id
  | 5 => pl.atomAddr dropChainAtom.id
  | 6 => pl.atomAddr cst16_offb0Atom.id
  | 7 => pl.symAddr rustDeallocSym
  | 8 => pl.atomAddr dropOptChainPbAtom.id
  | 9 => pl.atomAddr dropSliceEpochPbAtom.id
  | 10 => pl.atomAddr dropGluePbInnerStateAtom.id
  | 11 => pl.symAddr extMaxLogLevelFilterSym
  | 12 => pl.atomAddr spqrInitInnerAtom.id
  | _ => 0#64

@[expose] def topApiSymAddrHi (pl : LinkPlacement) (sym : SymId) : BitVec 64 :=
  match sym - 13 with
  | 0 => pl.atomAddr chainFromAtom.id
  | 1 => pl.symAddr spqrChainIntoPbSym
  | 2 => pl.atomAddr msgDeserializeAtom.id
  | 3 => pl.symAddr spqrStatesFromPbSym
  | 4 => pl.symAddr spqrChainAddEpochSym
  | 5 => pl.atomAddr dropGlueStatesAtom.id
  | 6 => pl.atomAddr pqRatchetEncodeToVecAtom.id
  | 7 => pl.atomAddr dropGluePqRatchetStatePbAtom.id
  | 8 => pl.symAddr spqrStatesIntoPbSym
  | 9 => pl.atomAddr chainNewAtom.id
  | 10 => pl.atomAddr statesRecvAtom.id
  | _ => 0#64

@[expose] def topApiSymAddr (pl : LinkPlacement) (sym : SymId) : BitVec 64 :=
  if sym = 100 then pl.atomAddr spqrRecvAtom.id
  else match decide (sym ≤ 12) with
    | true => topApiSymAddrLo pl sym
    | false => topApiSymAddrHi pl sym

/-- Stack budget map for `Arm64ExtSound` / `Arm64ProgLinked`. -/
@[expose] def topApiStackOf {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrTopApiDeps F K onExit pl ctx m) (sym : SymId) : Nat :=
  if sym = 100 then recvStackNeed d else topApiMcs d

/-- External callee relation for live callees `sym ≤ 12` of `spqr::recv`. -/
@[expose] def topApiCallsLo (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl)
    (d : SpqrTopApiDeps F K onExit pl ctx m)
    (sym : SymId) (cc : CallConvId) (s : V4CallSpec SepProp) : Prop :=
  match sym with
  | 1 => cc = 1 ∧
      ∃ (vecPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat),
        s = topApiV4Sret1Spec
          (spqrDecodeStateSpec m.Heap m.Block vecPtr sretPtr dq bs pa sa
            (d.decodePhys bs) (d.decodeSlots bs) d.decodeSN)
  | 2 => cc = 2 ∧
      ∃ (dq : Dfrac) (src : List (BitVec 8)),
        s = topApiV4GprSpec 2 3 1 (memcpyUninitSpec dq src)
  | 3 => cc = 1 ∧
      ∃ (pbPtr sretPtr : BitVec 64) (pb : ChainPB) (pa sa : Nat),
        s = topApiV4Sret1Spec
          (chainFromPbSpec m.Heap m.Block pbPtr sretPtr pb pa sa
            (d.chainFromPbPhys pb) (d.chainFromPbSlots pb) d.chainFromPbSN)
  | 4 => cc = 3 ∧
      ∃ (sretPtr selfPtr : BitVec 64) (ch : Chain) (ep : Epoch) (idx : BitVec 32)
        (pa sa : Nat),
        s = topApiV4GprSpec 3 4 0
          (chainRecvKeySpec F m.Heap m.Block sretPtr selfPtr ch ep idx pa sa
            (d.chainRecvKeyPhys ch ep idx) (d.chainRecvKeySlots ch ep idx) d.chainRecvKeySN)
  | 5 => cc = 4 ∧
      ∃ (ptr : BitVec 64) (ch : Chain) (pa sa : Nat),
        s = topApiV4GprSpec 4 1 0
          (dropGlueSpec m.Heap ptr 88 (ChainOwn m.Block ptr .full ch) pa sa d.dropChainSN)
  | 7 => cc = 5 ∧
      ∃ (ptr : BitVec 64) (req pa sa : Nat),
        s = topApiV4GprSpec 5 3 0 (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa d.deallocSN)
  | 8 => cc = 4 ∧
      ∃ (ptr : BitVec 64) (opt : Option ChainPB) (pa sa : Nat),
        s = topApiV4GprSpec 4 1 0 (dropOptChainPbSpec m.Heap m.Block ptr opt pa sa d.deallocSN)
  | 9 => cc = 6 ∧
      ∃ (basePtr : BitVec 64) (es : List ChainEpochPB) (pa sa : Nat),
        s = topApiV4GprSpec 6 2 0 (dropSliceEpochPbSpec m.Heap m.Block basePtr es pa sa d.deallocSN)
  | 10 => cc = 4 ∧
      ∃ (ptr : BitVec 64) (pb : V1State) (pa sa : Nat),
        s = topApiV4GprSpec 4 1 0
          (dropGlueSpec m.Heap ptr 0xe0 (V1StatePBOwn m.Block ptr .full pb) pa sa d.dropPbInnerSN)
  | 12 => cc = 7 ∧
      ∃ (outPtr akPtr : BitVec 64) (dqKey : Dfrac) (v : Version) (dir : Direction)
        (ak : List (BitVec 8)) (pa sa : Nat),
        (ak.length ≤ MAX_MALLOC_REQ ∨ pa ≤ MAX_MALLOC_REQ) ∧
        s = topApiV4GprSpec 7 5 0
          (spqrInitInnerSpec F K m.Heap m.Block outPtr akPtr dqKey v dir ak emp emp pa sa
            (d.initInnerPhys v dir ak) (d.initInnerSlots v dir ak) d.initInnerSN)
  | _ => False

/-- External callee relation for live callees `sym > 12` of `spqr::recv`. -/
@[expose] def topApiCallsHi (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl)
    (d : SpqrTopApiDeps F K onExit pl ctx m)
    (sym : SymId) (cc : CallConvId) (s : V4CallSpec SepProp) : Prop :=
  match sym - 13 with
  | 0 => cc = 5 ∧
      ∃ (sretPtr optChainPtr optVnPtr : BitVec 64) (dqVn : Dfrac)
        (optChain : Option ChainPB) (optVn : Option VersionNegotiationPB) (pa sa : Nat),
        s = topApiV4GprSpec 5 3 0
          (chainFromSpec F m.Heap m.Block sretPtr optChainPtr optVnPtr dqVn optChain optVn pa sa
            (d.chainFromPhys optChain optVn) (d.chainFromSlots optChain optVn) d.chainFromSN)
  | 1 => cc = 1 ∧
      ∃ (selfPtr sretPtr : BitVec 64) (ch : Chain) (pa sa : Nat),
        s = topApiV4Sret1Spec
          (chainIntoPbCallSpec m.Heap m.Block selfPtr sretPtr ch pa sa
            (d.chainIntoPbPhys ch) (d.chainIntoPbSlots ch) d.chainIntoPbSN)
  | 2 => cc = 8 ∧
      ∃ (outPtr remPtr : BitVec 64) (dqRem : Dfrac)
        (ep : Epoch) (rem : List (BitVec 8)) (pa sa : Nat),
        s = topApiV4GprSpec 8 4 2
          (messageDeserializeCt1AckByteSpec m.Heap outPtr remPtr dqRem ep rem pa sa
            (d.msgDeserPhys ep rem) (d.msgDeserSlots ep rem) d.msgDeserSN)
  | 3 => cc = 9 ∧
      ∃ (pbPtr sretPtr : BitVec 64) (pb : V1State) (pa sa : Nat),
        s = topApiV4StatesFromPbSpec
          (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb pa sa
            (d.statesFromPbPhys pb) (d.statesFromPbSlots pb) d.statesFromPbSN)
  | 4 => cc = 10 ∧
      ∃ (selfPtr esPtr : BitVec 64) (ch ch' : Chain) (es : EpochSecret) (pa sa : Nat),
        s = topApiV4GprSpec 10 2 1
          (chainAddEpochSpec F m.Heap m.Block selfPtr esPtr ch ch' es pa sa
            (d.chainAddEpochPhys ch es) (d.chainAddEpochSlots ch es) d.chainAddEpochSN)
  | 5 => cc = 4 ∧
      ∃ (ptr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F)) (pa sa : Nat),
        s = topApiV4GprSpec 4 1 0
          (dropGlueSpec m.Heap ptr 0x3a0 (StatesOwn m.Block ptr .full st) pa sa d.dropStatesSN)
  | 6 => cc = 6 ∧
      ∃ (outVecPtr selfPtr : BitVec 64) (dq : Dfrac) (st : PqRatchetState) (pa sa : Nat),
        s = topApiV4GprSpec 6 2 0
          (pqRatchetEncodeToVecSpec m.Heap m.Block outVecPtr selfPtr dq st pa sa
            (d.encPhys st) (d.encSlots st) d.encSN)
  | 7 => cc = 4 ∧
      ∃ (ptr : BitVec 64) (st : PqRatchetState) (pa sa : Nat),
        s = topApiV4GprSpec 4 1 0
          (dropGlueSpec m.Heap ptr 0x160 (PqRatchetStatePBOwn m.Block ptr .full st) pa sa d.dropPqSN)
  | 8 => cc = 1 ∧
      ∃ (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F)) (pa sa : Nat),
        s = topApiV4Sret1Spec
          (statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st pa sa
            (d.statesIntoPbPhys st) (d.statesIntoPbSlots st) d.statesIntoPbSN)
  | 9 => cc = 11 ∧
      ∃ (sretPtr akPtr : BitVec 64) (dqAk : Dfrac) (ak : List (BitVec 8))
        (dir : Direction) (cp : ChainParamsPB) (pa sa : Nat),
        s = topApiV4GprSpec 11 6 1
          (chainNewSpec F m.Heap m.Block sretPtr akPtr dqAk ak dir cp pa sa
            (d.chainNewPhys ak dir cp) (d.chainNewSlots ak dir cp) d.chainNewSN)
  | 10 => cc = 12 ∧
      ∃ (outPtr selfPtr msgPtr : BitVec 64) (dqMsg : Dfrac)
        (st : States spqrPolyApi (spqrAuthApi F)) (msg : Message spqrPolyApi) (pa sa : Nat),
        StatesWf st ∧
        s = topApiV4StatesRecvSpec
          (statesRecvCt1AckByteSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg st msg emp emp
            pa sa (d.statesRecvPhys st msg) (d.statesRecvSlots st msg) d.statesRecvSN)
  | _ => False

/-- External callee relation for all 21 live callees of `spqr::recv`. -/
@[expose] def topApiCalls (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl)
    (d : SpqrTopApiDeps F K onExit pl ctx m)
    (sym : SymId) (cc : CallConvId) (s : V4CallSpec SepProp) : Prop :=
  match decide (sym ≤ 12) with
  | true => topApiCallsLo F K m d sym cc s
  | false => topApiCallsHi F K m d sym cc s

/-- `Arm64EnvCtx` for `spqr::recv` (`spqrTopRecv_l2`). -/
@[expose] def topApiExt (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    {ctx : SepProp} (m : MallocngIface onExit pl)
    (d : SpqrTopApiDeps F K onExit pl ctx m) : Arm64EnvCtx where
  symAddr := topApiSymAddr pl
  calls := topApiCalls F K m d
  callsInd := fun _ _ _ => False
  callConvs := spqrTopRecv_ccTable

section ExtWitnesses

variable {F : ShaCompress} {K : MlKem}
  {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {m : MallocngIface onExit pl}
  {d : SpqrTopApiDeps F K onExit pl ctx m}

theorem topApiExt_symAddr_0 :
    (topApiExt F K pl m d).symAddr 0 = pl.atomAddr cst16_offa0Atom.id := rfl

theorem topApiExt_symAddr_6 :
    (topApiExt F K pl m d).symAddr 6 = pl.atomAddr cst16_offb0Atom.id := rfl

theorem topApiExt_symAddr_11 :
    (topApiExt F K pl m d).symAddr 11 = pl.symAddr extMaxLogLevelFilterSym := rfl

theorem topApiExt_decodeState (vecPtr sretPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (pa sa : Nat) :
    (topApiExt F K pl m d).calls 1 1 (topApiV4Sret1Spec
      (spqrDecodeStateSpec m.Heap m.Block vecPtr sretPtr dq bs pa sa
        (d.decodePhys bs) (d.decodeSlots bs) d.decodeSN)) :=
  ⟨rfl, vecPtr, sretPtr, dq, bs, pa, sa, rfl⟩

theorem topApiExt_memcpy (dq : Dfrac) (src : List (BitVec 8)) :
    (topApiExt F K pl m d).calls 2 2 (topApiV4GprSpec 2 3 1 (memcpyUninitSpec dq src)) :=
  ⟨rfl, dq, src, rfl⟩

theorem topApiExt_chainFromPb (pbPtr sretPtr : BitVec 64) (pb : ChainPB) (pa sa : Nat) :
    (topApiExt F K pl m d).calls 3 1 (topApiV4Sret1Spec
      (chainFromPbSpec m.Heap m.Block pbPtr sretPtr pb pa sa
        (d.chainFromPbPhys pb) (d.chainFromPbSlots pb) d.chainFromPbSN)) :=
  ⟨rfl, pbPtr, sretPtr, pb, pa, sa, rfl⟩

theorem topApiExt_chainRecvKey (sretPtr selfPtr : BitVec 64) (ch : Chain)
    (ep : Epoch) (idx : BitVec 32) (pa sa : Nat) :
    (topApiExt F K pl m d).calls 4 3 (topApiV4GprSpec 3 4 0
      (chainRecvKeySpec F m.Heap m.Block sretPtr selfPtr ch ep idx pa sa
        (d.chainRecvKeyPhys ch ep idx) (d.chainRecvKeySlots ch ep idx) d.chainRecvKeySN)) :=
  ⟨rfl, sretPtr, selfPtr, ch, ep, idx, pa, sa, rfl⟩

theorem topApiExt_dropChain (ptr : BitVec 64) (ch : Chain) (pa sa : Nat) :
    (topApiExt F K pl m d).calls 5 4 (topApiV4GprSpec 4 1 0
      (dropGlueSpec m.Heap ptr 88 (ChainOwn m.Block ptr .full ch) pa sa d.dropChainSN)) :=
  ⟨rfl, ptr, ch, pa, sa, rfl⟩

theorem topApiExt_dealloc (ptr : BitVec 64) (req pa sa : Nat) :
    (topApiExt F K pl m d).calls 7 5 (topApiV4GprSpec 5 3 0
      (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa d.deallocSN)) :=
  ⟨rfl, ptr, req, pa, sa, rfl⟩

theorem topApiExt_dropOptChainPb (ptr : BitVec 64) (opt : Option ChainPB) (pa sa : Nat) :
    (topApiExt F K pl m d).calls 8 4 (topApiV4GprSpec 4 1 0
      (dropOptChainPbSpec m.Heap m.Block ptr opt pa sa d.deallocSN)) :=
  ⟨rfl, ptr, opt, pa, sa, rfl⟩

theorem topApiExt_dropSliceEpochPb (basePtr : BitVec 64) (es : List ChainEpochPB) (pa sa : Nat) :
    (topApiExt F K pl m d).calls 9 6 (topApiV4GprSpec 6 2 0
      (dropSliceEpochPbSpec m.Heap m.Block basePtr es pa sa d.deallocSN)) :=
  ⟨rfl, basePtr, es, pa, sa, rfl⟩

theorem topApiExt_dropPbInner (ptr : BitVec 64) (pb : V1State) (pa sa : Nat) :
    (topApiExt F K pl m d).calls 10 4 (topApiV4GprSpec 4 1 0
      (dropGlueSpec m.Heap ptr 0xe0 (V1StatePBOwn m.Block ptr .full pb) pa sa d.dropPbInnerSN)) :=
  ⟨rfl, ptr, pb, pa, sa, rfl⟩

theorem topApiExt_initInner (outPtr akPtr : BitVec 64) (dqKey : Dfrac)
    (v : Version) (dir : Direction) (ak : List (BitVec 8)) (pa sa : Nat)
    (hlen : ak.length ≤ MAX_MALLOC_REQ ∨ pa ≤ MAX_MALLOC_REQ) :
    (topApiExt F K pl m d).calls 12 7 (topApiV4GprSpec 7 5 0
      (spqrInitInnerSpec F K m.Heap m.Block outPtr akPtr dqKey v dir ak emp emp pa sa
        (d.initInnerPhys v dir ak) (d.initInnerSlots v dir ak) d.initInnerSN)) :=
  ⟨rfl, outPtr, akPtr, dqKey, v, dir, ak, pa, sa, hlen, rfl⟩

theorem topApiExt_chainFrom (sretPtr optChainPtr optVnPtr : BitVec 64) (dqVn : Dfrac)
    (optChain : Option ChainPB) (optVn : Option VersionNegotiationPB) (pa sa : Nat) :
    (topApiExt F K pl m d).calls 13 5 (topApiV4GprSpec 5 3 0
      (chainFromSpec F m.Heap m.Block sretPtr optChainPtr optVnPtr dqVn optChain optVn pa sa
        (d.chainFromPhys optChain optVn) (d.chainFromSlots optChain optVn) d.chainFromSN)) :=
  ⟨rfl, sretPtr, optChainPtr, optVnPtr, dqVn, optChain, optVn, pa, sa, rfl⟩

theorem topApiExt_chainIntoPb (selfPtr sretPtr : BitVec 64) (ch : Chain) (pa sa : Nat) :
    (topApiExt F K pl m d).calls 14 1 (topApiV4Sret1Spec
      (chainIntoPbCallSpec m.Heap m.Block selfPtr sretPtr ch pa sa
        (d.chainIntoPbPhys ch) (d.chainIntoPbSlots ch) d.chainIntoPbSN)) :=
  ⟨rfl, selfPtr, sretPtr, ch, pa, sa, rfl⟩

theorem topApiExt_msgDeserialize (outPtr remPtr : BitVec 64) (dqRem : Dfrac)
    (ep : Epoch) (rem : List (BitVec 8)) (pa sa : Nat) :
    (topApiExt F K pl m d).calls 15 8 (topApiV4GprSpec 8 4 2
      (messageDeserializeCt1AckByteSpec m.Heap outPtr remPtr dqRem ep rem pa sa
        (d.msgDeserPhys ep rem) (d.msgDeserSlots ep rem) d.msgDeserSN)) :=
  ⟨rfl, outPtr, remPtr, dqRem, ep, rem, pa, sa, rfl⟩

theorem topApiExt_statesFromPb (pbPtr sretPtr : BitVec 64) (pb : V1State) (pa sa : Nat) :
    (topApiExt F K pl m d).calls 16 9 (topApiV4StatesFromPbSpec
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb pa sa
        (d.statesFromPbPhys pb) (d.statesFromPbSlots pb) d.statesFromPbSN)) :=
  ⟨rfl, pbPtr, sretPtr, pb, pa, sa, rfl⟩

theorem topApiExt_chainAddEpoch (selfPtr esPtr : BitVec 64) (ch ch' : Chain)
    (es : EpochSecret) (pa sa : Nat) :
    (topApiExt F K pl m d).calls 17 10 (topApiV4GprSpec 10 2 1
      (chainAddEpochSpec F m.Heap m.Block selfPtr esPtr ch ch' es pa sa
        (d.chainAddEpochPhys ch es) (d.chainAddEpochSlots ch es) d.chainAddEpochSN)) :=
  ⟨rfl, selfPtr, esPtr, ch, ch', es, pa, sa, rfl⟩

theorem topApiExt_dropStates (ptr : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F)) (pa sa : Nat) :
    (topApiExt F K pl m d).calls 18 4 (topApiV4GprSpec 4 1 0
      (dropGlueSpec m.Heap ptr 0x3a0 (StatesOwn m.Block ptr .full st) pa sa d.dropStatesSN)) :=
  ⟨rfl, ptr, st, pa, sa, rfl⟩

theorem topApiExt_encodeToVec (outVecPtr selfPtr : BitVec 64) (dq : Dfrac)
    (st : PqRatchetState) (pa sa : Nat) :
    (topApiExt F K pl m d).calls 19 6 (topApiV4GprSpec 6 2 0
      (pqRatchetEncodeToVecSpec m.Heap m.Block outVecPtr selfPtr dq st pa sa
        (d.encPhys st) (d.encSlots st) d.encSN)) :=
  ⟨rfl, outVecPtr, selfPtr, dq, st, pa, sa, rfl⟩

theorem topApiExt_dropPqState (ptr : BitVec 64) (st : PqRatchetState) (pa sa : Nat) :
    (topApiExt F K pl m d).calls 20 4 (topApiV4GprSpec 4 1 0
      (dropGlueSpec m.Heap ptr 0x160 (PqRatchetStatePBOwn m.Block ptr .full st) pa sa d.dropPqSN)) :=
  ⟨rfl, ptr, st, pa, sa, rfl⟩

theorem topApiExt_statesIntoPb (selfPtr sretPtr : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F)) (pa sa : Nat) :
    (topApiExt F K pl m d).calls 21 1 (topApiV4Sret1Spec
      (statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st pa sa
        (d.statesIntoPbPhys st) (d.statesIntoPbSlots st) d.statesIntoPbSN)) :=
  ⟨rfl, selfPtr, sretPtr, st, pa, sa, rfl⟩

theorem topApiExt_chainNew (sretPtr akPtr : BitVec 64) (dqAk : Dfrac)
    (ak : List (BitVec 8)) (dir : Direction) (cp : ChainParamsPB) (pa sa : Nat) :
    (topApiExt F K pl m d).calls 22 11 (topApiV4GprSpec 11 6 1
      (chainNewSpec F m.Heap m.Block sretPtr akPtr dqAk ak dir cp pa sa
        (d.chainNewPhys ak dir cp) (d.chainNewSlots ak dir cp) d.chainNewSN)) :=
  ⟨rfl, sretPtr, akPtr, dqAk, ak, dir, cp, pa, sa, rfl⟩

theorem topApiExt_statesRecv (outPtr selfPtr msgPtr : BitVec 64) (dqMsg : Dfrac)
    (st : States spqrPolyApi (spqrAuthApi F)) (msg : Message spqrPolyApi) (pa sa : Nat)
    (hwf : StatesWf st) :
    (topApiExt F K pl m d).calls 23 12 (topApiV4StatesRecvSpec
      (statesRecvCt1AckByteSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg st msg emp emp
        pa sa (d.statesRecvPhys st msg) (d.statesRecvSlots st msg) d.statesRecvSN)) :=
  ⟨rfl, outPtr, selfPtr, msgPtr, dqMsg, st, msg, pa, sa, hwf, rfl⟩

end ExtWitnesses

private theorem topApiMcs_ge {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrTopApiDeps F K onExit pl ctx m) (x : Nat)
    (hx : x ≤ 16 ∨ x ≤ d.deallocSN ∨ x ≤ 80 + d.deallocSN ∨ x ≤ d.decodeSN ∨ x ≤ d.encSN ∨
      x ≤ d.initInnerSN ∨ x ≤ d.msgDeserSN ∨ x ≤ d.statesFromPbSN ∨ x ≤ d.statesRecvSN ∨
      x ≤ d.statesIntoPbSN ∨ x ≤ d.chainFromPbSN ∨ x ≤ d.chainNewSN ∨ x ≤ d.chainFromSN ∨
      x ≤ d.chainIntoPbSN ∨ x ≤ d.chainAddEpochSN ∨ x ≤ d.chainRecvKeySN ∨
      x ≤ d.dropChainSN ∨ x ≤ d.dropPbInnerSN ∨ x ≤ d.dropStatesSN ∨ x ≤ d.dropPqSN) :
    x ≤ topApiMcs d := by
  dsimp only [topApiMcs, recvStackNeed]
  rw [Nat.add_sub_cancel_left]
  have hstep : ∀ {a b : Nat}, (x ≤ a ∨ x ≤ b) → x ≤ Nat.max a b := fun h =>
    h.elim (fun ha => Nat.le_trans ha (Nat.le_max_left _ _))
      (fun hb => Nat.le_trans hb (Nat.le_max_right _ _))
  repeat (
    first
    | exact hstep (hx.imp_right fun h => h)
    | refine hstep (hx.imp_right fun hx => ?_))

private theorem topApi_cc_1 :
    spqrTopRecv_ccTable.lookup 1 = some (ProofLib.Arm64.V4.aapcs64Sret 1) := by decide +kernel
private theorem topApi_cc_2 :
    spqrTopRecv_ccTable.lookup 2 = some (ProofLib.Arm64.V4.aapcs64CallConv 3 1 0 0 false) := by decide +kernel
private theorem topApi_cc_3 :
    spqrTopRecv_ccTable.lookup 3 = some (ProofLib.Arm64.V4.aapcs64CallConv 4 0 0 0 false) := by decide +kernel
private theorem topApi_cc_4 :
    spqrTopRecv_ccTable.lookup 4 = some (ProofLib.Arm64.V4.aapcs64CallConv 1 0 0 0 false) := by decide +kernel
private theorem topApi_cc_5 :
    spqrTopRecv_ccTable.lookup 5 = some (ProofLib.Arm64.V4.aapcs64CallConv 3 0 0 0 false) := by decide +kernel
private theorem topApi_cc_6 :
    spqrTopRecv_ccTable.lookup 6 = some (ProofLib.Arm64.V4.aapcs64CallConv 2 0 0 0 false) := by decide +kernel
private theorem topApi_cc_7 :
    spqrTopRecv_ccTable.lookup 7 = some (ProofLib.Arm64.V4.aapcs64CallConv 5 0 0 0 false) := by decide +kernel
private theorem topApi_cc_8 :
    spqrTopRecv_ccTable.lookup 8 = some (ProofLib.Arm64.V4.aapcs64CallConv 4 2 0 0 false) := by decide +kernel
private theorem topApi_cc_9 :
    spqrTopRecv_ccTable.lookup 9 = some {
      argLocs := [.x 0, .x 1, .x 2, .x 3, .x 4, .x 5, .x 6, .x 8, .v 0, .v 1, .v 2, .v 3, .v 4],
      retLocs := [],
      preservedLocs := ProofLib.Arm64.V4.Arm64Loc.aapcs64Preserved,
      argTys := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64,
                 .int .w64, .v128, .v128, .v128, .v128, .v128],
      retTys := [],
      stackAlign := 16,
      callerReturnSlot := false } := by decide +kernel
private theorem topApi_cc_10 :
    spqrTopRecv_ccTable.lookup 10 = some (ProofLib.Arm64.V4.aapcs64CallConv 2 1 0 0 false) := by decide +kernel
private theorem topApi_cc_11 :
    spqrTopRecv_ccTable.lookup 11 = some (ProofLib.Arm64.V4.aapcs64CallConv 6 1 0 0 false) := by decide +kernel
private theorem topApi_cc_12 :
    spqrTopRecv_ccTable.lookup 12 = some {
      argLocs := [.x 0, .x 1, .x 2, .v 0, .v 1, .v 2, .v 3],
      retLocs := [],
      preservedLocs := ProofLib.Arm64.V4.Arm64Loc.aapcs64Preserved,
      argTys := [.int .w64, .int .w64, .int .w64, .v128, .v128, .v128, .v128],
      retTys := [],
      stackAlign := 16,
      callerReturnSlot := false } := by decide +kernel

private theorem fnSpecAt_topApiGpr {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {ccId nArgs nRets sn : Nat} {sig : CallSig}
    {abi : AbiSpec}
    (hSig : callConvToCallSig? (ProofLib.Arm64.V4.aapcs64CallConv nArgs nRets 0 0 false) sn .sysv = some sig)
    (hStack : abi.stackNeed ≤ sn)
    (hA : nArgs ≤ 8) (hR : nRets ≤ 8)
    (hPre : ∀ rb : MachineRegs, abi.pre (topApiRegsOf (ProofLib.Arm64.V5.aapcs64GprVals nArgs rb)) ⊢ abi.pre rb)
    (hPost : ∀ rb rb' : MachineRegs,
      abi.post rb rb' ⊢ abi.post (topApiRegsOf (ProofLib.Arm64.V5.aapcs64GprVals nArgs rb))
        (topApiRegsOf (ProofLib.Arm64.V5.aapcs64GprVals nRets rb')))
    (hOk : AbiCallOk onExit entry ctx abi .sysv) :
    ctx ⊢ FnSpecAt onExit entry (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig (topApiV4GprSpec ccId nArgs nRets abi)) := by
  have hSigEq : sig = CallSig.c nArgs nRets sn .sysv := by
    have h1 := ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C nArgs nRets sn .sysv hA hR
    rw [h1] at hSig; exact (Option.some.inj hSig).symm
  subst hSigEq
  exact AtomSep.ABI.V2.FnSpecAt.ofAbiCallOk (ccId := ccId) hStack hPre hPost hOk hA hR

private theorem fnSpecAt_topApiSret1 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {sn : Nat} {sig : CallSig} {abi : AbiSpec}
    (hSig : callConvToCallSig? (ProofLib.Arm64.V4.aapcs64Sret 1) sn .sysv = some sig)
    (hStack : abi.stackNeed ≤ sn)
    (hPre : ∀ rb : MachineRegs, abi.pre (topApiRegsOf [rb.x0] rb.x8) ⊢ abi.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abi.post rb rb' ⊢ abi.post (topApiRegsOf [rb.x0] rb.x8) {})
    (hOk : AbiCallOk onExit entry ctx abi .sysv) :
    ctx ⊢ FnSpecAt onExit entry (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig (topApiV4Sret1Spec abi)) := by
  refine fnSpecAt_of_abiCallOk_seam hSig hStack (fun rb => ?_) (fun rb rb' _ => ?_) hOk
  · simpa [topApiV4Sret1Spec, mkV4SretSpec, mkV4GprSpec, readCallConvArgs,
      ProofLib.Arm64.V4.aapcs64Sret, ProofLib.Arm64.V4.aapcs64CallConv,
      ProofLib.Arm64.V4.mkArm64CallConv, ProofLib.Arm64.V4.aapcs64GprLocs,
      ProofLib.Arm64.V4.aapcs64VecLocs, Arm64Loc.readMachineRegs, MachineRegs.readGpr,
      matchGprList] using hPre rb
  · simpa [topApiV4Sret1Spec, mkV4SretSpec, mkV4GprSpec, readCallConvArgs, readCallConvRets,
      ProofLib.Arm64.V4.aapcs64Sret, ProofLib.Arm64.V4.aapcs64CallConv,
      ProofLib.Arm64.V4.mkArm64CallConv, ProofLib.Arm64.V4.aapcs64GprLocs,
      ProofLib.Arm64.V4.aapcs64VecLocs, Arm64Loc.readMachineRegs, MachineRegs.readGpr,
      matchGprList] using hPost rb rb'

private theorem topApiExtSoundLo1 (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (sym : SymId) (cId : CallConvId) (cc : CallConv Arm64Loc) (sig : CallSig)
    (spec : V4CallSpec SepProp)
    (hCall : topApiCallsLo F K m d sym cId spec)
    (hCc : spqrTopRecv_ccTable.lookup cId = some cc)
    (hSig : callConvToCallSig? cc (topApiStackOf d sym) .sysv = some sig)
    (hle : sym ≤ 5) :
    ctx ⊢ FnSpecAt onExit (topApiSymAddr pl sym) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig spec) := by
  unfold topApiCallsLo at hCall
  have hNe100 : sym ≠ 100 := by dsimp [SymId] at *; omega
  have hLe12 : decide (sym ≤ 12) = true := decide_eq_true (by dsimp [SymId] at *; omega)
  simp only [topApiSymAddr, topApiStackOf, hNe100, hLe12, ↓reduceIte] at hSig ⊢
  match sym with
  | 1 =>
    obtain ⟨rfl, vp, sp, dq, bs, pa, sa, rfl⟩ := hCall
    have hccEq : cc = ProofLib.Arm64.V4.aapcs64Sret 1 := by
      rw [topApi_cc_1] at hCc; exact (Option.some.inj hCc).symm
    subst hccEq
    exact fnSpecAt_topApiSret1 hSig (topApiMcs_ge d _ (by simp [spqrDecodeStateSpec]))
      (fun rb => by simp only [spqrDecodeStateSpec, topApiRegsOf]; exact Entails.rfl)
      (fun rb _ => by simp only [spqrDecodeStateSpec, topApiRegsOf]; exact Entails.rfl)
      (d.decode_state_ok vp sp dq bs pa sa)
  | 2 =>
    obtain ⟨rfl, dq, src, rfl⟩ := hCall
    have hccEq : cc = ProofLib.Arm64.V4.aapcs64CallConv 3 1 0 0 false := by
      rw [topApi_cc_2] at hCc; exact (Option.some.inj hCc).symm
    subst hccEq
    exact fnSpecAt_topApiGpr hSig (topApiMcs_ge d _ (by simp [memcpyUninitSpec])) (by omega) (by omega)
      (fun rb => by simp only [memcpyUninitSpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by simp only [memcpyUninitSpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (d.memcpy_ok dq src)
  | 3 =>
    obtain ⟨rfl, pbp, sp, pb, pa, sa, rfl⟩ := hCall
    have hccEq : cc = ProofLib.Arm64.V4.aapcs64Sret 1 := by
      rw [topApi_cc_1] at hCc; exact (Option.some.inj hCc).symm
    subst hccEq
    exact fnSpecAt_topApiSret1 hSig (topApiMcs_ge d _ (by simp [chainFromPbSpec]))
      (fun rb => by simp only [chainFromPbSpec, topApiRegsOf]; exact Entails.rfl)
      (fun rb _ => by simp only [chainFromPbSpec, topApiRegsOf]; exact Entails.rfl)
      (d.chain_from_pb_ok pbp sp pb pa sa)
  | 4 =>
    obtain ⟨rfl, sp, sfp, ch, ep, idx, pa, sa, rfl⟩ := hCall
    have hccEq : cc = ProofLib.Arm64.V4.aapcs64CallConv 4 0 0 0 false := by
      rw [topApi_cc_3] at hCc; exact (Option.some.inj hCc).symm
    subst hccEq
    exact fnSpecAt_topApiGpr hSig (topApiMcs_ge d _ (by simp [chainRecvKeySpec])) (by omega) (by omega)
      (fun rb => by simp only [chainRecvKeySpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by simp only [chainRecvKeySpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (d.chain_recv_key_ok sp sfp ch ep idx pa sa)
  | 5 =>
    obtain ⟨rfl, ptr, ch, pa, sa, rfl⟩ := hCall
    have hccEq : cc = ProofLib.Arm64.V4.aapcs64CallConv 1 0 0 0 false := by
      rw [topApi_cc_4] at hCc; exact (Option.some.inj hCc).symm
    subst hccEq
    exact fnSpecAt_topApiGpr hSig (topApiMcs_ge d _ (by simp [dropGlueSpec])) (by omega) (by omega)
      (fun rb => by simp only [dropGlueSpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by simp only [dropGlueSpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (d.drop_chain_ok ptr ch pa sa)
  | 0 => exact False.elim hCall
  | _ + 6 => exact absurd hle (by dsimp [SymId] at *; omega)

private theorem topApiExtSoundLo2 (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (sym : SymId) (cId : CallConvId) (cc : CallConv Arm64Loc) (sig : CallSig)
    (spec : V4CallSpec SepProp)
    (hCall : topApiCallsLo F K m d sym cId spec)
    (hCc : spqrTopRecv_ccTable.lookup cId = some cc)
    (hSig : callConvToCallSig? cc (topApiStackOf d sym) .sysv = some sig)
    (hGt : ¬ sym ≤ 5) :
    ctx ⊢ FnSpecAt onExit (topApiSymAddr pl sym) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig spec) := by
  have hSymEq : sym = (sym - 6) + 6 := (Nat.sub_add_cancel (Nat.lt_of_not_le hGt)).symm
  generalize hk : sym - 6 = k at hSymEq
  subst hSymEq
  unfold topApiCallsLo at hCall
  match k with
  | 1 =>
    simp only [topApiSymAddr, topApiSymAddrLo, topApiStackOf, Nat.reduceEqDiff, ↓reduceIte] at hSig ⊢
    obtain ⟨rfl, ptr, req, pa, sa, rfl⟩ := hCall
    have hccEq : cc = ProofLib.Arm64.V4.aapcs64CallConv 3 0 0 0 false := by
      rw [topApi_cc_5] at hCc; exact (Option.some.inj hCc).symm
    subst hccEq
    exact fnSpecAt_topApiGpr hSig (topApiMcs_ge d _ (by simp [freeBlockBudgetSpec])) (by omega) (by omega)
      (fun rb => by simp only [freeBlockBudgetSpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by simp only [freeBlockBudgetSpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (d.dealloc_ok ptr req pa sa)
  | 2 =>
    simp only [topApiSymAddr, topApiSymAddrLo, topApiStackOf, Nat.reduceEqDiff, ↓reduceIte] at hSig ⊢
    obtain ⟨rfl, ptr, opt, pa, sa, rfl⟩ := hCall
    have hccEq : cc = ProofLib.Arm64.V4.aapcs64CallConv 1 0 0 0 false := by
      rw [topApi_cc_4] at hCc; exact (Option.some.inj hCc).symm
    subst hccEq
    exact fnSpecAt_topApiGpr hSig (topApiMcs_ge d _ (by simp [dropOptChainPbSpec])) (by omega) (by omega)
      (fun rb => by simp only [dropOptChainPbSpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by simp only [dropOptChainPbSpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (d.drop_opt_chain_pb_ok ptr opt pa sa)
  | 3 =>
    simp only [topApiSymAddr, topApiSymAddrLo, topApiStackOf, Nat.reduceEqDiff, ↓reduceIte] at hSig ⊢
    obtain ⟨rfl, bp, es, pa, sa, rfl⟩ := hCall
    have hccEq : cc = ProofLib.Arm64.V4.aapcs64CallConv 2 0 0 0 false := by
      rw [topApi_cc_6] at hCc; exact (Option.some.inj hCc).symm
    subst hccEq
    exact fnSpecAt_topApiGpr hSig (topApiMcs_ge d _ (by simp [dropSliceEpochPbSpec])) (by omega) (by omega)
      (fun rb => by simp only [dropSliceEpochPbSpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by simp only [dropSliceEpochPbSpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (d.drop_slice_epoch_pb_ok bp es pa sa)
  | 4 =>
    simp only [topApiSymAddr, topApiSymAddrLo, topApiStackOf, Nat.reduceEqDiff, ↓reduceIte] at hSig ⊢
    obtain ⟨rfl, ptr, pb, pa, sa, rfl⟩ := hCall
    have hccEq : cc = ProofLib.Arm64.V4.aapcs64CallConv 1 0 0 0 false := by
      rw [topApi_cc_4] at hCc; exact (Option.some.inj hCc).symm
    subst hccEq
    exact fnSpecAt_topApiGpr hSig (topApiMcs_ge d _ (by simp [dropGlueSpec])) (by omega) (by omega)
      (fun rb => by simp only [dropGlueSpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by simp only [dropGlueSpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (d.drop_pb_inner_ok ptr pb pa sa)
  | 6 =>
    simp only [topApiSymAddr, topApiSymAddrLo, topApiStackOf, Nat.reduceEqDiff, ↓reduceIte] at hSig ⊢
    obtain ⟨rfl, op, akp, dqk, v, dir, ak, pa, sa, hlen, rfl⟩ := hCall
    have hccEq : cc = ProofLib.Arm64.V4.aapcs64CallConv 5 0 0 0 false := by
      rw [topApi_cc_7] at hCc; exact (Option.some.inj hCc).symm
    subst hccEq
    exact fnSpecAt_topApiGpr hSig (topApiMcs_ge d _ (by simp [spqrInitInnerSpec])) (by omega) (by omega)
      (fun rb => by simp only [spqrInitInnerSpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by simp only [spqrInitInnerSpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (d.init_inner_ok op akp dqk v dir ak pa sa hlen)
  | 0 | 5 | _ + 7 => exact False.elim hCall

private theorem topApiExtSoundLo (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (sym : SymId) (cId : CallConvId) (cc : CallConv Arm64Loc) (sig : CallSig)
    (spec : V4CallSpec SepProp)
    (hCall : topApiCallsLo F K m d sym cId spec)
    (hCc : spqrTopRecv_ccTable.lookup cId = some cc)
    (hSig : callConvToCallSig? cc (topApiStackOf d sym) .sysv = some sig) :
    ctx ⊢ FnSpecAt onExit (topApiSymAddr pl sym) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig spec) := by
  by_cases hle : sym ≤ 5
  · exact topApiExtSoundLo1 F K m d sym cId cc sig spec hCall hCc hSig hle
  · exact topApiExtSoundLo2 F K m d sym cId cc sig spec hCall hCc hSig hle

private theorem topApiExtSoundHi (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (sym : SymId) (hGt : ¬ sym ≤ 12) (cId : CallConvId) (cc : CallConv Arm64Loc) (sig : CallSig)
    (spec : V4CallSpec SepProp)
    (hCall : topApiCallsHi F K m d sym cId spec)
    (hCc : spqrTopRecv_ccTable.lookup cId = some cc)
    (hSig : callConvToCallSig? cc (topApiStackOf d sym) .sysv = some sig) :
    ctx ⊢ FnSpecAt onExit (topApiSymAddr pl sym) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig spec) := by
  have hSymEq : sym = (sym - 13) + 13 := (Nat.sub_add_cancel (Nat.lt_of_not_le hGt)).symm
  generalize hk : sym - 13 = k at hSymEq
  subst hSymEq
  unfold topApiCallsHi at hCall
  rw [Nat.add_sub_cancel] at hCall
  match k with
  | 0 =>
    simp only [topApiSymAddr, topApiSymAddrHi, topApiStackOf, Nat.reduceEqDiff, ↓reduceIte] at hSig ⊢
    obtain ⟨rfl, sp, ocp, ovp, dqv, oc, ov, pa, sa, rfl⟩ := hCall
    have hccEq : cc = ProofLib.Arm64.V4.aapcs64CallConv 3 0 0 0 false := by
      rw [topApi_cc_5] at hCc; exact (Option.some.inj hCc).symm
    subst hccEq
    exact fnSpecAt_topApiGpr hSig (topApiMcs_ge d _ (by simp [chainFromSpec])) (by omega) (by omega)
      (fun rb => by simp only [chainFromSpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by simp only [chainFromSpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (d.chain_from_ok sp ocp ovp dqv oc ov pa sa)
  | 1 =>
    simp only [topApiSymAddr, topApiSymAddrHi, topApiStackOf, Nat.reduceEqDiff, ↓reduceIte] at hSig ⊢
    obtain ⟨rfl, sfp, sp, ch, pa, sa, rfl⟩ := hCall
    have hccEq : cc = ProofLib.Arm64.V4.aapcs64Sret 1 := by
      rw [topApi_cc_1] at hCc; exact (Option.some.inj hCc).symm
    subst hccEq
    exact fnSpecAt_topApiSret1 hSig (topApiMcs_ge d _ (by simp [chainIntoPbCallSpec]))
      (fun rb => by simp only [chainIntoPbCallSpec, topApiRegsOf]; exact Entails.rfl)
      (fun rb _ => by simp only [chainIntoPbCallSpec, topApiRegsOf]; exact Entails.rfl)
      (d.chain_into_pb_ok sfp sp ch pa sa)
  | 2 =>
    simp only [topApiSymAddr, topApiSymAddrHi, topApiStackOf, Nat.reduceEqDiff, ↓reduceIte] at hSig ⊢
    obtain ⟨rfl, op, rp, dqr, ep, rem, pa, sa, rfl⟩ := hCall
    have hccEq : cc = ProofLib.Arm64.V4.aapcs64CallConv 4 2 0 0 false := by
      rw [topApi_cc_8] at hCc; exact (Option.some.inj hCc).symm
    subst hccEq
    exact fnSpecAt_topApiGpr hSig (topApiMcs_ge d _ (by simp [messageDeserializeCt1AckByteSpec]))
      (by omega) (by omega)
      (fun rb => by simp only [messageDeserializeCt1AckByteSpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by simp only [messageDeserializeCt1AckByteSpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (d.msg_deserialize_ok op rp dqr ep rem pa sa)
  | 3 =>
    simp only [topApiSymAddr, topApiSymAddrHi, topApiStackOf, Nat.reduceEqDiff, ↓reduceIte] at hSig ⊢
    obtain ⟨rfl, pbp, sp, pb, pa, sa, rfl⟩ := hCall
    have hccDef : cc = {
      argLocs := [.x 0, .x 1, .x 2, .x 3, .x 4, .x 5, .x 6, .x 8, .v 0, .v 1, .v 2, .v 3, .v 4],
      retLocs := [],
      preservedLocs := ProofLib.Arm64.V4.Arm64Loc.aapcs64Preserved,
      argTys := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64,
                 .int .w64, .v128, .v128, .v128, .v128, .v128],
      retTys := [],
      stackAlign := 16,
      callerReturnSlot := false } := by
      rw [topApi_cc_9] at hCc; exact (Option.some.inj hCc).symm
    subst hccDef
    refine fnSpecAt_of_abiCallOk_seam hSig (topApiMcs_ge d _ (by simp [statesFromPbSpec]))
      (fun rb => by simp [topApiV4StatesFromPbSpec, readCallConvArgs, Arm64Loc.readMachineRegs, MachineRegs.readGpr, topApiRegsOf, statesFromPbSpec]; exact Entails.rfl)
      (fun rb rb' _ => by simp [topApiV4StatesFromPbSpec, readCallConvArgs, readCallConvRets, Arm64Loc.readMachineRegs, MachineRegs.readGpr, topApiRegsOf, statesFromPbSpec]; exact Entails.rfl)
      (d.states_from_pb_ok pbp sp pb pa sa)
  | 4 =>
    simp only [topApiSymAddr, topApiSymAddrHi, topApiStackOf, Nat.reduceEqDiff, ↓reduceIte] at hSig ⊢
    obtain ⟨rfl, sfp, ep, ch, ch', es, pa, sa, rfl⟩ := hCall
    have hccEq : cc = ProofLib.Arm64.V4.aapcs64CallConv 2 1 0 0 false := by
      rw [topApi_cc_10] at hCc; exact (Option.some.inj hCc).symm
    subst hccEq
    exact fnSpecAt_topApiGpr hSig (topApiMcs_ge d _ (by simp [chainAddEpochSpec])) (by omega) (by omega)
      (fun rb => by simp only [chainAddEpochSpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by simp only [chainAddEpochSpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (d.chain_add_epoch_ok sfp ep ch ch' es pa sa)
  | 5 =>
    simp only [topApiSymAddr, topApiSymAddrHi, topApiStackOf, Nat.reduceEqDiff, ↓reduceIte] at hSig ⊢
    obtain ⟨rfl, ptr, st, pa, sa, rfl⟩ := hCall
    have hccEq : cc = ProofLib.Arm64.V4.aapcs64CallConv 1 0 0 0 false := by
      rw [topApi_cc_4] at hCc; exact (Option.some.inj hCc).symm
    subst hccEq
    exact fnSpecAt_topApiGpr hSig (topApiMcs_ge d _ (by simp [dropGlueSpec])) (by omega) (by omega)
      (fun rb => by simp only [dropGlueSpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by simp only [dropGlueSpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (d.drop_states_ok ptr st pa sa)
  | 6 =>
    simp only [topApiSymAddr, topApiSymAddrHi, topApiStackOf, Nat.reduceEqDiff, ↓reduceIte] at hSig ⊢
    obtain ⟨rfl, ovp, sfp, dq, st, pa, sa, rfl⟩ := hCall
    have hccEq : cc = ProofLib.Arm64.V4.aapcs64CallConv 2 0 0 0 false := by
      rw [topApi_cc_6] at hCc; exact (Option.some.inj hCc).symm
    subst hccEq
    exact fnSpecAt_topApiGpr hSig (topApiMcs_ge d _ (by simp [pqRatchetEncodeToVecSpec])) (by omega) (by omega)
      (fun rb => by simp only [pqRatchetEncodeToVecSpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by simp only [pqRatchetEncodeToVecSpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (d.encode_to_vec_ok ovp sfp dq st pa sa)
  | 7 =>
    simp only [topApiSymAddr, topApiSymAddrHi, topApiStackOf, Nat.reduceEqDiff, ↓reduceIte] at hSig ⊢
    obtain ⟨rfl, ptr, st, pa, sa, rfl⟩ := hCall
    have hccEq : cc = ProofLib.Arm64.V4.aapcs64CallConv 1 0 0 0 false := by
      rw [topApi_cc_4] at hCc; exact (Option.some.inj hCc).symm
    subst hccEq
    exact fnSpecAt_topApiGpr hSig (topApiMcs_ge d _ (by simp [dropGlueSpec])) (by omega) (by omega)
      (fun rb => by simp only [dropGlueSpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by simp only [dropGlueSpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (d.drop_pq_state_ok ptr st pa sa)
  | 8 =>
    simp only [topApiSymAddr, topApiSymAddrHi, topApiStackOf, Nat.reduceEqDiff, ↓reduceIte] at hSig ⊢
    obtain ⟨rfl, sfp, sp, st, pa, sa, rfl⟩ := hCall
    have hccEq : cc = ProofLib.Arm64.V4.aapcs64Sret 1 := by
      rw [topApi_cc_1] at hCc; exact (Option.some.inj hCc).symm
    subst hccEq
    exact fnSpecAt_topApiSret1 hSig (topApiMcs_ge d _ (by simp [statesIntoPbSpec]))
      (fun rb => by simp only [statesIntoPbSpec, topApiRegsOf]; exact Entails.rfl)
      (fun rb _ => by simp only [statesIntoPbSpec, topApiRegsOf]; exact Entails.rfl)
      (d.states_into_pb_ok sfp sp st pa sa)
  | 9 =>
    simp only [topApiSymAddr, topApiSymAddrHi, topApiStackOf, Nat.reduceEqDiff, ↓reduceIte] at hSig ⊢
    obtain ⟨rfl, sp, akp, dqa, ak, dir, cp, pa, sa, rfl⟩ := hCall
    have hccEq : cc = ProofLib.Arm64.V4.aapcs64CallConv 6 1 0 0 false := by
      rw [topApi_cc_11] at hCc; exact (Option.some.inj hCc).symm
    subst hccEq
    exact fnSpecAt_topApiGpr hSig (topApiMcs_ge d _ (by simp [chainNewSpec])) (by omega) (by omega)
      (fun rb => by simp only [chainNewSpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by simp only [chainNewSpec, topApiRegsOf, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (d.chain_new_ok sp akp dqa ak dir cp pa sa)
  | 10 =>
    simp only [topApiSymAddr, topApiSymAddrHi, topApiStackOf, Nat.reduceEqDiff, ↓reduceIte] at hSig ⊢
    obtain ⟨rfl, op, sfp, mp, dqm, st, msg, pa, sa, hwf, rfl⟩ := hCall
    have hccDef : cc = {
      argLocs := [.x 0, .x 1, .x 2, .v 0, .v 1, .v 2, .v 3],
      retLocs := [],
      preservedLocs := ProofLib.Arm64.V4.Arm64Loc.aapcs64Preserved,
      argTys := [.int .w64, .int .w64, .int .w64, .v128, .v128, .v128, .v128],
      retTys := [],
      stackAlign := 16,
      callerReturnSlot := false } := by
      rw [topApi_cc_12] at hCc; exact (Option.some.inj hCc).symm
    subst hccDef
    refine fnSpecAt_of_abiCallOk_seam hSig (topApiMcs_ge d _ (by simp [statesRecvCt1AckByteSpec]))
      (fun rb => by simp [topApiV4StatesRecvSpec, readCallConvArgs, Arm64Loc.readMachineRegs, MachineRegs.readGpr, topApiRegsOf, statesRecvCt1AckByteSpec]; exact Entails.rfl)
      (fun rb rb' _ => by simp [topApiV4StatesRecvSpec, readCallConvArgs, readCallConvRets, Arm64Loc.readMachineRegs, MachineRegs.readGpr, topApiRegsOf, statesRecvCt1AckByteSpec]; exact Entails.rfl)
      (d.states_recv_ok op sfp mp dqm st msg pa sa hwf)
  | _ + 11 => exact False.elim hCall

/-- External environment soundness for all 21 live callees of `spqr::recv`. -/
theorem topApiExtSound (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m) :
    Arm64ExtSound onExit ctx (topApiExt F K pl m d) (topApiStackOf d) .sysv := by
  intro sym cId cc sig spec hCall hCc hSig
  dsimp only [topApiExt, topApiCalls] at hCall hCc
  cases hle : decide (sym ≤ 12)
  · rw [hle] at hCall
    have hGt : ¬ sym ≤ 12 := of_decide_eq_false hle
    exact topApiExtSoundHi F K m d sym hGt cId cc sig spec hCall hCc hSig
  · rw [hle] at hCall
    exact topApiExtSoundLo F K m d sym cId cc sig spec hCall hCc hSig

private theorem spqrTopRecv_l1_noTls :
    ProofLib.Arm64.V4.fnUsesTlsBase spqrTopRecv_l1 = false := by
  decide +kernel

private theorem spqrTopRecv_l2_cc :
    spqrTopRecv_ccTable.lookup spqrTopRecv_l2.cc = some spqrTopRecv_cc := by
  have h1 : spqrTopRecv_l2.cc = spqrTopRecv_l1.cc :=
    (ProofLib.V4.L2.raiseFn_meta .erased spqrTopRecv_l1 ProofLib.V4.L2.L2Hints.default).1
  rw [h1]
  decide +kernel

private theorem spqrTopRecv_chunks_off0 :
    (ProofLib.Arm64.V4.frameChunkAllocaOffAux (-↑spqrTopRecv_hints.frameSize) 0
      spqrTopRecv_hints.chunks).getD (-↑spqrTopRecv_hints.frameSize) = -(4992 : Int) := by
  decide +kernel

private def topApiExpectedTargetLo : SymId → Option AtomSep.ObjLink.TargetRef
  | 1 => some (.sym spqrDecodeStateSym false)
  | 2 => some (.sym extMemcpySym false)
  | 3 => some (.sym spqrChainFromPbSym false)
  | 4 => some (.atom chainRecvKeyAtom.id 0)
  | 5 => some (.atom dropChainAtom.id 0)
  | 7 => some (.sym rustDeallocSym false)
  | 8 => some (.atom dropOptChainPbAtom.id 0)
  | 9 => some (.atom dropSliceEpochPbAtom.id 0)
  | 10 => some (.atom dropGluePbInnerStateAtom.id 0)
  | 12 => some (.atom spqrInitInnerAtom.id 0)
  | _ => none

private def topApiExpectedTargetHi (sym : SymId) : Option AtomSep.ObjLink.TargetRef :=
  match sym - 13 with
  | 0 => some (.atom chainFromAtom.id 0)
  | 1 => some (.sym spqrChainIntoPbSym false)
  | 2 => some (.atom msgDeserializeAtom.id 0)
  | 3 => some (.sym spqrStatesFromPbSym false)
  | 4 => some (.sym spqrChainAddEpochSym false)
  | 5 => some (.atom dropGlueStatesAtom.id 0)
  | 6 => some (.atom pqRatchetEncodeToVecAtom.id 0)
  | 7 => some (.atom dropGluePqRatchetStatePbAtom.id 0)
  | 8 => some (.sym spqrStatesIntoPbSym false)
  | 9 => some (.atom chainNewAtom.id 0)
  | 10 => some (.atom statesRecvAtom.id 0)
  | _ => none

private def topApiExpectedTarget (sym : SymId) : Option AtomSep.ObjLink.TargetRef :=
  match decide (sym ≤ 12) with
  | true => topApiExpectedTargetLo sym
  | false => topApiExpectedTargetHi sym

private theorem spqrTopRecv_callees_all_ok :
    spqrTopRecv_hints.callees.all (fun desc =>
      desc.flavor == .sysv && desc.addend == 0 && desc.sym != 100 &&
      topApiExpectedTarget desc.sym == some desc.target) = true := by
  decide +kernel

private theorem topApiExpectedTarget_sound (pl : LinkPlacement) (sym : SymId)
    (t : AtomSep.ObjLink.TargetRef) (hNe100 : sym ≠ 100)
    (ht : topApiExpectedTarget sym = some t) :
    pl.isUndefWeakTarget t = false ∧ pl.targetBase t = topApiSymAddr pl sym := by
  unfold topApiExpectedTarget at ht
  unfold topApiSymAddr
  simp only [hNe100, ↓reduceIte]
  cases hle : decide (sym ≤ 12)
  · rw [hle] at ht
    simp only at ht ⊢
    have hGt : ¬ sym ≤ 12 := of_decide_eq_false hle
    have hSymEq : sym = (sym - 13) + 13 := (Nat.sub_add_cancel (Nat.lt_of_not_le hGt)).symm
    generalize hk : sym - 13 = k at hSymEq
    subst hSymEq
    unfold topApiExpectedTargetHi at ht
    unfold topApiSymAddrHi
    rw [Nat.add_sub_cancel] at ht ⊢
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      cases ht
      exact ⟨rfl, by simp only [AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]⟩
    | _ + 11 => cases ht
  · rw [hle] at ht
    simp only at ht ⊢
    have hLe : sym ≤ 12 := of_decide_eq_true hle
    unfold topApiExpectedTargetLo at ht
    unfold topApiSymAddrLo
    match sym with
    | 1 | 2 | 3 | 4 | 5 | 7 | 8 | 9 | 10 | 12 =>
      cases ht
      exact ⟨rfl, by simp only [AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]⟩
    | 0 | 6 | 11 => cases ht
    | _ + 13 => exact absurd hLe (by dsimp [SymId] at *; omega)

private theorem topApi_callee_desc_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrTopApiDeps F K onExit pl ctx m)
    (desc : ProofLib.Arm64.V4.Arm64AtomCalleeDesc)
    (hDesc : desc ∈ spqrTopRecv_hints.callees) :
    pl.isUndefWeakTarget desc.target = false ∧
    desc.flavor = .sysv ∧
    pl.resolveTarget desc.target desc.addend = topApiSymAddr pl desc.sym ∧
    topApiStackOf d desc.sym = topApiMcs d := by
  have hall := List.all_eq_true.mp spqrTopRecv_callees_all_ok desc hDesc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hall
  obtain ⟨⟨⟨hFlavB, hAdd⟩, hNe100⟩, hTgt⟩ := hall
  have hFlav : desc.flavor = .sysv := by
    cases h : desc.flavor with
    | sysv => rfl
    | fixedX18 => rw [h] at hFlavB; exact absurd hFlavB (by decide)
    | goInternal => rw [h] at hFlavB; exact absurd hFlavB (by decide)
  obtain ⟨hWeak, hBase⟩ := topApiExpectedTarget_sound pl desc.sym desc.target hNe100 hTgt
  refine ⟨hWeak, hFlav, ?_, ?_⟩
  · simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, hAdd, hBase]
    have h0 : BitVec.ofInt 64 0 = 0#64 := rfl
    rw [h0, BitVec.add_zero]
  · unfold topApiStackOf
    simp only [hNe100, ↓reduceIte]

private theorem topApi_dataRef_ok {pl : LinkPlacement}
    {envCtx : Arm64EnvCtx} (hSym : envCtx.symAddr = topApiSymAddr pl)
    (desc : ProofLib.Arm64.V4.Arm64DataRefDesc)
    (hDesc : desc ∈ spqrTopRecv_hints.dataRefs) :
    envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
      pl.resolveTarget desc.target desc.addend := by
  dsimp only [spqrTopRecv_hints] at hDesc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hDesc
  rw [hSym]
  rcases hDesc with rfl | rfl | rfl
  · simp only [topApiSymAddr, topApiSymAddrLo, AtomSep.ObjLink.LinkPlacement.resolveTarget,
      AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero, Nat.reduceEqDiff, ↓reduceIte]; rfl
  · simp only [topApiSymAddr, topApiSymAddrLo, AtomSep.ObjLink.LinkPlacement.resolveTarget,
      AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero, Nat.reduceEqDiff, ↓reduceIte]; rfl
  · simp only [topApiSymAddr, topApiSymAddrLo, AtomSep.ObjLink.LinkPlacement.resolveTarget,
      AtomSep.ObjLink.LinkPlacement.targetBase, Nat.reduceEqDiff, ↓reduceIte]; rfl

private theorem topApiAbOk_of_layoutMin {minSp : Nat} {ab : AllocaId → BitVec 64}
    (hLay : FrameChunksAbLayoutMin minSp spqrTopRecv_hints.frameSize spqrTopRecv_hints.chunks ab)
    (hGt : spqrTopRecv_hints.frameSize < minSp) (hMax : minSp ≤ 0xfffffffffffffff0) :
    TopApiAbOk ab := by
  obtain ⟨sp0, hAl, hMin, rfl⟩ := hLay
  have hGe : minSp ≤ sp0.toNat := hMin hMax
  have hSub : ProofLib.Arm64.V4.frameChunksAb sp0 spqrTopRecv_hints.frameSize spqrTopRecv_hints.chunks 0 =
      sp0 - BitVec.ofNat 64 4992 := by
    unfold ProofLib.Arm64.V4.frameChunksAb
    rw [spqrTopRecv_chunks_off0]
    have hNeg : ProofLib.V4.L1.intToBv64 (-(4992 : Int)) = -(BitVec.ofNat 64 4992) := by decide
    change sp0 + ProofLib.V4.L1.intToBv64 (-(4992 : Int)) = sp0 - BitVec.ofNat 64 4992
    rw [hNeg, ← BitVec.sub_eq_add_neg]
  have hFrameEq : spqrTopRecv_hints.frameSize = 4992 := rfl
  have hSpLt : sp0.toNat < 2 ^ 64 := sp0.isLt
  have hToNat : (sp0 - BitVec.ofNat 64 4992).toNat = sp0.toNat - 4992 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  unfold TopApiAbOk
  rw [hSub]
  refine ⟨?_, ?_, ?_⟩
  · intro hEq
    have h0 := congrArg BitVec.toNat hEq
    rw [hToNat] at h0; simp at h0; omega
  · rw [hToNat]; omega
  · rw [hToNat]; omega

/-- Linked `MidProg` theorem for `spqr::recv` (`topApiProg`, `topApiExt`, `topApiStackOf`). -/
theorem topApiProgLinked (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (hpl : SpqrTopApiPlacement pl)
    (hcode : ctx ⊢ SpqrTopApiCodeCtx pl) :
    Arm64ProgLinked onExit ctx topApiProg (topApiExt F K pl m d) (topApiStackOf d) .sysv := by
  have hExtSound := topApiExtSound F K m d
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) (cc := spqrTopRecv_cc)
    spqrTopRecv_l2_cc ?_
  intro envCtx hSym hInd hCc hEnvCalls
  have hCodeAtom : ctx ⊢ CodeAtomLoaded spqrRecvAtom pl :=
    Entails.trans hcode (AtomSep.sepConj_elim_left _ _)
  have hVen : ctx ⊢ AtomLiveVeneersLoaded spqrRecvAtom spqrTopRecv_hints pl :=
    topApiLiveVeneers_of_placement hpl
  have hLowerL1 :
      Arm64AbiLowerSoundTermNoTpidrWithMin onExit (pl.atomAddr spqrRecvAtom.id) ctx envCtx
        spqrTopRecv_cc (spqrTopRecv_hints.frameSize + topApiMcs d) .sysv
        (FrameChunksAbLayoutMin (spqrTopRecv_hints.frameSize + topApiMcs d)
          spqrTopRecv_hints.frameSize spqrTopRecv_hints.chunks)
        spqrTopRecv_l1 :=
    arm64AtomBridge_abiLowerSoundTermNoTpidrWith_minSp_liveVeneers onExit spqrRecvAtom pl ctx
      spqrTopRecv_ccTable spqrTopRecv_cc spqrTopRecv_hints spqrTopRecv_l1 envCtx
      (topApiMcs d) (fun _ => topApiMcs d) rfl (fun _ hl => hl) spqrTopRecv_l1_noTls hCodeAtom hVen
      spqrTopRecv_atom_ok (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig spec hDesc hCcL hSigL hCallL => by
        obtain ⟨hWeak, hFlav, hAddr, hStk⟩ := topApi_callee_desc_ok d desc hDesc
        refine ⟨hWeak, ?_⟩
        rw [hAddr]
        exact hEnvCalls desc.sym desc.ccId calleeCc sig spec hCcL
          (by rw [hStk, ← hFlav]; exact hSigL) hCallL)
      (fun desc hDesc => topApi_dataRef_ok hSym desc hDesc)
  have hPersEmp : arm64V4Arch.logic.Persistent arm64V4Arch.logic.emp :=
    ProofLib.V4.pers_emp_persistent arm64V4Arch.logic
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased arm64V4Arch.logic.emp
      hPersEmp spqrTopRecv_l2 spqrTopRecv_l1 :=
    ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased arm64V4Arch.logic.emp hPersEmp
      spqrTopRecv_l1 ProofLib.V4.L2.L2Hints.default
      (by intro _ _ h; simp [ProofLib.V4.L2.L2Hints.default] at h)
      (by intro _ _ h; simp [ProofLib.V4.L2.rawTableLookup, ProofLib.V4.L2.L2Hints.default] at h)
  have hAllocEq : spqrTopRecv_l2.allocas = spqrTopRecv_l1.allocas :=
    (ProofLib.V4.L2.raiseFn_meta .erased spqrTopRecv_l1 ProofLib.V4.L2.L2Hints.default).2.2
  have hCtxEmp : ctx ⊢ arm64V4Arch.logic.emp := by
    change ctx ⊢ emp
    sep_frame
  have hLowerL2 :
      Arm64AbiLowerSoundTermNoTpidrWithMin onExit (pl.atomAddr spqrRecvAtom.id) ctx envCtx
        spqrTopRecv_cc (spqrTopRecv_hints.frameSize + topApiMcs d) .sysv
        (FrameChunksAbLayoutMin (spqrTopRecv_hints.frameSize + topApiMcs d)
          spqrTopRecv_hints.frameSize spqrTopRecv_hints.chunks)
        spqrTopRecv_l2 :=
    Arm64AbiLowerSoundTermNoTpidrWithMin.of_refines hAllocEq hCtxEmp hRef hLowerL1
  have hLowerAbOk :
      Arm64AbiLowerSoundTermNoTpidrWithMin onExit (pl.atomAddr spqrRecvAtom.id) ctx envCtx
        spqrTopRecv_cc (spqrTopRecv_hints.frameSize + topApiMcs d) .sysv TopApiAbOk spqrTopRecv_l2 := by
    intro tp rb cap post tailPost hSpAl hCap hSpGe
    obtain ⟨ab, hLay, hReach⟩ := hLowerL2 tp rb cap post tailPost hSpAl hCap hSpGe
    have hSpMax : rb.sp.toNat ≤ 0xfffffffffffffff0 := by
      have hLt := rb.sp.isLt; omega
    have hPos := topApiMcs_pos d
    exact ⟨ab, topApiAbOk_of_layoutMin hLay (by omega) (by omega), hReach⟩
  have hStackEq : topApiStackOf d topApiEntrySym = spqrTopRecv_hints.frameSize + topApiMcs d :=
    topApi_stackNeed_eq d
  rw [hStackEq]
  exact hLowerAbOk.to_with ⟨fun _ => 16#64, by decide, by decide, by decide⟩

/-! ## 3. Shared V5 Environment, Frame Postcondition, & Alloca Helpers -/

/-- Ambient proof context for `spqrTopRecv_l2` (`spqr::recv`). -/
structure TopApiVDecEnv (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl)
    (d : SpqrTopApiDeps F K onExit pl ctx m) where
  ab : AllocaId → BitVec 64
  hab : TopApiAbOk ab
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

/-- Target `spqrRecvSpec` instantiated with `e`. -/
@[expose] def TopApiVDecEnv.spec (e : TopApiVDecEnv F K m d) : AbiSpec :=
  spqrRecvSpec F K m.Heap m.Block e.stateVecPtr e.msgVecPtr e.sretPtr e.dqSt e.dqMsg
    e.stateBs e.msgBs e.extraPre e.extraPre e.physAvail e.slotsAvail
    (recvPhysNeed d e.stateBs e.msgBs) (recvSlotsNeed d e.stateBs e.msgBs) (recvStackNeed d)

/-- Persistent + framed caller state carried across all blocks of `spqr::recv`. -/
@[expose] def TopApiVDecEnv.frame (e : TopApiVDecEnv F K m d) : SepProp :=
  ctx ∗
  SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
  SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
  e.extraPre

/-- Core postcondition of `spqr::recv` (matching `spqrRecvSpec.post`). -/
@[expose] def TopApiVDecEnv.post (e : TopApiVDecEnv F K m d) : SepProp :=
  ∃ₛ (pa' sa' : Nat),
    ⌜e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa' ∧
      e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa'⌝ ∗
    e.frame ∗
    RecvResultOwn m.Block e.sretPtr .full
      (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
    m.Heap pa' sa'

/-- V5 return postcondition matching `abiCallOk_of_wpProgCall_sret_first` + `prog_inline`. -/
abbrev TopApiVDecEnv.retPost (e : TopApiVDecEnv F K m d) : List Val → SepProp :=
  fun rets => |==> (allocaRes spqrTopRecv_l2.allocas e.ab ∗
    matchGprList 0 rets fun _ => e.post)

/-- Bundled V5 `MidBlockCtx` for `spqrTopRecv_l2`. -/
abbrev TopApiVDecEnv.ctxBlock (e : TopApiVDecEnv F K m d) : MidBlockCtx arm64V4Arch .erased where
  prog := topApiProg
  ext := topApiExt F K pl m d
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := spqrTopRecv_l2
  ab := e.ab
  post := e.retPost
  tailPost := e.retPost

/-- V5 block-WP shorthand pinned to `spqrTopRecv_l2`, `topApiExt`, and `e`. -/
abbrev TopApiWP (e : TopApiVDecEnv F K m d)
    (b : BlockId) (args : List Val) : SepProp :=
  e.ctxBlock.wpBlk b args

/-- V5 block-reachability shorthand (`P ⊢ TopApiWP e b args`). -/
abbrev TopApiReaches (e : TopApiVDecEnv F K m d)
    (b : BlockId) (args : List Val) (P : SepProp) : Prop :=
  P ⊢ TopApiWP e b args

theorem TopApiReaches.conseq {e : TopApiVDecEnv F K m d} {b : BlockId} {args : List Val}
    {P P' : SepProp} (h : P ⊢ P') (hk : TopApiReaches e b args P') :
    TopApiReaches e b args P :=
  Entails.trans h hk

theorem TopApiVDecEnv.ab0_ok (e : TopApiVDecEnv F K m d) :
    e.ab0 ≠ 0#64 ∧ e.ab0.toNat % 8 = 0 ∧ e.ab0.toNat + 4896 < 2 ^ 64 :=
  ⟨e.hab.1, by have := e.hab.2.1; dsimp only [TopApiVDecEnv.ab0]; omega, e.hab.2.2⟩

theorem TopApiVDecEnv.ab0_bnd (e : TopApiVDecEnv F K m d) :
    e.ab0.toNat + 4896 ≤ 2 ^ 64 :=
  Nat.le_of_lt e.hab.2.2

theorem TopApiVDecEnv.ab0_off_nz (e : TopApiVDecEnv F K m d) (off : Nat) (h : off ≤ 4896) :
    e.ab0 + BitVec.ofNat 64 off ≠ 0#64 := by
  have ⟨hnz, _, hb⟩ := e.ab0_ok
  intro heq
  have h0 : (e.ab0 + BitVec.ofNat 64 off).toNat = 0 := by rw [heq]; rfl
  have hnz' : 0 < e.ab0.toNat := Nat.pos_of_ne_zero fun hz =>
    hnz (BitVec.eq_of_toNat_eq (by simpa using hz))
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h0
  omega

theorem TopApiVDecEnv.ab0_off_al8 (e : TopApiVDecEnv F K m d) (off : Nat)
    (hal : off % 8 = 0) (h : off ≤ 4896) :
    (e.ab0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have ⟨_, ha, hb⟩ := e.ab0_ok
  have h1 : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat]; omega
  have hsum : (e.ab0 + BitVec.ofNat 64 off).toNat = e.ab0.toNat + off := by
    rw [BitVec.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  rw [hsum]; omega

theorem TopApiVDecEnv.ab0_off_bnd (e : TopApiVDecEnv F K m d) (off sz : Nat)
    (h : off + sz ≤ 4896) :
    (e.ab0 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have ⟨_, _, hb⟩ := e.ab0_ok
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

/-- ADRP+ADD recombination helper for V5 `L2` symbol address arithmetic. -/
theorem adrp_add_eq (p : BitVec 64) :
    (p &&& 0xfffffffffffff000#64) + (p &&& 0xfff#64) = p := by
  bv_solve

/-- 128-bit store helper for `Ok { state := [], key := none }` (cap=0, ptr=1). -/
theorem topApi_leBytes128_ok_empty :
    leBytes128 0x10000000000000000#128 = leBytes64 0#64 ++ leBytes64 1#64 := by
  decide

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

theorem spqrTopRecv_l2_allocas :
    spqrTopRecv_l2.allocas = [{ size := 4896, align := 16 }] :=
  (ProofLib.V4.L2.raiseFn_meta .erased spqrTopRecv_l1 ProofLib.V4.L2.L2Hints.default).2.2

/-- Finish at block `B51` (`.ret []`) once `RecvResultOwn`, reclaimed `ptsToUninit e.ab0 4896`,
`m.Heap pa' sa'`, and `e.frame` are assembled. -/
theorem exit_b51 (e : TopApiVDecEnv F K m d) {pa' sa' : Nat}
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa')
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa') :
    (e.frame ∗ ptsToUninit e.ab0 4896 ∗
      RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
      m.Heap pa' sa') ⊢ TopApiWP e 51 [] := by
  prog_enter
  dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, TopApiVDecEnv.retPost]
  refine Entails.trans ?_ (bupd_intro _)
  rw [spqrTopRecv_l2_allocas]
  dsimp only [allocaRes, ProofLib.Arm64.V4.allocaResAux, matchGprList, TopApiVDecEnv.post]
  have habBnd : (e.ab 0).toNat + 4896 ≤ 2 ^ 64 := e.ab0_bnd
  have hp : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa' ∧
      e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa' := ⟨hpa, hsa⟩
  refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ pa'))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ sa'))
  sep_frame

/-- Absorb a `|==>` update on the LHS when finishing at block `B51` (`.ret []`). -/
theorem exit_b51_bupd (e : TopApiVDecEnv F K m d) {P : SepProp} {pa' sa' : Nat}
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa')
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa')
    (h : P ⊢ |==> (e.frame ∗ ptsToUninit e.ab0 4896 ∗
      RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
      m.Heap pa' sa')) :
    P ⊢ TopApiWP e 51 [] := by
  prog_enter
  dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, TopApiVDecEnv.retPost,
    ProofLib.V4.envGetList, List.map]
  refine Entails.trans h (Entails.trans (AtomSep.bupd_mono ?_)
    (by rw [AtomSep.bupd_trans]; exact Entails.rfl))
  refine Entails.trans ?_ (bupd_intro _)
  rw [spqrTopRecv_l2_allocas]
  dsimp only [allocaRes, ProofLib.Arm64.V4.allocaResAux, matchGprList, TopApiVDecEnv.post]
  have habBnd : (e.ab 0).toNat + 4896 ≤ 2 ^ 64 := e.ab0_bnd
  have hp : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa' ∧
      e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa' := ⟨hpa, hsa⟩
  refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ pa'))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ sa'))
  sep_frame

end EnvHelpers

end LibsignalBinary.Proofs.Spqr.TopApiVDecBase
