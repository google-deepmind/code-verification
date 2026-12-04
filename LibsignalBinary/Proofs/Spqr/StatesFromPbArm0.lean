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
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import LibsignalBinary.Proofs.Spqr.StatesFromPbPack
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 0: `KeysUnsampled` (`StatesFromPbArm0`)

Proves jump-table Arm `0` (`0x0080`, `Some(InnerState::KeysUnsampled(v))`, 78 arm-local insns) in
`LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm0

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  emp_sepConj sepConj_mono_left sepConj_mono_right
  sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_intro_left
  ptsToUninit_add
)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (
  shiftStatesAt shiftStatesAt_addr flatMap_leBytes32_len statesCodeAtomLoaded_subslice
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator ProtoAuthenticator V1State States
  spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word ChunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn
  UnchunkedKeysUnsampledPBOwn OptProtoAuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedKeysUnsampledOwn StatesOwn StatesResultOwn
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  statesFromPbAtom SpqrStatesFromPbPlacement SpqrStatesFromPbDeps
  optAllocPhysCost optAllocSlotsCost inlineAuthPhysCost inlineAuthSlotsCost
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok
  add_ofNat_bound ofNat64_ne_nicheMinus1
  unpack_byteVec_front
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (
  reaches_bupd_in reaches_rw_in reaches_merge_uninit_in
  forget_u64 forget_optNiche_none reclaim_ite_buf
  cbz_zero_of_lt cbz_ne_zero cmn_minus1_beq_iff jump_join
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  statesFromPbPhysNeed statesFromPbSlotsNeed statesSubStackNeed
  CsStatesFrame StatesCalleeSavedSlots StatesPostGoal
  csStatesFrame_step csStatesFrame_call csStatesFrame_after_call
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (
  SretWritten SretBelow378 SretBelow230 OkStageOwn exec_ok_26d0
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (pack_tail_040)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (
  ArmEntryRegs ArmEntryBounds ClonedVecBuf
  merge_pb_uninit clonedVecBuf_empty clonedVecBuf_nonempty pack_cloned_byteVec
  split_stack_okStage materialize_bytes_in materialize_u64_in
  exec_err_07d4
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

private theorem with_cur_rb {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (hk : (rbCur : MachineRegs) → rbCur = rb → Reaches onExit pc (ctx ∗ regsOwn rbCur ∗ P) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  hk rb rfl

private theorem open_alloc_post_in {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {ctx : SepProp} {rbAl : MachineRegs} {P R : SepProp}
    {post : BitVec 64 → SepProp}
    (m : MallocngIface onExit pl) (req physAvail slotsAvail : Nat)
    (hperm : P ⊢
      (⌜rbAl.x0 ≠ 0#64 ∧ rbAl.x0.toNat % 16 = 0 ∧
          rbAl.x0.toNat + req ≤ USER_VA_LIMIT ∧
          rbAl.x0.toNat + req ≤ 2 ^ 64⌝ ∗
        ptsToUninit rbAl.x0 req ∗ m.Block rbAl.x0 req ∗
        m.Heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req)) ∗ R)
    (hk : ∀ dst : BitVec 64, dst = rbAl.x0 → dst ≠ 0#64 → dst.toNat + req ≤ 2 ^ 64 →
      Reaches onExit pc
        (ctx ∗ regsOwn rbAl ∗
          (ptsToUninit dst req ∗ m.Block dst req ∗
            m.Heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req)) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rbAl ∗ P) post := by
  refine Reaches.mono_pre
    (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rbAl) hperm)) ?_
  simp only [StatesFromPbUtil.pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun ⟨hne, _, _, hbnd⟩ => ?_
  exact hk rbAl.x0 rfl hne hbnd

private theorem arm0_pack_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (sretPtr dstRk dstMk epoch : BitVec 64) (a : ProtoAuthenticator)
    (rb : MachineRegs)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64)
    (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.KeysUnsampled) (u : V1State.Unchunked.KeysUnsampled)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108)
    (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28)
    (hpb : pb.innerState = some (.keysUnsampled v))
    (huc : v.uc = some u) (hauth : u.auth = some a) (hep : epoch = u.epoch)
    (hx20 : rb.x20 = 2#64) (hx18 : rb.x18 = BitVec.ofNat 64 a.rootKey.length)
    (hx9 : rb.x9 = dstRk) (hx12 : rb.x12 = BitVec.ofNat 64 a.rootKey.length)
    (hx30 : rb.x30 = BitVec.ofNat 64 a.macKey.length) (hx16 : rb.x16 = dstMk)
    (hx7 : rb.x7 = BitVec.ofNat 64 a.macKey.length) (hx13 : rb.x13 = epoch) :
    (SretWritten sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      (ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey)) ⊢
      StatesResultOwn (F := F) m.Block sretPtr .full
        (States.from_pb spqrPolyApi (spqrAuthApi F) pb) := by
  have hres : States.from_pb spqrPolyApi (spqrAuthApi F) pb =
      .ok (.keysUnsampled { uc := { epoch := u.epoch, auth := Authenticator.fromPb a } }) := by
    simp [States.from_pb, hpb,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.from_pb, huc,
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.from_pb, hauth,
      spqrAuthApi, Bind.bind, Except.bind, Functor.map, Except.map]
  rw [hres]
  have hs8_48 : (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hs20_24 : (sretPtr + 0x20#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hs8_56 : (sretPtr + 8#64).toNat + 0x38 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hrk := pack_cloned_byteVec m (sretPtr + 8#64) dstRk a.rootKey (by omega)
  have hmk := pack_cloned_byteVec m (sretPtr + 0x20#64) dstMk a.macKey hs20_24
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrk hmk
  have htail := pack_tail_040 sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918
    hs100 hs250 hs360 hs770
  dsimp only [SretWritten, SretBelow378, SretBelow230, StatesResultOwn, StatesOwn,
    UnchunkedKeysUnsampledOwn, AuthenticatorOwn, Authenticator.fromPb]
  simp only [hx20, hx18, hx9, hx12, hx30, hx16, hx7, hx13, hep,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sep_rw [htail]; sep_rw [hrk]; sep_rw [hmk]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply Carbon.sepExists_mono; intro tail
  refine Entails.trans
    (show _ ⊢ ⌜tail.length = 864⌝ ∗
      (ptsToU64 sretPtr .full 2#64 ∗
        ((SpqrByteVecOwn m.Block (sretPtr + 8#64) .full a.rootKey ∗
          SpqrByteVecOwn m.Block (sretPtr + 0x20#64) .full a.macKey) ∗
          ptsToU64 (sretPtr + 0x38#64) .full u.epoch) ∗
        ptsTo (sretPtr + 0x40#64) .full tail) by sep_perm) ?_
  apply Carbon.pure_sepConj_elim_left; intro htl
  refine pure_sepConj_intro_left ⟨hsret, htl⟩ (sepConj_mono_right _ (sepConj_mono_left _ ?_))
  exact pure_sepConj_intro_left hs8_56
    (sepConj_mono_left _ (pure_sepConj_intro_left hs8_48 Entails.rfl))

private def arm0Ok1578Words : List (BitVec 32) :=
  [0xb100059f#32, 0x54000680#32, 0xf94077e9#32, 0x52800054#32, 0xaa1c03e7#32, 0xaa1c03fe#32, 0xaa0c03f2#32,
   0x1400044f#32]

private def arm0Ok1578Atom : CodeAtom :=
  { id := { unit := "_spqr_arm0Ok1578", idx := 0 }, align := 4,
    bytes := arm0Ok1578Words.flatMap leBytes32, relocs := [] }

set_option maxRecDepth 65536 in
private theorem codeAtomLoaded_arm0Ok1578 {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded arm0Ok1578Atom (shiftStatesAt pl 0x1578#64) :=
  statesCodeAtomLoaded_subslice (off := 0x1578) (nw := 8) (by omega) rfl rfl
    (flatMap_leBytes32_len arm0Ok1578Words) (by decide) (by omega) (by decide)

private theorem arm0_ok_1578 {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr dstRk dstMk ptrMk : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.KeysUnsampled) (u : V1State.Unchunked.KeysUnsampled)
    (a : ProtoAuthenticator)
    (physAvail slotsAvail pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hpb : pb.innerState = some (.keysUnsampled v))
    (huc : v.uc = some u) (hauth : u.auth = some a)
    (hrk_max : a.rootKey.length ≤ MAX_MALLOC_REQ)
    (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx12 : rb.x12 = BitVec.ofNat 64 a.rootKey.length)
    (hx13 : rb.x13 = u.epoch)
    (hx16 : rb.x16 = dstMk)
    (hx19 : rb.x19 = sretPtr)
    (hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x360#64)
    (hx25 : rb.x25 = (rb0.sp - 0x980#64) + 0x250#64)
    (hx28 : rb.x28 = BitVec.ofNat 64 a.macKey.length)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1578#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0xe8 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0xe8#64) .full dstRk ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0xf0#64) 0x820 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0x918#64) .full ptrMk ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        ClonedVecBuf m dstRk a.rootKey ∗
        ClonedVecBuf m dstMk a.macKey ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  have hsp0_16 := hb.sp0_align16
  have hsp0_bnd := hb.sp0_bound
  have he8_bnd : ((rb0.sp - 0x980#64) + 0xe8#64).toNat + 8 ≤ 2 ^ 64 :=
    add_ofNat_bound hsp0_bnd (by decide)
  have hrk63 : a.rootKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hrk_max; omega
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x12 := BitVec.ofNat 64 a.rootKey.length,
        x13 := u.epoch, x16 := dstMk, x19 := sretPtr,
        x23 := (rb0.sp - 0x980#64) + 0x360#64, x25 := (rb0.sp - 0x980#64) + 0x250#64,
        x28 := BitVec.ofNat 64 a.macKey.length, x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
    cases rb; dsimp only at hsp hx12 hx13 hx16 hx19 hx23 hx25 hx28 hx29 ⊢
    subst hsp hx12 hx13 hx16 hx19 hx28
    rw [hx23, hx25, hx29]
  conv in regsOwn _ => rw [hrb]
  have hsub : ctx ⊢ CodeAtomLoaded arm0Ok1578Atom (shiftStatesAt pl 0x1578#64) :=
    hcode.trans codeAtomLoaded_arm0Ok1578
  have hcode_box : True ∧ (ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) := ⟨trivial, hcode⟩
  have hven27e8 := hpl.ven_states_from_pb 0x27e8 (by decide)
  clear hcode hpl
  rw [← shiftStatesAt_addr pl (id := arm0Ok1578Atom.id) 0x1578#64 0x0000#64 0x1578#64]
  sym_steps to 0x0004
  sym_branch hcond
  · exfalso
    exact ofNat64_ne_nicheMinus1 hrk63 ((cmn_minus1_beq_iff _).mp hcond)
  · sym_steps to 0x1158
    rw [shiftStatesAt_addr pl (id := arm0Ok1578Atom.id) 0x1578#64 0x1158#64 0x26d0#64]
    refine with_cur_rb fun rbCur hrbCur => ?_
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xe8#64) dstRk)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xe8 8 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xf0 0x820 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    rw [split_stack_okStage (rb0.sp - 0x980#64)]
    refine materialize_bytes_in ((rb0.sp - 0x980#64) + 0x94#64) 4 (by sep_frame; exact Entails.rfl) fun b94 hb94 => ?_
    refine materialize_u64_in ((rb0.sp - 0x980#64) + 0xa8#64) (by sep_frame; exact Entails.rfl) fun wa8 => ?_
    refine materialize_bytes_in ((rb0.sp - 0x980#64) + 0xbc#64) 4 (by sep_frame; exact Entails.rfl) fun bbc hbbc => ?_
    refine materialize_u64_in ((rb0.sp - 0x980#64) + 0xc0#64) (by sep_frame; exact Entails.rfl) fun wc0 => ?_
    refine materialize_u64_in ((rb0.sp - 0x980#64) + 0xd8#64) (by sep_frame; exact Entails.rfl) fun wd8 => ?_
    refine materialize_u64_in ((rb0.sp - 0x980#64) + 0xf0#64) (by sep_frame; exact Entails.rfl) fun wf0 => ?_
    refine materialize_bytes_in ((rb0.sp - 0x980#64) + 0x100#64) 0x148 (by sep_frame; exact Entails.rfl) fun s100 hs100 => ?_
    refine materialize_bytes_in ((rb0.sp - 0x980#64) + 0x250#64) 0x108 (by sep_frame; exact Entails.rfl) fun s250 hs250 => ?_
    refine materialize_bytes_in ((rb0.sp - 0x980#64) + 0x360#64) 0x30 (by sep_frame; exact Entails.rfl) fun s360 hs360 => ?_
    refine materialize_bytes_in ((rb0.sp - 0x980#64) + 0x770#64) 0x28 (by sep_frame; exact Entails.rfl) fun s770 hs770 => ?_
    have hcsCur : CsStatesFrame rb0 rbCur := by subst hrbCur; exact csStatesFrame_step hcsF _
    have hpackCur :
        (SretWritten sretPtr rbCur b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 ptrMk ∗
          (ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey)) ⊢
          StatesResultOwn (F := F) m.Block sretPtr .full
            (States.from_pb spqrPolyApi (spqrAuthApi F) pb) := by
      subst hrbCur
      exact arm0_pack_ok m sretPtr dstRk dstMk u.epoch a _
        b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 ptrMk pb v u
        hb.hsret_bnd hs100 hs250 hs360 hs770 hpb huc hauth rfl
        rfl rfl rfl rfl rfl rfl rfl rfl
    exact Reaches.mono_pre (by dsimp only [OkStageOwn]; sep_perm)
      (exec_ok_26d0 deps rb0 rbCur pbPtr sretPtr pb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 ptrMk
        (ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey)
        physAvail slotsAvail (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
        (statesSubStackNeed deps) pa sa hcode_box.2
        hven27e8 hb.hsp0 hb.hsp980 hb.hsret_al hb.hsret_bnd
        hb94 hbbc hs100 hs250 hs360 hs770
        hcsCur (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
        (by subst hrbCur; rfl) (by subst hrbCur; rfl) hpa hsa hpackCur)

private theorem arm0_ok_1554 {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr dstRk dstMk ptrMk : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.KeysUnsampled) (u : V1State.Unchunked.KeysUnsampled)
    (a : ProtoAuthenticator) (capMk physAvail slotsAvail pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hpb : pb.innerState = some (.keysUnsampled v)) (huc : v.uc = some u) (hauth : u.auth = some a)
    (hrk_max : a.rootKey.length ≤ MAX_MALLOC_REQ)
    (hmk_le : a.macKey.length ≤ capMk) (hcmk63 : capMk < 2 ^ 63)
    (hpmk_ne : ptrMk ≠ 0#64) (_hpmk_bnd : ptrMk.toNat + capMk ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx12 : rb.x12 = BitVec.ofNat 64 a.rootKey.length) (hx13 : rb.x13 = u.epoch)
    (hx16 : rb.x16 = dstMk) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = BitVec.ofNat 64 capMk) (hx21 : rb.x21 = u.epoch)
    (hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x360#64) (hx25 : rb.x25 = (rb0.sp - 0x980#64) + 0x250#64)
    (hx26 : rb.x26 = BitVec.ofNat 64 a.rootKey.length) (hx28 : rb.x28 = BitVec.ofNat 64 a.macKey.length)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1554#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0xe8 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0xe8#64) .full dstRk ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0xf0#64) 0x820 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0x918#64) .full ptrMk ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        (if capMk = 0 then emp else ptsTo ptrMk .full a.macKey ∗
          ptsToUninit (ptrMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block ptrMk capMk) ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  have hsp0_16 := hb.sp0_align16
  have hsp0_bnd := hb.sp0_bound
  have h918_bnd : ((rb0.sp - 0x980#64) + 0x918#64).toNat + 8 ≤ 2 ^ 64 :=
    add_ofNat_bound hsp0_bnd (by decide)
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by
    unfold statesSubStackNeed; omega
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x16 := dstMk, x19 := sretPtr,
        x20 := BitVec.ofNat 64 capMk, x21 := u.epoch,
        x23 := (rb0.sp - 0x980#64) + 0x360#64, x25 := (rb0.sp - 0x980#64) + 0x250#64,
        x26 := BitVec.ofNat 64 a.rootKey.length, x28 := BitVec.ofNat 64 a.macKey.length,
        x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
    cases rb; dsimp only at hsp hx16 hx19 hx20 hx21 hx23 hx25 hx26 hx28 hx29 ⊢
    subst hsp hx16 hx19 hx20 hx21 hx26 hx28
    rw [hx23, hx25, hx29]
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x1554
  sym_branch hcond
  · have hcmk0 : capMk = 0 := cbz_zero_of_lt (by omega) hcond
    simp only [hcmk0, ↓reduceIte, emp_sepConj]
    refine jump_join
      (arm0_ok_1578 deps rb0 _ pbPtr sretPtr dstRk dstMk ptrMk pb v u a
        physAvail slotsAvail pa sa hpl hcode hb hpb huc hauth hrk_max
        ?_ rfl hx12 hx13 rfl rfl rfl rfl rfl rfl hpa hsa)
      (by sep_perm)
    exact csStatesFrame_step hcsF _
  · have hcmk_ne : capMk ≠ 0 := cbz_ne_zero hcond
    have _hven := hpl.ven_states_from_pb 0x1568 (by decide)
    refine reaches_bupd_in (reclaim_ite_buf m ptrMk a.macKey capMk hmk_le (by omega))
      (by sep_frame; exact Entails.rfl) ?_
    simp only [hcmk_ne, ↓reduceIte]
    have h920_sub : ((rb0.sp - 0x980#64) + 0x920#64) - 8#64 = (rb0.sp - 0x980#64) + 0x918#64 := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    sym_steps to 0x1568
    sym_call (dealloc_no_refund_ok deps ptrMk capMk pa sa)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    sym_steps to 0x1578
    refine jump_join
      (arm0_ok_1578 deps rb0 _ pbPtr sretPtr dstRk dstMk ptrMk pb v u a
        physAvail slotsAvail pa sa hpl hcode hb hpb huc hauth hrk_max
        ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl hpa hsa)
      (by sep_perm)
    exact csStatesFrame_step hcs1 _

private theorem arm0_ok_1530 {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr dstRk dstMk ptrRk ptrMk : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.KeysUnsampled) (u : V1State.Unchunked.KeysUnsampled)
    (a : ProtoAuthenticator) (capRk capMk physAvail slotsAvail pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hpb : pb.innerState = some (.keysUnsampled v)) (huc : v.uc = some u) (hauth : u.auth = some a)
    (hrk_max : a.rootKey.length ≤ MAX_MALLOC_REQ)
    (hrk_le : a.rootKey.length ≤ capRk) (hcrk63 : capRk < 2 ^ 63)
    (hprk_ne : ptrRk ≠ 0#64) (_hprk_bnd : ptrRk.toNat + capRk ≤ 2 ^ 64)
    (hmk_le : a.macKey.length ≤ capMk) (hcmk63 : capMk < 2 ^ 63)
    (hpmk_ne : ptrMk ≠ 0#64) (hpmk_bnd : ptrMk.toNat + capMk ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx12 : rb.x12 = BitVec.ofNat 64 a.rootKey.length) (hx13 : rb.x13 = u.epoch)
    (hx16 : rb.x16 = dstMk) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = BitVec.ofNat 64 capMk) (hx21 : rb.x21 = u.epoch)
    (hx22 : rb.x22 = BitVec.ofNat 64 capRk) (hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x360#64)
    (hx24 : rb.x24 = ptrRk) (hx25 : rb.x25 = (rb0.sp - 0x980#64) + 0x250#64)
    (hx26 : rb.x26 = BitVec.ofNat 64 a.rootKey.length) (hx28 : rb.x28 = BitVec.ofNat 64 a.macKey.length)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1530#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0xe8 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0xe8#64) .full dstRk ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0xf0#64) 0x820 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0x918#64) .full ptrMk ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        (if capRk = 0 then emp else ptsTo ptrRk .full a.rootKey ∗
          ptsToUninit (ptrRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block ptrRk capRk) ∗
        (if capMk = 0 then emp else ptsTo ptrMk .full a.macKey ∗
          ptsToUninit (ptrMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block ptrMk capMk) ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by
    unfold statesSubStackNeed; omega
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x16 := dstMk, x19 := sretPtr,
        x20 := BitVec.ofNat 64 capMk, x21 := u.epoch, x22 := BitVec.ofNat 64 capRk,
        x23 := (rb0.sp - 0x980#64) + 0x360#64, x24 := ptrRk,
        x25 := (rb0.sp - 0x980#64) + 0x250#64,
        x26 := BitVec.ofNat 64 a.rootKey.length, x28 := BitVec.ofNat 64 a.macKey.length,
        x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
    cases rb; dsimp only at hsp hx16 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx28 hx29 ⊢
    subst hsp hx16 hx19 hx20 hx21 hx22 hx24 hx26 hx28
    rw [hx23, hx25, hx29]
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x1530
  sym_branch hcond
  · have hcrk0 : capRk = 0 := cbz_zero_of_lt (by omega) hcond
    simp only [hcrk0, ↓reduceIte, emp_sepConj]
    refine jump_join
      (arm0_ok_1554 deps rb0 _ pbPtr sretPtr dstRk dstMk ptrMk pb v u a
        capMk physAvail slotsAvail pa sa hpl hcode hb hpb huc hauth hrk_max
        hmk_le hcmk63 hpmk_ne hpmk_bnd
        ?_ rfl hx12 hx13 rfl rfl rfl rfl rfl rfl rfl rfl rfl hpa hsa)
      (by sep_perm)
    exact csStatesFrame_step hcsF _
  · have hcrk_ne : capRk ≠ 0 := cbz_ne_zero hcond
    have _hven := hpl.ven_states_from_pb 0x1544 (by decide)
    refine reaches_bupd_in (reclaim_ite_buf m ptrRk a.rootKey capRk hrk_le (by omega))
      (by sep_frame; exact Entails.rfl) ?_
    simp only [hcrk_ne, ↓reduceIte]
    sym_steps to 0x1544
    sym_call (dealloc_no_refund_ok deps ptrRk capRk pa sa)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    sym_steps to 0x1554
    refine jump_join
      (arm0_ok_1554 deps rb0 _ pbPtr sretPtr dstRk dstMk ptrMk pb v u a
        capMk physAvail slotsAvail pa sa hpl hcode hb hpb huc hauth hrk_max
        hmk_le hcmk63 hpmk_ne hpmk_bnd
        ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpa hsa)
      (by sep_perm)
    exact csStatesFrame_step hcs1 _

private theorem arm0_copy_mk_14cc {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr dstRk dstMk ptrRk ptrMk : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.KeysUnsampled) (u : V1State.Unchunked.KeysUnsampled)
    (a : ProtoAuthenticator) (capRk capMk physAvail slotsAvail pa2 sa2 : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hpb : pb.innerState = some (.keysUnsampled v)) (huc : v.uc = some u) (hauth : u.auth = some a)
    (hrk_max : a.rootKey.length ≤ MAX_MALLOC_REQ) (hmk_max : a.macKey.length ≤ MAX_MALLOC_REQ)
    (hmk_ne : a.macKey.length ≠ 0) (hdst_ne : dstMk ≠ 0#64) (hdst_bnd : dstMk.toNat + a.macKey.length ≤ 2 ^ 64)
    (hrk_le : a.rootKey.length ≤ capRk) (hcrk63 : capRk < 2 ^ 63)
    (hprk_ne : ptrRk ≠ 0#64) (_hprk_bnd : ptrRk.toNat + capRk ≤ 2 ^ 64)
    (hmk_le : a.macKey.length ≤ capMk) (hcmk63 : capMk < 2 ^ 63)
    (hpmk_ne : ptrMk ≠ 0#64) (hpmk_bnd : ptrMk.toNat + capMk ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx0 : rb.x0 = dstMk)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = BitVec.ofNat 64 capMk) (hx21 : rb.x21 = u.epoch)
    (hx22 : rb.x22 = BitVec.ofNat 64 capRk) (hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x360#64)
    (hx24 : rb.x24 = ptrRk) (hx25 : rb.x25 = (rb0.sp - 0x980#64) + 0x250#64)
    (hx26 : rb.x26 = BitVec.ofNat 64 a.rootKey.length)
    (hx28 : rb.x28 = BitVec.ofNat 64 a.macKey.length) (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤ pa2)
    (hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa2) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x14cc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0xe8 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0xe8#64) .full dstRk ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0xf0#64) 0x820 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0x918#64) .full ptrMk ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        (if capRk = 0 then emp else ptsTo ptrRk .full a.rootKey ∗
          ptsToUninit (ptrRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block ptrRk capRk) ∗
        ptsTo ptrMk .full a.macKey ∗
        ptsToUninit (ptrMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block ptrMk capMk ∗
        ptsToUninit dstMk a.macKey.length ∗ m.Block dstMk a.macKey.length ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa2 sa2)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound
  have h918_bnd : ((rb0.sp - 0x980#64) + 0x918#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hmk63 : a.macKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hmk_max; omega
  have hcmk_ne : capMk ≠ 0 := by omega
  have _hven_mc := hpl.ven_states_from_pb 0x14dc (by decide)
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x0 := dstMk, x19 := sretPtr,
        x20 := BitVec.ofNat 64 capMk, x21 := u.epoch, x22 := BitVec.ofNat 64 capRk,
        x23 := (rb0.sp - 0x980#64) + 0x360#64, x24 := ptrRk, x25 := (rb0.sp - 0x980#64) + 0x250#64,
        x26 := BitVec.ofNat 64 a.rootKey.length,
        x28 := BitVec.ofNat 64 a.macKey.length, x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
    cases rb; dsimp only at hsp hx0 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx28 hx29 ⊢
    subst hsp hx0 hx19 hx20 hx21 hx22 hx24 hx26 hx28; rw [hx23, hx25, hx29]
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x14cc
  sym_branch hcond
  · exact False.elim (hdst_ne (eq_of_beq hcond))
  · have h920_sub : ((rb0.sp - 0x980#64) + 0x920#64) - 8#64 = (rb0.sp - 0x980#64) + 0x918#64 := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    have hsrc_bnd : ptrMk.toNat + a.macKey.length ≤ 2 ^ 64 := by omega
    sym_steps to 0x14dc
    sym_call (deps.memcpy_ok .full a.macKey)
    have hcs3 := csStatesFrame_call hcsF ‹CalleeSavedPreserved _ _›
    sym_steps to 0x1530
    have hcl := clonedVecBuf_nonempty m dstMk a.macKey hmk_ne hdst_ne hdst_bnd hmk63
    refine reaches_rw_in hcl (by sep_frame; exact Entails.rfl) ?_
    refine jump_join
      (arm0_ok_1530 deps rb0 _ pbPtr sretPtr dstRk dstMk ptrRk ptrMk pb v u a
        capRk capMk physAvail slotsAvail pa2 sa2 hpl hcode hb hpb huc hauth
        hrk_max hrk_le hcrk63 hprk_ne _hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
        ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpa_fin hsa_fin)
      (by simp only [hcmk_ne, ↓reduceIte]; sep_perm)
    exact csStatesFrame_step hcs3 _

private theorem arm0_after_rk_14b4 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr dstRk ptrRk ptrMk : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.KeysUnsampled) (u : V1State.Unchunked.KeysUnsampled)
    (a : ProtoAuthenticator) (capRk capMk physAvail slotsAvail pa1 sa1 : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hpb : pb.innerState = some (.keysUnsampled v)) (huc : v.uc = some u) (hauth : u.auth = some a)
    (hrk_max : a.rootKey.length ≤ MAX_MALLOC_REQ) (hmk_max : a.macKey.length ≤ MAX_MALLOC_REQ)
    (hrk_le : a.rootKey.length ≤ capRk) (hcrk63 : capRk < 2 ^ 63)
    (hprk_ne : ptrRk ≠ 0#64) (_hprk_bnd : ptrRk.toNat + capRk ≤ 2 ^ 64)
    (hmk_le : a.macKey.length ≤ capMk) (hcmk63 : capMk < 2 ^ 63)
    (hpmk_ne : ptrMk ≠ 0#64) (hpmk_bnd : ptrMk.toNat + capMk ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx12 : rb.x12 = BitVec.ofNat 64 a.rootKey.length) (hx13 : rb.x13 = u.epoch)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = BitVec.ofNat 64 capMk)
    (hx21 : rb.x21 = u.epoch) (hx22 : rb.x22 = BitVec.ofNat 64 capRk)
    (hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x360#64) (hx24 : rb.x24 = ptrRk)
    (hx25 : rb.x25 = (rb0.sp - 0x980#64) + 0x250#64)
    (hx28 : rb.x28 = BitVec.ofNat 64 a.macKey.length) (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa1 : optAllocPhysCost a.macKey.length ≤ pa1) (hsa1 : optAllocSlotsCost a.macKey.length ≤ sa1)
    (hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤ pa1 - optAllocPhysCost a.macKey.length)
    (hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa1 - optAllocSlotsCost a.macKey.length) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x14b4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0xe8 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0xe8#64) .full dstRk ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0xf0#64) 0x820 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0x918#64) .full ptrMk ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        (if capRk = 0 then emp else ptsTo ptrRk .full a.rootKey ∗
          ptsToUninit (ptrRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block ptrRk capRk) ∗
        (if capMk = 0 then emp else ptsTo ptrMk .full a.macKey ∗
          ptsToUninit (ptrMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block ptrMk capMk) ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa1 sa1)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound
  have h918_bnd : ((rb0.sp - 0x980#64) + 0x918#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hmk63 : a.macKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hmk_max; omega
  have hsn_alloc : deps.allocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x12 := BitVec.ofNat 64 a.rootKey.length, x13 := u.epoch,
        x19 := sretPtr, x20 := BitVec.ofNat 64 capMk, x21 := u.epoch,
        x22 := BitVec.ofNat 64 capRk, x23 := (rb0.sp - 0x980#64) + 0x360#64, x24 := ptrRk,
        x25 := (rb0.sp - 0x980#64) + 0x250#64, x28 := BitVec.ofNat 64 a.macKey.length,
        x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
    cases rb; dsimp only at hsp hx12 hx13 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx28 hx29 ⊢
    subst hsp hx12 hx13 hx19 hx20 hx21 hx22 hx24 hx28
    rw [hx23, hx25, hx29]
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x14b8
  sym_branch hcond
  · have hmk0 : a.macKey.length = 0 := cbz_zero_of_lt hmk63 hcond
    sym_steps to 0x1530
    have hcl := clonedVecBuf_empty m a.macKey hmk0
    simp only [optAllocPhysCost, optAllocSlotsCost, hmk0, ↓reduceIte, Nat.sub_zero] at hpa_fin hsa_fin
    refine jump_join
      (arm0_ok_1530 deps rb0 _ pbPtr sretPtr dstRk 1#64 ptrRk ptrMk pb v u a
        capRk capMk physAvail slotsAvail pa1 sa1 hpl hcode hb hpb huc hauth
        hrk_max hrk_le hcrk63 hprk_ne _hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
        ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpa_fin hsa_fin)
      (by sep_rw [← emp_sepConj (ptsToUninit pbPtr 0xe0)]; sep_rw [hcl]; sep_perm)
    exact csStatesFrame_step hcsF _
  · have hmk_ne : a.macKey.length ≠ 0 := cbz_ne_zero hcond
    have hcmk_ne : capMk ≠ 0 := by omega
    simp only [hcmk_ne, ↓reduceIte]
    simp only [optAllocPhysCost, optAllocSlotsCost, hmk_ne, ↓reduceIte] at hpa1 hsa1 hpa_fin hsa_fin
    have _hven_v2 := hpl.ven_states_from_pb 0x14bc (by decide)
    have _hven_al := hpl.ven_states_from_pb 0x14c8 (by decide)
    sym_steps to 0x14bc
    sym_call deps.shim_ok
    have hcs1 := csStatesFrame_call hcsF ‹CalleeSavedPreserved _ _›
    sym_steps to 0x14c8
    have hx0_nat : (BitVec.ofNat 64 a.macKey.length).toNat = a.macKey.length :=
      Nat.mod_eq_of_lt (by omega)
    have hpa1_bv : mallocPhysCost (BitVec.ofNat 64 a.macKey.length).toNat ≤ pa1 := by
      rw [hx0_nat]; exact hpa1
    have hsa1_bv : mallocSlotsCost (BitVec.ofNat 64 a.macKey.length).toNat ≤ sa1 := by
      rw [hx0_nat]; exact hsa1
    sym_call (deps.alloc_ok pa1 sa1)
    have hcs2 := csStatesFrame_call hcs1 ‹CalleeSavedPreserved _ _›
    refine open_alloc_post_in m (BitVec.ofNat 64 a.macKey.length).toNat pa1 sa1
      (by sep_frame; exact Entails.rfl) fun dstMk hdst_eq hdst_ne hdst_bnd => ?_
    rw [hx0_nat] at hdst_bnd ⊢
    exact jump_join
      (arm0_copy_mk_14cc deps rb0 _ pbPtr sretPtr dstRk dstMk ptrRk ptrMk pb v u a
        capRk capMk physAvail slotsAvail
        (pa1 - mallocPhysCost a.macKey.length) (sa1 - mallocSlotsCost a.macKey.length)
        hpl hcode hb hpb huc hauth hrk_max hmk_max hmk_ne hdst_ne hdst_bnd
        hrk_le hcrk63 hprk_ne _hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
        hcs2 rfl hdst_eq.symm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpa_fin hsa_fin)
      (by sep_perm)

/-- Jump-table Arm `0` (`0x0080`, `Some(InnerState::KeysUnsampled(v))`, 78 insns). -/
theorem exec_arm0_keysUnsampled {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.KeysUnsampled)
    (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hr : ArmEntryRegs rb0 rb pbPtr sretPtr)
    (hpb : pb.innerState = some (.keysUnsampled v)) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0080#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        ptsToUninit pbPtr 8 ∗
        ChunkedKeysUnsampledPBOwn m.Block (pbPtr + 8#64) .full v ∗
        ptsToUninit (pbPtr + 0x40#64) 160 ∗
        m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  have hsp0_16 := hb.sp0_align16
  have hsp0_bnd := hb.sp0_bound
  have hpb_bnd := hb.hpb_bnd
  have hrb_base : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x19 := sretPtr,
        x23 := (rb0.sp - 0x980#64) + 0x360#64, x25 := (rb0.sp - 0x980#64) + 0x250#64,
        x28 := pbPtr, x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
    have hsp := hr.hsp; have hx19 := hr.hx19; have hx28 := hr.hx28
    have hx23 := hr.hx23; have hx25 := hr.hx25; have hx29 := hr.hx29
    cases rb; dsimp only at hsp hx19 hx23 hx25 hx28 hx29 ⊢
    subst hsp hx19 hx28
    rw [hx23, hx25, hx29]
  conv in regsOwn _ => rw [hrb_base]
  dsimp only [ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn]
  rcases huc : v.uc with _ | u
  · simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun tail48 => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ⌜(pbPtr + 8#64).toNat + 0x38 ≤ 2 ^ 64 ∧ tail48.length = 48⌝ ∗ _ by sep_frame; exact Entails.rfl) ?_
    refine Reaches.pure_left fun ⟨hp8_56, htail48⟩ => ?_
    have _ := hp8_56
    sym_steps to 0x07d4
    refine reaches_bupd_in
      (forget_optNiche_none (pbPtr + 8#64) nicheMinus2Word tail48 0x38 (by decide) (by omega))
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    have hmpb := merge_pb_uninit pbPtr 0x38 160
    simp only [Nat.reduceAdd] at hmpb
    refine reaches_rw_in (Entails.of_eq hmpb) (by sep_frame; exact Entails.rfl) ?_
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.from_pb, huc,
        Functor.map, Except.map]
    refine jump_join
      (exec_err_07d4 m rb0 _ pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
        (statesSubStackNeed deps) physAvail slotsAvail
        hcode hb.hsp0 hb.hsp980 hb.hsret_bnd herr ?_ rfl rfl (by omega) (by omega))
      (by sep_perm)
    exact csStatesFrame_step hr.csF _
  · dsimp only [UnchunkedKeysUnsampledPBOwn, OptProtoAuthenticatorOwn]
    refine Reaches.mono_pre
      (show _ ⊢ ⌜(pbPtr + 8#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun hp8_56 => ?_)
    have _ := hp8_56
    rcases hauth : u.auth with _ | a
    · simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun tail40 => ?_
      refine Reaches.mono_pre
        (show _ ⊢ ⌜(pbPtr + 8#64).toNat + 0x30 ≤ 2 ^ 64 ∧ tail40.length = 40⌝ ∗ _ by sep_frame; exact Entails.rfl)
        (Reaches.pure_left fun ⟨_, htail40⟩ => ?_)
      sym_steps to 0x07d4
      refine reaches_bupd_in
        (forget_optNiche_none (pbPtr + 8#64) vecNoneNicheWord tail40 0x30 (by decide) (by omega))
        (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_bupd_in (forget_u64 (pbPtr + 0x38#64) u.epoch)
        (by try simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
            sep_frame; exact Entails.rfl) ?_
      have hm38 : (ptsToUninit (pbPtr + 8#64) 0x30 ∗ ptsToUninit (pbPtr + 0x38#64) 8) =
          ptsToUninit (pbPtr + 8#64) 0x38 := by
        rw [ptsToUninit_add (addr := pbPtr + 8#64) (m := 0x30) (n := 8) (by decide),
          BitVec.add_assoc]; rfl
      refine reaches_rw_in (Entails.of_eq hm38) (by sep_frame; exact Entails.rfl) ?_
      have hmpb := merge_pb_uninit pbPtr 0x38 160
      simp only [Nat.reduceAdd] at hmpb
      refine reaches_rw_in (Entails.of_eq hmpb) (by sep_frame; exact Entails.rfl) ?_
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.from_pb, huc,
          CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.from_pb, hauth,
          Bind.bind, Except.bind, Functor.map, Except.map]
      refine jump_join
        (exec_err_07d4 m rb0 _ pbPtr sretPtr pb physAvail slotsAvail
          (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
          (statesSubStackNeed deps) physAvail slotsAvail
          hcode hb.hsp0 hb.hsp980 hb.hsret_bnd herr ?_ rfl rfl (by omega) (by omega))
        (by sep_perm)
      exact csStatesFrame_step hr.csF _
    · have hmax := hb.hmax
      simp only [StatesFromPbBase.V1StateAuthMaxOk, hpb, huc,
        StatesFromPbBase.OptAuthMaxOk, hauth] at hmax
      rcases hmax with ⟨hrk_max, hmk_max⟩
      have hphys := hb.hphys
      have hslots := hb.hslots
      simp only [statesFromPbPhysNeed, statesFromPbSlotsNeed, hpb,
        StatesFromPbCommon.optInlineAuthPhys, StatesFromPbCommon.optInlineAuthSlots,
        huc, hauth, inlineAuthPhysCost, inlineAuthSlotsCost] at hphys hslots
      dsimp only [Defs.ProtoAuthenticatorOwn]
      refine Reaches.mono_pre
        (show _ ⊢ ⌜(pbPtr + 8#64).toNat + 48 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
        (Reaches.pure_left fun _ => ?_)
      refine Reaches.mono_pre
        (show _ ⊢ SpqrByteVecOwn m.Block (pbPtr + 8#64) .full a.rootKey ∗ _ by sep_frame; exact Entails.rfl)
        (unpack_byteVec_front m (pbPtr + 8#64) a.rootKey fun capRk ptrRk _ hrk_le hcrk63 hprk_ne hprk_bnd => ?_)
      refine Reaches.mono_pre
        (show _ ⊢ SpqrByteVecOwn m.Block ((pbPtr + 8#64) + 24#64) .full a.macKey ∗ _ by sep_frame; exact Entails.rfl)
        (unpack_byteVec_front m ((pbPtr + 8#64) + 24#64) a.macKey fun capMk ptrMk _ hmk_le hcmk63 hpmk_ne hpmk_bnd => ?_)
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      have h918_bnd : ((rb0.sp - 0x980#64) + 0x918#64).toNat + 8 ≤ 2 ^ 64 :=
        add_ofNat_bound hsp0_bnd (by decide)
      have h920_sub : ((rb0.sp - 0x980#64) + 0x920#64) - 8#64 = (rb0.sp - 0x980#64) + 0x918#64 := by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
      sym_steps to 0x0088
      sym_branch hcond
      · exfalso
        have h1 : BitVec.ofNat 64 capRk + 2#64 = 0#64 := eq_of_beq hcond
        bv_omega
      · sym_steps to 0x0090
        sym_branch hcond
        · exfalso
          exact ofNat64_ne_nicheMinus1 hcrk63 ((cmn_minus1_beq_iff _).mp hcond)
        · sym_steps to 0x00ac
          -- Forget all 7 PB header u64s at pbPtr+8..pbPtr+0x40 into ptsToUninit pbPtr 0xe0
          refine reaches_bupd_in (forget_u64 (pbPtr + 8#64) (BitVec.ofNat 64 capRk)) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (forget_u64 (pbPtr + 0x10#64) ptrRk) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (forget_u64 (pbPtr + 0x18#64) (BitVec.ofNat 64 a.rootKey.length)) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (forget_u64 (pbPtr + 0x20#64) (BitVec.ofNat 64 capMk)) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (forget_u64 (pbPtr + 0x28#64) ptrMk) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (forget_u64 (pbPtr + 0x30#64) (BitVec.ofNat 64 a.macKey.length)) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (forget_u64 (pbPtr + 0x38#64) u.epoch) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in pbPtr 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in pbPtr 0x10 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in pbPtr 0x18 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in pbPtr 0x20 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in pbPtr 0x28 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in pbPtr 0x30 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in pbPtr 0x38 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in pbPtr 0x40 160 (by decide) (by sep_frame; exact Entails.rfl) ?_
          -- Split stack at 0xe8 for dstRk slot
          rw [ptsToUninit_add (addr := rb0.sp - 0x980#64) (m := 0xe8) (n := 0x828) (by decide),
            ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0xe8#64) (m := 8) (n := 0x820) (by decide)]
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
          have he8_bnd : ((rb0.sp - 0x980#64) + 0xe8#64).toNat + 8 ≤ 2 ^ 64 :=
            add_ofNat_bound hsp0_bnd (by decide)
          have hrk63 : a.rootKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hrk_max; omega
          sym_branch hcond
          · have hrk0 : a.rootKey.length = 0 := cbz_zero_of_lt hrk63 hcond
            sym_steps to 0x14b4
            have hcl := clonedVecBuf_empty m a.rootKey hrk0
            have hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤
                physAvail - optAllocPhysCost a.macKey.length := by
              simp [statesFromPbPhysNeed, hpb, StatesFromPbCommon.optInlineAuthPhys,
                huc, hauth, inlineAuthPhysCost, optAllocPhysCost, hrk0]
            have hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤
                slotsAvail - optAllocSlotsCost a.macKey.length := by
              simp [statesFromPbSlotsNeed, hpb, StatesFromPbCommon.optInlineAuthSlots,
                huc, hauth, inlineAuthSlotsCost, optAllocSlotsCost, hrk0]
            simp only [optAllocPhysCost, optAllocSlotsCost, hrk0, ↓reduceIte, Nat.zero_add] at hphys hslots
            refine jump_join
              (arm0_after_rk_14b4 deps rb0 _ pbPtr sretPtr 1#64 ptrRk ptrMk pb v u a
                capRk capMk physAvail slotsAvail physAvail slotsAvail
                hpl hcode hb hpb huc hauth hrk_max hmk_max
                hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
                ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                hphys hslots hpa_fin hsa_fin)
              (by sep_rw [← emp_sepConj (ptsToUninit pbPtr 224)]; sep_rw [hcl]; sep_perm)
            exact csStatesFrame_step hr.csF _
          · have hrk_ne : a.rootKey.length ≠ 0 := cbz_ne_zero hcond
            have hcrk_ne : capRk ≠ 0 := by omega
            simp only [hcrk_ne, ↓reduceIte]
            have hsn_alloc : deps.allocSN ≤ statesSubStackNeed deps := by
              unfold statesSubStackNeed; omega
            have _hven_v2 := hpl.ven_states_from_pb 0x00b4 (by decide)
            have _hven_al := hpl.ven_states_from_pb 0x00c0 (by decide)
            have _hven_mc := hpl.ven_states_from_pb 0x00d4 (by decide)
            have hx0_nat : (BitVec.ofNat 64 a.rootKey.length).toNat = a.rootKey.length :=
              Nat.mod_eq_of_lt (by omega)
            have hpa_rk : mallocPhysCost (BitVec.ofNat 64 a.rootKey.length).toNat ≤ physAvail := by
              rw [hx0_nat]; simp only [optAllocPhysCost, hrk_ne, ↓reduceIte] at hphys; omega
            have hsa_rk : mallocSlotsCost (BitVec.ofNat 64 a.rootKey.length).toNat ≤ slotsAvail := by
              rw [hx0_nat]; simp only [optAllocSlotsCost, hrk_ne, ↓reduceIte] at hslots; omega
            sym_steps to 0x00b4
            sym_call deps.shim_ok
            have hcs1 := csStatesFrame_call hr.csF ‹CalleeSavedPreserved _ _›
            sym_steps to 0x00c0
            sym_call (deps.alloc_ok physAvail slotsAvail)
            have hcs2 := csStatesFrame_call hcs1 ‹CalleeSavedPreserved _ _›
            refine open_alloc_post_in m (BitVec.ofNat 64 a.rootKey.length).toNat physAvail slotsAvail
              (by sep_frame; exact Entails.rfl) fun dstRk hdst_eq hdst_ne hdst_bnd => ?_
            rw [hx0_nat] at hdst_bnd ⊢
            sym_steps to 0x00c4
            rw [← hdst_eq]
            sym_branch hcond
            · exact False.elim (hdst_ne (eq_of_beq hcond))
            · have hsrc_bnd : ptrRk.toNat + a.rootKey.length ≤ 2 ^ 64 := by omega
              sym_steps to 0x00d4
              sym_call (deps.memcpy_ok .full a.rootKey)
              have hcs3 := csStatesFrame_call hcs2 ‹CalleeSavedPreserved _ _›
              sym_steps to 0x14b4
              have hcl := clonedVecBuf_nonempty m dstRk a.rootKey hrk_ne hdst_ne hdst_bnd hrk63
              refine reaches_rw_in hcl (by sep_frame; exact Entails.rfl) ?_
              have hpa1 : optAllocPhysCost a.macKey.length ≤ physAvail - mallocPhysCost a.rootKey.length := by
                have h := hphys
                rw [show optAllocPhysCost a.rootKey.length = mallocPhysCost a.rootKey.length by
                  simp [optAllocPhysCost, hrk_ne]] at h; omega
              have hsa1 : optAllocSlotsCost a.macKey.length ≤ slotsAvail - mallocSlotsCost a.rootKey.length := by
                have h := hslots
                rw [show optAllocSlotsCost a.rootKey.length = mallocSlotsCost a.rootKey.length by
                  simp [optAllocSlotsCost, hrk_ne]] at h; omega
              have hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤
                  physAvail - mallocPhysCost a.rootKey.length - optAllocPhysCost a.macKey.length := by
                simp only [statesFromPbPhysNeed, hpb, StatesFromPbCommon.optInlineAuthPhys,
                  huc, hauth, inlineAuthPhysCost, optAllocPhysCost, hrk_ne, ↓reduceIte]; omega
              have hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤
                  slotsAvail - mallocSlotsCost a.rootKey.length - optAllocSlotsCost a.macKey.length := by
                simp only [statesFromPbSlotsNeed, hpb, StatesFromPbCommon.optInlineAuthSlots,
                  huc, hauth, inlineAuthSlotsCost, optAllocSlotsCost, hrk_ne, ↓reduceIte]; omega
              refine jump_join
                (arm0_after_rk_14b4 deps rb0 _ pbPtr sretPtr dstRk ptrRk ptrMk pb v u a
                  capRk capMk physAvail slotsAvail
                  (physAvail - mallocPhysCost a.rootKey.length)
                  (slotsAvail - mallocSlotsCost a.rootKey.length)
                  hpl hcode hb hpb huc hauth hrk_max hmk_max
                  hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
                  ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                  hpa1 hsa1 hpa_fin hsa_fin)
                (by simp only [hcrk_ne, ↓reduceIte]; sep_perm)
              exact csStatesFrame_step hcs3 _

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm0
