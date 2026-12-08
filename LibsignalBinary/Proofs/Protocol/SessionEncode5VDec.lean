/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode5b -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import VerifiedLibraries.MuslRust
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import ProofLib.VDec.High.Fuse
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.SessionRecordSerDecomp
import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionEncode1
import LibsignalBinary.Proofs.Protocol.SessionEncode2
import LibsignalBinary.Proofs.Protocol.SessionEncode4

/-!
# `SessionRecord::serialize` (`P060`) VDec Proof (`Protocol.SessionEncode5VDec`)

Proves `session_record_serialize_exact_gen_vdec_ok` against `GeneratedLean.VDec.SessionRecordSerDecomp`
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionEncode5VDec

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk addPState subPState
  CodeAtomLoaded emp ptsTo ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full
  sepExists sepExists_intro sepExists_elim sepImp_mp
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open VDec.High (
  fuse_add_EQ fuse_add_NE fuse_add_CS fuse_add_CC
  fuse_sub_EQ fuse_sub_NE fuse_sub_CC fuse_sub_LS fuse_sub_HI
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustAllocSym rustDeallocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolSessionCoreCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolSessionSerializeCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word
  RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn
  ResultNeg2AnyErrOwn
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  VecU8CapOwn prostEncodeVarintVecAtom prostEncodeVarintCapSpec ProtocolProstPrimitives
)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  vecVecU8CloneAtom vecVecU8ClonePhysCost vecVecU8CloneSlotsCost
  vecVecU8CloneSpec vec_vec_u8_clone_atom_ok
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueSessionStructureAtom dropGlueSessionStructureSpec drop_glue_session_structure_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  varintLen varintLen_bounds nestedMsgFieldLen bv_ofNat_add hw_varint_raw
  ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen (
  sessionStructureEncodedLen sessionStructureEncodedLenSpec
  session_structure_encoded_len_ctx_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (memcpy_in_rt)
open LibsignalBinary.Proofs.Protocol.SessionClone (
  sessionStructureCloneAtom sessionStructureCloneCostSpec
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  encodeDelimited encodeSessionStructure encodePrevSessions encodeRecordStructure sessEnc
  encodeVarint_length encodeDelimited_length
)
open LibsignalBinary.Proofs.Protocol.SessionEncode2 (
  encodeSessionStructure_length VecCapFacts
  vecU8CapOwn_drop_pure vecU8CapOwn_close_byte vecU8CapOwn_drop_copy vecU8CapOwn_close_slice
  memcpy_cap_pure VecDataRest vecDataRest_of_pos rustVecU8Own_eq_dataRest
)
open LibsignalBinary.Proofs.Protocol.SessionEncode4 (
  sessionStructureEncodeRawAtom sessionStructureEncodeRawSpec session_structure_encode_raw_ctx_ok
)
open LibsignalBinary.Proofs.Protocol.SessionEncode5a (
  sessionRecordSerializeAtom prevBodySum currSessionFieldLen encodeRecordStructure_length
  SessionRecordSerializeBounded outVecPhysCost outVecSlotsCost sessionRecordSerializeStackNeed
  sub_one_ofNat64 mul24_shift_eq sub24_mul_succ
  freeNoRefundSpec dealloc_no_refund_ok uninit_of_vecHdr24
)
open LibsignalBinary.Proofs.Protocol.SessionEncode5b (
  optSessCost sessionStructureOwn_reloc_split rustVecVecU8Own_slice_split
  VecVecU8Open VecVecU8OpenRest rustVecVecU8Own_to_open
)
open GeneratedLean.VDec.SessionRecordSerDecomp (
  sessionRecordSerMachCFG sessionRecordSerHints sessionRecordSerIR
  sessionRecordSer_decompiled sessionRecordSer_all64
)
open VDec.IR (CalleeEnv IRReaches Val)
open VDec.Lift (
  abiCallSpec abiCallPostSret calleeEnvOfList calleeAbiEnv_ofList
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_data
  irFnOkWith_abiSret1 liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
)

/-! ## 1. Callee Environment (`srCallees`) -/

private def srCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ssPhys ssSlots : ProtoSessionData → Nat)
    (dqRec : Dfrac) (chainStack : Nat := 208) : CalleeEnv :=
  calleeEnvOfList pl sessionRecordSerMachCFG.symSigs [
    fun s => ∃ pa sa, s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed),
    fun s => ∃ ptr req pa sa, s = abiCallSpec 3 0 (freeNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun s => ∃ dq bs, s = abiCallSpec 3 1 (memcpyUninitSpec dq bs),
    fun s => ∃ selfPtr sd pa sa, s = abiCallSpec 1 0 (dropGlueSessionStructureSpec m.Heap m.Block selfPtr sd pa sa m.freeStackNeed),
    fun s => ∃ val vecPtr bufPtr cap bs, s = abiCallSpec 2 1 (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs),
    fun _ => False,
    fun s => ∃ selfPtr vecPtr bufPtr dq sd cap bs,
      s = abiCallSpec 2 1 (SessionEncode4.sessionStructureEncodeRawU32Spec m.Block selfPtr vecPtr bufPtr dq sd cap bs),
    fun s => ∃ sretPtr srcPtr sd pa sa,
      s = abiCallSpec 2 1 (sessionStructureCloneCostSpec m.Heap m.Block m.Block ssPhys ssSlots sretPtr srcPtr dqRec sd pa sa m.mallocStackNeed chainStack),
    fun s => ∃ ptr dq sd, s = abiCallSpec 1 1 (sessionStructureEncodedLenSpec m.Block ptr dq sd),
    fun s => ∃ outPtr srcBufPtr vecs pa sa,
      s = abiCallSpec 3 1 (vecVecU8CloneSpec m.Heap m.Block m.Block outPtr srcBufPtr dqRec vecs pa sa m.mallocStackNeed)
  ]

private theorem sr_callees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {chainStack : Nat}
    (m : MallocngIface onExit pl) (ssPhys ssSlots : ProtoSessionData → Nat) (dqRec : Dfrac)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolProstPrimitives onExit pl ctx m)
    (hssClone : ∀ (sretPtr srcPtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr sessionStructureCloneAtom.id) ctx
        (sessionStructureCloneCostSpec m.Heap m.Block m.Block ssPhys ssSlots
          sretPtr srcPtr dqRec sd pa sa m.mallocStackNeed chainStack))
    (hcs_ge : 208 ≤ chainStack := by decide) :
    VDec.Lift.CalleeAbiEnv onExit sessionRecordSerializeAtom pl ctx
      ((448 + chainStack) + Nat.max m.mallocStackNeed m.freeStackNeed)
      sessionRecordSerMachCFG.symSigs (srCallees m ssPhys ssSlots dqRec chainStack)
      sessionRecordSerMachCFG.sretSyms := by
  have hm_le : m.mallocStackNeed ≤ Nat.max m.mallocStackNeed m.freeStackNeed := Nat.le_max_left _ _
  have hf_le : m.freeStackNeed ≤ Nat.max m.mallocStackNeed m.freeStackNeed := Nat.le_max_right _ _
  refine calleeAbiEnv_ofList fun i _ h => ?_
  match i with
  | 0 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers sessionRecordSerializeAtom.id r.offset)
      fun _ ⟨pa, sa, hs⟩ =>
        ⟨rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed, hs, {}, by dsimp [rdlAllocSpec]; omega,
          rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm⟩
  | 1 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers sessionRecordSerializeAtom.id r.offset)
      fun _ ⟨ptr, req, pa, sa, hs⟩ =>
        ⟨freeNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed, hs, {},
          by dsimp [freeNoRefundSpec]; omega, dealloc_no_refund_ok m ptr req pa sa hpl hrt hm⟩
  | 2 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers sessionRecordSerializeAtom.id r.offset)
      fun _ hs =>
        ⟨rustNoAllocShimSpec, hs, {}, by dsimp [rustNoAllocShimSpec]; omega,
          rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt⟩
  | 3 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers sessionRecordSerializeAtom.id r.offset)
      fun _ ⟨dq, bs, hs⟩ =>
        ⟨memcpyUninitSpec dq bs, hs, {}, by dsimp [memcpyUninitSpec]; omega, memcpy_in_rt dq bs hpl hrt⟩
  | 4 =>
    cases h
    exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers sessionRecordSerializeAtom.id r.offset)
      fun _ ⟨selfPtr, sd, pa, sa, hs⟩ =>
        ⟨dropGlueSessionStructureSpec m.Heap m.Block selfPtr sd pa sa m.freeStackNeed, hs, {},
          by dsimp [dropGlueSessionStructureSpec]; omega,
          drop_glue_session_structure_atom_ok m selfPtr sd pa sa hpl halloc hrt hm⟩
  | 5 =>
    cases h
    exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers sessionRecordSerializeAtom.id r.offset)
      fun _ ⟨val, vecPtr, bufPtr, cap, bs, hs⟩ =>
        ⟨prostEncodeVarintCapSpec val vecPtr bufPtr cap bs, hs, {},
          by dsimp [prostEncodeVarintCapSpec]; omega, hext.encode_varint_cap_ok val vecPtr bufPtr cap bs⟩
  | 6 => cases h; exact calleeEntryOk_data
  | 7 =>
    cases h
    exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers sessionRecordSerializeAtom.id r.offset)
      fun _ ⟨selfPtr, vecPtr, bufPtr, dq, sd, cap, bs, hs⟩ =>
        ⟨SessionEncode4.sessionStructureEncodeRawU32Spec m.Block selfPtr vecPtr bufPtr dq sd cap bs, hs, {},
          by dsimp [SessionEncode4.sessionStructureEncodeRawU32Spec]; omega,
          session_structure_encode_raw_ctx_ok m m.Block selfPtr vecPtr bufPtr dq sd cap bs hpl hcodecs hsess hrt hext⟩
  | 8 =>
    cases h
    exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers sessionRecordSerializeAtom.id r.offset)
      fun _ ⟨sretPtr, srcPtr, sd, pa, sa, hs⟩ =>
        ⟨sessionStructureCloneCostSpec m.Heap m.Block m.Block ssPhys ssSlots sretPtr srcPtr dqRec sd pa sa m.mallocStackNeed chainStack,
          hs, {}, by dsimp [sessionStructureCloneCostSpec]; omega, hssClone sretPtr srcPtr sd pa sa⟩
  | 9 =>
    cases h
    exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers sessionRecordSerializeAtom.id r.offset)
      fun _ ⟨ptr, dq, sd, hs⟩ =>
        ⟨sessionStructureEncodedLenSpec m.Block ptr dq sd, hs, {},
          by dsimp [sessionStructureEncodedLenSpec]; omega,
          session_structure_encoded_len_ctx_ok m.Block ptr dq sd hpl hsess⟩
  | 10 =>
    cases h
    exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers sessionRecordSerializeAtom.id r.offset)
      fun _ ⟨outPtr, srcBufPtr, vecs, pa, sa, hs⟩ =>
        ⟨vecVecU8CloneSpec m.Heap m.Block m.Block outPtr srcBufPtr dqRec vecs pa sa m.mallocStackNeed,
          hs, {}, by dsimp [vecVecU8CloneSpec]; omega,
          vec_vec_u8_clone_atom_ok m m.Block outPtr srcBufPtr dqRec vecs pa sa hpl halloc hrt hm⟩
  | _ + 11 => cases h

/-! ## 2. Pure & Separation Logic Helpers -/

private theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by
  dsimp [MAX_MALLOC_REQ]; omega

private def currOptBs : Option ProtoSessionData → List (BitVec 8)
  | none => []
  | some sd => encodeDelimited 0x0a#8 (encodeSessionStructure sd)

private theorem currOptBs_append_prev (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) :
    currOptBs curr ++ encodePrevSessions prev = encodeRecordStructure prev curr := by
  cases curr <;> simp [currOptBs, encodeRecordStructure]

private theorem ptsToU64_pair_eq (addr v0 v1 : BitVec 64) :
    (ptsToU64 addr .full v0 ∗ ptsToU64 (addr + 8#64) .full v1) =
    ptsTo addr .full (leBytes64 v0 ++ leBytes64 v1) := by
  have h0 : (leBytes64 v0).length = 8 := by simp [leBytes64]
  have h1 : (leBytes64 v1).length = 8 := by simp [leBytes64]
  have happ := ptsTo_append (addr := addr) (dq := .full)
    (bs1 := leBytes64 v0) (bs2 := leBytes64 v1) (by rw [h0, h1]; decide)
  rw [h0] at happ; exact happ.symm

private theorem vecU8CapOwn_to_rustVecU8Own (block : BitVec 64 → Nat → SepProp)
    (vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) :
    (VecU8CapOwn vecPtr bufPtr cap bs ∗ block bufPtr cap) ⊢
      RustVecU8Own block vecPtr .full bs := by
  dsimp only [VecU8CapOwn, RustVecU8Own]
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hv24, hle, hpos, hc63, hne, hbnd⟩ => ?_
  have hc_ne : cap ≠ 0 := by omega
  refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [hc_ne, ↓reduceIte]
  exact pure_sepConj_intro_left ⟨hv24, hle, hc63, hne, hbnd⟩ (by sep_perm)

private theorem pack_empty_rustVecU8 (block : BitVec 64 → Nat → SepProp) (vecPtr : BitVec 64)
    (hbnd : vecPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full 1#64 ∗
     ptsToU64 (vecPtr + 16#64) .full 0#64) ⊢
      RustVecU8Own block vecPtr .full [] := by
  dsimp only [RustVecU8Own]
  simp only [List.length_nil]
  refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) 0)
  refine Entails.trans ?_ (sepExists_intro _ 1#64)
  simp only [↓reduceIte, sepConj_emp]
  exact pure_sepConj_intro_left ⟨hbnd, Nat.zero_le 0, by decide, by decide, by decide⟩ (by sep_perm)

private theorem forget_vec_data_bupd (bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hle : bs.length ≤ cap) (hbnd : cap ≤ 2 ^ 64) :
    (ptsTo bufPtr .full bs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit bufPtr cap := by
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full bufPtr bs)) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  rw [← ptsToUninit_add (addr := bufPtr) (m := bs.length) (n := cap - bs.length) (by omega),
      show bs.length + (cap - bs.length) = cap by omega]
  exact Entails.rfl

private theorem pack_result_ok_vec (block : BitVec 64 → Nat → SepProp)
    (sretPtr oBuf : BitVec 64) (oCap : Nat) (outBs sretPad : List (BitVec 8))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hsretPad : sretPad.length = 16)
    (hoLe : outBs.length ≤ oCap) (ho63 : oCap < 2 ^ 63) (hoNe : oBuf ≠ 0#64)
    (hoBnd : oBuf.toNat + oCap ≤ 2 ^ 64) :
    (ptsToU64 sretPtr .full resultOkNeg2Word ∗
     ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 oCap) ∗
     ptsToU64 (sretPtr + 16#64) .full oBuf ∗
     ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 outBs.length) ∗
     (if oCap = 0 then emp
      else ptsTo oBuf .full outBs ∗
        ptsToUninit (oBuf + BitVec.ofNat 64 outBs.length) (oCap - outBs.length) ∗
        block oBuf oCap) ∗
     ptsTo (sretPtr + 32#64) .full sretPad) ⊢
      ResultNeg2AnyErrOwn block 24 (RustVecU8Own block) sretPtr .full (some outBs) := by
  have hsret24 : (sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  dsimp only [ResultNeg2AnyErrOwn]
  refine Entails.trans ?_ (sepExists_intro _ sretPad)
  refine pure_sepConj_intro_left ⟨hsret48, by decide, hsretPad⟩ ?_
  have hpackVec :
      (ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 oCap) ∗
       ptsToU64 (sretPtr + 16#64) .full oBuf ∗
       ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 outBs.length) ∗
       (if oCap = 0 then emp
        else ptsTo oBuf .full outBs ∗
          ptsToUninit (oBuf + BitVec.ofNat 64 outBs.length) (oCap - outBs.length) ∗
          block oBuf oCap)) ⊢
      RustVecU8Own block (sretPtr + 8#64) .full outBs := by
    dsimp only [RustVecU8Own]
    simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) oCap)
    refine Entails.trans ?_ (sepExists_intro _ oBuf)
    exact pure_sepConj_intro_left ⟨hsret24, hoLe, ho63, hoNe, hoBnd⟩ Entails.rfl
  sep_rw [hpackVec]; sep_perm

private theorem mod64_6 : 6 % 64 = 6 := rfl

private theorem curr_len_add_eq {ssLen : Nat} (_hlt : nestedMsgFieldLen ssLen < 2 ^ 64) :
    (BitVec.ofNat 64 ssLen + BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 ssLen))) + 1#64 =
      BitVec.ofNat 64 (nestedMsgFieldLen ssLen) := by
  dsimp only [nestedMsgFieldLen] at _hlt ⊢
  have hv := varintLen_bounds (BitVec.ofNat 64 ssLen)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl]
  omega

private theorem ls_sub_ofNat_false {a b : Nat} (hlt : b < a) (ha : a < 2 ^ 64) :
    ConditionHolds .LS (subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = false := by
  rw [fuse_sub_LS]
  simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
  exact decide_eq_false (by omega)

private theorem cc_sub_ofNat_false {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    ConditionHolds .CC (subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = false := by
  rw [fuse_sub_CC]
  simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
  exact decide_eq_false (by omega)

private theorem cs_add_ofNat_false {a b : Nat} (h : a + b < 2 ^ 64) :
    ConditionHolds .CS (addPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = false := by
  rw [fuse_add_CS]; simp only [BitVec.toNat_ofNat]; exact decide_eq_false (by omega)

private theorem cc_zero_add_true (x : BitVec 64) :
    ConditionHolds .CC (addPState 0#64 x) = true := by
  rw [fuse_add_CC]; exact decide_eq_true (by have := x.isLt; simp; omega)

/-! ## 3. Loop 1: `prev` Encoded-Length Loop (`B7 -> B9`) -/

private theorem sr_prev_len_loop_ir {callees : CalleeEnv} {ab : Nat → BitVec 64}
    {post : List Val → SepProp} (block : BitVec 64 → Nat → SepProp)
    (pLenV currLenV w0 sretPtr pBuf : BitVec 64) :
    ∀ (vs : List (List (BitVec 8))) (v : List (BitVec 8)) (elemPtr : BitVec 64) (acc : Nat)
      (F : SepProp),
      acc + prevBodySum (v :: vs) < 2 ^ 64 →
      (v :: vs).length < 2 ^ 64 →
      IRReaches sessionRecordSerIR callees ab post 9
        [.i64 (BitVec.ofNat 64 (acc + prevBodySum (v :: vs))),
         .i64 pLenV, .i64 currLenV, .i64 w0, .i64 sretPtr, .i64 pBuf]
        (RustVecU8SliceOwn block elemPtr .full (v :: vs) ∗ F) →
      IRReaches sessionRecordSerIR callees ab post 7
        [.i64 (elemPtr + 16#64), .i64 (BitVec.ofNat 64 acc),
         .i64 (BitVec.ofNat 64 (v :: vs).length),
         .i64 pLenV, .i64 currLenV, .i64 w0, .i64 sretPtr, .i64 pBuf]
        (RustVecU8SliceOwn block elemPtr .full (v :: vs) ∗ F)
  | vs, v, elemPtr, acc, F, hsum, hlen, hk => by
    dsimp only [RustVecU8SliceOwn] at hk ⊢
    dsimp only [RustVecU8Own] at hk ⊢
    simp only [↓reduceIte] at hk ⊢
    ir_exists vCap; ir_exists vBuf
    ir_pure_left ⟨hv24, hvLe, hv63, hvNe, hvBnd⟩
    have hv_sum : (v.length + acc) + varintLen (BitVec.ofNat 64 v.length) < 2 ^ 64 := by
      simp only [prevBodySum] at hsum; omega
    have hv_acc : v.length + acc < 2 ^ 64 := by
      have := varintLen_bounds (BitVec.ofNat 64 v.length); omega
    have hpackHead :
        (ptsToU64 elemPtr .full (BitVec.ofNat 64 vCap) ∗
         ptsToU64 (elemPtr + 8#64) .full vBuf ∗
         ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗
         (if vCap = 0 then emp
          else ptsTo vBuf .full v ∗
            ptsToUninit (vBuf + BitVec.ofNat 64 v.length) (vCap - v.length) ∗ block vBuf vCap)) ⊢
        (∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
          ⌜elemPtr.toNat + 24 ≤ 2 ^ 64 ∧ v.length ≤ cap ∧ cap < 2 ^ 63 ∧
            bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
          ptsToU64 elemPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (elemPtr + 8#64) .full bufPtr ∗
          ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗
          (if cap = 0 then emp
           else ptsTo bufPtr .full v ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block bufPtr cap)) := by
      refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) vCap)
      refine Entails.trans ?_ (sepExists_intro _ vBuf)
      exact pure_sepConj_intro_left ⟨hv24, hvLe, hv63, hvNe, hvBnd⟩ Entails.rfl
    have hk' := IRReaches.conseq
      (sepConj_mono_left F (sepConj_mono_left _ hpackHead)) hk
    ir_enter; ir_steps
    rw [mod64_6, hw_varint_raw, bv_ofNat_add hv_acc, bv_ofNat_add hv_sum,
        cc_sub_ofNat_false (by omega) hv_sum]
    ir_branch_bv hcc
    · simp at hcc
    · ir_enter
      cases vs with
      | nil =>
        have hne : ConditionHolds .NE (subPState (BitVec.ofNat 64 1) 1#64) = false := by decide
        simp only [List.length_singleton]
        rw [hne]; ir_branch_bv hne'
        · simp at hne'
        · have heq : v.length + acc + varintLen (BitVec.ofNat 64 v.length) =
              acc + prevBodySum [v] := by simp only [prevBodySum]; omega
          rw [heq]; exact IRReaches.conseq (by sep_perm) hk'
      | cons v1 vsRest =>
        have hne : ConditionHolds .NE (subPState (BitVec.ofNat 64 (v1 :: vsRest).length.succ) 1#64) = true := by
          rw [fuse_sub_NE, bne_iff_ne]; intro heq
          have ht := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by simpa [List.length_cons] using hlen)] at ht
          simp only [List.length_cons] at ht; omega
        simp only [List.length_cons] at hne ⊢
        rw [hne]; ir_branch_bv hne'
        · rw [sub_one_ofNat64 (by simp only [List.length_cons] at hlen; omega),
              show elemPtr + 16#64 + 24#64 = (elemPtr + 24#64) + 16#64 by bv_omega]
          have hacc' : (v.length + acc + varintLen (BitVec.ofNat 64 v.length)) +
              prevBodySum (v1 :: vsRest) = acc + prevBodySum (v :: v1 :: vsRest) := by
            simp only [prevBodySum]; omega
          exact IRReaches.conseq (by sep_perm) <|
            sr_prev_len_loop_ir block pLenV currLenV w0 sretPtr pBuf
              vsRest v1 (elemPtr + 24#64) (v.length + acc + varintLen (BitVec.ofNat 64 v.length))
              (ptsToU64 elemPtr .full (BitVec.ofNat 64 vCap) ∗
               ptsToU64 (elemPtr + 8#64) .full vBuf ∗
               ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗
               (if vCap = 0 then emp
                else ptsTo vBuf .full v ∗
                  ptsToUninit (vBuf + BitVec.ofNat 64 v.length) (vCap - v.length) ∗ block vBuf vCap) ∗ F)
              (by omega) (by simp only [List.length_cons] at hlen ⊢; omega)
              (by rw [hacc']; exact IRReaches.conseq (by sep_perm) hk')
        · simp at hne'

/-! ## 4. Loop 2: `prev` Delimited-Bytes Encode Loop (`B27 -> B34`) -/

private theorem sr_prev_encode_loop_ir {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {chainStack : Nat}
    (m : MallocngIface onExit pl) (ssPhys ssSlots : ProtoSessionData → Nat) (dqRec : Dfrac)
    (ab : Nat → BitVec 64) (post : List Val → SepProp)
    (outBuf w0 sretPtr : BitVec 64) (totalLen : Nat)
    (hvOut : VecCapFacts (ab 0 + 368#64) outBuf totalLen) :
    ∀ (vs : List (List (BitVec 8))) (v : List (BitVec 8)) (elemPtr : BitVec 64)
      (bs : List (BitVec 8)) (F : SepProp),
      24 * (v :: vs).length < 2 ^ 64 →
      bs.length + (encodePrevSessions (v :: vs)).length ≤ totalLen →
      IRReaches sessionRecordSerIR (srCallees m ssPhys ssSlots dqRec chainStack) ab post 34
        [.i64 w0, .i64 sretPtr]
        (VecU8CapOwn (ab 0 + 368#64) outBuf totalLen (bs ++ encodePrevSessions (v :: vs)) ∗
         RustVecU8SliceOwn m.Block elemPtr .full (v :: vs) ∗ F) →
      IRReaches sessionRecordSerIR (srCallees m ssPhys ssSlots dqRec chainStack) ab post 27
        [.i64 (elemPtr + 16#64), .i64 (BitVec.ofNat 64 bs.length),
         .i64 0x12#64, .i64 (BitVec.ofNat 64 (24 * (v :: vs).length)),
         .i64 w0, .i64 sretPtr]
        (VecU8CapOwn (ab 0 + 368#64) outBuf totalLen bs ∗
         RustVecU8SliceOwn m.Block elemPtr .full (v :: vs) ∗ F)
  | vs, v, elemPtr, bs, F, h24, hfit, hk => by
    have ⟨hv_bnd, hv_pos, htot63, hv_ne, hv_buf⟩ := hvOut
    have hv_delim_len : (encodeDelimited 0x12#8 v).length = 1 + varintLen (BitVec.ofNat 64 v.length) + v.length := by
      rw [encodeDelimited_length]; dsimp only [nestedMsgFieldLen]
    have hfit_v : bs.length + (1 + varintLen (BitVec.ofNat 64 v.length) + v.length) ≤ totalLen := by
      simp only [encodePrevSessions, List.length_append] at hfit; omega
    have hvar_pos : 1 ≤ varintLen (BitVec.ofNat 64 v.length) := (varintLen_bounds _).1
    dsimp only [RustVecU8SliceOwn] at hk ⊢
    rw [rustVecU8Own_eq_dataRest m.Block elemPtr .full v] at hk ⊢
    ir_exists vCap; ir_exists vBuf
    ir_pure_left ⟨hv24, hvLe, hv63, hvNe, hvBnd⟩
    have hrepackV :
        (ptsToU64 elemPtr .full (BitVec.ofNat 64 vCap) ∗
         ptsToU64 (elemPtr + 8#64) .full vBuf ∗
         ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗
         VecDataRest m.Block vBuf .full vCap v) ⊢
        (∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
          ⌜elemPtr.toNat + 24 ≤ 2 ^ 64 ∧ v.length ≤ cap ∧ cap < 2 ^ 63 ∧
            bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
          ptsToU64 elemPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (elemPtr + 8#64) .full bufPtr ∗
          ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗
          VecDataRest m.Block bufPtr .full cap v) := by
      refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) vCap)
      refine Entails.trans ?_ (sepExists_intro _ vBuf)
      exact pure_sepConj_intro_left ⟨hv24, hvLe, hv63, hvNe, hvBnd⟩ Entails.rfl
    have hk' := IRReaches.conseq
      (sepConj_mono_right _ (sepConj_mono_left F (sepConj_mono_left _ hrepackV))) hk
    ir_sep_apply (vecU8CapOwn_drop_pure (vecPtr := ab 0 + 368#64) (bufPtr := outBuf) (cap := totalLen) bs (by omega))
    ir_enter; ir_steps
    have hcap_ne : ConditionHolds .EQ (subPState (BitVec.ofNat 64 totalLen) (BitVec.ofNat 64 bs.length)) = false := by
      rw [fuse_sub_EQ, beq_eq_false_iff_ne]; intro heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at ht; omega
    rw [hcap_ne]; ir_branch_bv hcap_eq
    · simp at hcap_eq
    · ir_enter; ir_steps
      ir_sep_apply (vecU8CapOwn_close_byte (vecPtr := ab 0 + 368#64) (bufPtr := outBuf) (cap := totalLen)
        bs 0x12#8 hvOut (by omega))
      ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 v.length)
        (ab 0 + 368#64) outBuf totalLen (bs ++ [0x12#8]))
      rotate_left 1
      · refine ⟨rfl, rfl, ?_⟩
        simp only [List.length_append, List.length_singleton, encodeVarint_length]; omega
      let bs1 := (bs ++ [0x12#8]) ++ encodeVarint (BitVec.ofNat 64 v.length)
      have hbs1_len : bs1.length = bs.length + 1 + varintLen (BitVec.ofNat 64 v.length) := by
        dsimp only [bs1]; simp only [List.length_append, List.length_singleton, encodeVarint_length]
      ir_sep_apply (vecU8CapOwn_drop_copy (vecPtr := ab 0 + 368#64) (bufPtr := outBuf) (cap := totalLen)
        (n := v.length) bs1 (by omega))
      ir_steps
      have hsub_rem : BitVec.ofNat 64 totalLen - BitVec.ofNat 64 bs1.length =
          BitVec.ofNat 64 (totalLen - bs1.length) := by
        apply BitVec.eq_of_toNat_eq
        have hle : BitVec.ofNat 64 bs1.length ≤ BitVec.ofNat 64 totalLen := by
          rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
      have hhi : ConditionHolds .HI
          (subPState (BitVec.ofNat 64 v.length) (BitVec.ofNat 64 totalLen - BitVec.ofNat 64 bs1.length)) = false := by
        rw [hsub_rem, fuse_sub_HI]
        simp only [BitVec.lt_def, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        exact decide_eq_false (by omega)
      rw [hhi]; ir_branch_bv hhi'
      · simp at hhi'
      · -- `B29`: if `v.length ≠ 0` copy via `B25`, else skip via `B30` -> join at `B26`
        have hjoin26 :
            IRReaches sessionRecordSerIR (srCallees m ssPhys ssSlots dqRec chainStack) ab post 26
              [.i64 (BitVec.ofNat 64 (24 * (v :: vs).length)),
               .i64 (elemPtr + 16#64), .i64 w0, .i64 sretPtr,
               .i64 (BitVec.ofNat 64 (bs1.length + v.length)), .i64 0x12#64]
              (VecU8CapOwn (ab 0 + 368#64) outBuf totalLen (bs ++ encodeDelimited 0x12#8 v) ∗
               ptsToU64 elemPtr .full (BitVec.ofNat 64 vCap) ∗
               ptsToU64 (elemPtr + 8#64) .full vBuf ∗
               ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗
               VecDataRest m.Block vBuf .full vCap v ∗
               RustVecU8SliceOwn m.Block (elemPtr + 24#64) .full vs ∗ F) := by
          ir_enter
          cases vs with
          | nil =>
            have heq : ConditionHolds .EQ (subPState (BitVec.ofNat 64 (24 * 1)) 24#64) = true := by decide
            simp only [List.length_singleton]
            rw [heq]; ir_branch_bv heq'
            · have hfin : bs ++ encodeDelimited 0x12#8 v = bs ++ encodePrevSessions [v] := by
                simp [encodePrevSessions]
              rw [hfin]; exact IRReaches.conseq (by sep_perm) hk'
            · simp at heq'
          | cons v1 vsRest =>
            have heq : ConditionHolds .EQ (subPState (BitVec.ofNat 64 (24 * (v1 :: vsRest).length.succ)) 24#64) = false := by
              rw [fuse_sub_EQ, beq_eq_false_iff_ne]; intro h0
              have ht := congrArg BitVec.toNat h0
              rw [BitVec.toNat_ofNat, show (24#64 : BitVec 64).toNat = 24 from rfl,
                  Nat.mod_eq_of_lt (by simpa [List.length_cons] using h24)] at ht
              simp only [List.length_cons] at ht; omega
            simp only [List.length_cons] at heq ⊢
            rw [heq]; ir_branch_bv heq'
            · simp at heq'
            · rw [sub24_mul_succ (by simpa [List.length_cons] using h24),
                  show elemPtr + 16#64 + 24#64 = (elemPtr + 24#64) + 16#64 by bv_omega,
                  show bs1.length + v.length = (bs ++ encodeDelimited 0x12#8 v).length by
                    rw [hbs1_len, List.length_append, hv_delim_len]; omega]
              have hfin : (bs ++ encodeDelimited 0x12#8 v) ++ encodePrevSessions (v1 :: vsRest) =
                  bs ++ encodePrevSessions (v :: v1 :: vsRest) := by
                simp only [encodePrevSessions, List.append_assoc]
              exact IRReaches.conseq (by sep_perm) <|
                sr_prev_encode_loop_ir m ssPhys ssSlots dqRec ab post outBuf w0 sretPtr totalLen hvOut
                  vsRest v1 (elemPtr + 24#64) (bs ++ encodeDelimited 0x12#8 v)
                  (ptsToU64 elemPtr .full (BitVec.ofNat 64 vCap) ∗
                   ptsToU64 (elemPtr + 8#64) .full vBuf ∗
                   ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗
                   VecDataRest m.Block vBuf .full vCap v ∗ F)
                  (by simp only [List.length_cons] at h24 ⊢; omega)
                  (by rw [← List.length_append, hfin, List.length_append]; exact hfit)
                  (by rw [hfin]; exact IRReaches.conseq (by sep_perm) hk')
        ir_enter; ir_branch_bv hvnz
        · have hv_pos : 0 < v.length := by
            by_contra hz; push Not at hz
            have h0 : v.length = 0 := by omega
            simp [h0] at hvnz
          ir_sep_apply (vecDataRest_of_pos m.Block vBuf .full vCap v (by omega))
          have hv_tn : (BitVec.ofNat 64 v.length).toNat = v.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          ir_enter; ir_steps
          have hpts : ptsToUninit (outBuf + BitVec.ofNat 64 bs1.length) v.length =
              ptsToUninit (outBuf + BitVec.ofNat 64 bs1.length) (BitVec.ofNat 64 v.length).toNat := by
            rw [hv_tn]
          ir_sep_rw [hpts]
          ir_call (memcpyUninitSpec .full v)
          rotate_left 1
          · exact ⟨by rw [hv_tn],
              by rw [hv_tn, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                     Nat.mod_eq_of_lt (by omega)]; omega,
              by rw [hv_tn]; omega⟩
          ir_steps
          ir_pure_left _
          ir_sep_apply (vecU8CapOwn_close_slice (vecPtr := ab 0 + 368#64) (bufPtr := outBuf)
            (cap := totalLen) bs1 v hvOut (by omega))
          have hbs1v : bs1 ++ v = bs ++ encodeDelimited 0x12#8 v := by
            dsimp only [bs1, encodeDelimited]; simp [List.append_assoc]
          have hrepackData :
              (ptsTo vBuf .full v ∗
               ptsToUninit (vBuf + BitVec.ofNat 64 v.length) (vCap - v.length) ∗
               m.Block vBuf vCap) ⊢
              VecDataRest m.Block vBuf .full vCap v := by
            dsimp only [VecDataRest]; simp only [show vCap ≠ 0 by omega, ↓reduceIte]; exact Entails.rfl
          rw [bv_ofNat_add (by omega)]
          exact IRReaches.conseq (by simp only [↓reduceIte]; rw [hbs1v]; sep_rw [hrepackData]; sep_perm) hjoin26
        · have hv0 : v = [] := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff (by omega)).mp (by
            simpa [bne_eq_false_iff_eq] using hvnz))
          subst hv0
          ir_enter
          have hbs1_eq : bs1 = bs ++ encodeDelimited 0x12#8 [] := by
            dsimp only [bs1, encodeDelimited]; simp [List.append_assoc]
          have hrepackCap :
              (ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 totalLen) ∗
               ptsToU64 (ab 0 + 368#64 + 8#64) .full outBuf ∗
               ptsToU64 (ab 0 + 368#64 + 16#64) .full (BitVec.ofNat 64 bs1.length) ∗
               ptsTo outBuf .full bs1 ∗
               ptsToUninit (outBuf + BitVec.ofNat 64 bs1.length) 0 ∗
               ptsToUninit (outBuf + BitVec.ofNat 64 (bs1.length + 0)) (totalLen - (bs1.length + 0))) ⊢
              VecU8CapOwn (ab 0 + 368#64) outBuf totalLen bs1 := by
            dsimp only [VecU8CapOwn]
            simp only [Nat.add_zero, ptsToUninit_zero, emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd]
            exact pure_sepConj_intro_left
              ⟨hv_bnd, by omega, hv_pos, htot63, hv_ne, hv_buf⟩
              Entails.rfl
          simp only [List.length_nil, Nat.add_zero] at hjoin26 ⊢
          exact IRReaches.conseq (by sep_rw [hrepackCap]; rw [hbs1_eq]; sep_perm) hjoin26

/-! ## 5. Loop 3 & Stage 4: `sret` Write + Drop Cleanup (`B34 -> B43`) -/

private theorem sr_prev_drop_loop_ir {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {chainStack : Nat}
    (m : MallocngIface onExit pl) (ssPhys ssSlots : ProtoSessionData → Nat) (dqRec : Dfrac)
    (ab : Nat → BitVec 64) (post : List Val → SepProp) (pBuf : BitVec 64) (pa sa : Nat) :
    ∀ (vs : List (List (BitVec 8))) (v : List (BitVec 8)) (elemPtr : BitVec 64) (F : SepProp),
      24 * (v :: vs).length < 2 ^ 63 →
      elemPtr.toNat + 24 * (v :: vs).length ≤ 2 ^ 64 →
      IRReaches sessionRecordSerIR (srCallees m ssPhys ssSlots dqRec chainStack) ab post 41 [.i64 pBuf]
        (ptsToUninit elemPtr (24 * (v :: vs).length) ∗ m.Heap pa sa ∗ F) →
      IRReaches sessionRecordSerIR (srCallees m ssPhys ssSlots dqRec chainStack) ab post 39
        [.i64 (elemPtr + 8#64), .i64 (BitVec.ofNat 64 (v :: vs).length), .i64 pBuf]
        (RustVecU8SliceOwn m.Block elemPtr .full (v :: vs) ∗ m.Heap pa sa ∗ F)
  | vs, v, elemPtr, F, h24, hbnd, hk => by
    have hlen64 : (v :: vs).length < 2 ^ 64 := by simp only [List.length_cons] at h24 ⊢; omega
    dsimp only [RustVecU8SliceOwn, RustVecU8Own]
    ir_exists vCap; ir_exists vBuf
    ir_pure_left ⟨_, hvLe, hv63, hvNe, _⟩
    have hjoin38 :
        IRReaches sessionRecordSerIR (srCallees m ssPhys ssSlots dqRec chainStack) ab post 38
          [.i64 (BitVec.ofNat 64 (v :: vs).length), .i64 (elemPtr + 8#64), .i64 pBuf]
          (ptsToUninit elemPtr 24 ∗ RustVecU8SliceOwn m.Block (elemPtr + 24#64) .full vs ∗
           m.Heap pa sa ∗ F) := by
      ir_enter
      cases vs with
      | nil =>
        have heq : ConditionHolds .EQ (subPState (BitVec.ofNat 64 1) 1#64) = true := by decide
        simp only [List.length_singleton, Nat.mul_one, RustVecU8SliceOwn] at hk ⊢
        rw [heq]; ir_branch_bv heq'
        · exact IRReaches.conseq (by sep_perm) hk
        · simp at heq'
      | cons v1 vsRest =>
        have heq : ConditionHolds .EQ (subPState (BitVec.ofNat 64 (v1 :: vsRest).length.succ) 1#64) = false := by
          rw [fuse_sub_EQ, beq_eq_false_iff_ne]; intro h0
          have ht := congrArg BitVec.toNat h0
          rw [BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by simpa [List.length_cons] using hlen64)] at ht
          simp only [List.length_cons] at ht; omega
        simp only [List.length_cons] at heq ⊢
        rw [heq]; ir_branch_bv heq'
        · simp at heq'
        · rw [sub_one_ofNat64 (by simp only [List.length_cons] at hlen64; omega),
              show elemPtr + 8#64 + 24#64 = (elemPtr + 24#64) + 8#64 by bv_omega]
          have hbnd' : (elemPtr + 24#64).toNat + 24 * (v1 :: vsRest).length ≤ 2 ^ 64 := by
            rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
                Nat.mod_eq_of_lt (by simp only [List.length_cons] at hbnd; omega)]
            simp only [List.length_cons] at hbnd ⊢; omega
          refine IRReaches.conseq (by sep_perm) <|
            sr_prev_drop_loop_ir m ssPhys ssSlots dqRec ab post pBuf pa sa
              vsRest v1 (elemPtr + 24#64) (ptsToUninit elemPtr 24 ∗ F)
              (by simp only [List.length_cons] at h24 ⊢; omega) hbnd' ?_
          refine IRReaches.conseq ?_ hk
          rw [show 24 * (v :: v1 :: vsRest).length = 24 + 24 * (v1 :: vsRest).length by
                simp only [List.length_cons]; omega,
              ptsToUninit_add (addr := elemPtr) (m := 24) (n := 24 * (v1 :: vsRest).length) (by
                simp only [List.length_cons] at hbnd ⊢; omega)]
          sep_perm
    ir_enter; ir_steps; ir_branch_bv hcap0
    · have hc0 : vCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0
      subst hc0; simp only [↓reduceIte]
      ir_sep_apply (uninit_of_vecHdr24 elemPtr 0#64 vBuf (BitVec.ofNat 64 v.length))
      exact IRReaches.conseq (by sep_perm) hjoin38
    · have hc_ne : vCap ≠ 0 := fun hz => by subst hz; simp at hcap0
      simp only [hc_ne, ↓reduceIte]
      ir_sep_apply (forget_vec_data_bupd vBuf vCap v hvLe (by omega))
      ir_enter; ir_steps
      ir_call (freeNoRefundSpec m.Heap m.Block vBuf vCap pa sa m.freeStackNeed)
      ir_steps
      ir_sep_apply (uninit_of_vecHdr24 elemPtr (BitVec.ofNat 64 vCap) vBuf (BitVec.ofNat 64 v.length))
      exact IRReaches.conseq (by sep_perm) hjoin38

private theorem sr_sret_and_drop_b34 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {chainStack : Nat}
    (m : MallocngIface onExit pl) (ssPhys ssSlots : ProtoSessionData → Nat) (dqRec : Dfrac)
    (ab : Nat → BitVec 64) (post : List Val → SepProp)
    (sretPtr pBuf w0 : BitVec 64) (pCap pa sa : Nat)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hx23_opt : (w0 + 1#64 == 0#64) = curr.isNone) (F : SepProp)
    (hret : (ptsToUninit (ab 0) 704 ∗
      ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (sessEnc prev curr) ∗
      m.Heap pa sa ∗ F) ⊢ post []) :
    IRReaches sessionRecordSerIR (srCallees m ssPhys ssSlots dqRec chainStack) ab post 34
      [.i64 w0, .i64 sretPtr]
      (ptsToUninit sretPtr 48 ∗
       RustVecU8Own m.Block (ab 0 + 368#64) .full (encodeRecordStructure prev curr) ∗
       ptsToUninit (ab 0 + 392#64) 312 ∗
       VecVecU8Open m.Block (ab 0) pBuf pCap prev ∗
       OptSessionStructureOwn m.Block (ab 0 + 24#64) .full curr ∗
       m.Heap pa sa ∗ F) := by
  let outBs := encodeRecordStructure prev curr
  dsimp only [RustVecU8Own]
  ir_exists oCap; ir_exists oBuf
  ir_pure_left ⟨_, hoLe, ho63, hoNe, hoBnd⟩
  simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  refine IRReaches.conseq (by
    rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 40) (by decide),
        ptsToUninit_add (addr := sretPtr + 8#64) (m := 16) (n := 24) (by decide),
        ptsToUninit_add (addr := (sretPtr + 8#64) + 16#64) (m := 8) (n := 16) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [← sepConj_assoc (ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 oCap)),
        show (ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 oCap) ∗
              ptsToU64 (ab 0 + 376#64) .full oBuf) =
        ptsTo (ab 0 + 368#64) .full (leBytes128 (oBuf ++ BitVec.ofNat 64 oCap)) from by
          have h := ptsToU64_pair_eq (ab 0 + 368#64) (BitVec.ofNat 64 oCap) oBuf
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
          rw [AtomSep.Pure.leBytes128_append]; exact h]
    sep_perm) ?_
  ir_materialize_uninit (sretPtr + 32#64), sretPad, hsretPad
  -- Join at `B36` after dropping `OptSessionStructureOwn` at `ab 0 + 24`
  have hjoin36 :
      IRReaches sessionRecordSerIR (srCallees m ssPhys ssSlots dqRec chainStack) ab post 36 []
        (ptsToUninit (ab 0 + 24#64) 344 ∗ ptsToUninit (ab 0 + 368#64) 336 ∗
         VecVecU8Open m.Block (ab 0) pBuf pCap prev ∗
         ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (sessEnc prev curr) ∗
         m.Heap pa sa ∗ F) := by
    dsimp only [VecVecU8Open, VecVecU8OpenRest]
    ir_pure_left ⟨_, hpLe, hp63, hp24_63, hpNe, _, hpBnd⟩
    have hjoin41 :
        IRReaches sessionRecordSerIR (srCallees m ssPhys ssSlots dqRec chainStack) ab post 41 [.i64 pBuf]
          (ptsToU64 (ab 0) .full (BitVec.ofNat 64 pCap) ∗
           ptsToU64 (ab 0 + 8#64) .full pBuf ∗
           ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
           (if pCap = 0 then emp else ptsToUninit pBuf (24 * pCap) ∗ m.Block pBuf (24 * pCap)) ∗
           ptsToUninit (ab 0 + 24#64) 344 ∗ ptsToUninit (ab 0 + 368#64) 336 ∗
           ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (sessEnc prev curr) ∗
           m.Heap pa sa ∗ F) := by
      have hjoin43 :
          IRReaches sessionRecordSerIR (srCallees m ssPhys ssSlots dqRec chainStack) ab post 43 []
            (ptsToU64 (ab 0) .full (BitVec.ofNat 64 pCap) ∗
             ptsToU64 (ab 0 + 8#64) .full pBuf ∗
             ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
             ptsToUninit (ab 0 + 24#64) 344 ∗ ptsToUninit (ab 0 + 368#64) 336 ∗
             ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (sessEnc prev curr) ∗
             m.Heap pa sa ∗ F) := by
        ir_sep_apply (uninit_of_vecHdr24 (ab 0) (BitVec.ofNat 64 pCap) pBuf (BitVec.ofNat 64 prev.length))
        ir_enter; ir_ret
        refine Entails.trans ?_ hret
        rw [show (704 : Nat) = 24 + (344 + 336) from rfl,
            ptsToUninit_add (addr := ab 0) (m := 24) (n := 344 + 336) (by decide),
            ptsToUninit_add (addr := ab 0 + 24#64) (m := 344) (n := 336) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
      ir_enter; ir_steps; ir_branch_bv hpc0
      · have h0 : pCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hpc0
        subst h0; simp only [↓reduceIte]
        exact IRReaches.conseq (by sep_perm) hjoin43
      · have hne : pCap ≠ 0 := fun hz => by subst hz; simp at hpc0
        simp only [hne, ↓reduceIte]
        ir_enter
        rw [mul24_shift_eq (by omega)]
        ir_call (freeNoRefundSpec m.Heap m.Block pBuf (24 * pCap) pa sa m.freeStackNeed)
        ir_steps
        exact IRReaches.conseq (by sep_perm) hjoin43
    ir_enter; ir_steps; ir_branch_bv hpl0
    · have hnil : prev = [] := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff (by omega)).mp hpl0)
      subst hnil
      simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, RustVecU8SliceOwn]
      exact IRReaches.conseq (by sep_perm) hjoin41
    · cases prev with
      | nil => simp at hpl0
      | cons v vs =>
        have hpc_ne : pCap ≠ 0 := by simp only [List.length_cons] at hpLe; omega
        simp only [hpc_ne, ↓reduceIte] at hjoin41 ⊢
        ir_enter
        refine IRReaches.conseq (by sep_perm) <|
          sr_prev_drop_loop_ir m ssPhys ssSlots dqRec ab post pBuf pa sa vs v pBuf _
            (by omega) (by omega) ?_
        refine IRReaches.conseq ?_ hjoin41
        have hmerge : 24 * pCap = 24 * (v :: vs).length + 24 * (pCap - (v :: vs).length) := by omega
        rw [hmerge, ptsToUninit_add (addr := pBuf) (m := 24 * (v :: vs).length)
              (n := 24 * (pCap - (v :: vs).length)) (by omega)]
        sep_perm
  have hpack_b34 :
      (ptsToU64 sretPtr .full 18446744073709551614#64 ∗
       ptsTo (sretPtr + 8#64) .full (leBytes128 (oBuf ++ BitVec.ofNat 64 oCap)) ∗
       ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 outBs.length) ∗
       ptsTo (sretPtr + 32#64) .full sretPad ∗
       (if oCap = 0 then emp
        else ptsTo oBuf .full outBs ∗
          ptsToUninit (oBuf + BitVec.ofNat 64 outBs.length) (oCap - outBs.length) ∗
          m.Block oBuf oCap) ∗
       ptsTo (ab 0 + 368#64) .full (leBytes128 (oBuf ++ BitVec.ofNat 64 oCap)) ∗
       ptsToU64 (ab 0 + 384#64) .full (BitVec.ofNat 64 outBs.length) ∗
       ptsToUninit (ab 0 + 392#64) 312) ⊢
      |==> (ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (sessEnc prev curr) ∗
            ptsToUninit (ab 0 + 368#64) 336) := by
    rw [AtomSep.Pure.leBytes128_append,
        ← ptsToU64_pair_eq (sretPtr + 8#64) (BitVec.ofNat 64 oCap) oBuf,
        ← ptsToU64_pair_eq (ab 0 + 368#64) (BitVec.ofNat 64 oCap) oBuf]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hres := pack_result_ok_vec m.Block sretPtr oBuf oCap outBs sretPad hsret48 hsretPad hoLe ho63 hoNe hoBnd
    dsimp only [resultOkNeg2Word] at hres
    have hhdr := uninit_of_vecHdr24 (ab 0 + 368#64) (BitVec.ofNat 64 oCap) oBuf (BitVec.ofNat 64 outBs.length)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hhdr
    have hmerge336 :
        (ptsToUninit (ab 0 + 368#64) 24 ∗ ptsToUninit (ab 0 + 392#64) 312) ⊢
        ptsToUninit (ab 0 + 368#64) 336 := by
      rw [show (336 : Nat) = 24 + 312 from rfl,
          ptsToUninit_add (addr := ab 0 + 368#64) (m := 24) (n := 312) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
    let R34 : SepProp :=
      ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 oCap) ∗
      ptsToU64 (ab 0 + 376#64) .full oBuf ∗
      ptsToU64 (ab 0 + 384#64) .full (BitVec.ofNat 64 outBs.length) ∗
      ptsToUninit (ab 0 + 392#64) 312
    refine Entails.trans (Entails.trans (by dsimp only [R34]; sep_perm) (sepConj_mono_left R34 hres)) ?_
    refine Entails.trans (by dsimp only [R34]; sep_perm : _ ⊢
      (ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 oCap) ∗
       ptsToU64 (ab 0 + 376#64) .full oBuf ∗
       ptsToU64 (ab 0 + 384#64) .full (BitVec.ofNat 64 outBs.length)) ∗
      (ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (sessEnc prev curr) ∗
       ptsToUninit (ab 0 + 392#64) 312)) ?_
    refine Entails.trans (sepConj_mono_left _ hhdr) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    sep_rw [hmerge336]; sep_perm
  ir_enter; ir_steps
  cases curr with
  | none =>
    dsimp only [Option.isNone] at hx23_opt
    have heq : ConditionHolds .EQ (addPState w0 1#64) = true := by
      rw [fuse_add_EQ]; exact hx23_opt
    rw [heq]; ir_branch_bv h
    · simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
      ir_sep_apply hpack_b34
      dsimp only [OptSessionStructureOwn]
      ir_exists cTail; ir_pure_left ⟨_, hct336⟩
      have hm344 :
          (ptsToU64 (ab 0 + 24#64) .full vecNoneNicheWord ∗
           ptsTo ((ab 0 + 24#64) + 8#64) .full cTail) ⊢
          |==> ptsToUninit (ab 0 + 24#64) 344 := by
        have happ := ptsTo_append (addr := ab 0 + 24#64) (dq := .full)
          (bs1 := leBytes64 vecNoneNicheWord) (bs2 := cTail) (by simp [hct336])
        rw [show (leBytes64 vecNoneNicheWord).length = 8 by simp] at happ
        dsimp only [ptsToU64]
        rw [← happ]
        exact (show (leBytes64 vecNoneNicheWord ++ cTail).length = 344 by simp [hct336]) ▸
          ptsTo_uninit_of_full (ab 0 + 24#64) _
      ir_sep_apply hm344
      exact IRReaches.conseq (by sep_perm) hjoin36
    · simp at h
  | some sd =>
    dsimp only [Option.isNone] at hx23_opt
    have heq : ConditionHolds .EQ (addPState w0 1#64) = false := by
      rw [fuse_add_EQ]; exact hx23_opt
    rw [heq]; ir_branch_bv h
    · simp at h
    · simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
      ir_sep_apply hpack_b34
      dsimp only [OptSessionStructureOwn]
      ir_enter
      ir_call (dropGlueSessionStructureSpec m.Heap m.Block (ab 0 + 24#64) sd pa sa m.freeStackNeed)
      ir_steps
      exact IRReaches.conseq (by sep_perm) hjoin36

/-! ## 6. Main Theorem (`session_record_serialize_exact_gen_vdec_ok`) -/

@[expose] def srCostSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ssPhys ssSlots : ProtoSessionData → Nat)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat) (chainStack : Nat := 208) : AbiSpec where
  stackNeed := sessionRecordSerializeStackNeed m chainStack
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = recPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      SessionRecordSerializeBounded prev curr ∧
      optSessCost ssPhys curr + vecVecU8ClonePhysCost prev +
        outVecPhysCost (encodeRecordStructure prev curr).length ≤ physAvail ∧
      optSessCost ssSlots curr + vecVecU8CloneSlotsCost prev +
        outVecSlotsCost (encodeRecordStructure prev curr).length ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (sessEnc prev curr) ∗
    SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
    m.Heap (physAvail - (optSessCost ssPhys curr + vecVecU8ClonePhysCost prev +
        outVecPhysCost (encodeRecordStructure prev curr).length))
      (slotsAvail - (optSessCost ssSlots curr + vecVecU8CloneSlotsCost prev +
        outVecSlotsCost (encodeRecordStructure prev curr).length))

set_option maxHeartbeats 800000 in
theorem session_record_serialize_exact_gen_vdec_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {chainStack : Nat}
    (m : MallocngIface onExit pl) (ssPhys ssSlots : ProtoSessionData → Nat)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hser : ctx ⊢ ProtocolSessionSerializeCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolProstPrimitives onExit pl ctx m)
    (hssClone : ∀ (sretPtr srcPtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr sessionStructureCloneAtom.id) ctx
        (sessionStructureCloneCostSpec m.Heap m.Block m.Block ssPhys ssSlots
          sretPtr srcPtr dqRec sd pa sa m.mallocStackNeed chainStack))
    (hcs_ge : 208 ≤ chainStack := by decide) :
    AbiCallOk onExit (pl.atomAddr sessionRecordSerializeAtom.id) ctx
      (srCostSpec m ssPhys ssSlots sretPtr recPtr dqRec prev curr physAvail slotsAvail chainStack) := by
  have hcode : ctx ⊢ CodeAtomLoaded sessionRecordSerializeAtom pl :=
    Entails.trans hser (by unfold ProtocolSessionSerializeCoreCtx; sep_cancel)
  have hnonnull : ({ sessionRecordSerHints.layout with
      maxCalleeStack := (448 + chainStack) + Nat.max m.mallocStackNeed m.freeStackNeed } :
      VDec.Lift.FrameLayout).allAllocasNonNull = true :=
    VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by omega)
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
    sessionRecordSerializeAtom sessionRecordSerMachCFG sessionRecordSerHints sessionRecordSerIR
    (srCallees m ssPhys ssSlots dqRec chainStack)
    (srCostSpec m ssPhys ssSlots sretPtr recPtr dqRec prev curr physAvail slotsAvail chainStack)
    1 0 ((448 + chainStack) + Nat.max m.mallocStackNeed m.freeStackNeed) hcode
    sessionRecordSer_decompiled sessionRecordSer_all64 rfl rfl rfl
    (by dsimp [srCostSpec, sessionRecordSerializeStackNeed, sessionRecordSerHints]; omega)
    {} (sr_callees_ok m ssPhys ssSlots dqRec hpl halloc hcodecs hsess hrt hm hext hssClone hcs_ge) ?_
    (by decide) hnonnull (fun _ _ _ _ h => False.elim h)
  refine irFnOkWith_abiSret1 fun ab sret a0 hab => ?_
  rw [show sessionRecordSerIR.allocas = [704] from rfl, show sessionRecordSerIR.entry = 0 from rfl]
  dsimp only [VDec.IR.allocasUninit]
  have hpre_unfold :
      (srCostSpec m ssPhys ssSlots sretPtr recPtr dqRec prev curr physAvail slotsAvail chainStack).pre
        { x8 := sret, x0 := a0 } =
      (⌜sret = sretPtr ∧ a0 = recPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
        SessionRecordSerializeBounded prev curr ∧
        optSessCost ssPhys curr + vecVecU8ClonePhysCost prev +
          outVecPhysCost (encodeRecordStructure prev curr).length ≤ physAvail ∧
        optSessCost ssSlots curr + vecVecU8CloneSlotsCost prev +
          outVecSlotsCost (encodeRecordStructure prev curr).length ≤ slotsAvail⌝ ∗
       ptsToUninit sretPtr 48 ∗
       SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
       m.Heap physAvail slotsAvail) := rfl
  ir_sep_rw [hpre_unfold]
  ir_pure_left ⟨hx8, hx0, hsret48, hbnd, hpa, hsa⟩
  subst sret a0
  refine VDec.IR.IRReaches.mono_posts (fun _ => Entails.rfl)
    (fun _ => AtomSep.sepConj_elim_left _ (ptsToUninit (ab 0) 704 ∗ emp)) ?_
  have hab_bnd : (ab 0).toNat + 704 ≤ 2 ^ 64 := by
    have h := (hab.toBoundsOk 0 704 rfl).2
    dsimp only [Arm64.USER_VA_LIMIT] at h; omega
  have hab24_344 : (ab 0 + 24#64).toNat + 344 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hab368_336 : (ab 0 + 368#64).toNat + 336 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (368#64 : BitVec 64).toNat = 368 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hab368_24 : (ab 0 + 368#64).toNat + 24 ≤ 2 ^ 64 := by omega
  have hlt63 := max_malloc_req_lt_pow63
  obtain ⟨h24Max, hallMax, hcurrBnd, htotMax⟩ := hbnd
  let totalLen := (encodeRecordStructure prev curr).length
  have htot63 : totalLen < 2 ^ 63 := by dsimp only [totalLen]; omega
  have htot64 : totalLen < 2 ^ 64 := by omega
  let pa1 := physAvail - optSessCost ssPhys curr - vecVecU8ClonePhysCost prev
  let sa1 := slotsAvail - optSessCost ssSlots curr - vecVecU8CloneSlotsCost prev
  let pa2 := pa1 - outVecPhysCost totalLen
  let sa2 := sa1 - outVecSlotsCost totalLen
  have hpa2_eq : pa2 = physAvail - (optSessCost ssPhys curr + vecVecU8ClonePhysCost prev +
      outVecPhysCost totalLen) := by dsimp only [pa2, pa1]; omega
  have hsa2_eq : sa2 = slotsAvail - (optSessCost ssSlots curr + vecVecU8CloneSlotsCost prev +
      outVecSlotsCost totalLen) := by dsimp only [sa2, sa1]; omega
  -- Helper continuation from `B14` (allocation + encoding + sret/drop)
  have hB14 : ∀ (pBuf w0 : BitVec 64) (pCap : Nat),
      (w0 + 1#64 == 0#64) = curr.isNone →
      IRReaches sessionRecordSerIR (srCallees m ssPhys ssSlots dqRec chainStack) ab
        (fun rv => abiCallPostSret (srCostSpec m ssPhys ssSlots sretPtr recPtr dqRec prev curr physAvail slotsAvail chainStack)
          [.i64 sretPtr, .i64 recPtr] 0 rv ∗ ptsToUninit (ab 0) 704 ∗ emp)
        14 [.i64 (BitVec.ofNat 64 totalLen), .i64 w0, .i64 (BitVec.ofNat 64 prev.length),
            .i64 sretPtr, .i64 pBuf]
        (ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0 + 368#64) 336 ∗
         VecVecU8Open m.Block (ab 0) pBuf pCap prev ∗
         OptSessionStructureOwn m.Block (ab 0 + 24#64) .full curr ∗
         SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
         m.Heap pa1 sa1) := by
    intro pBuf w0 pCap hx23_opt
    have hB34_done :
        IRReaches sessionRecordSerIR (srCallees m ssPhys ssSlots dqRec chainStack) ab
          (fun rv => abiCallPostSret (srCostSpec m ssPhys ssSlots sretPtr recPtr dqRec prev curr physAvail slotsAvail chainStack)
            [.i64 sretPtr, .i64 recPtr] 0 rv ∗ ptsToUninit (ab 0) 704 ∗ emp)
          34 [.i64 w0, .i64 sretPtr]
          (ptsToUninit sretPtr 48 ∗
           RustVecU8Own m.Block (ab 0 + 368#64) .full (encodeRecordStructure prev curr) ∗
           ptsToUninit (ab 0 + 392#64) 312 ∗
           VecVecU8Open m.Block (ab 0) pBuf pCap prev ∗
           OptSessionStructureOwn m.Block (ab 0 + 24#64) .full curr ∗
           m.Heap pa2 sa2 ∗ SessionRecordRawOwn m.Block recPtr dqRec prev curr) :=
      sr_sret_and_drop_b34 m ssPhys ssSlots dqRec ab _ sretPtr pBuf w0 pCap pa2 sa2
        prev curr hsret48 hx23_opt (SessionRecordRawOwn m.Block recPtr dqRec prev curr)
        (by
          rw [hpa2_eq, hsa2_eq]
          simp only [abiCallPostSret, srCostSpec, totalLen, sepConj_emp]
          sep_perm)
    refine IRReaches.conseq (by
      rw [ptsToUninit_add (addr := ab 0 + 368#64) (m := 24) (n := 312) (by decide),
          ptsToUninit_add (addr := ab 0 + 368#64) (m := 16) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) ?_
    ir_enter; ir_branch_bv htot0
    · -- Fast path: `totalLen = 0` (`prev = [] ∧ curr = none`)
      have htl_z : totalLen = 0 := (ofNat64_eq_zero_iff htot64).mp htot0
      have hp_cf_z : (prevBodySum prev + prev.length) + currSessionFieldLen curr = 0 := by
        rw [← encodeRecordStructure_length]; exact htl_z
      have hprev_nil : prev = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hcurr_none : curr = none := by
        cases curr with
        | none => rfl
        | some sd => exfalso; dsimp only [currSessionFieldLen, nestedMsgFieldLen] at hp_cf_z; omega
      subst hprev_nil hcurr_none
      dsimp only [Option.isNone] at hx23_opt
      have hpa2_id : pa2 = pa1 := by dsimp only [pa2, totalLen, encodeRecordStructure, encodePrevSessions, outVecPhysCost]; simp
      have hsa2_id : sa2 = sa1 := by dsimp only [sa2, totalLen, encodeRecordStructure, encodePrevSessions, outVecSlotsCost]; simp
      ir_enter; ir_steps
      have hne_f : ConditionHolds .NE (addPState w0 1#64) = false := by
        rw [fuse_add_NE, bne_eq_false_iff_eq]; exact beq_iff_eq.mp hx23_opt
      rw [hne_f]; ir_branch_bv hne'
      · simp at hne'
      · ir_enter
        have hlen0 : (BitVec.ofNat 64 ([] : List (List (BitVec 8))).length == 0#64) = true := rfl
        rw [hlen0]; ir_branch_bv h0
        · rw [hpa2_id, hsa2_id] at hB34_done
          refine IRReaches.conseq ?_ hB34_done
          have hpack := pack_empty_rustVecU8 m.Block (ab 0 + 368#64) hab368_24
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack
          simp only [encodeRecordStructure, encodePrevSessions]
          sep_rw [hpack]; sep_perm
        · simp at h0
    · -- Non-empty path: `1 ≤ totalLen ≤ MAX_MALLOC_REQ`
      have htl_nz : totalLen ≠ 0 := fun hz => by rw [hz] at htot0; simp at htot0
      have htl_pos : 1 ≤ totalLen := by omega
      have htl_tn : (BitVec.ofNat 64 totalLen).toNat = totalLen := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64]
      have hpa2_m : pa2 = pa1 - mallocPhysCost totalLen := by
        dsimp only [pa2, outVecPhysCost]; simp [htl_nz]
      have hsa2_m : sa2 = sa1 - mallocSlotsCost totalLen := by
        dsimp only [sa2, outVecSlotsCost]; simp [htl_nz]
      ir_enter
      ir_call rustNoAllocShimSpec
      ir_steps
      have htl_nz' : (encodeRecordStructure prev curr).length ≠ 0 := htl_nz
      ir_call (rdlAllocSpec m.Heap m.Block pa1 sa1 m.mallocStackNeed) with outBuf
      rotate_left 1
      · rw [htl_tn]
        exact ⟨htl_pos, htotMax, by decide, by simpa using htl_pos,
          by dsimp only [pa1, outVecPhysCost] at hpa ⊢; rw [ite_eq_right (fun h => absurd h htl_nz')] at hpa; dsimp only [totalLen]; omega,
          by dsimp only [sa1, outVecSlotsCost] at hsa ⊢; rw [ite_eq_right (fun h => absurd h htl_nz')] at hsa; dsimp only [totalLen]; omega⟩
      ir_pure_left ⟨houtNe, _, _, houtBnd⟩
      rw [htl_tn] at houtBnd ⊢
      ir_steps
      have hvOut : VecCapFacts (ab 0 + 368#64) outBuf totalLen :=
        ⟨hab368_24, htl_pos, htot63, houtNe, houtBnd⟩
      have hout_ne0 : (outBuf == 0#64) = false := beq_eq_false_iff_ne.mpr houtNe
      rw [hout_ne0]; ir_branch_bv hoom
      · simp at hoom
      · -- Join at `B23` after encoding `curr` into `currOptBs curr`
        have hB23 :
            IRReaches sessionRecordSerIR (srCallees m ssPhys ssSlots dqRec chainStack) ab
              (fun rv => abiCallPostSret (srCostSpec m ssPhys ssSlots sretPtr recPtr dqRec prev curr physAvail slotsAvail chainStack)
                [.i64 sretPtr, .i64 recPtr] 0 rv ∗ ptsToUninit (ab 0) 704 ∗ emp)
              23 [.i64 (BitVec.ofNat 64 prev.length), .i64 w0, .i64 sretPtr, .i64 pBuf]
              (ptsToUninit sretPtr 48 ∗
               VecU8CapOwn (ab 0 + 368#64) outBuf totalLen (currOptBs curr) ∗
               m.Block outBuf totalLen ∗ ptsToUninit (ab 0 + 392#64) 312 ∗
               VecVecU8Open m.Block (ab 0) pBuf pCap prev ∗
               OptSessionStructureOwn m.Block (ab 0 + 24#64) .full curr ∗
               SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
               m.Heap pa2 sa2) := by
          ir_enter; cases prev with
          | nil =>
            have h0 : (BitVec.ofNat 64 0 == 0#64) = true := rfl
            simp only [List.length_nil]
            rw [h0]; ir_branch_bv hz
            · have hcurr_tot : currOptBs curr = encodeRecordStructure [] curr := by
                simpa [encodePrevSessions] using currOptBs_append_prev [] curr
              rw [hcurr_tot]
              ir_sep_apply (vecU8CapOwn_to_rustVecU8Own m.Block (ab 0 + 368#64) outBuf totalLen
                (encodeRecordStructure [] curr))
              exact IRReaches.conseq (by sep_perm) hB34_done
            · simp at hz
          | cons v vs =>
            have h24_lt : 24 * (v :: vs).length < 2 ^ 64 := by
              simp only [List.length_cons] at h24Max ⊢; omega
            have hnz : (BitVec.ofNat 64 (v :: vs).length == 0#64) = false := by
              rw [beq_eq_false_iff_ne]; intro h
              have ht := congrArg BitVec.toNat h
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [List.length_cons] at h24_lt; omega)] at ht
              simp at ht
            rw [hnz]; ir_branch_bv hz
            · simp at hz
            · dsimp only [VecU8CapOwn]
              ir_pure_left ⟨hvb, hcl, hcp, hc63, hbn, hbb⟩
              ir_enter; ir_steps
              rw [mul24_shift_eq h24_lt]
              have hrepack :
                  (ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 totalLen) ∗
                   ptsToU64 (ab 0 + 368#64 + 8#64) .full outBuf ∗
                   ptsToU64 (ab 0 + 368#64 + 16#64) .full (BitVec.ofNat 64 (currOptBs curr).length) ∗
                   ptsTo outBuf .full (currOptBs curr) ∗
                   ptsToUninit (outBuf + BitVec.ofNat 64 (currOptBs curr).length)
                     (totalLen - (currOptBs curr).length)) ⊢
                  VecU8CapOwn (ab 0 + 368#64) outBuf totalLen (currOptBs curr) :=
                pure_sepConj_intro_left ⟨hvb, hcl, hcp, hc63, hbn, hbb⟩ Entails.rfl
              ir_sep_apply hrepack
              dsimp only [VecVecU8Open]
              refine IRReaches.conseq (by sep_perm) <|
                sr_prev_encode_loop_ir m ssPhys ssSlots dqRec ab _ outBuf w0 sretPtr totalLen hvOut
                  vs v pBuf (currOptBs curr) _ h24_lt
                  (by rw [← List.length_append, currOptBs_append_prev]) ?_
              rw [currOptBs_append_prev (v :: vs) curr]
              ir_sep_apply (vecU8CapOwn_to_rustVecU8Own m.Block (ab 0 + 368#64) outBuf totalLen
                (encodeRecordStructure (v :: vs) curr))
              exact IRReaches.conseq (by dsimp only [VecVecU8Open]; sep_perm) hB34_done
        ir_enter; ir_steps
        rw [← hpa2_m, ← hsa2_m]
        cases curr with
        | none =>
          dsimp only [Option.isNone] at hx23_opt
          have heq : ConditionHolds .EQ (addPState w0 1#64) = true := by
            rw [fuse_add_EQ]; exact hx23_opt
          rw [heq]; ir_branch_bv h
          · have hpackCap0 :
                (ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 totalLen) ∗
                 ptsToU64 (ab 0 + 376#64) .full outBuf ∗
                 ptsToU64 (ab 0 + 384#64) .full 0#64 ∗
                 ptsToUninit outBuf totalLen) ⊢
                VecU8CapOwn (ab 0 + 368#64) outBuf totalLen [] := by
              dsimp only [VecU8CapOwn]
              simp only [List.length_nil, BitVec.add_zero, Nat.sub_zero,
                BitVec.add_assoc, BitVec.reduceAdd, AtomSep.ptsTo_nil, emp_sepConj]
              exact pure_sepConj_intro_left ⟨hab368_24, Nat.zero_le _, htl_pos, htot63, houtNe, houtBnd⟩ (by sep_perm)
            exact IRReaches.conseq (by dsimp only [currOptBs]; sep_rw [hpackCap0]; sep_perm) hB23
          · simp at h
        | some sd =>
          dsimp only [Option.isNone] at hx23_opt
          have heq : ConditionHolds .EQ (addPState w0 1#64) = false := by
            rw [fuse_add_EQ]; exact hx23_opt
          rw [heq]; ir_branch_bv h
          · simp at h
          · dsimp only [OptSessionStructureOwn, currOptBs] at hB23 ⊢
            have hcurr_fit : (encodeDelimited 0x0a#8 (encodeSessionStructure sd)).length ≤ totalLen := by
              have hc := currOptBs_append_prev prev (some sd)
              dsimp only [currOptBs] at hc
              dsimp only [totalLen]; rw [← hc, List.length_append]; omega
            have hss_lt : sessionStructureEncodedLen sd < 2 ^ 64 := by
              rw [encodeDelimited_length, encodeSessionStructure_length] at hcurr_fit
              dsimp only [nestedMsgFieldLen] at hcurr_fit; omega
            have htl_split : totalLen = 1 + (totalLen - 1) := by omega
            have hsplit_u : ptsToUninit outBuf totalLen =
                (ptsToUninit outBuf 1 ∗ ptsToUninit (outBuf + 1#64) (totalLen - 1)) := by
              conv => lhs; rw [htl_split]
              exact ptsToUninit_add (addr := outBuf) (m := 1) (n := totalLen - 1) (by omega)
            ir_sep_rw [hsplit_u]
            ir_enter; ir_enter; ir_steps
            have hpackByte :
                (ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 totalLen) ∗
                 ptsToU64 (ab 0 + 368#64 + 8#64) .full outBuf ∗
                 ptsToU64 (ab 0 + 384#64) .full (0#64 + 1#64) ∗
                 AtomSep.ptsToU8 outBuf .full (BitVec.truncate 8 10#32) ∗
                 ptsToUninit (outBuf + 1#64) (totalLen - 1)) ⊢
                VecU8CapOwn (ab 0 + 368#64) outBuf totalLen [0x0a#8] := by
              dsimp only [VecU8CapOwn, AtomSep.ptsToU8]
              simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd,
                show (0#64 : BitVec 64) + 1#64 = 1#64 from rfl,
                show BitVec.truncate 8 (10#32 : BitVec 32) = 0x0a#8 from rfl]
              exact pure_sepConj_intro_left ⟨hab368_24, htl_pos, htl_pos, htot63, houtNe, houtBnd⟩ (by sep_perm)
            ir_sep_apply hpackByte
            ir_call (sessionStructureEncodedLenSpec m.Block (ab 0 + 24#64) .full sd) with ssLenV
            rotate_left 1
            · exact ⟨rfl, hss_lt⟩
            ir_pure_left hssLenV
            rw [hssLenV, ← encodeSessionStructure_length sd]
            ir_steps
            ir_call (prostEncodeVarintCapSpec
              (BitVec.ofNat 64 (encodeSessionStructure sd).length)
              (ab 0 + 368#64) outBuf totalLen [0x0a#8])
            rotate_left 1
            · refine ⟨rfl, rfl, ?_⟩
              rw [encodeDelimited_length] at hcurr_fit
              dsimp only [nestedMsgFieldLen] at hcurr_fit
              simp only [List.length_singleton, encodeVarint_length]; omega
            ir_steps
            ir_call (SessionEncode4.sessionStructureEncodeRawU32Spec m.Block (ab 0 + 24#64)
              (ab 0 + 368#64) outBuf .full sd totalLen
              ([0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (encodeSessionStructure sd).length)))
            rotate_left 1
            · refine ⟨rfl, rfl, ?_⟩
              rw [encodeDelimited_length] at hcurr_fit
              dsimp only [nestedMsgFieldLen] at hcurr_fit
              simp only [List.length_append, List.length_singleton, encodeVarint_length]; omega
            have hdelim_eq :
                ([0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (encodeSessionStructure sd).length)) ++
                  encodeSessionStructure sd =
                encodeDelimited 0x0a#8 (encodeSessionStructure sd) := by
              simp [encodeDelimited]
            ir_steps
            rw [hdelim_eq]
            exact IRReaches.conseq (by sep_perm) hB23
  -- Helper continuation from `B5`/`B19` (encoded-length stage)
  have hB10 : ∀ (pBuf w0 : BitVec 64) (pCap : Nat),
      (w0 + 1#64 == 0#64) = curr.isNone →
      IRReaches sessionRecordSerIR (srCallees m ssPhys ssSlots dqRec chainStack) ab
        (fun rv => abiCallPostSret (srCostSpec m ssPhys ssSlots sretPtr recPtr dqRec prev curr physAvail slotsAvail chainStack)
          [.i64 sretPtr, .i64 recPtr] 0 rv ∗ ptsToUninit (ab 0) 704 ∗ emp)
        10 [.i64 (BitVec.ofNat 64 (prevBodySum prev + prev.length)),
            .i64 (BitVec.ofNat 64 (currSessionFieldLen curr)),
            .i64 w0, .i64 (BitVec.ofNat 64 prev.length), .i64 sretPtr, .i64 pBuf]
        (ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0 + 368#64) 336 ∗
         VecVecU8Open m.Block (ab 0) pBuf pCap prev ∗
         OptSessionStructureOwn m.Block (ab 0 + 24#64) .full curr ∗
         SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
         m.Heap pa1 sa1) := by
    intro pBuf w0 pCap hx23_opt
    have htot_eq := encodeRecordStructure_length prev curr
    ir_enter
    rw [cs_add_ofNat_false (by omega), bv_ofNat_add (by omega), ← htot_eq]
    ir_branch_bv hcs
    · simp at hcs
    · ir_enter
      have hbit63 : (!(BitVec.ofNat 64 totalLen).getLsbD 63) = true := by
        rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_lt_two_pow htot63]
      rw [hbit63]; ir_branch_bv hb
      · exact hB14 pBuf w0 pCap hx23_opt
      · simp at hb
  have hB5_join : ∀ (w0 : BitVec 64), (w0 + 1#64 == 0#64) = curr.isNone →
      IRReaches sessionRecordSerIR (srCallees m ssPhys ssSlots dqRec chainStack) ab
        (fun rv => abiCallPostSret (srCostSpec m ssPhys ssSlots sretPtr recPtr dqRec prev curr physAvail slotsAvail chainStack)
          [.i64 sretPtr, .i64 recPtr] 0 rv ∗ ptsToUninit (ab 0) 704 ∗ emp)
        5 [.i64 (BitVec.ofNat 64 (currSessionFieldLen curr)), .i64 w0, .i64 sretPtr]
        (ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0 + 368#64) 336 ∗
         RustVecVecU8Own m.Block (ab 0) .full prev ∗
         OptSessionStructureOwn m.Block (ab 0 + 24#64) .full curr ∗
         SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
         m.Heap pa1 sa1) := by
    intro w0 hx23_opt
    ir_sep_apply (rustVecVecU8Own_to_open m.Block (ab 0) prev)
    ir_exists pCap; ir_exists pBuf
    dsimp only [VecVecU8Open, VecVecU8OpenRest]
    ir_pure_left ⟨hp24, hpLe, hp63, hp24_63, hpNe, hpAl, hpBnd⟩
    have hrepackOpen :
        (RustVecU8SliceOwn m.Block pBuf .full prev ∗
         ptsToU64 (ab 0) .full (BitVec.ofNat 64 pCap) ∗
         ptsToU64 (ab 0 + 8#64) .full pBuf ∗
         ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
         (if pCap = 0 then emp
          else ptsToUninit (pBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗
            m.Block pBuf (24 * pCap))) ⊢
        VecVecU8Open m.Block (ab 0) pBuf pCap prev :=
      sepConj_mono_right _ (pure_sepConj_intro_left ⟨hp24, hpLe, hp63, hp24_63, hpNe, hpAl, hpBnd⟩ Entails.rfl)
    ir_enter; ir_steps; ir_branch_bv hpl0
    · have hnil : prev = [] := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff (by omega)).mp hpl0)
      subst hnil
      ir_enter
      rw [cc_zero_add_true]; ir_branch_bv hcc
      · simp only [prevBodySum, List.length_nil, Nat.add_zero] at hB10 ⊢
        exact IRReaches.conseq (by sep_rw [hrepackOpen]; sep_perm) (hB10 pBuf w0 pCap hx23_opt)
      · simp at hcc
    · cases prev with
      | nil => simp at hpl0
      | cons v vs =>
        have htot_eq := encodeRecordStructure_length (v :: vs) curr
        ir_enter
        refine IRReaches.conseq (by sep_perm) <|
          sr_prev_len_loop_ir m.Block (BitVec.ofNat 64 (v :: vs).length)
            (BitVec.ofNat 64 (currSessionFieldLen curr)) w0 sretPtr pBuf vs v pBuf 0 _
            (by omega) (by omega) ?_
        rw [Nat.zero_add]
        ir_enter
        rw [cs_add_ofNat_false (by omega), bv_ofNat_add (by omega)]
        ir_branch_bv hcs
        · simp at hcs
        · exact IRReaches.conseq (by sep_rw [hrepackOpen]; sep_perm) (hB10 pBuf w0 pCap hx23_opt)
  -- Helper continuation from `B3` (clone `prev`, store `w0`, copy `336` B back, branch to `B19`/`B4`)
  have hB3 : ∀ (w0 : BitVec 64) (tail336 : List (BitVec 8)) (W : SepProp),
      (w0 + 1#64 == 0#64) = curr.isNone → tail336.length = 336 →
      ((ptsToU64 (ab 0 + 24#64) .full w0 ∗ ptsTo (ab 0 + 32#64) .full tail336) ∗ W ⊢
        OptSessionStructureOwn m.Block (ab 0 + 24#64) .full curr) →
      IRReaches sessionRecordSerIR (srCallees m ssPhys ssSlots dqRec chainStack) ab
        (fun rv => abiCallPostSret (srCostSpec m ssPhys ssSlots sretPtr recPtr dqRec prev curr physAvail slotsAvail chainStack)
          [.i64 sretPtr, .i64 recPtr] 0 rv ∗ ptsToUninit (ab 0) 704 ∗ emp)
        3 [.i64 recPtr, .i64 w0, .i64 sretPtr]
        (ptsToUninit sretPtr 48 ∗
         ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 336 ∗
         ptsTo (ab 0 + 368#64) .full tail336 ∗ W ∗
         SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
         m.Heap (physAvail - optSessCost ssPhys curr) (slotsAvail - optSessCost ssSlots curr)) := by
    intro w0 tail336 W hx23_opt ht336 hpackCurr
    dsimp only [SessionRecordRawOwn, RustVecVecU8Own]
    ir_pure_left hrec368
    ir_exists sCap; ir_exists sBuf
    ir_pure_left ⟨hr24, hsLe, hs63, hs24_63, hsNe, hsAl, hsBnd⟩
    rw [rustVecVecU8Own_slice_split m.Block sBuf dqRec sCap prev hsLe]
    have hrepackRec :
        (ptsToU64 recPtr dqRec (BitVec.ofNat 64 sCap) ∗
         ptsToU64 (recPtr + 8#64) dqRec sBuf ∗
         ptsToU64 (recPtr + 16#64) dqRec (BitVec.ofNat 64 prev.length) ∗
         RustVecU8SliceOwn m.Block sBuf dqRec prev ∗
         (if sCap = 0 then emp
          else if dqRec = .full then
            ptsToUninit (sBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (sCap - prev.length)) ∗
            m.Block sBuf (24 * sCap)
          else emp) ∗
         OptSessionStructureOwn m.Block (recPtr + 24#64) dqRec curr) ⊢
        SessionRecordRawOwn m.Block recPtr dqRec prev curr := by
      dsimp only [SessionRecordRawOwn, RustVecVecU8Own]
      refine pure_sepConj_intro_left hrec368 ?_
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro (fun c => ∃ₛ b, _) sCap))
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ sBuf))
      rw [rustVecVecU8Own_slice_split m.Block sBuf dqRec sCap prev hsLe]
      exact Entails.trans (by sep_perm)
        (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hr24, hsLe, hs63, hs24_63, hsNe, hsAl, hsBnd⟩ Entails.rfl))
    ir_enter; ir_steps
    ir_call (vecVecU8CloneSpec m.Heap m.Block m.Block (ab 0) sBuf dqRec prev
      (physAvail - optSessCost ssPhys curr) (slotsAvail - optSessCost ssSlots curr) m.mallocStackNeed)
    rotate_left 1
    · exact ⟨rfl, rfl, rfl, by omega, h24Max, hallMax, by omega, by omega⟩
    ir_steps
    ir_call (memcpyUninitSpec .full tail336)
    rotate_left 1
    · exact ⟨by rw [ht336]; rfl,
        by rw [show (BitVec.zeroExtend 64 336#32).toNat = 336 from rfl,
               show BitVec.ofInt 64 32 = 32#64 from rfl,
               BitVec.toNat_add, show (32#64 : BitVec 64).toNat = 32 from rfl,
               Nat.mod_eq_of_lt (by omega)]; omega,
        by rw [show (BitVec.zeroExtend 64 336#32).toNat = 336 from rfl,
               show BitVec.ofInt 64 368 = 368#64 from rfl]; exact hab368_336⟩
    ir_steps
    cases curr with
    | none =>
      dsimp only [Option.isNone] at hx23_opt
      have heq : ConditionHolds .EQ (addPState w0 1#64) = true := by rw [fuse_add_EQ]; exact hx23_opt
      rw [heq]; ir_branch_bv h
      · simp only [show BitVec.ofInt 64 32 = 32#64 from rfl, show BitVec.ofInt 64 368 = 368#64 from rfl]
        ir_pure_left _
        ir_sep_apply hpackCurr
        ir_sep_apply hrepackRec
        ir_sep_apply ((show tail336.length = 336 from ht336) ▸ ptsTo_uninit_of_full (ab 0 + 368#64) tail336)
        -- `B19`: identical to `B5` with `currSessionFieldLen none = 0`
        ir_sep_apply (rustVecVecU8Own_to_open m.Block (ab 0) prev)
        ir_exists pCap; ir_exists pBuf
        dsimp only [VecVecU8Open, VecVecU8OpenRest]
        ir_pure_left ⟨hp24, hpLe, hp63, hp24_63, hpNe, hpAl, hpBnd⟩
        have hrepackOpen :
            (RustVecU8SliceOwn m.Block pBuf .full prev ∗
             ptsToU64 (ab 0) .full (BitVec.ofNat 64 pCap) ∗
             ptsToU64 (ab 0 + 8#64) .full pBuf ∗
             ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
             (if pCap = 0 then emp
              else ptsToUninit (pBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗
                m.Block pBuf (24 * pCap))) ⊢
            VecVecU8Open m.Block (ab 0) pBuf pCap prev :=
          sepConj_mono_right _ (pure_sepConj_intro_left ⟨hp24, hpLe, hp63, hp24_63, hpNe, hpAl, hpBnd⟩ Entails.rfl)
        ir_enter; ir_steps; ir_branch_bv hpl_nz
        · cases prev with
          | nil => simp at hpl_nz
          | cons v vs =>
            have htot_eq := encodeRecordStructure_length (v :: vs) none
            ir_enter
            refine IRReaches.conseq (by sep_perm) <|
              sr_prev_len_loop_ir m.Block (BitVec.ofNat 64 (v :: vs).length)
                0#64 w0 sretPtr pBuf vs v pBuf 0 _ (by omega) (by omega) ?_
            rw [Nat.zero_add]
            ir_enter
            rw [cs_add_ofNat_false (by omega), bv_ofNat_add (by omega)]
            ir_branch_bv hcs
            · simp at hcs
            · exact IRReaches.conseq (by sep_rw [hrepackOpen]; sep_perm) (hB10 pBuf w0 pCap hx23_opt)
        · have hnil : prev = [] := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff (by omega)).mp (by
            simpa [bne_eq_false_iff_eq] using hpl_nz))
          subst hnil
          ir_enter
          rw [cc_zero_add_true]; ir_branch_bv hcc
          · simp only [prevBodySum, List.length_nil, Nat.add_zero] at hB10 ⊢
            exact IRReaches.conseq (by sep_rw [hrepackOpen]; sep_perm) (hB10 pBuf w0 pCap hx23_opt)
          · simp at hcc
      · simp at h
    | some sd =>
      dsimp only [Option.isNone] at hx23_opt
      have heq : ConditionHolds .EQ (addPState w0 1#64) = false := by rw [fuse_add_EQ]; exact hx23_opt
      rw [heq]; ir_branch_bv h
      · simp at h
      · simp only [show BitVec.ofInt 64 32 = 32#64 from rfl, show BitVec.ofInt 64 368 = 368#64 from rfl]
        ir_pure_left _
        ir_sep_apply hpackCurr
        ir_sep_apply hrepackRec
        ir_sep_apply ((show tail336.length = 336 from ht336) ▸ ptsTo_uninit_of_full (ab 0 + 368#64) tail336)
        dsimp only [OptSessionStructureOwn] at hB5_join ⊢
        have hss_lt : sessionStructureEncodedLen sd < 2 ^ 64 := by
          have := encodeRecordStructure_length prev (some sd)
          dsimp only [currSessionFieldLen, nestedMsgFieldLen] at this; omega
        have hnest_lt : nestedMsgFieldLen (sessionStructureEncodedLen sd) < 2 ^ 64 := by
          have := encodeRecordStructure_length prev (some sd)
          dsimp only [currSessionFieldLen] at this; omega
        ir_enter
        ir_call (sessionStructureEncodedLenSpec m.Block (ab 0 + 24#64) .full sd) with ssLenV
        ir_pure_left hssLenV
        rw [hssLenV]
        ir_steps
        rw [mod64_6, hw_varint_raw, curr_len_add_eq hnest_lt]
        have hls_f : ConditionHolds .LS (subPState
            (BitVec.ofNat 64 (nestedMsgFieldLen (sessionStructureEncodedLen sd)))
            (BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 (sessionStructureEncodedLen sd))))) = false := by
          have := varintLen_bounds (BitVec.ofNat 64 (sessionStructureEncodedLen sd))
          exact ls_sub_ofNat_false (by dsimp only [nestedMsgFieldLen]; omega) hnest_lt
        rw [hls_f]; ir_branch_bv hls
        · simp at hls
        · exact IRReaches.conseq (by sep_perm) (hB5_join w0 hx23_opt)
  -- Entry `B0`: inspect `curr` niche at `recPtr + 24`, branch to `B2` (`none`) or `B1` (`some sd`)
  refine IRReaches.conseq (by
    rw [show (704 : Nat) = 368 + 336 from rfl,
        ptsToUninit_add (addr := ab 0) (m := 368) (n := 336) (by decide)]
    sep_perm) ?_
  dsimp only [SessionRecordRawOwn]
  ir_pure_left hrec368
  cases curr with
  | none =>
    dsimp only [OptSessionStructureOwn]
    ir_exists cTail; ir_pure_left ⟨hc344, hct336⟩
    ir_enter; ir_steps
    have heq : ConditionHolds .EQ (addPState vecNoneNicheWord 1#64) = true := by decide
    rw [heq]; ir_branch_bv h
    · ir_enter
      ir_materialize_uninit (ab 0 + 368#64), dummy336, hdummy336
      refine IRReaches.conseq (by
        rw [show (368 : Nat) = 24 + 344 from rfl,
            ptsToUninit_add (addr := ab 0) (m := 24) (n := 344) (by decide),
            show (344 : Nat) = 8 + 336 from rfl,
            ptsToUninit_add (addr := ab 0 + 24#64) (m := 8) (n := 336) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) ?_
      have hrepackSrc :
          (ptsToU64 (recPtr + 24#64) dqRec vecNoneNicheWord ∗
           ptsTo (recPtr + 32#64) dqRec cTail) ⊢
          OptSessionStructureOwn m.Block (recPtr + 24#64) dqRec none := by
        dsimp only [OptSessionStructureOwn]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        refine Entails.trans ?_ (sepExists_intro _ cTail)
        exact pure_sepConj_intro_left ⟨hc344, hct336⟩ Entails.rfl
      ir_sep_apply hrepackSrc
      rw [show (18446744073709551615#64 : BitVec 64) = vecNoneNicheWord from rfl]
      refine IRReaches.conseq ?_ (hB3 vecNoneNicheWord dummy336 emp rfl hdummy336 ?_)
      · dsimp only [SessionRecordRawOwn, optSessCost]
        simp only [Nat.sub_zero]
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
            (pure_sepConj_intro_left hrec368 Entails.rfl))))))))
        sep_perm
      · dsimp only [OptSessionStructureOwn]
        refine Entails.trans ?_ (sepExists_intro _ dummy336)
        refine pure_sepConj_intro_left ⟨hab24_344, hdummy336⟩ ?_
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    · simp at h
  | some sd =>
    have hpeek :
        OptSessionStructureOwn m.Block (recPtr + 24#64) dqRec (some sd) ⊢
        ∃ₛ locCap : Nat, ⌜locCap < 2 ^ 63⌝ ∗
          ptsToU64 (recPtr + 24#64) dqRec (BitVec.ofNat 64 locCap) ∗
          (ptsToU64 (recPtr + 24#64) dqRec (BitVec.ofNat 64 locCap) -∗
            SessionStructureOwn m.Block (recPtr + 24#64) dqRec sd) := by
      dsimp only [OptSessionStructureOwn, SessionStructureOwn]
      refine pure_sepConj_elim_left fun hsrc344 => ?_
      refine Entails.trans (sepConj_mono_left _ (by
        dsimp only [RustVecU8Own]; exact Entails.rfl)) ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun locCap => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun locBuf => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hloc24, hlocLe, hloc63, hlocNe, hlocBnd⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ locCap)
      refine pure_sepConj_intro_left hloc63 ?_
      refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (recPtr + 24#64) dqRec (BitVec.ofNat 64 locCap) ∗ _) ?_
      refine sepConj_mono_right _ (AtomSep.sepImp_intro ?_)
      refine pure_sepConj_intro_left hsrc344 ?_
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro (fun c => ∃ₛ b, _) locCap))
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ locBuf))
      exact Entails.trans (by sep_perm)
        (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hloc24, hlocLe, hloc63, hlocNe, hlocBnd⟩ Entails.rfl))
    ir_sep_apply hpeek
    ir_exists locCap; ir_pure_left hloc63
    ir_enter; ir_steps
    have heq : ConditionHolds .EQ (addPState (BitVec.ofNat 64 locCap) 1#64) = false := by
      rw [fuse_add_EQ]; exact SessionClone0.ofNat64_add_one_ne_zero hloc63
    rw [heq]; ir_branch_bv h
    · simp at h
    · ir_sep_apply (sepImp_mp (ptsToU64 (recPtr + 24#64) dqRec (BitVec.ofNat 64 locCap))
        (SessionStructureOwn m.Block (recPtr + 24#64) dqRec sd))
      refine IRReaches.conseq (by
        rw [show (368 : Nat) = 344 + 24 from rfl,
            ptsToUninit_add (addr := ab 0) (m := 344) (n := 24) (by decide)]
        sep_perm) ?_
      ir_enter
      ir_call (sessionStructureCloneCostSpec m.Heap m.Block m.Block ssPhys ssSlots
        (ab 0) (recPtr + 24#64) dqRec sd physAvail slotsAvail m.mallocStackNeed chainStack)
      rotate_left 1
      · exact ⟨rfl, rfl, by omega, hcurrBnd sd rfl,
          by dsimp only [optSessCost] at hpa; omega,
          by dsimp only [optSessCost] at hsa; omega⟩
      ir_sep_apply (sessionStructureOwn_reloc_split m.Block (ab 0) (ab 0 + 24#64) sd hab24_344)
      ir_exists w0; ir_exists tail336
      ir_pure_left ⟨hw0_ne, ht336⟩
      ir_steps
      ir_call (memcpyUninitSpec .full tail336)
      rotate_left 1
      · exact ⟨by rw [ht336]; rfl,
          by rw [show (BitVec.zeroExtend 64 336#32).toNat = 336 from rfl,
                 show BitVec.ofInt 64 368 = 368#64 from rfl]; exact hab368_336,
          by rw [show (BitVec.zeroExtend 64 336#32).toNat = 336 from rfl,
                 show BitVec.ofInt 64 8 = 8#64 from rfl,
                 BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
                 Nat.mod_eq_of_lt (by omega)]; omega⟩
      ir_steps
      simp only [show BitVec.ofInt 64 368 = 368#64 from rfl, show BitVec.ofInt 64 8 = 8#64 from rfl]
      ir_sep_apply (ptsTo_uninit_of_full (ab 0) (leBytes64 w0))
      ir_sep_apply ((show tail336.length = 336 from ht336) ▸ ptsTo_uninit_of_full (ab 0 + 8#64) tail336)
      have hreorg :
          (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 336 ∗ ptsToUninit (ab 0 + 344#64) 24) ⊢
          (ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 336) := by
        have h1 : ptsToUninit (ab 0) 368 =
            (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 336 ∗ ptsToUninit (ab 0 + 344#64) 24) := by
          rw [show (368 : Nat) = 8 + (336 + 24) from rfl,
              ptsToUninit_add (addr := ab 0) (m := 8) (n := 336 + 24) (by decide),
              ptsToUninit_add (addr := ab 0 + 8#64) (m := 336) (n := 24) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        have h2 : ptsToUninit (ab 0) 368 =
            (ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 336) := by
          rw [show (368 : Nat) = 24 + (8 + 336) from rfl,
              ptsToUninit_add (addr := ab 0) (m := 24) (n := 8 + 336) (by decide),
              ptsToUninit_add (addr := ab 0 + 24#64) (m := 8) (n := 336) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [← h1, h2]; exact Entails.rfl
      ir_sep_apply hreorg
      refine IRReaches.conseq ?_ (hB3 w0 tail336
          ((ptsToU64 (ab 0 + 24#64) .full w0 ∗ ptsTo ((ab 0 + 24#64) + 8#64) .full tail336) -∗
            SessionStructureOwn m.Block (ab 0 + 24#64) .full sd)
          hw0_ne ht336 ?_)
      · dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, optSessCost]
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
            (pure_sepConj_intro_left hrec368 Entails.rfl))))))))
        sep_perm
      · dsimp only [OptSessionStructureOwn]
        rw [show (ab 0 + 24#64) + 8#64 = ab 0 + 32#64 by bv_omega]
        exact Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) (sepImp_mp _ _)

end LibsignalBinary.Proofs.Protocol.SessionEncode5VDec
