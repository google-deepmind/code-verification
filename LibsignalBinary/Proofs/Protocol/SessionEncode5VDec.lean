/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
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
import ProofLib.Arm64.V5
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoV5SessionRecordSerDecomp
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
# `SessionRecord::serialize` (`P060`) ProofLib V5 Proof (`Protocol.SessionEncode5VDec`)

Proves `session_record_serialize_exact_gen_vdec_ok` against
`GeneratedLean.VDec.ProtoV5SessionRecordSerDecomp` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.SessionEncode5VDec

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk MachineRegs CodeAtomLoaded emp
  ptsTo ptsToU64 ptsToUninit ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full
  sepExists sepExists_intro sepExists_elim sepImp_mp emp_sepConj sepConj_emp sepConj_assoc
  sepConj_mono_left sepConj_mono_right pure_sepConj_intro_left pure_sepConj_elim_left)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (AllocaId BlockId CallConvId SymId V4CallSpec Val)
open ProofLib.Arm64.V4 (Arm64EnvCtx FrameChunksAbLayout arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidBlockCtx MidProg)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked aapcs64GprVals abiCallOk_of_wpProgCall_sret_first
  arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr arm64ExtSound_withCallFam_abiCallOk_gpr
  arm64ProgLinked_empty wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr0_bupd wpProgOps_call_ext_gpr1)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx ProtocolSessionCoreCtx)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolSessionSerializeCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word RustVecU8Own
  RustVecU8SliceOwn RustVecVecU8Own ProtoSessionData SessionStructureOwn OptSessionStructureOwn
  SessionRecordRawOwn ResultNeg2AnyErrOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (VecU8CapOwn prostEncodeVarintCapSpec ProtocolProstPrimitives)
open LibsignalBinary.Proofs.Protocol.AllocGrow (vecVecU8ClonePhysCost vecVecU8CloneSlotsCost
  vecVecU8CloneSpec vec_vec_u8_clone_atom_ok)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureSpec drop_glue_session_structure_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (varintLen varintLen_bounds nestedMsgFieldLen
  bv_ofNat_add hw_varint_raw)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen (sessionStructureEncodedLen
  sessionStructureEncodedLenSpec session_structure_encoded_len_ctx_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (memcpy_in_rt ptsToU64_pair_eq ofNat64_add_one_ne_zero)
open LibsignalBinary.Proofs.Protocol.SessionClone (sessionStructureCloneAtom sessionStructureCloneCostSpec)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (encodeDelimited encodeSessionStructure
  encodePrevSessions encodeRecordStructure sessEnc encodeVarint_length encodeDelimited_length)
open LibsignalBinary.Proofs.Protocol.SessionEncode2 (encodeSessionStructure_length VecCapFacts
  vecU8CapOwn_drop_pure vecU8CapOwn_close_byte vecU8CapOwn_drop_copy vecU8CapOwn_close_slice
  VecDataRest vecDataRest_of_pos rustVecU8Own_eq_dataRest rustVec_repack)
open LibsignalBinary.Proofs.Protocol.SessionEncode4 (session_structure_encode_raw_ctx_ok)
open LibsignalBinary.Proofs.Protocol.SessionEncode5a (sessionRecordSerializeAtom prevBodySum
  currSessionFieldLen encodeRecordStructure_length SessionRecordSerializeBounded outVecPhysCost
  outVecSlotsCost sessionRecordSerializeStackNeed sub_one_ofNat64 mul24_shift_eq sub24_mul_succ
  freeNoRefundSpec dealloc_no_refund_ok uninit_of_vecHdr24)
open LibsignalBinary.Proofs.Protocol.SessionEncode5b (optSessCost sessionStructureOwn_reloc_split
  rustVecVecU8Own_slice_split VecVecU8Open VecVecU8OpenRest rustVecVecU8Own_to_open)
open GeneratedLean.VDec.ProtoV5SessionRecordSerDecomp (sessionRecordSer_cc sessionRecordSer_ccTable
  sessionRecordSer_hints sessionRecordSer_l2 sessionRecordSer_lowerSoundWith)

/-! ## 1. Public Contract (`srCostSpec`) & V5 External Environment (`srExt`, `srProg`) -/

public abbrev srPhysNeed (ssPhys : ProtoSessionData → Nat)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) : Nat :=
  optSessCost ssPhys curr + vecVecU8ClonePhysCost prev +
    outVecPhysCost (encodeRecordStructure prev curr).length

public abbrev srSlotsNeed (ssSlots : ProtoSessionData → Nat)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) : Nat :=
  optSessCost ssSlots curr + vecVecU8CloneSlotsCost prev +
    outVecSlotsCost (encodeRecordStructure prev curr).length

@[expose] public def srCostSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ssPhys ssSlots : ProtoSessionData → Nat)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat) (chainStack : Nat := 208) : AbiSpec where
  stackNeed := sessionRecordSerializeStackNeed m chainStack
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = recPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      SessionRecordSerializeBounded prev curr ∧
      srPhysNeed ssPhys prev curr ≤ physAvail ∧ srSlotsNeed ssSlots prev curr ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (sessEnc prev curr) ∗
    SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
    m.Heap (physAvail - srPhysNeed ssPhys prev curr) (slotsAvail - srSlotsNeed ssSlots prev curr)

private def srEntrySym : SymId := 99

private def srSymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  match sessionRecordSer_hints.callees.find? (·.sym == s) with
  | some d => pl.resolveTarget d.target d.addend
  | none => match sessionRecordSer_hints.syms.find? (·.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none => pl.atomAddr sessionRecordSerializeAtom.id

private abbrev srMaxCalleeStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (chainStack : Nat) : Nat :=
  (448 + chainStack) + Nat.max m.mallocStackNeed m.freeStackNeed

private def srStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (chainStack : Nat) (s : SymId) : Nat :=
  if s == srEntrySym then sessionRecordSer_hints.frameSize + srMaxCalleeStack m chainStack else srMaxCalleeStack m chainStack

private def regsOfGprs : List (BitVec 64) → MachineRegs
  | [x0] => { (default : MachineRegs) with x0 := x0 }
  | [x0, x1] => { (default : MachineRegs) with x0 := x0, x1 := x1 }
  | [x0, x1, x2] => { (default : MachineRegs) with x0 := x0, x1 := x1, x2 := x2 }
  | _ => default

private abbrev abiGprV4Spec (ccId nArgs nRets : Nat) (s : AbiSpec) : V4CallSpec SepProp :=
  mkV4GprSpec ccId nArgs nRets (fun xs => s.pre (regsOfGprs xs)) (fun xs rs => s.post (regsOfGprs xs) (regsOfGprs rs))

private def srExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ssPhys ssSlots : ProtoSessionData → Nat)
    (dqRec : Dfrac) (chainStack : Nat := 208) : Arm64EnvCtx :=
  (Arm64EnvCtx.empty (srSymAddr pl) sessionRecordSer_ccTable)
    |>.withCallFam 0 1 (fun (p : BitVec 64 × BitVec 64 × ProtoSessionData × Nat × Nat) =>
        abiGprV4Spec 1 2 1 (sessionStructureCloneCostSpec m.Heap m.Block m.Block ssPhys ssSlots p.1 p.2.1 dqRec p.2.2.1 p.2.2.2.1 p.2.2.2.2 m.mallocStackNeed chainStack))
    |>.withCallFam 1 2 (fun (p : Dfrac × List (BitVec 8)) => abiGprV4Spec 2 3 1 (memcpyUninitSpec p.1 p.2))
    |>.withCallFam 2 2 (fun (p : BitVec 64 × BitVec 64 × List (List (BitVec 8)) × Nat × Nat) =>
        abiGprV4Spec 2 3 1 (vecVecU8CloneSpec m.Heap m.Block m.Block p.1 p.2.1 dqRec p.2.2.1 p.2.2.2.1 p.2.2.2.2 m.mallocStackNeed))
    |>.withCallFam 3 3 (fun (p : BitVec 64 × Dfrac × ProtoSessionData) => abiGprV4Spec 3 1 1 (sessionStructureEncodedLenSpec m.Block p.1 p.2.1 p.2.2))
    |>.withCall 5 5 (abiGprV4Spec 5 0 0 rustNoAllocShimSpec)
    |>.withCallFam 6 1 (fun (p : Nat × Nat) => abiGprV4Spec 1 2 1 (rdlAllocSpec m.Heap m.Block p.1 p.2 m.mallocStackNeed))
    |>.withCallFam 7 1 (fun (p : BitVec 64 × BitVec 64 × BitVec 64 × Nat × List (BitVec 8)) => abiGprV4Spec 1 2 1 (prostEncodeVarintCapSpec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    |>.withCallFam 8 1 (fun (p : BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × ProtoSessionData × Nat × List (BitVec 8)) =>
        abiGprV4Spec 1 2 1 (SessionEncode4.sessionStructureEncodeRawU32Spec m.Block p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2))
    |>.withCallFam 12 7 (fun (p : BitVec 64 × ProtoSessionData × Nat × Nat) => abiGprV4Spec 7 1 0 (dropGlueSessionStructureSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 m.freeStackNeed))
    |>.withCallFam 13 8 (fun (p : BitVec 64 × Nat × Nat × Nat) => abiGprV4Spec 8 3 0 (freeNoRefundSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 m.freeStackNeed))

section SrExtCalls
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {chainStack : Nat}
  {m : MallocngIface onExit pl} {ssPhys ssSlots : ProtoSessionData → Nat} {dqRec : Dfrac}

private theorem srExt_call_dealloc (ptr : BitVec 64) (req pa sa : Nat) :
    (srExt m ssPhys ssSlots dqRec chainStack).calls 13 8 (abiGprV4Spec 8 3 0 (freeNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)) :=
  .inl ⟨rfl, rfl, (ptr, req, pa, sa), rfl⟩
private theorem srExt_call_dropGlue (selfPtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat) :
    (srExt m ssPhys ssSlots dqRec chainStack).calls 12 7 (abiGprV4Spec 7 1 0 (dropGlueSessionStructureSpec m.Heap m.Block selfPtr sd pa sa m.freeStackNeed)) :=
  .inr (.inl ⟨rfl, rfl, (selfPtr, sd, pa, sa), rfl⟩)
private theorem srExt_call_encodeRaw (selfPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (cap : Nat) (bs : List (BitVec 8)) :
    (srExt m ssPhys ssSlots dqRec chainStack).calls 8 1 (abiGprV4Spec 1 2 1 (SessionEncode4.sessionStructureEncodeRawU32Spec m.Block selfPtr vecPtr bufPtr dq sd cap bs)) :=
  .inr (.inr (.inl ⟨rfl, rfl, (selfPtr, vecPtr, bufPtr, dq, sd, cap, bs), rfl⟩))
private theorem srExt_call_varint (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) :
    (srExt m ssPhys ssSlots dqRec chainStack).calls 7 1 (abiGprV4Spec 1 2 1 (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs)) :=
  .inr (.inr (.inr (.inl ⟨rfl, rfl, (val, vecPtr, bufPtr, cap, bs), rfl⟩)))
private theorem srExt_call_alloc (pa sa : Nat) :
    (srExt m ssPhys ssSlots dqRec chainStack).calls 6 1 (abiGprV4Spec 1 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed)) :=
  .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, (pa, sa), rfl⟩))))
private theorem srExt_call_shim :
    (srExt m ssPhys ssSlots dqRec chainStack).calls 5 5 (abiGprV4Spec 5 0 0 rustNoAllocShimSpec) :=
  .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))))
private theorem srExt_call_encLen (ptr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    (srExt m ssPhys ssSlots dqRec chainStack).calls 3 3 (abiGprV4Spec 3 1 1 (sessionStructureEncodedLenSpec m.Block ptr dq sd)) :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, (ptr, dq, sd), rfl⟩))))))
private theorem srExt_call_vecVecClone (outPtr srcBufPtr : BitVec 64) (vecs : List (List (BitVec 8))) (pa sa : Nat) :
    (srExt m ssPhys ssSlots dqRec chainStack).calls 2 2 (abiGprV4Spec 2 3 1 (vecVecU8CloneSpec m.Heap m.Block m.Block outPtr srcBufPtr dqRec vecs pa sa m.mallocStackNeed)) :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, (outPtr, srcBufPtr, vecs, pa, sa), rfl⟩)))))))
private theorem srExt_call_memcpy (dq : Dfrac) (bs : List (BitVec 8)) :
    (srExt m ssPhys ssSlots dqRec chainStack).calls 1 2 (abiGprV4Spec 2 3 1 (memcpyUninitSpec dq bs)) :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, (dq, bs), rfl⟩))))))))
private theorem srExt_call_ssClone (sretPtr srcPtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat) :
    (srExt m ssPhys ssSlots dqRec chainStack).calls 0 1 (abiGprV4Spec 1 2 1 (sessionStructureCloneCostSpec m.Heap m.Block m.Block ssPhys ssSlots sretPtr srcPtr dqRec sd pa sa m.mallocStackNeed chainStack)) :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, (sretPtr, srcPtr, sd, pa, sa), rfl⟩)))))))))
end SrExtCalls

private theorem extSound_abiFam {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {α : Type _} {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {sym : SymId} {ccId : CallConvId}
    {nArgs nRets : Nat} {abiSpec : α → AbiSpec}
    (hPrev : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hCc : ext.callConvs.lookup ccId = some (ProofLib.Arm64.V4.aapcs64CallConv nArgs nRets 0 0 false))
    (hOk : ∀ x, AbiCallOk onExit (ext.symAddr sym) ctx (abiSpec x) .sysv)
    (hStack : ∀ x, (abiSpec x).stackNeed ≤ stackOf sym)
    (hPre : ∀ x rb, (abiSpec x).pre (regsOfGprs (aapcs64GprVals nArgs rb)) ⊢ (abiSpec x).pre rb := by intro _ _; exact Entails.rfl)
    (hPost : ∀ x rb rb', (abiSpec x).post rb rb' ⊢
      (abiSpec x).post (regsOfGprs (aapcs64GprVals nArgs rb)) (regsOfGprs (aapcs64GprVals nRets rb')) := by intro _ _ _; exact Entails.rfl)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    Arm64ExtSound onExit ctx (ext.withCallFam sym ccId fun x => abiGprV4Spec ccId nArgs nRets (abiSpec x)) stackOf .sysv :=
  arm64ExtSound_withCallFam_abiCallOk_gpr hPrev hCc hStack hPre hPost hOk hA hR

private def srProg : MidProg :=
  MidProg.add MidProg.empty srEntrySym
    { fn := sessionRecordSer_l2, cc := 0
      abPred := FrameChunksAbLayout sessionRecordSer_hints.frameSize sessionRecordSer_hints.chunks }

private theorem srLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {chainStack : Nat}
    (m : MallocngIface onExit pl) (ssPhys ssSlots : ProtoSessionData → Nat) (dqRec : Dfrac)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hser : ctx ⊢ ProtocolSessionSerializeCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolProstPrimitives onExit pl ctx m)
    (hssClone : ∀ (sretPtr srcPtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr sessionStructureCloneAtom.id) ctx
        (sessionStructureCloneCostSpec m.Heap m.Block m.Block ssPhys ssSlots sretPtr srcPtr dqRec sd pa sa m.mallocStackNeed chainStack))
    (hcs_ge : 208 ≤ chainStack := by decide) :
    Arm64ProgLinked onExit ctx srProg (srExt m ssPhys ssSlots dqRec chainStack) (srStackOf m chainStack) .sysv := by
  have hm_le : m.mallocStackNeed ≤ Nat.max m.mallocStackNeed m.freeStackNeed := Nat.le_max_left _ _
  have hf_le : m.freeStackNeed ≤ Nat.max m.mallocStackNeed m.freeStackNeed := Nat.le_max_right _ _
  have hExt : Arm64ExtSound onExit ctx (srExt m ssPhys ssSlots dqRec chainStack) (srStackOf m chainStack) .sysv := by
    dsimp only [srExt]
    refine extSound_abiFam ?_ rfl (fun p => by simpa [Arm64EnvCtx.empty, srSymAddr, sessionRecordSer_hints] using dealloc_no_refund_ok m p.1 p.2.1 p.2.2.1 p.2.2.2 hpl hrt hm) (fun _ => by dsimp [freeNoRefundSpec, srStackOf, srEntrySym, srMaxCalleeStack]; omega)
    refine extSound_abiFam ?_ rfl (fun p => by simp [Arm64EnvCtx.empty, srSymAddr, sessionRecordSer_hints]; exact drop_glue_session_structure_atom_ok m p.1 p.2.1 p.2.2.1 p.2.2.2 hpl halloc hrt hm) (fun _ => by dsimp [dropGlueSessionStructureSpec, srStackOf, srEntrySym, srMaxCalleeStack]; omega)
    refine extSound_abiFam ?_ rfl (fun p => by simp [Arm64EnvCtx.empty, srSymAddr, sessionRecordSer_hints]; exact session_structure_encode_raw_ctx_ok m m.Block p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 hpl hcodecs hsess hrt hext) (fun _ => by dsimp [SessionEncode4.sessionStructureEncodeRawU32Spec, srStackOf, srEntrySym, srMaxCalleeStack]; omega)
    refine extSound_abiFam ?_ rfl (fun p => by simp [Arm64EnvCtx.empty, srSymAddr, sessionRecordSer_hints]; exact hext.encode_varint_cap_ok p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (fun _ => by dsimp [prostEncodeVarintCapSpec, srStackOf, srEntrySym, srMaxCalleeStack]; omega)
    refine extSound_abiFam ?_ rfl (fun p => by simpa [Arm64EnvCtx.empty, srSymAddr, sessionRecordSer_hints] using rust_alloc_in_runtime_ctx m p.1 p.2 hpl.runtime hrt hm) (fun _ => by dsimp [rdlAllocSpec, srStackOf, srEntrySym, srMaxCalleeStack]; omega)
    refine arm64ExtSound_withCall_abiCallOk_gpr (abiSpec := rustNoAllocShimSpec) ?_ rfl (by dsimp [rustNoAllocShimSpec, srStackOf, srEntrySym, srMaxCalleeStack]; omega) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (by simpa [Arm64EnvCtx.empty, srSymAddr, sessionRecordSer_hints] using rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt)
    refine extSound_abiFam ?_ rfl (fun p => by simp [Arm64EnvCtx.empty, srSymAddr, sessionRecordSer_hints]; exact session_structure_encoded_len_ctx_ok m.Block p.1 p.2.1 p.2.2 hpl hsess) (fun _ => by dsimp [sessionStructureEncodedLenSpec, srStackOf, srEntrySym, srMaxCalleeStack]; omega)
    refine extSound_abiFam ?_ rfl (fun p => by simp [Arm64EnvCtx.empty, srSymAddr, sessionRecordSer_hints]; exact vec_vec_u8_clone_atom_ok m m.Block p.1 p.2.1 dqRec p.2.2.1 p.2.2.2.1 p.2.2.2.2 hpl halloc hrt hm) (fun _ => by dsimp [vecVecU8CloneSpec, srStackOf, srEntrySym, srMaxCalleeStack]; omega)
    refine extSound_abiFam ?_ rfl (fun p => by simpa [Arm64EnvCtx.empty, srSymAddr, sessionRecordSer_hints] using memcpy_in_rt p.1 p.2 hpl hrt) (fun _ => by dsimp [memcpyUninitSpec, srStackOf, srEntrySym, srMaxCalleeStack]; omega)
    refine extSound_abiFam ?_ rfl (fun p => by simp [Arm64EnvCtx.empty, srSymAddr, sessionRecordSer_hints]; exact hssClone p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (fun _ => by dsimp [sessionStructureCloneCostSpec, srStackOf, srEntrySym, srMaxCalleeStack]; omega)
    exact arm64ExtSound_empty (srSymAddr pl) sessionRecordSer_ccTable (srStackOf m chainStack)
  have hcode : ctx ⊢ CodeAtomLoaded sessionRecordSerializeAtom pl :=
    Entails.trans hser (by unfold ProtocolSessionSerializeCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded sessionRecordSerializeAtom pl :=
    Entails.trans (by sep_perm : ctx ⊢ ctx ∗ emp) (Entails.trans (AtomSep.sepConj_elim_right _ _)
      (atomVeneersLoaded_of_noVeneers (hpl.no_veneers sessionRecordSerializeAtom.id)))
  refine (arm64ProgLinked_empty hExt).add rfl ?_
  intro envCtx hSymAddr _ _ hEnvCalls; change envCtx.symAddr = srSymAddr pl at hSymAddr
  rw [show (srExt m ssPhys ssSlots dqRec chainStack).symAddr srEntrySym = pl.atomAddr sessionRecordSerializeAtom.id from rfl,
      show srStackOf m chainStack srEntrySym = sessionRecordSer_hints.frameSize + srMaxCalleeStack m chainStack from rfl]
  refine sessionRecordSer_lowerSoundWith onExit pl ctx envCtx (srMaxCalleeStack m chainStack)
    (fun _ => srMaxCalleeStack m chainStack) hcode hven (fun _ _ => Nat.le_refl _) ?_ ?_
  · intro desc calleeCc sig spec hmem hcc hsig hcall
    simp only [sessionRecordSer_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, hEnvCalls _ _ calleeCc sig spec hcc (by simpa [srStackOf, srEntrySym] using hsig) hcall⟩
  · intro desc hmem; rw [hSymAddr]
    simp only [sessionRecordSer_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> rfl

/-! ## 2. Pure & Separation Logic Helpers -/

private theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by dsimp [MAX_MALLOC_REQ]; omega

private def currOptBs : Option ProtoSessionData → List (BitVec 8)
  | none => []
  | some sd => encodeDelimited 0x0a#8 (encodeSessionStructure sd)

private theorem currOptBs_append_prev (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) :
    currOptBs curr ++ encodePrevSessions prev = encodeRecordStructure prev curr := by
  cases curr <;> simp [currOptBs, encodeRecordStructure]

private theorem vecU8CapOwn_to_rustVecU8Own (block : BitVec 64 → Nat → SepProp)
    (vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) :
    (VecU8CapOwn vecPtr bufPtr cap bs ∗ block bufPtr cap) ⊢ RustVecU8Own block vecPtr .full bs := by
  dsimp only [VecU8CapOwn]; rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hv24, hle, hpos, hc63, hne, hbnd⟩ =>
    Entails.trans ?_ (rustVec_repack block vecPtr bufPtr .full cap bs ⟨hv24, hle, hc63, hne, hbnd⟩)
  dsimp only [VecDataRest]; simp only [show cap ≠ 0 by omega, ↓reduceIte]; sep_perm

private theorem pack_empty_rustVecU8 (block : BitVec 64 → Nat → SepProp) (vecPtr : BitVec 64)
    (hbnd : vecPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full 1#64 ∗
     ptsToU64 (vecPtr + 16#64) .full 0#64) ⊢ RustVecU8Own block vecPtr .full [] := by
  refine Entails.trans ?_ (rustVec_repack block vecPtr 1#64 .full 0 [] ⟨hbnd, Nat.zero_le 0, by decide, by decide, by decide⟩)
  dsimp only [VecDataRest]; simp only [List.length_nil, ↓reduceIte, sepConj_emp]; sep_perm

private theorem forget_vec_data_bupd (bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hle : bs.length ≤ cap) (hbnd : cap ≤ 2 ^ 64) :
    (ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢ |==> ptsToUninit bufPtr cap :=
  Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full bufPtr bs))
    (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by
      rw [← ptsToUninit_add (addr := bufPtr) (m := bs.length) (n := cap - bs.length) (by omega), Nat.add_sub_of_le hle]; exact Entails.rfl)))

private theorem pack_result_ok_vec (block : BitVec 64 → Nat → SepProp) (sretPtr oBuf : BitVec 64) (oCap : Nat)
    (outBs sretPad : List (BitVec 8)) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hsretPad : sretPad.length = 16)
    (hoLe : outBs.length ≤ oCap) (ho63 : oCap < 2 ^ 63) (hoNe : oBuf ≠ 0#64) (hoBnd : oBuf.toNat + oCap ≤ 2 ^ 64) :
    (ptsToU64 sretPtr .full resultOkNeg2Word ∗ ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 oCap) ∗
     ptsToU64 (sretPtr + 16#64) .full oBuf ∗ ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 outBs.length) ∗
     VecDataRest block oBuf .full oCap outBs ∗ ptsTo (sretPtr + 32#64) .full sretPad) ⊢
      ResultNeg2AnyErrOwn block 24 (RustVecU8Own block) sretPtr .full (some outBs) := by
  dsimp only [ResultNeg2AnyErrOwn]; refine Entails.trans ?_ (sepExists_intro _ sretPad)
  refine pure_sepConj_intro_left ⟨hsret48, by decide, hsretPad⟩ ?_
  have hpack := rustVec_repack block (sretPtr + 8#64) oBuf .full oCap outBs ⟨by bv_omega, hoLe, ho63, hoNe, hoBnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack; sep_rw [hpack]; sep_perm

private theorem peek_optSessionSome (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    OptSessionStructureOwn block ptr dq (some sd) ⊢
      ∃ₛ locCap : Nat, ⌜locCap < 2 ^ 63⌝ ∗ ptsToU64 ptr dq (BitVec.ofNat 64 locCap) ∗
        (ptsToU64 ptr dq (BitVec.ofNat 64 locCap) -∗ SessionStructureOwn block ptr dq sd) := by
  dsimp only [OptSessionStructureOwn, SessionStructureOwn]; refine pure_sepConj_elim_left fun hsrc344 => ?_
  refine Entails.trans (sepConj_mono_left _ (by dsimp only [RustVecU8Own]; exact Entails.rfl)) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun locCap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun locBuf => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans ?_ (sepExists_intro _ locCap); refine pure_sepConj_intro_left hp.2.2.1 ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 ptr dq (BitVec.ofNat 64 locCap) ∗ _)
    (sepConj_mono_right _ (AtomSep.sepImp_intro (pure_sepConj_intro_left hsrc344 (by
      dsimp only [RustVecU8Own]
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ locCap))
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ locBuf))
      exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left hp Entails.rfl))))))

private theorem curr_len_add_eq {ssLen : Nat} (_hlt : nestedMsgFieldLen ssLen < 2 ^ 64) :
    (BitVec.ofNat 64 ssLen + BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 ssLen))) + 1#64 = BitVec.ofNat 64 (nestedMsgFieldLen ssLen) := by
  dsimp only [nestedMsgFieldLen] at _hlt ⊢; have := varintLen_bounds (BitVec.ofNat 64 ssLen)
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega

private theorem bvClz_eq_clz {n : Nat} (v : BitVec n) : ProofLib.V4.bvClz v = Arm64.countLeadingZeros v := by
  suffices ∀ k, ProofLib.V4.bvClz.go v k = AsmCore.countLeadingZeros.loop v k by exact this n
  intro k; induction k with | zero => rfl | succ k ih => simp only [ProofLib.V4.bvClz.go, AsmCore.countLeadingZeros.loop]; split <;> simp [ih]

private theorem v5_hw_varint_raw (v : BitVec 64) :
    (((BitVec.ofNat 64 (ProofLib.V4.bvClz (v ||| 1#64)) ^^^ 63#64) +
      ((BitVec.ofNat 64 (ProofLib.V4.bvClz (v ||| 1#64)) ^^^ 63#64) <<< 3)) + 73#64) >>> 6 = BitVec.ofNat 64 (varintLen v) := by
  rw [bvClz_eq_clz]; exact hw_varint_raw v

private theorem ofNat64_beq_false (a : Nat) (b : BitVec 64) (ha : a < 2 ^ 64) (hne : a ≠ b.toNat) :
    (BitVec.ofNat 64 a == b) = false :=
  beq_eq_false_iff_ne.mpr fun h => hne (by have := congrArg BitVec.toNat h; simp at this; omega)

private theorem ofNat64_bne_true (a : Nat) (b : BitVec 64) (ha : a < 2 ^ 64) (hne : a ≠ b.toNat) :
    (BitVec.ofNat 64 a != b) = true :=
  bne_iff_ne.mpr fun h => hne (by have := congrArg BitVec.toNat h; simp at this; omega)

private theorem addU_ofNat_false {a b : Nat} (h : a + b < 2 ^ 64) :
    ProofLib.V4.evalOvfPred .addU .w64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
  simp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), decide_eq_false_iff_not]; omega

private theorem pack_vecU8Cap_nil {vecPtr outBuf : BitVec 64} {totalLen : Nat} (hv : VecCapFacts vecPtr outBuf totalLen) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 totalLen) ∗ ptsToU64 (vecPtr + 8#64) .full outBuf ∗
     ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ ptsToUninit outBuf totalLen) ⊢ VecU8CapOwn vecPtr outBuf totalLen [] := by
  dsimp only [VecU8CapOwn]; simp only [List.length_nil, BitVec.add_zero, Nat.sub_zero, AtomSep.ptsTo_nil, emp_sepConj]
  exact pure_sepConj_intro_left ⟨hv.1, Nat.zero_le _, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2⟩ (by sep_perm)

private theorem pack_vecU8Cap_byte0 {vecPtr outBuf : BitVec 64} {totalLen : Nat} (b : BitVec 8) (hv : VecCapFacts vecPtr outBuf totalLen) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 totalLen) ∗ ptsToU64 (vecPtr + 8#64) .full outBuf ∗
     ptsToU64 (vecPtr + 16#64) .full 1#64 ∗ AtomSep.ptsToU8 outBuf .full b ∗
     ptsToUninit (outBuf + 1#64) (totalLen - 1)) ⊢ VecU8CapOwn vecPtr outBuf totalLen [b] := by
  dsimp only [VecU8CapOwn, AtomSep.ptsToU8]; simp only [List.length_singleton]
  exact pure_sepConj_intro_left ⟨hv.1, hv.2.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2⟩ (by sep_perm)

private theorem sessionRecordRawOwn_repack (block : BitVec 64 → Nat → SepProp) (recPtr : BitVec 64) (dq : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (hrec368 : recPtr.toNat + 368 ≤ 2 ^ 64) :
    (RustVecVecU8Own block recPtr dq prev ∗ OptSessionStructureOwn block (recPtr + 24#64) dq curr) ⊢
      SessionRecordRawOwn block recPtr dq prev curr := pure_sepConj_intro_left hrec368 Entails.rfl

private theorem ptsTo_le64_eq (a v : BitVec 64) : ptsTo a .full (leBytes64 v) = ptsToU64 a .full v := rfl

private theorem entails_pure_frame {P Q F : SepProp} {φ : Prop} (hφ : φ) (h : P ⊢ Q ∗ F) :
    P ⊢ (⌜φ⌝ ∗ Q) ∗ F :=
  Entails.trans h (sepConj_mono_left F (pure_sepConj_intro_left hφ Entails.rfl))

private theorem reclaim_u64_bytes_bupd (a w : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hn : bs.length = n) (h8n : 8 + n ≤ 2 ^ 64) :
    (ptsToU64 a .full w ∗ ptsTo (a + 8#64) .full bs) ⊢ |==> ptsToUninit a (8 + n) :=
  Entails.trans (ProofLib.Arm64.V5.bupd_pair (ProofLib.Arm64.V5.ptsToU64_to_uninit a w) (hn ▸ ptsTo_uninit_of_full (a + 8#64) bs))
    (AtomSep.bupd_mono (by rw [ptsToUninit_add (addr := a) (m := 8) (n := n) h8n]; exact Entails.rfl))

/-! ## 3. V5 Block Context & Loop Proofs (`B7..B9`, `B27..B34`, `B39..B43`, `B34..B43`) -/

private abbrev srCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {chainStack : Nat}
    (m : MallocngIface onExit pl) (ssPhys ssSlots : ProtoSessionData → Nat) (dqRec : Dfrac)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) : MidBlockCtx arm64V4Arch .erased :=
  { prog := srProg, ext := srExt m ssPhys ssSlots dqRec chainStack, cfg := { tlsBase := 0#64 },
    onExit := fun o _ => onExit o, fn := sessionRecordSer_l2, ab := ab, post := post, tailPost := post }

private abbrev srBlk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {chainStack : Nat}
    (m : MallocngIface onExit pl) (ssPhys ssSlots : ProtoSessionData → Nat) (dqRec : Dfrac)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) (bid : BlockId) (args : List Val) : SepProp :=
  (srCtx (chainStack := chainStack) m ssPhys ssSlots dqRec ab post).wpBlk bid args

local instance instElimUninitArm64ProgWpOpsPure (P : MidProg) (ext : Arm64EnvCtx) (cfg : ProofLib.Arm64.V4.Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (pop : ProofLib.V4.CorePureOp) (argVars : List ProofLib.V4.VarId) (rest : List ProofLib.V4.Op) (env : List Val) (k : List Val → SepProp)
    [hRest : AtomSep.IPM.ElimUninit (ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit) .erased
      ext cfg ab onExit rest (ProofLib.V4.evalCorePureOp (arm64V4Arch.symAddr ext) ab (arm64V4Arch.tlsBase cfg) pop
        (ProofLib.V4.envGetList env argVars) :: env) k)] :
    AtomSep.IPM.ElimUninit (ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit) .erased
      ext cfg ab onExit (.pure pop argVars :: rest) env k) :=
  @ProofLib.Core.V5.instElimUninitWpOpsPure SepProp (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit) ext cfg ab onExit pop argVars rest env k hRest

local instance instElimBupdArm64ProgWpOpsUndef (P : MidProg) (ext : Arm64EnvCtx) (cfg : ProofLib.Arm64.V4.Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ty : ProofLib.V4.Ty) (rest : List ProofLib.V4.Op) (env : List Val) (k : List Val → SepProp)
    [hRest : ∀ v : Val, AtomSep.IPM.ElimBupd (ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit) .erased
      ext cfg ab onExit rest (v :: env) k)] :
    AtomSep.IPM.ElimBupd (ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit) .erased
      ext cfg ab onExit (.undef ty :: rest) env k) :=
  @ProofLib.Core.V5.instElimBupdWpOpsUndef SepProp (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit) ext cfg ab onExit ty rest env k hRest

private theorem sr_bupd_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {chainStack : Nat}
    {m : MallocngIface onExit pl} {ssPhys ssSlots : ProtoSessionData → Nat} {dqRec : Dfrac}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {bid : BlockId} {args : List Val} {Q : SepProp} [hE : AtomSep.IPM.ElimBupd Q]
    (hStep : ProofLib.V4.wpBlockStep (ProofLib.Core.V5.progArch arm64V4Arch .erased srProg (srExt m ssPhys ssSlots dqRec chainStack) { tlsBase := 0#64 } (fun o _ => onExit o)) .erased
      (srExt m ssPhys ssSlots dqRec chainStack) { tlsBase := 0#64 } sessionRecordSer_l2 ab post post (fun o _ => onExit o) (srBlk (chainStack := chainStack) m ssPhys ssSlots dqRec ab post) bid args ⊢ Q) :
    (|==> srBlk (chainStack := chainStack) m ssPhys ssSlots dqRec ab post bid args) ⊢ Q :=
  Entails.trans (AtomSep.bupd_mono (Entails.trans (ProofLib.V4.wpBlockTerm_elim (ProofLib.Core.V5.progArch arm64V4Arch .erased srProg (srExt m ssPhys ssSlots dqRec chainStack) { tlsBase := 0#64 } (fun o _ => onExit o)) .erased
    (srExt m ssPhys ssSlots dqRec chainStack) { tlsBase := 0#64 } sessionRecordSer_l2 ab post post (fun o _ => onExit o) bid args) hStep)) hE.elim_bupd

private theorem sr_bupd_frame {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {chainStack : Nat}
    {m : MallocngIface onExit pl} {ssPhys ssSlots : ProtoSessionData → Nat} {dqRec : Dfrac}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {bid : BlockId} {args : List Val} {P1 P2 Q1 R : SepProp}
    (hElim : (|==> srBlk (chainStack := chainStack) m ssPhys ssSlots dqRec ab post bid args) ⊢ srBlk (chainStack := chainStack) m ssPhys ssSlots dqRec ab post bid args)
    (hUpd : P1 ⊢ |==> Q1) (hPerm : R ⊢ P1 ∗ P2)
    (hWp : (Q1 ∗ P2) ⊢ srBlk (chainStack := chainStack) m ssPhys ssSlots dqRec ab post bid args) :
    R ⊢ srBlk (chainStack := chainStack) m ssPhys ssSlots dqRec ab post bid args :=
  Entails.trans hPerm (Entails.trans (sepConj_mono_left P2 hUpd) (Entails.trans (AtomSep.bupd_frame_r Q1 P2) (Entails.trans (AtomSep.bupd_mono hWp) hElim)))

local macro "sr_bupd_elim " b:num : tactic =>
  `(tactic| (prog_enter; refine sr_bupd_step ?_; dsimp only [ProofLib.V4.wpBlockStep]; rw [show sessionRecordSer_l2.blocks[$b]? = some _ from rfl]; exact AtomSep.sepConj_elim_right _ _))

section SrLoops
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {chainStack : Nat}
  {m : MallocngIface onExit pl} {ssPhys ssSlots : ProtoSessionData → Nat} {dqRec : Dfrac}
  {ab : AllocaId → BitVec 64} {post : List Val → SepProp}

private theorem sr_prev_len_loop (currLenV sretPtr w0 ab0 pBuf pLenV : BitVec 64) :
    ∀ (vs : List (List (BitVec 8))) (v : List (BitVec 8)) (elemPtr : BitVec 64) (acc : Nat) (F : SepProp),
      acc + prevBodySum (v :: vs) < 2 ^ 64 → (v :: vs).length < 2 ^ 64 →
      ((RustVecU8SliceOwn m.Block elemPtr .full (v :: vs) ∗ F) ⊢ srBlk (chainStack := chainStack) m ssPhys ssSlots dqRec ab post 9
          [.int .w64 currLenV, .int .w64 sretPtr, .int .w64 w0, .int .w64 ab0, .int .w64 pBuf, .int .w64 pLenV, .int .w64 (BitVec.ofNat 64 (acc + prevBodySum (v :: vs)))]) →
      ((RustVecU8SliceOwn m.Block elemPtr .full (v :: vs) ∗ F) ⊢ srBlk (chainStack := chainStack) m ssPhys ssSlots dqRec ab post 7
          [.int .w64 currLenV, .int .w64 sretPtr, .int .w64 w0, .int .w64 ab0, .int .w64 pBuf, .int .w64 pLenV,
           .int .w64 (elemPtr + 16#64), .int .w64 (BitVec.ofNat 64 (v :: vs).length), .int .w64 (BitVec.ofNat 64 acc)])
  | vs, v, elemPtr, acc, F, hsum, hlen, hk => by
    dsimp only [RustVecU8SliceOwn] at hk ⊢; rw [rustVecU8Own_eq_dataRest m.Block elemPtr .full v]
    rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun vCap => ?_
    rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun vBuf => ?_
    rw [sepConj_assoc, sepConj_assoc]; refine pure_sepConj_elim_left fun hv_p => ?_
    have hv_sum : (v.length + acc) + varintLen (BitVec.ofNat 64 v.length) < 2 ^ 64 := by simp only [prevBodySum] at hsum; omega
    have hv_acc : v.length + acc < 2 ^ 64 := by have := varintLen_bounds (BitVec.ofNat 64 v.length); omega
    have hk' := Entails.trans (sepConj_mono_left F (sepConj_mono_left _ (rustVec_repack m.Block elemPtr vBuf .full vCap v hv_p))) hk
    prog_enter; prog_steps_block; rw [v5_hw_varint_raw, bv_ofNat_add hv_acc, bv_ofNat_add hv_sum]
    have hult : (BitVec.ofNat 64 (v.length + acc + varintLen (BitVec.ofNat 64 v.length))).ult (BitVec.ofNat 64 acc) = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_sum, Nat.mod_eq_of_lt (by omega : acc < 2 ^ 64)]; exact decide_eq_false (by omega)
    rw [hult]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_enter; prog_steps_block
    cases vs with
    | nil =>
      simp only [List.length_singleton, show (BitVec.ofNat 64 1 != 1#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rw [show v.length + acc + varintLen (BitVec.ofNat 64 v.length) = acc + prevBodySum [v] by simp only [prevBodySum]; omega]
      exact Entails.trans (by sep_perm) hk'
    | cons v1 vsRest =>
      rw [ofNat64_bne_true (v :: v1 :: vsRest).length 1#64 hlen (by simp)]; simp only [↓reduceIte]
      rw [List.length_cons (a := v), sub_one_ofNat64 (by simp only [List.length_cons] at hlen; omega), show elemPtr + 40#64 = (elemPtr + 24#64) + 16#64 by bv_omega]
      have hacc' : (v.length + acc + varintLen (BitVec.ofNat 64 v.length)) + prevBodySum (v1 :: vsRest) = acc + prevBodySum (v :: v1 :: vsRest) := by
        simp only [prevBodySum]; omega
      exact Entails.trans (by sep_perm) <|
        sr_prev_len_loop currLenV sretPtr w0 ab0 pBuf pLenV vsRest v1 (elemPtr + 24#64)
          (v.length + acc + varintLen (BitVec.ofNat 64 v.length)) _ (by omega) (by simp only [List.length_cons] at hlen ⊢; omega)
          (by rw [hacc']; exact Entails.trans (by sep_perm) hk')

private theorem sr_prev_drop_loop (pBuf : BitVec 64) (pa sa : Nat) :
    ∀ (vs : List (List (BitVec 8))) (v : List (BitVec 8)) (elemPtr : BitVec 64) (F : SepProp),
      24 * (v :: vs).length < 2 ^ 63 → elemPtr.toNat + 24 * (v :: vs).length ≤ 2 ^ 64 →
      ((ptsToUninit elemPtr (24 * (v :: vs).length) ∗ m.Heap pa sa ∗ F) ⊢
        srBlk (chainStack := chainStack) m ssPhys ssSlots dqRec ab post 41 [.int .w64 pBuf]) →
      ((RustVecU8SliceOwn m.Block elemPtr .full (v :: vs) ∗ m.Heap pa sa ∗ F) ⊢
        srBlk (chainStack := chainStack) m ssPhys ssSlots dqRec ab post 39
          [.int .w64 pBuf, .int .w64 (BitVec.ofNat 64 (v :: vs).length), .int .w64 (elemPtr + 8#64)])
  | vs, v, elemPtr, F, h24, hbnd, hk => by
    have hlen64 : (v :: vs).length < 2 ^ 64 := by simp only [List.length_cons] at h24 ⊢; omega
    dsimp only [RustVecU8SliceOwn, RustVecU8Own]
    rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun vCap => ?_
    rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun vBuf => ?_
    rw [sepConj_assoc, sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hvLe, hv63, hvNe, _⟩ => ?_
    have hjoin38 :
        ((|==> ptsToUninit elemPtr 24) ∗ RustVecU8SliceOwn m.Block (elemPtr + 24#64) .full vs ∗ m.Heap pa sa ∗ F) ⊢
        srBlk (chainStack := chainStack) m ssPhys ssSlots dqRec ab post 38
          [.int .w64 pBuf, .int .w64 (BitVec.ofNat 64 (v :: vs).length), .int .w64 (elemPtr + 8#64)] := by
      prog_enter; prog_steps_block
      cases vs with
      | nil =>
        simp only [List.length_singleton, Nat.mul_one, RustVecU8SliceOwn] at hk ⊢
        simp only [show (BitVec.ofNat 64 1 == 1#64) = true by decide, ↓reduceIte]
        exact sr_bupd_frame (by sr_bupd_elim 41) (Entails.rfl : (|==> ptsToUninit elemPtr 24) ⊢ _) (by sep_cancel; exact Entails.rfl) (Entails.trans (by sep_perm) hk)
      | cons v1 vsRest =>
        rw [ofNat64_beq_false (v :: v1 :: vsRest).length 1#64 hlen64 (by simp)]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [List.length_cons (a := v), sub_one_ofNat64 (by simp only [List.length_cons] at hlen64; omega), show elemPtr + 32#64 = (elemPtr + 24#64) + 8#64 by bv_omega]
        refine sr_bupd_frame (by sr_bupd_elim 39) (Entails.rfl : (|==> ptsToUninit elemPtr 24) ⊢ _) (by sep_cancel; exact Entails.rfl) (Entails.trans (by sep_perm) <|
          sr_prev_drop_loop pBuf pa sa vsRest v1 (elemPtr + 24#64) (ptsToUninit elemPtr 24 ∗ F)
            (by simp only [List.length_cons] at h24 ⊢; omega) (by simp only [List.length_cons] at hbnd ⊢; bv_omega) ?_)
        refine Entails.trans ?_ hk
        rw [show 24 * (v :: v1 :: vsRest).length = 24 + 24 * (v1 :: vsRest).length by simp only [List.length_cons]; omega,
            ptsToUninit_add (addr := elemPtr) (m := 24) (n := 24 * (v1 :: vsRest).length) (by simp only [List.length_cons] at hbnd ⊢; omega)]
        sep_perm
    prog_enter; prog_steps_block
    by_cases hc0 : vCap = 0
    · subst hc0; simp only [show (BitVec.ofNat 64 0 == 0#64) = true from rfl, ↓reduceIte]
      exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (uninit_of_vecHdr24 elemPtr 0#64 vBuf (BitVec.ofNat 64 v.length))) hjoin38)
    · simp only [hc0, ofNat64_beq_false vCap 0#64 (by omega) hc0, Bool.false_eq_true, ↓reduceIte]; prog_enter; prog_steps_block
      refine wpProgOps_call_ext_gpr0_bupd (nArgs := 3) (xs := [vBuf, BitVec.ofNat 64 vCap, 1#64]) rfl
        (srExt_call_dealloc vBuf vCap pa sa) rfl rfl (by
          dsimp only [freeNoRefundSpec, regsOfGprs]
          refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢ (ptsTo vBuf .full v ∗ ptsToUninit (vBuf + BitVec.ofNat 64 v.length) (vCap - v.length)) ∗ _)
            (Entails.trans (sepConj_mono_left _ (forget_vec_data_bupd vBuf vCap v hvLe (by omega)))
              (Entails.trans (AtomSep.bupd_frame_r (ptsToUninit vBuf vCap) _) (AtomSep.bupd_mono
                (entails_pure_frame ⟨rfl, hvNe⟩ (by sep_cancel; exact Entails.rfl)))))) ?_
      prog_term; dsimp only [freeNoRefundSpec, regsOfGprs]
      exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (uninit_of_vecHdr24 elemPtr (BitVec.ofNat 64 vCap) vBuf (BitVec.ofNat 64 v.length))) hjoin38)

private theorem sr_prev_encode_loop (outBuf w0 sretPtr ab0 : BitVec 64) (totalLen : Nat)
    (hvOut : VecCapFacts (ab 0 + 368#64) outBuf totalLen) :
    ∀ (vs : List (List (BitVec 8))) (v : List (BitVec 8)) (elemPtr : BitVec 64) (bs : List (BitVec 8)) (F : SepProp),
      24 * (v :: vs).length < 2 ^ 64 → bs.length + (encodePrevSessions (v :: vs)).length ≤ totalLen →
      ((VecU8CapOwn (ab 0 + 368#64) outBuf totalLen (bs ++ encodePrevSessions (v :: vs)) ∗ RustVecU8SliceOwn m.Block elemPtr .full (v :: vs) ∗ F) ⊢
        srBlk (chainStack := chainStack) m ssPhys ssSlots dqRec ab post 34 [.int .w64 sretPtr, .int .w64 w0, .int .w64 ab0]) →
      ((VecU8CapOwn (ab 0 + 368#64) outBuf totalLen bs ∗ RustVecU8SliceOwn m.Block elemPtr .full (v :: vs) ∗ F) ⊢
        srBlk (chainStack := chainStack) m ssPhys ssSlots dqRec ab post 27
          [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 w0, .int .w64 ab0,
           .int .w64 (BitVec.ofNat 64 (24 * (v :: vs).length)), .int .w64 (elemPtr + 16#64), .int .w64 0x12#64])
  | vs, v, elemPtr, bs, F, h24, hfit, hk => by
    have ⟨hv_bnd, hv_pos, htot63, hv_ne, hv_buf⟩ := hvOut
    have hv_delim_len : (encodeDelimited 0x12#8 v).length = 1 + varintLen (BitVec.ofNat 64 v.length) + v.length := by
      rw [encodeDelimited_length]; dsimp only [nestedMsgFieldLen]
    have hfit_v : bs.length + (1 + varintLen (BitVec.ofNat 64 v.length) + v.length) ≤ totalLen := by
      simp only [encodePrevSessions, List.length_append] at hfit; omega
    have hvar_pos : 1 ≤ varintLen (BitVec.ofNat 64 v.length) := (varintLen_bounds _).1
    dsimp only [RustVecU8SliceOwn] at hk ⊢
    refine Entails.trans (by sep_perm : _ ⊢ RustVecU8Own m.Block elemPtr .full v ∗
      (VecU8CapOwn (ab 0 + 368#64) outBuf totalLen bs ∗ RustVecU8SliceOwn m.Block (elemPtr + 24#64) .full vs ∗ F)) ?_
    rw [rustVecU8Own_eq_dataRest m.Block elemPtr .full v, AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun vCap => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun vBuf => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hv_p => ?_
    have hk' := Entails.trans (sepConj_mono_right _ (sepConj_mono_left F (sepConj_mono_left _ (rustVec_repack m.Block elemPtr vBuf .full vCap v hv_p)))) hk
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (vecU8CapOwn_drop_pure (vecPtr := ab 0 + 368#64) (bufPtr := outBuf) (cap := totalLen) bs (by omega))) ?_)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_enter; prog_steps_block
    rw [ofNat64_beq_false totalLen (BitVec.ofNat 64 bs.length) (by omega) (by simp; omega)]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_enter; prog_steps_block
    let bs0 := bs ++ [0x12#8]
    have hclose_b := vecU8CapOwn_close_byte (vecPtr := ab 0 + 368#64) (bufPtr := outBuf) (cap := totalLen) bs 0x12#8 hvOut (by omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hclose_b
    refine wpProgOps_call_ext_gpr1 (nArgs := 2) (xs := [BitVec.ofNat 64 v.length, ab 0 + 368#64]) rfl
      (srExt_call_varint (BitVec.ofNat 64 v.length) (ab 0 + 368#64) outBuf totalLen bs0) rfl rfl (by
        dsimp only [prostEncodeVarintCapSpec, regsOfGprs, bs0]
        exact entails_pure_frame ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length]; omega⟩ (by sep_rw [hclose_b]; sep_cancel; exact Entails.rfl)) fun _ => ?_
    dsimp only [prostEncodeVarintCapSpec, regsOfGprs, bs0]
    let bs1 := (bs ++ [0x12#8]) ++ encodeVarint (BitVec.ofNat 64 v.length)
    have hbs1_len : bs1.length = bs.length + 1 + varintLen (BitVec.ofNat 64 v.length) := by dsimp only [bs1]; simp only [List.length_append, List.length_singleton, encodeVarint_length]
    have hdrop_c := vecU8CapOwn_drop_copy (vecPtr := ab 0 + 368#64) (bufPtr := outBuf) (cap := totalLen) (n := v.length) bs1 (by omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hdrop_c
    refine Entails.trans (sepConj_mono_left _ hdrop_c) ?_; prog_steps_block
    have hsub_rem : (BitVec.ofNat 64 totalLen - BitVec.ofNat 64 bs1.length).toNat = totalLen - bs1.length := by
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hhi_f : (BitVec.ofNat 64 totalLen - BitVec.ofNat 64 bs1.length).ult (BitVec.ofNat 64 v.length) = false := by
      simp only [BitVec.ult, hsub_rem, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v.length < 2 ^ 64)]; exact decide_eq_false (by omega)
    rw [hhi_f]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hjoin26 :
        (VecU8CapOwn (ab 0 + 368#64) outBuf totalLen (bs ++ encodeDelimited 0x12#8 v) ∗
         ptsToU64 elemPtr .full (BitVec.ofNat 64 vCap) ∗ ptsToU64 (elemPtr + 8#64) .full vBuf ∗
         ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗ VecDataRest m.Block vBuf .full vCap v ∗
         RustVecU8SliceOwn m.Block (elemPtr + 24#64) .full vs ∗ F) ⊢
        srBlk (chainStack := chainStack) m ssPhys ssSlots dqRec ab post 26
          [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 (bs1.length + v.length)), .int .w64 w0, .int .w64 ab0,
           .int .w64 (BitVec.ofNat 64 (24 * (v :: vs).length)), .int .w64 (elemPtr + 16#64), .int .w64 0x12#64] := by
      prog_enter; prog_steps_block
      cases vs with
      | nil =>
        simp only [List.length_singleton, show (BitVec.ofNat 64 (24 * 1) == 24#64) = true by decide, ↓reduceIte]
        rw [show bs ++ encodeDelimited 0x12#8 v = bs ++ encodePrevSessions [v] by simp [encodePrevSessions]]
        exact Entails.trans (by sep_perm) hk'
      | cons v1 vsRest =>
        rw [ofNat64_beq_false (24 * (v :: v1 :: vsRest).length) 24#64 h24 (by simp only [List.length_cons, show (24#64 : BitVec 64).toNat = 24 from rfl]; omega)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [List.length_cons (a := v), sub24_mul_succ (by simpa [List.length_cons] using h24), show elemPtr + 40#64 = (elemPtr + 24#64) + 16#64 by bv_omega,
            show bs1.length + v.length = (bs ++ encodeDelimited 0x12#8 v).length by rw [hbs1_len, List.length_append, hv_delim_len]; omega]
        have hfin : (bs ++ encodeDelimited 0x12#8 v) ++ encodePrevSessions (v1 :: vsRest) = bs ++ encodePrevSessions (v :: v1 :: vsRest) := by
          simp only [encodePrevSessions, List.append_assoc]
        exact Entails.trans (by sep_perm) <|
          sr_prev_encode_loop outBuf w0 sretPtr ab0 totalLen hvOut vsRest v1 (elemPtr + 24#64)
            (bs ++ encodeDelimited 0x12#8 v) _ (by simp only [List.length_cons] at h24 ⊢; omega)
            (by rw [← List.length_append, hfin, List.length_append]; exact hfit) (by rw [hfin]; exact Entails.trans (by sep_perm) hk')
    prog_enter; prog_steps_block
    by_cases hvz : v.length = 0
    · have hv0 : v = [] := List.eq_nil_of_length_eq_zero hvz; subst hv0
      simp only [List.length_nil, show (BitVec.ofNat 64 0 != 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ptsToUninit_zero, emp_sepConj] at hjoin26 ⊢
      prog_enter; prog_term
      have hbs1_eq : bs1 = bs ++ encodeDelimited 0x12#8 [] := by dsimp only [bs1, encodeDelimited]; simp [List.append_assoc]
      refine Entails.trans ?_ hjoin26; rw [← hbs1_eq]; dsimp only [VecU8CapOwn]
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hv_bnd, by omega, hv_pos, htot63, hv_ne, hv_buf⟩ Entails.rfl))
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    · rw [ofNat64_bne_true v.length 0#64 (by omega) hvz]; simp only [↓reduceIte]
      have hv_tn : (BitVec.ofNat 64 v.length).toNat = v.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine Entails.trans (by sep_rw [vecDataRest_of_pos m.Block vBuf .full vCap v (by omega) hv_p.2.1]; exact Entails.rfl) ?_
      prog_enter; prog_steps_block
      refine wpProgOps_call_ext_gpr1 (nArgs := 3) (xs := [outBuf + BitVec.ofNat 64 bs1.length, vBuf, BitVec.ofNat 64 v.length]) rfl
        (srExt_call_memcpy .full v) rfl rfl (by
          dsimp only [memcpyUninitSpec, regsOfGprs]
          exact entails_pure_frame ⟨by rw [hv_tn], by rw [hv_tn, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega, by rw [hv_tn]; omega⟩
            (by simp only [↓reduceIte]; rw [hv_tn]; sep_cancel; exact Entails.rfl)) fun _ => ?_
      dsimp only [memcpyUninitSpec, regsOfGprs]; prog_steps_block; dsimp only [ProofLib.V4.Val.encodeLE]
      have hclose_s := vecU8CapOwn_close_slice (vecPtr := ab 0 + 368#64) (bufPtr := outBuf) (cap := totalLen) bs1 v hvOut (by omega)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hclose_s
      have hrepackData : (ptsTo vBuf .full v ∗ ptsToUninit (vBuf + BitVec.ofNat 64 v.length) (vCap - v.length) ∗ m.Block vBuf vCap) ⊢
          VecDataRest m.Block vBuf .full vCap v := by dsimp only [VecDataRest]; simp only [show vCap ≠ 0 by omega, ↓reduceIte]; exact Entails.rfl
      rw [bv_ofNat_add (by omega)] at hclose_s ⊢; refine Entails.trans ?_ hjoin26
      rw [← show bs1 ++ v = bs ++ encodeDelimited 0x12#8 v by dsimp only [bs1, encodeDelimited]; simp [List.append_assoc], ptsTo_le64_eq]
      sep_rw [hclose_s, hrepackData]; sep_perm

private theorem sr_sret_and_drop_b34 (sretPtr pBuf w0 : BitVec 64) (pCap pa sa : Nat)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hx23_opt : (w0 + 1#64 == 0#64) = curr.isNone) (F : SepProp)
    (hPostBupd : (|==> post []) ⊢ post [])
    (hret : (ptsToUninit (ab 0) 704 ∗ ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (sessEnc prev curr) ∗ m.Heap pa sa ∗ F) ⊢ post []) :
    (ptsToUninit sretPtr 48 ∗ RustVecU8Own m.Block (ab 0 + 368#64) .full (encodeRecordStructure prev curr) ∗
     ptsToUninit (ab 0 + 392#64) 312 ∗ VecVecU8Open m.Block (ab 0) pBuf pCap prev ∗
     OptSessionStructureOwn m.Block (ab 0 + 24#64) .full curr ∗ m.Heap pa sa ∗ F) ⊢
    srBlk (chainStack := chainStack) m ssPhys ssSlots dqRec ab post 34 [.int .w64 sretPtr, .int .w64 w0, .int .w64 (ab 0)] := by
  let outBs := encodeRecordStructure prev curr
  refine Entails.trans (by sep_perm : _ ⊢ RustVecU8Own m.Block (ab 0 + 368#64) .full outBs ∗
    (ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0 + 392#64) 312 ∗ VecVecU8Open m.Block (ab 0) pBuf pCap prev ∗
     OptSessionStructureOwn m.Block (ab 0 + 24#64) .full curr ∗ m.Heap pa sa ∗ F)) ?_
  rw [rustVecU8Own_eq_dataRest m.Block (ab 0 + 368#64) .full outBs, AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun oCap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun oBuf => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hoLe, ho63, hoNe, hoBnd⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h128 : (ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 oCap) ∗ ptsToU64 (ab 0 + 376#64) .full oBuf) =
      ptsTo (ab 0 + 368#64) .full (leBytes128 (oBuf ++ BitVec.ofNat 64 oCap)) := by
    have h := ptsToU64_pair_eq (ab 0 + 368#64) (BitVec.ofNat 64 oCap) oBuf
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; rw [AtomSep.Pure.leBytes128_append]; exact h
  let F36 : SepProp := ptsToUninit (ab 0 + 24#64) 344 ∗ ptsToUninit (ab 0 + 368#64) 336 ∗
    ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (sessEnc prev curr) ∗ m.Heap pa sa ∗ F
  have hjoin36 : (VecVecU8Open m.Block (ab 0) pBuf pCap prev ∗ F36) ⊢ srBlk (chainStack := chainStack) m ssPhys ssSlots dqRec ab post 36 [] := by
    dsimp only [VecVecU8Open, VecVecU8OpenRest]; rw [AtomSep.sepConj_comm (RustVecU8SliceOwn _ _ _ _), sepConj_assoc, sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, hpLe, hp63, hp24_63, hpNe, _, hpBnd⟩ => ?_
    let pHdr := ptsToU64 (ab 0) .full (BitVec.ofNat 64 pCap) ∗ ptsToU64 (ab 0 + 8#64) .full pBuf ∗ ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 prev.length)
    have hjoin41 : (pHdr ∗ (if pCap = 0 then emp else ptsToUninit pBuf (24 * pCap) ∗ m.Block pBuf (24 * pCap)) ∗ F36) ⊢
        srBlk (chainStack := chainStack) m ssPhys ssSlots dqRec ab post 41 [.int .w64 pBuf] := by
      have hjoin43 : (pHdr ∗ F36) ⊢ srBlk (chainStack := chainStack) m ssPhys ssSlots dqRec ab post 43 [] := by
        dsimp only [pHdr, F36]; prog_enter; prog_term
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (uninit_of_vecHdr24 (ab 0) (BitVec.ofNat 64 pCap) pBuf (BitVec.ofNat 64 prev.length)))
          (Entails.trans (AtomSep.bupd_frame_r (ptsToUninit (ab 0) 24) _) (Entails.trans (AtomSep.bupd_mono (Entails.trans ?_ hret)) hPostBupd)))
        rw [show (704 : Nat) = 24 + (344 + 336) from rfl, ptsToUninit_add (addr := ab 0) (m := 24) (n := 344 + 336) (by decide),
            ptsToUninit_add (addr := ab 0 + 24#64) (m := 344) (n := 336) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
      dsimp only [pHdr, F36] at hjoin43 ⊢; prog_enter; prog_steps_block
      by_cases hpc0 : pCap = 0
      · subst hpc0; simp only [show (BitVec.ofNat 64 0 == 0#64) = true from rfl, ↓reduceIte]; exact Entails.trans (by sep_perm) hjoin43
      · simp only [hpc0, ofNat64_beq_false pCap 0#64 (by omega) hpc0, Bool.false_eq_true, ↓reduceIte]
        prog_enter; prog_steps_block; rw [mul24_shift_eq (by omega)]
        refine wpProgOps_call_ext_gpr0 (nArgs := 3) (xs := [pBuf, BitVec.ofNat 64 (24 * pCap), 8#64]) rfl
          (srExt_call_dealloc pBuf (24 * pCap) pa sa) rfl rfl
          (by dsimp only [freeNoRefundSpec, regsOfGprs]; exact entails_pure_frame ⟨rfl, hpNe⟩ (by sep_cancel; exact Entails.rfl)) ?_
        prog_term; exact Entails.trans (by dsimp only [freeNoRefundSpec, regsOfGprs]; sep_perm) hjoin43
    dsimp only [pHdr, F36] at hjoin41 ⊢; prog_enter; prog_steps_block
    cases prev with
    | nil =>
      simp only [List.length_nil, show (BitVec.ofNat 64 0 == 0#64) = true from rfl, ↓reduceIte, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, RustVecU8SliceOwn] at hjoin41 ⊢
      exact Entails.trans (by sep_perm) hjoin41
    | cons v vs =>
      have hpc_ne : pCap ≠ 0 := by simp only [List.length_cons] at hpLe; omega
      simp only [ofNat64_beq_false (v :: vs).length 0#64 (by omega) (by simp), hpc_ne, Bool.false_eq_true, ↓reduceIte] at hjoin41 ⊢
      prog_enter; prog_steps_block
      refine Entails.trans (by sep_perm) <| sr_prev_drop_loop pBuf pa sa vs v pBuf _ (by omega) (by omega) ?_
      refine Entails.trans ?_ hjoin41
      rw [show 24 * pCap = 24 * (v :: vs).length + 24 * (pCap - (v :: vs).length) by omega,
          ptsToUninit_add (addr := pBuf) (m := 24 * (v :: vs).length) (n := 24 * (pCap - (v :: vs).length)) (by omega)]; sep_perm
  have hpack_b34 : ∀ (sretPad : List (BitVec 8)), sretPad.length = 16 →
      (ptsToU64 sretPtr .full 18446744073709551614#64 ∗ ptsTo (sretPtr + 8#64) .full (leBytes128 (oBuf ++ BitVec.ofNat 64 oCap)) ∗
       ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 outBs.length) ∗ ptsTo (sretPtr + 32#64) .full sretPad ∗
       VecDataRest m.Block oBuf .full oCap outBs ∗ ptsTo (ab 0 + 368#64) .full (leBytes128 (oBuf ++ BitVec.ofNat 64 oCap)) ∗
       ptsToU64 (ab 0 + 384#64) .full (BitVec.ofNat 64 outBs.length) ∗ ptsToUninit (ab 0 + 392#64) 312) ⊢
      |==> (ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (sessEnc prev curr) ∗ ptsToUninit (ab 0 + 368#64) 336) := fun sretPad hsretPad => by
    rw [AtomSep.Pure.leBytes128_append, ← ptsToU64_pair_eq (sretPtr + 8#64) (BitVec.ofNat 64 oCap) oBuf,
        ← ptsToU64_pair_eq (ab 0 + 368#64) (BitVec.ofNat 64 oCap) oBuf]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hres := pack_result_ok_vec m.Block sretPtr oBuf oCap outBs sretPad hsret48 hsretPad hoLe ho63 hoNe hoBnd
    have hhdr := uninit_of_vecHdr24 (ab 0 + 368#64) (BitVec.ofNat 64 oCap) oBuf (BitVec.ofNat 64 outBs.length)
    dsimp only [resultOkNeg2Word] at hres; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hhdr
    refine Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left _ hres)) (Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ hhdr) (Entails.trans (AtomSep.bupd_frame_r (ptsToUninit (ab 0 + 368#64) 24) _) (AtomSep.bupd_mono ?_))))
    rw [show (336 : Nat) = 24 + 312 from rfl, ptsToUninit_add (addr := ab 0 + 368#64) (m := 24) (n := 312) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  prog_alloca_split sretPtr into [8, 16, 8, 16]; rw [← sepConj_assoc (ptsToU64 (ab 0 + 368#64) _ _), h128]
  prog_enter; prog_materialize (sretPtr + 32#64); intro sretPad hsretPad; prog_steps_block; rw [hx23_opt]
  cases curr with
  | none =>
    simp only [Option.isNone_none, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢ OptSessionStructureOwn m.Block (ab 0 + 24#64) .full none ∗ _) ?_
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64, ProofLib.V4.Val.as128, OptSessionStructureOwn]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun cTail => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hct336⟩ => ?_
    have hrecl24 := reclaim_u64_bytes_bupd (ab 0 + 24#64) vecNoneNicheWord cTail 336 hct336 (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrecl24; rw [ptsTo_le64_eq, ptsTo_le64_eq]
    exact sr_bupd_frame (by sr_bupd_elim 36) (ProofLib.Arm64.V5.bupd_pair (hpack_b34 sretPad hsretPad) hrecl24)
      (by sep_cancel; exact Entails.rfl) (Entails.trans (by dsimp only [F36]; sep_perm) hjoin36)
  | some sd =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64, ProofLib.V4.Val.as128, OptSessionStructureOwn]; rw [ptsTo_le64_eq, ptsTo_le64_eq]
    refine sr_bupd_frame (by sr_bupd_elim 35) (hpack_b34 sretPad hsretPad) (by sep_cancel; exact Entails.rfl) ?_
    prog_enter; prog_steps_block
    refine wpProgOps_call_ext_gpr0 (nArgs := 1) (xs := [ab 0 + 24#64]) rfl (srExt_call_dropGlue (ab 0 + 24#64) sd pa sa) rfl rfl
      (by dsimp only [dropGlueSessionStructureSpec, regsOfGprs]; exact entails_pure_frame rfl (by sep_cancel; exact Entails.rfl)) ?_
    prog_term; exact Entails.trans (by dsimp only [dropGlueSessionStructureSpec, regsOfGprs, F36]; sep_perm) hjoin36

end SrLoops

private abbrev srCommon {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ssPhys ssSlots : ProtoSessionData → Nat)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) (prev : List (List (BitVec 8))) : SepProp :=
  ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0 + 368#64) 336 ∗
  OptSessionStructureOwn m.Block (ab 0 + 24#64) .full curr ∗ SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
  m.Heap (physAvail - optSessCost ssPhys curr - vecVecU8ClonePhysCost prev)
    (slotsAvail - optSessCost ssSlots curr - vecVecU8CloneSlotsCost prev)

private abbrev srRetPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ssPhys ssSlots : ProtoSessionData → Nat)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac) (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) : SepProp :=
  ptsToUninit (ab 0) 704 ∗ ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (sessEnc prev curr) ∗
  SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
  m.Heap (physAvail - srPhysNeed ssPhys prev curr) (slotsAvail - srSlotsNeed ssSlots prev curr)

private def SrOk (ssPhys ssSlots : ProtoSessionData → Nat) (sretPtr : BitVec 64)
    (curr : Option ProtoSessionData) (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    (prev : List (List (BitVec 8))) (w0 : BitVec 64) : Prop :=
  sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ (ab 0 + 368#64).toNat + 24 ≤ 2 ^ 64 ∧
  24 * prev.length ≤ MAX_MALLOC_REQ ∧ (encodeRecordStructure prev curr).length ≤ MAX_MALLOC_REQ ∧
  srPhysNeed ssPhys prev curr ≤ physAvail ∧ srSlotsNeed ssSlots prev curr ≤ slotsAvail ∧
  (w0 + 1#64 == 0#64) = curr.isNone

section SrBlocks
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {chainStack : Nat}
  {m : MallocngIface onExit pl} {ssPhys ssSlots : ProtoSessionData → Nat}
  {sretPtr recPtr : BitVec 64} {dqRec : Dfrac} {curr : Option ProtoSessionData}
  {physAvail slotsAvail : Nat} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}

private theorem sr_b14_ok {prev : List (List (BitVec 8))} (pBuf w0 : BitVec 64) (pCap : Nat)
    (hok : SrOk ssPhys ssSlots sretPtr curr physAvail slotsAvail ab prev w0)
    (hPostBupd : (|==> post []) ⊢ post [])
    (hret : srRetPost m ssPhys ssSlots sretPtr recPtr dqRec prev curr physAvail slotsAvail ab ⊢ post []) :
    (VecVecU8Open m.Block (ab 0) pBuf pCap prev ∗ srCommon m ssPhys ssSlots sretPtr recPtr dqRec curr physAvail slotsAvail ab prev) ⊢
    srBlk (chainStack := chainStack) m ssPhys ssSlots dqRec ab post 14
      [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 (encodeRecordStructure prev curr).length),
       .int .w64 w0, .int .w64 (ab 0), .int .w64 pBuf, .int .w64 (BitVec.ofNat 64 prev.length)] := by
  have ⟨hsret48, hab368_24, h24Max, htotMax, hpa, hsa, hx23_opt⟩ := hok
  have hlt63 := max_malloc_req_lt_pow63
  let totalLen := (encodeRecordStructure prev curr).length
  have htot63 : totalLen < 2 ^ 63 := by dsimp only [totalLen]; omega
  have htot64 : totalLen < 2 ^ 64 := by omega
  let pa1 := physAvail - optSessCost ssPhys curr - vecVecU8ClonePhysCost prev
  let sa1 := slotsAvail - optSessCost ssSlots curr - vecVecU8CloneSlotsCost prev
  let pa2 := pa1 - outVecPhysCost totalLen; let sa2 := sa1 - outVecSlotsCost totalLen
  have hpa2_eq : pa2 = physAvail - srPhysNeed ssPhys prev curr := by dsimp only [pa2, pa1, srPhysNeed, totalLen]; omega
  have hsa2_eq : sa2 = slotsAvail - srSlotsNeed ssSlots prev curr := by dsimp only [sa2, sa1, srSlotsNeed, totalLen]; omega
  have hB34_done :
      (ptsToUninit sretPtr 48 ∗ RustVecU8Own m.Block (ab 0 + 368#64) .full (encodeRecordStructure prev curr) ∗
       ptsToUninit (ab 0 + 392#64) 312 ∗ VecVecU8Open m.Block (ab 0) pBuf pCap prev ∗
       OptSessionStructureOwn m.Block (ab 0 + 24#64) .full curr ∗ SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗ m.Heap pa2 sa2) ⊢
      srBlk (chainStack := chainStack) m ssPhys ssSlots dqRec ab post 34 [.int .w64 sretPtr, .int .w64 w0, .int .w64 (ab 0)] :=
    Entails.trans (by sep_perm) (sr_sret_and_drop_b34 sretPtr pBuf w0 pCap pa2 sa2 prev curr hsret48 hx23_opt
      (SessionRecordRawOwn m.Block recPtr dqRec prev curr) hPostBupd (by rw [hpa2_eq, hsa2_eq]; exact Entails.trans (by dsimp only [srRetPost]; sep_perm) hret))
  dsimp only [srCommon]; prog_enter; prog_steps_block
  by_cases h0 : (encodeRecordStructure prev curr).length = 0
  · have hnil : encodeRecordStructure prev curr = [] := List.eq_nil_of_length_eq_zero h0
    have hcurr_none : curr = none := by
      cases curr with | none => rfl | some sd => have := encodeRecordStructure_length prev (some sd); dsimp only [currSessionFieldLen, nestedMsgFieldLen] at this; omega
    have hprev_nil : prev = [] := by
      cases prev with | nil => rfl | cons v vs => have := encodeRecordStructure_length (v :: vs) curr; simp only [List.length_cons] at this; omega
    have hpa2_z : pa2 = pa1 := by dsimp only [pa2, outVecPhysCost, totalLen]; simp only [h0, ↓reduceIte, Nat.sub_zero]
    have hsa2_z : sa2 = sa1 := by dsimp only [sa2, outVecSlotsCost, totalLen]; simp only [h0, ↓reduceIte, Nat.sub_zero]
    simp only [h0, show (BitVec.ofNat 64 0 == 0#64) = true from rfl, ↓reduceIte]
    prog_alloca_split (ab 0 + 368#64) into [16, 8, 312]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_enter; prog_steps_block; dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64, ProofLib.V4.Val.as128]
    rw [ptsTo_le64_eq, show (18446744073709551616#128 : BitVec 128) = (1#64 : BitVec 64) ++ (0#64 : BitVec 64) from rfl,
        AtomSep.Pure.leBytes128_append, ← ptsToU64_pair_eq (ab 0 + 368#64) 0#64 1#64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hpack := pack_empty_rustVecU8 m.Block (ab 0 + 368#64) hab368_24; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack
    have hne_f : (w0 + 1#64 != 0#64) = false := by rw [hcurr_none] at hx23_opt; simp only [Option.isNone_none] at hx23_opt; simp only [bne, hx23_opt, Bool.not_true]
    simp only [hne_f, Bool.false_eq_true, ↓reduceIte]; prog_enter; prog_steps_block
    simp only [hprev_nil, List.length_nil, show (BitVec.ofNat 64 0 == 0#64) = true from rfl, ↓reduceIte]
    refine Entails.trans ?_ hB34_done; rw [hnil, hprev_nil, hpa2_z, hsa2_z]; dsimp only [pa1, sa1]; rw [hprev_nil]; sep_rw [hpack]; sep_perm
  · have htl_pos : 1 ≤ totalLen := by dsimp only [totalLen]; omega
    have htl_tn : (BitVec.ofNat 64 totalLen).toNat = totalLen := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64]
    have hpa2_m : pa2 = pa1 - mallocPhysCost totalLen := by dsimp only [pa2, outVecPhysCost, totalLen]; simp only [h0, ↓reduceIte]
    have hsa2_m : sa2 = sa1 - mallocSlotsCost totalLen := by dsimp only [sa2, outVecSlotsCost, totalLen]; simp only [h0, ↓reduceIte]
    simp only [ofNat64_beq_false (encodeRecordStructure prev curr).length 0#64 htot64 h0, Bool.false_eq_true, ↓reduceIte]; prog_enter
    refine wpProgOps_call_ext_gpr0 (nArgs := 0) (xs := []) rfl srExt_call_shim rfl rfl
      (by dsimp only [rustNoAllocShimSpec, regsOfGprs]; exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _) Entails.rfl) ?_
    dsimp only [rustNoAllocShimSpec, regsOfGprs]; prog_steps_block
    refine wpProgOps_call_ext_gpr1 (nArgs := 2) (xs := [BitVec.ofNat 64 totalLen, 1#64]) rfl (srExt_call_alloc pa1 sa1) rfl rfl (by
      dsimp only [rdlAllocSpec, regsOfGprs]
      refine entails_pure_frame ?_ (by dsimp only [pa1, sa1]; sep_cancel; exact Entails.rfl)
      rw [htl_tn]; exact ⟨htl_pos, htotMax, by decide, by simpa using htl_pos,
        by dsimp only [pa1, srPhysNeed, outVecPhysCost] at hpa ⊢; simp only [show (encodeRecordStructure prev curr).length ≠ 0 from h0, ↓reduceIte] at hpa; dsimp only [totalLen]; omega,
        by dsimp only [sa1, srSlotsNeed, outVecSlotsCost] at hsa ⊢; simp only [show (encodeRecordStructure prev curr).length ≠ 0 from h0, ↓reduceIte] at hsa; dsimp only [totalLen]; omega⟩) fun outBuf => ?_
    dsimp only [rdlAllocSpec, regsOfGprs]; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨houtNe, _, _, houtBnd⟩ => ?_
    rw [htl_tn] at houtBnd ⊢; prog_steps_block
    have hvOut : VecCapFacts (ab 0 + 368#64) outBuf totalLen := ⟨hab368_24, htl_pos, htot63, houtNe, houtBnd⟩
    rw [beq_eq_false_iff_ne.mpr houtNe]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hB23 :
        (ptsToUninit sretPtr 48 ∗ VecU8CapOwn (ab 0 + 368#64) outBuf totalLen (currOptBs curr) ∗
         m.Block outBuf totalLen ∗ ptsToUninit (ab 0 + 392#64) 312 ∗ VecVecU8Open m.Block (ab 0) pBuf pCap prev ∗
         OptSessionStructureOwn m.Block (ab 0 + 24#64) .full curr ∗ SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗ m.Heap pa2 sa2) ⊢
        srBlk (chainStack := chainStack) m ssPhys ssSlots dqRec ab post 23
          [.int .w64 sretPtr, .int .w64 w0, .int .w64 (ab 0), .int .w64 pBuf, .int .w64 (BitVec.ofNat 64 prev.length)] := by
      prog_enter; prog_steps_block
      cases prev with
      | nil =>
        simp only [List.length_nil, show (BitVec.ofNat 64 0 == 0#64) = true from rfl, ↓reduceIte]
        rw [show currOptBs curr = encodeRecordStructure [] curr by simpa [encodePrevSessions] using currOptBs_append_prev [] curr]
        refine Entails.trans ?_ hB34_done
        sep_rw [vecU8CapOwn_to_rustVecU8Own m.Block (ab 0 + 368#64) outBuf totalLen (encodeRecordStructure [] curr)]; sep_perm
      | cons v vs =>
        have h24_lt : 24 * (v :: vs).length < 2 ^ 64 := by simp only [List.length_cons] at h24Max ⊢; omega
        simp only [ofNat64_beq_false (v :: vs).length 0#64 (by simp only [List.length_cons] at h24_lt; omega) (by simp), Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans (by sep_perm : _ ⊢ VecU8CapOwn (ab 0 + 368#64) outBuf totalLen (currOptBs curr) ∗ _) ?_
        dsimp only [VecU8CapOwn]; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hvc_p => ?_
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_enter; prog_steps_block
        rw [mul24_shift_eq h24_lt]; dsimp only [VecVecU8Open]
        refine Entails.trans (by dsimp only [VecU8CapOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left hvc_p Entails.rfl))) <|
          sr_prev_encode_loop outBuf w0 sretPtr (ab 0) totalLen hvOut vs v pBuf (currOptBs curr) _ h24_lt (by rw [← List.length_append, currOptBs_append_prev]) ?_
        rw [currOptBs_append_prev (v :: vs) curr]; refine Entails.trans ?_ hB34_done; dsimp only [VecVecU8Open]
        sep_rw [vecU8CapOwn_to_rustVecU8Own m.Block (ab 0 + 368#64) outBuf totalLen (encodeRecordStructure (v :: vs) curr)]; sep_perm
    prog_alloca_split (ab 0 + 368#64) into [8, 8, 8, 312]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_enter; prog_steps_block; dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]; simp only [ptsTo_le64_eq]
    rw [← hpa2_m, ← hsa2_m, hx23_opt]
    cases curr with
    | none =>
      simp only [Option.isNone_none, ↓reduceIte]
      have hpackCap0 := pack_vecU8Cap_nil hvOut; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpackCap0
      refine Entails.trans ?_ hB23; dsimp only [currOptBs]; sep_rw [hpackCap0]; sep_perm
    | some sd =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]; dsimp only [OptSessionStructureOwn, currOptBs] at hB23 ⊢
      have hcurr_fit : (encodeDelimited 0x0a#8 (encodeSessionStructure sd)).length ≤ totalLen := by
        have hc := currOptBs_append_prev prev (some sd); dsimp only [currOptBs] at hc; dsimp only [totalLen]; rw [← hc, List.length_append]; omega
      have hss_lt : sessionStructureEncodedLen sd < 2 ^ 64 := by
        rw [encodeDelimited_length, encodeSessionStructure_length] at hcurr_fit; dsimp only [nestedMsgFieldLen] at hcurr_fit; omega
      rw [show ptsToUninit outBuf totalLen = (ptsToUninit outBuf 1 ∗ ptsToUninit (outBuf + 1#64) (totalLen - 1)) by
        conv => lhs; rw [show totalLen = 1 + (totalLen - 1) by omega]; exact ptsToUninit_add (addr := outBuf) (m := 1) (n := totalLen - 1) (by omega)]
      prog_enter; prog_steps_block; prog_enter; prog_steps_block
      dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]; simp only [ptsTo_le64_eq]
      have hpackByte := pack_vecU8Cap_byte0 0x0a#8 hvOut; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpackByte
      refine wpProgOps_call_ext_gpr1 (nArgs := 1) (xs := [ab 0 + 24#64]) rfl (srExt_call_encLen (ab 0 + 24#64) .full sd) rfl rfl (by
        dsimp only [sessionStructureEncodedLenSpec, regsOfGprs, AtomSep.ptsToU8] at hpackByte ⊢
        exact entails_pure_frame ⟨rfl, hss_lt⟩ (by sep_rw [hpackByte]; sep_cancel; exact Entails.rfl)) fun ssLenV => ?_
      dsimp only [sessionStructureEncodedLenSpec, regsOfGprs]; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hssLenV => ?_
      rw [hssLenV, ← encodeSessionStructure_length sd]; prog_steps_block
      refine wpProgOps_call_ext_gpr1 (nArgs := 2) (xs := [BitVec.ofNat 64 (encodeSessionStructure sd).length, ab 0 + 368#64]) rfl
        (srExt_call_varint (BitVec.ofNat 64 (encodeSessionStructure sd).length) (ab 0 + 368#64) outBuf totalLen [0x0a#8]) rfl rfl (by
          dsimp only [prostEncodeVarintCapSpec, regsOfGprs]
          exact entails_pure_frame ⟨rfl, rfl, by
            rw [encodeDelimited_length] at hcurr_fit; dsimp only [nestedMsgFieldLen] at hcurr_fit; simp only [List.length_singleton, encodeVarint_length]; omega⟩
            (by sep_cancel; exact Entails.rfl)) fun _ => ?_
      dsimp only [prostEncodeVarintCapSpec, regsOfGprs]; prog_steps_block
      refine wpProgOps_call_ext_gpr1 (nArgs := 2) (xs := [ab 0 + 24#64, ab 0 + 368#64]) rfl
        (srExt_call_encodeRaw (ab 0 + 24#64) (ab 0 + 368#64) outBuf .full sd totalLen ([0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (encodeSessionStructure sd).length))) rfl rfl (by
          dsimp only [SessionEncode4.sessionStructureEncodeRawU32Spec, regsOfGprs]
          exact entails_pure_frame ⟨rfl, rfl, by
            rw [encodeDelimited_length] at hcurr_fit; dsimp only [nestedMsgFieldLen] at hcurr_fit; simp only [List.length_append, List.length_singleton, encodeVarint_length]; omega⟩
            (by sep_cancel; exact Entails.rfl)) fun _ => ?_
      dsimp only [SessionEncode4.sessionStructureEncodeRawU32Spec, regsOfGprs]; prog_term
      rw [show ([0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (encodeSessionStructure sd).length)) ++ encodeSessionStructure sd =
          encodeDelimited 0x0a#8 (encodeSessionStructure sd) by simp [encodeDelimited]]
      exact Entails.trans (by sep_perm) hB23

private theorem sr_b10_ok {prev : List (List (BitVec 8))} (pBuf w0 : BitVec 64) (pCap : Nat)
    (hok : SrOk ssPhys ssSlots sretPtr curr physAvail slotsAvail ab prev w0)
    (hPostBupd : (|==> post []) ⊢ post [])
    (hret : srRetPost m ssPhys ssSlots sretPtr recPtr dqRec prev curr physAvail slotsAvail ab ⊢ post []) :
    (VecVecU8Open m.Block (ab 0) pBuf pCap prev ∗ srCommon m ssPhys ssSlots sretPtr recPtr dqRec curr physAvail slotsAvail ab prev) ⊢
    srBlk (chainStack := chainStack) m ssPhys ssSlots dqRec ab post 10
      [.int .w64 (BitVec.ofNat 64 (currSessionFieldLen curr)), .int .w64 sretPtr, .int .w64 w0,
       .int .w64 (ab 0), .int .w64 pBuf, .int .w64 (BitVec.ofNat 64 prev.length),
       .int .w64 (BitVec.ofNat 64 (prevBodySum prev + prev.length))] := by
  have hlt63 := max_malloc_req_lt_pow63; have htot_eq := encodeRecordStructure_length prev curr
  have htotMax := hok.2.2.2.1; have htot63 : (encodeRecordStructure prev curr).length < 2 ^ 63 := by omega
  prog_enter; prog_steps_block
  rw [addU_ofNat_false (by omega), bv_ofNat_add (by omega), ← htot_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_enter; prog_steps_block
  have hbit63 : (BitVec.ofNat 64 (encodeRecordStructure prev curr).length &&& 9223372036854775808#64 == 0#64) = true := by
    rw [beq_iff_eq]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
      show (9223372036854775808 : Nat) = 2 ^ 63 from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases h63 : 63 = i
    · subst h63; rw [Nat.testBit_lt_two_pow htot63]; rfl
    · simp [h63]
  simp only [hbit63, ↓reduceIte]; exact sr_b14_ok pBuf w0 pCap hok hPostBupd hret

private theorem sr_prev_len_entry {prev : List (List (BitVec 8))} (w0 : BitVec 64)
    (hok : SrOk ssPhys ssSlots sretPtr curr physAvail slotsAvail ab prev w0)
    (hPostBupd : (|==> post []) ⊢ post [])
    (hret : srRetPost m ssPhys ssSlots sretPtr recPtr dqRec prev curr physAvail slotsAvail ab ⊢ post []) :
    (RustVecVecU8Own m.Block (ab 0) .full prev ∗ srCommon m ssPhys ssSlots sretPtr recPtr dqRec curr physAvail slotsAvail ab prev) ⊢
      match curr with
      | none => srBlk (chainStack := chainStack) m ssPhys ssSlots dqRec ab post 19 [.int .w64 sretPtr, .int .w64 w0, .int .w64 (ab 0)]
      | some sd => srBlk (chainStack := chainStack) m ssPhys ssSlots dqRec ab post 5
          [.int .w64 (BitVec.ofNat 64 (nestedMsgFieldLen (sessionStructureEncodedLen sd))), .int .w64 sretPtr, .int .w64 w0, .int .w64 (ab 0)] := by
  refine Entails.trans (sepConj_mono_left _ (rustVecVecU8Own_to_open m.Block (ab 0) prev)) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun pCap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun pBuf => ?_
  dsimp only [VecVecU8Open, VecVecU8OpenRest]
  rw [AtomSep.sepConj_comm (RustVecU8SliceOwn _ _ _ _), sepConj_assoc, sepConj_assoc]
  refine pure_sepConj_elim_left fun hp_p => ?_
  have h10 := sr_b10_ok (m := m) (recPtr := recPtr) (dqRec := dqRec) (chainStack := chainStack) pBuf w0 pCap hok hPostBupd hret
  have hrepack := Entails.trans (by
      dsimp only [VecVecU8Open, VecVecU8OpenRest]
      exact Entails.trans (by sep_perm) (sepConj_mono_left _ (sepConj_mono_right _ (pure_sepConj_intro_left hp_p Entails.rfl))) :
    (RustVecU8SliceOwn m.Block pBuf .full prev ∗ ptsToU64 (ab 0) .full (BitVec.ofNat 64 pCap) ∗
      ptsToU64 (ab 0 + 8#64) .full pBuf ∗ ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
      (if pCap = 0 then emp else ptsToUninit (pBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗ m.Block pBuf (24 * pCap)) ∗
      srCommon m ssPhys ssSlots sretPtr recPtr dqRec curr physAvail slotsAvail ab prev) ⊢ _) h10
  cases prev with
  | nil =>
    simp only [prevBodySum, List.length_nil, Nat.add_zero] at hrepack
    cases curr with
    | none =>
      prog_enter; prog_steps_block; simp only [List.length_nil]; prog_enter; prog_steps_block
      exact Entails.trans (by sep_perm) hrepack
    | some sd =>
      prog_enter; prog_steps_block; simp only [List.length_nil]; prog_enter; prog_steps_block
      exact Entails.trans (by sep_perm) hrepack
  | cons v vs =>
    have hlt63 := max_malloc_req_lt_pow63; have htot_eq := encodeRecordStructure_length (v :: vs) curr; have htotMax := hok.2.2.2.1
    have hB6 : (RustVecU8SliceOwn m.Block pBuf .full (v :: vs) ∗ ptsToU64 (ab 0) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (ab 0 + 8#64) .full pBuf ∗ ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 (v :: vs).length) ∗
        (if pCap = 0 then emp else ptsToUninit (pBuf + BitVec.ofNat 64 (24 * (v :: vs).length)) (24 * (pCap - (v :: vs).length)) ∗ m.Block pBuf (24 * pCap)) ∗
        srCommon m ssPhys ssSlots sretPtr recPtr dqRec curr physAvail slotsAvail ab (v :: vs)) ⊢
        srBlk (chainStack := chainStack) m ssPhys ssSlots dqRec ab post 6
        [.int .w64 (BitVec.ofNat 64 (currSessionFieldLen curr)), .int .w64 sretPtr, .int .w64 w0,
         .int .w64 (ab 0), .int .w64 pBuf, .int .w64 (BitVec.ofNat 64 (v :: vs).length)] := by
      prog_enter; prog_steps_block
      refine Entails.trans (by sep_perm) <|
        sr_prev_len_loop (BitVec.ofNat 64 (currSessionFieldLen curr)) sretPtr w0 (ab 0) pBuf
          (BitVec.ofNat 64 (v :: vs).length) vs v pBuf 0 _ (by omega) (by omega) ?_
      rw [Nat.zero_add]; prog_enter; prog_steps_block
      rw [addU_ofNat_false (by omega), bv_ofNat_add (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact Entails.trans (by sep_perm) hrepack
    cases curr with
    | none =>
      prog_enter; prog_steps_block; simp only [ofNat64_bne_true (v :: vs).length 0#64 (by omega) (by simp), ↓reduceIte]
      exact Entails.trans (by sep_perm) hB6
    | some sd =>
      prog_enter; prog_steps_block; simp only [ofNat64_beq_false (v :: vs).length 0#64 (by omega) (by simp), Bool.false_eq_true, ↓reduceIte]
      exact Entails.trans (by sep_perm) hB6

private theorem sr_b3_ok {prev : List (List (BitVec 8))} (w0 : BitVec 64) (tail336 : List (BitVec 8)) (W : SepProp)
    (hok : SrOk ssPhys ssSlots sretPtr curr physAvail slotsAvail ab prev w0)
    (hab_bnd : (ab 0).toNat + 704 ≤ 2 ^ 64) (hab368_336 : (ab 0 + 368#64).toNat + 336 ≤ 2 ^ 64)
    (hallMax : ∀ v ∈ prev, v.length ≤ MAX_MALLOC_REQ) (ht336 : tail336.length = 336)
    (hpackCurr : ((ptsToU64 (ab 0 + 24#64) .full w0 ∗ ptsTo (ab 0 + 32#64) .full tail336) ∗ W) ⊢
      OptSessionStructureOwn m.Block (ab 0 + 24#64) .full curr)
    (hPostBupd : (|==> post []) ⊢ post [])
    (hret : srRetPost m ssPhys ssSlots sretPtr recPtr dqRec prev curr physAvail slotsAvail ab ⊢ post []) :
    (ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
     ptsToUninit (ab 0 + 32#64) 336 ∗ ptsTo (ab 0 + 368#64) .full tail336 ∗ W ∗
     SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
     m.Heap (physAvail - optSessCost ssPhys curr) (slotsAvail - optSessCost ssSlots curr)) ⊢
    srBlk (chainStack := chainStack) m ssPhys ssSlots dqRec ab post 3
      [.int .w64 sretPtr, .int .w64 recPtr, .int .w64 w0] := by
  have ⟨_, _, h24Max, htotMax, hpa, hsa, hx23_opt⟩ := hok; have hlt63 := max_malloc_req_lt_pow63
  refine Entails.trans (by sep_perm : _ ⊢ SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗ _) ?_
  dsimp only [SessionRecordRawOwn, RustVecVecU8Own]; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hrec368 => ?_
  rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun sCap => ?_
  rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun sBuf => ?_
  rw [sepConj_assoc, sepConj_assoc]; refine pure_sepConj_elim_left fun hs_p => ?_
  rw [rustVecVecU8Own_slice_split m.Block sBuf dqRec sCap prev hs_p.2.1]
  have hrepackRec :
      (ptsToU64 recPtr dqRec (BitVec.ofNat 64 sCap) ∗ ptsToU64 (recPtr + 8#64) dqRec sBuf ∗
       ptsToU64 (recPtr + 16#64) dqRec (BitVec.ofNat 64 prev.length) ∗ RustVecU8SliceOwn m.Block sBuf dqRec prev ∗
       (if sCap = 0 then emp else if dqRec = .full then ptsToUninit (sBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (sCap - prev.length)) ∗ m.Block sBuf (24 * sCap) else emp) ∗
       OptSessionStructureOwn m.Block (recPtr + 24#64) dqRec curr) ⊢ SessionRecordRawOwn m.Block recPtr dqRec prev curr := by
    refine Entails.trans ?_ (sessionRecordRawOwn_repack m.Block recPtr dqRec prev curr hrec368); dsimp only [RustVecVecU8Own]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ sCap))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ sBuf))
    rw [rustVecVecU8Own_slice_split m.Block sBuf dqRec sCap prev hs_p.2.1]
    exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left hs_p Entails.rfl))
  prog_enter; prog_steps_block
  refine wpProgOps_call_ext_gpr1 (nArgs := 3) (xs := [ab 0, sBuf, BitVec.ofNat 64 prev.length]) rfl
    (srExt_call_vecVecClone (ab 0) sBuf prev (physAvail - optSessCost ssPhys curr) (slotsAvail - optSessCost ssSlots curr)) rfl rfl (by
      dsimp only [vecVecU8CloneSpec, regsOfGprs]
      exact entails_pure_frame ⟨rfl, rfl, rfl, by omega, h24Max, hallMax, by dsimp only [srPhysNeed] at hpa; omega, by dsimp only [srSlotsNeed] at hsa; omega⟩
        (by sep_cancel; exact Entails.rfl)) fun _ => ?_
  dsimp only [vecVecU8CloneSpec, regsOfGprs]; prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]; rw [ptsTo_le64_eq]
  refine wpProgOps_call_ext_gpr1 (nArgs := 3) (xs := [ab 0 + 32#64, ab 0 + 368#64, 336#64]) rfl (srExt_call_memcpy .full tail336) rfl rfl (by
    dsimp only [memcpyUninitSpec, regsOfGprs]
    exact entails_pure_frame ⟨by rw [ht336]; rfl, by bv_omega, hab368_336⟩ (by sep_rw [hrepackRec]; sep_cancel; exact Entails.rfl)) fun ret => ?_
  dsimp only [memcpyUninitSpec, regsOfGprs]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜ret = ab 0 + 32#64⌝ ∗ _) (pure_sepConj_elim_left fun _ => ?_); prog_steps_block
  have hforget : ptsTo (ab 0 + 368#64) .full tail336 ⊢ |==> ptsToUninit (ab 0 + 368#64) 336 := ht336 ▸ ptsTo_uninit_of_full (ab 0 + 368#64) tail336
  rw [hx23_opt]
  cases curr with
  | none =>
    simp only [Option.isNone_none, ↓reduceIte]
    refine sr_bupd_frame (by sr_bupd_elim 19) hforget (by sep_rw [hpackCurr]; sep_cancel; exact Entails.rfl) ?_
    exact Entails.trans (by dsimp only [srCommon]; sep_perm) (sr_prev_len_entry w0 hok hPostBupd hret)
  | some sd =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    have hss_lt : sessionStructureEncodedLen sd < 2 ^ 64 := by have := encodeRecordStructure_length prev (some sd); dsimp only [currSessionFieldLen, nestedMsgFieldLen] at this; omega
    have hnest_lt : nestedMsgFieldLen (sessionStructureEncodedLen sd) < 2 ^ 64 := by have := encodeRecordStructure_length prev (some sd); dsimp only [currSessionFieldLen] at this; omega
    refine sr_bupd_frame (by sr_bupd_elim 4) hforget (by sep_rw [hpackCurr]; sep_cancel; exact Entails.rfl) ?_
    dsimp only [OptSessionStructureOwn]; prog_enter; prog_steps_block
    refine wpProgOps_call_ext_gpr1 (nArgs := 1) (xs := [ab 0 + 24#64]) rfl (srExt_call_encLen (ab 0 + 24#64) .full sd) rfl rfl
      (by dsimp only [sessionStructureEncodedLenSpec, regsOfGprs]; exact entails_pure_frame ⟨rfl, hss_lt⟩ (by sep_cancel; exact Entails.rfl)) fun ssLenV => ?_
    dsimp only [sessionStructureEncodedLenSpec, regsOfGprs]; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hssLenV => ?_
    rw [hssLenV]; prog_steps_block; rw [v5_hw_varint_raw, curr_len_add_eq hnest_lt]
    have hno_ov : (BitVec.ofNat 64 (nestedMsgFieldLen (sessionStructureEncodedLen sd))).ule
        (BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 (sessionStructureEncodedLen sd)))) = false := by
      have := varintLen_bounds (BitVec.ofNat 64 (sessionStructureEncodedLen sd)); dsimp only [nestedMsgFieldLen] at hnest_lt ⊢
      simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1 + varintLen (BitVec.ofNat 64 (sessionStructureEncodedLen sd)) + sessionStructureEncodedLen sd < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : varintLen (BitVec.ofNat 64 (sessionStructureEncodedLen sd)) < 2 ^ 64)]; exact decide_eq_false (by omega)
    simp only [hno_ov, Bool.false_eq_true, ↓reduceIte]
    exact Entails.trans (by dsimp only [srCommon, OptSessionStructureOwn]; sep_perm) (sr_prev_len_entry w0 hok hPostBupd hret)

end SrBlocks

public theorem session_record_serialize_exact_gen_vdec_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {chainStack : Nat}
    (m : MallocngIface onExit pl) (ssPhys ssSlots : ProtoSessionData → Nat)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hser : ctx ⊢ ProtocolSessionSerializeCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolProstPrimitives onExit pl ctx m)
    (hssClone : ∀ (sretPtr srcPtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr sessionStructureCloneAtom.id) ctx
        (sessionStructureCloneCostSpec m.Heap m.Block m.Block ssPhys ssSlots
          sretPtr srcPtr dqRec sd pa sa m.mallocStackNeed chainStack))
    (hcs_ge : 208 ≤ chainStack := by decide) :
    AbiCallOk onExit (pl.atomAddr sessionRecordSerializeAtom.id) ctx
      (srCostSpec m ssPhys ssSlots sretPtr recPtr dqRec prev curr physAvail slotsAvail chainStack) := by
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun x8 xs =>
    ⌜x8 = sretPtr ∧ xs = [recPtr] ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ SessionRecordSerializeBounded prev curr ∧
      srPhysNeed ssPhys prev curr ≤ physAvail ∧ srSlotsNeed ssSlots prev curr ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗ SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗ m.Heap physAvail slotsAvail
  let postFn : BitVec 64 → List (BitVec 64) → SepProp := fun _ _ =>
    ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (sessEnc prev curr) ∗
    SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
    m.Heap (physAvail - srPhysNeed ssPhys prev curr) (slotsAvail - srSlotsNeed ssSlots prev curr)
  have hLinked := srLinked m ssPhys ssSlots dqRec hpl halloc hcodecs hsess hser hrt hm hext hssClone hcs_ge
  have hEntryAddr : (srExt m ssPhys ssSlots dqRec chainStack).symAddr srEntrySym = pl.atomAddr sessionRecordSerializeAtom.id := rfl
  rw [← hEntryAddr]
  refine abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (ccId := 0) (cc := sessionRecordSer_cc) (nArgs := 1) hLinked rfl
    (by dsimp [srStackOf, srEntrySym, srMaxCalleeStack, srCostSpec, sessionRecordSerializeStackNeed, sessionRecordSer_hints]; omega) preFn postFn
    (fun rb => by dsimp only [srCostSpec, preFn, aapcs64GprVals]; exact pure_sepConj_elim_left fun ⟨h8, h0, h48, hb, hp, hs⟩ => pure_sepConj_intro_left ⟨h8, congrArg (· :: []) h0, h48, hb, hp, hs⟩ Entails.rfl)
    (fun _ _ => Entails.rfl) ?_
  intro sret xs hLen
  match xs with
  | [a0] =>
    dsimp only [preFn]; refine Entails.trans (AtomSep.sepConj_elim_right ctx _) ?_
    refine pure_sepConj_elim_left fun ⟨hx8, hx0, hsret48, ⟨h24Max, hallMax, hcurrBnd, htotMax⟩, hpa, hsa⟩ => ?_
    injection hx0 with ha0 _; subst sret a0
    prog_inline; intro ab _
    change (_ ∗ (⌜(ab 0).toNat + 704 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 704 ∗ emp)) ⊢ _
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 704 ≤ 2 ^ 64⌝ ∗ _) (pure_sepConj_elim_left fun hab_bnd => ?_)
    have hab24_344 : (ab 0 + 24#64).toNat + 344 ≤ 2 ^ 64 := by bv_omega
    have hab368_336 : (ab 0 + 368#64).toNat + 336 ≤ 2 ^ 64 := by bv_omega
    have hPostBupd : (|==> (|==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep [{ size := 704, align := 16 }] ab ∗
        (fun rets => ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ => postFn sretPtr [recPtr]) []))) ⊢ _ :=
      (AtomSep.IPM.instElimBupdBupdAtomSep _).elim_bupd
    have hret : srRetPost m ssPhys ssSlots sretPtr recPtr dqRec prev curr physAvail slotsAvail ab ⊢
        (|==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep [{ size := 704, align := 16 }] ab ∗
          (fun rets => ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ => postFn sretPtr [recPtr]) [])) := by
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      change _ ⊢ (⌜(ab 0).toNat + 704 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 704 ∗ emp) ∗ postFn sretPtr [recPtr]
      dsimp only [srRetPost, postFn]; exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left hab_bnd Entails.rfl))
    prog_alloca_split (ab 0) into [368, 336]
    refine Entails.trans (by sep_perm : _ ⊢ SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗ _) ?_
    dsimp only [SessionRecordRawOwn]; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hrec368 => ?_
    cases curr with
    | none =>
      refine Entails.trans (by sep_perm : _ ⊢ OptSessionStructureOwn m.Block (recPtr + 24#64) dqRec none ∗ _) ?_
      dsimp only [OptSessionStructureOwn]; rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun cTail => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hc_p => ?_
      prog_enter; prog_materialize (ab 0 + 368#64); intro dummy336 hdummy336; prog_steps_block
      simp only [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide, ↓reduceIte]
      prog_enter; prog_steps_block; prog_alloca_split (ab 0) into [24, 8, 336]
      have hrepackSrc : (ptsToU64 (recPtr + 24#64) dqRec vecNoneNicheWord ∗ ptsTo (recPtr + 32#64) dqRec cTail) ⊢ OptSessionStructureOwn m.Block (recPtr + 24#64) dqRec none := by
        dsimp only [OptSessionStructureOwn]; refine Entails.trans ?_ (sepExists_intro _ cTail); simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact pure_sepConj_intro_left hc_p Entails.rfl
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrepackSrc ⊢
      rw [show (18446744073709551615#64 : BitVec 64) = vecNoneNicheWord from rfl]
      refine Entails.trans (by dsimp only [optSessCost]; simp only [Nat.sub_zero]; sep_rw [hrepackSrc, sessionRecordRawOwn_repack m.Block recPtr dqRec prev none hrec368]; sep_perm)
        (sr_b3_ok vecNoneNicheWord dummy336 emp ⟨hsret48, by omega, h24Max, htotMax, hpa, hsa, rfl⟩ hab_bnd hab368_336 hallMax hdummy336 (by
          dsimp only [OptSessionStructureOwn]; refine Entails.trans ?_ (sepExists_intro _ dummy336)
          refine pure_sepConj_intro_left ⟨hab24_344, hdummy336⟩ ?_; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) hPostBupd hret)
    | some sd =>
      refine Entails.trans (by sep_perm : _ ⊢ OptSessionStructureOwn m.Block (recPtr + 24#64) dqRec (some sd) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (peek_optSessionSome m.Block (recPtr + 24#64) dqRec sd)) ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun locCap => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hloc63 => ?_
      prog_enter; prog_steps_block; simp only [ofNat64_add_one_ne_zero hloc63, Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by sep_rw [sepImp_mp (ptsToU64 (recPtr + 24#64) dqRec (BitVec.ofNat 64 locCap)) (SessionStructureOwn m.Block (recPtr + 24#64) dqRec sd)]; exact Entails.rfl) ?_
      prog_alloca_split (ab 0) into [344, 24]; prog_enter; prog_steps_block
      refine wpProgOps_call_ext_gpr1 (nArgs := 2) (xs := [ab 0, recPtr + 24#64]) rfl
        (srExt_call_ssClone (ab 0) (recPtr + 24#64) sd physAvail slotsAvail) rfl rfl (by
          dsimp only [sessionStructureCloneCostSpec, regsOfGprs]
          exact entails_pure_frame ⟨rfl, rfl, by omega, hcurrBnd sd rfl, by dsimp only [srPhysNeed, optSessCost] at hpa; omega, by dsimp only [srSlotsNeed, optSessCost] at hsa; omega⟩
            (by sep_cancel; exact Entails.rfl)) fun _ => ?_
      dsimp only [sessionStructureCloneCostSpec, regsOfGprs]
      refine Entails.trans (by sep_perm : _ ⊢ SessionStructureOwn m.Block (ab 0) .full sd ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (sessionStructureOwn_reloc_split m.Block (ab 0) (ab 0 + 24#64) sd hab24_344)) ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun w0 => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun tail336 => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hw0_ne, ht336⟩ => ?_; prog_steps_block
      refine wpProgOps_call_ext_gpr1 (nArgs := 3) (xs := [ab 0 + 368#64, ab 0 + 8#64, 336#64]) rfl (srExt_call_memcpy .full tail336) rfl rfl (by
        dsimp only [memcpyUninitSpec, regsOfGprs]
        have hraw := sessionRecordRawOwn_repack m.Block recPtr dqRec prev (some sd) hrec368; dsimp only [OptSessionStructureOwn] at hraw
        exact entails_pure_frame ⟨by rw [ht336]; rfl, hab368_336, by bv_omega⟩ (by sep_rw [hraw]; sep_cancel; exact Entails.rfl)) fun ret => ?_
      dsimp only [memcpyUninitSpec, regsOfGprs]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜ret = ab 0 + 368#64⌝ ∗ _) (pure_sepConj_elim_left fun _ => ?_); prog_term
      have hrecl368 : (ptsToU64 (ab 0) .full w0 ∗ ptsTo (ab 0 + 8#64) .full tail336 ∗ ptsToUninit (ab 0 + 344#64) 24) ⊢
          |==> (ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 336) := by
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (reclaim_u64_bytes_bupd (ab 0) w0 tail336 336 ht336 (by decide)))
          (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)))
        rw [show (8 + 336 : Nat) = 344 from rfl, ← ptsToUninit_add (addr := ab 0) (m := 344) (n := 24) (by decide),
            show (344 + 24 : Nat) = 24 + (8 + 336) from rfl, ptsToUninit_add (addr := ab 0) (m := 24) (n := 8 + 336) (by decide),
            ptsToUninit_add (addr := ab 0 + 24#64) (m := 8) (n := 336) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
      refine sr_bupd_frame (by sr_bupd_elim 3) hrecl368 (by sep_cancel; exact Entails.rfl) ?_
      exact Entails.trans (by dsimp only [optSessCost]; sep_perm)
        (sr_b3_ok w0 tail336 ((ptsToU64 (ab 0 + 24#64) .full w0 ∗ ptsTo ((ab 0 + 24#64) + 8#64) .full tail336) -∗
          SessionStructureOwn m.Block (ab 0 + 24#64) .full sd)
          ⟨hsret48, by omega, h24Max, htotMax, hpa, hsa, hw0_ne⟩ hab_bnd hab368_336 hallMax ht336 (by
            dsimp only [OptSessionStructureOwn]; rw [show (ab 0 + 24#64) + 8#64 = ab 0 + 32#64 by bv_omega]
            exact Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) (sepImp_mp _ _)) hPostBupd hret)

end LibsignalBinary.Proofs.Protocol.SessionEncode5VDec
