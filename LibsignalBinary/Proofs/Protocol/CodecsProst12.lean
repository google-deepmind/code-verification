/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst11 -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoV5ProstBytesMergeVecDecomp
import LibsignalBinary.Proofs.VarintBridge
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.CodecsProst3
import LibsignalBinary.Proofs.Protocol.CodecsProst10

/-!
# Unified `prost::encoding::bytes::merge` Contract (`Protocol.CodecsProst12`)

ProofLib V5 (`MidProg`) verification of `prost::encoding::bytes::merge::<Vec<u8>, &mut &[u8]>`
(`prostBytesMergeVecAtom`, `P038`, `248i`) via `GeneratedLean.VDec.ProtoV5ProstBytesMergeVecDecomp`,
exporting `prost_bytes_merge_vec_gen_atom_ok` over `BytesMergeBackend` and its `MallocngIface`
instantiation `prost_bytes_merge_vec_atom_ok` (`prostBytesMergeVecSpec`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsProst12

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk AbiSpec MachineRegs SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 ptsToUninit StackBelow regsOwn Reaches emp sepExists sepExists_intro
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_mono_left sepConj_mono_right
  ptsTo_uninit_of_full ptsTo_append ptsToUninit_add bupd_frame_r)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSig FnSpecAt)
open ProofLib.V4 (Val V4CallSpec CallConvId SymId AllocaId)
open ProofLib.Arm64.V4 (Arm64EnvCtx FrameChunksAbLayout AtomLiveVeneersLoaded
  atomLiveVeneersLoaded_of_noVeneers arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
  arm64V4Arch aapcs64CallConv aapcs64Sret aapcs64SretCallSig)
open ProofLib.Arm64.V4.Bridges (callConvToCallSig?_aapcs64C callConvToCallSig?_aapcs64Sret mkV4GprSpec)
open ProofLib.Core.V5 (MidFn MidProg MidBlockCtx midAllocaRes wpProgCall)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty
  abiCallOk_of_wpProgCall_gpr matchGprList mkV4SretSpec aapcs64GprVals)
open CryptoVerification.LibsignalTripleRatchet.VarintBridge (decodeVarint_eq_varintSlow)
open GeneratedLean.VDec.ProtoV5ProstBytesMergeVecDecomp (protoProstBytesMergeVec_cc
  protoProstBytesMergeVec_ccTable protoProstBytesMergeVec_hints
  protoProstBytesMergeVec_l1 protoProstBytesMergeVec_atom_ok)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
  reallocPhysCost reallocSlotsCost freePhysRefund)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustAllocSym rustNoAllocShimSym rustNoAllocShimSpec
  rawVecGrowCapGen rawVecMinNonZeroCap rawVecGrowCapGen_le_of_bounds rdlAllocSpec)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint mergeBytes)
open CryptoVerification.LibsignalTripleRatchet (varintSlow)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_alloc_in_runtime_ctx rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx
  decodeErrorFromKindSym bytesFromVecSym bytesMutReserveInnerSym bytesSharedVtableSym decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own ProstKindNonOwning
  ProstDecodeErrorInnerOwn speTagBaseWord)
open LibsignalBinary.Proofs.Protocol.AllocGrow (protoDoReserveAtom)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire SliceRefOwn VecU8HeaderOwn
  BytesValOwn DecodeVarintSlowPost prostDecodeErrorFromCallSpec bytesFromVecEmptyCallSpec
  bytesFromVecEvenCallSpec emptyBytesDropCallSpec promotableEvenDropInlineCallSpec
  decodeVarintSlowCallSpec invalidVarintKindWord)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (decodeVarintSliceAtom prostBytesMergeVecAtom
  bytesMergeStepPhys prostBytesMergeSubStack ProstBufCursorOwn ProstDecodeErr0Own
  decodeVarintSliceSpec prostBytesMergeVecSpec)
open LibsignalBinary.Proofs.Protocol.CodecsProst3 (decode_varint_slice_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsProst4 (DecodeVarintSlowOk)
open LibsignalBinary.Proofs.Protocol.CodecsProst10 (BmVecCapOwn bmVecCapOwn_to_own
  bmEvenDropStepSpec bmReserveStepSpec BytesMergeAppendOps abiCallOk_conseq_with_pre
  bmReserveStep_of_mallocng empty_vec_cap_pack_from_cleared pack_copied_vec_cap)
open LibsignalBinary.Proofs.Protocol.CodecsProst11 (drop_offset_of_decodeVarint_some
  ptsTo_append_at bmAllocStepSpec BytesMergePosPlan BytesMergeBackend prostBytesMergeVecGenSpec)

/-! ## 1. Pure Bounds & External Callee Linking -/

private theorem prostBytesMergeSubStack_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    48 ≤ prostBytesMergeSubStack m ∧ 32 + m.mallocStackNeed ≤ prostBytesMergeSubStack m ∧
    160 + m.mallocStackNeed ≤ prostBytesMergeSubStack m ∧ 112 + m.mallocStackNeed ≤ prostBytesMergeSubStack m ∧
    112 + Nat.max 64 m.reallocStackNeed ≤ prostBytesMergeSubStack m ∧
    48 + m.freeStackNeed ≤ prostBytesMergeSubStack m ∧ m.mallocStackNeed ≤ prostBytesMergeSubStack m := by
  simp only [prostBytesMergeSubStack, Nat.max_def]; split_ifs <;> omega

attribute [local irreducible] prostBytesMergeSubStack RustVecU8Own ProstDecodeErr0Own

private theorem mallocPhysCost_le_stepPhys {req maxReq : Nat} (hle : req ≤ maxReq) :
    mallocPhysCost req ≤ bytesMergeStepPhys maxReq := by
  unfold mallocPhysCost bytesMergeStepPhys; split
  · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)
  · exact Nat.le_trans (Nat.add_le_add_right (AtomSep.pageAlignUp_mono (by omega)) 16384) (Nat.le_max_right _ _)
private theorem reallocPhysCost_le_stepPhys {req maxReq : Nat} (hle : req ≤ maxReq) :
    reallocPhysCost req ≤ bytesMergeStepPhys maxReq := mallocPhysCost_le_stepPhys hle
private theorem mallocSlotsCost_le_32 (req : Nat) : mallocSlotsCost req ≤ 32 := by unfold mallocSlotsCost; split <;> omega
private theorem reallocSlotsCost_le_36 (req : Nat) : reallocSlotsCost req ≤ 36 := by unfold reallocSlotsCost mallocSlotsCost; split <;> omega
private theorem memcpy_in_rt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (bs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
  AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)) (memcpy_uninit_sym_ok dq bs hpl.runtime.sym_memcpy)

private def bmEntrySym : SymId := 11
private def bmSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr decodeVarintSliceAtom.id | 1 => pl.symAddr decodeErrorFromKindSym
  | 2 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 3 => pl.symAddr rustNoAllocShimSym | 4 => pl.symAddr rustAllocSym | 5 => pl.symAddr bytesMutReserveInnerSym
  | 6 => pl.symAddr "memcpy" | 7 => pl.symAddr bytesSharedVtableSym | 8 => pl.symAddr bytesFromVecSym
  | 9 => pl.atomAddr protoDoReserveAtom.id | 10 => pl.symAddr decodeVarintSlowSym | _ => pl.atomAddr prostBytesMergeVecAtom.id
private def bmStackOf (subStack : Nat) : SymId → Nat | 11 => 224 + subStack | _ => subStack
private def bmMidFn : MidFn := { fn := protoProstBytesMergeVec_l1, cc := 0, abPred := FrameChunksAbLayout 224 protoProstBytesMergeVec_hints.chunks }
private def bmProg : MidProg := MidProg.add MidProg.empty bmEntrySym bmMidFn

private structure BmPosKey (wt : WireType) (bs : List (BitVec 8)) where
  len : BitVec 64
  rest : List (BitVec 8)
  hwt : wt = .lengthDelimited
  hdec : decodeVarint bs = some (len, rest)
  hne : len ≠ 0#64
  hle : len.toNat ≤ rest.length

section BmEnv
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mErr : MallocngIface onExit pl}
  {wt : WireType} {vecPtr : BitVec 64} {oldCap : Nat} {bs : List (BitVec 8)}
  {heapIn : SepProp} {heapOk : Nat → SepProp} {heapErr : SepProp}

private structure BmAllocKey (B : BytesMergeBackend ctx mErr wt vecPtr oldCap bs heapIn heapOk heapErr) where
  pos : BmPosKey wt bs
  allocPtr : BitVec 64
  hallocNe : allocPtr ≠ 0#64
  hallocEven : allocPtr.getLsbD 0 = false
  hallocBd : allocPtr.toNat + pos.len.toNat ≤ 2 ^ 64

private structure BmGrowKey (B : BytesMergeBackend ctx mErr wt vecPtr oldCap bs heapIn heapOk heapErr) where
  ak : BmAllocKey B
  oldPtr : BitVec 64
  hvec16 : vecPtr.toNat + 16 ≤ 2 ^ 64
  hold63 : oldCap < 2 ^ 63
  holdNe : oldPtr ≠ 0#64
  holdBd : oldPtr.toNat + oldCap ≤ 2 ^ 64
  hlt : oldCap < ak.pos.len.toNat
  hnew63 : rawVecGrowCapGen 1 oldCap ak.pos.len.toNat < 2 ^ 63
  heapMid2 : SepProp
  hres : AbiCallOk onExit (pl.atomAddr protoDoReserveAtom.id) ctx
    (bmReserveStepSpec mErr.Block (prostBytesMergeSubStack mErr) vecPtr oldPtr oldCap ak.pos.len.toNat
      ((B.pos_plan ak.pos.hwt ak.pos.len ak.pos.rest ak.pos.hdec ak.pos.hne ak.pos.hle).heapMid1 ak.allocPtr) heapMid2)

private def bmDropHeapIn (B : BytesMergeBackend ctx mErr wt vecPtr oldCap bs heapIn heapOk heapErr) (ak : BmAllocKey B) : SepProp :=
  let plan := B.pos_plan ak.pos.hwt ak.pos.len ak.pos.rest ak.pos.hdec ak.pos.hne ak.pos.hle
  match plan.append_ops ak.allocPtr ak.hallocNe ak.hallocEven ak.hallocBd with
  | .fits _ _ => plan.heapMid1 ak.allocPtr | .grow _ _ heapMid2 _ _ => heapMid2

private theorem bmDropAbiOk (B : BytesMergeBackend ctx mErr wt vecPtr oldCap bs heapIn heapOk heapErr) (ak : BmAllocKey B) :
    let plan := B.pos_plan ak.pos.hwt ak.pos.len ak.pos.rest ak.pos.hdec ak.pos.hne ak.pos.hle
    AbiCallOk onExit plan.fnDropEven ctx (bmEvenDropStepSpec (bmDropHeapIn B ak) (heapOk ak.pos.len.toNat) mErr.Block
      (prostBytesMergeSubStack mErr) (ak.allocPtr ||| 1#64) (ak.allocPtr + ak.pos.len) ak.pos.len.toNat 0) := by
  dsimp only [bmDropHeapIn]
  cases (B.pos_plan ak.pos.hwt ak.pos.len ak.pos.rest ak.pos.hdec ak.pos.hne ak.pos.hle).append_ops
    ak.allocPtr ak.hallocNe ak.hallocEven ak.hallocBd with | fits _ h => exact h | grow _ _ _ _ h => exact h

private def bmVarintSliceV4Spec (mErr : MallocngIface onExit pl) (dataPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (paErr saErr : Nat) (sretPtr : BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 0
    (fun xs => ⌜xs = [sretPtr, dataPtr, BitVec.ofNat 64 bs.length] ∧
        (∃ hne : bs ≠ [], 11 ≤ bs.length ∨ (bs.getLast hne).getLsbD 7 = false) ∧ bs.length < 2 ^ 64 ∧
        sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧ mallocPhysCost 72 ≤ paErr ∧ mallocSlotsCost 72 ≤ saErr⌝ ∗
      ptsToUninit sretPtr 24 ∗ ptsTo dataPtr dq bs ∗ mErr.Heap paErr saErr)
    (fun _ _ => match decodeVarint bs with
      | some (val, bs') => ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full val ∗
          ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (bs.length - bs'.length)) ∗ ptsTo dataPtr dq bs ∗ mErr.Heap paErr saErr
      | none => ∃ₛ boxPtr : BitVec 64, ∃ₛ pad8 : List (BitVec 8), ⌜pad8.length = 8⌝ ∗ ptsToU64 sretPtr .full 1#64 ∗
          ptsToU64 (sretPtr + 8#64) .full boxPtr ∗ ptsTo (sretPtr + 16#64) .full pad8 ∗ ProstDecodeErr0Own mErr.Block boxPtr ∗
          ptsTo dataPtr dq bs ∗ mErr.Heap (paErr - mallocPhysCost 72) (saErr - mallocSlotsCost 72))

private def bmErrFromV4Spec (mErr : MallocngIface onExit pl) (paErr saErr : Nat) (kindPtr : BitVec 64) (kindBs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 2 1 1 (fun xs => ⌜xs = [kindPtr] ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ kindBs.length = 48 ∧
      mallocPhysCost 72 ≤ paErr ∧ mallocSlotsCost 72 ≤ saErr⌝ ∗ ptsTo kindPtr .full kindBs ∗ mErr.Heap paErr saErr)
    (fun _ rs => match rs with
      | [boxPtr] => ptsTo kindPtr .full kindBs ∗ ProstDecodeErrorInnerOwn mErr.Block boxPtr kindBs 0 [] ∗ mErr.Heap (paErr - mallocPhysCost 72) (saErr - mallocSlotsCost 72)
      | _ => ⌜False⌝)

private def bmNoAllocShimV4Spec : V4CallSpec SepProp := mkV4GprSpec 4 0 0 (fun _ => emp) (fun _ _ => emp)
private def bmEmptyDropV4Spec : V4CallSpec SepProp := mkV4GprSpec 8 3 0 (fun xs => ⌜xs = [0#64, 1#64, 0#64]⌝) (fun _ _ => emp)

private def bmAllocV4Spec (B : BytesMergeBackend ctx mErr wt vecPtr oldCap bs heapIn heapOk heapErr) (pk : BmPosKey wt bs) : V4CallSpec SepProp :=
  mkV4GprSpec 5 2 1 (fun xs => ⌜xs = [BitVec.ofNat 64 pk.len.toNat, 1#64]⌝ ∗ heapIn)
    (fun _ rs => match rs with
      | [ptr] => ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + pk.len.toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr pk.len.toNat ∗ mErr.Block ptr pk.len.toNat ∗ (B.pos_plan pk.hwt pk.len pk.rest pk.hdec pk.hne pk.hle).heapMid1 ptr
      | _ => ⌜False⌝)

private def bmMemcpyV4Spec (dqSrc : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 6 3 1
    (fun xs => match xs with
      | [dst, src, n] => ⌜n = BitVec.ofNat 64 srcBs.length ∧ srcBs.length < 2 ^ 64 ∧
          dst.toNat + srcBs.length ≤ 2 ^ 64 ∧ src.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗ ptsToUninit dst srcBs.length ∗ ptsTo src dqSrc srcBs
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with | [dst, src, _], [ret] => ⌜ret = dst⌝ ∗ ptsTo dst .full srcBs ∗ ptsTo src dqSrc srcBs | _, _ => ⌜False⌝)

private def bmFromVecEmptyV4Spec (vtEmpty vPtr bufPtr sretPtr : BitVec 64) : V4CallSpec SepProp :=
  mkV4SretSpec 7 1
    (fun sret xs => ⌜xs = [vPtr] ∧ sret = sretPtr ∧ vPtr.toNat + 24 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      VecU8HeaderOwn vPtr .full 0#64 bufPtr 0#64 ∗ ptsToUninit sretPtr 32)
    (fun _ _ => VecU8HeaderOwn vPtr .full 0#64 bufPtr 0#64 ∗ BytesValOwn sretPtr vtEmpty 1#64 0#64 0#64)

private def bmFromVecEvenV4Spec (B : BytesMergeBackend ctx mErr wt vecPtr oldCap bs heapIn heapOk heapErr)
    (pk : BmPosKey wt bs) (vPtr bufPtr sretPtr : BitVec 64) : V4CallSpec SepProp :=
  mkV4SretSpec 7 1
    (fun sret xs => ⌜xs = [vPtr] ∧ sret = sretPtr ∧ pk.len ≠ 0#64 ∧ bufPtr.getLsbD 0 = false ∧
        vPtr.toNat + 24 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ VecU8HeaderOwn vPtr .full pk.len bufPtr pk.len ∗ ptsToUninit sretPtr 32)
    (fun _ _ => VecU8HeaderOwn vPtr .full pk.len bufPtr pk.len ∗
      BytesValOwn sretPtr (B.pos_plan pk.hwt pk.len pk.rest pk.hdec pk.hne pk.hle).vtEven bufPtr pk.len (bufPtr ||| 1#64))

private def bmReserveV4Spec (B : BytesMergeBackend ctx mErr wt vecPtr oldCap bs heapIn heapOk heapErr) (gk : BmGrowKey B) : V4CallSpec SepProp :=
  mkV4GprSpec 9 5 0
    (fun xs => ⌜xs = [vecPtr, 0#64, BitVec.ofNat 64 gk.ak.pos.len.toNat, 1#64, 1#64]⌝ ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (vecPtr + 8#64) .full gk.oldPtr ∗
      (if oldCap = 0 then emp else ptsToUninit gk.oldPtr oldCap ∗ mErr.Block gk.oldPtr oldCap) ∗
      (B.pos_plan gk.ak.pos.hwt gk.ak.pos.len gk.ak.pos.rest gk.ak.pos.hdec gk.ak.pos.hne gk.ak.pos.hle).heapMid1 gk.ak.allocPtr)
    (fun _ _ => let newCap := rawVecGrowCapGen 1 oldCap gk.ak.pos.len.toNat
      ∃ₛ newPtr : BitVec 64, ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (vecPtr + 8#64) .full newPtr ∗
        ptsToUninit newPtr newCap ∗ mErr.Block newPtr newCap ∗ gk.heapMid2)

private def bmVarintSlowV4Spec (mErr : MallocngIface onExit pl) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (paErr saErr : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 10 1 2
    (fun xs => ⌜xs = [bufPtrPtr] ∧ bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
        dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64 ∧ mallocPhysCost 72 ≤ paErr ∧ mallocSlotsCost 72 ≤ saErr⌝ ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ SliceRefOwn slicePtr dataPtr bs.length ∗ ptsTo dataPtr dq bs ∗ mErr.Heap paErr saErr)
    (fun _ rs => match rs with
      | [r0, r1] => match varintSlow bs with
        | some (val, k) => ⌜r0 = 0#64 ∧ r1 = val⌝ ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
            SliceRefOwn slicePtr (dataPtr + BitVec.ofNat 64 k) (bs.length - k) ∗
            ptsTo dataPtr dq bs ∗ ⌜mallocPhysCost 72 ≤ paErr ∧ mallocSlotsCost 72 ≤ saErr⌝ ∗ mErr.Heap paErr saErr
        | none => ptsToU64 bufPtrPtr .full slicePtr ∗ SliceRefOwn slicePtr (dataPtr + BitVec.ofNat 64 (min 10 bs.length)) (bs.length - min 10 bs.length) ∗
            ptsTo dataPtr dq bs ∗ sepExists fun padBs : List (BitVec 8) => ⌜r0 = 1#64 ∧ padBs.length = 40⌝ ∗
              ProstDecodeErrorInnerOwn mErr.Block r1 (leBytes64 invalidVarintKindWord ++ padBs) 0 [] ∗
              mErr.Heap (paErr - mallocPhysCost 72) (saErr - mallocSlotsCost 72)
      | _ => ⌜False⌝)

private def bmEvenDropV4Spec (B : BytesMergeBackend ctx mErr wt vecPtr oldCap bs heapIn heapOk heapErr) (ak : BmAllocKey B) : V4CallSpec SepProp :=
  mkV4GprSpec 8 3 0 (fun xs => ⌜xs = [ak.allocPtr ||| 1#64, ak.allocPtr + ak.pos.len, 0#64] ∧ ak.pos.len.toNat < 2 ^ 63⌝ ∗
    ptsToUninit ak.allocPtr ak.pos.len.toNat ∗ mErr.Block ak.allocPtr ak.pos.len.toNat ∗ bmDropHeapIn B ak) (fun _ _ => heapOk ak.pos.len.toNat)

private def bmExt (B : BytesMergeBackend ctx mErr wt vecPtr oldCap bs heapIn heapOk heapErr)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (vtEmpty fnDropEmpty : BitVec 64) : Arm64EnvCtx where
  symAddr := bmSymAddr pl
  callConvs := protoProstBytesMergeVec_ccTable
  calls := fun s cId sp => match s, cId with
    | 0, 1 => ∃ sretPtr, sp = bmVarintSliceV4Spec mErr dataPtr dq bs B.paErr B.saErr sretPtr
    | 1, 2 => ∃ kPtr kBs, sp = bmErrFromV4Spec mErr B.paErr B.saErr kPtr kBs
    | 3, 4 => sp = bmNoAllocShimV4Spec
    | 4, 5 => ∃ pk, sp = bmAllocV4Spec B pk
    | 6, 6 => ∃ dqSrc srcBs, sp = bmMemcpyV4Spec dqSrc srcBs
    | 8, 7 => (∃ vP bP sP, sp = bmFromVecEmptyV4Spec vtEmpty vP bP sP) ∨ (∃ pk vP bP sP, sp = bmFromVecEvenV4Spec B pk vP bP sP)
    | 9, 9 => ∃ gk, sp = bmReserveV4Spec B gk
    | 10, 10 => sp = bmVarintSlowV4Spec mErr bufPtrPtr slicePtr dataPtr dq bs B.paErr B.saErr
    | _, _ => False
  callsInd := fun tgt ccId spec => (tgt = fnDropEmpty ∧ ccId = 8 ∧ spec = bmEmptyDropV4Spec) ∨
    (∃ ak : BmAllocKey B, tgt = (B.pos_plan ak.pos.hwt ak.pos.len ak.pos.rest ak.pos.hdec ak.pos.hne ak.pos.hle).fnDropEven ∧
      ccId = 8 ∧ spec = bmEvenDropV4Spec B ak)

private theorem bmExt_sound (B : BytesMergeBackend ctx mErr wt vecPtr oldCap bs heapIn heapOk heapErr)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (vtEmpty fnDropEmpty : BitVec 64)
    (hfrom_empty : ∀ vPtr bufPtr sretPtr dq', AbiCallOk onExit (pl.symAddr bytesFromVecSym) ctx (bytesFromVecEmptyCallSpec vtEmpty 48 vPtr bufPtr sretPtr dq'))
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hslow : DecodeVarintSlowOk onExit pl ctx mErr) :
    Arm64ExtSound onExit ctx (bmExt B bufPtrPtr slicePtr dataPtr dq vtEmpty fnDropEmpty) (bmStackOf (prostBytesMergeSubStack mErr)) .sysv := by
  have hb := prostBytesMergeSubStack_bounds mErr
  have toC : ∀ {s cId c sig nA nR} {abi : AbiSpec} {pre : List (BitVec 64) → SepProp} {post : List (BitVec 64) → List (BitVec 64) → SepProp},
      protoProstBytesMergeVec_ccTable.lookup cId = some c → ProofLib.Arm64.V4.callConvToCallSig? c (bmStackOf (prostBytesMergeSubStack mErr) s) .sysv = some sig →
      protoProstBytesMergeVec_ccTable.lookup cId = some (aapcs64CallConv nA nR 0 0 false) → nA ≤ 8 → nR ≤ 8 →
      abi.stackNeed ≤ bmStackOf (prostBytesMergeSubStack mErr) s → (∀ rb, pre (aapcs64GprVals nA rb) ⊢ abi.pre rb) →
      (∀ rb rb', abi.post rb rb' ⊢ post (aapcs64GprVals nA rb) (aapcs64GprVals nR rb')) → AbiCallOk onExit (bmSymAddr pl s) ctx abi →
      ctx ⊢ FnSpecAt onExit (bmSymAddr pl s) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig (mkV4GprSpec cId nA nR pre post)) := by
    intro s cId c sig nA nR abi pre post hcc hsig hccEq hnA hnR hstk hPre hPost hOk
    have hc : c = aapcs64CallConv nA nR 0 0 false := (Option.some.inj (hccEq.symm.trans hcc)).symm; subst hc
    have hs : sig = CallSig.c nA nR (bmStackOf (prostBytesMergeSubStack mErr) s) .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_aapcs64C nA nR _ .sysv hnA hnR))
    subst hs; exact FnSpecAt.ofAbiCallOk hstk hPre hPost hOk
  have toS : ∀ {s cId c sig} {abi : AbiSpec} {pre : BitVec 64 → List (BitVec 64) → SepProp} {post : BitVec 64 → List (BitVec 64) → SepProp},
      protoProstBytesMergeVec_ccTable.lookup cId = some c → ProofLib.Arm64.V4.callConvToCallSig? c (bmStackOf (prostBytesMergeSubStack mErr) s) .sysv = some sig →
      protoProstBytesMergeVec_ccTable.lookup cId = some (aapcs64Sret 1) → abi.stackNeed ≤ bmStackOf (prostBytesMergeSubStack mErr) s →
      (∀ rb, pre rb.x8 (aapcs64GprVals 1 rb) ⊢ abi.pre rb) → (∀ rb rb', abi.post rb rb' ⊢ post rb.x8 (aapcs64GprVals 1 rb)) →
      AbiCallOk onExit (bmSymAddr pl s) ctx abi → ctx ⊢ FnSpecAt onExit (bmSymAddr pl s) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig (mkV4SretSpec cId 1 pre post)) := by
    intro s cId c sig abi pre post hcc hsig hccEq hstk hPre hPost hOk
    have hc : c = aapcs64Sret 1 := (Option.some.inj (hccEq.symm.trans hcc)).symm; subst hc
    have hs : sig = aapcs64SretCallSig 1 (bmStackOf (prostBytesMergeSubStack mErr) s) .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_aapcs64Sret 1 _ .sysv (by omega)))
    subst hs; exact FnSpecAt.ofAbiCallOk_sret hstk hPre hPost hOk
  intro s cId c sig sp hcall hcc hsig
  match s, cId, sp, hcall with
  | 0, 1, _, ⟨sretPtr, rfl⟩ => exact toC hcc hsig rfl (by omega) (by omega) (by dsimp only [decodeVarintSliceSpec]; change _ ≤ prostBytesMergeSubStack mErr; omega)
                                 (fun rb => by simp only [aapcs64GprVals, decodeVarintSliceSpec]; apply pure_sepConj_elim_left; rintro ⟨hxs, h1, h2, h3, h4, h5, h6⟩
                                               injection hxs with hx0 hxs; injection hxs with hx1 hxs; injection hxs with hx2 _; exact pure_sepConj_intro_left ⟨hx0, hx1, hx2, h1, h2, h3, h4, h5, h6⟩ Entails.rfl)
                                 (fun _ _ => by dsimp only [decodeVarintSliceSpec]; exact Entails.rfl) (decode_varint_slice_atom_ok mErr sretPtr dataPtr dq bs B.paErr B.saErr hpl hcodecs B.hwireErr)
  | 1, 2, _, ⟨kPtr, kBs, rfl⟩ => exact toC hcc hsig rfl (by omega) (by omega) (by dsimp only [prostDecodeErrorFromCallSpec]; change _ ≤ prostBytesMergeSubStack mErr; omega)
                                   (fun rb => by simp only [aapcs64GprVals, prostDecodeErrorFromCallSpec]; apply pure_sepConj_elim_left; rintro ⟨hxs, h1, h2, h3, h4⟩
                                                 injection hxs with hx0 _; exact pure_sepConj_intro_left ⟨hx0, h1, h2, h3, h4⟩ Entails.rfl)
                                   (fun _ _ => by simp only [aapcs64GprVals, prostDecodeErrorFromCallSpec]; exact Entails.rfl) (B.hwireErr.prost_err_from_ok kPtr .full kBs B.paErr B.saErr)
  | 3, 4, _, rfl => exact toC hcc hsig rfl (by omega) (by omega) (by change 0 ≤ prostBytesMergeSubStack mErr; omega) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt)
  | 4, 5, _, ⟨pk, rfl⟩ => exact toC hcc hsig rfl (by omega) (by omega) (Nat.le_refl _)
                            (fun rb => by simp only [aapcs64GprVals, bmAllocStepSpec]; apply pure_sepConj_elim_left; intro hxs; injection hxs with hx0 hxs; injection hxs with hx1 _; exact pure_sepConj_intro_left ⟨hx0, hx1⟩ Entails.rfl)
                            (fun _ _ => by simp only [aapcs64GprVals, bmAllocStepSpec]; exact Entails.rfl) (B.pos_plan pk.hwt pk.len pk.rest pk.hdec pk.hne pk.hle).halloc_step
  | 6, 6, _, ⟨dqSrc, srcBs, rfl⟩ => exact toC hcc hsig rfl (by omega) (by omega) (by change 0 ≤ prostBytesMergeSubStack mErr; omega)
                                      (fun rb => by simp only [aapcs64GprVals, memcpyUninitSpec]; apply pure_sepConj_elim_left; rintro ⟨hx2, hlt, h0, h1⟩
                                                    rw [← show srcBs.length = rb.x2.toNat by rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]]; exact pure_sepConj_intro_left ⟨rfl, h0, h1⟩ Entails.rfl)
                                      (fun _ _ => by simp only [aapcs64GprVals, memcpyUninitSpec]; sep_perm) (memcpy_in_rt dqSrc srcBs hpl hrt)
  | 8, 7, _, Or.inl ⟨vP, bP, sP, rfl⟩ => exact toS hcc hsig rfl (by change 48 ≤ prostBytesMergeSubStack mErr; omega)
                                           (fun rb => by simp only [aapcs64GprVals, bytesFromVecEmptyCallSpec]; apply pure_sepConj_elim_left; rintro ⟨hxs, hx8, hv, hs⟩; injection hxs with hx0 _; exact pure_sepConj_intro_left ⟨hx0, hx8, hv, hs⟩ Entails.rfl)
                                           (fun _ _ => by dsimp only [bytesFromVecEmptyCallSpec]; exact Entails.rfl) (hfrom_empty vP bP sP .full)
  | 8, 7, _, Or.inr ⟨pk, vP, bP, sP, rfl⟩ => exact toS hcc hsig rfl (by change 48 ≤ prostBytesMergeSubStack mErr; omega)
                                               (fun rb => by simp only [aapcs64GprVals, bytesFromVecEvenCallSpec]; apply pure_sepConj_elim_left; rintro ⟨hxs, hx8, h1, h2, h3, h4⟩; injection hxs with hx0 _; exact pure_sepConj_intro_left ⟨hx0, hx8, h1, h2, h3, h4⟩ Entails.rfl)
                                               (fun _ _ => by dsimp only [bytesFromVecEvenCallSpec]; exact Entails.rfl) ((B.pos_plan pk.hwt pk.len pk.rest pk.hdec pk.hne pk.hle).hfrom_even vP bP sP pk.len .full)
  | 9, 9, _, ⟨gk, rfl⟩ => exact toC hcc hsig rfl (by omega) (by omega) (Nat.le_refl _)
                            (fun rb => by simp only [aapcs64GprVals, bmReserveStepSpec]; apply pure_sepConj_elim_left; intro hxs; injection hxs with hx0 hxs; injection hxs with hx1 hxs
                                          injection hxs with hx2 hxs; injection hxs with hx3 hxs; injection hxs with hx4 _; exact pure_sepConj_intro_left ⟨hx0, hx1, hx2, hx3, hx4⟩ Entails.rfl)
                            (fun _ _ => by dsimp only [bmReserveStepSpec]; exact Entails.rfl) gk.hres
  | 10, 10, _, rfl => exact toC hcc hsig rfl (by omega) (by omega) (by dsimp only [decodeVarintSlowCallSpec]; change _ ≤ prostBytesMergeSubStack mErr; omega)
                        (fun rb => by simp only [aapcs64GprVals, decodeVarintSlowCallSpec]; apply pure_sepConj_elim_left; rintro ⟨hxs, _, _, h3, h4, hpa, hsa⟩; injection hxs with hx0 _
                                      exact pure_sepConj_intro_left ⟨hx0, h4, h3⟩ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl)))))
                        (fun _ _ => by simp only [aapcs64GprVals, decodeVarintSlowCallSpec, DecodeVarintSlowPost]; exact Entails.rfl) (hslow bufPtrPtr slicePtr dataPtr .full dq bs B.paErr B.saErr)

private theorem bmProg_linked (B : BytesMergeBackend ctx mErr wt vecPtr oldCap bs heapIn heapOk heapErr)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (vtEmpty fnDropEmpty : BitVec 64)
    (hfrom_empty : ∀ vPtr bufPtr sretPtr dq', AbiCallOk onExit (pl.symAddr bytesFromVecSym) ctx (bytesFromVecEmptyCallSpec vtEmpty 48 vPtr bufPtr sretPtr dq'))
    (hdrop_empty : ∀ dataVal sPtr len, AbiCallOk onExit fnDropEmpty ctx (emptyBytesDropCallSpec 48 dataVal sPtr len))
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hslow : DecodeVarintSlowOk onExit pl ctx mErr) :
    Arm64ProgLinked onExit ctx bmProg (bmExt B bufPtrPtr slicePtr dataPtr dq vtEmpty fnDropEmpty) (bmStackOf (prostBytesMergeSubStack mErr)) .sysv := by
  have hb := prostBytesMergeSubStack_bounds mErr
  have hcode : ctx ⊢ CodeAtomLoaded prostBytesMergeVecAtom pl := Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)
  have hven : ctx ⊢ AtomLiveVeneersLoaded prostBytesMergeVecAtom protoProstBytesMergeVec_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomLiveVeneersLoaded_of_noVeneers (hpl.no_veneers prostBytesMergeVecAtom.id))
  refine (arm64ProgLinked_empty (bmExt_sound B bufPtrPtr slicePtr dataPtr dq vtEmpty fnDropEmpty hfrom_empty hpl hcodecs hrt hslow)).add
    (sym := bmEntrySym) (mf := bmMidFn) (cc := protoProstBytesMergeVec_cc) rfl ?_
  intro envCtx hSym hInd hCc hEnvCalls; dsimp only [bmExt] at hSym hInd hCc hEnvCalls
  refine arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit prostBytesMergeVecAtom pl ctx
    protoProstBytesMergeVec_ccTable protoProstBytesMergeVec_cc protoProstBytesMergeVec_hints protoProstBytesMergeVec_l1 envCtx
    (prostBytesMergeSubStack mErr) (fun _ => prostBytesMergeSubStack mErr) rfl (fun _ h => h) (by decide +kernel) hcode hven
    protoProstBytesMergeVec_atom_ok (fun _ _ => Nat.le_refl _) ?_ (hSyms := ?_) (hIndCalls := ?_)
  · intro desc calleeCc sig spec hmem hcc hsig hcall
    simp only [protoProstBytesMergeVec_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only at hcc hsig hcall ⊢; refine ⟨rfl, ?_⟩
              simp only [LinkPlacement.resolveTarget_atom_zero, LinkPlacement.resolveTarget_sym_zero]
              have h := (fun hs => hEnvCalls _ _ calleeCc sig spec hcc hs hcall); exact h hsig
  · intro desc calleeCc targetPc spec hmem hcc hci
    simp only [protoProstBytesMergeVec_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem; rw [hInd] at hci
    have hccEq : calleeCc = aapcs64CallConv 3 0 0 0 false := by
      have : protoProstBytesMergeVec_ccTable.lookup 8 = some (aapcs64CallConv 3 0 0 0 false) := rfl; exact (Option.some.inj (this.symm.trans hcc)).symm
    subst hccEq
    refine ⟨prostBytesMergeSubStack mErr, CallSig.c 3 0 (prostBytesMergeSubStack mErr) .sysv, Nat.le_refl _, callConvToCallSig?_aapcs64C 3 0 _ .sysv (by omega) (by omega), ?_⟩
    rcases hci with ⟨rfl, _, rfl⟩ | ⟨ak, rfl, _, rfl⟩
    · exact FnSpecAt.ofAbiCallOk (ccId := 8) (nArgs := 3) (nRets := 0) (by dsimp [emptyBytesDropCallSpec]; omega)
        (fun rb => by simp only [aapcs64GprVals, emptyBytesDropCallSpec]; refine AtomSep.pure_elim fun hxs => ?_
                      injection hxs with hx0 hxs; injection hxs with hx1 hxs; injection hxs with hx2 _; exact AtomSep.pure_intro ⟨hx0, hx1, hx2⟩)
        (fun _ _ => Entails.rfl) (hdrop_empty 0#64 1#64 0#64)
    · exact FnSpecAt.ofAbiCallOk (ccId := 8) (nArgs := 3) (nRets := 0) (Nat.le_refl _)
        (fun rb => by simp only [aapcs64GprVals, bmEvenDropStepSpec]; apply pure_sepConj_elim_left; rintro ⟨hxs, hlen63⟩
                      injection hxs with hx0 hxs; injection hxs with hx1 hxs; injection hxs with hx2 _
                      have hraw : (ak.allocPtr ||| 1#64) &&& 0xfffffffffffffffe#64 = ak.allocPtr := by have := ak.hallocEven; bv_solve
                      have hbit0 : (ak.allocPtr ||| 1#64).getLsbD 0 = true := by bv_solve
                      have hlen_pos : 1 ≤ ak.pos.len.toNat := by by_contra h0; apply ak.pos.hne; apply BitVec.eq_of_toNat_eq; change ak.pos.len.toNat = 0; omega
                      rw [hraw, Nat.add_zero]
                      exact pure_sepConj_intro_left ⟨hx0, hx1, hx2, hbit0, by simp [BitVec.ofNat_toNat], ak.hallocNe, hlen_pos, hlen63, ak.hallocBd⟩ Entails.rfl)
        (fun _ _ => Entails.rfl) (bmDropAbiOk B ak)
  · intro desc hmem; simp only [protoProstBytesMergeVec_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem; rw [hSym]; simp [bmSymAddr, bytesSharedVtableSym]

end BmEnv

/-! ## 2. Pure & Spatial Block Helpers -/

private theorem wmask_ff_eq_two_iff {x0 : BitVec 64} {wt : WireType} (h : x0.truncate 8 = BitVec.ofNat 8 wt.toNat) :
    (x0.truncate 32 &&& 255#32) = 2#32 ↔ wt = .lengthDelimited := by cases wt <;> simp [WireType.toNat] at h ⊢ <;> bv_solve
private theorem mergeBytes_of_wt_ne {wt : WireType} (bs : List (BitVec 8)) (hne : wt ≠ .lengthDelimited) : mergeBytes wt bs = none := by unfold mergeBytes; simp [hne]
private theorem mergeBytes_of_decode_none {bs : List (BitVec 8)} (h : decodeVarint bs = none) : mergeBytes .lengthDelimited bs = none := by unfold mergeBytes; simp [h]
private theorem mergeBytes_of_decode_lt {bs rest : List (BitVec 8)} {len : BitVec 64} (hdec : decodeVarint bs = some (len, rest)) (hlt : rest.length < len.toNat) : mergeBytes .lengthDelimited bs = none := by unfold mergeBytes; simp [hdec, hlt]
private theorem mergeBytes_of_decode_le {bs rest : List (BitVec 8)} {len : BitVec 64} (hdec : decodeVarint bs = some (len, rest)) (hle : len.toNat ≤ rest.length) : mergeBytes .lengthDelimited bs = some (rest.take len.toNat, rest.drop len.toNat) := by unfold mergeBytes; simp [hdec, Nat.not_lt.mpr hle]
private theorem decodeVarint_none_of_varintSlow_none {bs : List (BitVec 8)} (h : varintSlow bs = none) : decodeVarint bs = none := by
  rw [decodeVarint_eq_varintSlow] at h; cases hdec : decodeVarint bs with | none => rfl | some _ => rw [hdec] at h; simp at h
private theorem decodeVarint_1byte_ok {b0 : BitVec 8} (rest : List (BitVec 8)) (hb7 : b0.getLsbD 7 = false) :
    decodeVarint (b0 :: rest) = some (b0.signExtend 64, rest) := by
  unfold decodeVarint CryptoVerification.LibsignalProtoCodec.decodeVarintAux
  have hlt : ¬(127 < b0.toNat) := by bv_solve
  have hsext : b0.signExtend 64 = BitVec.setWidth 64 b0 &&& 127#64 := by bv_solve
  simp [hlt, hsext]
private theorem prostKindNonOwning_of_word {w : BitVec 64} {k : Nat} (padBs : List (BitVec 8))
    (hpad : padBs.length = 40) (hk : k < 11) (hw : w = speTagBaseWord + BitVec.ofNat 64 k) : ProstKindNonOwning (leBytes64 w ++ padBs) :=
  ⟨by simp [leBytes64, hpad], k, hk, by rw [List.take_left' (by simp [leBytes64]), hw]⟩
private theorem prostDecodeErr0Own_of_inner (block : BitVec 64 → Nat → SepProp) (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) (hk : ProstKindNonOwning kindBytes) :
    ProstDecodeErrorInnerOwn block boxPtr kindBytes 0 [] ⊢ ProstDecodeErr0Own block boxPtr := by
  unfold ProstDecodeErr0Own
  exact Entails.trans (pure_sepConj_intro_left hk Entails.rfl) (sepExists_intro (fun kb => ⌜ProstKindNonOwning kb⌝ ∗ ProstDecodeErrorInnerOwn block boxPtr kb 0 []) kindBytes)
private theorem slice16_to_uninit (addr a b : BitVec 64) : (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) ⊢ AtomSep.bupd (ptsToUninit addr 16) := by
  have h := ptsTo_append_at addr (leBytes64 a) (leBytes64 b) (by simp [leBytes64]); rw [show (leBytes64 a).length = 8 by simp [leBytes64]] at h
  dsimp only [ptsToU64]; rw [h]; simpa [leBytes64] using ptsTo_uninit_of_full addr (leBytes64 a ++ leBytes64 b)
private theorem ptsTo_peel_head (addr : BitVec 64) (dq : Dfrac) (b : BitVec 8) (rest : List (BitVec 8)) (hbd : addr.toNat + (b :: rest).length ≤ 2 ^ 64) :
    ptsTo addr dq (b :: rest) = (ptsTo addr dq [b] ∗ ptsTo (addr + 1#64) dq rest) := by
  simpa using ptsTo_append (addr := addr) (dq := dq) (bs1 := [b]) (bs2 := rest) (by simp at hbd ⊢; omega)
private theorem ptsTo_split_last (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (hne : bs ≠ []) (hbd : addr.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo addr dq bs = (ptsTo addr dq bs.dropLast ∗ ptsTo (addr + BitVec.ofNat 64 (bs.length - 1)) dq [bs.getLast hne]) := by
  conv_lhs => rw [← List.dropLast_append_getLast hne]
  simpa [List.length_dropLast] using ptsTo_append (addr := addr) (dq := dq) (bs1 := bs.dropLast) (bs2 := [bs.getLast hne]) (by simp [List.length_dropLast]; omega)
private theorem bm_restPtr_bd {dataPtr : BitVec 64} {n r : Nat} (hr : r ≤ n) (hn : n < 2 ^ 64) (hbd : dataPtr.toNat + n ≤ 2 ^ 64) :
    (dataPtr + BitVec.ofNat 64 (n - r)).toNat + r ≤ 2 ^ 64 := by
  by_cases hr0 : r = 0
  · have := (dataPtr + BitVec.ofNat 64 (n - r)).isLt; omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n - r < 2 ^ 64), Nat.mod_eq_of_lt (by omega : dataPtr.toNat + (n - r) < 2 ^ 64)]; omega
private theorem and_msb_eq_zero_of_lt63 {x : BitVec 64} (h : x.toNat < 2 ^ 63) : (x &&& 9223372036854775808#64) = 0#64 := by bv_solve
private theorem getLsbD7_false_of_sext64 {b : BitVec 8} (h : ¬((b.signExtend 64 &&& 9223372036854775808#64) != 0#64) = true) : b.getLsbD 7 = false := by bv_solve
private theorem getLsbD7_false_of_sext32 {b : BitVec 8} (h : ¬(((b.signExtend 32).zeroExtend 64 &&& 2147483648#64) != 0#64) = true) : b.getLsbD 7 = false := by bv_solve
private theorem ule_and_sub_ne_zero_iff {a b : BitVec 64} : (a.ule b && !(b - a == 0#64)) = true ↔ a.toNat < b.toNat := by
  have h : (a.ule b && !(b - a == 0#64)) = true ↔ a < b := by bv_solve
  rw [h, BitVec.lt_def]
private theorem evalOvfPred_addU_zero (x : BitVec 64) : ProofLib.V4.evalOvfPred .addU .w64 0#64 x = false := by simp [ProofLib.V4.evalOvfPred]; exact x.isLt
private theorem add_len_add_neg1 (base : BitVec 64) {n : Nat} (hn : 1 ≤ n) (hlt : n < 2 ^ 64) :
    base + BitVec.ofNat 64 n + (-1#64) = base + BitVec.ofNat 64 (n - 1) := by
  have h1 : BitVec.ofNat 64 n = BitVec.ofNat 64 (n - 1) + 1#64 := by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [h1, BitVec.add_assoc, BitVec.add_assoc]; simp
private theorem sep_bupd_pull {Pre P Q R G : SepProp} [AtomSep.IPM.ElimBupd G] (h : P ⊢ |==> Q) (hPerm : Pre ⊢ P ∗ R) (hCont : Q ∗ R ⊢ G) : Pre ⊢ G :=
  Entails.trans (Entails.trans hPerm (Entails.trans (sepConj_mono_left _ h) (bupd_frame_r _ _)))
    (Entails.trans (AtomSep.bupd_mono hCont) (@AtomSep.IPM.ElimBupd.elim_bupd _ _ G _))

private theorem bm_vec_clear_bupd (block : BitVec 64 → Nat → SepProp) (oldPtr : BitVec 64) (oldBs : List (BitVec 8))
    (oldCap : Nat) (holdLe : oldBs.length ≤ oldCap) (holdBd : oldPtr.toNat + oldCap ≤ 2 ^ 64) :
    (if oldCap = 0 then emp else ptsTo oldPtr .full oldBs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 oldBs.length) (oldCap - oldBs.length) ∗ block oldPtr oldCap) ⊢
    |==> (if oldCap = 0 then emp else ptsToUninit oldPtr oldCap ∗ block oldPtr oldCap) := by
  split
  · exact AtomSep.bupd_intro _
  · have hcomb : (ptsToUninit oldPtr oldBs.length ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 oldBs.length) (oldCap - oldBs.length)) = ptsToUninit oldPtr oldCap := by
      simpa [Nat.add_sub_cancel' holdLe] using (ptsToUninit_add (addr := oldPtr) (m := oldBs.length) (n := oldCap - oldBs.length) (by omega)).symm
    exact Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full oldPtr oldBs)) (Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono (by rw [← hcomb]; sep_perm)))

private theorem bmVecCapOwn_elim {block : BitVec 64 → Nat → SepProp} {vecPtr : BitVec 64} {oldCap : Nat} {oldBs : List (BitVec 8)} {R G : SepProp}
    (h : ∀ oldPtr : BitVec 64, vecPtr.toNat + 24 ≤ 2 ^ 64 → oldBs.length ≤ oldCap → oldCap < 2 ^ 63 → oldPtr ≠ 0#64 → oldPtr.toNat + oldCap ≤ 2 ^ 64 →
      (ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗ ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 oldBs.length) ∗
        (if oldCap = 0 then emp else ptsTo oldPtr .full oldBs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 oldBs.length) (oldCap - oldBs.length) ∗ block oldPtr oldCap) ∗ R) ⊢ G) :
    (BmVecCapOwn block vecPtr .full oldCap oldBs ∗ R) ⊢ G := by
  unfold BmVecCapOwn; simp only [↓reduceIte]; rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun oldPtr => ?_; rw [AtomSep.sepConj_assoc]
  exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ => Entails.trans (by sep_perm) (h oldPtr h1 h2 h3 h4 h5)

private theorem bm_vecHdr_pack (p a b c : BitVec 64) :
    (ptsTo (p + 88#64) .full (leBytes64 a) ∗ ptsTo (p + 96#64) .full (leBytes64 b) ∗ ptsTo (p + 104#64) .full (leBytes64 c)) ⊢ VecU8HeaderOwn (p + 88#64) .full a b c := by
  unfold VecU8HeaderOwn ptsToU64; rw [show (p + 88#64) + 8#64 = p + 96#64 by bv_solve, show (p + 88#64) + 16#64 = p + 104#64 by bv_solve]; exact Entails.rfl

private theorem bm_fromVec_unpack (p a b c vt dp l dt : BitVec 64) :
    (VecU8HeaderOwn (p + 88#64) .full a b c ∗ BytesValOwn (p + 112#64) vt dp l dt) ⊢
    (ptsToU64 (p + 88#64) .full a ∗ ptsToU64 (p + 96#64) .full b ∗ ptsToU64 (p + 104#64) .full c ∗
      ptsToU64 (p + 112#64) .full vt ∗ ptsToU64 (p + 120#64) .full dp ∗ ptsToU64 (p + 128#64) .full l ∗ ptsToU64 (p + 136#64) .full dt) := by
  unfold VecU8HeaderOwn BytesValOwn
  rw [show (p + 88#64) + 8#64 = p + 96#64 by bv_solve, show (p + 88#64) + 16#64 = p + 104#64 by bv_solve,
    show (p + 112#64) + 8#64 = p + 120#64 by bv_solve, show (p + 112#64) + 16#64 = p + 128#64 by bv_solve, show (p + 112#64) + 24#64 = p + 136#64 by bv_solve]; sep_perm

private theorem bm_alloca_rejoin_pos (p : BitVec 64) (_hp : p.toNat + 160 ≤ 2 ^ 64) (a56 a64 a72 a80 a88 a96 a104 a112 a120 a128 a136 a144 : BitVec 64) :
    (ptsToUninit p 56 ∗ ptsTo (p + 56#64) .full (leBytes64 a56) ∗ ptsTo (p + 64#64) .full (leBytes64 a64) ∗
      ptsTo (p + 72#64) .full (leBytes64 a72) ∗ ptsTo (p + 80#64) .full (leBytes64 a80) ∗ ptsToU64 (p + 88#64) .full a88 ∗
      ptsToU64 (p + 96#64) .full a96 ∗ ptsToU64 (p + 104#64) .full a104 ∗ ptsToU64 (p + 112#64) .full a112 ∗
      ptsToU64 (p + 120#64) .full a120 ∗ ptsToU64 (p + 128#64) .full a128 ∗ ptsToU64 (p + 136#64) .full a136 ∗
      ptsTo (p + 144#64) .full (leBytes64 a144) ∗ ptsToUninit (p + 152#64) 8) ⊢ |==> ptsToUninit p 160 := by
  have step : ∀ {R : SepProp} (m : Nat) (v : BitVec 64), m + 8 ≤ 160 → (ptsToUninit p (m + 8) ∗ R ⊢ |==> ptsToUninit p 160) →
      (ptsToUninit p m ∗ ptsTo (p + BitVec.ofNat 64 m) .full (leBytes64 v) ∗ R ⊢ |==> ptsToUninit p 160) := fun m v hm hcont => by
    have hu : (ptsToUninit p m ∗ ptsTo (p + BitVec.ofNat 64 m) .full (leBytes64 v)) ⊢ |==> ptsToUninit p (m + 8) :=
      Entails.trans (sepConj_mono_right _ (AtomSep.ptsToU64_to_uninit _ v))
        (Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono (by rw [ptsToUninit_add (addr := p) (m := m) (n := 8) (by omega)]; exact Entails.rfl)))
    exact Entails.trans (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hu) (bupd_frame_r _ _)))
      (Entails.trans (AtomSep.bupd_mono hcont) (by rw [AtomSep.bupd_trans]; exact Entails.rfl))
  dsimp only [ptsToU64]
  refine step 56 a56 (by omega) (step 64 a64 (by omega) (step 72 a72 (by omega) (step 80 a80 (by omega) (step 88 a88 (by omega) (step 96 a96 (by omega)
    (step 104 a104 (by omega) (step 112 a112 (by omega) (step 120 a120 (by omega) (step 128 a128 (by omega) (step 136 a136 (by omega) (step 144 a144 (by omega) ?_)))))))))))
  exact Entails.trans (by rw [show (160 : Nat) = 152 + 8 from rfl, ptsToUninit_add (addr := p) (m := 152) (n := 8) (by omega)]; sep_perm) (AtomSep.bupd_intro _)

private theorem bm_alloca_rejoin_24 (base : BitVec 64) (_hab : base.toNat + 160 ≤ 2 ^ 64) (w0 w1 : BitVec 64) (b2 : List (BitVec 8)) (hb2 : b2.length = 8) :
    (ptsToUninit base 8 ∗ ptsToU64 (base + 8#64) .full w0 ∗ ptsToU64 (base + 16#64) .full w1 ∗ ptsTo (base + 24#64) .full b2 ∗ ptsToUninit (base + 32#64) 128) ⊢ |==> ptsToUninit base 160 := by
  have ha := ptsTo_append_at (base + 16#64) (leBytes64 w1) b2 (by simp [leBytes64, hb2])
  have hb := ptsTo_append_at (base + 8#64) (leBytes64 w0) (leBytes64 w1 ++ b2) (by simp [leBytes64, hb2])
  rw [show (leBytes64 w1).length = 8 by simp [leBytes64], show (base + 16#64) + 8#64 = base + 24#64 by bv_solve] at ha
  rw [show (leBytes64 w0).length = 8 by simp [leBytes64], show (base + 8#64) + 8#64 = base + 16#64 by bv_solve] at hb
  have hu160 : ptsToUninit base 160 = (ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 24 ∗ ptsToUninit (base + 32#64) 128) := by
    rw [ptsToUninit_add (addr := base) (m := 8) (n := 152) (by omega), ptsToUninit_add (addr := base + 8#64) (m := 24) (n := 128) (by omega), show (base + 8#64) + 24#64 = base + 32#64 by bv_solve]
  refine Entails.trans (show _ ⊢ ptsTo (base + 8#64) .full (leBytes64 w0 ++ (leBytes64 w1 ++ b2)) ∗ (ptsToUninit base 8 ∗ ptsToUninit (base + 32#64) 128) by dsimp only [ptsToU64]; rw [← hb, ← ha]; sep_perm) ?_
  rw [hu160, show (24 : Nat) = (leBytes64 w0 ++ (leBytes64 w1 ++ b2)).length by simp [leBytes64, hb2]]
  exact Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full (base + 8#64) _)) (Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_perm)))

private def bmRetPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (mErr : MallocngIface onExit pl) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (oldBs bs : List (BitVec 8)) (oldCap : Nat)
    (heapOk : Nat → SepProp) (heapErr : SepProp) (rs : List (BitVec 64)) : SepProp :=
  match rs with
  | [r0] => match mergeBytes wt bs with
    | some (valBs, bs') =>
      ⌜r0 = 0#64⌝ ∗ BmVecCapOwn mErr.Block vecPtr .full (if oldCap < valBs.length then rawVecGrowCapGen 1 oldCap valBs.length else oldCap) valBs ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗ ptsTo dataPtr dq bs ∗ heapOk valBs.length
    | none => RustVecU8Own mErr.Block vecPtr .full oldBs ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own mErr.Block r0 ∗ heapErr
  | _ => ⌜False⌝

private def BmBd (bufPtrPtr slicePtr dataPtr : BitVec 64) (bs : List (BitVec 8)) (ab : AllocaId → BitVec 64) : Prop :=
  bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧ bs.length < 2 ^ 62 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧ (ab 0).toNat + 160 ≤ 2 ^ 64

section BmBlocks
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {mErr : MallocngIface onExit pl}
  {wt : WireType} {vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64} {dq : Dfrac} {oldBs bs : List (BitVec 8)} {oldCap : Nat}
  {heapIn : SepProp} {heapOk : Nat → SepProp} {heapErr : SepProp}

private def bmMidCtx (B : BytesMergeBackend ctx mErr wt vecPtr oldCap bs heapIn heapOk heapErr)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (oldBs : List (BitVec 8)) (vtEmpty fnDropEmpty : BitVec 64)
    (ab : AllocaId → BitVec 64) : MidBlockCtx arm64V4Arch .erased where
  prog := bmProg; ext := bmExt B bufPtrPtr slicePtr dataPtr dq vtEmpty fnDropEmpty
  cfg := { tlsBase := 0#64 }; onExit := fun o _ => onExit o; fn := protoProstBytesMergeVec_l1; ab := ab
  post := fun rs => |==> (midAllocaRes arm64V4Arch.logic protoProstBytesMergeVec_l1.allocas ab ∗
    matchGprList 1 rs (bmRetPost mErr wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs oldCap heapOk heapErr))

private theorem bm_blk16_err_from (B : BytesMergeBackend ctx mErr wt vecPtr oldCap bs heapIn heapOk heapErr)
    (vtEmpty fnDropEmpty : BitVec 64) (ab : AllocaId → BitVec 64) (prefixBs : List (BitVec 8)) (hpre_le : prefixBs.length ≤ 48)
    (sliceRes : SepProp) (hSlice : sliceRes ⊢ |==> ptsToUninit slicePtr 16) (hnone : mergeBytes wt bs = none)
    (hkind : ∀ pad : List (BitVec 8), pad.length = 48 - prefixBs.length → ProstKindNonOwning (prefixBs ++ pad)) (hab : (ab 0).toNat + 160 ≤ 2 ^ 64) :
    (ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full prefixBs ∗ ptsToUninit (ab 0 + 8#64 + BitVec.ofNat 64 prefixBs.length) (48 - prefixBs.length) ∗
      ptsToUninit (ab 0 + 56#64) 104 ∗ BmVecCapOwn mErr.Block vecPtr .full oldCap oldBs ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
      sliceRes ∗ ptsTo dataPtr dq bs ∗ heapIn) ⊢ (bmMidCtx B bufPtrPtr slicePtr dataPtr dq oldBs vtEmpty fnDropEmpty ab).wpBlk 16 [] := by
  have hab8 : (ab 0 + 8#64).toNat + 48 ≤ 2 ^ 64 := by bv_solve
  have hpa := B.hpaErr; have hsa := B.hsaErr
  sep_rw [B.h_to_err]; prog_enter; prog_steps_block; dsimp only [bmMidCtx]
  refine sep_bupd_pull hSlice (by sep_frame; exact Entails.rfl) ?_
  prog_materialize (ab 0 + 8#64 + BitVec.ofNat 64 prefixBs.length); intro pad hpad
  have hkind' := hkind pad hpad; have hklen : (prefixBs ++ pad).length = 48 := hkind'.1
  have happ := ptsTo_append_at (ab 0 + 8#64) prefixBs pad (by omega)
  refine Entails.trans (show _ ⊢ ptsTo (ab 0 + 8#64) .full (prefixBs ++ pad) ∗ (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 56#64) 104 ∗
      BmVecCapOwn mErr.Block vecPtr .full oldCap oldBs ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ mErr.Heap B.paErr B.saErr) by rw [← happ]; sep_perm) ?_
  prog_ext_call! (show (bmExt B bufPtrPtr slicePtr dataPtr dq vtEmpty fnDropEmpty).calls 1 2 (bmErrFromV4Spec mErr B.paErr B.saErr (ab 0 + 8#64) (prefixBs ++ pad)) from ⟨_, _, rfl⟩) => boxPtr
  prog_steps_block; prog_reclaim; dsimp only [matchGprList, bmRetPost]; rw [hnone]; dsimp only
  sep_rw [bmVecCapOwn_to_own (block := mErr.Block) (hdrPtr := vecPtr) (cap := oldCap) (bs := oldBs)]
  sep_rw [prostDecodeErr0Own_of_inner mErr.Block boxPtr (prefixBs ++ pad) hkind']
  sep_rw [B.h_err_out _ _ (Nat.le_refl _) (Nat.le_refl _)]; sep_perm

private theorem bm_blk15_err_word (B : BytesMergeBackend ctx mErr wt vecPtr oldCap bs heapIn heapOk heapErr)
    (vtEmpty fnDropEmpty : BitVec 64) (ab : AllocaId → BitVec 64) (word : BitVec 64) (k : Nat) (hk : k < 11)
    (hw : word = speTagBaseWord + BitVec.ofNat 64 k) (sliceRes : SepProp) (hSlice : sliceRes ⊢ |==> ptsToUninit slicePtr 16)
    (hnone : mergeBytes wt bs = none) (hab : (ab 0).toNat + 160 ≤ 2 ^ 64) :
    (ptsToUninit (ab 0) 160 ∗ BmVecCapOwn mErr.Block vecPtr .full oldCap oldBs ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
      sliceRes ∗ ptsTo dataPtr dq bs ∗ heapIn) ⊢ (bmMidCtx B bufPtrPtr slicePtr dataPtr dq oldBs vtEmpty fnDropEmpty ab).wpBlk 15 [.int .w64 word] := by
  prog_alloca_split (ab 0) into [8, 8, 40, 104]; prog_enter; prog_steps_block
  refine Entails.trans ?_ (bm_blk16_err_from B vtEmpty fnDropEmpty ab (leBytes64 word) (by simp [leBytes64])
    sliceRes hSlice hnone (fun pad hpad => prostKindNonOwning_of_word pad (by simpa [leBytes64] using hpad) hk hw) hab)
  rw [show ab 0 + 8#64 + BitVec.ofNat 64 (leBytes64 word).length = ab 0 + 16#64 by simp [leBytes64, BitVec.add_assoc]]
  simp only [leBytes64, List.length_cons, List.length_nil]; sep_perm

end BmBlocks

section BmLenDelim
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mErr : MallocngIface onExit pl}
  {vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64} {dq : Dfrac} {oldBs bs : List (BitVec 8)}
  {oldCap : Nat} {heapIn : SepProp} {heapOk : Nat → SepProp} {heapErr : SepProp}
  (B : BytesMergeBackend ctx mErr .lengthDelimited vecPtr oldCap bs heapIn heapOk heapErr)
  (vtEmpty fnDropEmpty : BitVec 64) (ab : AllocaId → BitVec 64)

private theorem bm_blk43_copy_drop (stackRes dstRes : SepProp) (hStack : stackRes ⊢ |==> ptsToUninit (ab 0) 160)
    (ak : BmAllocKey B) (dstPtr : BitVec 64) (dstCap : Nat) (hDst : dstRes ⊢ |==> (ptsToUninit dstPtr dstCap ∗ mErr.Block dstPtr dstCap))
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hdst_ge : ak.pos.len.toNat ≤ dstCap) (hdst63 : dstCap < 2 ^ 63)
    (hdstNe : dstPtr ≠ 0#64) (hdstBd : dstPtr.toNat + dstCap ≤ 2 ^ 64) (hab : (ab 0).toNat + 160 ≤ 2 ^ 64)
    (hcapEq : (if oldCap < ak.pos.len.toNat then rawVecGrowCapGen 1 oldCap ak.pos.len.toNat else oldCap) = dstCap) :
    let plan := B.pos_plan ak.pos.hwt ak.pos.len ak.pos.rest ak.pos.hdec ak.pos.hne ak.pos.hle
    let valBs := ak.pos.rest.take ak.pos.len.toNat
    (ctx ∗ stackRes ∗ ptsToU64 vecPtr .full (BitVec.ofNat 64 dstCap) ∗ ptsToU64 (vecPtr + 8#64) .full dstPtr ∗
      ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ dstRes ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - (ak.pos.rest.drop ak.pos.len.toNat).length))
        (ak.pos.rest.drop ak.pos.len.toNat) ∗
      ptsTo dataPtr dq bs ∗ ptsTo ak.allocPtr .full valBs ∗ mErr.Block ak.allocPtr ak.pos.len.toNat ∗ bmDropHeapIn B ak) ⊢
    (bmMidCtx B bufPtrPtr slicePtr dataPtr dq oldBs vtEmpty fnDropEmpty ab).wpBlk 43
      [.int .w64 ak.pos.len, .int .w64 vecPtr, .int .w64 ak.allocPtr, .int .w64 plan.vtEven, .int .w64 (ak.allocPtr ||| 1#64), .int .w64 0#64] := by
  intro plan valBs
  have hlen_ne := ak.pos.hne; have hallocBd := ak.hallocBd
  have hvlen : valBs.length = ak.pos.len.toNat := by dsimp only [valBs]; rw [List.length_take]; exact Nat.min_eq_left ak.pos.hle
  have hlen_pos : 1 ≤ ak.pos.len.toNat := by by_contra h0; apply hlen_ne; apply BitVec.eq_of_toNat_eq; change ak.pos.len.toNat = 0; omega
  have hlen63 : ak.pos.len.toNat < 2 ^ 63 := by omega
  have hdstSplit : ptsToUninit dstPtr dstCap = (ptsToUninit dstPtr valBs.length ∗
      ptsToUninit (dstPtr + BitVec.ofNat 64 ak.pos.len.toNat) (dstCap - ak.pos.len.toNat)) := by
    rw [hvlen]; simpa [Nat.add_sub_cancel' hdst_ge] using
      ptsToUninit_add (addr := dstPtr) (m := ak.pos.len.toNat) (n := dstCap - ak.pos.len.toNat) (by omega)
  prog_enter; prog_steps_block; prog_branch; prog_enter; prog_steps_block; dsimp only [bmMidCtx]
  refine sep_bupd_pull hDst (by sep_frame; exact Entails.rfl) ?_; rw [hdstSplit]
  prog_ext_call! (show (bmExt B bufPtrPtr slicePtr dataPtr dq vtEmpty fnDropEmpty).calls 6 6 (bmMemcpyV4Spec .full valBs) from ⟨_, _, rfl⟩) => _r
  · refine ⟨by simp [hvlen, BitVec.ofNat_toNat], ?_, ?_, ?_⟩ <;> (rw [hvlen]; omega)
  prog_steps_block
  have hpack := pack_copied_vec_cap mErr.Block vecPtr dstPtr ak.pos.len dstCap ak.pos.rest (by omega) hvec24 ak.pos.hle hdst_ge hdst63 hdstNe hdstBd
  simp only [Nat.zero_add] at hpack
  have hInd : (bmExt B bufPtrPtr slicePtr dataPtr dq vtEmpty fnDropEmpty).callsInd plan.fnDropEven 8 (bmEvenDropV4Spec B ak) :=
    Or.inr ⟨ak, rfl, rfl, rfl⟩
  sep_rw [plan.hvt_even]; prog_enter; prog_steps_block
  refine sep_bupd_pull hStack (by sep_frame; exact Entails.rfl) ?_
  prog_ind_call! hInd => _; prog_steps_block; prog_reclaim
  dsimp only [matchGprList, bmRetPost]; rw [mergeBytes_of_decode_le ak.pos.hdec ak.pos.hle]; dsimp only; rw [hvlen]
  refine pure_sepConj_intro_left rfl ?_
  dsimp only [ptsToU64, Val.encodeLE, valBs] at hpack ⊢; rw [hcapEq]; sep_rw [hpack]; sep_cancel

private theorem bm_blk41_append_pos (stackRes : SepProp) (hStack : stackRes ⊢ |==> ptsToUninit (ab 0) 160)
    (ak : BmAllocKey B) (hbs62 : bs.length < 2 ^ 62) (hab : (ab 0).toNat + 160 ≤ 2 ^ 64) :
    let plan := B.pos_plan ak.pos.hwt ak.pos.len ak.pos.rest ak.pos.hdec ak.pos.hne ak.pos.hle
    (ctx ∗ stackRes ∗ BmVecCapOwn mErr.Block vecPtr .full oldCap oldBs ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - (ak.pos.rest.drop ak.pos.len.toNat).length))
        (ak.pos.rest.drop ak.pos.len.toNat) ∗
      ptsTo dataPtr dq bs ∗ ptsTo ak.allocPtr .full (ak.pos.rest.take ak.pos.len.toNat) ∗
      mErr.Block ak.allocPtr ak.pos.len.toNat ∗ plan.heapMid1 ak.allocPtr) ⊢
    (bmMidCtx B bufPtrPtr slicePtr dataPtr dq oldBs vtEmpty fnDropEmpty ab).wpBlk 41
      [.int .w64 ak.pos.len, .int .w64 vecPtr, .int .w64 ak.allocPtr, .int .w64 plan.vtEven, .int .w64 (ak.allocPtr ||| 1#64)] := by
  intro plan
  have hlen_pos : 1 ≤ ak.pos.len.toNat := by by_contra h0; apply ak.pos.hne; apply BitVec.eq_of_toNat_eq; change ak.pos.len.toNat = 0; omega
  have hlen63 : ak.pos.len.toNat < 2 ^ 63 := by
    obtain ⟨_, hdrop⟩ := drop_offset_of_decodeVarint_some ak.pos.hdec
    have : ak.pos.rest.length ≤ bs.length := by rw [hdrop, List.length_drop]; omega
    have := ak.pos.hle; omega
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ BmVecCapOwn mErr.Block vecPtr .full oldCap oldBs ∗ _)
    (bmVecCapOwn_elim fun oldPtr hvec24 holdLe hold63 holdNe holdBd => ?_)
  set vecTail : SepProp :=
    if oldCap = 0 then emp else ptsTo oldPtr .full oldBs ∗
      ptsToUninit (oldPtr + BitVec.ofNat 64 oldBs.length) (oldCap - oldBs.length) ∗ mErr.Block oldPtr oldCap
  have hclear : vecTail ⊢ |==> (if oldCap = 0 then emp else ptsToUninit oldPtr oldCap ∗ mErr.Block oldPtr oldCap) :=
    bm_vec_clear_bupd mErr.Block oldPtr oldBs oldCap holdLe holdBd
  prog_enter; prog_steps_block; prog_branch
  · have hlt : oldCap < ak.pos.len.toNat := by
      have h := ule_and_sub_ne_zero_iff.mp ‹((BitVec.ofNat 64 oldCap).ule ak.pos.len && !(ak.pos.len - BitVec.ofNat 64 oldCap == 0#64)) = true›
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : oldCap < 2 ^ 64)] at h
    cases hAO : plan.append_ops ak.allocPtr ak.hallocNe ak.hallocEven ak.hallocBd with
    | fits hle _ => exact absurd hlt (Nat.not_lt.mpr hle)
    | grow _ hnew63 heapMid2 hres _ =>
      have hdropHeap : bmDropHeapIn B ak = heapMid2 := by dsimp only [bmDropHeapIn]; rw [hAO]
      let gk : BmGrowKey B := ⟨ak, oldPtr, by omega, hold63, holdNe, holdBd, hlt, hnew63, heapMid2, hres oldPtr (by omega) hold63 holdNe holdBd⟩
      set newCap := rawVecGrowCapGen 1 oldCap ak.pos.len.toNat with hnewCap_def
      have hnew_ge : ak.pos.len.toNat ≤ newCap := by simp only [hnewCap_def, rawVecGrowCapGen, Nat.max_def]; split_ifs <;> omega
      prog_enter; prog_steps_block; dsimp only [bmMidCtx]
      refine sep_bupd_pull hclear (by sep_frame; exact Entails.rfl) ?_
      prog_ext_call! (show (bmExt B bufPtrPtr slicePtr dataPtr dq vtEmpty fnDropEmpty).calls 9 9 (bmReserveV4Spec B gk) from ⟨gk, rfl⟩) => _
      · simp [gk, BitVec.ofNat_toNat]
      rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun newPtr => ?_
      rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hnewNe, _, hnewBd⟩ => ?_
      change _ ∗ ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ _ ⊢ _; prog_steps_block; prog_branch
      dsimp only [gk] at hnewBd ⊢; rw [← hnewCap_def] at hnewBd ⊢
      refine Entails.trans ?_ (bm_blk43_copy_drop B vtEmpty fnDropEmpty ab stackRes _ hStack ak newPtr newCap (AtomSep.bupd_intro _)
        hvec24 hnew_ge hnew63 hnewNe hnewBd hab (by simp [hlt, hnewCap_def]))
      rw [hdropHeap]; sep_perm
  · have hle : ak.pos.len.toNat ≤ oldCap := by
      have hbr : ¬(((BitVec.ofNat 64 oldCap).ule ak.pos.len && !(ak.pos.len - BitVec.ofNat 64 oldCap == 0#64)) = true) := ‹_›
      have h : ¬(BitVec.ofNat 64 oldCap).toNat < ak.pos.len.toNat := fun hlt => hbr (ule_and_sub_ne_zero_iff.mpr hlt)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : oldCap < 2 ^ 64)] at h; omega
    cases hAO : plan.append_ops ak.allocPtr ak.hallocNe ak.hallocEven ak.hallocBd with
    | grow hlt _ _ _ _ => exact absurd hlt (Nat.not_lt.mpr hle)
    | fits _ _ =>
      have hdropHeap : bmDropHeapIn B ak = plan.heapMid1 ak.allocPtr := by dsimp only [bmDropHeapIn]; rw [hAO]
      have hold_nz : oldCap ≠ 0 := by omega
      prog_enter; prog_steps_block; prog_branch
      refine Entails.trans ?_ (bm_blk43_copy_drop B vtEmpty fnDropEmpty ab stackRes vecTail hStack ak oldPtr oldCap
        (by simpa [hold_nz] using hclear) hvec24 hle hold63 holdNe holdBd hab (by simp [Nat.not_lt.mpr hle]))
      dsimp only [Val.encodeLE, ptsToU64]; rw [hdropHeap]; sep_perm

private theorem bm_blk23_len_zero (hvt_empty : ctx ⊢ ptsToU64 (vtEmpty + 32#64) .discarded fnDropEmpty)
    {rest : List (BitVec 8)} (hdec : decodeVarint bs = some (0#64, rest))
    (hbd : BmBd bufPtrPtr slicePtr dataPtr bs ab)
    (hrest_bd : (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)).toNat + rest.length ≤ 2 ^ 64) :
    let restPtr := dataPtr + BitVec.ofNat 64 (bs.length - rest.length)
    (ctx ∗ ptsToUninit (ab 0) 160 ∗ BmVecCapOwn mErr.Block vecPtr .full oldCap oldBs ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full restPtr ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 rest.length) ∗ ptsTo dataPtr dq bs ∗ heapIn) ⊢
    (bmMidCtx B bufPtrPtr slicePtr dataPtr dq oldBs vtEmpty fnDropEmpty ab).wpBlk 23
      [.int .w64 0#64, .int .w64 (ab 0 + 160#64), .int .w64 (BitVec.ofNat 64 rest.length), .int .w64 vecPtr, .int .w64 slicePtr] := by
  rcases hbd with ⟨hbpp_bd, hsl_bd, _, _, hab⟩; intro restPtr
  prog_alloca_split (ab 0) into [56, 8, 8, 8, 8, 8, 8, 8, 32, 8, 8]
  prog_enter; prog_steps_block; prog_enter; prog_steps_block; prog_branch
  prog_enter; prog_steps_block; prog_branch; prog_enter; prog_steps_block; prog_branch
  prog_enter; prog_steps_block; prog_branch; prog_enter; prog_steps_block
  have hv24 : (ab 0 + 88#64).toNat + 24 ≤ 2 ^ 64 := by bv_solve
  have hs32 : (ab 0 + 112#64).toNat + 32 ≤ 2 ^ 64 := by bv_solve
  dsimp only [bmMidCtx]; sep_rw [bm_vecHdr_pack (ab 0) 0#64 1#64 0#64]
  prog_ext_call! (show (bmExt B bufPtrPtr slicePtr dataPtr dq vtEmpty fnDropEmpty).calls 8 7
      (bmFromVecEmptyV4Spec vtEmpty (ab 0 + 88#64) 1#64 (ab 0 + 112#64)) from Or.inl ⟨_, _, _, rfl⟩) => _
  sep_rw [bm_fromVec_unpack (ab 0) 0#64 1#64 0#64 vtEmpty 1#64 0#64 0#64]
  prog_steps_block; prog_branch; prog_enter; prog_steps_block
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ BmVecCapOwn mErr.Block vecPtr .full oldCap oldBs ∗ _)
    (bmVecCapOwn_elim fun oldPtr hvec24 holdLe hold63 holdNe holdBd => ?_)
  set vecTail : SepProp :=
    if oldCap = 0 then emp else ptsTo oldPtr .full oldBs ∗
      ptsToUninit (oldPtr + BitVec.ofNat 64 oldBs.length) (oldCap - oldBs.length) ∗ mErr.Block oldPtr oldCap
  prog_enter; prog_steps_block; prog_branch; prog_enter; prog_steps_block; prog_branch; prog_enter; prog_steps_block; prog_branch
  have hvecClear : (ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
      ptsTo (vecPtr + 16#64) .full (leBytes64 0#64) ∗ vecTail) ⊢ |==> BmVecCapOwn mErr.Block vecPtr .full oldCap [] := by
    refine Entails.trans (show _ ⊢ (ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
        ptsToU64 (vecPtr + 8#64) .full oldPtr ∗ ptsTo (vecPtr + 16#64) .full (leBytes64 0#64)) ∗ vecTail by sep_perm) ?_
    refine Entails.trans (sepConj_mono_right _ (bm_vec_clear_bupd mErr.Block oldPtr oldBs oldCap holdLe holdBd)) ?_
    refine Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
    refine Entails.trans ?_ (empty_vec_cap_pack_from_cleared mErr.Block vecPtr oldPtr oldCap hvec24 hold63 holdNe holdBd)
    dsimp only [ptsToU64]; sep_perm
  have hStackRej := bm_alloca_rejoin_pos (ab 0) hab 1#64 0#64 0#64 (1#64 ||| 0#64 <<< 2)
    0#64 1#64 0#64 vtEmpty 1#64 0#64 0#64 ((1#64 ||| 0#64 <<< 2) >>> 5)
  have hInd : (bmExt B bufPtrPtr slicePtr dataPtr dq vtEmpty fnDropEmpty).callsInd fnDropEmpty 8 bmEmptyDropV4Spec :=
    Or.inl ⟨rfl, rfl, rfl⟩
  sep_rw [hvt_empty]; prog_enter; prog_steps_block
  refine sep_bupd_pull (ProofLib.Arm64.V5.bupd_pair hStackRej hvecClear) (by dsimp only [Val.encodeLE, ptsToU64]; sep_frame; exact Entails.rfl) ?_
  prog_ind_call! hInd => _; prog_steps_block; prog_reclaim
  dsimp only [matchGprList, bmRetPost]; rw [mergeBytes_of_decode_le hdec (Nat.zero_le _)]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.take_zero, List.drop_zero, List.length_nil, Nat.not_lt_zero, ↓reduceIte]
  sep_rw [B.h_zero_heap]; refine pure_sepConj_intro_left trivial ?_
  have hCur : (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full restPtr ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 rest.length)) ⊢ ProstBufCursorOwn bufPtrPtr slicePtr restPtr rest :=
    pure_sepConj_intro_left ⟨hbpp_bd, hsl_bd, hrest_bd⟩ Entails.rfl
  sep_rw [hCur]; sep_perm

private theorem bm_blk34_from_vec (ak : BmAllocKey B) (bmData : BitVec 64)
    (hDataBit0 : (bmData &&& 1#64) = 1#64) (hDataShift5 : bmData >>> 5 = 0#64)
    (hbs62 : bs.length < 2 ^ 62) (hab : (ab 0).toNat + 160 ≤ 2 ^ 64) :
    let plan := B.pos_plan ak.pos.hwt ak.pos.len ak.pos.rest ak.pos.hdec ak.pos.hne ak.pos.hle
    let advRest := ak.pos.rest.drop ak.pos.len.toNat
    let advPtr := dataPtr + BitVec.ofNat 64 (bs.length - advRest.length)
    (ctx ∗ ptsToUninit (ab 0) 56 ∗ ptsToU64 (ab 0 + 56#64) .full ak.allocPtr ∗ ptsToU64 (ab 0 + 64#64) .full ak.pos.len ∗
      ptsToU64 (ab 0 + 72#64) .full ak.pos.len ∗ ptsToU64 (ab 0 + 80#64) .full bmData ∗
      ptsToUninit (ab 0 + 88#64) 8 ∗ ptsToUninit (ab 0 + 96#64) 8 ∗ ptsToUninit (ab 0 + 104#64) 8 ∗
      ptsToUninit (ab 0 + 112#64) 32 ∗ ptsToUninit (ab 0 + 144#64) 8 ∗ ptsToUninit (ab 0 + 152#64) 8 ∗
      BmVecCapOwn mErr.Block vecPtr .full oldCap oldBs ∗ ProstBufCursorOwn bufPtrPtr slicePtr advPtr advRest ∗
      ptsTo dataPtr dq bs ∗ ptsTo ak.allocPtr .full (ak.pos.rest.take ak.pos.len.toNat) ∗
      mErr.Block ak.allocPtr ak.pos.len.toNat ∗ plan.heapMid1 ak.allocPtr) ⊢
    (bmMidCtx B bufPtrPtr slicePtr dataPtr dq oldBs vtEmpty fnDropEmpty ab).wpBlk 34
      [.int .w64 ak.pos.len, .int .w64 (ab 0 + 160#64), .int .w64 ak.pos.len, .int .w64 vecPtr] := by
  intro plan advRest advPtr; have hlen_ne := ak.pos.hne; have hallocEven := ak.hallocEven
  prog_enter; prog_steps_block; prog_enter; prog_steps_block; rw [hDataBit0]; prog_branch
  prog_enter; prog_steps_block; rw [hDataShift5, evalOvfPred_addU_zero]; prog_branch
  prog_enter; prog_steps_block; rw [evalOvfPred_addU_zero]; prog_branch; prog_enter; prog_steps_block
  have hv24 : (ab 0 + 88#64).toNat + 24 ≤ 2 ^ 64 := by bv_solve
  have hs32 : (ab 0 + 112#64).toNat + 32 ≤ 2 ^ 64 := by bv_solve
  rw [show (0#64 : BitVec 64) + ak.pos.len = ak.pos.len by bv_solve]
  dsimp only [bmMidCtx]; sep_rw [bm_vecHdr_pack (ab 0) ak.pos.len ak.allocPtr ak.pos.len]
  prog_ext_call! (show (bmExt B bufPtrPtr slicePtr dataPtr dq vtEmpty fnDropEmpty).calls 8 7
      (bmFromVecEvenV4Spec B ak.pos (ab 0 + 88#64) ak.allocPtr (ab 0 + 112#64)) from Or.inr ⟨_, _, _, _, rfl⟩) => _
  sep_rw [bm_fromVec_unpack (ab 0) ak.pos.len ak.allocPtr ak.pos.len plan.vtEven ak.allocPtr ak.pos.len (ak.allocPtr ||| 1#64)]
  prog_steps_block; prog_branch; prog_enter; prog_steps_block
  have hStackRej := bm_alloca_rejoin_pos (ab 0) hab ak.allocPtr ak.pos.len ak.pos.len bmData
    ak.pos.len ak.allocPtr ak.pos.len plan.vtEven ak.allocPtr ak.pos.len (ak.allocPtr ||| 1#64) 0#64
  refine Entails.trans ?_ (bm_blk41_append_pos B vtEmpty fnDropEmpty ab _ hStackRej ak hbs62 hab)
  dsimp only [plan, Val.encodeLE, Val.as64, ptsToU64]; sep_perm

private theorem bm_blk21_len_pos {len : BitVec 64} {rest : List (BitVec 8)}
    (hdec : decodeVarint bs = some (len, rest)) (hlen_ne : len ≠ 0#64) (hlen_le : len.toNat ≤ rest.length)
    (hbd : BmBd bufPtrPtr slicePtr dataPtr bs ab) :
    let restPtr := dataPtr + BitVec.ofNat 64 (bs.length - rest.length)
    (ctx ∗ ptsToUninit (ab 0) 160 ∗ BmVecCapOwn mErr.Block vecPtr .full oldCap oldBs ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full restPtr ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 rest.length) ∗ ptsTo dataPtr dq bs ∗ heapIn) ⊢
    (bmMidCtx B bufPtrPtr slicePtr dataPtr dq oldBs vtEmpty fnDropEmpty ab).wpBlk 21
      [.int .w64 len, .int .w64 (ab 0 + 160#64), .int .w64 vecPtr, .int .w64 slicePtr] := by
  rcases hbd with ⟨hbpp_bd, hsl_bd, hbs62, hdata_bd, hab⟩; intro restPtr
  obtain ⟨hoff_le, hrest_drop⟩ := drop_offset_of_decodeVarint_some hdec
  have hrest_le : rest.length ≤ bs.length := by rw [hrest_drop, List.length_drop]; omega
  have hrest_bd : restPtr.toNat + rest.length ≤ 2 ^ 64 := bm_restPtr_bd hrest_le (by omega) hdata_bd
  have hlen_pos : 1 ≤ len.toNat := by by_contra h0; apply hlen_ne; apply BitVec.eq_of_toNat_eq; change len.toNat = 0; omega
  have hbr : len.ule (BitVec.ofNat 64 rest.length) = true := by simp [BitVec.ule]; omega
  let pk : BmPosKey .lengthDelimited bs := ⟨len, rest, rfl, hdec, hlen_ne, hlen_le⟩
  prog_alloca_split (ab 0) into [56, 8, 8, 8, 8, 8, 8, 8, 32, 8, 8]
  prog_enter; prog_steps_block; dsimp only [bmMidCtx]
  prog_ext_call! (show (bmExt B bufPtrPtr slicePtr dataPtr dq vtEmpty fnDropEmpty).calls 3 4 bmNoAllocShimV4Spec from rfl) => _
  prog_steps_block
  prog_ext_call! (show (bmExt B bufPtrPtr slicePtr dataPtr dq vtEmpty fnDropEmpty).calls 4 5 (bmAllocV4Spec B pk) from ⟨pk, rfl⟩) => allocPtr
  · simp [pk, BitVec.ofNat_toNat]
  rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hallocNe, hallocMod16, hallocBd⟩ => ?_
  let ak : BmAllocKey B := ⟨pk, allocPtr, hallocNe, by simp [BitVec.getLsbD, Nat.testBit_zero]; omega, hallocBd⟩
  prog_steps_block; prog_branch; prog_enter; prog_steps_block; prog_enter; prog_steps_block
  have hminLen : (if (!(BitVec.ofNat 64 rest.length).ule len) = true then len else BitVec.ofNat 64 rest.length) = len := by
    split
    · rfl
    · next h => simp [BitVec.ule] at h; apply BitVec.eq_of_toNat_eq; simp; omega
  set bmRepr : BitVec 64 := if (!(7#64).ule (64#64 - BitVec.ofNat 64 (ProofLib.V4.bvClz (len >>> 10)))) = true
    then 64#64 - BitVec.ofNat 64 (ProofLib.V4.bvClz (len >>> 10)) else 7#64
  have hReprLe : bmRepr.toNat ≤ 7 := by
    dsimp only [bmRepr]; split
    · next h => simp only [Bool.not_eq_true', BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h; omega
    · decide +kernel
  set bmData : BitVec 64 := 1#64 ||| bmRepr <<< 2
  have hDataBit0 : (bmData &&& 1#64) = 1#64 := by dsimp only [bmData]; bv_solve
  have hDataShift5 : bmData >>> 5 = 0#64 := by dsimp only [bmData]; bv_solve
  rw [hminLen]; prog_branch; prog_enter; prog_steps_block
  prog_enter; prog_steps_block; prog_branch; prog_enter; prog_steps_block; prog_branch; prog_enter; prog_steps_block
  set off := bs.length - rest.length with hoff_def; set valBs := rest.take len.toNat with hvalBs_def
  have hvlen : valBs.length = len.toNat := by rw [hvalBs_def, List.length_take]; exact Nat.min_eq_left hlen_le
  have hbsSplit : ptsTo dataPtr dq bs = (ptsTo dataPtr dq (bs.take off) ∗ ptsTo restPtr dq valBs ∗ ptsTo (restPtr + len) dq (rest.drop len.toNat)) := by
    have htakeLen : (bs.take off).length = off := by rw [List.length_take]; exact Nat.min_eq_left hoff_le
    have h1 : bs = bs.take off ++ (valBs ++ rest.drop len.toNat) := by rw [hvalBs_def, List.take_append_drop, hrest_drop, List.take_append_drop]
    have h2 := ptsTo_append (addr := dataPtr) (dq := dq) (bs1 := bs.take off) (bs2 := valBs ++ rest.drop len.toNat) (by simp [htakeLen, hvlen, List.length_drop]; omega)
    have h3 := ptsTo_append (addr := restPtr) (dq := dq) (bs1 := valBs) (bs2 := rest.drop len.toNat) (by simp [hvlen, List.length_drop]; omega)
    rw [← h1, htakeLen] at h2; rw [hvlen, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h3; rw [h2, h3]
  have hbsRejoin : (ptsTo dataPtr dq (bs.take off) ∗ ptsTo restPtr dq valBs ∗ ptsTo (restPtr + len) dq (rest.drop len.toNat)) ⊢ ptsTo dataPtr dq bs := by
    rw [hbsSplit]; exact Entails.rfl
  rw [hbsSplit, show ptsToUninit allocPtr len.toNat = ptsToUninit allocPtr valBs.length by rw [hvlen]]
  prog_ext_call! (show (bmExt B bufPtrPtr slicePtr dataPtr dq vtEmpty fnDropEmpty).calls 6 6 (bmMemcpyV4Spec dq valBs) from ⟨_, _, rfl⟩) => _r
  · refine ⟨by simp [hvlen, BitVec.ofNat_toNat], ?_, ?_, ?_⟩ <;> (rw [hvlen]; omega)
  sep_rw [hbsRejoin]
  rw [show ptsTo (ab 0 + 64#64) .full (leBytes64 0#64) = ptsToU64 (ab 0 + 64#64) .full 0#64 from rfl,
    show ptsTo (ab 0 + 72#64) .full (leBytes64 len) = ptsToU64 (ab 0 + 72#64) .full len from rfl,
    show ptsTo (ab 0 + 80#64) .full (leBytes64 bmData) = ptsToU64 (ab 0 + 80#64) .full bmData from rfl,
    show ptsTo (ab 0 + 56#64) .full (leBytes64 allocPtr) = ptsToU64 (ab 0 + 56#64) .full allocPtr from rfl]
  prog_steps_block; prog_branch; prog_enter; prog_steps_block; prog_branch
  prog_enter; prog_steps_block; rw [evalOvfPred_addU_zero]; prog_branch
  prog_enter; prog_steps_block; prog_branch; prog_enter; prog_steps_block; prog_branch
  have hDropLen : (rest.drop len.toNat).length = rest.length - len.toNat := List.length_drop
  have hSubLen : BitVec.ofNat 64 rest.length - len = BitVec.ofNat 64 (rest.drop len.toNat).length := by rw [hDropLen]; bv_solve
  have hAdvPtr : restPtr + len = dataPtr + BitVec.ofNat 64 (bs.length - (rest.drop len.toNat).length) := by
    dsimp only [restPtr]; rw [hDropLen, BitVec.add_assoc]; congr 1
    rw [show bs.length - (rest.length - len.toNat) = (bs.length - rest.length) + len.toNat by omega]; bv_solve
  have hCur : (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - (rest.drop len.toNat).length)) ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (rest.drop len.toNat).length)) ⊢
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - (rest.drop len.toNat).length)) (rest.drop len.toNat) :=
    pure_sepConj_intro_left ⟨hbpp_bd, hsl_bd, bm_restPtr_bd (by omega) (by omega) hdata_bd⟩ Entails.rfl
  refine Entails.trans ?_ (bm_blk34_from_vec B vtEmpty fnDropEmpty ab ak bmData hDataBit0 hDataShift5 hbs62 hab)
  dsimp only [ak, pk, Val.encodeLE, ptsToU64, valBs]; rw [hSubLen, hAdvPtr]; sep_rw [hCur]; sep_cancel

private theorem bm_blk13_after_varint (hvt_empty : ctx ⊢ ptsToU64 (vtEmpty + 32#64) .discarded fnDropEmpty)
    {len : BitVec 64} {rest : List (BitVec 8)} (stackRes : SepProp) (hStack : stackRes ⊢ |==> ptsToUninit (ab 0) 160)
    (hdec : decodeVarint bs = some (len, rest)) (hbd : BmBd bufPtrPtr slicePtr dataPtr bs ab) :
    let restPtr := dataPtr + BitVec.ofNat 64 (bs.length - rest.length)
    (ctx ∗ stackRes ∗ BmVecCapOwn mErr.Block vecPtr .full oldCap oldBs ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full restPtr ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 rest.length) ∗ ptsTo dataPtr dq bs ∗ heapIn) ⊢
    (bmMidCtx B bufPtrPtr slicePtr dataPtr dq oldBs vtEmpty fnDropEmpty ab).wpBlk 13
      [.int .w64 len, .int .w64 bufPtrPtr, .int .w64 (ab 0 + 160#64), .int .w64 vecPtr] := by
  have ⟨_, _, hbs62, hdata_bd, hab⟩ := hbd; intro restPtr
  obtain ⟨_, hrest_drop⟩ := drop_offset_of_decodeVarint_some hdec
  have hrest_le : rest.length ≤ bs.length := by rw [hrest_drop, List.length_drop]; omega
  have hrest_bd : restPtr.toNat + rest.length ≤ 2 ^ 64 := bm_restPtr_bd hrest_le (by omega) hdata_bd
  prog_enter; dsimp only [bmMidCtx]; refine sep_bupd_pull hStack (by sep_frame; exact Entails.rfl) ?_
  prog_steps_block; prog_branch
  · have hlen_le : len.toNat ≤ rest.length := by have h : len.ule (BitVec.ofNat 64 rest.length) = true := ‹_›; simp [BitVec.ule] at h; omega
    have hbit63 : (len &&& 9223372036854775808#64) = 0#64 := and_msb_eq_zero_of_lt63 (by omega)
    prog_enter; prog_steps_block; prog_branch; prog_enter; prog_steps_block; prog_branch
    · have hlen0 : len = 0#64 := beq_iff_eq.mp ‹(len == 0#64) = true›; subst hlen0
      exact Entails.trans (by sep_perm) (bm_blk23_len_zero B vtEmpty fnDropEmpty ab hvt_empty hdec hbd hrest_bd)
    · have hlen_ne : len ≠ 0#64 := fun h => ‹¬(len == 0#64) = true› (beq_iff_eq.mpr h)
      exact Entails.trans (by sep_perm) (bm_blk21_len_pos B vtEmpty fnDropEmpty ab hdec hlen_ne hlen_le hbd)
  · have hlt : rest.length < len.toNat := by have h : ¬(len.ule (BitVec.ofNat 64 rest.length) = true) := ‹_›; simp [BitVec.ule] at h; omega
    prog_enter; prog_steps_block
    exact Entails.trans (by sep_cancel) (bm_blk15_err_word B vtEmpty fnDropEmpty ab 0x8000000000000007#64 7 (by omega) rfl
      _ (slice16_to_uninit slicePtr restPtr (BitVec.ofNat 64 rest.length)) (mergeBytes_of_decode_lt hdec hlt) hab)

private theorem bm_blk8_varint_slice (hvt_empty : ctx ⊢ ptsToU64 (vtEmpty + 32#64) .discarded fnDropEmpty)
    (hbd : BmBd bufPtrPtr slicePtr dataPtr bs ab)
    (hcond : ∃ hne : bs ≠ [], 11 ≤ bs.length ∨ (bs.getLast hne).getLsbD 7 = false) :
    (ctx ∗ ptsToUninit (ab 0) 160 ∗ BmVecCapOwn mErr.Block vecPtr .full oldCap oldBs ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full dataPtr ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo dataPtr dq bs ∗ heapIn) ⊢
    (bmMidCtx B bufPtrPtr slicePtr dataPtr dq oldBs vtEmpty fnDropEmpty ab).wpBlk 8
      [.int .w64 dataPtr, .int .w64 (ab 0 + 160#64), .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr, .int .w64 vecPtr, .int .w64 bufPtrPtr] := by
  have ⟨_, _, hbs62, hdata_bd, hab⟩ := hbd
  have hab8 : (ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by bv_solve
  have hpa := B.hpaErr; have hsa := B.hsaErr
  prog_alloca_split (ab 0) into [8, 24, 128]; sep_rw [B.h_to_err]; prog_enter; prog_steps_block; dsimp only [bmMidCtx]
  prog_ext_call! (show (bmExt B bufPtrPtr slicePtr dataPtr dq vtEmpty fnDropEmpty).calls 0 1
      (bmVarintSliceV4Spec mErr dataPtr dq bs B.paErr B.saErr (ab 0 + 8#64)) from ⟨_, rfl⟩) => _
  · exact ⟨rfl, hcond, by omega, hab8, hdata_bd, hpa, hsa⟩
  cases hdec : decodeVarint bs with
  | none =>
    rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun boxPtr => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun pad8 => ?_
    rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun hpad8 => ?_
    rw [show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 by bv_solve, show (ab 0 + 8#64) + 16#64 = ab 0 + 24#64 by bv_solve]
    prog_steps_block; prog_branch; prog_enter; prog_steps_block; prog_enter; prog_steps_block
    have hrejoin24 := bm_alloca_rejoin_24 (ab 0) hab 1#64 boxPtr pad8 hpad8
    refine sep_bupd_pull (ProofLib.Arm64.V5.bupd_pair hrejoin24 (slice16_to_uninit slicePtr dataPtr (BitVec.ofNat 64 bs.length)))
      (by sep_frame; exact Entails.rfl) ?_
    prog_reclaim; dsimp only [matchGprList, bmRetPost]; rw [mergeBytes_of_decode_none hdec]; dsimp only
    sep_rw [bmVecCapOwn_to_own (block := mErr.Block) (hdrPtr := vecPtr) (cap := oldCap) (bs := oldBs)]
    sep_rw [B.h_err_out _ _ (Nat.le_refl _) (Nat.le_refl _)]; sep_cancel
  | some p =>
    obtain ⟨len, rest⟩ := p; dsimp only
    obtain ⟨_, hrest_drop⟩ := drop_offset_of_decodeVarint_some hdec
    have hrest_le : rest.length ≤ bs.length := by rw [hrest_drop, List.length_drop]; omega
    rw [show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 by bv_solve, show (ab 0 + 8#64) + 16#64 = ab 0 + 24#64 by bv_solve]
    prog_steps_block; prog_branch; prog_enter; prog_steps_block; prog_branch; prog_enter; prog_steps_block
    have hsub : BitVec.ofNat 64 bs.length - BitVec.ofNat 64 (bs.length - rest.length) = BitVec.ofNat 64 rest.length := by bv_solve
    have hrejoin24 := bm_alloca_rejoin_24 (ab 0) hab 0#64 len (leBytes64 (BitVec.ofNat 64 (bs.length - rest.length))) (by simp [leBytes64])
    refine Entails.trans ?_ (bm_blk13_after_varint B vtEmpty fnDropEmpty ab hvt_empty _ hrejoin24 hdec hbd)
    dsimp only [Val.encodeLE, ptsToU64]; rw [hsub]; sep_rw [B.h_from_err]; sep_perm

private theorem bm_blk51_varint_slow (hvt_empty : ctx ⊢ ptsToU64 (vtEmpty + 32#64) .discarded fnDropEmpty)
    (hbd : BmBd bufPtrPtr slicePtr dataPtr bs ab) :
    (ctx ∗ ptsToUninit (ab 0) 160 ∗ BmVecCapOwn mErr.Block vecPtr .full oldCap oldBs ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full dataPtr ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo dataPtr dq bs ∗ heapIn) ⊢
    (bmMidCtx B bufPtrPtr slicePtr dataPtr dq oldBs vtEmpty fnDropEmpty ab).wpBlk 51
      [.int .w64 (ab 0 + 160#64), .int .w64 vecPtr, .int .w64 bufPtrPtr] := by
  have ⟨hbpp_bd, hsl_bd, hbs62, hdata_bd, _⟩ := hbd
  have hpa := B.hpaErr; have hsa := B.hsaErr
  sep_rw [B.h_to_err]; prog_enter; prog_steps_block; dsimp only [bmMidCtx]
  have hsrIn : (ptsToU64 slicePtr .full dataPtr ∗ ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length)) ⊢
      SliceRefOwn slicePtr dataPtr bs.length := Entails.rfl
  sep_rw [hsrIn]
  prog_ext_call! (show (bmExt B bufPtrPtr slicePtr dataPtr dq vtEmpty fnDropEmpty).calls 10 10
      (bmVarintSlowV4Spec mErr bufPtrPtr slicePtr dataPtr dq bs B.paErr B.saErr) from rfl) => (r0, r1)
  · exact ⟨rfl, hbpp_bd, hsl_bd, hdata_bd, by omega, hpa, hsa⟩
  cases hslow_eq : varintSlow bs with
  | none =>
    dsimp only
    refine Entails.trans (show _ ⊢ (sepExists fun padBs : List (BitVec 8) => ⌜r0 = 1#64 ∧ padBs.length = 40⌝ ∗
        ProstDecodeErrorInnerOwn mErr.Block r1 (leBytes64 invalidVarintKindWord ++ padBs) 0 [] ∗
        mErr.Heap (B.paErr - mallocPhysCost 72) (B.saErr - mallocSlotsCost 72)) ∗ _ by sep_frame; exact Entails.rfl) ?_
    rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun padBs => ?_
    rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hr0, hpad40⟩ => ?_
    subst r0; prog_steps_block; prog_enter; prog_steps_block; unfold SliceRefOwn
    refine sep_bupd_pull (slice16_to_uninit slicePtr (dataPtr + BitVec.ofNat 64 (min 10 bs.length))
      (BitVec.ofNat 64 (bs.length - min 10 bs.length))) (by sep_frame; exact Entails.rfl) ?_
    prog_reclaim; dsimp only [matchGprList, bmRetPost]
    rw [mergeBytes_of_decode_none (decodeVarint_none_of_varintSlow_none hslow_eq)]; dsimp only
    sep_rw [bmVecCapOwn_to_own (block := mErr.Block) (hdrPtr := vecPtr) (cap := oldCap) (bs := oldBs)]
    sep_rw [prostDecodeErr0Own_of_inner mErr.Block r1 _ (prostKindNonOwning_of_word padBs hpad40 (k := 1) (by omega) rfl)]
    sep_rw [B.h_err_out _ _ (Nat.le_refl _) (Nat.le_refl _)]; sep_cancel
  | some pk =>
    obtain ⟨val, k⟩ := pk; dsimp only
    rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => ?_; subst r0; subst r1
    have hdec : ∃ rest, decodeVarint bs = some (val, rest) ∧ k = bs.length - rest.length := by
      have heq := decodeVarint_eq_varintSlow bs; rw [hslow_eq] at heq
      cases hd : decodeVarint bs with | none => rw [hd] at heq; simp at heq | some p => rw [hd] at heq; simp at heq; exact ⟨p.2, by rw [heq.1], heq.2⟩
    obtain ⟨rest, hdec, hk_eq⟩ := hdec; obtain ⟨_, hrest_drop⟩ := drop_offset_of_decodeVarint_some hdec
    have hrest_le : rest.length ≤ bs.length := by rw [hrest_drop, List.length_drop]; omega
    prog_steps_block; prog_enter; unfold SliceRefOwn; rw [hk_eq, show bs.length - (bs.length - rest.length) = rest.length by omega]
    refine Entails.trans ?_ (bm_blk13_after_varint B vtEmpty fnDropEmpty ab hvt_empty (ptsToUninit (ab 0) 160) (AtomSep.bupd_intro _) hdec hbd)
    sep_rw [B.h_from_err]; sep_cancel

private theorem bm_blk1_length_delimited (hvt_empty : ctx ⊢ ptsToU64 (vtEmpty + 32#64) .discarded fnDropEmpty)
    (hbd : BmBd bufPtrPtr slicePtr dataPtr bs ab) :
    (ctx ∗ ptsToUninit (ab 0) 160 ∗ BmVecCapOwn mErr.Block vecPtr .full oldCap oldBs ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full dataPtr ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo dataPtr dq bs ∗ heapIn) ⊢
    (bmMidCtx B bufPtrPtr slicePtr dataPtr dq oldBs vtEmpty fnDropEmpty ab).wpBlk 1
      [.int .w64 vecPtr, .int .w64 bufPtrPtr, .int .w64 (ab 0 + 160#64)] := by
  have ⟨_, _, hbs62, hdata_bd, hab⟩ := hbd
  prog_enter; prog_steps_block; prog_branch
  · have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by have := congrArg BitVec.toNat (beq_iff_eq.mp ‹(BitVec.ofNat 64 bs.length == 0#64) = true›); simp at this; omega)
    have hnone : mergeBytes .lengthDelimited bs = none := by rw [hbs0]; unfold mergeBytes decodeVarint CryptoVerification.LibsignalProtoCodec.decodeVarintAux; rfl
    prog_enter; prog_steps_block
    exact Entails.trans (by sep_cancel) (bm_blk15_err_word B vtEmpty fnDropEmpty ab 0x8000000000000001#64 1 (by omega) rfl
      _ (slice16_to_uninit slicePtr dataPtr (BitVec.ofNat 64 bs.length)) hnone hab)
  · have hne : bs ≠ [] := fun h => by have hbr : ¬(BitVec.ofNat 64 bs.length == 0#64) = true := ‹_›; subst h; exact hbr rfl
    have hlen_pos : 1 ≤ bs.length := List.length_pos_of_ne_nil hne
    obtain ⟨b0, rest0, hbs_eq⟩ := List.exists_cons_of_ne_nil hne
    have hpeel : ptsTo dataPtr dq bs = (ptsTo dataPtr dq [b0] ∗ ptsTo (dataPtr + 1#64) dq rest0) := by
      conv_lhs => rw [hbs_eq]; exact ptsTo_peel_head dataPtr dq b0 rest0 (by rw [← hbs_eq]; exact hdata_bd)
    have hpeelR : (ptsTo dataPtr dq [b0] ∗ ptsTo (dataPtr + 1#64) dq rest0) ⊢ ptsTo dataPtr dq bs := by rw [hpeel]; exact Entails.rfl
    rw [hpeel]; prog_enter; prog_steps_block; sep_rw [hpeelR]; prog_branch
    · prog_enter; prog_steps_block; prog_branch
      · have h11 : 11 ≤ bs.length := by
          have h := ule_and_sub_ne_zero_iff.mp ‹((10#64).ule (BitVec.ofNat 64 bs.length) && !(BitVec.ofNat 64 bs.length - 10#64 == 0#64)) = true›
          simp at h; omega
        exact Entails.trans (by sep_perm) (bm_blk8_varint_slice B vtEmpty fnDropEmpty ab hvt_empty hbd ⟨hne, Or.inl h11⟩)
      · generalize hlast_eq : bs.getLast hne = lastB
        have hlastSplit : ptsTo dataPtr dq bs = (ptsTo dataPtr dq bs.dropLast ∗ ptsTo (dataPtr + BitVec.ofNat 64 (bs.length - 1)) dq [lastB]) := by
          rw [← hlast_eq]; exact ptsTo_split_last dataPtr dq bs hne hdata_bd
        have hlastR : (ptsTo dataPtr dq bs.dropLast ∗ ptsTo (dataPtr + BitVec.ofNat 64 (bs.length - 1)) dq [lastB]) ⊢ ptsTo dataPtr dq bs := by
          rw [hlastSplit]; exact Entails.rfl
        have hlastAddr := add_len_add_neg1 dataPtr hlen_pos (by omega : bs.length < 2 ^ 64)
        rw [hlastSplit, ← hlastAddr]; prog_enter; prog_steps_block; rw [hlastAddr]; sep_rw [hlastR]; prog_branch
        · exact Entails.trans (by sep_perm) (bm_blk51_varint_slow B vtEmpty fnDropEmpty ab hvt_empty hbd)
        · have hlast7 : (bs.getLast hne).getLsbD 7 = false := by rw [hlast_eq]; exact getLsbD7_false_of_sext32 ‹_›
          exact Entails.trans (by sep_perm) (bm_blk8_varint_slice B vtEmpty fnDropEmpty ab hvt_empty hbd ⟨hne, Or.inr hlast7⟩)
    · have hdec : decodeVarint bs = some (b0.signExtend 64, rest0) := by rw [hbs_eq]; exact decodeVarint_1byte_ok rest0 (getLsbD7_false_of_sext64 ‹_›)
      prog_enter; prog_steps_block
      have hsub1 : BitVec.ofNat 64 bs.length - 1#64 = BitVec.ofNat 64 rest0.length := by
        rw [hbs_eq]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      have hadd1 : dataPtr + 1#64 = dataPtr + BitVec.ofNat 64 (bs.length - rest0.length) := by rw [hbs_eq]; simp only [List.length_cons, Nat.add_sub_cancel_left]
      refine Entails.trans ?_ (bm_blk13_after_varint B vtEmpty fnDropEmpty ab hvt_empty (ptsToUninit (ab 0) 160) (AtomSep.bupd_intro _) hdec hbd)
      dsimp only [Val.encodeLE, ptsToU64]; rw [hsub1, hadd1]; sep_perm

end BmLenDelim

/-! ## 3. Unified Top-Level `prost_bytes_merge_vec_gen_atom_ok` (`P038`) -/

theorem prost_bytes_merge_vec_gen_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mErr : MallocngIface onExit pl) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8)) (oldCap : Nat)
    (heapIn : SepProp) (heapOk : Nat → SepProp) (heapErr : SepProp)
    (B : BytesMergeBackend ctx mErr wt vecPtr oldCap bs heapIn heapOk heapErr)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hslow : DecodeVarintSlowOk onExit pl ctx mErr) :
    AbiCallOk onExit (pl.atomAddr prostBytesMergeVecAtom.id) ctx
      (prostBytesMergeVecGenSpec mErr wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
        oldCap heapIn heapOk heapErr) := by
  obtain ⟨vtEmpty, fnDropEmpty, _, _, hvt_empty, _, hfrom_empty, _, hdrop_empty, _⟩ := B.hwireErr.bytes_empty_and_even
  have hLinked := bmProg_linked B bufPtrPtr slicePtr dataPtr dq vtEmpty fnDropEmpty hfrom_empty hdrop_empty hpl hcodecs hrt hslow
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := bmEntrySym) (ccId := 0) (nArgs := 3) (nRets := 1)
    hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with
      | [x0, x1, x2] => ⌜x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ x1 = vecPtr ∧ x2 = bufPtrPtr ∧ bs.length < 2 ^ 62⌝ ∗
          BmVecCapOwn mErr.Block vecPtr .full oldCap oldBs ∗ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ heapIn
      | _ => ⌜False⌝)
    (fun _ rs => bmRetPost mErr wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs oldCap heapOk heapErr rs)
    (fun rb => by simp only [aapcs64GprVals, prostBytesMergeVecGenSpec]; exact Entails.rfl)
    (fun _ _ => by simp only [aapcs64GprVals, prostBytesMergeVecGenSpec, bmRetPost]; exact Entails.rfl)
    (fun xs hLen => by
      match xs with
      | [x0, x1, x2] =>
        dsimp only
        refine Entails.trans (show _ ⊢ ⌜x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ x1 = vecPtr ∧ x2 = bufPtrPtr ∧ bs.length < 2 ^ 62⌝ ∗
            (ctx ∗ BmVecCapOwn mErr.Block vecPtr .full oldCap oldBs ∗ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ heapIn) by sep_perm) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hbs62⟩ => ?_; subst x1; subst x2; unfold ProstBufCursorOwn
        refine Entails.trans (show _ ⊢ ⌜bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
            (ctx ∗ BmVecCapOwn mErr.Block vecPtr .full oldCap oldBs ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full dataPtr ∗
              ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo dataPtr dq bs ∗ heapIn) by sep_perm) ?_
        refine pure_sepConj_elim_left fun ⟨hbpp_bd, hsl_bd, hdata_bd⟩ => ?_; prog_inline; intro ab _hab
        refine Entails.trans (sepConj_mono_right _ (by
          change midAllocaRes arm64V4Arch.logic [{ size := 160, align := 16 }] ab ⊢ _
          rw [ProofLib.Arm64.V5.midAllocaRes_arm64_eq]; dsimp only [ProofLib.Arm64.V4.allocaRes, ProofLib.Arm64.V4.allocaResAux]; exact Entails.rfl)) ?_
        refine Entails.trans (show _ ⊢ ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗ (ctx ∗ ptsToUninit (ab 0) 160 ∗ BmVecCapOwn mErr.Block vecPtr .full oldCap oldBs ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full dataPtr ∗ ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo dataPtr dq bs ∗ heapIn) by sep_cancel) ?_
        refine pure_sepConj_elim_left fun hab => ?_; prog_enter; prog_steps_block; prog_branch
        · have hwtNe : wt ≠ .lengthDelimited := fun h => by subst h; have hbr0 : (!((x0.truncate 32 &&& 255#32) - 2#32 == 0#32)) = true := ‹_›; have h2 := (wmask_ff_eq_two_iff hx0).mpr rfl; bv_solve
          prog_alloca_split (ab 0) into [8, 8, 1, 1, 38, 104]; prog_enter; prog_steps_block
          have hpref : (ptsTo (ab 0 + 8#64) .full (leBytes64 0x8000000000000006#64) ∗ ptsTo (ab 0 + 16#64) .full [x0.truncate 8] ∗ ptsTo (ab 0 + 17#64) .full [2#8]) =
              ptsTo (ab 0 + 8#64) .full (leBytes64 0x8000000000000006#64 ++ [x0.truncate 8, 2#8]) := by
            have ha := ptsTo_append_at (ab 0 + 16#64) [x0.truncate 8] [2#8] (by simp)
            have hb := ptsTo_append_at (ab 0 + 8#64) (leBytes64 0x8000000000000006#64) [x0.truncate 8, 2#8] (by simp [leBytes64])
            simp only [List.length_singleton] at ha; rw [show (ab 0 + 16#64) + 1#64 = ab 0 + 17#64 by bv_solve] at ha
            rw [show (leBytes64 0x8000000000000006#64).length = 8 by simp [leBytes64], show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 by bv_solve] at hb; rw [← hb]; congr 1
          have hl10 : (leBytes64 0x8000000000000006#64 ++ [x0.truncate 8, 2#8]).length = 10 := by simp [leBytes64]
          have hkind : ∀ pad : List (BitVec 8), pad.length = 48 - (leBytes64 0x8000000000000006#64 ++ [x0.truncate 8, 2#8]).length →
              ProstKindNonOwning ((leBytes64 0x8000000000000006#64 ++ [x0.truncate 8, 2#8]) ++ pad) := fun pad hpad => by
            rw [List.append_assoc]; exact prostKindNonOwning_of_word ([x0.truncate 8, 2#8] ++ pad) (by rw [hl10] at hpad; simp; omega) (k := 6) (by omega) rfl
          refine Entails.trans ?_ (bm_blk16_err_from B vtEmpty fnDropEmpty ab (leBytes64 0x8000000000000006#64 ++ [x0.truncate 8, 2#8])
            (by omega) _ (slice16_to_uninit slicePtr dataPtr (BitVec.ofNat 64 bs.length)) (mergeBytes_of_wt_ne bs hwtNe) hkind hab)
          rw [show ab 0 + 8#64 + BitVec.ofNat 64 (leBytes64 0x8000000000000006#64 ++ [x0.truncate 8, 2#8]).length = ab 0 + 18#64 by rw [hl10]; bv_solve,
            show 48 - (leBytes64 0x8000000000000006#64 ++ [x0.truncate 8, 2#8]).length = 38 by rw [hl10], ← hpref]; dsimp only [Val.encodeLE]; sep_cancel
        · have hwtEq : wt = .lengthDelimited := (wmask_ff_eq_two_iff hx0).mp (by have hbr0 : ¬(!((x0.truncate 32 &&& 255#32) - 2#32 == 0#32)) = true := ‹_›; bv_solve)
          subst hwtEq; exact bm_blk1_length_delimited B vtEmpty fnDropEmpty ab hvt_empty ⟨hbpp_bd, hsl_bd, hbs62, hdata_bd, hab⟩
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hLen)

/-! ## 4. `MallocngIface` Instantiation `prost_bytes_merge_vec_atom_ok` (`P038`) -/

private theorem entails_pull_exists {α : Type} {P Q : SepProp} {Φ : α → SepProp} (h : ∀ a, P ∗ Φ a ⊢ Q) : P ∗ (∃ₛ a, Φ a) ⊢ Q := by
  rw [AtomSep.sepConj_comm, AtomSep.sepExists_sepConj_left]
  exact AtomSep.sepExists_elim fun a => Entails.trans (by rw [AtomSep.sepConj_comm]; exact Entails.rfl) (h a)

private theorem pack_mheap_ex {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl)
    {pa sa paMin saMin : Nat} (hpa : paMin ≤ pa) (hsa : saMin ≤ sa) : m.Heap pa sa ⊢ ∃ₛ p s : Nat, ⌜paMin ≤ p ∧ saMin ≤ s⌝ ∗ m.Heap p s := by
  refine Entails.trans ?_ (sepExists_intro _ pa); refine Entails.trans ?_ (sepExists_intro _ sa); exact pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl

private theorem bmDropStep_of_mallocng {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (fnDropEven dataVal slicePtr : BitVec 64) (len paCur saCur paMin saMin : Nat)
    (hpa_min : paMin ≤ paCur + freePhysRefund (len + 0)) (hsa_min : saMin ≤ saCur)
    (hdrop : AbiCallOk onExit fnDropEven ctx (promotableEvenDropInlineCallSpec m.Heap m.Block (48 + m.freeStackNeed) dataVal slicePtr len 0 paCur saCur)) :
    AbiCallOk onExit fnDropEven ctx (bmEvenDropStepSpec (m.Heap paCur saCur) (∃ₛ pa sa : Nat, ⌜paMin ≤ pa ∧ saMin ≤ sa⌝ ∗ m.Heap pa sa)
      m.Block (prostBytesMergeSubStack m) dataVal slicePtr len 0) :=
  AbiCallOk.conseq (prostBytesMergeSubStack_bounds m).2.2.2.2.2.1
    (fun _ => by dsimp only [bmEvenDropStepSpec, promotableEvenDropInlineCallSpec]; apply pure_sepConj_elim_left
                 rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩; exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h6, h5, h7, h8, h9⟩ Entails.rfl)
    (fun _ _ => pack_mheap_ex m hpa_min hsa_min) hdrop

/-- `0-sorry` layout-independent `AbiCallOk` contract for
`prost::encoding::bytes::merge::<Vec<u8>, &mut &[u8]>` (`prostBytesMergeVecAtom`, `P038`, `248i`). -/
theorem prost_bytes_merge_vec_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : DecodeVarintSlowOk onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr prostBytesMergeVecAtom.id) ctx
      (prostBytesMergeVecSpec m wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
        physAvail slotsAvail) := by
  let maxCap := Nat.max 72 (2 * bs.length); let stepPhys := bytesMergeStepPhys maxCap
  let heapOut : SepProp := ∃ₛ pa sa : Nat, ⌜physAvail - 2 * stepPhys ≤ pa ∧ slotsAvail - 72 ≤ sa⌝ ∗ m.Heap pa sa
  have hm72_phys : mallocPhysCost 72 ≤ stepPhys := mallocPhysCost_le_stepPhys (Nat.le_max_left _ _)
  have hm72_slots : mallocSlotsCost 72 ≤ 32 := mallocSlotsCost_le_32 72
  obtain ⟨_, _, vtEven, fnDropEven, _, hvt_even, _, hfrom_even, _, hdrop_even⟩ := hwire.bytes_empty_and_even
  intro rb cap hsp hstack; dsimp only [prostBytesMergeVecSpec]
  refine Reaches.mono_pre (show _ ⊢ ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr ∧
      bs.length < 2 ^ 62 ∧ maxCap ≤ MAX_MALLOC_REQ ∧ 2 * stepPhys ≤ physAvail ∧ 72 ≤ slotsAvail⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ RustVecU8Own m.Block vecPtr .full oldBs ∗
        ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail) by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0_wt, hx1, hx2, hbs62, hmax, hpa_in, hsa_in⟩ => ?_
  have hvec_eq : RustVecU8Own m.Block vecPtr .full oldBs = ∃ₛ oldCap, BmVecCapOwn m.Block vecPtr .full oldCap oldBs := by
    unfold RustVecU8Own BmVecCapOwn; rfl
  refine Reaches.mono_pre (show _ ⊢ (∃ₛ oldCap, BmVecCapOwn m.Block vecPtr .full oldCap oldBs) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
        ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail) by rw [← hvec_eq]; sep_perm) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine Reaches.exists_left fun oldCap => ?_
  let B : BytesMergeBackend ctx m wt vecPtr oldCap bs (m.Heap physAvail slotsAvail) (fun _ => heapOut) heapOut := {
    paErr := physAvail, saErr := slotsAvail, hpaErr := by omega, hsaErr := by omega
    hwireErr := hwire, h_to_err := Entails.rfl, h_from_err := Entails.rfl
    h_err_out := fun _ _ hpa hsa => pack_mheap_ex m (by omega) (by omega)
    h_zero_heap := pack_mheap_ex m (by omega) (by omega)
    pos_plan := fun _ len rest hdec hlen_ne hlen_le => by
      obtain ⟨_, hrest_drop⟩ := drop_offset_of_decodeVarint_some hdec
      have hr_le : rest.length ≤ bs.length := by rw [hrest_drop, List.length_drop]; omega
      have hlen_pos : 1 ≤ len.toNat := by by_contra h0; apply hlen_ne; apply BitVec.eq_of_toNat_eq; change len.toNat = 0; omega
      have hlen_maxCap : len.toNat ≤ maxCap := Nat.le_trans (by omega : len.toNat ≤ 2 * bs.length) (Nat.le_max_right _ _)
      have h2len_maxCap : 2 * len.toNat ≤ maxCap := Nat.le_trans (by omega : 2 * len.toNat ≤ 2 * bs.length) (Nat.le_max_right _ _)
      have hlen_max : len.toNat ≤ MAX_MALLOC_REQ := Nat.le_trans hlen_maxCap hmax
      have hpa1_cost : mallocPhysCost len.toNat ≤ stepPhys := mallocPhysCost_le_stepPhys hlen_maxCap
      have hsa1_cost : mallocSlotsCost len.toNat ≤ 32 := mallocSlotsCost_le_32 _
      let pa1 := physAvail - mallocPhysCost len.toNat; let sa1 := slotsAvail - mallocSlotsCost len.toNat
      have halloc_step : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
          (bmAllocStepSpec m.Block (prostBytesMergeSubStack m) len.toNat (m.Heap physAvail slotsAvail) (fun _ => m.Heap pa1 sa1)) := by
        refine abiCallOk_conseq_with_pre (rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm)
          (by dsimp only [bmAllocStepSpec, rdlAllocSpec]; have := (prostBytesMergeSubStack_bounds m).2.1; omega)
          (φ := fun rb' => rb'.x0 = BitVec.ofNat 64 len.toNat ∧ rb'.x1 = 1#64) (fun _ => AtomSep.sepConj_elim_left _ _)
          (fun rb' hrb' => by
            dsimp only [bmAllocStepSpec, rdlAllocSpec]; apply pure_sepConj_elim_left; intro _
            rw [show rb'.x0.toNat = len.toNat by rw [hrb'.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len.toNat < 2 ^ 64)],
              show rb'.x1.toNat = 1 by rw [hrb'.2]; rfl]
            exact pure_sepConj_intro_left ⟨hlen_pos, hlen_max, by omega, hlen_pos, by omega, by omega⟩ Entails.rfl)
          (fun rb' _ hrb' => by
            dsimp only [bmAllocStepSpec, rdlAllocSpec, pa1, sa1]
            rw [show rb'.x0.toNat = len.toNat by rw [hrb'.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len.toNat < 2 ^ 64)]]
            exact pure_sepConj_elim_left fun ⟨h1, h2, _, h4⟩ => pure_sepConj_intro_left ⟨h1, h2, h4⟩ Entails.rfl)
      exact {
        vtEven := vtEven, fnDropEven := fnDropEven, hvt_even := hvt_even, hfrom_even := hfrom_even
        heapMid1 := fun _ => m.Heap pa1 sa1, halloc_step := halloc_step
        append_ops := fun allocPtr _ _ _ => by
          by_cases hlt : oldCap < len.toNat
          · have hnew_le : rawVecGrowCapGen 1 oldCap len.toNat ≤ maxCap := rawVecGrowCapGen_le_of_bounds (by omega) (by omega)
              (Nat.le_trans (by decide +kernel : rawVecMinNonZeroCap 1 ≤ 72) (Nat.le_max_left _ _))
            have hnew63 : rawVecGrowCapGen 1 oldCap len.toNat < 2 ^ 63 := by
              have : MAX_MALLOC_REQ < 2 ^ 63 := by unfold MAX_MALLOC_REQ; decide +kernel
              omega
            let newCap := rawVecGrowCapGen 1 oldCap len.toNat
            let pa2 := if oldCap = 0 then pa1 - mallocPhysCost newCap else pa1 - reallocPhysCost (1 * newCap) + freePhysRefund (1 * oldCap)
            let sa2 := if oldCap = 0 then sa1 - mallocSlotsCost newCap else sa1 - reallocSlotsCost (1 * newCap)
            have hpa2_ge : physAvail - 2 * stepPhys ≤ pa2 := by
              dsimp only [pa2, pa1, newCap]; split
              · have := mallocPhysCost_le_stepPhys hnew_le; omega
              · rw [Nat.one_mul]; have := reallocPhysCost_le_stepPhys hnew_le; omega
            have hsa2_ge : slotsAvail - 72 ≤ sa2 := by
              dsimp only [sa2, sa1, newCap]; split
              · have := mallocSlotsCost_le_32 (rawVecGrowCapGen 1 oldCap len.toNat); omega
              · rw [Nat.one_mul]; have := reallocSlotsCost_le_36 (rawVecGrowCapGen 1 oldCap len.toNat); omega
            exact .grow hlt hnew63 (m.Heap pa2 sa2)
              (fun oldPtr hvec16 _ holdNe _ => bmReserveStep_of_mallocng m vecPtr oldPtr oldCap len.toNat maxCap pa1 sa1
                hlt h2len_maxCap hmax (Nat.le_max_left _ _) hvec16 holdNe (by omega) (by omega) hpl halloc hrt hm)
              (bmDropStep_of_mallocng m fnDropEven (allocPtr ||| 1#64) (allocPtr + len) len.toNat pa2 sa2
                (physAvail - 2 * stepPhys) (slotsAvail - 72) (by omega) hsa2_ge (hdrop_even (allocPtr ||| 1#64) (allocPtr + len) len.toNat 0 pa2 sa2))
          · exact .fits (by omega) (bmDropStep_of_mallocng m fnDropEven (allocPtr ||| 1#64) (allocPtr + len) len.toNat pa1 sa1
              (physAvail - 2 * stepPhys) (slotsAvail - 72) (by omega) (by omega) (hdrop_even (allocPtr ||| 1#64) (allocPtr + len) len.toNat 0 pa1 sa1)) }
  }
  have hgen := prost_bytes_merge_vec_gen_atom_ok m wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs oldCap
    (m.Heap physAvail slotsAvail) (fun _ => heapOut) heapOut B hpl hcodecs hrt hslow rb cap hsp hstack
  dsimp only [prostBytesMergeVecGenSpec] at hgen
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hgen)
  · exact Entails.trans (pure_sepConj_intro_left
      (φ := BitVec.truncate 8 rb.x0 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr ∧ bs.length < 2 ^ 62)
      ⟨hx0_wt, hx1, hx2, hbs62⟩ Entails.rfl) (by sep_perm)
  · intro pc'
    refine sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    cases mergeBytes wt bs with
    | none =>
      dsimp only [heapOut]; repeat rw [← AtomSep.sepConj_assoc]
      refine entails_pull_exists fun pa => entails_pull_exists fun sa => ?_
      refine Entails.trans ?_ (sepExists_intro _ pa); refine Entails.trans ?_ (sepExists_intro _ sa); sep_perm
    | some p =>
      obtain ⟨valBs, bs'⟩ := p; dsimp only [heapOut]; apply pure_sepConj_elim_left; intro hx0'
      repeat rw [← AtomSep.sepConj_assoc]
      refine entails_pull_exists fun pa => entails_pull_exists fun sa => ?_
      rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpa_o, hsa_o⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ pa); refine Entails.trans ?_ (sepExists_intro _ sa)
      refine pure_sepConj_intro_left ⟨hx0', hpa_o, hsa_o⟩ ?_
      sep_rw [bmVecCapOwn_to_own (block := m.Block) (hdrPtr := vecPtr) (bs := valBs)]; sep_perm

end LibsignalBinary.Proofs.Protocol.CodecsProst12
