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
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeRawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallDeserPool3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstBytes1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergePos
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a

/-!
# `libsignal_cli_handshake` `prost::encoding::bytes::merge` Contract (`Cli.HandshakeDecryptPrekeyPrev1b`)

Proves `handshake_bytes_merge_fresh_nonempty_ok` (`handshakeBytesMergeFreshSpec`) for
`handshakeBytesMergeAtom` (`263i`) on canonical length-delimited `encodeVarint (BitVec.ofNat 64 payload.length) ++ (payload ++ rest)`
(`1 ≤ payload.length`) into a freshly zero-initialized `Vec<u8>` (`cap = 0`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 ptsToUninit StackBelow regsOwn Reaches sepConj_assoc sepConj_mono_left
  sepConj_mono_right pure_sepConj_intro_left pure_sepConj_elim_left ptsTo_append bupd_intro)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost freePhysRefund)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (rustAllocSym rdlAllocSpec
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open VerifiedLibraries.RustStd.Pure (rawVecGrowCap rawVecGrowCap_ge_req rawVecGrowCap_ge_eight)
open CryptoVerification.LibsignalProtoCodec (encodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym bytesFromVecSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProstDecodeErrorInnerOwn RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire VecU8HeaderOwn BytesValOwn decodeVarintSlowCallSpec
  bytesFromVecEvenCallSpec bytesFromVecEvenCallSpec_frameX16 bytesFromVecEvenCallSpec_frameX30
  promotableEvenDropInlineCallSpec promotableEvenDropInlineCallSpec_frameX16 promotableEvenDropInlineCallSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeBytesMergeAtom handshakeDoReserveAtom
  hrm_ctx_bytes_merge hrm_memcpy_uninit_ok max_malloc_req_lt_pow63 getLsbD_63_false_of_toNat_lt reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.HandshakeRawVec (handshakeDoReserveFreshSpec handshake_do_reserve_fresh_ok
  handshakeDoReserveFreshSpec_frameX16 handshakeDoReserveFreshSpec_frameX30)
open LibsignalBinary.Proofs.Cli.SmallDeserPool3 (DESER_SMALL_ALLOC_PHYS DESER_SMALL_ALLOC_SLOTS
  rdlAllocSmall64Spec handshakeDoReserveSmall64Spec rawVecGrowCap_zero_le_64 handshake_do_reserve_small64_ok)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (CliProstBufCursorOwn ptsToU64_pair_eq reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Cli.ParseProstBytes1 (cliBytesMergeSubStack cliBytesMergeSubStack_bounds
  bytesMut_data_props csel_min_eq_left csel_zero_min_eq_zero even_ptr_lsb_false even_ptr_or1_props sp_off_eq sp_sub224_bound
  bv_add_ofNat_assoc uninit_split_at BytesMergeSavedRegs bmSavedRegs_step bmSavedRegs_after_call BytesMergeSavedArea csp_of_epilogue
  reaches_with_vtable_slot reaches_drop_vtable_slot pack_rustVecU8Own bm_scratch_split bm_reaches_forget_scratch
  reaches_forget_pair_u64 reaches_prep_vec88 reaches_pair_u64 reaches_set_x23)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergePos (reaches_forget_ptsTo_keep_front)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (encodeVarint_length_bounds bytesMergeFreshPhys bytesMergeFreshSlots)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a (
  handshakeDecodeVarintEncodeSpec_frameX16 handshakeDecodeVarintEncodeSpec_frameX30 handshake_decode_varint_encode_ok)

attribute [local irreducible] cliBytesMergeSubStack

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  bytesFromVecEvenCallSpec_frameX16 bytesFromVecEvenCallSpec_frameX30
  promotableEvenDropInlineCallSpec_frameX16 promotableEvenDropInlineCallSpec_frameX30
  handshakeDoReserveFreshSpec_frameX16 handshakeDoReserveFreshSpec_frameX30
  handshakeDecodeVarintEncodeSpec_frameX16 handshakeDecodeVarintEncodeSpec_frameX30

/-! ## 1. Framing Helpers & `handshakeBytesMergeFreshSpec` -/

private def callRetRegs {r0 r1 : MachineRegs} (_ : CalleeSavedPreserved r0 r1) : MachineRegs := r1

private theorem reaches_stack_bound {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {cap : Nat} {P F : SepProp} {post : BitVec 64 → SepProp}
    (hextract : P ⊢ StackBelow sp cap ∗ F)
    (hk : cap ≤ sp.toNat → Reaches onExit pc (StackBelow sp cap ∗ F) post) :
    Reaches onExit pc P post := by
  have hdup : StackBelow sp cap ⊢ ⌜cap ≤ sp.toNat⌝ ∗ StackBelow sp cap := by
    unfold StackBelow
    exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left h
      (pure_sepConj_intro_left h Entails.rfl)
  exact Reaches.mono_pre
    (Entails.trans hextract (Entails.trans (sepConj_mono_left F hdup) (by sep_perm)))
    (Reaches.pure_left hk)

private theorem reaches_cursor_bounds {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {bufPtrPtr slicePtr dataPtr : BitVec 64} {bs : List (BitVec 8)}
    {P F : SepProp} {post : BitVec 64 → SepProp}
    (hextract : P ⊢ CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ F)
    (hk : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 → slicePtr.toNat + 16 ≤ 2 ^ 64 →
      dataPtr.toNat + bs.length ≤ 2 ^ 64 →
      Reaches onExit pc (CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ F) post) :
    Reaches onExit pc P post := by
  have hdup : CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ⊢
      ⌜bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
        dataPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs := by
    unfold CliProstBufCursorOwn
    exact pure_sepConj_elim_left fun h =>
      pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)
  exact Reaches.mono_pre
    (Entails.trans hextract (Entails.trans (sepConj_mono_left F hdup) (Entails.of_eq (sepConj_assoc _ _ _))))
    (Reaches.pure_left fun h => hk h.1 h.2.1 h.2.2)

private theorem trunc32_ze64_and_ff000000ff (x : BitVec 64) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x) &&& 0xff000000ff#64) =
      BitVec.zeroExtend 32 (BitVec.truncate 8 x) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  dsimp only [BitVec.truncate, BitVec.zeroExtend]
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  by_cases hi8 : i < 8
  · have hm : (0xff000000ff#64 : BitVec 64).getLsbD i = true := by revert i; decide
    simp [hi, hi8, hm, show i < 64 by omega]
  · have hm : (0xff000000ff#64 : BitVec 64).getLsbD i = false := by
      have hi32 : i < 32 := hi; revert i; decide
    simp [hi, hi8, hm]

private theorem reaches_split_pair_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp}
    (p a b : BitVec 64) {p8 : BitVec 64} {post : BitVec 64 → SepProp} (hp8 : p + 8#64 = p8)
    (hextract : rest ⊢ ptsTo p .full (leBytes64 a ++ leBytes64 b) ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ ((ptsToU64 p .full a ∗ ptsToU64 p8 .full b) ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hextract)) ?_
  rw [ptsToU64_pair_eq p a b, hp8]; exact hk

/-- `AbiSpec` for `handshakeBytesMergeAtom` (`263i`) decoding canonical
`encodeVarint (BitVec.ofNat 64 payload.length) ++ (payload ++ rest)` (`1 ≤ payload.length`)
into an initially empty `Vec<u8>` header (`cap = 0`, `oldPtr`, `len = 0`) at `vecPtr`. -/
@[expose] def handshakeBytesMergeFreshSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (vecPtr oldPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (payload rest : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 224 + cliBytesMergeSubStack m
  pre := fun rb =>
    let vBs := encodeVarint (BitVec.ofNat 64 payload.length); let bs := vBs ++ (payload ++ rest)
    ⌜rb.x0.truncate 8 = 2#8 ∧ rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      1 ≤ payload.length ∧ bs.length < 2 ^ 62 ∧ rawVecGrowCap 0 payload.length ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail ∧
      bytesMergeFreshPhys payload.length ≤ physAvail ∧ bytesMergeFreshSlots payload.length ≤ slotsAvail⌝ ∗
    ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗ ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
    CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    let vBs := encodeVarint (BitVec.ofNat 64 payload.length); let bs := vBs ++ (payload ++ rest)
    ⌜rb'.x0 = 0#64⌝ ∗ RustVecU8Own m.Block vecPtr .full payload ∗
    CliProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (vBs.length + payload.length)) rest ∗
    ptsTo dataPtr dq bs ∗ m.Heap (physAvail - bytesMergeFreshPhys payload.length) (slotsAvail - bytesMergeFreshSlots payload.length)

@[simp] theorem handshakeBytesMergeFreshSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (vp op bp sp dp : BitVec 64) (dq : Dfrac) (pld rst : List (BitVec 8)) (pa sa : Nat) :
    (handshakeBytesMergeFreshSpec m vp op bp sp dp dq pld rst pa sa).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem handshakeBytesMergeFreshSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (vp op bp sp dp : BitVec 64) (dq : Dfrac) (pld rst : List (BitVec 8)) (pa sa : Nat) :
    (handshakeBytesMergeFreshSpec m vp op bp sp dp dq pld rst pa sa).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def handshakeBytesMergeSmall64Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (vecPtr oldPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (payload rest : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 224 + cliBytesMergeSubStack m
  pre := fun rb =>
    let vBs := encodeVarint (BitVec.ofNat 64 payload.length)
    let bs := vBs ++ (payload ++ rest)
    ⌜rb.x0.truncate 8 = 2#8 ∧ rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr ∧
      vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ 1 ≤ payload.length ∧ payload.length ≤ 64 ∧
      bs.length < 2 ^ 62 ∧ mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail ∧
      4424 ≤ physAvail ∧ 4 ≤ slotsAvail⌝ ∗
    ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
    ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
    CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    let vBs := encodeVarint (BitVec.ofNat 64 payload.length)
    let bs := vBs ++ (payload ++ rest)
    ⌜rb'.x0 = 0#64⌝ ∗ RustVecU8Own m.Block vecPtr .full payload ∗
    CliProstBufCursorOwn bufPtrPtr slicePtr
      (dataPtr + BitVec.ofNat 64 (vBs.length + payload.length)) rest ∗
    ptsTo dataPtr dq bs ∗ m.Heap (physAvail - 4424) (slotsAvail - 4)

@[simp] theorem handshakeBytesMergeSmall64Spec_frameX16 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (vecPtr oldPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (payload rest : List (BitVec 8)) (pa sa : Nat) :
    (handshakeBytesMergeSmall64Spec m vecPtr oldPtr bufPtrPtr slicePtr dataPtr dq payload rest pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem handshakeBytesMergeSmall64Spec_frameX30 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (vecPtr oldPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (payload rest : List (BitVec 8)) (pa sa : Nat) :
    (handshakeBytesMergeSmall64Spec m vecPtr oldPtr bufPtrPtr slicePtr dataPtr dq payload rest pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private def bmAllocSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (targetReq pa sa : Nat) (c1P c1S : Nat → Nat) : AbiSpec where
  stackNeed := m.mallocStackNeed
  pre := fun rb => ⌜rb.x0.toNat = targetReq ∧ rb.x1 = 1#64⌝ ∗ m.Heap pa sa
  post := fun rb rb' =>
    let ptr := rb'.x0; let req := rb.x0.toNat
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap (pa - c1P req) (sa - c1S req)

@[simp] private theorem bmAllocSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (req pa sa : Nat) (c1P c1S : Nat → Nat) :
    (bmAllocSpec m req pa sa c1P c1S).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] private theorem bmAllocSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (req pa sa : Nat) (c1P c1S : Nat → Nat) :
    (bmAllocSpec m req pa sa c1P c1S).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private def bmReserveSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (targetReq pa1 sa1 : Nat) (c2P c2S : Nat → Nat) : AbiSpec where
  stackNeed := 112 + m.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1.toNat + rb.x2.toNat = targetReq ∧ selfPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ m.Heap pa1 sa1
  post := fun rb _ =>
    let newCap := rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat)
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newCap ∗ m.Block newPtr newCap ∗ m.Heap (pa1 - c2P newCap) (sa1 - c2S newCap)

@[simp] private theorem bmReserveSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (req pa1 sa1 : Nat) (c2P c2S : Nat → Nat) :
    (bmReserveSpec m selfPtr oldPtr req pa1 sa1 c2P c2S).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] private theorem bmReserveSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (req pa1 sa1 : Nat) (c2P c2S : Nat → Nat) :
    (bmReserveSpec m selfPtr oldPtr req pa1 sa1 c2P c2S).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

attribute [local simp] bmAllocSpec_frameX16 bmAllocSpec_frameX30 bmReserveSpec_frameX16 bmReserveSpec_frameX30

private abbrev HsBytesGenPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (payload rest : List (BitVec 8)) (paEnd saEnd : Nat) (rb : MachineRegs) :
    BitVec 64 → SepProp := fun pc' =>
  ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
    ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb.sp (224 + cliBytesMergeSubStack m) ∗
    (⌜rb'.x0 = 0#64⌝ ∗ RustVecU8Own m.Block vecPtr .full payload ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 ((encodeVarint (BitVec.ofNat 64 payload.length)).length + payload.length)) rest ∗
      ptsTo dataPtr dq (encodeVarint (BitVec.ofNat 64 payload.length) ++ (payload ++ rest)) ∗
      m.Heap paEnd saEnd)

/-! ## 2. Stage 2 (`+0x1f4..+0x280`): Reserve Fresh + Copy-Out + Drop `Bytes` -/

set_option maxHeartbeats 400000 in
private theorem hs_bytes_merge_out_at_1f4 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r2 : MachineRegs}
    (m : MallocngIface onExit pl) (vtEven fnDropEven : BitVec 64)
    (hvt_even : ctx ⊢ ptsToU64 (vtEven + 32#64) .discarded fnDropEven)
    (hdrop_even : ∀ dataVal slicePtr off len physAvail slotsAvail,
      AbiCallOk onExit fnDropEven ctx
        (promotableEvenDropInlineCallSpec m.Heap m.Block (48 + m.freeStackNeed)
          dataVal slicePtr off len physAvail slotsAvail))
    (vecPtr oldPtr bufPtrPtr slicePtr dataPtr allocPtr : BitVec 64)
    (dq : Dfrac) (payload rest : List (BitVec 8)) (pa sa paSub saSub : Nat)
    (c1P c1S c2P c2S : Nat → Nat)
    (hres_call : AbiCallOk onExit (pl.atomAddr handshakeDoReserveAtom.id) ctx
      (bmReserveSpec m vecPtr oldPtr payload.length (pa - c1P payload.length) (sa - c1S payload.length) c2P c2S))
    (hpa_end : pa - paSub ≤ pa - c1P payload.length - c2P (rawVecGrowCap 0 payload.length) + freePhysRefund (payload.length + 0))
    (hsa_end : sa - saSub ≤ sa - c1S payload.length - c2S (rawVecGrowCap 0 payload.length))
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + cliBytesMergeSubStack m ≤ rb.sp.toNat)
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64)
    (hpos : 1 ≤ payload.length) (hmax : rawVecGrowCap 0 payload.length ≤ MAX_MALLOC_REQ)
    (hallocNe : allocPtr ≠ 0#64) (hallocEven : allocPtr.getLsbD 0 = false)
    (hallocBd : allocPtr.toNat + payload.length ≤ 2 ^ 64)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hs : BytesMergeSavedRegs rb r2) (hx19 : r2.x19 = vecPtr) (hx23 : r2.x23 = 0#64) :
    let vBs := encodeVarint (BitVec.ofNat 64 payload.length)
    let bs := vBs ++ (payload ++ rest)
    let len := BitVec.ofNat 64 payload.length
    Reaches onExit (pl.atomAddr handshakeBytesMergeAtom.id + 0x1f4#64)
      (ctx ∗ regsOwn r2 ∗ BytesMergeSavedArea rb (cliBytesMergeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 56 ∗
        ptsToUninit (rb.sp - 224#64 + 56#64) 16 ∗ ptsToUninit (rb.sp - 224#64 + 72#64) 16 ∗
        ptsToU64 (rb.sp - 224#64 + 88#64) .full len ∗
        ptsToU64 (rb.sp - 224#64 + 96#64) .full allocPtr ∗
        ptsToU64 (rb.sp - 224#64 + 104#64) .full len ∗
        ptsTo (rb.sp - 224#64 + 112#64) .full (leBytes64 vtEven ++ leBytes64 allocPtr) ∗
        ptsToU64 (rb.sp - 224#64 + 128#64) .full len ∗
        ptsToU64 (rb.sp - 224#64 + 136#64) .full (allocPtr ||| 1#64) ∗
        ptsToUninit (rb.sp - 224#64 + 144#64) 8 ∗ ptsToUninit (rb.sp - 224#64 + 152#64) 8 ∗
        ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
        ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
        ptsTo allocPtr .full payload ∗ m.Block allocPtr payload.length ∗
        CliProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (vBs.length + payload.length)) rest ∗
        ptsTo dataPtr dq bs ∗ m.Heap (pa - c1P payload.length) (sa - c1S payload.length))
      (HsBytesGenPost m vecPtr bufPtrPtr slicePtr dataPtr dq payload rest (pa - paSub) (sa - saSub) rb) := by
  intro vBs bs len
  have hcode : ctx ⊢ CodeAtomLoaded handshakeBytesMergeAtom pl := hrm_ctx_bytes_merge hctx
  have hv2a8 := hpl.no_veneers handshakeBytesMergeAtom.id 0x2a8
  have hv244 := hpl.no_veneers handshakeBytesMergeAtom.id 0x244
  have hsp0_224 : (rb.sp - 224#64).toNat + 224 ≤ 2 ^ 64 := sp_sub224_bound hsp224
  have hres_stack : 112 + m.mallocStackNeed ≤ cliBytesMergeSubStack m :=
    (cliBytesMergeSubStack_bounds m).2.2.2.1
  have hdrop_stack : 48 + m.freeStackNeed ≤ cliBytesMergeSubStack m :=
    (cliBytesMergeSubStack_bounds m).2.2.2.2.2.1
  have hnew_ge : payload.length ≤ rawVecGrowCap 0 payload.length := rawVecGrowCap_ge_req 0 payload.length
  have hnew_ge8 : 8 ≤ rawVecGrowCap 0 payload.length := rawVecGrowCap_ge_eight 0 payload.length
  have hnew63 : rawVecGrowCap 0 payload.length < 2 ^ 63 := Nat.lt_of_le_of_lt hmax max_malloc_req_lt_pow63
  have hlen63 : payload.length < 2 ^ 63 := by omega
  have hlen_toNat : len.toNat = payload.length := by
    dsimp only [len]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlen_ne : len ≠ 0#64 := by
    intro hz; have ht := congrArg BitVec.toNat hz; rw [hlen_toNat] at ht; change payload.length = 0 at ht; omega
  rcases sp_off_eq (rb.sp - 224#64) with ⟨_, _, _, _, _, _, h88_8, _, _, _, _⟩
  dsimp only [BytesMergeSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show r2 = { r2 with
      x19 := vecPtr, x23 := 0#64, x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r2; dsimp at hx19 hx23 hsp_r hx29_r; subst hx19 hx23 hsp_r hx29_r; rfl]
  sym_steps; sym_branch hblo_dead
  · exfalso; simp [BitVec.not_lt_zero] at hblo_dead
  · sym_steps; sym_branch hbhi_cap
    · sym_steps
      have h0_sub : (len - 0#64).toNat = payload.length := by rw [BitVec.sub_zero, hlen_toNat]
      have hres1 : 0 + len.toNat = payload.length := by rw [Nat.zero_add, hlen_toNat]
      have hres2 : vecPtr.toNat + 16 ≤ 2 ^ 64 := by omega
      sym_call hres_call
      have hcs_res : CalleeSavedPreserved _ _ := ‹_›
      have hs_res := bmSavedRegs_after_call hs hcs_res
      sym_open_inv as ⟨dstPtr, hdstNe, _, _, hdstBd⟩
      simp only [Nat.zero_add, hlen_toNat] at hdstBd ⊢
      let newCap := rawVecGrowCap 0 payload.length
      sym_steps; sym_branch hbls_fit
      · sym_branch hcbz_len
        · exfalso; exact hlen_ne (eq_of_beq hcbz_len)
        · have hd0 : ptsToUninit dstPtr newCap = ptsToUninit (dstPtr + 0#64) (newCap - 0) := by
            rw [BitVec.add_zero, Nat.sub_zero]
          rw [hd0, uninit_split_at dstPtr 0 payload.length newCap (by dsimp [newCap]; omega) hdstBd, BitVec.add_zero]
          sym_steps
          have hm_out := hrm_memcpy_uninit_ok (onExit := onExit) .full payload hpl hctx
          have hpure_mout :
              payload.length = (len - 0#64).toNat ∧
              (dstPtr + 0#64).toNat + (len - 0#64).toNat ≤ 2 ^ 64 ∧
              (allocPtr + 0#64).toNat + (len - 0#64).toNat ≤ 2 ^ 64 := by
            rw [BitVec.add_zero, BitVec.add_zero, h0_sub]; exact ⟨rfl, by omega, hallocBd⟩
          rcases hpure_mout with ⟨hmout1, hmout2, hmout3⟩
          sym_call hm_out
          have hcs_m : CalleeSavedPreserved _ _ := ‹_›
          have hs_m := bmSavedRegs_after_call hs_res hcs_m
          sym_open_inv as ⟨_⟩
          sym_steps to 0x254
          refine reaches_forget_ptsTo_keep_front allocPtr payload payload.length rfl
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_with_vtable_slot hvt_even ?_
          sym_steps
          apply reaches_drop_vtable_slot
          have hor1 := even_ptr_or1_props hallocEven
          have h_u : ptsToUninit allocPtr payload.length ⊢
              ptsToUninit ((allocPtr ||| 1#64) &&& 0xfffffffffffffffe#64) (payload.length + 0) := by
            rw [hor1.2, Nat.add_zero]; exact Entails.rfl
          have h_b : m.Block allocPtr payload.length ⊢
              m.Block ((allocPtr ||| 1#64) &&& 0xfffffffffffffffe#64) (payload.length + 0) := by
            rw [hor1.2, Nat.add_zero]; exact Entails.rfl
          refine Reaches.mono_pre (by sep_rw [h_u]; sep_rw [h_b]; exact Entails.rfl) ?_
          let paAfter := pa - c1P payload.length - c2P newCap
          let saAfter := sa - c1S payload.length - c2S newCap
          have hdrop_call := hdrop_even (allocPtr ||| 1#64) (allocPtr + len) payload.length 0 paAfter saAfter
          have hdrop2 : allocPtr + len = ((allocPtr ||| 1#64) &&& 0xfffffffffffffffe#64) + BitVec.ofNat 64 payload.length := by
            rw [hor1.2]
          have hdrop3 : (0#64 : BitVec 64) = BitVec.ofNat 64 0 := rfl
          have hdrop4 : (allocPtr ||| 1#64).getLsbD 0 = true := hor1.1
          have hdrop5 : ((allocPtr ||| 1#64) &&& 0xfffffffffffffffe#64) ≠ 0#64 := by rw [hor1.2]; exact hallocNe
          have hdrop7 : 1 ≤ payload.length + 0 := by omega
          have hdrop8 : payload.length + 0 < 2 ^ 63 := by omega
          have hdrop9 : ((allocPtr ||| 1#64) &&& 0xfffffffffffffffe#64).toNat + (payload.length + 0) ≤ 2 ^ 64 := by
            rw [hor1.2, Nat.add_zero]; exact hallocBd
          sym_call hdrop_call
          have hcs_drop : CalleeSavedPreserved _ _ := ‹_›
          have hs_drop := bmSavedRegs_after_call hs_m hcs_drop
          sym_steps
          refine reaches_pair_u64 (rb.sp - 224#64 + 88#64) len allocPtr h88_8 (by sep_frame; exact Entails.rfl) ?_
          have h128_8 : (rb.sp - 224#64 + 128#64) + 8#64 = rb.sp - 224#64 + 136#64 := by rw [BitVec.add_assoc]; rfl
          refine reaches_pair_u64 (rb.sp - 224#64 + 128#64) len (allocPtr ||| 1#64) h128_8 (by sep_frame; exact Entails.rfl) ?_
          refine bm_reaches_forget_scratch (rb.sp - 224#64)
            (leBytes64 len ++ leBytes64 allocPtr) (leBytes64 len)
            (leBytes64 vtEven ++ leBytes64 allocPtr) (leBytes64 len ++ leBytes64 (allocPtr ||| 1#64))
            (leBytes64 0#64) (by omega) (by simp [leBytes64]) (by simp [leBytes64])
            (by simp [leBytes64]) (by simp [leBytes64]) (by simp [leBytes64])
            (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
          sym_stack_free
          sym_bind_regs rEnd
          refine Carbon.Reaches.ret (Q := fun rb' =>
            StackBelow rb.sp (224 + cliBytesMergeSubStack m) ∗
            (⌜rb'.x0 = 0#64⌝ ∗ RustVecU8Own m.Block vecPtr .full payload ∗
              CliProstBufCursorOwn bufPtrPtr slicePtr
                (dataPtr + BitVec.ofNat 64 (vBs.length + payload.length)) rest ∗
              ptsTo dataPtr dq bs ∗ m.Heap (pa - paSub) (sa - saSub)))
            rfl (csp_of_epilogue (rEnd := rEnd) hs_drop) ?_
          refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
            (pure_sepConj_intro_left rfl Entails.rfl)))
          have hmono := m.Heap_mono hpa_end hsa_end
          have h0_nat : 0 + payload.length = payload.length := Nat.zero_add _
          rw [h0_nat, Nat.add_comm (cliBytesMergeSubStack m) 224]
          have hpack := pack_rustVecU8Own m.Block vecPtr dstPtr newCap payload
            (by omega) hvec24 hnew_ge hnew63 hdstNe hdstBd
          sep_rw [hpack]; sep_rw [hmono]; sep_frame
      · exfalso
        have hnot : ¬ (len - 0#64 ≤ BitVec.ofNat 64 newCap - 0#64) := by simpa using hbls_fit
        apply hnot
        rw [BitVec.sub_zero, BitVec.sub_zero, BitVec.le_def, hlen_toNat,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newCap < 2 ^ 64)]
        exact hnew_ge
    · exfalso
      have hnot : ¬ (0#64 < len - 0#64) := by simpa using hbhi_cap
      apply hnot
      rw [BitVec.sub_zero, BitVec.lt_def, hlen_toNat]; change 0 < payload.length; exact hpos

/-! ## 3. Top-Level `handshake_bytes_merge_fresh_nonempty_ok` & `small64` Variant (`+0x00..+0x1f4`) -/

set_option maxHeartbeats 400000 in
private theorem handshake_bytes_merge_gen_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (vecPtr oldPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (payload rest : List (BitVec 8)) (physAvail slotsAvail paSub saSub : Nat)
    (c1P c1S c2P c2S : Nat → Nat) (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hx0_wt : rb.x0.truncate 8 = 2#8) (hx1 : rb.x1 = vecPtr) (hx2 : rb.x2 = bufPtrPtr)
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hpos : 1 ≤ payload.length)
    (hbs62 : (encodeVarint (BitVec.ofNat 64 payload.length) ++ (payload ++ rest)).length < 2 ^ 62)
    (hmax : rawVecGrowCap 0 payload.length ≤ MAX_MALLOC_REQ)
    (hp72 : mallocPhysCost 72 ≤ physAvail) (hs72 : mallocSlotsCost 72 ≤ slotsAvail)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hrt : RuntimeSatisfiesModule pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : ∀ p s d dqO dqD b pa sa,
      AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
        (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
          (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
          (fun kindBs boxPtr =>
            ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
            m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (ha_call : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (bmAllocSpec m payload.length physAvail slotsAvail c1P c1S))
    (hres_call : AbiCallOk onExit (pl.atomAddr handshakeDoReserveAtom.id) ctx
      (bmReserveSpec m vecPtr oldPtr payload.length (physAvail - c1P payload.length) (slotsAvail - c1S payload.length) c2P c2S))
    (hpa_end : physAvail - paSub ≤ physAvail - c1P payload.length - c2P (rawVecGrowCap 0 payload.length) + freePhysRefund (payload.length + 0))
    (hsa_end : slotsAvail - saSub ≤ slotsAvail - c1S payload.length - c2S (rawVecGrowCap 0 payload.length)) :
    let bs := encodeVarint (BitVec.ofNat 64 payload.length) ++ (payload ++ rest)
    Reaches onExit (pl.atomAddr handshakeBytesMergeAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (224 + cliBytesMergeSubStack m) ∗
        (ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
          ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
          CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
          ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail))
      (HsBytesGenPost m vecPtr bufPtrPtr slicePtr dataPtr dq payload rest (physAvail - paSub) (slotsAvail - saSub) rb) := by
  intro bs
  have hcode : ctx ⊢ CodeAtomLoaded handshakeBytesMergeAtom pl := hrm_ctx_bytes_merge hctx
  have hv30 := hpl.no_veneers handshakeBytesMergeAtom.id 0x30
  have hvb4 := hpl.no_veneers handshakeBytesMergeAtom.id 0xb4
  have hvc8 := hpl.no_veneers handshakeBytesMergeAtom.id 0xc8
  have hv164 := hpl.no_veneers handshakeBytesMergeAtom.id 0x164
  have hv1f0 := hpl.no_veneers handshakeBytesMergeAtom.id 0x1f0
  obtain ⟨_, _, vtEven, fnDropEven, _, hvt_even, _, hfrom_even, _, hdrop_even⟩ := hwire.bytes_empty_and_even
  have hsub_dec : 160 + m.mallocStackNeed ≤ cliBytesMergeSubStack m := (cliBytesMergeSubStack_bounds m).2.2.1
  have halloc_stack : m.mallocStackNeed ≤ cliBytesMergeSubStack m := (cliBytesMergeSubStack_bounds m).2.2.2.2.2.2
  have hfrom_stack : 48 ≤ cliBytesMergeSubStack m := (cliBytesMergeSubStack_bounds m).1
  subst hx1 hx2
  let vBs := encodeVarint (BitVec.ofNat 64 payload.length)
  let len := BitVec.ofNat 64 payload.length
  have hnew_ge : payload.length ≤ rawVecGrowCap 0 payload.length := rawVecGrowCap_ge_req 0 payload.length
  have hlen_max : payload.length ≤ MAX_MALLOC_REQ := Nat.le_trans hnew_ge hmax
  have hlen63 : payload.length < 2 ^ 63 := Nat.lt_of_le_of_lt hlen_max max_malloc_req_lt_pow63
  have hlen_toNat : len.toNat = payload.length := by
    dsimp only [len]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlen_ne : len ≠ 0#64 := by
    intro hz; have ht := congrArg BitVec.toNat hz; rw [hlen_toNat] at ht; change payload.length = 0 at ht; omega
  have hbs64 : bs.length < 2 ^ 64 := by dsimp only [bs, vBs] at hbs62 ⊢; omega
  have hrem_len : (payload ++ rest).length = payload.length + rest.length := List.length_append
  have hbs_len : bs.length = vBs.length + (payload.length + rest.length) := by
    dsimp only [bs]; rw [List.length_append, hrem_len]
  refine reaches_stack_bound (by sep_frame; exact Entails.rfl) fun hsp224 => ?_
  refine reaches_cursor_bounds (by sep_frame; exact Entails.rfl) fun hbpp_bd hsl_bd hdata_bd => ?_
  sym_stack_alloc 224
  have hsp0_bd : (rb.sp - 224#64).toNat + 224 ≤ 2 ^ 64 := sp_sub224_bound hsp224
  have hsub_eq : 224 + cliBytesMergeSubStack m - 224 = cliBytesMergeSubStack m := by omega
  have hu0 : ptsToUninit (rb.sp - 224#64) 224 = ptsToUninit ((rb.sp - 224#64) + 0#64) (224 - 0) := by rw [BitVec.add_zero]
  rw [hsub_eq, hu0,
    uninit_split_at (rb.sp - 224#64) 0 160 224 (by omega) hsp0_bd,
    uninit_split_at (rb.sp - 224#64) 160 16 224 (by omega) hsp0_bd,
    uninit_split_at (rb.sp - 224#64) 176 16 224 (by omega) hsp0_bd,
    uninit_split_at (rb.sp - 224#64) 192 16 224 (by omega) hsp0_bd]
  have hadd0 : (rb.sp - 224#64) + 0#64 = rb.sp - 224#64 := BitVec.add_zero _
  rw [hadd0, show BitVec.ofNat 64 (192 + 16) = 208#64 from rfl]
  have hs0 : BytesMergeSavedRegs rb { rb with x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } :=
    ⟨rfl, rfl, CalleeSavedPreserved.refl _⟩
  have hwmask_eq : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x0) &&& 0xff000000ff#64) = 2#32 := by
    rw [trunc32_ze64_and_ff000000ff, hx0_wt]; rfl
  sym_steps; sym_branch hbne_wt
  · exfalso; rw [hwmask_eq] at hbne_wt; simp at hbne_wt
  · sym_steps
    have hdec_len1 : ((encodeVarint len) ++ (payload ++ rest)).length < 2 ^ 64 := by simpa only [bs, vBs, len] using hbs64
    have hdec_len2 : (encodeVarint len).length + (payload.length + rest.length) < 2 ^ 64 := by simpa only [List.length_append] using hdec_len1
    have hdec_call := handshake_decode_varint_encode_ok m rb.x2 slicePtr dataPtr dq
      len (payload ++ rest) physAvail slotsAvail hpl hctx hwire (hslow rb.x2 slicePtr dataPtr .full dq bs physAvail slotsAvail)
    sym_call hdec_call
    have hcs_d : CalleeSavedPreserved _ _ := ‹_›
    have hs_d := bmSavedRegs_after_call hs0 hcs_d
    sym_open_inv as ⟨hx0_0, hx1_len⟩
    sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, hrem_bd⟩
    let restPtr := dataPtr + BitVec.ofNat 64 vBs.length
    sym_steps; rw [hx0_0, hx1_len]
    sym_steps; sym_branch hbhs_rem
    · sym_branch htbz_63
      · sym_branch hcbz_ac
        · exfalso; exact hlen_ne (eq_of_beq hcbz_ac)
        · sym_steps
          have hshim := hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx
          sym_call hshim
          have hcs_s : CalleeSavedPreserved _ _ := ‹_›
          have hs_s := bmSavedRegs_after_call hs_d hcs_s
          sym_steps
          have ha1 : len.toNat = payload.length := hlen_toNat
          have ha2 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
          sym_call ha_call
          have hcs_a : CalleeSavedPreserved _ _ := ‹_›
          have hs_a := bmSavedRegs_after_call hs_s hcs_a
          rw [hlen_toNat]
          sym_open_inv as ⟨hallocNe, halloc16, _, hallocBd⟩
          let allocPtr := (callRetRegs hcs_a).x0
          sym_branch hcbz_ptr
          · exfalso; exact hallocNe (eq_of_beq hcbz_ptr)
          · rw [bm_scratch_split (rb.sp - 224#64) (by omega)]
            sym_steps; sym_branch hcbz_23
            · exfalso
              have hz := eq_of_beq hcbz_23; simp only [decide_eq_true_eq] at hz
              rw [csel_min_eq_left (by rw [hlen_toNat]; omega) (by omega)] at hz
              exact hlen_ne hz
            · sym_steps; sym_branch hblo_2c
              · exfalso; simp [BitVec.not_lt_zero] at hblo_2c
              · sym_steps; sym_branch hbls_34
                · let raw9 := if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then len >>> 10
                    else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then len.sshiftRight 10
                    else len >>> 10 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 54 - 1)
                  let sub9 := BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) - BitVec.ofNat 64 (countLeadingZeros raw9)
                  let dWord := BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) |||
                    ((if decide (sub9 < 7#64) = true then sub9 else BitVec.zeroExtend 64 (BitVec.truncate 32 7#64)) <<< 2)
                  have hd_eq : dWord = 1#64 ||| ((if sub9 < 7#64 then sub9 else 7#64) <<< 2) := by
                    dsimp only [dWord]; simp only [decide_eq_true_eq]; rfl
                  have hd_props := bytesMut_data_props sub9
                  have hmin_eq : (if decide (len < BitVec.ofNat 64 (payload.length + rest.length)) = true
                      then len else BitVec.ofNat 64 (payload.length + rest.length)) = len := by
                    simp only [decide_eq_true_eq]; exact csel_min_eq_left (by rw [hlen_toNat]; omega) (by omega)
                  rcases sp_off_eq (rb.sp - 224#64) with ⟨hoff72, _, hoff48, _, _, _, h88_8, h88_16, h112_8, h112_16, h112_24⟩
                  have h56_8 : (rb.sp - 224#64 + 56#64) + 8#64 = rb.sp - 224#64 + 64#64 := by rw [BitVec.add_assoc]; rfl
                  have h64_8 : (rb.sp - 224#64 + 64#64) + 8#64 = rb.sp - 224#64 + 72#64 := by rw [BitVec.add_assoc]; rfl
                  have h72_8 : (rb.sp - 224#64 + 72#64) + 8#64 = rb.sp - 224#64 + 80#64 := by rw [BitVec.add_assoc]; rfl
                  refine reaches_split_pair_u64 (rb.sp - 224#64 + 56#64) allocPtr 0#64 h56_8 (by sep_frame; exact Entails.rfl) ?_
                  refine reaches_split_pair_u64 (rb.sp - 224#64 + 72#64) len dWord h72_8 (by sep_frame; exact Entails.rfl) ?_
                  have hsplit_bs : ptsTo dataPtr dq bs =
                      (ptsTo dataPtr dq vBs ∗ (ptsTo restPtr dq payload ∗ ptsTo (restPtr + BitVec.ofNat 64 payload.length) dq rest)) := by
                    dsimp only [bs, restPtr, vBs] at hbs_len ⊢
                    rw [ptsTo_append (by rw [hrem_len]; omega), ptsTo_append (by omega)]
                  rw [hsplit_bs]; sym_steps; rw [hmin_eq]
                  have hm_in := hrm_memcpy_uninit_ok (onExit := onExit) dq payload hpl hctx
                  have hpure_min : payload.length = len.toNat ∧ allocPtr.toNat + len.toNat ≤ 2 ^ 64 ∧ restPtr.toNat + len.toNat ≤ 2 ^ 64 := by
                    dsimp only [restPtr, vBs, len] at hrem_bd ⊢
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : payload.length < 2 ^ 64)]
                    exact ⟨rfl, hallocBd, by omega⟩
                  rcases hpure_min with ⟨hmin1, hmin2, hmin3⟩
                  rw [show ∀ p, ptsToUninit p payload.length = ptsToUninit p len.toNat from fun _ => by rw [hlen_toNat]]
                  sym_call hm_in
                  have hcs_m : CalleeSavedPreserved _ _ := ‹_›
                  have hs_m := bmSavedRegs_after_call hs_a hcs_m
                  sym_open_inv as ⟨_⟩
                  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _
                    (show _ ⊢ (ptsTo dataPtr dq vBs ∗ (ptsTo restPtr dq payload ∗ ptsTo (restPtr + BitVec.ofNat 64 payload.length) dq rest)) ∗ _ by
                      sep_frame; exact Entails.rfl))) ?_
                  rw [← hsplit_bs]
                  refine reaches_pair_u64 (rb.sp - 224#64 + 64#64) 0#64 len h64_8 (by sep_frame; exact Entails.rfl) ?_
                  sym_steps; sym_branch hblo_6c
                  · exfalso; simp at hblo_6c
                  · sym_steps; sym_branch hbhs_80
                    · exfalso
                      have hhs : 2 ^ 64 ≤ (0#64 : BitVec 64).toNat + len.toNat := by simpa using hbhs_80
                      simp [hlen_toNat] at hhs; omega
                    · sym_steps; sym_branch hblo_90
                      · exfalso
                        have hlt : BitVec.ofNat 64 (payload.length + rest.length) < len := by simpa using hblo_90
                        rw [BitVec.lt_def, hlen_toNat, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by omega : payload.length + rest.length < 2 ^ 64)] at hlt; omega
                      · refine reaches_split_pair_u64 (rb.sp - 224#64 + 64#64) len len h64_8 (by sep_frame; exact Entails.rfl) ?_
                        sym_steps to 0x1a8
                        refine reaches_pair_u64 slicePtr restPtr (BitVec.ofNat 64 (payload ++ rest).length) rfl (by sep_frame; exact Entails.rfl) ?_
                        sym_steps; sym_branch hcbnz_ac
                        · exfalso
                          simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, csel_zero_min_eq_zero] at hcbnz_ac
                          exact hcbnz_ac trivial
                        · sym_steps; sym_branch htbnz_b8
                          · sym_steps to 0x1cc
                            apply reaches_set_x23 0#64 (by rw [hd_eq]; exact hd_props.2)
                            sym_steps to 0x1f0
                            refine reaches_prep_vec88 (rb.sp - 224#64) (a' := len) (b' := allocPtr) (c' := len)
                              (by sep_frame; exact Entails.rfl) (by simp) (by simp) (by simp) ?_
                            have hsp88_bd : (rb.sp - 224#64 + 88#64).toNat + 24 ≤ 2 ^ 64 := by
                              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 88 < 2 ^ 64),
                                Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 88 < 2 ^ 64)]; omega
                            have hsp112_bd : (rb.sp - 224#64 + 112#64).toNat + 32 ≤ 2 ^ 64 := by
                              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 112 < 2 ^ 64),
                                Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 112 < 2 ^ 64)]; omega
                            have hcall_from := hfrom_even (rb.sp - 224#64 + 88#64) allocPtr (rb.sp - 224#64 + 112#64) len .full
                            have hpure_from :
                                ((rb.sp - 224#64) + 160#64) - 72#64 = rb.sp - 224#64 + 88#64 ∧
                                ((rb.sp - 224#64) + 160#64) - 48#64 = rb.sp - 224#64 + 112#64 ∧
                                len ≠ 0#64 ∧ allocPtr.getLsbD 0 = false ∧
                                (rb.sp - 224#64 + 88#64).toNat + 24 ≤ 2 ^ 64 ∧
                                (rb.sp - 224#64 + 112#64).toNat + 32 ≤ 2 ^ 64 :=
                              ⟨hoff72, hoff48, hlen_ne, even_ptr_lsb_false halloc16, hsp88_bd, hsp112_bd⟩
                            rcases hpure_from with ⟨hf1, hf2, hf3, hf4, hf5, hf6⟩
                            sym_call hcall_from
                            have hcs_from : CalleeSavedPreserved _ _ := ‹_›
                            have hs_from := bmSavedRegs_after_call hs_m hcs_from
                            dsimp only [VecU8HeaderOwn, BytesValOwn]
                            rw [h88_8, h88_16, h112_16, h112_24]
                            refine reaches_pair_u64 (rb.sp - 224#64 + 112#64) vtEven allocPtr h112_8 (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_pair_u64 (rb.sp - 224#64 + 56#64) allocPtr _ h56_8 (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_pair_u64 (rb.sp - 224#64 + 56#64) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_pair_u64 (rb.sp - 224#64 + 72#64) len dWord h72_8 (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_pair_u64 (rb.sp - 224#64 + 72#64) (by sep_frame; exact Entails.rfl) ?_
                            have hptr_adv : restPtr + len = dataPtr + BitVec.ofNat 64 (vBs.length + payload.length) :=
                              bv_add_ofNat_assoc dataPtr vBs.length payload.length (by omega)
                            have hsub_rem : BitVec.ofNat 64 (payload.length + rest.length) - len = BitVec.ofNat 64 rest.length := by
                              apply BitVec.eq_of_toNat_eq
                              rw [BitVec.toNat_sub_of_le, BitVec.toNat_ofNat, hlen_toNat, BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt (by omega : payload.length + rest.length < 2 ^ 64),
                                Nat.mod_eq_of_lt (by omega : rest.length < 2 ^ 64)]
                              · omega
                              · rw [BitVec.le_def, hlen_toNat, BitVec.toNat_ofNat,
                                  Nat.mod_eq_of_lt (by omega : payload.length + rest.length < 2 ^ 64)]; omega
                            have hnew_cur_bd : (dataPtr + BitVec.ofNat 64 (vBs.length + payload.length)).toNat + rest.length ≤ 2 ^ 64 := by
                              have hdata_bd' : dataPtr.toNat + (vBs.length + (payload.length + rest.length)) ≤ 2 ^ 64 := by rw [← hbs_len]; exact hdata_bd
                              by_cases hr0 : rest.length = 0
                              · rw [hr0, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
                              · rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                                  Nat.mod_eq_of_lt (by omega : vBs.length + payload.length < 2 ^ 64),
                                  Nat.mod_eq_of_lt (by omega : dataPtr.toNat + (vBs.length + payload.length) < 2 ^ 64)]; omega
                            have hpack_cur :
                                (ptsToU64 rb.x2 .full slicePtr ∗ ptsTo slicePtr .full (leBytes64 (restPtr + len) ++ leBytes64 (BitVec.ofNat 64 (payload.length + rest.length) - len))) ⊢
                                CliProstBufCursorOwn rb.x2 slicePtr (dataPtr + BitVec.ofNat 64 (vBs.length + payload.length)) rest := by
                              rw [hptr_adv, hsub_rem, ptsToU64_pair_eq]; unfold CliProstBufCursorOwn
                              exact pure_sepConj_intro_left ⟨hbpp_bd, hsl_bd, hnew_cur_bd⟩ (by sep_perm)
                            apply reaches_perm_from_2nd
                            · exact hs_bytes_merge_out_at_1f4 m vtEven fnDropEven hvt_even hdrop_even
                                rb.x1 oldPtr rb.x2 slicePtr dataPtr allocPtr dq payload rest
                                physAvail slotsAvail paSub saSub c1P c1S c2P c2S hres_call hpa_end hsa_end
                                rb hsp hsp224 hvec24 hpos hmax
                                hallocNe (even_ptr_lsb_false halloc16) hallocBd hpl hctx hs_from rfl rfl
                            · dsimp only [BytesMergeSavedArea]
                              exact Entails.trans (by sep_frame; exact Entails.rfl)
                                (Entails.trans (sepConj_mono_left _ hpack_cur) (by sep_perm))
                          · exfalso
                            have hd0 : dWord.getLsbD 0 = true := by rw [hd_eq]; simp
                            rw [hd0] at htbnz_b8; cases htbnz_b8
                · exfalso
                  have hnot : ¬ ((if decide (len < BitVec.ofNat 64 (payload ++ rest).length) = true
                      then len else BitVec.ofNat 64 (payload ++ rest).length) ≤ len - 0#64) := by simpa using hbls_34
                  apply hnot; simp only [decide_eq_true_eq, BitVec.sub_zero]
                  rw [csel_min_eq_left (by rw [hlen_toNat, hrem_len]; omega) (by omega)]; exact BitVec.le_refl len
      · exfalso
        rw [getLsbD_63_false_of_toNat_lt (by rw [hlen_toNat]; exact hlen63)] at htbz_63; cases htbz_63
    · exfalso
      have hnot : ¬ (len ≤ BitVec.ofNat 64 (payload ++ rest).length) := by simpa using hbhs_rem
      apply hnot
      rw [BitVec.le_def, hlen_toNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : (payload ++ rest).length < 2 ^ 64), hrem_len]; omega

theorem handshake_bytes_merge_fresh_nonempty_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (vecPtr oldPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (payload rest : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : ∀ p s d dqO dqD b pa sa,
      AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
        (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
          (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
          (fun kindBs boxPtr =>
            ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
            m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)))) :
    AbiCallOk onExit (pl.atomAddr handshakeBytesMergeAtom.id) ctx
      (handshakeBytesMergeFreshSpec m vecPtr oldPtr bufPtrPtr slicePtr dataPtr dq payload rest
        physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [handshakeBytesMergeFreshSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hvec24, hpos, hbs62, hmax, hp72, hs72, hpa_in, hsa_in⟩ => ?_
  have hnew_ge := rawVecGrowCap_ge_req 0 payload.length
  dsimp only [bytesMergeFreshPhys, bytesMergeFreshSlots] at hpa_in hsa_in
  refine handshake_bytes_merge_gen_ok m vecPtr oldPtr bufPtrPtr slicePtr dataPtr dq payload rest
    physAvail slotsAvail (bytesMergeFreshPhys payload.length) (bytesMergeFreshSlots payload.length)
    mallocPhysCost mallocSlotsCost mallocPhysCost mallocSlotsCost rb hsp
    hx0 hx1 hx2 hvec24 hpos hbs62 hmax hp72 hs72 hpl hctx hrt_ctx hrt hwire hslow
    (AbiCallOk.conseq (spec := rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed)
      (by dsimp only [rdlAllocSpec, bmAllocSpec]; omega)
      (fun r => by
        dsimp only [bmAllocSpec, rdlAllocSpec]
        exact pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => pure_sepConj_intro_left
          ⟨by omega, by omega, by rw [hr1]; decide, by rw [hr1]; change 1 ≤ r.x0.toNat; omega,
           by rw [hr0]; omega, by rw [hr0]; omega⟩
          Entails.rfl)
      (fun _ _ => Entails.rfl) (hrt.rust_alloc_ok m physAvail slotsAvail hrt_ctx hm))
    (AbiCallOk.conseq (spec := handshakeDoReserveFreshSpec m.Heap m.Block vecPtr oldPtr
        (physAvail - mallocPhysCost payload.length) (slotsAvail - mallocSlotsCost payload.length) m.mallocStackNeed)
      (by dsimp only [handshakeDoReserveFreshSpec, bmReserveSpec]; omega)
      (fun _ => by
        dsimp only [bmReserveSpec, handshakeDoReserveFreshSpec]
        exact pure_sepConj_elim_left fun ⟨hr0, hreq, h16⟩ => pure_sepConj_intro_left
          ⟨hr0, h16, by rw [hreq]; exact hmax, by rw [hreq]; omega, by rw [hreq]; omega⟩ Entails.rfl)
      (fun _ _ => Entails.rfl)
      (handshake_do_reserve_fresh_ok m vecPtr oldPtr (physAvail - mallocPhysCost payload.length)
        (slotsAvail - mallocSlotsCost payload.length) hpl hctx hrt_ctx hm hrt))
    (by dsimp only [bytesMergeFreshPhys]; omega) (by dsimp only [bytesMergeFreshSlots]; omega)

theorem handshake_bytes_merge_small64_nonempty_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (vecPtr oldPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (payload rest : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hrt : RuntimeSatisfiesModule pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (halloc64 : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSmall64Spec m.Heap m.Block pa sa m.mallocStackNeed))
    (hslow : ∀ p s d dqO dqD b pa sa,
      AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
        (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
          (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
          (fun kindBs boxPtr =>
            ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
            m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)))) :
    AbiCallOk onExit (pl.atomAddr handshakeBytesMergeAtom.id) ctx
      (handshakeBytesMergeSmall64Spec m vecPtr oldPtr bufPtrPtr slicePtr dataPtr dq payload rest
        physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [handshakeBytesMergeSmall64Spec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hvec24, hpos, h64, hbs62, hp72, hs72, hpa_in, hsa_in⟩ => ?_
  have hcap64 := rawVecGrowCap_zero_le_64 h64
  have hmax : rawVecGrowCap 0 payload.length ≤ MAX_MALLOC_REQ :=
    Nat.le_trans hcap64 (by unfold MAX_MALLOC_REQ; decide)
  refine handshake_bytes_merge_gen_ok m vecPtr oldPtr bufPtrPtr slicePtr dataPtr dq payload rest
    physAvail slotsAvail 4424 4 (fun _ => DESER_SMALL_ALLOC_PHYS) (fun _ => DESER_SMALL_ALLOC_SLOTS)
    (fun _ => DESER_SMALL_ALLOC_PHYS) (fun _ => DESER_SMALL_ALLOC_SLOTS) rb hsp
    hx0 hx1 hx2 hvec24 hpos hbs62 hmax hp72 hs72 hpl hctx hrt_ctx hrt hwire hslow
    (AbiCallOk.conseq (spec := rdlAllocSmall64Spec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed)
      (by dsimp only [rdlAllocSmall64Spec, bmAllocSpec]; omega)
      (fun _ => by
        dsimp only [bmAllocSpec, rdlAllocSmall64Spec]
        exact pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => pure_sepConj_intro_left
          ⟨by omega, by omega, hr1, by unfold DESER_SMALL_ALLOC_PHYS; omega, by unfold DESER_SMALL_ALLOC_SLOTS; omega⟩
          Entails.rfl)
      (fun _ _ => Entails.rfl) (halloc64 physAvail slotsAvail))
    (AbiCallOk.conseq (spec := handshakeDoReserveSmall64Spec m.Heap m.Block vecPtr oldPtr
        (physAvail - DESER_SMALL_ALLOC_PHYS) (slotsAvail - DESER_SMALL_ALLOC_SLOTS) m.mallocStackNeed)
      (by dsimp only [handshakeDoReserveSmall64Spec, bmReserveSpec]; omega)
      (fun _ => by
        dsimp only [bmReserveSpec, handshakeDoReserveSmall64Spec]
        exact pure_sepConj_elim_left fun ⟨hr0, hreq, h16⟩ => pure_sepConj_intro_left
          ⟨hr0, h16, by rw [hreq]; exact hcap64,
           by unfold DESER_SMALL_ALLOC_PHYS; omega, by unfold DESER_SMALL_ALLOC_SLOTS; omega⟩
          Entails.rfl)
      (fun _ _ => Entails.rfl)
      (handshake_do_reserve_small64_ok m.Heap m.Block vecPtr oldPtr
        (physAvail - DESER_SMALL_ALLOC_PHYS) (slotsAvail - DESER_SMALL_ALLOC_SLOTS) m.mallocStackNeed
        hpl hctx hrt_ctx hrt (halloc64 _ _)))
    (by unfold DESER_SMALL_ALLOC_PHYS; omega) (by unfold DESER_SMALL_ALLOC_SLOTS; omega)

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1b
