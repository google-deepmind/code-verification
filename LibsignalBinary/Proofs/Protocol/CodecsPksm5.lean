/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm4a -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoV5PksmNewDecomp
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `PreKeySignalMessage::new` End-to-End Verification (`P033`, `Protocol.CodecsPksm5`)

Completes the `0-sorry` ProofLib V5 verification of `P033` `PreKeySignalMessage::new` (`549` words at
`pksmNewAtom` / `pksmNewSym`) in [LibsignalBinary](../../../README.md), proving
`pksm_new_atom_ok`, `pksm_new_sym_ok`, and `pksm_new_sym_need_ok` against
`CodecsPksm1.pksmNewSpec` (`rfl`-identical to `Cli.ExtDepsProtocol1.pksmNewSpec`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksm5

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac Entails SepProp SepPersistent
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
  bupd_intro bupd_mono bupd_frame_r
  sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists sepExists_intro sepExists_elim sepExists_mono
  sepImp_mp pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open AtomSep.ABI.V2 (
  CallSig FnSpecAt atomVeneersLoaded_of_noVeneers
)
open ProofLib.V4 (
  AllocaId BlockId CallConv CallConvId CallConvTable
  LeakModel Op SymId Term V4Arch V4CallSpec V4Fn Val
  wpBlockTerm wpFnTerm wpOps wpTerm
)
open ProofLib.Arm64.V4 (
  Arm64AtomCalleeDesc Arm64AtomHints Arm64EnvCtx Arm64Loc
  FrameChunksAbLayout FrameChunksAbLayoutAt
  Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp
  abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAllocaAtSp
  allocaRes arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp_liveVeneers
  arm64V4Arch atomLiveVeneersLoaded_of_atomVeneersLoaded
  callConvToCallSig? checkArm64Atom checkArm64AtomHeader
  checkArm64AtomBlocksSliceNoTpidr checkArm64AtomBlocksSliceNoTpidr_append
  checkArm64Atom_of_header_and_blocksNoTpidr fnUsesTlsBase
  frameChunksCallerSp readCallConvArgs readCallConvRets
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (
  CallHandler CallHandlerLe MidBlockCtx MidProg midAllocaRes midArch progArch
  wpFnTerm_midArch_to_env wpFnTerm_of_call_imp wpOps_midCall wpTerm_midTailCall
  wpProgCall wpProgCall_ext wpProgCall_bupd
)
open ProofLib.Arm64.V5 (
  Arm64ExtSound arm64ProgLinked_empty machCallWp machEnvCtx machEnvCtx_fnSpecAt
  midAllocaRes_arm64_eq prog_link_sound
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec)
open CryptoGames.LibsignalSession (PublicKey IdentityKey SignalMessage versionByte)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage ProtoPreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCoreCtx)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own RustBoxSliceOwn OptBoxSliceOwn PublicKeyAt IdentityKeyAt SignalMessageOwn
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  vecU8ClonePhysCost vecU8CloneSlotsCost max_malloc_req_lt_pow63 memcpy_in_rt
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn publicKeySerializeSpec public_key_serialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  VecU8CapOwn ProtocolProstPrimitives prostEncodeVarintCapSpec prostEncodeVarintVecAtom
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  encLenWirePreKeySignalMessageAtom
  WireVecSlot OptWireVecSlotAt OptU32WordAt
  ProtoWirePreKeySignalMessageHdr ProtoWirePreKeySignalMessageAt
  protoWirePreKeySignalMessageEncodedLen
  wirePreKeySignalMessageEncodedLenSpec wire_prekey_signal_message_encoded_len_ctx_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (
  prostBytesField_eq_spqr prostUint32Field_eq_spqr
  vecU8CapOwn_open_push1 vecU8CapOwn_close_push1
  vecU8CapOwn_open_copy vecU8CapOwn_close_copy
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (
  pksmNewAtom pksmNewSym OptPreKeyIdAt OptKyberPayloadOwn
  PreKeySignalMessageOwn PreKeySignalMessageResultOwn pksmBuild pksmNewSpec
  protoWirePreKeySignalMessageEncodedLen_eq
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm4a (
  pksmProtoMsg optKyberLen optKyberClonePhys optKyberCloneSlots
  pksmNewPhysCost pksmNewSlotsCost pksmNewPhysNeed pksmNewSlotsNeed pksmNewStackNeed
  PksmNewBounded pubKey_serialize_len idKey_serialize_len
  pksmProtoMsg_encode_len_bound pksmNewPhysCost_le_need pksmNewSlotsCost_le_need
  cmn1_false_of_lt63 freeBlockNoRefundSpec dealloc_no_refund_in_runtime_ctx
  reloc_signalMessage reloc_optKyberPayload pack_optPreKeyId pack_optU32WordAt
  pack_boxSlice_nonempty ptsToU32_pair_eq
)
open GeneratedLean.VDec.ProtoV5PksmNewDecomp (
  protoPksmNew_cc protoPksmNew_ccTable protoPksmNew_hints protoPksmNew_l1
)

/-! ## 1. Split Tail-Call Callee Symbol (`sym = 10` for `B62`'s `__rust_dealloc` tail call) -/

private def pksmTailDesc : Arm64AtomCalleeDesc :=
  { sym := 10
    target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false
    addend := 0
    ccId := 8
    stackNeed := 0
    flavor := .sysv }

private def pksmHintsSplit : Arm64AtomHints :=
  { protoPksmNew_hints with callees := protoPksmNew_hints.callees ++ [pksmTailDesc] }

private def pksmFnSplit : V4Fn :=
  { protoPksmNew_l1 with
    blocks := protoPksmNew_l1.blocks.map fun b =>
      match b.term with
      | .tailCall 8 8 args => { b with term := .tailCall 10 8 args }
      | _ => b }

private theorem pksmFnSplit_cc_eq :
    protoPksmNew_ccTable.lookup pksmFnSplit.cc = some protoPksmNew_cc := by
  decide

private theorem pksmFnSplit_hdr_ok :
    checkArm64AtomHeader pksmNewAtom protoPksmNew_ccTable pksmHintsSplit pksmFnSplit = true := by
  decide +kernel

private theorem pksmFnSplit_blk_s0 :
    checkArm64AtomBlocksSliceNoTpidr pksmNewAtom protoPksmNew_ccTable protoPksmNew_cc pksmHintsSplit pksmFnSplit 0 10 = true := by
  decide +kernel

private theorem pksmFnSplit_blk_s1 :
    checkArm64AtomBlocksSliceNoTpidr pksmNewAtom protoPksmNew_ccTable protoPksmNew_cc pksmHintsSplit pksmFnSplit 10 10 = true := by
  decide +kernel

private theorem pksmFnSplit_blk_s2 :
    checkArm64AtomBlocksSliceNoTpidr pksmNewAtom protoPksmNew_ccTable protoPksmNew_cc pksmHintsSplit pksmFnSplit 20 10 = true := by
  decide +kernel

private theorem pksmFnSplit_blk_s3 :
    checkArm64AtomBlocksSliceNoTpidr pksmNewAtom protoPksmNew_ccTable protoPksmNew_cc pksmHintsSplit pksmFnSplit 30 10 = true := by
  decide +kernel

private theorem pksmFnSplit_blk_s4 :
    checkArm64AtomBlocksSliceNoTpidr pksmNewAtom protoPksmNew_ccTable protoPksmNew_cc pksmHintsSplit pksmFnSplit 40 10 = true := by
  decide +kernel

private theorem pksmFnSplit_blk_s5 :
    checkArm64AtomBlocksSliceNoTpidr pksmNewAtom protoPksmNew_ccTable protoPksmNew_cc pksmHintsSplit pksmFnSplit 50 10 = true := by
  decide +kernel

private theorem pksmFnSplit_blk_s6 :
    checkArm64AtomBlocksSliceNoTpidr pksmNewAtom protoPksmNew_ccTable protoPksmNew_cc pksmHintsSplit pksmFnSplit 60 10 = true := by
  decide +kernel

private theorem pksmFnSplit_blk_s7 :
    checkArm64AtomBlocksSliceNoTpidr pksmNewAtom protoPksmNew_ccTable protoPksmNew_cc pksmHintsSplit pksmFnSplit 70 10 = true := by
  decide +kernel

private theorem pksmFnSplit_blk_s8 :
    checkArm64AtomBlocksSliceNoTpidr pksmNewAtom protoPksmNew_ccTable protoPksmNew_cc pksmHintsSplit pksmFnSplit 80 3 = true := by
  decide +kernel

private theorem pksmFnSplit_atom_ok :
    checkArm64Atom pksmNewAtom protoPksmNew_ccTable pksmHintsSplit pksmFnSplit = true := by
  have hlen : pksmHintsSplit.blocks.length = 83 := by decide
  have h01 := checkArm64AtomBlocksSliceNoTpidr_append pksmNewAtom protoPksmNew_ccTable protoPksmNew_cc pksmHintsSplit pksmFnSplit 0 10 10 pksmFnSplit_blk_s0 pksmFnSplit_blk_s1
  have h02 := checkArm64AtomBlocksSliceNoTpidr_append pksmNewAtom protoPksmNew_ccTable protoPksmNew_cc pksmHintsSplit pksmFnSplit 0 20 10 h01 pksmFnSplit_blk_s2
  have h03 := checkArm64AtomBlocksSliceNoTpidr_append pksmNewAtom protoPksmNew_ccTable protoPksmNew_cc pksmHintsSplit pksmFnSplit 0 30 10 h02 pksmFnSplit_blk_s3
  have h04 := checkArm64AtomBlocksSliceNoTpidr_append pksmNewAtom protoPksmNew_ccTable protoPksmNew_cc pksmHintsSplit pksmFnSplit 0 40 10 h03 pksmFnSplit_blk_s4
  have h05 := checkArm64AtomBlocksSliceNoTpidr_append pksmNewAtom protoPksmNew_ccTable protoPksmNew_cc pksmHintsSplit pksmFnSplit 0 50 10 h04 pksmFnSplit_blk_s5
  have h06 := checkArm64AtomBlocksSliceNoTpidr_append pksmNewAtom protoPksmNew_ccTable protoPksmNew_cc pksmHintsSplit pksmFnSplit 0 60 10 h05 pksmFnSplit_blk_s6
  have h07 := checkArm64AtomBlocksSliceNoTpidr_append pksmNewAtom protoPksmNew_ccTable protoPksmNew_cc pksmHintsSplit pksmFnSplit 0 70 10 h06 pksmFnSplit_blk_s7
  have h08 := checkArm64AtomBlocksSliceNoTpidr_append pksmNewAtom protoPksmNew_ccTable protoPksmNew_cc pksmHintsSplit pksmFnSplit 0 80 3 h07 pksmFnSplit_blk_s8
  exact checkArm64Atom_of_header_and_blocksNoTpidr pksmNewAtom protoPksmNew_ccTable protoPksmNew_cc pksmHintsSplit pksmFnSplit pksmFnSplit_cc_eq pksmFnSplit_hdr_ok (hlen.symm ▸ h08)

private theorem pksmFnSplit_no_tls : fnUsesTlsBase pksmFnSplit = false := by
  decide

private theorem pksmFnSplit_no_call10 :
    pksmFnSplit.blocks.all (fun b => b.ops.all fun
      | .call 10 _ _ => false
      | _ => true) = true := by
  decide

private theorem pksmFnSplit_only_tail10 :
    pksmFnSplit.blocks.all (fun b =>
      match b.term with
      | .tailCall sym ccId _ => (sym == 10) && (ccId == 8)
      | _ => true) = true := by
  decide

/-! ## 2. External Callee Specs & Soundness (`pksmExtBase` + tail-alloca handler) -/

private def pksmSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 1 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"
  | 2 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"
  | 3 => pl.symAddr "memcpy"
  | 4 => pl.symAddr "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize"
  | 5 => pl.atomAddr LibsignalBinary.Generated.Protocol.rNvXsc_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_19PreKeySignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId
  | 6 => pl.atomAddr LibsignalBinary.Generated.Protocol.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId
  | 7 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc"
  | 8 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
  | 9 => pl.atomAddr LibsignalBinary.Generated.Protocol.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
  | 10 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
  | _ => 0#64

private def pksmStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : SymId → Nat
  | 1 => 0
  | 2 => m.mallocStackNeed
  | 3 => 0
  | 4 => 32 + m.mallocStackNeed
  | 5 => 16
  | 6 => 48
  | 8 => m.freeStackNeed
  | 10 => m.freeStackNeed
  | _ => 0

private def shimV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp)

private def allocV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 3 2 1
    (fun xs =>
      let req := (xs.getD 0 0#64).toNat
      let align := (xs.getD 1 0#64).toNat
      ⌜1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
        mallocPhysCost req ≤ pa ∧ mallocSlotsCost req ≤ sa⌝ ∗ m.Heap pa sa)
    (fun xs rs =>
      let req := (xs.getD 0 0#64).toNat
      let ptr := rs.getD 0 0#64
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ USER_VA_LIMIT ∧
        ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr req ∗ m.Block ptr req ∗
      m.Heap (pa - mallocPhysCost req) (sa - mallocSlotsCost req))

private def memcpyV4Spec (dq : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 4 3 1
    (fun xs =>
      let dst := xs.getD 0 0#64
      let src := xs.getD 1 0#64
      let len := (xs.getD 2 0#64).toNat
      ⌜srcBs.length = len ∧ dst.toNat + len ≤ 2 ^ 64 ∧ src.toNat + len ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst len ∗ ptsTo src dq srcBs)
    (fun xs rs =>
      let dst := xs.getD 0 0#64
      let src := xs.getD 1 0#64
      ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜rs.getD 0 0#64 = dst⌝)

private def pkSerV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey)
    (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 5 1 2
    (fun xs =>
      ⌜xs.getD 0 0#64 = pkPtr ∧ mallocPhysCost 33 ≤ pa ∧ mallocSlotsCost 33 ≤ sa⌝ ∗
      PublicKeyAt pkPtr dqPk pk ∗ m.Heap pa sa)
    (fun _ rs =>
      PublicKeyAt pkPtr dqPk pk ∗
      BoxSliceRegsOwn m.Block (rs.getD 0 0#64) (rs.getD 1 0#64) pk.serialize ∗
      m.Heap (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33))

private def encLenV4Spec (ptr : BitVec 64) (dq : Dfrac)
    (hdr : ProtoWirePreKeySignalMessageHdr) : V4CallSpec SepProp :=
  mkV4GprSpec 6 1 1
    (fun xs =>
      ⌜xs.getD 0 0#64 = ptr ∧ protoWirePreKeySignalMessageEncodedLen hdr < 2 ^ 64⌝ ∗
      ProtoWirePreKeySignalMessageAt ptr dq hdr)
    (fun _ rs =>
      ⌜rs.getD 0 0#64 = BitVec.ofNat 64 (protoWirePreKeySignalMessageEncodedLen hdr)⌝ ∗
      ProtoWirePreKeySignalMessageAt ptr dq hdr)

private def varintV4Spec (val vecPtr bufPtr : BitVec 64) (cap : Nat)
    (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 3 2 1
    (fun xs =>
      ⌜xs.getD 0 0#64 = val ∧ xs.getD 1 0#64 = vecPtr ∧
        bs.length + (encodeVarint val).length ≤ cap⌝ ∗
      VecU8CapOwn vecPtr bufPtr cap bs)
    (fun _ _ => VecU8CapOwn vecPtr bufPtr cap (bs ++ encodeVarint val))

private def deallocV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 8 3 0
    (fun xs =>
      ⌜xs.getD 0 0#64 = ptr ∧ ptr ≠ 0#64⌝ ∗
      ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa)
    (fun _ _ => m.Heap pa sa)

private def pksmExtBase {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) : Arm64EnvCtx where
  symAddr := pksmSymAddr pl
  calls sym ccId spec :=
    (sym = 1 ∧ ccId = 2 ∧ spec = shimV4Spec) ∨
    (sym = 2 ∧ ccId = 3 ∧ ∃ pa sa, spec = allocV4Spec m pa sa) ∨
    (sym = 3 ∧ ccId = 4 ∧ ∃ dq srcBs, spec = memcpyV4Spec dq srcBs) ∨
    (sym = 4 ∧ ccId = 5 ∧ ∃ pkPtr dq pk pa sa, spec = pkSerV4Spec m pkPtr dq pk pa sa) ∨
    (sym = 5 ∧ ccId = 6 ∧ ∃ ptr dq hdr, spec = encLenV4Spec ptr dq hdr) ∨
    (sym = 6 ∧ ccId = 3 ∧ ∃ val vecPtr bufPtr cap bs, spec = varintV4Spec val vecPtr bufPtr cap bs) ∨
    ((sym = 8 ∨ sym = 10) ∧ ccId = 8 ∧ ∃ ptr req pa sa, spec = deallocV4Spec m ptr req pa sa)
  callsInd := fun _ _ _ => False
  callConvs := protoPksmNew_ccTable

private theorem pksmExtBase_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    Arm64ExtSound onExit ctx (pksmExtBase pl m) (pksmStackOf m) .sysv := by
  intro sym ccId cc sig spec hCall hLk hSig
  rcases hCall with
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, pa, sa, rfl⟩ |
    ⟨rfl, rfl, dq, srcBs, rfl⟩ |
    ⟨rfl, rfl, pkPtr, dq, pk, pa, sa, rfl⟩ |
    ⟨rfl, rfl, ptr, dq, hdr, rfl⟩ |
    ⟨rfl, rfl, val, vecPtr, bufPtr, cap, bs, rfl⟩ |
    ⟨hSym, rfl, ptr, req, pa, sa, rfl⟩
  · have := Option.some.inj hLk.symm; subst this; have := Option.some.inj hSig.symm; subst this
    exact FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt)
  · have := Option.some.inj hLk.symm; subst this; have := Option.some.inj hSig.symm; subst this
    exact FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm)
  · have := Option.some.inj hLk.symm; subst this; have := Option.some.inj hSig.symm; subst this
    exact FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (memcpy_in_rt dq srcBs hpl hrt)
  · have := Option.some.inj hLk.symm; subst this; have := Option.some.inj hSig.symm; subst this
    exact FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (public_key_serialize_sym_ok m pkPtr dq pk pa sa hpl rt hcore hrt hm)
  · have := Option.some.inj hLk.symm; subst this; have := Option.some.inj hSig.symm; subst this
    exact FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (wire_prekey_signal_message_encoded_len_ctx_ok ptr dq hdr hcodecs)
  · have := Option.some.inj hLk.symm; subst this; have := Option.some.inj hSig.symm; subst this
    exact FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (prost.encode_varint_cap_ok val vecPtr bufPtr cap bs)
  · rcases hSym with rfl | rfl <;>
    · have := Option.some.inj hLk.symm; subst this; have := Option.some.inj hSig.symm; subst this
      exact FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (dealloc_no_refund_in_runtime_ctx m ptr req pa sa hpl hrt hm)

private def pksmCallHandler {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) :
    CallHandler SepProp :=
  fun sym ccId args k =>
    if sym = 10 then
      |==> (allocaRes pksmFnSplit.allocas ab ∗
            machCallWp onExit ctx (pksmExtBase pl m) (pksmStackOf m) .sysv sym ccId args k)
    else
      machCallWp onExit ctx (pksmExtBase pl m) (pksmStackOf m) .sysv sym ccId args k

private def pksmProgHandler {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) : CallHandler SepProp :=
  fun sym ccId args k =>
    if sym = 10 then
      |==> (allocaRes pksmFnSplit.allocas ab ∗
            wpProgCall arm64V4Arch .erased MidProg.empty (pksmExtBase pl m)
              { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId args k)
    else
      wpProgCall arm64V4Arch .erased MidProg.empty (pksmExtBase pl m)
        { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId args k

private def pksmEnvCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) : Arm64EnvCtx where
  symAddr := pksmSymAddr pl
  calls sym ccId spec :=
    ∀ args, spec.pre args ⊢ pksmCallHandler ctx m ab sym ccId args (spec.post args)
  callsInd := fun _ _ _ => False
  callConvs := protoPksmNew_ccTable

private theorem pksm_lower_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (maxCalleeStack : Nat)
    (hsub : Nat.max 48 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed) ≤ maxCalleeStack)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit (pl.atomAddr pksmNewAtom.id) ctx
      (pksmEnvCtx ctx m) protoPksmNew_cc (368 + maxCalleeStack) .sysv
      (fun sp0 ab => FrameChunksAbLayoutAt sp0 368 pksmHintsSplit.chunks ab) pksmFnSplit := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmNewAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)
  have hven : ctx ⊢ ProofLib.Arm64.V4.AtomLiveVeneersLoaded pksmNewAtom pksmHintsSplit pl :=
    Entails.trans (by sep_cancel)
      (Entails.trans (atomVeneersLoaded_of_noVeneers (hpl.no_veneers pksmNewAtom.id))
        atomLiveVeneersLoaded_of_atomVeneersLoaded)
  refine arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp_liveVeneers onExit pksmNewAtom pl ctx
    protoPksmNew_ccTable protoPksmNew_cc pksmHintsSplit pksmFnSplit
    (pksmEnvCtx ctx m) maxCalleeStack (fun d => pksmStackOf m d.sym)
    rfl (fun _ hl => hl) hcode hven pksmFnSplit_atom_ok ?_ ?_ pksmFnSplit_no_tls ?_
  · intro d hd
    simp only [Nat.max_le] at hsub
    simp only [pksmHintsSplit, protoPksmNew_hints, pksmTailDesc, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hd
    rcases hd with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl
    all_goals simp [pksmStackOf]
    all_goals omega
  · intro ab desc calleeCc sig spec _ hOp hd hCc hSig hCall
    simp only [pksmHintsSplit, protoPksmNew_hints, pksmTailDesc, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hd
    have hNe10 : desc.sym ≠ 10 := by
      intro h10
      rcases hOp with ⟨b, hb, argVars, hMem⟩
      have hAll := List.all_eq_true.mp pksmFnSplit_no_call10 b hb
      have hBad := List.all_eq_true.mp hAll (.call desc.sym desc.ccId argVars) hMem
      rw [h10] at hBad; cases hBad
    have hCallM : (machEnvCtx onExit ctx (pksmExtBase pl m) (pksmStackOf m) .sysv).calls
        desc.sym desc.ccId spec := fun args => by
      simpa [pksmEnvCtx, pksmCallHandler, hNe10] using hCall args
    rcases hd with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl
    all_goals first
      | exact False.elim (hNe10 rfl)
      | exact ⟨rfl, by
          have hStep := Entails.trans
            (machEnvCtx_fnSpecAt (onExit := onExit) (ctx := ctx) (ext := pksmExtBase pl m)
              (stackOf := pksmStackOf m) (flavor := .sysv) hCc hSig hCallM)
            (ProofLib.Arm64.V4.FnSpecAt.toCallSpecAtSp_of_toCallSpec
              (callerSp := frameChunksCallerSp pksmHintsSplit.frameSize pksmHintsSplit.chunks ab))
          simpa only [pksmExtBase, pksmSymAddr, LinkPlacement.resolveTarget_sym_zero,
            LinkPlacement.resolveTarget_atom_zero] using hStep⟩
  · intro ab desc calleeCc sig spec _ hTerm hd hCc hSig hCall
    rcases hTerm with ⟨b, hb, argVars, hBterm⟩
    have hAll := List.all_eq_true.mp pksmFnSplit_only_tail10 b hb
    rw [hBterm] at hAll
    simp only [Bool.and_eq_true, beq_iff_eq] at hAll
    rcases hAll with ⟨hSym10, hCc8⟩
    simp only [pksmHintsSplit, protoPksmNew_hints, pksmTailDesc, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hd
    rcases hd with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl
    all_goals simp at hSym10
    refine ⟨{ cc := 8
              pre := fun args =>
                machCallWp onExit ctx (pksmExtBase pl m) (pksmStackOf m) .sysv 10 8 args (spec.post args)
              post := spec.post }, ?_, fun _ _ => Entails.rfl, rfl, ?_⟩
    · intro args
      simpa [pksmEnvCtx, pksmCallHandler] using hCall args
    · have hFn := machEnvCtx_fnSpecAt (onExit := onExit) (ctx := ctx)
        (ext := pksmExtBase pl m) (stackOf := pksmStackOf m) (flavor := .sysv) hCc hSig
        (spec := { cc := 8
                   pre := fun args =>
                     machCallWp onExit ctx (pksmExtBase pl m) (pksmStackOf m) .sysv 10 8 args (spec.post args)
                   post := spec.post })
        (fun _ => Entails.rfl)
      simpa [pksmExtBase, pksmSymAddr] using hFn

/-! ## 3. Pure, Spatial, & External-Call Stepping Helpers -/

private def opkMatches (opkId : Option (BitVec 32)) (t v : BitVec 32) : Prop :=
  match opkId with
  | none => t = 0#32
  | some id => t = 1#32 ∧ v = id

private def optKyberBufOwn (block : BitVec 64 → Nat → SepProp) (kpClonePtr : BitVec 64)
    (kyberOpt : Option KyberPayload) : SepProp :=
  match kyberOpt with
  | none => emp
  | some kp =>
      if kp.ciphertext.length = 0 then emp
      else ptsTo kpClonePtr .full kp.ciphertext ∗ block kpClonePtr kp.ciphertext.length

private theorem prostKey_eq {tag wt : Nat} {b : BitVec 8}
    (hlt : 8 * tag + wt < 128) (hb : BitVec.ofNat 8 (8 * tag + wt) = b) :
    CryptoGames.LibsignalSessionApi.Prost.key tag wt = [b] := by
  unfold CryptoGames.LibsignalSessionApi.Prost.key
  rw [CryptoGames.LibsignalSessionApi.Prost.varint]; simp [hlt, hb]

private theorem bv64_add_bound (p : BitVec 64) (a b cap : Nat)
    (h1 : p.toNat + cap ≤ 2 ^ 64) (h2 : a + b ≤ cap) :
    (p + BitVec.ofNat 64 a).toNat + b ≤ 2 ^ 64 := by
  by_cases hb : b = 0
  · subst hb; have := (p + BitVec.ofNat 64 a).isLt; omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : p.toNat + a < 2 ^ 64)]; omega

private theorem ptsTo_split32_2Q (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hl : bs.length = 32) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗ ptsToU128 (p + 16#64) dq (word128OfBytesLE bs 16)) := by
  unfold ptsToU128
  conv_lhs => rw [← List.take_append_drop 16 bs]
  rw [ptsTo_append (by simp [hl]), List.length_take_of_le (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      List.drop_zero, show (bs.drop 16).take 16 = bs.drop 16 from List.take_of_length_le (by simp [hl])]

private theorem ptsTo_split24_QX (p : BitVec 64) (bs : List (BitVec 8)) (hl : bs.length = 24) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗ ptsToU64 (p + 16#64) .full (word64OfBytesLE bs 16)) := by
  unfold ptsToU128 ptsToU64
  conv_lhs => rw [← List.take_append_drop 16 bs]
  rw [ptsTo_append (by simp [hl]), List.length_take_of_le (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      List.drop_zero, show (bs.drop 16).take 8 = bs.drop 16 from List.take_of_length_le (by simp [hl])]

private theorem ptsTo_split120_qs (p : BitVec 64) (bs : List (BitVec 8)) (hl : bs.length = 120) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗ ptsToU128 (p + 16#64) .full (word128OfBytesLE bs 16) ∗
       ptsToU128 (p + 32#64) .full (word128OfBytesLE bs 32) ∗ ptsToU128 (p + 48#64) .full (word128OfBytesLE bs 48) ∗
       ptsToU128 (p + 64#64) .full (word128OfBytesLE bs 64) ∗ ptsToU128 (p + 80#64) .full (word128OfBytesLE bs 80) ∗
       ptsToU128 (p + 96#64) .full (word128OfBytesLE bs 96) ∗ ptsToU64 (p + 112#64) .full (word64OfBytesLE bs 112)) := by
  have step16 : ∀ (q : BitVec 64) (k : Nat) (hk : k + 16 ≤ bs.length),
      ptsTo q .full (bs.drop k) =
        (ptsToU128 q .full (word128OfBytesLE bs k) ∗ ptsTo (q + 16#64) .full (bs.drop (k + 16))) := by
    intro q k hk; unfold ptsToU128
    conv_lhs => rw [← List.take_append_drop 16 (bs.drop k)]
    rw [ptsTo_append (by simp [List.length_take, List.length_drop]; omega),
        List.length_take_of_le (by simp [List.length_drop]; omega),
        List.drop_drop, AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
  have h0 : bs = bs.drop 0 := by simp
  conv_lhs => rw [h0]
  rw [step16 p 0 (by omega), step16 (p + 16#64) 16 (by omega),
      step16 (p + 16#64 + 16#64) 32 (by omega), step16 (p + 16#64 + 16#64 + 16#64) 48 (by omega),
      step16 (p + 16#64 + 16#64 + 16#64 + 16#64) 64 (by omega),
      step16 (p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) 80 (by omega),
      step16 (p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) 96 (by omega)]
  unfold ptsToU64
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      show (bs.drop 112).take 8 = bs.drop 112 from List.take_of_length_le (by simp [hl])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem pksm_ver_byte_trunc (w0 : BitVec 64) :
    BitVec.truncate 8 (4#32 ||| (w0.truncate 32 <<< 4)) = versionByte (w0.truncate 8) := by
  unfold versionByte CryptoGames.LibsignalSession.currentVersion
  ext i hi; interval_cases i <;> simp

private theorem step_ext_call_gpr0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {sym : SymId} {cc : CallConvId} {nArgs : Nat}
    {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    {argVars : List ProofLib.V4.VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {Pre F : SepProp} {xs : List (BitVec 64)}
    (hNe10 : sym ≠ 10)
    (hExt : (pksmExtBase pl m).calls sym cc (mkV4GprSpec cc nArgs 0 preFn postFn))
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nArgs)
    (hPre : Pre ⊢ |==> (preFn xs ∗ F))
    (hCont : (postFn xs [] ∗ F) ⊢
      wpOps (midArch arm64V4Arch (pksmProgHandler m ab)) .erased (pksmExtBase pl m)
        { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ wpOps (midArch arm64V4Arch (pksmProgHandler m ab)) .erased (pksmExtBase pl m)
        { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k := by
  refine wpOps_midCall (A := arm64V4Arch) ?_
  dsimp only [pksmProgHandler]
  simp only [hNe10, ↓reduceIte, hArgs]
  refine wpProgCall_bupd (A := arm64V4Arch) hPre ?_
  refine wpProgCall_ext (A := arm64V4Arch) (P := MidProg.empty) (ext := pksmExtBase pl m) (F := F) rfl hExt ?_ ?_
  · dsimp only [mkV4GprSpec]
    exact sepConj_mono_left _ (by rw [ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 hLen]; exact Entails.rfl)
  · intro rets
    dsimp only [mkV4GprSpec]
    rw [ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 hLen]
    cases rets with
    | nil => exact hCont
    | cons _ _ =>
        exact Entails.trans (sepConj_mono_left _ (by simp [ProofLib.Arm64.V4.Bridges.matchGprList]; exact Entails.rfl))
          (pure_sepConj_elim_left False.elim)

private theorem step_ext_call_gpr1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {sym : SymId} {cc : CallConvId} {nArgs : Nat}
    {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    {argVars : List ProofLib.V4.VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {Pre F : SepProp} {xs : List (BitVec 64)}
    (hNe10 : sym ≠ 10)
    (hExt : (pksmExtBase pl m).calls sym cc (mkV4GprSpec cc nArgs 1 preFn postFn))
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nArgs)
    (hPre : Pre ⊢ (preFn xs ∗ F))
    (hCont : ∀ r0 : BitVec 64, (postFn xs [r0] ∗ F) ⊢
      wpOps (midArch arm64V4Arch (pksmProgHandler m ab)) .erased (pksmExtBase pl m)
        { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    Pre ⊢ wpOps (midArch arm64V4Arch (pksmProgHandler m ab)) .erased (pksmExtBase pl m)
        { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k := by
  refine wpOps_midCall (A := arm64V4Arch) ?_
  dsimp only [pksmProgHandler]
  simp only [hNe10, ↓reduceIte, hArgs]
  refine wpProgCall_ext (A := arm64V4Arch) (P := MidProg.empty) (ext := pksmExtBase pl m) (F := F) rfl hExt ?_ ?_
  · refine Entails.trans hPre (sepConj_mono_left _ ?_)
    dsimp only [mkV4GprSpec]
    rw [ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 hLen]; exact Entails.rfl
  · intro rets
    dsimp only [mkV4GprSpec]
    rw [ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 hLen]
    cases rets with
    | nil => exact pure_sepConj_elim_left False.elim
    | cons a rest =>
        cases a with
        | int w r0 =>
            cases w with
            | w64 =>
                cases rest with
                | nil => exact hCont r0
                | cons _ _ => exact pure_sepConj_elim_left False.elim
            | _ => exact pure_sepConj_elim_left False.elim
        | _ => exact pure_sepConj_elim_left False.elim

private theorem step_ext_call_gpr2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {sym : SymId} {cc : CallConvId} {nArgs : Nat}
    {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    {argVars : List ProofLib.V4.VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {Pre F : SepProp} {xs : List (BitVec 64)}
    (hNe10 : sym ≠ 10)
    (hExt : (pksmExtBase pl m).calls sym cc (mkV4GprSpec cc nArgs 2 preFn postFn))
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nArgs)
    (hPre : Pre ⊢ |==> (preFn xs ∗ F))
    (hCont : ∀ r0 r1 : BitVec 64, (postFn xs [r0, r1] ∗ F) ⊢
      wpOps (midArch arm64V4Arch (pksmProgHandler m ab)) .erased (pksmExtBase pl m)
        { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (.int .w64 r1 :: .int .w64 r0 :: env) k) :
    Pre ⊢ wpOps (midArch arm64V4Arch (pksmProgHandler m ab)) .erased (pksmExtBase pl m)
        { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k := by
  refine wpOps_midCall (A := arm64V4Arch) ?_
  dsimp only [pksmProgHandler]
  simp only [hNe10, ↓reduceIte, hArgs]
  refine ProofLib.Core.V5.wpProgCall_bupd hPre ?_
  refine wpProgCall_ext (A := arm64V4Arch) (P := MidProg.empty) (ext := pksmExtBase pl m) (F := F) rfl hExt ?_ ?_
  · refine sepConj_mono_left _ ?_
    dsimp only [mkV4GprSpec]
    rw [ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 hLen]; exact Entails.rfl
  · intro rets
    dsimp only [mkV4GprSpec]
    rw [ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 hLen]
    cases rets with
    | nil => exact pure_sepConj_elim_left False.elim
    | cons a rest1 =>
        cases a with
        | int wa r0 =>
            cases wa with
            | w64 =>
                cases rest1 with
                | nil => exact pure_sepConj_elim_left False.elim
                | cons b rest2 =>
                    cases b with
                    | int wb r1 =>
                        cases wb with
                        | w64 =>
                            cases rest2 with
                            | nil => exact hCont r0 r1
                            | cons _ _ => exact pure_sepConj_elim_left False.elim
                        | _ => exact pure_sepConj_elim_left False.elim
                    | _ => exact pure_sepConj_elim_left False.elim
            | _ => exact pure_sepConj_elim_left False.elim
        | _ => exact pure_sepConj_elim_left False.elim

private theorem step_tail_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {blkId : BlockId} {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {argVars : List ProofLib.V4.VarId} {env : List Val} {Pre F : SepProp}
    {ptr size align : BitVec 64} {req pa sa : Nat}
    (hArgs : ProofLib.V4.envGetList env argVars = [.int .w64 ptr, .int .w64 size, .int .w64 align])
    (hNe : ptr ≠ 0#64)
    (hPre : Pre ⊢ |==> (allocaRes pksmFnSplit.allocas ab ∗
      ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa ∗ F))
    (hCont : (m.Heap pa sa ∗ F) ⊢ tailPost []) :
    Pre ⊢ wpTerm (midArch arm64V4Arch (pksmProgHandler m ab)) .erased (pksmExtBase pl m)
        blkId jump post tailPost (.tailCall 10 8 argVars) env := by
  refine wpTerm_midTailCall (A := arm64V4Arch) ?_
  dsimp only [pksmProgHandler]
  simp only [↓reduceIte, hArgs]
  refine Entails.trans hPre (bupd_mono (sepConj_mono_right _ ?_))
  refine wpProgCall_ext (A := arm64V4Arch) (P := MidProg.empty) (ext := pksmExtBase pl m) (F := F) rfl
    (spec := deallocV4Spec m ptr req pa sa)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, rfl, ptr, req, pa, sa, rfl⟩)))))) ?_ ?_
  · dsimp only [deallocV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hNe⟩ Entails.rfl))
    sep_perm
  · intro rets
    dsimp only [deallocV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
    cases rets with
    | nil => exact hCont
    | cons _ _ => exact pure_sepConj_elim_left False.elim

private theorem step_shim {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {argVars : List ProofLib.V4.VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {Pre : SepProp}
    (hArgs : ProofLib.V4.envGetList env argVars = [])
    (hCont : Pre ⊢ wpOps (midArch arm64V4Arch (pksmProgHandler m ab)) .erased (pksmExtBase pl m)
      { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ wpOps (midArch arm64V4Arch (pksmProgHandler m ab)) .erased (pksmExtBase pl m)
      { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call 1 2 argVars :: rest) env k :=
  step_ext_call_gpr0 (xs := []) (F := Pre) (by decide) (Or.inl ⟨rfl, rfl, rfl⟩) hArgs rfl
    (Entails.trans (by rw [AtomSep.emp_sepConj]; exact Entails.rfl) (bupd_intro _))
    (by rw [AtomSep.emp_sepConj]; exact hCont)

private theorem step_alloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {argVars : List ProofLib.V4.VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {Pre F : SepProp} {reqBv alignBv : BitVec 64} {pa sa : Nat}
    (hArgs : ProofLib.V4.envGetList env argVars = [.int .w64 reqBv, .int .w64 alignBv])
    (hge1 : 1 ≤ reqBv.toNat) (hleMax : reqBv.toNat ≤ MAX_MALLOC_REQ)
    (hal16 : alignBv.toNat ≤ 16) (halReq : alignBv.toNat ≤ reqBv.toNat)
    (hpa : mallocPhysCost reqBv.toNat ≤ pa) (hsa : mallocSlotsCost reqBv.toNat ≤ sa)
    (hPre : Pre ⊢ m.Heap pa sa ∗ F)
    (hCont : ∀ ptr : BitVec 64, ptr ≠ 0#64 → ptr.toNat % 16 = 0 →
      ptr.toNat + reqBv.toNat ≤ USER_VA_LIMIT → ptr.toNat + reqBv.toNat ≤ 2 ^ 64 →
      (ptsToUninit ptr reqBv.toNat ∗ m.Block ptr reqBv.toNat ∗
        m.Heap (pa - mallocPhysCost reqBv.toNat) (sa - mallocSlotsCost reqBv.toNat) ∗ F) ⊢
      wpOps (midArch arm64V4Arch (pksmProgHandler m ab)) .erased (pksmExtBase pl m)
        { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (.int .w64 ptr :: env) k) :
    Pre ⊢ wpOps (midArch arm64V4Arch (pksmProgHandler m ab)) .erased (pksmExtBase pl m)
      { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call 2 3 argVars :: rest) env k :=
  step_ext_call_gpr1 (xs := [reqBv, alignBv]) (F := F) (by decide)
    (Or.inr (Or.inl ⟨rfl, rfl, pa, sa, rfl⟩)) hArgs rfl
    (Entails.trans hPre (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hge1, hleMax, hal16, halReq, hpa, hsa⟩ Entails.rfl)))
    fun ptr => by
      dsimp only [List.getD, List.getElem?_cons_zero]
      rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hne, hal, hva, h64⟩ => ?_
      exact Entails.trans (by sep_perm) (hCont ptr hne hal hva h64)

private theorem step_memcpy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {argVars : List ProofLib.V4.VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {Pre F : SepProp} {dst src lenBv : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (hArgs : ProofLib.V4.envGetList env argVars = [.int .w64 dst, .int .w64 src, .int .w64 lenBv])
    (hlen : srcBs.length = lenBv.toNat)
    (hdst : dst.toNat + lenBv.toNat ≤ 2 ^ 64) (hsrc : src.toNat + lenBv.toNat ≤ 2 ^ 64)
    (hPre : Pre ⊢ ptsToUninit dst lenBv.toNat ∗ ptsTo src dq srcBs ∗ F)
    (hCont : (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ F) ⊢
      wpOps (midArch arm64V4Arch (pksmProgHandler m ab)) .erased (pksmExtBase pl m)
        { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (.int .w64 dst :: env) k) :
    Pre ⊢ wpOps (midArch arm64V4Arch (pksmProgHandler m ab)) .erased (pksmExtBase pl m)
      { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call 3 4 argVars :: rest) env k :=
  step_ext_call_gpr1 (xs := [dst, src, lenBv]) (F := F) (by decide)
    (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dq, srcBs, rfl⟩))) hArgs rfl
    (Entails.trans hPre (Entails.trans (by dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ]; sep_perm)
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hlen, hdst, hsrc⟩ Entails.rfl))))
    fun r0 => by
      dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜r0 = dst⌝ ∗ (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ F)) ?_
      exact pure_sepConj_elim_left fun hr => hr ▸ hCont

private theorem step_pk_ser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {argVars : List ProofLib.V4.VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {Pre F : SepProp} {pkPtr : BitVec 64} {dqPk : Dfrac} {pk : PublicKey} {pa sa : Nat}
    (hArgs : ProofLib.V4.envGetList env argVars = [.int .w64 pkPtr])
    (hpa : mallocPhysCost 33 ≤ pa) (hsa : mallocSlotsCost 33 ≤ sa)
    (hPre : Pre ⊢ |==> (PublicKeyAt pkPtr dqPk pk ∗ m.Heap pa sa ∗ F))
    (hCont : ∀ ptr len : BitVec 64,
      (PublicKeyAt pkPtr dqPk pk ∗ BoxSliceRegsOwn m.Block ptr len pk.serialize ∗
        m.Heap (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33) ∗ F) ⊢
      wpOps (midArch arm64V4Arch (pksmProgHandler m ab)) .erased (pksmExtBase pl m)
        { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (.int .w64 len :: .int .w64 ptr :: env) k) :
    Pre ⊢ wpOps (midArch arm64V4Arch (pksmProgHandler m ab)) .erased (pksmExtBase pl m)
      { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call 4 5 argVars :: rest) env k :=
  step_ext_call_gpr2 (xs := [pkPtr]) (F := F) (by decide)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, pkPtr, dqPk, pk, pa, sa, rfl⟩)))) hArgs rfl
    (Entails.trans hPre (bupd_mono (Entails.trans (by sep_perm)
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hpa, hsa⟩ Entails.rfl)))))
    fun ptr len => Entails.trans (by sep_perm) (hCont ptr len)

private theorem step_enc_len {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {argVars : List ProofLib.V4.VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {Pre F : SepProp} {ptr : BitVec 64} {dq : Dfrac} {hdr : ProtoWirePreKeySignalMessageHdr}
    (hArgs : ProofLib.V4.envGetList env argVars = [.int .w64 ptr])
    (hlt : protoWirePreKeySignalMessageEncodedLen hdr < 2 ^ 64)
    (hPre : Pre ⊢ ProtoWirePreKeySignalMessageAt ptr dq hdr ∗ F)
    (hCont : (ProtoWirePreKeySignalMessageAt ptr dq hdr ∗ F) ⊢
      wpOps (midArch arm64V4Arch (pksmProgHandler m ab)) .erased (pksmExtBase pl m)
        { tlsBase := 0#64 } ab (fun o _ => onExit o) rest
        (.int .w64 (BitVec.ofNat 64 (protoWirePreKeySignalMessageEncodedLen hdr)) :: env) k) :
    Pre ⊢ wpOps (midArch arm64V4Arch (pksmProgHandler m ab)) .erased (pksmExtBase pl m)
      { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call 5 6 argVars :: rest) env k :=
  step_ext_call_gpr1 (xs := [ptr]) (F := F) (by decide)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ptr, dq, hdr, rfl⟩))))) hArgs rfl
    (Entails.trans hPre (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hlt⟩ Entails.rfl)))
    fun r0 => by
      dsimp only [encLenV4Spec, List.getD, List.getElem?_cons_zero, Option.getD]
      rw [AtomSep.sepConj_assoc]
      exact pure_sepConj_elim_left fun hr => by rw [hr]; exact hCont

private theorem step_varint {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {argVars : List ProofLib.V4.VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {Pre F : SepProp} {val vecPtr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hArgs : ProofLib.V4.envGetList env argVars = [.int .w64 val, .int .w64 vecPtr])
    (hfit : bs.length + (encodeVarint val).length ≤ cap)
    (hPre : Pre ⊢ VecU8CapOwn vecPtr bufPtr cap bs ∗ F)
    (hCont : ∀ r0 : BitVec 64, (VecU8CapOwn vecPtr bufPtr cap (bs ++ encodeVarint val) ∗ F) ⊢
      wpOps (midArch arm64V4Arch (pksmProgHandler m ab)) .erased (pksmExtBase pl m)
        { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    Pre ⊢ wpOps (midArch arm64V4Arch (pksmProgHandler m ab)) .erased (pksmExtBase pl m)
      { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call 6 3 argVars :: rest) env k :=
  step_ext_call_gpr1 (xs := [val, vecPtr]) (F := F) (by decide)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, val, vecPtr, bufPtr, cap, bs, rfl⟩)))))) hArgs rfl
    (Entails.trans hPre (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, hfit⟩ Entails.rfl)))
    hCont

private theorem ptsTo_to_uninit_bupd {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hl : bs.length = n) :
    ptsTo a .full bs ⊢ |==> ptsToUninit a n :=
  hl ▸ AtomSep.ptsTo_uninit_of_full a bs

private theorem bupd_pair {A B C D : SepProp}
    (h1 : A ⊢ |==> C) (h2 : B ⊢ |==> D) :
    (A ∗ B) ⊢ |==> (C ∗ D) :=
  Entails.trans (sepConj_mono h1 h2) (AtomSep.bupd_sepConj C D)

private theorem step_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {argVars : List ProofLib.V4.VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {Pre F : SepProp} {ptr size align : BitVec 64} {bs : List (BitVec 8)} {req pa sa : Nat}
    (hArgs : ProofLib.V4.envGetList env argVars = [.int .w64 ptr, .int .w64 size, .int .w64 align])
    (hNe : ptr ≠ 0#64) (hl : bs.length = req)
    (hPre : Pre ⊢ ptsTo ptr .full bs ∗ m.Block ptr req ∗ m.Heap pa sa ∗ F)
    (hCont : (m.Heap pa sa ∗ F) ⊢
      wpOps (midArch arm64V4Arch (pksmProgHandler m ab)) .erased (pksmExtBase pl m)
        { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ wpOps (midArch arm64V4Arch (pksmProgHandler m ab)) .erased (pksmExtBase pl m)
      { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call 8 8 argVars :: rest) env k :=
  step_ext_call_gpr0 (xs := [ptr, size, align]) (F := F) (by decide)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, rfl, ptr, req, pa, sa, rfl⟩)))))) hArgs rfl
    (Entails.trans hPre (Entails.trans (bupd_pair (ptsTo_to_uninit_bupd hl) (bupd_intro _))
      (bupd_mono (Entails.trans (by sep_perm)
        (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hNe⟩ Entails.rfl))))))
    hCont

private theorem lhs_sepExists {α : Sort _} {Φ : α → SepProp} {F G : SepProp}
    (h : ∀ x, Φ x ∗ F ⊢ G) : (∃ₛ x, Φ x) ∗ F ⊢ G :=
  Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left Φ F)) (sepExists_elim h)

private theorem lhs_pure {P : Prop} {A F G : SepProp}
    (h : P → A ∗ F ⊢ G) : (⌜P⌝ ∗ A) ∗ F ⊢ G := by
  rw [AtomSep.sepConj_assoc]; exact pure_sepConj_elim_left h

private theorem rustBoxSliceOwn_pack {block : BitVec 64 → Nat → SepProp}
    {hdrPtr bufPtr : BitVec 64} {bs : List (BitVec 8)}
    (h : hdrPtr.toNat + 16 ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full bufPtr ∗ ptsToU64 (hdrPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      if bs.length = 0 then emp else ptsTo bufPtr .full bs ∗ block bufPtr bs.length) ⊢
    RustBoxSliceOwn block hdrPtr .full bs := by
  dsimp only [RustBoxSliceOwn]
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left h ?_
  by_cases h0 : bs.length = 0 <;> (simp [h0]; exact Entails.rfl)

private abbrev pksmWpBlk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp) (blk : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (midArch arm64V4Arch (pksmProgHandler m ab)) .erased (pksmExtBase pl m)
    { tlsBase := 0#64 } pksmFnSplit ab post tailPost (fun o _ => onExit o) blk args

private def optKyberStackOwn (ab : AllocaId → BitVec 64) (kpClonePtr : BitVec 64)
    (kyberOpt : Option KyberPayload) : SepProp :=
  match kyberOpt with
  | none =>
      ptsToUninit (ab 0 + 44#64) 4 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
      ptsToU32 (ab 0 + 72#64) .full 0#32
  | some kp =>
      ptsToU32 (ab 0 + 44#64) .full kp.preKeyId ∗
      ptsToU64 (ab 0 + 48#64) .full kpClonePtr ∗
      ptsToU32 (ab 0 + 72#64) .full 1#32

private def optKyberStackAfterB17 (ab : AllocaId → BitVec 64) (kpClonePtr : BitVec 64)
    (kyberOpt : Option KyberPayload) : SepProp :=
  match kyberOpt with
  | none =>
      (∃ₛ bs4 bs8 : List (BitVec 8),
        ⌜bs4.length = 4 ∧ bs8.length = 8⌝ ∗
        ptsTo (ab 0 + 44#64) .full bs4 ∗ ptsTo (ab 0 + 48#64) .full bs8) ∗
      ptsToU32 (ab 0 + 72#64) .full 0#32
  | some kp =>
      ptsToU32 (ab 0 + 44#64) .full kp.preKeyId ∗
      ptsToU64 (ab 0 + 48#64) .full kpClonePtr ∗
      ptsToU32 (ab 0 + 72#64) .full 1#32

private def optKyberLenWord : Option KyberPayload → BitVec 64
  | none => vecNoneNicheWord
  | some kp => BitVec.ofNat 64 kp.ciphertext.length

private theorem bv64_msb_zero_of_lt63 {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n &&& 9223372036854775808#64 == 0#64) = true := by
  have hx : (BitVec.ofNat 64 n).toNat < 2 ^ 63 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h
  have hlt : BitVec.ofNat 64 n < 9223372036854775808#64 := hx
  generalize BitVec.ofNat 64 n = x at hlt ⊢
  bv_solve

private theorem ptsTo_encodeLE_w8 (a : BitVec 64) (dq : Dfrac) (v : BitVec 8) :
    ptsTo a dq (Val.encodeLE .w8 (.int .w8 v)) = ptsToU8 a dq v := rfl
private theorem ptsTo_encodeLE_w32 (a : BitVec 64) (dq : Dfrac) (v : BitVec 32) :
    ptsTo a dq (Val.encodeLE .w32 (.int .w32 v)) = ptsToU32 a dq v := rfl
private theorem ptsTo_encodeLE_w64 (a : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsTo a dq (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 a dq v := rfl
private theorem ptsTo_encodeLE_v128 (a : BitVec 64) (dq : Dfrac) (v : BitVec 128) :
    ptsTo a dq (Val.encodeLE .w128 (.v128 v)) = ptsToU128 a dq v := rfl

private theorem pksm_b0_to_b10 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr w0 w1 w2 w3 w4 : BitVec 64}
    {kyberOpt : Option KyberPayload} {sm : SignalMessage} {pa sa : Nat} {F : SepProp}
    (hbnd : PksmNewBounded kyberOpt sm)
    (hpa : optKyberClonePhys kyberOpt ≤ pa) (hsa : optKyberCloneSlots kyberOpt ≤ sa)
    (hCont : ∀ kpClonePtr : BitVec 64,
      (∀ kp, kyberOpt = some kp → kp.ciphertext.length ≠ 0 →
        kpClonePtr ≠ 0#64 ∧ kpClonePtr.toNat + kp.ciphertext.length ≤ 2 ^ 64) →
      (ptsToU64 (ab 0 + 368#64) .full smPtr ∗
        OptKyberPayloadOwn m.Block kyberOptPtr .full kyberOpt ∗
        optKyberBufOwn m.Block kpClonePtr kyberOpt ∗
        optKyberStackOwn ab kpClonePtr kyberOpt ∗
        (|==> ptsToUninit (ab 0 + 56#64) 8) ∗
        ptsToU64 (ab 0 + 64#64) .full sretPtr ∗
        ptsToU32 (ab 0 + 76#64) .full (w2.truncate 32) ∗
        ptsToU64 (ab 0 + 80#64) .full smPtr ∗
        ptsToU64 (ab 0 + 88#64) .full kyberOptPtr ∗
        m.Heap (pa - optKyberClonePhys kyberOpt) (sa - optKyberCloneSlots kyberOpt) ∗ F) ⊢
      pksmWpBlk m ab post tailPost 10
        [.int .w64 baseKeyPtr, .int .w64 (BitVec.zeroExtend 64 (w4.truncate 32)),
         .int .w64 ikPtr, .int .w64 (BitVec.zeroExtend 64 (w1.truncate 32)),
         .int .w64 (BitVec.zeroExtend 64 (w3.truncate 32)),
         .int .w64 (BitVec.zeroExtend 64 (w0.truncate 32)),
         .int .w64 (ab 0 + 272#64), .int .w64 (optKyberLenWord kyberOpt)]) :
    (ptsToU64 (ab 0 + 368#64) .full smPtr ∗
      OptKyberPayloadOwn m.Block kyberOptPtr .full kyberOpt ∗
      m.Heap pa sa ∗
      ptsToUninit (ab 0 + 44#64) 4 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
      ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
      ptsToUninit (ab 0 + 72#64) 4 ∗ ptsToUninit (ab 0 + 76#64) 4 ∗
      ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 8 ∗ F) ⊢
    pksmWpBlk m ab post tailPost 0
      [.int .w64 sretPtr, .int .w64 w0, .int .w64 w1, .int .w64 w2, .int .w64 w3,
       .int .w64 w4, .int .w64 kyberOptPtr, .int .w64 baseKeyPtr, .int .w64 ikPtr] := by
  cases kyberOpt with
  | none =>
      refine Entails.trans (by sep_perm : _ ⊢ OptKyberPayloadOwn m.Block kyberOptPtr .full none ∗ _) ?_
      dsimp only [OptKyberPayloadOwn]
      refine lhs_sepExists fun tail16 => lhs_pure fun ⟨hkyb24, htail16⟩ => ?_
      prog_steps_block
      prog_steps_block
      refine Entails.trans ?_ (hCont 0#64 (fun _ h => nomatch h))
      dsimp only [OptKyberPayloadOwn, optKyberBufOwn, optKyberStackOwn, optKyberClonePhys, optKyberCloneSlots]
      simp only [ptsTo_encodeLE_w32, ptsTo_encodeLE_w64, Nat.sub_zero]
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ tail16)))
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hkyb24, htail16⟩ Entails.rfl)))
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 56#64) 8 ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (bupd_intro _)) (by sep_perm)
  | some kp =>
      refine Entails.trans (by sep_perm : _ ⊢ OptKyberPayloadOwn m.Block kyberOptPtr .full (some kp) ∗ _) ?_
      dsimp only [OptKyberPayloadOwn, RustBoxSliceOwn]
      refine lhs_sepExists fun pad4 => lhs_pure fun ⟨hkyb24, hpad4⟩ => ?_
      rw [AtomSep.sepConj_assoc]
      refine lhs_sepExists fun kpBufPtr => lhs_pure fun ⟨hkpHdr, hkp63, hkpNe, hkpBnd⟩ => ?_
      have hkpHi := bv64_msb_zero_of_lt63 hkp63
      prog_steps_block
      prog_branch_false by simp [hkpNe]
      prog_steps_block
      prog_branch_true by exact hkpHi
      prog_steps_block
      by_cases hlen0 : kp.ciphertext.length = 0
      · prog_branch_true by simp [hlen0]
        prog_steps_block
        prog_steps_block
        refine Entails.trans ?_ (hCont 1#64 (fun _ h hne => by cases h; exact absurd hlen0 hne))
        dsimp only [OptKyberPayloadOwn, RustBoxSliceOwn, optKyberBufOwn, optKyberStackOwn,
          optKyberClonePhys, optKyberCloneSlots, vecU8ClonePhysCost, vecU8CloneSlotsCost]
        simp only [ptsTo_encodeLE_w32, ptsTo_encodeLE_w64, hlen0, ↓reduceIte, Nat.sub_zero]
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ pad4)))
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hkyb24, hpad4⟩ Entails.rfl)))
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_left _ (sepExists_intro _ kpBufPtr))))
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_left _
          (pure_sepConj_intro_left ⟨hkpHdr, by omega, hkpNe, by simpa [hlen0] using hkpBnd⟩ Entails.rfl))))
        refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 56#64) 8 ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (bupd_intro _)) (by sep_perm)
      · prog_branch_false by
          rw [beq_eq_false_iff_ne]
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : kp.ciphertext.length < 2 ^ 64)] at this
          exact hlen0 this
        simp only [hlen0, ↓reduceIte]
        dsimp only [PksmNewBounded, optKyberLen] at hbnd
        have hkpLeMax : kp.ciphertext.length ≤ MAX_MALLOC_REQ := by omega
        have hkpToNat : (BitVec.ofNat 64 kp.ciphertext.length).toNat = kp.ciphertext.length :=
          Nat.mod_eq_of_lt (by omega)
        dsimp only [optKyberClonePhys, optKyberCloneSlots, vecU8ClonePhysCost, vecU8CloneSlotsCost] at hpa hsa
        simp only [hlen0, ↓reduceIte] at hpa hsa
        prog_steps_block
        refine step_shim rfl ?_
        prog_steps_block
        refine step_alloc rfl (by omega) (by omega) (by decide) (by rw [hkpToNat]; simp; omega)
          (by simpa [hkpToNat] using hpa) (by simpa [hkpToNat] using hsa) (by sep_perm)
          fun kpClonePtr hclNe hclAl hclVa hcl64 => ?_
        rw [hkpToNat] at hclVa hcl64 ⊢
        prog_steps_block
        prog_branch_false by simp [hclNe]
        prog_steps_block
        refine step_memcpy (dq := .full) (srcBs := kp.ciphertext) rfl (by rw [hkpToNat])
          (by rw [hkpToNat]; exact hcl64) (by rw [hkpToNat]; exact hkpBnd) (by rw [hkpToNat]; sep_perm) ?_
        prog_steps_block
        prog_steps_block
        refine Entails.trans ?_ (hCont kpClonePtr (fun _ h _ => by cases h; exact ⟨hclNe, hcl64⟩))
        dsimp only [OptKyberPayloadOwn, RustBoxSliceOwn, optKyberBufOwn, optKyberStackOwn,
          optKyberClonePhys, optKyberCloneSlots, vecU8ClonePhysCost, vecU8CloneSlotsCost]
        simp only [ptsTo_encodeLE_w32, hlen0, ↓reduceIte]
        refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 56#64) .full baseKeyPtr ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (ptsTo_to_uninit_bupd (AtomSep.Pure.leBytes64_length _))) ?_
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ pad4)))
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hkyb24, hpad4⟩ Entails.rfl)))
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_left _ (sepExists_intro _ kpBufPtr))))
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_left _
          (pure_sepConj_intro_left ⟨hkpHdr, hkp63, hkpNe, hkpBnd⟩ Entails.rfl))))
        sep_perm

private def smCloneBufOwn (block : BitVec 64 → Nat → SepProp) (smClonePtr : BitVec 64)
    (sm : SignalMessage) : SepProp :=
  if sm.serialized.length = 0 then emp
  else ptsTo smClonePtr .full sm.serialized ∗ block smClonePtr sm.serialized.length

private theorem pksm_b10_to_b17 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {baseKeyPtr ikPtr smPtr kybLenWord w0 w1 w3 w4 : BitVec 64}
    {dqBk dqIk : Dfrac} {baseKey : PublicKey} {ik : IdentityKey} {sm : SignalMessage}
    {innerAddrs : Option (List (BitVec 8))} {kyberOpt : Option KyberPayload}
    {pa sa : Nat} {F : SepProp}
    (hbnd : PksmNewBounded kyberOpt sm)
    (hpa : mallocPhysCost 33 + mallocPhysCost 33 + vecU8ClonePhysCost sm.serialized ≤ pa)
    (hsa : mallocSlotsCost 33 + mallocSlotsCost 33 + vecU8CloneSlotsCost sm.serialized ≤ sa)
    (hCont : ∀ bkSerPtr bkSerLen ikSerPtr ikSerLen smClonePtr : BitVec 64,
      (sm.serialized.length ≠ 0 → smClonePtr ≠ 0#64 ∧ smClonePtr.toNat + sm.serialized.length ≤ 2 ^ 64) →
      (PublicKeyAt baseKeyPtr dqBk baseKey ∗
        IdentityKeyAt ikPtr dqIk ik ∗
        SignalMessageOwn m.Block smPtr .full sm innerAddrs ∗
        BoxSliceRegsOwn m.Block bkSerPtr bkSerLen baseKey.serialize ∗
        BoxSliceRegsOwn m.Block ikSerPtr ikSerLen ik.publicKey.serialize ∗
        smCloneBufOwn m.Block smClonePtr sm ∗
        ptsToU64 (ab 0 + 8#64) .full ikPtr ∗
        (|==> ptsToUninit (ab 0 + 24#64) 8) ∗
        ptsToU32 (ab 0 + 36#64) .full (w0.truncate 32) ∗
        ptsToU32 (ab 0 + 40#64) .full (w4.truncate 32) ∗
        ptsToU64 (ab 0 + 56#64) .full baseKeyPtr ∗
        ptsToU64 (ab 0 + 80#64) .full smPtr ∗
        m.Heap (pa - mallocPhysCost 33 - mallocPhysCost 33 - vecU8ClonePhysCost sm.serialized)
               (sa - mallocSlotsCost 33 - mallocSlotsCost 33 - vecU8CloneSlotsCost sm.serialized) ∗ F) ⊢
      pksmWpBlk m ab post tailPost 17
        [.int .w64 1#64, .int .w64 ikSerPtr, .int .w64 ikSerLen,
         .int .w64 (BitVec.zeroExtend 64 (w1.truncate 32)),
         .int .w64 (BitVec.zeroExtend 64 (w3.truncate 32)),
         .int .w64 smClonePtr, .int .w64 (ab 0 + 272#64), .int .w64 kybLenWord,
         .int .w64 bkSerLen, .int .w64 (BitVec.ofNat 64 sm.serialized.length),
         .int .w64 bkSerPtr]) :
    (PublicKeyAt baseKeyPtr dqBk baseKey ∗
      IdentityKeyAt ikPtr dqIk ik ∗
      SignalMessageOwn m.Block smPtr .full sm innerAddrs ∗
      m.Heap pa sa ∗
      ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
      ptsToUninit (ab 0 + 36#64) 4 ∗ ptsToUninit (ab 0 + 40#64) 4 ∗
      (|==> ptsToUninit (ab 0 + 56#64) 8) ∗ ptsToU64 (ab 0 + 80#64) .full smPtr ∗ F) ⊢
    pksmWpBlk m ab post tailPost 10
      [.int .w64 baseKeyPtr, .int .w64 (BitVec.zeroExtend 64 (w4.truncate 32)),
       .int .w64 ikPtr, .int .w64 (BitVec.zeroExtend 64 (w1.truncate 32)),
       .int .w64 (BitVec.zeroExtend 64 (w3.truncate 32)),
       .int .w64 (BitVec.zeroExtend 64 (w0.truncate 32)),
       .int .w64 (ab 0 + 272#64), .int .w64 kybLenWord] := by
  prog_steps_block
  refine step_pk_ser (dqPk := dqBk) (pk := baseKey) (pa := pa) (sa := sa) rfl (by omega) (by omega)
    (Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 56#64) 8) ∗ _)
      (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
    fun bkSerPtr bkSerLen => ?_
  prog_steps_block
  refine step_pk_ser (dqPk := dqIk) (pk := ik.publicKey)
    (pa := pa - mallocPhysCost 33) (sa := sa - mallocSlotsCost 33) rfl (by omega) (by omega)
    (Entails.trans (by dsimp only [IdentityKeyAt]; sep_perm) (bupd_intro _)) fun ikSerPtr ikSerLen => ?_
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢ SignalMessageOwn m.Block smPtr .full sm innerAddrs ∗ _) ?_
  dsimp only [SignalMessageOwn]
  refine lhs_sepExists fun smPad => lhs_pure fun ⟨hsm120, hsmPad⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ RustBoxSliceOwn m.Block (smPtr + 40#64) .full sm.serialized ∗ _) ?_
  conv_lhs => arg 1; dsimp only [RustBoxSliceOwn]
  refine lhs_sepExists fun smBufPtr => lhs_pure fun ⟨hsmHdr, hsm63, hsmNe, hsmBnd⟩ => ?_
  have hsm48 : smPtr + 40#64 + 8#64 = smPtr + 48#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [hsm48]
  have hsmHi := bv64_msb_zero_of_lt63 hsm63
  prog_steps_block
  prog_branch_true by exact hsmHi
  prog_steps_block
  by_cases hlen0 : sm.serialized.length = 0
  · prog_branch_true by simp [hlen0]
    prog_steps_block
    refine Entails.trans ?_ (hCont bkSerPtr bkSerLen ikSerPtr ikSerLen 1#64 (fun h => absurd hlen0 h))
    dsimp only [SignalMessageOwn, IdentityKeyAt, smCloneBufOwn, vecU8ClonePhysCost, vecU8CloneSlotsCost]
    simp only [ptsTo_encodeLE_w32, ptsTo_encodeLE_w64, hlen0, ↓reduceIte, Nat.sub_zero]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ smPad))))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨hsm120, hsmPad⟩ Entails.rfl))))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
        (rustBoxSliceOwn_pack ⟨hsmHdr, hsm63, hsmNe, hsmBnd⟩)))))))
    rw [hsm48]; simp only [hlen0, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 24#64) 8 ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_intro _)) (by sep_perm)
  · prog_branch_false by
      rw [beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sm.serialized.length < 2 ^ 64)] at this
      exact hlen0 this
    simp only [hlen0, ↓reduceIte]
    dsimp only [PksmNewBounded] at hbnd
    have hsmLeMax : sm.serialized.length ≤ MAX_MALLOC_REQ := by omega
    have hsmToNat : (BitVec.ofNat 64 sm.serialized.length).toNat = sm.serialized.length :=
      Nat.mod_eq_of_lt (by omega)
    dsimp only [vecU8ClonePhysCost, vecU8CloneSlotsCost] at hpa hsa
    simp only [hlen0, ↓reduceIte] at hpa hsa
    prog_steps_block
    refine step_shim rfl ?_
    prog_steps_block
    refine step_alloc (pa := pa - mallocPhysCost 33 - mallocPhysCost 33)
      (sa := sa - mallocSlotsCost 33 - mallocSlotsCost 33) rfl
      (by omega) (by omega) (by decide) (by rw [hsmToNat]; simp; omega)
      (by rw [hsmToNat]; omega) (by rw [hsmToNat]; omega) (by sep_perm)
      fun smClonePtr hclNe hclAl hclVa hcl64 => ?_
    rw [hsmToNat] at hclVa hcl64 ⊢
    prog_steps_block
    prog_branch_false by simp [hclNe]
    prog_steps_block
    refine step_memcpy (dq := .full) (srcBs := sm.serialized) rfl (by rw [hsmToNat])
      (by rw [hsmToNat]; exact hcl64) (by rw [hsmToNat]; exact hsmBnd) (by rw [hsmToNat]; sep_perm) ?_
    prog_steps_block
    refine Entails.trans ?_ (hCont bkSerPtr bkSerLen ikSerPtr ikSerLen smClonePtr (fun _ => ⟨hclNe, hcl64⟩))
    dsimp only [SignalMessageOwn, IdentityKeyAt, smCloneBufOwn, vecU8ClonePhysCost, vecU8CloneSlotsCost]
    simp only [hlen0, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 24#64) .full bkSerLen ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (ptsTo_to_uninit_bupd (AtomSep.Pure.leBytes64_length _))) ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ smPad))))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨hsm120, hsmPad⟩ Entails.rfl))))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
        (rustBoxSliceOwn_pack ⟨hsmHdr, hsm63, hsmNe, hsmBnd⟩)))))))
    rw [hsm48]; simp only [hlen0, ↓reduceIte]
    sep_perm

private theorem pack_optWireVecSlot_some {ptr bufPtr : BitVec 64} {cap len : Nat}
    (hb : ptr.toNat + 24 ≤ 2 ^ 64) (hc : cap < 2 ^ 63) (hl : len < 2 ^ 63) :
    (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 len)) ⊢
    OptWireVecSlotAt ptr .full (some ⟨cap, bufPtr, len⟩) :=
  pure_sepConj_intro_left ⟨hb, hc, hl⟩ Entails.rfl

private theorem pack_optWireVecSlot_none {ptr w1 w2 : BitVec 64}
    (hb : ptr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsToU64 (ptr + 8#64) .full w1 ∗
      ptsToU64 (ptr + 16#64) .full w2) ⊢
    OptWireVecSlotAt ptr .full none := by
  dsimp only [OptWireVecSlotAt]
  have h16 : (AsmCore.leBytes64 w1 ++ AsmCore.leBytes64 w2).length = 16 := by simp
  refine Entails.trans ?_ (sepExists_intro _ (AsmCore.leBytes64 w1 ++ AsmCore.leBytes64 w2))
  refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hb, h16⟩ Entails.rfl)
  rw [ptsTo_append (by simp), AtomSep.Pure.leBytes64_length, BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]
  exact Entails.rfl

private theorem pack_optU32Word_u32 {ptr : BitVec 64} {wTag wVal : BitVec 32} {opt : Option (BitVec 32)}
    (hb : ptr.toNat + 8 ≤ 2 ^ 64)
    (hopt : match opt with | none => wTag = 0#32 | some id => wTag = 1#32 ∧ wVal = id) :
    (ptsToU32 ptr .full wTag ∗ ptsToU32 (ptr + 4#64) .full wVal) ⊢ OptU32WordAt ptr .full opt := by
  cases opt with
  | none =>
      subst hopt; dsimp only [OptU32WordAt]
      refine Entails.trans ?_ (sepExists_intro _ (AsmCore.leBytes32 wVal))
      exact pure_sepConj_intro_left ⟨hb, AtomSep.Pure.leBytes32_length wVal⟩ Entails.rfl
  | some id =>
      rcases hopt with ⟨rfl, rfl⟩; dsimp only [OptU32WordAt]
      exact pure_sepConj_intro_left hb Entails.rfl

private theorem forget_optWireVecSlot (ptr : BitVec 64) (opt : Option WireVecSlot) :
    OptWireVecSlotAt ptr .full opt ⊢ |==> ptsToUninit ptr 24 := by
  cases opt with
  | none =>
      dsimp only [OptWireVecSlotAt]
      refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
      refine Entails.trans (bupd_pair (ptsTo_to_uninit_bupd (AtomSep.Pure.leBytes64_length _))
        (ptsTo_to_uninit_bupd ht)) (bupd_mono ?_)
      rw [← ptsToUninit_add (addr := ptr) (m := 8) (n := 16) (by omega)]
      exact Entails.rfl
  | some s =>
      dsimp only [OptWireVecSlotAt]
      refine pure_sepConj_elim_left fun ⟨_, _, _⟩ => ?_
      refine Entails.trans (bupd_pair (ptsTo_to_uninit_bupd (AtomSep.Pure.leBytes64_length _))
        (bupd_pair (ptsTo_to_uninit_bupd (AtomSep.Pure.leBytes64_length _))
          (ptsTo_to_uninit_bupd (AtomSep.Pure.leBytes64_length _)))) (bupd_mono ?_)
      rw [show ptr + 16#64 = ptr + 8#64 + 8#64 by rw [BitVec.add_assoc]; rfl,
          ← ptsToUninit_add (addr := ptr + 8#64) (m := 8) (n := 8) (by omega),
          ← ptsToUninit_add (addr := ptr) (m := 8) (n := 16) (by omega)]
      exact Entails.rfl

private theorem forget_optU32Word (ptr : BitVec 64) (opt : Option (BitVec 32)) :
    OptU32WordAt ptr .full opt ⊢ |==> ptsToUninit ptr 8 := by
  cases opt with
  | none =>
      dsimp only [OptU32WordAt]
      refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨_, hp⟩ => ?_
      refine Entails.trans (bupd_pair (ptsTo_to_uninit_bupd (AtomSep.Pure.leBytes32_length _))
        (ptsTo_to_uninit_bupd hp)) (bupd_mono ?_)
      rw [← ptsToUninit_add (addr := ptr) (m := 4) (n := 4) (by omega)]; exact Entails.rfl
  | some v =>
      dsimp only [OptU32WordAt]
      refine pure_sepConj_elim_left fun _ => ?_
      refine Entails.trans (bupd_pair (ptsTo_to_uninit_bupd (AtomSep.Pure.leBytes32_length _))
        (ptsTo_to_uninit_bupd (AtomSep.Pure.leBytes32_length _))) (bupd_mono ?_)
      rw [← ptsToUninit_add (addr := ptr) (m := 4) (n := 4) (by omega)]; exact Entails.rfl

private theorem forget_protoWireHdr (ptr : BitVec 64) (hdr : ProtoWirePreKeySignalMessageHdr) :
    ProtoWirePreKeySignalMessageAt ptr .full hdr ⊢ |==> ptsToUninit ptr 128 := by
  dsimp only [ProtoWirePreKeySignalMessageAt]
  refine pure_sepConj_elim_left fun _ => ?_
  refine Entails.trans (bupd_pair (forget_optWireVecSlot _ _)
    (bupd_pair (forget_optWireVecSlot _ _)
      (bupd_pair (forget_optWireVecSlot _ _)
        (bupd_pair (forget_optWireVecSlot _ _)
          (bupd_pair (forget_optU32Word _ _)
            (bupd_pair (forget_optU32Word _ _)
              (bupd_pair (forget_optU32Word _ _) (forget_optU32Word _ _)))))))) (bupd_mono ?_)
  rw [show (ptsToUninit (ptr + 0x70#64) 8 ∗ ptsToUninit (ptr + 0x78#64) 8) = ptsToUninit (ptr + 0x70#64) 16 from by
        rw [show ptr + 0x78#64 = ptr + 0x70#64 + 8#64 by rw [BitVec.add_assoc]; rfl, ← ptsToUninit_add (m := 8) (n := 8) (by omega)],
      show (ptsToUninit (ptr + 0x68#64) 8 ∗ ptsToUninit (ptr + 0x70#64) 16) = ptsToUninit (ptr + 0x68#64) 24 from by
        rw [show ptr + 0x70#64 = ptr + 0x68#64 + 8#64 by rw [BitVec.add_assoc]; rfl, ← ptsToUninit_add (m := 8) (n := 16) (by omega)],
      show (ptsToUninit (ptr + 0x60#64) 8 ∗ ptsToUninit (ptr + 0x68#64) 24) = ptsToUninit (ptr + 0x60#64) 32 from by
        rw [show ptr + 0x68#64 = ptr + 0x60#64 + 8#64 by rw [BitVec.add_assoc]; rfl, ← ptsToUninit_add (m := 8) (n := 24) (by omega)],
      show (ptsToUninit (ptr + 0x48#64) 24 ∗ ptsToUninit (ptr + 0x60#64) 32) = ptsToUninit (ptr + 0x48#64) 56 from by
        rw [show ptr + 0x60#64 = ptr + 0x48#64 + 24#64 by rw [BitVec.add_assoc]; rfl, ← ptsToUninit_add (m := 24) (n := 32) (by omega)],
      show (ptsToUninit (ptr + 0x30#64) 24 ∗ ptsToUninit (ptr + 0x48#64) 56) = ptsToUninit (ptr + 0x30#64) 80 from by
        rw [show ptr + 0x48#64 = ptr + 0x30#64 + 24#64 by rw [BitVec.add_assoc]; rfl, ← ptsToUninit_add (m := 24) (n := 56) (by omega)],
      show (ptsToUninit (ptr + 0x18#64) 24 ∗ ptsToUninit (ptr + 0x30#64) 80) = ptsToUninit (ptr + 0x18#64) 104 from by
        rw [show ptr + 0x30#64 = ptr + 0x18#64 + 24#64 by rw [BitVec.add_assoc]; rfl, ← ptsToUninit_add (m := 24) (n := 80) (by omega)],
      ← ptsToUninit_add (addr := ptr) (m := 24) (n := 104) (by omega)]
  exact Entails.rfl

private theorem pack_optKyberStackAfterB17_none (ab : AllocaId → BitVec 64) (kpClonePtr : BitVec 64)
    {bs4 bs8 : List (BitVec 8)} (h4 : bs4.length = 4) (h8 : bs8.length = 8) :
    (ptsTo (ab 0 + 44#64) .full bs4 ∗ ptsTo (ab 0 + 48#64) .full bs8 ∗
      ptsToU32 (ab 0 + 72#64) .full 0#32) ⊢ optKyberStackAfterB17 ab kpClonePtr none := by
  dsimp only [optKyberStackAfterB17]
  refine Entails.trans (by sep_perm : _ ⊢ (ptsTo (ab 0 + 44#64) .full bs4 ∗ ptsTo (ab 0 + 48#64) .full bs8) ∗ ptsToU32 (ab 0 + 72#64) .full 0#32) ?_
  refine sepConj_mono_left _ ?_
  refine Entails.trans ?_ (sepExists_intro _ bs4)
  refine Entails.trans ?_ (sepExists_intro _ bs8)
  exact pure_sepConj_intro_left ⟨h4, h8⟩ Entails.rfl

private def pksmWireHdr (regId spkId : BitVec 32) (opkId : Option (BitVec 32))
    (kyberOpt : Option KyberPayload) (kpClonePtr bkSerPtr ikSerPtr smClonePtr : BitVec 64)
    (sm : SignalMessage) : ProtoWirePreKeySignalMessageHdr :=
  { kyberCiphertext := kyberOpt.map fun kp => ⟨kp.ciphertext.length, kpClonePtr, kp.ciphertext.length⟩
    baseKey := some ⟨33, bkSerPtr, 33⟩
    identityKey := some ⟨33, ikSerPtr, 33⟩
    message := some ⟨sm.serialized.length, smClonePtr, sm.serialized.length⟩
    registrationId := some regId
    preKeyId := opkId
    signedPreKeyId := some spkId
    kyberPreKeyId := kyberOpt.map (·.preKeyId) }

private theorem pksmWireHdr_encodedLen_eq (regId spkId : BitVec 32) (opkId : Option (BitVec 32))
    (kyberOpt : Option KyberPayload) (kpClonePtr bkSerPtr ikSerPtr smClonePtr : BitVec 64)
    (baseKey : PublicKey) (ik : IdentityKey) (sm : SignalMessage)
    (hbnd : PksmNewBounded kyberOpt sm) :
    protoWirePreKeySignalMessageEncodedLen
      (pksmWireHdr regId spkId opkId kyberOpt kpClonePtr bkSerPtr ikSerPtr smClonePtr sm) =
      (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length := by
  have hbk := pubKey_serialize_len baseKey
  have hik : ik.serialize.length = 33 := pubKey_serialize_len ik.publicKey
  have hmax := max_malloc_req_lt_pow63
  dsimp only [PksmNewBounded, optKyberLen] at hbnd
  refine protoWirePreKeySignalMessageEncodedLen_eq _ _ rfl (by simp [pksmWireHdr, pksmProtoMsg, hbk])
    (by simp [pksmWireHdr, pksmProtoMsg, hik]) (by simp [pksmWireHdr, pksmProtoMsg])
    rfl rfl (by cases kyberOpt <;> rfl) (by cases kyberOpt <;> rfl)
    (by intro v hv; simp [pksmProtoMsg] at hv; subst hv; omega)
    (by intro v hv; simp [pksmProtoMsg] at hv; subst hv; omega)
    (by intro v hv; simp [pksmProtoMsg] at hv; subst hv; omega)
    (by intro v hv; cases kyberOpt with
        | none => simp [pksmProtoMsg] at hv
        | some kp => simp only [pksmProtoMsg, Option.map] at hv hbnd; cases hv; omega)

private theorem pksm_b17_to_b18 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {bkSerPtr bkSerLen ikSerPtr ikSerLen smClonePtr kpClonePtr w1 w2 w3 w4 : BitVec 64}
    {regId spkId : BitVec 32} {opkId : Option (BitVec 32)}
    {kyberOpt : Option KyberPayload} {baseKey : PublicKey} {ik : IdentityKey} {sm : SignalMessage}
    {F : SepProp}
    (hab0_bd : (ab 0).toNat + 272 ≤ 2 ^ 64)
    (hw1 : w1.truncate 32 = regId) (hopk : opkMatches opkId (w2.truncate 32) (w3.truncate 32))
    (hw4 : w4.truncate 32 = spkId) (hbnd : PksmNewBounded kyberOpt sm)
    (hCont :
      let wireLen := (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length
      bkSerPtr ≠ 0#64 → bkSerPtr.toNat + 33 ≤ 2 ^ 64 →
      ikSerPtr ≠ 0#64 → ikSerPtr.toNat + 33 ≤ 2 ^ 64 →
      (ptsTo bkSerPtr .full baseKey.serialize ∗ m.Block bkSerPtr 33 ∗
        ptsTo ikSerPtr .full ik.publicKey.serialize ∗ m.Block ikSerPtr 33 ∗
        optKyberStackAfterB17 ab kpClonePtr kyberOpt ∗
        ptsToU64 (ab 0 + 16#64) .full ikSerPtr ∗
        ptsToU32 (ab 0 + 24#64) .full regId ∗
        ptsToUninit (ab 0 + 28#64) 4 ∗
        ptsToU32 (ab 0 + 40#64) .full spkId ∗
        ptsToU32 (ab 0 + 76#64) .full (w2.truncate 32) ∗
        ProtoWirePreKeySignalMessageAt (ab 0 + 96#64) .full
          (pksmWireHdr regId spkId opkId kyberOpt kpClonePtr bkSerPtr ikSerPtr smClonePtr sm) ∗ F) ⊢
      pksmWpBlk m ab post tailPost 18
        [.int .w64 (BitVec.zeroExtend 64 spkId), .int .w64 33#64,
         .int .w64 (BitVec.ofNat 64 (1 + wireLen)),
         .int .w64 (BitVec.zeroExtend 64 (w3.truncate 32)),
         .int .w64 smClonePtr, .int .w64 (ab 0 + 272#64),
         .int .w64 (BitVec.zeroExtend 64 (w2.truncate 32)),
         .int .w64 (optKyberLenWord kyberOpt), .int .w64 33#64,
         .int .w64 (BitVec.ofNat 64 sm.serialized.length), .int .w64 bkSerPtr]) :
    (BoxSliceRegsOwn m.Block bkSerPtr bkSerLen baseKey.serialize ∗
      BoxSliceRegsOwn m.Block ikSerPtr ikSerLen ik.publicKey.serialize ∗
      optKyberStackOwn ab kpClonePtr kyberOpt ∗
      ptsToUninit (ab 0 + 16#64) 8 ∗ (|==> ptsToUninit (ab 0 + 24#64) 8) ∗
      ptsToU32 (ab 0 + 40#64) .full (w4.truncate 32) ∗
      ptsToU32 (ab 0 + 76#64) .full (w2.truncate 32) ∗
      ptsToUninit (ab 0 + 96#64) 128 ∗ F) ⊢
    pksmWpBlk m ab post tailPost 17
      [.int .w64 1#64, .int .w64 ikSerPtr, .int .w64 ikSerLen,
       .int .w64 (BitVec.zeroExtend 64 (w1.truncate 32)),
       .int .w64 (BitVec.zeroExtend 64 (w3.truncate 32)),
       .int .w64 smClonePtr, .int .w64 (ab 0 + 272#64), .int .w64 (optKyberLenWord kyberOpt),
       .int .w64 bkSerLen, .int .w64 (BitVec.ofNat 64 sm.serialized.length),
       .int .w64 bkSerPtr] := by
  have hbkLen := pubKey_serialize_len baseKey
  have hikLen := pubKey_serialize_len ik.publicKey
  conv_lhs => arg 1; dsimp only [BoxSliceRegsOwn]
  refine lhs_pure fun ⟨_, hbkNe, hbkBnd, hbkL⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ BoxSliceRegsOwn m.Block ikSerPtr ikSerLen ik.publicKey.serialize ∗ _) ?_
  conv_lhs => arg 1; dsimp only [BoxSliceRegsOwn]
  refine lhs_pure fun ⟨_, hikNe, hikBnd, hikL⟩ => ?_
  simp only [hbkLen, hikLen, show (33 : Nat) ≠ 0 by omega, ↓reduceIte] at hbkL hbkBnd hikL hikBnd ⊢
  subst hbkL; subst hikL
  prog_enter
  refine Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 24#64) 8) ∗ _) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine Entails.trans (bupd_mono ?_)
    (@AtomSep.IPM.ElimBupd.elim_bupd _ AtomSep.IPM.instIpmLogicAtomSep _
      (@ProofLib.Arm64.V5.instElimBupdArm64MidWpOpsPure _ _ _ _ _ _ _ _ _ _
        (ProofLib.Arm64.V5.instElimBupdArm64MidWpOpsLoad ..)))
  prog_alloca_split (ab 0 + 24#64) into [4, 4]
  prog_alloca_split (ab 0 + 96#64) into [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hmax := max_malloc_req_lt_pow63
  have hwireEq := pksmWireHdr_encodedLen_eq regId spkId opkId kyberOpt kpClonePtr bkSerPtr ikSerPtr smClonePtr baseKey ik sm hbnd
  have hwireBnd := pksmProtoMsg_encode_len_bound regId opkId spkId kyberOpt baseKey ik sm hbnd
  have hwireLt63 : 1 + (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length < 2 ^ 63 := by omega
  have hsm63 : sm.serialized.length < 2 ^ 63 := by
    dsimp only [PksmNewBounded] at hbnd; omega
  have hab96 : (ab 0 + 96#64).toNat + 0x80 ≤ 2 ^ 64 := bv64_add_bound (ab 0) 96 128 272 hab0_bd (by omega)
  have hPackCommon : ∀ (hdr : ProtoWirePreKeySignalMessageHdr),
      hdr = pksmWireHdr regId spkId opkId kyberOpt kpClonePtr bkSerPtr ikSerPtr smClonePtr sm →
      (OptWireVecSlotAt (ab 0 + 96#64) .full hdr.kyberCiphertext ∗
        OptU32WordAt (ab 0 + 216#64) .full hdr.kyberPreKeyId ∗
        ptsToU64 (ab 0 + 120#64) .full 33#64 ∗ ptsToU64 (ab 0 + 128#64) .full bkSerPtr ∗ ptsToU64 (ab 0 + 136#64) .full 33#64 ∗
        ptsToU64 (ab 0 + 144#64) .full 33#64 ∗ ptsToU64 (ab 0 + 152#64) .full ikSerPtr ∗ ptsToU64 (ab 0 + 160#64) .full 33#64 ∗
        ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 sm.serialized.length) ∗ ptsToU64 (ab 0 + 176#64) .full smClonePtr ∗ ptsToU64 (ab 0 + 184#64) .full (BitVec.ofNat 64 sm.serialized.length) ∗
        ptsToU32 (ab 0 + 192#64) .full 1#32 ∗ ptsToU32 (ab 0 + 196#64) .full regId ∗
        ptsToU32 (ab 0 + 200#64) .full (w2.truncate 32) ∗ ptsToU32 (ab 0 + 204#64) .full (w3.truncate 32) ∗
        ptsToU32 (ab 0 + 208#64) .full 1#32 ∗ ptsToU32 (ab 0 + 212#64) .full spkId) ⊢
      ProtoWirePreKeySignalMessageAt (ab 0 + 96#64) .full hdr := by
    intro hdr hhdr; subst hhdr
    dsimp only [ProtoWirePreKeySignalMessageAt, pksmWireHdr]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine pure_sepConj_intro_left hab96 ?_
    refine Entails.trans ?_ (sepConj_mono Entails.rfl
      (sepConj_mono (pack_optWireVecSlot_some (bv64_add_bound (ab 0) 120 24 272 hab0_bd (by omega)) (by omega) (by omega))
        (sepConj_mono (pack_optWireVecSlot_some (bv64_add_bound (ab 0) 144 24 272 hab0_bd (by omega)) (by omega) (by omega))
          (sepConj_mono (pack_optWireVecSlot_some (bv64_add_bound (ab 0) 168 24 272 hab0_bd (by omega)) hsm63 hsm63)
            (sepConj_mono (pack_optU32Word_u32 (bv64_add_bound (ab 0) 192 8 272 hab0_bd (by omega)) ⟨rfl, rfl⟩)
              (sepConj_mono (pack_optU32Word_u32 (bv64_add_bound (ab 0) 200 8 272 hab0_bd (by omega))
                (wTag := w2.truncate 32) (wVal := w3.truncate 32) (by cases opkId <;> exact hopk))
                (sepConj_mono (pack_optU32Word_u32 (bv64_add_bound (ab 0) 208 8 272 hab0_bd (by omega)) ⟨rfl, rfl⟩)
                  Entails.rfl)))))))
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_perm
  cases kyberOpt with
  | none =>
      dsimp only [optKyberStackOwn, optKyberLenWord]
      prog_steps_block
      dsimp only [Val.decodeLE, ProofLib.V4.evalCorePureOp, Val.asInt, ProofLib.V4.W.bits]
      simp only [ptsTo_encodeLE_w32, ptsTo_encodeLE_w64, hw1, hw4]
      rename_i bs4 hbs4 bs8 hbs8
      refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToU64 (ab 0 + 96#64) .full vecNoneNicheWord ∗
          ptsToU64 (ab 0 + 104#64) .full (word64OfBytesLE bs8 0) ∗
          ptsToU64 (ab 0 + 112#64) .full vecNoneNicheWord) ∗
         (ptsToU32 (ab 0 + 216#64) .full 0#32 ∗
          ptsToU32 (ab 0 + 220#64) .full (BitVec.truncate 32 (BitVec.zeroExtend 64 (word32OfBytesLE bs4 0)))) ∗
         ptsToU64 (ab 0 + 120#64) .full 33#64 ∗ ptsToU64 (ab 0 + 128#64) .full bkSerPtr ∗ ptsToU64 (ab 0 + 136#64) .full 33#64 ∗
         ptsToU64 (ab 0 + 144#64) .full 33#64 ∗ ptsToU64 (ab 0 + 152#64) .full ikSerPtr ∗ ptsToU64 (ab 0 + 160#64) .full 33#64 ∗
         ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 sm.serialized.length) ∗ ptsToU64 (ab 0 + 176#64) .full smClonePtr ∗ ptsToU64 (ab 0 + 184#64) .full (BitVec.ofNat 64 sm.serialized.length) ∗
         ptsToU32 (ab 0 + 192#64) .full 1#32 ∗ ptsToU32 (ab 0 + 196#64) .full regId ∗
         ptsToU32 (ab 0 + 200#64) .full (w2.truncate 32) ∗ ptsToU32 (ab 0 + 204#64) .full (w3.truncate 32) ∗
         ptsToU32 (ab 0 + 208#64) .full 1#32 ∗ ptsToU32 (ab 0 + 212#64) .full spkId) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono
        (by simpa only [pksmWireHdr, Option.map, BitVec.add_assoc, BitVec.reduceAdd] using
          pack_optWireVecSlot_none (ptr := ab 0 + 96#64) (bv64_add_bound (ab 0) 96 24 272 hab0_bd (by omega)))
        (sepConj_mono
          (by simpa only [pksmWireHdr, Option.map, BitVec.add_assoc, BitVec.reduceAdd] using
            pack_optU32Word_u32 (ptr := ab 0 + 216#64) (opt := none) (bv64_add_bound (ab 0) 216 8 272 hab0_bd (by omega)) rfl)
          Entails.rfl)) (hPackCommon _ rfl))) ?_
      refine step_enc_len (dq := .full) (hdr := pksmWireHdr regId spkId opkId none kpClonePtr bkSerPtr ikSerPtr smClonePtr sm)
        rfl (by omega) Entails.rfl ?_
      rw [hwireEq]
      prog_steps_block
      prog_branch_false by
        simp [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits]; omega
      rw [show BitVec.ofNat 64 (pksmProtoMsg regId opkId spkId none baseKey ik sm).encode.length + 1#64 =
            BitVec.ofNat 64 (1 + (pksmProtoMsg regId opkId spkId none baseKey ik sm).encode.length) from by
          apply BitVec.eq_of_toNat_eq; simp; omega]
      refine Entails.trans ?_ (hCont hbkNe hbkBnd hikNe hikBnd)
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (ab 0 + 44#64) .full bs4 ∗ ptsTo (ab 0 + 48#64) .full bs8 ∗ ptsToU32 (ab 0 + 72#64) .full 0#32) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (pack_optKyberStackAfterB17_none ab kpClonePtr hbs4 hbs8)) (by sep_perm)
  | some kp =>
      dsimp only [optKyberStackOwn, optKyberLenWord]
      prog_steps_block
      simp only [ptsTo_encodeLE_w32, ptsTo_encodeLE_w64, hw1, hw4]
      have hkp63 : kp.ciphertext.length < 2 ^ 63 := by
        dsimp only [PksmNewBounded, optKyberLen] at hbnd; omega
      refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 kp.ciphertext.length) ∗
          ptsToU64 (ab 0 + 104#64) .full kpClonePtr ∗ ptsToU64 (ab 0 + 112#64) .full (BitVec.ofNat 64 kp.ciphertext.length)) ∗
         (ptsToU32 (ab 0 + 216#64) .full 1#32 ∗ ptsToU32 (ab 0 + 220#64) .full kp.preKeyId) ∗
         ptsToU64 (ab 0 + 120#64) .full 33#64 ∗ ptsToU64 (ab 0 + 128#64) .full bkSerPtr ∗ ptsToU64 (ab 0 + 136#64) .full 33#64 ∗
         ptsToU64 (ab 0 + 144#64) .full 33#64 ∗ ptsToU64 (ab 0 + 152#64) .full ikSerPtr ∗ ptsToU64 (ab 0 + 160#64) .full 33#64 ∗
         ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 sm.serialized.length) ∗ ptsToU64 (ab 0 + 176#64) .full smClonePtr ∗ ptsToU64 (ab 0 + 184#64) .full (BitVec.ofNat 64 sm.serialized.length) ∗
         ptsToU32 (ab 0 + 192#64) .full 1#32 ∗ ptsToU32 (ab 0 + 196#64) .full regId ∗
         ptsToU32 (ab 0 + 200#64) .full (w2.truncate 32) ∗ ptsToU32 (ab 0 + 204#64) .full (w3.truncate 32) ∗
         ptsToU32 (ab 0 + 208#64) .full 1#32 ∗ ptsToU32 (ab 0 + 212#64) .full spkId) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono
        (by simpa only [pksmWireHdr, Option.map, BitVec.add_assoc, BitVec.reduceAdd] using
          pack_optWireVecSlot_some (ptr := ab 0 + 96#64) (bv64_add_bound (ab 0) 96 24 272 hab0_bd (by omega)) hkp63 hkp63)
        (sepConj_mono
          (by simpa only [pksmWireHdr, Option.map, BitVec.add_assoc, BitVec.reduceAdd] using
            pack_optU32Word_u32 (ptr := ab 0 + 216#64) (opt := some kp.preKeyId) (bv64_add_bound (ab 0) 216 8 272 hab0_bd (by omega)) ⟨rfl, rfl⟩)
          Entails.rfl)) (hPackCommon _ rfl))) ?_
      refine step_enc_len (dq := .full) (hdr := pksmWireHdr regId spkId opkId (some kp) kpClonePtr bkSerPtr ikSerPtr smClonePtr sm)
        rfl (by omega) Entails.rfl ?_
      rw [hwireEq]
      prog_steps_block
      prog_branch_false by
        simp [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits]; omega
      rw [show BitVec.ofNat 64 (pksmProtoMsg regId opkId spkId (some kp) baseKey ik sm).encode.length + 1#64 =
            BitVec.ofNat 64 (1 + (pksmProtoMsg regId opkId spkId (some kp) baseKey ik sm).encode.length) from by
          apply BitVec.eq_of_toNat_eq; simp; omega]
      refine Entails.trans ?_ (hCont hbkNe hbkBnd hikNe hikBnd)
      dsimp only [optKyberStackAfterB17]; sep_perm

private theorem pksm_b18_to_b28 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {kpClonePtr bkSerPtr ikSerPtr smClonePtr w0 w2 w3 : BitVec 64}
    {ver : BitVec 8} {regId spkId : BitVec 32} {opkId : Option (BitVec 32)}
    {kyberOpt : Option KyberPayload} {baseKey : PublicKey} {ik : IdentityKey} {sm : SignalMessage}
    {pa sa : Nat} {F : SepProp}
    (hab0_bd : (ab 0).toNat + 272 ≤ 2 ^ 64)
    (hw0 : w0.truncate 8 = ver) (hopk : opkMatches opkId (w2.truncate 32) (w3.truncate 32))
    (hbnd : PksmNewBounded kyberOpt sm)
    (hpa : mallocPhysCost (1 + (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length) ≤ pa)
    (hsa : mallocSlotsCost (1 + (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length) ≤ sa)
    (hCont : ∀ serPtr : BitVec 64,
      let wireLen := (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length
      let bs1 := [versionByte ver] ++ CryptoGames.LibsignalSessionApi.Prost.uint32Field 1 opkId
      serPtr ≠ 0#64 → serPtr.toNat + (1 + wireLen) ≤ 2 ^ 64 →
      (ptsToU64 (ab 0) .full smClonePtr ∗
        ptsToU32 (ab 0 + 36#64) .full (w0.truncate 32) ∗
        ProtoWirePreKeySignalMessageAt (ab 0 + 96#64) .full
          (pksmWireHdr regId spkId opkId kyberOpt kpClonePtr bkSerPtr ikSerPtr smClonePtr sm) ∗
        VecU8CapOwn (ab 0 + 224#64) serPtr (1 + wireLen) bs1 ∗
        m.Block serPtr (1 + wireLen) ∗
        m.Heap (pa - mallocPhysCost (1 + wireLen)) (sa - mallocSlotsCost (1 + wireLen)) ∗ F) ⊢
      pksmWpBlk m ab post tailPost 28
        [.int .w64 (BitVec.ofNat 64 bs1.length), .int .w64 (BitVec.zeroExtend 64 spkId),
         .int .w64 33#64, .int .w64 (BitVec.zeroExtend 64 (w3.truncate 32)),
         .int .w64 (ab 0 + 272#64), .int .w64 (BitVec.zeroExtend 64 (w2.truncate 32)),
         .int .w64 (optKyberLenWord kyberOpt), .int .w64 33#64,
         .int .w64 (BitVec.ofNat 64 sm.serialized.length), .int .w64 bkSerPtr]) :
    (ProtoWirePreKeySignalMessageAt (ab 0 + 96#64) .full
        (pksmWireHdr regId spkId opkId kyberOpt kpClonePtr bkSerPtr ikSerPtr smClonePtr sm) ∗
      ptsToUninit (ab 0) 8 ∗
      ptsToU32 (ab 0 + 36#64) .full (w0.truncate 32) ∗
      ptsToUninit (ab 0 + 224#64) 8 ∗ ptsToUninit (ab 0 + 232#64) 8 ∗ ptsToUninit (ab 0 + 240#64) 8 ∗
      m.Heap pa sa ∗ F) ⊢
    pksmWpBlk m ab post tailPost 18
      [.int .w64 (BitVec.zeroExtend 64 spkId), .int .w64 33#64,
       .int .w64 (BitVec.ofNat 64 (1 + (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length)),
       .int .w64 (BitVec.zeroExtend 64 (w3.truncate 32)),
       .int .w64 smClonePtr, .int .w64 (ab 0 + 272#64),
       .int .w64 (BitVec.zeroExtend 64 (w2.truncate 32)),
       .int .w64 (optKyberLenWord kyberOpt), .int .w64 33#64,
       .int .w64 (BitVec.ofNat 64 sm.serialized.length), .int .w64 bkSerPtr] := by
  set wireLen := (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length with hwireDef
  have hmax := max_malloc_req_lt_pow63
  have hwireEq := pksmWireHdr_encodedLen_eq regId spkId opkId kyberOpt kpClonePtr bkSerPtr ikSerPtr smClonePtr baseKey ik sm hbnd
  have hwireBnd := pksmProtoMsg_encode_len_bound regId opkId spkId kyberOpt baseKey ik sm hbnd
  have hcapLt63 : 1 + wireLen < 2 ^ 63 := by omega
  have hcapToNat : (BitVec.ofNat 64 (1 + wireLen)).toNat = 1 + wireLen := Nat.mod_eq_of_lt (by omega)
  have hcapHi := bv64_msb_zero_of_lt63 hcapLt63
  prog_steps_block
  prog_branch_true by exact hcapHi
  prog_steps_block
  refine step_shim rfl ?_
  prog_steps_block
  refine step_alloc (pa := pa) (sa := sa) rfl (by omega) (by omega) (by decide)
    (by rw [hcapToNat]; simp) (by rw [hcapToNat]; exact hpa) (by rw [hcapToNat]; exact hsa)
    (by sep_perm) fun serPtr hserNe hserAl hserVa hser64 => ?_
  rw [hcapToNat] at hserVa hser64 ⊢
  prog_steps_block
  prog_branch_false by simp [hserNe]
  rw [ptsToUninit_add (addr := serPtr) (m := 1) (n := wireLen) (by omega)]
  prog_steps_block
  refine step_enc_len (dq := .full)
    (hdr := pksmWireHdr regId spkId opkId kyberOpt kpClonePtr bkSerPtr ikSerPtr smClonePtr sm)
    rfl (by omega) (by sep_perm) ?_
  rw [hwireEq]
  prog_steps_block
  prog_branch_false by
    simp only [Bool.and_eq_false_iff, Bool.not_eq_false', BitVec.ule, BitVec.toNat_ofNat,
      decide_eq_false_iff_not, ← hwireDef]
    by_cases hEq : wireLen = 9223372036854775806
    · right; simp [hEq]
    · left; omega
  have hvecBnd : (ab 0 + 224#64).toNat + 24 ≤ 2 ^ 64 := bv64_add_bound (ab 0) 224 24 272 hab0_bd (by omega)
  have hvb : BitVec.truncate 8 (BitVec.zeroExtend 64 (4#32 ||| (w0.truncate 32 <<< 4))) = versionByte ver := by
    rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (4#32 ||| (w0.truncate 32 <<< 4))) =
          BitVec.truncate 8 (4#32 ||| (w0.truncate 32 <<< 4)) from by bv_solve, ← hw0]
    exact pksm_ver_byte_trunc w0
  have hpack1 :
      (ptsToU64 (ab 0 + 224#64) .full (BitVec.ofNat 64 (1 + wireLen)) ∗
        ptsToU64 (ab 0 + 232#64) .full serPtr ∗
        ptsToU64 (ab 0 + 240#64) .full 1#64 ∗
        ptsTo serPtr .full [versionByte ver] ∗
        ptsToUninit (serPtr + 1#64) wireLen) ⊢
      VecU8CapOwn (ab 0 + 224#64) serPtr (1 + wireLen) [versionByte ver] := by
    dsimp only [VecU8CapOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd, List.length_singleton,
      Nat.add_sub_cancel_left]
    exact pure_sepConj_intro_left ⟨hvecBnd, by omega, by omega, hcapLt63, hserNe, hser64⟩ (by sep_perm)
  cases opkId with
  | none =>
      dsimp only [opkMatches] at hopk
      prog_steps_block
      prog_branch_true by simp [hopk]
      prog_steps_block
      refine Entails.trans ?_ (hCont serPtr hserNe hser64)
      dsimp only [CryptoGames.LibsignalSessionApi.Prost.uint32Field]
      simp only [List.append_nil, ptsTo_encodeLE_w8, ptsTo_encodeLE_w64, hvb]
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hpack1))))
      sep_perm
  | some id =>
      rcases hopk with ⟨hw2, hw3⟩
      have hf1 : CryptoGames.LibsignalSessionApi.Prost.uint32Field 1 (some id) =
          [8#8] ++ encodeVarint (id.zeroExtend 64) :=
        prostUint32Field_eq_spqr (prostKey_eq (by omega) rfl) id
      have hf1Len : 1 + (encodeVarint (id.zeroExtend 64)).length ≤ wireLen := by
        have h := congrArg List.length hf1
        simp only [List.length_append, List.length_singleton] at h
        have hw : wireLen = (pksmProtoMsg regId (some id) spkId kyberOpt baseKey ik sm).encode.length := hwireDef
        dsimp only [pksmProtoMsg, ProtoPreKeySignalMessage.encode] at hw
        simp only [List.length_append] at hw; omega
      have hsub1 : (BitVec.ofNat 64 (1 + wireLen) - 1#64 == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h
        have h1 : (BitVec.ofNat 64 (1 + wireLen) - 1#64).toNat = 0 := by rw [h]; rfl
        rw [BitVec.toNat_sub, hcapToNat] at h1; simp at h1; omega
      prog_steps_block
      prog_branch_false by simp [hw2]
      prog_steps_block
      prog_branch_false by exact hsub1
      prog_steps_block
      have hspl : ptsToUninit (serPtr + 1#64) wireLen =
          ptsToUninit (serPtr + 1#64) 1 ∗ ptsToUninit (serPtr + 2#64) (wireLen - 1) := by
        rw [show serPtr + 2#64 = serPtr + 1#64 + 1#64 by rw [BitVec.add_assoc]; rfl,
            ← ptsToUninit_add (addr := serPtr + 1#64) (m := 1) (n := wireLen - 1) (by omega),
            show 1 + (wireLen - 1) = wireLen by omega]
      rw [hspl]
      prog_steps_block
      simp only [ptsTo_encodeLE_w8, ptsTo_encodeLE_w64, hvb]
      have hvec2 :
          (ptsToU64 (ab 0 + 224#64) .full (BitVec.ofNat 64 (1 + wireLen)) ∗
            ptsToU64 (ab 0 + 232#64) .full serPtr ∗
            ptsToU64 (ab 0 + 240#64) .full 2#64 ∗
            ptsTo serPtr .full [versionByte ver] ∗
            ptsToU8 (serPtr + 1#64) .full 8#8 ∗
            ptsToUninit (serPtr + 2#64) (wireLen - 1)) ⊢
          VecU8CapOwn (ab 0 + 224#64) serPtr (1 + wireLen) ([versionByte ver] ++ [8#8]) := by
        refine Entails.trans ?_ (vecU8CapOwn_close_push1 (ab 0 + 224#64) serPtr (1 + wireLen)
          [versionByte ver] 8#8 hvecBnd (by simp; omega) hcapLt63 hserNe hser64)
        simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd,
          show 1 + wireLen - (1 + 1) = wireLen - 1 by omega]
        unfold ptsToU8; sep_perm
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 (ab 0 + 224#64) .full (BitVec.ofNat 64 (1 + wireLen)) ∗
          ptsToU64 (ab 0 + 232#64) .full serPtr ∗
          ptsToU64 (ab 0 + 240#64) .full 2#64 ∗
          ptsTo serPtr .full [versionByte ver] ∗
          ptsToU8 (serPtr + 1#64) .full 8#8 ∗
          ptsToUninit (serPtr + 2#64) (wireLen - 1)) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ hvec2) ?_
      refine step_varint (val := BitVec.zeroExtend 64 id) (vecPtr := ab 0 + 224#64)
        (bufPtr := serPtr) (cap := 1 + wireLen) (bs := [versionByte ver] ++ [8#8])
        (by rw [← hw3]; rfl)
        (by simp only [List.length_append, List.length_singleton]; omega) Entails.rfl fun _ => ?_
      rw [List.append_assoc, ← hf1]
      dsimp only [VecU8CapOwn]
      refine lhs_pure fun hvo => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_steps_block
      refine Entails.trans ?_ (hCont serPtr hserNe hser64)
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
        (by dsimp only [VecU8CapOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact pure_sepConj_intro_left hvo Entails.rfl)))))
      sep_perm

private theorem bv64_sub_toNat {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b).toNat = a - b := by
  rw [BitVec.toNat_sub_of_le]
  · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
  · change (BitVec.ofNat 64 b).toNat ≤ (BitVec.ofNat 64 a).toNat
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
    exact hle

private theorem bv64_sub_eq_zero_false {used cap : Nat} (hle : used + 1 ≤ cap) (hc : cap < 2 ^ 64) :
    (BitVec.ofNat 64 cap - BitVec.ofNat 64 used == 0#64) = false := by
  rw [beq_eq_false_iff_ne]; intro h
  have h1 := congrArg BitVec.toNat h
  rw [bv64_sub_toNat (by omega) hc] at h1
  simp at h1; omega

private theorem bv64_gt_sub_false {used n cap : Nat} (hle : used + n ≤ cap) (hc : cap < 2 ^ 64) :
    ((BitVec.ofNat 64 cap - BitVec.ofNat 64 used).ule (BitVec.ofNat 64 n) &&
     !(BitVec.ofNat 64 n - (BitVec.ofNat 64 cap - BitVec.ofNat 64 used) == 0#64)) = false := by
  have hrem : (BitVec.ofNat 64 cap - BitVec.ofNat 64 used).toNat = cap - used :=
    bv64_sub_toNat (by omega) hc
  simp only [Bool.and_eq_false_iff, Bool.not_eq_false', BitVec.ule, hrem,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), decide_eq_false_iff_not]
  by_cases hEq : cap - used = n
  · right; rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
    have hEqBv : BitVec.ofNat 64 cap - BitVec.ofNat 64 used = BitVec.ofNat 64 n := by
      apply BitVec.eq_of_toNat_eq; rw [hrem, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hEq
    rw [hEqBv, BitVec.sub_self]
  · left; omega

private theorem close_vec_push1 {ab : AllocaId → BitVec 64} {serPtr : BitVec 64}
    {cap : Nat} {bs : List (BitVec 8)} (b : BitVec 8) {P F G : SepProp}
    (hvb : (ab 0 + 224#64).toNat + 24 ≤ 2 ^ 64) (hle : bs.length + 1 ≤ cap)
    (hcap63 : cap < 2 ^ 63) (hserNe : serPtr ≠ 0#64) (hser64 : serPtr.toNat + cap ≤ 2 ^ 64)
    (hPerm : P ⊢
      (ptsToU64 (ab 0 + 224#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 232#64) .full serPtr ∗
        ptsToU64 (ab 0 + 240#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
        ptsTo serPtr .full bs ∗
        ptsToU8 (serPtr + BitVec.ofNat 64 bs.length) .full b ∗
        ptsToUninit (serPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ∗ F)
    (hCont : VecU8CapOwn (ab 0 + 224#64) serPtr cap (bs ++ [b]) ∗ F ⊢ G) : P ⊢ G :=
  Entails.trans hPerm (Entails.trans (sepConj_mono_left _ (by
    change (ptsToU64 (ab 0 + 224#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (ab 0 + 232#64) .full serPtr ∗
      ptsToU64 (ab 0 + 240#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
      ptsTo serPtr .full bs ∗
      ptsTo (serPtr + BitVec.ofNat 64 bs.length) .full [b] ∗
      ptsToUninit (serPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢ _
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      vecU8CapOwn_close_push1 (ab 0 + 224#64) serPtr cap bs b hvb hle hcap63 hserNe hser64)) hCont)

private theorem close_vec_copy {ab : AllocaId → BitVec 64} {serPtr : BitVec 64}
    {cap : Nat} (bs src : List (BitVec 8)) {P F G : SepProp}
    (hvb : (ab 0 + 224#64).toNat + 24 ≤ 2 ^ 64) (hle : bs.length + src.length ≤ cap)
    (hpos : 0 < cap) (hcap63 : cap < 2 ^ 63) (hserNe : serPtr ≠ 0#64) (hser64 : serPtr.toNat + cap ≤ 2 ^ 64)
    (hPerm : P ⊢
      (ptsToU64 (ab 0 + 224#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 232#64) .full serPtr ∗
        ptsToU64 (ab 0 + 240#64) .full (BitVec.ofNat 64 (bs.length + src.length)) ∗
        ptsTo serPtr .full bs ∗
        ptsTo (serPtr + BitVec.ofNat 64 bs.length) .full src ∗
        ptsToUninit (serPtr + BitVec.ofNat 64 (bs.length + src.length)) (cap - (bs.length + src.length))) ∗ F)
    (hCont : VecU8CapOwn (ab 0 + 224#64) serPtr cap (bs ++ src) ∗ F ⊢ G) : P ⊢ G :=
  Entails.trans hPerm (Entails.trans (sepConj_mono_left _ (by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      vecU8CapOwn_close_copy (ab 0 + 224#64) serPtr cap bs src hvb hle hpos hcap63 hserNe hser64)) hCont)

private theorem bv64_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem bv64_ofNat_add1 (a : Nat) :
    BitVec.ofNat 64 a + 1#64 = BitVec.ofNat 64 (a + 1) :=
  bv64_ofNat_add a 1

private theorem pksm_b28_to_b40 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {bkSerPtr ikSerPtr smClonePtr serPtr w2 w3 : BitVec 64}
    {ver : BitVec 8} {regId spkId : BitVec 32} {opkId : Option (BitVec 32)}
    {kyberOpt : Option KyberPayload} {baseKey : PublicKey} {ik : IdentityKey} {sm : SignalMessage}
    {F : SepProp}
    (hbnd : PksmNewBounded kyberOpt sm)
    (hbkBnd : bkSerPtr.toNat + 33 ≤ 2 ^ 64) (hikBnd : ikSerPtr.toNat + 33 ≤ 2 ^ 64)
    (hsmClBnd : sm.serialized.length ≠ 0 → smClonePtr.toNat + sm.serialized.length ≤ 2 ^ 64)
    (hCont :
      let wireLen := (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length
      let bs4 := [versionByte ver] ++
        CryptoGames.LibsignalSessionApi.Prost.uint32Field 1 opkId ++
        CryptoGames.LibsignalSessionApi.Prost.bytesField 2 (some baseKey.serialize) ++
        CryptoGames.LibsignalSessionApi.Prost.bytesField 3 (some ik.publicKey.serialize) ++
        CryptoGames.LibsignalSessionApi.Prost.bytesField 4 (some sm.serialized)
      (ptsTo bkSerPtr .full baseKey.serialize ∗
        ptsTo ikSerPtr .full ik.publicKey.serialize ∗
        smCloneBufOwn m.Block smClonePtr sm ∗
        ptsToU64 (ab 0) .full smClonePtr ∗
        ptsToU64 (ab 0 + 16#64) .full ikSerPtr ∗
        VecU8CapOwn (ab 0 + 224#64) serPtr (1 + wireLen) bs4 ∗ F) ⊢
      pksmWpBlk m ab post tailPost 40
        [.int .w64 (BitVec.zeroExtend 64 spkId), .int .w64 33#64,
         .int .w64 (BitVec.ofNat 64 bs4.length),
         .int .w64 (BitVec.zeroExtend 64 (w3.truncate 32)),
         .int .w64 (BitVec.ofNat 64 (1 + wireLen)), .int .w64 (ab 0 + 272#64),
         .int .w64 (BitVec.zeroExtend 64 (w2.truncate 32)),
         .int .w64 (optKyberLenWord kyberOpt), .int .w64 33#64,
         .int .w64 (BitVec.ofNat 64 sm.serialized.length), .int .w64 bkSerPtr]) :
    let wireLen := (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length
    let bs1 := [versionByte ver] ++ CryptoGames.LibsignalSessionApi.Prost.uint32Field 1 opkId
    (ptsTo bkSerPtr .full baseKey.serialize ∗
      ptsTo ikSerPtr .full ik.publicKey.serialize ∗
      smCloneBufOwn m.Block smClonePtr sm ∗
      ptsToU64 (ab 0) .full smClonePtr ∗
      ptsToU64 (ab 0 + 16#64) .full ikSerPtr ∗
      VecU8CapOwn (ab 0 + 224#64) serPtr (1 + wireLen) bs1 ∗ F) ⊢
    pksmWpBlk m ab post tailPost 28
      [.int .w64 (BitVec.ofNat 64 bs1.length), .int .w64 (BitVec.zeroExtend 64 spkId),
       .int .w64 33#64, .int .w64 (BitVec.zeroExtend 64 (w3.truncate 32)),
       .int .w64 (ab 0 + 272#64), .int .w64 (BitVec.zeroExtend 64 (w2.truncate 32)),
       .int .w64 (optKyberLenWord kyberOpt), .int .w64 33#64,
       .int .w64 (BitVec.ofNat 64 sm.serialized.length), .int .w64 bkSerPtr] := by
  dsimp only
  set wireLen := (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length with hwireDef
  set cap := 1 + wireLen
  have hmax := max_malloc_req_lt_pow63
  have hwireBnd := pksmProtoMsg_encode_len_bound regId opkId spkId kyberOpt baseKey ik sm hbnd
  have hcap63 : cap < 2 ^ 63 := by omega
  have hcap64 : cap < 2 ^ 64 := by omega
  have hbkLen := pubKey_serialize_len baseKey
  have hikLen := pubKey_serialize_len ik.publicKey
  have hf2 : CryptoGames.LibsignalSessionApi.Prost.bytesField 2 (some baseKey.serialize) =
      [18#8] ++ encodeVarint 33#64 ++ baseKey.serialize := by
    have h := prostBytesField_eq_spqr (prostKey_eq (tag := 2) (by omega) rfl) (v := baseKey.serialize) (by omega)
    simpa [hbkLen] using h
  have hf3 : CryptoGames.LibsignalSessionApi.Prost.bytesField 3 (some ik.publicKey.serialize) =
      [26#8] ++ encodeVarint 33#64 ++ ik.publicKey.serialize := by
    have h := prostBytesField_eq_spqr (prostKey_eq (tag := 3) (by omega) rfl) (v := ik.publicKey.serialize) (by omega)
    simpa [hikLen] using h
  have hf4 : CryptoGames.LibsignalSessionApi.Prost.bytesField 4 (some sm.serialized) =
      [34#8] ++ encodeVarint (BitVec.ofNat 64 sm.serialized.length) ++ sm.serialized := by
    dsimp only [PksmNewBounded] at hbnd
    exact prostBytesField_eq_spqr (prostKey_eq (tag := 4) (by omega) rfl) (v := sm.serialized) (by omega)
  have hlen4 : ([versionByte ver] ++ CryptoGames.LibsignalSessionApi.Prost.uint32Field 1 opkId ++
      CryptoGames.LibsignalSessionApi.Prost.bytesField 2 (some baseKey.serialize) ++
      CryptoGames.LibsignalSessionApi.Prost.bytesField 3 (some ik.publicKey.serialize) ++
      CryptoGames.LibsignalSessionApi.Prost.bytesField 4 (some sm.serialized)).length ≤ cap := by
    have hw : wireLen = (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length := hwireDef
    dsimp only [pksmProtoMsg, ProtoPreKeySignalMessage.encode, IdentityKey.serialize] at hw
    simp only [List.length_append, List.length_singleton] at hw ⊢; omega
  have hf2L := congrArg List.length hf2; simp only [List.length_append, List.length_singleton, hbkLen] at hf2L
  have hf3L := congrArg List.length hf3; simp only [List.length_append, List.length_singleton, hikLen] at hf3L
  have hf4L := congrArg List.length hf4; simp only [List.length_append, List.length_singleton] at hf4L
  -- Field 2: baseKey (B28..B31)
  set Frest := ptsTo bkSerPtr .full baseKey.serialize ∗ ptsTo ikSerPtr .full ik.publicKey.serialize ∗
    smCloneBufOwn m.Block smClonePtr sm ∗ ptsToU64 (ab 0) .full smClonePtr ∗ ptsToU64 (ab 0 + 16#64) .full ikSerPtr ∗ F
  set bs1 := [versionByte ver] ++ CryptoGames.LibsignalSessionApi.Prost.uint32Field 1 opkId
  have hle1 : bs1.length + 1 ≤ cap := by simp only [List.length_append] at hlen4; omega
  refine Entails.trans (by dsimp only [Frest]; sep_perm : _ ⊢ VecU8CapOwn (ab 0 + 224#64) serPtr cap bs1 ∗ Frest) ?_
  refine Entails.trans (sepConj_mono_left _ (vecU8CapOwn_open_push1 _ _ _ _ hle1)) ?_
  refine lhs_pure fun ⟨hvb, _, hserNe, hser64⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  prog_branch_false by exact bv64_sub_eq_zero_false hle1 hcap64
  prog_steps_block
  simp only [ptsTo_encodeLE_w8, ptsTo_encodeLE_w64, bv64_ofNat_add1]
  refine close_vec_push1 18#8 (F := Frest) hvb hle1 hcap63 hserNe hser64 (by sep_perm) ?_
  refine step_varint (val := 33#64) (vecPtr := ab 0 + 224#64) (bufPtr := serPtr) (cap := cap)
    (bs := bs1 ++ [18#8]) rfl (by simp only [List.length_append, List.length_singleton] at hlen4 ⊢; omega)
    Entails.rfl fun _ => ?_
  set bs2p := bs1 ++ [18#8] ++ encodeVarint 33#64
  have hle2c : bs2p.length + 33 ≤ cap := by
    simp only [bs2p, List.length_append, List.length_singleton] at hlen4 ⊢; omega
  refine Entails.trans (sepConj_mono_left _ (vecU8CapOwn_open_copy _ _ _ 33 _ hle2c)) ?_
  refine lhs_pure fun _ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  prog_branch_false by exact bv64_gt_sub_false hle2c hcap64
  prog_steps_block
  prog_steps_block
  refine step_memcpy (dst := serPtr + BitVec.ofNat 64 bs2p.length) (src := bkSerPtr) (lenBv := 33#64)
    (dq := .full) (srcBs := baseKey.serialize) rfl (by simp [hbkLen])
    (bv64_add_bound serPtr bs2p.length 33 cap hser64 hle2c) hbkBnd
    (by dsimp only [Frest]; simp only [show (33#64 : BitVec 64).toNat = 33 from rfl]; sep_perm) ?_
  prog_steps_block
  simp only [ptsTo_encodeLE_w64]
  rw [show BitVec.ofNat 64 bs2p.length + 33#64 = BitVec.ofNat 64 (bs2p.length + baseKey.serialize.length) by rw [hbkLen]; exact bv64_ofNat_add _ _]
  refine close_vec_copy bs2p baseKey.serialize (F := Frest) hvb (by rw [hbkLen]; exact hle2c) (by omega) hcap63 hserNe hser64 (by dsimp only [Frest]; simp only [hbkLen]; sep_perm) ?_
  have hbs2Eq : bs2p ++ baseKey.serialize = bs1 ++ CryptoGames.LibsignalSessionApi.Prost.bytesField 2 (some baseKey.serialize) := by
    simp only [bs2p, hf2, List.append_assoc]
  rw [hbs2Eq]
  -- Field 3: identityKey (B32..B35)
  set bs2 := bs1 ++ CryptoGames.LibsignalSessionApi.Prost.bytesField 2 (some baseKey.serialize)
  have hle2 : bs2.length + 1 ≤ cap := by simp only [bs2, List.length_append] at hlen4 ⊢; omega
  refine Entails.trans (sepConj_mono_left _ (vecU8CapOwn_open_push1 _ _ _ _ hle2)) ?_
  refine lhs_pure fun _ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hbs2Len : bs2p.length + baseKey.serialize.length = bs2.length := by rw [← hbs2Eq]; exact (List.length_append ..).symm
  prog_steps_block
  prog_branch_false by rw [hbs2Len]; exact bv64_sub_eq_zero_false hle2 hcap64
  rw [hbs2Len]
  prog_steps_block
  simp only [ptsTo_encodeLE_w8, ptsTo_encodeLE_w64, bv64_ofNat_add1]
  refine close_vec_push1 26#8 (F := Frest) hvb hle2 hcap63 hserNe hser64 (by sep_perm) ?_
  refine step_varint (val := 33#64) (vecPtr := ab 0 + 224#64) (bufPtr := serPtr) (cap := cap)
    (bs := bs2 ++ [26#8]) rfl (by simp only [bs2, List.length_append, List.length_singleton] at hlen4 ⊢; omega)
    Entails.rfl fun _ => ?_
  set bs3p := bs2 ++ [26#8] ++ encodeVarint 33#64
  have hle3c : bs3p.length + 33 ≤ cap := by
    simp only [bs3p, bs2, List.length_append, List.length_singleton] at hlen4 ⊢; omega
  refine Entails.trans (sepConj_mono_left _ (vecU8CapOwn_open_copy _ _ _ 33 _ hle3c)) ?_
  refine lhs_pure fun _ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  prog_branch_false by exact bv64_gt_sub_false hle3c hcap64
  dsimp only [Frest]
  prog_steps_block
  prog_steps_block
  refine step_memcpy (dst := serPtr + BitVec.ofNat 64 bs3p.length) (src := ikSerPtr) (lenBv := 33#64)
    (dq := .full) (srcBs := ik.publicKey.serialize) rfl (by simp [hikLen])
    (bv64_add_bound serPtr bs3p.length 33 cap hser64 hle3c) hikBnd
    (by simp only [show (33#64 : BitVec 64).toNat = 33 from rfl]; sep_perm) ?_
  prog_steps_block
  simp only [ptsTo_encodeLE_w64]
  rw [show BitVec.ofNat 64 bs3p.length + 33#64 = BitVec.ofNat 64 (bs3p.length + ik.publicKey.serialize.length) by rw [hikLen]; exact bv64_ofNat_add _ _]
  refine close_vec_copy bs3p ik.publicKey.serialize (F := Frest) hvb (by rw [hikLen]; exact hle3c) (by omega) hcap63 hserNe hser64 (by dsimp only [Frest]; simp only [hikLen]; sep_perm) ?_
  have hbs3Eq : bs3p ++ ik.publicKey.serialize = bs2 ++ CryptoGames.LibsignalSessionApi.Prost.bytesField 3 (some ik.publicKey.serialize) := by
    simp only [bs3p, hf3, List.append_assoc]
  rw [hbs3Eq]
  -- Field 4: message (B36..B39)
  set bs3 := bs2 ++ CryptoGames.LibsignalSessionApi.Prost.bytesField 3 (some ik.publicKey.serialize)
  have hle3 : bs3.length + 1 ≤ cap := by simp only [bs3, bs2, List.length_append] at hlen4 ⊢; omega
  refine Entails.trans (sepConj_mono_left _ (vecU8CapOwn_open_push1 _ _ _ _ hle3)) ?_
  refine lhs_pure fun _ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hbs3Len : bs3p.length + ik.publicKey.serialize.length = bs3.length := by rw [← hbs3Eq]; exact (List.length_append ..).symm
  prog_steps_block
  prog_branch_false by rw [hbs3Len]; exact bv64_sub_eq_zero_false hle3 hcap64
  rw [hbs3Len]
  prog_steps_block
  simp only [ptsTo_encodeLE_w8, ptsTo_encodeLE_w64, bv64_ofNat_add1]
  refine close_vec_push1 34#8 (F := Frest) hvb hle3 hcap63 hserNe hser64 (by sep_perm) ?_
  refine step_varint (val := BitVec.ofNat 64 sm.serialized.length) (vecPtr := ab 0 + 224#64)
    (bufPtr := serPtr) (cap := cap) (bs := bs3 ++ [34#8]) rfl
    (by simp only [bs3, bs2, List.length_append, List.length_singleton] at hlen4 ⊢; omega)
    Entails.rfl fun _ => ?_
  set bs4p := bs3 ++ [34#8] ++ encodeVarint (BitVec.ofNat 64 sm.serialized.length)
  have hle4c : bs4p.length + sm.serialized.length ≤ cap := by
    simp only [bs4p, bs3, bs2, List.length_append, List.length_singleton] at hlen4 ⊢; omega
  refine Entails.trans (sepConj_mono_left _ (vecU8CapOwn_open_copy _ _ _ sm.serialized.length _ hle4c)) ?_
  refine lhs_pure fun _ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  prog_branch_false by exact bv64_gt_sub_false hle4c hcap64
  prog_steps_block
  by_cases hsm0 : sm.serialized.length = 0
  · prog_branch_true by simp [hsm0]
    have hsmNil : sm.serialized = [] := List.eq_nil_of_length_eq_zero hsm0
    have hbs4Eq : bs4p = bs3 ++ CryptoGames.LibsignalSessionApi.Prost.bytesField 4 (some sm.serialized) := by
      rw [hf4]; dsimp only [bs4p]; conv_rhs => rw [hsmNil, List.append_nil]
      simp only [List.append_assoc, hsm0]; rfl
    rw [hbs4Eq] at hle4c ⊢
    refine Entails.trans ?_ hCont
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
        (by dsimp only [VecU8CapOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
            exact pure_sepConj_intro_left ⟨hvb, by omega, by omega, hcap63, hserNe, hser64⟩ Entails.rfl)))))))
    rw [show ptsToUninit (serPtr + BitVec.ofNat 64 _) sm.serialized.length = emp by rw [hsm0, AtomSep.ptsToUninit_zero],
        show (bs3 ++ CryptoGames.LibsignalSessionApi.Prost.bytesField 4 (some sm.serialized)).length + sm.serialized.length =
          (bs3 ++ CryptoGames.LibsignalSessionApi.Prost.bytesField 4 (some sm.serialized)).length by omega]
    dsimp only [Frest]; sep_perm
  · prog_branch_false by
      rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sm.serialized.length < 2 ^ 64)] at this
      exact hsm0 this
    have hsmToNat : (BitVec.ofNat 64 sm.serialized.length).toNat = sm.serialized.length := Nat.mod_eq_of_lt (by omega)
    dsimp only [Frest, smCloneBufOwn]; simp only [hsm0, ↓reduceIte]
    prog_steps_block
    refine step_memcpy (dst := serPtr + BitVec.ofNat 64 bs4p.length) (src := smClonePtr)
      (lenBv := BitVec.ofNat 64 sm.serialized.length) (dq := .full) (srcBs := sm.serialized) rfl
      (by rw [hsmToNat]) (by rw [hsmToNat]; exact bv64_add_bound serPtr bs4p.length sm.serialized.length cap hser64 hle4c)
      (by rw [hsmToNat]; exact hsmClBnd hsm0) (by rw [hsmToNat]; sep_perm) ?_
    prog_steps_block
    simp only [ptsTo_encodeLE_w64, bv64_ofNat_add]
    have hbs4Eq : bs4p ++ sm.serialized = bs3 ++ CryptoGames.LibsignalSessionApi.Prost.bytesField 4 (some sm.serialized) := by
      simp only [bs4p, hf4, List.append_assoc]
    refine close_vec_copy bs4p sm.serialized (F := Frest) hvb hle4c (by omega) hcap63 hserNe hser64 (by dsimp only [Frest, smCloneBufOwn]; simp only [hsm0, ↓reduceIte]; sep_perm) ?_
    rw [show bs4p.length + sm.serialized.length = (bs4p ++ sm.serialized).length from (List.length_append ..).symm, hbs4Eq]
    refine Entails.trans ?_ hCont
    dsimp only [Frest]; sep_perm

private theorem pksm_b40_to_b50 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {baseKeyPtr bkSerPtr kpClonePtr serPtr w2 w3 : BitVec 64}
    {ver : BitVec 8} {regId spkId : BitVec 32} {opkId : Option (BitVec 32)}
    {kyberOpt : Option KyberPayload} {baseKey : PublicKey} {ik : IdentityKey} {sm : SignalMessage}
    {F : SepProp}
    (hbnd : PksmNewBounded kyberOpt sm)
    (hkpClBnd : ∀ kp, kyberOpt = some kp → kp.ciphertext.length ≠ 0 →
      kpClonePtr ≠ 0#64 ∧ kpClonePtr.toNat + kp.ciphertext.length ≤ 2 ^ 64)
    (hCont :
      let fullSer := versionByte ver :: (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode
      (optKyberBufOwn m.Block kpClonePtr kyberOpt ∗
        optKyberStackAfterB17 ab kpClonePtr kyberOpt ∗
        ptsToU32 (ab 0 + 24#64) .full regId ∗
        ptsToU64 (ab 0 + 56#64) .full baseKeyPtr ∗
        ptsToU64 (ab 0 + 224#64) .full (BitVec.ofNat 64 fullSer.length) ∗
        ptsToU64 (ab 0 + 232#64) .full serPtr ∗
        (∃ₛ v240 : BitVec 64, ptsToU64 (ab 0 + 240#64) .full v240) ∗
        ptsTo serPtr .full fullSer ∗ F) ⊢
      pksmWpBlk m ab post tailPost 50
        [.int .w64 baseKeyPtr, .int .w64 (BitVec.zeroExtend 64 spkId), .int .w64 33#64,
         .int .w64 (BitVec.ofNat 64 fullSer.length), .int .w64 (BitVec.zeroExtend 64 (w3.truncate 32)),
         .int .w64 (BitVec.ofNat 64 fullSer.length), .int .w64 (ab 0 + 272#64),
         .int .w64 (BitVec.zeroExtend 64 (w2.truncate 32)), .int .w64 (optKyberLenWord kyberOpt),
         .int .w64 33#64, .int .w64 (BitVec.ofNat 64 sm.serialized.length), .int .w64 bkSerPtr]) :
    let wireLen := (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length
    let bs4 := [versionByte ver] ++
      CryptoGames.LibsignalSessionApi.Prost.uint32Field 1 opkId ++
      CryptoGames.LibsignalSessionApi.Prost.bytesField 2 (some baseKey.serialize) ++
      CryptoGames.LibsignalSessionApi.Prost.bytesField 3 (some ik.publicKey.serialize) ++
      CryptoGames.LibsignalSessionApi.Prost.bytesField 4 (some sm.serialized)
    (optKyberBufOwn m.Block kpClonePtr kyberOpt ∗
      optKyberStackAfterB17 ab kpClonePtr kyberOpt ∗
      ptsToU32 (ab 0 + 24#64) .full regId ∗
      ptsToU64 (ab 0 + 56#64) .full baseKeyPtr ∗
      VecU8CapOwn (ab 0 + 224#64) serPtr (1 + wireLen) bs4 ∗ F) ⊢
    pksmWpBlk m ab post tailPost 40
      [.int .w64 (BitVec.zeroExtend 64 spkId), .int .w64 33#64,
       .int .w64 (BitVec.ofNat 64 bs4.length),
       .int .w64 (BitVec.zeroExtend 64 (w3.truncate 32)),
       .int .w64 (BitVec.ofNat 64 (1 + wireLen)), .int .w64 (ab 0 + 272#64),
       .int .w64 (BitVec.zeroExtend 64 (w2.truncate 32)),
       .int .w64 (optKyberLenWord kyberOpt), .int .w64 33#64,
       .int .w64 (BitVec.ofNat 64 sm.serialized.length), .int .w64 bkSerPtr] := by
  dsimp only
  set wireLen := (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length with hwireDef
  set cap := 1 + wireLen
  have hmax := max_malloc_req_lt_pow63
  have hwireBnd := pksmProtoMsg_encode_len_bound regId opkId spkId kyberOpt baseKey ik sm hbnd
  have hcap63 : cap < 2 ^ 63 := by omega
  have hcap64 : cap < 2 ^ 64 := by omega
  have hf5 : CryptoGames.LibsignalSessionApi.Prost.uint32Field 5 (some regId) =
      [40#8] ++ encodeVarint (regId.zeroExtend 64) :=
    prostUint32Field_eq_spqr (prostKey_eq (tag := 5) (by omega) rfl) regId
  have hf6 : CryptoGames.LibsignalSessionApi.Prost.uint32Field 6 (some spkId) =
      [48#8] ++ encodeVarint (spkId.zeroExtend 64) :=
    prostUint32Field_eq_spqr (prostKey_eq (tag := 6) (by omega) rfl) spkId
  have hf5L := congrArg List.length hf5; simp only [List.length_append, List.length_singleton] at hf5L
  have hf6L := congrArg List.length hf6; simp only [List.length_append, List.length_singleton] at hf6L
  set bs4 := [versionByte ver] ++
    CryptoGames.LibsignalSessionApi.Prost.uint32Field 1 opkId ++
    CryptoGames.LibsignalSessionApi.Prost.bytesField 2 (some baseKey.serialize) ++
    CryptoGames.LibsignalSessionApi.Prost.bytesField 3 (some ik.publicKey.serialize) ++
    CryptoGames.LibsignalSessionApi.Prost.bytesField 4 (some sm.serialized)
  have hFullEq : versionByte ver :: (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode =
      bs4 ++ CryptoGames.LibsignalSessionApi.Prost.uint32Field 5 (some regId) ++
        CryptoGames.LibsignalSessionApi.Prost.uint32Field 6 (some spkId) ++
        CryptoGames.LibsignalSessionApi.Prost.uint32Field 7 (kyberOpt.map (·.preKeyId)) ++
        CryptoGames.LibsignalSessionApi.Prost.bytesField 8 (kyberOpt.map (·.ciphertext)) := by
    dsimp only [bs4, pksmProtoMsg, ProtoPreKeySignalMessage.encode, IdentityKey.serialize]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  have hcapEq : cap = (bs4 ++ CryptoGames.LibsignalSessionApi.Prost.uint32Field 5 (some regId) ++
      CryptoGames.LibsignalSessionApi.Prost.uint32Field 6 (some spkId) ++
      CryptoGames.LibsignalSessionApi.Prost.uint32Field 7 (kyberOpt.map (·.preKeyId)) ++
      CryptoGames.LibsignalSessionApi.Prost.bytesField 8 (kyberOpt.map (·.ciphertext))).length := by
    rw [← hFullEq]; simp only [List.length_cons, cap, hwireDef]; omega
  -- Field 5: registrationId (B40 → B41)
  set Frest := optKyberBufOwn m.Block kpClonePtr kyberOpt ∗ optKyberStackAfterB17 ab kpClonePtr kyberOpt ∗
    ptsToU32 (ab 0 + 24#64) .full regId ∗ ptsToU64 (ab 0 + 56#64) .full baseKeyPtr ∗ F
  have hle4 : bs4.length + 1 ≤ cap := by rw [hcapEq]; simp only [List.length_append]; omega
  refine Entails.trans (by dsimp only [Frest]; sep_perm : _ ⊢ VecU8CapOwn (ab 0 + 224#64) serPtr cap bs4 ∗ Frest) ?_
  refine Entails.trans (sepConj_mono_left _ (vecU8CapOwn_open_push1 _ _ _ _ hle4)) ?_
  refine lhs_pure fun ⟨hvb, _, hserNe, hser64⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  dsimp only [Frest]
  prog_steps_block
  prog_branch_false by exact bv64_sub_eq_zero_false hle4 hcap64
  prog_steps_block
  simp only [ptsTo_encodeLE_w8, ptsTo_encodeLE_w64, bv64_ofNat_add1]
  refine close_vec_push1 40#8 (F := Frest) hvb hle4 hcap63 hserNe hser64 (by dsimp only [Frest]; sep_perm) ?_
  refine step_varint (val := regId.zeroExtend 64) (vecPtr := ab 0 + 224#64) (bufPtr := serPtr)
    (cap := cap) (bs := bs4 ++ [40#8]) rfl
    (by rw [hcapEq]; simp only [List.length_append, List.length_singleton]; omega)
    Entails.rfl fun _ => ?_
  have hbs5Eq : bs4 ++ [40#8] ++ encodeVarint (regId.zeroExtend 64) =
      bs4 ++ CryptoGames.LibsignalSessionApi.Prost.uint32Field 5 (some regId) := by
    simp only [hf5, List.append_assoc]
  rw [hbs5Eq]
  -- Field 6: signedPreKeyId (B41 → B42)
  set bs5 := bs4 ++ CryptoGames.LibsignalSessionApi.Prost.uint32Field 5 (some regId)
  have hle5 : bs5.length + 1 ≤ cap := by rw [hcapEq]; simp only [bs5, List.length_append]; omega
  refine Entails.trans (sepConj_mono_left _ (vecU8CapOwn_open_push1 _ _ _ _ hle5)) ?_
  refine lhs_pure fun _ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  prog_branch_false by exact bv64_sub_eq_zero_false hle5 hcap64
  prog_steps_block
  simp only [ptsTo_encodeLE_w8, ptsTo_encodeLE_w64, bv64_ofNat_add1]
  refine close_vec_push1 48#8 (F := Frest) hvb hle5 hcap63 hserNe hser64 (by sep_perm) ?_
  refine step_varint (val := spkId.zeroExtend 64) (vecPtr := ab 0 + 224#64) (bufPtr := serPtr)
    (cap := cap) (bs := bs5 ++ [48#8]) rfl
    (by rw [hcapEq]; simp only [bs5, List.length_append, List.length_singleton]; omega)
    Entails.rfl fun _ => ?_
  have hbs6Eq : bs5 ++ [48#8] ++ encodeVarint (spkId.zeroExtend 64) =
      bs5 ++ CryptoGames.LibsignalSessionApi.Prost.uint32Field 6 (some spkId) := by
    simp only [hf6, List.append_assoc]
  rw [hbs6Eq]
  set bs6 := bs5 ++ CryptoGames.LibsignalSessionApi.Prost.uint32Field 6 (some spkId)
  -- Fields 7 & 8: kyberPreKeyId & kyberCiphertext (B42..B49 → B50)
  cases kyberOpt with
  | none =>
      dsimp only [Frest, optKyberStackAfterB17, optKyberLenWord]
      have hbs6Full : bs6 = versionByte ver :: (pksmProtoMsg regId opkId spkId none baseKey ik sm).encode := by
        rw [hFullEq]; dsimp only [bs6, bs5, Option.map, CryptoGames.LibsignalSessionApi.Prost.uint32Field,
          CryptoGames.LibsignalSessionApi.Prost.bytesField]
        simp only [List.append_nil]
      prog_steps_block
      dsimp only [VecU8CapOwn]
      refine lhs_pure fun hvo => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_steps_block
      prog_branch_true by decide
      rw [hbs6Full] at hvo ⊢
      have hlenEq : (versionByte ver :: (pksmProtoMsg regId opkId spkId none baseKey ik sm).encode).length = cap := by
        simp only [List.length_cons, cap, hwireDef]; omega
      dsimp only at hCont
      rw [hlenEq] at hCont ⊢
      refine Entails.trans ?_ hCont
      dsimp only [optKyberStackAfterB17, optKyberLenWord]
      rw [Nat.sub_self, AtomSep.ptsToUninit_zero]
      refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 240#64) .full (BitVec.ofNat 64 cap) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (sepExists_intro _ (BitVec.ofNat 64 cap))) (by sep_perm)
  | some kp =>
      dsimp only [Frest, optKyberStackAfterB17, optKyberLenWord]
      have hkp63 : kp.ciphertext.length < 2 ^ 63 := by dsimp only [PksmNewBounded, optKyberLen] at hbnd; omega
      have hf7 : CryptoGames.LibsignalSessionApi.Prost.uint32Field 7 (some kp.preKeyId) =
          [56#8] ++ encodeVarint (kp.preKeyId.zeroExtend 64) :=
        prostUint32Field_eq_spqr (prostKey_eq (tag := 7) (by omega) rfl) kp.preKeyId
      have hf8 : CryptoGames.LibsignalSessionApi.Prost.bytesField 8 (some kp.ciphertext) =
          [66#8] ++ encodeVarint (BitVec.ofNat 64 kp.ciphertext.length) ++ kp.ciphertext :=
        prostBytesField_eq_spqr (prostKey_eq (tag := 8) (by omega) rfl) (v := kp.ciphertext) (by omega)
      have hf7L := congrArg List.length hf7; simp only [List.length_append, List.length_singleton] at hf7L
      have hf8L := congrArg List.length hf8; simp only [List.length_append, List.length_singleton] at hf8L
      have hle6 : bs6.length + 1 ≤ cap := by rw [hcapEq]; simp only [bs6, bs5, Option.map, List.length_append]; omega
      prog_steps_block
      refine Entails.trans (sepConj_mono_left _ (vecU8CapOwn_open_push1 _ _ _ _ hle6)) ?_
      refine lhs_pure fun _ => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_steps_block
      prog_branch_false by exact bv64_sub_eq_zero_false hle6 hcap64
      prog_steps_block
      simp only [ptsTo_encodeLE_w8, ptsTo_encodeLE_w64, bv64_ofNat_add1]
      refine close_vec_push1 56#8 (F := Frest) hvb hle6 hcap63 hserNe hser64 (by dsimp only [Frest, optKyberStackAfterB17]; sep_perm) ?_
      refine step_varint (val := kp.preKeyId.zeroExtend 64) (vecPtr := ab 0 + 224#64) (bufPtr := serPtr)
        (cap := cap) (bs := bs6 ++ [56#8]) rfl
        (by rw [hcapEq]; simp only [bs6, bs5, Option.map, List.length_append, List.length_singleton]; omega)
        Entails.rfl fun _ => ?_
      have hbs7Eq : bs6 ++ [56#8] ++ encodeVarint (kp.preKeyId.zeroExtend 64) =
          bs6 ++ CryptoGames.LibsignalSessionApi.Prost.uint32Field 7 (some kp.preKeyId) := by
        simp only [hf7, List.append_assoc]
      rw [hbs7Eq]
      set bs7 := bs6 ++ CryptoGames.LibsignalSessionApi.Prost.uint32Field 7 (some kp.preKeyId)
      have hle7 : bs7.length + 1 ≤ cap := by rw [hcapEq]; simp only [bs7, bs6, bs5, Option.map, List.length_append]; omega
      dsimp only [Frest, optKyberStackAfterB17]
      prog_steps_block
      refine Entails.trans (sepConj_mono_left _ (vecU8CapOwn_open_push1 _ _ _ _ hle7)) ?_
      refine lhs_pure fun _ => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_steps_block
      prog_branch_false by exact cmn1_false_of_lt63 hkp63
      prog_steps_block
      prog_branch_false by exact bv64_sub_eq_zero_false hle7 hcap64
      prog_steps_block
      simp only [ptsTo_encodeLE_w8, ptsTo_encodeLE_w64, bv64_ofNat_add1]
      refine close_vec_push1 66#8 (F := Frest) hvb hle7 hcap63 hserNe hser64 (by dsimp only [Frest, optKyberStackAfterB17]; sep_perm) ?_
      refine step_varint (val := BitVec.ofNat 64 kp.ciphertext.length) (vecPtr := ab 0 + 224#64)
        (bufPtr := serPtr) (cap := cap) (bs := bs7 ++ [66#8]) rfl
        (by rw [hcapEq]; simp only [bs7, bs6, bs5, Option.map, List.length_append, List.length_singleton]; omega)
        Entails.rfl fun _ => ?_
      set bs8p := bs7 ++ [66#8] ++ encodeVarint (BitVec.ofNat 64 kp.ciphertext.length)
      have hle8c : bs8p.length + kp.ciphertext.length ≤ cap := by
        rw [hcapEq]; simp only [bs8p, bs7, bs6, bs5, Option.map, List.length_append, List.length_singleton]; omega
      refine Entails.trans (sepConj_mono_left _ (vecU8CapOwn_open_copy _ _ _ kp.ciphertext.length _ hle8c)) ?_
      refine lhs_pure fun _ => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      dsimp only [Frest, optKyberStackAfterB17]
      prog_steps_block
      prog_branch_false by exact bv64_gt_sub_false hle8c hcap64
      prog_steps_block
      by_cases hkp0 : kp.ciphertext.length = 0
      · prog_branch_true by simp [hkp0]
        have hkpNil : kp.ciphertext = [] := List.eq_nil_of_length_eq_zero hkp0
        have hbs8Full : bs8p = versionByte ver :: (pksmProtoMsg regId opkId spkId (some kp) baseKey ik sm).encode := by
          rw [hFullEq]; dsimp only [bs8p, bs7, bs6, bs5, Option.map]
          rw [hf8]; conv_rhs => rw [hkpNil, List.append_nil]
          simp only [List.append_assoc, hkp0]; rfl
        have hlenEq : (versionByte ver :: (pksmProtoMsg regId opkId spkId (some kp) baseKey ik sm).encode).length = cap := by
          simp only [List.length_cons, cap, hwireDef]; omega
        dsimp only at hCont; rw [hbs8Full]; rw [hlenEq] at hCont ⊢
        refine Entails.trans ?_ hCont
        dsimp only [optKyberStackAfterB17, optKyberLenWord]
        rw [show ptsToUninit (serPtr + BitVec.ofNat 64 cap) kp.ciphertext.length = emp by rw [hkp0, AtomSep.ptsToUninit_zero],
            show cap + kp.ciphertext.length = cap by omega, Nat.sub_self, AtomSep.ptsToUninit_zero]
        refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 240#64) .full (BitVec.ofNat 64 cap) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (sepExists_intro _ (BitVec.ofNat 64 cap))) (by sep_perm)
      · prog_branch_false by
          rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : kp.ciphertext.length < 2 ^ 64)] at this
          exact hkp0 this
        have hkpToNat : (BitVec.ofNat 64 kp.ciphertext.length).toNat = kp.ciphertext.length := Nat.mod_eq_of_lt (by omega)
        dsimp only [optKyberBufOwn]; simp only [hkp0, ↓reduceIte]
        prog_steps_block
        refine step_memcpy (dst := serPtr + BitVec.ofNat 64 bs8p.length) (src := kpClonePtr)
          (lenBv := BitVec.ofNat 64 kp.ciphertext.length) (dq := .full) (srcBs := kp.ciphertext) rfl
          (by rw [hkpToNat]) (by rw [hkpToNat]; exact bv64_add_bound serPtr bs8p.length kp.ciphertext.length cap hser64 hle8c)
          (by rw [hkpToNat]; exact (hkpClBnd kp rfl hkp0).2) (by rw [hkpToNat]; sep_perm) ?_
        prog_steps_block
        have hbs8Full : bs8p ++ kp.ciphertext =
            versionByte ver :: (pksmProtoMsg regId opkId spkId (some kp) baseKey ik sm).encode := by
          rw [hFullEq]; dsimp only [bs8p, bs7, bs6, bs5, Option.map]; rw [hf8]; simp only [List.append_assoc]
        have hlenEq : (versionByte ver :: (pksmProtoMsg regId opkId spkId (some kp) baseKey ik sm).encode).length = cap := by
          simp only [List.length_cons, cap, hwireDef]; omega
        have hlenSum : bs8p.length + kp.ciphertext.length = cap := by rw [← hlenEq, ← hbs8Full]; exact (List.length_append ..).symm
        rw [bv64_ofNat_add, hlenSum, Nat.sub_self, AtomSep.ptsToUninit_zero]
        dsimp only at hCont; rw [hlenEq] at hCont
        refine Entails.trans ?_ hCont
        dsimp only [optKyberBufOwn, optKyberStackAfterB17, optKyberLenWord]; simp only [hkp0, ↓reduceIte]
        have hApp : (ptsTo serPtr .full bs8p ∗ ptsTo (serPtr + BitVec.ofNat 64 bs8p.length) .full kp.ciphertext) =
            ptsTo serPtr .full (versionByte ver :: (pksmProtoMsg regId opkId spkId (some kp) baseKey ik sm).encode) := by
          rw [← hbs8Full, ← ptsTo_append (by omega)]
        refine Entails.trans (by sep_perm : _ ⊢
          ptsToU64 (ab 0 + 240#64) .full (BitVec.ofNat 64 bs8p.length) ∗
          (ptsTo serPtr .full bs8p ∗ ptsTo (serPtr + BitVec.ofNat 64 bs8p.length) .full kp.ciphertext) ∗ _) ?_
        rw [hApp]
        refine Entails.trans (sepConj_mono_left _ (sepExists_intro _ (BitVec.ofNat 64 bs8p.length))) (by sep_perm)

private theorem pack_optPreKeyId_u32 {ptr : BitVec 64} {wTag wVal : BitVec 32} {opt : Option (BitVec 32)}
    (hb : ptr.toNat + 8 ≤ 2 ^ 64) (hopt : opkMatches opt wTag wVal) :
    (ptsToU32 ptr .full wTag ∗ ptsToU32 (ptr + 4#64) .full wVal) ⊢ OptPreKeyIdAt ptr .full opt := by
  cases opt with
  | none =>
      dsimp only [opkMatches] at hopt; subst hopt; dsimp only [OptPreKeyIdAt]
      refine Entails.trans ?_ (sepExists_intro _ (AsmCore.leBytes32 wVal))
      exact pure_sepConj_intro_left ⟨hb, AtomSep.Pure.leBytes32_length wVal⟩ Entails.rfl
  | some id =>
      dsimp only [opkMatches] at hopt; rcases hopt with ⟨rfl, rfl⟩; dsimp only [OptPreKeyIdAt]
      exact pure_sepConj_intro_left hb Entails.rfl

private theorem bv64_sub1_slt_xor_ovf_pos {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 63) :
    ((BitVec.ofNat 64 n - 1#64).slt 0#64 !=
      ProofLib.V4.evalOvfPred .subS .w64 (BitVec.ofNat 64 n) 1#64) = false := by
  have hx : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have hsub : (BitVec.ofNat 64 n - 1#64).toNat = n - 1 := bv64_sub_toNat (by omega) (by omega)
  have htoInt1 : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, hx]; simp only [show 2 * n < 2 ^ 64 by omega, ↓reduceIte]
  have htoInt2 : (BitVec.ofNat 64 n - 1#64).toInt = ((n - 1 : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, hsub]; simp only [show 2 * (n - 1) < 2 ^ 64 by omega, ↓reduceIte]
  simp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits, BitVec.slt, htoInt1, htoInt2]
  have h1 : decide (((n - 1 : Nat) : Int) < (0#64).toInt) = false := by
    rw [decide_eq_false_iff_not]; simp
  have h2 : decide ((n : Int) - (1#64).toInt < -((2 ^ 63 : Nat) : Int) ∨
      ((2 ^ 63 : Nat) : Int) ≤ (n : Int) - (1#64).toInt) = false := by
    rw [decide_eq_false_iff_not]; simp; omega
  rw [h1, h2]; rfl

private theorem forget_optKyberStackAfterB17 (ab : AllocaId → BitVec 64) (kpClonePtr : BitVec 64)
    (kyberOpt : Option KyberPayload) :
    optKyberStackAfterB17 ab kpClonePtr kyberOpt ⊢
      |==> (ptsToUninit (ab 0 + 44#64) 4 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 4) := by
  cases kyberOpt with
  | none =>
      dsimp only [optKyberStackAfterB17]
      refine lhs_sepExists fun bs4 => lhs_sepExists fun bs8 => lhs_pure fun ⟨h4, h8⟩ => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 44#64) .full bs4 ∗
        ptsTo (ab 0 + 48#64) .full bs8 ∗ ptsToU32 (ab 0 + 72#64) .full 0#32) ?_
      exact bupd_pair (ptsTo_to_uninit_bupd h4)
        (bupd_pair (ptsTo_to_uninit_bupd h8) (ptsTo_to_uninit_bupd (AtomSep.Pure.leBytes32_length _)))
  | some kp =>
      dsimp only [optKyberStackAfterB17]
      exact bupd_pair (ptsTo_to_uninit_bupd (AtomSep.Pure.leBytes32_length _))
        (bupd_pair (ptsTo_to_uninit_bupd (AtomSep.Pure.leBytes64_length _))
          (ptsTo_to_uninit_bupd (AtomSep.Pure.leBytes32_length _)))

private def pksmStackAt50 (ab : AllocaId → BitVec 64)
    (smClonePtr ikPtr ikSerPtr kpClonePtr baseKeyPtr sretPtr smPtr kyberOptPtr serPtr : BitVec 64)
    (regId w0t spkId w2t : BitVec 32) (capW : BitVec 64)
    (kyberOpt : Option KyberPayload) (hdr : ProtoWirePreKeySignalMessageHdr) : SepProp :=
  ptsToU64 (ab 0) .full smClonePtr ∗ ptsToU64 (ab 0 + 8#64) .full ikPtr ∗
  ptsToU64 (ab 0 + 16#64) .full ikSerPtr ∗ ptsToU32 (ab 0 + 24#64) .full regId ∗
  ptsToUninit (ab 0 + 28#64) 4 ∗ ptsToUninit (ab 0 + 32#64) 4 ∗
  ptsToU32 (ab 0 + 36#64) .full w0t ∗ ptsToU32 (ab 0 + 40#64) .full spkId ∗
  optKyberStackAfterB17 ab kpClonePtr kyberOpt ∗
  ptsToU64 (ab 0 + 56#64) .full baseKeyPtr ∗ ptsToU64 (ab 0 + 64#64) .full sretPtr ∗
  ptsToU32 (ab 0 + 76#64) .full w2t ∗ ptsToU64 (ab 0 + 80#64) .full smPtr ∗
  ptsToU64 (ab 0 + 88#64) .full kyberOptPtr ∗
  ProtoWirePreKeySignalMessageAt (ab 0 + 96#64) .full hdr ∗
  ptsToU64 (ab 0 + 224#64) .full capW ∗ ptsToU64 (ab 0 + 232#64) .full serPtr ∗
  (∃ₛ v240 : BitVec 64, ptsToU64 (ab 0 + 240#64) .full v240) ∗ ptsToUninit (ab 0 + 248#64) 24

private theorem reclaim_pksm_stack {ab : AllocaId → BitVec 64}
    {smClonePtr ikPtr ikSerPtr kpClonePtr baseKeyPtr sretPtr smPtr kyberOptPtr serPtr : BitVec 64}
    {regId w0t spkId w2t : BitVec 32} {capW : BitVec 64}
    {kyberOpt : Option KyberPayload} {hdr : ProtoWirePreKeySignalMessageHdr}
    (hab0_bd : (ab 0).toNat + 272 ≤ 2 ^ 64) :
    pksmStackAt50 ab smClonePtr ikPtr ikSerPtr kpClonePtr baseKeyPtr sretPtr smPtr kyberOptPtr serPtr
      regId w0t spkId w2t capW kyberOpt hdr ⊢
    |==> allocaRes pksmFnSplit.allocas ab := by
  dsimp only [pksmStackAt50]
  refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ v240 : BitVec 64, ptsToU64 (ab 0 + 240#64) .full v240) ∗ _) ?_
  refine lhs_sepExists fun v240 => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 (ab 0) .full smClonePtr ∗ ptsToU64 (ab 0 + 8#64) .full ikPtr ∗
    ptsToU64 (ab 0 + 16#64) .full ikSerPtr ∗ ptsToU32 (ab 0 + 24#64) .full regId ∗
    ptsToUninit (ab 0 + 28#64) 4 ∗ ptsToUninit (ab 0 + 32#64) 4 ∗
    ptsToU32 (ab 0 + 36#64) .full w0t ∗ ptsToU32 (ab 0 + 40#64) .full spkId ∗
    optKyberStackAfterB17 ab kpClonePtr kyberOpt ∗
    ptsToU64 (ab 0 + 56#64) .full baseKeyPtr ∗ ptsToU64 (ab 0 + 64#64) .full sretPtr ∗
    ptsToU32 (ab 0 + 76#64) .full w2t ∗ ptsToU64 (ab 0 + 80#64) .full smPtr ∗
    ptsToU64 (ab 0 + 88#64) .full kyberOptPtr ∗ ProtoWirePreKeySignalMessageAt (ab 0 + 96#64) .full hdr ∗
    ptsToU64 (ab 0 + 224#64) .full capW ∗ ptsToU64 (ab 0 + 232#64) .full serPtr ∗
    ptsToU64 (ab 0 + 240#64) .full v240 ∗ ptsToUninit (ab 0 + 248#64) 24) ?_
  refine Entails.trans
    (bupd_pair (ptsTo_to_uninit_bupd (AtomSep.Pure.leBytes64_length _))
    (bupd_pair (ptsTo_to_uninit_bupd (AtomSep.Pure.leBytes64_length _))
    (bupd_pair (ptsTo_to_uninit_bupd (AtomSep.Pure.leBytes64_length _))
    (bupd_pair (ptsTo_to_uninit_bupd (AtomSep.Pure.leBytes32_length _))
    (bupd_pair (bupd_intro _)
    (bupd_pair (bupd_intro _)
    (bupd_pair (ptsTo_to_uninit_bupd (AtomSep.Pure.leBytes32_length _))
    (bupd_pair (ptsTo_to_uninit_bupd (AtomSep.Pure.leBytes32_length _))
    (bupd_pair (forget_optKyberStackAfterB17 ab kpClonePtr kyberOpt)
    (bupd_pair (ptsTo_to_uninit_bupd (AtomSep.Pure.leBytes64_length _))
    (bupd_pair (ptsTo_to_uninit_bupd (AtomSep.Pure.leBytes64_length _))
    (bupd_pair (ptsTo_to_uninit_bupd (AtomSep.Pure.leBytes32_length _))
    (bupd_pair (ptsTo_to_uninit_bupd (AtomSep.Pure.leBytes64_length _))
    (bupd_pair (ptsTo_to_uninit_bupd (AtomSep.Pure.leBytes64_length _))
    (bupd_pair (forget_protoWireHdr _ _)
    (bupd_pair (ptsTo_to_uninit_bupd (AtomSep.Pure.leBytes64_length _))
    (bupd_pair (ptsTo_to_uninit_bupd (AtomSep.Pure.leBytes64_length _))
    (bupd_pair (ptsTo_to_uninit_bupd (AtomSep.Pure.leBytes64_length _))
               (bupd_intro _))))))))))))))))))) (bupd_mono ?_)
  have hm : ∀ (off m n : Nat), m + n ≤ 2 ^ 64 →
      (ptsToUninit (ab 0 + BitVec.ofNat 64 off) m ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (off + m)) n) =
      ptsToUninit (ab 0 + BitVec.ofNat 64 off) (m + n) := by
    intro off m n hmn
    rw [show ab 0 + BitVec.ofNat 64 (off + m) = ab 0 + BitVec.ofNat 64 off + BitVec.ofNat 64 m from by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod],
        ← ptsToUninit_add hmn]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
    ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToUninit (ab 0 + 28#64) 4 ∗ ptsToUninit (ab 0 + 32#64) 4 ∗
    ptsToUninit (ab 0 + 36#64) 4 ∗ ptsToUninit (ab 0 + 40#64) 4 ∗ ptsToUninit (ab 0 + 44#64) 4 ∗
    ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
    ptsToUninit (ab 0 + 72#64) 4 ∗ ptsToUninit (ab 0 + 76#64) 4 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗
    ptsToUninit (ab 0 + 88#64) 8 ∗ ptsToUninit (ab 0 + 96#64) 128 ∗ ptsToUninit (ab 0 + 224#64) 8 ∗
    ptsToUninit (ab 0 + 232#64) 8 ∗ ptsToUninit (ab 0 + 240#64) 8 ∗ ptsToUninit (ab 0 + 248#64) 24) ?_
  rw [hm 240 8 24 (by omega), hm 232 8 32 (by omega), hm 224 8 40 (by omega),
      hm 96 128 48 (by omega), hm 88 8 176 (by omega), hm 80 8 184 (by omega),
      hm 76 4 192 (by omega), hm 72 4 196 (by omega), hm 64 8 200 (by omega),
      hm 56 8 208 (by omega), hm 48 8 216 (by omega), hm 44 4 224 (by omega),
      hm 40 4 228 (by omega), hm 36 4 232 (by omega), hm 32 4 236 (by omega),
      hm 28 4 240 (by omega), hm 24 4 244 (by omega), hm 16 8 248 (by omega),
      hm 8 8 256 (by omega), ← ptsToUninit_add (addr := ab 0) (m := 8) (n := 264) (by omega)]
  rw [show allocaRes pksmFnSplit.allocas ab = (⌜(ab 0).toNat + 272 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 272 ∗ emp) from rfl,
      sepConj_emp]
  exact pure_sepConj_intro_left hab0_bd Entails.rfl

private theorem pksm_b50_finish {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr kpClonePtr bkSerPtr ikSerPtr smClonePtr serPtr w0 w2 w3 : BitVec 64}
    {dqBk dqIk : Dfrac} {ver : BitVec 8} {regId spkId : BitVec 32} {opkId : Option (BitVec 32)}
    {kyberOpt : Option KyberPayload} {baseKey : PublicKey} {ik : IdentityKey} {sm : SignalMessage}
    {innerAddrs : Option (List (BitVec 8))} {pad7 : List (BitVec 8)} {pa sa : Nat} {F : SepProp}
    (hab0_bd : (ab 0).toNat + 272 ≤ 2 ^ 64) (hs248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hpad7 : pad7.length = 7) (hw0 : w0.truncate 8 = ver)
    (hopk : opkMatches opkId (w2.truncate 32) (w3.truncate 32))
    (hbnd : PksmNewBounded kyberOpt sm)
    (hbkNe : bkSerPtr ≠ 0#64) (hikNe : ikSerPtr ≠ 0#64)
    (hkpClBnd : ∀ kp, kyberOpt = some kp → kp.ciphertext.length ≠ 0 →
      kpClonePtr ≠ 0#64 ∧ kpClonePtr.toNat + kp.ciphertext.length ≤ 2 ^ 64)
    (hsmClBnd : sm.serialized.length ≠ 0 → smClonePtr ≠ 0#64 ∧ smClonePtr.toNat + sm.serialized.length ≤ 2 ^ 64)
    (hserNe : serPtr ≠ 0#64)
    (hser64 : serPtr.toNat + (1 + (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length) ≤ 2 ^ 64)
    (hPost :
      (|==> (allocaRes pksmFnSplit.allocas ab ∗
        PreKeySignalMessageResultOwn m.Block sretPtr .full
          ((pksmBuild ver regId opkId spkId kyberOpt baseKey ik sm).map (·, innerAddrs)) ∗
        ptsToUninit kyberOptPtr 24 ∗
        PublicKeyAt baseKeyPtr dqBk baseKey ∗
        IdentityKeyAt ikPtr dqIk ik ∗
        ptsToUninit smPtr 120 ∗
        m.Heap pa sa ∗ F)) ⊢ post [])
    (hTail :
      (PreKeySignalMessageResultOwn m.Block sretPtr .full
          ((pksmBuild ver regId opkId spkId kyberOpt baseKey ik sm).map (·, innerAddrs)) ∗
        ptsToUninit kyberOptPtr 24 ∗
        PublicKeyAt baseKeyPtr dqBk baseKey ∗
        IdentityKeyAt ikPtr dqIk ik ∗
        ptsToUninit smPtr 120 ∗
        m.Heap pa sa ∗ F) ⊢ tailPost []) :
    let fullSer := versionByte ver :: (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode
    (ptsToUninit sretPtr 241 ∗ ptsTo (sretPtr + 241#64) .full pad7 ∗
      OptKyberPayloadOwn m.Block kyberOptPtr .full kyberOpt ∗
      PublicKeyAt baseKeyPtr dqBk baseKey ∗
      IdentityKeyAt ikPtr dqIk ik ∗
      SignalMessageOwn m.Block smPtr .full sm innerAddrs ∗
      optKyberBufOwn m.Block kpClonePtr kyberOpt ∗
      ptsTo bkSerPtr .full baseKey.serialize ∗ m.Block bkSerPtr 33 ∗
      ptsTo ikSerPtr .full ik.publicKey.serialize ∗ m.Block ikSerPtr 33 ∗
      smCloneBufOwn m.Block smClonePtr sm ∗
      ptsTo serPtr .full fullSer ∗ m.Block serPtr fullSer.length ∗
      m.Heap pa sa ∗
      ptsToU64 (ab 0) .full smClonePtr ∗
      ptsToU64 (ab 0 + 8#64) .full ikPtr ∗
      ptsToU64 (ab 0 + 16#64) .full ikSerPtr ∗
      ptsToU32 (ab 0 + 24#64) .full regId ∗
      ptsToUninit (ab 0 + 28#64) 4 ∗
      ptsToUninit (ab 0 + 32#64) 4 ∗
      ptsToU32 (ab 0 + 36#64) .full (w0.truncate 32) ∗
      ptsToU32 (ab 0 + 40#64) .full spkId ∗
      optKyberStackAfterB17 ab kpClonePtr kyberOpt ∗
      ptsToU64 (ab 0 + 56#64) .full baseKeyPtr ∗
      ptsToU64 (ab 0 + 64#64) .full sretPtr ∗
      ptsToU32 (ab 0 + 76#64) .full (w2.truncate 32) ∗
      ptsToU64 (ab 0 + 80#64) .full smPtr ∗
      ptsToU64 (ab 0 + 88#64) .full kyberOptPtr ∗
      ProtoWirePreKeySignalMessageAt (ab 0 + 96#64) .full
        (pksmWireHdr regId spkId opkId kyberOpt kpClonePtr bkSerPtr ikSerPtr smClonePtr sm) ∗
      ptsToU64 (ab 0 + 224#64) .full (BitVec.ofNat 64 fullSer.length) ∗
      ptsToU64 (ab 0 + 232#64) .full serPtr ∗
      (∃ₛ v240 : BitVec 64, ptsToU64 (ab 0 + 240#64) .full v240) ∗
      ptsToUninit (ab 0 + 248#64) 24 ∗ F) ⊢
    pksmWpBlk m ab post tailPost 50
      [.int .w64 baseKeyPtr, .int .w64 (BitVec.zeroExtend 64 spkId), .int .w64 33#64,
       .int .w64 (BitVec.ofNat 64 fullSer.length), .int .w64 (BitVec.zeroExtend 64 (w3.truncate 32)),
       .int .w64 (BitVec.ofNat 64 fullSer.length), .int .w64 (ab 0 + 272#64),
       .int .w64 (BitVec.zeroExtend 64 (w2.truncate 32)), .int .w64 (optKyberLenWord kyberOpt),
       .int .w64 33#64, .int .w64 (BitVec.ofNat 64 sm.serialized.length), .int .w64 bkSerPtr] := by
  dsimp only
  set fullSer := versionByte ver :: (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode with hfullDef
  have hmax := max_malloc_req_lt_pow63
  have hwireBnd := pksmProtoMsg_encode_len_bound regId opkId spkId kyberOpt baseKey ik sm hbnd
  have hfullLen : fullSer.length = 1 + (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length := by
    simp only [hfullDef, List.length_cons]; omega
  have hfull63 : fullSer.length < 2 ^ 63 := by omega
  have hfullNe0 : fullSer.length ≠ 0 := by omega
  -- B50: cap == len → jump to B55
  prog_steps_block
  prog_branch_true by simp [BitVec.sub_self]
  -- B55: split sretPtr (241B) and unpack inputs for 128/64/32/8-bit copies
  prog_enter
  prog_alloca_split sretPtr into [16, 16, 16, 16, 16, 16, 16, 8, 4, 4, 8, 8, 16, 8, 16, 16, 16, 16, 4, 4, 1]
  -- Relocate SignalMessage (120B) and OptKyberPayload (24B) and split PublicKey / IdentityKey (32B)
  refine Entails.trans (by sep_perm : _ ⊢
    SignalMessageOwn m.Block smPtr .full sm innerAddrs ∗
    OptKyberPayloadOwn m.Block kyberOptPtr .full kyberOpt ∗
    PublicKeyAt baseKeyPtr dqBk baseKey ∗
    IdentityKeyAt ikPtr dqIk ik ∗ _) ?_
  refine Entails.trans (sepConj_mono
    (CodecsPksm4a.reloc_signalMessage m.Block .full sm innerAddrs smPtr sretPtr (by omega))
    (sepConj_mono
      (CodecsPksm4a.reloc_optKyberPayload m.Block .full kyberOpt kyberOptPtr (sretPtr + 144#64)
        (bv64_add_bound sretPtr 144 24 248 hs248 (by omega)))
      Entails.rfl)) ?_
  refine lhs_sepExists fun bsSm => lhs_pure fun hbsSmLen => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ bsKyb : List (BitVec 8), ⌜bsKyb.length = 24⌝ ∗ ptsTo kyberOptPtr .full bsKyb ∗
      (ptsTo (sretPtr + 144#64) .full bsKyb -∗ OptKyberPayloadOwn m.Block (sretPtr + 144#64) .full kyberOpt)) ∗ _) ?_
  refine lhs_sepExists fun bsKyb => lhs_pure fun hbsKybLen => ?_
  refine Entails.trans (by sep_perm : _ ⊢ PublicKeyAt baseKeyPtr dqBk baseKey ∗ IdentityKeyAt ikPtr dqIk ik ∗ _) ?_
  dsimp only [PublicKeyAt, IdentityKeyAt]
  refine lhs_pure fun hbk32 => ?_
  refine Entails.trans (by sep_perm : _ ⊢ (⌜ikPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo ikPtr dqIk ik.publicKey.bytes.toList) ∗ _) ?_
  refine lhs_pure fun hik32 => ?_
  rw [ptsTo_split120_qs smPtr bsSm hbsSmLen, ptsTo_split24_QX kyberOptPtr bsKyb hbsKybLen,
      ptsTo_split32_2Q baseKeyPtr dqBk baseKey.bytes.toList (by simp),
      ptsTo_split32_2Q ikPtr dqIk ik.publicKey.bytes.toList (by simp)]
  prog_steps_block
  simp only [ptsTo_encodeLE_w8, ptsTo_encodeLE_w32, ptsTo_encodeLE_w64, ptsTo_encodeLE_v128]
  -- Reconstruct PreKeySignalMessageResultOwn at sretPtr & original PublicKeyAt/IdentityKeyAt & raw smPtr/kyberOptPtr bytes
  have hVerTrunc : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 w0)) = ver := by
    rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 w0)) = w0.truncate 8 from by bv_solve, hw0]
  rw [hVerTrunc]
  have hPackSret :
      (ptsToU128 sretPtr .full (word128OfBytesLE bsSm 0) ∗ ptsToU128 (sretPtr + 16#64) .full (word128OfBytesLE bsSm 16) ∗
        ptsToU128 (sretPtr + 32#64) .full (word128OfBytesLE bsSm 32) ∗ ptsToU128 (sretPtr + 48#64) .full (word128OfBytesLE bsSm 48) ∗
        ptsToU128 (sretPtr + 64#64) .full (word128OfBytesLE bsSm 64) ∗ ptsToU128 (sretPtr + 80#64) .full (word128OfBytesLE bsSm 80) ∗
        ptsToU128 (sretPtr + 96#64) .full (word128OfBytesLE bsSm 96) ∗ ptsToU64 (sretPtr + 112#64) .full (word64OfBytesLE bsSm 112) ∗
        (ptsTo sretPtr .full bsSm -∗ SignalMessageOwn m.Block sretPtr .full sm innerAddrs) ∗
        ptsToU32 (sretPtr + 120#64) .full (w2.truncate 32) ∗ ptsToU32 (sretPtr + 124#64) .full (w3.truncate 32) ∗
        ptsToU64 (sretPtr + 128#64) .full serPtr ∗ ptsToU64 (sretPtr + 136#64) .full (BitVec.ofNat 64 fullSer.length) ∗
        ptsTo serPtr .full fullSer ∗ m.Block serPtr fullSer.length ∗
        ptsToU128 (sretPtr + 144#64) .full (word128OfBytesLE bsKyb 0) ∗ ptsToU64 (sretPtr + 160#64) .full (word64OfBytesLE bsKyb 16) ∗
        (ptsTo (sretPtr + 144#64) .full bsKyb -∗ OptKyberPayloadOwn m.Block (sretPtr + 144#64) .full kyberOpt) ∗
        ptsToU128 (sretPtr + 168#64) .full (word128OfBytesLE baseKey.bytes.toList 0) ∗
        ptsToU128 (sretPtr + 184#64) .full (word128OfBytesLE baseKey.bytes.toList 16) ∗
        ptsToU128 (sretPtr + 200#64) .full (word128OfBytesLE ik.publicKey.bytes.toList 0) ∗
        ptsToU128 (sretPtr + 216#64) .full (word128OfBytesLE ik.publicKey.bytes.toList 16) ∗
        ptsToU32 (sretPtr + 232#64) .full regId ∗ ptsToU32 (sretPtr + 236#64) .full spkId ∗
        ptsToU8 (sretPtr + 240#64) .full ver ∗ ptsTo (sretPtr + 241#64) .full pad7) ⊢
      PreKeySignalMessageResultOwn m.Block sretPtr .full
        ((pksmBuild ver regId opkId spkId kyberOpt baseKey ik sm).map (·, innerAddrs)) := by
    dsimp only [pksmBuild, Except.map, PreKeySignalMessageResultOwn, PreKeySignalMessageOwn,
      PreKeySignalMessage.new, PublicKeyAt, IdentityKeyAt]
    refine Entails.trans ?_ (sepExists_intro _ pad7)
    refine pure_sepConj_intro_left ⟨hs248, hpad7⟩ ?_
    have hSmPack : (ptsToU128 sretPtr .full (word128OfBytesLE bsSm 0) ∗ ptsToU128 (sretPtr + 16#64) .full (word128OfBytesLE bsSm 16) ∗
        ptsToU128 (sretPtr + 32#64) .full (word128OfBytesLE bsSm 32) ∗ ptsToU128 (sretPtr + 48#64) .full (word128OfBytesLE bsSm 48) ∗
        ptsToU128 (sretPtr + 64#64) .full (word128OfBytesLE bsSm 64) ∗ ptsToU128 (sretPtr + 80#64) .full (word128OfBytesLE bsSm 80) ∗
        ptsToU128 (sretPtr + 96#64) .full (word128OfBytesLE bsSm 96) ∗ ptsToU64 (sretPtr + 112#64) .full (word64OfBytesLE bsSm 112) ∗
        (ptsTo sretPtr .full bsSm -∗ SignalMessageOwn m.Block sretPtr .full sm innerAddrs)) ⊢
        SignalMessageOwn m.Block sretPtr .full sm innerAddrs := by
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo sretPtr .full bsSm -∗ SignalMessageOwn m.Block sretPtr .full sm innerAddrs) ∗
        (ptsToU128 sretPtr .full (word128OfBytesLE bsSm 0) ∗ ptsToU128 (sretPtr + 16#64) .full (word128OfBytesLE bsSm 16) ∗
         ptsToU128 (sretPtr + 32#64) .full (word128OfBytesLE bsSm 32) ∗ ptsToU128 (sretPtr + 48#64) .full (word128OfBytesLE bsSm 48) ∗
         ptsToU128 (sretPtr + 64#64) .full (word128OfBytesLE bsSm 64) ∗ ptsToU128 (sretPtr + 80#64) .full (word128OfBytesLE bsSm 80) ∗
         ptsToU128 (sretPtr + 96#64) .full (word128OfBytesLE bsSm 96) ∗ ptsToU64 (sretPtr + 112#64) .full (word64OfBytesLE bsSm 112))) ?_
      rw [← ptsTo_split120_qs sretPtr bsSm hbsSmLen]
      exact sepImp_mp _ _
    have hKybPack : (ptsToU128 (sretPtr + 144#64) .full (word128OfBytesLE bsKyb 0) ∗
        ptsToU64 (sretPtr + 160#64) .full (word64OfBytesLE bsKyb 16) ∗
        (ptsTo (sretPtr + 144#64) .full bsKyb -∗ OptKyberPayloadOwn m.Block (sretPtr + 144#64) .full kyberOpt)) ⊢
        OptKyberPayloadOwn m.Block (sretPtr + 0x90#64) .full kyberOpt := by
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (sretPtr + 144#64) .full bsKyb -∗ OptKyberPayloadOwn m.Block (sretPtr + 144#64) .full kyberOpt) ∗
        (ptsToU128 (sretPtr + 144#64) .full (word128OfBytesLE bsKyb 0) ∗
         ptsToU64 (sretPtr + 160#64) .full (word64OfBytesLE bsKyb 16))) ?_
      rw [show sretPtr + 160#64 = sretPtr + 144#64 + 16#64 by rw [BitVec.add_assoc]; rfl,
          ← ptsTo_split24_QX (sretPtr + 144#64) bsKyb hbsKybLen]
      exact sepImp_mp _ _
    have hOpkPack : (ptsToU32 (sretPtr + 120#64) .full (w2.truncate 32) ∗
        ptsToU32 (sretPtr + 124#64) .full (w3.truncate 32)) ⊢ OptPreKeyIdAt (sretPtr + 0x78#64) .full opkId := by
      have h := pack_optPreKeyId_u32 (ptr := sretPtr + 0x78#64) (bv64_add_bound sretPtr 120 8 248 hs248 (by omega)) hopk
      rw [BitVec.add_assoc] at h; exact h
    have hSerPack : (ptsToU64 (sretPtr + 128#64) .full serPtr ∗
        ptsToU64 (sretPtr + 136#64) .full (BitVec.ofNat 64 fullSer.length) ∗
        ptsTo serPtr .full fullSer ∗ m.Block serPtr fullSer.length) ⊢
        RustBoxSliceOwn m.Block (sretPtr + 0x80#64) .full fullSer := by
      have hPack := rustBoxSliceOwn_pack (block := m.Block) (hdrPtr := sretPtr + 0x80#64) (bufPtr := serPtr) (bs := fullSer)
        ⟨bv64_add_bound sretPtr 128 16 248 hs248 (by omega), hfull63, hserNe, by rw [hfullLen]; exact hser64⟩
      simp only [hfullNe0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at hPack
      exact Entails.trans (by sep_perm) hPack
    have hBkPack : (ptsToU128 (sretPtr + 168#64) .full (word128OfBytesLE baseKey.bytes.toList 0) ∗
        ptsToU128 (sretPtr + 184#64) .full (word128OfBytesLE baseKey.bytes.toList 16)) ⊢
        ⌜(sretPtr + 0xa8#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (sretPtr + 0xa8#64) .full baseKey.bytes.toList := by
      rw [show sretPtr + 184#64 = sretPtr + 0xa8#64 + 16#64 by rw [BitVec.add_assoc]; rfl,
          show (168#64 : BitVec 64) = 0xa8#64 from rfl,
          ← ptsTo_split32_2Q (sretPtr + 0xa8#64) .full baseKey.bytes.toList (by simp)]
      exact pure_sepConj_intro_left (bv64_add_bound sretPtr 168 32 248 hs248 (by omega)) Entails.rfl
    have hIkPack : (ptsToU128 (sretPtr + 200#64) .full (word128OfBytesLE ik.publicKey.bytes.toList 0) ∗
        ptsToU128 (sretPtr + 216#64) .full (word128OfBytesLE ik.publicKey.bytes.toList 16)) ⊢
        ⌜(sretPtr + 0xc8#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (sretPtr + 0xc8#64) .full ik.publicKey.bytes.toList := by
      rw [show sretPtr + 216#64 = sretPtr + 0xc8#64 + 16#64 by rw [BitVec.add_assoc]; rfl,
          show (200#64 : BitVec 64) = 0xc8#64 from rfl,
          ← ptsTo_split32_2Q (sretPtr + 0xc8#64) .full ik.publicKey.bytes.toList (by simp)]
      exact pure_sepConj_intro_left (bv64_add_bound sretPtr 200 32 248 hs248 (by omega)) Entails.rfl
    have hSerEq :
        RustBoxSliceOwn m.Block (sretPtr + 0x80#64) .full fullSer =
        RustBoxSliceOwn m.Block (sretPtr + 0x80#64) .full
          (versionByte ver ::
            ({ registrationId := some regId, preKeyId := opkId, signedPreKeyId := some spkId,
               kyberPreKeyId := kyberOpt.map (·.preKeyId), kyberCiphertext := kyberOpt.map (·.ciphertext),
               baseKey := some baseKey.serialize, identityKey := some ik.serialize,
               message := some sm.serialized } : CryptoGames.LibsignalSessionApi.ProtoPreKeySignalMessage).encode) := rfl
    rw [← hSerEq]
    refine Entails.trans (by sep_perm)
      (sepConj_mono hSmPack (sepConj_mono hOpkPack (sepConj_mono hSerPack
        (sepConj_mono hKybPack (sepConj_mono hBkPack (sepConj_mono hIkPack (by sep_perm)))))))
  have hReSm : (ptsToU128 smPtr .full (word128OfBytesLE bsSm 0) ∗ ptsToU128 (smPtr + 16#64) .full (word128OfBytesLE bsSm 16) ∗
      ptsToU128 (smPtr + 32#64) .full (word128OfBytesLE bsSm 32) ∗ ptsToU128 (smPtr + 48#64) .full (word128OfBytesLE bsSm 48) ∗
      ptsToU128 (smPtr + 64#64) .full (word128OfBytesLE bsSm 64) ∗ ptsToU128 (smPtr + 80#64) .full (word128OfBytesLE bsSm 80) ∗
      ptsToU128 (smPtr + 96#64) .full (word128OfBytesLE bsSm 96) ∗ ptsToU64 (smPtr + 112#64) .full (word64OfBytesLE bsSm 112)) =
      ptsTo smPtr .full bsSm := (ptsTo_split120_qs smPtr bsSm hbsSmLen).symm
  have hReKyb : (ptsToU128 kyberOptPtr .full (word128OfBytesLE bsKyb 0) ∗
      ptsToU64 (kyberOptPtr + 16#64) .full (word64OfBytesLE bsKyb 16)) =
      ptsTo kyberOptPtr .full bsKyb := (ptsTo_split24_QX kyberOptPtr bsKyb hbsKybLen).symm
  have hReBk : (ptsToU128 baseKeyPtr dqBk (word128OfBytesLE baseKey.bytes.toList 0) ∗
      ptsToU128 (baseKeyPtr + 16#64) dqBk (word128OfBytesLE baseKey.bytes.toList 16)) ⊢
      PublicKeyAt baseKeyPtr dqBk baseKey := by
    rw [← ptsTo_split32_2Q baseKeyPtr dqBk baseKey.bytes.toList (by simp)]
    exact pure_sepConj_intro_left hbk32 Entails.rfl
  have hReIk : (ptsToU128 ikPtr dqIk (word128OfBytesLE ik.publicKey.bytes.toList 0) ∗
      ptsToU128 (ikPtr + 16#64) dqIk (word128OfBytesLE ik.publicKey.bytes.toList 16)) ⊢
      IdentityKeyAt ikPtr dqIk ik := by
    rw [← ptsTo_split32_2Q ikPtr dqIk ik.publicKey.bytes.toList (by simp)]
    exact pure_sepConj_intro_left hik32 Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU128 sretPtr .full (word128OfBytesLE bsSm 0) ∗ ptsToU128 (sretPtr + 16#64) .full (word128OfBytesLE bsSm 16) ∗
      ptsToU128 (sretPtr + 32#64) .full (word128OfBytesLE bsSm 32) ∗ ptsToU128 (sretPtr + 48#64) .full (word128OfBytesLE bsSm 48) ∗
      ptsToU128 (sretPtr + 64#64) .full (word128OfBytesLE bsSm 64) ∗ ptsToU128 (sretPtr + 80#64) .full (word128OfBytesLE bsSm 80) ∗
      ptsToU128 (sretPtr + 96#64) .full (word128OfBytesLE bsSm 96) ∗ ptsToU64 (sretPtr + 112#64) .full (word64OfBytesLE bsSm 112) ∗
      (ptsTo sretPtr .full bsSm -∗ SignalMessageOwn m.Block sretPtr .full sm innerAddrs) ∗
      ptsToU32 (sretPtr + 120#64) .full (w2.truncate 32) ∗ ptsToU32 (sretPtr + 124#64) .full (w3.truncate 32) ∗
      ptsToU64 (sretPtr + 128#64) .full serPtr ∗ ptsToU64 (sretPtr + 136#64) .full (BitVec.ofNat 64 fullSer.length) ∗
      ptsTo serPtr .full fullSer ∗ m.Block serPtr fullSer.length ∗
      ptsToU128 (sretPtr + 144#64) .full (word128OfBytesLE bsKyb 0) ∗ ptsToU64 (sretPtr + 160#64) .full (word64OfBytesLE bsKyb 16) ∗
      (ptsTo (sretPtr + 144#64) .full bsKyb -∗ OptKyberPayloadOwn m.Block (sretPtr + 144#64) .full kyberOpt) ∗
      ptsToU128 (sretPtr + 168#64) .full (word128OfBytesLE baseKey.bytes.toList 0) ∗
      ptsToU128 (sretPtr + 184#64) .full (word128OfBytesLE baseKey.bytes.toList 16) ∗
      ptsToU128 (sretPtr + 200#64) .full (word128OfBytesLE ik.publicKey.bytes.toList 0) ∗
      ptsToU128 (sretPtr + 216#64) .full (word128OfBytesLE ik.publicKey.bytes.toList 16) ∗
      ptsToU32 (sretPtr + 232#64) .full regId ∗ ptsToU32 (sretPtr + 236#64) .full spkId ∗
      ptsToU8 (sretPtr + 240#64) .full ver ∗ ptsTo (sretPtr + 241#64) .full pad7) ∗
    (ptsToU128 smPtr .full (word128OfBytesLE bsSm 0) ∗ ptsToU128 (smPtr + 16#64) .full (word128OfBytesLE bsSm 16) ∗
      ptsToU128 (smPtr + 32#64) .full (word128OfBytesLE bsSm 32) ∗ ptsToU128 (smPtr + 48#64) .full (word128OfBytesLE bsSm 48) ∗
      ptsToU128 (smPtr + 64#64) .full (word128OfBytesLE bsSm 64) ∗ ptsToU128 (smPtr + 80#64) .full (word128OfBytesLE bsSm 80) ∗
      ptsToU128 (smPtr + 96#64) .full (word128OfBytesLE bsSm 96) ∗ ptsToU64 (smPtr + 112#64) .full (word64OfBytesLE bsSm 112)) ∗
    (ptsToU128 kyberOptPtr .full (word128OfBytesLE bsKyb 0) ∗
      ptsToU64 (kyberOptPtr + 16#64) .full (word64OfBytesLE bsKyb 16)) ∗
    (ptsToU128 baseKeyPtr dqBk (word128OfBytesLE baseKey.bytes.toList 0) ∗
      ptsToU128 (baseKeyPtr + 16#64) dqBk (word128OfBytesLE baseKey.bytes.toList 16)) ∗
    (ptsToU128 ikPtr dqIk (word128OfBytesLE ik.publicKey.bytes.toList 0) ∗
      ptsToU128 (ikPtr + 16#64) dqIk (word128OfBytesLE ik.publicKey.bytes.toList 16)) ∗ _) ?_
  rw [hReSm, hReKyb]
  refine Entails.trans (sepConj_mono hPackSret (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono hReBk (sepConj_mono hReIk Entails.rfl))))) ?_
  -- Shared B58..B63 cleanup continuation (after B56 optional dealloc of kpClonePtr + B57 auto-branch)
  set stk50 := pksmStackAt50 ab smClonePtr ikPtr ikSerPtr kpClonePtr baseKeyPtr sretPtr smPtr kyberOptPtr serPtr
    regId (w0.truncate 32) spkId (w2.truncate 32) (BitVec.ofNat 64 fullSer.length) kyberOpt
    (pksmWireHdr regId spkId opkId kyberOpt kpClonePtr bkSerPtr ikSerPtr smClonePtr sm)
  have hB58 :
      (PreKeySignalMessageResultOwn m.Block sretPtr .full
          ((pksmBuild ver regId opkId spkId kyberOpt baseKey ik sm).map (·, innerAddrs)) ∗
        ptsTo smPtr .full bsSm ∗ ptsTo kyberOptPtr .full bsKyb ∗
        PublicKeyAt baseKeyPtr dqBk baseKey ∗ IdentityKeyAt ikPtr dqIk ik ∗
        ptsTo bkSerPtr .full baseKey.serialize ∗ m.Block bkSerPtr 33 ∗
        ptsTo ikSerPtr .full ik.publicKey.serialize ∗ m.Block ikSerPtr 33 ∗
        smCloneBufOwn m.Block smClonePtr sm ∗ m.Heap pa sa ∗ stk50 ∗ F) ⊢
      pksmWpBlk m ab post tailPost 58
        [.int .w64 33#64, .int .w64 smClonePtr, .int .w64 33#64,
         .int .w64 (BitVec.ofNat 64 sm.serialized.length), .int .w64 bkSerPtr] := by
    dsimp only [stk50, pksmStackAt50]
    -- B58: dealloc bkSerPtr (33B)
    prog_steps_block
    refine step_dealloc (ptr := bkSerPtr) (req := 33) (pa := pa) (sa := sa) rfl hbkNe
      (pubKey_serialize_len baseKey) (by sep_perm) ?_
    prog_steps_block
    -- B59 → B60: dealloc ikSerPtr (33B)
    prog_steps_block
    refine step_dealloc (ptr := ikSerPtr) (req := 33) (pa := pa) (sa := sa) rfl hikNe
      (pubKey_serialize_len ik.publicKey) (by sep_perm) ?_
    prog_steps_block
    -- B61: if sm.serialized.length = 0 → B63 (ret []), else → B62 (tailCall __rust_dealloc smClonePtr)
    by_cases hsm0 : sm.serialized.length = 0
    · prog_branch_true by simp [hsm0]
      prog_steps_block
      refine Entails.trans ?_ hPost
      dsimp only [smCloneBufOwn]; simp only [hsm0, ↓reduceIte]
      refine Entails.trans (by dsimp only [stk50, pksmStackAt50]; sep_perm : _ ⊢
        stk50 ∗ ptsTo kyberOptPtr .full bsKyb ∗ ptsTo smPtr .full bsSm ∗ _) ?_
      refine Entails.trans (bupd_pair (reclaim_pksm_stack hab0_bd)
        (bupd_pair (ptsTo_to_uninit_bupd hbsKybLen)
          (bupd_pair (ptsTo_to_uninit_bupd hbsSmLen) (bupd_intro _)))) (bupd_mono (by sep_perm))
    · prog_branch_false by
        rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
        dsimp only [PksmNewBounded] at hbnd
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sm.serialized.length < 2 ^ 64)] at this
        exact hsm0 this
      prog_steps_block
      dsimp only [smCloneBufOwn]; simp only [hsm0, ↓reduceIte]
      refine step_tail_dealloc (ptr := smClonePtr) (req := sm.serialized.length) (pa := pa) (sa := sa)
        (F := PreKeySignalMessageResultOwn m.Block sretPtr .full
            ((pksmBuild ver regId opkId spkId kyberOpt baseKey ik sm).map (·, innerAddrs)) ∗
          ptsToUninit kyberOptPtr 24 ∗ PublicKeyAt baseKeyPtr dqBk baseKey ∗
          IdentityKeyAt ikPtr dqIk ik ∗ ptsToUninit smPtr 120 ∗ F)
        rfl (hsmClBnd hsm0).1 ?_ (Entails.trans (by sep_perm) hTail)
      · refine Entails.trans (by dsimp only [stk50, pksmStackAt50]; sep_perm : _ ⊢
          stk50 ∗ ptsTo smClonePtr .full sm.serialized ∗
          ptsTo kyberOptPtr .full bsKyb ∗ ptsTo smPtr .full bsSm ∗ _) ?_
        refine Entails.trans (bupd_pair (reclaim_pksm_stack hab0_bd)
          (bupd_pair (ptsTo_to_uninit_bupd rfl)
            (bupd_pair (ptsTo_to_uninit_bupd hbsKybLen)
              (bupd_pair (ptsTo_to_uninit_bupd hbsSmLen) (bupd_intro _))))) (bupd_mono (by sep_perm))
  -- B55 trailing condBr → B57 (none / len=0) or B56 → B57 (some kp, len ≠ 0)
  cases kyberOpt with
  | none =>
      prog_branch_true by dsimp only [optKyberLenWord]; decide
      prog_steps_block
      refine Entails.trans ?_ hB58
      dsimp only [optKyberBufOwn, stk50, pksmStackAt50]; sep_perm
  | some kp =>
      by_cases hkp0 : kp.ciphertext.length = 0
      · prog_branch_true by dsimp only [optKyberLenWord]; simp [hkp0]; decide
        prog_steps_block
        refine Entails.trans ?_ hB58
        dsimp only [optKyberBufOwn, stk50, pksmStackAt50]; simp only [hkp0, ↓reduceIte]; sep_perm
      · have hkp63 : kp.ciphertext.length < 2 ^ 63 := by dsimp only [PksmNewBounded, optKyberLen] at hbnd; omega
        prog_branch_false by dsimp only [optKyberLenWord]; exact bv64_sub1_slt_xor_ovf_pos (by omega) hkp63
        dsimp only [optKyberBufOwn, optKyberStackAfterB17, optKyberLenWord]
        simp only [hkp0, ↓reduceIte]
        prog_steps_block
        refine step_dealloc (ptr := kpClonePtr) (req := kp.ciphertext.length) (pa := pa) (sa := sa)
          rfl (hkpClBnd kp rfl hkp0).1 rfl (by sep_perm) ?_
        prog_steps_block
        refine Entails.trans ?_ hB58
        dsimp only [stk50, pksmStackAt50, optKyberStackAfterB17]; sep_perm

/-! ## 4. Core `P033` `PreKeySignalMessage::new` Proof via ProofLib V5 -/

/-- `P033`: `PreKeySignalMessage::new` satisfies `pksmNewSpec` at `pl.atomAddr pksmNewAtom.id`. -/
theorem pksm_new_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (prost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr : BitVec 64) (dqBk dqIk : Dfrac) (ver : BitVec 8)
    (regId : BitVec 32) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (kyberOpt : Option KyberPayload) (baseKey : PublicKey) (ik : IdentityKey) (sm : SignalMessage)
    (innerAddrs : Option (List (BitVec 8))) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hbnd : PksmNewBounded kyberOpt sm)
    (hphys_cost : pksmNewPhysCost regId opkId spkId kyberOpt baseKey ik sm ≤ physNeed)
    (hslots_cost : pksmNewSlotsCost regId opkId spkId kyberOpt baseKey ik sm ≤ slotsNeed)
    (hstk : pksmNewStackNeed m ≤ stackNeed) :
    AbiCallOk onExit (pl.atomAddr pksmNewAtom.id) ctx
      (pksmNewSpec m.Heap m.Block pksmBuild sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr dqBk dqIk
        ver regId opkId spkId kyberOpt baseKey ik sm innerAddrs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hsub : Nat.max 48 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed) ≤ stackNeed - 368 := by
    unfold pksmNewStackNeed at hstk; omega
  have hLower := pksm_lower_ok (onExit := onExit) m (stackNeed - 368) hsub hpl hcodecs
  have hExt := pksmExtBase_sound m prost hpl rt hcore hcodecs hrt hm
  have hAbiPad : ∀ (pad7 : List (BitVec 8)), pad7.length = 7 →
      let v4Spec : BitVec 64 → V4CallSpec SepProp := fun sp0 =>
        { cc := 0
          pre := fun args =>
            ∃ₛ w0 w1 w2 w3 w4 : BitVec 64,
              ⌜args = [.int .w64 sretPtr, .int .w64 w0, .int .w64 w1, .int .w64 w2, .int .w64 w3,
                       .int .w64 w4, .int .w64 kyberOptPtr, .int .w64 baseKeyPtr, .int .w64 ikPtr] ∧
                w0.truncate 8 = ver ∧ w1.truncate 32 = regId ∧
                opkMatches opkId (w2.truncate 32) (w3.truncate 32) ∧
                w4.truncate 32 = spkId ∧
                sp0.toNat + 8 ≤ 2 ^ 64 ∧
                sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 248 ≤ 2 ^ 64 ∧
                physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
              ptsToUninit sretPtr 241 ∗
              ptsTo (sretPtr + 241#64) .full pad7 ∗
              ptsToU64 sp0 .full smPtr ∗
              OptKyberPayloadOwn m.Block kyberOptPtr .full kyberOpt ∗
              PublicKeyAt baseKeyPtr dqBk baseKey ∗
              IdentityKeyAt ikPtr dqIk ik ∗
              SignalMessageOwn m.Block smPtr .full sm innerAddrs ∗
              m.Heap physAvail slotsAvail
          post := fun _ rets =>
            ⌜rets = []⌝ ∗
            ∃ₛ pa sa : Nat,
              ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
              PreKeySignalMessageResultOwn m.Block sretPtr .full
                ((pksmBuild ver regId opkId spkId kyberOpt baseKey ik sm).map (·, innerAddrs)) ∗
              ptsToU64 sp0 .full smPtr ∗
              ptsToUninit kyberOptPtr 24 ∗
              PublicKeyAt baseKeyPtr dqBk baseKey ∗
              IdentityKeyAt ikPtr dqIk ik ∗
              ptsToUninit smPtr 120 ∗
              m.Heap pa sa }
      AbiCallOk onExit (pl.atomAddr pksmNewAtom.id) ctx
        (ProofLib.Arm64.V4.V4CallSpec.toAbiSpecWithSp protoPksmNew_cc (368 + (stackNeed - 368)) v4Spec) .sysv := by
    intro pad7 hpad7 v4Spec
    refine abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAllocaAtSp (spec := v4Spec) hLower ?_
    intro sp0 args ab hLay
    have hHandlerLe : CallHandlerLe arm64V4Arch.logic
        (pksmProgHandler m ab) (pksmCallHandler ctx m ab) := by
      intro sym ccId cArgs k
      dsimp only [pksmProgHandler, pksmCallHandler]
      have hSound := prog_link_sound (tp := 0#64) (arm64ProgLinked_empty hExt) sym ccId cArgs k
      split
      · exact bupd_mono (sepConj_mono_right _ hSound)
      · exact hSound
    refine Entails.trans ?_
      (Entails.trans
        (wpFnTerm_of_call_imp arm64V4Arch .erased hHandlerLe (pksmExtBase pl m)
          { tlsBase := 0#64 } pksmFnSplit ab (fun o _ => onExit o)
          (fun _ => Entails.rfl) (fun _ => Entails.rfl) args)
        (wpFnTerm_midArch_to_env arm64V4Arch .erased (pksmCallHandler ctx m ab)
          (pksmExtBase pl m) (pksmEnvCtx ctx m ab) { tlsBase := 0#64 } pksmFnSplit ab
          _ _ (fun o _ => onExit o) rfl (fun _ _ _ h => h) (fun _ _ _ h => h) args))
    have hSp0 : ab 0 + 368#64 = sp0 := hLay.ab0_add_frameSize_eq_sp0
    dsimp only [v4Spec]
    rw [show allocaRes pksmFnSplit.allocas ab =
        (⌜(ab 0).toNat + 272 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 272 ∗ emp) from rfl,
        sepConj_emp, AtomSep.sepConj_comm, AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun hab0_bd => ?_
    rw [AtomSep.sepConj_comm]
    refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (sepExists_elim fun w0 => ?_)
    refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (sepExists_elim fun w1 => ?_)
    refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (sepExists_elim fun w2 => ?_)
    refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (sepExists_elim fun w3 => ?_)
    refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (sepExists_elim fun w4 => ?_)
    rw [AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hargs, hw0, hw1, hopk, hw4, hsp8, hsAl, hs248, hpaNeed, hsaNeed⟩ => ?_
    subst hargs
    have hPhysAll : pksmNewPhysCost regId opkId spkId kyberOpt baseKey ik sm ≤ physAvail := by omega
    have hSlotsAll : pksmNewSlotsCost regId opkId spkId kyberOpt baseKey ik sm ≤ slotsAvail := by omega
    unfold pksmNewPhysCost at hPhysAll hphys_cost
    unfold pksmNewSlotsCost at hSlotsAll hslots_cost
    dsimp only [ProofLib.V4.wpFnTerm]
    rw [← hSp0]
    prog_alloca_split (ab 0) into [8, 8, 8, 8, 4, 4, 4, 4, 8, 8, 8, 4, 4, 8, 8, 128, 8, 8, 8, 24]
    -- Stage 1: B0 → B10 (OptKyberPayload clone)
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 (ab 0 + 368#64) .full smPtr ∗
      OptKyberPayloadOwn m.Block kyberOptPtr .full kyberOpt ∗
      m.Heap physAvail slotsAvail ∗
      ptsToUninit (ab 0 + 44#64) 4 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
      ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
      ptsToUninit (ab 0 + 72#64) 4 ∗ ptsToUninit (ab 0 + 76#64) 4 ∗
      ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 8 ∗ _)
      (pksm_b0_to_b10 (m := m) (ab := ab) (kyberOpt := kyberOpt) (sm := sm)
        (pa := physAvail) (sa := slotsAvail) hbnd
        (by omega) (by omega) fun kpClonePtr hkpClBnd => ?_)
    -- Stage 2: B10 → B17 (baseKey/ik serialize + SignalMessage.serialized clone)
    refine Entails.trans (by sep_perm : _ ⊢
      PublicKeyAt baseKeyPtr dqBk baseKey ∗
      IdentityKeyAt ikPtr dqIk ik ∗
      SignalMessageOwn m.Block smPtr .full sm innerAddrs ∗
      m.Heap (physAvail - optKyberClonePhys kyberOpt) (slotsAvail - optKyberCloneSlots kyberOpt) ∗
      ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
      ptsToUninit (ab 0 + 36#64) 4 ∗ ptsToUninit (ab 0 + 40#64) 4 ∗
      (|==> ptsToUninit (ab 0 + 56#64) 8) ∗ ptsToU64 (ab 0 + 80#64) .full smPtr ∗ _)
      (pksm_b10_to_b17 (m := m) (ab := ab) (kyberOpt := kyberOpt) (sm := sm) hbnd
        (by omega) (by omega) fun bkSerPtr bkSerLen ikSerPtr ikSerLen smClonePtr hsmClBnd => ?_)
    -- Stage 3: B17 → B18 (wire header + encoded_len #1)
    refine Entails.trans (by sep_perm : _ ⊢
      BoxSliceRegsOwn m.Block bkSerPtr bkSerLen baseKey.serialize ∗
      BoxSliceRegsOwn m.Block ikSerPtr ikSerLen ik.publicKey.serialize ∗
      optKyberStackOwn ab kpClonePtr kyberOpt ∗
      ptsToUninit (ab 0 + 16#64) 8 ∗ (|==> ptsToUninit (ab 0 + 24#64) 8) ∗
      ptsToU32 (ab 0 + 40#64) .full (w4.truncate 32) ∗
      ptsToU32 (ab 0 + 76#64) .full (w2.truncate 32) ∗
      ptsToUninit (ab 0 + 96#64) 128 ∗ _)
      (pksm_b17_to_b18 (m := m) (ab := ab) (kyberOpt := kyberOpt) (sm := sm)
        hab0_bd hw1 hopk hw4 hbnd fun hbkNe hbkBnd hikNe hikBnd => ?_)
    -- Stage 4: B18 → B28 (alloc serialized Vec + version byte + encoded_len #2 + field 1)
    refine Entails.trans (by sep_perm : _ ⊢
      ProtoWirePreKeySignalMessageAt (ab 0 + 96#64) .full
        (pksmWireHdr regId spkId opkId kyberOpt kpClonePtr bkSerPtr ikSerPtr smClonePtr sm) ∗
      ptsToUninit (ab 0) 8 ∗
      ptsToU32 (ab 0 + 36#64) .full (w0.truncate 32) ∗
      ptsToUninit (ab 0 + 224#64) 8 ∗ ptsToUninit (ab 0 + 232#64) 8 ∗ ptsToUninit (ab 0 + 240#64) 8 ∗
      m.Heap (physAvail - optKyberClonePhys kyberOpt - mallocPhysCost 33 - mallocPhysCost 33 - vecU8ClonePhysCost sm.serialized)
             (slotsAvail - optKyberCloneSlots kyberOpt - mallocSlotsCost 33 - mallocSlotsCost 33 - vecU8CloneSlotsCost sm.serialized) ∗ _)
      (pksm_b18_to_b28 (m := m) (ab := ab) (kyberOpt := kyberOpt) (sm := sm)
        hab0_bd hw0 hopk hbnd (by omega) (by omega) fun serPtr hserNe hser64 => ?_)
    -- Stage 5: B28 → B40 (fields 2, 3, 4)
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo bkSerPtr .full baseKey.serialize ∗
      ptsTo ikSerPtr .full ik.publicKey.serialize ∗
      smCloneBufOwn m.Block smClonePtr sm ∗
      ptsToU64 (ab 0) .full smClonePtr ∗
      ptsToU64 (ab 0 + 16#64) .full ikSerPtr ∗
      VecU8CapOwn (ab 0 + 224#64) serPtr
        (1 + (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length)
        ([versionByte ver] ++ CryptoGames.LibsignalSessionApi.Prost.uint32Field 1 opkId) ∗ _)
      (pksm_b28_to_b40 (m := m) (ab := ab) (kyberOpt := kyberOpt) (sm := sm)
        hbnd hbkBnd hikBnd (fun h => (hsmClBnd h).2) ?_)
    -- Stage 6: B40 → B50 (fields 5, 6, 7, 8)
    refine Entails.trans (by sep_perm : _ ⊢
      optKyberBufOwn m.Block kpClonePtr kyberOpt ∗
      optKyberStackAfterB17 ab kpClonePtr kyberOpt ∗
      ptsToU32 (ab 0 + 24#64) .full regId ∗
      ptsToU64 (ab 0 + 56#64) .full baseKeyPtr ∗
      VecU8CapOwn (ab 0 + 224#64) serPtr
        (1 + (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length)
        ([versionByte ver] ++
          CryptoGames.LibsignalSessionApi.Prost.uint32Field 1 opkId ++
          CryptoGames.LibsignalSessionApi.Prost.bytesField 2 (some baseKey.serialize) ++
          CryptoGames.LibsignalSessionApi.Prost.bytesField 3 (some ik.publicKey.serialize) ++
          CryptoGames.LibsignalSessionApi.Prost.bytesField 4 (some sm.serialized)) ∗ _)
      (pksm_b40_to_b50 (m := m) (ab := ab) (kyberOpt := kyberOpt) (sm := sm)
        hbnd hkpClBnd ?_)
    -- Stage 7: B50 → B55..B63 (pack sret + dealloc temporaries + stack reclaim + ret/tailCall)
    set paFin := physAvail - optKyberClonePhys kyberOpt - mallocPhysCost 33 - mallocPhysCost 33 -
      vecU8ClonePhysCost sm.serialized -
      mallocPhysCost (1 + (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length)
    set saFin := slotsAvail - optKyberCloneSlots kyberOpt - mallocSlotsCost 33 - mallocSlotsCost 33 -
      vecU8CloneSlotsCost sm.serialized -
      mallocSlotsCost (1 + (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length)
    have hPackPost :
        (PreKeySignalMessageResultOwn m.Block sretPtr .full
            ((pksmBuild ver regId opkId spkId kyberOpt baseKey ik sm).map (·, innerAddrs)) ∗
          ptsToUninit kyberOptPtr 24 ∗
          PublicKeyAt baseKeyPtr dqBk baseKey ∗
          IdentityKeyAt ikPtr dqIk ik ∗
          ptsToUninit smPtr 120 ∗
          m.Heap paFin saFin ∗
          ptsToU64 (ab 0 + 368#64) .full smPtr) ⊢
        (⌜([] : List Val) = []⌝ ∗
          ∃ₛ pa sa : Nat,
            ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
            PreKeySignalMessageResultOwn m.Block sretPtr .full
              ((pksmBuild ver regId opkId spkId kyberOpt baseKey ik sm).map (·, innerAddrs)) ∗
            ptsToU64 (ab 0 + 368#64) .full smPtr ∗
            ptsToUninit kyberOptPtr 24 ∗
            PublicKeyAt baseKeyPtr dqBk baseKey ∗
            IdentityKeyAt ikPtr dqIk ik ∗
            ptsToUninit smPtr 120 ∗
            m.Heap pa sa) := by
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ paFin)
      refine Entails.trans ?_ (sepExists_intro _ saFin)
      refine pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_perm)
    have hfl : (versionByte ver :: (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode).length =
        1 + (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length := by
      simp [Nat.add_comm]
    dsimp only
    rw [← hfl]
    have hSplitAlloca : allocaRes pksmFnSplit.allocas ab ⊢
        ⌜(ab 0).toNat + 272 ≤ 2 ^ 64⌝ ∗
          ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
          ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 4 ∗ ptsToUninit (ab 0 + 36#64) 4 ∗
          ptsToUninit (ab 0 + 40#64) 4 ∗ ptsToUninit (ab 0 + 44#64) 4 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
          ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 4 ∗
          ptsToUninit (ab 0 + 76#64) 4 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 8 ∗
          ptsToUninit (ab 0 + 96#64) 128 ∗ ptsToUninit (ab 0 + 224#64) 8 ∗ ptsToUninit (ab 0 + 232#64) 8 ∗
          ptsToUninit (ab 0 + 240#64) 8 ∗ ptsToUninit (ab 0 + 248#64) 24 := by
      rw [show allocaRes pksmFnSplit.allocas ab = (⌜(ab 0).toNat + 272 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 272 ∗ emp) from rfl,
          sepConj_emp]
      prog_alloca_split (ab 0) into [8, 8, 8, 8, 4, 4, 4, 4, 8, 8, 8, 4, 4, 8, 8, 128, 8, 8, 8, 24]
      exact Entails.rfl
    refine Entails.trans ?_
      (pksm_b50_finish (m := m) (ab := ab) (kyberOpt := kyberOpt) (sm := sm)
        (pad7 := pad7) (pa := paFin) (sa := saFin) (F := ptsToU64 (ab 0 + 368#64) .full smPtr)
        hab0_bd hs248 hpad7 hw0 hopk hbnd hbkNe hikNe hkpClBnd hsmClBnd hserNe hser64
        (bupd_mono (sepConj_mono hSplitAlloca hPackPost))
        (Entails.trans hPackPost (bupd_intro _)))
    sep_perm
  -- Eliminate 7 trailing padding bytes of sretPtr via AtomSep.Reaches.materialize_uninit
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [pksmNewSpec] at hcap ⊢
  have hcap' : 368 + (stackNeed - 368) ≤ cap := by unfold pksmNewStackNeed at hstk; omega
  rw [ptsToUninit_add (addr := sretPtr) (m := 241) (n := 7) (by omega)]
  have pull4 : ∀ {A B C R G : SepProp} {P : Prop}, (P → A ∗ B ∗ C ∗ R ⊢ G) → (A ∗ B ∗ C ∗ ⌜P⌝ ∗ R) ⊢ G :=
    fun h => Entails.trans (by sep_perm) (pure_sepConj_elim_left h)
  let P_pre : Prop := rb.x8 = sretPtr ∧ rb.x0.truncate 8 = ver ∧ rb.x1.truncate 32 = regId ∧
    opkMatches opkId (rb.x2.truncate 32) (rb.x3.truncate 32) ∧ rb.x4.truncate 32 = spkId ∧
    rb.x5 = kyberOptPtr ∧ rb.x6 = baseKeyPtr ∧ rb.x7 = ikPtr ∧ rb.sp.toNat + 8 ≤ 2 ^ 64 ∧
    sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 248 ≤ 2 ^ 64 ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail
  let R_in : SepProp := ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗
    ptsToUninit sretPtr 241 ∗ ptsToU64 rb.sp .full smPtr ∗
    OptKyberPayloadOwn m.Block kyberOptPtr .full kyberOpt ∗ PublicKeyAt baseKeyPtr dqBk baseKey ∗
    IdentityKeyAt ikPtr dqIk ik ∗ SignalMessageOwn m.Block smPtr .full sm innerAddrs ∗ m.Heap physAvail slotsAvail
  refine AtomSep.Reaches.mono_pre (P' := ptsToUninit (sretPtr + 241#64) 7 ∗ (⌜P_pre⌝ ∗ R_in)) ?_ ?_
  · refine pull4 fun ⟨hx8, hx0, hx1, hopk, hx4, hx5, hx6, hx7, hsp8, hsAl, hs248, hp, hs⟩ => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (sretPtr + 241#64) 7 ∗ _) ?_
    refine sepConj_mono_right _ (pure_sepConj_intro_left ⟨hx8, hx0, hx1, by cases opkId <;> exact hopk, hx4, hx5, hx6, hx7, hsp8, hsAl, hs248, hp, hs⟩ (by dsimp only [R_in]; sep_perm))
  apply AtomSep.Reaches.materialize_uninit
  intro pad7 hpad7
  refine AtomSep.Reaches.mono_pre (P' := ⌜P_pre⌝ ∗ (ptsTo (sretPtr + 241#64) .full pad7 ∗ R_in)) (by sep_perm) ?_
  apply AtomSep.Reaches.pure_left
  rintro ⟨hx8, hx0, hx1, hopk, hx4, hx5, hx6, hx7, hsp8, hsAl, hs248, hp, hs⟩
  have hCall := (AbiCallOk.def_iff.mp (hAbiPad pad7 hpad7)) rb cap hsp hcap'
  refine AtomSep.Reaches.mono_pre ?_ (AtomSep.Reaches.mono_post ?_ hCall)
  · dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpecWithSp, R_in]
    refine Entails.trans (by sep_perm : _ ⊢
      ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗
      (ptsToUninit sretPtr 241 ∗ ptsTo (sretPtr + 241#64) .full pad7 ∗
        ptsToU64 rb.sp .full smPtr ∗ OptKyberPayloadOwn m.Block kyberOptPtr .full kyberOpt ∗
        PublicKeyAt baseKeyPtr dqBk baseKey ∗ IdentityKeyAt ikPtr dqIk ik ∗
        SignalMessageOwn m.Block smPtr .full sm innerAddrs ∗ m.Heap physAvail slotsAvail)) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine Entails.trans ?_ (sepExists_intro _ rb.x0)
    refine Entails.trans ?_ (sepExists_intro _ rb.x1)
    refine Entails.trans ?_ (sepExists_intro _ rb.x2)
    refine Entails.trans ?_ (sepExists_intro _ rb.x3)
    refine Entails.trans ?_ (sepExists_intro _ rb.x4)
    refine pure_sepConj_intro_left ⟨?_, hx0, hx1, hopk, hx4, hsp8, hsAl, hs248, hp, hs⟩ Entails.rfl
    change ([Val.int .w64 rb.x8, Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2,
      Val.int .w64 rb.x3, Val.int .w64 rb.x4, Val.int .w64 rb.x5, Val.int .w64 rb.x6,
      Val.int .w64 rb.x7] : List Val) = _
    simp only [hx8, hx5, hx6, hx7]
  · intro pc'
    dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpecWithSp]
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_elim_left fun _ => Entails.rfl))))

/-- Symbol-addressed `AbiCallOk` for `P033` `PreKeySignalMessage::new` at `pl.symAddr pksmNewSym`
(via `hpl.sym_20`), discharging `CodecsPksm1.pksmNewSpec`. -/
theorem pksm_new_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (prost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr : BitVec 64) (dqBk dqIk : Dfrac) (ver : BitVec 8)
    (regId : BitVec 32) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (kyberOpt : Option KyberPayload) (baseKey : PublicKey) (ik : IdentityKey) (sm : SignalMessage)
    (innerAddrs : Option (List (BitVec 8))) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hbnd : PksmNewBounded kyberOpt sm)
    (hphys_cost : pksmNewPhysCost regId opkId spkId kyberOpt baseKey ik sm ≤ physNeed)
    (hslots_cost : pksmNewSlotsCost regId opkId spkId kyberOpt baseKey ik sm ≤ slotsNeed)
    (hstk : pksmNewStackNeed m ≤ stackNeed) :
    AbiCallOk onExit (pl.symAddr pksmNewSym) ctx
      (pksmNewSpec m.Heap m.Block pksmBuild sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr dqBk dqIk
        ver regId opkId spkId kyberOpt baseKey ik sm innerAddrs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr pksmNewSym = pl.atomAddr pksmNewAtom.id from hpl.sym_20]
  exact pksm_new_atom_ok m prost sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr dqBk dqIk ver regId opkId spkId
    kyberOpt baseKey ik sm innerAddrs physAvail slotsAvail physNeed slotsNeed stackNeed hpl rt hcore hcodecs hrt hm hbnd hphys_cost hslots_cost hstk

/-- Uniform-budget corollary for `PreKeySignalMessage::new` at `pl.symAddr pksmNewSym` taking
`pksmNewPhysNeed kyberOpt sm ≤ physNeed` and `pksmNewSlotsNeed ≤ slotsNeed`. -/
theorem pksm_new_sym_need_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr : BitVec 64) (dqBk dqIk : Dfrac) (ver : BitVec 8)
    (regId : BitVec 32) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (kyberOpt : Option KyberPayload) (baseKey : PublicKey) (ik : IdentityKey) (sm : SignalMessage)
    (innerAddrs : Option (List (BitVec 8))) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hbnd : PksmNewBounded kyberOpt sm) (hphys_need : pksmNewPhysNeed kyberOpt sm ≤ physNeed)
    (hslots_need : pksmNewSlotsNeed ≤ slotsNeed) (hstk : pksmNewStackNeed m ≤ stackNeed) :
    AbiCallOk onExit (pl.symAddr pksmNewSym) ctx
      (pksmNewSpec m.Heap m.Block pksmBuild sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr dqBk dqIk
        ver regId opkId spkId kyberOpt baseKey ik sm innerAddrs physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  pksm_new_sym_ok m prost sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr dqBk dqIk ver regId opkId spkId
    kyberOpt baseKey ik sm innerAddrs physAvail slotsAvail physNeed slotsNeed stackNeed hpl rt hcore hcodecs hrt hm hbnd
    (Nat.le_trans (pksmNewPhysCost_le_need regId opkId spkId kyberOpt baseKey ik sm hbnd) hphys_need)
    (Nat.le_trans (pksmNewSlotsCost_le_need regId opkId spkId kyberOpt baseKey ik sm) hslots_need) hstk

end LibsignalBinary.Proofs.Protocol.CodecsPksm5
