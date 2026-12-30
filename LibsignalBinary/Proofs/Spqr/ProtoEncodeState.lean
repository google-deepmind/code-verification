/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5PqEncodeToVecDecomp
import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
import LibsignalBinary.Proofs.Spqr.ProtoVarint
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenV1Base
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLen
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecBase
import LibsignalBinary.Proofs.Common.V5Kit
import LibsignalBinary.Proofs.Common.FastSep
meta import Lean

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` ProofLib V5 Proof (`ProtoEncodeState`)

Proves the `0-sorry` `AbiCallOk` contract `pq_ratchet_state_encode_to_vec_atom_ok` matching
`ProtoCodecDefs.pqRatchetEncodeToVecSpec` for `pqRatchetEncodeToVecAtom` via ProofLib V5
(`ProofLib.Arm64.V5`) over `GeneratedLean.VDec.SpqrV5PqEncodeToVecDecomp` in `LibsignalBinary`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeState

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails emp MachineRegs lo12RelocScale?
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
  sepConj_assoc sepConj_mono_left sepConj_mono_right sepConj_elim_left
  sepImp_intro pers_dup bupd_intro
)
open AtomSep.ObjLink (AtomId LinkPlacement CodeAtomLoaded RODataAtomLoaded TargetRef relocSiteAt)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rustAllocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec
)
open CryptoVerification.LibsignalSpqrV1 (
  ChainParamsPB EpochDirectionPB ChainEpochPB ChainPB VersionNegotiationPB
  ProtoAuthenticator PolynomialEncoder PolynomialDecoder V1State PqRatchetState
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType encodeVarint encodeKey encodeUint64Field encodeInt32Field
  encodeBytesField encodeMessage encodeOptMessage encodeRepeatedMessage encodeState
)
open CryptoVerification.SpqrV1.ProtoRepr (
  varintLen u32VarintFieldEncodedLen i32VarintFieldEncodedLen varintLen_bounds
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn ProtoAuthenticatorOwn EpochDirectionPBOwn OptEpochDirectionPBOwn
  ChainEpochPBOwn ChainEpochPBSliceOwn OptChainParamsPBOwn
  VersionNegotiationPBOwn OptVersionNegotiationPBOwn ChainPBOwn OptChainPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word nicheMinus3Word OptProtoAuthenticatorOwn
  PolynomialEncoderPBOwn OptPolyEncoderPBOwn
  PolynomialDecoderPBOwn OptPolyDecoderPBOwn
  UnchunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn
  UnchunkedHeaderSentPBOwn OptUnchunkedHeaderSentPBOwn
  UnchunkedEkSentPBOwn OptUnchunkedEkSentPBOwn
  UnchunkedEkSentCt1ReceivedPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn
  UnchunkedNoHeaderReceivedPBOwn OptUnchunkedNoHeaderReceivedPBOwn
  UnchunkedHeaderReceivedPBOwn OptUnchunkedHeaderReceivedPBOwn
  UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
  UnchunkedCt1SentEkReceivedPBOwn OptUnchunkedCt1SentEkReceivedPBOwn
  UnchunkedCt2SentPBOwn OptUnchunkedCt2SentPBOwn
  ChunkedKeysUnsampledPBOwn ChunkedKeysSampledPBOwn ChunkedHeaderSentPBOwn
  ChunkedCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn ChunkedNoHeaderReceivedPBOwn
  ChunkedHeaderReceivedPBOwn ChunkedCt1SampledPBOwn ChunkedEkReceivedCt1SampledPBOwn
  ChunkedCt1AcknowledgedPBOwn ChunkedCt2SampledPBOwn
  V1StatePBOwn OptPqRatchetInnerPBOwn PqRatchetStatePBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (pqRatchetEncodeToVecSpec prostEncodedLenSpec)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  pqRatchetEncodeToVecAtom pqRatchetEncodeToVecJtAtom encodeToVecOffs
  ProtoEncodePlacement ProtoEncodeCodeCtx veneer_none_of_all
  SpqrByteVecCapOwn uninit_split_at encodeMessage_length
  prostEncodeVarintCapSpec prostMsgEncodeChainParamsCapSpec
  prostMsgEncodeFixedTagCapSpec prostMsgEncodeDynTagCapSpec
  spqrByteVecCapOwn_zero_to_own spqrByteVecCapOwn_pos_to_own
)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (prost_encode_varint_cap_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  VecCapFacts bv64_len_toNat bv64_dst_bound
  spqrByteVecCapOwn_drop_pure spqrByteVecCapOwn_close_byte spqrByteVecCapOwn_close_slice
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (
  pqRatchetEncodePhysNeed pqRatchetEncodeSlotsNeed pqRatchetEncodeStackNeed
  req_le_max_of_phys_avail encodeMessage_len_ge_two encodeState_eq encodeState_len_zero
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (
  hw_clz_lsr6_eq_varintLen msg_wrap_eq ofNat_add_eq ofNat_add_comm_eq
  enc_len_poly_encoder_ok enc_len_poly_decoder_ok
  enc_len_uc_keys_unsampled_ok enc_len_uc_no_header_recv_ok enc_len_uc_ct2_sent_ok
  enc_len_uc_ek_sent_ok enc_len_uc_header_recv_ok enc_len_uc_header_sent_ok
  enc_len_uc_ek_sent_ct1_recv_ok enc_len_uc_ct1_sent_ok enc_len_uc_ct1_sent_ek_recv_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop (enc_len_epoch_ok enc_len_chain_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenV1Base (
  enc_len_ch_header_sent_ok enc_len_ch_ct1_sampled_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLen (enc_len_v1_state_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg (
  ctx_encoded_len_of_encode memcpy_uninit_in_ctx
  prost_msg_encode_chain_params_ok prost_msg_encode_authenticator_ok
  prost_msg_encode_epoch_direction_ok prost_msg_encode_poly_decoder_ok
  prost_msg_encode_poly_encoder_ok prost_msg_encode_uc_ek_sent_ct1_recv_ok
  prost_msg_encode_uc_ct1_sent_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecBase (
  PqEncDeps abiCallOk_with_roData pq_conseq pq_pull_ex_frame pq_pull_pure_frame
  pack_ex_pure pack_byteVec pack_chainPBOwn pack_vecCap_empty ptsToU64_pair_eq_128
  encodeKey_1_varint encodeKey_2_varint encodeKey_3_varint encodeKey_5_varint
  encodeKey_1_lenDelim encodeKey_2_lenDelim encodeKey_3_lenDelim encodeKey_4_lenDelim
  encodeVarint_length_eq encodeUint64Field_zero encodeUint64Field_ne_zero
  encodeInt32Field_zero encodeInt32Field_ne_zero encodeBytesField_zero encodeBytesField_ne_zero
  sext32_trunc32 hw_varint_vdec hw_varint_vdec_bv hw_i32_field_len_vdec
  hw_u32_field_len_vdec hw_u32_maxjump_len_vdec
  chainParams_msg_len vn_encodeRaw_len authKey_field_len_ne authKey_len_bv_eq
  bv64_mul_112_shl bv64_sub_112 bv64_sub_112_eq_false bit63_ofNat_lt62
  bv64_cap_add1_eq_false bv64_msg_wrap_ult_true bv64_msg_wrap_ule_false
  bv64_sub_ult_false bv64_eq_false_of_lt bv64_eq_false_of_lt'
  V1Word0Spec wp_pull_ex wp_pull_pure
  wp_peek_opt_niche1 wp_peek_vec_head wp_peek_optAuth wp_peek_opt_niche2_auth
  wp_peek_optUcEkSentCt1Recv wp_peek_optUcCt1Sent wp_peek_optPolyDec wp_peek_optPolyEnc
  wp_peek_optUcHdrSent wp_peek_optUcHdrRecv wp_peek_optUcCt1SentEkRecv
  wp_peek_optUcNoHdrRecv wp_peek_optUcCt2Sent wp_peek_optEpochDir
  wp_peek_optVn wp_peek_optChain wp_peek_v1State wp_peek_optInner wp_peek_optCp
)
open GeneratedLean.VDec.SpqrV5PqEncodeToVecDecomp (
  spqrPqEncodeToVec_cc spqrPqEncodeToVec_ccTable spqrPqEncodeToVec_hints
  spqrPqEncodeToVec_l1 spqrPqEncodeToVec_atom_ok spqrPqEncodeToVec_no_tpidr
)
open ProofLib.V4
open ProofLib.V4.L1
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open LibsignalBinary.Proofs.Common.V5Kit (
  markDeadHints markDeadFn checkArm64Atom_markDead fnUsesTlsBase_markDead
  resolveTarget_atom_zero resolveTarget_sym_zero
)

/-! ## 1. Dead-Block Pruning, O(1) `checkArm64Atom_markDead`, & V5 `Arm64ProgLinked` -/

private def deadPqEncV5Blocks : List Nat :=
  [26, 38, 74, 185] ++ List.range' 287 69

private def pqEncHints : Arm64AtomHints :=
  markDeadHints spqrPqEncodeToVec_hints deadPqEncV5Blocks

private def pqEncL1 : V4Fn :=
  markDeadFn spqrPqEncodeToVec_l1 deadPqEncV5Blocks

private def pqEncL2 : V4Fn :=
  L2.raiseFn .erased pqEncL1 {}

private theorem pqEnc_atom_ok :
    checkArm64Atom pqRatchetEncodeToVecAtom spqrPqEncodeToVec_ccTable pqEncHints pqEncL1 = true :=
  checkArm64Atom_markDead pqRatchetEncodeToVecAtom spqrPqEncodeToVec_ccTable
    spqrPqEncodeToVec_hints spqrPqEncodeToVec_l1 deadPqEncV5Blocks (by decide) spqrPqEncodeToVec_atom_ok

private theorem pqEnc_no_tls : fnUsesTlsBase pqEncL1 = false :=
  fnUsesTlsBase_markDead spqrPqEncodeToVec_l1 deadPqEncV5Blocks (by decide +kernel)

private inductive OffTree where
  | leaf
  | node (v : Nat) (l r : OffTree)

private def OffTree.build (xs : List Nat) : Nat → OffTree × List Nat
  | 0 => (.leaf, xs)
  | n + 1 =>
    let ln := n / 2
    let (l, r1) := OffTree.build xs ln
    match r1 with
    | [] => (l, [])
    | v :: r2 =>
      let (r, r3) := OffTree.build r2 (n - ln)
      (.node v l r, r3)

private def OffTree.inOrder : OffTree → List Nat
  | .leaf => []
  | .node v l r => l.inOrder ++ [v] ++ r.inOrder

private def OffTree.isSortedBst (lo? hi? : Option Nat) : OffTree → Bool
  | .leaf => true
  | .node v l r =>
    (match lo? with | none => true | some lo => Nat.ble lo v) &&
    (match hi? with | none => true | some hi => Nat.ble v hi) &&
    l.isSortedBst lo? (some v) &&
    r.isSortedBst (some v) hi?

private def OffTree.hasInRange (lo hi : Nat) : OffTree → Bool
  | .leaf => false
  | .node v l r =>
    if Nat.blt v lo then r.hasInRange lo hi
    else if Nat.ble hi v then l.hasInRange lo hi
    else true

private theorem OffTree.isSortedBst_bounds {t : OffTree} {lo? hi? : Option Nat}
    (h : t.isSortedBst lo? hi? = true) {x : Nat} (hx : x ∈ t.inOrder) :
    (∀ lo, lo? = some lo → lo ≤ x) ∧ (∀ hi, hi? = some hi → x ≤ hi) := by
  induction t generalizing lo? hi? with
  | leaf => simp [OffTree.inOrder] at hx
  | node v l r ihl ihr =>
    simp only [OffTree.isSortedBst, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hlo, hhi⟩, hl⟩, hr⟩
    simp only [OffTree.inOrder, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | rfl) | hx
    · have ⟨h1, h2⟩ := ihl hl hx
      exact ⟨h1, fun hi hEq => by subst hEq; exact Nat.le_trans (h2 v rfl) (Nat.ble_eq.mp hhi)⟩
    · exact ⟨fun lo hEq => by subst hEq; exact Nat.ble_eq.mp hlo,
             fun hi hEq => by subst hEq; exact Nat.ble_eq.mp hhi⟩
    · have ⟨h1, h2⟩ := ihr hr hx
      exact ⟨fun lo hEq => by subst hEq; exact Nat.le_trans (Nat.ble_eq.mp hlo) (h1 v rfl), h2⟩

private theorem OffTree.hasInRange_false_mem {t : OffTree} {lo? hi? : Option Nat}
    (hBst : t.isSortedBst lo? hi? = true) {lo hi : Nat}
    (hFalse : t.hasInRange lo hi = false) {x : Nat} (hx : x ∈ t.inOrder) :
    ¬(lo ≤ x ∧ x < hi) := by
  induction t generalizing lo? hi? with
  | leaf => simp [OffTree.inOrder] at hx
  | node v l r ihl ihr =>
    simp only [OffTree.isSortedBst, Bool.and_eq_true] at hBst
    rcases hBst with ⟨⟨⟨_, _⟩, hl⟩, hr⟩
    simp only [OffTree.inOrder, List.mem_append, List.mem_singleton] at hx
    unfold OffTree.hasInRange at hFalse
    by_cases h1 : Nat.blt v lo = true
    · simp only [h1, ↓reduceIte] at hFalse
      have hv_lt : v < lo := Nat.blt_eq.mp h1
      rcases hx with (hx | rfl) | hx
      · have hle : x ≤ v := (OffTree.isSortedBst_bounds hl hx).2 v rfl; omega
      · omega
      · exact ihr hr hFalse hx
    · simp only [h1] at hFalse
      by_cases h2 : Nat.ble hi v = true
      · simp only [h2, ↓reduceIte] at hFalse
        have hhi_le : hi ≤ v := Nat.ble_eq.mp h2
        rcases hx with (hx | rfl) | hx
        · exact ihl hl hFalse hx
        · omega
        · have hge : v ≤ x := (OffTree.isSortedBst_bounds hr hx).1 v rfl; omega
      · simp only [h2] at hFalse; cases hFalse

private def OffTree.contains (x : Nat) : OffTree → Bool
  | .leaf => false
  | .node v l r =>
    if x == v then true
    else if Nat.blt x v then l.contains x
    else r.contains x

private theorem OffTree.contains_mem_inOrder {t : OffTree} {x : Nat} (h : t.contains x = true) :
    x ∈ t.inOrder := by
  induction t with
  | leaf => cases h
  | node v l r ihl ihr =>
    unfold OffTree.contains at h
    by_cases heq : (x == v) = true
    · simp [OffTree.inOrder, beq_iff_eq.mp heq]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · simp [OffTree.inOrder, ihl h]
      · simp [OffTree.inOrder, ihr h]

private def pqEncUncoveredOffs : List Nat :=
  (pqRatchetEncodeToVecAtom.relocs.filter fun r =>
    (r.kind == .call26 || r.kind == .jump26) && !encodeToVecOffs.contains r.offset).map (·.offset)

private def pqEncUncoveredTree : OffTree :=
  (OffTree.build pqEncUncoveredOffs pqEncUncoveredOffs.length).1

local elab "declare_pq_uncovered_tree_lit" : command => do
  let ns ← Lean.getCurrNamespace
  let litName := Lean.mkPrivateName (← Lean.getEnv) (ns ++ `pqEncUncoveredTreeLit)
  Lean.Elab.Command.liftTermElabM do
    let treeTy := Lean.mkConst (Lean.mkPrivateName (← Lean.getEnv) (ns ++ `OffTree))
    let treeConst := Lean.mkConst (Lean.mkPrivateName (← Lean.getEnv) (ns ++ `pqEncUncoveredTree))
    let treeLit ← Lean.withOptions (fun o => Lean.maxRecDepth.set o (Nat.max (Lean.maxRecDepth.get o) 65536)) do
      Lean.Meta.reduce treeConst (explicitOnly := false) (skipTypes := true) (skipProofs := true)
    Lean.addDecl (.defnDecl {
      name := litName, levelParams := [], type := treeTy, value := treeLit,
      hints := .abbrev, safety := .safe
    })

declare_pq_uncovered_tree_lit

private theorem pqEncUncoveredTreeLit_bst : pqEncUncoveredTreeLit.isSortedBst none none = true := by
  decide +kernel

private theorem pqEnc_relocs_in_tree :
    pqRatchetEncodeToVecAtom.relocs.all (fun r =>
      if (r.kind == .call26 || r.kind == .jump26) && !encodeToVecOffs.contains r.offset then
        pqEncUncoveredTreeLit.contains r.offset
      else true) = true := by
  decide +kernel

private def pqIsDeadFast (i : Nat) : Bool :=
  decide (287 ≤ i && i < 356) || i == 26 || i == 38 || i == 74 || i == 185

private theorem pqIsDeadFast_eq (i : Nat) :
    deadPqEncV5Blocks.contains i = pqIsDeadFast i := by
  apply Bool.eq_iff_iff.mpr
  simp only [deadPqEncV5Blocks, pqIsDeadFast, List.contains_eq_mem, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_range'_1, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.and_eq_true]
  omega

private def pqCheckBlocksNoUncovered (t : OffTree) : Nat → List Arm64AtomBlockHint → Bool
  | _, [] => true
  | i, b :: bs =>
    (if b.dead || pqIsDeadFast i then true else !t.hasInRange b.off (b.off + b.insnsLen * 4)) &&
    pqCheckBlocksNoUncovered t (i + 1) bs

private theorem pqCheckBlocksNoUncovered_ok :
    pqCheckBlocksNoUncovered pqEncUncoveredTreeLit 0 spqrPqEncodeToVec_hints.blocks = true := by
  decide +kernel

private theorem pqCheckBlocksNoUncovered_all {t : OffTree} {i : Nat} {bs : List Arm64AtomBlockHint}
    (h : pqCheckBlocksNoUncovered t i bs = true) :
    ∀ b ∈ LibsignalBinary.Proofs.Common.V5Kit.mapIdxFast
      (LibsignalBinary.Proofs.Common.V5Kit.markDeadBlockHint deadPqEncV5Blocks) i bs,
      (if b.dead then true else !t.hasInRange b.off (b.off + b.insnsLen * 4)) = true := by
  induction bs generalizing i with
  | nil => intro b hb; simp [LibsignalBinary.Proofs.Common.V5Kit.mapIdxFast] at hb
  | cons b0 rest ih =>
    simp only [pqCheckBlocksNoUncovered, Bool.and_eq_true] at h
    intro b hb
    simp only [LibsignalBinary.Proofs.Common.V5Kit.mapIdxFast, List.mem_cons] at hb
    rcases hb with rfl | hb
    · have hEq := pqIsDeadFast_eq i
      simp only [LibsignalBinary.Proofs.Common.V5Kit.markDeadBlockHint, hEq]
      by_cases hd : pqIsDeadFast i = true
      · simp [hd]
      · simp only [hd, Bool.false_eq_true, ↓reduceIte, Bool.or_false] at h ⊢
        exact h.1
    · exact ih h.2 b hb

private theorem pqEnc_live_relocs_in_encodeToVecOffs :
    (pqEncHints.blocks.all fun b =>
      if b.dead then true
      else !pqEncUncoveredTreeLit.hasInRange b.off (b.off + b.insnsLen * 4)) = true :=
  List.all_eq_true.mpr (pqCheckBlocksNoUncovered_all pqCheckBlocksNoUncovered_ok)

private theorem pq_entails_emp (P : SepProp) : P ⊢ emp :=
  Entails.trans (Entails.of_eq (AtomSep.emp_sepConj P).symm) (AtomSep.sepConj_elim_left emp P)

private theorem pqEnc_liveVeneers {pl : LinkPlacement} {ctx : SepProp}
    (hpl : ProtoEncodePlacement pl) :
    ctx ⊢ AtomLiveVeneersLoaded pqRatchetEncodeToVecAtom pqEncHints pl := by
  refine Entails.trans (pq_entails_emp ctx) (atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_)
  by_cases hmem : encodeToVecOffs.contains r.offset = true
  · exact veneer_none_of_all hpl.ven_encode_to_vec (by simpa [List.contains_eq_mem] using hmem)
  · exfalso
    rcases hlive with ⟨b, hb, hnd, hlo, hhi⟩
    have hb' := List.all_eq_true.mp pqEnc_live_relocs_in_encodeToVecOffs b hb
    simp only [hnd, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hb'
    have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
      rcases hkind with h | h <;> simp [h]
    have htr := List.all_eq_true.mp pqEnc_relocs_in_tree r hr
    simp only [hk, Bool.eq_false_iff.mpr hmem, Bool.not_false, Bool.and_self, ↓reduceIte] at htr
    exact OffTree.hasInRange_false_mem pqEncUncoveredTreeLit_bst hb' (OffTree.contains_mem_inOrder htr) ⟨hlo, hhi⟩

private def pqEncSymAddr (pl : LinkPlacement) (sym : SymId) : BitVec 64 :=
  match spqrPqEncodeToVec_hints.callees.find? (·.sym == sym) with
  | some d => pl.resolveTarget d.target d.addend
  | none => match spqrPqEncodeToVec_hints.dataRefs.find? (·.sym == sym) with
    | some d => pl.resolveTarget d.target d.addend
    | none => match spqrPqEncodeToVec_hints.syms.find? (·.sym == sym) with
      | some d => pl.resolveTarget d.target d.addend
      | none => if sym == 100 then pl.atomAddr pqRatchetEncodeToVecAtom.id else 0#64

private def pqEncStackOf (aSN : Nat) (sym : SymId) : Nat :=
  if sym == 100 then pqRatchetEncodeStackNeed aSN else max 176 aSN

private def pqEncExt (onExit : ProcessOutcome → Prop) (ctx : SepProp) (pl : LinkPlacement)
    (aSN : Nat) : Arm64EnvCtx where
  symAddr := pqEncSymAddr pl
  callConvs := spqrPqEncodeToVec_ccTable
  calls sym ccId spec := ∀ cc sig,
    spqrPqEncodeToVec_ccTable.lookup ccId = some cc →
    callConvToCallSig? cc (pqEncStackOf aSN sym) .sysv = some sig →
    ctx ⊢ FnSpecAt onExit (pqEncSymAddr pl sym) (V4CallSpec.toCallSpec sig spec)
  callsInd _ _ _ := False

private def pqEncProg : MidProg where
  fns sym := if sym == 100 then
    some { cc := 0, fn := pqEncL2, abPred := FrameChunksAbLayout 144 pqEncHints.chunks } else none

private theorem pqEnc_callees_sym_eq (pl : LinkPlacement) :
    ∀ d ∈ spqrPqEncodeToVec_hints.callees, pqEncSymAddr pl d.sym = pl.resolveTarget d.target d.addend := by
  intro d hd
  have h1 := List.all_eq_true.mp (show (spqrPqEncodeToVec_hints.callees.all fun d =>
    match spqrPqEncodeToVec_hints.callees.find? (·.sym == d.sym) with
    | some d' => decide (d'.target = d.target) && decide (d'.addend = d.addend) | none => false) = true by decide +kernel) d hd
  unfold pqEncSymAddr
  cases hf : spqrPqEncodeToVec_hints.callees.find? (·.sym == d.sym) with
  | none => rw [hf] at h1; exact False.elim (Bool.false_ne_true h1)
  | some d' => rw [hf] at h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; dsimp only; rw [h1.1, h1.2]

private theorem pqEnc_callees_non_weak (pl : LinkPlacement) :
    ∀ d ∈ spqrPqEncodeToVec_hints.callees, pl.isUndefWeakTarget d.target = false := by
  intro d hd
  have h1 := List.all_eq_true.mp (show (spqrPqEncodeToVec_hints.callees.all fun d =>
    match d.target with | .sym _ true => false | _ => true) = true by decide +kernel) d hd
  cases ht : d.target with
  | atom _ _ => rfl
  | sym _ isWeak => rw [ht] at h1; cases isWeak with | false => rfl | true => exact False.elim (Bool.false_ne_true h1)

private theorem pqEnc_callees_not_100 : ∀ d ∈ spqrPqEncodeToVec_hints.callees, d.sym ≠ 100 :=
  fun d hd => bne_iff_ne.mp (List.all_eq_true.mp (show (spqrPqEncodeToVec_hints.callees.all (·.sym != 100)) = true by decide +kernel) d hd)

private theorem pqEnc_callees_flavor_sysv : ∀ d ∈ spqrPqEncodeToVec_hints.callees, d.flavor = .sysv :=
  fun d hd => of_decide_eq_true (List.all_eq_true.mp (show (spqrPqEncodeToVec_hints.callees.all (decide <| ·.flavor = .sysv)) = true by decide +kernel) d hd)

private theorem pqEnc_dataRefs_eq (pl : LinkPlacement) :
    ∀ d ∈ spqrPqEncodeToVec_hints.dataRefs, pqEncSymAddr pl d.sym + BitVec.ofInt 64 d.symAddend = pl.resolveTarget d.target d.addend := by
  intro d hd
  have h1 := List.all_eq_true.mp (show (spqrPqEncodeToVec_hints.dataRefs.all fun d =>
    (spqrPqEncodeToVec_hints.callees.find? (·.sym == d.sym)).isNone && decide (d.symAddend = 0) &&
    match spqrPqEncodeToVec_hints.dataRefs.find? (·.sym == d.sym) with
    | some d' => decide (d'.target = d.target) && decide (d'.addend = d.addend) | none => false) = true by decide +kernel) d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; unfold pqEncSymAddr
  cases hc : spqrPqEncodeToVec_hints.callees.find? (·.sym == d.sym) with
  | some _ => rw [hc] at h1; exact False.elim (Bool.false_ne_true h1.1.1)
  | none => cases hf : spqrPqEncodeToVec_hints.dataRefs.find? (·.sym == d.sym) with
    | none => rw [hf] at h1; exact False.elim (Bool.false_ne_true h1.2)
    | some d' => rw [hf] at h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; dsimp only; rw [h1.1.2, h1.2.1, h1.2.2]; exact BitVec.add_zero _

private theorem pqEnc_syms_eq (pl : LinkPlacement) :
    ∀ d ∈ spqrPqEncodeToVec_hints.syms, pqEncSymAddr pl d.sym = pl.resolveTarget d.target d.addend := by
  intro d hd
  have h1 := List.all_eq_true.mp (show (spqrPqEncodeToVec_hints.syms.all fun d =>
    (spqrPqEncodeToVec_hints.callees.find? (·.sym == d.sym)).isNone &&
    (spqrPqEncodeToVec_hints.dataRefs.find? (·.sym == d.sym)).isNone &&
    match spqrPqEncodeToVec_hints.syms.find? (·.sym == d.sym) with
    | some d' => decide (d'.target = d.target) && decide (d'.addend = d.addend) | none => false) = true by decide +kernel) d hd
  simp only [Bool.and_eq_true] at h1; unfold pqEncSymAddr
  cases hc : spqrPqEncodeToVec_hints.callees.find? (·.sym == d.sym) with
  | some _ => rw [hc] at h1; exact False.elim (Bool.false_ne_true h1.1.1)
  | none => cases hdr : spqrPqEncodeToVec_hints.dataRefs.find? (·.sym == d.sym) with
    | some _ => rw [hdr] at h1; exact False.elim (Bool.false_ne_true h1.1.2)
    | none => cases hf : spqrPqEncodeToVec_hints.syms.find? (·.sym == d.sym) with
      | none => rw [hf] at h1; exact False.elim (Bool.false_ne_true h1.2)
      | some d' => rw [hf] at h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; dsimp only; rw [h1.2.1, h1.2.2]

private theorem pqEncSymAddr_100 (pl : LinkPlacement) :
    pqEncSymAddr pl 100 = pl.atomAddr pqRatchetEncodeToVecAtom.id := rfl

private theorem pqEncSymAddr_11 (pl : LinkPlacement) :
    pqEncSymAddr pl 11 = pl.atomAddr pqRatchetEncodeToVecJtAtom.id :=
  resolveTarget_atom_zero pl pqRatchetEncodeToVecJtAtom.id

private theorem pqEnc_jumpTablesExt_ok {pl : LinkPlacement} {ctx : SepProp}
    (hro : ctx ⊢ RODataAtomLoaded pqRatchetEncodeToVecJtAtom pl) :
    ∀ d ∈ spqrPqEncodeToVec_hints.jumpTablesExt,
      ctx ⊢ ptsTo (pqEncSymAddr pl d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by
  intro d hd
  have h1 := List.all_eq_true.mp (show (spqrPqEncodeToVec_hints.jumpTablesExt.all fun d =>
    (d.tblSym == 11) && (d.tblAddend == 0) &&
    (d.entries.flatMap AsmCore.leBytes16 == (pqRatchetEncodeToVecJtAtom.bytes.drop 0).take pqRatchetEncodeToVecJtAtom.size)) = true by decide +kernel) d hd
  simp only [Bool.and_eq_true, beq_iff_eq] at h1; rw [h1.1.1, h1.1.2, h1.2, pqEncSymAddr_11 pl]
  exact Entails.trans hro (AtomSep.ObjLink.RODataAtomLoaded.to_ptsTo_slice (off := 0) (len := pqRatchetEncodeToVecJtAtom.size))

private theorem pqEncLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {aSN : Nat}
    (hpl : ProtoEncodePlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded pqRatchetEncodeToVecAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded pqRatchetEncodeToVecJtAtom pl) :
    Arm64ProgLinked onExit ctx pqEncProg (pqEncExt onExit ctx pl aSN) (pqEncStackOf aSN) .sysv where
  extSound := fun _ _ _ _ _ _ hExt hL hS => hExt _ _ hL hS
  fnLower := fun sym mf cc envCtx hF hL hSym hInd hCC hCalls => by
    dsimp only [pqEncProg] at hF
    by_cases h100 : sym = 100
    · subst h100; simp only [beq_self_eq_true, ite_true, Option.some.injEq] at hF; subst hF
      dsimp only [pqEncExt] at hL ⊢
      rw [show spqrPqEncodeToVec_ccTable.lookup 0 = some spqrPqEncodeToVec_cc from rfl] at hL; cases hL
      rw [pqEncSymAddr_100 pl, show pqEncStackOf aSN 100 = pqEncHints.frameSize + max 176 aSN from rfl]
      have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit pqRatchetEncodeToVecAtom pl ctx spqrPqEncodeToVec_ccTable spqrPqEncodeToVec_cc
          pqEncHints pqEncL1 envCtx (max 176 aSN) (fun _ => max 176 aSN) rfl (fun _ hl => hl) pqEnc_no_tls hcode (pqEnc_liveVeneers hpl) pqEnc_atom_ok
          (fun _ _ => Nat.le_refl _)
          (fun desc calleeCc sig spec hmem hcc' hsig' hcall' => by
            have hstk : pqEncStackOf aSN desc.sym = max 176 aSN := by unfold pqEncStackOf; simp [pqEnc_callees_not_100 desc hmem]
            rw [pqEnc_callees_flavor_sysv desc hmem, ← hstk] at hsig'
            have hfn := hCalls desc.sym desc.ccId calleeCc sig spec hcc' hsig' hcall'
            dsimp only [pqEncExt] at hfn; rw [pqEnc_callees_sym_eq pl desc hmem] at hfn
            exact ⟨pqEnc_callees_non_weak pl desc hmem, hfn⟩)
          (fun desc hmem => by rw [hSym]; exact pqEnc_dataRefs_eq pl desc hmem)
          (hTailTop := Or.inr (Or.inl (by decide)))
          (hSyms := fun desc hmem => by rw [hSym]; exact pqEnc_syms_eq pl desc hmem)
          (hJumpTablesExt := fun desc hmem => by rw [hSym]; exact pqEnc_jumpTablesExt_ok hro desc hmem)
      exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines (ctxRef := emp) (hPers := (inferInstance : AtomSep.SepPersistent emp)) (by rfl) (pq_entails_emp ctx)
        (L2.raiseFn_refines_term arm64V4Arch .erased emp (inferInstance : AtomSep.SepPersistent emp) pqEncL1 {} (fun _ _ h => nomatch h) (L2.rawTableConsistent_empty arm64V4Arch))
        hL1
    · simp only [beq_eq_false_iff_ne.mpr h100, Bool.false_eq_true, ite_false] at hF; cases hF

/-! ### Core V5 Block Judgment, `bvClz`/`OvfPred` Bridges, & Typed External Calls -/

private abbrev pqArch (onExit : ProcessOutcome → Prop) (ctx : SepProp) (pl : LinkPlacement)
    (aSN : Nat) : V4Arch SepProp :=
  progArch arm64V4Arch .erased pqEncProg (pqEncExt onExit ctx pl aSN) { tlsBase := 0#64 } (fun o _ => onExit o)

private abbrev PqEncWP {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) (aSN : Nat) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp) (bid : BlockId) (args : List Val) (P : SepProp)
    (tailPost : List Val → SepProp := post) : Prop :=
  P ⊢ wpBlockTerm (pqArch onExit ctx pl aSN) .erased (pqEncExt onExit ctx pl aSN)
    { tlsBase := 0#64 } pqEncL2 ab post tailPost (fun o _ => onExit o) bid args

private theorem pq_raiseFn_markDead_getElem? (bid : BlockId) {b1 b2 : V4Block}
    (hLive : pqIsDeadFast bid = false)
    (h1 : spqrPqEncodeToVec_l1.blocks[bid]? = some b1)
    (h2 : L2.raiseBlock .erased {} b1 = b2) :
    pqEncL2.blocks[bid]? = some b2 := by
  refine L2.raiseFn_blocks_getElem?_eq_of_raiseBlock .erased pqEncL1 {} bid (Or.inl rfl) ?_ h2
  change (LibsignalBinary.Proofs.Common.V5Kit.mapIdxFast
    (LibsignalBinary.Proofs.Common.V5Kit.markDeadBlock deadPqEncV5Blocks) 0
    spqrPqEncodeToVec_l1.blocks)[bid]? = some b1
  rw [LibsignalBinary.Proofs.Common.V5Kit.mapIdxFast_getElem?, Nat.zero_add, h1]
  simp only [Option.map_some, LibsignalBinary.Proofs.Common.V5Kit.markDeadBlock,
    pqIsDeadFast_eq bid, hLive, Bool.false_eq_true, ↓reduceIte]

private meta def pqNatLit? (e : Lean.Expr) : Option Nat :=
  match e.cleanupAnnotations with
  | .lit (.natVal n) => some n
  | .const ``Nat.zero _ => some 0
  | e' =>
    if e'.isAppOfArity ``OfNat.ofNat 3 then
      match (e'.getArg! 1).cleanupAnnotations with
      | .lit (.natVal n) => some n
      | _ => none
    else none

private meta partial def pqValListToList : Lean.Expr → Option (List Lean.Expr)
  | e => match e.consumeMData.getAppFnArgs with
    | (``List.nil, _) => some []
    | (``List.cons, #[_, hd, tl]) => (pqValListToList tl).map (hd :: ·)
    | _ => none

private meta partial def pqNthBlockRaw? (k : Nat) (e : Lean.Expr) : Option Lean.Expr :=
  match e.consumeMData with
  | .letE _ _ v b _ => pqNthBlockRaw? k (b.instantiate1 v)
  | e' =>
    match e'.getAppFnArgs with
    | (``List.cons, #[_, hd, tl]) =>
      if k == 0 then some hd else pqNthBlockRaw? (k - 1) tl
    | _ => none

private meta def pqGetL1BlockRaw? (k : Nat) : Lean.MetaM (Option Lean.Expr) := do
  let some ci := (← Lean.getEnv).find? ``GeneratedLean.VDec.SpqrV5PqEncodeToVecDecomp.spqrPqEncodeToVec_l1 | return none
  let some val := ci.value? | return none
  let (``ProofLib.V4.V4Fn.mk, #[_, _, _, blocksE]) := val.consumeMData.getAppFnArgs | return none
  return pqNthBlockRaw? k blocksE

private meta def pqL2BlockEq? (blkId : Lean.Expr) : Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let bidW ← Lean.Meta.whnf blkId
  let some k := pqNatLit? bidW | return none
  let some b1Raw ← pqGetL1BlockRaw? k | return none
  let kLit := Lean.mkNatLit k
  let lmE := Lean.mkConst ``ProofLib.V4.LeakModel.erased
  let hintsE := Lean.mkConst ``ProofLib.V4.L2.L2Hints.default
  let some (b2, h2) ← Lean.withOptions (fun o => Lean.maxRecDepth.set o (Nat.max (Lean.maxRecDepth.get o) 65536))
    (ProofLib.V4.Tactics.reduceL2BlockProof lmE hintsE b1Raw) | return none
  let b1 := if h2.isAppOfArity ``ProofLib.V4.L2.raiseBlock_eq 7 then h2.getAppArgs[3]! else b1Raw
  let hLive ← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.false)
  let h1 ← Lean.Meta.mkEqRefl (Lean.mkApp2 (Lean.mkConst ``Option.some [0]) (Lean.mkConst ``ProofLib.V4.V4Block) b1)
  let hBlk := Lean.mkAppN (Lean.mkConst ``pq_raiseFn_markDead_getElem?) #[kLit, b1, b2, hLive, h1, h2]
  return some (b2, hBlk)

local macro "orig_pq_prog_enter" : tactic => `(tactic| prog_enter)

local syntax (priority := high) "prog_enter" : tactic

local elab_rules : tactic
  | `(tactic| prog_enter) => do
    let g ← Lean.Elab.Tactic.getMainGoal
    let handled ← g.withContext do
      let ty ← Lean.instantiateMVars (← g.getType)
      let tyW ← Lean.Meta.whnfR ty
      let some (pre, rhs0) :=
        (match tyW.consumeMData.getAppFnArgs with
        | (``AtomSep.Entails, #[p, q]) => some (p, q)
        | (``AtomSep.IPM.IpmLogic.Entails, #[_, _, p, q]) => some (p, q)
        | _ => none)
        | return false
      let rhs ← Lean.Meta.whnfR rhs0
      let (``ProofLib.V4.wpBlockTerm, #[propTy, arch, lm, envCtx, cfg, fnExpr, ab, post, tailPost, onExit, blkId, blkArgs]) :=
        rhs.consumeMData.getAppFnArgs | return false
      if !lm.consumeMData.isConstOf ``ProofLib.V4.LeakModel.erased then return false
      if !(fnExpr.consumeMData.isConstOf ``pqEncL2 ||
          (fnExpr.consumeMData.constName?.map (·.toString.endsWith ".pqEncL2")).getD false) then
        return false
      let some (b2, hBlk) ← pqL2BlockEq? blkId | throwError "pq_prog_enter: missing L2 block for {blkId}"
      let some xs := pqValListToList blkArgs | throwError "pq_prog_enter: non-literal args {blkArgs}"
      let valTy := Lean.mkConst ``ProofLib.V4.Val
      let revArgs := xs.reverse.foldr (fun x acc => Lean.mkApp3 (Lean.mkConst ``List.cons [0]) valTy x acc)
        (Lean.mkApp (Lean.mkConst ``List.nil [0]) valTy)
      let b2W ← Lean.Meta.whnfR b2
      let (``ProofLib.V4.V4Block.mk, #[_, ops2, term2]) := b2W.getAppFnArgs
        | throwError "pq_prog_enter: non-ctor block"
      let listValTy := Lean.mkApp (Lean.mkConst ``List [0]) valTy
      let jumpFn := Lean.mkAppN (Lean.mkConst ``ProofLib.V4.wpBlockTerm)
        #[propTy, arch, lm, envCtx, cfg, fnExpr, ab, post, tailPost, onExit]
      let kLam := Lean.Expr.lam `env' listValTy
        (Lean.mkAppN (Lean.mkConst ``ProofLib.V4.wpTerm)
          #[propTy, arch, lm, envCtx, blkId, jumpFn, post, tailPost, term2, Lean.Expr.bvar 0]) .default
      let nextWp := Lean.mkAppN (Lean.mkConst ``ProofLib.V4.wpOps)
        #[propTy, arch, lm, envCtx, cfg, ab, onExit, ops2, revArgs, kLam]
      let mv ← Lean.Meta.mkFreshExprMVar (Lean.mkApp2 (Lean.mkConst ``AtomSep.Entails) pre nextWp)
      let hRev ← Lean.Meta.mkEqRefl revArgs
      let pf := Lean.mkAppN (Lean.mkConst ``ProofLib.Core.V5.wpBlockTerm_enter_erased_eq)
        #[propTy, arch, envCtx, cfg, fnExpr, ab, post, tailPost, onExit, blkId, blkArgs, revArgs, b2, pre, hBlk, hRev, mv]
      if !(← Lean.Meta.isDefEq (← Lean.Meta.inferType pf) ty) then
        throwError "pq_prog_enter: isDefEq failed"
      g.assign pf
      Lean.Elab.Tactic.replaceMainGoal [mv.mvarId!]
      return true
    if !handled then
      Lean.Elab.Tactic.evalTactic (← `(tactic| orig_pq_prog_enter))

private theorem bvClz_eq_countLeadingZeros (v : BitVec 64) : ProofLib.V4.bvClz v = Arm64.countLeadingZeros v := by
  unfold ProofLib.V4.bvClz Arm64.countLeadingZeros
  have aux : ∀ k, ProofLib.V4.bvClz.go v k = AsmCore.countLeadingZeros.loop v k := fun k => by
    induction k with | zero => rfl | succ k ih => unfold ProofLib.V4.bvClz.go AsmCore.countLeadingZeros.loop; rw [ih]
  exact aux 64

private theorem hw_varint_v5 (n : Nat) :
    (((BitVec.ofNat 64 (ProofLib.V4.bvClz (BitVec.ofNat 64 n ||| 1#64)) ^^^ 63#64) +
      ((BitVec.ofNat 64 (ProofLib.V4.bvClz (BitVec.ofNat 64 n ||| 1#64)) ^^^ 63#64) <<< 3)) + 73#64) >>> 6 =
      BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 n)) := by rw [bvClz_eq_countLeadingZeros]; exact hw_varint_vdec n

private theorem hw_varint_v5_bv (v : BitVec 64) :
    (((BitVec.ofNat 64 (ProofLib.V4.bvClz (v ||| 1#64)) ^^^ 63#64) +
      ((BitVec.ofNat 64 (ProofLib.V4.bvClz (v ||| 1#64)) ^^^ 63#64) <<< 3)) + 73#64) >>> 6 =
      BitVec.ofNat 64 (varintLen v) := by rw [bvClz_eq_countLeadingZeros]; exact hw_varint_vdec_bv v

private theorem hw_varint_v5_wrap (n : Nat) :
    BitVec.ofNat 64 n + (((BitVec.ofNat 64 (ProofLib.V4.bvClz (BitVec.ofNat 64 n ||| 1#64)) ^^^ 63#64) +
      ((BitVec.ofNat 64 (ProofLib.V4.bvClz (BitVec.ofNat 64 n ||| 1#64)) ^^^ 63#64) <<< 3)) + 73#64) >>> 6 + 1#64 =
      BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 n) + n) := by rw [hw_varint_v5, msg_wrap_eq]

private theorem evalOvfPred_addU_ofNat_false {a b : Nat} (h : a + b < 2 ^ 64) :
    ProofLib.V4.evalOvfPred .addU .w64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
  unfold ProofLib.V4.evalOvfPred; dsimp only [W.bits]; rw [decide_eq_false_iff_not]; simp only [BitVec.toNat_ofNat]; omega

private theorem pqEncStackOf_ne100 (aSN : Nat) {sym : SymId} (h : sym ≠ 100 := by decide) :
    pqEncStackOf aSN sym = max 176 aSN := by unfold pqEncStackOf; simp [h]

private theorem pqEncExt_calls_gpr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {aSN : Nat}
    {sym : SymId} {ccId : CallConvId} {nArgs nRets : Nat} {cc : CallConv Arm64Loc}
    {abiSpec : AbiSpec} {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    (hcc : spqrPqEncodeToVec_ccTable.lookup ccId = some cc)
    (hsig : callConvToCallSig? cc (pqEncStackOf aSN sym) .sysv = some (CallSig.c nArgs nRets (pqEncStackOf aSN sym) .sysv))
    (hStack : abiSpec.stackNeed ≤ pqEncStackOf aSN sym)
    (hPre : ∀ rb : MachineRegs, preFn (aapcs64GprVals nArgs rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢ postFn (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb'))
    (hOk : AbiCallOk onExit (pqEncSymAddr pl sym) ctx abiSpec)
    (hA : nArgs ≤ 8 := by decide) (hR : nRets ≤ 8 := by decide) :
    (pqEncExt onExit ctx pl aSN).calls sym ccId (mkV4GprSpec ccId nArgs nRets preFn postFn) := by
  intro cc' sig' hL hS; rw [hcc] at hL; cases hL; rw [hsig] at hS; cases hS
  exact FnSpecAt.ofAbiCallOk hStack hPre hPost hOk hA hR

private theorem pq_sym_eq {pl : LinkPlacement} (s : SymId) (id : AtomId)
    (h : pqEncSymAddr pl s = pl.resolveTarget (.atom id 0) 0 := by rfl) :
    pqEncSymAddr pl s = pl.atomAddr id := by rw [h]; exact resolveTarget_atom_zero pl id

private theorem pq_sym_name_eq {pl : LinkPlacement} (s : SymId) (name : String)
    (h : pqEncSymAddr pl s = pl.resolveTarget (.sym name false) 0 := by rfl) :
    pqEncSymAddr pl s = pl.symAddr name := by rw [h]; exact resolveTarget_sym_zero pl name

section TypedV5Calls
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {aSN : Nat} {ab : AllocaId → BitVec 64} {rest : List Op} {env : List Val} {k : List Val → SepProp} {P R : SepProp}

local syntax "pqWpOps " term:arg term:arg term:arg term:arg term:arg term:arg term:arg term:arg : term
local macro_rules
  | `(pqWpOps $onExit $ctx $pl $aSN $ab $ops $env $k) =>
    `(wpOps (pqArch $onExit $ctx $pl $aSN) .erased (pqEncExt $onExit $ctx $pl $aSN) { tlsBase := 0#64 } $ab (fun o _ => $onExit o) $ops $env $k)

private theorem pq_call_encLen {sym : SymId} {a0 : VarId} {Own : SepProp} {ptr : BitVec 64} {encLen stk : Nat}
    (hOk : AbiCallOk onExit (pqEncSymAddr pl sym) ctx (prostEncodedLenSpec ptr Own encLen stk))
    (hArg : envGet env a0 = .int .w64 ptr) (hLen : encLen < 2 ^ 63)
    (hPre : P ⊢ Own ∗ R := by sep_frame; exact Entails.rfl)
    (hCont : (Own ∗ R) ⊢ pqWpOps onExit ctx pl aSN ab rest (.int .w64 (BitVec.ofNat 64 encLen) :: env) k)
    (hNone : pqEncProg.fns sym = none := by rfl) (hNe100 : sym ≠ 100 := by decide) (hStk : stk ≤ max 176 aSN := by omega) :
    P ⊢ pqWpOps onExit ctx pl aSN ab (.call sym 1 [a0] :: rest) env k := by
  refine wpProgOps_call_ext_gpr1 (P := pqEncProg) (ext := pqEncExt onExit ctx pl aSN) (xs := [ptr]) (F := R)
    (preFn := fun xs => ⌜xs = [ptr] ∧ encLen < 2 ^ 63⌝ ∗ Own) (postFn := fun _ rs => ⌜rs = [BitVec.ofNat 64 encLen]⌝ ∗ Own)
    hNone ?_ (by dsimp only [envGetList, List.map]; rw [hArg]) rfl
    (Entails.trans hPre (sepConj_mono_left R (pure_sepConj_intro_left ⟨rfl, hLen⟩ Entails.rfl)))
    (fun r0 => Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hr => by simp only [List.cons.injEq, and_true] at hr; subst hr; exact hCont))
  exact pqEncExt_calls_gpr (nArgs := 1) (nRets := 1) (cc := (spqrPqEncodeToVec_ccTable.lookup 1).get!) rfl rfl (by rw [pqEncStackOf_ne100 aSN hNe100]; exact hStk)
    (fun rb => pure_sepConj_elim_left fun ⟨hx, hl⟩ => by dsimp only [aapcs64GprVals, prostEncodedLenSpec] at hx ⊢; simp only [List.cons.injEq, and_true] at hx; exact pure_sepConj_intro_left ⟨hx, hl⟩ Entails.rfl)
    (fun _ _ => pure_sepConj_elim_left fun hr => by dsimp only [aapcs64GprVals]; exact pure_sepConj_intro_left (by simp [hr]) Entails.rfl) hOk

private theorem pq_call_varint {m : MallocngIface onExit pl} {dq : Dfrac} {pa sa : Nat}
    (d : PqEncDeps m ctx dq pa sa aSN) {a0 a1 : VarId} (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hArgs : envGetList env [a0, a1] = [.int .w64 val, .int .w64 vecPtr]) (hFit : bs.length + (encodeVarint val).length ≤ cap)
    (hPre : P ⊢ SpqrByteVecCapOwn vecPtr bufPtr cap bs ∗ R := by sep_frame; exact Entails.rfl)
    (hCont : ∀ r0 : BitVec 64, (SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeVarint val) ∗ R) ⊢ pqWpOps onExit ctx pl aSN ab rest (.int .w64 r0 :: env) k) :
    P ⊢ pqWpOps onExit ctx pl aSN ab (.call 6 4 [a0, a1] :: rest) env k := by
  have hOk : AbiCallOk onExit (pqEncSymAddr pl 6) ctx (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs) := by
    rw [pq_sym_eq 6 ProtoVarintBase.encodeVarintAtom.id]
    exact prost_encode_varint_cap_atom_ok val vecPtr bufPtr cap bs (Entails.trans d.hctx (by unfold ProtoEncodeCodeCtx ProtoVarintBase.ProtoVarintCodeCtx; sep_cancel))
  refine wpProgOps_call_ext_gpr1 (P := pqEncProg) (ext := pqEncExt onExit ctx pl aSN) (xs := [val, vecPtr]) (F := R)
    (preFn := fun xs => ⌜xs = [val, vecPtr] ∧ bs.length + (encodeVarint val).length ≤ cap⌝ ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs)
    (postFn := fun _ _ => SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeVarint val))
    rfl ?_ hArgs rfl (Entails.trans hPre (sepConj_mono_left R (pure_sepConj_intro_left ⟨rfl, hFit⟩ Entails.rfl))) hCont
  exact pqEncExt_calls_gpr (nArgs := 2) (nRets := 1) (cc := (spqrPqEncodeToVec_ccTable.lookup 4).get!) rfl rfl (by dsimp only [prostEncodeVarintCapSpec]; rw [pqEncStackOf_ne100]; omega)
    (fun rb => pure_sepConj_elim_left fun ⟨hx, hf⟩ => by dsimp only [aapcs64GprVals, prostEncodeVarintCapSpec] at hx ⊢; simp only [List.cons.injEq, and_true] at hx; exact pure_sepConj_intro_left ⟨hx.1, hx.2, hf⟩ Entails.rfl)
    (fun _ _ => Entails.rfl) hOk

private theorem pq_call_memcpy {m : MallocngIface onExit pl} {dq : Dfrac} {pa sa : Nat}
    (d : PqEncDeps m ctx dq pa sa aSN) {a0 a1 a2 : VarId} {dst src n : BitVec 64} (srcBs : List (BitVec 8))
    (hArgs : envGetList env [a0, a1, a2] = [.int .w64 dst, .int .w64 src, .int .w64 n])
    (hPure : srcBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64)
    (hPre : P ⊢ ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs ∗ R := by sep_frame; exact Entails.rfl)
    (hCont : ∀ r0 : BitVec 64, (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ R) ⊢ pqWpOps onExit ctx pl aSN ab rest (.int .w64 r0 :: env) k) :
    P ⊢ pqWpOps onExit ctx pl aSN ab (.call 7 6 [a0, a1, a2] :: rest) env k := by
  have hOk : AbiCallOk onExit (pqEncSymAddr pl 7) ctx (memcpyUninitSpec dq srcBs) := by rw [pq_sym_name_eq 7 "memcpy"]; exact memcpy_uninit_in_ctx dq srcBs d.hsym_memcpy d.hmemcpy
  refine wpProgOps_call_ext_gpr1 (P := pqEncProg) (ext := pqEncExt onExit ctx pl aSN) (xs := [dst, src, n]) (F := R)
    (preFn := fun xs => ⌜xs = [dst, src, n] ∧ srcBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs)
    (postFn := fun xs _ => match xs with | [dst', src', _] => ptsTo dst' .full srcBs ∗ ptsTo src' dq srcBs | _ => ⌜False⌝)
    rfl ?_ hArgs rfl (Entails.trans hPre (Entails.trans (by sep_perm) (sepConj_mono_left R (pure_sepConj_intro_left ⟨rfl, hPure⟩ Entails.rfl))))
    (fun r0 => Entails.trans (by dsimp only; sep_perm) (hCont r0))
  exact pqEncExt_calls_gpr (nArgs := 3) (nRets := 1) (cc := (spqrPqEncodeToVec_ccTable.lookup 6).get!) rfl rfl (by dsimp only [memcpyUninitSpec]; rw [pqEncStackOf_ne100]; omega)
    (fun rb => pure_sepConj_elim_left fun ⟨hx, hl, hd, hs⟩ => by dsimp only [aapcs64GprVals, memcpyUninitSpec] at hx ⊢; simp only [List.cons.injEq, and_true] at hx; rw [hx.1, hx.2.1, hx.2.2]; exact pure_sepConj_intro_left ⟨hl, hd, hs⟩ Entails.rfl)
    (fun rb _ => by dsimp only [aapcs64GprVals, memcpyUninitSpec]; exact Entails.trans (by sep_perm : _ ⊢ (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs) ∗ _) (sepConj_elim_left _ _)) hOk

private theorem pq_call_msgFixed {sym : SymId} {a0 a1 : VarId} {Own : SepProp}
    {msgPtr vecPtr bufPtr : BitVec 64} {outBs : List (BitVec 8)} {cap : Nat} {bs : List (BitVec 8)} {stk : Nat}
    (hOk : AbiCallOk onExit (pqEncSymAddr pl sym) ctx (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr Own outBs cap bs stk))
    (hArgs : envGetList env [a0, a1] = [.int .w64 msgPtr, .int .w64 vecPtr]) (hFit : bs.length + outBs.length ≤ cap)
    (hPre : P ⊢ Own ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs ∗ R := by sep_frame; exact Entails.rfl)
    (hCont : ∀ r0 : BitVec 64, (Own ∗ SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ outBs) ∗ R) ⊢ pqWpOps onExit ctx pl aSN ab rest (.int .w64 r0 :: env) k)
    (hNone : pqEncProg.fns sym = none := by rfl) (hNe100 : sym ≠ 100 := by decide) (hStk : stk ≤ max 176 aSN := by omega) :
    P ⊢ pqWpOps onExit ctx pl aSN ab (.call sym 4 [a0, a1] :: rest) env k := by
  refine wpProgOps_call_ext_gpr1 (P := pqEncProg) (ext := pqEncExt onExit ctx pl aSN) (xs := [msgPtr, vecPtr]) (F := R)
    (preFn := fun xs => ⌜xs = [msgPtr, vecPtr] ∧ bs.length + outBs.length ≤ cap⌝ ∗ Own ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs)
    (postFn := fun _ _ => Own ∗ SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ outBs))
    hNone ?_ hArgs rfl (Entails.trans hPre (Entails.trans (by sep_perm) (sepConj_mono_left R (pure_sepConj_intro_left ⟨rfl, hFit⟩ Entails.rfl))))
    (fun r0 => Entails.trans (by sep_perm) (hCont r0))
  exact pqEncExt_calls_gpr (nArgs := 2) (nRets := 1) (cc := (spqrPqEncodeToVec_ccTable.lookup 4).get!) rfl rfl (by rw [pqEncStackOf_ne100 aSN hNe100]; exact hStk)
    (fun rb => pure_sepConj_elim_left fun ⟨hx, hf⟩ => by dsimp only [aapcs64GprVals, prostMsgEncodeFixedTagCapSpec] at hx ⊢; simp only [List.cons.injEq, and_true] at hx; exact pure_sepConj_intro_left ⟨hx.1, hx.2, hf⟩ Entails.rfl)
    (fun _ _ => Entails.rfl) hOk

private theorem pq_call_msgDyn0 {sym : SymId} {a0 a1 a2 : VarId} {Own : SepProp}
    {tag : BitVec 32} {tag64 msgPtr vecPtr bufPtr : BitVec 64} {outBs : List (BitVec 8)} {cap : Nat} {bs : List (BitVec 8)} {stk : Nat}
    (hOk : AbiCallOk onExit (pqEncSymAddr pl sym) ctx (prostMsgEncodeDynTagCapSpec tag msgPtr vecPtr bufPtr Own outBs cap bs stk))
    (hArgs : envGetList env [a0, a1, a2] = [.int .w64 tag64, .int .w64 msgPtr, .int .w64 vecPtr])
    (hPure : tag64.truncate 32 = tag ∧ 1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧ bs.length + outBs.length ≤ cap)
    (hPre : P ⊢ Own ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs ∗ R := by sep_frame; exact Entails.rfl)
    (hCont : (Own ∗ SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ outBs) ∗ R) ⊢ pqWpOps onExit ctx pl aSN ab rest env k)
    (hNone : pqEncProg.fns sym = none := by rfl) (hNe100 : sym ≠ 100 := by decide) (hStk : stk ≤ max 176 aSN := by omega) :
    P ⊢ pqWpOps onExit ctx pl aSN ab (.call sym 8 [a0, a1, a2] :: rest) env k := by
  refine wpProgOps_call_ext_gpr0 (P := pqEncProg) (ext := pqEncExt onExit ctx pl aSN) (xs := [tag64, msgPtr, vecPtr]) (F := R)
    (preFn := fun xs => ⌜xs = [tag64, msgPtr, vecPtr] ∧ tag64.truncate 32 = tag ∧ 1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧ bs.length + outBs.length ≤ cap⌝ ∗ Own ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs)
    (postFn := fun _ _ => Own ∗ SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ outBs))
    hNone ?_ hArgs rfl (Entails.trans hPre (Entails.trans (by sep_perm) (sepConj_mono_left R (pure_sepConj_intro_left ⟨rfl, hPure⟩ Entails.rfl)))) (Entails.trans (by sep_perm) hCont)
  exact pqEncExt_calls_gpr (nArgs := 3) (nRets := 0) (cc := (spqrPqEncodeToVec_ccTable.lookup 8).get!) rfl rfl (by rw [pqEncStackOf_ne100 aSN hNe100]; exact hStk)
    (fun rb => pure_sepConj_elim_left fun ⟨hx, ht, hlo, hhi, hf⟩ => by dsimp only [aapcs64GprVals, prostMsgEncodeDynTagCapSpec] at hx ⊢; simp only [List.cons.injEq, and_true] at hx; rw [← hx.1] at ht; exact pure_sepConj_intro_left ⟨ht, hx.2.1, hx.2.2, hlo, hhi, hf⟩ Entails.rfl)
    (fun _ _ => Entails.rfl) hOk

private theorem pq_call_msgDyn1 {sym : SymId} {a0 a1 a2 : VarId} {Own : SepProp}
    {tag : BitVec 32} {tag64 msgPtr vecPtr bufPtr : BitVec 64} {outBs : List (BitVec 8)} {cap : Nat} {bs : List (BitVec 8)} {stk : Nat}
    (hOk : AbiCallOk onExit (pqEncSymAddr pl sym) ctx (prostMsgEncodeDynTagCapSpec tag msgPtr vecPtr bufPtr Own outBs cap bs stk))
    (hArgs : envGetList env [a0, a1, a2] = [.int .w64 tag64, .int .w64 msgPtr, .int .w64 vecPtr])
    (hPure : tag64.truncate 32 = tag ∧ 1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧ bs.length + outBs.length ≤ cap)
    (hPre : P ⊢ Own ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs ∗ R := by sep_frame; exact Entails.rfl)
    (hCont : ∀ r0 : BitVec 64, (Own ∗ SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ outBs) ∗ R) ⊢ pqWpOps onExit ctx pl aSN ab rest (.int .w64 r0 :: env) k)
    (hNone : pqEncProg.fns sym = none := by rfl) (hNe100 : sym ≠ 100 := by decide) (hStk : stk ≤ max 176 aSN := by omega) :
    P ⊢ pqWpOps onExit ctx pl aSN ab (.call sym 6 [a0, a1, a2] :: rest) env k := by
  refine wpProgOps_call_ext_gpr1 (P := pqEncProg) (ext := pqEncExt onExit ctx pl aSN) (xs := [tag64, msgPtr, vecPtr]) (F := R)
    (preFn := fun xs => ⌜xs = [tag64, msgPtr, vecPtr] ∧ tag64.truncate 32 = tag ∧ 1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧ bs.length + outBs.length ≤ cap⌝ ∗ Own ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs)
    (postFn := fun _ _ => Own ∗ SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ outBs))
    hNone ?_ hArgs rfl (Entails.trans hPre (Entails.trans (by sep_perm) (sepConj_mono_left R (pure_sepConj_intro_left ⟨rfl, hPure⟩ Entails.rfl)))) (fun r0 => Entails.trans (by sep_perm) (hCont r0))
  exact pqEncExt_calls_gpr (nArgs := 3) (nRets := 1) (cc := (spqrPqEncodeToVec_ccTable.lookup 6).get!) rfl rfl (by rw [pqEncStackOf_ne100 aSN hNe100]; exact hStk)
    (fun rb => pure_sepConj_elim_left fun ⟨hx, ht, hlo, hhi, hf⟩ => by dsimp only [aapcs64GprVals, prostMsgEncodeDynTagCapSpec] at hx ⊢; simp only [List.cons.injEq, and_true] at hx; rw [← hx.1] at ht; exact pure_sepConj_intro_left ⟨ht, hx.2.1, hx.2.2, hlo, hhi, hf⟩ Entails.rfl)
    (fun _ _ => Entails.rfl) hOk

private theorem pq_call_chainParams {m : MallocngIface onExit pl} {dq : Dfrac} {pa sa : Nat}
    (d : PqEncDeps m ctx dq pa sa aSN) {a0 a1 a2 a3 : VarId}
    (tag : BitVec 32) (p : ChainParamsPB) (tag64 mj64 mo64 vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hArgs : envGetList env [a0, a1, a2, a3] = [.int .w64 tag64, .int .w64 mj64, .int .w64 mo64, .int .w64 vecPtr])
    (hPure : tag64.truncate 32 = tag ∧ mj64.truncate 32 = p.maxJump ∧ mo64.truncate 32 = p.maxOooKeys ∧ 1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧ bs.length + (encodeMessage ChainParamsPB.encodeRaw tag p).length ≤ cap)
    (hPre : P ⊢ SpqrByteVecCapOwn vecPtr bufPtr cap bs ∗ R := by sep_frame; exact Entails.rfl)
    (hCont : ∀ r0 : BitVec 64, (SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage ChainParamsPB.encodeRaw tag p) ∗ R) ⊢ pqWpOps onExit ctx pl aSN ab rest (.int .w64 r0 :: env) k) :
    P ⊢ pqWpOps onExit ctx pl aSN ab (.call 8 7 [a0, a1, a2, a3] :: rest) env k := by
  have hOk : AbiCallOk onExit (pqEncSymAddr pl 8) ctx (prostMsgEncodeChainParamsCapSpec tag p vecPtr bufPtr cap bs) := by
    rw [pq_sym_eq 8 ProtoVarintBase.msgEncChainParamsAtom.id]; exact prost_msg_encode_chain_params_ok tag p vecPtr bufPtr cap bs d.hpl d.hctx
  refine wpProgOps_call_ext_gpr1 (P := pqEncProg) (ext := pqEncExt onExit ctx pl aSN) (xs := [tag64, mj64, mo64, vecPtr]) (F := R)
    (preFn := fun xs => ⌜xs = [tag64, mj64, mo64, vecPtr] ∧ tag64.truncate 32 = tag ∧ mj64.truncate 32 = p.maxJump ∧ mo64.truncate 32 = p.maxOooKeys ∧ 1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧ bs.length + (encodeMessage ChainParamsPB.encodeRaw tag p).length ≤ cap⌝ ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs)
    (postFn := fun _ _ => SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage ChainParamsPB.encodeRaw tag p))
    rfl ?_ hArgs rfl (Entails.trans hPre (sepConj_mono_left R (pure_sepConj_intro_left ⟨rfl, hPure⟩ Entails.rfl))) hCont
  exact pqEncExt_calls_gpr (nArgs := 4) (nRets := 1) (cc := (spqrPqEncodeToVec_ccTable.lookup 7).get!) rfl rfl (by dsimp only [prostMsgEncodeChainParamsCapSpec]; rw [pqEncStackOf_ne100]; omega)
    (fun rb => pure_sepConj_elim_left fun ⟨hx, ht, hmj, hmo, hlo, hhi, hf⟩ => by dsimp only [aapcs64GprVals, prostMsgEncodeChainParamsCapSpec] at hx ⊢; simp only [List.cons.injEq, and_true] at hx; rw [← hx.1] at ht; rw [← hx.2.1] at hmj; rw [← hx.2.2.1] at hmo; exact pure_sepConj_intro_left ⟨ht, hmj, hmo, hx.2.2.2, hlo, hhi, hf⟩ Entails.rfl)
    (fun _ _ => Entails.rfl) hOk

private theorem pq_call_shim {m : MallocngIface onExit pl} {dq : Dfrac} {pa sa : Nat}
    (d : PqEncDeps m ctx dq pa sa aSN) (hCont : P ⊢ pqWpOps onExit ctx pl aSN ab rest env k) :
    P ⊢ pqWpOps onExit ctx pl aSN ab (.call 3 3 [] :: rest) env k := by
  have hOk : AbiCallOk onExit (pqEncSymAddr pl 3) ctx rustNoAllocShimSpec := by rw [pq_sym_name_eq 3 rustNoAllocShimSym]; exact d.hshim
  refine wpProgOps_call_ext_gpr0 (P := pqEncProg) (ext := pqEncExt onExit ctx pl aSN) (xs := []) (F := P) (preFn := fun _ => emp) (postFn := fun _ _ => emp)
    rfl ?_ rfl rfl (Entails.of_eq (AtomSep.emp_sepConj P).symm) (Entails.trans (Entails.of_eq (AtomSep.emp_sepConj P)) hCont)
  exact pqEncExt_calls_gpr (nArgs := 0) (nRets := 0) (cc := (spqrPqEncodeToVec_ccTable.lookup 3).get!) rfl rfl
    (by dsimp only [rustNoAllocShimSpec]; rw [pqEncStackOf_ne100]; omega) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hOk

private theorem pq_call_alloc {m : MallocngIface onExit pl} {dq : Dfrac} {pa sa : Nat}
    (d : PqEncDeps m ctx dq pa sa aSN) {a0 a1 : VarId} {req align : BitVec 64}
    (hArgs : envGetList env [a0, a1] = [.int .w64 req, .int .w64 align])
    (hPure : 1 ≤ req.toNat ∧ req.toNat ≤ MAX_MALLOC_REQ ∧ align.toNat ≤ 16 ∧ align.toNat ≤ req.toNat ∧ mallocPhysCost req.toNat ≤ pa ∧ mallocSlotsCost req.toNat ≤ sa)
    (hPre : P ⊢ m.Heap pa sa ∗ R := by sep_frame; exact Entails.rfl)
    (hCont : ∀ r0 : BitVec 64, (⌜r0 ≠ 0#64 ∧ r0.toNat % 16 = 0 ∧ r0.toNat + req.toNat ≤ USER_VA_LIMIT ∧ r0.toNat + req.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit r0 req.toNat ∗ m.Block r0 req.toNat ∗ m.Heap (pa - mallocPhysCost req.toNat) (sa - mallocSlotsCost req.toNat) ∗ R) ⊢ pqWpOps onExit ctx pl aSN ab rest (.int .w64 r0 :: env) k) :
    P ⊢ pqWpOps onExit ctx pl aSN ab (.call 4 4 [a0, a1] :: rest) env k := by
  have hOk : AbiCallOk onExit (pqEncSymAddr pl 4) ctx (rdlAllocSpec m.Heap m.Block pa sa aSN) := by rw [pq_sym_name_eq 4 rustAllocSym]; exact d.halloc
  refine wpProgOps_call_ext_gpr1 (P := pqEncProg) (ext := pqEncExt onExit ctx pl aSN) (xs := [req, align]) (F := R)
    (preFn := fun xs => ⌜xs = [req, align] ∧ 1 ≤ req.toNat ∧ req.toNat ≤ MAX_MALLOC_REQ ∧ align.toNat ≤ 16 ∧ align.toNat ≤ req.toNat ∧ mallocPhysCost req.toNat ≤ pa ∧ mallocSlotsCost req.toNat ≤ sa⌝ ∗ m.Heap pa sa)
    (postFn := fun xs rs => match xs, rs with | [req', _], [r0] => ⌜r0 ≠ 0#64 ∧ r0.toNat % 16 = 0 ∧ r0.toNat + req'.toNat ≤ USER_VA_LIMIT ∧ r0.toNat + req'.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit r0 req'.toNat ∗ m.Block r0 req'.toNat ∗ m.Heap (pa - mallocPhysCost req'.toNat) (sa - mallocSlotsCost req'.toNat) | _, _ => ⌜False⌝)
    rfl ?_ hArgs rfl (Entails.trans hPre (sepConj_mono_left R (pure_sepConj_intro_left ⟨rfl, hPure⟩ Entails.rfl))) (fun r0 => by dsimp only; exact Entails.trans (by sep_perm) (hCont r0))
  exact pqEncExt_calls_gpr (nArgs := 2) (nRets := 1) (cc := (spqrPqEncodeToVec_ccTable.lookup 4).get!) rfl rfl (by dsimp only [rdlAllocSpec]; rw [pqEncStackOf_ne100]; omega)
    (fun rb => pure_sepConj_elim_left fun ⟨hx, h1, h2, h3, h4, h5, h6⟩ => by dsimp only [aapcs64GprVals, rdlAllocSpec] at hx ⊢; simp only [List.cons.injEq, and_true] at hx; rw [hx.1, hx.2]; exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6⟩ Entails.rfl)
    (fun _ _ => by dsimp only [aapcs64GprVals, rdlAllocSpec]; exact Entails.rfl) hOk

end TypedV5Calls

/-! ### Callee `AbiCallOk` Getters on `PqEncDeps` (V5 `SymId` Map) -/

section CalleeGetters
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
  {dq : Dfrac} {pa sa aSN : Nat} (d : PqEncDeps m ctx dq pa sa aSN)
include d

private theorem pqOk_polyDec (tag : BitVec 32) (mp vp bp : BitVec 64) (pb : PolynomialDecoder) (cap : Nat) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pqEncSymAddr pl 20) ctx (prostMsgEncodeDynTagCapSpec tag mp vp bp (PolynomialDecoderPBOwn m.Block mp dq pb) (encodeMessage PolynomialDecoder.encodeRaw tag pb) cap bs 176) :=
  (pq_sym_eq 20 ProtoVarintBase.msgEncPolyDecoderAtom.id).symm ▸ prost_msg_encode_poly_decoder_ok m.Block tag mp vp bp dq pb cap bs d.hpl d.hsym_memcpy d.hctx d.hmemcpy
private theorem pqOk_epochDir (tag : BitVec 32) (mp vp bp : BitVec 64) (ed : EpochDirectionPB) (cap : Nat) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pqEncSymAddr pl 10) ctx (prostMsgEncodeDynTagCapSpec tag mp vp bp (EpochDirectionPBOwn m.Block mp dq ed) (encodeMessage EpochDirectionPB.encodeRaw tag ed) cap bs 112) :=
  (pq_sym_eq 10 ProtoVarintBase.msgEncEpochDirectionAtom.id).symm ▸ prost_msg_encode_epoch_direction_ok m.Block tag mp vp bp dq ed cap bs d.hpl d.hsym_memcpy d.hctx d.hmemcpy
private theorem pqOk_auth (mp vp bp : BitVec 64) (v : ProtoAuthenticator) (cap : Nat) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pqEncSymAddr pl 16) ctx (prostMsgEncodeFixedTagCapSpec mp vp bp (ProtoAuthenticatorOwn m.Block mp dq v) (encodeMessage ProtoAuthenticator.encodeRaw 2#32 v) cap bs 112) :=
  (pq_sym_eq 16 ProtoVarintBase.msgEncAuthenticatorAtom.id).symm ▸ prost_msg_encode_authenticator_ok m.Block mp vp bp dq v cap bs d.hpl d.hsym_memcpy d.hctx d.hmemcpy
private theorem pqOk_polyEnc (mp vp bp : BitVec 64) (v : PolynomialEncoder) (cap : Nat) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pqEncSymAddr pl 17) ctx (prostMsgEncodeFixedTagCapSpec mp vp bp (PolynomialEncoderPBOwn m.Block mp dq v) (encodeMessage PolynomialEncoder.encodeRaw 2#32 v) cap bs 176) :=
  (pq_sym_eq 17 ProtoVarintBase.msgEncPolyEncoderAtom.id).symm ▸ prost_msg_encode_poly_encoder_ok m.Block mp vp bp dq v cap bs d.hpl d.hsym_memcpy d.hctx d.hmemcpy
private theorem pqOk_ucEkCt1 (mp vp bp : BitVec 64) (v : V1State.Unchunked.EkSentCt1Received) (cap : Nat) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pqEncSymAddr pl 31) ctx (prostMsgEncodeFixedTagCapSpec mp vp bp (UnchunkedEkSentCt1ReceivedPBOwn m.Block mp dq v) (encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v) cap bs 176) :=
  (pq_sym_eq 31 ProtoVarintBase.msgEncUcEkSentCt1RecvAtom.id).symm ▸ prost_msg_encode_uc_ek_sent_ct1_recv_ok m.Block mp vp bp dq v cap bs d.hpl d.hsym_memcpy d.hctx d.hmemcpy
private theorem pqOk_ucCt1Sent (mp vp bp : BitVec 64) (v : V1State.Unchunked.Ct1Sent) (cap : Nat) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pqEncSymAddr pl 19) ctx (prostMsgEncodeFixedTagCapSpec mp vp bp (UnchunkedCt1SentPBOwn m.Block mp dq v) (encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v) cap bs 176) :=
  (pq_sym_eq 19 ProtoVarintBase.msgEncUcCt1SentAtom.id).symm ▸ prost_msg_encode_uc_ct1_sent_ok m.Block mp vp bp dq v cap bs d.hpl d.hsym_memcpy d.hctx d.hmemcpy
private theorem pqOk_encLen_chain (p : BitVec 64) (v : ChainPB) :
    AbiCallOk onExit (pqEncSymAddr pl 0) ctx (prostEncodedLenSpec p (ChainPBOwn m.Block p dq v) (ChainPB.encodedLen v) 96) :=
  (pq_sym_eq 0 ProtoVarintBase.encLenChainAtom.id).symm ▸ enc_len_chain_ok m.Block p dq v d.hpl (ctx_encoded_len_of_encode d.hctx)
private theorem pqOk_encLen_v1 (p : BitVec 64) (v : V1State) :
    AbiCallOk onExit (pqEncSymAddr pl 1) ctx (prostEncodedLenSpec p (V1StatePBOwn m.Block p dq v) (V1State.encodedLen v) 80) :=
  (pq_sym_eq 1 ProtoVarintBase.encLenV1StateAtom.id).symm ▸ enc_len_v1_state_ok m.Block p dq v d.hpl (ctx_encoded_len_of_encode d.hctx)
private theorem pqOk_encLen_epoch (p : BitVec 64) (v : ChainEpochPB) :
    AbiCallOk onExit (pqEncSymAddr pl 9) ctx (prostEncodedLenSpec p (ChainEpochPBOwn m.Block p dq v) (ChainEpochPB.encodedLen v) 16) :=
  (pq_sym_eq 9 ProtoVarintBase.encLenEpochAtom.id).symm ▸ enc_len_epoch_ok m.Block p dq v (ctx_encoded_len_of_encode d.hctx)
private theorem pqOk_encLen_ucEkCt1 (p : BitVec 64) (v : V1State.Unchunked.EkSentCt1Received) :
    AbiCallOk onExit (pqEncSymAddr pl 12) ctx (prostEncodedLenSpec p (UnchunkedEkSentCt1ReceivedPBOwn m.Block p dq v) (V1State.Unchunked.EkSentCt1Received.encodedLen v) 16) :=
  (pq_sym_eq 12 ProtoVarintBase.encLenUcEkSentCt1RecvAtom.id).symm ▸ enc_len_uc_ek_sent_ct1_recv_ok m.Block p dq v (ctx_encoded_len_of_encode d.hctx)
private theorem pqOk_encLen_ucCt1Sent (p : BitVec 64) (v : V1State.Unchunked.Ct1Sent) :
    AbiCallOk onExit (pqEncSymAddr pl 13) ctx (prostEncodedLenSpec p (UnchunkedCt1SentPBOwn m.Block p dq v) (V1State.Unchunked.Ct1Sent.encodedLen v) 16) :=
  (pq_sym_eq 13 ProtoVarintBase.encLenUcCt1SentAtom.id).symm ▸ enc_len_uc_ct1_sent_ok m.Block p dq v (ctx_encoded_len_of_encode d.hctx)
private theorem pqOk_encLen_chHdrSent (p : BitVec 64) (v : V1State.Chunked.HeaderSent) :
    AbiCallOk onExit (pqEncSymAddr pl 14) ctx (prostEncodedLenSpec p (ChunkedHeaderSentPBOwn m.Block p dq v) (V1State.Chunked.HeaderSent.encodedLen v) 48) :=
  (pq_sym_eq 14 ProtoVarintBase.encLenChHeaderSentAtom.id).symm ▸ enc_len_ch_header_sent_ok m.Block p dq v d.hpl (ctx_encoded_len_of_encode d.hctx)
private theorem pqOk_encLen_ucEkSent (p : BitVec 64) (v : V1State.Unchunked.EkSent) :
    AbiCallOk onExit (pqEncSymAddr pl 15) ctx (prostEncodedLenSpec p (UnchunkedEkSentPBOwn m.Block p dq v) (V1State.Unchunked.EkSent.encodedLen v) 16) :=
  (pq_sym_eq 15 ProtoVarintBase.encLenUcEkSentAtom.id).symm ▸ enc_len_uc_ek_sent_ok m.Block p dq v (ctx_encoded_len_of_encode d.hctx)
private theorem pqOk_encLen_chCt1Samp (p : BitVec 64) (v : V1State.Chunked.Ct1Sampled) :
    AbiCallOk onExit (pqEncSymAddr pl 18) ctx (prostEncodedLenSpec p (ChunkedCt1SampledPBOwn m.Block p dq v) (V1State.Chunked.Ct1Sampled.encodedLen v) 48) :=
  (pq_sym_eq 18 ProtoVarintBase.encLenChCt1SampledAtom.id).symm ▸ enc_len_ch_ct1_sampled_ok m.Block p dq v d.hpl (ctx_encoded_len_of_encode d.hctx)
private theorem pqOk_encLen_ucHdrSent (p : BitVec 64) (v : V1State.Unchunked.HeaderSent) :
    AbiCallOk onExit (pqEncSymAddr pl 21) ctx (prostEncodedLenSpec p (UnchunkedHeaderSentPBOwn m.Block p dq v) (V1State.Unchunked.HeaderSent.encodedLen v) 16) :=
  (pq_sym_eq 21 ProtoVarintBase.encLenUcHeaderSentAtom.id).symm ▸ enc_len_uc_header_sent_ok m.Block p dq v (ctx_encoded_len_of_encode d.hctx)
private theorem pqOk_encLen_ucHdrRecv (p : BitVec 64) (v : V1State.Unchunked.HeaderReceived) :
    AbiCallOk onExit (pqEncSymAddr pl 22) ctx (prostEncodedLenSpec p (UnchunkedHeaderReceivedPBOwn m.Block p dq v) (V1State.Unchunked.HeaderReceived.encodedLen v) 16) :=
  (pq_sym_eq 22 ProtoVarintBase.encLenUcHeaderRecvAtom.id).symm ▸ enc_len_uc_header_recv_ok m.Block p dq v (ctx_encoded_len_of_encode d.hctx)
private theorem pqOk_encLen_ucCt1Ek (p : BitVec 64) (v : V1State.Unchunked.Ct1SentEkReceived) :
    AbiCallOk onExit (pqEncSymAddr pl 23) ctx (prostEncodedLenSpec p (UnchunkedCt1SentEkReceivedPBOwn m.Block p dq v) (V1State.Unchunked.Ct1SentEkReceived.encodedLen v) 16) :=
  (pq_sym_eq 23 ProtoVarintBase.encLenUcCt1SentEkRecvAtom.id).symm ▸ enc_len_uc_ct1_sent_ek_recv_ok m.Block p dq v (ctx_encoded_len_of_encode d.hctx)
private theorem pqOk_encLen_ucKeysUnsamp (p : BitVec 64) (v : V1State.Unchunked.KeysUnsampled) :
    AbiCallOk onExit (pqEncSymAddr pl 24) ctx (prostEncodedLenSpec p (UnchunkedKeysUnsampledPBOwn m.Block p dq v) (V1State.Unchunked.KeysUnsampled.encodedLen v) 16) :=
  (pq_sym_eq 24 ProtoVarintBase.encLenUcKeysUnsampledAtom.id).symm ▸ enc_len_uc_keys_unsampled_ok m.Block p dq v (ctx_encoded_len_of_encode d.hctx)
private theorem pqOk_encLen_ucNoHdrRecv (p : BitVec 64) (v : V1State.Unchunked.NoHeaderReceived) :
    AbiCallOk onExit (pqEncSymAddr pl 25) ctx (prostEncodedLenSpec p (UnchunkedNoHeaderReceivedPBOwn m.Block p dq v) (V1State.Unchunked.NoHeaderReceived.encodedLen v) 16) :=
  (pq_sym_eq 25 ProtoVarintBase.encLenUcNoHeaderRecvAtom.id).symm ▸ enc_len_uc_no_header_recv_ok m.Block p dq v (ctx_encoded_len_of_encode d.hctx)
private theorem pqOk_encLen_polyDec (p : BitVec 64) (v : PolynomialDecoder) :
    AbiCallOk onExit (pqEncSymAddr pl 26) ctx (prostEncodedLenSpec p (PolynomialDecoderPBOwn m.Block p dq v) (PolynomialDecoder.encodedLen v) 16) :=
  (pq_sym_eq 26 ProtoVarintBase.encLenPolyDecoderAtom.id).symm ▸ enc_len_poly_decoder_ok m.Block p dq v (ctx_encoded_len_of_encode d.hctx)
private theorem pqOk_encLen_ucCt2Sent (p : BitVec 64) (v : V1State.Unchunked.Ct2Sent) :
    AbiCallOk onExit (pqEncSymAddr pl 27) ctx (prostEncodedLenSpec p (UnchunkedCt2SentPBOwn m.Block p dq v) (V1State.Unchunked.Ct2Sent.encodedLen v) 16) :=
  (pq_sym_eq 27 ProtoVarintBase.encLenUcCt2SentAtom.id).symm ▸ enc_len_uc_ct2_sent_ok m.Block p dq v (ctx_encoded_len_of_encode d.hctx)
private theorem pqOk_encLen_polyEnc (p : BitVec 64) (v : PolynomialEncoder) :
    AbiCallOk onExit (pqEncSymAddr pl 28) ctx (prostEncodedLenSpec p (PolynomialEncoderPBOwn m.Block p dq v) (PolynomialEncoder.encodedLen v) 16) :=
  (pq_sym_eq 28 ProtoVarintBase.encLenPolyEncoderAtom.id).symm ▸ enc_len_poly_encoder_ok m.Block p dq v (ctx_encoded_len_of_encode d.hctx)

end CalleeGetters

private theorem pq_sep_pull_pure_mid {φ : Prop} {A B C Q : SepProp}
    (hk : φ → (A ∗ B ∗ C) ⊢ Q) : (A ∗ (⌜φ⌝ ∗ B) ∗ C) ⊢ Q :=
  Entails.trans (by sep_perm : (A ∗ (⌜φ⌝ ∗ B) ∗ C) ⊢ ⌜φ⌝ ∗ (A ∗ B ∗ C)) (pure_sepConj_elim_left hk)

private theorem pq_apply {P A B R Q : SepProp} (h : A ⊢ B)
    (hk : (B ∗ R) ⊢ Q) (hperm : P ⊢ A ∗ R := by sep_frame; exact Entails.rfl) : P ⊢ Q :=
  Entails.trans hperm (Entails.trans (sepConj_mono_left R h) hk)

/-! ## 2. Shared Epilogue `B87` & Shared `V1State` Poly Tail Blocks -/

private theorem b87_epilogue_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {aSN : Nat} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {outVecPtr bufPtr : BitVec 64} {cap : Nat} {fullBs : List (BitVec 8)} {AbPrefix Frame : SepProp}
    (hab48 : (ab 0).toNat + 48 ≤ 2 ^ 64) (habPrefix : AbPrefix ⊢ |==> ptsToUninit (ab 0) 24)
    (hfull : fullBs.length = cap) (hout_bnd : outVecPtr.toNat + 24 ≤ 2 ^ 64)
    (hpost : (SpqrByteVecCapOwn outVecPtr bufPtr cap fullBs ∗ Frame) ⊢ post []) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab
      (fun rv => |==> (allocaRes pqEncL2.allocas ab ∗ post rv)) 87 [.int .w64 outVecPtr]
      (AbPrefix ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap fullBs ∗ ptsToUninit outVecPtr 24 ∗ Frame) tailPost := by
  dsimp only [SpqrByteVecCapOwn]; refine pq_sep_pull_pure_mid fun hvf => ?_
  have ha1 : (ab 0 + 24#64) + 8#64 = ab 0 + 32#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : (ab 0 + 24#64) + 16#64 = ab 0 + 40#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha1, ha2]
  have h128 : (ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ab 0 + 32#64) .full bufPtr) =
      ptsTo (ab 0 + 24#64) .full (leBytes128 (bufPtr ++ BitVec.ofNat 64 cap)) := by
    have h := ptsToU64_pair_eq_128 (ab 0 + 24#64) (BitVec.ofNat 64 cap) bufPtr; rw [ha1] at h; exact h
  have hout24 := ptsToUninit_add (addr := outVecPtr) (m := 16) (n := 8) (by decide)
  refine pq_conseq (by sep_rw [h128, hout24]; exact AtomSep.Entails.rfl) ?_
  prog_enter; prog_steps_block
  have hret_hdr := (ptsToU64_pair_eq_128 outVecPtr (BitVec.ofNat 64 cap) bufPtr).symm
  have hreclaim : (AbPrefix ∗ ptsTo (ab 0 + 24#64) .full (leBytes128 (bufPtr ++ BitVec.ofNat 64 cap)) ∗
      ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 fullBs.length)) ⊢ |==> allocaRes pqEncL2.allocas ab := by
    have htail : (ptsTo (ab 0 + 24#64) .full (leBytes128 (bufPtr ++ BitVec.ofNat 64 cap)) ∗
        ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 fullBs.length)) ⊢ |==> ptsToUninit (ab 0 + 24#64) 24 := by
      v5_forget_uninit
    refine Entails.trans (AtomSep.sepConj_mono habPrefix htail) (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono ?_))
    change _ ⊢ ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 48 ∗ emp
    rw [← (ptsToUninit_add (addr := ab 0) (m := 24) (n := 24) (by decide)).symm]
    exact pure_sepConj_intro_left hab48 (Entails.of_eq (AtomSep.sepConj_emp _).symm)
  have hvec_out : (ptsToU64 outVecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (outVecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (outVecPtr + 16#64) .full (BitVec.ofNat 64 fullBs.length) ∗
      (if cap = 0 then emp else ptsTo bufPtr .full fullBs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 fullBs.length) (cap - fullBs.length))) ⊢
      SpqrByteVecCapOwn outVecPtr bufPtr cap fullBs :=
    pure_sepConj_intro_left ⟨hout_bnd, by omega, hvf.2.2.1, hvf.2.2.2.1, hvf.2.2.2.2⟩ Entails.rfl
  refine Entails.trans (by sep_rw [hret_hdr]; sep_perm : _ ⊢
      (AbPrefix ∗ ptsTo (ab 0 + 24#64) .full (leBytes128 (bufPtr ++ BitVec.ofNat 64 cap)) ∗
        ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 fullBs.length)) ∗
      ((ptsToU64 outVecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (outVecPtr + 8#64) .full bufPtr ∗
        ptsToU64 (outVecPtr + 16#64) .full (BitVec.ofNat 64 fullBs.length) ∗
        (if cap = 0 then emp else ptsTo bufPtr .full fullBs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 fullBs.length) (cap - fullBs.length))) ∗ Frame)) ?_
  refine Entails.trans (AtomSep.sepConj_mono hreclaim (Entails.trans (sepConj_mono_left Frame hvec_out) (Entails.trans hpost (AtomSep.bupd_intro _)))) ?_
  exact AtomSep.bupd_sepConj _ _

section SharedPolyTails
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
  {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
  {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
  {msgPtr outVecPtr bufPtr : BitVec 64} {cap : Nat} {curBs : List (BitVec 8)} {Frame : SepProp}
include deps

private theorem b128_polyDec_ok {pb : PolynomialDecoder}
    (hfit : curBs.length + (encodeMessage PolynomialDecoder.encodeRaw 3#32 pb).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.int .w64 outVecPtr]
      (PolynomialDecoderPBOwn m.Block msgPtr dq pb ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ encodeMessage PolynomialDecoder.encodeRaw 3#32 pb) ∗ Frame) tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 128 [.int .w64 msgPtr, .int .w64 outVecPtr]
      (PolynomialDecoderPBOwn m.Block msgPtr dq pb ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curBs ∗ Frame) tailPost := by
  dsimp only [PqEncWP]; prog_enter; prog_steps_block
  refine pq_call_msgDyn0 (R := Frame) (tag := 3#32) (tag64 := 3#64) (hOk := pqOk_polyDec deps 3#32 msgPtr (ab 0 + 24#64) bufPtr pb cap curBs)
    rfl ⟨by decide, by decide, by decide, hfit⟩ (by sep_frame) ?_; prog_term; exact hk

private theorem b220_polyDec_ok {pb : PolynomialDecoder}
    (hfit : curBs.length + (encodeMessage PolynomialDecoder.encodeRaw 2#32 pb).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.int .w64 outVecPtr]
      (PolynomialDecoderPBOwn m.Block msgPtr dq pb ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ encodeMessage PolynomialDecoder.encodeRaw 2#32 pb) ∗ Frame) tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 220 [.int .w64 msgPtr, .int .w64 outVecPtr]
      (PolynomialDecoderPBOwn m.Block msgPtr dq pb ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curBs ∗ Frame) tailPost := by
  dsimp only [PqEncWP]; prog_enter; prog_steps_block
  refine pq_call_msgDyn0 (R := Frame) (tag := 2#32) (tag64 := 2#64) (hOk := pqOk_polyDec deps 2#32 msgPtr (ab 0 + 24#64) bufPtr pb cap curBs)
    rfl ⟨by decide, by decide, by decide, hfit⟩ (by sep_frame) ?_; prog_term; exact hk

private theorem b261_polyDec_ok {tag : BitVec 32} {tag64 : BitVec 64} {pb : PolynomialDecoder}
    (htag : tag64.truncate 32 = tag) (htag_lo : 1 ≤ tag.toNat) (htag_hi : tag.toNat < 2 ^ 29)
    (hfit : curBs.length + (encodeMessage PolynomialDecoder.encodeRaw tag pb).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.int .w64 outVecPtr]
      (PolynomialDecoderPBOwn m.Block msgPtr dq pb ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ encodeMessage PolynomialDecoder.encodeRaw tag pb) ∗ Frame) tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 261 [.int .w64 tag64, .int .w64 outVecPtr, .int .w64 msgPtr, .int .w64 (ab 0 + 24#64)]
      (PolynomialDecoderPBOwn m.Block msgPtr dq pb ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curBs ∗ Frame) tailPost := by
  dsimp only [PqEncWP]; prog_enter; prog_steps_block
  refine pq_call_msgDyn0 (R := Frame) (tag := tag) (tag64 := tag64) (hOk := pqOk_polyDec deps tag msgPtr (ab 0 + 24#64) bufPtr pb cap curBs)
    (by simp [envGetList, envGet]) ⟨htag, htag_lo, htag_hi, hfit⟩ (by sep_frame) ?_; prog_term; exact hk

private theorem b286_polyEnc_ok {pb : PolynomialEncoder}
    (hfit : curBs.length + (encodeMessage PolynomialEncoder.encodeRaw 2#32 pb).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.int .w64 outVecPtr]
      (PolynomialEncoderPBOwn m.Block msgPtr dq pb ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ encodeMessage PolynomialEncoder.encodeRaw 2#32 pb) ∗ Frame) tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 286 [.int .w64 msgPtr, .int .w64 (ab 0 + 24#64), .int .w64 outVecPtr]
      (PolynomialEncoderPBOwn m.Block msgPtr dq pb ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curBs ∗ Frame) tailPost := by
  dsimp only [PqEncWP]; prog_enter
  refine pq_call_msgFixed (R := Frame) (pqOk_polyEnc deps msgPtr (ab 0 + 24#64) bufPtr pb cap curBs) rfl hfit (by sep_frame) fun _ => ?_
  prog_term; exact hk

private theorem b285_polyEnc_ok {pb : PolynomialEncoder}
    (hfit : curBs.length + (encodeMessage PolynomialEncoder.encodeRaw 2#32 pb).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.int .w64 outVecPtr]
      (PolynomialEncoderPBOwn m.Block msgPtr dq pb ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ encodeMessage PolynomialEncoder.encodeRaw 2#32 pb) ∗ Frame) tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 285 [.int .w64 msgPtr, .int .w64 outVecPtr]
      (PolynomialEncoderPBOwn m.Block msgPtr dq pb ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curBs ∗ Frame) tailPost := by
  dsimp only [PqEncWP]; prog_enter; prog_steps_block; exact b286_polyEnc_ok deps hfit hk

end SharedPolyTails

/-! ### Vec Push / Slice / `condBr` V5 Stepping Combinators -/

private theorem bv64_eq_false_of_gt {a b : Nat} (hlt : b < a) (ha : a < 2 ^ 63) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = false := by
  refine beq_false_of_ne fun h => ?_
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega

private theorem pq_condBr_true {c : Bool} {P Q₁ Q₂ : SepProp} (hc : c = true) (h : P ⊢ Q₁) : P ⊢ (if c then Q₁ else Q₂) := by rw [hc]; exact h
private theorem pq_condBr_false {c : Bool} {P Q₁ Q₂ : SepProp} (hc : c = false) (h : P ⊢ Q₂) : P ⊢ (if c then Q₁ else Q₂) := by rw [hc]; exact h

private theorem pq_open_vec_byte {ab : AllocaId → BitVec 64} {bufPtr : BitVec 64} {cap : Nat}
    (curBs : List (BitVec 8)) {Frame Q : SepProp} (hvf : VecCapFacts (ab 0 + 24#64) bufPtr cap) (hlt : curBs.length < cap)
    (hk : (ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ab 0 + 32#64) .full bufPtr ∗
        ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 curBs.length) ∗ ptsTo bufPtr .full curBs ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 curBs.length) 1 ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + 1)) (cap - (curBs.length + 1)) ∗ Frame) ⊢ Q) :
    (SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curBs ∗ Frame) ⊢ Q := by
  have h1 := spqrByteVecCapOwn_drop_pure (vecPtr := ab 0 + 24#64) (bufPtr := bufPtr) cap curBs (by omega)
  rw [show (ab 0 + 24#64) + 8#64 = ab 0 + 32#64 by rw [BitVec.add_assoc]; rfl, show (ab 0 + 24#64) + 16#64 = ab 0 + 40#64 by rw [BitVec.add_assoc]; rfl] at h1
  refine Entails.trans (sepConj_mono_left Frame h1) (Entails.trans ?_ hk)
  sep_rw [uninit_split_at bufPtr curBs.length 1 cap (by omega) hvf.2.2.2]; sep_perm

private theorem pq_close_vec_byte {ab : AllocaId → BitVec 64} {bufPtr : BitVec 64} {cap : Nat}
    (curBs : List (BitVec 8)) (b : BitVec 8) (hvf : VecCapFacts (ab 0 + 24#64) bufPtr cap) (hlt : curBs.length < cap) :
    (ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ab 0 + 32#64) .full bufPtr ∗
      ptsTo (ab 0 + 40#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 (BitVec.ofNat 64 curBs.length + 1#64))) ∗
      ptsTo bufPtr .full curBs ∗ ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full (Val.encodeLE MemW.w8 (Val.int W.w8 b)) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + 1)) (cap - (curBs.length + 1))) ⊢
    SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ [b]) := by
  have hcl := spqrByteVecCapOwn_close_byte (vecPtr := ab 0 + 24#64) (bufPtr := bufPtr) (cap := cap) curBs b hvf (by omega)
  rw [show (ab 0 + 24#64) + 8#64 = ab 0 + 32#64 by rw [BitVec.add_assoc]; rfl, show (ab 0 + 24#64) + 16#64 = ab 0 + 40#64 by rw [BitVec.add_assoc]; rfl] at hcl
  exact hcl

private theorem pq_open_vec_slice {ab : AllocaId → BitVec 64} {bufPtr : BitVec 64} {cap : Nat}
    (curBs : List (BitVec 8)) (n : Nat) {Frame Q : SepProp}
    (hvf : VecCapFacts (ab 0 + 24#64) bufPtr cap) (hfit : curBs.length + n ≤ cap) (hpos : 0 < cap)
    (hk : (ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ab 0 + 32#64) .full bufPtr ∗
        ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 curBs.length) ∗ ptsTo bufPtr .full curBs ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 curBs.length) n ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + n)) (cap - (curBs.length + n)) ∗ Frame) ⊢ Q) :
    (SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curBs ∗ Frame) ⊢ Q := by
  have h1 := spqrByteVecCapOwn_drop_pure (vecPtr := ab 0 + 24#64) (bufPtr := bufPtr) cap curBs hpos
  rw [show (ab 0 + 24#64) + 8#64 = ab 0 + 32#64 by rw [BitVec.add_assoc]; rfl, show (ab 0 + 24#64) + 16#64 = ab 0 + 40#64 by rw [BitVec.add_assoc]; rfl] at h1
  refine Entails.trans (sepConj_mono_left Frame h1) (Entails.trans ?_ hk)
  sep_rw [uninit_split_at bufPtr curBs.length n cap hfit hvf.2.2.2]; sep_perm

private theorem pq_close_vec_slice {ab : AllocaId → BitVec 64} {bufPtr : BitVec 64} {cap : Nat}
    (curBs addBs : List (BitVec 8)) (hvf : VecCapFacts (ab 0 + 24#64) bufPtr cap) (hfit : curBs.length + addBs.length ≤ cap) (hpos : 0 < cap) :
    (ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ab 0 + 32#64) .full bufPtr ∗
      ptsTo (ab 0 + 40#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 (BitVec.ofNat 64 curBs.length + BitVec.ofNat 64 addBs.length))) ∗
      ptsTo bufPtr .full curBs ∗ ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full addBs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + addBs.length)) (cap - (curBs.length + addBs.length))) ⊢
    SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ addBs) := by
  have hcl := spqrByteVecCapOwn_close_slice (vecPtr := ab 0 + 24#64) (bufPtr := bufPtr) (cap := cap) curBs addBs hpos hvf hfit
  rw [show (ab 0 + 24#64) + 8#64 = ab 0 + 32#64 by rw [BitVec.add_assoc]; rfl, show (ab 0 + 24#64) + 16#64 = ab 0 + 40#64 by rw [BitVec.add_assoc]; rfl] at hcl
  exact hcl

private theorem wp_open_byteVec {Q : SepProp} {block : BitVec 64 → Nat → SepProp}
    {P Frame : SepProp} (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hperm : P ⊢ SpqrByteVecOwn block p dq bs ∗ Frame)
    (hk : ∀ (cap : Nat) (bufPtr : BitVec 64),
      (p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64) →
      (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) dq bufPtr ∗ ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp else ptsTo bufPtr dq bs ∗ if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp) ∗ Frame) ⊢ Q) : P ⊢ Q :=
  pq_conseq hperm (wp_pull_ex fun cap => wp_pull_ex fun bufPtr => wp_pull_pure fun hp => pq_conseq (by sep_perm) (hk cap bufPtr hp))

private theorem wp_open_byteVec_at {Q : SepProp} {block : BitVec 64 → Nat → SepProp}
    {P Frame : SepProp} (p p8 p16 : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hp8 : p + 8#64 = p8 := by rw [BitVec.add_assoc]; rfl) (hp16 : p + 16#64 = p16 := by rw [BitVec.add_assoc]; rfl)
    (hperm : P ⊢ SpqrByteVecOwn block p dq bs ∗ Frame := by sep_perm)
    (hk : ∀ (cap : Nat) (bufPtr : BitVec 64),
      (p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64) →
      ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ ptsToU64 p8 dq bufPtr ∗ ptsToU64 p16 dq (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp else ptsTo bufPtr dq bs ∗ if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp)) ⊢ SpqrByteVecOwn block p dq bs) →
      (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ ptsToU64 p8 dq bufPtr ∗ ptsToU64 p16 dq (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp else ptsTo bufPtr dq bs ∗ if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp) ∗ Frame) ⊢ Q) : P ⊢ Q := by
  subst hp8; subst hp16; exact wp_open_byteVec p dq bs hperm fun cap bufPtr hp => hk cap bufPtr hp (pack_byteVec (block := block) (dq := dq) hp)

private theorem vecCap_fit {v b : BitVec 64} {c : Nat} (_ : VecCapFacts v b c) (n : Nat) (h : n ≤ c) : n ≤ c := h

private theorem pq_call_varint_vf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {aSN : Nat} {ab : AllocaId → BitVec 64}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P R : SepProp}
    {m : MallocngIface onExit pl} {dq : Dfrac} {pa sa : Nat} (d : PqEncDeps m ctx dq pa sa aSN) {a0 a1 : VarId}
    (val : BitVec 64) {vecPtr bufPtr : BitVec 64} {cap : Nat} (bs : List (BitVec 8)) (_hvf : VecCapFacts vecPtr bufPtr cap)
    (hArgs : envGetList env [a0, a1] = [.int .w64 val, .int .w64 vecPtr])
    (hFit : bs.length + (encodeVarint val).length ≤ cap)
    (hPre : P ⊢ SpqrByteVecCapOwn vecPtr bufPtr cap bs ∗ R := by sep_frame; exact Entails.rfl)
    (hCont : ∀ r0 : BitVec 64, (SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeVarint val) ∗ R) ⊢
      wpOps (pqArch onExit ctx pl aSN) .erased (pqEncExt onExit ctx pl aSN) { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    P ⊢ wpOps (pqArch onExit ctx pl aSN) .erased (pqEncExt onExit ctx pl aSN) { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call 6 4 [a0, a1] :: rest) env k :=
  pq_call_varint d val vecPtr bufPtr cap bs hArgs hFit hPre hCont

private theorem pqOk_auth_vf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (d : PqEncDeps m ctx dq pa sa aSN)
    (mp : BitVec 64) {vp bp : BitVec 64} {cap : Nat} (_hvf : VecCapFacts vp bp cap) (v : ProtoAuthenticator) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pqEncSymAddr pl 16) ctx (prostMsgEncodeFixedTagCapSpec mp vp bp (ProtoAuthenticatorOwn m.Block mp dq v) (encodeMessage ProtoAuthenticator.encodeRaw 2#32 v) cap bs 112) :=
  pqOk_auth d mp vp bp v cap bs

private theorem pack_optAuth {block : BitVec 64 → Nat → SepProp} {p : BitVec 64} {dq : Dfrac}
    {a : ProtoAuthenticator} {opt : Option ProtoAuthenticator} (h : opt = some a) :
    ProtoAuthenticatorOwn block p dq a ⊢ OptProtoAuthenticatorOwn block p dq opt := by rw [h]; exact Entails.rfl

private theorem pq_lt_of_add_add_le {a b c : Nat} (h : a + (1 + b) ≤ c) : a < c :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.le_trans (Nat.add_assoc a 1 b ▸ Nat.le_add_right (a + 1) b) h)

private theorem pq_fit_of_add_add_le {a b c : Nat} (h : a + (1 + b) ≤ c) : a + 1 + b ≤ c :=
  Nat.add_assoc a 1 b ▸ h

private theorem pq_lt_of_add3_le {a b c d : Nat} (h : a + 1 + b + c ≤ d) : a < d :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self a)
    (Nat.le_trans (Nat.le_add_right (a + 1) b) (Nat.le_trans (Nat.le_add_right _ c) h))

private theorem pq_fit2_of_add3_le {a b c d : Nat} (h : a + 1 + b + c ≤ d) : a + 1 + b ≤ d :=
  Nat.le_trans (Nat.le_add_right _ c) h

private theorem pq_pos_of_add3_le {a b c d : Nat} (h : a + 1 + b + c ≤ d) : 0 < d :=
  Nat.lt_of_le_of_lt (Nat.zero_le a) (pq_lt_of_add3_le h)

private theorem pq_src_bnd {fBuf : BitVec 64} {len fCap : Nat} (hle : len ≤ fCap)
    (hbnd : fBuf.toNat + fCap ≤ 2 ^ 64) : fBuf.toNat + len ≤ 2 ^ 64 :=
  Nat.le_trans (Nat.add_le_add_left hle fBuf.toNat) hbnd

private theorem vecCap_lt {v b : BitVec 64} {c : Nat} (_ : VecCapFacts v b c) (n : Nat) (h : n < c) : n < c := h

local macro "pq_push_byte_of" cur:term:arg b:term:arg hvf:term:arg hlt:term:arg : tactic =>
  `(tactic| (
    have hcap63_ := ($hvf).2.1
    have hlt_ := $hlt
    refine pq_conseq (by sep_perm) (pq_open_vec_byte $cur $hvf hlt_ ?_)
    prog_enter; prog_steps_block
    refine pq_condBr_false (bv64_eq_false_of_gt hlt_ hcap63_) ?_
    prog_enter; prog_steps_block
    refine pq_apply (pq_close_vec_byte $cur $b $hvf hlt_) ?_))

local macro "pq_push_byte" cur:term:arg b:term:arg hvf:term:arg : tactic =>
  `(tactic| (
    have hcap63_ := ($hvf).2.1
    have hlt_ := vecCap_lt $hvf ($cur).length (by omega)
    refine pq_conseq (by sep_perm) (pq_open_vec_byte $cur $hvf hlt_ ?_)
    prog_enter; prog_steps_block
    refine pq_condBr_false (bv64_eq_false_of_gt hlt_ hcap63_) ?_
    prog_enter; prog_steps_block
    refine pq_apply (pq_close_vec_byte $cur $b $hvf hlt_) ?_))

local macro "pq_push_byte_mid" cur:term:arg b:term:arg hvf:term:arg : tactic =>
  `(tactic| (
    have hcap63_ := ($hvf).2.1
    have hlt_ := vecCap_lt $hvf ($cur).length (by omega)
    refine pq_conseq (by sep_perm) (pq_open_vec_byte $cur $hvf hlt_ ?_)
    prog_steps_block
    refine pq_condBr_false (bv64_eq_false_of_gt hlt_ hcap63_) ?_
    prog_enter; prog_steps_block
    refine pq_apply (pq_close_vec_byte $cur $b $hvf hlt_) ?_))

local macro "pq_step_u64" deps:term:arg hvf:term:arg cur:term:arg tag:term:arg keyByte:term:arg hkey:term:arg val:term:arg hfit:term:arg : tactic =>
  `(tactic| (
    have hkey_ := $hkey
    by_cases hz : $val = 0#64
    on_goal 1 =>
      refine pq_condBr_true (by simp [hz]) ?_
      rw [show $cur = $cur ++ encodeUint64Field $tag $val by rw [hz, encodeUint64Field_zero, List.append_nil]]
    on_goal 2 =>
      have hne_len : (encodeUint64Field $tag $val).length = 1 + varintLen $val := by
        rw [encodeUint64Field_ne_zero _ _ hz, hkey_, List.length_append, List.length_singleton, encodeVarint_length_eq]
      have hfit' := vecCap_fit $hvf (($cur).length + (encodeUint64Field $tag $val).length) $hfit
      have hfit1_ : ($cur).length + (1 + varintLen $val) ≤ _ := hne_len ▸ hfit'
      refine pq_condBr_false (beq_false_of_ne hz) ?_
      pq_push_byte_of $cur $keyByte $hvf (pq_lt_of_add_add_le hfit1_)
      refine pq_call_varint_vf $deps $val ($cur ++ [$keyByte]) $hvf rfl
        (by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; exact pq_fit_of_add_add_le hfit1_)
        (by sep_frame; exact Entails.rfl) fun _ => ?_
      prog_term
      rw [show ($cur ++ [$keyByte]) ++ encodeVarint $val = $cur ++ encodeUint64Field $tag $val by rw [encodeUint64Field_ne_zero _ _ hz, hkey_, List.append_assoc]]))

local macro "pq_step_i32" deps:term:arg hvf:term:arg cur:term:arg tag:term:arg keyByte:term:arg hkey:term:arg val:term:arg hfit:term:arg : tactic =>
  `(tactic| (
    have hkey_ := $hkey
    by_cases hz : $val = 0#32
    on_goal 1 =>
      refine pq_condBr_true (by simp [hz]) ?_
      rw [show $cur = $cur ++ encodeInt32Field $tag $val by rw [hz, encodeInt32Field_zero, List.append_nil]]
    on_goal 2 =>
      have hne_len : (encodeInt32Field $tag $val).length = 1 + varintLen (($val).signExtend 64) := by
        rw [encodeInt32Field_ne_zero _ _ hz, hkey_, List.length_append, List.length_singleton, encodeVarint_length_eq]
      have hfit' := vecCap_fit $hvf (($cur).length + (encodeInt32Field $tag $val).length) $hfit
      have hfit1_ : ($cur).length + (1 + varintLen (($val).signExtend 64)) ≤ _ := hne_len ▸ hfit'
      refine pq_condBr_false (beq_false_of_ne hz) ?_
      pq_push_byte_of $cur $keyByte $hvf (pq_lt_of_add_add_le hfit1_)
      refine pq_call_varint_vf $deps (($val).signExtend 64) ($cur ++ [$keyByte]) $hvf rfl
        (by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; exact pq_fit_of_add_add_le hfit1_)
        (by sep_frame; exact Entails.rfl) fun _ => ?_
      prog_term
      rw [show ($cur ++ [$keyByte]) ++ encodeVarint (($val).signExtend 64) = $cur ++ encodeInt32Field $tag $val by rw [encodeInt32Field_ne_zero _ _ hz, hkey_, List.append_assoc]]))

local macro "pq_step_bytes" deps:term:arg hvf:term:arg p:term:arg p8:term:arg p16:term:arg bs:term:arg cur:term:arg tag:term:arg keyByte:term:arg hkey:term:arg hfitF:term:arg : tactic =>
  `(tactic| (
    have hkey_ := $hkey; have hcap63_ := ($hvf).2.1
    have hfitF_ := vecCap_fit $hvf (($cur).length + (encodeBytesField $tag $bs).length) $hfitF
    refine wp_open_byteVec_at $p $p8 $p16 _ $bs (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
      (by sep_frame; exact Entails.rfl) fun fCap fBuf hfP hrepB => ?_
    rcases hfP with ⟨_, hf_le, hf_lt, _, hf_bnd⟩; prog_enter; prog_steps_block
    by_cases hnil : $bs = []
    on_goal 1 =>
      refine pq_condBr_true (by simp [hnil]) ?_; refine pq_apply hrepB ?_
      rw [show $cur = $cur ++ encodeBytesField $tag $bs by rw [hnil, encodeBytesField_zero, List.append_nil]]
    on_goal 2 =>
      have hfl_pos : 0 < ($bs).length := List.length_pos_of_ne_nil hnil
      have hlen_bv : (BitVec.ofNat 64 ($bs).length).toNat = ($bs).length := bv64_len_toNat hf_le hf_lt
      have hfl_ne : BitVec.ofNat 64 ($bs).length ≠ 0#64 := fun h => by
        have := congrArg BitVec.toNat h; rw [hlen_bv, BitVec.toNat_zero] at this; exact Nat.ne_of_gt hfl_pos this
      have hbf : encodeBytesField $tag $bs = [$keyByte] ++ encodeVarint (BitVec.ofNat 64 ($bs).length) ++ $bs := by
        rw [encodeBytesField_ne_zero _ _ (Nat.ne_of_gt hfl_pos), hkey_]
      have hfl_fit := vecCap_fit $hvf (($cur).length + 1 + varintLen (BitVec.ofNat 64 ($bs).length) + ($bs).length)
        (by rw [hbf] at hfitF_; simp only [List.length_append, List.length_singleton, encodeVarint_length_eq] at hfitF_; rwa [← Nat.add_assoc, ← Nat.add_assoc] at hfitF_)
      refine pq_condBr_false (beq_false_of_ne hfl_ne) ?_
      have hfcap_ne : fCap ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le hfl_pos hf_le)
      simp only [hfcap_ne, ↓reduceIte] at hrepB ⊢
      pq_push_byte_of $cur $keyByte $hvf (pq_lt_of_add3_le hfl_fit)
      refine pq_call_varint_vf $deps (BitVec.ofNat 64 ($bs).length) ($cur ++ [$keyByte]) $hvf rfl
        (by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; exact pq_fit2_of_add3_le hfl_fit)
        (by sep_frame; exact Entails.rfl) fun _ => ?_
      set curF1 := ($cur ++ [$keyByte]) ++ encodeVarint (BitVec.ofNat 64 ($bs).length)
      have hcurF1_len : curF1.length = ($cur).length + 1 + varintLen (BitVec.ofNat 64 ($bs).length) := by
        simp only [curF1, List.length_append, List.length_singleton, encodeVarint_length_eq]
      have hcurF1_fit : curF1.length + ($bs).length ≤ _ := hcurF1_len.symm ▸ hfl_fit
      have hcap_pos_ : 0 < _ := pq_pos_of_add3_le hfl_fit
      refine pq_conseq (by sep_perm) (pq_open_vec_slice curF1 ($bs).length $hvf hcurF1_fit hcap_pos_ ?_)
      prog_steps_block; refine pq_condBr_false (bv64_sub_ult_false hcurF1_fit hcap63_) ?_; prog_enter; prog_steps_block
      refine pq_call_memcpy $deps $bs rfl ⟨hlen_bv.symm, bv64_dst_bound hfl_pos hcurF1_fit hcap63_ ($hvf).2.2.2, by rw [hlen_bv]; exact pq_src_bnd hf_le hf_bnd⟩
        (by rw [hlen_bv]; sep_frame; exact Entails.rfl) fun _ => ?_
      prog_steps_block; refine pq_apply (pq_close_vec_slice curF1 $bs $hvf hcurF1_fit hcap_pos_) ?_; refine pq_apply hrepB ?_
      rw [show curF1 ++ $bs = $cur ++ encodeBytesField $tag $bs by rw [hbf]; simp only [curF1, List.append_assoc]]))

local macro "pq_step_opt_auth_core" deps:term:arg hvf:term:arg authPtr:term:arg auth:term:arg curA:term:arg heqA:term:arg hfitA:term:arg : tactic =>
  `(tactic| (
    have heqA_ := $heqA
    have hfitA_ := vecCap_fit $hvf (($curA).length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 $auth).length) $hfitA
    cases hauth : $auth
    on_goal 1 =>
      rw [hauth] at heqA_; dsimp only [Option.isNone] at heqA_; refine pq_condBr_true heqA_ ?_
      rw [show $curA = $curA ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 $auth by rw [hauth]; simp [encodeOptMessage], ← hauth]
    on_goal 2 =>
      rename_i a_; rw [hauth] at heqA_ hfitA_; dsimp only [Option.isNone] at heqA_
      refine pq_condBr_false heqA_ ?_; dsimp only [OptProtoAuthenticatorOwn]; prog_enter; prog_steps_block
      refine pq_call_msgFixed (R := _) (stk := 112) (pqOk_auth_vf $deps $authPtr $hvf a_ $curA) rfl hfitA_ (by sep_frame; exact Entails.rfl) fun _ => ?_
      prog_term
      rw [show $curA ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a_ = $curA ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 $auth by rw [hauth]; rfl]
      refine pq_apply (pack_optAuth hauth) ?_))

local macro "pq_step_opt_auth_peeked" deps:term:arg hvf:term:arg authPtr:term:arg auth:term:arg curA:term:arg heqA:term:arg hfitA:term:arg : tactic =>
  `(tactic| (dsimp only [PqEncWP]; prog_enter; prog_steps_block; pq_step_opt_auth_core $deps $hvf $authPtr $auth $curA $heqA $hfitA))

local macro "pq_step_opt_auth" deps:term:arg hvf:term:arg authPtr:term:arg auth:term:arg curA:term:arg hfitA:term:arg : tactic =>
  `(tactic| (
    refine wp_peek_optAuth $authPtr _ $auth (by sep_frame; exact Entails.rfl) fun _ _ heqA _ _ haRep => ?_
    prog_enter; prog_steps_block; refine pq_apply haRep ?_
    pq_step_opt_auth_core $deps $hvf $authPtr $auth $curA heqA $hfitA))

local macro "pq_dsimp_opt" : tactic =>
  `(tactic| try dsimp only [OptPolyDecoderPBOwn, OptPolyEncoderPBOwn, OptUnchunkedEkSentCt1ReceivedPBOwn, OptUnchunkedCt1SentPBOwn,
    OptUnchunkedNoHeaderReceivedPBOwn, OptUnchunkedCt2SentPBOwn, OptUnchunkedHeaderReceivedPBOwn, OptUnchunkedHeaderSentPBOwn, OptUnchunkedCt1SentEkReceivedPBOwn])

local macro "pq_measure_opt_core" opt:term:arg condH:term:arg hrep:term:arg lenId:term:arg encRaw:term:arg encLen:term:arg tag:term:arg hOk:term:arg hnext:term:arg : tactic =>
  `(tactic| (
    have hc_ := $condH; have hrep_ := $hrep; have hnext_ := $hnext
    refine pq_apply hrep_ ?_
    cases hopt : $opt with
    | none =>
      rw [hopt] at hc_; try dsimp only [Option.isNone, Option.isSome] at hc_
      first | refine pq_condBr_true hc_ ?_ | refine pq_condBr_false hc_ ?_
      rw [show $lenId = 0 by change (encodeOptMessage $encRaw $tag $opt).length = 0; rw [hopt]; rfl, hopt] at hnext_
      prog_enter; prog_steps_block; exact pq_conseq (by sep_perm) (hnext_ _)
    | some x =>
      rw [hopt] at hc_; try dsimp only [Option.isNone, Option.isSome] at hc_
      first | refine pq_condBr_false hc_ ?_ | refine pq_condBr_true hc_ ?_
      pq_dsimp_opt
      have hl_eq : $lenId = 1 + varintLen (BitVec.ofNat 64 ($encLen x)) + $encLen x := by
        change (encodeOptMessage $encRaw $tag $opt).length = _; rw [hopt]; exact encodeMessage_length $encRaw $tag x ⟨by decide, by decide⟩
      prog_enter; prog_steps_block
      refine pq_call_encLen (R := _) ($hOk x) rfl (by omega) (by sep_frame; exact Entails.rfl) ?_
      prog_term; prog_enter; prog_steps_block
      first
        | refine pq_condBr_true (by rw [hw_varint_v5]; exact bv64_msg_wrap_ult_true (by omega)) ?_
        | refine pq_condBr_false (by rw [hw_varint_v5]; exact bv64_msg_wrap_ule_false (by omega)) ?_
      rw [hw_varint_v5_wrap, ← hl_eq]; rw [hopt] at hnext_
      try dsimp only [OptPolyDecoderPBOwn, OptPolyEncoderPBOwn, OptUnchunkedEkSentCt1ReceivedPBOwn, OptUnchunkedCt1SentPBOwn,
        OptUnchunkedNoHeaderReceivedPBOwn, OptUnchunkedCt2SentPBOwn, OptUnchunkedHeaderReceivedPBOwn, OptUnchunkedHeaderSentPBOwn, OptUnchunkedCt1SentEkReceivedPBOwn] at hnext_
      exact pq_conseq (by sep_perm) (hnext_ _)))

local macro "pq_measure_opt_none" opt:term:arg _optOwn:term:arg heq:term:arg hrep:term:arg lenId:term:arg encRaw:term:arg encLen:term:arg tag:term:arg hOk:term:arg hnext:term:arg : tactic =>
  `(tactic| pq_measure_opt_core $opt $heq $hrep $lenId $encRaw $encLen $tag $hOk $hnext)
local macro "pq_measure_opt_some" opt:term:arg _optOwn:term:arg hne:term:arg hrep:term:arg lenId:term:arg encRaw:term:arg encLen:term:arg tag:term:arg hOk:term:arg hnext:term:arg : tactic =>
  `(tactic| pq_measure_opt_core $opt $hne $hrep $lenId $encRaw $encLen $tag $hOk $hnext)

local macro "pq_step_poly_tail_core" opt:term:arg condH:term:arg hpack:term:arg henc_msg:term:arg hraw:term:arg hk:term:arg hcurFit:term:arg tailFn:term:arg onNoneExtra:tactic : tactic =>
  `(tactic| (
    have hc_ := $condH; have hpack_ := $hpack; have henc_ := $henc_msg; have hraw_ := $hraw
    dsimp only [PqEncWP]; prog_enter; prog_steps_block
    cases hp : $opt with
    | none =>
      rw [hp] at hc_ hpack_; try dsimp only [Option.isNone, Option.isSome] at hc_
      first | refine pq_condBr_true hc_ ?_ | refine pq_condBr_false hc_ ?_
      $onNoneExtra
      have hk' := $hk; rw [henc_, hraw_, hp] at hk'; simp only [encodeOptMessage, List.append_nil, List.append_assoc] at hk' ⊢
      refine pq_apply hpack_ ?_; exact pq_conseq (by sep_perm) hk'
    | some p =>
      rw [hp] at hc_ hpack_; try dsimp only [Option.isNone, Option.isSome] at hc_
      first | refine pq_condBr_false hc_ ?_ | refine pq_condBr_true hc_ ?_
      try dsimp only [OptPolyDecoderPBOwn, OptPolyEncoderPBOwn] at hpack_ ⊢
      prog_enter; prog_steps_block
      refine pq_conseq (by sep_frame; exact Entails.rfl) ($tailFn p (by have hle := $hcurFit; rw [hraw_, hp] at hle; simp only [encodeOptMessage, List.length_append] at hle ⊢; omega) ?_)
      have hk' := $hk; rw [henc_, hraw_, hp] at hk'; simp only [encodeOptMessage, List.append_assoc] at hk' ⊢
      refine pq_apply hpack_ ?_; exact pq_conseq (by sep_perm) hk'))

local macro "pq_step_poly_tail" opt:term:arg _optOwn:term:arg heqP:term:arg hpack:term:arg henc_msg:term:arg hraw:term:arg hk:term:arg hcurFit:term:arg tailFn:term:arg : tactic =>
  `(tactic| pq_step_poly_tail_core $opt $heqP $hpack $henc_msg $hraw $hk $hcurFit $tailFn skip)
local macro "pq_step_poly_tail_isSome" opt:term:arg _optOwn:term:arg hneP:term:arg hpack:term:arg henc_msg:term:arg hraw:term:arg hk:term:arg hcurFit:term:arg tailFn:term:arg : tactic =>
  `(tactic| pq_step_poly_tail_core $opt $hneP $hpack $henc_msg $hraw $hk $hcurFit $tailFn (prog_enter; prog_term))

local macro "pq_step_fixed_opt" opt:term:arg _optOwn:term:arg heq:term:arg hOk:term:arg hfitOpt:term:arg hnext:term:arg : tactic =>
  `(tactic| (
    have heq_ := $heq; have hnext_ := $hnext
    cases hopt : $opt with
    | none =>
      rw [hopt] at heq_; dsimp only [Option.isNone] at heq_; refine pq_condBr_true heq_ ?_
      rw [hopt] at hnext_; simp only [encodeOptMessage, List.append_nil] at hnext_; exact pq_conseq (by sep_perm) hnext_
    | some x =>
      rw [hopt] at heq_; dsimp only [Option.isNone] at heq_; refine pq_condBr_false heq_ ?_; pq_dsimp_opt
      prog_enter; prog_steps_block
      refine pq_call_msgFixed (R := _) ($hOk x) rfl (by have h := $hfitOpt; rw [hopt] at h; dsimp only [encodeOptMessage] at h; omega) (by sep_frame; exact Entails.rfl) fun _ => ?_
      prog_term; rw [hopt] at hnext_
      try dsimp only [encodeOptMessage, OptPolyDecoderPBOwn, OptPolyEncoderPBOwn, OptUnchunkedEkSentCt1ReceivedPBOwn, OptUnchunkedCt1SentPBOwn] at hnext_
      exact pq_conseq (by sep_perm) hnext_))

local macro "pq_step_uc_inline_prefix" deps:term:arg hvf:term:arg cur1:term:arg hOkLen:term:arg uLen:term:arg : tactic =>
  `(tactic| (
    have hcap63_ := ($hvf).2.1
    pq_push_byte $cur1 0x0a#8 $hvf
    refine pq_call_encLen (R := _) $hOkLen rfl (by omega) (by sep_frame; exact Entails.rfl) ?_
    prog_steps_block
    refine pq_call_varint_vf $deps (BitVec.ofNat 64 $uLen) ($cur1 ++ [0x0a#8]) $hvf rfl
      (by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega) (by sep_frame; exact Entails.rfl) fun _ => ?_))

/-! ## 3. `V1State::InnerState` Arms & `B88` Jump-Table Switch -/

local macro "pq_groupA_dec_tail" deps:term:arg decPtr:term:arg decField:term:arg
    hpack:term:arg henc_cur2:term:arg hk:term:arg hcur2_fit:term:arg : tactic =>
  `(tactic| (
    have hpack_ := $hpack; have henc_ := $henc_cur2; have hfit_ := $hcur2_fit
    refine wp_peek_optPolyDec $decPtr _ $decField (by sep_frame; exact Entails.rfl) fun _ _ heqDec _ hdecRep => ?_
    prog_enter; prog_steps_block; refine pq_apply hdecRep ?_
    cases hp : $decField with
    | none =>
      rw [hp] at heqDec hpack_; dsimp only [Option.isNone] at heqDec; refine pq_condBr_true heqDec ?_
      have hk' := $hk; rw [henc_, hp] at hk'; simp only [encodeOptMessage, List.append_nil, List.append_assoc] at hk' ⊢
      refine pq_apply hpack_ ?_; exact pq_conseq (by sep_perm) hk'
    | some d =>
      rw [hp] at heqDec hpack_; dsimp only [Option.isNone] at heqDec; refine pq_condBr_false heqDec ?_
      dsimp only [OptPolyDecoderPBOwn] at hpack_ ⊢; prog_enter; prog_steps_block
      refine pq_conseq (by sep_frame; exact Entails.rfl) (b128_polyDec_ok $deps (by
        have hle := hfit_; rw [hp] at hle; simp only [encodeOptMessage, List.length_append] at hle ⊢; omega) ?_)
      have hk' := $hk; rw [henc_, hp] at hk'; simp only [encodeOptMessage, List.append_assoc] at hk' ⊢
      refine pq_apply hpack_ ?_; exact pq_conseq (by sep_perm) hk'))

local macro "pq_groupC_sum" deps:term:arg hvf:term:arg curBs:term:arg tagByte:term:arg
    rawLen:term:arg ucLen:term:arg polyLen:term:arg hraw_len:term:arg : tactic =>
  `(tactic| (
    have hrl_ := $hraw_len
    intro _; dsimp only [PqEncWP]; prog_enter; prog_steps_block
    refine pq_condBr_false (evalOvfPred_addU_ofNat_false (by omega)) ?_
    prog_enter; prog_steps_block
    rw [show BitVec.ofNat 64 $polyLen + BitVec.ofNat 64 $ucLen = BitVec.ofNat 64 $rawLen by rw [ofNat_add_comm_eq, ← hrl_]]
    refine pq_call_varint_vf $deps (BitVec.ofNat 64 $rawLen) ($curBs ++ [$tagByte]) $hvf rfl
      (by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega)
      (by sep_frame; exact Entails.rfl) fun _ => ?_))

local macro "pq_groupC_uc_branch" ucField:term:arg heqUc:term:arg hbTail:term:arg : tactic =>
  `(tactic| (
    have heqU_ := $heqUc; have hbT_ := $hbTail
    prog_steps_block
    cases huc_ : $ucField
    · rw [huc_] at heqU_; dsimp only [Option.isNone] at heqU_; refine pq_condBr_true heqU_ ?_
      rw [huc_] at hbT_; simp only [encodeOptMessage, List.append_nil] at hbT_; exact pq_conseq (by sep_perm) hbT_
    rw [huc_] at heqU_; dsimp only [Option.isNone] at heqU_; refine pq_condBr_false heqU_ ?_; clear heqU_ hbT_))

local macro "pq_sw_arm" hstep:term:arg hult:term:arg ha88:term:arg idx:term:arg bid:term:arg
    hw0:term:arg armFn:term:arg deps:term:arg v:term:arg hvf:term:arg hfit:term:arg hk:term:arg : tactic =>
  `(tactic| (
    have ha88_ := $ha88
    refine $hstep $idx (by decide) $bid _ ($hult $idx (by decide) ($hw0).2) ⟨rfl, rfl⟩ ?_
    dsimp only [V1StatePBOwn, V1State.InnerState.encode] at *
    refine wp_pull_ex fun tail => wp_pull_pure fun hvp => ?_; rw [ha88_]
    refine pq_conseq (by sep_perm) ($armFn $deps $v $hvf $hfit ?_)
    exact pq_conseq (by rw [← ha88_]; exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pack_ex_pure tail hvp Entails.rfl))) $hk))

section V1StateArms
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
  {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
  {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
  {selfPtr outVecPtr bufPtr : BitVec 64} {cap : Nat} {curBs : List (BitVec 8)} {Frame : SepProp}
include deps

private theorem arm_keysUnsampled_ok {u1 u2 u3 : BitVec 64} (v : V1State.Chunked.KeysUnsampled)
    (hvf : VecCapFacts (ab 0 + 24#64) bufPtr cap)
    (hfit : curBs.length + (encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.int .w64 outVecPtr]
      (ChunkedKeysUnsampledPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v) ∗ Frame) tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 89
      [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 u1, .int .w64 u2, .int .w64 u3]
      (ChunkedKeysUnsampledPBOwn m.Block (selfPtr + 0x88#64) dq v ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curBs ∗ Frame) tailPost := by
  have henc_msg : encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v =
      [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.KeysUnsampled.encodeRaw v).length) ++ V1State.Chunked.KeysUnsampled.encodeRaw v := by
    unfold encodeMessage; rw [encodeKey_1_lenDelim]
  have hmlen := encodeMessage_length V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v ⟨by decide, by decide⟩
  have hcap63 := hvf.2.1
  dsimp only [ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn] at hk ⊢
  cases huc : v.uc with
  | none =>
    rw [huc] at hk; dsimp only at hk
    have hraw : V1State.Chunked.KeysUnsampled.encodeRaw v = [] := by unfold V1State.Chunked.KeysUnsampled.encodeRaw; rw [huc]; rfl
    have henc0 : encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v = [0x0a#8, 0x00#8] := by rw [henc_msg, hraw]; decide
    rw [henc0] at hfit hk; have hfit2 : curBs.length + 2 ≤ cap := by simpa using hfit
    refine wp_pull_ex fun tail => wp_pull_pure fun hp => ?_
    pq_push_byte curBs 0x0a#8 hvf; refine pq_condBr_false (by decide) ?_
    rw [show BitVec.ofNat 64 curBs.length + 1#64 = BitVec.ofNat 64 (curBs ++ [0x0a#8]).length by simp only [List.length_append, List.length_singleton]; exact ofNat_add_eq curBs.length 1]
    have hlt1 : (curBs ++ [0x0a#8]).length < cap := by simp only [List.length_append, List.length_singleton]; omega
    pq_push_byte (curBs ++ [0x0a#8]) 0x00#8 hvf
    have hpack : (ptsToU64 (selfPtr + 0x88#64) dq nicheMinus2Word ∗ ptsTo ((selfPtr + 0x88#64) + 8#64) dq tail) ⊢
        ∃ₛ x, ⌜(selfPtr + 0x88#64).toNat + 56 ≤ 2 ^ 64 ∧ x.length = 48⌝ ∗ ptsToU64 (selfPtr + 0x88#64) dq nicheMinus2Word ∗ ptsTo ((selfPtr + 0x88#64) + 8#64) dq x :=
      pack_ex_pure tail hp Entails.rfl
    refine pq_apply hpack ?_; rw [show (curBs ++ [0x0a#8]) ++ [0x00#8] = curBs ++ [0x0a#8, 0x00#8] by simp only [List.append_assoc]; rfl]; exact pq_conseq (by sep_perm) hk
  | some u =>
    rw [huc] at hk; dsimp only at hk
    have hraw : V1State.Chunked.KeysUnsampled.encodeRaw v = encodeMessage V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 u := by
      unfold V1State.Chunked.KeysUnsampled.encodeRaw; rw [huc]; rfl
    have hulen := encodeMessage_length V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 u ⟨by decide, by decide⟩
    have hu_len_eq : (V1State.Unchunked.KeysUnsampled.encodeRaw u).length = V1State.Unchunked.KeysUnsampled.encodedLen u := rfl
    have hraw_len : (V1State.Chunked.KeysUnsampled.encodeRaw v).length =
        1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u)) + V1State.Unchunked.KeysUnsampled.encodedLen u := by rw [hraw, hulen, hu_len_eq]
    dsimp only [UnchunkedKeysUnsampledPBOwn]; refine wp_pull_pure fun hup => ?_
    refine wp_peek_optAuth (selfPtr + 0x88#64) dq u.auth (by sep_frame; exact Entails.rfl) fun w0 arest heq1 _ hne2 harep => ?_
    pq_push_byte curBs 0x0a#8 hvf; refine pq_condBr_true hne2 ?_
    have hrepackU : (ptsToU64 (selfPtr + 0x88#64) dq w0 ∗ arest ∗ ptsToU64 ((selfPtr + 0x88#64) + 0x30#64) dq u.epoch) ⊢
        UnchunkedKeysUnsampledPBOwn m.Block (selfPtr + 0x88#64) dq u := pure_sepConj_intro_left hup (by refine pq_apply harep ?_; sep_perm)
    refine pq_apply hrepackU ?_; prog_enter; prog_steps_block
    refine pq_call_encLen (R := _) (pqOk_encLen_ucKeysUnsamp deps (selfPtr + 0x88#64) u) rfl (by omega) (by sep_frame; exact Entails.rfl) ?_
    prog_term; prog_enter; prog_steps_block
    refine pq_condBr_false (by rw [hw_varint_v5]; exact bv64_msg_wrap_ule_false (by omega)) ?_
    rw [hw_varint_v5_wrap, ← hraw_len]; prog_enter; prog_steps_block
    refine pq_call_varint_vf deps (BitVec.ofNat 64 (V1State.Chunked.KeysUnsampled.encodeRaw v).length) (curBs ++ [0x0a#8]) hvf rfl
      (by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega) (by sep_frame; exact Entails.rfl) fun _ => ?_
    set cur1 := (curBs ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.KeysUnsampled.encodeRaw v).length)
    have hcur1_len : cur1.length = curBs.length + 1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.KeysUnsampled.encodeRaw v).length) := by
      simp only [cur1, List.length_append, List.length_singleton, encodeVarint_length_eq]
    pq_push_byte_mid cur1 0x0a#8 hvf
    refine pq_call_encLen (R := _) (pqOk_encLen_ucKeysUnsamp deps (selfPtr + 0x88#64) u) rfl (by omega) (by sep_frame; exact Entails.rfl) ?_
    prog_steps_block
    refine pq_call_varint_vf deps (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u)) (cur1 ++ [0x0a#8]) hvf rfl
      (by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega) (by sep_frame; exact Entails.rfl) fun _ => ?_
    set cur2 := (cur1 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u))
    have hfull_eq : curBs ++ encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v =
        cur2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth := by
      rw [henc_msg]; dsimp only [cur2, cur1]; simp only [List.append_assoc]; congr 2
      rw [hraw]; unfold encodeMessage; dsimp only; rw [encodeKey_1_lenDelim, hu_len_eq]; simp only [V1State.Unchunked.KeysUnsampled.encodeRaw, List.append_assoc]
    have hfull_fit : (curBs ++ encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v).length ≤ cap := by rw [List.length_append]; omega
    dsimp only [UnchunkedKeysUnsampledPBOwn]; refine pq_sep_pull_pure_mid fun hup2 => ?_
    have ha_ep : (selfPtr + 0x88#64) + 0x30#64 = selfPtr + 0xb8#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha_ep]
    have h152 : ∀ cur3, cur3 = cur2 ++ encodeUint64Field 1#32 u.epoch →
        PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 152 [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 w0]
          (OptProtoAuthenticatorOwn m.Block (selfPtr + 0x88#64) dq u.auth ∗ ptsToU64 (selfPtr + 0xb8#64) dq u.epoch ∗
            SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap cur3 ∗ Frame) tailPost := by
      intro cur3 hcur3
      have hrep_fin : (OptProtoAuthenticatorOwn m.Block (selfPtr + 0x88#64) dq u.auth ∗ ptsToU64 (selfPtr + 0xb8#64) dq u.epoch) ⊢
          UnchunkedKeysUnsampledPBOwn m.Block (selfPtr + 0x88#64) dq u := by
        dsimp only [UnchunkedKeysUnsampledPBOwn]; rw [ha_ep]; exact pure_sepConj_intro_left hup2 Entails.rfl
      pq_step_opt_auth_peeked deps hvf (selfPtr + 0x88#64) u.auth cur3 heq1 (by rw [hfull_eq, ← hcur3, List.length_append] at hfull_fit; omega)
      all_goals (
        rw [show cur3 ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth =
            curBs ++ encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v by rw [hcur3, ← hfull_eq]]
        refine pq_apply hrep_fin ?_; exact pq_conseq (by sep_perm) hk)
    prog_steps_block
    pq_step_u64 deps hvf cur2 1#32 0x08#8 encodeKey_1_varint u.epoch (by rw [hfull_eq] at hfull_fit; simp only [List.length_append] at hfull_fit; omega)
    all_goals exact pq_conseq (by sep_perm) (h152 _ rfl)

private theorem arm_headerSent_ok (v : V1State.Chunked.HeaderSent)
    (hvf : VecCapFacts (ab 0 + 24#64) bufPtr cap)
    (hfit : curBs.length + (encodeMessage V1State.Chunked.HeaderSent.encodeRaw 3#32 v).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.int .w64 outVecPtr]
      (ChunkedHeaderSentPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ encodeMessage V1State.Chunked.HeaderSent.encodeRaw 3#32 v) ∗ Frame) tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 101 [.int .w64 selfPtr, .int .w64 outVecPtr]
      (ChunkedHeaderSentPBOwn m.Block (selfPtr + 0x88#64) dq v ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curBs ∗ Frame) tailPost := by
  have henc_msg : encodeMessage V1State.Chunked.HeaderSent.encodeRaw 3#32 v =
      [0x1a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.HeaderSent.encodedLen v)) ++ V1State.Chunked.HeaderSent.encodeRaw v := by
    unfold encodeMessage; rw [encodeKey_3_lenDelim]; rfl
  have hmlen := encodeMessage_length V1State.Chunked.HeaderSent.encodeRaw 3#32 v ⟨by decide, by decide⟩
  have hcap63 := hvf.2.1
  have hraw : V1State.Chunked.HeaderSent.encodeRaw v = encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 v.uc ++
      encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk ++ encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingCt1 := rfl
  have hch_len_eq : (V1State.Chunked.HeaderSent.encodeRaw v).length = V1State.Chunked.HeaderSent.encodedLen v := rfl
  pq_push_byte curBs 0x1a#8 hvf
  refine pq_call_encLen (R := _) (pqOk_encLen_chHdrSent deps (selfPtr + 0x88#64) v) rfl (by rw [← hch_len_eq]; omega) (by sep_frame; exact Entails.rfl) ?_
  prog_steps_block
  refine pq_call_varint_vf deps (BitVec.ofNat 64 (V1State.Chunked.HeaderSent.encodedLen v)) (curBs ++ [0x1a#8]) hvf rfl
    (by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq, ← hch_len_eq]; omega) (by sep_frame; exact Entails.rfl) fun _ => ?_
  set cur1 := (curBs ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.HeaderSent.encodedLen v))
  have hcur1_fit : cur1.length + (V1State.Chunked.HeaderSent.encodeRaw v).length ≤ cap := by
    simp only [cur1, List.length_append, List.length_singleton, encodeVarint_length_eq, ← hch_len_eq]; omega
  dsimp only [ChunkedHeaderSentPBOwn]; refine pq_sep_pull_pure_mid fun hcp => ?_
  have ha_se : (selfPtr + 0x88#64) + 0x50#64 = selfPtr + 0xd8#64 := by rw [BitVec.add_assoc]; rfl
  have ha_rc : (selfPtr + 0x88#64) + 0x88#64 = selfPtr + 0x110#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha_se, ha_rc]
  have hb113 : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 113 [.int .w64 selfPtr, .int .w64 outVecPtr]
      (OptUnchunkedEkSentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.sendingEk ∗
        OptPolyDecoderPBOwn m.Block (selfPtr + 0x110#64) dq v.receivingCt1 ∗
        SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (cur1 ++ encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 v.uc) ∗ Frame) tailPost := by
    set cur2 := cur1 ++ encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 v.uc
    have hpack_ch : (OptUnchunkedEkSentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.sendingEk ∗
        OptPolyDecoderPBOwn m.Block (selfPtr + 0x110#64) dq v.receivingCt1) ⊢ ChunkedHeaderSentPBOwn m.Block (selfPtr + 0x88#64) dq v := by
      dsimp only [ChunkedHeaderSentPBOwn]; rw [ha_se, ha_rc]; exact pure_sepConj_intro_left hcp Entails.rfl
    have henc_c2 : curBs ++ encodeMessage V1State.Chunked.HeaderSent.encodeRaw 3#32 v =
        cur2 ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk ++ encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingCt1 := by
      rw [henc_msg, hraw]; simp only [cur2, cur1, List.append_assoc]
    have hc2_fit : cur2.length + (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk).length +
        (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingCt1).length ≤ cap := by
      have hle := hcur1_fit; rw [hraw] at hle; simp only [cur2, List.length_append] at hle ⊢; omega
    have hb115 : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 115 [.int .w64 selfPtr, .int .w64 outVecPtr]
        (OptUnchunkedEkSentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.sendingEk ∗
          OptPolyDecoderPBOwn m.Block (selfPtr + 0x110#64) dq v.receivingCt1 ∗
          SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (cur2 ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk) ∗ Frame) tailPost := by
      pq_groupA_dec_tail deps (selfPtr + 0x110#64) v.receivingCt1 hpack_ch henc_c2 hk hc2_fit
    refine wp_peek_optPolyEnc (selfPtr + 0xd8#64) dq v.sendingEk (by sep_frame; exact Entails.rfl) fun _ _ heqEnc _ hencRep => ?_
    prog_enter; prog_steps_block; refine pq_apply hencRep ?_
    pq_step_fixed_opt v.sendingEk OptPolyEncoderPBOwn heqEnc
      (fun e => pqOk_polyEnc deps (selfPtr + 0xd8#64) (ab 0 + 24#64) bufPtr e cap cur2)
      (show cur2.length + (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk).length ≤ cap by omega) hb115
  refine pq_conseq (by sep_perm : _ ⊢ OptUnchunkedEkSentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ _) ?_
  cases huc : v.uc with
  | none =>
    dsimp only [OptUnchunkedEkSentPBOwn]; refine wp_pull_ex fun tailU => wp_pull_pure fun hpU => ?_
    prog_steps_block; refine pq_condBr_true (by decide) ?_
    rw [huc] at hb113; simp only [encodeOptMessage, List.append_nil] at hb113
    have hrepU : (ptsToU64 (selfPtr + 0x88#64) dq Defs.vecNoneNicheWord ∗ ptsTo ((selfPtr + 0x88#64) + 8#64) dq tailU) ⊢
        OptUnchunkedEkSentPBOwn m.Block (selfPtr + 0x88#64) dq none := pack_ex_pure tailU hpU Entails.rfl
    refine pq_apply hrepU ?_; exact pq_conseq (by sep_perm) hb113
  | some u =>
    dsimp only [OptUnchunkedEkSentPBOwn, UnchunkedEkSentPBOwn]; refine wp_pull_pure fun hpU => ?_
    have huc_fit : cur1.length + (encodeMessage V1State.Unchunked.EkSent.encodeRaw 1#32 u).length ≤ cap := by
      have hle := hcur1_fit; rw [hraw, huc] at hle; simp only [encodeOptMessage, List.length_append] at hle; omega
    have hu_mlen := encodeMessage_length V1State.Unchunked.EkSent.encodeRaw 1#32 u ⟨by decide, by decide⟩
    have hu_len_eq : (V1State.Unchunked.EkSent.encodeRaw u).length = V1State.Unchunked.EkSent.encodedLen u := rfl
    rw [hu_len_eq] at hu_mlen
    refine pq_conseq (Entails.of_eq (sepConj_assoc _ _ _)) ?_
    refine wp_open_byteVec (selfPtr + 0x88#64) dq u.dk (by sep_frame; exact Entails.rfl) fun _ _ hdkP => ?_
    prog_steps_block; refine pq_condBr_false (bv64_cap_add1_eq_false hdkP.2.2.1) ?_
    refine pq_apply (pack_byteVec (block := m.Block) (dq := dq) hdkP) ?_
    have hrepU : (SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.dk ∗ OptProtoAuthenticatorOwn m.Block ((selfPtr + 0x88#64) + 0x18#64) dq u.auth ∗
        ptsToU64 ((selfPtr + 0x88#64) + 0x48#64) dq u.epoch) ⊢ UnchunkedEkSentPBOwn m.Block (selfPtr + 0x88#64) dq u := pure_sepConj_intro_left hpU Entails.rfl
    refine pq_apply hrepU ?_
    pq_step_uc_inline_prefix deps hvf cur1 (pqOk_encLen_ucEkSent deps (selfPtr + 0x88#64) u) (V1State.Unchunked.EkSent.encodedLen u)
    set curU := (cur1 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.EkSent.encodedLen u))
    have huc_msg_eq : cur1 ++ encodeMessage V1State.Unchunked.EkSent.encodeRaw 1#32 u =
        curU ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++ encodeBytesField 3#32 u.dk := by
      unfold encodeMessage; dsimp only; rw [encodeKey_1_lenDelim, hu_len_eq]; simp only [curU, V1State.Unchunked.EkSent.encodeRaw, List.append_assoc]
    dsimp only [UnchunkedEkSentPBOwn]; refine pq_sep_pull_pure_mid fun hpU2 => ?_
    have ha_au : (selfPtr + 0x88#64) + 0x18#64 = selfPtr + 0xa0#64 := by rw [BitVec.add_assoc]; rfl
    have ha_ep : (selfPtr + 0x88#64) + 0x48#64 = selfPtr + 0xd0#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha_au, ha_ep]
    let uMem : SepProp := SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.dk ∗ OptProtoAuthenticatorOwn m.Block (selfPtr + 0xa0#64) dq u.auth ∗ ptsToU64 (selfPtr + 0xd0#64) dq u.epoch
    have hrepackU : uMem ⊢ OptUnchunkedEkSentPBOwn m.Block (selfPtr + 0x88#64) dq (some u) := by
      dsimp only [uMem, OptUnchunkedEkSentPBOwn, UnchunkedEkSentPBOwn]; rw [ha_au, ha_ep]; exact pure_sepConj_intro_left hpU2 Entails.rfl
    have hb109 : ∀ curB, curB = curU ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth →
        PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 109 [.int .w64 selfPtr, .int .w64 outVecPtr]
          (uMem ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.sendingEk ∗ OptPolyDecoderPBOwn m.Block (selfPtr + 0x110#64) dq v.receivingCt1 ∗
            SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curB ∗ Frame) tailPost := by
      intro curB hcurB; dsimp only [uMem]
      pq_step_bytes deps hvf (selfPtr + 0x88#64) (selfPtr + 0x90#64) (selfPtr + 0x98#64) u.dk curB 3#32 0x1a#8 encodeKey_3_lenDelim
        (by rw [← List.length_append, huc_msg_eq, ← hcurB, List.length_append] at huc_fit; exact huc_fit)
      all_goals (
        have hb113' := hb113; rw [huc] at hb113'; dsimp only [encodeOptMessage] at hb113'
        rw [show curB ++ encodeBytesField 3#32 u.dk = cur1 ++ encodeMessage V1State.Unchunked.EkSent.encodeRaw 1#32 u by rw [hcurB, ← huc_msg_eq]]
        refine pq_apply hrepackU ?_ (by dsimp only [uMem]; sep_frame; exact Entails.rfl); exact pq_conseq (by sep_perm) hb113')
    have hb107 : ∀ curA, curA = curU ++ encodeUint64Field 1#32 u.epoch →
        PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 107 [.int .w64 selfPtr, .int .w64 outVecPtr]
          (uMem ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.sendingEk ∗ OptPolyDecoderPBOwn m.Block (selfPtr + 0x110#64) dq v.receivingCt1 ∗
            SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curA ∗ Frame) tailPost := by
      intro curA hcurA; dsimp only [uMem]
      pq_step_opt_auth deps hvf (selfPtr + 0xa0#64) u.auth curA (by rw [← List.length_append, huc_msg_eq, ← hcurA] at huc_fit; simp only [List.length_append] at huc_fit; omega)
      all_goals (rw [hcurA]; exact pq_conseq (by dsimp only [uMem]; sep_perm) (hb109 _ rfl))
    dsimp only [uMem] at hb107; prog_steps_block
    pq_step_u64 deps hvf curU 1#32 0x08#8 encodeKey_1_varint u.epoch (by rw [← List.length_append, huc_msg_eq] at huc_fit; simp only [List.length_append] at huc_fit; omega)
    all_goals exact pq_conseq (by sep_perm) (hb107 _ rfl)

private theorem arm_ct1Sampled_ok {w0 : BitVec 64} (v : V1State.Chunked.Ct1Sampled)
    (hvf : VecCapFacts (ab 0 + 24#64) bufPtr cap) (heqUc : (w0 + 1#64 == 0#64) = v.uc.isNone)
    (hfit : curBs.length + (encodeMessage V1State.Chunked.Ct1Sampled.encodeRaw 8#32 v).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.int .w64 outVecPtr]
      (ChunkedCt1SampledPBOwn m.Block (selfPtr + 0x80#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ encodeMessage V1State.Chunked.Ct1Sampled.encodeRaw 8#32 v) ∗ Frame) tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 121
      [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 (selfPtr + 0x80#64), .int .w64 w0]
      (ChunkedCt1SampledPBOwn m.Block (selfPtr + 0x80#64) dq v ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curBs ∗ Frame) tailPost := by
  have henc_msg : encodeMessage V1State.Chunked.Ct1Sampled.encodeRaw 8#32 v =
      [0x42#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Sampled.encodedLen v)) ++ V1State.Chunked.Ct1Sampled.encodeRaw v := by
    unfold encodeMessage; rw [show encodeKey 8#32 .lengthDelimited = [0x42#8] by decide]; rfl
  have hmlen := encodeMessage_length V1State.Chunked.Ct1Sampled.encodeRaw 8#32 v ⟨by decide, by decide⟩
  have hcap63 := hvf.2.1
  have hraw : V1State.Chunked.Ct1Sampled.encodeRaw v = encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc ++
      encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1 ++ encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingEk := rfl
  have hch_len_eq : (V1State.Chunked.Ct1Sampled.encodeRaw v).length = V1State.Chunked.Ct1Sampled.encodedLen v := rfl
  pq_push_byte curBs 0x42#8 hvf
  refine pq_call_encLen (R := _) (pqOk_encLen_chCt1Samp deps (selfPtr + 0x80#64) v) rfl (by rw [← hch_len_eq]; omega) (by sep_frame; exact Entails.rfl) ?_
  prog_steps_block
  refine pq_call_varint_vf deps (BitVec.ofNat 64 (V1State.Chunked.Ct1Sampled.encodedLen v)) (curBs ++ [0x42#8]) hvf rfl
    (by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq, ← hch_len_eq]; omega) (by sep_frame; exact Entails.rfl) fun _ => ?_
  set cur1 := (curBs ++ [0x42#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Sampled.encodedLen v))
  have hcur1_fit : cur1.length + (V1State.Chunked.Ct1Sampled.encodeRaw v).length ≤ cap := by
    simp only [cur1, List.length_append, List.length_singleton, encodeVarint_length_eq, ← hch_len_eq]; omega
  dsimp only [ChunkedCt1SampledPBOwn]; refine pq_sep_pull_pure_mid fun hcp => ?_
  have ha_se : (selfPtr + 0x80#64) + 0x80#64 = selfPtr + 0x100#64 := by rw [BitVec.add_assoc]; rfl
  have ha_re : (selfPtr + 0x80#64) + 0xb8#64 = selfPtr + 0x138#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha_se, ha_re]
  have hb124 : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 124 [.int .w64 selfPtr, .int .w64 outVecPtr]
      (OptUnchunkedCt1SentPBOwn m.Block (selfPtr + 0x80#64) dq v.uc ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0x100#64) dq v.sendingCt1 ∗
        OptPolyDecoderPBOwn m.Block (selfPtr + 0x138#64) dq v.receivingEk ∗
        SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (cur1 ++ encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc) ∗ Frame) tailPost := by
    set cur2 := cur1 ++ encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc
    have hpack_ch : (OptUnchunkedCt1SentPBOwn m.Block (selfPtr + 0x80#64) dq v.uc ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0x100#64) dq v.sendingCt1 ∗
        OptPolyDecoderPBOwn m.Block (selfPtr + 0x138#64) dq v.receivingEk) ⊢ ChunkedCt1SampledPBOwn m.Block (selfPtr + 0x80#64) dq v := by
      dsimp only [ChunkedCt1SampledPBOwn]; rw [ha_se, ha_re]; exact pure_sepConj_intro_left hcp Entails.rfl
    have henc_c2 : curBs ++ encodeMessage V1State.Chunked.Ct1Sampled.encodeRaw 8#32 v =
        cur2 ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1 ++ encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingEk := by
      rw [henc_msg, hraw]; simp only [cur2, cur1, List.append_assoc]
    have hc2_fit : cur2.length + (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1).length +
        (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingEk).length ≤ cap := by
      have hle := hcur1_fit; rw [hraw] at hle; simp only [cur2, List.length_append] at hle ⊢; omega
    have hb126 : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 126 [.int .w64 selfPtr, .int .w64 outVecPtr]
        (OptUnchunkedCt1SentPBOwn m.Block (selfPtr + 0x80#64) dq v.uc ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0x100#64) dq v.sendingCt1 ∗
          OptPolyDecoderPBOwn m.Block (selfPtr + 0x138#64) dq v.receivingEk ∗
          SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (cur2 ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1) ∗ Frame) tailPost := by
      pq_groupA_dec_tail deps (selfPtr + 0x138#64) v.receivingEk hpack_ch henc_c2 hk hc2_fit
    refine wp_peek_optPolyEnc (selfPtr + 0x100#64) dq v.sendingCt1 (by sep_frame; exact Entails.rfl) fun _ _ heqEnc _ hencRep => ?_
    prog_enter; prog_steps_block; refine pq_apply hencRep ?_
    pq_step_fixed_opt v.sendingCt1 OptPolyEncoderPBOwn heqEnc
      (fun e => pqOk_polyEnc deps (selfPtr + 0x100#64) (ab 0 + 24#64) bufPtr e cap cur2)
      (show cur2.length + (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1).length ≤ cap by omega) hb126
  prog_steps_block
  pq_step_fixed_opt v.uc OptUnchunkedCt1SentPBOwn heqUc
    (fun u => pqOk_ucCt1Sent deps (selfPtr + 0x80#64) (ab 0 + 24#64) bufPtr u cap cur1)
    (show cur1.length + (encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc).length ≤ cap by
      have hle := hcur1_fit; rw [hraw] at hle; simp only [List.length_append] at hle; omega) hb124

private theorem arm_ekSentCt1Received_ok {u1 u2 : BitVec 64} (v : V1State.Chunked.EkSentCt1Received)
    (hvf : VecCapFacts (ab 0 + 24#64) bufPtr cap)
    (hfit : curBs.length + (encodeMessage V1State.Chunked.EkSentCt1Received.encodeRaw 5#32 v).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.int .w64 outVecPtr]
      (ChunkedEkSentCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ encodeMessage V1State.Chunked.EkSentCt1Received.encodeRaw 5#32 v) ∗ Frame) tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 93 [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 u1, .int .w64 u2]
      (ChunkedEkSentCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curBs ∗ Frame) tailPost := by
  have hmlen := encodeMessage_length V1State.Chunked.EkSentCt1Received.encodeRaw 5#32 v ⟨by decide, by decide⟩; have hcap63 := hvf.2.1
  have hraw : V1State.Chunked.EkSentCt1Received.encodeRaw v = encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc ++ encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingCt2 := rfl
  let ucLen := (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc).length; let polyLen := (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingCt2).length
  have hraw_len : (V1State.Chunked.EkSentCt1Received.encodeRaw v).length = ucLen + polyLen := by rw [hraw, List.length_append]
  dsimp only [ChunkedEkSentCt1ReceivedPBOwn]; refine wp_pull_pure fun hcp => ?_
  have ha_rel : (selfPtr + 0x88#64) + 0x68#64 = selfPtr + 0xf0#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha_rel]; refine wp_peek_optUcEkSentCt1Recv (selfPtr + 0x88#64) dq v.uc (by sep_frame; exact Entails.rfl) fun wUc _ heqUc hucRep => ?_
  have hbMid : ∀ u0 : Val, PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 163 [u0, .int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wUc, .int .w64 (BitVec.ofNat 64 ucLen)]
      (OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ OptPolyDecoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.receivingCt2 ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ [0x2a#8]) ∗ Frame) tailPost := by
    intro u0; refine wp_peek_optPolyDec (selfPtr + 0xf0#64) dq v.receivingCt2 (by sep_frame; exact Entails.rfl) fun wP _ heqP _ hpRep => ?_
    have hbSum : ∀ u0' : Val, PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 209 [u0', .int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wUc, .int .w64 (selfPtr + 0xf0#64), .int .w64 wP, .int .w64 (BitVec.ofNat 64 polyLen), .int .w64 (BitVec.ofNat 64 ucLen)]
        (OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ OptPolyDecoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.receivingCt2 ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ [0x2a#8]) ∗ Frame) tailPost := by
      pq_groupC_sum deps hvf curBs 0x2a#8 (V1State.Chunked.EkSentCt1Received.encodeRaw v).length ucLen polyLen hraw_len
      set cur1 := (curBs ++ [0x2a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.EkSentCt1Received.encodeRaw v).length)
      have henc_msg : curBs ++ encodeMessage V1State.Chunked.EkSentCt1Received.encodeRaw 5#32 v = cur1 ++ V1State.Chunked.EkSentCt1Received.encodeRaw v := by unfold encodeMessage; rw [show encodeKey 5#32 .lengthDelimited = [0x2a#8] by decide]; simp only [cur1, List.append_assoc]
      have hcur1_fit : cur1.length + (V1State.Chunked.EkSentCt1Received.encodeRaw v).length ≤ cap := by simp only [cur1, List.length_append, List.length_singleton, encodeVarint_length_eq]; omega
      have hbTail : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 212 [.int .w64 outVecPtr, .int .w64 (selfPtr + 0xf0#64), .int .w64 wP]
          (OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ OptPolyDecoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.receivingCt2 ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (cur1 ++ encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc) ∗ Frame) tailPost := by
        have hpack_ch : (OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ OptPolyDecoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.receivingCt2) ⊢ ChunkedEkSentCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v := by dsimp only [ChunkedEkSentCt1ReceivedPBOwn]; rw [ha_rel]; exact pure_sepConj_intro_left hcp Entails.rfl
        pq_step_poly_tail v.receivingCt2 OptPolyDecoderPBOwn heqP hpack_ch henc_msg hraw hk hcur1_fit
          (fun _ hf => b261_polyDec_ok deps (tag := 3#32) (by decide) (by decide) (by decide) hf)
      prog_steps_block
      pq_step_fixed_opt v.uc OptUnchunkedEkSentCt1ReceivedPBOwn heqUc
        (fun u => pqOk_ucEkCt1 deps (selfPtr + 0x88#64) (ab 0 + 24#64) bufPtr u cap cur1)
        (show cur1.length + (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc).length ≤ cap by have hle := hcur1_fit; rw [hraw, List.length_append] at hle; omega) hbTail
    prog_enter; prog_steps_block
    pq_measure_opt_none v.receivingCt2 OptPolyDecoderPBOwn heqP hpRep polyLen PolynomialDecoder.encodeRaw PolynomialDecoder.encodedLen 3#32 (fun p => pqOk_encLen_polyDec deps (selfPtr + 0xf0#64) p) hbSum
  pq_push_byte curBs 0x2a#8 hvf
  pq_measure_opt_none v.uc OptUnchunkedEkSentCt1ReceivedPBOwn heqUc hucRep ucLen V1State.Unchunked.EkSentCt1Received.encodeRaw V1State.Unchunked.EkSentCt1Received.encodedLen 1#32 (fun u => pqOk_encLen_ucEkCt1 deps (selfPtr + 0x88#64) u) hbMid

private theorem arm_ct1Acknowledged_ok {u1 u2 : BitVec 64} (v : V1State.Chunked.Ct1Acknowledged)
    (hvf : VecCapFacts (ab 0 + 24#64) bufPtr cap)
    (hfit : curBs.length + (encodeMessage V1State.Chunked.Ct1Acknowledged.encodeRaw 10#32 v).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.int .w64 outVecPtr]
      (ChunkedCt1AcknowledgedPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ encodeMessage V1State.Chunked.Ct1Acknowledged.encodeRaw 10#32 v) ∗ Frame) tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 97 [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 u1, .int .w64 u2]
      (ChunkedCt1AcknowledgedPBOwn m.Block (selfPtr + 0x88#64) dq v ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curBs ∗ Frame) tailPost := by
  have hmlen := encodeMessage_length V1State.Chunked.Ct1Acknowledged.encodeRaw 10#32 v ⟨by decide, by decide⟩; have hcap63 := hvf.2.1
  have hraw : V1State.Chunked.Ct1Acknowledged.encodeRaw v = encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc ++ encodeOptMessage PolynomialDecoder.encodeRaw 2#32 v.receivingEk := rfl
  let ucLen := (encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc).length; let polyLen := (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 v.receivingEk).length
  have hraw_len : (V1State.Chunked.Ct1Acknowledged.encodeRaw v).length = ucLen + polyLen := by rw [hraw, List.length_append]
  dsimp only [ChunkedCt1AcknowledgedPBOwn]; refine wp_pull_pure fun hcp => ?_
  have ha_rel : (selfPtr + 0x88#64) + 0x80#64 = selfPtr + 0x108#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha_rel]; refine wp_peek_optUcCt1Sent (selfPtr + 0x88#64) dq v.uc (by sep_frame; exact Entails.rfl) fun wUc _ heqUc hucRep => ?_
  have hbMid : ∀ u0 : Val, PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 167 [u0, .int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wUc, .int .w64 (BitVec.ofNat 64 ucLen), .int .w64 u2]
      (OptUnchunkedCt1SentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ OptPolyDecoderPBOwn m.Block (selfPtr + 0x108#64) dq v.receivingEk ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ [0x52#8]) ∗ Frame) tailPost := by
    intro u0; refine wp_peek_optPolyDec (selfPtr + 0x108#64) dq v.receivingEk (by sep_frame; exact Entails.rfl) fun wP _ heqP _ hpRep => ?_
    have hbSum : ∀ u0' : Val, PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 215 [u0', .int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wUc, .int .w64 wP, .int .w64 (BitVec.ofNat 64 ucLen), .int .w64 (BitVec.ofNat 64 polyLen)]
        (OptUnchunkedCt1SentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ OptPolyDecoderPBOwn m.Block (selfPtr + 0x108#64) dq v.receivingEk ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ [0x52#8]) ∗ Frame) tailPost := by
      pq_groupC_sum deps hvf curBs 0x52#8 (V1State.Chunked.Ct1Acknowledged.encodeRaw v).length ucLen polyLen hraw_len
      set cur1 := (curBs ++ [0x52#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Acknowledged.encodeRaw v).length)
      have henc_msg : curBs ++ encodeMessage V1State.Chunked.Ct1Acknowledged.encodeRaw 10#32 v = cur1 ++ V1State.Chunked.Ct1Acknowledged.encodeRaw v := by unfold encodeMessage; rw [show encodeKey 10#32 .lengthDelimited = [0x52#8] by decide]; simp only [cur1, List.append_assoc]
      have hcur1_fit : cur1.length + (V1State.Chunked.Ct1Acknowledged.encodeRaw v).length ≤ cap := by simp only [cur1, List.length_append, List.length_singleton, encodeVarint_length_eq]; omega
      have hbTail : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 218 [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wP]
          (OptUnchunkedCt1SentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ OptPolyDecoderPBOwn m.Block (selfPtr + 0x108#64) dq v.receivingEk ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (cur1 ++ encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc) ∗ Frame) tailPost := by
        have hpack_ch : (OptUnchunkedCt1SentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ OptPolyDecoderPBOwn m.Block (selfPtr + 0x108#64) dq v.receivingEk) ⊢ ChunkedCt1AcknowledgedPBOwn m.Block (selfPtr + 0x88#64) dq v := by dsimp only [ChunkedCt1AcknowledgedPBOwn]; rw [ha_rel]; exact pure_sepConj_intro_left hcp Entails.rfl
        pq_step_poly_tail v.receivingEk OptPolyDecoderPBOwn heqP hpack_ch henc_msg hraw hk hcur1_fit (fun _ hf => b220_polyDec_ok deps hf)
      prog_steps_block
      pq_step_fixed_opt v.uc OptUnchunkedCt1SentPBOwn heqUc
        (fun u => pqOk_ucCt1Sent deps (selfPtr + 0x88#64) (ab 0 + 24#64) bufPtr u cap cur1)
        (show cur1.length + (encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc).length ≤ cap by have hle := hcur1_fit; rw [hraw, List.length_append] at hle; omega) hbTail
    prog_enter; prog_steps_block
    pq_measure_opt_none v.receivingEk OptPolyDecoderPBOwn heqP hpRep polyLen PolynomialDecoder.encodeRaw PolynomialDecoder.encodedLen 2#32 (fun p => pqOk_encLen_polyDec deps (selfPtr + 0x108#64) p) hbSum
  pq_push_byte curBs 0x52#8 hvf
  pq_measure_opt_none v.uc OptUnchunkedCt1SentPBOwn heqUc hucRep ucLen V1State.Unchunked.Ct1Sent.encodeRaw V1State.Unchunked.Ct1Sent.encodedLen 1#32 (fun u => pqOk_encLen_ucCt1Sent deps (selfPtr + 0x88#64) u) hbMid

private theorem arm_ct1Received_ok {u1 u2 : BitVec 64} (v : V1State.Chunked.Ct1Received)
    (hvf : VecCapFacts (ab 0 + 24#64) bufPtr cap)
    (hfit : curBs.length + (encodeMessage V1State.Chunked.Ct1Received.encodeRaw 4#32 v).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.int .w64 outVecPtr]
      (ChunkedCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ encodeMessage V1State.Chunked.Ct1Received.encodeRaw 4#32 v) ∗ Frame) tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 117 [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 u1, .int .w64 u2]
      (ChunkedCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curBs ∗ Frame) tailPost := by
  have hmlen := encodeMessage_length V1State.Chunked.Ct1Received.encodeRaw 4#32 v ⟨by decide, by decide⟩; have hcap63 := hvf.2.1
  have hraw : V1State.Chunked.Ct1Received.encodeRaw v = encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk := rfl
  let ucLen := (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc).length; let polyLen := (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk).length
  have hraw_len : (V1State.Chunked.Ct1Received.encodeRaw v).length = ucLen + polyLen := by rw [hraw, List.length_append]
  dsimp only [ChunkedCt1ReceivedPBOwn]; refine wp_pull_pure fun hcp => ?_
  have ha_rel : (selfPtr + 0x88#64) + 0x68#64 = selfPtr + 0xf0#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha_rel]; refine wp_peek_optUcEkSentCt1Recv (selfPtr + 0x88#64) dq v.uc (by sep_frame; exact Entails.rfl) fun wUc _ heqUc hucRep => ?_
  have hbMid : ∀ u0 : Val, PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 171 [u0, .int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wUc, .int .w64 (BitVec.ofNat 64 ucLen)]
      (OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.sendingEk ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ [0x22#8]) ∗ Frame) tailPost := by
    intro u0; refine wp_peek_optPolyEnc (selfPtr + 0xf0#64) dq v.sendingEk (by sep_frame; exact Entails.rfl) fun wP _ heqP hneP hpRep => ?_
    have hbSum : ∀ u0' : Val, PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 222 [u0', .int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wUc, .int .w64 (selfPtr + 0xf0#64), .int .w64 wP, .int .w64 (BitVec.ofNat 64 polyLen), .int .w64 (BitVec.ofNat 64 ucLen)]
        (OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.sendingEk ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ [0x22#8]) ∗ Frame) tailPost := by
      pq_groupC_sum deps hvf curBs 0x22#8 (V1State.Chunked.Ct1Received.encodeRaw v).length ucLen polyLen hraw_len
      set cur1 := (curBs ++ [0x22#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Received.encodeRaw v).length)
      have henc_msg : curBs ++ encodeMessage V1State.Chunked.Ct1Received.encodeRaw 4#32 v = cur1 ++ V1State.Chunked.Ct1Received.encodeRaw v := by unfold encodeMessage; rw [encodeKey_4_lenDelim]; simp only [cur1, List.append_assoc]
      have hcur1_fit : cur1.length + (V1State.Chunked.Ct1Received.encodeRaw v).length ≤ cap := by simp only [cur1, List.length_append, List.length_singleton, encodeVarint_length_eq]; omega
      have hbTail : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 225 [.int .w64 outVecPtr, .int .w64 (selfPtr + 0xf0#64), .int .w64 wP]
          (OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.sendingEk ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (cur1 ++ encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc) ∗ Frame) tailPost := by
        have hpack_ch : (OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.sendingEk) ⊢ ChunkedCt1ReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v := by dsimp only [ChunkedCt1ReceivedPBOwn]; rw [ha_rel]; exact pure_sepConj_intro_left hcp Entails.rfl
        pq_step_poly_tail_isSome v.sendingEk OptPolyEncoderPBOwn hneP hpack_ch henc_msg hraw hk hcur1_fit (fun _ hf => b286_polyEnc_ok deps hf)
      prog_steps_block
      pq_step_fixed_opt v.uc OptUnchunkedEkSentCt1ReceivedPBOwn heqUc
        (fun u => pqOk_ucEkCt1 deps (selfPtr + 0x88#64) (ab 0 + 24#64) bufPtr u cap cur1)
        (show cur1.length + (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc).length ≤ cap by have hle := hcur1_fit; rw [hraw, List.length_append] at hle; omega) hbTail
    prog_enter; prog_steps_block
    pq_measure_opt_none v.sendingEk OptPolyEncoderPBOwn heqP hpRep polyLen PolynomialEncoder.encodeRaw PolynomialEncoder.encodedLen 2#32 (fun p => pqOk_encLen_polyEnc deps (selfPtr + 0xf0#64) p) hbSum
  pq_push_byte curBs 0x22#8 hvf
  pq_measure_opt_none v.uc OptUnchunkedEkSentCt1ReceivedPBOwn heqUc hucRep ucLen V1State.Unchunked.EkSentCt1Received.encodeRaw V1State.Unchunked.EkSentCt1Received.encodedLen 1#32 (fun u => pqOk_encLen_ucEkCt1 deps (selfPtr + 0x88#64) u) hbMid

private theorem arm_noHeaderReceived_ok {u1 : BitVec 64} (v : V1State.Chunked.NoHeaderReceived)
    (hvf : VecCapFacts (ab 0 + 24#64) bufPtr cap)
    (hfit : curBs.length + (encodeMessage V1State.Chunked.NoHeaderReceived.encodeRaw 6#32 v).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.int .w64 outVecPtr]
      (ChunkedNoHeaderReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ encodeMessage V1State.Chunked.NoHeaderReceived.encodeRaw 6#32 v) ∗ Frame) tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 133 [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 u1]
      (ChunkedNoHeaderReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curBs ∗ Frame) tailPost := by
  have hmlen := encodeMessage_length V1State.Chunked.NoHeaderReceived.encodeRaw 6#32 v ⟨by decide, by decide⟩; have hcap63 := hvf.2.1
  have hraw : V1State.Chunked.NoHeaderReceived.encodeRaw v = encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 v.uc ++ encodeOptMessage PolynomialDecoder.encodeRaw 2#32 v.receivingHdr := rfl
  let ucLen := (encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 v.uc).length; let polyLen := (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 v.receivingHdr).length
  have hraw_len : (V1State.Chunked.NoHeaderReceived.encodeRaw v).length = ucLen + polyLen := by rw [hraw, List.length_append]
  dsimp only [ChunkedNoHeaderReceivedPBOwn]; refine wp_pull_pure fun hcp => ?_
  have ha_rel : (selfPtr + 0x88#64) + 0x28#64 = selfPtr + 0xb0#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha_rel]; refine wp_peek_optUcNoHdrRecv (selfPtr + 0xb0#64) dq v.uc (by sep_frame; exact Entails.rfl) fun wUc _ hne2Uc heq2Uc heq1Auth hucRep => ?_
  have hbMid : ∀ u0 : Val, PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 155 [u0, .int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wUc, .int .w64 (selfPtr + 0xb0#64), .int .w64 (BitVec.ofNat 64 ucLen)]
      (OptUnchunkedNoHeaderReceivedPBOwn m.Block (selfPtr + 0xb0#64) dq v.uc ∗ OptPolyDecoderPBOwn m.Block (selfPtr + 0x88#64) dq v.receivingHdr ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ [0x32#8]) ∗ Frame) tailPost := by
    intro u0; refine wp_peek_optPolyDec (selfPtr + 0x88#64) dq v.receivingHdr (by sep_frame; exact Entails.rfl) fun wP _ heqP _ hpRep => ?_
    have hbSum : ∀ u0' : Val, PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 187 [u0', .int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wUc, .int .w64 (selfPtr + 0xb0#64), .int .w64 wP, .int .w64 (BitVec.ofNat 64 polyLen), .int .w64 (BitVec.ofNat 64 ucLen)]
        (OptUnchunkedNoHeaderReceivedPBOwn m.Block (selfPtr + 0xb0#64) dq v.uc ∗ OptPolyDecoderPBOwn m.Block (selfPtr + 0x88#64) dq v.receivingHdr ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ [0x32#8]) ∗ Frame) tailPost := by
      pq_groupC_sum deps hvf curBs 0x32#8 (V1State.Chunked.NoHeaderReceived.encodeRaw v).length ucLen polyLen hraw_len
      set cur1 := (curBs ++ [0x32#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.NoHeaderReceived.encodeRaw v).length)
      have henc_msg : curBs ++ encodeMessage V1State.Chunked.NoHeaderReceived.encodeRaw 6#32 v = cur1 ++ V1State.Chunked.NoHeaderReceived.encodeRaw v := by unfold encodeMessage; rw [show encodeKey 6#32 .lengthDelimited = [0x32#8] by decide]; simp only [cur1, List.append_assoc]
      have hcur1_fit : cur1.length + (V1State.Chunked.NoHeaderReceived.encodeRaw v).length ≤ cap := by simp only [cur1, List.length_append, List.length_singleton, encodeVarint_length_eq]; omega
      have hbTail : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 195 [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wP]
          (OptUnchunkedNoHeaderReceivedPBOwn m.Block (selfPtr + 0xb0#64) dq v.uc ∗ OptPolyDecoderPBOwn m.Block (selfPtr + 0x88#64) dq v.receivingHdr ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (cur1 ++ encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 v.uc) ∗ Frame) tailPost := by
        have hpack_ch : (OptUnchunkedNoHeaderReceivedPBOwn m.Block (selfPtr + 0xb0#64) dq v.uc ∗ OptPolyDecoderPBOwn m.Block (selfPtr + 0x88#64) dq v.receivingHdr) ⊢ ChunkedNoHeaderReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v := by dsimp only [ChunkedNoHeaderReceivedPBOwn]; rw [ha_rel]; refine pure_sepConj_intro_left hcp (by sep_perm)
        pq_step_poly_tail v.receivingHdr OptPolyDecoderPBOwn heqP hpack_ch henc_msg hraw hk hcur1_fit (fun _ hf => b220_polyDec_ok deps hf)
      pq_groupC_uc_branch v.uc heq2Uc hbTail; rename_i u huc
      have heqAuth := heq1Auth u huc
      have huc_fit : cur1.length + (encodeMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 u).length ≤ cap := by
        have hle := hcur1_fit; rw [hraw, huc] at hle; simp only [encodeOptMessage, List.length_append] at hle; omega
      have hu_mlen := encodeMessage_length V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 u ⟨by decide, by decide⟩
      have hu_len_eq : (V1State.Unchunked.NoHeaderReceived.encodeRaw u).length = V1State.Unchunked.NoHeaderReceived.encodedLen u := rfl
      rw [hu_len_eq] at hu_mlen; dsimp only [OptUnchunkedNoHeaderReceivedPBOwn]
      pq_step_uc_inline_prefix deps hvf cur1 (pqOk_encLen_ucNoHdrRecv deps (selfPtr + 0xb0#64) u) (V1State.Unchunked.NoHeaderReceived.encodedLen u)
      set curU := (cur1 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.NoHeaderReceived.encodedLen u))
      have huc_msg_eq : cur1 ++ encodeMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 u =
          curU ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth := by
        unfold encodeMessage; dsimp only; rw [encodeKey_1_lenDelim, hu_len_eq]; simp only [curU, V1State.Unchunked.NoHeaderReceived.encodeRaw, List.append_assoc]
      refine pq_conseq (by sep_perm : _ ⊢ UnchunkedNoHeaderReceivedPBOwn m.Block (selfPtr + 0xb0#64) dq u ∗ _) ?_
      dsimp only [UnchunkedNoHeaderReceivedPBOwn]; refine wp_pull_pure fun hpU => ?_
      have ha_ep : (selfPtr + 0xb0#64) + 0x30#64 = selfPtr + 0xe0#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha_ep]
      have hbAuth : ∀ curA, curA = curU ++ encodeUint64Field 1#32 u.epoch →
          PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 193
            [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wUc, .int .w64 (selfPtr + 0xb0#64), .int .w64 wP]
            (OptPolyDecoderPBOwn m.Block (selfPtr + 0x88#64) dq v.receivingHdr ∗ OptProtoAuthenticatorOwn m.Block (selfPtr + 0xb0#64) dq u.auth ∗
              ptsToU64 (selfPtr + 0xe0#64) dq u.epoch ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curA ∗ Frame) tailPost := by
        intro curA hcurA
        have hpack_u : (OptProtoAuthenticatorOwn m.Block (selfPtr + 0xb0#64) dq u.auth ∗ ptsToU64 (selfPtr + 0xe0#64) dq u.epoch) ⊢
            OptUnchunkedNoHeaderReceivedPBOwn m.Block (selfPtr + 0xb0#64) dq (some u) := by
          dsimp only [OptUnchunkedNoHeaderReceivedPBOwn, UnchunkedNoHeaderReceivedPBOwn]; rw [ha_ep]; exact pure_sepConj_intro_left hpU Entails.rfl
        pq_step_opt_auth_peeked deps hvf (selfPtr + 0xb0#64) u.auth curA heqAuth (by rw [← List.length_append, huc_msg_eq, ← hcurA, List.length_append] at huc_fit; omega)
        all_goals (
          have hbTail' := hbTail; rw [‹v.uc = some u›] at hbTail'; dsimp only [encodeOptMessage] at hbTail'
          rw [show curA ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth = cur1 ++ encodeMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 u by rw [hcurA, ← huc_msg_eq]]
          refine pq_apply hpack_u ?_; exact pq_conseq (by sep_perm) hbTail')
      prog_steps_block
      pq_step_u64 deps hvf curU 1#32 0x08#8 encodeKey_1_varint u.epoch (by rw [← List.length_append, huc_msg_eq] at huc_fit; simp only [List.length_append] at huc_fit; omega)
      all_goals exact pq_conseq (by sep_perm) (hbAuth _ rfl)
    prog_enter; prog_steps_block
    pq_measure_opt_none v.receivingHdr OptPolyDecoderPBOwn heqP hpRep polyLen PolynomialDecoder.encodeRaw PolynomialDecoder.encodedLen 2#32 (fun p => pqOk_encLen_polyDec deps (selfPtr + 0x88#64) p) hbSum
  pq_push_byte curBs 0x32#8 hvf
  pq_measure_opt_some v.uc OptUnchunkedNoHeaderReceivedPBOwn hne2Uc hucRep ucLen V1State.Unchunked.NoHeaderReceived.encodeRaw V1State.Unchunked.NoHeaderReceived.encodedLen 1#32 (fun u => pqOk_encLen_ucNoHdrRecv deps (selfPtr + 0xb0#64) u) hbMid

private theorem arm_ct2Sampled_ok {u1 : BitVec 64} (v : V1State.Chunked.Ct2Sampled)
    (hvf : VecCapFacts (ab 0 + 24#64) bufPtr cap)
    (hfit : curBs.length + (encodeMessage V1State.Chunked.Ct2Sampled.encodeRaw 11#32 v).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.int .w64 outVecPtr]
      (ChunkedCt2SampledPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ encodeMessage V1State.Chunked.Ct2Sampled.encodeRaw 11#32 v) ∗ Frame) tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 140 [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 u1]
      (ChunkedCt2SampledPBOwn m.Block (selfPtr + 0x88#64) dq v ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curBs ∗ Frame) tailPost := by
  have hmlen := encodeMessage_length V1State.Chunked.Ct2Sampled.encodeRaw 11#32 v ⟨by decide, by decide⟩; have hcap63 := hvf.2.1
  have hraw : V1State.Chunked.Ct2Sampled.encodeRaw v = encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 v.uc ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt2 := rfl
  let ucLen := (encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 v.uc).length; let polyLen := (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt2).length
  have hraw_len : (V1State.Chunked.Ct2Sampled.encodeRaw v).length = ucLen + polyLen := by rw [hraw, List.length_append]
  dsimp only [ChunkedCt2SampledPBOwn]; refine wp_pull_pure fun hcp => ?_
  have ha_rel : (selfPtr + 0x88#64) + 0x38#64 = selfPtr + 0xc0#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha_rel]; refine wp_peek_optUcCt2Sent (selfPtr + 0xc0#64) dq v.uc (by sep_frame; exact Entails.rfl) fun wUc _ hne2Uc heq2Uc heq1Auth hucRep => ?_
  have hbMid : ∀ u0 : Val, PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 159 [u0, .int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wUc, .int .w64 (selfPtr + 0xc0#64), .int .w64 (BitVec.ofNat 64 ucLen)]
      (OptUnchunkedCt2SentPBOwn m.Block (selfPtr + 0xc0#64) dq v.uc ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0x88#64) dq v.sendingCt2 ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ [0x5a#8]) ∗ Frame) tailPost := by
    intro u0; refine wp_peek_optPolyEnc (selfPtr + 0x88#64) dq v.sendingCt2 (by sep_frame; exact Entails.rfl) fun wP _ heqP _ hpRep => ?_
    have hbSum : ∀ u0' : Val, PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 198 [u0', .int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wUc, .int .w64 (selfPtr + 0xc0#64), .int .w64 wP, .int .w64 (BitVec.ofNat 64 polyLen), .int .w64 (BitVec.ofNat 64 ucLen)]
        (OptUnchunkedCt2SentPBOwn m.Block (selfPtr + 0xc0#64) dq v.uc ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0x88#64) dq v.sendingCt2 ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ [0x5a#8]) ∗ Frame) tailPost := by
      pq_groupC_sum deps hvf curBs 0x5a#8 (V1State.Chunked.Ct2Sampled.encodeRaw v).length ucLen polyLen hraw_len
      set cur1 := (curBs ++ [0x5a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct2Sampled.encodeRaw v).length)
      have henc_msg : curBs ++ encodeMessage V1State.Chunked.Ct2Sampled.encodeRaw 11#32 v = cur1 ++ V1State.Chunked.Ct2Sampled.encodeRaw v := by unfold encodeMessage; rw [show encodeKey 11#32 .lengthDelimited = [0x5a#8] by decide]; simp only [cur1, List.append_assoc]
      have hcur1_fit : cur1.length + (V1State.Chunked.Ct2Sampled.encodeRaw v).length ≤ cap := by simp only [cur1, List.length_append, List.length_singleton, encodeVarint_length_eq]; omega
      have hbTail : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 206 [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wP]
          (OptUnchunkedCt2SentPBOwn m.Block (selfPtr + 0xc0#64) dq v.uc ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0x88#64) dq v.sendingCt2 ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (cur1 ++ encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 v.uc) ∗ Frame) tailPost := by
        have hpack_ch : (OptUnchunkedCt2SentPBOwn m.Block (selfPtr + 0xc0#64) dq v.uc ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0x88#64) dq v.sendingCt2) ⊢ ChunkedCt2SampledPBOwn m.Block (selfPtr + 0x88#64) dq v := by dsimp only [ChunkedCt2SampledPBOwn]; rw [ha_rel]; refine pure_sepConj_intro_left hcp (by sep_perm)
        pq_step_poly_tail v.sendingCt2 OptPolyEncoderPBOwn heqP hpack_ch henc_msg hraw hk hcur1_fit (fun _ hf => b285_polyEnc_ok deps hf)
      pq_groupC_uc_branch v.uc heq2Uc hbTail; rename_i u huc
      have heqAuth := heq1Auth u huc
      have huc_fit : cur1.length + (encodeMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 u).length ≤ cap := by
        have hle := hcur1_fit; rw [hraw, huc] at hle; simp only [encodeOptMessage, List.length_append] at hle; omega
      have hu_mlen := encodeMessage_length V1State.Unchunked.Ct2Sent.encodeRaw 1#32 u ⟨by decide, by decide⟩
      have hu_len_eq : (V1State.Unchunked.Ct2Sent.encodeRaw u).length = V1State.Unchunked.Ct2Sent.encodedLen u := rfl
      rw [hu_len_eq] at hu_mlen; dsimp only [OptUnchunkedCt2SentPBOwn]
      pq_step_uc_inline_prefix deps hvf cur1 (pqOk_encLen_ucCt2Sent deps (selfPtr + 0xc0#64) u) (V1State.Unchunked.Ct2Sent.encodedLen u)
      set curU := (cur1 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.Ct2Sent.encodedLen u))
      have huc_msg_eq : cur1 ++ encodeMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 u =
          curU ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth := by
        unfold encodeMessage; dsimp only; rw [encodeKey_1_lenDelim, hu_len_eq]; simp only [curU, V1State.Unchunked.Ct2Sent.encodeRaw, List.append_assoc]
      refine pq_conseq (by sep_perm : _ ⊢ UnchunkedCt2SentPBOwn m.Block (selfPtr + 0xc0#64) dq u ∗ _) ?_
      dsimp only [UnchunkedCt2SentPBOwn]; refine wp_pull_pure fun hpU => ?_
      have ha_ep : (selfPtr + 0xc0#64) + 0x30#64 = selfPtr + 0xf0#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha_ep]
      have hbAuth : ∀ curA, curA = curU ++ encodeUint64Field 1#32 u.epoch →
          PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 204
            [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wUc, .int .w64 (selfPtr + 0xc0#64), .int .w64 wP]
            (OptPolyEncoderPBOwn m.Block (selfPtr + 0x88#64) dq v.sendingCt2 ∗ OptProtoAuthenticatorOwn m.Block (selfPtr + 0xc0#64) dq u.auth ∗
              ptsToU64 (selfPtr + 0xf0#64) dq u.epoch ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curA ∗ Frame) tailPost := by
        intro curA hcurA
        have hpack_u : (OptProtoAuthenticatorOwn m.Block (selfPtr + 0xc0#64) dq u.auth ∗ ptsToU64 (selfPtr + 0xf0#64) dq u.epoch) ⊢
            OptUnchunkedCt2SentPBOwn m.Block (selfPtr + 0xc0#64) dq (some u) := by
          dsimp only [OptUnchunkedCt2SentPBOwn, UnchunkedCt2SentPBOwn]; rw [ha_ep]; exact pure_sepConj_intro_left hpU Entails.rfl
        pq_step_opt_auth_peeked deps hvf (selfPtr + 0xc0#64) u.auth curA heqAuth (by rw [← List.length_append, huc_msg_eq, ← hcurA, List.length_append] at huc_fit; omega)
        all_goals (
          have hbTail' := hbTail; rw [‹v.uc = some u›] at hbTail'; dsimp only [encodeOptMessage] at hbTail'
          rw [show curA ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth = cur1 ++ encodeMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 u by rw [hcurA, ← huc_msg_eq]]
          refine pq_apply hpack_u ?_; exact pq_conseq (by sep_perm) hbTail')
      prog_steps_block
      pq_step_u64 deps hvf curU 1#32 0x08#8 encodeKey_1_varint u.epoch (by rw [← List.length_append, huc_msg_eq] at huc_fit; simp only [List.length_append] at huc_fit; omega)
      all_goals exact pq_conseq (by sep_perm) (hbAuth _ rfl)
    prog_enter; prog_steps_block
    pq_measure_opt_none v.sendingCt2 OptPolyEncoderPBOwn heqP hpRep polyLen PolynomialEncoder.encodeRaw PolynomialEncoder.encodedLen 2#32 (fun p => pqOk_encLen_polyEnc deps (selfPtr + 0x88#64) p) hbSum
  pq_push_byte curBs 0x5a#8 hvf
  pq_measure_opt_some v.uc OptUnchunkedCt2SentPBOwn hne2Uc hucRep ucLen V1State.Unchunked.Ct2Sent.encodeRaw V1State.Unchunked.Ct2Sent.encodedLen 1#32 (fun u => pqOk_encLen_ucCt2Sent deps (selfPtr + 0xc0#64) u) hbMid

private theorem arm_headerReceived_ok {u1 u2 : BitVec 64} (v : V1State.Chunked.HeaderReceived)
    (hvf : VecCapFacts (ab 0 + 24#64) bufPtr cap)
    (hfit : curBs.length + (encodeMessage V1State.Chunked.HeaderReceived.encodeRaw 7#32 v).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.int .w64 outVecPtr]
      (ChunkedHeaderReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ encodeMessage V1State.Chunked.HeaderReceived.encodeRaw 7#32 v) ∗ Frame) tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 136 [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 u1, .int .w64 u2]
      (ChunkedHeaderReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curBs ∗ Frame) tailPost := by
  have hmlen := encodeMessage_length V1State.Chunked.HeaderReceived.encodeRaw 7#32 v ⟨by decide, by decide⟩; have hcap63 := hvf.2.1
  have hraw : V1State.Chunked.HeaderReceived.encodeRaw v = encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 v.uc ++ encodeOptMessage PolynomialDecoder.encodeRaw 2#32 v.receivingEk := rfl
  let ucLen := (encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 v.uc).length; let polyLen := (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 v.receivingEk).length
  have hraw_len : (V1State.Chunked.HeaderReceived.encodeRaw v).length = ucLen + polyLen := by rw [hraw, List.length_append]
  dsimp only [ChunkedHeaderReceivedPBOwn]; refine wp_pull_pure fun hcp => ?_
  have ha_rel : (selfPtr + 0x88#64) + 0x50#64 = selfPtr + 0xd8#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha_rel]; refine wp_peek_optUcHdrRecv (selfPtr + 0x88#64) dq v.uc (by sep_frame; exact Entails.rfl) fun wUc _ heqUc hucRep => ?_
  have hbMid : ∀ u0 : Val, PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 179 [u0, .int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wUc, .int .w64 (BitVec.ofNat 64 ucLen)]
      (OptUnchunkedHeaderReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ OptPolyDecoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.receivingEk ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ [0x3a#8]) ∗ Frame) tailPost := by
    intro u0; refine wp_peek_optPolyDec (selfPtr + 0xd8#64) dq v.receivingEk (by sep_frame; exact Entails.rfl) fun wP _ heqP _ hpRep => ?_
    have hbSum : ∀ u0' : Val, PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 247 [u0', .int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wP, .int .w64 (selfPtr + 0xd8#64), .int .w64 wUc, .int .w64 (BitVec.ofNat 64 polyLen), .int .w64 (BitVec.ofNat 64 ucLen)]
        (OptUnchunkedHeaderReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ OptPolyDecoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.receivingEk ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ [0x3a#8]) ∗ Frame) tailPost := by
      pq_groupC_sum deps hvf curBs 0x3a#8 (V1State.Chunked.HeaderReceived.encodeRaw v).length ucLen polyLen hraw_len
      set cur1 := (curBs ++ [0x3a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.HeaderReceived.encodeRaw v).length)
      have henc_msg : curBs ++ encodeMessage V1State.Chunked.HeaderReceived.encodeRaw 7#32 v = cur1 ++ V1State.Chunked.HeaderReceived.encodeRaw v := by unfold encodeMessage; rw [show encodeKey 7#32 .lengthDelimited = [0x3a#8] by decide]; simp only [cur1, List.append_assoc]
      have hcur1_fit : cur1.length + (V1State.Chunked.HeaderReceived.encodeRaw v).length ≤ cap := by simp only [cur1, List.length_append, List.length_singleton, encodeVarint_length_eq]; omega
      have hbTail : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 259 [.int .w64 outVecPtr, .int .w64 wP, .int .w64 (selfPtr + 0xd8#64)]
          (OptUnchunkedHeaderReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ OptPolyDecoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.receivingEk ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (cur1 ++ encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 v.uc) ∗ Frame) tailPost := by
        have hpack_ch : (OptUnchunkedHeaderReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ OptPolyDecoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.receivingEk) ⊢ ChunkedHeaderReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v := by dsimp only [ChunkedHeaderReceivedPBOwn]; rw [ha_rel]; exact pure_sepConj_intro_left hcp Entails.rfl
        pq_step_poly_tail v.receivingEk OptPolyDecoderPBOwn heqP hpack_ch henc_msg hraw hk hcur1_fit
          (fun _ hf => b261_polyDec_ok deps (tag := 2#32) (by decide) (by decide) (by decide) hf)
      pq_groupC_uc_branch v.uc heqUc hbTail; rename_i u huc
      have huc_fit : cur1.length + (encodeMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 u).length ≤ cap := by
        have hle := hcur1_fit; rw [hraw, huc] at hle; simp only [encodeOptMessage, List.length_append] at hle; omega
      have hu_mlen := encodeMessage_length V1State.Unchunked.HeaderReceived.encodeRaw 1#32 u ⟨by decide, by decide⟩
      have hu_len_eq : (V1State.Unchunked.HeaderReceived.encodeRaw u).length = V1State.Unchunked.HeaderReceived.encodedLen u := rfl
      rw [hu_len_eq] at hu_mlen; dsimp only [OptUnchunkedHeaderReceivedPBOwn]
      pq_step_uc_inline_prefix deps hvf cur1 (pqOk_encLen_ucHdrRecv deps (selfPtr + 0x88#64) u) (V1State.Unchunked.HeaderReceived.encodedLen u)
      set curU := (cur1 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.HeaderReceived.encodedLen u))
      have huc_msg_eq : cur1 ++ encodeMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 u =
          curU ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++ encodeBytesField 3#32 u.hdr := by
        unfold encodeMessage; dsimp only; rw [encodeKey_1_lenDelim, hu_len_eq]; simp only [curU, V1State.Unchunked.HeaderReceived.encodeRaw, List.append_assoc]
      refine pq_conseq (by sep_perm : _ ⊢ UnchunkedHeaderReceivedPBOwn m.Block (selfPtr + 0x88#64) dq u ∗ _) ?_
      dsimp only [UnchunkedHeaderReceivedPBOwn]; refine wp_pull_pure fun hpU => ?_
      have ha_au : (selfPtr + 0x88#64) + 0x18#64 = selfPtr + 0xa0#64 := by rw [BitVec.add_assoc]; rfl
      have ha_ep : (selfPtr + 0x88#64) + 0x48#64 = selfPtr + 0xd0#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha_au, ha_ep]
      let uMem : SepProp := SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.hdr ∗ OptProtoAuthenticatorOwn m.Block (selfPtr + 0xa0#64) dq u.auth ∗ ptsToU64 (selfPtr + 0xd0#64) dq u.epoch
      have hpack_u : uMem ⊢ OptUnchunkedHeaderReceivedPBOwn m.Block (selfPtr + 0x88#64) dq (some u) := by
        dsimp only [uMem, OptUnchunkedHeaderReceivedPBOwn, UnchunkedHeaderReceivedPBOwn]; rw [ha_au, ha_ep]; exact pure_sepConj_intro_left hpU Entails.rfl
      have hb255 : ∀ curB0, curB0 = curU ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth →
          PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 255 [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wP, .int .w64 (selfPtr + 0xd8#64)]
            (uMem ∗ OptPolyDecoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.receivingEk ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curB0 ∗ Frame) tailPost := by
        intro curB0 hcurB0; dsimp only [uMem]
        pq_step_bytes deps hvf (selfPtr + 0x88#64) (selfPtr + 0x90#64) (selfPtr + 0x98#64) u.hdr curB0 3#32 0x1a#8 encodeKey_3_lenDelim
          (by rw [← List.length_append, huc_msg_eq, ← hcurB0, List.length_append] at huc_fit; exact huc_fit)
        all_goals (
          have hbTail' := hbTail; rw [‹v.uc = some u›] at hbTail'; dsimp only [encodeOptMessage] at hbTail'
          rw [show curB0 ++ encodeBytesField 3#32 u.hdr = cur1 ++ encodeMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 u by rw [hcurB0, ← huc_msg_eq]]
          refine pq_apply hpack_u ?_ (by dsimp only [uMem]; sep_frame; exact Entails.rfl); exact pq_conseq (by sep_perm) hbTail')
      have hbAuth : ∀ curA, curA = curU ++ encodeUint64Field 1#32 u.epoch →
          PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 253 [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wP, .int .w64 (selfPtr + 0xd8#64)]
            (uMem ∗ OptPolyDecoderPBOwn m.Block (selfPtr + 0xd8#64) dq v.receivingEk ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curA ∗ Frame) tailPost := by
        intro curA hcurA; dsimp only [uMem]
        pq_step_opt_auth deps hvf (selfPtr + 0xa0#64) u.auth curA (by rw [← List.length_append, huc_msg_eq, ← hcurA] at huc_fit; simp only [List.length_append] at huc_fit; omega)
        all_goals (rw [hcurA]; exact pq_conseq (by dsimp only [uMem]; sep_perm) (hb255 _ rfl))
      dsimp only [uMem] at hbAuth; prog_steps_block
      pq_step_u64 deps hvf curU 1#32 0x08#8 encodeKey_1_varint u.epoch (by rw [← List.length_append, huc_msg_eq] at huc_fit; simp only [List.length_append] at huc_fit; omega)
      all_goals exact pq_conseq (by sep_perm) (hbAuth _ rfl)
    prog_enter; prog_steps_block
    pq_measure_opt_none v.receivingEk OptPolyDecoderPBOwn heqP hpRep polyLen PolynomialDecoder.encodeRaw PolynomialDecoder.encodedLen 2#32 (fun p => pqOk_encLen_polyDec deps (selfPtr + 0xd8#64) p) hbSum
  pq_push_byte curBs 0x3a#8 hvf
  pq_measure_opt_none v.uc OptUnchunkedHeaderReceivedPBOwn heqUc hucRep ucLen V1State.Unchunked.HeaderReceived.encodeRaw V1State.Unchunked.HeaderReceived.encodedLen 1#32 (fun u => pqOk_encLen_ucHdrRecv deps (selfPtr + 0x88#64) u) hbMid

private theorem arm_keysSampled_ok {u1 u2 : BitVec 64} (v : V1State.Chunked.KeysSampled)
    (hvf : VecCapFacts (ab 0 + 24#64) bufPtr cap)
    (hfit : curBs.length + (encodeMessage V1State.Chunked.KeysSampled.encodeRaw 2#32 v).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.int .w64 outVecPtr]
      (ChunkedKeysSampledPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ encodeMessage V1State.Chunked.KeysSampled.encodeRaw 2#32 v) ∗ Frame) tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 129 [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 u1, .int .w64 u2]
      (ChunkedKeysSampledPBOwn m.Block (selfPtr + 0x88#64) dq v ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curBs ∗ Frame) tailPost := by
  have hmlen := encodeMessage_length V1State.Chunked.KeysSampled.encodeRaw 2#32 v ⟨by decide, by decide⟩; have hcap63 := hvf.2.1
  have hraw : V1State.Chunked.KeysSampled.encodeRaw v = encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 v.uc ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingHdr := rfl
  let ucLen := (encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 v.uc).length; let polyLen := (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingHdr).length
  have hraw_len : (V1State.Chunked.KeysSampled.encodeRaw v).length = ucLen + polyLen := by rw [hraw, List.length_append]
  dsimp only [ChunkedKeysSampledPBOwn]; refine wp_pull_pure fun hcp => ?_
  have ha_rel : (selfPtr + 0x88#64) + 0x68#64 = selfPtr + 0xf0#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha_rel]; refine wp_peek_optUcHdrSent (selfPtr + 0x88#64) dq v.uc (by sep_frame; exact Entails.rfl) fun wUc _ heqUc hucRep => ?_
  have hbMid : ∀ u0 : Val, PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 175 [u0, .int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wUc, .int .w64 (BitVec.ofNat 64 ucLen)]
      (OptUnchunkedHeaderSentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.sendingHdr ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ [0x12#8]) ∗ Frame) tailPost := by
    intro u0; refine wp_peek_optPolyEnc (selfPtr + 0xf0#64) dq v.sendingHdr (by sep_frame; exact Entails.rfl) fun wP _ heqP _ hpRep => ?_
    have hbSum : ∀ u0' : Val, PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 228 [u0', .int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wP, .int .w64 (selfPtr + 0xf0#64), .int .w64 wUc, .int .w64 (BitVec.ofNat 64 polyLen), .int .w64 (BitVec.ofNat 64 ucLen)]
        (OptUnchunkedHeaderSentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.sendingHdr ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ [0x12#8]) ∗ Frame) tailPost := by
      pq_groupC_sum deps hvf curBs 0x12#8 (V1State.Chunked.KeysSampled.encodeRaw v).length ucLen polyLen hraw_len
      set cur1 := (curBs ++ [0x12#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.KeysSampled.encodeRaw v).length)
      have henc_msg : curBs ++ encodeMessage V1State.Chunked.KeysSampled.encodeRaw 2#32 v = cur1 ++ V1State.Chunked.KeysSampled.encodeRaw v := by unfold encodeMessage; rw [encodeKey_2_lenDelim]; simp only [cur1, List.append_assoc]
      have hcur1_fit : cur1.length + (V1State.Chunked.KeysSampled.encodeRaw v).length ≤ cap := by simp only [cur1, List.length_append, List.length_singleton, encodeVarint_length_eq]; omega
      have hbTail : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 244 [.int .w64 outVecPtr, .int .w64 wP, .int .w64 (selfPtr + 0xf0#64)]
          (OptUnchunkedHeaderSentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.sendingHdr ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (cur1 ++ encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 v.uc) ∗ Frame) tailPost := by
        have hpack_ch : (OptUnchunkedHeaderSentPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.sendingHdr) ⊢ ChunkedKeysSampledPBOwn m.Block (selfPtr + 0x88#64) dq v := by dsimp only [ChunkedKeysSampledPBOwn]; rw [ha_rel]; exact pure_sepConj_intro_left hcp Entails.rfl
        pq_step_poly_tail v.sendingHdr OptPolyEncoderPBOwn heqP hpack_ch henc_msg hraw hk hcur1_fit (fun _ hf => b286_polyEnc_ok deps hf)
      pq_groupC_uc_branch v.uc heqUc hbTail; rename_i u huc
      have huc_fit : cur1.length + (encodeMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 u).length ≤ cap := by
        have hle := hcur1_fit; rw [hraw, huc] at hle; simp only [encodeOptMessage, List.length_append] at hle; omega
      have hu_mlen := encodeMessage_length V1State.Unchunked.HeaderSent.encodeRaw 1#32 u ⟨by decide, by decide⟩
      have hu_len_eq : (V1State.Unchunked.HeaderSent.encodeRaw u).length = V1State.Unchunked.HeaderSent.encodedLen u := rfl
      rw [hu_len_eq] at hu_mlen; dsimp only [OptUnchunkedHeaderSentPBOwn]
      pq_step_uc_inline_prefix deps hvf cur1 (pqOk_encLen_ucHdrSent deps (selfPtr + 0x88#64) u) (V1State.Unchunked.HeaderSent.encodedLen u)
      set curU := (cur1 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.HeaderSent.encodedLen u))
      have huc_msg_eq : cur1 ++ encodeMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 u =
          curU ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
            encodeBytesField 3#32 u.ek ++ encodeBytesField 4#32 u.dk := by
        unfold encodeMessage; dsimp only; rw [encodeKey_1_lenDelim, hu_len_eq]; simp only [curU, V1State.Unchunked.HeaderSent.encodeRaw, List.append_assoc]
      refine pq_conseq (by sep_perm : _ ⊢ UnchunkedHeaderSentPBOwn m.Block (selfPtr + 0x88#64) dq u ∗ _) ?_
      dsimp only [UnchunkedHeaderSentPBOwn]; refine wp_pull_pure fun hpU => ?_
      have ha_dk : (selfPtr + 0x88#64) + 0x18#64 = selfPtr + 0xa0#64 := by rw [BitVec.add_assoc]; rfl
      have ha_au : (selfPtr + 0x88#64) + 0x30#64 = selfPtr + 0xb8#64 := by rw [BitVec.add_assoc]; rfl
      have ha_ep : (selfPtr + 0x88#64) + 0x60#64 = selfPtr + 0xe8#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha_dk, ha_au, ha_ep]
      let uMem : SepProp := SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.ek ∗ SpqrByteVecOwn m.Block (selfPtr + 0xa0#64) dq u.dk ∗
        OptProtoAuthenticatorOwn m.Block (selfPtr + 0xb8#64) dq u.auth ∗ ptsToU64 (selfPtr + 0xe8#64) dq u.epoch
      have hpack_u : uMem ⊢ OptUnchunkedHeaderSentPBOwn m.Block (selfPtr + 0x88#64) dq (some u) := by
        dsimp only [uMem, OptUnchunkedHeaderSentPBOwn, UnchunkedHeaderSentPBOwn]; rw [ha_dk, ha_au, ha_ep]; exact pure_sepConj_intro_left hpU Entails.rfl
      have hb240 : ∀ curB1, curB1 = curU ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++ encodeBytesField 3#32 u.ek →
          PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 240 [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wP, .int .w64 (selfPtr + 0xf0#64)]
            (uMem ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.sendingHdr ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curB1 ∗ Frame) tailPost := by
        intro curB1 hcurB1; dsimp only [uMem]
        pq_step_bytes deps hvf (selfPtr + 0xa0#64) (selfPtr + 0xa8#64) (selfPtr + 0xb0#64) u.dk curB1 4#32 0x22#8 encodeKey_4_lenDelim
          (by rw [← List.length_append, huc_msg_eq, ← hcurB1, List.length_append] at huc_fit; exact huc_fit)
        all_goals (
          have hbTail' := hbTail; rw [‹v.uc = some u›] at hbTail'; dsimp only [encodeOptMessage] at hbTail'
          rw [show curB1 ++ encodeBytesField 4#32 u.dk = cur1 ++ encodeMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 u by rw [hcurB1, ← huc_msg_eq]]
          refine pq_apply hpack_u ?_ (by dsimp only [uMem]; sep_frame; exact Entails.rfl); exact pq_conseq (by sep_perm) hbTail')
      have hb236 : ∀ curB0, curB0 = curU ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth →
          PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 236 [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wP, .int .w64 (selfPtr + 0xf0#64)]
            (uMem ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.sendingHdr ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curB0 ∗ Frame) tailPost := by
        intro curB0 hcurB0; dsimp only [uMem]
        pq_step_bytes deps hvf (selfPtr + 0x88#64) (selfPtr + 0x90#64) (selfPtr + 0x98#64) u.ek curB0 3#32 0x1a#8 encodeKey_3_lenDelim
          (by rw [← List.length_append, huc_msg_eq, ← hcurB0] at huc_fit; simp only [List.length_append] at huc_fit; omega)
        all_goals (rw [hcurB0]; exact pq_conseq (by dsimp only [uMem]; sep_perm) (hb240 _ rfl))
      have hbAuth : ∀ curA, curA = curU ++ encodeUint64Field 1#32 u.epoch →
          PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 234 [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wP, .int .w64 (selfPtr + 0xf0#64)]
            (uMem ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0xf0#64) dq v.sendingHdr ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curA ∗ Frame) tailPost := by
        intro curA hcurA; dsimp only [uMem]
        pq_step_opt_auth deps hvf (selfPtr + 0xb8#64) u.auth curA (by rw [← List.length_append, huc_msg_eq, ← hcurA] at huc_fit; simp only [List.length_append] at huc_fit; omega)
        all_goals (rw [hcurA]; exact pq_conseq (by dsimp only [uMem]; sep_perm) (hb236 _ rfl))
      dsimp only [uMem] at hbAuth; prog_steps_block
      pq_step_u64 deps hvf curU 1#32 0x08#8 encodeKey_1_varint u.epoch (by rw [← List.length_append, huc_msg_eq] at huc_fit; simp only [List.length_append] at huc_fit; omega)
      all_goals exact pq_conseq (by sep_perm) (hbAuth _ rfl)
    prog_enter; prog_steps_block
    pq_measure_opt_none v.sendingHdr OptPolyEncoderPBOwn heqP hpRep polyLen PolynomialEncoder.encodeRaw PolynomialEncoder.encodedLen 2#32 (fun p => pqOk_encLen_polyEnc deps (selfPtr + 0xf0#64) p) hbSum
  pq_push_byte curBs 0x12#8 hvf
  pq_measure_opt_none v.uc OptUnchunkedHeaderSentPBOwn heqUc hucRep ucLen V1State.Unchunked.HeaderSent.encodeRaw V1State.Unchunked.HeaderSent.encodedLen 1#32 (fun u => pqOk_encLen_ucHdrSent deps (selfPtr + 0x88#64) u) hbMid

private theorem arm_ekReceivedCt1Sampled_ok {u1 u2 : BitVec 64} (v : V1State.Chunked.EkReceivedCt1Sampled)
    (hvf : VecCapFacts (ab 0 + 24#64) bufPtr cap)
    (hfit : curBs.length + (encodeMessage V1State.Chunked.EkReceivedCt1Sampled.encodeRaw 9#32 v).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.int .w64 outVecPtr]
      (ChunkedEkReceivedCt1SampledPBOwn m.Block (selfPtr + 0x88#64) dq v ∗
        SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ encodeMessage V1State.Chunked.EkReceivedCt1Sampled.encodeRaw 9#32 v) ∗ Frame) tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 143 [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 u1, .int .w64 u2]
      (ChunkedEkReceivedCt1SampledPBOwn m.Block (selfPtr + 0x88#64) dq v ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curBs ∗ Frame) tailPost := by
  have hmlen := encodeMessage_length V1State.Chunked.EkReceivedCt1Sampled.encodeRaw 9#32 v ⟨by decide, by decide⟩; have hcap63 := hvf.2.1
  have hraw : V1State.Chunked.EkReceivedCt1Sampled.encodeRaw v = encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 v.uc ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1 := rfl
  let ucLen := (encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 v.uc).length; let polyLen := (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1).length
  have hraw_len : (V1State.Chunked.EkReceivedCt1Sampled.encodeRaw v).length = ucLen + polyLen := by rw [hraw, List.length_append]
  dsimp only [ChunkedEkReceivedCt1SampledPBOwn]; refine wp_pull_pure fun hcp => ?_
  have ha_rel : (selfPtr + 0x88#64) + 0x80#64 = selfPtr + 0x108#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha_rel]; refine wp_peek_optUcCt1SentEkRecv (selfPtr + 0x88#64) dq v.uc (by sep_frame; exact Entails.rfl) fun wUc _ heqUc hucRep => ?_
  have hbMid : ∀ u0 : Val, PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 183 [u0, .int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wUc, .int .w64 (BitVec.ofNat 64 ucLen), .int .w64 u2]
      (OptUnchunkedCt1SentEkReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0x108#64) dq v.sendingCt1 ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ [0x4a#8]) ∗ Frame) tailPost := by
    intro u0; refine wp_peek_optPolyEnc (selfPtr + 0x108#64) dq v.sendingCt1 (by sep_frame; exact Entails.rfl) fun wP _ heqP _ hpRep => ?_
    have hbSum : ∀ u0' : Val, PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 263 [u0', .int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wP, .int .w64 wUc, .int .w64 (BitVec.ofNat 64 ucLen), .int .w64 (BitVec.ofNat 64 polyLen)]
        (OptUnchunkedCt1SentEkReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0x108#64) dq v.sendingCt1 ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ [0x4a#8]) ∗ Frame) tailPost := by
      pq_groupC_sum deps hvf curBs 0x4a#8 (V1State.Chunked.EkReceivedCt1Sampled.encodeRaw v).length ucLen polyLen hraw_len
      set cur1 := (curBs ++ [0x4a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.EkReceivedCt1Sampled.encodeRaw v).length)
      have henc_msg : curBs ++ encodeMessage V1State.Chunked.EkReceivedCt1Sampled.encodeRaw 9#32 v = cur1 ++ V1State.Chunked.EkReceivedCt1Sampled.encodeRaw v := by unfold encodeMessage; rw [show encodeKey 9#32 .lengthDelimited = [0x4a#8] by decide]; simp only [cur1, List.append_assoc]
      have hcur1_fit : cur1.length + (V1State.Chunked.EkReceivedCt1Sampled.encodeRaw v).length ≤ cap := by simp only [cur1, List.length_append, List.length_singleton, encodeVarint_length_eq]; omega
      have hbTail : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 283 [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wP]
          (OptUnchunkedCt1SentEkReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0x108#64) dq v.sendingCt1 ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (cur1 ++ encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 v.uc) ∗ Frame) tailPost := by
        have hpack_ch : (OptUnchunkedCt1SentEkReceivedPBOwn m.Block (selfPtr + 0x88#64) dq v.uc ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0x108#64) dq v.sendingCt1) ⊢ ChunkedEkReceivedCt1SampledPBOwn m.Block (selfPtr + 0x88#64) dq v := by dsimp only [ChunkedEkReceivedCt1SampledPBOwn]; rw [ha_rel]; exact pure_sepConj_intro_left hcp Entails.rfl
        pq_step_poly_tail v.sendingCt1 OptPolyEncoderPBOwn heqP hpack_ch henc_msg hraw hk hcur1_fit (fun _ hf => b285_polyEnc_ok deps hf)
      pq_groupC_uc_branch v.uc heqUc hbTail; rename_i u huc
      have huc_fit : cur1.length + (encodeMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 u).length ≤ cap := by
        have hle := hcur1_fit; rw [hraw, huc] at hle; simp only [encodeOptMessage, List.length_append] at hle; omega
      have hu_mlen := encodeMessage_length V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 u ⟨by decide, by decide⟩
      have hu_len_eq : (V1State.Unchunked.Ct1SentEkReceived.encodeRaw u).length = V1State.Unchunked.Ct1SentEkReceived.encodedLen u := rfl
      rw [hu_len_eq] at hu_mlen; dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn]
      pq_step_uc_inline_prefix deps hvf cur1 (pqOk_encLen_ucCt1Ek deps (selfPtr + 0x88#64) u) (V1State.Unchunked.Ct1SentEkReceived.encodedLen u)
      set curU := (cur1 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.Ct1SentEkReceived.encodedLen u))
      have huc_msg_eq : cur1 ++ encodeMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 u =
          curU ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
            encodeBytesField 3#32 u.es ++ encodeBytesField 4#32 u.ek ++ encodeBytesField 5#32 u.ct1 := by
        unfold encodeMessage; dsimp only; rw [encodeKey_1_lenDelim, hu_len_eq]; simp only [curU, V1State.Unchunked.Ct1SentEkReceived.encodeRaw, List.append_assoc]
      refine pq_conseq (by sep_perm : _ ⊢ UnchunkedCt1SentEkReceivedPBOwn m.Block (selfPtr + 0x88#64) dq u ∗ _) ?_
      dsimp only [UnchunkedCt1SentEkReceivedPBOwn]; refine wp_pull_pure fun hpU => ?_
      have ha_ek : (selfPtr + 0x88#64) + 0x18#64 = selfPtr + 0xa0#64 := by rw [BitVec.add_assoc]; rfl
      have ha_ct1 : (selfPtr + 0x88#64) + 0x30#64 = selfPtr + 0xb8#64 := by rw [BitVec.add_assoc]; rfl
      have ha_au : (selfPtr + 0x88#64) + 0x48#64 = selfPtr + 0xd0#64 := by rw [BitVec.add_assoc]; rfl
      have ha_ep : (selfPtr + 0x88#64) + 0x78#64 = selfPtr + 0x100#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha_ek, ha_ct1, ha_au, ha_ep]
      let uMem : SepProp := SpqrByteVecOwn m.Block (selfPtr + 0x88#64) dq u.es ∗ SpqrByteVecOwn m.Block (selfPtr + 0xa0#64) dq u.ek ∗
        SpqrByteVecOwn m.Block (selfPtr + 0xb8#64) dq u.ct1 ∗ OptProtoAuthenticatorOwn m.Block (selfPtr + 0xd0#64) dq u.auth ∗ ptsToU64 (selfPtr + 0x100#64) dq u.epoch
      have hpack_u : uMem ⊢ OptUnchunkedCt1SentEkReceivedPBOwn m.Block (selfPtr + 0x88#64) dq (some u) := by
        dsimp only [uMem, OptUnchunkedCt1SentEkReceivedPBOwn, UnchunkedCt1SentEkReceivedPBOwn]; rw [ha_ek, ha_ct1, ha_au, ha_ep]; exact pure_sepConj_intro_left hpU Entails.rfl
      have hb279 : ∀ curB2, curB2 = curU ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++ encodeBytesField 3#32 u.es ++ encodeBytesField 4#32 u.ek →
          PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 279 [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wP]
            (uMem ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0x108#64) dq v.sendingCt1 ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curB2 ∗ Frame) tailPost := by
        intro curB2 hcurB2; dsimp only [uMem]
        pq_step_bytes deps hvf (selfPtr + 0xb8#64) (selfPtr + 0xc0#64) (selfPtr + 0xc8#64) u.ct1 curB2 5#32 0x2a#8 (show encodeKey 5#32 .lengthDelimited = [0x2a#8] by decide)
          (by rw [← List.length_append, huc_msg_eq, ← hcurB2, List.length_append] at huc_fit; exact huc_fit)
        all_goals (
          have hbTail' := hbTail; rw [‹v.uc = some u›] at hbTail'; dsimp only [encodeOptMessage] at hbTail'
          rw [show curB2 ++ encodeBytesField 5#32 u.ct1 = cur1 ++ encodeMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 u by rw [hcurB2, ← huc_msg_eq]]
          refine pq_apply hpack_u ?_ (by dsimp only [uMem]; sep_frame; exact Entails.rfl); exact pq_conseq (by sep_perm) hbTail')
      have hb275 : ∀ curB1, curB1 = curU ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++ encodeBytesField 3#32 u.es →
          PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 275 [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wP]
            (uMem ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0x108#64) dq v.sendingCt1 ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curB1 ∗ Frame) tailPost := by
        intro curB1 hcurB1; dsimp only [uMem]
        pq_step_bytes deps hvf (selfPtr + 0xa0#64) (selfPtr + 0xa8#64) (selfPtr + 0xb0#64) u.ek curB1 4#32 0x22#8 encodeKey_4_lenDelim
          (by rw [← List.length_append, huc_msg_eq, ← hcurB1] at huc_fit; simp only [List.length_append] at huc_fit; omega)
        all_goals (rw [hcurB1]; exact pq_conseq (by dsimp only [uMem]; sep_perm) (hb279 _ rfl))
      have hb271 : ∀ curB0, curB0 = curU ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth →
          PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 271 [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wP]
            (uMem ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0x108#64) dq v.sendingCt1 ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curB0 ∗ Frame) tailPost := by
        intro curB0 hcurB0; dsimp only [uMem]
        pq_step_bytes deps hvf (selfPtr + 0x88#64) (selfPtr + 0x90#64) (selfPtr + 0x98#64) u.es curB0 3#32 0x1a#8 encodeKey_3_lenDelim
          (by rw [← List.length_append, huc_msg_eq, ← hcurB0] at huc_fit; simp only [List.length_append] at huc_fit; omega)
        all_goals (rw [hcurB0]; exact pq_conseq (by dsimp only [uMem]; sep_perm) (hb275 _ rfl))
      have hbAuth : ∀ curA, curA = curU ++ encodeUint64Field 1#32 u.epoch →
          PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 269 [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wP]
            (uMem ∗ OptPolyEncoderPBOwn m.Block (selfPtr + 0x108#64) dq v.sendingCt1 ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curA ∗ Frame) tailPost := by
        intro curA hcurA; dsimp only [uMem]
        pq_step_opt_auth deps hvf (selfPtr + 0xd0#64) u.auth curA (by rw [← List.length_append, huc_msg_eq, ← hcurA] at huc_fit; simp only [List.length_append] at huc_fit; omega)
        all_goals (rw [hcurA]; exact pq_conseq (by dsimp only [uMem]; sep_perm) (hb271 _ rfl))
      dsimp only [uMem] at hbAuth; prog_steps_block
      pq_step_u64 deps hvf curU 1#32 0x08#8 encodeKey_1_varint u.epoch (by rw [← List.length_append, huc_msg_eq] at huc_fit; simp only [List.length_append] at huc_fit; omega)
      all_goals exact pq_conseq (by sep_perm) (hbAuth _ rfl)
    prog_enter; prog_steps_block
    pq_measure_opt_none v.sendingCt1 OptPolyEncoderPBOwn heqP hpRep polyLen PolynomialEncoder.encodeRaw PolynomialEncoder.encodedLen 2#32 (fun p => pqOk_encLen_polyEnc deps (selfPtr + 0x108#64) p) hbSum
  pq_push_byte curBs 0x4a#8 hvf
  pq_measure_opt_none v.uc OptUnchunkedCt1SentEkReceivedPBOwn heqUc hucRep ucLen V1State.Unchunked.Ct1SentEkReceived.encodeRaw V1State.Unchunked.Ct1SentEkReceived.encodedLen 1#32 (fun u => pqOk_encLen_ucCt1Ek deps (selfPtr + 0x88#64) u) hbMid

end V1StateArms

/-! ### `B88` Jump-Table Switch Dispatcher (All 11 `V1State::InnerState` Arms) -/

private theorem b88_v1_switch_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr u1 u2 u3 w0 : BitVec 64} {cap : Nat} {curBs : List (BitVec 8)}
    (s : V1State.InnerState) {Frame : SepProp}
    (hvf : VecCapFacts (ab 0 + 24#64) bufPtr cap) (hw0 : V1Word0Spec ⟨some s⟩ w0)
    (hfit : curBs.length + (V1State.InnerState.encode s).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.int .w64 outVecPtr]
      (V1StatePBOwn m.Block (selfPtr + 0x80#64) dq ⟨some s⟩ ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap (curBs ++ V1State.InnerState.encode s) ∗ Frame) tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 88
      [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 u1, .int .w64 (selfPtr + 0x80#64), .int .w64 u2, .int .w64 u3, .int .w64 w0]
      (V1StatePBOwn m.Block (selfPtr + 0x80#64) dq ⟨some s⟩ ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curBs ∗
        ptsTo (pl.atomAddr pqRatchetEncodeToVecJtAtom.id) .discarded pqRatchetEncodeToVecJtAtom.bytes ∗ Frame) tailPost := by
  have hstep : ∀ (idx : Nat) (_hlt : idx < 11) (tgt : BlockId) (armVals : List Val),
      (if (w0 ^^^ 0x8000000000000000#64).ult 0xb#64 = true then w0 ^^^ 0x8000000000000000#64 else 0x7#64) = BitVec.ofNat 64 idx →
      (match idx with
        | 0 => tgt = 89 ∧ armVals = [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 (selfPtr + 0x80#64), .int .w64 u2, .int .w64 u3]
        | 1 => tgt = 129 ∧ armVals = [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 u1, .int .w64 (selfPtr + 0x80#64)]
        | 2 => tgt = 101 ∧ armVals = [.int .w64 selfPtr, .int .w64 outVecPtr]
        | 3 => tgt = 117 ∧ armVals = [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 (selfPtr + 0x80#64), .int .w64 u2]
        | 4 => tgt = 93 ∧ armVals = [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 (selfPtr + 0x80#64), .int .w64 u2]
        | 5 => tgt = 133 ∧ armVals = [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 u2]
        | 6 => tgt = 136 ∧ armVals = [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 u1, .int .w64 (selfPtr + 0x80#64)]
        | 7 => tgt = 121 ∧ armVals = [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 (selfPtr + 0x80#64), .int .w64 w0]
        | 8 => tgt = 143 ∧ armVals = [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 u1, .int .w64 u3]
        | 9 => tgt = 97 ∧ armVals = [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 (selfPtr + 0x80#64), .int .w64 u3]
        | _ => tgt = 140 ∧ armVals = [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 u2]) →
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post tgt armVals
        (V1StatePBOwn m.Block (selfPtr + 0x80#64) dq ⟨some s⟩ ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curBs ∗ Frame) tailPost →
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 88
        [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 u1, .int .w64 (selfPtr + 0x80#64), .int .w64 u2, .int .w64 u3, .int .w64 w0]
        (V1StatePBOwn m.Block (selfPtr + 0x80#64) dq ⟨some s⟩ ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curBs ∗
          ptsTo (pl.atomAddr pqRatchetEncodeToVecJtAtom.id) .discarded pqRatchetEncodeToVecJtAtom.bytes ∗ Frame) tailPost := by
    intro idx hlt tgt armVals hidx hspec harm
    dsimp only [PqEncWP]; prog_enter; prog_pure_n 6; rw [hidx]; dsimp only [wpOps]
    have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 ∨ idx = 8 ∨ idx = 9 ∨ idx = 10 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      rcases hspec with ⟨rfl, rfl⟩
      apply ProofLib.V4.Tactics.wpTerm_switch_arm_erased (A := pqArch onExit ctx pl aSN)
      · dsimp only [envGet, Val.asNat, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; rfl
      · dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        exact pq_conseq (Entails.trans (by sep_perm : _ ⊢ _ ∗ ptsTo (pl.atomAddr pqRatchetEncodeToVecJtAtom.id) .discarded pqRatchetEncodeToVecJtAtom.bytes) (sepConj_elim_left _ _)) harm)
  have hult_of_eq : ∀ (k : Nat), k < 11 → w0 = BitVec.ofNat 64 (2 ^ 63 + k) →
      (if (w0 ^^^ 0x8000000000000000#64).ult 0xb#64 = true then w0 ^^^ 0x8000000000000000#64 else 0x7#64) = BitVec.ofNat 64 k := by
    intro k hk' hw; subst hw
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
    clear hk'; rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have ha88 : (selfPtr + 0x80#64) + 8#64 = selfPtr + 0x88#64 := by rw [BitVec.add_assoc]; rfl
  cases s with
  | ct1Sampled v =>
    refine hstep 7 (by decide) 121 _ (by rw [hw0.2.2.1]; rfl) ⟨rfl, rfl⟩ ?_
    dsimp only [V1StatePBOwn, V1State.InnerState.encode] at hk hfit ⊢; exact arm_ct1Sampled_ok deps v hvf hw0.2.2.2 hfit hk
  | keysUnsampled v => pq_sw_arm hstep hult_of_eq ha88 0 89 hw0 arm_keysUnsampled_ok deps v hvf hfit hk
  | keysSampled v => pq_sw_arm hstep hult_of_eq ha88 1 129 hw0 arm_keysSampled_ok deps v hvf hfit hk
  | headerSent v => pq_sw_arm hstep hult_of_eq ha88 2 101 hw0 arm_headerSent_ok deps v hvf hfit hk
  | ct1Received v => pq_sw_arm hstep hult_of_eq ha88 3 117 hw0 arm_ct1Received_ok deps v hvf hfit hk
  | ekSentCt1Received v => pq_sw_arm hstep hult_of_eq ha88 4 93 hw0 arm_ekSentCt1Received_ok deps v hvf hfit hk
  | noHeaderReceived v => pq_sw_arm hstep hult_of_eq ha88 5 133 hw0 arm_noHeaderReceived_ok deps v hvf hfit hk
  | headerReceived v => pq_sw_arm hstep hult_of_eq ha88 6 136 hw0 arm_headerReceived_ok deps v hvf hfit hk
  | ekReceivedCt1Sampled v => pq_sw_arm hstep hult_of_eq ha88 8 143 hw0 arm_ekReceivedCt1Sampled_ok deps v hvf hfit hk
  | ct1Acknowledged v => pq_sw_arm hstep hult_of_eq ha88 9 97 hw0 arm_ct1Acknowledged_ok deps v hvf hfit hk
  | ct2Sampled v => pq_sw_arm hstep hult_of_eq ha88 10 140 hw0 arm_ct2Sampled_ok deps v hvf hfit hk

/-! ## 4. `Chain` & `V1State` Outer (`B58..B86`) -/

private theorem b84_v1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr u1 u2 u3 wInner : BitVec 64} {cap : Nat} {curBs : List (BitVec 8)}
    (optInner : Option PqRatchetState.Inner) {Frame : SepProp}
    (hvf : VecCapFacts (ab 0 + 24#64) bufPtr cap)
    (hwInner : match optInner with
      | none => wInner = nicheMinus3Word
      | some (.v1 v) => V1Word0Spec v wInner)
    (hfit : curBs.length + (match optInner with
      | none => []
      | some (.v1 v) => encodeMessage V1State.encodeRaw 3#32 v).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.int .w64 outVecPtr]
      (OptPqRatchetInnerPBOwn m.Block (selfPtr + 0x80#64) dq optInner ∗
        SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap
          (curBs ++ match optInner with
            | none => []
            | some (.v1 v) => encodeMessage V1State.encodeRaw 3#32 v) ∗ Frame)
      tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 84
      [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 u1, .int .w64 (selfPtr + 0x80#64),
        .int .w64 u2, .int .w64 u3, .int .w64 wInner]
      (OptPqRatchetInnerPBOwn m.Block (selfPtr + 0x80#64) dq optInner ∗
        SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curBs ∗
        ptsTo (pl.atomAddr pqRatchetEncodeToVecJtAtom.id) .discarded pqRatchetEncodeToVecJtAtom.bytes ∗
        Frame) tailPost := by
  have hcap63 := hvf.2.1
  dsimp only [PqEncWP]; prog_enter; prog_steps_block
  cases optInner with
  | none =>
    refine pq_condBr_true (by rw [hwInner]; decide) ?_
    rw [List.append_nil] at hk
    exact pq_conseq (Entails.trans (by sep_perm : _ ⊢ _ ∗
        ptsTo (pl.atomAddr pqRatchetEncodeToVecJtAtom.id) .discarded pqRatchetEncodeToVecJtAtom.bytes)
      (sepConj_elim_left _ _)) hk
  | some inner =>
    cases inner with | v1 v =>
    dsimp only at hwInner hfit hk; dsimp only [OptPqRatchetInnerPBOwn] at hk ⊢
    refine pq_condBr_false hwInner.1 ?_
    have hge2 := encodeMessage_len_ge_two V1State.encodeRaw 3#32 v ⟨by decide, by decide⟩
    have hmlen := encodeMessage_length V1State.encodeRaw 3#32 v ⟨by decide, by decide⟩
    pq_push_byte curBs 0x1a#8 hvf
    refine pq_call_encLen (R := _) (pqOk_encLen_v1 deps (selfPtr + 0x80#64) v) rfl
      (by change (V1State.encodeRaw v).length < 2 ^ 63; omega) (by sep_frame; exact Entails.rfl) ?_
    prog_steps_block
    refine pq_call_varint_vf deps (BitVec.ofNat 64 (V1State.encodedLen v)) (curBs ++ [0x1a#8]) hvf rfl
      (by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]
          change curBs.length + 1 + varintLen (BitVec.ofNat 64 (V1State.encodeRaw v).length) ≤ cap; omega)
      (by sep_frame; exact Entails.rfl) fun _ => ?_
    prog_steps_block
    have henc_v : encodeMessage V1State.encodeRaw 3#32 v =
        [0x1a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.encodedLen v)) ++ V1State.encodeRaw v := by
      unfold encodeMessage; rw [encodeKey_3_lenDelim]; rfl
    cases hv : v with | mk is =>
    cases is with
    | none =>
      rw [hv] at hwInner hk henc_v
      refine pq_condBr_false (by rw [hwInner.2]; decide) ?_
      rw [show (curBs ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.encodedLen ⟨none⟩)) =
          curBs ++ encodeMessage V1State.encodeRaw 3#32 ⟨none⟩ by
        rw [henc_v, show V1State.encodeRaw ⟨none⟩ = [] from rfl, List.append_nil, List.append_assoc]]
      exact pq_conseq (Entails.trans (by sep_perm : _ ⊢ _ ∗
          ptsTo (pl.atomAddr pqRatchetEncodeToVecJtAtom.id) .discarded pqRatchetEncodeToVecJtAtom.bytes)
        (sepConj_elim_left _ _)) hk
    | some s =>
      rw [hv] at hwInner hk hfit henc_v hmlen
      refine pq_condBr_true (by cases s with | ct1Sampled _ => exact hwInner.2.1 | _ => rw [hwInner.2]; decide) ?_
      have hfit_s : ((curBs ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.encodedLen ⟨some s⟩))).length +
          (V1State.InnerState.encode s).length ≤ cap := by
        simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]
        change curBs.length + 1 + varintLen (BitVec.ofNat 64 (V1State.encodeRaw ⟨some s⟩).length) +
          (V1State.encodeRaw ⟨some s⟩).length ≤ cap; omega
      refine pq_conseq (by sep_perm) (b88_v1_switch_ok deps s hvf hwInner hfit_s ?_)
      rw [show ((curBs ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.encodedLen ⟨some s⟩))) ++
          V1State.InnerState.encode s = curBs ++ encodeMessage V1State.encodeRaw 3#32 ⟨some s⟩ by
        rw [henc_v, show V1State.encodeRaw ⟨some s⟩ = V1State.InnerState.encode s from rfl]
        simp only [List.append_assoc]]
      exact pq_conseq (by sep_perm) hk

private theorem pack_optEpochDir {block : BitVec 64 → Nat → SepProp} {p : BitVec 64} {dq : Dfrac}
    {ed : EpochDirectionPB} {opt : Option EpochDirectionPB} (h : opt = some ed) :
    EpochDirectionPBOwn block p dq ed ⊢ OptEpochDirectionPBOwn block p dq opt := by
  rw [h]; exact Entails.rfl

private theorem b69_one_epoch_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr wInner epPtr : BitVec 64} {cap rem : Nat}
    {curBs : List (BitVec 8)} (e : ChainEpochPB) {Frame : SepProp}
    (hvf : VecCapFacts (ab 0 + 24#64) bufPtr cap)
    (hfit_e : curBs.length + (encodeMessage ChainEpochPB.encodeRaw 3#32 e).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 68
      [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 (BitVec.ofNat 64 rem),
        .int .w64 (selfPtr + 0x80#64), .int .w64 epPtr, .int .w64 0x1a#64, .int .w64 wInner]
      (ChainEpochPBOwn m.Block epPtr dq e ∗
        SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap
          (curBs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e) ∗ Frame)
      tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 69
      [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 (BitVec.ofNat 64 rem),
        .int .w64 (selfPtr + 0x80#64), .int .w64 epPtr, .int .w64 0x1a#64, .int .w64 wInner]
      (ChainEpochPBOwn m.Block epPtr dq e ∗
        SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curBs ∗ Frame) tailPost := by
  have he_len := encodeMessage_length ChainEpochPB.encodeRaw 3#32 e ⟨by decide, by decide⟩
  have he_ge2 := encodeMessage_len_ge_two ChainEpochPB.encodeRaw 3#32 e ⟨by decide, by decide⟩
  have hcap63 := hvf.2.1
  pq_push_byte curBs 0x1a#8 hvf
  refine pq_call_encLen (R := _) (pqOk_encLen_epoch deps epPtr e) rfl
    (by change (ChainEpochPB.encodeRaw e).length < 2 ^ 63; omega) (by sep_frame; exact Entails.rfl) ?_
  prog_steps_block
  refine pq_call_varint_vf deps (BitVec.ofNat 64 (ChainEpochPB.encodedLen e)) (curBs ++ [0x1a#8]) hvf rfl
    (by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]
        change curBs.length + 1 + varintLen (BitVec.ofNat 64 (ChainEpochPB.encodeRaw e).length) ≤ cap; omega)
    (by sep_frame; exact Entails.rfl) fun _ => ?_
  set cur1 := (curBs ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 (ChainEpochPB.encodedLen e))
  have he_msg : curBs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e =
      cur1 ++ encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send ++
        encodeOptMessage EpochDirectionPB.encodeRaw 2#32 e.recv := by
    unfold encodeMessage; rw [encodeKey_3_lenDelim]
    change curBs ++ ([0x1a#8] ++ encodeVarint (BitVec.ofNat 64 (ChainEpochPB.encodedLen e)) ++
      (encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send ++
        encodeOptMessage EpochDirectionPB.encodeRaw 2#32 e.recv)) = _
    simp only [cur1, List.append_assoc]
  have hfit_tot : (curBs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e).length ≤ cap := by
    rw [List.length_append]; exact hfit_e
  dsimp only [ChainEpochPBOwn]
  refine pq_sep_pull_pure_mid fun hep_p => ?_
  have hpack_ep : (OptEpochDirectionPBOwn m.Block epPtr dq e.send ∗
      OptEpochDirectionPBOwn m.Block (epPtr + 0x38#64) dq e.recv) ⊢
      ChainEpochPBOwn m.Block epPtr dq e := pure_sepConj_intro_left hep_p Entails.rfl
  have hb72 : ∀ curS, curS = cur1 ++ encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send →
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 72
        [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 (BitVec.ofNat 64 rem),
          .int .w64 (selfPtr + 0x80#64), .int .w64 epPtr, .int .w64 0x1a#64, .int .w64 wInner]
        (OptEpochDirectionPBOwn m.Block epPtr dq e.send ∗
          OptEpochDirectionPBOwn m.Block (epPtr + 0x38#64) dq e.recv ∗
          SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curS ∗ Frame) tailPost := by
    intro curS hcurS
    refine wp_peek_optEpochDir (epPtr + 0x38#64) dq e.recv (by sep_frame; exact Entails.rfl) fun _ _ heqR hrRep => ?_
    prog_enter; prog_steps_block
    cases hrecv : e.recv
    on_goal 1 =>
      rw [hrecv] at heqR hrRep; dsimp only [Option.isNone] at heqR
      refine pq_condBr_true heqR ?_; refine pq_apply hrRep ?_
      rw [← hrecv, show curS = curS ++ encodeOptMessage EpochDirectionPB.encodeRaw 2#32 e.recv by rw [hrecv]; simp [encodeOptMessage]]
    on_goal 2 =>
      rename_i rd
      rw [hrecv] at heqR hrRep; dsimp only [Option.isNone] at heqR
      refine pq_condBr_false heqR ?_; refine pq_apply hrRep ?_
      refine pq_apply (show OptEpochDirectionPBOwn m.Block (epPtr + 0x38#64) dq (some rd) ⊢
        EpochDirectionPBOwn m.Block (epPtr + 0x38#64) dq rd from Entails.rfl) ?_
      prog_enter; prog_steps_block
      refine pq_call_msgDyn1 (R := _) (pqOk_epochDir deps 2#32 (epPtr + 0x38#64) (ab 0 + 24#64) bufPtr rd cap curS) rfl
        ⟨by decide, by decide, by decide, by rw [he_msg, ← hcurS, hrecv] at hfit_tot; dsimp only [encodeOptMessage] at hfit_tot; rw [List.length_append] at hfit_tot; exact hfit_tot⟩
        (by sep_frame; exact Entails.rfl) fun _ => ?_
      prog_term
      rw [show curS ++ encodeMessage EpochDirectionPB.encodeRaw 2#32 rd =
          curS ++ encodeOptMessage EpochDirectionPB.encodeRaw 2#32 e.recv by rw [hrecv]; rfl]
      refine pq_apply (pack_optEpochDir hrecv) ?_
    all_goals (
      rw [show curS ++ encodeOptMessage EpochDirectionPB.encodeRaw 2#32 e.recv =
          curBs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e by rw [hcurS, ← he_msg]]
      refine pq_apply hpack_ep ?_; exact pq_conseq (by sep_perm) hk)
  refine wp_peek_optEpochDir epPtr dq e.send (by sep_frame; exact Entails.rfl) fun _ _ heqS hsRep => ?_
  prog_steps_block
  cases hsend : e.send
  on_goal 1 =>
    rw [hsend] at heqS hsRep; dsimp only [Option.isNone] at heqS
    refine pq_condBr_true heqS ?_; refine pq_apply hsRep ?_
    rw [← hsend, show cur1 = cur1 ++ encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send by rw [hsend]; simp [encodeOptMessage]]
  on_goal 2 =>
    rename_i sd
    rw [hsend] at heqS hsRep; dsimp only [Option.isNone] at heqS
    refine pq_condBr_false heqS ?_; refine pq_apply hsRep ?_
    refine pq_apply (show OptEpochDirectionPBOwn m.Block epPtr dq (some sd) ⊢
      EpochDirectionPBOwn m.Block epPtr dq sd from Entails.rfl) ?_
    prog_enter; prog_steps_block
    refine pq_call_msgDyn1 (R := _) (pqOk_epochDir deps 1#32 epPtr (ab 0 + 24#64) bufPtr sd cap cur1) rfl
      ⟨by decide, by decide, by decide, by rw [he_msg, hsend] at hfit_tot; dsimp only [encodeOptMessage] at hfit_tot; simp only [List.length_append] at hfit_tot; omega⟩
      (by sep_frame; exact Entails.rfl) fun _ => ?_
    prog_term
    rw [show cur1 ++ encodeMessage EpochDirectionPB.encodeRaw 1#32 sd =
        cur1 ++ encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send by rw [hsend]; rfl]
    refine pq_apply (pack_optEpochDir hsend) ?_
  all_goals exact pq_conseq (by sep_perm) (hb72 _ rfl)

private theorem b69_epoch_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr wInner : BitVec 64} {cap : Nat}
    (hvf : VecCapFacts (ab 0 + 24#64) bufPtr cap) :
    ∀ (rest : List ChainEpochPB) (e : ChainEpochPB) (epPtr : BitVec 64)
      (curBs : List (BitVec 8)) (Frame : SepProp),
      (rest.length + 1) * 112 < 2 ^ 63 →
      curBs.length + (encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e :: rest)).length ≤ cap →
      (∀ (u2 u4 : BitVec 64),
        PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 75
          [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 u2,
            .int .w64 (selfPtr + 0x80#64), .int .w64 u4, .int .w64 wInner]
          (ChainEpochPBOwn m.Block epPtr dq e ∗ ChainEpochPBSliceOwn m.Block (epPtr + 0x70#64) dq rest ∗
            SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap
              (curBs ++ encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e :: rest)) ∗ Frame)
          tailPost) →
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 69
        [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 (BitVec.ofNat 64 ((rest.length + 1) * 112)),
          .int .w64 (selfPtr + 0x80#64), .int .w64 epPtr, .int .w64 0x1a#64, .int .w64 wInner]
        (ChainEpochPBOwn m.Block epPtr dq e ∗ ChainEpochPBSliceOwn m.Block (epPtr + 0x70#64) dq rest ∗
          SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curBs ∗ Frame) tailPost := by
  intro rest; induction rest with
  | nil =>
    intro e epPtr curBs Frame _ hfit hk
    have hrep_eq : encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 [e] =
        encodeMessage ChainEpochPB.encodeRaw 3#32 e := by unfold encodeRepeatedMessage; simp
    refine pq_conseq (by sep_perm) (b69_one_epoch_ok deps (curBs := curBs)
      (Frame := ChainEpochPBSliceOwn m.Block (epPtr + 0x70#64) dq [] ∗ Frame) e hvf (by rw [hrep_eq] at hfit; exact hfit) ?_)
    dsimp only [PqEncWP]; prog_enter; prog_steps_block
    rw [hrep_eq] at hk; exact pq_conseq (by sep_perm) (hk _ _)
  | cons e' rest' ih =>
    intro e epPtr curBs Frame hrem hfit hk
    have hrep_eq : encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e :: e' :: rest') =
        encodeMessage ChainEpochPB.encodeRaw 3#32 e ++ encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e' :: rest') := rfl
    refine pq_conseq (by sep_perm) (b69_one_epoch_ok deps (curBs := curBs)
      (Frame := ChainEpochPBSliceOwn m.Block (epPtr + 0x70#64) dq (e' :: rest') ∗ Frame) e hvf
      (by rw [hrep_eq, List.length_append] at hfit; omega) ?_)
    dsimp only [PqEncWP]; prog_enter; prog_steps_block
    refine pq_condBr_false (bv64_sub_112_eq_false (by simp) hrem) ?_
    have hlen' : (e' :: rest').length = rest'.length + 1 := rfl
    rw [bv64_sub_112 hrem, hlen']; dsimp only [ChainEpochPBSliceOwn]
    refine pq_conseq (by sep_perm) (ih e' (epPtr + 0x70#64) (curBs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e)
      (ChainEpochPBOwn m.Block epPtr dq e ∗ Frame) (by omega)
      (by rw [List.length_append]; rw [hrep_eq, List.length_append] at hfit; omega) ?_)
    intro u2 u4; have hk' := hk u2 u4
    rw [List.append_assoc, ← hrep_eq]; dsimp only [ChainEpochPBSliceOwn] at hk'
    exact pq_conseq (by sep_perm) hk'

private theorem b58_chain_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr wChain u5 wInner : BitVec 64} {cap : Nat} {curBs : List (BitVec 8)}
    (optChain : Option ChainPB) {Frame : SepProp}
    (hvf : VecCapFacts (ab 0 + 24#64) bufPtr cap)
    (hwChain : (wChain + 1#64 == 0#64) = optChain.isNone)
    (hfit : curBs.length + (encodeOptMessage ChainPB.encodeRaw 2#32 optChain).length ≤ cap)
    (hk : ∀ (u1 u2 u3 : BitVec 64),
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 84
        [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 u1, .int .w64 (selfPtr + 0x80#64),
          .int .w64 u2, .int .w64 u3, .int .w64 wInner]
        (OptChainPBOwn m.Block (selfPtr + 0x30#64) dq optChain ∗
          SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap
            (curBs ++ encodeOptMessage ChainPB.encodeRaw 2#32 optChain) ∗ Frame)
        tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 58
      [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wChain, .int .w64 (selfPtr + 0x80#64),
        .int .w64 (selfPtr + 0x30#64), .int .w64 u5, .int .w64 wInner]
      (OptChainPBOwn m.Block (selfPtr + 0x30#64) dq optChain ∗
        SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curBs ∗ Frame) tailPost := by
  dsimp only [PqEncWP]; prog_enter; prog_steps_block
  cases optChain with
  | none =>
    dsimp only [Option.isNone] at hwChain
    refine pq_condBr_true hwChain ?_
    simp only [encodeOptMessage, List.append_nil] at hk
    exact pq_conseq (by sep_perm) (hk _ _ _)
  | some ch =>
    dsimp only [Option.isNone] at hwChain
    refine pq_condBr_false hwChain ?_
    dsimp only [OptChainPBOwn, encodeOptMessage] at hfit hk ⊢
    have hch_len := encodeMessage_length ChainPB.encodeRaw 2#32 ch ⟨by decide, by decide⟩
    have hch_ge2 := encodeMessage_len_ge_two ChainPB.encodeRaw 2#32 ch ⟨by decide, by decide⟩
    have hcap63 := hvf.2.1
    pq_push_byte curBs 0x12#8 hvf
    refine pq_call_encLen (R := _) (pqOk_encLen_chain deps (selfPtr + 0x30#64) ch) rfl
      (by change (ChainPB.encodeRaw ch).length < 2 ^ 63; omega) (by sep_frame; exact Entails.rfl) ?_
    prog_steps_block
    refine pq_call_varint_vf deps (BitVec.ofNat 64 (ChainPB.encodedLen ch)) (curBs ++ [0x12#8]) hvf rfl
      (by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]
          change curBs.length + 1 + varintLen (BitVec.ofNat 64 (ChainPB.encodeRaw ch).length) ≤ cap; omega)
      (by sep_frame; exact Entails.rfl) fun _ => ?_
    set cur1 := (curBs ++ [0x12#8]) ++ encodeVarint (BitVec.ofNat 64 (ChainPB.encodedLen ch))
    have hch_msg : curBs ++ encodeMessage ChainPB.encodeRaw 2#32 ch =
        cur1 ++ encodeInt32Field 1#32 ch.direction ++ encodeUint64Field 2#32 ch.currentEpoch ++
          encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links ++
          encodeBytesField 4#32 ch.nextRoot ++ encodeUint64Field 5#32 ch.sendEpoch ++
          encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params := by
      unfold encodeMessage; rw [encodeKey_2_lenDelim]
      change curBs ++ ([0x12#8] ++ encodeVarint (BitVec.ofNat 64 (ChainPB.encodedLen ch)) ++
        (encodeInt32Field 1#32 ch.direction ++ encodeUint64Field 2#32 ch.currentEpoch ++
          encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links ++
          encodeBytesField 4#32 ch.nextRoot ++ encodeUint64Field 5#32 ch.sendEpoch ++
          encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params)) = _
      simp only [cur1, List.append_assoc]
    have hch_fit : (curBs ++ encodeMessage ChainPB.encodeRaw 2#32 ch).length ≤ cap := by
      rw [List.length_append]; exact hfit
    refine pq_conseq (by sep_perm : _ ⊢ ChainPBOwn m.Block (selfPtr + 0x30#64) dq ch ∗ _) ?_
    dsimp only [ChainPBOwn]
    refine wp_pull_ex fun lCap => wp_pull_ex fun lBuf => wp_pull_pure fun hlP => ?_
    have ha38 : (selfPtr + 0x30#64) + 8#64 = selfPtr + 0x38#64 := by rw [BitVec.add_assoc]; rfl
    have ha40 : (selfPtr + 0x30#64) + 0x10#64 = selfPtr + 0x40#64 := by rw [BitVec.add_assoc]; rfl
    have ha48 : (selfPtr + 0x30#64) + 0x18#64 = selfPtr + 0x48#64 := by rw [BitVec.add_assoc]; rfl
    have ha60 : (selfPtr + 0x30#64) + 0x30#64 = selfPtr + 0x60#64 := by rw [BitVec.add_assoc]; rfl
    have ha68 : (selfPtr + 0x30#64) + 0x38#64 = selfPtr + 0x68#64 := by rw [BitVec.add_assoc]; rfl
    have ha70 : (selfPtr + 0x30#64) + 0x40#64 = selfPtr + 0x70#64 := by rw [BitVec.add_assoc]; rfl
    have ha7c : (selfPtr + 0x30#64) + 0x4c#64 = selfPtr + 0x7c#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha38, ha40, ha48, ha60, ha68, ha70, ha7c]
    let linksMem : SepProp := if lCap = 0 then emp else ChainEpochPBSliceOwn m.Block lBuf dq ch.links ∗
      (if dq = .full then ptsToUninit (lBuf + BitVec.ofNat 64 (ch.links.length * 112)) ((lCap - ch.links.length) * 112) ∗
        m.Block lBuf (lCap * 112) else emp)
    let chMem : SepProp :=
      ptsToU64 (selfPtr + 0x30#64) dq (BitVec.ofNat 64 lCap) ∗ ptsToU64 (selfPtr + 0x38#64) dq lBuf ∗
      ptsToU64 (selfPtr + 0x40#64) dq (BitVec.ofNat 64 ch.links.length) ∗ linksMem ∗
      SpqrByteVecOwn m.Block (selfPtr + 0x48#64) dq ch.nextRoot ∗ ptsToU64 (selfPtr + 0x60#64) dq ch.currentEpoch ∗
      ptsToU64 (selfPtr + 0x68#64) dq ch.sendEpoch ∗ OptChainParamsPBOwn (selfPtr + 0x70#64) dq ch.params ∗
      ptsToU32 (selfPtr + 0x7c#64) dq ch.direction
    have hpack_ch : chMem ⊢ ChainPBOwn m.Block (selfPtr + 0x30#64) dq ch := by
      dsimp only [chMem, linksMem]; rw [← ha38, ← ha40, ← ha48, ← ha60, ← ha68, ← ha70, ← ha7c]; exact pack_chainPBOwn hlP
    have hb82 : ∀ (u2 u4 u5' : BitVec 64) curP,
        curP = cur1 ++ encodeInt32Field 1#32 ch.direction ++ encodeUint64Field 2#32 ch.currentEpoch ++
          encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links ++
          encodeBytesField 4#32 ch.nextRoot ++ encodeUint64Field 5#32 ch.sendEpoch →
        PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 82
          [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 u2, .int .w64 (selfPtr + 0x80#64),
            .int .w64 u4, .int .w64 u5', .int .w64 wInner]
          (chMem ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curP ∗ Frame) tailPost := by
      intro u2 u4 u5' curP hcurP; dsimp only [chMem] at hpack_ch ⊢
      cases hpar : ch.params with
      | none =>
        refine pq_conseq (by sep_perm : _ ⊢ OptChainParamsPBOwn (selfPtr + 0x70#64) dq none ∗ _) ?_
        dsimp only [OptChainParamsPBOwn]; refine wp_pull_ex fun tail => wp_pull_pure fun htp => ?_
        prog_enter; prog_steps_block
        have hrep_p : (ptsToU32 (selfPtr + 0x70#64) dq 0#32 ∗ ptsTo ((selfPtr + 0x70#64) + 4#64) dq tail) ⊢
            OptChainParamsPBOwn (selfPtr + 0x70#64) dq none := pack_ex_pure tail htp Entails.rfl
        rw [hpar] at hpack_ch; rw [hch_msg, ← hcurP, hpar] at hk; simp only [encodeOptMessage, List.append_nil] at hk
        refine pq_apply hrep_p ?_; refine pq_apply hpack_ch ?_; exact pq_conseq (by sep_perm) (hk _ _ _)
      | some p =>
        refine pq_conseq (by sep_perm : _ ⊢ OptChainParamsPBOwn (selfPtr + 0x70#64) dq (some p) ∗ _) ?_
        dsimp only [OptChainParamsPBOwn]; refine wp_pull_pure fun htp => ?_
        have ha74 : (selfPtr + 0x70#64) + 4#64 = selfPtr + 0x74#64 := by rw [BitVec.add_assoc]; rfl
        have ha78 : (selfPtr + 0x70#64) + 8#64 = selfPtr + 0x78#64 := by rw [BitVec.add_assoc]; rfl
        rw [ha74, ha78]; prog_enter; prog_steps_block; prog_enter; prog_steps_block
        refine pq_call_chainParams deps (R := _) 6#32 p _ _ _ (ab 0 + 24#64) bufPtr cap curP rfl
          ⟨by decide, by bv_omega, by bv_omega, by decide, by decide, by
            rw [hch_msg, ← hcurP, hpar] at hch_fit; dsimp only [encodeOptMessage] at hch_fit
            rw [List.length_append] at hch_fit; exact hch_fit⟩ (by sep_frame; exact Entails.rfl) fun _ => ?_
        prog_term
        have hrep_p : (ptsToU32 (selfPtr + 0x70#64) dq 1#32 ∗ ptsToU32 (selfPtr + 0x74#64) dq p.maxJump ∗
            ptsToU32 (selfPtr + 0x78#64) dq p.maxOooKeys) ⊢ OptChainParamsPBOwn (selfPtr + 0x70#64) dq (some p) := by
          dsimp only [OptChainParamsPBOwn]; rw [ha74, ha78]; exact pure_sepConj_intro_left htp Entails.rfl
        rw [hpar] at hpack_ch; rw [hch_msg, ← hcurP, hpar] at hk; dsimp only [encodeOptMessage] at hk
        refine pq_apply hrep_p ?_; refine pq_apply hpack_ch ?_; exact pq_conseq (by sep_perm) (hk _ _ _)
    have hb79 : ∀ (u2 u4 u5' : BitVec 64) curSE,
        curSE = cur1 ++ encodeInt32Field 1#32 ch.direction ++ encodeUint64Field 2#32 ch.currentEpoch ++
          encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links ++ encodeBytesField 4#32 ch.nextRoot →
        PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 79
          [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 u2, .int .w64 (selfPtr + 0x80#64),
            .int .w64 u4, .int .w64 u5', .int .w64 wInner]
          (chMem ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curSE ∗ Frame) tailPost := by
      intro u2 u4 u5' curSE hcurSE; dsimp only [chMem]; dsimp only [PqEncWP]; prog_enter; prog_steps_block
      pq_step_u64 deps hvf curSE 5#32 0x28#8 encodeKey_5_varint ch.sendEpoch
        (by rw [hch_msg, ← hcurSE] at hch_fit; simp only [List.length_append] at hch_fit; omega)
      all_goals (rw [hcurSE]; exact pq_conseq (by dsimp only [chMem]; sep_perm) (hb82 _ _ _ _ rfl))
    have hb75 : ∀ (u2 u4 : BitVec 64) curNR,
        curNR = cur1 ++ encodeInt32Field 1#32 ch.direction ++ encodeUint64Field 2#32 ch.currentEpoch ++
          encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links →
        PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 75
          [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 u2,
            .int .w64 (selfPtr + 0x80#64), .int .w64 u4, .int .w64 wInner]
          (chMem ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curNR ∗ Frame) tailPost := by
      intro u2 u4 curNR hcurNR; dsimp only [chMem]
      pq_step_bytes deps hvf (selfPtr + 0x48#64) (selfPtr + 0x50#64) (selfPtr + 0x58#64) ch.nextRoot curNR
        4#32 0x22#8 encodeKey_4_lenDelim
        (by rw [hch_msg, ← hcurNR] at hch_fit; simp only [List.length_append] at hch_fit; omega)
      all_goals (rw [hcurNR]; exact pq_conseq (by dsimp only [chMem]; sep_perm) (hb79 _ _ _ _ rfl))
    have hb66 : ∀ (u2 u4 : BitVec 64) curL,
        curL = cur1 ++ encodeInt32Field 1#32 ch.direction ++ encodeUint64Field 2#32 ch.currentEpoch →
        PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 66
          [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 u2,
            .int .w64 (selfPtr + 0x80#64), .int .w64 u4, .int .w64 wInner]
          (chMem ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curL ∗ Frame) tailPost := by
      intro u2 u4 curL hcurL; dsimp only [chMem]; dsimp only [PqEncWP]; prog_enter; prog_steps_block
      by_cases hnil : ch.links = []
      · refine pq_condBr_true (by simp [hnil]) ?_
        exact pq_conseq (by dsimp only [chMem]; sep_perm) (hb75 _ _ curL (by rw [hcurL, hnil]; simp [encodeRepeatedMessage]))
      · cases hls : ch.links with
        | nil => exact absurd hls hnil
        | cons e rest =>
          have hln_lt : (e :: rest).length < 2 ^ 64 := by rw [hls] at hlP; omega
          have hln_ne : BitVec.ofNat 64 (e :: rest).length ≠ 0#64 := fun h => by
            have := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hln_lt, BitVec.toNat_zero] at this
            simp only [List.length_cons] at this; omega
          refine pq_condBr_false (beq_false_of_ne hln_ne) ?_
          have hlCap_nz : lCap ≠ 0 := by rw [hls] at hlP; simp only [List.length_cons] at hlP; omega
          have hrem : (rest.length + 1) * 112 < 2 ^ 63 := by rw [hls] at hlP; simp only [List.length_cons] at hlP; omega
          have hlinks_eq : linksMem = (ChainEpochPBOwn m.Block lBuf dq e ∗
              ChainEpochPBSliceOwn m.Block (lBuf + 0x70#64) dq rest ∗
              (if dq = .full then ptsToUninit (lBuf + BitVec.ofNat 64 (ch.links.length * 112))
                ((lCap - ch.links.length) * 112) ∗ m.Block lBuf (lCap * 112) else emp)) := by
            dsimp only [linksMem]; rw [ite_eq_right (fun h => absurd h hlCap_nz), hls]
            dsimp only [ChainEpochPBSliceOwn]; rw [sepConj_assoc]
          rw [hlinks_eq]; prog_enter; prog_steps_block
          rw [show (e :: rest).length = rest.length + 1 from rfl, bv64_mul_112_shl hrem]
          refine pq_conseq (by sep_perm) (b69_epoch_loop_ok deps (selfPtr := selfPtr) (outVecPtr := outVecPtr)
            (wInner := wInner) hvf rest e lBuf curL _ hrem
            (by rw [hch_msg, ← hcurL, hls] at hch_fit; simp only [List.length_append] at hch_fit; omega) ?_)
          intro u2' u4'
          have hnext := hb75 u2' u4' (curL ++ encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e :: rest)) (by rw [hcurL, hls])
          dsimp only [chMem] at hnext; rw [hlinks_eq, hls] at hnext; rw [hls]
          exact pq_conseq (by sep_perm) hnext
    have hb63 : ∀ (u2 u4 : BitVec 64) curCE,
        curCE = cur1 ++ encodeInt32Field 1#32 ch.direction →
        PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 63
          [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 u2,
            .int .w64 (selfPtr + 0x80#64), .int .w64 u4, .int .w64 wInner]
          (chMem ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curCE ∗ Frame) tailPost := by
      intro u2 u4 curCE hcurCE; dsimp only [chMem]; dsimp only [PqEncWP]; prog_enter; prog_steps_block
      pq_step_u64 deps hvf curCE 2#32 0x10#8 encodeKey_2_varint ch.currentEpoch
        (by rw [hch_msg, ← hcurCE] at hch_fit; simp only [List.length_append] at hch_fit; omega)
      all_goals (rw [hcurCE]; exact pq_conseq (by dsimp only [chMem]; sep_perm) (hb66 _ _ _ rfl))
    prog_steps_block
    pq_step_i32 deps hvf cur1 1#32 0x08#8 encodeKey_1_varint ch.direction
      (by rw [hch_msg] at hch_fit; simp only [List.length_append] at hch_fit; omega)
    all_goals exact pq_conseq (by dsimp only [chMem]; sep_perm) (hb63 _ _ _ rfl)

/-! ## 5. Entry (`B0..B29`, `B37`), `VersionNegotiationPB` (`B30..B57`), & Top-Level Bridge -/

private theorem bv64_bit63_and_zero {n : Nat} (hlt : n < 2 ^ 62) :
    ((BitVec.ofNat 64 n &&& 0x8000000000000000#64) == 0#64) = true := by
  have : (BitVec.ofNat 64 n &&& 0x8000000000000000#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h63 : i = 63
    · subst h63; rw [bit63_ofNat_lt62 hlt]; rfl
    · have : (0x8000000000000000#64 : BitVec 64).getLsbD i = false := by
        simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
        exact Nat.testBit_two_pow_of_ne (Ne.symm h63)
      rw [this, Bool.and_false]
  rw [this]; rfl

local macro "pq_step_chainParams_measure" selfPtr:term:arg dq:term:arg vn:term:arg p:term:arg
    hcp:term:arg hbZero:term:arg hbNz:term:arg : tactic =>
  `(tactic| (
    have hcp_ := $hcp
    rw [hcp_]
    refine pq_conseq (by sep_perm : _ ⊢ OptChainParamsPBOwn ($selfPtr + 0x18#64) $dq (some $p) ∗ _) ?_
    dsimp only [OptChainParamsPBOwn]; refine wp_pull_pure fun htp => ?_
    have ha1c : ($selfPtr + 0x18#64) + 4#64 = $selfPtr + 0x1c#64 := by rw [BitVec.add_assoc]; rfl
    have ha20 : ($selfPtr + 0x18#64) + 8#64 = $selfPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha1c, ha20]
    have hpack_par : (ptsToU32 ($selfPtr + 0x18#64) $dq 1#32 ∗
        ptsToU32 ($selfPtr + 0x1c#64) $dq ($p).maxJump ∗ ptsToU32 ($selfPtr + 0x20#64) $dq ($p).maxOooKeys) ⊢
        OptChainParamsPBOwn ($selfPtr + 0x18#64) $dq ($vn).chainParams := by
      rw [hcp_]; dsimp only [OptChainParamsPBOwn]; rw [ha1c, ha20]; exact pure_sepConj_intro_left htp Entails.rfl
    prog_enter; prog_steps_block
    by_cases hjz : ($p).maxJump = 0#32
    · refine pq_condBr_true (by simp [hjz]) ?_
      refine pq_apply hpack_par ?_; prog_enter; prog_steps_block
      by_cases hoz : ($p).maxOooKeys = 0#32
      · refine pq_condBr_false (by simp [hoz]) ?_
        exact pq_conseq (by sep_perm) ($hbZero 2 (by simp [u32VarintFieldEncodedLen, hjz]) hoz)
      · refine pq_condBr_true (bne_iff_ne.mpr hoz) ?_
        exact pq_conseq (by sep_perm) ($hbNz 2 (by simp [u32VarintFieldEncodedLen, hjz]) hoz)
    · refine pq_condBr_false (beq_false_of_ne hjz) ?_
      refine pq_apply hpack_par ?_; prog_enter; prog_steps_block
      rw [hw_varint_v5_bv, hw_u32_maxjump_len_vdec hjz]
      by_cases hoz : ($p).maxOooKeys = 0#32
      · refine pq_condBr_true (by simp [hoz]) ?_
        exact pq_conseq (by sep_perm) ($hbZero _ rfl hoz)
      · refine pq_condBr_false (beq_false_of_ne hoz) ?_
        exact pq_conseq (by sep_perm) ($hbNz _ rfl hoz)))

private theorem b30_vn_encode_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr wChain wInner : BitVec 64} {cap : Nat}
    (vn : VersionNegotiationPB) {Frame : SepProp}
    (hvf : VecCapFacts (ab 0 + 24#64) bufPtr cap)
    (hfit : (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn).length ≤ cap)
    (hk : ∀ (AbPrefix : SepProp), (AbPrefix ⊢ |==> ptsToUninit (ab 0) 24) →
      ∀ (u5 : BitVec 64),
        PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 58
          [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wChain, .int .w64 (selfPtr + 0x80#64),
            .int .w64 (selfPtr + 0x30#64), .int .w64 u5, .int .w64 wInner]
          (AbPrefix ∗
            VersionNegotiationPBOwn m.Block selfPtr dq vn ∗
            SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap
              (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn) ∗ Frame)
          tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 30
      [.int .w64 bufPtr, .int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wChain,
        .int .w64 (selfPtr + 0x80#64), .int .w64 (selfPtr + 0x30#64), .int .w64 wInner]
      (ptsToUninit (ab 0) 24 ∗
        VersionNegotiationPBOwn m.Block selfPtr dq vn ∗
        SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap [] ∗ Frame) tailPost := by
  have hvn_mlen := encodeMessage_length VersionNegotiationPB.encodeRaw 1#32 vn ⟨by decide, by decide⟩
  have hvn_ge2 := encodeMessage_len_ge_two VersionNegotiationPB.encodeRaw 1#32 vn ⟨by decide, by decide⟩
  have hcap63 := hvf.2.1
  set akLen := (encodeBytesField 1#32 vn.authKey).length
  set dirLen := i32VarintFieldEncodedLen vn.direction
  set mvLen := i32VarintFieldEncodedLen vn.minVersion
  set cpLen := (encodeOptMessage ChainParamsPB.encodeRaw 4#32 vn.chainParams).length
  have hraw_len : (VersionNegotiationPB.encodeRaw vn).length = akLen + dirLen + mvLen + cpLen := vn_encodeRaw_len vn
  refine pq_conseq (by sep_perm : _ ⊢ VersionNegotiationPBOwn m.Block selfPtr dq vn ∗ _) ?_
  dsimp only [VersionNegotiationPBOwn]; refine wp_pull_ex fun vPad => wp_pull_pure fun hvP => ?_
  let vnTail : SepProp := OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗
    ptsToU32 (selfPtr + 0x24#64) dq vn.direction ∗ ptsToU32 (selfPtr + 0x28#64) dq vn.minVersion ∗
    ptsTo (selfPtr + 0x2c#64) dq vPad
  have hpack_vn : (SpqrByteVecOwn m.Block selfPtr dq vn.authKey ∗ vnTail) ⊢
      VersionNegotiationPBOwn m.Block selfPtr dq vn := by
    dsimp only [VersionNegotiationPBOwn, vnTail]; exact pack_ex_pure vPad hvP Entails.rfl
  set cur1 := [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length)
  have hvn_msg : encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn =
      cur1 ++ encodeBytesField 1#32 vn.authKey ++ encodeInt32Field 2#32 vn.direction ++
        encodeInt32Field 3#32 vn.minVersion ++ encodeOptMessage ChainParamsPB.encodeRaw 4#32 vn.chainParams := by
    unfold encodeMessage; rw [encodeKey_1_lenDelim]
    change [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length) ++
      (encodeBytesField 1#32 vn.authKey ++ encodeInt32Field 2#32 vn.direction ++
        encodeInt32Field 3#32 vn.minVersion ++ encodeOptMessage ChainParamsPB.encodeRaw 4#32 vn.chainParams) = _
    simp only [cur1, List.append_assoc]
  let cpTag : BitVec 32 := match vn.chainParams with | none => 0#32 | some _ => 1#32
  have hb56 : ∀ (AbPrefix : SepProp) (habP : AbPrefix ⊢ |==> ptsToUninit (ab 0) 24) (u5 : BitVec 64) curC,
      curC = cur1 ++ encodeBytesField 1#32 vn.authKey ++ encodeInt32Field 2#32 vn.direction ++ encodeInt32Field 3#32 vn.minVersion →
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 56
        [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wChain, .int .w64 (selfPtr + 0x80#64),
          .int .w64 (selfPtr + 0x30#64), .int .w64 u5, .int .w64 wInner, .int .w64 (cpTag.zeroExtend 64)]
        (AbPrefix ∗ SpqrByteVecOwn m.Block selfPtr dq vn.authKey ∗ vnTail ∗
          SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curC ∗ Frame) tailPost := by
    intro AbPrefix habP u5 curC hcurC; dsimp only [vnTail] at hpack_vn ⊢
    dsimp only [PqEncWP]; prog_enter; prog_steps_block
    cases hcp : vn.chainParams with
    | none =>
      refine pq_condBr_true (by simp [cpTag, hcp]) ?_
      rw [hcp] at hpack_vn; have hk' := hk AbPrefix habP u5
      rw [hvn_msg, ← hcurC, hcp] at hk'; simp only [encodeOptMessage, List.append_nil] at hk'
      refine pq_apply hpack_vn ?_; exact pq_conseq (by sep_perm) hk'
    | some p =>
      refine pq_condBr_false (by simp [cpTag, hcp]) ?_
      refine pq_conseq (by sep_perm : _ ⊢ OptChainParamsPBOwn (selfPtr + 0x18#64) dq (some p) ∗ _) ?_
      dsimp only [OptChainParamsPBOwn]; refine wp_pull_pure fun htp => ?_
      have ha1c : (selfPtr + 0x18#64) + 4#64 = selfPtr + 0x1c#64 := by rw [BitVec.add_assoc]; rfl
      have ha20 : (selfPtr + 0x18#64) + 8#64 = selfPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha1c, ha20]; prog_enter; prog_steps_block
      refine pq_call_chainParams deps (R := _) 4#32 p _ _ _ (ab 0 + 24#64) bufPtr cap curC rfl
        ⟨by decide, by bv_omega, by bv_omega, by decide, by decide, by
          rw [hvn_msg, ← hcurC, hcp] at hfit; dsimp only [encodeOptMessage] at hfit
          rw [List.length_append] at hfit; exact hfit⟩ (by sep_frame; exact Entails.rfl) fun _ => ?_
      prog_term
      have hrep_p : (ptsToU32 (selfPtr + 0x18#64) dq 1#32 ∗ ptsToU32 (selfPtr + 0x1c#64) dq p.maxJump ∗
          ptsToU32 (selfPtr + 0x20#64) dq p.maxOooKeys) ⊢ OptChainParamsPBOwn (selfPtr + 0x18#64) dq (some p) := by
        dsimp only [OptChainParamsPBOwn]; rw [ha1c, ha20]; exact pure_sepConj_intro_left htp Entails.rfl
      rw [hcp] at hpack_vn; have hk' := hk AbPrefix habP u5
      rw [hvn_msg, ← hcurC, hcp] at hk'; dsimp only [encodeOptMessage] at hk'
      refine pq_apply hrep_p ?_; refine pq_apply hpack_vn ?_; exact pq_conseq (by sep_perm) hk'
  have hb53 : ∀ (AbPrefix : SepProp) (habP : AbPrefix ⊢ |==> ptsToUninit (ab 0) 24) curM,
      curM = cur1 ++ encodeBytesField 1#32 vn.authKey ++ encodeInt32Field 2#32 vn.direction →
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 53
        [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wChain, .int .w64 (selfPtr + 0x80#64),
          .int .w64 (selfPtr + 0x30#64), .int .w64 (vn.minVersion.signExtend 64),
          .int .w64 wInner, .int .w64 (cpTag.zeroExtend 64)]
        (AbPrefix ∗ SpqrByteVecOwn m.Block selfPtr dq vn.authKey ∗ vnTail ∗
          SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curM ∗ Frame) tailPost := by
    intro AbPrefix habP curM hcurM; dsimp only [PqEncWP]; prog_enter; prog_steps_block; rw [sext32_trunc32]
    pq_step_i32 deps hvf curM 3#32 0x18#8 encodeKey_3_varint vn.minVersion
      (by rw [hvn_msg, ← hcurM] at hfit; simp only [List.length_append] at hfit; omega)
    all_goals (rw [hcurM]; exact pq_conseq (by sep_perm) (hb56 AbPrefix habP _ _ rfl))
  have hb50 : ∀ (AbPrefix : SepProp) (habP : AbPrefix ⊢ |==> ptsToUninit (ab 0) 24) curD,
      curD = cur1 ++ encodeBytesField 1#32 vn.authKey →
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 50
        [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wChain, .int .w64 (selfPtr + 0x80#64),
          .int .w64 (selfPtr + 0x30#64), .int .w64 (vn.minVersion.signExtend 64),
          .int .w64 wInner, .int .w64 (vn.direction.signExtend 64), .int .w64 (cpTag.zeroExtend 64)]
        (AbPrefix ∗ SpqrByteVecOwn m.Block selfPtr dq vn.authKey ∗ vnTail ∗
          SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap curD ∗ Frame) tailPost := by
    intro AbPrefix habP curD hcurD; dsimp only [PqEncWP]; prog_enter; prog_steps_block; rw [sext32_trunc32]
    pq_step_i32 deps hvf curD 2#32 0x10#8 encodeKey_2_varint vn.direction
      (by rw [hvn_msg, ← hcurD] at hfit; simp only [List.length_append] at hfit; omega)
    all_goals (rw [hcurD]; exact pq_conseq (by sep_perm) (hb53 AbPrefix habP _ rfl))
  refine wp_open_byteVec selfPtr dq vn.authKey (by sep_frame; exact Entails.rfl) fun akCap akBuf hakP => ?_
  let akMem : SepProp :=
    ptsToU64 selfPtr dq (BitVec.ofNat 64 akCap) ∗ ptsToU64 (selfPtr + 8#64) dq akBuf ∗
    ptsToU64 (selfPtr + 16#64) dq (BitVec.ofNat 64 vn.authKey.length) ∗
    (if akCap = 0 then emp else ptsTo akBuf dq vn.authKey ∗
      if dq = .full then ptsToUninit (akBuf + BitVec.ofNat 64 vn.authKey.length) (akCap - vn.authKey.length) ∗
        m.Block akBuf akCap else emp)
  let vnOpenMem : SepProp := ptsToUninit (ab 0) 24 ∗ akMem ∗ vnTail
  have hrep_ak : akMem ⊢ SpqrByteVecOwn m.Block selfPtr dq vn.authKey := pack_byteVec (block := m.Block) (dq := dq) hakP
  have hb47 : vn.authKey.length ≠ 0 →
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 47
        [.int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 vn.authKey.length), .int .w64 outVecPtr,
          .int .w64 wChain, .int .w64 (selfPtr + 0x80#64), .int .w64 (selfPtr + 0x30#64),
          .int .w64 (vn.minVersion.signExtend 64), .int .w64 wInner,
          .int .w64 (vn.direction.signExtend 64), .int .w64 (cpTag.zeroExtend 64)]
        (vnOpenMem ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap cur1 ∗ Frame) tailPost := by
    intro hlen_nz; dsimp only [vnOpenMem, akMem, vnTail]
    have hbf := encodeBytesField_ne_zero 1#32 vn.authKey hlen_nz; rw [encodeKey_1_lenDelim] at hbf
    have hbf_fit : cur1.length + 1 + varintLen (BitVec.ofNat 64 vn.authKey.length) + vn.authKey.length ≤ cap := by
      rw [hvn_msg, hbf] at hfit; simp only [List.length_append, List.length_singleton, encodeVarint_length_eq] at hfit; omega
    have hakCap_nz : akCap ≠ 0 := by omega
    have hite_v : (if akCap = 0 then emp else ptsTo akBuf dq vn.authKey ∗
        if dq = .full then ptsToUninit (akBuf + BitVec.ofNat 64 vn.authKey.length) (akCap - vn.authKey.length) ∗
          m.Block akBuf akCap else emp) =
        (ptsTo akBuf dq vn.authKey ∗ if dq = .full then
          ptsToUninit (akBuf + BitVec.ofNat 64 vn.authKey.length) (akCap - vn.authKey.length) ∗ m.Block akBuf akCap else emp) :=
      ite_eq_right (fun h => absurd h hakCap_nz)
    rw [hite_v]
    have hun1 := ptsToUninit_add (addr := ab 0) (m := 12) (n := 12) (by decide)
    have hun2 : ptsToUninit (ab 0 + 12#64) 12 = (ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 16#64) 8) := by
      rw [show ab 0 + 16#64 = (ab 0 + 12#64) + 4#64 by rw [BitVec.add_assoc]; rfl]
      exact ptsToUninit_add (addr := ab 0 + 12#64) (m := 4) (n := 8) (by decide)
    rw [hun1, hun2]
    pq_push_byte cur1 0x0a#8 hvf
    refine pq_call_varint_vf deps (BitVec.ofNat 64 vn.authKey.length) (cur1 ++ [0x0a#8]) hvf rfl
      (by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega)
      (by sep_frame; exact Entails.rfl) fun _ => ?_
    set curNext := (cur1 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 vn.authKey.length)
    have hcurNext_len : curNext.length = cur1.length + 1 + varintLen (BitVec.ofNat 64 vn.authKey.length) := by
      simp only [curNext, List.length_append, List.length_singleton, encodeVarint_length_eq]
    refine pq_conseq (by sep_perm) (pq_open_vec_slice curNext vn.authKey.length hvf (by omega) (by omega) ?_)
    prog_steps_block
    refine pq_condBr_false (bv64_sub_ult_false (by omega) hcap63) ?_
    prog_enter; prog_steps_block
    have hlen_bv := bv64_len_toNat hakP.2.1 hakP.2.2.1
    refine pq_call_memcpy deps vn.authKey rfl
      ⟨hlen_bv.symm, bv64_dst_bound (Nat.pos_of_ne_zero hlen_nz) (by omega) hcap63 hvf.2.2.2, by rw [hlen_bv]; omega⟩
      (by rw [hlen_bv]; sep_frame; exact Entails.rfl) fun _ => ?_
    prog_steps_block
    refine pq_apply (pq_close_vec_slice curNext vn.authKey hvf (by omega) (by omega)) ?_
    dsimp only [akMem] at hrep_ak; rw [hite_v] at hrep_ak
    let AbSpill : SepProp := ptsToUninit (ab 0) 12 ∗ ptsToU32 (ab 0 + 12#64) .full cpTag ∗ ptsToU64 (ab 0 + 16#64) .full outVecPtr
    have habSpill : AbSpill ⊢ |==> ptsToUninit (ab 0) 24 := by
      dsimp only [AbSpill]; v5_forget_uninit
    refine pq_apply hrep_ak ?_
    exact pq_conseq (by dsimp only [AbSpill, vnTail]; sep_perm)
      (hb50 AbSpill habSpill (curNext ++ vn.authKey) (by simp only [curNext, hbf, List.append_assoc]))
  have hb42 : vn.chainParams = none → PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 42
      [.int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 vn.authKey.length), .int .w64 outVecPtr, .int .w64 wChain, .int .w64 (selfPtr + 0x80#64), .int .w64 (selfPtr + 0x30#64),
        .int .w64 (BitVec.ofNat 64 akLen), .int .w64 (BitVec.ofNat 64 dirLen), .int .w64 (vn.minVersion.signExtend 64), .int .w64 (BitVec.ofNat 64 mvLen), .int .w64 wInner, .int .w64 (vn.direction.signExtend 64), .int .w64 (cpTag.zeroExtend 64)]
      (vnOpenMem ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap [0x0a#8] ∗ Frame) tailPost := by
    intro hcp; have hcp0 : cpLen = 0 := by simp [cpLen, hcp, encodeOptMessage]
    dsimp only [PqEncWP]; prog_enter; prog_steps_block
    rw [show (BitVec.ofNat 64 dirLen + BitVec.ofNat 64 akLen) + BitVec.ofNat 64 mvLen = BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length by rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega]
    refine pq_call_varint_vf deps (BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length) [0x0a#8] hvf rfl (by rw [List.length_singleton, encodeVarint_length_eq]; omega) (by sep_frame; exact Entails.rfl) fun _ => ?_
    prog_steps_block
    by_cases hnil : vn.authKey = []
    · refine pq_condBr_false (by simp [hnil]) ?_; prog_enter; prog_term; dsimp only [vnOpenMem]; refine pq_apply hrep_ak ?_
      exact pq_conseq (by sep_perm) (hb50 (ptsToUninit (ab 0) 24) (AtomSep.bupd_intro _) cur1 (by rw [hnil, encodeBytesField_zero, List.append_nil]))
    · have hnz := (List.length_pos_of_ne_nil hnil).ne'
      have hbv_ne : BitVec.ofNat 64 vn.authKey.length ≠ 0#64 := fun h => hnz (by have := congrArg BitVec.toNat h; rw [bv64_len_toNat hakP.2.1 hakP.2.2.1] at this; exact this)
      refine pq_condBr_true (bne_iff_ne.mpr hbv_ne) ?_; exact pq_conseq (by sep_perm) (hb47 hnz)
  have hb34 : ∀ p, vn.chainParams = some p → PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 34
      [.int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 vn.authKey.length), .int .w64 outVecPtr, .int .w64 wChain, .int .w64 (selfPtr + 0x80#64), .int .w64 (selfPtr + 0x30#64),
        .int .w64 (BitVec.ofNat 64 akLen), .int .w64 (BitVec.ofNat 64 dirLen), .int .w64 (vn.minVersion.signExtend 64), .int .w64 (BitVec.ofNat 64 mvLen), .int .w64 wInner, .int .w64 (vn.direction.signExtend 64), .int .w64 (cpTag.zeroExtend 64)]
      (vnOpenMem ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap [0x0a#8] ∗ Frame) tailPost := by
    intro p hcp
    have hcp_len : cpLen = (2 + u32VarintFieldEncodedLen p.maxJump) + u32VarintFieldEncodedLen p.maxOooKeys := by simp only [cpLen, hcp, encodeOptMessage]; exact chainParams_msg_len p
    have hb46 : ∀ oooN jumpN, oooN + jumpN = cpLen → PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 46
        [.int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 vn.authKey.length), .int .w64 outVecPtr, .int .w64 wChain, .int .w64 (selfPtr + 0x80#64), .int .w64 (selfPtr + 0x30#64),
          .int .w64 (BitVec.ofNat 64 akLen), .int .w64 (BitVec.ofNat 64 dirLen), .int .w64 (vn.minVersion.signExtend 64), .int .w64 (BitVec.ofNat 64 mvLen), .int .w64 wInner, .int .w64 (BitVec.ofNat 64 jumpN), .int .w64 (BitVec.ofNat 64 oooN), .int .w64 (vn.direction.signExtend 64), .int .w64 (cpTag.zeroExtend 64)]
        (vnOpenMem ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap [0x0a#8] ∗ Frame) tailPost := by
      intro oooN jumpN hcp_sum; dsimp only [PqEncWP]; prog_enter; prog_steps_block
      rw [show (BitVec.ofNat 64 dirLen + BitVec.ofNat 64 akLen) + (BitVec.ofNat 64 mvLen + (BitVec.ofNat 64 oooN + BitVec.ofNat 64 jumpN)) = BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length by
        rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega]
      refine pq_call_varint_vf deps (BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length) [0x0a#8] hvf rfl (by rw [List.length_singleton, encodeVarint_length_eq]; omega) (by sep_frame; exact Entails.rfl) fun _ => ?_
      prog_steps_block
      by_cases hnil : vn.authKey = []
      · refine pq_condBr_true (by simp [hnil]) ?_; dsimp only [vnOpenMem]; refine pq_apply hrep_ak ?_
        exact pq_conseq (by sep_perm) (hb50 (ptsToUninit (ab 0) 24) (AtomSep.bupd_intro _) cur1 (by rw [hnil, encodeBytesField_zero, List.append_nil]))
      · have hnz := (List.length_pos_of_ne_nil hnil).ne'
        have hbv_ne : BitVec.ofNat 64 vn.authKey.length ≠ 0#64 := fun h => hnz (by have := congrArg BitVec.toNat h; rw [bv64_len_toNat hakP.2.1 hakP.2.2.1] at this; exact this)
        refine pq_condBr_false (beq_false_of_ne hbv_ne) ?_; exact pq_conseq (by sep_perm) (hb47 hnz)
    have hb36 : ∀ jumpN, jumpN = 2 + u32VarintFieldEncodedLen p.maxJump → p.maxOooKeys ≠ 0#32 → PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 36
        [.int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 vn.authKey.length), .int .w64 outVecPtr, .int .w64 wChain, .int .w64 (selfPtr + 0x80#64), .int .w64 (selfPtr + 0x30#64),
          .int .w64 (BitVec.ofNat 64 akLen), .int .w64 (BitVec.ofNat 64 dirLen), .int .w64 (vn.minVersion.signExtend 64), .int .w64 (BitVec.ofNat 64 mvLen), .int .w64 wInner, .int .w64 (BitVec.ofNat 64 jumpN), .int .w64 (p.maxOooKeys.zeroExtend 64), .int .w64 (vn.direction.signExtend 64), .int .w64 (cpTag.zeroExtend 64)]
        (vnOpenMem ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap [0x0a#8] ∗ Frame) tailPost := by
      intro jumpN hjn hne; dsimp only [PqEncWP]; prog_enter; prog_steps_block
      rw [hw_varint_v5_bv, hw_u32_field_len_vdec hne]; exact hb46 (u32VarintFieldEncodedLen p.maxOooKeys) jumpN (by omega)
    have hb45 : ∀ jumpN, jumpN = 2 + u32VarintFieldEncodedLen p.maxJump → p.maxOooKeys = 0#32 → PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 45
        [.int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 vn.authKey.length), .int .w64 outVecPtr, .int .w64 wChain, .int .w64 (selfPtr + 0x80#64), .int .w64 (selfPtr + 0x30#64),
          .int .w64 (BitVec.ofNat 64 akLen), .int .w64 (BitVec.ofNat 64 dirLen), .int .w64 (vn.minVersion.signExtend 64), .int .w64 (BitVec.ofNat 64 mvLen), .int .w64 wInner, .int .w64 (BitVec.ofNat 64 jumpN), .int .w64 (vn.direction.signExtend 64), .int .w64 (cpTag.zeroExtend 64)]
        (vnOpenMem ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap [0x0a#8] ∗ Frame) tailPost := by
      intro jumpN hjn hz; dsimp only [PqEncWP]; prog_enter; prog_steps_block; exact hb46 0 jumpN (by simp [hcp_len, hjn, u32VarintFieldEncodedLen, hz])
    dsimp only [vnOpenMem, vnTail] at hb36 hb45 ⊢
    pq_step_chainParams_measure selfPtr dq vn p hcp hb45 hb36
  have hb41 : vn.minVersion = 0#32 → PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 41
      [.int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 vn.authKey.length), .int .w64 outVecPtr, .int .w64 wChain, .int .w64 (selfPtr + 0x80#64),
        .int .w64 (selfPtr + 0x30#64), .int .w64 (BitVec.ofNat 64 akLen), .int .w64 (BitVec.ofNat 64 dirLen), .int .w64 (vn.minVersion.signExtend 64), .int .w64 wInner, .int .w64 (vn.direction.signExtend 64)]
      (vnOpenMem ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap [0x0a#8] ∗ Frame) tailPost := by
    intro hmvz; have hmv0 : mvLen = 0 := by simp [mvLen, i32VarintFieldEncodedLen, hmvz]
    dsimp only [vnOpenMem, vnTail] at hb42 hb34 ⊢; rw [hmv0] at hb42 hb34
    refine wp_peek_optCp (selfPtr + 0x18#64) dq vn.chainParams (by sep_frame; exact Entails.rfl) fun _ hcpRep => ?_
    prog_enter; prog_steps_block
    cases hcp : vn.chainParams with
    | none => refine pq_condBr_false rfl ?_; rw [hcp] at hcpRep hb42; rw [show cpTag = 0#32 by simp [cpTag, hcp]] at hb42; refine pq_apply hcpRep ?_; exact pq_conseq (by sep_perm) (hb42 rfl)
    | some p => refine pq_condBr_true rfl ?_; rw [hcp] at hcpRep hb34; rw [show cpTag = 1#32 by simp [cpTag, hcp]] at hb34; refine pq_apply hcpRep ?_; exact pq_conseq (by sep_perm) (hb34 p rfl)
  have hb33 : vn.minVersion ≠ 0#32 → PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 33
      [.int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 vn.authKey.length), .int .w64 outVecPtr, .int .w64 wChain, .int .w64 (selfPtr + 0x80#64),
        .int .w64 (selfPtr + 0x30#64), .int .w64 (BitVec.ofNat 64 akLen), .int .w64 (BitVec.ofNat 64 dirLen), .int .w64 (vn.minVersion.signExtend 64), .int .w64 wInner, .int .w64 (vn.direction.signExtend 64)]
      (vnOpenMem ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap [0x0a#8] ∗ Frame) tailPost := by
    intro hmvne; dsimp only [vnOpenMem, vnTail] at hb42 hb34 ⊢
    refine wp_peek_optCp (selfPtr + 0x18#64) dq vn.chainParams (by sep_frame; exact Entails.rfl) fun _ hcpRep => ?_
    prog_enter; prog_steps_block; rw [hw_varint_v5_bv, hw_i32_field_len_vdec hmvne]
    cases hcp : vn.chainParams with
    | none => refine pq_condBr_true rfl ?_; rw [hcp] at hcpRep hb42; rw [show cpTag = 0#32 by simp [cpTag, hcp]] at hb42; refine pq_apply hcpRep ?_; exact pq_conseq (by sep_perm) (hb42 rfl)
    | some p => refine pq_condBr_false rfl ?_; rw [hcp] at hcpRep hb34; rw [show cpTag = 1#32 by simp [cpTag, hcp]] at hb34; refine pq_apply hcpRep ?_; exact pq_conseq (by sep_perm) (hb34 p rfl)
  have hb40 : vn.direction = 0#32 → PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 40
      [.int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 vn.authKey.length), .int .w64 outVecPtr, .int .w64 wChain, .int .w64 (selfPtr + 0x80#64),
        .int .w64 (selfPtr + 0x30#64), .int .w64 (BitVec.ofNat 64 akLen), .int .w64 wInner, .int .w64 (vn.direction.signExtend 64)]
      (vnOpenMem ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap [0x0a#8] ∗ Frame) tailPost := by
    intro hdirz; dsimp only [vnOpenMem, vnTail] at hb33 hb41 ⊢
    have hdir0 : dirLen = 0 := by simp [dirLen, i32VarintFieldEncodedLen, hdirz]
    dsimp only [PqEncWP]; prog_enter; prog_steps_block
    by_cases hmv : vn.minVersion = 0#32
    · refine pq_condBr_false (by simp [hmv]) ?_; rw [hdir0] at hb41; exact pq_conseq (by sep_perm) (hb41 hmv)
    · refine pq_condBr_true (bne_iff_ne.mpr hmv) ?_; rw [hdir0] at hb33; exact pq_conseq (by sep_perm) (hb33 hmv)
  have hb32 : vn.direction ≠ 0#32 → PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 32
      [.int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 vn.authKey.length), .int .w64 outVecPtr, .int .w64 wChain, .int .w64 (selfPtr + 0x80#64),
        .int .w64 (selfPtr + 0x30#64), .int .w64 (BitVec.ofNat 64 akLen), .int .w64 wInner, .int .w64 (vn.direction.signExtend 64)]
      (vnOpenMem ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap [0x0a#8] ∗ Frame) tailPost := by
    intro hdirne; dsimp only [vnOpenMem, vnTail] at hb41 hb33 ⊢
    dsimp only [PqEncWP]; prog_enter; prog_steps_block; rw [hw_varint_v5_bv, hw_i32_field_len_vdec hdirne]
    by_cases hmv : vn.minVersion = 0#32
    · refine pq_condBr_true (by simp [hmv]) ?_; exact pq_conseq (by sep_perm) (hb41 hmv)
    · refine pq_condBr_false (beq_false_of_ne hmv) ?_; exact pq_conseq (by sep_perm) (hb33 hmv)
  dsimp only [vnOpenMem, akMem, vnTail] at hb32 hb40 ⊢
  refine pq_conseq (by sep_perm) (pq_open_vec_byte [] hvf (by simp only [List.length_nil]; omega) ?_)
  rw [show ptsToUninit (bufPtr + BitVec.ofNat 64 ([] : List (BitVec 8)).length) 1 = ptsToUninit bufPtr 1 by simp only [List.length_nil, BitVec.add_zero]]
  prog_enter; prog_steps_block
  have hcl0 : (ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ab 0 + 32#64) .full bufPtr ∗
      ptsTo (ab 0 + 40#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 1#64)) ∗
      ptsTo bufPtr .full ([] : List (BitVec 8)) ∗ ptsTo bufPtr .full (Val.encodeLE MemW.w8 (Val.int W.w8 0x0a#8)) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (0 + 1)) (cap - (0 + 1))) ⊢ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr cap [0x0a#8] := by
    simpa only [List.length_nil, BitVec.add_zero, BitVec.zero_add, List.nil_append] using pq_close_vec_byte [] 0x0a#8 hvf (by simp only [List.length_nil]; omega)
  by_cases hnil : vn.authKey = []
  · refine pq_condBr_true (by simp [hnil]) ?_; refine pq_apply hcl0 ?_
    have hakLen0 : akLen = 0 := by simp [akLen, hnil, encodeBytesField_zero]
    prog_enter; prog_steps_block
    by_cases hdir : vn.direction = 0#32
    · refine pq_condBr_false (by simp [hdir]) ?_; rw [hakLen0] at hb40; exact pq_conseq (by sep_perm) (hb40 hdir)
    · refine pq_condBr_true (bne_iff_ne.mpr hdir) ?_; rw [hakLen0] at hb32; exact pq_conseq (by sep_perm) (hb32 hdir)
  · have hnz := (List.length_pos_of_ne_nil hnil).ne'
    have hbv_ne : BitVec.ofNat 64 vn.authKey.length ≠ 0#64 := fun h =>
      hnz (by have := congrArg BitVec.toNat h; rw [bv64_len_toNat hakP.2.1 hakP.2.2.1] at this; exact this)
    refine pq_condBr_false (beq_false_of_ne hbv_ne) ?_; refine pq_apply hcl0 ?_
    prog_enter; prog_steps_block; rw [hw_varint_v5_bv, authKey_len_bv_eq hnz]
    by_cases hdir : vn.direction = 0#32
    · refine pq_condBr_true (by simp [hdir]) ?_; exact pq_conseq (by sep_perm) (hb40 hdir)
    · refine pq_condBr_false (beq_false_of_ne hdir) ?_; exact pq_conseq (by sep_perm) (hb32 hdir)

private def pqRatchetEncodeV4Spec (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outVecPtr selfPtr : BitVec 64) (dq : Dfrac) (st : PqRatchetState)
    (physAvail slotsAvail physNeed slotsNeed : Nat) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ⌜args = [.int .w64 outVecPtr, .int .w64 selfPtr] ∧
      outVecPtr.toNat + 24 ≤ 2 ^ 64 ∧ outVecPtr.toNat % 8 = 0 ∧
      selfPtr.toNat + 0x160 ≤ 2 ^ 64 ∧ selfPtr.toNat % 8 = 0 ∧
      (encodeState st).length < 2 ^ 62 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outVecPtr 24 ∗
    PqRatchetStatePBOwn block selfPtr dq st ∗
    heap physAvail slotsAvail ∗
    ptsTo (pl.atomAddr pqRatchetEncodeToVecJtAtom.id) .discarded pqRatchetEncodeToVecJtAtom.bytes
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      SpqrByteVecOwn block outVecPtr .full (encodeState st) ∗
      PqRatchetStatePBOwn block selfPtr dq st ∗
      heap physAfter slotsAfter

private theorem b0_encode_to_vec_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outVecPtr selfPtr : BitVec 64)
    (dq : Dfrac) (st : PqRatchetState)
    (physAvail slotsAvail allocStackNeed physNeed slotsNeed : Nat)
    (deps : PqEncDeps m ctx dq physAvail slotsAvail allocStackNeed)
    (hmax : (encodeState st).length ≤ MAX_MALLOC_REQ ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hphys : pqRatchetEncodePhysNeed st ≤ physNeed)
    (hslots : pqRatchetEncodeSlotsNeed st ≤ slotsNeed) :
    ∀ args, (pqRatchetEncodeV4Spec pl m.Heap m.Block outVecPtr selfPtr dq st
        physAvail slotsAvail physNeed slotsNeed).pre args ⊢
      wpProgCall arm64V4Arch .erased pqEncProg (pqEncExt onExit ctx pl allocStackNeed)
        { tlsBase := 0#64 } (fun o _ => onExit o) 100 0 args
        ((pqRatchetEncodeV4Spec pl m.Heap m.Block outVecPtr selfPtr dq st
          physAvail slotsAvail physNeed slotsNeed).post args) := by
  intro args; dsimp only [pqRatchetEncodeV4Spec]
  refine pure_sepConj_elim_left fun ⟨hargs, hout_bnd, hout_al, hself_bnd, hself_al, hlen_lt, hphys_av, hslots_av⟩ => ?_
  subst args
  refine ProofLib.Core.V5.wpProgCall_enter (A := arm64V4Arch) (P := pqEncProg) (sym := 100) (cc := 0)
    (mf := { fn := pqEncL2, cc := 0, abPred := FrameChunksAbLayout pqEncHints.frameSize pqEncHints.chunks })
    rfl rfl fun ab _ => ?_
  change (_ ∗ allocaRes pqEncL2.allocas ab) ⊢ wpBlockTerm (pqArch onExit ctx pl allocStackNeed) .erased
    (pqEncExt onExit ctx pl allocStackNeed) { tlsBase := 0#64 } pqEncL2 ab
    (fun rv => |==> (allocaRes pqEncL2.allocas ab ∗ _)) (fun rv => |==> (allocaRes pqEncL2.allocas ab ∗ _))
    (fun o _ => onExit o) 0 [.int .w64 outVecPtr, .int .w64 selfPtr]
  refine pq_apply (show allocaRes pqEncL2.allocas ab ⊢ (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 48 ∗ emp) from Entails.rfl) ?_
  refine wp_pull_pure fun hab48 => ?_
  have hab24_bnd : (ab 0 + 24#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hsplit48 : ptsToUninit (ab 0) 48 = (ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 16 ∗ ptsToUninit (ab 0 + 40#64) 8) := by
    have h1 := ptsToUninit_add (addr := ab 0) (m := 24) (n := 24) (by decide)
    have h2 : ptsToUninit (ab 0 + 24#64) 24 = (ptsToUninit (ab 0 + 24#64) 16 ∗ ptsToUninit (ab 0 + 40#64) 8) := by
      rw [show ab 0 + 40#64 = (ab 0 + 24#64) + 16#64 by rw [BitVec.add_assoc]; rfl]
      exact ptsToUninit_add (addr := ab 0 + 24#64) (m := 16) (n := 8) (by decide)
    rw [h1, h2]
  rw [hsplit48]
  refine pq_apply (show PqRatchetStatePBOwn m.Block selfPtr dq st ⊢
      OptVersionNegotiationPBOwn m.Block selfPtr dq st.versionNegotiation ∗
      OptChainPBOwn m.Block (selfPtr + 0x30#64) dq st.chain ∗
      OptPqRatchetInnerPBOwn m.Block (selfPtr + 0x80#64) dq st.inner from pure_sepConj_elim_left fun _ => Entails.rfl) ?_
  set vnMsgLen := (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation).length
  set chMsgLen := (encodeOptMessage ChainPB.encodeRaw 2#32 st.chain).length
  set v1MsgLen := (match st.inner with | none => ([] : List (BitVec 8)) | some (.v1 v) => encodeMessage V1State.encodeRaw 3#32 v).length
  set totalLen := (encodeState st).length
  have htot_eq : totalLen = vnMsgLen + chMsgLen + v1MsgLen := by
    dsimp only [totalLen, vnMsgLen, chMsgLen, v1MsgLen]; rw [encodeState_eq, List.length_append, List.length_append]
    cases st.inner with | none => rfl | some i => cases i; rfl
  let postInner : List Val → SepProp := fun _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      SpqrByteVecOwn m.Block outVecPtr .full (encodeState st) ∗ PqRatchetStatePBOwn m.Block selfPtr dq st ∗ m.Heap physAfter slotsAfter
  let goalPost : List Val → SepProp := fun rv => |==> (allocaRes pqEncL2.allocas ab ∗ postInner rv)
  let stAlloc : SepProp := ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 16 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit outVecPtr 24
  let stRest : SepProp := OptChainPBOwn m.Block (selfPtr + 0x30#64) dq st.chain ∗
    OptPqRatchetInnerPBOwn m.Block (selfPtr + 0x80#64) dq st.inner ∗ m.Heap physAvail slotsAvail ∗
    ptsTo (pl.atomAddr pqRatchetEncodeToVecJtAtom.id) .discarded pqRatchetEncodeToVecJtAtom.bytes
  let stMem : SepProp := stAlloc ∗ OptVersionNegotiationPBOwn m.Block selfPtr dq st.versionNegotiation ∗ stRest
  have htail : ∀ (AbPrefix : SepProp) (habP : AbPrefix ⊢ |==> ptsToUninit (ab 0) 24)
      (bufPtr wChain u5 wInner : BitVec 64) (physAfter slotsAfter : Nat)
      (hvf : VecCapFacts (ab 0 + 24#64) bufPtr totalLen)
      (hwCh : (wChain + 1#64 == 0#64) = st.chain.isNone)
      (hwIn : match st.inner with | none => wInner = nicheMinus3Word | some (.v1 v) => V1Word0Spec v wInner)
      (hpA : physAvail - physNeed ≤ physAfter) (hsA : slotsAvail - slotsNeed ≤ slotsAfter),
      PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 58
        [.int .w64 selfPtr, .int .w64 outVecPtr, .int .w64 wChain, .int .w64 (selfPtr + 0x80#64),
          .int .w64 (selfPtr + 0x30#64), .int .w64 u5, .int .w64 wInner]
        (AbPrefix ∗ ptsToUninit outVecPtr 24 ∗ OptVersionNegotiationPBOwn m.Block selfPtr dq st.versionNegotiation ∗
          OptChainPBOwn m.Block (selfPtr + 0x30#64) dq st.chain ∗ OptPqRatchetInnerPBOwn m.Block (selfPtr + 0x80#64) dq st.inner ∗
          SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr totalLen (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation) ∗
          ptsTo (pl.atomAddr pqRatchetEncodeToVecJtAtom.id) .discarded pqRatchetEncodeToVecJtAtom.bytes ∗
          (if totalLen = 0 then emp else m.Block bufPtr totalLen) ∗ m.Heap physAfter slotsAfter) goalPost := by
    intro AbPrefix habP bufPtr wChain u5 wInner physAfter slotsAfter hvf hwCh hwIn hpA hsA
    have hb87 : PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 87 [.int .w64 outVecPtr]
        (AbPrefix ∗ SpqrByteVecCapOwn (ab 0 + 24#64) bufPtr totalLen (encodeState st) ∗ ptsToUninit outVecPtr 24 ∗
          OptPqRatchetInnerPBOwn m.Block (selfPtr + 0x80#64) dq st.inner ∗ OptChainPBOwn m.Block (selfPtr + 0x30#64) dq st.chain ∗
          OptVersionNegotiationPBOwn m.Block selfPtr dq st.versionNegotiation ∗
          (if totalLen = 0 then emp else m.Block bufPtr totalLen) ∗ m.Heap physAfter slotsAfter) goalPost := by
      refine b87_epilogue_ok (outVecPtr := outVecPtr) (bufPtr := bufPtr) (cap := totalLen) (fullBs := encodeState st) hab48 habP rfl hout_bnd ?_
      dsimp only [postInner, PqRatchetStatePBOwn]
      have hvec : (SpqrByteVecCapOwn outVecPtr bufPtr totalLen (encodeState st) ∗
          (if totalLen = 0 then emp else m.Block bufPtr totalLen)) ⊢ SpqrByteVecOwn m.Block outVecPtr .full (encodeState st) := by
        by_cases ht0 : totalLen = 0
        · simp only [ht0, ↓reduceIte, List.eq_nil_of_length_eq_zero ht0]
          exact Entails.trans (by sep_perm) (spqrByteVecCapOwn_zero_to_own m.Block outVecPtr bufPtr)
        · simp only [ht0, ↓reduceIte]
          exact spqrByteVecCapOwn_pos_to_own m.Block outVecPtr bufPtr totalLen (encodeState st) (Nat.pos_of_ne_zero ht0)
      let postBody (pa' sa' : Nat) : SepProp :=
        ⌜physAvail - physNeed ≤ pa' ∧ slotsAvail - slotsNeed ≤ sa'⌝ ∗ SpqrByteVecOwn m.Block outVecPtr .full (encodeState st) ∗
        (⌜selfPtr.toNat + 0x160 ≤ 2 ^ 64⌝ ∗ OptVersionNegotiationPBOwn m.Block selfPtr dq st.versionNegotiation ∗
          OptChainPBOwn m.Block (selfPtr + 0x30#64) dq st.chain ∗ OptPqRatchetInnerPBOwn m.Block (selfPtr + 0x80#64) dq st.inner) ∗
        m.Heap pa' sa'
      refine Entails.trans ?_ (Entails.trans (sepExists_intro (postBody physAfter) slotsAfter) (sepExists_intro (fun pa' => ∃ₛ sa', postBody pa' sa') physAfter))
      refine pure_sepConj_intro_left ⟨hpA, hsA⟩ ?_
      refine pq_apply hvec ?_
      refine pq_apply (pure_sepConj_intro_left hself_bnd (Entails.rfl :
        (OptVersionNegotiationPBOwn m.Block selfPtr dq st.versionNegotiation ∗
          OptChainPBOwn m.Block (selfPtr + 0x30#64) dq st.chain ∗
          OptPqRatchetInnerPBOwn m.Block (selfPtr + 0x80#64) dq st.inner) ⊢ _)) ?_
      sep_perm
    refine pq_conseq (by sep_perm) (b58_chain_ok deps
      (curBs := encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation) st.chain hvf hwCh (by omega) ?_)
    intro u1 u2 u3
    refine pq_conseq (by sep_perm) (b84_v1_ok deps
      (curBs := encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation ++ encodeOptMessage ChainPB.encodeRaw 2#32 st.chain)
      st.inner hvf hwIn (by rw [List.length_append]; change vnMsgLen + chMsgLen + v1MsgLen ≤ totalLen; omega) ?_)
    cases hin : st.inner with
    | none => rw [hin] at hb87; have h1 := encodeState_eq st; rw [hin] at h1; rw [← h1]; exact pq_conseq (by sep_perm) hb87
    | some i => cases i with | v1 v => rw [hin] at hb87; have h1 := encodeState_eq st; rw [hin] at h1; rw [← h1]; exact pq_conseq (by sep_perm) hb87
  have hb23 : ∀ (u0 : Val) (wVn wChain wInner : BitVec 64),
      (wVn + 1#64 == 0#64) = st.versionNegotiation.isNone → (wChain + 1#64 == 0#64) = st.chain.isNone →
      (match st.inner with | none => wInner = nicheMinus3Word | some (.v1 v) => V1Word0Spec v wInner) →
      PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 23
        [u0, .int .w64 selfPtr, .int .w64 wVn, .int .w64 outVecPtr, .int .w64 wChain,
          .int .w64 (selfPtr + 0x80#64), .int .w64 (selfPtr + 0x30#64),
          .int .w64 (BitVec.ofNat 64 v1MsgLen), .int .w64 (BitVec.ofNat 64 (vnMsgLen + chMsgLen)), .int .w64 wInner] stMem goalPost := by
    intro u0 wVn wChain wInner hwVn hwCh hwIn; dsimp only [stMem, stAlloc, stRest]
    dsimp only [PqEncWP]; prog_enter; prog_steps_block
    refine pq_condBr_false (evalOvfPred_addU_ofNat_false (by omega)) ?_
    rw [show BitVec.ofNat 64 v1MsgLen + BitVec.ofNat 64 (vnMsgLen + chMsgLen) = BitVec.ofNat 64 totalLen by rw [← BitVec.ofNat_add]; congr 1; omega]
    prog_enter; prog_steps_block; refine pq_condBr_true (bv64_bit63_and_zero hlen_lt) ?_
    prog_enter; prog_steps_block
    by_cases ht0 : totalLen = 0
    · refine pq_condBr_true (by simp [ht0]) ?_
      have ⟨hvn0, _, _, _⟩ := encodeState_len_zero st ht0
      prog_enter; prog_steps_block; refine pq_condBr_true (by rw [hwVn, hvn0]; rfl) ?_
      have hvf0 : VecCapFacts (ab 0 + 24#64) 1#64 totalLen := by rw [ht0]; exact ⟨hab24_bnd, by omega, by decide, by decide⟩
      have hpack0 : (ptsTo (ab 0 + 24#64) .full (Val.encodeLE MemW.w128 (Val.v128 (1#64 ++ 0#64))) ∗
          ptsTo (ab 0 + 40#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 0#64))) ⊢ SpqrByteVecCapOwn (ab 0 + 24#64) 1#64 totalLen [] := by
        have h128 : ptsTo (ab 0 + 24#64) .full (Val.encodeLE MemW.w128 (Val.v128 (1#64 ++ 0#64))) =
            (ptsToU64 (ab 0 + 24#64) .full 0#64 ∗ ptsToU64 ((ab 0 + 24#64) + 8#64) .full 1#64) :=
          (ptsToU64_pair_eq_128 (ab 0 + 24#64) 0#64 1#64).symm
        rw [h128]
        have h := pack_vecCap_empty hvf0
        rw [show (ab 0 + 24#64) + 16#64 = ab 0 + 40#64 by rw [BitVec.add_assoc]; rfl] at h
        rw [ht0] at h ⊢; simp only [↓reduceIte] at h; exact Entails.trans (by sep_perm) h
      have hht (u5 : BitVec 64) := htail (ptsToUninit (ab 0) 24) (AtomSep.bupd_intro _) 1#64 wChain u5 wInner physAvail slotsAvail hvf0 hwCh hwIn (by omega) (by omega)
      rw [hvn0, ht0] at hht; simp only [encodeOptMessage, ↓reduceIte] at hht; rw [ht0] at hpack0; rw [hvn0, ht0]
      refine pq_apply hpack0 ?_; exact pq_conseq (by sep_perm) (hht _)
    · have htot_toNat : (BitVec.ofNat 64 totalLen).toNat = totalLen := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have htot_ne : BitVec.ofNat 64 totalLen ≠ 0#64 := fun h => ht0 (by have := congrArg BitVec.toNat h; rw [htot_toNat] at this; exact this)
      refine pq_condBr_false (beq_false_of_ne htot_ne) ?_
      have hpneed : pqRatchetEncodePhysNeed st = mallocPhysCost totalLen := by unfold pqRatchetEncodePhysNeed; simp [totalLen, ht0]
      have hsneed : pqRatchetEncodeSlotsNeed st = mallocSlotsCost totalLen := by unfold pqRatchetEncodeSlotsNeed; simp [totalLen, ht0]
      have hpcost : mallocPhysCost totalLen ≤ physAvail := by omega
      have hscost : mallocSlotsCost totalLen ≤ slotsAvail := by omega
      prog_enter; refine pq_call_shim deps ?_; prog_steps_block
      refine pq_call_alloc deps (req := BitVec.ofNat 64 totalLen) (align := 1#64) rfl
        (by simp only [htot_toNat, show (1#64 : BitVec 64).toNat = 1 by decide]
            exact ⟨by omega, req_le_max_of_phys_avail hpcost hmax, by decide, by omega, hpcost, hscost⟩)
        (by sep_frame; exact Entails.rfl) fun r0 => ?_
      refine pure_sepConj_elim_left fun ⟨hbne, _, _, hbbnd⟩ => ?_
      rw [htot_toNat] at hbbnd ⊢; prog_steps_block
      refine pq_condBr_false (beq_false_of_ne hbne) ?_
      rw [show ptsToUninit (ab 0 + 24#64) 16 = (ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 8) by
        rw [show ab 0 + 32#64 = (ab 0 + 24#64) + 8#64 by rw [BitVec.add_assoc]; rfl]; exact ptsToUninit_add (addr := ab 0 + 24#64) (m := 8) (n := 8) (by decide)]
      prog_enter; prog_steps_block
      have hvf : VecCapFacts (ab 0 + 24#64) r0 totalLen := ⟨hab24_bnd, by omega, hbne, hbbnd⟩
      have hpack_c : (ptsTo (ab 0 + 24#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 (BitVec.ofNat 64 totalLen))) ∗
          ptsTo (ab 0 + 32#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 r0)) ∗
          ptsTo (ab 0 + 40#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 0#64)) ∗ ptsToUninit r0 totalLen) ⊢
          SpqrByteVecCapOwn (ab 0 + 24#64) r0 totalLen [] := by
        have h := pack_vecCap_empty hvf
        rw [show (ab 0 + 24#64) + 8#64 = ab 0 + 32#64 by rw [BitVec.add_assoc]; rfl,
            show (ab 0 + 24#64) + 16#64 = ab 0 + 40#64 by rw [BitVec.add_assoc]; rfl] at h
        simp only [ht0, ↓reduceIte] at h; exact Entails.trans (by sep_perm) h
      cases hvn : st.versionNegotiation with
      | none =>
        rw [hvn] at hwVn; dsimp only [Option.isNone] at hwVn; refine pq_condBr_true hwVn ?_
        have hht (u5 : BitVec 64) := htail (ptsToUninit (ab 0) 24) (AtomSep.bupd_intro _) r0 wChain u5 wInner
          (physAvail - mallocPhysCost totalLen) (slotsAvail - mallocSlotsCost totalLen) hvf hwCh hwIn (by omega) (by omega)
        simp only [ht0, ↓reduceIte] at hht; rw [hvn] at hht; simp only [encodeOptMessage] at hht
        refine pq_apply hpack_c ?_; exact pq_conseq (by sep_perm) (hht _)
      | some vn =>
        rw [hvn] at hwVn; dsimp only [Option.isNone] at hwVn; refine pq_condBr_false hwVn ?_
        refine pq_apply hpack_c ?_; dsimp only [OptVersionNegotiationPBOwn]
        have hfit_vn : (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn).length ≤ totalLen := by
          have : vnMsgLen = (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn).length := by simp [vnMsgLen, hvn, encodeOptMessage]
          omega
        refine pq_conseq (by sep_perm) (b30_vn_encode_ok deps vn hvf hfit_vn ?_)
        intro AbPrefix habP u5
        have hht := htail AbPrefix habP r0 wChain u5 wInner
          (physAvail - mallocPhysCost totalLen) (slotsAvail - mallocSlotsCost totalLen) hvf hwCh hwIn (by omega) (by omega)
        simp only [ht0, ↓reduceIte] at hht; rw [hvn] at hht; dsimp only [OptVersionNegotiationPBOwn, encodeOptMessage] at hht
        exact pq_conseq (by sep_perm) hht
  have hb19 : ∀ (u0 : Val) (wVn wChain : BitVec 64),
      (wVn + 1#64 == 0#64) = st.versionNegotiation.isNone → (wChain + 1#64 == 0#64) = st.chain.isNone →
      PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 19
        [u0, .int .w64 selfPtr, .int .w64 wVn, .int .w64 outVecPtr, .int .w64 wChain,
          .int .w64 (BitVec.ofNat 64 vnMsgLen), .int .w64 (selfPtr + 0x30#64), .int .w64 (BitVec.ofNat 64 chMsgLen)] stMem goalPost := by
    intro u0 wVn wChain hwVn hwCh; dsimp only [stMem, stAlloc, stRest] at hb23 ⊢
    dsimp only [PqEncWP]; prog_enter; prog_steps_block
    refine pq_condBr_false (evalOvfPred_addU_ofNat_false (by omega)) ?_
    rw [show BitVec.ofNat 64 chMsgLen + BitVec.ofNat 64 vnMsgLen = BitVec.ofNat 64 (vnMsgLen + chMsgLen) by rw [← BitVec.ofNat_add]; congr 1; omega]
    refine wp_peek_optInner (block := m.Block) (selfPtr + 0x80#64) dq st.inner (by sep_frame; exact Entails.rfl) fun wInner _ hwIn hne3 hiRep => ?_
    prog_enter; prog_steps_block
    cases hin : st.inner with
    | none =>
      rw [hin] at hne3 hiRep; dsimp only [Option.isSome] at hne3; refine pq_condBr_false hne3 ?_; prog_enter; prog_steps_block
      have hv1z : v1MsgLen = 0 := by simp [v1MsgLen, hin]
      have h23 (u0' : Val) := hb23 u0' wVn wChain wInner hwVn hwCh (by rw [hin]; rw [hin] at hwIn; exact hwIn)
      rw [hv1z, hin] at h23; refine pq_apply hiRep ?_; exact pq_conseq (by sep_perm) (h23 _)
    | some inner =>
      cases inner with | v1 v =>
      rw [hin] at hne3 hiRep hwIn; dsimp only [Option.isSome] at hne3; refine pq_condBr_true hne3 ?_
      refine pq_apply hiRep ?_; dsimp only [OptPqRatchetInnerPBOwn]; prog_enter; prog_steps_block
      have hv1_m := encodeMessage_length V1State.encodeRaw 3#32 v ⟨by decide, by decide⟩
      have hv1_eq : v1MsgLen = (encodeMessage V1State.encodeRaw 3#32 v).length := by simp [v1MsgLen, hin]
      refine pq_call_encLen (R := _) (pqOk_encLen_v1 deps (selfPtr + 0x80#64) v) rfl
        (by change (V1State.encodeRaw v).length < 2 ^ 63; omega) (by sep_frame; exact Entails.rfl) ?_
      prog_term; prog_enter; prog_steps_block
      refine pq_condBr_false (by dsimp only [V1State.encodedLen]; rw [hw_varint_v5]; exact bv64_msg_wrap_ule_false (by omega)) ?_
      dsimp only [V1State.encodedLen]; rw [hw_varint_v5_wrap]
      rw [show 1 + varintLen (BitVec.ofNat 64 (V1State.encodeRaw v).length) + (V1State.encodeRaw v).length = v1MsgLen by omega]
      have h23 (u0' : Val) := hb23 u0' wVn wChain wInner hwVn hwCh (by rw [hin]; exact hwIn)
      rw [hin] at h23; dsimp only [OptPqRatchetInnerPBOwn] at h23; exact pq_conseq (by sep_perm) (h23 _)
  have hb10 : ∀ (u0 : Val) (wVn wChain : BitVec 64),
      (wVn + 1#64 == 0#64) = st.versionNegotiation.isNone → st.chain = none → (wChain + 1#64 == 0#64) = true →
      PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 10
        [u0, .int .w64 selfPtr, .int .w64 wVn, .int .w64 outVecPtr, .int .w64 wChain,
          .int .w64 (BitVec.ofNat 64 vnMsgLen), .int .w64 (selfPtr + 0x30#64)] stMem goalPost := by
    intro u0 wVn wChain hwVn hch0 hwCh; dsimp only [PqEncWP]; prog_enter; prog_steps_block
    have hchz : chMsgLen = 0 := by simp [chMsgLen, hch0, encodeOptMessage]
    have h19 (u0' : Val) := hb19 u0' wVn wChain hwVn (by rw [hch0]; exact hwCh)
    rw [hchz] at h19; exact pq_conseq (by sep_perm) (h19 _)
  have hb18 : ∀ (wVn wChain : BitVec 64) (ch : ChainPB),
      (wVn + 1#64 == 0#64) = st.versionNegotiation.isNone → st.chain = some ch → (wChain + 1#64 == 0#64) = false →
      PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 18
        [.int .w64 selfPtr, .int .w64 wVn, .int .w64 outVecPtr, .int .w64 wChain,
          .int .w64 (BitVec.ofNat 64 vnMsgLen), .int .w64 (selfPtr + 0x30#64)] stMem goalPost := by
    intro wVn wChain ch hwVn hch hwCh; dsimp only [stMem, stAlloc, stRest] at hb19 ⊢; rw [hch]; dsimp only [OptChainPBOwn]
    dsimp only [PqEncWP]; prog_enter; prog_steps_block
    have hch_m := encodeMessage_length ChainPB.encodeRaw 2#32 ch ⟨by decide, by decide⟩
    have hch_eq : chMsgLen = (encodeMessage ChainPB.encodeRaw 2#32 ch).length := by simp [chMsgLen, hch, encodeOptMessage]
    refine pq_call_encLen (R := _) (pqOk_encLen_chain deps (selfPtr + 0x30#64) ch) rfl
      (by change (ChainPB.encodeRaw ch).length < 2 ^ 63; omega) (by sep_frame; exact Entails.rfl) ?_
    prog_term; prog_enter; prog_steps_block
    refine pq_condBr_false (by dsimp only [ChainPB.encodedLen]; rw [hw_varint_v5]; exact bv64_msg_wrap_ule_false (by omega)) ?_
    dsimp only [ChainPB.encodedLen]; rw [hw_varint_v5_wrap]
    rw [show 1 + varintLen (BitVec.ofNat 64 (ChainPB.encodeRaw ch).length) + (ChainPB.encodeRaw ch).length = chMsgLen by omega]
    have h19 (u0' : Val) := hb19 u0' wVn wChain hwVn (by rw [hch]; exact hwCh)
    rw [hch] at h19; dsimp only [OptChainPBOwn] at h19; exact pq_conseq (by sep_perm) (h19 _)
  refine pq_conseq (by dsimp only [stMem, stAlloc, stRest]; sep_perm : _ ⊢ stMem) ?_
  refine wp_peek_optVn (block := m.Block) selfPtr dq st.versionNegotiation (by dsimp only [stMem, stAlloc, stRest]; sep_frame; exact Entails.rfl)
    fun wVn _ hwVn hvnRep => ?_
  prog_enter; prog_steps_block
  cases hvn : st.versionNegotiation with
  | none =>
    rw [hvn] at hwVn hvnRep; dsimp only [Option.isNone] at hwVn; refine pq_condBr_true hwVn ?_; refine pq_apply hvnRep ?_
    have hvnz : vnMsgLen = 0 := by simp [vnMsgLen, hvn, encodeOptMessage]
    refine wp_peek_optChain (block := m.Block) (selfPtr + 0x30#64) dq st.chain (by sep_frame; exact Entails.rfl)
      fun wChain _ hwChEq hwChNe hchRep => ?_
    prog_enter; prog_steps_block
    cases hch : st.chain with
    | none =>
      rw [hch] at hwChNe hchRep; dsimp only [Option.isSome] at hwChNe; refine pq_condBr_false hwChNe ?_
      have h10 (u0' : Val) := hb10 u0' wVn wChain (by rw [hvn]; exact hwVn) hch (by rw [hch] at hwChEq; exact hwChEq)
      dsimp only [stMem, stAlloc, stRest] at h10; rw [hvnz, hvn, hch] at h10
      refine pq_apply hchRep ?_; exact pq_conseq (by sep_perm) (h10 _)
    | some ch =>
      rw [hch] at hwChNe hchRep; dsimp only [Option.isSome] at hwChNe; refine pq_condBr_true hwChNe ?_
      have h18 := hb18 wVn wChain ch (by rw [hvn]; exact hwVn) hch (by rw [hch] at hwChEq; exact hwChEq)
      dsimp only [stMem, stAlloc, stRest] at h18; rw [hvnz, hvn, hch] at h18
      refine pq_apply hchRep ?_; exact pq_conseq (by sep_perm) h18
  | some vn =>
    rw [hvn] at hwVn hvnRep; dsimp only [Option.isNone] at hwVn; refine pq_condBr_false hwVn ?_; refine pq_apply hvnRep ?_
    have hvn_mlen := encodeMessage_length VersionNegotiationPB.encodeRaw 1#32 vn ⟨by decide, by decide⟩
    have hvn_eq : vnMsgLen = (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn).length := by simp [vnMsgLen, hvn, encodeOptMessage]
    set akLen := (encodeBytesField 1#32 vn.authKey).length
    set dirLen := i32VarintFieldEncodedLen vn.direction
    set mvLen := i32VarintFieldEncodedLen vn.minVersion
    set cpLen := (encodeOptMessage ChainParamsPB.encodeRaw 4#32 vn.chainParams).length
    have hraw_len : (VersionNegotiationPB.encodeRaw vn).length = akLen + dirLen + mvLen + cpLen := vn_encodeRaw_len vn
    dsimp only [OptVersionNegotiationPBOwn, VersionNegotiationPBOwn]
    refine wp_pull_ex fun vPad => wp_pull_pure fun hvP => ?_
    let vnBody : SepProp := SpqrByteVecOwn m.Block selfPtr dq vn.authKey ∗ OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗
      ptsToU32 (selfPtr + 0x24#64) dq vn.direction ∗ ptsToU32 (selfPtr + 0x28#64) dq vn.minVersion ∗ ptsTo (selfPtr + 0x2c#64) dq vPad
    let stVnMem : SepProp := stAlloc ∗ vnBody ∗ stRest
    have hpack_vn : vnBody ⊢ OptVersionNegotiationPBOwn m.Block selfPtr dq st.versionNegotiation := by
      rw [hvn]; dsimp only [vnBody, OptVersionNegotiationPBOwn, VersionNegotiationPBOwn]; exact pack_ex_pure vPad hvP Entails.rfl
    have hb17 : PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 17
        [.int .w64 selfPtr, .int .w64 selfPtr, .int .w64 wVn, .int .w64 outVecPtr,
          .int .w64 (BitVec.ofNat 64 akLen), .int .w64 (BitVec.ofNat 64 dirLen),
          .int .w64 (BitVec.ofNat 64 mvLen), .int .w64 (BitVec.ofNat 64 cpLen)] stVnMem goalPost := by
      dsimp only [stVnMem, stAlloc, stRest]; refine pq_apply hpack_vn ?_
      refine wp_peek_optChain (block := m.Block) (selfPtr + 0x30#64) dq st.chain (by sep_frame; exact Entails.rfl)
        fun wChain _ hwChEq _ hchRep => ?_
      prog_enter; prog_steps_block
      rw [show (BitVec.ofNat 64 dirLen + BitVec.ofNat 64 akLen) + (BitVec.ofNat 64 mvLen + BitVec.ofNat 64 cpLen) =
          BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length by
        rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega]
      rw [hw_varint_v5_bv, show BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length +
          BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length)) + 1#64 = BitVec.ofNat 64 vnMsgLen by
        rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega]
      cases hch : st.chain with
      | none =>
        rw [hch] at hwChEq hchRep; dsimp only [Option.isNone] at hwChEq; refine pq_condBr_true hwChEq ?_
        have h10 (u0' : Val) := hb10 u0' wVn wChain (by rw [hvn]; exact hwVn) hch hwChEq
        dsimp only [stMem, stAlloc, stRest] at h10; rw [hch] at h10
        refine pq_apply hchRep ?_; exact pq_conseq (by sep_perm) (h10 _)
      | some ch =>
        rw [hch] at hwChEq hchRep; dsimp only [Option.isNone] at hwChEq; refine pq_condBr_false hwChEq ?_
        have h18 := hb18 wVn wChain ch (by rw [hvn]; exact hwVn) hch hwChEq
        dsimp only [stMem, stAlloc, stRest] at h18; rw [hch] at h18
        refine pq_apply hchRep ?_; exact pq_conseq (by sep_perm) h18
    have hb13 : vn.chainParams = none → PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 13
        [.int .w64 selfPtr, .int .w64 selfPtr, .int .w64 wVn, .int .w64 outVecPtr,
          .int .w64 (BitVec.ofNat 64 akLen), .int .w64 (BitVec.ofNat 64 dirLen), .int .w64 (BitVec.ofNat 64 mvLen)] stVnMem goalPost := by
      intro hcp; have hcp0 : cpLen = 0 := by simp [cpLen, hcp, encodeOptMessage]
      dsimp only [PqEncWP]; prog_enter; prog_steps_block; rw [hcp0] at hb17; exact hb17
    have hb6 : ∀ p, vn.chainParams = some p → PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 6
        [.int .w64 selfPtr, .int .w64 selfPtr, .int .w64 wVn, .int .w64 outVecPtr,
          .int .w64 (BitVec.ofNat 64 akLen), .int .w64 (BitVec.ofNat 64 dirLen), .int .w64 (BitVec.ofNat 64 mvLen)] stVnMem goalPost := by
      intro p hcp
      have hcp_len : cpLen = (2 + u32VarintFieldEncodedLen p.maxJump) + u32VarintFieldEncodedLen p.maxOooKeys := by
        simp only [cpLen, hcp, encodeOptMessage]; exact chainParams_msg_len p
      have hb16 : ∀ oooN jumpN, oooN + jumpN = cpLen → PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 16
          [.int .w64 selfPtr, .int .w64 selfPtr, .int .w64 wVn, .int .w64 outVecPtr,
            .int .w64 (BitVec.ofNat 64 akLen), .int .w64 (BitVec.ofNat 64 dirLen), .int .w64 (BitVec.ofNat 64 mvLen),
            .int .w64 (BitVec.ofNat 64 jumpN), .int .w64 (BitVec.ofNat 64 oooN)] stVnMem goalPost := by
        intro oooN jumpN hs; dsimp only [PqEncWP]; prog_enter; prog_steps_block
        rw [show BitVec.ofNat 64 oooN + BitVec.ofNat 64 jumpN = BitVec.ofNat 64 cpLen by rw [← BitVec.ofNat_add]; congr 1]; exact hb17
      have hb8 : ∀ jumpN, jumpN = 2 + u32VarintFieldEncodedLen p.maxJump → p.maxOooKeys ≠ 0#32 →
          PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 8
            [.int .w64 selfPtr, .int .w64 selfPtr, .int .w64 wVn, .int .w64 outVecPtr,
              .int .w64 (BitVec.ofNat 64 akLen), .int .w64 (BitVec.ofNat 64 dirLen), .int .w64 (BitVec.ofNat 64 mvLen),
              .int .w64 (BitVec.ofNat 64 jumpN), .int .w64 (p.maxOooKeys.zeroExtend 64)] stVnMem goalPost := by
        intro jumpN hjn hne; dsimp only [PqEncWP]; prog_enter; prog_steps_block
        rw [hw_varint_v5_bv, hw_u32_field_len_vdec hne]; exact hb16 (u32VarintFieldEncodedLen p.maxOooKeys) jumpN (by omega)
      have hb15 : ∀ jumpN, jumpN = 2 + u32VarintFieldEncodedLen p.maxJump → p.maxOooKeys = 0#32 →
          PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 15
            [.int .w64 selfPtr, .int .w64 selfPtr, .int .w64 wVn, .int .w64 outVecPtr,
              .int .w64 (BitVec.ofNat 64 akLen), .int .w64 (BitVec.ofNat 64 dirLen), .int .w64 (BitVec.ofNat 64 mvLen),
              .int .w64 (BitVec.ofNat 64 jumpN)] stVnMem goalPost := by
        intro jumpN hjn hz; dsimp only [PqEncWP]; prog_enter; prog_steps_block
        exact hb16 0 jumpN (by simp [hcp_len, hjn, u32VarintFieldEncodedLen, hz])
      dsimp only [stVnMem, vnBody] at hb8 hb15 ⊢
      pq_step_chainParams_measure selfPtr dq vn p hcp hb15 hb8
    have hb12 : vn.minVersion = 0#32 → PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 12
        [.int .w64 selfPtr, .int .w64 selfPtr, .int .w64 wVn, .int .w64 outVecPtr,
          .int .w64 (BitVec.ofNat 64 akLen), .int .w64 (BitVec.ofNat 64 dirLen)] stVnMem goalPost := by
      intro hmvz; have hmv0 : mvLen = 0 := by simp [mvLen, i32VarintFieldEncodedLen, hmvz]
      dsimp only [stVnMem, vnBody] at hb13 hb6 ⊢; rw [hmv0] at hb13 hb6
      refine wp_peek_optCp (selfPtr + 0x18#64) dq vn.chainParams (by sep_frame; exact Entails.rfl) fun _ hcpRep => ?_
      prog_enter; prog_steps_block
      cases hcp : vn.chainParams with
      | none => refine pq_condBr_false rfl ?_; rw [hcp] at hcpRep hb13; refine pq_apply hcpRep ?_; exact pq_conseq (by sep_perm) (hb13 rfl)
      | some p => refine pq_condBr_true rfl ?_; rw [hcp] at hcpRep hb6; refine pq_apply hcpRep ?_; exact pq_conseq (by sep_perm) (hb6 p rfl)
    have hb5 : vn.minVersion ≠ 0#32 → PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 5
        [.int .w64 selfPtr, .int .w64 selfPtr, .int .w64 wVn, .int .w64 outVecPtr,
          .int .w64 (BitVec.ofNat 64 akLen), .int .w64 (BitVec.ofNat 64 dirLen), .int .w64 (vn.minVersion.signExtend 64)] stVnMem goalPost := by
      intro hmvne; dsimp only [stVnMem, vnBody] at hb13 hb6 ⊢
      refine wp_peek_optCp (selfPtr + 0x18#64) dq vn.chainParams (by sep_frame; exact Entails.rfl) fun _ hcpRep => ?_
      prog_enter; prog_steps_block; rw [hw_varint_v5_bv, hw_i32_field_len_vdec hmvne]
      cases hcp : vn.chainParams with
      | none => refine pq_condBr_true rfl ?_; rw [hcp] at hcpRep hb13; refine pq_apply hcpRep ?_; exact pq_conseq (by sep_perm) (hb13 rfl)
      | some p => refine pq_condBr_false rfl ?_; rw [hcp] at hcpRep hb6; refine pq_apply hcpRep ?_; exact pq_conseq (by sep_perm) (hb6 p rfl)
    have hb3 : PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 3
        [.int .w64 selfPtr, .int .w64 selfPtr, .int .w64 wVn, .int .w64 outVecPtr, .int .w64 (BitVec.ofNat 64 akLen)] stVnMem goalPost := by
      dsimp only [stVnMem, vnBody] at hb12 hb5 ⊢; dsimp only [PqEncWP]; prog_enter; prog_steps_block
      by_cases hdir : vn.direction = 0#32
      · refine pq_condBr_true (by simp [hdir]) ?_; have hdl0 : dirLen = 0 := by simp [dirLen, i32VarintFieldEncodedLen, hdir]
        prog_enter; prog_steps_block
        by_cases hmv : vn.minVersion = 0#32
        · refine pq_condBr_false (by simp [hmv]) ?_; rw [hdl0] at hb12; exact pq_conseq (by sep_perm) (hb12 hmv)
        · refine pq_condBr_true (bne_iff_ne.mpr hmv) ?_; rw [hdl0] at hb5; exact pq_conseq (by sep_perm) (hb5 hmv)
      · refine pq_condBr_false (beq_false_of_ne hdir) ?_; prog_enter; prog_steps_block; rw [hw_varint_v5_bv, hw_i32_field_len_vdec hdir]
        by_cases hmv : vn.minVersion = 0#32
        · refine pq_condBr_true (by simp [hmv]) ?_; exact pq_conseq (by sep_perm) (hb12 hmv)
        · refine pq_condBr_false (beq_false_of_ne hmv) ?_; exact pq_conseq (by sep_perm) (hb5 hmv)
    dsimp only [stVnMem, stAlloc, vnBody, stRest] at hb3
    refine wp_open_byteVec selfPtr dq vn.authKey (by sep_frame; exact Entails.rfl) fun akCap akBuf hakP => ?_
    have hrep_ak := pack_byteVec (block := m.Block) (dq := dq) hakP
    prog_enter; prog_steps_block
    by_cases hnil : vn.authKey = []
    · refine pq_condBr_true (by simp [hnil]) ?_; have hakLen0 : akLen = 0 := by simp [akLen, hnil, encodeBytesField_zero]
      rw [hakLen0] at hb3; rw [show BitVec.ofNat 64 vn.authKey.length = 0#64 by simp [hnil]] at hrep_ak ⊢
      refine pq_apply hrep_ak ?_; exact pq_conseq (by sep_perm) hb3
    · have hnz := (List.length_pos_of_ne_nil hnil).ne'
      have hbv_ne : BitVec.ofNat 64 vn.authKey.length ≠ 0#64 := fun h =>
        hnz (by have := congrArg BitVec.toNat h; rw [bv64_len_toNat hakP.2.1 hakP.2.2.1] at this; exact this)
      refine pq_condBr_false (beq_false_of_ne hbv_ne) ?_; prog_enter; prog_steps_block; rw [hw_varint_v5_bv, authKey_len_bv_eq hnz]
      refine pq_apply hrep_ak ?_; exact pq_conseq (by sep_perm) hb3

/-! ## Public Top-Level Export & Theorem -/

public section

export LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (
  pqRatchetEncodePhysNeed pqRatchetEncodeSlotsNeed pqRatchetEncodeStackNeed
  pqRatchetEncodePhysNeed_le_reserveStepPhys pqRatchetEncodeSlotsNeed_le_32
)

/-- Top-level `AbiCallOk` contract for `<PqRatchetState as prost::Message>::encode_to_vec`
(`pqRatchetEncodeToVecAtom`), producing `Proto.encodeState st` in a freshly allocated `Vec<u8>`. -/
theorem pq_ratchet_state_encode_to_vec_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outVecPtr selfPtr : BitVec 64)
    (dq : Dfrac) (st : PqRatchetState)
    (physAvail slotsAvail allocStackNeed physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtoEncodePlacement pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl)
    (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed))
    (hmax : (encodeState st).length ≤ MAX_MALLOC_REQ ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hphys : pqRatchetEncodePhysNeed st ≤ physNeed := by omega)
    (hslots : pqRatchetEncodeSlotsNeed st ≤ slotsNeed := by omega)
    (hstack : pqRatchetEncodeStackNeed allocStackNeed ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id) ctx
      (pqRatchetEncodeToVecSpec m.Heap m.Block outVecPtr selfPtr dq st
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded pqRatchetEncodeToVecAtom pl := by
    refine Entails.trans hctx ?_; unfold ProtoEncodeCodeCtx; sep_perm
  have hro : ctx ⊢ RODataAtomLoaded pqRatchetEncodeToVecJtAtom pl := by
    refine Entails.trans hctx ?_; unfold ProtoEncodeCodeCtx; sep_perm
  let deps : PqEncDeps m ctx dq physAvail slotsAvail allocStackNeed :=
    ⟨hpl, hsym_memcpy, hctx, hmemcpy, hshim, halloc⟩
  have hLinked := pqEncLinked (onExit := onExit) (aSN := allocStackNeed) hpl hcode hro
  have hSig0 : callConvToCallSig? spqrPqEncodeToVec_cc (pqEncStackOf allocStackNeed 100) .sysv =
      some (CallSig.c 2 0 (pqEncStackOf allocStackNeed 100) .sysv) := by
    unfold callConvToCallSig? spqrPqEncodeToVec_cc
    rfl
  have hV5 := ProofLib.Arm64.V5.abiCallOk_of_wpProgCall hLinked
    (sym := 100) (ccId := 0) (cc := spqrPqEncodeToVec_cc)
    (sig := CallSig.c 2 0 (pqEncStackOf allocStackNeed 100) .sysv)
    (spec := pqRatchetEncodeV4Spec pl m.Heap m.Block outVecPtr selfPtr dq st
      physAvail slotsAvail physNeed slotsNeed)
    (tp := 0#64) rfl hSig0
    (b0_encode_to_vec_ok m outVecPtr selfPtr dq st physAvail slotsAvail allocStackNeed
      physNeed slotsNeed deps hmax hphys hslots)
  rw [show (pqEncExt onExit ctx pl allocStackNeed).symAddr 100 =
      pl.atomAddr pqRatchetEncodeToVecAtom.id from pqEncSymAddr_100 pl] at hV5
  refine abiCallOk_with_roData hro (AbiCallOk.conseq ?_ ?_ ?_ hV5)
  · dsimp only [V4CallSpec.toAbiSpec, pqRatchetEncodeToVecSpec]
    change pqEncHints.frameSize + max 176 allocStackNeed ≤ stackNeed
    have hfs : pqEncHints.frameSize = 144 := rfl
    rw [hfs]
    exact hstack
  · intro rb
    dsimp only [V4CallSpec.toAbiSpec, pqRatchetEncodeV4Spec, pqRatchetEncodeToVecSpec,
      readCallConvArgs, spqrPqEncodeToVec_cc, List.map, Arm64Loc.readMachineRegs]
    refine wp_pull_pure fun ⟨hx0, hx1, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ => ?_
    refine pure_sepConj_intro_left ⟨by simp [hx0, hx1, MachineRegs.readGpr], hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ ?_
    sep_perm
  · intro _ _
    dsimp only [V4CallSpec.toAbiSpec, pqRatchetEncodeV4Spec, pqRatchetEncodeToVecSpec]
    exact Entails.rfl

end

end LibsignalBinary.Proofs.Spqr.ProtoEncodeState
