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
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge4a -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5SessionStructMergeFieldDecomp
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.SessionMerge1
import LibsignalBinary.Proofs.Protocol.SessionMerge4VDecBase
import LibsignalBinary.Proofs.Protocol.SessionMerge3a
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import VerifiedLibraries.RustStd

/-!
# `SessionMerge` Top-Level Entry & Exports (`P031` `Chain::merge` & `P029` `SessionStructure::merge_field`)

Completes `<SessionStructure as Message>::merge_field::<&mut &[u8]>` (`P029`, `703i`, 15-arm
`.rodata` jump table) over `GeneratedLean.VDec.ProtoV5SessionStructMergeFieldDecomp` using
ProofLib V5 (`MidProg` + `prog_steps_block`), and publicly exports `chainMergeSpec`,
`chain_merge_atom_ok`, `sessionStructureMergeFieldSpec`, and `session_structure_merge_field_ok`
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  ptsTo ptsToU64 ptsToUninit ptsTo_append
  pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_intro sepExists_mono sepExists_sepConj_left
  sepConj_elim_left sepConj_elim_right sepConj_mono_left sepConj_mono_right
  bupd_intro bupd_mono)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded RODataAtomLoaded RelocCompat ListForall₂)
open AtomSep.ABI.V2 (CallSpec CallSig FnSpecAt AtomVeneersLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalProtoCodec (WireType)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolCodecsCtx
  ProtocolSessionCoreCtx protocolSessionCtx_to_core ProtocolCarvedCtx ProtocolMergedRoCtx
  decodeErrorFromKindSym decodeErrorPushSym decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (
  ProtocolCodecsCoreNoTryFromCtx protocolCodecsCtx_to_coreNoTryFrom)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoChainData ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProstBufCursorOwn prostInt32MergeAtom prostUint64MergeAtom prostBytesMergeVecAtom
  prostSkipFieldAtom decodeVarintSliceAtom)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP
  skipUnknownAt mergeSessionStructureField
  ssMergeFieldPhys ssMergeFieldSlots)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (ssMaxVecLen ProstDecodeErrLeOwn)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  ProtocolMergeExtDeps chainMergeAtom chainMergeSubStack chainMergeSpec)
open LibsignalBinary.Proofs.Protocol.SessionMerge3 (chain_merge_atom_ok)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  ProtoMergeEnv ofMallocng_ssFieldP_eq ofMallocng_ssFieldS_eq)
open LibsignalBinary.Proofs.Protocol.SessionMerge4a (
  sessionStructureMergeFieldAtom sessionStructureMergeFieldJtAtom
  sessionStructureMergeFieldSpec sessionStructureMergeFieldSpec_frameX16
  sessionStructureMergeFieldSpec_frameX30
  uSessionStructureMergeFieldSpec uSessionStructureMergeFieldSpec_frameX16
  uSessionStructureMergeFieldSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.SessionMerge4VDecBase (
  ptsTo_forget_u64 ptsTo_forget_bytes forget_slice16_pair ptsTo_forget_cursor ptsTo_forget_sliceRef
  ptsToU64_zero_split ptsToU64_one_split uninit160_split_8_152 uninit152_split_8_144
  uninit152_split_48_104 uninit152_split_104_48 uninit152_split_24_128 uninit48_split_8_8_32
  uninit48_split_8_1_1_38 uninit48_split_8_2_38 prostDecodeErrLe_of_inner0 ptsTo_join_wt_pad38
  ptsTo_join_u32_pad4 forget_res24_ok_152 forget_res24_err_152 err0_peek_nz cursor_peek_bnd
  bv_zext32_trunc8 bv_zext32_trunc32 sub_w32_one tag_sub1_toNat tag_sub1_zext64 cap_add1_ne_zero64
  slt_one_eq_true_iff rustVecU8Own_unfold lsb7_false_of_sext32_zext64_and_eq0
  lsb7_false_of_sext64_and_eq0 decodeVarint_fast1 signExtend64_eq_zeroExtend64
  wt_eq_lengthDelimited_of_eq2 genLoopCost_err_ge genLoopCost_of_decodeKey_none
  genLoopCost_of_decodeKey_some genDelimitedCost_err_ge key_tag_eq_of_sub_eq bv64_sub_of_le
  ssMerge_ge16_eq ssJtBytes ssJtBytes_focus uninit104_to_init_chunks opt_chain_none_to_init104
  pack_empty_chain_of_u64s pack_empty_chain_of_v128s SsWithoutScOwn unpack_session_sc
  pack_session_with_sc SsWithoutRcOwn unpack_session_rc pack_session_with_rc SsWithoutPkbOwn
  unpack_session_pkb pack_session_with_pkb opt_pkb_none_to_init SsWithoutPpkOwn OptPpkIdOwn
  unpack_session_ppk unpack_opt_ppk_some pack_optPpkId_none pack_session_with_ppk u_dealloc_err_ok
  u_drop_vec_mk_err_ok uErrFromSpec u_err_from_ok uErrPushSpec u_err_push_ok)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueVecMkAtom)
open LibsignalBinary.Proofs.Protocol.AllocGrow (growOneChainSym)
open VerifiedLibraries.RustStd (rustDeallocSym)
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
  ProofLib.Core.V5 ProofLib.Arm64.V5
open GeneratedLean.VDec.ProtoV5SessionStructMergeFieldDecomp (
  sessionStructMergeField_hints sessionStructMergeField_l1 sessionStructMergeField_l2
  sessionStructMergeField_cert2)
open LibsignalBinary.Generated.Protocol (
  libsignal_protocol_rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message11merge_fieldQRShEBaAtomId)

abbrev sessionStructureMergeFieldJtAtomId :=
  libsignal_protocol_rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message11merge_fieldQRShEBaAtomId

export LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  ProtocolMergeExtDeps chainMergeAtom chainMergeSubStack chainMergeSpec)
export LibsignalBinary.Proofs.Protocol.SessionMerge3 (
  chain_merge_atom_ok chain_merge_plus128_ok chain_merge_unified_ok)
export LibsignalBinary.Proofs.Protocol.SessionMerge4a (
  sessionStructureMergeFieldAtom sessionStructureMergeFieldSpec
  sessionStructureMergeFieldSpec_frameX16 sessionStructureMergeFieldSpec_frameX30)

attribute [local irreducible] chainMergeSubStack ProtoMergeEnv.chainSubStack ProtoMergeEnv.ssSubStack

/-! ## 1. V5 Synth Certificate Bridge (Jump26-Rewritten Non-Skip Program) -/

private def ssTailSymName : String := "__v5_ss_tail_skip_field"
private def ssTailSym : SymId := 99
private def ssEntrySym : SymId := 200

private def ssCcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf
    [(0, aapcs64CallConv 5 1 0 0 false), (1, aapcs64CallConv 3 1 0 0 false),
     (2, aapcs64CallConv 4 1 0 0 false), (3, aapcs64CallConv 3 0 0 0 false),
     (4, aapcs64CallConv 1 0 0 0 false), (5, aapcs64CallConv 1 1 0 0 false),
     (6, aapcs64CallConv 1 2 0 0 false), (7, aapcs64CallConv 5 0 0 0 false)]

private def ssAtomNoJump26 : CodeAtom :=
  { sessionStructureMergeFieldAtom with
    relocs := sessionStructureMergeFieldAtom.relocs.map fun r =>
      if r.kind == .jump26 then { r with target := .sym ssTailSymName false } else r }

private def ssPl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    symAddr := fun s =>
      if s == ssTailSymName then pl.atomAddr { unit := "libsignal_protocol", idx := 35 }
      else pl.symAddr s }

private theorem ssAtom_relocs_ok :
    sessionStructureMergeFieldAtom.relocs.all (fun r =>
      if r.kind == .jump26 then
        r.target == .atom { unit := "libsignal_protocol", idx := 35 } 0 && r.addend == 0
      else
        match r.target with
        | .sym s _ => s != ssTailSymName
        | _ => true) = true := by
  decide +kernel

private theorem ssAtom_pairs_ok :
    AtomSep.ObjLink.relocPairTargetsAgree sessionStructureMergeFieldAtom.relocs
      ssAtomNoJump26.relocs = true := by
  decide +kernel

private theorem ssAtom_relocs_compat (pl : LinkPlacement) :
    ListForall₂ (RelocCompat pl (ssPl pl) sessionStructureMergeFieldAtom.id ssAtomNoJump26.id)
      sessionStructureMergeFieldAtom.relocs ssAtomNoJump26.relocs := by
  have hall := ssAtom_relocs_ok
  dsimp only [ssAtomNoJump26]
  generalize sessionStructureMergeFieldAtom.relocs = rs at hall ⊢
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    simp only [List.all_cons, Bool.and_eq_true, List.map_cons] at hall ⊢
    refine .cons ?_ (ih hall.2)
    have hr := hall.1
    by_cases hj : r.kind == .jump26
    · simp only [hj, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hr ⊢
      rcases hr with ⟨htgt, hadd⟩
      refine ⟨rfl, rfl, ?_, fun _ => ⟨?_, rfl⟩, fun hgot => ?_⟩
      · simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, ssPl, htgt, hadd, beq_self_eq_true,
          ↓reduceIte, AtomSep.ObjLink.LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl,
          BitVec.add_zero]
      · simp only [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget, htgt]
      · rw [beq_iff_eq.mp hj] at hgot; cases hgot
    · simp only [hj, Bool.false_eq_true, ↓reduceIte] at hr ⊢
      refine ⟨rfl, rfl, ?_, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
      cases ht : r.target with
      | atom a o => rfl
      | sym s w =>
        simp only [ht, bne_iff_ne] at hr
        have hne : (s == ssTailSymName) = false := beq_false_of_ne hr
        simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
          AtomSep.ObjLink.LinkPlacement.targetBase, ssPl, hne, Bool.false_eq_true, ↓reduceIte]

private theorem ssCode_eq (pl : LinkPlacement) :
    CodeAtomLoaded sessionStructureMergeFieldAtom pl =
      CodeAtomLoaded ssAtomNoJump26 (ssPl pl) :=
  CodeAtomLoaded.eq_of_transport rfl rfl rfl (ssAtom_relocs_compat pl) ssAtom_pairs_ok

private def ssTailCalleeDesc : Arm64AtomCalleeDesc :=
  { sym := ssTailSym, target := .sym ssTailSymName false, ccId := 2, stackNeed := 0,
    preserveDRegs := [8] }

private def ssHintsNoJump26 : Arm64AtomHints :=
  { sessionStructMergeField_hints with
    callees := sessionStructMergeField_hints.callees ++ [ssTailCalleeDesc] }

private def ssL1NoJump26 : V4Fn :=
  { sessionStructMergeField_l1 with
    blocks := sessionStructMergeField_l1.blocks.set 23
      { sessionStructMergeField_l1.blocks[23]! with term := .tailCall ssTailSym 2 [6, 13, 4, 0] } }

private def ssL2NoJump26 : V4Fn :=
  { sessionStructMergeField_l2 with
    blocks := sessionStructMergeField_l2.blocks.set 23
      { sessionStructMergeField_l2.blocks[23]! with term := .tailCall ssTailSym 2 [4, 9, 2, 0] } }

private def ssMcfg0 :=
  mcfgOfBase 0#64 ssL1NoJump26.entry ssHintsNoJump26.blocks

private def ssInitFreeSlots : List Int :=
  frameChunksInitSlots (-(ssHintsNoJump26.frameSize : Int)) ssHintsNoJump26.chunks

private theorem ssCert1_hdr :
    checkArm64AtomHeaderFor ssAtomNoJump26 (aapcs64CallConv 5 1 0 0 false)
      ssHintsNoJump26 ssL1NoJump26 = true := by decide +kernel

private theorem list_split_at {α : Type _} (xs : List α) (i : Nat) :
    xs = xs.take i ++ ((xs.drop i).take 1 ++ xs.drop (i + 1)) := by
  have h1 : xs.drop i = (xs.drop i).take 1 ++ (xs.drop i).drop 1 := (List.take_append_drop 1 (xs.drop i)).symm
  rw [List.drop_drop] at h1
  rw [← h1, List.take_append_drop]

private theorem list_set_split_at {α : Type _} (xs : List α) (i : Nat) (v : α) (hi : i < xs.length) :
    xs.take i ++ ((((xs.set i v).drop i).take 1) ++ xs.drop (i + 1)) = xs.set i v := by
  have h1 : (xs.set i v).take i = xs.take i := by
    induction xs generalizing i with
    | nil => simp at hi
    | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [List.set_cons_succ, List.take_succ_cons]
        rw [ih i (Nat.lt_of_succ_lt_succ hi)]
  have h2 : (xs.set i v).drop (i + 1) = xs.drop (i + 1) := by
    clear h1
    induction xs generalizing i with
    | nil => simp at hi
    | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i =>
        change (xs.set i v).drop (i + 1) = xs.drop (i + 1)
        exact ih i (Nat.lt_of_succ_lt_succ hi)
  rw [← h1, ← h2]
  exact (list_split_at (xs.set i v) i).symm

private theorem ssCert1_s0 :
    checkArm64AtomBlocksAux ssAtomNoJump26 ssCcTable (aapcs64CallConv 5 1 0 0 false)
      ssHintsNoJump26 ssMcfg0 ssInitFreeSlots
      ((ssHintsNoJump26.blocks.drop 0).take 28) ((ssL1NoJump26.blocks.drop 0).take 28) = true := by
  decide +kernel

private theorem ssCert1_s1 :
    checkArm64AtomBlocksAux ssAtomNoJump26 ssCcTable (aapcs64CallConv 5 1 0 0 false)
      ssHintsNoJump26 ssMcfg0 ssInitFreeSlots
      ((ssHintsNoJump26.blocks.drop 28).take 28) ((ssL1NoJump26.blocks.drop 28).take 28) = true := by
  decide +kernel

private theorem ssCert1_s2 :
    checkArm64AtomBlocksAux ssAtomNoJump26 ssCcTable (aapcs64CallConv 5 1 0 0 false)
      ssHintsNoJump26 ssMcfg0 ssInitFreeSlots
      ((ssHintsNoJump26.blocks.drop 56).take 28) ((ssL1NoJump26.blocks.drop 56).take 28) = true := by
  decide +kernel

private theorem ssCert1_s3 :
    checkArm64AtomBlocksAux ssAtomNoJump26 ssCcTable (aapcs64CallConv 5 1 0 0 false)
      ssHintsNoJump26 ssMcfg0 ssInitFreeSlots
      ((ssHintsNoJump26.blocks.drop 84).take 28) ((ssL1NoJump26.blocks.drop 84).take 28) = true := by
  decide +kernel

private theorem ssCert1_s4 :
    checkArm64AtomBlocksAux ssAtomNoJump26 ssCcTable (aapcs64CallConv 5 1 0 0 false)
      ssHintsNoJump26 ssMcfg0 ssInitFreeSlots
      ((ssHintsNoJump26.blocks.drop 112).take 28) ((ssL1NoJump26.blocks.drop 112).take 28) = true := by
  decide +kernel

private theorem ssCert1_s5 :
    checkArm64AtomBlocksAux ssAtomNoJump26 ssCcTable (aapcs64CallConv 5 1 0 0 false)
      ssHintsNoJump26 ssMcfg0 ssInitFreeSlots
      ((ssHintsNoJump26.blocks.drop 140).take 26) ((ssL1NoJump26.blocks.drop 140).take 26) = true := by
  decide +kernel

private theorem ssCert1 :
    checkArm64Atom ssAtomNoJump26 ssCcTable ssHintsNoJump26 ssL1NoJump26 = true := by
  refine checkArm64Atom_of_headerFor_and_blocksAux ssAtomNoJump26 ssCcTable
    (aapcs64CallConv 5 1 0 0 false) ssHintsNoJump26 ssL1NoJump26 rfl ssCert1_hdr ?_
  have h_1_2 := checkArm64AtomBlocksAux_append_true _ _ _ _ _ _ ssCert1_s1 ssCert1_s2
  have h_0_2 := checkArm64AtomBlocksAux_append_true _ _ _ _ _ _ ssCert1_s0 h_1_2
  have h_4_5 := checkArm64AtomBlocksAux_append_true _ _ _ _ _ _ ssCert1_s4 ssCert1_s5
  have h_3_5 := checkArm64AtomBlocksAux_append_true _ _ _ _ _ _ ssCert1_s3 h_4_5
  have h_0_5 := checkArm64AtomBlocksAux_append_true _ _ _ _ _ _ h_0_2 h_3_5
  have hh :
      ((((ssHintsNoJump26.blocks.drop 0).take 28) ++
        (((ssHintsNoJump26.blocks.drop 28).take 28) ++
          ((ssHintsNoJump26.blocks.drop 56).take 28))) ++
        (((ssHintsNoJump26.blocks.drop 84).take 28) ++
          (((ssHintsNoJump26.blocks.drop 112).take 28) ++
            ((ssHintsNoJump26.blocks.drop 140).take 26)))) = ssHintsNoJump26.blocks := rfl
  have hb :
      ((((ssL1NoJump26.blocks.drop 0).take 28) ++
        (((ssL1NoJump26.blocks.drop 28).take 28) ++
          ((ssL1NoJump26.blocks.drop 56).take 28))) ++
        (((ssL1NoJump26.blocks.drop 84).take 28) ++
          (((ssL1NoJump26.blocks.drop 112).take 28) ++
            ((ssL1NoJump26.blocks.drop 140).take 26)))) = ssL1NoJump26.blocks := rfl
  rw [hh, hb] at h_0_5
  exact h_0_5

private theorem ssCert2_b23 :
    L2.beqList L2.beqV4Block
      (((ssL1NoJump26.blocks.drop 23).take 1).map (L2.raiseBlock .erased (L2.L2Hints.canonical .erased)))
      ((ssL2NoJump26.blocks.drop 23).take 1) = true := by
  decide +kernel

private theorem ssCert2 :
    L2.checkRaise .erased ssL1NoJump26 (L2.L2Hints.canonical .erased) ssL2NoJump26 = true := by
  refine L2.checkRaise_of_block_eq .erased ssL1NoJump26 (L2.L2Hints.canonical .erased) ssL2NoJump26
    (Or.inl rfl) (by decide +kernel) ?_
  have horig : L2.beqList L2.beqV4Block
      (sessionStructMergeField_l1.blocks.map (L2.raiseBlock .erased (L2.L2Hints.canonical .erased)))
      sessionStructMergeField_l2.blocks = true := by
    have h := sessionStructMergeField_cert2
    have hblks := L2.raiseFn_blocks_eq_map .erased sessionStructMergeField_l1 (L2.L2Hints.canonical .erased) (Or.inl rfl)
    unfold L2.checkRaise L2.beqV4Fn at h
    rw [hblks] at h
    simp only [Bool.and_eq_true] at h
    exact h.2
  have hlen1 : sessionStructMergeField_l1.blocks.length = 166 := by decide +kernel
  have hlen2 : sessionStructMergeField_l2.blocks.length = 166 := by decide +kernel
  have hsp1 := list_split_at sessionStructMergeField_l1.blocks 23
  have hsp2 := list_split_at sessionStructMergeField_l2.blocks 23
  rw [hsp1, hsp2, List.map_append, List.map_append,
      L2.beqList_append _ _ _ _ _ (by simp [hlen1, hlen2]),
      L2.beqList_append _ _ _ _ _ (by simp [hlen1, hlen2]),
      Bool.and_eq_true, Bool.and_eq_true] at horig
  have h_mid_hi := L2.beqList_append_of_eq_true ssCert2_b23 horig.2.2
  have h_all := L2.beqList_append_of_eq_true horig.1 h_mid_hi
  have h1 : (sessionStructMergeField_l1.blocks.take 23).map (L2.raiseBlock .erased (L2.L2Hints.canonical .erased)) ++
      (((ssL1NoJump26.blocks.drop 23).take 1).map (L2.raiseBlock .erased (L2.L2Hints.canonical .erased)) ++
       (sessionStructMergeField_l1.blocks.drop 24).map (L2.raiseBlock .erased (L2.L2Hints.canonical .erased))) =
      ssL1NoJump26.blocks.map (L2.raiseBlock .erased (L2.L2Hints.canonical .erased)) := by
    rw [← List.map_append, ← List.map_append]
    exact congrArg (List.map (L2.raiseBlock .erased (L2.L2Hints.canonical .erased)))
      (list_set_split_at sessionStructMergeField_l1.blocks 23 _ (by omega))
  have h2 : sessionStructMergeField_l2.blocks.take 23 ++
      ((ssL2NoJump26.blocks.drop 23).take 1 ++ sessionStructMergeField_l2.blocks.drop 24) =
      ssL2NoJump26.blocks :=
    list_set_split_at sessionStructMergeField_l2.blocks 23 _ (by omega)
  rw [h1, h2] at h_all
  exact h_all

private theorem ssNoTls : fnUsesTlsBase ssL1NoJump26 = false := by decide +kernel

private theorem ssNonTailHasNoJump26 :
    ssHintsNoJump26.callees.all (fun d =>
      d.sym == ssTailSym || !arm64CalleeHasJump26 ssAtomNoJump26 d) = true := by
  decide +kernel

private def ssSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0   => pl.atomAddr { unit := "libsignal_protocol", idx := 55 }
  | 1   => pl.atomAddr { unit := "libsignal_protocol", idx := 41 }
  | 2   => pl.atomAddr { unit := "libsignal_protocol", idx := 1276 }
  | 3   => pl.atomAddr { unit := "libsignal_protocol", idx := 633 }
  | 4   => pl.atomAddr { unit := "libsignal_protocol", idx := 40 }
  | 5   => pl.atomAddr { unit := "libsignal_protocol", idx := 640 }
  | 6   => pl.atomAddr { unit := "libsignal_protocol", idx := 1267 }
  | 7   => pl.atomAddr { unit := "libsignal_protocol", idx := 1277 }
  | 8   => pl.atomAddr { unit := "libsignal_protocol", idx := 1167 }
  | 9   => pl.atomAddr { unit := "libsignal_protocol", idx := 47 }
  | 10  => pl.atomAddr { unit := "libsignal_protocol", idx := 635 }
  | 11  => pl.atomAddr { unit := "libsignal_protocol", idx := 1159 }
  | 12  => pl.atomAddr { unit := "libsignal_protocol", idx := 35 }
  | 13  => pl.atomAddr { unit := "libsignal_protocol", idx := 634 }
  | 14  => pl.atomAddr { unit := "libsignal_protocol", idx := 642 }
  | 15  => pl.symAddr rustDeallocSym
  | 16  => pl.atomAddr { unit := "libsignal_protocol", idx := 14 }
  | 17  => pl.atomAddr { unit := "libsignal_protocol", idx := 639 }
  | 18  => pl.atomAddr { unit := "libsignal_protocol", idx := 638 }
  | 19  => pl.symAddr decodeErrorFromKindSym
  | 20  => pl.atomAddr { unit := "libsignal_protocol", idx := 636 }
  | 21  => pl.atomAddr { unit := "libsignal_protocol", idx := 256 }
  | 22  => pl.atomAddr { unit := "libsignal_protocol", idx := 641 }
  | 23  => pl.symAddr decodeVarintSlowSym
  | 24  => pl.atomAddr { unit := "libsignal_protocol", idx := 637 }
  | 25  => pl.symAddr decodeErrorPushSym
  | 26  => pl.atomAddr { unit := "libsignal_protocol", idx := 1125 }
  | 27  => pl.atomAddr { unit := "libsignal_protocol", idx := 43 }
  | 28  => pl.symAddr growOneChainSym
  | 29  => pl.atomAddr { unit := "libsignal_protocol", idx := 618 }
  | 30  => pl.atomAddr { unit := "libsignal_protocol", idx := 592 }
  | 31  => pl.atomAddr { unit := "libsignal_protocol", idx := 561 }
  | 32  => pl.atomAddr { unit := "libsignal_protocol", idx := 591 }
  | 33  => pl.atomAddr { unit := "libsignal_protocol", idx := 594 }
  | 34  => pl.atomAddr { unit := "libsignal_protocol", idx := 1157 }
  | 35  => pl.atomAddr { unit := "libsignal_protocol", idx := 593 }
  | 99  => pl.atomAddr { unit := "libsignal_protocol", idx := 35 }
  | 135 => pl.atomAddr { unit := "libsignal_protocol", idx := 54 }
  | 200 => pl.atomAddr { unit := "libsignal_protocol", idx := 54 }
  | _   => 0#64

private def ssStackOf (mcs : Nat) (s : SymId) : Nat :=
  if s == ssEntrySym then 240 + mcs else if s == ssTailSym then 0 else mcs

private def ssExt (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp)
    (mcs : Nat) : Arm64EnvCtx where
  symAddr := ssSymAddr pl
  callConvs := ssCcTable
  calls sym ccId spec :=
    sym ≠ ssEntrySym ∧ sym ≠ ssTailSym ∧
    ∀ cc sig, ssCcTable.lookup ccId = some cc →
      callConvToCallSig? cc (ssStackOf mcs sym) .sysv = some sig →
      ctx ⊢ FnSpecAt onExit (ssSymAddr pl sym) (V4CallSpec.toCallSpec sig spec)
  callsInd _ _ _ := False

private def ssProg : MidProg :=
  MidProg.add MidProg.empty ssEntrySym
    { fn := ssL2NoJump26, cc := 0,
      abPred := FrameChunksAbLayout ssHintsNoJump26.frameSize ssHintsNoJump26.chunks }

private theorem ssProg_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [hPers : SepPersistent ctx] (mcs : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl) :
    Arm64ProgLinked onExit ctx ssProg (ssExt onExit pl ctx mcs) (ssStackOf mcs) .sysv := by
  have hcode' : ctx ⊢ CodeAtomLoaded ssAtomNoJump26 (ssPl pl) := by
    rw [← ssCode_eq pl]; exact hcode
  have hven : ctx ⊢ AtomLiveVeneersLoaded ssAtomNoJump26 ssHintsNoJump26 (ssPl pl) :=
    Entails.trans (AtomSep.affine_elim ctx)
      (atomLiveVeneersLoaded_of_noVeneers (fun off => hpl.no_veneers sessionStructureMergeFieldAtom.id off))
  have hExtSound : Arm64ExtSound onExit ctx (ssExt onExit pl ctx mcs) (ssStackOf mcs) .sysv :=
    fun _ _ cc sig _ hCall hLk hSig => hCall.2.2 cc sig hLk hSig
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) rfl fun envCtx hSym _ hConv hEnv => ?_
  refine Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := ssL2NoJump26) (fnLo := ssL1NoJump26)
    (hPers := hPers) rfl (Entails.refl ctx)
    (L2.checkRaise_sound_term arm64V4Arch .erased ctx hPers ssL1NoJump26 ssL2NoJump26
      (L2.L2Hints.canonical .erased) (L2.rodataCtxOk_nil arm64V4Arch ctx)
      (L2.rawTableConsistent_empty arm64V4Arch) ssCert2) ?_
  have hLow := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit ssAtomNoJump26
    (ssPl pl) ctx ssCcTable (aapcs64CallConv 5 1 0 0 false) ssHintsNoJump26 ssL1NoJump26 envCtx
    mcs (fun d => if d.sym == ssTailSym then 0 else mcs)
    rfl (fun _ h => h) ssNoTls hcode' hven ssCert1
    (fun d _ => by split <;> omega)
    (hCalls := fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [ssHintsNoJump26, sessionStructMergeField_hints, ssTailCalleeDesc,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;>
        exact ⟨rfl, by
          have hE := hEnv _ _ calleeCc sig spec hcc (by
            dsimp only [ssStackOf, ssEntrySym, ssTailSym]; exact hsig) hcall
          dsimp only [ssExt, ssPl, ssSymAddr,
            AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase,
            rustDeallocSym, decodeErrorFromKindSym, decodeVarintSlowSym,
            decodeErrorPushSym, growOneChainSym] at hE ⊢
          simp only [beq_self_eq_true, ↓reduceIte,
            show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at hE ⊢
          exact hE⟩)
    (hDataRefs := fun desc hmem => by
      rw [hSym]
      simp only [ssHintsNoJump26, sessionStructMergeField_hints, List.mem_cons,
        List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [ssExt, ssSymAddr, ssPl, AtomSep.ObjLink.LinkPlacement.resolveTarget,
          AtomSep.ObjLink.LinkPlacement.targetBase]; exact (BitVec.add_zero _).symm))
    (hTailTop := Or.inr (Or.inr fun d hmem hj _ => by
      have hnt := List.all_eq_true.mp ssNonTailHasNoJump26 d hmem
      simp only [Bool.or_eq_true, Bool.not_eq_true', hj] at hnt
      have hts : (d.sym == ssTailSym) = true := hnt.elim id (fun h => by cases h)
      simp only [hts, ↓reduceIte]; decide))
  exact hLow

private theorem ssExt_of_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat} {sym : SymId} {ccId : CallConvId}
    {nArgs nRets : Nat} {abiSpec : AbiSpec}
    {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    (hSymNe : sym ≠ ssEntrySym) (hSymNt : sym ≠ ssTailSym)
    (hCc : ssCcTable.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hStack : abiSpec.stackNeed ≤ mcs)
    (hPre : ∀ rb : MachineRegs, preFn (aapcs64GprVals nArgs rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢
      postFn (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb'))
    (hOk : AbiCallOk onExit (ssSymAddr pl sym) ctx abiSpec .sysv)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    (ssExt onExit pl ctx mcs).calls sym ccId (mkV4GprSpec ccId nArgs nRets preFn postFn) := by
  refine ⟨hSymNe, hSymNt, fun cc sig hLk hSig => ?_⟩
  rw [hCc] at hLk; injection hLk with hEq; subst hEq
  have hst : ssStackOf mcs sym = mcs := by
    dsimp only [ssStackOf]
    rw [beq_false_of_ne hSymNe, beq_false_of_ne hSymNt]; rfl
  rw [hst, callConvToCallSig?_aapcs64C nArgs nRets mcs .sysv hA hR] at hSig
  injection hSig with hSigEq; subst hSigEq
  exact fnSpecAt_of_abiCallOk_gpr hStack hPre hPost hOk hA hR

private structure SSCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) where
  depth : Nat
  ab : AllocaId → BitVec 64
  selfPtr : BitVec 64
  bufPtrPtr : BitVec 64
  slicePtr : BitVec 64
  dataPtr : BitVec 64
  dq : Dfrac
  bs : List (BitVec 8)
  res : Option (ProtoSessionData × List (BitVec 8))
  physOut : Nat
  slotsOut : Nat
  hab0 : (ab 0).toNat + 160 ≤ 2 ^ 64
  hd2 : 2 ≤ depth
  hpl : ProtocolPlacementCore pl
  halloc : ctx ⊢ ProtocolAllocDropCtx pl
  hcm : ctx ⊢ CodeAtomLoaded chainMergeAtom pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl

private abbrev SSCtx.mcs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {E : ProtoMergeEnv onExit pl ctx} (c : SSCtx E) : Nat :=
  E.ssSubStack c.depth

private abbrev SSCtx.slot {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {E : ProtoMergeEnv onExit pl ctx} (c : SSCtx E) : BitVec 64 :=
  c.ab 0 + 8#64

private abbrev SSCtx.fp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {E : ProtoMergeEnv onExit pl ctx} (c : SSCtx E) : BitVec 64 :=
  c.ab 0 + 176#64

private theorem SSCtx.hslot {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {E : ProtoMergeEnv onExit pl ctx} (c : SSCtx E) :
    c.slot.toNat + 152 ≤ 2 ^ 64 := by
  have hlt : (c.ab 0).toNat + 8 < 2 ^ 64 := by have := c.hab0; omega
  have hto : c.slot.toNat = (c.ab 0).toNat + 8 := by
    dsimp only [SSCtx.slot]; rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt hlt]
  have := c.hab0; omega

private abbrev SSCtx.postBody {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {E : ProtoMergeEnv onExit pl ctx} (c : SSCtx E)
    (rv : List Val) : SepProp :=
  match c.res with
  | some (sd', bs') =>
    ⌜rv = [.int .w64 0#64]⌝ ∗
    SessionStructureOwn E.Block c.selfPtr .full sd' ∗
    ProstBufCursorOwn c.bufPtrPtr c.slicePtr
      (c.dataPtr + BitVec.ofNat 64 (c.bs.length - bs'.length)) bs' ∗
    ptsTo c.dataPtr c.dq c.bs ∗
    E.Heap c.physOut c.slotsOut
  | none =>
    ∃ₛ r0 : BitVec 64, ⌜rv = [.int .w64 r0]⌝ ∗
      ∃ₛ sdErr : ProtoSessionData, SessionStructureOwn E.Block c.selfPtr .full sdErr ∗
        ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
        ptsTo c.dataPtr c.dq c.bs ∗ ProstDecodeErrLeOwn E.Block 3 r0 ∗
        E.ErrHeap 2 c.physOut c.slotsOut

private abbrev SSCtx.retPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {E : ProtoMergeEnv onExit pl ctx} (c : SSCtx E)
    (rv : List Val) : SepProp :=
  |==> (ptsToUninit c.slot 152 ∗ c.postBody rv)

private abbrev SSCtx.midCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {E : ProtoMergeEnv onExit pl ctx} (c : SSCtx E) :
    MidBlockCtx arm64V4Arch .erased where
  prog := ssProg
  ext := ssExt onExit pl ctx c.mcs
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := ssL2NoJump26
  ab := c.ab
  post := c.retPost
  tailPost := c.retPost

private abbrev SSCtx.wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {E : ProtoMergeEnv onExit pl ctx} (c : SSCtx E)
    (blk : BlockId) (args : List Val) : SepProp :=
  c.midCtx.wpBlk blk args

private theorem ss_uninit160_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {E : ProtoMergeEnv onExit pl ctx} (c : SSCtx E) :
    midAllocaRes arm64V4Arch.logic ssL2NoJump26.allocas c.ab =
      ⌜(c.ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗
      (ptsToUninit (c.ab 0) 8 ∗ ptsToUninit c.slot 152) ∗ AtomSep.emp := by
  have h1 : midAllocaRes arm64V4Arch.logic ssL2NoJump26.allocas c.ab =
      ⌜(c.ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗ ptsToUninit (c.ab 0) 160 ∗ AtomSep.emp :=
    midAllocaRes_singleton arm64V4Arch.logic { size := 160, align := 8 } c.ab
  rw [h1, ← AtomSep.ptsToUninit_add (addr := c.ab 0) (m := 8) (n := 152) (by decide)]

/-! ## 2. Direct Tail-Call Proof for Skip Arms (`tag = 8 ∨ tag = 12 ∨ 16 ≤ tag`) -/

private theorem ss_skip_arms_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (E : ProtoMergeEnv onExit pl ctx)
    (depth tag : Nat) (wt : WireType)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (sd : ProtoSessionData) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded sessionStructureMergeFieldJtAtom pl)
    (hskip : tag = 8 ∨ tag = 12 ∨ 16 ≤ tag) :
    AbiCallOk onExit (pl.atomAddr sessionStructureMergeFieldAtom.id) ctx
      (uSessionStructureMergeFieldSpec E depth tag wt selfPtr bufPtrPtr slicePtr dataPtr
        dq sd bs physAvail slotsAvail) := by
  have hms : mergeSessionStructureField depth sd tag wt bs =
      (skipUnknownAt depth tag wt bs).map (fun r' => (sd, r')) ∧
      E.ssFieldP depth sd tag wt bs = E.errP ∧ E.ssFieldS depth sd tag wt bs = E.errS := by
    rcases hskip with rfl | rfl | h16
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ssMerge_ge16_eq E h16
  rcases hms with ⟨hmerge, hfp, hfs⟩
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [uSessionStructureMergeFieldSpec]
  refine AtomSep.Reaches.mono_pre (by sep_perm :
      (ctx ∗ AtomSep.regsOwn rb0 ∗ AtomSep.StackBelow rb0.sp (512 + E.chainSubStack depth) ∗
        ⌜rb0.x0 = selfPtr ∧ rb0.x1.truncate 32 = BitVec.ofNat 32 tag ∧
          rb0.x2.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb0.x3 = bufPtrPtr ∧
          rb0.x4.truncate 32 = BitVec.ofNat 32 depth ∧ 1 ≤ tag ∧ tag < 2 ^ 29 ∧
          2 ≤ depth ∧ depth < 2 ^ 32 ∧ bs.length ≤ E.lenCap ∧
          ssMaxVecLen sd + bs.length ≤ E.lenCap ∧
          E.ssFieldP depth sd tag wt bs ≤ physAvail ∧
          E.ssFieldS depth sd tag wt bs ≤ slotsAvail⌝ ∗
        SessionStructureOwn E.Block selfPtr .full sd ∗
        ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
        ptsTo dataPtr dq bs ∗ E.Heap physAvail slotsAvail) ⊢
      (ctx ∗
        (⌜rb0.x0 = selfPtr ∧ rb0.x1.truncate 32 = BitVec.ofNat 32 tag ∧
          rb0.x2.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb0.x3 = bufPtrPtr ∧
          rb0.x4.truncate 32 = BitVec.ofNat 32 depth ∧ 1 ≤ tag ∧ tag < 2 ^ 29 ∧
          2 ≤ depth ∧ depth < 2 ^ 32 ∧ bs.length ≤ E.lenCap ∧
          ssMaxVecLen sd + bs.length ≤ E.lenCap ∧
          E.ssFieldP depth sd tag wt bs ≤ physAvail ∧
          E.ssFieldS depth sd tag wt bs ≤ slotsAvail⌝ ∗ AtomSep.regsOwn rb0) ∗
        AtomSep.StackBelow rb0.sp (512 + E.chainSubStack depth) ∗
          SessionStructureOwn E.Block selfPtr .full sd ∗
          ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
          ptsTo dataPtr dq bs ∗ E.Heap physAvail slotsAvail)) ?_
  refine AtomSep.Reaches.pure_in_ctx fun hpre => ?_
  obtain ⟨hx0, hx1, hx2, hx3, hx4, ht1, ht29, hd2, hd32, hbs_cap, hmax, hpa, hsa⟩ := hpre
  rw [hfp] at hpa; rw [hfs] at hsa
  -- Bring `CodeAtomLoaded` and `RODataAtomLoaded` into the precondition alongside `ctx`
  have hjt_bs : ctx ⊢ ptsTo (pl.atomAddr sessionStructureMergeFieldJtAtom.id) .discarded ssJtBytes := by
    have h := AtomSep.roDataAtomLoaded_extract_slice (atom := sessionStructureMergeFieldJtAtom)
      (pl := pl) (off := 0) (len := 15) (by decide)
    have hbytes : sessionStructureMergeFieldJtAtom.bytes.take 15 = ssJtBytes := by decide
    exact Entails.trans hjt (by simpa [hbytes] using h)
  have hctx_dup : ctx ⊢ ctx ∗ CodeAtomLoaded sessionStructureMergeFieldAtom pl ∗
      ptsTo (pl.atomAddr sessionStructureMergeFieldJtAtom.id) .discarded ssJtBytes := by
    refine Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) ?_
    refine Entails.trans (sepConj_mono_right ctx (Entails.of_eq (AtomSep.pers_dup ctx))) ?_
    exact sepConj_mono_right ctx (Entails.trans (sepConj_mono_left _ hcode) (sepConj_mono_right _ hjt_bs))
  refine AtomSep.Reaches.mono_pre (Entails.trans (sepConj_mono_left _ hctx_dup) (by sep_perm)) ?_
  sym_stack_alloc 240
  have hfr_split : ptsToUninit (rb0.sp - 240#64) 240 =
      ptsToUninit (rb0.sp - 240#64) 160 ∗ ptsToUninit (rb0.sp - 240#64 + 160#64) 8 ∗
      ptsToUninit (rb0.sp - 240#64 + 168#64) 8 ∗ ptsToUninit (rb0.sp - 240#64 + 176#64) 16 ∗
      ptsToUninit (rb0.sp - 240#64 + 192#64) 16 ∗ ptsToUninit (rb0.sp - 240#64 + 208#64) 16 ∗
      ptsToUninit (rb0.sp - 240#64 + 224#64) 16 := by
    let p := rb0.sp - 240#64
    have h1 := AtomSep.ptsToUninit_add (addr := p) (m := 160) (n := 80) (by decide)
    have h2 := AtomSep.ptsToUninit_add (addr := p + 160#64) (m := 8) (n := 72) (by decide)
    have h3 := AtomSep.ptsToUninit_add (addr := p + 168#64) (m := 8) (n := 64) (by decide)
    have h4 := AtomSep.ptsToUninit_add (addr := p + 176#64) (m := 16) (n := 48) (by decide)
    have h5 := AtomSep.ptsToUninit_add (addr := p + 192#64) (m := 16) (n := 32) (by decide)
    have h6 := AtomSep.ptsToUninit_add (addr := p + 208#64) (m := 16) (n := 16) (by decide)
    simp only [BitVec.add_assoc] at h2 h3 h4 h5 h6
    change ptsToUninit p (160 + 80) = _
    rw [h1, show (80 : Nat) = 8 + 72 from rfl, h2]
    change _ ∗ _ ∗ ptsToUninit (p + 168#64) (8 + 64) = _
    rw [h3]
    change _ ∗ _ ∗ _ ∗ ptsToUninit (p + 176#64) (16 + 48) = _
    rw [h4]
    change _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (p + 192#64) (16 + 32) = _
    rw [h5]
    change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (p + 208#64) (16 + 16) = _
    rw [h6]; rfl
  sep_rw [hfr_split]
  sym_steps
  -- Shared continuation at B23 (`0x1f8..0x21c`, epilogue + `B prostSkipFieldAtom`)
  have hB23 : ∀ (x8v x9v x10v x11v : BitVec 64) (ps : Arm64.PState),
      AtomSep.Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x1f8#64)
        (ctx ∗ CodeAtomLoaded sessionStructureMergeFieldAtom pl ∗
          AtomSep.regsOwn { rb0 with
            sp := rb0.sp - 240#64
            x8 := x8v
            x9 := x9v
            x10 := x10v
            x11 := x11v
            x29 := rb0.sp - 240#64 + 176#64
            pstate := ps } ∗
          AtomSep.StackBelow (rb0.sp - 240#64) (512 + E.chainSubStack depth - 240) ∗
          ptsToUninit (rb0.sp - 240#64) 160 ∗
          ptsTo (rb0.sp - 240#64 + 160#64) .full (AsmCore.leBytes64 (rb0.simd.v8.truncate 64)) ∗
          ptsToUninit (rb0.sp - 240#64 + 168#64) 8 ∗
          ptsTo (rb0.sp - 240#64 + 176#64) .full (AsmCore.leBytes64 rb0.x29 ++ AsmCore.leBytes64 rb0.x30) ∗
          ptsTo (rb0.sp - 240#64 + 192#64) .full (AsmCore.leBytes64 rb0.x24 ++ AsmCore.leBytes64 rb0.x23) ∗
          ptsTo (rb0.sp - 240#64 + 208#64) .full (AsmCore.leBytes64 rb0.x22 ++ AsmCore.leBytes64 rb0.x21) ∗
          ptsTo (rb0.sp - 240#64 + 224#64) .full (AsmCore.leBytes64 rb0.x20 ++ AsmCore.leBytes64 rb0.x19) ∗
          SessionStructureOwn E.Block selfPtr .full sd ∗
          ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
          ptsTo dataPtr dq bs ∗ E.Heap physAvail slotsAvail)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ AtomSep.sepExists fun rb' =>
          ⌜AtomSep.CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗ AtomSep.regsOwn rb' ∗
          AtomSep.StackBelow rb0.sp (512 + E.chainSubStack depth) ∗
          match mergeSessionStructureField depth sd tag wt bs with
          | some (sd', bs') =>
            ⌜rb'.x0 = 0#64⌝ ∗ SessionStructureOwn E.Block selfPtr .full sd' ∗
            ProstBufCursorOwn bufPtrPtr slicePtr
              (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
            ptsTo dataPtr dq bs ∗
            E.Heap (physAvail - E.ssFieldP depth sd tag wt bs)
              (slotsAvail - E.ssFieldS depth sd tag wt bs)
          | none =>
            AtomSep.sepExists fun sdErr =>
              SessionStructureOwn E.Block selfPtr .full sdErr ∗
              ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
              ptsTo dataPtr dq bs ∗ ProstDecodeErrLeOwn E.Block 3 rb'.x0 ∗
              E.ErrHeap 2 (physAvail - E.ssFieldP depth sd tag wt bs)
                (slotsAvail - E.ssFieldS depth sd tag wt bs)) := by
    intro x8v x9v x10v x11v ps
    sym_steps
    have hforget : (ptsToUninit (rb0.sp - 240#64) 160 ∗
        ptsTo (rb0.sp - 240#64 + 160#64) .full (AsmCore.leBytes64 (rb0.simd.v8.truncate 64)) ∗
        ptsToUninit (rb0.sp - 240#64 + 168#64) 8 ∗
        ptsTo (rb0.sp - 240#64 + 176#64) .full (AsmCore.leBytes64 rb0.x29 ++ AsmCore.leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 240#64 + 192#64) .full (AsmCore.leBytes64 rb0.x24 ++ AsmCore.leBytes64 rb0.x23) ∗
        ptsTo (rb0.sp - 240#64 + 208#64) .full (AsmCore.leBytes64 rb0.x22 ++ AsmCore.leBytes64 rb0.x21) ∗
        ptsTo (rb0.sp - 240#64 + 224#64) .full (AsmCore.leBytes64 rb0.x20 ++ AsmCore.leBytes64 rb0.x19)) ⊢
        |==> ptsToUninit (rb0.sp - 240#64) 240 := by
      have hf0 := ptsTo_forget_bytes (rb0.sp - 240#64 + 160#64)
        (leBytes64 (rb0.simd.v8.truncate 64)) 8 (by simp [leBytes64])
      have hf1 := ptsTo_forget_bytes (rb0.sp - 240#64 + 176#64)
        (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) 16 (by simp [leBytes64])
      have hf2 := ptsTo_forget_bytes (rb0.sp - 240#64 + 192#64)
        (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) 16 (by simp [leBytes64])
      have hf3 := ptsTo_forget_bytes (rb0.sp - 240#64 + 208#64)
        (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) 16 (by simp [leBytes64])
      have hf4 := ptsTo_forget_bytes (rb0.sp - 240#64 + 224#64)
        (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) 16 (by simp [leBytes64])
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hf0)) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hf1)))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hf2))))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hf3)))))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hf4)))))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _)))))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _))))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _)))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.bupd_frame_l _ _))) ?_
      refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _)) ?_
      refine Entails.trans (AtomSep.bupd_frame_l _ _) (bupd_mono ?_)
      rw [hfr_split]; exact Entails.rfl
    have hven21c : pl.veneerAt sessionStructureMergeFieldAtom.id 0x21c = none :=
      hpl.no_veneers sessionStructureMergeFieldAtom.id 0x21c
    sym_jump
    sym_bupd hforget
    sym_stack_free
    sep_apply (cursor_peek_bnd bufPtrPtr slicePtr dataPtr bs)
    refine AtomSep.Reaches.mono_pre (by sep_perm : _ ⊢
      ctx ∗ (⌜dataPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs) ∗ _) ?_
    refine AtomSep.Reaches.pure_in_ctx fun hbnd => ?_
    have hsk_stk : (LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs.uSubSkipFieldSpec
        E.Heap E.Block E.ErrHeap E.mallocStackNeed E.errP E.errS E.err72P E.err72S
        wt tag depth bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail).stackNeed ≤
        512 + E.chainSubStack depth := by
      dsimp only [LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs.uSubSkipFieldSpec]
      have h1 := (E.chainSubStack_bounds depth hd2).2.2.2.2.1
      omega
    have hsk := (E.sub_skip_field_ok wt tag depth bufPtrPtr slicePtr dataPtr dq bs bs
      physAvail slotsAvail).mono_stackNeed hsk_stk
    let rb1 : MachineRegs := { rb0 with
      x0 := BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x2)))
      x2 := rb0.x3
      x3 := BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x4)))
      x8 := x8v, x9 := x9v, x10 := x10v, x11 := x11v, pstate := ps
      simd := { rb0.simd with v8 := BitVec.zeroExtend 128 (BitVec.truncate 64 rb0.simd.v8) } }
    have hsk_reach := (AbiCallOk.def_iff.mp hsk) rb1 (512 + E.chainSubStack depth) hsp (Nat.le_refl _)
    refine AtomSep.Reaches.conseq ?_ ?_ (AtomSep.Reaches.frame
      (R := SessionStructureOwn E.Block selfPtr .full sd) hsk_reach)
    · dsimp only [LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs.uSubSkipFieldSpec]
      have hbs_p : bs.length ≤ PROTO_LEN_CAP := Nat.le_trans hbs_cap E.lenCap_le
      have h0 : dataPtr + BitVec.ofNat 64 (bs.length - bs.length) = dataPtr := by
        simp only [Nat.sub_self, BitVec.add_zero]
      rw [h0]
      refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (pure_sepConj_intro_left ?_ Entails.rfl)))))
      · sep_cancel
      · refine ⟨?_, ?_, ?_, ?_, ht29, hd32, Nat.le_refl _, by simp, hbs_p, hbnd, hpa, hsa⟩
        · dsimp only [rb1]; simp only [← hx2]; bv_solve
        · exact hx1
        · exact hx3
        · dsimp only [rb1]; simp only [← hx4]; bv_solve
    · intro pc'
      dsimp only [LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs.uSubSkipFieldSpec]
      rw [hmerge, hfp, hfs]
      rw [AtomSep.sepConj_assoc, sepExists_sepConj_left]
      refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
      rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun hpres => ?_
      have hpres01 : AtomSep.CalleeSavedPreservedFor .sysv rb0 rb1 :=
        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
          x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
          x29_eq := rfl, sp_eq := rfl,
          d8_eq := by dsimp only [rb1]; bv_solve,
          d9_eq := rfl, d10_eq := rfl, d11_eq := rfl, d12_eq := rfl, d13_eq := rfl,
          d14_eq := rfl, d15_eq := rfl }
      have hpres0 : AtomSep.CalleeSavedPreservedFor .sysv rb0 rb' :=
        AtomSep.CalleeSavedPreservedFor.trans hpres01 hpres
      refine pure_sepConj_intro_left hpres0 ?_
      cases hsk_res : skipUnknownAt depth tag wt bs with
      | some bs' =>
        simp only [Option.map_some]
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜rb'.x0 = 0#64 ∧ bs'.length ≤ bs.length ∧ bs' = bs.drop (bs.length - bs'.length)⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun ⟨hr0, _, _⟩ => ?_
        have hhm := E.Heap_mono (Nat.sub_le physAvail E.errP) (Nat.sub_le slotsAvail E.errS)
        refine sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hr0 ?_))
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hhm)))
        sep_perm
      | none =>
        simp only [Option.map_none]
        refine Entails.trans (by sep_perm : _ ⊢ ⌜rb'.x0 ≠ 0#64⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun _ => ?_
        have herr_m : E.ErrHeap 0 (physAvail - E.err72P) (slotsAvail - E.err72S) ⊢
            E.ErrHeap 2 (physAvail - E.errP) (slotsAvail - E.errS) :=
          E.ErrHeap_mono (by decide) (by have := E.err_sum_eq; omega) (by have := E.err_sum_eq; omega)
        have hle3 : LibsignalBinary.Proofs.Protocol.CodecsProstSpecs.ProstDecodeErr0Own E.Block rb'.x0 ⊢
            ProstDecodeErrLeOwn E.Block 3 rb'.x0 :=
          AtomSep.sepExists_elim fun kb =>
            pure_sepConj_elim_left fun hno => prostDecodeErrLe_of_inner0 E.Block 3 rb'.x0 kb hno
        refine sepConj_mono_right _ (sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ sd)))
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_left _ hle3)))))
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ herr_m)))))
        sep_perm
  sym_branch hbr
  · -- Taken (`b.hi 0x1f8`): directly at B23
    exact AtomSep.Reaches.mono_pre (by sep_cancel)
      (hB23 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1 - BitVec.truncate 32 1#64))
        rb0.x9 rb0.x10 rb0.x11
        (AtomSep.subPState (BitVec.truncate 32 rb0.x1 - BitVec.truncate 32 1#64) (BitVec.truncate 32 14#64)))
  · -- Fallthrough (`B1`, 0x28..0x3c): only `tag = 8` or `tag = 12`
    have htag812 : tag = 8 ∨ tag = 12 := by
      rcases hskip with h8 | h12 | h16
      · exact Or.inl h8
      · exact Or.inr h12
      · exfalso
        have hlt : 14#32 < BitVec.truncate 32 rb0.x1 - 1#32 := by
          rw [hx1]
          have hsub : (BitVec.ofNat 32 tag - 1#32).toNat = tag - 1 := tag_sub1_toNat ht1 ht29
          rw [BitVec.lt_def, hsub]; change 14 < tag - 1; omega
        simp only [show BitVec.truncate 32 14#64 = 14#32 from rfl,
          show BitVec.truncate 32 1#64 = 1#32 from rfl, hlt, decide_true] at hbr
        cases hbr
    rcases htag812 with rfl | rfl
    · have hfocus := ssJtBytes_focus (pl.atomAddr sessionStructureMergeFieldJtAtom.id) 7 (by decide)
      have hx8eq : BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1 - BitVec.truncate 32 1#64) = 7#64 := by
        rw [hx1]; decide
      rw [hx8eq]
      sep_apply hfocus
      sym_steps
      have hpc : pl.atomAddr sessionStructureMergeFieldAtom.id + 64#64 +
          (BitVec.zeroExtend 64 ssJtBytes[7] <<< 2) =
          pl.atomAddr sessionStructureMergeFieldAtom.id + 0x1f8#64 := by
        change pl.atomAddr sessionStructureMergeFieldAtom.id + 64#64 +
          (BitVec.zeroExtend 64 (0x6e#8 : BitVec 8) <<< 2) = _
        bv_solve
      rw [hpc]
      exact AtomSep.Reaches.mono_pre (by sep_cancel) (hB23 _ _ _ _ _)
    · have hfocus := ssJtBytes_focus (pl.atomAddr sessionStructureMergeFieldJtAtom.id) 11 (by decide)
      have hx8eq : BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1 - BitVec.truncate 32 1#64) = 11#64 := by
        rw [hx1]; decide
      rw [hx8eq]
      sep_apply hfocus
      sym_steps
      have hpc : pl.atomAddr sessionStructureMergeFieldAtom.id + 64#64 +
          (BitVec.zeroExtend 64 ssJtBytes[11] <<< 2) =
          pl.atomAddr sessionStructureMergeFieldAtom.id + 0x1f8#64 := by
        change pl.atomAddr sessionStructureMergeFieldAtom.id + 64#64 +
          (BitVec.zeroExtend 64 (0x6e#8 : BitVec 8) <<< 2) = _
        bv_solve
      rw [hpc]
      exact AtomSep.Reaches.mono_pre (by sep_cancel) (hB23 _ _ _ _ _)

/-! ## 3. Shared V5 Exit & Error-Push Blocks (`B105, B142, B104, B71..B69, B102..B100, B48, B51`) -/

section V5Blocks

open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProstStackEntry ProstKindNonOwning ProstDecodeErrorInnerOwn
  RustVecU8Own OptProtoChainOwn OptPendingKyberOwn OptPendingPreKeyOwn VecProtoChainOwn
  ProtoPendingKyberData ProtoPendingPreKeyData ProtoChainData)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstDecodeErr0Own)

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {E : ProtoMergeEnv onExit pl ctx}

private theorem ss_b105_ok (c : SSCtx E) (sd' : ProtoSessionData) (bs' : List (BitVec 8))
    (hres : c.res = some (sd', bs')) :
    (ptsToUninit c.slot 152 ∗ SessionStructureOwn E.Block c.selfPtr .full sd' ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr
        (c.dataPtr + BitVec.ofNat 64 (c.bs.length - bs'.length)) bs' ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap c.physOut c.slotsOut) ⊢
      c.wp 105 [.int .w64 0#64] := by
  prog_steps_block
  dsimp only [SSCtx.retPost, SSCtx.postBody]
  rw [hres]
  refine Entails.trans ?_ (bupd_intro _)
  refine sepConj_mono_right _ (pure_sepConj_intro_left rfl Entails.rfl)

private theorem ss_b142_ok (c : SSCtx E) (sd' : ProtoSessionData) (bs' : List (BitVec 8))
    (hres : c.res = some (sd', bs')) :
    (ptsToUninit c.slot 152 ∗ SessionStructureOwn E.Block c.selfPtr .full sd' ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr
        (c.dataPtr + BitVec.ofNat 64 (c.bs.length - bs'.length)) bs' ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap c.physOut c.slotsOut) ⊢
      c.wp 142 [] := by
  prog_steps_block
  exact ss_b105_ok c sd' bs' hres

private theorem ss_b105_err (c : SSCtx E) (sdErr : ProtoSessionData) (boxPtr : BitVec 64)
    (hres : c.res = none) :
    (ptsToUninit c.slot 152 ∗ SessionStructureOwn E.Block c.selfPtr .full sdErr ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ ProstDecodeErrLeOwn E.Block 3 boxPtr ∗
      E.ErrHeap 2 c.physOut c.slotsOut) ⊢
      c.wp 105 [.int .w64 boxPtr] := by
  prog_steps_block
  dsimp only [SSCtx.retPost, SSCtx.postBody]
  rw [hres]
  refine Entails.trans ?_ (bupd_intro _)
  refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ boxPtr))
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ sdErr))
  exact Entails.rfl

private theorem ss_b105_err_bupd (c : SSCtx E) (sdErr : ProtoSessionData) (boxPtr : BitVec 64)
    {P : SepProp} (hres : c.res = none)
    (hP : P ⊢ |==> (ptsToUninit c.slot 152 ∗ SessionStructureOwn E.Block c.selfPtr .full sdErr ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ ProstDecodeErrLeOwn E.Block 3 boxPtr ∗
      E.ErrHeap 2 c.physOut c.slotsOut)) :
    P ⊢ c.wp 105 [.int .w64 boxPtr] := by
  prog_steps_block
  dsimp only [SSCtx.retPost, SSCtx.postBody]
  rw [hres]
  refine Entails.trans hP (bupd_mono ?_)
  refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ boxPtr))
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ sdErr))
  exact Entails.rfl

private theorem ss_ext_err_push (c : SSCtx E) (tSrc tDst : Nat) (boxPtr : BitVec 64)
    (kb : List (BitVec 8)) (cap : Nat) (es : List ProstStackEntry) (entry : ProstStackEntry)
    (errPIn errSIn : Nat) (htDst : tDst ≤ 2)
    (hcase : (cap = 0 ∧ es = [] ∧ tSrc < tDst ∧ E.errPushP ≤ errPIn ∧ E.errPushS ≤ errSIn) ∨
             (cap = 4 ∧ es.length < 4 ∧ tSrc ≤ tDst)) :
    (ssExt onExit pl ctx c.mcs).calls 25 7
      (mkV4GprSpec 7 5 0
        (fun xs =>
          ⌜xs = [c.slot, entry.msgPtr, entry.msgLen, entry.fieldPtr, entry.fieldLen]⌝ ∗
          ptsToU64 c.slot .full boxPtr ∗ ProstDecodeErrorInnerOwn E.Block boxPtr kb cap es ∗
          E.ErrHeap tSrc errPIn errSIn)
        (fun _ _ =>
          ptsToU64 c.slot .full boxPtr ∗
          ProstDecodeErrorInnerOwn E.Block boxPtr kb 4 (es ++ [entry]) ∗
          E.ErrHeap tDst (if cap = 0 then errPIn - E.errPushP else errPIn)
            (if cap = 0 then errSIn - E.errPushS else errSIn))) := by
  have hok := u_err_push_ok E tSrc tDst c.slot boxPtr kb cap es entry errPIn errSIn
  have hstk : (uErrPushSpec E tSrc tDst c.slot boxPtr kb cap es entry errPIn errSIn).stackNeed ≤ c.mcs := by
    dsimp only [uErrPushSpec, SSCtx.mcs]
    exact (E.ssSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.2.2.2.1
  refine ssExt_of_abiCallOk (by decide) (by decide) rfl hstk (fun rb => ?_) (fun _ _ => ?_) hok
  · dsimp only [uErrPushSpec, aapcs64GprVals]
    refine pure_sepConj_elim_left fun hxs => ?_
    injection hxs with hx0 h1; injection h1 with hx1 h2; injection h2 with hx2 h3
    injection h3 with hx3 h4; injection h4 with hx4 _
    refine pure_sepConj_intro_left ⟨hx0, hx1, hx2, hx3, hx4, htDst, hcase⟩ Entails.rfl
  · dsimp only [uErrPushSpec]; exact Entails.rfl

private theorem ss_b104_err_gen (c : SSCtx E) (sdErr : ProtoSessionData) (boxPtr : BitVec 64)
    (kb : List (BitVec 8)) (cap tSrc errPIn errSIn : Nat)
    (es : List ProstStackEntry) (entry : ProstStackEntry) (Rslot : SepProp)
    (hres : c.res = none) (hno : ProstKindNonOwning kb) (hes : es.length ≤ 2)
    (hRslot : (ptsToU64 c.slot .full boxPtr ∗ Rslot) ⊢ |==> ptsToUninit c.slot 152)
    (hcase : (cap = 0 ∧ es = [] ∧ tSrc < 2 ∧ c.physOut + E.errPushP ≤ errPIn ∧ c.slotsOut + E.errPushS ≤ errSIn) ∨
             (cap = 4 ∧ tSrc ≤ 2 ∧ c.physOut ≤ errPIn ∧ c.slotsOut ≤ errSIn)) :
    (ptsToU64 c.slot .full boxPtr ∗ Rslot ∗
      SessionStructureOwn E.Block c.selfPtr .full sdErr ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ ProstDecodeErrorInnerOwn E.Block boxPtr kb cap es ∗
      E.ErrHeap tSrc errPIn errSIn) ⊢
      c.wp 104 [.int .w64 c.slot, .int .w64 entry.msgPtr, .int .w64 entry.msgLen,
                .int .w64 entry.fieldPtr, .int .w64 entry.fieldLen] := by
  have hcase' : (cap = 0 ∧ es = [] ∧ tSrc < 2 ∧ E.errPushP ≤ errPIn ∧ E.errPushS ≤ errSIn) ∨
      (cap = 4 ∧ es.length < 4 ∧ tSrc ≤ 2) := by
    rcases hcase with ⟨rfl, rfl, ht, hp, hs⟩ | ⟨rfl, ht, _, _⟩
    · exact Or.inl ⟨rfl, rfl, ht, by omega, by omega⟩
    · exact Or.inr ⟨rfl, by omega, ht⟩
  prog_enter
  refine wpProgOps_call_ext_gpr0
    (xs := [c.slot, entry.msgPtr, entry.msgLen, entry.fieldPtr, entry.fieldLen])
    (F := Rslot ∗ SessionStructureOwn E.Block c.selfPtr .full sdErr ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs)
    rfl (ss_ext_err_push c tSrc 2 boxPtr kb cap es entry errPIn errSIn (by decide) hcase') rfl rfl ?_ ?_
  · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
    sep_perm
  · prog_steps_block
    refine ss_b105_err_bupd c sdErr boxPtr hres ?_
    have hle : ProstDecodeErrorInnerOwn E.Block boxPtr kb 4 (es ++ [entry]) ⊢
        ProstDecodeErrLeOwn E.Block 3 boxPtr := by
      refine Entails.trans ?_ (sepExists_intro _ kb)
      refine Entails.trans ?_ (sepExists_intro _ 4)
      refine Entails.trans ?_ (sepExists_intro _ (es ++ [entry]))
      refine pure_sepConj_intro_left ⟨hno, by simp; omega, ?_, ?_⟩ Entails.rfl
      · intro h; simp at h
      · intro _; decide
    have hem : E.ErrHeap 2 (if cap = 0 then errPIn - E.errPushP else errPIn)
        (if cap = 0 then errSIn - E.errPushS else errSIn) ⊢
        E.ErrHeap 2 c.physOut c.slotsOut := by
      rcases hcase with ⟨rfl, _, _, hp, hs⟩ | ⟨rfl, _, hp, hs⟩
      · simp only [↓reduceIte]; exact E.ErrHeap_mono (Nat.le_refl _) (by omega) (by omega)
      · simp only [show (4 : Nat) ≠ 0 by decide, ↓reduceIte]; exact E.ErrHeap_mono (Nat.le_refl _) hp hs
    refine Entails.trans ?_ (AtomSep.bupd_frame_r _ _)
    refine Entails.trans ?_ (sepConj_mono_left _ hRslot)
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hle))))))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hem))))))
    sep_perm

private theorem ss_b104_err (c : SSCtx E) (sdErr : ProtoSessionData) (boxPtr : BitVec 64)
    (kb : List (BitVec 8)) (cap tSrc errPIn errSIn : Nat)
    (es : List ProstStackEntry) (entry : ProstStackEntry)
    (hres : c.res = none) (hno : ProstKindNonOwning kb) (hes : es.length ≤ 2)
    (hcase : (cap = 0 ∧ es = [] ∧ tSrc < 2 ∧ c.physOut + E.errPushP ≤ errPIn ∧ c.slotsOut + E.errPushS ≤ errSIn) ∨
             (cap = 4 ∧ tSrc ≤ 2 ∧ c.physOut ≤ errPIn ∧ c.slotsOut ≤ errSIn)) :
    (ptsToU64 c.slot .full boxPtr ∗ ptsToUninit (c.slot + 8#64) 144 ∗
      SessionStructureOwn E.Block c.selfPtr .full sdErr ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ ProstDecodeErrorInnerOwn E.Block boxPtr kb cap es ∗
      E.ErrHeap tSrc errPIn errSIn) ⊢
      c.wp 104 [.int .w64 c.slot, .int .w64 entry.msgPtr, .int .w64 entry.msgLen,
                .int .w64 entry.fieldPtr, .int .w64 entry.fieldLen] :=
  ss_b104_err_gen c sdErr boxPtr kb cap tSrc errPIn errSIn es entry
    (ptsToUninit (c.slot + 8#64) 144) hres hno hes (by
      refine Entails.trans (sepConj_mono_left _ (ptsTo_forget_u64 c.slot boxPtr)) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)
      rw [← uninit152_split_8_144 c.slot]; exact Entails.rfl) hcase

private theorem ss_b71_err (c : SSCtx E) (sdErr : ProtoSessionData) (boxPtr : BitVec 64)
    (kb : List (BitVec 8)) (cap tSrc errPIn errSIn : Nat) (es : List ProstStackEntry)
    (hres : c.res = none) (hno : ProstKindNonOwning kb) (hes : es.length ≤ 2)
    (hcase : (cap = 0 ∧ es = [] ∧ tSrc < 2 ∧ c.physOut + E.errPushP ≤ errPIn ∧ c.slotsOut + E.errPushS ≤ errSIn) ∨
             (cap = 4 ∧ tSrc ≤ 2 ∧ c.physOut ≤ errPIn ∧ c.slotsOut ≤ errSIn)) :
    (ptsToUninit c.slot 152 ∗ SessionStructureOwn E.Block c.selfPtr .full sdErr ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ ProstDecodeErrorInnerOwn E.Block boxPtr kb cap es ∗
      E.ErrHeap tSrc errPIn errSIn) ⊢
      c.wp 71 [.int .w64 boxPtr] := by
  rw [uninit152_split_8_144 c.slot]
  prog_steps_block
  prog_steps_block
  exact Entails.trans (by sep_perm)
    (ss_b104_err c sdErr boxPtr kb cap tSrc errPIn errSIn es
      ⟨ssSymAddr pl 2, 16#64, ssSymAddr pl 22, 21#64⟩ hres hno hes hcase)

private theorem ss_b102_err (c : SSCtx E) (sdErr : ProtoSessionData) (boxPtr : BitVec 64)
    (kb : List (BitVec 8)) (cap tSrc errPIn errSIn : Nat) (es : List ProstStackEntry)
    (hres : c.res = none) (hno : ProstKindNonOwning kb) (hes : es.length ≤ 2)
    (hcase : (cap = 0 ∧ es = [] ∧ tSrc < 2 ∧ c.physOut + E.errPushP ≤ errPIn ∧ c.slotsOut + E.errPushS ≤ errSIn) ∨
             (cap = 4 ∧ tSrc ≤ 2 ∧ c.physOut ≤ errPIn ∧ c.slotsOut ≤ errSIn)) :
    (ptsToUninit c.slot 152 ∗ SessionStructureOwn E.Block c.selfPtr .full sdErr ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ ProstDecodeErrorInnerOwn E.Block boxPtr kb cap es ∗
      E.ErrHeap tSrc errPIn errSIn) ⊢
      c.wp 102 [.int .w64 boxPtr] := by
  rw [uninit152_split_8_144 c.slot]
  prog_steps_block
  prog_steps_block
  exact Entails.trans (by sep_perm)
    (ss_b104_err c sdErr boxPtr kb cap tSrc errPIn errSIn es
      ⟨ssSymAddr pl 2, 16#64, ssSymAddr pl 24, 15#64⟩ hres hno hes hcase)

private theorem ss_ext_err_from (c : SSCtx E) (kindPtr : BitVec 64) (kb : List (BitVec 8))
    (pa sa : Nat) (hkb : kb.length = 48) (hkva : kindPtr.toNat + 48 ≤ 2 ^ 64) (hno : ProstKindNonOwning kb)
    (hp : c.physOut + E.errP ≤ pa) (hs : c.slotsOut + E.errS ≤ sa) :
    (ssExt onExit pl ctx c.mcs).calls 19 5
      (mkV4GprSpec 5 1 1
        (fun xs => ⌜xs = [kindPtr]⌝ ∗ ptsTo kindPtr .full kb ∗ E.Heap pa sa)
        (fun _ rs =>
          ⌜rs.length = 1⌝ ∗ ptsTo kindPtr .full kb ∗
          ProstDecodeErrorInnerOwn E.Block (rs.headD 0#64) kb 0 [] ∗
          E.ErrHeap 0 (pa - E.err72P) (sa - E.err72S))) := by
  have hok := u_err_from_ok E 0 kindPtr kb pa sa
  have hstk : (uErrFromSpec E 0 kindPtr kb pa sa).stackNeed ≤ c.mcs := by
    dsimp only [uErrFromSpec, SSCtx.mcs]
    exact (E.ssSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.2.2.1
  refine ssExt_of_abiCallOk (by decide) (by decide) rfl hstk (fun rb => ?_) (fun _ rb' => ?_) hok
  · dsimp only [uErrFromSpec, aapcs64GprVals]
    refine pure_sepConj_elim_left fun hxs => ?_
    injection hxs with hx0 _
    refine pure_sepConj_intro_left ⟨hx0, hkva, hkb, hno, by decide,
      by have := E.err_sum_eq; omega, by have := E.err_sum_eq; omega⟩ Entails.rfl
  · dsimp only [uErrFromSpec, aapcs64GprVals, List.headD]
    exact pure_sepConj_elim_left fun _ => pure_sepConj_intro_left rfl Entails.rfl

private theorem ss_kb48_forget_tail (p boxPtr : BitVec 64) (kb : List (BitVec 8)) (hkb : kb.length = 48) :
    (ptsToU64 p .full boxPtr ∗ ptsTo (p + 8#64) .full (kb.drop 8) ∗ ptsToUninit (p + 48#64) 104) ⊢
      |==> ptsToUninit p 152 := by
  have h0 := ptsTo_forget_u64 p boxPtr
  have h1 := ptsTo_forget_bytes (p + 8#64) (kb.drop 8) 40 (by simp [hkb])
  refine Entails.trans (sepConj_mono_left _ h0) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h1)) ?_
  refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_frame_r _ _)) ?_
  refine Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono ?_)
  have h48 := AtomSep.ptsToUninit_add (addr := p) (m := 8) (n := 40) (by decide)
  rw [uninit152_split_48_104 p, h48]; sep_perm

private theorem ss_b70_err (c : SSCtx E) (sdErr : ProtoSessionData) (pfx : List (BitVec 8))
    (rem : Nat) (pa sa : Nat) (hres : c.res = none) (hlen : pfx.length + rem = 48)
    (hno : ∀ pad : List (BitVec 8), pad.length = rem → ProstKindNonOwning (pfx ++ pad))
    (hp : c.physOut + E.errP ≤ pa) (hs : c.slotsOut + E.errS ≤ sa) :
    (ptsTo c.slot .full pfx ∗ ptsToUninit (c.slot + BitVec.ofNat 64 pfx.length) rem ∗
      ptsToUninit (c.slot + 48#64) 104 ∗ SessionStructureOwn E.Block c.selfPtr .full sdErr ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa) ⊢
      c.wp 70 [] := by
  have hkva : c.slot.toNat + 48 ≤ 2 ^ 64 := by
    have := c.hslot; omega
  prog_enter
  prog_steps
  prog_materialize (c.slot + BitVec.ofNat 64 pfx.length)
  intro pad hpad
  have hkb_len : (pfx ++ pad).length = 48 := by simp [hpad, hlen]
  have hjoin : (ptsTo c.slot .full pfx ∗ ptsTo (c.slot + BitVec.ofNat 64 pfx.length) .full pad) =
      ptsTo c.slot .full (pfx ++ pad) := (ptsTo_append (by omega)).symm
  refine wpProgOps_call_ext_gpr1 (xs := [c.slot])
    (F := ptsToUninit (c.slot + 48#64) 104 ∗ SessionStructureOwn E.Block c.selfPtr .full sdErr ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs)
    rfl (ss_ext_err_from c c.slot (pfx ++ pad) pa sa hkb_len hkva (hno pad hpad) hp hs) rfl rfl ?_ ?_
  · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
    rw [← hjoin]; sep_perm
  · intro boxPtr
    rw [AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun _ => ?_
    have hspl : ptsTo c.slot .full (pfx ++ pad) =
        ptsToU64 c.slot .full (Arm64.word64OfBytesLE (pfx ++ pad) 0) ∗
        ptsTo (c.slot + 8#64) .full ((pfx ++ pad).drop 8) := by
      have h := ptsTo_append (addr := c.slot) (dq := .full)
        (bs1 := (pfx ++ pad).take 8) (bs2 := (pfx ++ pad).drop 8) (by simp [hkb_len])
      rw [List.take_append_drop, show ((pfx ++ pad).take 8).length = 8 from by simp [hkb_len]] at h
      have hle : (pfx ++ pad).take 8 = Arm64.leBytes64 (Arm64.word64OfBytesLE (pfx ++ pad) 0) :=
        (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := pfx ++ pad) (off := 0) (by omega)).symm
      rw [hle] at h; exact h
    rw [hspl]
    prog_steps_block
    prog_steps_block
    prog_steps_block
    exact Entails.trans (by sep_perm)
      (ss_b104_err_gen c sdErr boxPtr (pfx ++ pad) 0 0 (pa - E.err72P) (sa - E.err72S) []
        ⟨ssSymAddr pl 2, 16#64, ssSymAddr pl 22, 21#64⟩
        (ptsTo (c.slot + 8#64) .full ((pfx ++ pad).drop 8) ∗ ptsToUninit (c.slot + 48#64) 104)
        hres (hno pad hpad) (by decide) (ss_kb48_forget_tail c.slot boxPtr (pfx ++ pad) hkb_len)
        (Or.inl ⟨rfl, rfl, by decide, by have := E.err_sum_eq; omega, by have := E.err_sum_eq; omega⟩))

private theorem ss_b101_err (c : SSCtx E) (sdErr : ProtoSessionData) (pfx : List (BitVec 8))
    (rem : Nat) (pa sa : Nat) (hres : c.res = none) (hlen : pfx.length + rem = 48)
    (hno : ∀ pad : List (BitVec 8), pad.length = rem → ProstKindNonOwning (pfx ++ pad))
    (hp : c.physOut + E.errP ≤ pa) (hs : c.slotsOut + E.errS ≤ sa) :
    (ptsTo c.slot .full pfx ∗ ptsToUninit (c.slot + BitVec.ofNat 64 pfx.length) rem ∗
      ptsToUninit (c.slot + 48#64) 104 ∗ SessionStructureOwn E.Block c.selfPtr .full sdErr ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa) ⊢
      c.wp 101 [] := by
  have hkva : c.slot.toNat + 48 ≤ 2 ^ 64 := by
    have := c.hslot; omega
  prog_enter
  prog_steps
  prog_materialize (c.slot + BitVec.ofNat 64 pfx.length)
  intro pad hpad
  have hkb_len : (pfx ++ pad).length = 48 := by simp [hpad, hlen]
  have hjoin : (ptsTo c.slot .full pfx ∗ ptsTo (c.slot + BitVec.ofNat 64 pfx.length) .full pad) =
      ptsTo c.slot .full (pfx ++ pad) := (ptsTo_append (by omega)).symm
  refine wpProgOps_call_ext_gpr1 (xs := [c.slot])
    (F := ptsToUninit (c.slot + 48#64) 104 ∗ SessionStructureOwn E.Block c.selfPtr .full sdErr ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs)
    rfl (ss_ext_err_from c c.slot (pfx ++ pad) pa sa hkb_len hkva (hno pad hpad) hp hs) rfl rfl ?_ ?_
  · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
    rw [← hjoin]; sep_perm
  · intro boxPtr
    rw [AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun _ => ?_
    have hspl : ptsTo c.slot .full (pfx ++ pad) =
        ptsToU64 c.slot .full (Arm64.word64OfBytesLE (pfx ++ pad) 0) ∗
        ptsTo (c.slot + 8#64) .full ((pfx ++ pad).drop 8) := by
      have h := ptsTo_append (addr := c.slot) (dq := .full)
        (bs1 := (pfx ++ pad).take 8) (bs2 := (pfx ++ pad).drop 8) (by simp [hkb_len])
      rw [List.take_append_drop, show ((pfx ++ pad).take 8).length = 8 from by simp [hkb_len]] at h
      have hle : (pfx ++ pad).take 8 = Arm64.leBytes64 (Arm64.word64OfBytesLE (pfx ++ pad) 0) :=
        (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := pfx ++ pad) (off := 0) (by omega)).symm
      rw [hle] at h; exact h
    rw [hspl]
    prog_steps_block
    prog_steps_block
    prog_steps_block
    exact Entails.trans (by sep_perm)
      (ss_b104_err_gen c sdErr boxPtr (pfx ++ pad) 0 0 (pa - E.err72P) (sa - E.err72S) []
        ⟨ssSymAddr pl 2, 16#64, ssSymAddr pl 24, 15#64⟩
        (ptsTo (c.slot + 8#64) .full ((pfx ++ pad).drop 8) ∗ ptsToUninit (c.slot + 48#64) 104)
        hres (hno pad hpad) (by decide) (ss_kb48_forget_tail c.slot boxPtr (pfx ++ pad) hkb_len)
        (Or.inl ⟨rfl, rfl, by decide, by have := E.err_sum_eq; omega, by have := E.err_sum_eq; omega⟩))

private theorem ss_b69_err (c : SSCtx E) (sdErr : ProtoSessionData) (tagVal : BitVec 64)
    (pa sa : Nat) (hres : c.res = none)
    (hno : ∀ pad40 : List (BitVec 8), pad40.length = 40 → ProstKindNonOwning (leBytes64 tagVal ++ pad40))
    (hp : c.physOut + E.errP ≤ pa) (hs : c.slotsOut + E.errS ≤ sa) :
    (ptsToUninit c.slot 152 ∗ SessionStructureOwn E.Block c.selfPtr .full sdErr ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa) ⊢
      c.wp 69 [.int .w64 tagVal] := by
  rw [uninit152_split_48_104 c.slot, show ptsToUninit c.slot 48 =
    ptsToUninit c.slot 8 ∗ ptsToUninit (c.slot + 8#64) 40 from
      AtomSep.ptsToUninit_add (addr := c.slot) (m := 8) (n := 40) (by decide)]
  prog_steps_block
  have h8 : (leBytes64 tagVal).length = 8 := by simp [leBytes64]
  refine Entails.trans ?_
    (ss_b70_err c sdErr (leBytes64 tagVal) 40 pa sa hres (by omega) hno hp hs)
  rw [h8]; sep_perm

private theorem ss_b100_err (c : SSCtx E) (sdErr : ProtoSessionData) (tagVal : BitVec 64)
    (pa sa : Nat) (hres : c.res = none)
    (hno : ∀ pad40 : List (BitVec 8), pad40.length = 40 → ProstKindNonOwning (leBytes64 tagVal ++ pad40))
    (hp : c.physOut + E.errP ≤ pa) (hs : c.slotsOut + E.errS ≤ sa) :
    (ptsToUninit c.slot 152 ∗ SessionStructureOwn E.Block c.selfPtr .full sdErr ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa) ⊢
      c.wp 100 [.int .w64 tagVal] := by
  rw [uninit152_split_48_104 c.slot, show ptsToUninit c.slot 48 =
    ptsToUninit c.slot 8 ∗ ptsToUninit (c.slot + 8#64) 40 from
      AtomSep.ptsToUninit_add (addr := c.slot) (m := 8) (n := 40) (by decide)]
  prog_steps_block
  have h8 : (leBytes64 tagVal).length = 8 := by simp [leBytes64]
  refine Entails.trans ?_
    (ss_b101_err c sdErr (leBytes64 tagVal) 40 pa sa hres (by omega) hno hp hs)
  rw [h8]; sep_perm

private theorem ss_b48_err (c : SSCtx E) (sdErr : ProtoSessionData) (x2 : BitVec 64)
    (pa sa : Nat) (hres : c.res = none)
    (hp : c.physOut + E.errP ≤ pa) (hs : c.slotsOut + E.errS ≤ sa) :
    (ptsToUninit c.slot 152 ∗ SessionStructureOwn E.Block c.selfPtr .full sdErr ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa) ⊢
      c.wp 48 [.int .w64 x2] := by
  rw [uninit152_split_48_104 c.slot, uninit48_split_8_2_38 c.slot]
  prog_steps_block
  let pfx := leBytes64 0x8000000000000006#64 ++
    leBytes16 (bvInsertBits 8 8 (BitVec.zeroExtend 16 (BitVec.truncate 8 x2)) 2#16)
  have hpfx_len : pfx.length = 10 := by dsimp only [pfx]; simp [leBytes64, leBytes16]
  have h10 : (ptsTo c.slot .full (leBytes64 0x8000000000000006#64) ∗
      ptsTo (c.slot + 8#64) .full (leBytes16 (bvInsertBits 8 8 (BitVec.zeroExtend 16 (BitVec.truncate 8 x2)) 2#16))) =
      ptsTo c.slot .full pfx := (ptsTo_append (by simp [leBytes64, leBytes16])).symm
  refine Entails.trans ?_ (ss_b70_err c sdErr pfx 38 pa sa hres (by omega)
    (fun pad38 h38 => by
      dsimp only [pfx]; rw [List.append_assoc]
      exact LibsignalBinary.Proofs.Protocol.SessionMerge1.prostKindNonOwning_of_word _
        (by simp [leBytes16, h38]) (k := 6) (by decide) (by decide))
    hp hs)
  rw [← h10, hpfx_len]; sep_perm

private theorem ss_b51_err (c : SSCtx E) (sdErr : ProtoSessionData) (x2 : BitVec 64)
    (pa sa : Nat) (hres : c.res = none)
    (hp : c.physOut + E.errP ≤ pa) (hs : c.slotsOut + E.errS ≤ sa) :
    (ptsToUninit c.slot 152 ∗ SessionStructureOwn E.Block c.selfPtr .full sdErr ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa) ⊢
      c.wp 51 [.int .w64 x2] := by
  rw [uninit152_split_48_104 c.slot, uninit48_split_8_2_38 c.slot]
  prog_steps_block
  let pfx := leBytes64 0x8000000000000006#64 ++
    leBytes16 (bvInsertBits 8 8 (BitVec.zeroExtend 16 (BitVec.truncate 8 x2)) 2#16)
  have hpfx_len : pfx.length = 10 := by dsimp only [pfx]; simp [leBytes64, leBytes16]
  have h10 : (ptsTo c.slot .full (leBytes64 0x8000000000000006#64) ∗
      ptsTo (c.slot + 8#64) .full (leBytes16 (bvInsertBits 8 8 (BitVec.zeroExtend 16 (BitVec.truncate 8 x2)) 2#16))) =
      ptsTo c.slot .full pfx := (ptsTo_append (by simp [leBytes64, leBytes16])).symm
  refine Entails.trans ?_ (ss_b101_err c sdErr pfx 38 pa sa hres (by omega)
    (fun pad38 h38 => by
      dsimp only [pfx]; rw [List.append_assoc]
      exact LibsignalBinary.Proofs.Protocol.SessionMerge1.prostKindNonOwning_of_word _
        (by simp [leBytes16, h38]) (k := 6) (by decide) (by decide))
    hp hs)
  rw [← h10, hpfx_len]; sep_perm

/-! ### Shared `ProstDecodeErrLeOwn 2` Wrappers & External Call Wrappers -/

open AtomSep (ptsToU32)
open CryptoVerification.LibsignalProtoCodec (decodeVarint mergeBytes)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  uSubInt32MergeSpec uSubUint64MergeSpec uSubBytesMergeSpec uSubSkipFieldSpec
  uSubDecodeVarintSliceSpec uSubDecodeVarintSlowSpec uGrow104FreshSpec uGrow104GrowSpec
  uChainMergeSpec uAllocStack ChainCapMode ProtoChainModeOwn exactVecCap)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  VecProtoMessageKeyOwn ProtoMessageKeyData ProtoChainOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (SliceRefOwn)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec dropGlueVecMkSpec)
open LibsignalBinary.Proofs.Protocol.AllocGrow (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (prostDecodeErrLe_of_err0 prostDecodeErrLe_peek_nz)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (
  mergeInt32 mergeUint64 mergeChain skipUnknownAt)
open LibsignalBinary.Proofs.Protocol.SessionMerge3 (chain_merge_unified_ok)
open LibsignalBinary.Proofs.Protocol.SessionMerge4a (add_off_bound)

private theorem pack_session_structure (Block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (sd : ProtoSessionData) (h344 : p.toNat + 344 ≤ 2 ^ 64) :
    (RustVecU8Own Block p .full sd.localIdentityPublic ∗
      RustVecU8Own Block (p + 0x18#64) .full sd.remoteIdentityPublic ∗
      RustVecU8Own Block (p + 0x30#64) .full sd.rootKey ∗
      VecProtoChainOwn Block (p + 0x48#64) .full sd.receiverChains ∗
      RustVecU8Own Block (p + 0x60#64) .full sd.aliceBaseKey ∗
      RustVecU8Own Block (p + 0x78#64) .full sd.pqRatchetState ∗
      OptProtoChainOwn Block (p + 0x90#64) .full sd.senderChain ∗
      OptPendingPreKeyOwn Block (p + 0xf8#64) .full sd.pendingPreKey ∗
      OptPendingKyberOwn Block (p + 0x128#64) .full sd.pendingKyberPreKey ∗
      ptsToU32 (p + 0x148#64) .full sd.sessionVersion ∗
      ptsToU32 (p + 0x14c#64) .full sd.previousCounter ∗
      ptsToU32 (p + 0x150#64) .full sd.remoteRegistrationId ∗
      ptsToU32 (p + 0x154#64) .full sd.localRegistrationId) ⊢
      SessionStructureOwn Block p .full sd :=
  pure_sepConj_intro_left h344 Entails.rfl

private theorem sepExists_sep_elim {α : Type _} {P : α → SepProp} {Q R : SepProp}
    (h : ∀ x, (P x ∗ Q) ⊢ R) : ((∃ₛ x, P x) ∗ Q) ⊢ R :=
  Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left P Q)) (AtomSep.sepExists_elim h)

private theorem ss_b104_err_le2 (c : SSCtx E) (sdErr : ProtoSessionData) (boxPtr : BitVec 64)
    (tSrc errPIn errSIn : Nat) (entry : ProstStackEntry) (hres : c.res = none) (ht : tSrc < 2)
    (hp : c.physOut + E.errPushP ≤ errPIn) (hs : c.slotsOut + E.errPushS ≤ errSIn) :
    (ptsToU64 c.slot .full boxPtr ∗ ptsToUninit (c.slot + 8#64) 144 ∗
      SessionStructureOwn E.Block c.selfPtr .full sdErr ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ ProstDecodeErrLeOwn E.Block 2 boxPtr ∗
      E.ErrHeap tSrc errPIn errSIn) ⊢
      c.wp 104 [.int .w64 c.slot, .int .w64 entry.msgPtr, .int .w64 entry.msgLen,
                .int .w64 entry.fieldPtr, .int .w64 entry.fieldLen] := by
  dsimp only [ProstDecodeErrLeOwn]
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ kb, ∃ₛ cap, ∃ₛ es,
      ⌜ProstKindNonOwning kb ∧ es.length ≤ 2 ∧ (es = [] → cap = 0) ∧ (es ≠ [] → cap = 4)⌝ ∗
      ProstDecodeErrorInnerOwn E.Block boxPtr kb cap es) ∗
    (ptsToU64 c.slot .full boxPtr ∗ ptsToUninit (c.slot + 8#64) 144 ∗
      SessionStructureOwn E.Block c.selfPtr .full sdErr ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.ErrHeap tSrc errPIn errSIn)) ?_
  refine sepExists_sep_elim fun kb => sepExists_sep_elim fun cap => sepExists_sep_elim fun es => ?_
  rw [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hno, hes, h0, h4⟩ => ?_
  by_cases hem : es = []
  · exact Entails.trans (by sep_perm)
      (ss_b104_err c sdErr boxPtr kb cap tSrc errPIn errSIn es entry hres hno hes
        (Or.inl ⟨h0 hem, hem, ht, hp, hs⟩))
  · exact Entails.trans (by sep_perm)
      (ss_b104_err c sdErr boxPtr kb cap tSrc errPIn errSIn es entry hres hno hes
        (Or.inr ⟨h4 hem, by omega, by omega, by omega⟩))

private theorem ss_b71_err_le2 (c : SSCtx E) (sdErr : ProtoSessionData) (boxPtr : BitVec 64)
    (tSrc errPIn errSIn : Nat) (hres : c.res = none) (ht : tSrc < 2)
    (hp : c.physOut + E.errPushP ≤ errPIn) (hs : c.slotsOut + E.errPushS ≤ errSIn) :
    (ptsToUninit c.slot 152 ∗ SessionStructureOwn E.Block c.selfPtr .full sdErr ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ ProstDecodeErrLeOwn E.Block 2 boxPtr ∗
      E.ErrHeap tSrc errPIn errSIn) ⊢
      c.wp 71 [.int .w64 boxPtr] := by
  rw [uninit152_split_8_144 c.slot]
  prog_steps_block
  prog_steps_block
  exact Entails.trans (by sep_perm)
    (ss_b104_err_le2 c sdErr boxPtr tSrc errPIn errSIn
      ⟨ssSymAddr pl 2, 16#64, ssSymAddr pl 22, 21#64⟩ hres ht hp hs)

private theorem ss_b102_err_le2 (c : SSCtx E) (sdErr : ProtoSessionData) (boxPtr : BitVec 64)
    (tSrc errPIn errSIn : Nat) (hres : c.res = none) (ht : tSrc < 2)
    (hp : c.physOut + E.errPushP ≤ errPIn) (hs : c.slotsOut + E.errPushS ≤ errSIn) :
    (ptsToUninit c.slot 152 ∗ SessionStructureOwn E.Block c.selfPtr .full sdErr ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ ProstDecodeErrLeOwn E.Block 2 boxPtr ∗
      E.ErrHeap tSrc errPIn errSIn) ⊢
      c.wp 102 [.int .w64 boxPtr] := by
  rw [uninit152_split_8_144 c.slot]
  prog_steps_block
  prog_steps_block
  exact Entails.trans (by sep_perm)
    (ss_b104_err_le2 c sdErr boxPtr tSrc errPIn errSIn
      ⟨ssSymAddr pl 2, 16#64, ssSymAddr pl 24, 15#64⟩ hres ht hp hs)

private theorem ss_ext_int32_merge (c : SSCtx E) (wt : WireType) (x2 valPtr : BitVec 64)
    (oldVal : BitVec 32) (cur : List (BitVec 8)) (pa sa : Nat)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat) (hva : valPtr.toNat + 4 ≤ 2 ^ 64)
    (hcl : cur.length ≤ c.bs.length) (hcd : cur = c.bs.drop (c.bs.length - cur.length))
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hpa : E.errP ≤ pa) (hsa : E.errS ≤ sa) :
    let curPtr := c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur.length)
    (ssExt onExit pl ctx c.mcs).calls 1 1
      (mkV4GprSpec 1 3 1
        (fun xs => ⌜xs = [BitVec.zeroExtend 64 (x2.truncate 32), valPtr, c.bufPtrPtr]⌝ ∗
          ptsToU32 valPtr .full oldVal ∗ ProstBufCursorOwn c.bufPtrPtr c.slicePtr curPtr cur ∗
          ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa)
        (fun _ rs => ⌜rs.length = 1⌝ ∗
          match mergeInt32 wt cur with
          | some (val, cur') =>
            ⌜rs.headD 0#64 = 0#64 ∧ cur'.length ≤ c.bs.length ∧ cur' = c.bs.drop (c.bs.length - cur'.length)⌝ ∗
            ptsToU32 valPtr .full val ∗
            ProstBufCursorOwn c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur'.length)) cur' ∗
            ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa
          | none =>
            ptsToU32 valPtr .full oldVal ∗ ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
            ptsTo c.dataPtr c.dq c.bs ∗ ProstDecodeErr0Own E.Block (rs.headD 0#64) ∗
            E.ErrHeap 0 (pa - E.err72P) (sa - E.err72S))) := by
  have hok := E.sub_int32_merge_ok wt valPtr c.bufPtrPtr c.slicePtr c.dataPtr c.dq oldVal c.bs cur pa sa
  have hstk : (uSubInt32MergeSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.errP E.errS E.err72P E.err72S
      wt valPtr c.bufPtrPtr c.slicePtr c.dataPtr c.dq oldVal c.bs cur pa sa).stackNeed ≤ c.mcs := by
    dsimp only [uSubInt32MergeSpec, SSCtx.mcs]
    exact (E.ssSubStack_bounds c.depth c.hd2).2.2.2.2.1
  refine ssExt_of_abiCallOk (by decide) (by decide) rfl hstk (fun rb => ?_) (fun _ rb' => ?_) hok
  · dsimp only [uSubInt32MergeSpec, aapcs64GprVals]
    refine pure_sepConj_elim_left fun hxs => ?_
    injection hxs with hx0 hxs; injection hxs with hx1 hxs; injection hxs with hx2' _
    refine pure_sepConj_intro_left ⟨?_, hx1, hx2', hva, hcl, hcd, hbs_cap, hbnd, hpa, hsa⟩ Entails.rfl
    rw [hx0]; exact bv_zext32_trunc8 x2 hx2
  · dsimp only [uSubInt32MergeSpec, aapcs64GprVals, List.headD]
    exact pure_sepConj_intro_left rfl Entails.rfl

private theorem ss_ext_uint64_merge (c : SSCtx E) (wt : WireType) (x2 valPtr : BitVec 64)
    (oldVal : BitVec 64) (cur : List (BitVec 8)) (pa sa : Nat)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat) (hva : valPtr.toNat + 8 ≤ 2 ^ 64)
    (hcl : cur.length ≤ c.bs.length) (hcd : cur = c.bs.drop (c.bs.length - cur.length))
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hpa : E.errP ≤ pa) (hsa : E.errS ≤ sa) :
    let curPtr := c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur.length)
    (ssExt onExit pl ctx c.mcs).calls 27 1
      (mkV4GprSpec 1 3 1
        (fun xs => ⌜xs = [BitVec.zeroExtend 64 (x2.truncate 32), valPtr, c.bufPtrPtr]⌝ ∗
          ptsToU64 valPtr .full oldVal ∗ ProstBufCursorOwn c.bufPtrPtr c.slicePtr curPtr cur ∗
          ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa)
        (fun _ rs => ⌜rs.length = 1⌝ ∗
          match mergeUint64 wt cur with
          | some (val, cur') =>
            ⌜rs.headD 0#64 = 0#64 ∧ cur'.length ≤ c.bs.length ∧ cur' = c.bs.drop (c.bs.length - cur'.length)⌝ ∗
            ptsToU64 valPtr .full val ∗
            ProstBufCursorOwn c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur'.length)) cur' ∗
            ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa
          | none =>
            ptsToU64 valPtr .full oldVal ∗ ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
            ptsTo c.dataPtr c.dq c.bs ∗ ProstDecodeErr0Own E.Block (rs.headD 0#64) ∗
            E.ErrHeap 0 (pa - E.err72P) (sa - E.err72S))) := by
  have hok := E.sub_uint64_merge_ok wt valPtr c.bufPtrPtr c.slicePtr c.dataPtr c.dq oldVal c.bs cur pa sa
  have hstk : (uSubUint64MergeSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.errP E.errS E.err72P E.err72S
      wt valPtr c.bufPtrPtr c.slicePtr c.dataPtr c.dq oldVal c.bs cur pa sa).stackNeed ≤ c.mcs := by
    dsimp only [uSubUint64MergeSpec, SSCtx.mcs]
    exact (E.ssSubStack_bounds c.depth c.hd2).2.2.2.2.1
  refine ssExt_of_abiCallOk (by decide) (by decide) rfl hstk (fun rb => ?_) (fun _ rb' => ?_) hok
  · dsimp only [uSubUint64MergeSpec, aapcs64GprVals]
    refine pure_sepConj_elim_left fun hxs => ?_
    injection hxs with hx0 hxs; injection hxs with hx1 hxs; injection hxs with hx2' _
    refine pure_sepConj_intro_left ⟨?_, hx1, hx2', hva, hcl, hcd, hbs_cap, hbnd, hpa, hsa⟩ Entails.rfl
    rw [hx0]; exact bv_zext32_trunc8 x2 hx2
  · dsimp only [uSubUint64MergeSpec, aapcs64GprVals, List.headD]
    exact pure_sepConj_intro_left rfl Entails.rfl

private theorem ss_ext_bytes_merge (c : SSCtx E) (wt : WireType) (x2 vecPtr : BitVec 64)
    (oldBs cur : List (BitVec 8)) (pa sa : Nat)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hcl : cur.length ≤ c.bs.length) (hcd : cur = c.bs.drop (c.bs.length - cur.length))
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hpa : E.bytesP wt cur ≤ pa) (hsa : E.bytesS wt cur ≤ sa) :
    let curPtr := c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur.length)
    (ssExt onExit pl ctx c.mcs).calls 4 1
      (mkV4GprSpec 1 3 1
        (fun xs => ⌜xs = [BitVec.zeroExtend 64 (x2.truncate 32), vecPtr, c.bufPtrPtr]⌝ ∗
          RustVecU8Own E.Block vecPtr .full oldBs ∗ ProstBufCursorOwn c.bufPtrPtr c.slicePtr curPtr cur ∗
          ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa)
        (fun _ rs => ⌜rs.length = 1⌝ ∗
          match mergeBytes wt cur with
          | some (valBs, cur') =>
            ⌜rs.headD 0#64 = 0#64 ∧ cur'.length ≤ c.bs.length ∧ cur' = c.bs.drop (c.bs.length - cur'.length)⌝ ∗
            RustVecU8Own E.Block vecPtr .full valBs ∗
            ProstBufCursorOwn c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur'.length)) cur' ∗
            ptsTo c.dataPtr c.dq c.bs ∗ E.Heap (pa - E.bytesP wt cur) (sa - E.bytesS wt cur)
          | none =>
            RustVecU8Own E.Block vecPtr .full oldBs ∗ ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
            ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗ ProstDecodeErr0Own E.Block (rs.headD 0#64) ∗
            E.ErrHeap 0 (pa - E.bytesP wt cur + E.errPushP) (sa - E.bytesS wt cur + E.errPushS))) := by
  have hok := E.sub_bytes_merge_ok wt vecPtr c.bufPtrPtr c.slicePtr c.dataPtr c.dq oldBs c.bs cur pa sa
  have hstk : (uSubBytesMergeSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.reallocStackNeed E.freeStackNeed
      E.errPushP E.errPushS E.bytesP E.bytesS wt vecPtr c.bufPtrPtr c.slicePtr c.dataPtr c.dq oldBs c.bs cur pa sa).stackNeed ≤ c.mcs := by
    dsimp only [uSubBytesMergeSpec, SSCtx.mcs]
    exact (E.ssSubStack_bounds c.depth c.hd2).2.2.2.2.2.1
  refine ssExt_of_abiCallOk (by decide) (by decide) rfl hstk (fun rb => ?_) (fun _ rb' => ?_) hok
  · dsimp only [uSubBytesMergeSpec, aapcs64GprVals]
    refine pure_sepConj_elim_left fun hxs => ?_
    injection hxs with hx0 hxs; injection hxs with hx1 hxs; injection hxs with hx2' _
    refine pure_sepConj_intro_left ⟨?_, hx1, hx2', hcl, hcd, hbs_cap, hbnd, hpa, hsa⟩ Entails.rfl
    rw [hx0]; exact bv_zext32_trunc8 x2 hx2
  · dsimp only [uSubBytesMergeSpec, aapcs64GprVals, List.headD]
    exact pure_sepConj_intro_left rfl Entails.rfl

private theorem ss_ext_chain_merge (c : SSCtx E) (mode : ChainCapMode) (wt : WireType)
    (x0Arg chainPtr x3Arg : BitVec 64) (ch : ProtoChainData) (pa sa : Nat)
    (hpl : ProtocolPlacementCore pl) (hchain : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hx0 : x0Arg.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hx3 : x3Arg.truncate 32 = BitVec.ofNat 32 c.depth)
    (hd32 : c.depth < 2 ^ 32) (hbs_cap : c.bs.length ≤ E.lenCap)
    (hch_len : ch.messageKeys.length + c.bs.length ≤ E.lenCap)
    (hpa : E.chainMergeP mode c.depth wt ch c.bs ≤ pa)
    (hsa : E.chainMergeS mode c.depth wt ch c.bs ≤ sa) :
    (ssExt onExit pl ctx c.mcs).calls 9 2
      (mkV4GprSpec 2 4 1
        (fun xs => ⌜xs = [x0Arg, chainPtr, c.bufPtrPtr, x3Arg]⌝ ∗
          ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
          ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
          ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa)
        (fun _ rs => ⌜rs.length = 1⌝ ∗
          match mergeChain c.depth wt ch c.bs with
          | some (ch', bs') =>
            ⌜rs.headD 0#64 = 0#64⌝ ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch' ∗
            ProstBufCursorOwn c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - bs'.length)) bs' ∗
            ptsTo c.dataPtr c.dq c.bs ∗
            E.Heap ((pa - E.chainMergeP mode c.depth wt ch c.bs) + E.errPushP)
              ((sa - E.chainMergeS mode c.depth wt ch c.bs) + E.errPushS)
          | none =>
            ∃ₛ chErr : ProtoChainData, ProtoChainOwn E.Block chainPtr .full chErr ∗
              ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
              ProstDecodeErrLeOwn E.Block 2 (rs.headD 0#64) ∗
              E.ErrHeap 1 ((pa - E.chainMergeP mode c.depth wt ch c.bs) + E.errPushP)
                ((sa - E.chainMergeS mode c.depth wt ch c.bs) + E.errPushS))) := by
  have hok := chain_merge_unified_ok E mode wt c.depth chainPtr c.bufPtrPtr c.slicePtr c.dataPtr c.dq ch c.bs pa sa
    hpl hchain hrt
  have hstk : (uChainMergeSpec E mode wt c.depth chainPtr c.bufPtrPtr c.slicePtr c.dataPtr c.dq ch c.bs pa sa).stackNeed ≤ c.mcs := by
    dsimp only [uChainMergeSpec, SSCtx.mcs]
    exact (E.ssSubStack_bounds c.depth c.hd2).1
  refine ssExt_of_abiCallOk (by decide) (by decide) rfl hstk (fun rb => ?_) (fun _ rb' => ?_) hok
  · dsimp only [uChainMergeSpec, aapcs64GprVals]
    refine pure_sepConj_elim_left fun hxs => ?_
    injection hxs with h0 hxs; injection hxs with h1 hxs; injection hxs with h2 hxs; injection hxs with h3 _
    refine pure_sepConj_intro_left ⟨?_, h1, h2, ?_, c.hd2, hd32, hbs_cap, hch_len, hpa, hsa⟩ Entails.rfl
    · rw [h0]; exact hx0
    · rw [h3]; exact hx3
  · dsimp only [uChainMergeSpec, aapcs64GprVals, List.headD]
    exact pure_sepConj_intro_left rfl Entails.rfl

private theorem ss_ext_skip_field (c : SSCtx E) (wt : WireType) (tag : Nat) (x0Arg x1Arg x3Arg : BitVec 64)
    (cur : List (BitVec 8)) (pa sa : Nat)
    (hx0 : x0Arg.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hx1 : x1Arg.truncate 32 = BitVec.ofNat 32 tag)
    (hx3 : x3Arg.truncate 32 = BitVec.ofNat 32 (c.depth - 1))
    (htag : tag < 2 ^ 29) (hd32 : c.depth < 2 ^ 32)
    (hcl : cur.length ≤ c.bs.length) (hcd : cur = c.bs.drop (c.bs.length - cur.length))
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hpa : E.errP ≤ pa) (hsa : E.errS ≤ sa) :
    let curPtr := c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur.length)
    (ssExt onExit pl ctx c.mcs).calls 12 2
      (mkV4GprSpec 2 4 1
        (fun xs => ⌜xs = [x0Arg, x1Arg, c.bufPtrPtr, x3Arg]⌝ ∗
          ProstBufCursorOwn c.bufPtrPtr c.slicePtr curPtr cur ∗
          ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa)
        (fun _ rs => ⌜rs.length = 1⌝ ∗
          match skipUnknownAt (c.depth - 1) tag wt cur with
          | some cur' =>
            ⌜rs.headD 0#64 = 0#64 ∧ cur'.length ≤ c.bs.length ∧ cur' = c.bs.drop (c.bs.length - cur'.length)⌝ ∗
            ProstBufCursorOwn c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur'.length)) cur' ∗
            ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa
          | none =>
            ⌜rs.headD 0#64 ≠ 0#64⌝ ∗ ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
            ptsTo c.dataPtr c.dq c.bs ∗ ProstDecodeErr0Own E.Block (rs.headD 0#64) ∗
            E.ErrHeap 0 (pa - E.err72P) (sa - E.err72S))) := by
  have hok := E.sub_skip_field_ok wt tag (c.depth - 1) c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs cur pa sa
  have hstk : (uSubSkipFieldSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.errP E.errS E.err72P E.err72S
      wt tag (c.depth - 1) c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs cur pa sa).stackNeed ≤ c.mcs := by
    dsimp only [uSubSkipFieldSpec, SSCtx.mcs]
    exact (E.ssSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.1
  refine ssExt_of_abiCallOk (by decide) (by decide) rfl hstk (fun rb => ?_) (fun _ rb' => ?_) hok
  · dsimp only [uSubSkipFieldSpec, aapcs64GprVals]
    refine pure_sepConj_elim_left fun hxs => ?_
    injection hxs with h0 hxs; injection hxs with h1 hxs; injection hxs with h2 hxs; injection hxs with h3 _
    refine pure_sepConj_intro_left ⟨?_, ?_, h2, ?_, htag, by omega, hcl, hcd, hbs_cap, hbnd, hpa, hsa⟩ Entails.rfl
    · rw [h0]; exact hx0
    · rw [h1]; exact hx1
    · rw [h3]; exact hx3
  · dsimp only [uSubSkipFieldSpec, aapcs64GprVals, List.headD]
    exact pure_sepConj_intro_left rfl Entails.rfl

private theorem ss_ext_dealloc (c : SSCtx E) (t : Nat) (ht : t ≤ 2) (ptr : BitVec 64)
    (req errP errS : Nat) (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hp0 : ptr ≠ 0#64) :
    (ssExt onExit pl ctx c.mcs).calls 15 3
      (mkV4GprSpec 3 3 0
        (fun xs => ⌜xs = [ptr, BitVec.ofNat 64 req, 1#64]⌝ ∗
          ptsToUninit ptr req ∗ E.Block ptr req ∗ E.ErrHeap t errP errS)
        (fun _ _ => E.ErrHeap t errP errS)) := by
  have hok := u_dealloc_err_ok E t ht ptr req errP errS hpl hrt
  have hstk : (freeBlockNoRefundSpec (E.ErrHeap t) E.Block ptr req errP errS E.freeStackNeed).stackNeed ≤ c.mcs := by
    dsimp only [freeBlockNoRefundSpec, SSCtx.mcs]
    exact (E.ssSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.2.2.2.2.1
  refine ssExt_of_abiCallOk (by decide) (by decide) rfl hstk (fun rb => ?_) (fun _ _ => ?_) hok
  · dsimp only [freeBlockNoRefundSpec, aapcs64GprVals]
    refine pure_sepConj_elim_left fun hxs => ?_
    injection hxs with h0 hxs; injection hxs with _ hxs; injection hxs with _ _
    exact pure_sepConj_intro_left ⟨h0, hp0⟩ Entails.rfl
  · dsimp only [freeBlockNoRefundSpec]
    exact Entails.rfl

private theorem ss_ext_drop_vec_mk (c : SSCtx E) (t : Nat) (ht : t ≤ 2) (hdrPtr : BitVec 64)
    (mks : List ProtoMessageKeyData) (errP errS : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    (ssExt onExit pl ctx c.mcs).calls 16 4
      (mkV4GprSpec 4 1 0
        (fun xs => ⌜xs = [hdrPtr]⌝ ∗
          VecProtoMessageKeyOwn E.Block hdrPtr .full mks ∗ E.ErrHeap t errP errS)
        (fun _ _ => ptsToUninit hdrPtr 24 ∗ E.ErrHeap t errP errS)) := by
  have hok := u_drop_vec_mk_err_ok E t ht hdrPtr mks errP errS hpl halloc hrt
  have hstk : (dropGlueVecMkSpec (E.ErrHeap t) E.Block hdrPtr mks errP errS E.freeStackNeed).stackNeed ≤ c.mcs := by
    dsimp only [dropGlueVecMkSpec, SSCtx.mcs]
    have h1 := (E.ssSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.2.2.2.2.1
    have h2 := E.chainSubStack_bounds c.depth c.hd2
    unfold ProtoMergeEnv.ssSubStack ProtoMergeEnv.chainSubStack ProtoMergeEnv.allocStack uAllocStack at *
    omega
  refine ssExt_of_abiCallOk (by decide) (by decide) rfl hstk (fun rb => ?_) (fun _ _ => ?_) hok
  · dsimp only [dropGlueVecMkSpec, aapcs64GprVals]
    refine pure_sepConj_elim_left fun hxs => ?_
    injection hxs with h0 _
    exact pure_sepConj_intro_left h0 Entails.rfl
  · dsimp only [dropGlueVecMkSpec]
    exact Entails.rfl

private theorem ss_ext_varint_slice (c : SSCtx E) (cur : List (BitVec 8)) (pa sa : Nat)
    (hcond : ∃ hne : cur ≠ [], 11 ≤ cur.length ∨ (cur.getLast hne).getLsbD 7 = false)
    (hcl : cur.length ≤ c.bs.length) (hcd : cur = c.bs.drop (c.bs.length - cur.length))
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hpa : E.errP ≤ pa) (hsa : E.errS ≤ sa) :
    let curPtr := c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur.length)
    (ssExt onExit pl ctx c.mcs).calls 21 3
      (mkV4GprSpec 3 3 0
        (fun xs => ⌜xs = [c.slot, curPtr, BitVec.ofNat 64 cur.length]⌝ ∗
          ptsToUninit c.slot 24 ∗ ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa)
        (fun _ _ =>
          match decodeVarint cur with
          | some (val, cur') =>
            ptsToU64 c.slot .full 0#64 ∗ ptsToU64 (c.slot + 8#64) .full val ∗
            ptsToU64 (c.slot + 16#64) .full (BitVec.ofNat 64 (cur.length - cur'.length)) ∗
            ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa
          | none =>
            ∃ₛ boxPtr : BitVec 64, ∃ₛ pad8 : List (BitVec 8),
              ⌜pad8.length = 8 ∧ boxPtr ≠ 0#64⌝ ∗ ptsToU64 c.slot .full 1#64 ∗
              ptsToU64 (c.slot + 8#64) .full boxPtr ∗ ptsTo (c.slot + 16#64) .full pad8 ∗
              ProstDecodeErr0Own E.Block boxPtr ∗ ptsTo c.dataPtr c.dq c.bs ∗
              E.ErrHeap 0 (pa - E.err72P) (sa - E.err72S))) := by
  have hok := E.sub_decode_varint_slice_ok c.slot c.dataPtr c.dq c.bs cur pa sa
  have hstk : (uSubDecodeVarintSliceSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.errP E.errS E.err72P E.err72S
      c.slot c.dataPtr c.dq c.bs cur pa sa).stackNeed ≤ c.mcs := by
    dsimp only [uSubDecodeVarintSliceSpec, SSCtx.mcs]
    exact (E.ssSubStack_bounds c.depth c.hd2).2.2.1
  have hsva : c.slot.toNat + 24 ≤ 2 ^ 64 := by
    have := c.hslot; omega
  refine ssExt_of_abiCallOk (by decide) (by decide) rfl hstk (fun rb => ?_) (fun _ _ => ?_) hok
  · dsimp only [uSubDecodeVarintSliceSpec, aapcs64GprVals]
    refine pure_sepConj_elim_left fun hxs => ?_
    injection hxs with h0 hxs; injection hxs with h1 hxs; injection hxs with h2 _
    exact pure_sepConj_intro_left ⟨h0, h1, h2, hcond, hcl, hcd, hbs_cap, hsva, hbnd, hpa, hsa⟩ Entails.rfl
  · dsimp only [uSubDecodeVarintSliceSpec]
    exact Entails.rfl

private theorem ss_ext_varint_slow (c : SSCtx E) (cur : List (BitVec 8)) (pa sa : Nat)
    (hcl : cur.length ≤ c.bs.length) (hcd : cur = c.bs.drop (c.bs.length - cur.length))
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hpa : E.errP ≤ pa) (hsa : E.errS ≤ sa) :
    let curPtr := c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur.length)
    (ssExt onExit pl ctx c.mcs).calls 23 6
      (mkV4GprSpec 6 1 2
        (fun xs => ⌜xs = [c.bufPtrPtr]⌝ ∗
          ProstBufCursorOwn c.bufPtrPtr c.slicePtr curPtr cur ∗
          ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa)
        (fun _ rs => ⌜rs.length = 2⌝ ∗
          match decodeVarint cur with
          | some (val, cur') =>
            ⌜rs[0]! = 0#64 ∧ rs[1]! = val ∧ cur'.length ≤ c.bs.length ∧ cur' = c.bs.drop (c.bs.length - cur'.length)⌝ ∗
            ProstBufCursorOwn c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur'.length)) cur' ∗
            ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa
          | none =>
            ⌜rs[0]! = 1#64 ∧ rs[1]! ≠ 0#64⌝ ∗ ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
            SliceRefOwn c.slicePtr (curPtr + BitVec.ofNat 64 (min 10 cur.length)) (cur.length - min 10 cur.length) ∗
            ptsTo c.dataPtr c.dq c.bs ∗ ProstDecodeErr0Own E.Block rs[1]! ∗
            E.ErrHeap 0 (pa - E.err72P) (sa - E.err72S))) := by
  have hok := E.sub_decode_varint_slow_ok c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs cur pa sa
  have hstk : (uSubDecodeVarintSlowSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.errP E.errS E.err72P E.err72S
      c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs cur pa sa).stackNeed ≤ c.mcs := by
    dsimp only [uSubDecodeVarintSlowSpec, SSCtx.mcs]
    exact (E.ssSubStack_bounds c.depth c.hd2).2.2.2.1
  refine ssExt_of_abiCallOk (by decide) (by decide) rfl hstk (fun rb => ?_) (fun _ rb' => ?_) hok
  · dsimp only [uSubDecodeVarintSlowSpec, aapcs64GprVals]
    refine pure_sepConj_elim_left fun hxs => ?_
    injection hxs with h0 _
    exact pure_sepConj_intro_left ⟨h0, hcl, hcd, hbs_cap, hbnd, hpa, hsa⟩ Entails.rfl
  · dsimp only [uSubDecodeVarintSlowSpec, aapcs64GprVals]
    exact pure_sepConj_intro_left rfl Entails.rfl

private theorem ss_ext_grow_fresh (c : SSCtx E) (mode : ChainCapMode) (vecPtr oldPtr : BitVec 64)
    (pa sa : Nat) (hva : vecPtr.toNat + 16 ≤ 2 ^ 64)
    (hpa : E.grow104P mode 0 ≤ pa) (hsa : E.grow104S mode 0 ≤ sa) :
    (ssExt onExit pl ctx c.mcs).calls 28 4
      (mkV4GprSpec 4 1 0
        (fun xs => ⌜xs = [vecPtr]⌝ ∗
          ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗ E.Heap pa sa)
        (fun _ _ =>
          ∃ₛ newPtr : BitVec 64,
            ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + 416 ≤ Arm64.USER_VA_LIMIT ∧ newPtr.toNat + 416 ≤ 2 ^ 64⌝ ∗
            ptsToU64 vecPtr .full 4#64 ∗ ptsToU64 (vecPtr + 8#64) .full newPtr ∗
            ptsToUninit newPtr 416 ∗ E.Block newPtr 416 ∗
            E.Heap (pa - E.grow104P mode 0) (sa - E.grow104S mode 0))) := by
  have hok := E.grow_104_fresh_ok mode vecPtr oldPtr pa sa
  have hstk : (uGrow104FreshSpec E.Heap E.Block E.mallocStackNeed (E.grow104P mode 0) (E.grow104S mode 0)
      vecPtr oldPtr pa sa).stackNeed ≤ c.mcs := by
    dsimp only [uGrow104FreshSpec, SSCtx.mcs]
    exact (E.ssSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.1
  refine ssExt_of_abiCallOk (by decide) (by decide) rfl hstk (fun rb => ?_) (fun _ _ => ?_) hok
  · dsimp only [uGrow104FreshSpec, aapcs64GprVals]
    refine pure_sepConj_elim_left fun hxs => ?_
    injection hxs with h0 _
    exact pure_sepConj_intro_left ⟨h0, hva, hpa, hsa⟩ Entails.rfl
  · dsimp only [uGrow104FreshSpec]; exact Entails.rfl

private theorem ss_ext_grow_grow (c : SSCtx E) (mode : ChainCapMode) (vecPtr oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (oldCap pa sa : Nat)
    (hva : vecPtr.toNat + 16 ≤ 2 ^ 64) (hc1 : 1 ≤ oldCap) (hclt : oldCap < E.lenCap)
    (hfr : mode = .fresh → oldCap = exactVecCap oldCap) (hop : oldPtr ≠ 0#64)
    (hbl : bs.length ≤ 104 * oldCap) (hpa : E.grow104P mode oldCap ≤ pa) (hsa : E.grow104S mode oldCap ≤ sa) :
    (ssExt onExit pl ctx c.mcs).calls 28 4
      (mkV4GprSpec 4 1 0
        (fun xs => ⌜xs = [vecPtr]⌝ ∗
          ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
          ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (104 * oldCap - bs.length) ∗
          E.Block oldPtr (104 * oldCap) ∗ E.Heap pa sa)
        (fun _ _ =>
          let newCap := rawVecGrowOneCap oldCap; let newReq := 104 * newCap
          ∃ₛ newPtr : BitVec 64,
            ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newReq ≤ Arm64.USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
            ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (vecPtr + 8#64) .full newPtr ∗
            ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
            E.Block newPtr newReq ∗ E.Heap (pa - E.grow104P mode oldCap) (sa - E.grow104S mode oldCap))) := by
  have hok := E.grow_104_grow_ok mode vecPtr oldPtr bs oldCap pa sa
  have hstk : (uGrow104GrowSpec E.Heap E.Block E.reallocStackNeed E.lenCap mode (E.grow104P mode oldCap)
      (E.grow104S mode oldCap) vecPtr oldPtr bs oldCap pa sa).stackNeed ≤ c.mcs := by
    dsimp only [uGrow104GrowSpec, SSCtx.mcs]
    exact (E.ssSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.2.1
  refine ssExt_of_abiCallOk (by decide) (by decide) rfl hstk (fun rb => ?_) (fun _ _ => ?_) hok
  · dsimp only [uGrow104GrowSpec, aapcs64GprVals]
    refine pure_sepConj_elim_left fun hxs => ?_
    injection hxs with h0 _
    exact pure_sepConj_intro_left ⟨h0, hva, hc1, hclt, hfr, hop, hbl, hpa, hsa⟩ Entails.rfl
  · dsimp only [uGrow104GrowSpec]; exact Entails.rfl

/-! ### Shared V5 Bupd & Simple `int32` / `bytes` Arms (Tags 1, 2, 3, 4, 5, 10, 11, 13, 15) -/

private theorem ss_wp_elim_bupd (c : SSCtx E) (blkId : BlockId) (args : List Val)
    (hAbs : blockAbsorbsBupd ssL2NoJump26 16 blkId true = true := by decide) :
    (|==> c.wp blkId args) ⊢ c.wp blkId args :=
  wpBlockTerm_bupd_of_absorbs (A := arm64V4Arch)
    (fun _ _ => (AtomSep.IPM.instElimBupdBupdAtomSep _).elim_bupd) hAbs

private theorem rustVecU8Own_elim {block : BitVec 64 → Nat → SepProp} {p : BitVec 64}
    {bs : List (BitVec 8)} {Q R : SepProp}
    (h : ∀ cap bufPtr, p.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full bufPtr ∗
       ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
       (if cap = 0 then AtomSep.emp else ptsTo bufPtr .full bs ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap) ∗ Q) ⊢ R) :
    (RustVecU8Own block p .full bs ∗ Q) ⊢ R := by
  rw [rustVecU8Own_unfold]
  refine sepExists_sep_elim fun cap => sepExists_sep_elim fun bufPtr => ?_
  rw [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨h24, hle, hc63, hne, hbd⟩ => ?_
  simp only [↓reduceIte]
  exact Entails.trans (by sep_perm) (h cap bufPtr h24 hle hc63 hne hbd)

private theorem vecProtoChainOwn_elim {block : BitVec 64 → Nat → SepProp} {p : BitVec 64}
    {rcs : List ProtoChainData} {Q R : SepProp}
    (h : ∀ cap bp, p.toNat + 24 ≤ 2 ^ 64 → rcs.length ≤ cap → cap < 2 ^ 63 → 104 * cap < 2 ^ 63 →
      bp ≠ 0#64 → bp.toNat % 8 = 0 → bp.toNat + 104 * cap ≤ 2 ^ 64 →
      (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full bp ∗
       ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 rcs.length) ∗
       (if cap = 0 then AtomSep.emp else
         LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainSliceOwn block bp .full rcs ∗
         ptsToUninit (bp + BitVec.ofNat 64 (104 * rcs.length)) (104 * (cap - rcs.length)) ∗
         block bp (104 * cap)) ∗ Q) ⊢ R) :
    (VecProtoChainOwn block p .full rcs ∗ Q) ⊢ R := by
  dsimp only [VecProtoChainOwn]
  refine sepExists_sep_elim fun cap => sepExists_sep_elim fun bp => ?_
  rw [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨h24, hle, hc63, h104, hne, hal, hbd⟩ => ?_
  simp only [↓reduceIte]
  exact Entails.trans (by sep_perm) (h cap bp h24 hle hc63 h104 hne hal hbd)

private theorem bv_page_add_off (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0xfff#64) = a := by bv_solve

set_option hygiene false in
local macro "ss_int32_arm_body" tagN:num fldAddr:term:max fldVal:term:max fldUpd:term:max
    frameTerm:term:max fldSym:num fldLen:num : tactic => `(tactic| (
  have ⟨hep, hes⟩ := E.err_sum_eq
  have hfp : E.ssFieldP c.depth sd $tagN wt c.bs = E.errP := rfl
  have hfs : E.ssFieldS c.depth sd $tagN wt c.bs = E.errS := rfl
  rw [hfp] at hpa hpout; rw [hfs] at hsa hsout
  dsimp only [SessionStructureOwn]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜c.selfPtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun h344 => ?_)
  prog_enter; prog_steps
  refine wpProgOps_call_ext_gpr1
    (xs := [BitVec.zeroExtend 64 (x2.truncate 32), $fldAddr, c.bufPtrPtr])
    (F := $frameTerm)
    rfl (ss_ext_int32_merge c wt x2 $fldAddr $fldVal c.bs pa sa
      hx2 (add_off_bound h344 (by decide)) (Nat.le_refl _) (by simp) hbs_cap hbnd hpa hsa) rfl rfl ?_ ?_
  · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
    simp only [Nat.sub_self, BitVec.add_zero]; sep_perm
  · intro r0; rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
    rcases hm : mergeInt32 wt c.bs with _ | ⟨v', bs'⟩
    · simp only [List.headD]
      refine Entails.trans (sepConj_mono_left _
          (Entails.trans (by sep_perm : _ ⊢ ProstDecodeErr0Own E.Block r0 ∗ _)
            (sepConj_mono_left _ (err0_peek_nz E.Block r0)))) ?_
      rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun hnz => ?_
      prog_steps_block; prog_branch_false
      rw [uninit152_split_8_144 c.slot]
      prog_steps_block; prog_steps_block
      refine Entails.trans ?_ (ss_b104_err_le2 c sd r0 0 (pa - E.err72P) (sa - E.err72S)
        ⟨ssSymAddr pl 2, 16#64, ssSymAddr pl $fldSym, BitVec.ofNat 64 $fldLen⟩
        (by rw [hres]; dsimp only [mergeSessionStructureField]; rw [hm]; rfl)
        (by decide) (by omega) (by omega))
      sep_rw [prostDecodeErrLe_of_err0 E.Block 2 r0]
      sep_rw [pack_session_structure E.Block c.selfPtr sd h344]; sep_perm
    · simp only [List.headD]
      rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hr0, _, _⟩ => ?_
      subst hr0; prog_steps_block
      refine Entails.trans ?_ (ss_b105_ok c ($fldUpd v') bs'
        (by rw [hres]; dsimp only [mergeSessionStructureField]; rw [hm]; rfl))
      sep_rw [E.Heap_mono (pa := pa) (sa := sa) (pa' := c.physOut) (sa' := c.slotsOut) (by omega) (by omega)]
      sep_rw [pack_session_structure E.Block c.selfPtr ($fldUpd v') h344]; sep_perm))

set_option hygiene false in
local macro "ss_bytes_arm_body" tagN:num fldAddr:term:max fldVal:term:max fldUpd:term:max
    frameTerm:term:max fldSym:num fldLen:num errHops:tactic : tactic => `(tactic| (
  have hfp : E.ssFieldP c.depth sd $tagN wt c.bs = E.bytesP wt c.bs := rfl
  have hfs : E.ssFieldS c.depth sd $tagN wt c.bs = E.bytesS wt c.bs := rfl
  rw [hfp] at hpa hpout; rw [hfs] at hsa hsout
  dsimp only [SessionStructureOwn]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜c.selfPtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun h344 => ?_)
  prog_enter; prog_steps
  refine wpProgOps_call_ext_gpr1
    (xs := [BitVec.zeroExtend 64 (x2.truncate 32), $fldAddr, c.bufPtrPtr])
    (F := $frameTerm)
    rfl (ss_ext_bytes_merge c wt x2 $fldAddr $fldVal c.bs pa sa
      hx2 (Nat.le_refl _) (by simp) hbs_cap hbnd hpa hsa) rfl rfl ?_ ?_
  · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
    simp only [Nat.sub_self, BitVec.add_zero]; sep_perm
  · intro r0; rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
    rcases hm : mergeBytes wt c.bs with _ | ⟨v', bs'⟩
    · simp only [List.headD]
      refine Entails.trans (sepConj_mono_left _
          (Entails.trans (by sep_perm : _ ⊢ ProstDecodeErr0Own E.Block r0 ∗ _)
            (sepConj_mono_left _ (err0_peek_nz E.Block r0)))) ?_
      rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun hnz => ?_
      prog_steps_block; prog_branch_false
      rw [uninit152_split_8_144 c.slot]
      $errHops:tactic
      refine Entails.trans ?_ (ss_b104_err_le2 c sd r0 0
        (pa - E.bytesP wt c.bs + E.errPushP) (sa - E.bytesS wt c.bs + E.errPushS)
        ⟨ssSymAddr pl 2, 16#64, ssSymAddr pl $fldSym, BitVec.ofNat 64 $fldLen⟩
        (by rw [hres]; dsimp only [mergeSessionStructureField]; rw [hm]; rfl)
        (by decide) (by omega) (by omega))
      sep_rw [prostDecodeErrLe_of_err0 E.Block 2 r0]
      sep_rw [pack_session_structure E.Block c.selfPtr sd h344]; sep_perm
    · simp only [List.headD]
      rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hr0, _, _⟩ => ?_
      subst hr0; prog_steps_block
      refine Entails.trans ?_ (ss_b105_ok c ($fldUpd v') bs'
        (by rw [hres]; dsimp only [mergeSessionStructureField]; rw [hm]; rfl))
      sep_rw [E.Heap_mono (pa := pa - E.bytesP wt c.bs) (sa := sa - E.bytesS wt c.bs)
        (pa' := c.physOut) (sa' := c.slotsOut) (by omega) (by omega)]
      sep_rw [pack_session_structure E.Block c.selfPtr ($fldUpd v') h344]; sep_perm))

private theorem ss_arm_tag1_b2 (c : SSCtx E) (wt : WireType) (x2 : BitVec 64)
    (sd : ProtoSessionData) (pa sa : Nat)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hres : c.res = mergeSessionStructureField c.depth sd 1 wt c.bs)
    (hpa : E.ssFieldP c.depth sd 1 wt c.bs ≤ pa) (hsa : E.ssFieldS c.depth sd 1 wt c.bs ≤ sa)
    (hpout : c.physOut ≤ pa - E.ssFieldP c.depth sd 1 wt c.bs)
    (hsout : c.slotsOut ≤ sa - E.ssFieldS c.depth sd 1 wt c.bs) :
    (ptsToUninit c.slot 152 ∗ SessionStructureOwn E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa) ⊢
      c.wp 2 [.int .w64 c.selfPtr, .int .w64 x2, .int .w64 c.bufPtrPtr] := by
  ss_int32_arm_body 1 (c.selfPtr + 0x148#64) sd.sessionVersion (fun v' => { sd with sessionVersion := v' })
    (ptsToUninit c.slot 152 ∗ RustVecU8Own E.Block c.selfPtr .full sd.localIdentityPublic ∗
      RustVecU8Own E.Block (c.selfPtr + 0x18#64) .full sd.remoteIdentityPublic ∗
      RustVecU8Own E.Block (c.selfPtr + 0x30#64) .full sd.rootKey ∗
      VecProtoChainOwn E.Block (c.selfPtr + 0x48#64) .full sd.receiverChains ∗
      RustVecU8Own E.Block (c.selfPtr + 0x60#64) .full sd.aliceBaseKey ∗
      RustVecU8Own E.Block (c.selfPtr + 0x78#64) .full sd.pqRatchetState ∗
      OptProtoChainOwn E.Block (c.selfPtr + 0x90#64) .full sd.senderChain ∗
      OptPendingPreKeyOwn E.Block (c.selfPtr + 0xf8#64) .full sd.pendingPreKey ∗
      OptPendingKyberOwn E.Block (c.selfPtr + 0x128#64) .full sd.pendingKyberPreKey ∗
      ptsToU32 (c.selfPtr + 0x14c#64) .full sd.previousCounter ∗
      ptsToU32 (c.selfPtr + 0x150#64) .full sd.remoteRegistrationId ∗
      ptsToU32 (c.selfPtr + 0x154#64) .full sd.localRegistrationId) 3 15

private theorem ss_arm_tag5_b6 (c : SSCtx E) (wt : WireType) (x2 : BitVec 64)
    (sd : ProtoSessionData) (pa sa : Nat)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hres : c.res = mergeSessionStructureField c.depth sd 5 wt c.bs)
    (hpa : E.ssFieldP c.depth sd 5 wt c.bs ≤ pa) (hsa : E.ssFieldS c.depth sd 5 wt c.bs ≤ sa)
    (hpout : c.physOut ≤ pa - E.ssFieldP c.depth sd 5 wt c.bs)
    (hsout : c.slotsOut ≤ sa - E.ssFieldS c.depth sd 5 wt c.bs) :
    (ptsToUninit c.slot 152 ∗ SessionStructureOwn E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa) ⊢
      c.wp 6 [.int .w64 c.selfPtr, .int .w64 x2, .int .w64 c.bufPtrPtr] := by
  ss_int32_arm_body 5 (c.selfPtr + 0x14c#64) sd.previousCounter (fun v' => { sd with previousCounter := v' })
    (ptsToUninit c.slot 152 ∗ RustVecU8Own E.Block c.selfPtr .full sd.localIdentityPublic ∗
      RustVecU8Own E.Block (c.selfPtr + 0x18#64) .full sd.remoteIdentityPublic ∗
      RustVecU8Own E.Block (c.selfPtr + 0x30#64) .full sd.rootKey ∗
      VecProtoChainOwn E.Block (c.selfPtr + 0x48#64) .full sd.receiverChains ∗
      RustVecU8Own E.Block (c.selfPtr + 0x60#64) .full sd.aliceBaseKey ∗
      RustVecU8Own E.Block (c.selfPtr + 0x78#64) .full sd.pqRatchetState ∗
      OptProtoChainOwn E.Block (c.selfPtr + 0x90#64) .full sd.senderChain ∗
      OptPendingPreKeyOwn E.Block (c.selfPtr + 0xf8#64) .full sd.pendingPreKey ∗
      OptPendingKyberOwn E.Block (c.selfPtr + 0x128#64) .full sd.pendingKyberPreKey ∗
      ptsToU32 (c.selfPtr + 0x148#64) .full sd.sessionVersion ∗
      ptsToU32 (c.selfPtr + 0x150#64) .full sd.remoteRegistrationId ∗
      ptsToU32 (c.selfPtr + 0x154#64) .full sd.localRegistrationId) 6 16

private theorem ss_arm_tag10_b45 (c : SSCtx E) (wt : WireType) (x2 : BitVec 64)
    (sd : ProtoSessionData) (pa sa : Nat)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hres : c.res = mergeSessionStructureField c.depth sd 10 wt c.bs)
    (hpa : E.ssFieldP c.depth sd 10 wt c.bs ≤ pa) (hsa : E.ssFieldS c.depth sd 10 wt c.bs ≤ sa)
    (hpout : c.physOut ≤ pa - E.ssFieldP c.depth sd 10 wt c.bs)
    (hsout : c.slotsOut ≤ sa - E.ssFieldS c.depth sd 10 wt c.bs) :
    (ptsToUninit c.slot 152 ∗ SessionStructureOwn E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa) ⊢
      c.wp 45 [.int .w64 c.selfPtr, .int .w64 x2, .int .w64 c.bufPtrPtr] := by
  ss_int32_arm_body 10 (c.selfPtr + 0x150#64) sd.remoteRegistrationId (fun v' => { sd with remoteRegistrationId := v' })
    (ptsToUninit c.slot 152 ∗ RustVecU8Own E.Block c.selfPtr .full sd.localIdentityPublic ∗
      RustVecU8Own E.Block (c.selfPtr + 0x18#64) .full sd.remoteIdentityPublic ∗
      RustVecU8Own E.Block (c.selfPtr + 0x30#64) .full sd.rootKey ∗
      VecProtoChainOwn E.Block (c.selfPtr + 0x48#64) .full sd.receiverChains ∗
      RustVecU8Own E.Block (c.selfPtr + 0x60#64) .full sd.aliceBaseKey ∗
      RustVecU8Own E.Block (c.selfPtr + 0x78#64) .full sd.pqRatchetState ∗
      OptProtoChainOwn E.Block (c.selfPtr + 0x90#64) .full sd.senderChain ∗
      OptPendingPreKeyOwn E.Block (c.selfPtr + 0xf8#64) .full sd.pendingPreKey ∗
      OptPendingKyberOwn E.Block (c.selfPtr + 0x128#64) .full sd.pendingKyberPreKey ∗
      ptsToU32 (c.selfPtr + 0x148#64) .full sd.sessionVersion ∗
      ptsToU32 (c.selfPtr + 0x14c#64) .full sd.previousCounter ∗
      ptsToU32 (c.selfPtr + 0x154#64) .full sd.localRegistrationId) 18 22

private theorem ss_arm_tag11_b43 (c : SSCtx E) (wt : WireType) (x2 : BitVec 64)
    (sd : ProtoSessionData) (pa sa : Nat)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hres : c.res = mergeSessionStructureField c.depth sd 11 wt c.bs)
    (hpa : E.ssFieldP c.depth sd 11 wt c.bs ≤ pa) (hsa : E.ssFieldS c.depth sd 11 wt c.bs ≤ sa)
    (hpout : c.physOut ≤ pa - E.ssFieldP c.depth sd 11 wt c.bs)
    (hsout : c.slotsOut ≤ sa - E.ssFieldS c.depth sd 11 wt c.bs) :
    (ptsToUninit c.slot 152 ∗ SessionStructureOwn E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa) ⊢
      c.wp 43 [.int .w64 c.selfPtr, .int .w64 x2, .int .w64 c.bufPtrPtr] := by
  ss_int32_arm_body 11 (c.selfPtr + 0x154#64) sd.localRegistrationId (fun v' => { sd with localRegistrationId := v' })
    (ptsToUninit c.slot 152 ∗ RustVecU8Own E.Block c.selfPtr .full sd.localIdentityPublic ∗
      RustVecU8Own E.Block (c.selfPtr + 0x18#64) .full sd.remoteIdentityPublic ∗
      RustVecU8Own E.Block (c.selfPtr + 0x30#64) .full sd.rootKey ∗
      VecProtoChainOwn E.Block (c.selfPtr + 0x48#64) .full sd.receiverChains ∗
      RustVecU8Own E.Block (c.selfPtr + 0x60#64) .full sd.aliceBaseKey ∗
      RustVecU8Own E.Block (c.selfPtr + 0x78#64) .full sd.pqRatchetState ∗
      OptProtoChainOwn E.Block (c.selfPtr + 0x90#64) .full sd.senderChain ∗
      OptPendingPreKeyOwn E.Block (c.selfPtr + 0xf8#64) .full sd.pendingPreKey ∗
      OptPendingKyberOwn E.Block (c.selfPtr + 0x128#64) .full sd.pendingKyberPreKey ∗
      ptsToU32 (c.selfPtr + 0x148#64) .full sd.sessionVersion ∗
      ptsToU32 (c.selfPtr + 0x14c#64) .full sd.previousCounter ∗
      ptsToU32 (c.selfPtr + 0x150#64) .full sd.remoteRegistrationId) 17 21

private theorem ss_arm_tag2_b26 (c : SSCtx E) (wt : WireType) (x2 : BitVec 64)
    (sd : ProtoSessionData) (pa sa : Nat)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hres : c.res = mergeSessionStructureField c.depth sd 2 wt c.bs)
    (hpa : E.ssFieldP c.depth sd 2 wt c.bs ≤ pa) (hsa : E.ssFieldS c.depth sd 2 wt c.bs ≤ sa)
    (hpout : c.physOut ≤ pa - E.ssFieldP c.depth sd 2 wt c.bs)
    (hsout : c.slotsOut ≤ sa - E.ssFieldS c.depth sd 2 wt c.bs) :
    (ptsToUninit c.slot 152 ∗ SessionStructureOwn E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa) ⊢
      c.wp 26 [.int .w64 c.selfPtr, .int .w64 x2, .int .w64 c.bufPtrPtr] := by
  ss_bytes_arm_body 2 c.selfPtr sd.localIdentityPublic (fun v' => { sd with localIdentityPublic := v' })
    (ptsToUninit c.slot 152 ∗
      RustVecU8Own E.Block (c.selfPtr + 0x18#64) .full sd.remoteIdentityPublic ∗
      RustVecU8Own E.Block (c.selfPtr + 0x30#64) .full sd.rootKey ∗
      VecProtoChainOwn E.Block (c.selfPtr + 0x48#64) .full sd.receiverChains ∗
      RustVecU8Own E.Block (c.selfPtr + 0x60#64) .full sd.aliceBaseKey ∗
      RustVecU8Own E.Block (c.selfPtr + 0x78#64) .full sd.pqRatchetState ∗
      OptProtoChainOwn E.Block (c.selfPtr + 0x90#64) .full sd.senderChain ∗
      OptPendingPreKeyOwn E.Block (c.selfPtr + 0xf8#64) .full sd.pendingPreKey ∗
      OptPendingKyberOwn E.Block (c.selfPtr + 0x128#64) .full sd.pendingKyberPreKey ∗
      ptsToU32 (c.selfPtr + 0x148#64) .full sd.sessionVersion ∗
      ptsToU32 (c.selfPtr + 0x14c#64) .full sd.previousCounter ∗
      ptsToU32 (c.selfPtr + 0x150#64) .full sd.remoteRegistrationId ∗
      ptsToU32 (c.selfPtr + 0x154#64) .full sd.localRegistrationId) 14 21 (prog_steps_block; prog_steps_block)

private theorem ss_arm_tag3_b24 (c : SSCtx E) (wt : WireType) (x2 : BitVec 64)
    (sd : ProtoSessionData) (pa sa : Nat)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hres : c.res = mergeSessionStructureField c.depth sd 3 wt c.bs)
    (hpa : E.ssFieldP c.depth sd 3 wt c.bs ≤ pa) (hsa : E.ssFieldS c.depth sd 3 wt c.bs ≤ sa)
    (hpout : c.physOut ≤ pa - E.ssFieldP c.depth sd 3 wt c.bs)
    (hsout : c.slotsOut ≤ sa - E.ssFieldS c.depth sd 3 wt c.bs) :
    (ptsToUninit c.slot 152 ∗ SessionStructureOwn E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa) ⊢
      c.wp 24 [.int .w64 c.selfPtr, .int .w64 x2, .int .w64 c.bufPtrPtr] := by
  ss_bytes_arm_body 3 (c.selfPtr + 0x18#64) sd.remoteIdentityPublic (fun v' => { sd with remoteIdentityPublic := v' })
    (ptsToUninit c.slot 152 ∗ RustVecU8Own E.Block c.selfPtr .full sd.localIdentityPublic ∗
      RustVecU8Own E.Block (c.selfPtr + 0x30#64) .full sd.rootKey ∗
      VecProtoChainOwn E.Block (c.selfPtr + 0x48#64) .full sd.receiverChains ∗
      RustVecU8Own E.Block (c.selfPtr + 0x60#64) .full sd.aliceBaseKey ∗
      RustVecU8Own E.Block (c.selfPtr + 0x78#64) .full sd.pqRatchetState ∗
      OptProtoChainOwn E.Block (c.selfPtr + 0x90#64) .full sd.senderChain ∗
      OptPendingPreKeyOwn E.Block (c.selfPtr + 0xf8#64) .full sd.pendingPreKey ∗
      OptPendingKyberOwn E.Block (c.selfPtr + 0x128#64) .full sd.pendingKyberPreKey ∗
      ptsToU32 (c.selfPtr + 0x148#64) .full sd.sessionVersion ∗
      ptsToU32 (c.selfPtr + 0x14c#64) .full sd.previousCounter ∗
      ptsToU32 (c.selfPtr + 0x150#64) .full sd.remoteRegistrationId ∗
      ptsToU32 (c.selfPtr + 0x154#64) .full sd.localRegistrationId) 13 22 (prog_steps_block; prog_steps_block)

private theorem ss_arm_tag4_b21 (c : SSCtx E) (wt : WireType) (x2 : BitVec 64)
    (sd : ProtoSessionData) (pa sa : Nat)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hres : c.res = mergeSessionStructureField c.depth sd 4 wt c.bs)
    (hpa : E.ssFieldP c.depth sd 4 wt c.bs ≤ pa) (hsa : E.ssFieldS c.depth sd 4 wt c.bs ≤ sa)
    (hpout : c.physOut ≤ pa - E.ssFieldP c.depth sd 4 wt c.bs)
    (hsout : c.slotsOut ≤ sa - E.ssFieldS c.depth sd 4 wt c.bs) :
    (ptsToUninit c.slot 152 ∗ SessionStructureOwn E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa) ⊢
      c.wp 21 [.int .w64 c.selfPtr, .int .w64 x2, .int .w64 c.bufPtrPtr] := by
  ss_bytes_arm_body 4 (c.selfPtr + 0x30#64) sd.rootKey (fun v' => { sd with rootKey := v' })
    (ptsToUninit c.slot 152 ∗ RustVecU8Own E.Block c.selfPtr .full sd.localIdentityPublic ∗
      RustVecU8Own E.Block (c.selfPtr + 0x18#64) .full sd.remoteIdentityPublic ∗
      VecProtoChainOwn E.Block (c.selfPtr + 0x48#64) .full sd.receiverChains ∗
      RustVecU8Own E.Block (c.selfPtr + 0x60#64) .full sd.aliceBaseKey ∗
      RustVecU8Own E.Block (c.selfPtr + 0x78#64) .full sd.pqRatchetState ∗
      OptProtoChainOwn E.Block (c.selfPtr + 0x90#64) .full sd.senderChain ∗
      OptPendingPreKeyOwn E.Block (c.selfPtr + 0xf8#64) .full sd.pendingPreKey ∗
      OptPendingKyberOwn E.Block (c.selfPtr + 0x128#64) .full sd.pendingKyberPreKey ∗
      ptsToU32 (c.selfPtr + 0x148#64) .full sd.sessionVersion ∗
      ptsToU32 (c.selfPtr + 0x14c#64) .full sd.previousCounter ∗
      ptsToU32 (c.selfPtr + 0x150#64) .full sd.remoteRegistrationId ∗
      ptsToU32 (c.selfPtr + 0x154#64) .full sd.localRegistrationId) 11 8 prog_steps_block

private theorem ss_arm_tag13_b4 (c : SSCtx E) (wt : WireType) (x2 : BitVec 64)
    (sd : ProtoSessionData) (pa sa : Nat)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hres : c.res = mergeSessionStructureField c.depth sd 13 wt c.bs)
    (hpa : E.ssFieldP c.depth sd 13 wt c.bs ≤ pa) (hsa : E.ssFieldS c.depth sd 13 wt c.bs ≤ sa)
    (hpout : c.physOut ≤ pa - E.ssFieldP c.depth sd 13 wt c.bs)
    (hsout : c.slotsOut ≤ sa - E.ssFieldS c.depth sd 13 wt c.bs) :
    (ptsToUninit c.slot 152 ∗ SessionStructureOwn E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa) ⊢
      c.wp 4 [.int .w64 c.selfPtr, .int .w64 x2, .int .w64 c.bufPtrPtr] := by
  ss_bytes_arm_body 13 (c.selfPtr + 0x60#64) sd.aliceBaseKey (fun v' => { sd with aliceBaseKey := v' })
    (ptsToUninit c.slot 152 ∗ RustVecU8Own E.Block c.selfPtr .full sd.localIdentityPublic ∗
      RustVecU8Own E.Block (c.selfPtr + 0x18#64) .full sd.remoteIdentityPublic ∗
      RustVecU8Own E.Block (c.selfPtr + 0x30#64) .full sd.rootKey ∗
      VecProtoChainOwn E.Block (c.selfPtr + 0x48#64) .full sd.receiverChains ∗
      RustVecU8Own E.Block (c.selfPtr + 0x78#64) .full sd.pqRatchetState ∗
      OptProtoChainOwn E.Block (c.selfPtr + 0x90#64) .full sd.senderChain ∗
      OptPendingPreKeyOwn E.Block (c.selfPtr + 0xf8#64) .full sd.pendingPreKey ∗
      OptPendingKyberOwn E.Block (c.selfPtr + 0x128#64) .full sd.pendingKyberPreKey ∗
      ptsToU32 (c.selfPtr + 0x148#64) .full sd.sessionVersion ∗
      ptsToU32 (c.selfPtr + 0x14c#64) .full sd.previousCounter ∗
      ptsToU32 (c.selfPtr + 0x150#64) .full sd.remoteRegistrationId ∗
      ptsToU32 (c.selfPtr + 0x154#64) .full sd.localRegistrationId) 5 14 prog_steps_block

private theorem ss_arm_tag15_b8 (c : SSCtx E) (wt : WireType) (x2 : BitVec 64)
    (sd : ProtoSessionData) (pa sa : Nat)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hres : c.res = mergeSessionStructureField c.depth sd 15 wt c.bs)
    (hpa : E.ssFieldP c.depth sd 15 wt c.bs ≤ pa) (hsa : E.ssFieldS c.depth sd 15 wt c.bs ≤ sa)
    (hpout : c.physOut ≤ pa - E.ssFieldP c.depth sd 15 wt c.bs)
    (hsout : c.slotsOut ≤ sa - E.ssFieldS c.depth sd 15 wt c.bs) :
    (ptsToUninit c.slot 152 ∗ SessionStructureOwn E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa) ⊢
      c.wp 8 [.int .w64 c.selfPtr, .int .w64 x2, .int .w64 c.bufPtrPtr] := by
  ss_bytes_arm_body 15 (c.selfPtr + 0x78#64) sd.pqRatchetState (fun v' => { sd with pqRatchetState := v' })
    (ptsToUninit c.slot 152 ∗ RustVecU8Own E.Block c.selfPtr .full sd.localIdentityPublic ∗
      RustVecU8Own E.Block (c.selfPtr + 0x18#64) .full sd.remoteIdentityPublic ∗
      RustVecU8Own E.Block (c.selfPtr + 0x30#64) .full sd.rootKey ∗
      VecProtoChainOwn E.Block (c.selfPtr + 0x48#64) .full sd.receiverChains ∗
      RustVecU8Own E.Block (c.selfPtr + 0x60#64) .full sd.aliceBaseKey ∗
      OptProtoChainOwn E.Block (c.selfPtr + 0x90#64) .full sd.senderChain ∗
      OptPendingPreKeyOwn E.Block (c.selfPtr + 0xf8#64) .full sd.pendingPreKey ∗
      OptPendingKyberOwn E.Block (c.selfPtr + 0x128#64) .full sd.pendingKyberPreKey ∗
      ptsToU32 (c.selfPtr + 0x148#64) .full sd.sessionVersion ∗
      ptsToU32 (c.selfPtr + 0x14c#64) .full sd.previousCounter ∗
      ptsToU32 (c.selfPtr + 0x150#64) .full sd.remoteRegistrationId ∗
      ptsToU32 (c.selfPtr + 0x154#64) .full sd.localRegistrationId) 7 16 (prog_steps_block; prog_steps_block)

/-! ### Tag 6 (`sender_chain`, `B11..B14`) & Tag 7 (`receiver_chains`, `B28..B36, B49..B54, B150`) -/

open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord OptProtoChainKeyOwn ProtoChainSliceOwn)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (reloc_protoChain)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (
  ssMaxVecLen optChainMkLen protoChainSliceOwn_append)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (emptyChain mergeLengthDelimited)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Protocol.SessionMerge3a (
  relocAny_chainSlice leBytes128_of_len16 leBytes64_of_len8
  split_bytes_104 ptsTo_chunks_104 uninit_chunks_104 madd_104_eq)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  protoChainModeOwn_to_own genDelimitedCost)

private theorem ss_tag6_b13 (c : SSCtx E) (mode : ChainCapMode) (wt : WireType)
    (x2 x4 : BitVec 64) (sd : ProtoSessionData) (ch0 : ProtoChainData) (pa sa : Nat)
    (hpl : ProtocolPlacementCore pl) (hchain : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hx4 : x4.truncate 32 = BitVec.ofNat 32 c.depth)
    (hd32 : c.depth < 2 ^ 32) (hbs_cap : c.bs.length ≤ E.lenCap)
    (hch_len : ch0.messageKeys.length + c.bs.length ≤ E.lenCap)
    (hres : c.res = mergeSessionStructureField c.depth sd 6 wt c.bs)
    (hmode_eq : E.chainMergeP mode c.depth wt ch0 c.bs = E.ssFieldP c.depth sd 6 wt c.bs ∧
      E.chainMergeS mode c.depth wt ch0 c.bs = E.ssFieldS c.depth sd 6 wt c.bs ∧
      (mergeChain c.depth wt ch0 c.bs).map (fun p => ({ sd with senderChain := some p.1 }, p.2)) =
        mergeSessionStructureField c.depth sd 6 wt c.bs)
    (hpa : E.ssFieldP c.depth sd 6 wt c.bs ≤ pa) (hsa : E.ssFieldS c.depth sd 6 wt c.bs ≤ sa)
    (hpout : c.physOut ≤ pa - E.ssFieldP c.depth sd 6 wt c.bs)
    (hsout : c.slotsOut ≤ sa - E.ssFieldS c.depth sd 6 wt c.bs) :
    (ptsToUninit c.slot 152 ∗ SsWithoutScOwn E.Block c.selfPtr sd ∗
      ProtoChainModeOwn mode E.Block (c.selfPtr + 0x90#64) .full ch0 ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa) ⊢
      c.wp 13 [.int .w64 (c.selfPtr + 0x90#64), .int .w64 x2, .int .w64 c.bufPtrPtr, .int .w64 x4] := by
  obtain ⟨hmp, hms, hmr⟩ := hmode_eq
  prog_enter; prog_steps
  refine wpProgOps_call_ext_gpr1
    (xs := [BitVec.zeroExtend 64 (x2.truncate 32), c.selfPtr + 0x90#64, c.bufPtrPtr,
            BitVec.zeroExtend 64 (x4.truncate 32)])
    (F := ptsToUninit c.slot 152 ∗ SsWithoutScOwn E.Block c.selfPtr sd)
    rfl (ss_ext_chain_merge c mode wt (BitVec.zeroExtend 64 (x2.truncate 32))
      (c.selfPtr + 0x90#64) (BitVec.zeroExtend 64 (x4.truncate 32)) ch0 pa sa
      hpl hchain hrt (bv_zext32_trunc8 x2 hx2) (bv_zext32_trunc32 x4 hx4)
      hd32 hbs_cap hch_len (by omega) (by omega)) rfl rfl ?_ ?_
  · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
    sep_perm
  · intro r0; rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
    rcases hm : mergeChain c.depth wt ch0 c.bs with _ | ⟨ch', bs'⟩
    · simp only [List.headD]
      refine sepExists_sep_elim fun chErr => ?_
      refine Entails.trans (sepConj_mono_left _
          (Entails.trans (by sep_perm : _ ⊢ ProstDecodeErrLeOwn E.Block 2 r0 ∗ _)
            (sepConj_mono_left _ (prostDecodeErrLe_peek_nz E.Block 2 r0)))) ?_
      rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun hnz => ?_
      prog_steps_block; prog_branch_false
      rw [uninit152_split_8_144 c.slot]
      prog_steps_block
      refine Entails.trans ?_ (ss_b104_err_le2 c { sd with senderChain := some chErr } r0 1
        ((pa - E.chainMergeP mode c.depth wt ch0 c.bs) + E.errPushP)
        ((sa - E.chainMergeS mode c.depth wt ch0 c.bs) + E.errPushS)
        ⟨ssSymAddr pl 2, 16#64, ssSymAddr pl 10, 12#64⟩
        (by rw [hres, ← hmr, hm]; rfl) (by decide) (by omega) (by omega))
      sep_rw [pack_session_with_sc E.Block c.selfPtr sd chErr h344]; sep_perm
    · simp only [List.headD]
      rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun hr0 => ?_
      subst hr0; prog_steps_block
      refine Entails.trans ?_ (ss_b105_ok c { sd with senderChain := some ch' } bs'
        (by rw [hres, ← hmr, hm]; rfl))
      sep_rw [E.Heap_mono (pa := (pa - E.chainMergeP mode c.depth wt ch0 c.bs) + E.errPushP)
        (sa := (sa - E.chainMergeS mode c.depth wt ch0 c.bs) + E.errPushS)
        (pa' := c.physOut) (sa' := c.slotsOut) (by omega) (by omega)]
      sep_rw [protoChainModeOwn_to_own mode E.Block (c.selfPtr + 0x90#64) .full ch']
      sep_rw [pack_session_with_sc E.Block c.selfPtr sd ch' h344]; sep_perm

private theorem ss_arm_tag6_b11 (c : SSCtx E) (wt : WireType) (x2 x4 : BitVec 64)
    (sd : ProtoSessionData) (pa sa : Nat)
    (hpl : ProtocolPlacementCore pl) (hchain : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hx4 : x4.truncate 32 = BitVec.ofNat 32 c.depth)
    (hd32 : c.depth < 2 ^ 32) (hbs_cap : c.bs.length ≤ E.lenCap)
    (hmax : ssMaxVecLen sd + c.bs.length ≤ E.lenCap)
    (hres : c.res = mergeSessionStructureField c.depth sd 6 wt c.bs)
    (hpa : E.ssFieldP c.depth sd 6 wt c.bs ≤ pa) (hsa : E.ssFieldS c.depth sd 6 wt c.bs ≤ sa)
    (hpout : c.physOut ≤ pa - E.ssFieldP c.depth sd 6 wt c.bs)
    (hsout : c.slotsOut ≤ sa - E.ssFieldS c.depth sd 6 wt c.bs) :
    (ptsTo (ssSymAddr pl 8) .discarded (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) ∗
      ptsToUninit c.slot 152 ∗ SessionStructureOwn E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa) ⊢
      c.wp 11 [.int .w64 c.selfPtr, .int .w64 x2, .int .w64 c.bufPtrPtr, .int .w64 x4] := by
  sep_rw [unpack_session_sc E.Block c.selfPtr sd]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜c.selfPtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun h344 => ?_)
  rcases hsc_eq : sd.senderChain with _ | ch
  · dsimp only [OptProtoChainOwn]
    refine Entails.trans (by sep_perm : _ ⊢
      (∃ₛ tail : List (BitVec 8), ⌜(c.selfPtr + 0x90#64).toNat + 104 ≤ 2 ^ 64 ∧ tail.length = 96⌝ ∗
        ptsToU64 (c.selfPtr + 0x90#64) .full vecNoneNicheWord ∗
        ptsTo ((c.selfPtr + 0x90#64) + 8#64) .full tail) ∗ _) ?_
    refine sepExists_sep_elim fun tail => ?_
    rw [AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨h104, ht96⟩ => ?_
    prog_steps_block
    refine Entails.trans ?_ (ss_wp_elim_bupd c 12 _)
    sep_rw [opt_chain_none_to_init104 (c.selfPtr + 0x90#64) tail ht96]
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    rw [show (c.selfPtr + 0x90#64) + 16#64 = c.selfPtr + 0xa0#64 by bv_omega,
        show (c.selfPtr + 0x90#64) + 32#64 = c.selfPtr + 0xb0#64 by bv_omega,
        show (c.selfPtr + 0x90#64) + 48#64 = c.selfPtr + 0xc0#64 by bv_omega,
        show (c.selfPtr + 0x90#64) + 64#64 = c.selfPtr + 0xd0#64 by bv_omega,
        show (c.selfPtr + 0x90#64) + 80#64 = c.selfPtr + 0xe0#64 by bv_omega]
    have hro128 : ptsTo (ssSymAddr pl 8) .discarded (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) =
        ptsTo (ssSymAddr pl 8) .discarded (leBytes128 (vecNoneNicheWord ++ 0#64)) := rfl
    rw [hro128]
    prog_steps_block
    rw [← hro128]
    have hsc_b13 : (ptsToUninit c.slot 152 ∗ SsWithoutScOwn E.Block c.selfPtr sd ∗
        ptsTo (c.selfPtr + 0x90#64) .full (leBytes128 0x10000000000000000#128) ∗
        ptsTo (c.selfPtr + 0xa0#64) .full (leBytes128 0#128) ∗
        ptsTo (c.selfPtr + 0xb0#64) .full (leBytes128 1#128) ∗
        ptsTo (c.selfPtr + 0xc0#64) .full (leBytes128 0x80000000000000000#128) ∗
        ptsTo (c.selfPtr + 0xd0#64) .full (leBytes128 (vecNoneNicheWord ++ 0#64)) ∗
        ptsToUninit (c.selfPtr + 0xe0#64) 24 ∗
        ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
        ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa) ⊢
        c.wp 13 [.int .w64 (c.selfPtr + 0x90#64), .int .w64 x2, .int .w64 c.bufPtrPtr, .int .w64 x4] := by
      prog_enter; prog_steps
      prog_materialize (c.selfPtr + 0xe0#64)
      intro tail24 ht24
      have hro_eq : leBytes128 (vecNoneNicheWord ++ 0#64) = leBytes64 0#64 ++ leBytes64 vecNoneNicheWord := by decide
      rw [hro_eq]
      have hpack := pack_empty_chain_of_v128s E.Block (c.selfPtr + 0x90#64) (add_off_bound h344 (by decide)) tail24 ht24
      simp only [show (c.selfPtr + 0x90#64) + 16#64 = c.selfPtr + 0xa0#64 by bv_omega,
                 show (c.selfPtr + 0x90#64) + 32#64 = c.selfPtr + 0xb0#64 by bv_omega,
                 show (c.selfPtr + 0x90#64) + 48#64 = c.selfPtr + 0xc0#64 by bv_omega,
                 show (c.selfPtr + 0x90#64) + 64#64 = c.selfPtr + 0xd0#64 by bv_omega,
                 show (c.selfPtr + 0x90#64) + 80#64 = c.selfPtr + 0xe0#64 by bv_omega] at hpack
      refine wpProgOps_call_ext_gpr1
        (xs := [BitVec.zeroExtend 64 (x2.truncate 32), c.selfPtr + 0x90#64, c.bufPtrPtr,
                BitVec.zeroExtend 64 (x4.truncate 32)])
        (F := ptsToUninit c.slot 152 ∗ SsWithoutScOwn E.Block c.selfPtr sd)
        rfl (ss_ext_chain_merge c .fresh wt (BitVec.zeroExtend 64 (x2.truncate 32))
          (c.selfPtr + 0x90#64) (BitVec.zeroExtend 64 (x4.truncate 32)) emptyChain pa sa
          hpl hchain hrt (bv_zext32_trunc8 x2 hx2) (bv_zext32_trunc32 x4 hx4)
          hd32 hbs_cap (by simp [emptyChain]; exact hbs_cap)
          (by dsimp only [ProtoMergeEnv.ssFieldP] at hpa; rw [hsc_eq] at hpa; exact hpa)
          (by dsimp only [ProtoMergeEnv.ssFieldS] at hsa; rw [hsc_eq] at hsa; exact hsa)) rfl rfl ?_ ?_
      · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
        sep_rw [hpack]; sep_perm
      · intro r0; rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
        have hfp6 : E.ssFieldP c.depth sd 6 wt c.bs = E.chainMergeP .fresh c.depth wt emptyChain c.bs := by
          dsimp only [ProtoMergeEnv.ssFieldP]; rw [hsc_eq]; rfl
        have hfs6 : E.ssFieldS c.depth sd 6 wt c.bs = E.chainMergeS .fresh c.depth wt emptyChain c.bs := by
          dsimp only [ProtoMergeEnv.ssFieldS]; rw [hsc_eq]; rfl
        have hmr6 : (mergeChain c.depth wt emptyChain c.bs).map (fun p => ({ sd with senderChain := some p.1 }, p.2)) =
            mergeSessionStructureField c.depth sd 6 wt c.bs := by
          dsimp only [mergeSessionStructureField]; rw [hsc_eq]; rfl
        rcases hm : mergeChain c.depth wt emptyChain c.bs with _ | ⟨ch', bs'⟩
        · simp only [List.headD]
          refine sepExists_sep_elim fun chErr => ?_
          refine Entails.trans (sepConj_mono_left _
              (Entails.trans (by sep_perm : _ ⊢ ProstDecodeErrLeOwn E.Block 2 r0 ∗ _)
                (sepConj_mono_left _ (prostDecodeErrLe_peek_nz E.Block 2 r0)))) ?_
          rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
          refine pure_sepConj_elim_left fun hnz => ?_
          prog_steps_block; prog_branch_false
          rw [uninit152_split_8_144 c.slot]
          prog_steps_block
          refine Entails.trans ?_ (ss_b104_err_le2 c { sd with senderChain := some chErr } r0 1
            ((pa - E.chainMergeP .fresh c.depth wt emptyChain c.bs) + E.errPushP)
            ((sa - E.chainMergeS .fresh c.depth wt emptyChain c.bs) + E.errPushS)
            ⟨ssSymAddr pl 2, 16#64, ssSymAddr pl 10, 12#64⟩
            (by rw [hres, ← hmr6, hm]; rfl) (by decide) (by rw [hfp6] at hpout; omega)
            (by rw [hfs6] at hsout; omega))
          sep_rw [pack_session_with_sc E.Block c.selfPtr sd chErr h344]; sep_perm
        · simp only [List.headD]
          rw [AtomSep.sepConj_assoc]
          refine pure_sepConj_elim_left fun hr0 => ?_
          subst hr0; prog_steps_block
          refine Entails.trans ?_ (ss_b105_ok c { sd with senderChain := some ch' } bs'
            (by rw [hres, ← hmr6, hm]; rfl))
          sep_rw [E.Heap_mono (pa := (pa - E.chainMergeP .fresh c.depth wt emptyChain c.bs) + E.errPushP)
            (sa := (sa - E.chainMergeS .fresh c.depth wt emptyChain c.bs) + E.errPushS)
            (pa' := c.physOut) (sa' := c.slotsOut) (by rw [hfp6] at hpout; omega) (by rw [hfs6] at hsout; omega)]
          sep_rw [protoChainModeOwn_to_own .fresh E.Block (c.selfPtr + 0x90#64) .full ch']
          sep_rw [pack_session_with_sc E.Block c.selfPtr sd ch' h344]; sep_perm
    refine Entails.trans (Entails.trans (by sep_perm : _ ⊢
      ptsTo (ssSymAddr pl 8) .discarded (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) ∗ _)
      (AtomSep.sepConj_elim_right _ _)) hsc_b13
  · dsimp only [OptProtoChainOwn, ProtoChainOwn]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(c.selfPtr + 0x90#64).toNat + 104 ≤ 2 ^ 64⌝ ∗ _)
      (pure_sepConj_elim_left fun h104 => ?_)
    refine Entails.trans (by sep_perm : _ ⊢ RustVecU8Own E.Block (c.selfPtr + 0x90#64) .full ch.senderRatchetKey ∗ _)
      (rustVecU8Own_elim fun cap bufPtr h24 hle hc63 hne_bp hbp_bd => ?_)
    have hcap_ne : BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := cap_add1_ne_zero64 cap hc63
    prog_steps_block; prog_branch_true
    have hmk : ch.messageKeys.length + c.bs.length ≤ E.lenCap := by
      have h1 : optChainMkLen sd.senderChain ≤ ssMaxVecLen sd := by unfold ssMaxVecLen; exact Nat.le_max_right _ _
      rw [hsc_eq] at h1; dsimp only [optChainMkLen] at h1; omega
    have hrepack : (ptsToU64 (c.selfPtr + 0x90#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 ((c.selfPtr + 0x90#64) + 8#64) .full bufPtr ∗
        ptsToU64 ((c.selfPtr + 0x90#64) + 16#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
        (if cap = 0 then AtomSep.emp else ptsTo bufPtr .full ch.senderRatchetKey ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 ch.senderRatchetKey.length) (cap - ch.senderRatchetKey.length) ∗
          E.Block bufPtr cap) ∗
        RustVecU8Own E.Block ((c.selfPtr + 0x90#64) + 0x18#64) .full ch.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyOwn E.Block ((c.selfPtr + 0x90#64) + 0x30#64) .full ch.messageKeys ∗
        OptProtoChainKeyOwn E.Block ((c.selfPtr + 0x90#64) + 0x48#64) .full ch.chainKey) ⊢
        ProtoChainModeOwn .any E.Block (c.selfPtr + 0x90#64) .full ch := by
      dsimp only [ProtoChainModeOwn, ProtoChainOwn]
      refine pure_sepConj_intro_left h104 ?_
      have hvec : (ptsToU64 (c.selfPtr + 0x90#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 ((c.selfPtr + 0x90#64) + 8#64) .full bufPtr ∗
          ptsToU64 ((c.selfPtr + 0x90#64) + 16#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
          (if cap = 0 then AtomSep.emp else ptsTo bufPtr .full ch.senderRatchetKey ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 ch.senderRatchetKey.length) (cap - ch.senderRatchetKey.length) ∗
            E.Block bufPtr cap)) ⊢
          RustVecU8Own E.Block (c.selfPtr + 0x90#64) .full ch.senderRatchetKey := by
        rw [rustVecU8Own_unfold]
        refine Entails.trans ?_ (sepExists_intro _ cap)
        refine Entails.trans ?_ (sepExists_intro _ bufPtr)
        simp only [↓reduceIte]
        exact pure_sepConj_intro_left ⟨h24, hle, hc63, hne_bp, hbp_bd⟩ Entails.rfl
      sep_rw [hvec]; sep_perm
    refine Entails.trans (Entails.trans (by sep_perm : _ ⊢
      ptsTo (ssSymAddr pl 8) .discarded (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) ∗ _)
      (AtomSep.sepConj_elim_right _ _)) ?_
    refine Entails.trans ?_ (ss_tag6_b13 c .any wt x2 x4 sd ch pa sa hpl hchain hrt h344
      hx2 hx4 hd32 hbs_cap hmk hres
      (by dsimp only [ProtoMergeEnv.ssFieldP, ProtoMergeEnv.ssFieldS, mergeSessionStructureField]
          rw [hsc_eq]; exact ⟨rfl, rfl, rfl⟩) hpa hsa hpout hsout)
    sep_rw [hrepack]; sep_perm

private theorem ss_ext_dealloc_bytes (c : SSCtx E) (t : Nat) (ht : t ≤ 2) (ptr : BitVec 64)
    (bs : List (BitVec 8)) (cap errP errS : Nat) (hpl : ProtocolPlacementCore pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hp0 : ptr ≠ 0#64) (hle : bs.length ≤ cap) (hc64 : cap ≤ 2 ^ 64) :
    (ssExt onExit pl ctx c.mcs).calls 15 3
      (mkV4GprSpec 3 3 0
        (fun xs => ⌜xs = [ptr, BitVec.ofNat 64 cap, 1#64]⌝ ∗
          ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
          E.Block ptr cap ∗ E.ErrHeap t errP errS)
        (fun _ _ => E.ErrHeap t errP errS)) := by
  have hok0 := u_dealloc_err_ok E t ht ptr cap errP errS hpl hrt
  have hok : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      { stackNeed := E.freeStackNeed
        pre := fun rb => ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
          E.Block ptr cap ∗ E.ErrHeap t errP errS
        post := fun _ _ => E.ErrHeap t errP errS } := by
    refine AbiCallOk.of_exact_stack fun rb0 hsp => ?_
    dsimp only
    have h1 := (AbiCallOk.def_iff.mp hok0) rb0 E.freeStackNeed hsp (Nat.le_refl _)
    dsimp only [freeBlockNoRefundSpec] at h1
    refine AtomSep.Reaches.bupd_left ?_ h1
    have hbf : (ptsToUninit ptr bs.length ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) = ptsToUninit ptr cap := by
      have h := (AtomSep.ptsToUninit_add (addr := ptr) (m := bs.length) (n := cap - bs.length) (by omega)).symm
      rwa [Nat.add_sub_of_le hle] at h
    sep_rw [ptsTo_forget_bytes ptr bs bs.length rfl]
    sep_rw [hbf]
    exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)
  have hstk : E.freeStackNeed ≤ c.mcs := by
    dsimp only [SSCtx.mcs]
    exact (E.ssSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.2.2.2.2.1
  refine ssExt_of_abiCallOk (by decide) (by decide) rfl hstk (fun rb => ?_) (fun _ _ => ?_) hok
  · dsimp only [aapcs64GprVals]
    refine pure_sepConj_elim_left fun hxs => ?_
    injection hxs with h0 hxs; injection hxs with _ hxs; injection hxs with _ _
    exact pure_sepConj_intro_left ⟨h0, hp0⟩ Entails.rfl
  · exact Entails.rfl

private theorem ss_tag7_drop_b30 (c : SSCtx E) (errPtr : BitVec 64) (chErr : ProtoChainData)
    (sd : ProtoSessionData) (errP errS : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hres : c.res = none)
    (hpa : c.physOut + E.errPushP ≤ errP) (hsa : c.slotsOut + E.errPushS ≤ errS) :
    (ProtoChainOwn E.Block c.slot .full chErr ∗ ptsToUninit (c.slot + 104#64) 48 ∗
      SessionStructureOwn E.Block c.selfPtr .full sd ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ ProstDecodeErrLeOwn E.Block 2 errPtr ∗
      E.ErrHeap 1 errP errS) ⊢
      c.wp 30 [.int .w64 errPtr, .int .w64 c.slot] := by
  have hm24 : ∀ p : BitVec 64, (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) = ptsToUninit p 24 := fun p => by
    rw [AtomSep.ptsToUninit_add (addr := p) (m := 16) (n := 8) (by decide),
        AtomSep.ptsToUninit_add (addr := p) (m := 8) (n := 8) (by decide), AtomSep.sepConj_assoc]
  have forget_vec24 : ∀ (p bp : BitVec 64) (cap : Nat) (bs : List (BitVec 8)),
      (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full bp ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length)) ⊢ |==> ptsToUninit p 24 := fun p bp cap bs => by
    refine Entails.trans (sepConj_mono_left _ (ptsTo_forget_u64 p _)) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (ptsTo_forget_u64 (p + 8#64) bp))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (ptsTo_forget_u64 (p + 16#64) _))) ?_
    refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _)) ?_
    refine Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono ?_)
    rw [hm24 p]; sep_perm
  have hB36 : ∀ (R0 R24 R72 : SepProp),
      (R0 ⊢ |==> ptsToUninit c.slot 24) →
      (R24 ⊢ |==> ptsToUninit (c.slot + 24#64) 24) →
      (R72 ⊢ |==> ptsToUninit (c.slot + 72#64) 32) →
      (R0 ∗ R24 ∗ VecProtoMessageKeyOwn E.Block (c.slot + 48#64) .full chErr.messageKeys ∗
       R72 ∗ ptsToUninit (c.slot + 104#64) 48 ∗
       SessionStructureOwn E.Block c.selfPtr .full sd ∗
       ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
       ptsTo c.dataPtr c.dq c.bs ∗ ProstDecodeErrLeOwn E.Block 2 errPtr ∗
       E.ErrHeap 1 errP errS) ⊢
      c.wp 36 [.int .w64 c.slot, .int .w64 errPtr] := fun R0 R24 R72 hR0 hR24 hR72 => by
    prog_enter; prog_steps
    refine wpProgOps_call_ext_gpr0 (xs := [c.slot + 0x30#64])
      (F := R0 ∗ R24 ∗ R72 ∗ ptsToUninit (c.slot + 104#64) 48 ∗
        SessionStructureOwn E.Block c.selfPtr .full sd ∗
        ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
        ptsTo c.dataPtr c.dq c.bs ∗ ProstDecodeErrLeOwn E.Block 2 errPtr)
      rfl (ss_ext_drop_vec_mk c 1 (by decide) (c.slot + 0x30#64) chErr.messageKeys errP errS hpl halloc hrt) rfl rfl ?_ ?_
    · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl)); sep_perm
    · prog_steps_block
      refine Entails.trans ?_ (ss_wp_elim_bupd c 50 _)
      sep_rw [hR0]; sep_rw [hR24]; sep_rw [hR72]
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      have hm152 : (ptsToUninit c.slot 24 ∗ ptsToUninit (c.slot + 24#64) 24 ∗
          ptsToUninit (c.slot + 48#64) 24 ∗ ptsToUninit (c.slot + 72#64) 32 ∗
          ptsToUninit (c.slot + 104#64) 48) = ptsToUninit c.slot 152 := by
        rw [AtomSep.ptsToUninit_add (addr := c.slot) (m := 104) (n := 48) (by decide),
            AtomSep.ptsToUninit_add (addr := c.slot) (m := 72) (n := 32) (by decide),
            AtomSep.ptsToUninit_add (addr := c.slot) (m := 48) (n := 24) (by decide),
            AtomSep.ptsToUninit_add (addr := c.slot) (m := 24) (n := 24) (by decide)]
        simp only [AtomSep.sepConj_assoc]
      have h152s : (ptsToUninit c.slot 24 ∗ ptsToUninit (c.slot + 24#64) 24 ∗
          ptsToUninit (c.slot + 48#64) 24 ∗ ptsToUninit (c.slot + 72#64) 32 ∗
          ptsToUninit (c.slot + 104#64) 48) = ptsToUninit c.slot 8 ∗ ptsToUninit (c.slot + 8#64) 144 :=
        hm152.trans (uninit152_split_8_144 c.slot)
      sep_rw [h152s]
      prog_steps_block; prog_steps_block
      exact Entails.trans (by sep_perm)
        (ss_b104_err_le2 c sd errPtr 1 errP errS ⟨ssSymAddr pl 2, 16#64, ssSymAddr pl 20, 15#64⟩
          hres (by decide) hpa hsa)
  have hB34 : ∀ (R0 R24 : SepProp),
      (R0 ⊢ |==> ptsToUninit c.slot 24) →
      (R24 ⊢ |==> ptsToUninit (c.slot + 24#64) 24) →
      (R0 ∗ R24 ∗ VecProtoMessageKeyOwn E.Block (c.slot + 48#64) .full chErr.messageKeys ∗
       OptProtoChainKeyOwn E.Block (c.slot + 72#64) .full chErr.chainKey ∗
       ptsToUninit (c.slot + 104#64) 48 ∗
       SessionStructureOwn E.Block c.selfPtr .full sd ∗
       ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
       ptsTo c.dataPtr c.dq c.bs ∗ ProstDecodeErrLeOwn E.Block 2 errPtr ∗
       E.ErrHeap 1 errP errS) ⊢
      c.wp 34 [.int .w64 c.slot, .int .w64 errPtr] := fun R0 R24 hR0 hR24 => by
    rcases hck_eq : chErr.chainKey with _ | ck
    · dsimp only [OptProtoChainKeyOwn]
      refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ tail : List (BitVec 8), ⌜(c.slot + 72#64).toNat + 32 ≤ 2 ^ 64 ∧ tail.length = 24⌝ ∗
          ptsToU64 (c.slot + 72#64) .full vecNoneNicheWord ∗
          ptsTo ((c.slot + 72#64) + 8#64) .full tail) ∗ _) ?_
      refine sepExists_sep_elim fun tail => ?_
      rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨_, ht24⟩ => ?_
      prog_steps_block
      have hR72 : (ptsToU64 (c.slot + 72#64) .full vecNoneNicheWord ∗ ptsTo ((c.slot + 72#64) + 8#64) .full tail) ⊢
          |==> ptsToUninit (c.slot + 72#64) 32 := by
        have h32 : (ptsToU64 (c.slot + 72#64) .full vecNoneNicheWord ∗ ptsTo ((c.slot + 72#64) + 8#64) .full tail) =
            ptsTo (c.slot + 72#64) .full (leBytes64 vecNoneNicheWord ++ tail) := by
          rw [ptsTo_append (by rw [AtomSep.length_leBytes64, ht24]; decide), AtomSep.length_leBytes64]; rfl
        rw [h32]; exact ptsTo_forget_bytes (c.slot + 72#64) (leBytes64 vecNoneNicheWord ++ tail) 32 (by simp [ht24])
      exact Entails.trans (by sep_perm) (hB36 R0 R24 _ hR0 hR24 hR72)
    · dsimp only [OptProtoChainKeyOwn]
      refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ pad : List (BitVec 8), ⌜(c.slot + 72#64).toNat + 32 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
          RustVecU8Own E.Block (c.slot + 72#64) .full ck.key ∗
          ptsToU32 ((c.slot + 72#64) + 24#64) .full ck.index ∗
          ptsTo ((c.slot + 72#64) + 28#64) .full pad) ∗ _) ?_
      refine sepExists_sep_elim fun pad => ?_
      rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨_, hp4⟩ => ?_
      refine Entails.trans (by sep_perm : _ ⊢ RustVecU8Own E.Block (c.slot + 72#64) .full ck.key ∗ _)
        (rustVecU8Own_elim fun cap bp _ hle hc63 hne _ => ?_)
      have hR72 : (ptsToU64 (c.slot + 72#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 ((c.slot + 72#64) + 8#64) .full bp ∗
          ptsToU64 ((c.slot + 72#64) + 16#64) .full (BitVec.ofNat 64 ck.key.length) ∗
          ptsToU32 ((c.slot + 72#64) + 24#64) .full ck.index ∗
          ptsTo ((c.slot + 72#64) + 28#64) .full pad) ⊢ |==> ptsToUninit (c.slot + 72#64) 32 := by
        have hm32 : (ptsToUninit (c.slot + 72#64) 24 ∗ ptsToUninit ((c.slot + 72#64) + 24#64) 4 ∗
            ptsToUninit ((c.slot + 72#64) + 28#64) 4) = ptsToUninit (c.slot + 72#64) 32 := by
          rw [AtomSep.ptsToUninit_add (addr := c.slot + 72#64) (m := 28) (n := 4) (by decide),
              AtomSep.ptsToUninit_add (addr := c.slot + 72#64) (m := 24) (n := 4) (by decide),
              AtomSep.sepConj_assoc]
        sep_rw [forget_vec24 (c.slot + 72#64) bp cap ck.key]
        sep_rw [ptsTo_forget_bytes ((c.slot + 72#64) + 24#64) (leBytes32 ck.index) 4 (by simp [leBytes32])]
        sep_rw [ptsTo_forget_bytes ((c.slot + 72#64) + 28#64) pad 4 hp4]
        sep_rw [hm32]; exact AtomSep.bupd_intro _
      prog_steps_block
      by_cases hc0 : cap = 0
      · subst hc0; simp only [↓reduceIte]
        prog_branch_true
        exact Entails.trans (by sep_perm : _ ⊢ AtomSep.emp ∗ _)
          (Entails.trans (AtomSep.sepConj_elim_right _ _)
            (Entails.trans (by sep_perm) (hB36 R0 R24 _ hR0 hR24 hR72)))
      · simp only [hc0, ↓reduceIte]
        prog_branch_false by
          rw [Bool.eq_false_iff]; intro hlt; exact hc0 ((slt_one_eq_true_iff hc63).mp (by simpa using hlt))
        prog_enter; prog_steps
        refine wpProgOps_call_ext_gpr0 (xs := [bp, BitVec.ofNat 64 cap, 1#64])
          (F := R0 ∗ R24 ∗ ptsToU64 (c.slot + 72#64) .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 ((c.slot + 72#64) + 8#64) .full bp ∗
            ptsToU64 ((c.slot + 72#64) + 16#64) .full (BitVec.ofNat 64 ck.key.length) ∗
            ptsToU32 ((c.slot + 72#64) + 24#64) .full ck.index ∗
            ptsTo ((c.slot + 72#64) + 28#64) .full pad ∗
            VecProtoMessageKeyOwn E.Block (c.slot + 48#64) .full chErr.messageKeys ∗
            ptsToUninit (c.slot + 104#64) 48 ∗ SessionStructureOwn E.Block c.selfPtr .full sd ∗
            ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
            ptsTo c.dataPtr c.dq c.bs ∗ ProstDecodeErrLeOwn E.Block 2 errPtr)
          rfl (ss_ext_dealloc_bytes c 1 (by decide) bp ck.key cap errP errS hpl hrt hne hle (by omega)) rfl rfl ?_ ?_
        · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl)); sep_perm
        · prog_steps 1; prog_term; exact Entails.trans (by sep_perm) (hB36 R0 R24 _ hR0 hR24 hR72)
  have hB32 : ∀ (R0 : SepProp),
      (R0 ⊢ |==> ptsToUninit c.slot 24) →
      (R0 ∗ RustVecU8Own E.Block (c.slot + 24#64) .full chErr.senderRatchetKeyPrivate ∗
       VecProtoMessageKeyOwn E.Block (c.slot + 48#64) .full chErr.messageKeys ∗
       OptProtoChainKeyOwn E.Block (c.slot + 72#64) .full chErr.chainKey ∗
       ptsToUninit (c.slot + 104#64) 48 ∗
       SessionStructureOwn E.Block c.selfPtr .full sd ∗
       ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
       ptsTo c.dataPtr c.dq c.bs ∗ ProstDecodeErrLeOwn E.Block 2 errPtr ∗
       E.ErrHeap 1 errP errS) ⊢
      c.wp 32 [.int .w64 c.slot, .int .w64 errPtr] := fun R0 hR0 => by
    refine Entails.trans (by sep_perm : _ ⊢ RustVecU8Own E.Block (c.slot + 24#64) .full chErr.senderRatchetKeyPrivate ∗ _)
      (rustVecU8Own_elim fun cap bp _ hle hc63 hne _ => ?_)
    have hR24 := forget_vec24 (c.slot + 24#64) bp cap chErr.senderRatchetKeyPrivate
    prog_steps_block
    by_cases hc0 : cap = 0
    · subst hc0; simp only [↓reduceIte]
      prog_branch_true
      exact Entails.trans (by sep_perm : _ ⊢ AtomSep.emp ∗ _)
        (Entails.trans (AtomSep.sepConj_elim_right _ _)
          (Entails.trans (by sep_perm) (hB34 R0 _ hR0 hR24)))
    · simp only [hc0, ↓reduceIte]
      prog_branch_false by
        rw [Bool.eq_false_iff]; intro heq
        exact hc0 ((ofNat64_eq_zero_iff (Nat.lt_trans hc63 (by decide))).mp (by simpa using heq))
      prog_enter; prog_steps
      refine wpProgOps_call_ext_gpr0 (xs := [bp, BitVec.ofNat 64 cap, 1#64])
        (F := R0 ∗ ptsToU64 (c.slot + 24#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 ((c.slot + 24#64) + 8#64) .full bp ∗
          ptsToU64 ((c.slot + 24#64) + 16#64) .full (BitVec.ofNat 64 chErr.senderRatchetKeyPrivate.length) ∗
          VecProtoMessageKeyOwn E.Block (c.slot + 48#64) .full chErr.messageKeys ∗
          OptProtoChainKeyOwn E.Block (c.slot + 72#64) .full chErr.chainKey ∗
          ptsToUninit (c.slot + 104#64) 48 ∗ SessionStructureOwn E.Block c.selfPtr .full sd ∗
          ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
          ptsTo c.dataPtr c.dq c.bs ∗ ProstDecodeErrLeOwn E.Block 2 errPtr)
        rfl (ss_ext_dealloc_bytes c 1 (by decide) bp chErr.senderRatchetKeyPrivate cap errP errS hpl hrt hne hle (by omega)) rfl rfl ?_ ?_
      · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl)); sep_perm
      · prog_steps 1; prog_term; exact Entails.trans (by sep_perm) (hB34 R0 _ hR0 hR24)
  dsimp only [ProtoChainOwn]
  rw [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun _ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ RustVecU8Own E.Block c.slot .full chErr.senderRatchetKey ∗ _)
    (rustVecU8Own_elim fun cap bp _ hle hc63 hne _ => ?_)
  have hR0 := forget_vec24 c.slot bp cap chErr.senderRatchetKey
  prog_steps_block
  by_cases hc0 : cap = 0
  · subst hc0; simp only [↓reduceIte]
    prog_branch_true
    exact Entails.trans (by sep_perm : _ ⊢ AtomSep.emp ∗ _)
      (Entails.trans (AtomSep.sepConj_elim_right _ _)
        (Entails.trans (by sep_perm) (hB32 _ hR0)))
  · simp only [hc0, ↓reduceIte]
    prog_branch_false by
      rw [Bool.eq_false_iff]; intro heq
      exact hc0 ((ofNat64_eq_zero_iff (Nat.lt_trans hc63 (by decide))).mp (by simpa using heq))
    prog_enter; prog_steps
    refine wpProgOps_call_ext_gpr0 (xs := [bp, BitVec.ofNat 64 cap, 1#64])
      (F := ptsToU64 c.slot .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (c.slot + 8#64) .full bp ∗
        ptsToU64 (c.slot + 16#64) .full (BitVec.ofNat 64 chErr.senderRatchetKey.length) ∗
        RustVecU8Own E.Block (c.slot + 0x18#64) .full chErr.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyOwn E.Block (c.slot + 0x30#64) .full chErr.messageKeys ∗
        OptProtoChainKeyOwn E.Block (c.slot + 0x48#64) .full chErr.chainKey ∗
        ptsToUninit (c.slot + 104#64) 48 ∗ SessionStructureOwn E.Block c.selfPtr .full sd ∗
        ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
        ptsTo c.dataPtr c.dq c.bs ∗ ProstDecodeErrLeOwn E.Block 2 errPtr)
      rfl (ss_ext_dealloc_bytes c 1 (by decide) bp chErr.senderRatchetKey cap errP errS hpl hrt hne hle (by omega)) rfl rfl ?_ ?_
    · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl)); sep_perm
    · prog_steps 1; prog_term; exact Entails.trans (by sep_perm) (hB32 _ hR0)

private theorem ss_b54_memcpy_step (c : SSCtx E) (bufPtr' dst : BitVec 64) (len : Nat)
    (v0 v1 v2 v3 v4 v5 : BitVec 128) (v6 : BitVec 64) (F : SepProp)
    (hmadd : bufPtr' + BitVec.ofNat 64 len * 0x68#64 = dst)
    (hcont : (ptsTo c.slot .full (leBytes128 v0) ∗ ptsTo (c.slot + 16#64) .full (leBytes128 v1) ∗
      ptsTo (c.slot + 32#64) .full (leBytes128 v2) ∗ ptsTo (c.slot + 48#64) .full (leBytes128 v3) ∗
      ptsTo (c.slot + 64#64) .full (leBytes128 v4) ∗ ptsTo (c.slot + 80#64) .full (leBytes128 v5) ∗
      ptsTo (c.slot + 96#64) .full (leBytes64 v6) ∗
      ptsTo dst .full (leBytes128 v0) ∗ ptsTo (dst + 16#64) .full (leBytes128 v1) ∗
      ptsTo (dst + 32#64) .full (leBytes128 v2) ∗ ptsTo (dst + 48#64) .full (leBytes128 v3) ∗
      ptsTo (dst + 64#64) .full (leBytes128 v4) ∗ ptsTo (dst + 80#64) .full (leBytes128 v5) ∗
      ptsTo (dst + 96#64) .full (leBytes64 v6) ∗
      ptsToU64 (c.selfPtr + 0x50#64) .full bufPtr' ∗
      ptsToU64 (c.selfPtr + 0x58#64) .full (BitVec.ofNat 64 len + 1#64) ∗ F) ⊢
      c.retPost [.int .w64 0#64]) :
    (ptsTo c.slot .full (leBytes128 v0) ∗ ptsTo (c.slot + 16#64) .full (leBytes128 v1) ∗
      ptsTo (c.slot + 32#64) .full (leBytes128 v2) ∗ ptsTo (c.slot + 48#64) .full (leBytes128 v3) ∗
      ptsTo (c.slot + 64#64) .full (leBytes128 v4) ∗ ptsTo (c.slot + 80#64) .full (leBytes128 v5) ∗
      ptsTo (c.slot + 96#64) .full (leBytes64 v6) ∗
      ptsToUninit dst 16 ∗ ptsToUninit (dst + 16#64) 16 ∗
      ptsToUninit (dst + 32#64) 16 ∗ ptsToUninit (dst + 48#64) 16 ∗
      ptsToUninit (dst + 64#64) 16 ∗ ptsToUninit (dst + 80#64) 16 ∗
      ptsToUninit (dst + 96#64) 8 ∗
      ptsToU64 (c.selfPtr + 0x50#64) .full bufPtr' ∗
      ptsToU64 (c.selfPtr + 0x58#64) .full (BitVec.ofNat 64 len) ∗ F) ⊢
      c.wp 54 [.int .w64 c.selfPtr, .int .w64 (BitVec.ofNat 64 len)] := by
  prog_enter; prog_steps
  exact Entails.trans (by sep_perm) hcont

private theorem ss_tag7_copy_b54 (c : SSCtx E) (cap' : Nat) (bufPtr' : BitVec 64)
    (ch' : ProtoChainData) (sd : ProtoSessionData) (bs' : List (BitVec 8)) (pa' sa' : Nat)
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64)
    (hlt_cap : sd.receiverChains.length < cap') (hc63 : cap' < 2 ^ 63) (h104c63 : 104 * cap' < 2 ^ 63)
    (hbp_ne : bufPtr' ≠ 0#64) (hbp_al : bufPtr'.toNat % 8 = 0) (hbp_bd : bufPtr'.toNat + 104 * cap' ≤ 2 ^ 64)
    (hres : c.res = some ({ sd with receiverChains := sd.receiverChains ++ [ch'] }, bs'))
    (hpa : c.physOut ≤ pa') (hsa : c.slotsOut ≤ sa') :
    (ProtoChainOwn E.Block c.slot .full ch' ∗ ptsToUninit (c.slot + 104#64) 48 ∗
      SsWithoutRcOwn E.Block c.selfPtr sd ∗
      ptsToU64 (c.selfPtr + 0x48#64) .full (BitVec.ofNat 64 cap') ∗
      ptsToU64 (c.selfPtr + 0x50#64) .full bufPtr' ∗
      ptsToU64 (c.selfPtr + 0x58#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
      ProtoChainSliceOwn E.Block bufPtr' .full sd.receiverChains ∗
      ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length))
        (104 * (cap' - sd.receiverChains.length)) ∗
      E.Block bufPtr' (104 * cap') ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr
        (c.dataPtr + BitVec.ofNat 64 (c.bs.length - bs'.length)) bs' ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa' sa') ⊢
      c.wp 54 [.int .w64 c.selfPtr, .int .w64 (BitVec.ofNat 64 sd.receiverChains.length)] := by
  let dst := bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)
  have hdst_bd : dst.toNat + 104 ≤ 2 ^ 64 := by
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    dsimp only [dst]; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hrem_split : ptsToUninit dst (104 * (cap' - sd.receiverChains.length)) =
      (ptsToUninit dst 104 ∗ ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (sd.receiverChains.length + 1)))
        (104 * (cap' - (sd.receiverChains.length + 1)))) := by
    have h1 := AtomSep.ptsToUninit_add (addr := dst) (m := 104)
      (n := 104 * (cap' - (sd.receiverChains.length + 1))) (by omega)
    rw [show 104 + 104 * (cap' - (sd.receiverChains.length + 1)) = 104 * (cap' - sd.receiverChains.length) by omega] at h1
    rw [h1]; congr 1; dsimp only [dst]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
  have hmadd : bufPtr' + BitVec.ofNat 64 sd.receiverChains.length * 0x68#64 = dst := by
    dsimp only [dst]; have h64 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
    exact madd_104_eq bufPtr' sd.receiverChains.length (by omega)
  sep_rw [reloc_protoChain E.Block .full ch' c.slot dst hdst_bd]
  refine sepExists_sep_elim fun bs104 => ?_
  rw [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun h104len => ?_
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hcat⟩ := split_bytes_104 h104len
  have hsrc_sp : ptsTo c.slot .full bs104 =
      (ptsTo c.slot .full (leBytes128 (word128OfBytesLE c0 0)) ∗
       ptsTo (c.slot + 16#64) .full (leBytes128 (word128OfBytesLE c1 0)) ∗
       ptsTo (c.slot + 32#64) .full (leBytes128 (word128OfBytesLE c2 0)) ∗
       ptsTo (c.slot + 48#64) .full (leBytes128 (word128OfBytesLE c3 0)) ∗
       ptsTo (c.slot + 64#64) .full (leBytes128 (word128OfBytesLE c4 0)) ∗
       ptsTo (c.slot + 80#64) .full (leBytes128 (word128OfBytesLE c5 0)) ∗
       ptsTo (c.slot + 96#64) .full (leBytes64 (word64OfBytesLE c6 0))) := by
    rw [leBytes128_of_len16 hc0, leBytes128_of_len16 hc1, leBytes128_of_len16 hc2,
        leBytes128_of_len16 hc3, leBytes128_of_len16 hc4, leBytes128_of_len16 hc5,
        leBytes64_of_len8 hc6, ← ptsTo_chunks_104 c.slot .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6, ← hcat]
  have hdst_sp : ptsTo dst .full bs104 =
      (ptsTo dst .full (leBytes128 (word128OfBytesLE c0 0)) ∗
       ptsTo (dst + 16#64) .full (leBytes128 (word128OfBytesLE c1 0)) ∗
       ptsTo (dst + 32#64) .full (leBytes128 (word128OfBytesLE c2 0)) ∗
       ptsTo (dst + 48#64) .full (leBytes128 (word128OfBytesLE c3 0)) ∗
       ptsTo (dst + 64#64) .full (leBytes128 (word128OfBytesLE c4 0)) ∗
       ptsTo (dst + 80#64) .full (leBytes128 (word128OfBytesLE c5 0)) ∗
       ptsTo (dst + 96#64) .full (leBytes64 (word64OfBytesLE c6 0))) := by
    rw [leBytes128_of_len16 hc0, leBytes128_of_len16 hc1, leBytes128_of_len16 hc2,
        leBytes128_of_len16 hc3, leBytes128_of_len16 hc4, leBytes128_of_len16 hc5,
        leBytes64_of_len8 hc6, ← ptsTo_chunks_104 dst .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6, ← hcat]
  refine Entails.trans ?_ (ss_b54_memcpy_step c bufPtr' dst sd.receiverChains.length
    (word128OfBytesLE c0 0) (word128OfBytesLE c1 0) (word128OfBytesLE c2 0)
    (word128OfBytesLE c3 0) (word128OfBytesLE c4 0) (word128OfBytesLE c5 0) (word64OfBytesLE c6 0)
    ((ptsTo dst .full bs104 -∗ ProtoChainOwn E.Block dst .full ch') ∗
      ptsToUninit (c.slot + 104#64) 48 ∗ SsWithoutRcOwn E.Block c.selfPtr sd ∗
      ptsToU64 (c.selfPtr + 0x48#64) .full (BitVec.ofNat 64 cap') ∗
      ProtoChainSliceOwn E.Block bufPtr' .full sd.receiverChains ∗
      ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (sd.receiverChains.length + 1)))
        (104 * (cap' - (sd.receiverChains.length + 1))) ∗
      E.Block bufPtr' (104 * cap') ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr
        (c.dataPtr + BitVec.ofNat 64 (c.bs.length - bs'.length)) bs' ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa' sa') hmadd ?_)
  · sep_rw [hsrc_sp]; rw [hrem_split, uninit_chunks_104 dst hdst_bd]; sep_perm
  · dsimp only [SSCtx.retPost, SSCtx.postBody]; rw [hres]
    sep_rw [hsrc_sp.symm]
    sep_rw [hdst_sp.symm]
    sep_rw [AtomSep.sepImp_elim (P := ptsTo dst .full bs104 -∗ ProtoChainOwn E.Block dst .full ch')
      (Q := ptsTo dst .full bs104) (R := ProtoChainOwn E.Block dst .full ch') Entails.rfl]
    sep_rw [ptsTo_forget_bytes c.slot bs104 104 h104len]
    have hlen_add : BitVec.ofNat 64 sd.receiverChains.length + 1#64 =
        BitVec.ofNat 64 (sd.receiverChains ++ [ch']).length := by
      simp only [List.length_append, List.length_singleton, BitVec.ofNat_add]
    rw [hlen_add]
    have hsl_app := (protoChainSliceOwn_append E.Block .full sd.receiverChains ch' bufPtr'
      (by have : (2 : Nat) ^ 63 < 2 ^ 64 := (by decide); omega)).symm
    sep_rw [hsl_app]
    have hne_c : cap' ≠ 0 := by omega
    have hvec_pack : (ptsToU64 (c.selfPtr + 0x48#64) .full (BitVec.ofNat 64 cap') ∗
        ptsToU64 (c.selfPtr + 0x50#64) .full bufPtr' ∗
        ptsToU64 (c.selfPtr + 0x58#64) .full (BitVec.ofNat 64 (sd.receiverChains ++ [ch']).length) ∗
        ProtoChainSliceOwn E.Block bufPtr' .full (sd.receiverChains ++ [ch']) ∗
        ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (sd.receiverChains.length + 1)))
          (104 * (cap' - (sd.receiverChains.length + 1))) ∗
        E.Block bufPtr' (104 * cap')) ⊢
        VecProtoChainOwn E.Block (c.selfPtr + 0x48#64) .full (sd.receiverChains ++ [ch']) := by
      dsimp only [VecProtoChainOwn]
      refine Entails.trans ?_ (sepExists_intro _ cap')
      refine Entails.trans ?_ (sepExists_intro _ bufPtr')
      simp only [hne_c, ↓reduceIte, List.length_append, List.length_singleton,
        show (c.selfPtr + 0x48#64) + 8#64 = c.selfPtr + 0x50#64 by bv_omega,
        show (c.selfPtr + 0x48#64) + 16#64 = c.selfPtr + 0x58#64 by bv_omega]
      exact pure_sepConj_intro_left ⟨add_off_bound h344 (by decide), by omega, hc63, h104c63, hbp_ne, hbp_al, hbp_bd⟩
        (by sep_perm)
    sep_rw [hvec_pack]
    sep_rw [pack_session_with_rc E.Block c.selfPtr sd (sd.receiverChains ++ [ch']) h344]
    sep_rw [(uninit152_split_104_48 c.slot).symm]
    sep_rw [E.Heap_mono (pa := pa') (sa := sa') (pa' := c.physOut) (sa' := c.slotsOut) hpa hsa]
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left rfl Entails.rfl))
    sep_perm

private theorem ss_tag7_push_b53 (c : SSCtx E) (ch' : ProtoChainData) (sd : ProtoSessionData)
    (bs' : List (BitVec 8)) (pa sa : Nat)
    (hm : mergeChain c.depth .lengthDelimited emptyChain c.bs = some (ch', bs'))
    (hmax : ssMaxVecLen sd + c.bs.length ≤ E.lenCap)
    (hres' : c.res = some ({ sd with receiverChains := sd.receiverChains ++ [ch'] }, bs'))
    (hpa : E.ssFieldP c.depth sd 7 .lengthDelimited c.bs ≤ pa)
    (hsa : E.ssFieldS c.depth sd 7 .lengthDelimited c.bs ≤ sa)
    (hpout : c.physOut ≤ pa - E.ssFieldP c.depth sd 7 .lengthDelimited c.bs)
    (hsout : c.slotsOut ≤ sa - E.ssFieldS c.depth sd 7 .lengthDelimited c.bs) :
    (ProtoChainOwn E.Block c.slot .full ch' ∗ ptsToUninit (c.slot + 104#64) 48 ∗
      SessionStructureOwn E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr
        (c.dataPtr + BitVec.ofNat 64 (c.bs.length - bs'.length)) bs' ∗
      ptsTo c.dataPtr c.dq c.bs ∗
      E.Heap ((pa - E.chainMergeP .fresh c.depth .lengthDelimited emptyChain c.bs) + E.errPushP)
        ((sa - E.chainMergeS .fresh c.depth .lengthDelimited emptyChain c.bs) + E.errPushS)) ⊢
      c.wp 53 [.int .w64 c.selfPtr] := by
  have hfp7 : E.ssFieldP c.depth sd 7 .lengthDelimited c.bs =
      E.chainMergeP .fresh c.depth .lengthDelimited emptyChain c.bs + E.grow104P .any sd.receiverChains.length := rfl
  have hfs7 : E.ssFieldS c.depth sd 7 .lengthDelimited c.bs =
      E.chainMergeS .fresh c.depth .lengthDelimited emptyChain c.bs + E.grow104S .any sd.receiverChains.length := rfl
  sep_rw [unpack_session_rc E.Block c.selfPtr sd]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜c.selfPtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun h344 => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ VecProtoChainOwn E.Block (c.selfPtr + 0x48#64) .full sd.receiverChains ∗ _)
    (vecProtoChainOwn_elim fun cap bp h48b hle_c hc63 h104c63 hbp_ne hbp_al hbp_bd => ?_)
  rw [show (c.selfPtr + 0x48#64) + 8#64 = c.selfPtr + 0x50#64 by bv_omega,
      show (c.selfPtr + 0x48#64) + 16#64 = c.selfPtr + 0x58#64 by bv_omega]
  prog_steps_block
  by_cases hlen_eq : sd.receiverChains.length = cap
  · subst hlen_eq
    prog_branch_true by simp
    have hrc_lt : sd.receiverChains.length < E.lenCap := by
      have h1 : sd.receiverChains.length ≤ ssMaxVecLen sd := by unfold ssMaxVecLen; exact Nat.le_max_left _ _
      have hlen_pos : 0 < c.bs.length := by
        cases hbe : c.bs with
        | nil => rw [hbe] at hm; exact absurd hm (by simp [mergeChain, mergeLengthDelimited,
            CryptoVerification.LibsignalProtoCodec.decodeVarint, CryptoVerification.LibsignalProtoCodec.decodeVarintAux])
        | cons _ _ => simp
      omega
    by_cases hc0 : sd.receiverChains.length = 0
    · have hnil : sd.receiverChains = [] := List.eq_nil_of_length_eq_zero hc0
      have hcap0 : ptsToU64 (c.selfPtr + 0x48#64) .full (BitVec.ofNat 64 sd.receiverChains.length) =
          ptsToU64 (c.selfPtr + 0x48#64) .full 0#64 := by rw [hc0]
      have hemp0 : (if sd.receiverChains.length = 0 then AtomSep.emp else
          ProtoChainSliceOwn E.Block bp .full sd.receiverChains ∗
          ptsToUninit (bp + BitVec.ofNat 64 (104 * sd.receiverChains.length))
            (104 * (sd.receiverChains.length - sd.receiverChains.length)) ∗
          E.Block bp (104 * sd.receiverChains.length)) = AtomSep.emp := by simp [hc0]
      rw [hemp0]
      prog_enter; prog_steps
      refine wpProgOps_call_ext_gpr0 (xs := [c.selfPtr + 0x48#64])
        (F := ProtoChainOwn E.Block c.slot .full ch' ∗ ptsToUninit (c.slot + 104#64) 48 ∗
          SsWithoutRcOwn E.Block c.selfPtr sd ∗
          ptsToU64 (c.selfPtr + 0x58#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
          ProstBufCursorOwn c.bufPtrPtr c.slicePtr
            (c.dataPtr + BitVec.ofNat 64 (c.bs.length - bs'.length)) bs' ∗
          ptsTo c.dataPtr c.dq c.bs)
        rfl (ss_ext_grow_fresh c .any (c.selfPtr + 0x48#64) bp
          ((pa - E.chainMergeP .fresh c.depth .lengthDelimited emptyChain c.bs) + E.errPushP)
          ((sa - E.chainMergeS .fresh c.depth .lengthDelimited emptyChain c.bs) + E.errPushS)
          (add_off_bound h344 (off := 0x48) (sz := 16) (by decide))
          (by rw [hfp7, hc0] at hpa; omega) (by rw [hfs7, hc0] at hsa; omega)) rfl rfl ?_ ?_
      · rw [show (c.selfPtr + 0x48#64) + 8#64 = c.selfPtr + 0x50#64 by bv_omega, ← hcap0]
        refine Entails.trans (Entails.trans (by sep_perm : _ ⊢ AtomSep.emp ∗ _)
          (AtomSep.sepConj_elim_right _ _)) ?_
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl)); sep_perm
      · refine sepExists_sep_elim fun newBuf => ?_
        rw [AtomSep.sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hnb_ne, hnb_al16, _, hnb_bd⟩ => ?_
        prog_steps_block
        rw [show (c.selfPtr + 0x48#64) + 8#64 = c.selfPtr + 0x50#64 by bv_omega]
        have hrem4_eq : ptsToUninit newBuf 416 =
            ptsToUninit (newBuf + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (4 - sd.receiverChains.length)) := by
          rw [hc0]; simp
        have hnil_sl : ProtoChainSliceOwn E.Block newBuf .full sd.receiverChains = AtomSep.emp := by rw [hnil]; rfl
        rw [hrem4_eq]
        refine Entails.trans ?_ (ss_tag7_copy_b54 c 4 newBuf ch' sd bs'
          ((pa - E.chainMergeP .fresh c.depth .lengthDelimited emptyChain c.bs) + E.errPushP - E.grow104P .any 0)
          ((sa - E.chainMergeS .fresh c.depth .lengthDelimited emptyChain c.bs) + E.errPushS - E.grow104S .any 0)
          h344 (by omega) (by decide) (by decide) hnb_ne (by omega) (by omega) hres'
          (by rw [hfp7, hc0] at hpout; omega) (by rw [hfs7, hc0] at hsout; omega))
        rw [hnil_sl]; sep_perm
    · simp only [hc0, ↓reduceIte]
      have hlc := E.lenCap_le; have hcap_val : PROTO_LEN_CAP = 67108864 := rfl
      have h63 : (2 : Nat) ^ 63 = 9223372036854775808 := rfl
      let cap := sd.receiverChains.length
      let newCap := rawVecGrowOneCap cap
      have hnc_gt : cap < newCap := by dsimp only [newCap, rawVecGrowOneCap, Nat.max]; omega
      have hnc_le : newCap ≤ 2 * 67108864 := by dsimp only [newCap, rawVecGrowOneCap, Nat.max]; omega
      have hnc63 : newCap < 2 ^ 63 := by omega
      have h104nc63 : 104 * newCap < 2 ^ 63 := by omega
      have h104_bd : 104 * sd.receiverChains.length ≤ 2 ^ 64 := by
        have h64 : (2 : Nat) ^ 63 < 2 ^ 64 := (by decide); omega
      sep_rw [relocAny_chainSlice E.Block .full sd.receiverChains h104_bd bp]
      refine sepExists_sep_elim fun sliceBs => sepExists_sep_elim fun Hslice => ?_
      rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hsLen, hsRestore⟩ => ?_
      have hrem_eq : ptsToUninit (bp + BitVec.ofNat 64 (104 * sd.receiverChains.length))
          (104 * (sd.receiverChains.length - sd.receiverChains.length)) =
          ptsToUninit (bp + BitVec.ofNat 64 sliceBs.length) (104 * cap - sliceBs.length) := by
        dsimp only [cap]; rw [hsLen, Nat.sub_self, Nat.mul_zero, Nat.sub_self]
      rw [hrem_eq]
      prog_enter; prog_steps
      refine wpProgOps_call_ext_gpr0 (xs := [c.selfPtr + 0x48#64])
        (F := Hslice ∗ ProtoChainOwn E.Block c.slot .full ch' ∗ ptsToUninit (c.slot + 104#64) 48 ∗
          SsWithoutRcOwn E.Block c.selfPtr sd ∗
          ptsToU64 (c.selfPtr + 0x58#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
          ProstBufCursorOwn c.bufPtrPtr c.slicePtr
            (c.dataPtr + BitVec.ofNat 64 (c.bs.length - bs'.length)) bs' ∗
          ptsTo c.dataPtr c.dq c.bs)
        rfl (ss_ext_grow_grow c .any (c.selfPtr + 0x48#64) bp sliceBs cap
          ((pa - E.chainMergeP .fresh c.depth .lengthDelimited emptyChain c.bs) + E.errPushP)
          ((sa - E.chainMergeS .fresh c.depth .lengthDelimited emptyChain c.bs) + E.errPushS)
          (add_off_bound h344 (off := 0x48) (sz := 16) (by decide)) (by dsimp [cap]; omega)
          (by dsimp [cap]; omega) (fun h => nomatch h) hbp_ne (by dsimp [cap]; omega)
          (by rw [hfp7] at hpa; dsimp [cap]; omega) (by rw [hfs7] at hsa; dsimp [cap]; omega)) rfl rfl ?_ ?_
      · rw [show (c.selfPtr + 0x48#64) + 8#64 = c.selfPtr + 0x50#64 by bv_omega]
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl)); sep_perm
      · refine sepExists_sep_elim fun newBuf => ?_
        rw [AtomSep.sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hnb_ne, hnb_al16, _, hnb_bd⟩ => ?_
        prog_steps_block
        rw [show (c.selfPtr + 0x48#64) + 8#64 = c.selfPtr + 0x50#64 by bv_omega]
        have hrem'_eq : ptsToUninit (newBuf + BitVec.ofNat 64 sliceBs.length) (104 * newCap - sliceBs.length) =
            ptsToUninit (newBuf + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (newCap - sd.receiverChains.length)) := by
          rw [hsLen]; congr 1; dsimp [newCap, cap]; omega
        rw [hrem'_eq]
        refine Entails.trans ?_ (ss_tag7_copy_b54 c newCap newBuf ch' sd bs'
          ((pa - E.chainMergeP .fresh c.depth .lengthDelimited emptyChain c.bs) + E.errPushP - E.grow104P .any cap)
          ((sa - E.chainMergeS .fresh c.depth .lengthDelimited emptyChain c.bs) + E.errPushS - E.grow104S .any cap)
          h344 (by dsimp [cap] at *; omega) hnc63 h104nc63 hnb_ne (by omega) (by omega) hres'
          (by rw [hfp7] at hpout; dsimp [cap]; omega) (by rw [hfs7] at hsout; dsimp [cap]; omega))
        sep_rw [hsRestore newBuf (by dsimp [newCap, cap] at *; omega)]; sep_perm
  · have hlt_c : sd.receiverChains.length < cap := by omega
    have hc_ne : cap ≠ 0 := by omega
    prog_branch_false by
      rw [Bool.eq_false_iff]; intro heq
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      have h63 : (2 : Nat) ^ 63 = 9223372036854775808 := rfl
      have hbv : BitVec.ofNat 64 sd.receiverChains.length = BitVec.ofNat 64 cap := by simpa using heq
      have htn := congrArg BitVec.toNat hbv
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn
      exact hlen_eq htn
    simp only [hc_ne, ↓reduceIte]
    exact Entails.trans (by sep_perm)
      (ss_tag7_copy_b54 c cap bp ch' sd bs'
        ((pa - E.chainMergeP .fresh c.depth .lengthDelimited emptyChain c.bs) + E.errPushP)
        ((sa - E.chainMergeS .fresh c.depth .lengthDelimited emptyChain c.bs) + E.errPushS)
        h344 hlt_c hc63 h104c63 hbp_ne hbp_al hbp_bd hres'
        (by rw [hfp7] at hpout; omega) (by rw [hfs7] at hsout; omega))

private theorem ss_arm_tag7_b28 (c : SSCtx E) (wt : WireType) (x2 x4 : BitVec 64)
    (sd : ProtoSessionData) (pa sa : Nat)
    (hpl : ProtocolPlacementCore pl) (hchain : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hx4 : x4.truncate 32 = BitVec.ofNat 32 c.depth)
    (hd32 : c.depth < 2 ^ 32) (hbs_cap : c.bs.length ≤ E.lenCap)
    (hmax : ssMaxVecLen sd + c.bs.length ≤ E.lenCap)
    (hres : c.res = mergeSessionStructureField c.depth sd 7 wt c.bs)
    (hpa : E.ssFieldP c.depth sd 7 wt c.bs ≤ pa) (hsa : E.ssFieldS c.depth sd 7 wt c.bs ≤ sa)
    (hpout : c.physOut ≤ pa - E.ssFieldP c.depth sd 7 wt c.bs)
    (hsout : c.slotsOut ≤ sa - E.ssFieldS c.depth sd 7 wt c.bs) :
    (ptsTo (ssSymAddr pl 8) .discarded (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) ∗
      ptsToUninit c.slot 152 ∗ SessionStructureOwn E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa) ⊢
      c.wp 28 [.int .w64 c.selfPtr, .int .w64 x2, .int .w64 c.bufPtrPtr, .int .w64 x4, .int .w64 (c.ab 0 + 176#64)] := by
  have ⟨hep, hes⟩ := E.err_sum_eq
  prog_steps_block
  by_cases hwt : wt = .lengthDelimited
  · subst hwt
    have h32 : (x2.truncate 32 &&& 0xff#32) = 2#32 := by have h8 : x2.truncate 8 = 2#8 := hx2; bv_solve
    prog_branch_false by simp [h32]
    have hro128 : ptsTo (ssSymAddr pl 8) .discarded (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) =
        ptsTo (ssSymAddr pl 8) .discarded (leBytes128 (vecNoneNicheWord ++ 0#64)) := rfl
    rw [uninit152_split_104_48 c.slot, uninit104_to_init_chunks c.slot,
        AtomSep.ptsToUninit_add (addr := c.slot) (m := 8) (n := 8) (by decide),
        AtomSep.ptsToUninit_add (addr := c.slot + 16#64) (m := 8) (n := 8) (by decide),
        AtomSep.ptsToUninit_add (addr := c.slot + 32#64) (m := 8) (n := 8) (by decide),
        AtomSep.ptsToUninit_add (addr := c.slot + 48#64) (m := 8) (n := 8) (by decide),
        hro128]
    prog_enter; prog_steps
    prog_materialize (c.slot + 80#64)
    intro tail24 ht24
    have hro_eq : leBytes128 (vecNoneNicheWord ++ 0#64) = leBytes64 0#64 ++ leBytes64 vecNoneNicheWord := by decide
    rw [hro_eq]
    have hsl104 : c.slot.toNat + 104 ≤ 2 ^ 64 := by
      have := c.hslot; omega
    have hpack := pack_empty_chain_of_u64s E.Block c.slot hsl104 tail24 ht24
    simp only [show (c.slot + 16#64) + 8#64 = c.slot + 24#64 by bv_omega,
               show (c.slot + 32#64) + 8#64 = c.slot + 40#64 by bv_omega,
               show (c.slot + 48#64) + 8#64 = c.slot + 56#64 by bv_omega] at hpack ⊢
    have hfp7 : E.ssFieldP c.depth sd 7 .lengthDelimited c.bs =
        E.chainMergeP .fresh c.depth .lengthDelimited emptyChain c.bs + E.grow104P .any sd.receiverChains.length := rfl
    have hfs7 : E.ssFieldS c.depth sd 7 .lengthDelimited c.bs =
        E.chainMergeS .fresh c.depth .lengthDelimited emptyChain c.bs + E.grow104S .any sd.receiverChains.length := rfl
    refine wpProgOps_call_ext_gpr1
      (xs := [2#64, c.slot, c.bufPtrPtr, BitVec.zeroExtend 64 (x4.truncate 32)])
      (F := ptsToUninit (c.slot + 104#64) 48 ∗ SessionStructureOwn E.Block c.selfPtr .full sd)
      rfl (ss_ext_chain_merge c .fresh .lengthDelimited 2#64 c.slot
        (BitVec.zeroExtend 64 (x4.truncate 32)) emptyChain pa sa
        hpl hchain hrt rfl (bv_zext32_trunc32 x4 hx4)
        hd32 hbs_cap (by simp [emptyChain]; exact hbs_cap)
        (by rw [hfp7] at hpa; omega) (by rw [hfs7] at hsa; omega)) rfl rfl ?_ ?_
    · refine Entails.trans (Entails.trans (by sep_perm : _ ⊢
        ptsTo (ssSymAddr pl 8) .discarded (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) ∗ _)
        (AtomSep.sepConj_elim_right _ _)) ?_
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
      sep_rw [hpack]; sep_perm
    · intro r0; rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
      rcases hm : mergeChain c.depth .lengthDelimited emptyChain c.bs with _ | ⟨ch', bs'⟩
      · simp only [List.headD]
        refine sepExists_sep_elim fun chErr => ?_
        refine Entails.trans (sepConj_mono_left _
            (Entails.trans (by sep_perm : _ ⊢ ProstDecodeErrLeOwn E.Block 2 r0 ∗ _)
              (sepConj_mono_left _ (prostDecodeErrLe_peek_nz E.Block 2 r0)))) ?_
        rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
        refine pure_sepConj_elim_left fun hnz => ?_
        prog_steps_block; prog_branch_false
        exact Entails.trans (by sep_perm)
          (ss_tag7_drop_b30 c r0 chErr sd
            ((pa - E.chainMergeP .fresh c.depth .lengthDelimited emptyChain c.bs) + E.errPushP)
            ((sa - E.chainMergeS .fresh c.depth .lengthDelimited emptyChain c.bs) + E.errPushS)
            hpl halloc hrt
            (by rw [hres]; dsimp only [mergeSessionStructureField]; rw [hm]; rfl)
            (by rw [hfp7] at hpout; omega) (by rw [hfs7] at hsout; omega))
      · simp only [List.headD]
        rw [AtomSep.sepConj_assoc]
        refine pure_sepConj_elim_left fun hr0 => ?_
        subst hr0; prog_steps_block
        sep_rw [protoChainModeOwn_to_own .fresh E.Block c.slot .full ch']
        exact Entails.trans (by sep_perm)
          (ss_tag7_push_b53 c ch' sd bs' pa sa hm hmax
            (by rw [hres]; dsimp only [mergeSessionStructureField]; rw [hm]; rfl)
            hpa hsa hpout hsout)
  · prog_branch_true by
      simp only [bne_iff_ne]; intro heq
      exact hwt (wt_eq_lengthDelimited_of_eq2 hx2 heq)
    have hnone : c.res = none := by
      rw [hres]; dsimp only [mergeSessionStructureField, mergeChain, mergeLengthDelimited]; simp [hwt]
    have hpe : E.errP ≤ E.ssFieldP c.depth sd 7 wt c.bs := by
      dsimp only [ProtoMergeEnv.ssFieldP, ProtoMergeEnv.chainMergeP, genDelimitedCost]; simp [hwt]
    have hse : E.errS ≤ E.ssFieldS c.depth sd 7 wt c.bs := by
      dsimp only [ProtoMergeEnv.ssFieldS, ProtoMergeEnv.chainMergeS, genDelimitedCost]; simp [hwt]
    refine Entails.trans (Entails.trans (by sep_perm : _ ⊢
      ptsTo (ssSymAddr pl 8) .discarded (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) ∗ _)
      (AtomSep.sepConj_elim_right _ _)) ?_
    refine Entails.trans ?_ (ss_wp_elim_bupd c 49 _)
    sep_rw [ptsTo_forget_cursor c.bufPtrPtr c.slicePtr c.dataPtr c.bs]
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    rw [uninit152_split_104_48 c.slot, uninit48_split_8_1_1_38 (c.slot + 104#64)]
    prog_enter; prog_steps
    rw [show c.ab 0 + 112#64 = c.slot + 104#64 by dsimp only [SSCtx.slot]; bv_omega]
    prog_materialize ((c.slot + 104#64) + 10#64)
    intro pad38 h38
    have hkb48 : (ptsTo (c.slot + 104#64) .full (leBytes64 0x8000000000000006#64) ∗
        ptsTo ((c.slot + 104#64) + 8#64) .full [x2.truncate 8] ∗
        ptsTo ((c.slot + 104#64) + 9#64) .full [2#8] ∗
        ptsTo ((c.slot + 104#64) + 10#64) .full pad38) =
        ptsTo (c.slot + 104#64) .full (leBytes64 0x8000000000000006#64 ++ [x2.truncate 8, 2#8] ++ pad38) :=
      ptsTo_join_wt_pad38 (c.slot + 104#64) 0x8000000000000006#64 (x2.truncate 8) 2#8 pad38 h38
    have hkva : (c.slot + 104#64).toNat + 48 ≤ 2 ^ 64 := by
      have := c.hslot
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      rw [BitVec.toNat_add, show (104#64 : BitVec 64).toNat = 104 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    have hno : ProstKindNonOwning (leBytes64 0x8000000000000006#64 ++ [x2.truncate 8, 2#8] ++ pad38) := by
      rw [List.append_assoc]
      exact LibsignalBinary.Proofs.Protocol.SessionMerge1.prostKindNonOwning_of_word _
        (by simp [h38]) (k := 6) (by decide) (by decide)
    refine wpProgOps_call_ext_gpr1 (xs := [c.slot + 104#64])
      (F := ptsToUninit c.slot 104 ∗ SessionStructureOwn E.Block c.selfPtr .full sd ∗
        ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs)
      rfl (ss_ext_err_from c (c.slot + 104#64)
        (leBytes64 0x8000000000000006#64 ++ [x2.truncate 8, 2#8] ++ pad38) pa sa
        (by simp [leBytes64, h38]) hkva hno (by omega) (by omega)) rfl rfl ?_ ?_
    · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
      sep_rw [hkb48]; sep_perm
    · intro boxPtr; rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
      simp only [List.headD]
      have h104_8 : ptsToUninit c.slot 104 = ptsToUninit c.slot 8 ∗ ptsToUninit (c.slot + 8#64) 96 :=
        AtomSep.ptsToUninit_add (addr := c.slot) (m := 8) (n := 96) (by decide)
      rw [h104_8]
      prog_steps_block; prog_steps_block
      refine Entails.trans ?_ (ss_wp_elim_bupd c 104 _)
      sep_rw [ptsTo_forget_bytes (c.slot + 104#64)
        (leBytes64 0x8000000000000006#64 ++ [x2.truncate 8, 2#8] ++ pad38) 48 (by simp [leBytes64, h38])]
      have h144 : (ptsToUninit (c.slot + 8#64) 96 ∗ ptsToUninit (c.slot + 104#64) 48) =
          ptsToUninit (c.slot + 8#64) 144 := by
        have h := (AtomSep.ptsToUninit_add (addr := c.slot + 8#64) (m := 96) (n := 48) (by decide)).symm
        rwa [show (c.slot + 8#64) + 96#64 = c.slot + 104#64 by bv_omega] at h
      sep_rw [h144]
      exact Entails.trans (Entails.trans (by sep_perm)
        (ss_b104_err c sd boxPtr _ 0 0 (pa - E.err72P) (sa - E.err72S) []
          ⟨ssSymAddr pl 2, 16#64, ssSymAddr pl 20, 15#64⟩ hnone hno (by decide)
          (Or.inl ⟨rfl, rfl, by decide, by omega, by omega⟩))) (AtomSep.bupd_intro _)

/-! ### Tag 14 (`pending_kyber_pre_key`, `B15..B20, B52, B56..B59, B64..B68, B73..B94, B139..B140, B143, B145, B147, B151..B153, B160..B162`) -/

open CryptoVerification.LibsignalProtoCodec (decodeKey)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (ofNat64_toNat)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (mergePendingKyberField_some_drop)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (
  emptyPendingKyber decodeSubmessageLoop mergePendingKyberField)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  decodeKey_none_of_hi32 decodeKey_none_of_wt_ge6 decodeKey_none_of_tag0 decodeKey_some_of_valid)
open LibsignalBinary.Proofs.Protocol.SessionMerge3a (decodeVarint_len_drop)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (proto_cap_lt64)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (
  ptsTo_sub_cons_u8 ptsTo_sub_last_u8 fast1_cursor_advance_u64
  slice_varint_cursor_advance_u64 pack_cursor_u64 pack_empty_vec_u8 decodeKey_none_of_varint_none)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (genLoopCost)

private abbrev PkbOwn (c : SSCtx E) (sd : ProtoSessionData) (pkb : ProtoPendingKyberData)
    (pad : List (BitVec 8)) : SepProp :=
  SsWithoutPkbOwn E.Block c.selfPtr sd ∗
  RustVecU8Own E.Block (c.selfPtr + 0x128#64) .full pkb.ciphertext ∗
  ptsToU32 (c.selfPtr + 0x140#64) .full pkb.preKeyId ∗
  ptsTo (c.selfPtr + 0x144#64) .full pad

private abbrev PkbState (c : SSCtx E) (sd : ProtoSessionData) (pkb : ProtoPendingKyberData)
    (pad cur : List (BitVec 8)) (pa sa : Nat) : SepProp :=
  ptsToUninit c.slot 152 ∗ PkbOwn c sd pkb pad ∗
  ProstBufCursorOwn c.bufPtrPtr c.slicePtr
    (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur.length)) cur ∗
  ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa

private theorem pkb_b153_err (c : SSCtx E) (sd : ProtoSessionData) (pad : List (BitVec 8))
    (errPtr mPtr fPtr : BitVec 64) (pkb : ProtoPendingKyberData) (errP0 errS0 : Nat)
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : pad.length = 4) (hres : c.res = none)
    (hpa : c.physOut + E.errPushP ≤ errP0) (hsa : c.slotsOut + E.errPushS ≤ errS0) :
    (ptsToU64 c.slot .full errPtr ∗ ptsToUninit (c.slot + 8#64) 144 ∗ PkbOwn c sd pkb pad ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 errP0 errS0) ⊢
      c.wp 153 [.int .w64 mPtr, .int .w64 fPtr] := by
  dsimp only [ProstDecodeErr0Own]
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ kb, ⌜ProstKindNonOwning kb⌝ ∗ ProstDecodeErrorInnerOwn E.Block errPtr kb 0 []) ∗ _) ?_
  refine sepExists_sep_elim fun kb => ?_
  rw [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun hno => ?_
  let ent : ProstStackEntry := ⟨mPtr, 18#64, fPtr, 10#64⟩
  prog_enter; prog_steps
  refine wpProgOps_call_ext_gpr0 (xs := [c.slot, mPtr, 18#64, fPtr, 10#64])
    (F := ptsToUninit (c.slot + 8#64) 144 ∗ PkbOwn c sd pkb pad ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs)
    rfl (ss_ext_err_push c 0 1 errPtr kb 0 [] ent errP0 errS0
      (by decide) (Or.inl ⟨rfl, rfl, by decide, by omega, by omega⟩)) rfl rfl ?_ ?_
  · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl)); sep_perm
  · prog_steps_block
    refine Entails.trans ?_ (ss_wp_elim_bupd c 71 _)
    sep_rw [ptsTo_forget_u64 c.slot errPtr]
    sep_rw [(uninit152_split_8_144 c.slot).symm]
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    simp only [↓reduceIte]
    refine Entails.trans ?_ (ss_b71_err c { sd with pendingKyberPreKey := some pkb } errPtr kb
      4 1 (errP0 - E.errPushP) (errS0 - E.errPushS) [ent] hres hno (by simp)
      (Or.inr ⟨rfl, by decide, by omega, by omega⟩))
    dsimp only [PkbOwn]
    sep_rw [pack_session_with_pkb E.Block c.selfPtr sd pkb pad h344 hpad4]; sep_perm

private theorem pkb_b89_tag2 (c : SSCtx E) (sd : ProtoSessionData) (pad : List (BitVec 8))
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : pad.length = 4)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (targetRem : Nat) (d1 : BitVec 64) (wt : WireType) (tag : Nat) (key : BitVec 64)
    (pkb : ProtoPendingKyberData) (cur1 : List (BitVec 8)) (pa sa : Nat) (htag2 : tag = 2)
    (hwt_bv : (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32)).truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hbp_ge : E.bytesP wt cur1 ≤ pa) (hbs_ge : E.bytesS wt cur1 ≤ sa)
    (herr_field : mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = none →
      c.res = none ∧ c.physOut + E.pkbFieldP pkb tag wt cur1 ≤ pa ∧
        c.slotsOut + E.pkbFieldS pkb tag wt cur1 ≤ sa)
    (hcont : ∀ (pkb1 : ProtoPendingKyberData) (cur2 : List (BitVec 8)) (pa1 sa1 : Nat),
      mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = some (pkb1, cur2) →
      cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) → cur2.length ≤ cur1.length →
      pa - E.pkbFieldP pkb tag wt cur1 ≤ pa1 → sa - E.pkbFieldS pkb tag wt cur1 ≤ sa1 →
      PkbState c sd pkb1 pad cur2 pa1 sa1 ⊢
        c.wp 75 [.int .w64 c.selfPtr, .int .w64 c.bufPtrPtr, .int .w64 d1, .int .w64 (BitVec.ofNat 64 targetRem)]) :
    PkbState c sd pkb pad cur1 pa sa ⊢
      c.wp 89 [.int .w64 c.selfPtr, .int .w64 c.bufPtrPtr, .int .w64 (key &&& 7#64),
        .int .w64 d1, .int .w64 (BitVec.ofNat 64 targetRem)] := by
  dsimp only [PkbState, PkbOwn]
  have hwt8 : (key &&& 7#64).truncate 8 = BitVec.ofNat 8 wt.toNat := by
    have htr : (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32)).truncate 8 = (key &&& 7#64).truncate 8 := by bv_solve
    rw [← htr]; exact hwt_bv
  prog_enter; prog_steps
  refine wpProgOps_call_ext_gpr1
    (xs := [BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32), c.selfPtr + 0x128#64, c.bufPtrPtr])
    (F := ptsToUninit c.slot 152 ∗ SsWithoutPkbOwn E.Block c.selfPtr sd ∗
      ptsToU32 (c.selfPtr + 0x140#64) .full pkb.preKeyId ∗ ptsTo (c.selfPtr + 0x144#64) .full pad)
    rfl (ss_ext_bytes_merge c wt (key &&& 7#64) (c.selfPtr + 0x128#64) pkb.ciphertext cur1 pa sa
      hwt8 hcur1_le hcur1_drop hbs_cap hbnd hbp_ge hbs_ge) rfl rfl ?_ ?_
  · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl)); sep_perm
  · intro r0; rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
    rcases hm : mergeBytes wt cur1 with _ | ⟨vNew, cur2⟩
    · simp only [List.headD]
      refine Entails.trans (sepConj_mono_left _
          (Entails.trans (by sep_perm : _ ⊢ ProstDecodeErr0Own E.Block r0 ∗ _)
            (sepConj_mono_left _ (err0_peek_nz E.Block r0)))) ?_
      rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun hnz => ?_
      have hmf_n : mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = none := by
        rw [htag2]; simp [mergePendingKyberField, hm]
      obtain ⟨hres, hpo, hso⟩ := herr_field hmf_n
      rw [htag2] at hpo hso; simp only [ProtoMergeEnv.pkbFieldP, ProtoMergeEnv.pkbFieldS] at hpo hso
      prog_steps_block; prog_branch_false by simp [hnz]
      rw [uninit152_split_8_144 c.slot]
      prog_steps_block; prog_steps_block
      refine Entails.trans ?_
        (pkb_b153_err c sd pad r0 (ssSymAddr pl 29) (ssSymAddr pl 31) pkb
          (pa - E.bytesP wt cur1 + E.errPushP) (sa - E.bytesS wt cur1 + E.errPushS)
          h344 hpad4 hres (by omega) (by omega))
      dsimp only [PkbOwn]; sep_perm
    · simp only [List.headD]
      rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hr0, hcur2_le, hcur2_drop⟩ => ?_
      subst hr0; prog_steps_block; prog_steps_block
      have hmf_s : mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = some ({ pkb with ciphertext := vNew }, cur2) := by
        rw [htag2]; simp [mergePendingKyberField, hm]
      obtain ⟨k, _, hk⟩ := mergePendingKyberField_some_drop hmf_s
      have hcur2_le1 : cur2.length ≤ cur1.length := by rw [hk, List.length_drop]; omega
      refine Entails.trans ?_
        (hcont { pkb with ciphertext := vNew } cur2 (pa - E.bytesP wt cur1) (sa - E.bytesS wt cur1)
          hmf_s hcur2_le hcur2_drop hcur2_le1
          (by rw [htag2]; simp only [ProtoMergeEnv.pkbFieldP]; omega)
          (by rw [htag2]; simp only [ProtoMergeEnv.pkbFieldS]; omega))
      dsimp only [PkbState, PkbOwn]; sep_perm

private theorem pkb_b84_dispatch (c : SSCtx E) (sd : ProtoSessionData) (pad : List (BitVec 8))
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : pad.length = 4) (hd32 : c.depth < 2 ^ 32)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (targetRem : Nat) (d1 : BitVec 64) (hd1_eq : d1.truncate 32 = BitVec.ofNat 32 (c.depth - 1))
    (fuel : Nat) (key : BitVec 64) (pkb : ProtoPendingKyberData) (b0 : BitVec 8)
    (rest cur1 : List (BitVec 8)) (pa sa : Nat)
    (hnot_le : ¬ (b0 :: rest).length ≤ targetRem) (hdv : decodeVarint (b0 :: rest) = some (key, cur1))
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hpa_in : genLoopCost (mergePendingKyberField (c.depth - 1)) E.pkbFieldP E.errP targetRem (fuel + 1) pkb (b0 :: rest) ≤ pa)
    (hsa_in : genLoopCost (mergePendingKyberField (c.depth - 1)) E.pkbFieldS E.errS targetRem (fuel + 1) pkb (b0 :: rest) ≤ sa)
    (hpa_ve : E.errP ≤ pa) (hsa_ve : E.errS ≤ sa)
    (herr_out : decodeSubmessageLoop (mergePendingKyberField (c.depth - 1)) targetRem (fuel + 1) pkb (b0 :: rest) = none →
      c.res = none ∧
      c.physOut ≤ pa - genLoopCost (mergePendingKyberField (c.depth - 1)) E.pkbFieldP E.errP targetRem (fuel + 1) pkb (b0 :: rest) ∧
      c.slotsOut ≤ sa - genLoopCost (mergePendingKyberField (c.depth - 1)) E.pkbFieldS E.errS targetRem (fuel + 1) pkb (b0 :: rest))
    (hcontinue : ∀ (tag : Nat) (wt : WireType) (pkb1 : ProtoPendingKyberData) (cur2 : List (BitVec 8)) (pa1 sa1 : Nat),
      decodeKey (b0 :: rest) = some ((tag, wt), cur1) →
      mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = some (pkb1, cur2) →
      cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) → cur2.length ≤ cur1.length →
      pa - E.pkbFieldP pkb tag wt cur1 ≤ pa1 → sa - E.pkbFieldS pkb tag wt cur1 ≤ sa1 →
      PkbState c sd pkb1 pad cur2 pa1 sa1 ⊢
        c.wp 75 [.int .w64 c.selfPtr, .int .w64 c.bufPtrPtr, .int .w64 d1, .int .w64 (BitVec.ofNat 64 targetRem)]) :
    PkbState c sd pkb pad cur1 pa sa ⊢
      c.wp 84 [.int .w64 c.selfPtr, .int .w64 c.bufPtrPtr, .int .w64 key,
        .int .w64 d1, .int .w64 (BitVec.ofNat 64 targetRem)] := by
  have ⟨hep, hes⟩ := E.err_sum_eq
  dsimp only [PkbState, PkbOwn]
  prog_steps_block
  by_cases hhi : (key >>> 32 != 0#64) = true
  · prog_branch_true by exact hhi
    have hdk : decodeKey (b0 :: rest) = none := decodeKey_none_of_hi32 hdv hhi
    obtain ⟨hloop_n, hcostP⟩ := genLoopCost_of_decodeKey_none (mergePendingKyberField (c.depth - 1)) E.pkbFieldP E.errP targetRem fuel pkb (b0 :: rest) hnot_le hdk
    obtain ⟨_, hcostS⟩ := genLoopCost_of_decodeKey_none (mergePendingKyberField (c.depth - 1)) E.pkbFieldS E.errS targetRem fuel pkb (b0 :: rest) hnot_le hdk
    obtain ⟨hres, hpo, hso⟩ := herr_out hloop_n
    rw [hcostP] at hpo; rw [hcostS] at hso
    refine Entails.trans ?_ (ss_wp_elim_bupd c 143 _)
    sep_rw [ptsTo_forget_cursor c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur1.length)) cur1]
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    rw [uninit152_split_48_104 c.slot, uninit48_split_8_8_32 c.slot]
    prog_steps_block; prog_steps_block
    have h16 := ptsTo_append (addr := c.slot) (dq := .full)
      (bs1 := leBytes64 0x8000000000000004#64) (bs2 := leBytes64 key) (by simp [leBytes64])
    rw [AtomSep.length_leBytes64] at h16
    refine Entails.trans ?_ (ss_b70_err c { sd with pendingKyberPreKey := some pkb }
      (leBytes64 0x8000000000000004#64 ++ leBytes64 key) 32 pa sa hres (by simp [leBytes64])
      (fun pad32 h32 => by
        rw [List.append_assoc]
        exact LibsignalBinary.Proofs.Protocol.SessionMerge1.prostKindNonOwning_of_word _
          (by simp [leBytes64, h32]) (k := 4) (by decide) (by decide))
      (by omega) (by omega))
    dsimp only [Val.encodeLE, ptsToU64]
    sep_rw [pack_session_with_pkb E.Block c.selfPtr sd pkb pad h344 hpad4]
    rw [show (leBytes64 0x8000000000000004#64 ++ leBytes64 key).length = 16 by simp [leBytes64]]
    sep_rw [← h16]; sep_perm
  · have hhi_f : (key >>> 32 != 0#64) = false := Bool.eq_false_iff.mpr hhi
    prog_branch_false by exact hhi_f
    prog_steps_block
    by_cases hwt6 : 6#64 ≤ (key &&& 7#64)
    · prog_branch_true by simp [BitVec.ule, BitVec.le_def] at hwt6 ⊢; omega
      have hdk : decodeKey (b0 :: rest) = none := decodeKey_none_of_wt_ge6 hdv hhi_f hwt6
      obtain ⟨hloop_n, hcostP⟩ := genLoopCost_of_decodeKey_none (mergePendingKyberField (c.depth - 1)) E.pkbFieldP E.errP targetRem fuel pkb (b0 :: rest) hnot_le hdk
      obtain ⟨_, hcostS⟩ := genLoopCost_of_decodeKey_none (mergePendingKyberField (c.depth - 1)) E.pkbFieldS E.errS targetRem fuel pkb (b0 :: rest) hnot_le hdk
      obtain ⟨hres, hpo, hso⟩ := herr_out hloop_n
      rw [hcostP] at hpo; rw [hcostS] at hso
      refine Entails.trans ?_ (ss_wp_elim_bupd c 145 _)
      sep_rw [ptsTo_forget_cursor c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur1.length)) cur1]
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      rw [uninit152_split_48_104 c.slot, uninit48_split_8_8_32 c.slot]
      prog_steps_block
      have h16 := ptsTo_append (addr := c.slot) (dq := .full)
        (bs1 := leBytes64 0x8000000000000003#64) (bs2 := leBytes64 (key &&& 7#64)) (by simp [leBytes64])
      rw [AtomSep.length_leBytes64] at h16
      refine Entails.trans ?_ (ss_b70_err c { sd with pendingKyberPreKey := some pkb }
        (leBytes64 0x8000000000000003#64 ++ leBytes64 (key &&& 7#64)) 32 pa sa hres (by simp [leBytes64])
        (fun pad32 h32 => by
          rw [List.append_assoc]
          exact LibsignalBinary.Proofs.Protocol.SessionMerge1.prostKindNonOwning_of_word _
            (by simp [leBytes64, h32]) (k := 3) (by decide) (by decide))
        (by omega) (by omega))
      dsimp only [Val.encodeLE, ptsToU64]
      sep_rw [pack_session_with_pkb E.Block c.selfPtr sd pkb pad h344 hpad4]
      rw [show (leBytes64 0x8000000000000003#64 ++ leBytes64 (key &&& 7#64)).length = 16 by simp [leBytes64]]
      sep_rw [← h16]; sep_perm
    · prog_branch_false by
        rw [Bool.eq_false_iff]; intro hge
        exact hwt6 (by simpa [BitVec.ule, BitVec.le_def] using hge)
      have hlt6 : key &&& 7#64 < 6#64 := BitVec.not_le.mp hwt6
      prog_steps_block
      by_cases htag0 : (key.truncate 32 >>> 3 == 0#32) = true
      · prog_branch_true by exact htag0
        have hdk : decodeKey (b0 :: rest) = none := decodeKey_none_of_tag0 hdv hhi_f hlt6 htag0
        obtain ⟨hloop_n, hcostP⟩ := genLoopCost_of_decodeKey_none (mergePendingKyberField (c.depth - 1)) E.pkbFieldP E.errP targetRem fuel pkb (b0 :: rest) hnot_le hdk
        obtain ⟨_, hcostS⟩ := genLoopCost_of_decodeKey_none (mergePendingKyberField (c.depth - 1)) E.pkbFieldS E.errS targetRem fuel pkb (b0 :: rest) hnot_le hdk
        obtain ⟨hres, hpo, hso⟩ := herr_out hloop_n
        rw [hcostP] at hpo; rw [hcostS] at hso
        refine Entails.trans ?_ (ss_wp_elim_bupd c 147 _)
        sep_rw [ptsTo_forget_cursor c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur1.length)) cur1]
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        prog_steps_block
        refine Entails.trans ?_ (ss_b69_err c { sd with pendingKyberPreKey := some pkb } 0x8000000000000005#64 pa sa hres
          (fun pad40 h40 => LibsignalBinary.Proofs.Protocol.SessionMerge1.prostKindNonOwning_of_word _ h40 (k := 5) (by decide) (by decide))
          (by omega) (by omega))
        sep_rw [pack_session_with_pkb E.Block c.selfPtr sd pkb pad h344 hpad4]; sep_perm
      · have htag0_f : (key.truncate 32 >>> 3 == 0#32) = false := Bool.eq_false_iff.mpr htag0
        prog_branch_false by exact htag0_f
        set tag := key.toNat / 8
        obtain ⟨wt, hwt_eq, htag_eq32, _, htag29, hdk_s⟩ := decodeKey_some_of_valid hdv hhi_f hlt6 htag0_f
        change BitVec.truncate 32 key >>> 3 = BitVec.ofNat 32 tag at htag_eq32
        change decodeKey (b0 :: rest) = some ((tag, wt), cur1) at hdk_s
        have htag_toNat : (key.truncate 32 >>> 3).toNat = tag := by
          rw [htag_eq32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hwt_bv : (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32)).truncate 8 = BitVec.ofNat 8 wt.toNat := by
          have htr : (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32)).truncate 8 = (key &&& 7#64).truncate 8 := by bv_solve
          rw [htr, hwt_eq]; cases wt <;> decide
        have htag_bv : (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)).truncate 32 = BitVec.ofNat 32 tag := by
          have htr : (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)).truncate 32 = key.truncate 32 >>> 3 := by bv_solve
          rw [htr, htag_eq32]
        have hcostP_eq := genLoopCost_of_decodeKey_some (mergePendingKyberField (c.depth - 1)) E.pkbFieldP E.errP targetRem fuel pkb (b0 :: rest) cur1 tag wt hnot_le hdk_s
        have hcostS_eq := genLoopCost_of_decodeKey_some (mergePendingKyberField (c.depth - 1)) E.pkbFieldS E.errS targetRem fuel pkb (b0 :: rest) cur1 tag wt hnot_le hdk_s
        have herr_field : mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = none →
            c.res = none ∧ c.physOut + E.pkbFieldP pkb tag wt cur1 ≤ pa ∧ c.slotsOut + E.pkbFieldS pkb tag wt cur1 ≤ sa := by
          intro hm
          have hln : decodeSubmessageLoop (mergePendingKyberField (c.depth - 1)) targetRem (fuel + 1) pkb (b0 :: rest) = none := by
            rw [decodeSubmessageLoop]; simp only [hnot_le, ↓reduceIte, hdk_s]; rw [hm]
          obtain ⟨hr, hpo, hso⟩ := herr_out hln
          rw [hcostP_eq, hm] at hpo; rw [hcostS_eq, hm] at hso
          exact ⟨hr, by omega, by omega⟩
        prog_steps_block
        by_cases ht1 : tag = 1
        · prog_branch_true by
            simp only [beq_iff_eq]; rw [htag_eq32, ht1]
          have hwt8 : (key &&& 7#64).truncate 8 = BitVec.ofNat 8 wt.toNat := by
            have htr : (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32)).truncate 8 = (key &&& 7#64).truncate 8 := by bv_solve
            rw [← htr]; exact hwt_bv
          prog_enter; prog_steps
          refine wpProgOps_call_ext_gpr1
            (xs := [BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32), c.selfPtr + 0x140#64, c.bufPtrPtr])
            (F := ptsToUninit c.slot 152 ∗ SsWithoutPkbOwn E.Block c.selfPtr sd ∗
              RustVecU8Own E.Block (c.selfPtr + 0x128#64) .full pkb.ciphertext ∗
              ptsTo (c.selfPtr + 0x144#64) .full pad)
            rfl (ss_ext_int32_merge c wt (key &&& 7#64) (c.selfPtr + 0x140#64) pkb.preKeyId cur1 pa sa
              hwt8 (add_off_bound h344 (by decide)) hcur1_le hcur1_drop hbs_cap hbnd hpa_ve hsa_ve) rfl rfl ?_ ?_
          · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl)); sep_perm
          · intro r0; rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
            rcases hm : mergeInt32 wt cur1 with _ | ⟨vNew, cur2⟩
            · simp only [List.headD]
              refine Entails.trans (sepConj_mono_left _
                  (Entails.trans (by sep_perm : _ ⊢ ProstDecodeErr0Own E.Block r0 ∗ _)
                    (sepConj_mono_left _ (err0_peek_nz E.Block r0)))) ?_
              rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
              refine pure_sepConj_elim_left fun hnz => ?_
              have hmf_n : mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = none := by
                rw [ht1]; simp [mergePendingKyberField, hm]
              obtain ⟨hres, hpo, hso⟩ := herr_field hmf_n
              rw [ht1] at hpo hso; simp only [ProtoMergeEnv.pkbFieldP, ProtoMergeEnv.pkbFieldS] at hpo hso
              prog_steps_block; prog_branch_true by simp [bne_iff_ne, hnz]
              rw [uninit152_split_8_144 c.slot]
              prog_steps_block
              refine Entails.trans ?_
                (pkb_b153_err c sd pad r0 (ssSymAddr pl 29) (ssSymAddr pl 30) pkb
                  (pa - E.err72P) (sa - E.err72S) h344 hpad4 hres (by omega) (by omega))
              dsimp only [PkbOwn]; sep_perm
            · simp only [List.headD]
              rw [AtomSep.sepConj_assoc]
              refine pure_sepConj_elim_left fun ⟨hr0, hcur2_le, hcur2_drop⟩ => ?_
              subst hr0; prog_steps_block; prog_steps_block
              have hmf_s : mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = some ({ pkb with preKeyId := vNew }, cur2) := by
                rw [ht1]; simp [mergePendingKyberField, hm]
              obtain ⟨k, _, hk⟩ := mergePendingKyberField_some_drop hmf_s
              have hcur2_le1 : cur2.length ≤ cur1.length := by rw [hk, List.length_drop]; omega
              refine Entails.trans ?_
                (hcontinue tag wt { pkb with preKeyId := vNew } cur2 pa sa hdk_s hmf_s
                  hcur2_le hcur2_drop hcur2_le1 (by omega) (by omega))
              dsimp only [PkbState, PkbOwn]; sep_perm
        · prog_branch_false by
            rw [Bool.eq_false_iff]; intro heq
            exact ht1 (key_tag_eq_of_sub_eq htag_toNat (by decide) (by simpa using heq))
          prog_steps_block
          by_cases ht2 : tag = 2
          · prog_branch_false by
              simp only [bne_eq_false_iff_eq]; rw [htag_eq32, ht2]
            have hbp_ge : E.bytesP wt cur1 ≤ pa := by
              rw [hcostP_eq, ht2] at hpa_in; simp only [ProtoMergeEnv.pkbFieldP] at hpa_in; omega
            have hbs_ge : E.bytesS wt cur1 ≤ sa := by
              rw [hcostS_eq, ht2] at hsa_in; simp only [ProtoMergeEnv.pkbFieldS] at hsa_in; omega
            refine Entails.trans ?_
              (pkb_b89_tag2 c sd pad h344 hpad4 hbs_cap hbnd targetRem d1 wt tag key pkb cur1 pa sa
                ht2 hwt_bv hcur1_le hcur1_drop hbp_ge hbs_ge herr_field
                (fun pkb1 cur2 pa1 sa1 hmf hle2 hdrop2 hle1 hpa1 hsa1 =>
                  hcontinue tag wt pkb1 cur2 pa1 sa1 hdk_s hmf hle2 hdrop2 hle1 hpa1 hsa1))
            dsimp only [PkbState, PkbOwn]; sep_perm
          · prog_branch_true by
              simp only [bne_iff_ne]; intro heq
              exact ht2 (key_tag_eq_of_sub_eq htag_toNat (by decide) heq)
            have hmf_skip : mergePendingKyberField (c.depth - 1) pkb tag wt cur1 =
                (skipUnknownAt (c.depth - 1) tag wt cur1).map fun r' => (pkb, r') := by
              unfold mergePendingKyberField; match tag, ht1, ht2 with
              | 1, h, _ => exact absurd rfl h | 2, _, h => exact absurd rfl h | 0, _, _ | _ + 3, _, _ => rfl
            have hfp_sk : E.pkbFieldP pkb tag wt cur1 = E.errP := by
              unfold ProtoMergeEnv.pkbFieldP; match tag, ht2 with | 2, h => exact absurd rfl h | 0, _ | 1, _ | _ + 3, _ => rfl
            have hfs_sk : E.pkbFieldS pkb tag wt cur1 = E.errS := by
              unfold ProtoMergeEnv.pkbFieldS; match tag, ht2 with | 2, h => exact absurd rfl h | 0, _ | 1, _ | _ + 3, _ => rfl
            prog_enter; prog_steps
            refine wpProgOps_call_ext_gpr1
              (xs := [BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32),
                      BitVec.zeroExtend 64 (key.truncate 32 >>> 3),
                      c.bufPtrPtr, BitVec.zeroExtend 64 (d1.truncate 32)])
              (F := ptsToUninit c.slot 152 ∗ PkbOwn c sd pkb pad)
              rfl (ss_ext_skip_field c wt tag
                (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32))
                (BitVec.zeroExtend 64 (key.truncate 32 >>> 3))
                (BitVec.zeroExtend 64 (d1.truncate 32)) cur1 pa sa
                hwt_bv htag_bv (bv_zext32_trunc32 d1 hd1_eq) htag29 hd32
                hcur1_le hcur1_drop hbs_cap hbnd hpa_ve hsa_ve) rfl rfl ?_ ?_
            · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
              dsimp only [PkbOwn]; sep_perm
            · intro r0; rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
              rcases hsk : skipUnknownAt (c.depth - 1) tag wt cur1 with _ | cur2
              · simp only [List.headD]
                rw [AtomSep.sepConj_assoc]
                refine pure_sepConj_elim_left fun hnz => ?_
                have hmf_n : mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = none := by rw [hmf_skip, hsk]; rfl
                obtain ⟨hres, hpo, hso⟩ := herr_field hmf_n
                rw [hfp_sk] at hpo; rw [hfs_sk] at hso
                prog_steps_block; prog_branch_true by simp [bne_iff_ne, hnz]
                refine Entails.trans ?_ (ss_b71_err_le2 c { sd with pendingKyberPreKey := some pkb } r0 0
                  (pa - E.err72P) (sa - E.err72S) hres (by decide) (by omega) (by omega))
                dsimp only [PkbOwn]
                sep_rw [prostDecodeErrLe_of_err0 E.Block 2 r0]
                sep_rw [pack_session_with_pkb E.Block c.selfPtr sd pkb pad h344 hpad4]; sep_perm
              · simp only [List.headD]
                rw [AtomSep.sepConj_assoc]
                refine pure_sepConj_elim_left fun ⟨hr0, hcur2_le, hcur2_drop⟩ => ?_
                subst hr0; prog_steps_block
                have hmf_s : mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = some (pkb, cur2) := by rw [hmf_skip, hsk]; rfl
                obtain ⟨k, _, hk⟩ := mergePendingKyberField_some_drop hmf_s
                have hcur2_le1 : cur2.length ≤ cur1.length := by rw [hk, List.length_drop]; omega
                refine Entails.trans ?_
                  (hcontinue tag wt pkb cur2 pa sa hdk_s hmf_s hcur2_le hcur2_drop hcur2_le1 (by omega) (by omega))
                dsimp only [PkbState]; sep_perm

private theorem pkb_b80_slice (c : SSCtx E) (sd : ProtoSessionData) (pad : List (BitVec 8))
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : pad.length = 4)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (targetRem : Nat) (d1 : BitVec 64) (fuel : Nat) (pkb : ProtoPendingKyberData)
    (b0 : BitVec 8) (rest : List (BitVec 8)) (pa sa : Nat)
    (hbp8 : c.bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl16 : c.slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hcur_le : (b0 :: rest).length ≤ c.bs.length)
    (hdrop : b0 :: rest = c.bs.drop (c.bs.length - (b0 :: rest).length))
    (hnot_le : ¬ (b0 :: rest).length ≤ targetRem)
    (hsafe : 11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast (List.cons_ne_nil _ _)).getLsbD 7 = false)
    (_hpa_in : genLoopCost (mergePendingKyberField (c.depth - 1)) E.pkbFieldP E.errP targetRem (fuel + 1) pkb (b0 :: rest) ≤ pa)
    (_hsa_in : genLoopCost (mergePendingKyberField (c.depth - 1)) E.pkbFieldS E.errS targetRem (fuel + 1) pkb (b0 :: rest) ≤ sa)
    (hpa_ve : E.errP ≤ pa) (hsa_ve : E.errS ≤ sa)
    (herr_out : decodeSubmessageLoop (mergePendingKyberField (c.depth - 1)) targetRem (fuel + 1) pkb (b0 :: rest) = none →
      c.res = none ∧
      c.physOut ≤ pa - genLoopCost (mergePendingKyberField (c.depth - 1)) E.pkbFieldP E.errP targetRem (fuel + 1) pkb (b0 :: rest) ∧
      c.slotsOut ≤ sa - genLoopCost (mergePendingKyberField (c.depth - 1)) E.pkbFieldS E.errS targetRem (fuel + 1) pkb (b0 :: rest))
    (hB84 : ∀ (key : BitVec 64) (cur1 : List (BitVec 8)),
      decodeVarint (b0 :: rest) = some (key, cur1) →
      cur1.length ≤ c.bs.length → cur1 = c.bs.drop (c.bs.length - cur1.length) →
      PkbState c sd pkb pad cur1 pa sa ⊢
        c.wp 84 [.int .w64 c.selfPtr, .int .w64 c.bufPtrPtr, .int .w64 key,
          .int .w64 d1, .int .w64 (BitVec.ofNat 64 targetRem)]) :
    (ptsToUninit c.slot 152 ∗ PkbOwn c sd pkb pad ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
      ptsToU64 c.slicePtr .full (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))) ∗
      ptsToU64 (c.slicePtr + 8#64) .full (BitVec.ofNat 64 (rest.length + 1)) ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa) ⊢
      c.wp 80 [.int .w64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))),
        .int .w64 (BitVec.ofNat 64 (rest.length + 1)), .int .w64 d1, .int .w64 c.slicePtr,
        .int .w64 (BitVec.ofNat 64 targetRem), .int .w64 c.selfPtr, .int .w64 c.bufPtrPtr] := by
  have ⟨hep, hes⟩ := E.err_sum_eq
  rw [uninit152_split_24_128 c.slot]
  prog_enter; prog_steps
  refine wpProgOps_call_ext_gpr0
    (xs := [c.slot, c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1)),
            BitVec.ofNat 64 (rest.length + 1)])
    (F := ptsToUninit (c.slot + 24#64) 128 ∗ PkbOwn c sd pkb pad ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
      ptsToU64 c.slicePtr .full (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))) ∗
      ptsToU64 (c.slicePtr + 8#64) .full (BitVec.ofNat 64 (rest.length + 1)))
    rfl (ss_ext_varint_slice c (b0 :: rest) pa sa ⟨List.cons_ne_nil _ _, hsafe⟩ hcur_le hdrop hbs_cap hbnd hpa_ve hsa_ve) rfl rfl ?_ ?_
  · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl)); sep_perm
  · rcases hdv : decodeVarint (b0 :: rest) with _ | ⟨vOut, cur1⟩
    · refine sepExists_sep_elim fun boxPtr => sepExists_sep_elim fun pad8 => ?_
      rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hp8, _⟩ => ?_
      rw [ptsToU64_one_split c.slot]
      prog_steps_block; prog_steps_block
      have hdk : decodeKey (b0 :: rest) = none := decodeKey_none_of_varint_none hdv
      obtain ⟨hloop_n, hcostP⟩ := genLoopCost_of_decodeKey_none (mergePendingKyberField (c.depth - 1)) E.pkbFieldP E.errP targetRem fuel pkb (b0 :: rest) hnot_le hdk
      obtain ⟨_, hcostS⟩ := genLoopCost_of_decodeKey_none (mergePendingKyberField (c.depth - 1)) E.pkbFieldS E.errS targetRem fuel pkb (b0 :: rest) hnot_le hdk
      obtain ⟨hres, hpo, hso⟩ := herr_out hloop_n
      rw [hcostP] at hpo; rw [hcostS] at hso
      refine Entails.trans ?_ (ss_wp_elim_bupd c 71 _)
      sep_rw [forget_res24_err_152 c.slot boxPtr hp8]
      sep_rw [forget_slice16_pair c.slicePtr
        (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))) (BitVec.ofNat 64 (rest.length + 1))]
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      refine Entails.trans ?_ (ss_b71_err_le2 c { sd with pendingKyberPreKey := some pkb } boxPtr 0
        (pa - E.err72P) (sa - E.err72S) hres (by decide) (by omega) (by omega))
      dsimp only [PkbOwn]
      sep_rw [prostDecodeErrLe_of_err0 E.Block 2 boxPtr]
      sep_rw [pack_session_with_pkb E.Block c.selfPtr sd pkb pad h344 hpad4]; sep_perm
    · obtain ⟨hnot_lt, hcur1_le, hcur1_drop, hcur_adv⟩ :=
        slice_varint_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop hdv
      dsimp only
      rw [ptsToU64_zero_split c.slot]
      prog_steps_block; prog_steps_block
      prog_branch_false by
        rw [Bool.eq_false_iff]; intro hlt; exact hnot_lt (by simpa [BitVec.ult] using hlt)
      prog_steps_block; prog_steps_block
      refine Entails.trans ?_ (ss_wp_elim_bupd c 84 _)
      sep_rw [forget_res24_ok_152 c.slot vOut (BitVec.ofNat 64 (rest.length + 1 - cur1.length))]
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      have hptr_eq : c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1)) +
          BitVec.ofNat 64 (rest.length + 1 - cur1.length) =
          c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1) + (rest.length + 1 - cur1.length)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      dsimp only [Val.encodeLE, ptsToU64]
      simp only [List.length_cons]
      rw [hptr_eq]
      refine Entails.trans ?_ (hB84 vOut cur1 hdv hcur1_le hcur1_drop)
      dsimp only [PkbState]
      sep_rw [hcur_adv]; sep_perm

private theorem pkb_loop_b75 (c : SSCtx E) (sd : ProtoSessionData) (pad : List (BitVec 8))
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : pad.length = 4) (hd32 : c.depth < 2 ^ 32)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (targetRem : Nat) (d1 : BitVec 64) (hd1_eq : d1.truncate 32 = BitVec.ofNat 32 (c.depth - 1))
    (hrem_le : targetRem ≤ c.bs.length) :
    ∀ (fuel : Nat) (pkb : ProtoPendingKyberData) (cur : List (BitVec 8)) (pa sa : Nat),
      cur.length - targetRem < fuel →
      cur.length ≤ c.bs.length → cur = c.bs.drop (c.bs.length - cur.length) →
      genLoopCost (mergePendingKyberField (c.depth - 1)) E.pkbFieldP E.errP targetRem fuel pkb cur ≤ pa →
      genLoopCost (mergePendingKyberField (c.depth - 1)) E.pkbFieldS E.errS targetRem fuel pkb cur ≤ sa →
      (decodeSubmessageLoop (mergePendingKyberField (c.depth - 1)) targetRem fuel pkb cur = none →
        c.res = none ∧
        c.physOut ≤ pa - genLoopCost (mergePendingKyberField (c.depth - 1)) E.pkbFieldP E.errP targetRem fuel pkb cur ∧
        c.slotsOut ≤ sa - genLoopCost (mergePendingKyberField (c.depth - 1)) E.pkbFieldS E.errS targetRem fuel pkb cur) →
      (∀ pkb' cur', decodeSubmessageLoop (mergePendingKyberField (c.depth - 1)) targetRem fuel pkb cur = some (pkb', cur') →
        c.res = some ({ sd with pendingKyberPreKey := some pkb' }, cur') ∧
        c.physOut ≤ pa - genLoopCost (mergePendingKyberField (c.depth - 1)) E.pkbFieldP E.errP targetRem fuel pkb cur ∧
        c.slotsOut ≤ sa - genLoopCost (mergePendingKyberField (c.depth - 1)) E.pkbFieldS E.errS targetRem fuel pkb cur) →
      PkbState c sd pkb pad cur pa sa ⊢
        c.wp 75 [.int .w64 c.selfPtr, .int .w64 c.bufPtrPtr, .int .w64 d1, .int .w64 (BitVec.ofNat 64 targetRem)] := by
  have hbs_lt64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have hrem_lt64 : targetRem < 2 ^ 64 := by omega
  have ⟨hep, hes⟩ := E.err_sum_eq
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ hlt; omega
  | succ fuel ih =>
    intro pkb cur pa sa hfuel hcur_le hdrop hpa_in hsa_in herr_out hok_out
    have hB84 : ∀ (b0 : BitVec 8) (rest : List (BitVec 8)), cur = b0 :: rest →
        ¬ (b0 :: rest).length ≤ targetRem → E.errP ≤ pa → E.errS ≤ sa →
        ∀ (key : BitVec 64) (cur1 : List (BitVec 8)),
          decodeVarint (b0 :: rest) = some (key, cur1) →
          cur1.length ≤ c.bs.length → cur1 = c.bs.drop (c.bs.length - cur1.length) →
          PkbState c sd pkb pad cur1 pa sa ⊢
            c.wp 84 [.int .w64 c.selfPtr, .int .w64 c.bufPtrPtr, .int .w64 key,
              .int .w64 d1, .int .w64 (BitVec.ofNat 64 targetRem)] := by
      intro b0 rest hcur_eq hnot_le hpa_ve hsa_ve key cur1 hdv hcur1_le hcur1_drop; subst hcur_eq
      have hcur1_lt := (decodeVarint_len_drop hdv).2.1
      exact pkb_b84_dispatch c sd pad h344 hpad4 hd32 hbs_cap hbnd targetRem d1 hd1_eq
        fuel key pkb b0 rest cur1 pa sa hnot_le hdv hcur1_le hcur1_drop hpa_in hsa_in hpa_ve hsa_ve herr_out
        (fun tag wt pkb1 cur2 pa1 sa1 hdk_s hmf hcur2_le hcur2_drop hcur2_le1 hpa1 hsa1 => by
          have hcp := genLoopCost_of_decodeKey_some (mergePendingKyberField (c.depth - 1)) E.pkbFieldP
            E.errP targetRem fuel pkb (b0 :: rest) cur1 tag wt hnot_le hdk_s
          have hcs' := genLoopCost_of_decodeKey_some (mergePendingKyberField (c.depth - 1)) E.pkbFieldS
            E.errS targetRem fuel pkb (b0 :: rest) cur1 tag wt hnot_le hdk_s
          rw [hmf] at hcp hcs'; dsimp only at hcp hcs'
          have hloop_step : decodeSubmessageLoop (mergePendingKyberField (c.depth - 1)) targetRem (fuel + 1) pkb (b0 :: rest) =
              decodeSubmessageLoop (mergePendingKyberField (c.depth - 1)) targetRem fuel pkb1 cur2 := by
            rw [decodeSubmessageLoop]; simp only [hnot_le, ↓reduceIte, hdk_s]; rw [hmf]
          exact ih pkb1 cur2 pa1 sa1 (by omega) hcur2_le hcur2_drop
            (by rw [hcp] at hpa_in; omega) (by rw [hcs'] at hsa_in; omega)
            (fun hn => by rw [← hloop_step] at hn; obtain ⟨hres, hpo, hso⟩ := herr_out hn; rw [hcp] at hpo; rw [hcs'] at hso; exact ⟨hres, by omega, by omega⟩)
            (fun p' c' hs => by rw [← hloop_step] at hs; obtain ⟨hres, hpo, hso⟩ := hok_out p' c' hs; rw [hcp] at hpo; rw [hcs'] at hso; exact ⟨hres, by omega, by omega⟩))
    dsimp only [PkbState, ProstBufCursorOwn]
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜c.bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ c.slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
        (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur.length)).toNat + cur.length ≤ 2 ^ 64⌝ ∗ _)
      (pure_sepConj_elim_left fun ⟨hbp8, hsl16, hcur_bd⟩ => ?_)
    prog_steps_block
    by_cases hle : cur.length ≤ targetRem
    · prog_branch_true by
        simp only [BitVec.ule, ofNat64_toNat (Nat.lt_of_le_of_lt hcur_le hbs_lt64), ofNat64_toNat hrem_lt64, decide_eq_true_eq]; exact hle
      prog_steps_block
      by_cases heq : cur.length = targetRem
      · prog_branch_true by rw [heq]; simp
        have hok_s : decodeSubmessageLoop (mergePendingKyberField (c.depth - 1)) targetRem (fuel + 1) pkb cur = some (pkb, cur) := by
          rw [decodeSubmessageLoop]; simp [heq]
        obtain ⟨hres, hpo, hso⟩ := hok_out pkb cur hok_s
        have hcp0 : genLoopCost (mergePendingKyberField (c.depth - 1)) E.pkbFieldP E.errP targetRem (fuel + 1) pkb cur = 0 := by
          rw [genLoopCost]; simp [heq]
        have hcs0 : genLoopCost (mergePendingKyberField (c.depth - 1)) E.pkbFieldS E.errS targetRem (fuel + 1) pkb cur = 0 := by
          rw [genLoopCost]; simp [heq]
        rw [hcp0] at hpo; rw [hcs0] at hso
        refine Entails.trans ?_ (ss_b142_ok c { sd with pendingKyberPreKey := some pkb } cur hres)
        dsimp only [PkbOwn]
        sep_rw [pack_session_with_pkb E.Block c.selfPtr sd pkb pad h344 hpad4]
        sep_rw [pack_cursor_u64 hbp8 hsl16 hcur_bd]
        sep_rw [E.Heap_mono (pa := pa) (sa := sa) (pa' := c.physOut) (sa' := c.slotsOut) (by omega) (by omega)]; sep_perm
      · prog_branch_false by
          rw [Bool.eq_false_iff]; intro hbv
          have htn := congrArg BitVec.toNat (by simpa using hbv : BitVec.ofNat 64 cur.length = BitVec.ofNat 64 targetRem)
          rw [ofNat64_toNat (Nat.lt_of_le_of_lt hcur_le hbs_lt64), ofNat64_toNat hrem_lt64] at htn; exact heq htn
        have hln : decodeSubmessageLoop (mergePendingKyberField (c.depth - 1)) targetRem (fuel + 1) pkb cur = none := by
          rw [decodeSubmessageLoop]; simp [hle, heq]
        have hcp : genLoopCost (mergePendingKyberField (c.depth - 1)) E.pkbFieldP E.errP targetRem (fuel + 1) pkb cur = E.errP := by
          rw [genLoopCost]; simp [hle, heq]
        have hcs : genLoopCost (mergePendingKyberField (c.depth - 1)) E.pkbFieldS E.errS targetRem (fuel + 1) pkb cur = E.errS := by
          rw [genLoopCost]; simp [hle, heq]
        obtain ⟨hres, hpo, hso⟩ := herr_out hln
        rw [hcp] at hpo hpa_in; rw [hcs] at hso hsa_in
        refine Entails.trans ?_ (ss_wp_elim_bupd c 140 _)
        sep_rw [forget_slice16_pair c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur.length)) (BitVec.ofNat 64 cur.length)]
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        prog_steps_block
        refine Entails.trans ?_ (ss_b69_err c { sd with pendingKyberPreKey := some pkb } 0x8000000000000008#64 pa sa hres
          (fun pad40 h40 => LibsignalBinary.Proofs.Protocol.SessionMerge1.prostKindNonOwning_of_word _ h40 (k := 8) (by decide) (by decide))
          (by omega) (by omega))
        dsimp only [PkbOwn]
        sep_rw [pack_session_with_pkb E.Block c.selfPtr sd pkb pad h344 hpad4]; sep_perm
    · prog_branch_false by
        rw [Bool.eq_false_iff]; intro hle_bv
        simp only [BitVec.ule, ofNat64_toNat (Nat.lt_of_le_of_lt hcur_le hbs_lt64), ofNat64_toNat hrem_lt64, decide_eq_true_eq] at hle_bv
        exact hle hle_bv
      have hpa_ve : E.errP ≤ pa := Nat.le_trans (genLoopCost_err_ge _ _ _ targetRem fuel pkb cur hle) hpa_in
      have hsa_ve : E.errS ≤ sa := Nat.le_trans (genLoopCost_err_ge _ _ _ targetRem fuel pkb cur hle) hsa_in
      cases hcur_eq : cur with
      | nil => rw [hcur_eq] at hle; exact absurd (Nat.zero_le _) hle
      | cons b0 rest =>
        subst hcur_eq
        have hcons := ptsTo_sub_cons_u8 (dataPtr := c.dataPtr) (dq := c.dq) hbs_cap hbnd hcur_le hdrop
        dsimp only at hcons
        rw [hcons]
        prog_steps_block
        rw [← hcons]
        by_cases hneg : (b0.signExtend 64 &&& 0x8000000000000000#64) = 0#64
        · prog_branch_false by simp [hneg]
          prog_steps_block; prog_steps_block
          have hb7 : b0.getLsbD 7 = false := lsb7_false_of_sext64_and_eq0 b0 hneg
          have hdv : decodeVarint (b0 :: rest) = some (b0.zeroExtend 64, rest) := decodeVarint_fast1 b0 rest hb7
          obtain ⟨hrest_le, hrest_drop, hcur_adv⟩ := fast1_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop
          have hptr_eq : c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1)) + 1#64 =
              c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1) + 1) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          dsimp only [Val.encodeLE, ptsToU64]
          simp only [List.length_cons]
          rw [hptr_eq, signExtend64_eq_zeroExtend64 b0 hb7]
          refine Entails.trans ?_ (hB84 b0 rest rfl hle hpa_ve hsa_ve (b0.zeroExtend 64) rest hdv hrest_le hrest_drop)
          dsimp only [PkbState]; sep_rw [hcur_adv]; sep_perm
        · prog_branch_true by simp [bne_iff_ne, hneg]
          prog_steps_block
          by_cases h11 : 11 ≤ (b0 :: rest).length
          · prog_branch_true by
              simp only [BitVec.ult, ofNat64_toNat (Nat.lt_of_le_of_lt hcur_le hbs_lt64),
                show (0xa#64 : BitVec 64).toNat = 10 from rfl, decide_eq_true_eq]; omega
            exact Entails.trans (by sep_perm)
              (pkb_b80_slice c sd pad h344 hpad4 hbs_cap hbnd targetRem d1 fuel pkb b0 rest pa sa
                hbp8 hsl16 hcur_le hdrop hle (Or.inl h11) hpa_in hsa_in hpa_ve hsa_ve herr_out
                (hB84 b0 rest rfl hle hpa_ve hsa_ve))
          · prog_branch_false by
              rw [Bool.eq_false_iff]; intro hgt
              simp only [BitVec.ult, ofNat64_toNat (Nat.lt_of_le_of_lt hcur_le hbs_lt64),
                show (0xa#64 : BitVec 64).toNat = 10 from rfl, decide_eq_true_eq] at hgt
              exact h11 (by omega)
            have hlast := ptsTo_sub_last_u8 (dataPtr := c.dataPtr) (dq := c.dq) (List.cons_ne_nil b0 rest) hbs_cap hbnd hcur_le hdrop
            dsimp only at hlast
            have hlast_addr : c.dataPtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest).length) +
                BitVec.ofNat 64 (b0 :: rest).length + 0xffffffffffffffff#64 =
                c.dataPtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest).length + (b0 :: rest).length + 18446744073709551615) := by
              simp only [BitVec.ofNat_add]; bv_omega
            rw [← hlast_addr] at hlast
            rw [hlast]
            prog_steps_block
            sep_rw [← hlast]
            by_cases hlast_lo : (((b0 :: rest).getLast (List.cons_ne_nil _ _)).signExtend 32).zeroExtend 64 &&& 0x80000000#64 = 0#64
            · prog_branch_false by simp [hlast_lo]
              exact Entails.trans (by sep_perm)
                (pkb_b80_slice c sd pad h344 hpad4 hbs_cap hbnd targetRem d1 fuel pkb b0 rest pa sa
                  hbp8 hsl16 hcur_le hdrop hle (Or.inr (lsb7_false_of_sext32_zext64_and_eq0 _ hlast_lo))
                  hpa_in hsa_in hpa_ve hsa_ve herr_out (hB84 b0 rest rfl hle hpa_ve hsa_ve))
            · prog_branch_true by simp [bne_iff_ne, hlast_lo]
              prog_enter; prog_steps
              refine wpProgOps_call_ext_gpr2 (xs := [c.bufPtrPtr])
                (F := ptsToUninit c.slot 152 ∗ PkbOwn c sd pkb pad)
                rfl (ss_ext_varint_slow c (b0 :: rest) pa sa hcur_le hdrop hbs_cap hbnd hpa_ve hsa_ve) rfl rfl ?_ ?_
              · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
                sep_rw [pack_cursor_u64 hbp8 hsl16 hcur_bd]; sep_perm
              · intro r0 r1; rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
                rcases hdv : decodeVarint (b0 :: rest) with _ | ⟨vOut, cur1⟩
                · rw [AtomSep.sepConj_assoc]
                  refine pure_sepConj_elim_left fun ⟨hr0, _⟩ => ?_
                  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero,
                    List.getElem?_cons_succ, Option.getD_some] at hr0 ⊢
                  subst hr0
                  prog_steps_block; prog_steps_block
                  have hdk : decodeKey (b0 :: rest) = none := decodeKey_none_of_varint_none hdv
                  obtain ⟨hloop_n, hcostP⟩ := genLoopCost_of_decodeKey_none (mergePendingKyberField (c.depth - 1)) E.pkbFieldP E.errP targetRem fuel pkb (b0 :: rest) hle hdk
                  obtain ⟨_, hcostS⟩ := genLoopCost_of_decodeKey_none (mergePendingKyberField (c.depth - 1)) E.pkbFieldS E.errS targetRem fuel pkb (b0 :: rest) hle hdk
                  obtain ⟨hres, hpo, hso⟩ := herr_out hloop_n
                  rw [hcostP] at hpo; rw [hcostS] at hso
                  refine Entails.trans ?_ (ss_wp_elim_bupd c 71 _)
                  sep_rw [ptsTo_forget_sliceRef c.slicePtr
                    (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest).length) + BitVec.ofNat 64 (min 10 (b0 :: rest).length))
                    ((b0 :: rest).length - min 10 (b0 :: rest).length)]
                  refine Entails.trans ?_ (AtomSep.bupd_intro _)
                  refine Entails.trans ?_ (ss_b71_err_le2 c { sd with pendingKyberPreKey := some pkb } r1 0
                    (pa - E.err72P) (sa - E.err72S) hres (by decide) (by omega) (by omega))
                  dsimp only [PkbOwn]
                  sep_rw [prostDecodeErrLe_of_err0 E.Block 2 r1]
                  sep_rw [pack_session_with_pkb E.Block c.selfPtr sd pkb pad h344 hpad4]; sep_perm
                · rw [AtomSep.sepConj_assoc]
                  refine pure_sepConj_elim_left fun ⟨hr0, hr1, hcur1_le, hcur1_drop⟩ => ?_
                  subst hr0; subst hr1
                  prog_steps_block
                  refine Entails.trans ?_ (hB84 b0 rest rfl hle hpa_ve hsa_ve r1 cur1 hdv hcur1_le hcur1_drop)
                  dsimp only [PkbState]; sep_perm

private theorem pkb_b67_check (c : SSCtx E) (sd : ProtoSessionData) (pad : List (BitVec 8))
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : pad.length = 4) (hd32 : c.depth < 2 ^ 32)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (pkb0 : ProtoPendingKyberData) (hpkb0 : pkb0 = sd.pendingKyberPreKey.getD emptyPendingKyber)
    (pa sa : Nat) (b0 : BitVec 8) (rest cur1 : List (BitVec 8)) (x4' subLen : BitVec 64)
    (hbs_eq : c.bs = b0 :: rest) (hx4' : x4'.truncate 32 = BitVec.ofNat 32 c.depth)
    (hdv : decodeVarint (b0 :: rest) = some (subLen, cur1))
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hres : c.res = mergeSessionStructureField c.depth sd 14 .lengthDelimited c.bs)
    (hpa : E.ssFieldP c.depth sd 14 .lengthDelimited c.bs ≤ pa)
    (hsa : E.ssFieldS c.depth sd 14 .lengthDelimited c.bs ≤ sa)
    (hpout : c.physOut ≤ pa - E.ssFieldP c.depth sd 14 .lengthDelimited c.bs)
    (hsout : c.slotsOut ≤ sa - E.ssFieldS c.depth sd 14 .lengthDelimited c.bs) :
    PkbState c sd pkb0 pad cur1 pa sa ⊢
      c.wp 67 [.int .w64 c.selfPtr, .int .w64 c.bufPtrPtr, .int .w64 x4', .int .w64 subLen] := by
  have hbs_lt64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have hcur1_lt64 : cur1.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur1_le hbs_lt64
  have hmf0 : mergeSessionStructureField c.depth sd 14 .lengthDelimited c.bs =
      (mergeLengthDelimited (mergePendingKyberField (c.depth - 1)) .lengthDelimited pkb0 c.bs).map
        (fun p => ({ sd with pendingKyberPreKey := some p.1 }, p.2)) := by
    rw [hpkb0]; rfl
  have hfp0 : E.ssFieldP c.depth sd 14 .lengthDelimited c.bs =
      genDelimitedCost (mergePendingKyberField (c.depth - 1)) E.pkbFieldP E.errP .lengthDelimited pkb0 c.bs := by
    rw [hpkb0]; rfl
  have hfs0 : E.ssFieldS c.depth sd 14 .lengthDelimited c.bs =
      genDelimitedCost (mergePendingKyberField (c.depth - 1)) E.pkbFieldS E.errS .lengthDelimited pkb0 c.bs := by
    rw [hpkb0]; rfl
  dsimp only [PkbState, ProstBufCursorOwn]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜c.bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ c.slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
      (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur1.length)).toNat + cur1.length ≤ 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun ⟨hbp8, hsl16, hcur_bd⟩ => ?_)
  prog_steps_block
  by_cases hge : subLen.toNat ≤ cur1.length
  · prog_branch_true by
      simp only [BitVec.ule, ofNat64_toNat hcur1_lt64, decide_eq_true_eq]; exact hge
    have hfp : E.ssFieldP c.depth sd 14 .lengthDelimited c.bs =
        E.errP + genLoopCost (mergePendingKyberField (c.depth - 1)) E.pkbFieldP E.errP (cur1.length - subLen.toNat) (cur1.length + 1) pkb0 cur1 := by
      rw [hfp0, hbs_eq]; unfold genDelimitedCost; simp [hdv, Nat.not_lt.mpr hge]
    have hfs : E.ssFieldS c.depth sd 14 .lengthDelimited c.bs =
        E.errS + genLoopCost (mergePendingKyberField (c.depth - 1)) E.pkbFieldS E.errS (cur1.length - subLen.toNat) (cur1.length + 1) pkb0 cur1 := by
      rw [hfs0, hbs_eq]; unfold genDelimitedCost; simp [hdv, Nat.not_lt.mpr hge]
    prog_steps_block
    rw [bv64_sub_of_le hcur1_lt64 hge]
    refine Entails.trans ?_ (pkb_loop_b75 c sd pad h344 hpad4 hd32 hbs_cap hbnd
      (cur1.length - subLen.toNat) (BitVec.zeroExtend 64 (x4'.truncate 32 - 1#32))
      (sub_w32_one x4' c.hd2 hd32 hx4') (by omega)
      (cur1.length + 1) pkb0 cur1 pa sa (by omega) hcur1_le hcur1_drop
      (by rw [hfp] at hpa; omega) (by rw [hfs] at hsa; omega)
      (fun hn => ⟨by rw [hres, hmf0, hbs_eq]; unfold mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hn],
        by rw [hfp] at hpout; omega, by rw [hfs] at hsout; omega⟩)
      (fun p' c' hs => ⟨by rw [hres, hmf0, hbs_eq]; unfold mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hs],
        by rw [hfp] at hpout; omega, by rw [hfs] at hsout; omega⟩))
    dsimp only [PkbState]; sep_rw [pack_cursor_u64 hbp8 hsl16 hcur_bd]; sep_perm
  · prog_branch_false by
      rw [Bool.eq_false_iff]; intro hge_bv
      simp only [BitVec.ule, ofNat64_toNat hcur1_lt64, decide_eq_true_eq] at hge_bv
      exact hge hge_bv
    have hlt : cur1.length < subLen.toNat := by omega
    have hnone : c.res = none := by
      rw [hres, hmf0, hbs_eq]; unfold mergeLengthDelimited; simp [hdv, hlt]
    have hfp : E.ssFieldP c.depth sd 14 .lengthDelimited c.bs = E.errP := by
      rw [hfp0, hbs_eq]; unfold genDelimitedCost; simp [hdv, hlt]
    have hfs : E.ssFieldS c.depth sd 14 .lengthDelimited c.bs = E.errS := by
      rw [hfs0, hbs_eq]; unfold genDelimitedCost; simp [hdv, hlt]
    rw [hfp] at hpa hpout; rw [hfs] at hsa hsout
    refine Entails.trans ?_ (ss_wp_elim_bupd c 68 _)
    sep_rw [forget_slice16_pair c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur1.length)) (BitVec.ofNat 64 cur1.length)]
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    prog_steps_block
    refine Entails.trans ?_ (ss_b69_err c { sd with pendingKyberPreKey := some pkb0 } 0x8000000000000007#64 pa sa hnone
      (fun pad40 h40 => LibsignalBinary.Proofs.Protocol.SessionMerge1.prostKindNonOwning_of_word _ h40 (k := 7) (by decide) (by decide))
      (by omega) (by omega))
    dsimp only [PkbOwn]
    sep_rw [pack_session_with_pkb E.Block c.selfPtr sd pkb0 pad h344 hpad4]; sep_perm

private theorem pkb_b58_slice (c : SSCtx E) (sd : ProtoSessionData) (pad : List (BitVec 8))
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : pad.length = 4) (hd32 : c.depth < 2 ^ 32)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (pkb0 : ProtoPendingKyberData) (hpkb0 : pkb0 = sd.pendingKyberPreKey.getD emptyPendingKyber)
    (pa sa : Nat) (b0 : BitVec 8) (rest : List (BitVec 8)) (x4' : BitVec 64)
    (hbs_eq : c.bs = b0 :: rest)
    (hbp8 : c.bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl16 : c.slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hx4' : x4'.truncate 32 = BitVec.ofNat 32 c.depth)
    (hsafe : 11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast (List.cons_ne_nil _ _)).getLsbD 7 = false)
    (hres : c.res = mergeSessionStructureField c.depth sd 14 .lengthDelimited c.bs)
    (hpa : E.ssFieldP c.depth sd 14 .lengthDelimited c.bs ≤ pa)
    (hsa : E.ssFieldS c.depth sd 14 .lengthDelimited c.bs ≤ sa)
    (hpout : c.physOut ≤ pa - E.ssFieldP c.depth sd 14 .lengthDelimited c.bs)
    (hsout : c.slotsOut ≤ sa - E.ssFieldS c.depth sd 14 .lengthDelimited c.bs)
    (hpa_ve : E.errP ≤ pa) (hsa_ve : E.errS ≤ sa) :
    (ptsToUninit c.slot 152 ∗ PkbOwn c sd pkb0 pad ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToU64 c.slicePtr .full c.dataPtr ∗
      ptsToU64 (c.slicePtr + 8#64) .full (BitVec.ofNat 64 (rest.length + 1)) ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa) ⊢
      c.wp 58 [.int .w64 c.dataPtr, .int .w64 (BitVec.ofNat 64 (rest.length + 1)),
        .int .w64 c.slicePtr, .int .w64 x4', .int .w64 c.selfPtr, .int .w64 c.bufPtrPtr] := by
  have ⟨hep, hes⟩ := E.err_sum_eq
  rw [uninit152_split_24_128 c.slot]
  prog_enter; prog_steps
  have hcur_le : (b0 :: rest).length ≤ c.bs.length := by rw [hbs_eq]
  have hcur_drop : b0 :: rest = c.bs.drop (c.bs.length - (b0 :: rest).length) := by rw [hbs_eq]; simp
  have hcall := ss_ext_varint_slice c (b0 :: rest) pa sa
    ⟨List.cons_ne_nil _ _, hsafe⟩ hcur_le hcur_drop hbs_cap hbnd hpa_ve hsa_ve
  have hcur0 : c.dataPtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest).length) = c.dataPtr := by rw [hbs_eq]; simp
  have hlen0 : (b0 :: rest).length = rest.length + 1 := rfl
  dsimp only at hcall
  rw [hcur0, hlen0] at hcall
  refine wpProgOps_call_ext_gpr0
    (xs := [c.slot, c.dataPtr, BitVec.ofNat 64 (rest.length + 1)])
    (F := ptsToUninit (c.slot + 24#64) 128 ∗ PkbOwn c sd pkb0 pad ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToU64 c.slicePtr .full c.dataPtr ∗
      ptsToU64 (c.slicePtr + 8#64) .full (BitVec.ofNat 64 (rest.length + 1)))
    rfl hcall rfl rfl ?_ ?_
  · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl)); sep_perm
  · rcases hdv : decodeVarint (b0 :: rest) with _ | ⟨vOut, cur1⟩
    · refine sepExists_sep_elim fun boxPtr => sepExists_sep_elim fun pad8 => ?_
      rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hp8, _⟩ => ?_
      rw [ptsToU64_one_split c.slot]
      prog_steps_block; prog_steps_block
      have hnone : c.res = none := by
        rw [hres, hbs_eq]; dsimp only [mergeSessionStructureField, mergeLengthDelimited]; rw [← hpkb0, hdv]; rfl
      have hfp : E.ssFieldP c.depth sd 14 .lengthDelimited c.bs = E.errP := by
        rw [hbs_eq]; dsimp only [ProtoMergeEnv.ssFieldP, genDelimitedCost]; rw [← hpkb0, hdv]; rfl
      have hfs : E.ssFieldS c.depth sd 14 .lengthDelimited c.bs = E.errS := by
        rw [hbs_eq]; dsimp only [ProtoMergeEnv.ssFieldS, genDelimitedCost]; rw [← hpkb0, hdv]; rfl
      rw [hfp] at hpout; rw [hfs] at hsout
      refine Entails.trans ?_ (ss_wp_elim_bupd c 71 _)
      dsimp only [ptsToU32, ptsToU64]
      sep_rw [forget_res24_err_152 c.slot boxPtr hp8]
      sep_rw [forget_slice16_pair c.slicePtr c.dataPtr (BitVec.ofNat 64 (rest.length + 1))]
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      refine Entails.trans ?_ (ss_b71_err_le2 c { sd with pendingKyberPreKey := some pkb0 } boxPtr 0
        (pa - E.err72P) (sa - E.err72S) hnone (by decide) (by omega) (by omega))
      dsimp only [PkbOwn]
      sep_rw [prostDecodeErrLe_of_err0 E.Block 2 boxPtr]
      sep_rw [pack_session_with_pkb E.Block c.selfPtr sd pkb0 pad h344 hpad4]; sep_perm
    · obtain ⟨hnot_lt, hcur1_le, hcur1_drop, hcur_adv⟩ :=
        slice_varint_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hcur_drop hdv
      dsimp only
      rw [ptsToU64_zero_split c.slot]
      prog_steps_block; prog_steps_block
      prog_branch_false by
        rw [Bool.eq_false_iff]; intro hlt; exact hnot_lt (by simpa [BitVec.ult] using hlt)
      prog_steps_block
      refine Entails.trans ?_ (ss_wp_elim_bupd c 66 _)
      dsimp only [ptsToU32, ptsToU64]
      sep_rw [forget_res24_ok_152 c.slot vOut (BitVec.ofNat 64 (rest.length + 1 - cur1.length))]
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      prog_steps_block
      refine Entails.trans ?_ (pkb_b67_check c sd pad h344 hpad4 hd32 hbs_cap hbnd pkb0 hpkb0 pa sa
        b0 rest cur1 (BitVec.zeroExtend 64 (x4'.truncate 32)) vOut hbs_eq (bv_zext32_trunc32 x4' hx4')
        hdv hcur1_le hcur1_drop hres hpa hsa hpout hsout)
      dsimp only [PkbState, Val.encodeLE, ptsToU64]
      have hzero : c.bs.length - (rest.length + 1) = 0 := by rw [hbs_eq]; simp
      simp only [hzero, Nat.zero_add] at hcur_adv
      sep_rw [hcur_adv]; sep_perm

private theorem pkb_b17_delim (c : SSCtx E) (sd : ProtoSessionData) (pad : List (BitVec 8))
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : pad.length = 4) (hd32 : c.depth < 2 ^ 32)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (pkb0 : ProtoPendingKyberData) (hpkb0 : pkb0 = sd.pendingKyberPreKey.getD emptyPendingKyber)
    (pa sa : Nat) (wt : WireType) (x2 x4 : BitVec 64)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat) (hx4 : x4.truncate 32 = BitVec.ofNat 32 c.depth)
    (hres : c.res = mergeSessionStructureField c.depth sd 14 wt c.bs)
    (hpa : E.ssFieldP c.depth sd 14 wt c.bs ≤ pa) (hsa : E.ssFieldS c.depth sd 14 wt c.bs ≤ sa)
    (hpout : c.physOut ≤ pa - E.ssFieldP c.depth sd 14 wt c.bs)
    (hsout : c.slotsOut ≤ sa - E.ssFieldS c.depth sd 14 wt c.bs) :
    (ptsToUninit c.slot 152 ∗ PkbOwn c sd pkb0 pad ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa) ⊢
      c.wp 17 [.int .w64 c.selfPtr, .int .w64 x2, .int .w64 c.bufPtrPtr, .int .w64 x4] := by
  have ⟨hep, hes⟩ := E.err_sum_eq
  have hbs_lt64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have hpa_ve : E.errP ≤ pa := by
    have hge := genDelimitedCost_err_ge (mergePendingKyberField (c.depth - 1)) E.pkbFieldP E.errP wt pkb0 c.bs
    have : E.ssFieldP c.depth sd 14 wt c.bs = genDelimitedCost (mergePendingKyberField (c.depth - 1)) E.pkbFieldP E.errP wt pkb0 c.bs := by rw [hpkb0]; rfl
    omega
  have hsa_ve : E.errS ≤ sa := by
    have hge := genDelimitedCost_err_ge (mergePendingKyberField (c.depth - 1)) E.pkbFieldS E.errS wt pkb0 c.bs
    have : E.ssFieldS c.depth sd 14 wt c.bs = genDelimitedCost (mergePendingKyberField (c.depth - 1)) E.pkbFieldS E.errS wt pkb0 c.bs := by rw [hpkb0]; rfl
    omega
  prog_steps_block
  by_cases hwt : wt = .lengthDelimited
  · subst hwt
    have h32 : (x2.truncate 32 &&& 0xff#32) = 2#32 := by have h8 : x2.truncate 8 = 2#8 := hx2; bv_solve
    prog_branch_false by simp [h32]
    dsimp only [ProstBufCursorOwn]
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜c.bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ c.slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
        c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64⌝ ∗ _)
      (pure_sepConj_elim_left fun ⟨hbp8, hsl16, _⟩ => ?_)
    prog_steps_block
    cases hbs_eq : c.bs with
    | nil =>
      prog_branch_true by simp
      have hnone : c.res = none := by
        rw [hres, hbs_eq]; dsimp only [mergeSessionStructureField, mergeLengthDelimited]
        simp [CryptoVerification.LibsignalProtoCodec.decodeVarint, CryptoVerification.LibsignalProtoCodec.decodeVarintAux]
      have hfp : E.ssFieldP c.depth sd 14 .lengthDelimited c.bs = E.errP := by
        rw [hbs_eq]; dsimp only [ProtoMergeEnv.ssFieldP, genDelimitedCost]
        simp [CryptoVerification.LibsignalProtoCodec.decodeVarint, CryptoVerification.LibsignalProtoCodec.decodeVarintAux]
      have hfs : E.ssFieldS c.depth sd 14 .lengthDelimited c.bs = E.errS := by
        rw [hbs_eq]; dsimp only [ProtoMergeEnv.ssFieldS, genDelimitedCost]
        simp [CryptoVerification.LibsignalProtoCodec.decodeVarint, CryptoVerification.LibsignalProtoCodec.decodeVarintAux]
      rw [hfp] at hpout; rw [hfs] at hsout
      refine Entails.trans ?_ (ss_wp_elim_bupd c 52 _)
      sep_rw [forget_slice16_pair c.slicePtr c.dataPtr (BitVec.ofNat 64 ([] : List (BitVec 8)).length)]
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      prog_steps_block
      refine Entails.trans ?_ (by simpa [hbs_eq] using (ss_b69_err c { sd with pendingKyberPreKey := some pkb0 } 0x8000000000000001#64 pa sa hnone
        (fun pad40 h40 => LibsignalBinary.Proofs.Protocol.SessionMerge1.prostKindNonOwning_of_word _ h40 (k := 1) (by decide) (by decide))
        (by omega) (by omega)))
      dsimp only [PkbOwn]
      sep_rw [pack_session_with_pkb E.Block c.selfPtr sd pkb0 pad h344 hpad4]; sep_perm
    | cons b0 rest =>
      prog_branch_false by
        rw [Bool.eq_false_iff]; intro heq
        have htn := congrArg BitVec.toNat (by simpa using heq : BitVec.ofNat 64 (rest.length + 1) = 0#64)
        rw [ofNat64_toNat (by rw [← List.length_cons, ← hbs_eq]; exact hbs_lt64)] at htn; simp at htn
      have hcur_le : (b0 :: rest).length ≤ c.bs.length := by rw [hbs_eq]
      have hcur_drop : b0 :: rest = c.bs.drop (c.bs.length - (b0 :: rest).length) := by rw [hbs_eq]; simp
      have hcons := ptsTo_sub_cons_u8 (dataPtr := c.dataPtr) (dq := c.dq) hbs_cap hbnd hcur_le hcur_drop
      simp only [hbs_eq, List.length_cons, Nat.sub_self, BitVec.add_zero] at hcons
      rw [hcons]
      prog_steps_block
      rw [← hcons]
      by_cases hneg : (b0.signExtend 64 &&& 0x8000000000000000#64) = 0#64
      · prog_branch_false by simp [hneg]
        prog_steps_block; prog_steps_block
        have hb7 : b0.getLsbD 7 = false := lsb7_false_of_sext64_and_eq0 b0 hneg
        have hdv : decodeVarint (b0 :: rest) = some (b0.zeroExtend 64, rest) := decodeVarint_fast1 b0 rest hb7
        obtain ⟨hrest_le, hrest_drop, hcur_adv⟩ := fast1_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hcur_drop
        simp only [hbs_eq, List.length_cons, Nat.sub_self, Nat.zero_add] at hcur_adv
        rw [signExtend64_eq_zeroExtend64 b0 hb7]
        refine Entails.trans ?_ (pkb_b67_check c sd pad h344 hpad4 hd32 hbs_cap hbnd pkb0 hpkb0 pa sa
          b0 rest rest x4 (b0.zeroExtend 64) hbs_eq hx4 hdv hrest_le hrest_drop hres hpa hsa hpout hsout)
        dsimp only [PkbState, Val.encodeLE, ptsToU64]
        simp only [hbs_eq, List.length_cons, Nat.add_sub_cancel_left] at hcur_adv ⊢
        sep_rw [hcur_adv]; sep_perm
      · prog_branch_true by simp [bne_iff_ne, hneg]
        prog_steps_block
        by_cases h11 : 11 ≤ (b0 :: rest).length
        · prog_branch_true by
            simp only [BitVec.ult, ofNat64_toNat (by rw [hbs_eq] at hbs_lt64; exact hbs_lt64),
              show (0xa#64 : BitVec 64).toNat = 10 from rfl, decide_eq_true_eq]; omega
          refine Entails.trans ?_
            (by simpa [hbs_eq] using (pkb_b58_slice c sd pad h344 hpad4 hd32 hbs_cap hbnd pkb0 hpkb0 pa sa
              b0 rest (BitVec.zeroExtend 64 (x4.truncate 32)) hbs_eq hbp8 hsl16
              (bv_zext32_trunc32 x4 hx4) (Or.inl h11) hres hpa hsa hpout hsout hpa_ve hsa_ve))
          simp only [List.length_cons]; sep_perm
        · prog_branch_false by
            rw [Bool.eq_false_iff]; intro hgt
            simp only [BitVec.ult, ofNat64_toNat (by rw [hbs_eq] at hbs_lt64; exact hbs_lt64),
              show (0xa#64 : BitVec 64).toNat = 10 from rfl, decide_eq_true_eq] at hgt
            exact h11 (by omega)
          have hlast := ptsTo_sub_last_u8 (dataPtr := c.dataPtr) (dq := c.dq) (List.cons_ne_nil b0 rest) hbs_cap hbnd hcur_le hcur_drop
          simp only [hbs_eq, List.length_cons, Nat.sub_self, BitVec.add_zero] at hlast
          have hlast_addr : c.dataPtr + BitVec.ofNat 64 (b0 :: rest).length + 0xffffffffffffffff#64 =
              c.dataPtr + BitVec.ofNat 64 (0 + (rest.length + 1) + 18446744073709551615) := by
            rw [List.length_cons]; simp only [BitVec.ofNat_add]; bv_omega
          rw [← hlast_addr] at hlast
          rw [hlast]
          prog_steps_block
          sep_rw [← hlast]
          by_cases hlast_lo : (((b0 :: rest).getLast (List.cons_ne_nil _ _)).signExtend 32).zeroExtend 64 &&& 0x80000000#64 = 0#64
          · prog_branch_false by simp [hlast_lo]
            refine Entails.trans ?_
              (by simpa [hbs_eq] using (pkb_b58_slice c sd pad h344 hpad4 hd32 hbs_cap hbnd pkb0 hpkb0 pa sa
                b0 rest (BitVec.zeroExtend 64 (x4.truncate 32)) hbs_eq hbp8 hsl16
                (bv_zext32_trunc32 x4 hx4) (Or.inr (lsb7_false_of_sext32_zext64_and_eq0 _ hlast_lo))
                hres hpa hsa hpout hsout hpa_ve hsa_ve))
            simp only [List.length_cons]; sep_perm
          · prog_branch_true by simp [bne_iff_ne, hlast_lo]
            prog_enter; prog_steps
            refine wpProgOps_call_ext_gpr2 (xs := [c.bufPtrPtr])
              (F := ptsToUninit c.slot 152 ∗ PkbOwn c sd pkb0 pad)
              rfl (by simpa [hbs_eq] using (ss_ext_varint_slow c (b0 :: rest) pa sa hcur_le hcur_drop hbs_cap hbnd hpa_ve hsa_ve)) rfl rfl ?_ ?_
            · have hbd0 : c.dataPtr.toNat + (b0 :: rest).length ≤ 2 ^ 64 := by rw [← hbs_eq]; exact hbnd
              refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
              sep_rw [pack_cursor_u64 hbp8 hsl16 hbd0]; sep_perm
            · intro r0 r1; rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
              rcases hdv : decodeVarint (b0 :: rest) with _ | ⟨vOut, cur1⟩
              · rw [AtomSep.sepConj_assoc]
                refine pure_sepConj_elim_left fun ⟨hr0, hr1_nz⟩ => ?_
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hr0 hr1_nz ⊢
                subst hr0
                prog_steps_block; prog_steps_block; prog_branch_true by simp [bne_iff_ne, hr1_nz]
                have hnone : c.res = none := by
                  rw [hres, hbs_eq]; dsimp only [mergeSessionStructureField, mergeLengthDelimited]; rw [← hpkb0, hdv]; rfl
                have hfp : E.ssFieldP c.depth sd 14 .lengthDelimited c.bs = E.errP := by
                  rw [hbs_eq]; dsimp only [ProtoMergeEnv.ssFieldP, genDelimitedCost]; rw [← hpkb0, hdv]; rfl
                have hfs : E.ssFieldS c.depth sd 14 .lengthDelimited c.bs = E.errS := by
                  rw [hbs_eq]; dsimp only [ProtoMergeEnv.ssFieldS, genDelimitedCost]; rw [← hpkb0, hdv]; rfl
                rw [hfp] at hpout; rw [hfs] at hsout
                refine Entails.trans ?_ (ss_wp_elim_bupd c 71 _)
                sep_rw [ptsTo_forget_sliceRef c.slicePtr
                  (c.dataPtr + BitVec.ofNat 64 (min 10 (rest.length + 1)))
                  (rest.length + 1 - min 10 (rest.length + 1))]
                refine Entails.trans ?_ (AtomSep.bupd_intro _)
                refine Entails.trans ?_ (by simpa [hbs_eq] using (ss_b71_err_le2 c { sd with pendingKyberPreKey := some pkb0 } r1 0
                  (pa - E.err72P) (sa - E.err72S) hnone (by decide) (by omega) (by omega)))
                dsimp only [PkbOwn]
                sep_rw [prostDecodeErrLe_of_err0 E.Block 2 r1]
                sep_rw [pack_session_with_pkb E.Block c.selfPtr sd pkb0 pad h344 hpad4]; sep_perm
              · rw [AtomSep.sepConj_assoc]
                refine pure_sepConj_elim_left fun ⟨hr0, hr1, hcur1_le, hcur1_drop⟩ => ?_
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hr0 hr1 ⊢
                subst hr0; subst hr1
                prog_steps_block
                refine Entails.trans ?_
                  (pkb_b67_check c sd pad h344 hpad4 hd32 hbs_cap hbnd pkb0 hpkb0 pa sa
                    b0 rest cur1 (BitVec.zeroExtend 64 (x4.truncate 32)) r1 hbs_eq
                    (bv_zext32_trunc32 x4 hx4)
                    hdv (by rw [hbs_eq]; exact hcur1_le) (by rw [hbs_eq]; exact hcur1_drop) hres hpa hsa hpout hsout)
                dsimp only [PkbState]; simp only [hbs_eq, List.length_cons]; sep_perm
  · prog_branch_true by
      rw [bne_iff_ne]; intro heq; exact hwt (wt_eq_lengthDelimited_of_eq2 hx2 heq)
    have hnone : c.res = none := by
      rw [hres]; dsimp only [mergeSessionStructureField, mergeLengthDelimited]; simp [hwt]
    have hfp : E.ssFieldP c.depth sd 14 wt c.bs = E.errP := by
      dsimp only [ProtoMergeEnv.ssFieldP, genDelimitedCost]; simp [hwt]
    have hfs : E.ssFieldS c.depth sd 14 wt c.bs = E.errS := by
      dsimp only [ProtoMergeEnv.ssFieldS, genDelimitedCost]; simp [hwt]
    rw [hfp] at hpa hpout; rw [hfs] at hsa hsout
    refine Entails.trans ?_ (ss_wp_elim_bupd c 48 _)
    sep_rw [ptsTo_forget_cursor c.bufPtrPtr c.slicePtr c.dataPtr c.bs]
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    refine Entails.trans ?_ (ss_b48_err c { sd with pendingKyberPreKey := some pkb0 } x2 pa sa hnone (by omega) (by omega))
    dsimp only [PkbOwn]
    sep_rw [pack_session_with_pkb E.Block c.selfPtr sd pkb0 pad h344 hpad4]; sep_perm

private theorem ss_arm_tag14_b15 (c : SSCtx E) (sd : ProtoSessionData) (wt : WireType)
    (x2 x4 : BitVec 64) (pa sa : Nat)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat) (hx4 : x4.truncate 32 = BitVec.ofNat 32 c.depth)
    (hd32 : c.depth < 2 ^ 32)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hres : c.res = mergeSessionStructureField c.depth sd 14 wt c.bs)
    (hpa : E.ssFieldP c.depth sd 14 wt c.bs ≤ pa) (hsa : E.ssFieldS c.depth sd 14 wt c.bs ≤ sa)
    (hpout : c.physOut ≤ pa - E.ssFieldP c.depth sd 14 wt c.bs)
    (hsout : c.slotsOut ≤ sa - E.ssFieldS c.depth sd 14 wt c.bs) :
    (ptsToUninit c.slot 152 ∗ SessionStructureOwn E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa) ⊢
      c.wp 15 [.int .w64 c.selfPtr, .int .w64 x2, .int .w64 c.bufPtrPtr, .int .w64 x4] := by
  sep_rw [unpack_session_pkb E.Block c.selfPtr sd]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜c.selfPtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun h344 => ?_)
  rcases hpk : sd.pendingKyberPreKey with _ | pkb
  · dsimp only [OptPendingKyberOwn]
    refine Entails.trans (by sep_perm : _ ⊢
      (∃ₛ tail : List (BitVec 8), ⌜(c.selfPtr + 0x128#64).toNat + 32 ≤ 2 ^ 64 ∧ tail.length = 24⌝ ∗
        ptsToU64 (c.selfPtr + 0x128#64) .full vecNoneNicheWord ∗
        ptsTo ((c.selfPtr + 0x128#64) + 8#64) .full tail) ∗ _) ?_
    refine sepExists_sep_elim fun tail => ?_
    rw [AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, ht24⟩ => ?_
    prog_steps_block
    refine Entails.trans ?_ (ss_wp_elim_bupd c 16 _)
    sep_rw [opt_pkb_none_to_init (c.selfPtr + 0x128#64) tail ht24]
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    rw [show (c.selfPtr + 0x128#64) + 16#64 = c.selfPtr + 0x138#64 by bv_omega,
        show (c.selfPtr + 0x128#64) + 24#64 = c.selfPtr + 0x140#64 by bv_omega,
        show (c.selfPtr + 0x128#64) + 28#64 = c.selfPtr + 0x144#64 by bv_omega]
    prog_steps_block
    have hv128 : ptsTo (c.selfPtr + 0x128#64) .full (leBytes128 0x10000000000000000#128) =
        ptsToU64 (c.selfPtr + 0x128#64) .full 0#64 ∗ ptsToU64 ((c.selfPtr + 0x128#64) + 8#64) .full 1#64 := by
      have h := ptsTo_append (addr := c.selfPtr + 0x128#64) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64) (by decide)
      rw [AtomSep.length_leBytes64] at h
      have heq : leBytes128 0x10000000000000000#128 = leBytes64 0#64 ++ leBytes64 1#64 := by decide
      rw [heq]; exact h
    have hvec0 := pack_empty_vec_u8 E.Block (c.selfPtr + 0x128#64) (add_off_bound h344 (by decide))
    rw [show (c.selfPtr + 0x128#64) + 16#64 = c.selfPtr + 0x138#64 by bv_omega] at hvec0
    refine Entails.trans ?_ (pkb_b17_delim c sd (tail.drop 20) h344 (by simp [ht24]) hd32 hbs_cap hbnd
      emptyPendingKyber (by rw [hpk]; rfl) pa sa wt x2 x4 hx2 hx4 hres hpa hsa hpout hsout)
    dsimp only [PkbOwn, emptyPendingKyber, Val.encodeLE]
    rw [hv128]; sep_rw [hvec0]; sep_perm
  · dsimp only [OptPendingKyberOwn]
    refine Entails.trans (by sep_perm : _ ⊢
      (∃ₛ pad : List (BitVec 8), ⌜(c.selfPtr + 0x128#64).toNat + 32 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
        RustVecU8Own E.Block (c.selfPtr + 0x128#64) .full pkb.ciphertext ∗
        ptsToU32 ((c.selfPtr + 0x128#64) + 24#64) .full pkb.preKeyId ∗
        ptsTo ((c.selfPtr + 0x128#64) + 28#64) .full pad) ∗ _) ?_
    refine sepExists_sep_elim fun pad => ?_
    rw [AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, hpad4⟩ => ?_
    refine Entails.trans (by sep_perm : _ ⊢ RustVecU8Own E.Block (c.selfPtr + 0x128#64) .full pkb.ciphertext ∗ _)
      (rustVecU8Own_elim fun cap bp h24 hle hc63 hne_bp hbp_bd => ?_)
    have hcap_ne : BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := cap_add1_ne_zero64 cap hc63
    prog_steps_block; prog_branch_true by simp [bne_iff_ne, hcap_ne]
    have hvec : (ptsToU64 (c.selfPtr + 0x128#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 ((c.selfPtr + 0x128#64) + 8#64) .full bp ∗
        ptsToU64 ((c.selfPtr + 0x128#64) + 16#64) .full (BitVec.ofNat 64 pkb.ciphertext.length) ∗
        (if cap = 0 then AtomSep.emp else ptsTo bp .full pkb.ciphertext ∗
          ptsToUninit (bp + BitVec.ofNat 64 pkb.ciphertext.length) (cap - pkb.ciphertext.length) ∗
          E.Block bp cap)) ⊢
        RustVecU8Own E.Block (c.selfPtr + 0x128#64) .full pkb.ciphertext := by
      rw [rustVecU8Own_unfold]
      refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ bp)
      simp only [↓reduceIte]
      exact pure_sepConj_intro_left ⟨h24, hle, hc63, hne_bp, hbp_bd⟩ Entails.rfl
    rw [show (c.selfPtr + 0x128#64) + 24#64 = c.selfPtr + 0x140#64 by bv_omega,
        show (c.selfPtr + 0x128#64) + 28#64 = c.selfPtr + 0x144#64 by bv_omega]
    refine Entails.trans ?_ (pkb_b17_delim c sd pad h344 hpad4 hd32 hbs_cap hbnd
      pkb (by rw [hpk]; rfl) pa sa wt x2 x4 hx2 hx4 hres hpa hsa hpout hsout)
    dsimp only [PkbOwn]; sep_rw [hvec]; sep_perm

/-! ### Tag 9 (`pendingPreKey : Option ProtoPendingPreKeyData`) -/

open LibsignalBinary.Proofs.Protocol.SessionMerge1a (mergePendingPreKeyField emptyPendingPreKey)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (mergePendingPreKeyField_some_drop)

private def PpkOwn (c : SSCtx E) (sd : ProtoSessionData) (ppk : ProtoPendingPreKeyData)
    (padEnd : List (BitVec 8)) : SepProp :=
  SsWithoutPpkOwn E.Block c.selfPtr sd ∗
  RustVecU8Own E.Block (c.selfPtr + 0xf8#64) .full ppk.baseKey ∗
  OptPpkIdOwn c.selfPtr ppk.preKeyId ∗
  ptsToU64 (c.selfPtr + 0x118#64) .full ppk.timestamp ∗
  ptsToU32 (c.selfPtr + 0x120#64) .full ppk.signedPreKeyId ∗
  ptsTo (c.selfPtr + 0x124#64) .full padEnd

private def PpkState (c : SSCtx E) (sd : ProtoSessionData) (ppk : ProtoPendingPreKeyData)
    (padEnd cur : List (BitVec 8)) (pa sa : Nat) : SepProp :=
  ptsToUninit c.slot 152 ∗ PpkOwn c sd ppk padEnd ∗
  ProstBufCursorOwn c.bufPtrPtr c.slicePtr
    (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur.length)) cur ∗
  ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa

private theorem opt_ppk_none_to_init (p : BitVec 64) (tail : List (BitVec 8)) (ht : tail.length = 40) :
    (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail) ⊢
      |==> (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 4 ∗
        ptsTo (p + 28#64) .full ((tail.drop 20).take 4) ∗
        ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 4 ∗
        ptsTo (p + 44#64) .full (tail.drop 36)) := by
  have h1 : tail = tail.take 20 ++ ((tail.drop 20).take 4 ++ ((tail.drop 24).take 12 ++ tail.drop 36)) := by
    have ha : tail.drop 24 = (tail.drop 24).take 12 ++ tail.drop 36 := by
      conv_lhs => rw [← List.take_append_drop 12 (tail.drop 24)]
      rw [List.drop_drop]
    have hb : tail.drop 20 = (tail.drop 20).take 4 ++ tail.drop 24 := by
      conv_lhs => rw [← List.take_append_drop 4 (tail.drop 20)]
      rw [List.drop_drop]
    rw [← ha, ← hb, List.take_append_drop]
  have hlt20 : (tail.take 20).length = 20 := by simp [ht]
  have hlt4 : ((tail.drop 20).take 4).length = 4 := by simp [ht]
  have hlt12 : ((tail.drop 24).take 12).length = 12 := by simp [ht]
  have hlt_end : (tail.drop 36).length = 4 := by simp [ht]
  have hp1 := ptsTo_append (addr := p + 8#64) (dq := .full)
    (bs1 := tail.take 20) (bs2 := (tail.drop 20).take 4 ++ ((tail.drop 24).take 12 ++ tail.drop 36))
    (by simp [hlt20, hlt4, hlt12, hlt_end])
  have hp2 := ptsTo_append (addr := p + 28#64) (dq := .full)
    (bs1 := (tail.drop 20).take 4) (bs2 := (tail.drop 24).take 12 ++ tail.drop 36)
    (by simp [hlt4, hlt12, hlt_end])
  have hp3 := ptsTo_append (addr := p + 32#64) (dq := .full)
    (bs1 := (tail.drop 24).take 12) (bs2 := tail.drop 36)
    (by simp [hlt12, hlt_end])
  rw [hlt20, show (p + 8#64) + 20#64 = p + 28#64 by bv_omega] at hp1
  rw [hlt4, show (p + 28#64) + 4#64 = p + 32#64 by bv_omega] at hp2
  rw [hlt12, show (p + 32#64) + 12#64 = p + 44#64 by bv_omega] at hp3
  have hp0 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 vecNoneNicheWord) (bs2 := tail.take 20) (by simp [hlt20])
  rw [AtomSep.length_leBytes64] at hp0
  have hf1 : ptsTo p .full (leBytes64 vecNoneNicheWord ++ tail.take 20) ⊢
      |==> (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 4) := by
    have hu := ptsTo_forget_bytes p (leBytes64 vecNoneNicheWord ++ tail.take 20) 28 (by simp [hlt20])
    refine Entails.trans hu (bupd_mono ?_)
    rw [AtomSep.ptsToUninit_add (addr := p) (m := 16) (n := 12) (by decide),
        AtomSep.ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 4) (by decide),
        show (p + 16#64) + 8#64 = p + 24#64 by bv_omega]
    sep_perm
  have hf2 : ptsTo (p + 32#64) .full ((tail.drop 24).take 12) ⊢
      |==> (ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 4) := by
    have hu := ptsTo_forget_bytes (p + 32#64) ((tail.drop 24).take 12) 12 hlt12
    refine Entails.trans hu (bupd_mono ?_)
    rw [AtomSep.ptsToUninit_add (addr := p + 32#64) (m := 8) (n := 4) (by decide),
        show (p + 32#64) + 8#64 = p + 40#64 by bv_omega]
    exact Entails.rfl
  conv_lhs => rw [h1, hp1, hp2, hp3]
  refine Entails.trans (by
    dsimp only [ptsToU64]; sep_rw [← hp0]; sep_perm : _ ⊢
    ptsTo p .full (leBytes64 vecNoneNicheWord ++ tail.take 20) ∗
      ptsTo (p + 32#64) .full ((tail.drop 24).take 12) ∗
      (ptsTo (p + 28#64) .full ((tail.drop 20).take 4) ∗ ptsTo (p + 44#64) .full (tail.drop 36))) ?_
  refine Entails.trans (sepConj_mono_left _ hf1) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hf2)) ?_
  refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_frame_r _ _)) ?_
  refine Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono (by sep_perm))

private theorem ppk_b158_err (c : SSCtx E) (sd : ProtoSessionData) (padEnd : List (BitVec 8))
    (errPtr mPtr mLen fPtr fLen : BitVec 64) (ppk : ProtoPendingPreKeyData) (errP0 errS0 : Nat)
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : padEnd.length = 4) (hres : c.res = none)
    (hpa : c.physOut + E.errPushP ≤ errP0) (hsa : c.slotsOut + E.errPushS ≤ errS0) :
    (ptsToU64 c.slot .full errPtr ∗ ptsToUninit (c.slot + 8#64) 144 ∗ PpkOwn c sd ppk padEnd ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 errP0 errS0) ⊢
      c.wp 158 [.int .w64 c.slot, .int .w64 mPtr, .int .w64 mLen, .int .w64 fPtr, .int .w64 fLen] := by
  dsimp only [ProstDecodeErr0Own]
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ kb, ⌜ProstKindNonOwning kb⌝ ∗ ProstDecodeErrorInnerOwn E.Block errPtr kb 0 []) ∗ _) ?_
  refine sepExists_sep_elim fun kb => ?_
  rw [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun hno => ?_
  let ent : ProstStackEntry := ⟨mPtr, mLen, fPtr, fLen⟩
  prog_enter
  refine wpProgOps_call_ext_gpr0 (xs := [c.slot, mPtr, mLen, fPtr, fLen])
    (F := ptsToUninit (c.slot + 8#64) 144 ∗ PpkOwn c sd ppk padEnd ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs)
    rfl (ss_ext_err_push c 0 1 errPtr kb 0 [] ent errP0 errS0
      (by decide) (Or.inl ⟨rfl, rfl, by decide, by omega, by omega⟩)) rfl rfl ?_ ?_
  · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl)); sep_perm
  · prog_steps_block
    refine Entails.trans ?_ (ss_wp_elim_bupd c 102 _)
    sep_rw [ptsTo_forget_u64 c.slot errPtr]
    sep_rw [(uninit152_split_8_144 c.slot).symm]
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    simp only [↓reduceIte]
    refine Entails.trans ?_ (ss_b102_err c { sd with pendingPreKey := some ppk } errPtr kb
      4 1 (errP0 - E.errPushP) (errS0 - E.errPushS) [ent] hres hno (by simp)
      (Or.inr ⟨rfl, by decide, by omega, by omega⟩))
    dsimp only [PpkOwn]
    sep_rw [pack_session_with_ppk E.Block c.selfPtr sd ppk padEnd h344 hpad4]; sep_perm

private theorem ppk_b128_skip (c : SSCtx E) (sd : ProtoSessionData) (padEnd : List (BitVec 8))
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : padEnd.length = 4) (hd32 : c.depth < 2 ^ 32)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (targetRem : Nat) (d1 : BitVec 64) (hd1_eq : d1.truncate 32 = BitVec.ofNat 32 (c.depth - 1))
    (v : BitVec 128) (hv : v.truncate 64 = 1#64) (wt : WireType) (tag : Nat) (key : BitVec 64)
    (ppk : ProtoPendingPreKeyData) (cur1 : List (BitVec 8)) (pa sa : Nat)
    (htag29 : tag < 2 ^ 29) (ht1 : tag ≠ 1) (ht2 : tag ≠ 2) (ht3 : tag ≠ 3) (ht4 : tag ≠ 4)
    (hwt_bv : (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32)).truncate 8 = BitVec.ofNat 8 wt.toNat)
    (htag_bv : (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)).truncate 32 = BitVec.ofNat 32 tag)
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hpa_ve : E.errP ≤ pa) (hsa_ve : E.errS ≤ sa)
    (herr_field : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = none →
      c.res = none ∧ c.physOut + E.ppkFieldP ppk tag wt cur1 ≤ pa ∧
        c.slotsOut + E.ppkFieldS ppk tag wt cur1 ≤ sa)
    (hcont : ∀ (v' : BitVec 128), v'.truncate 64 = 1#64 →
      ∀ (ppk1 : ProtoPendingPreKeyData) (cur2 : List (BitVec 8)) (pa1 sa1 : Nat),
      mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some (ppk1, cur2) →
      cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) → cur2.length ≤ cur1.length →
      pa - E.ppkFieldP ppk tag wt cur1 ≤ pa1 → sa - E.ppkFieldS ppk tag wt cur1 ≤ sa1 →
      PpkState c sd ppk1 padEnd cur2 pa1 sa1 ⊢
        c.wp 107 [.int .w64 c.selfPtr, .int .w64 c.bufPtrPtr, .int .w64 (c.selfPtr + 0xf8#64),
          .int .w64 d1, .int .w64 (BitVec.ofNat 64 targetRem), .v128 v']) :
    PpkState c sd ppk padEnd cur1 pa sa ⊢
      c.wp 128 [.int .w64 c.selfPtr, .int .w64 (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)),
        .int .w64 c.bufPtrPtr, .int .w64 (key &&& 7#64), .int .w64 (c.selfPtr + 0xf8#64),
        .int .w64 d1, .int .w64 (BitVec.ofNat 64 targetRem), .v128 v] := by
  have ⟨hep, hes⟩ := E.err_sum_eq
  have hmf_skip : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 =
      (skipUnknownAt (c.depth - 1) tag wt cur1).map fun r' => (ppk, r') := by
    unfold mergePendingPreKeyField; match tag, ht1, ht2, ht3, ht4 with
    | 1, h, _, _, _ => exact absurd rfl h | 2, _, h, _, _ => exact absurd rfl h
    | 3, _, _, h, _ => exact absurd rfl h | 4, _, _, _, h => exact absurd rfl h
    | 0, _, _, _, _ | _ + 5, _, _, _, _ => rfl
  have hfp_sk : E.ppkFieldP ppk tag wt cur1 = E.errP := by
    unfold ProtoMergeEnv.ppkFieldP; match tag, ht2 with | 2, h => exact absurd rfl h | 0, _ | 1, _ | _ + 3, _ => rfl
  have hfs_sk : E.ppkFieldS ppk tag wt cur1 = E.errS := by
    unfold ProtoMergeEnv.ppkFieldS; match tag, ht2 with | 2, h => exact absurd rfl h | 0, _ | 1, _ | _ + 3, _ => rfl
  dsimp only [PpkState]
  prog_enter; prog_steps
  refine wpProgOps_call_ext_gpr1
    (xs := [BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32),
            BitVec.zeroExtend 64 (key.truncate 32 >>> 3),
            c.bufPtrPtr, BitVec.zeroExtend 64 (d1.truncate 32)])
    (F := ptsToUninit c.slot 152 ∗ PpkOwn c sd ppk padEnd)
    rfl (ss_ext_skip_field c wt tag
      (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32))
      (BitVec.zeroExtend 64 (key.truncate 32 >>> 3))
      (BitVec.zeroExtend 64 (d1.truncate 32)) cur1 pa sa
      hwt_bv htag_bv (bv_zext32_trunc32 d1 hd1_eq) htag29 hd32
      hcur1_le hcur1_drop hbs_cap hbnd hpa_ve hsa_ve) rfl rfl ?_ ?_
  · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl)); sep_perm
  · intro r0; rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
    refine wpOps_isaRaw_preserveLow64 rfl fun v' hv' => ?_
    have hv1' : v'.truncate 64 = 1#64 := hv'.trans hv
    rcases hsk : skipUnknownAt (c.depth - 1) tag wt cur1 with _ | cur2
    · simp only [List.headD]
      rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun hnz => ?_
      have hmf_n : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = none := by rw [hmf_skip, hsk]; rfl
      obtain ⟨hres, hpo, hso⟩ := herr_field hmf_n
      rw [hfp_sk] at hpo; rw [hfs_sk] at hso
      prog_steps_block; prog_steps_block; prog_branch_false by simp [hnz]
      prog_steps_block
      refine Entails.trans ?_ (ss_b102_err_le2 c { sd with pendingPreKey := some ppk } r0 0
        (pa - E.err72P) (sa - E.err72S) hres (by decide) (by omega) (by omega))
      dsimp only [PpkOwn]
      sep_rw [prostDecodeErrLe_of_err0 E.Block 2 r0]
      sep_rw [pack_session_with_ppk E.Block c.selfPtr sd ppk padEnd h344 hpad4]; sep_perm
    · simp only [List.headD]
      rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hr0, hcur2_le, hcur2_drop⟩ => ?_
      subst hr0; prog_steps_block; prog_steps_block
      have hmf_s : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some (ppk, cur2) := by rw [hmf_skip, hsk]; rfl
      obtain ⟨k, _, hk⟩ := mergePendingPreKeyField_some_drop hmf_s
      have hcur2_le1 : cur2.length ≤ cur1.length := by rw [hk, List.length_drop]; omega
      refine Entails.trans ?_
        (hcont v' hv1' ppk cur2 pa sa hmf_s hcur2_le hcur2_drop hcur2_le1 (by omega) (by omega))
      dsimp only [PpkState]; sep_perm

private theorem ppk_b129_tag1 (c : SSCtx E) (sd : ProtoSessionData) (padEnd : List (BitVec 8))
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : padEnd.length = 4)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (targetRem : Nat) (d1 : BitVec 64) (v : BitVec 128) (hv : v.truncate 64 = 1#64)
    (wt : WireType) (tag : Nat) (key : BitVec 64)
    (ppk : ProtoPendingPreKeyData) (cur1 : List (BitVec 8)) (pa sa : Nat) (htag1 : tag = 1)
    (hwt_bv : (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32)).truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hpa_ve : E.errP ≤ pa) (hsa_ve : E.errS ≤ sa)
    (herr_field : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = none →
      c.res = none ∧ c.physOut + E.ppkFieldP ppk tag wt cur1 ≤ pa ∧
        c.slotsOut + E.ppkFieldS ppk tag wt cur1 ≤ sa)
    (hcont : ∀ (v' : BitVec 128), v'.truncate 64 = 1#64 →
      ∀ (ppk1 : ProtoPendingPreKeyData) (cur2 : List (BitVec 8)) (pa1 sa1 : Nat),
      mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some (ppk1, cur2) →
      cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) → cur2.length ≤ cur1.length →
      pa - E.ppkFieldP ppk tag wt cur1 ≤ pa1 → sa - E.ppkFieldS ppk tag wt cur1 ≤ sa1 →
      PpkState c sd ppk1 padEnd cur2 pa1 sa1 ⊢
        c.wp 107 [.int .w64 c.selfPtr, .int .w64 c.bufPtrPtr, .int .w64 (c.selfPtr + 0xf8#64),
          .int .w64 d1, .int .w64 (BitVec.ofNat 64 targetRem), .v128 v']) :
    PpkState c sd ppk padEnd cur1 pa sa ⊢
      c.wp 129 [.int .w64 c.selfPtr, .int .w64 c.bufPtrPtr, .int .w64 (key &&& 7#64),
        .int .w64 (c.selfPtr + 0xf8#64), .int .w64 d1, .int .w64 (BitVec.ofNat 64 targetRem), .v128 v] := by
  have ⟨hep, hes⟩ := E.err_sum_eq
  have hwt8 : (key &&& 7#64).truncate 8 = BitVec.ofNat 8 wt.toNat := by
    have htr : (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32)).truncate 8 = (key &&& 7#64).truncate 8 := by bv_solve
    rw [← htr]; exact hwt_bv
  have hB131 : ∀ (oldId : BitVec 32),
      (ptsToUninit c.slot 152 ∗ SsWithoutPpkOwn E.Block c.selfPtr sd ∗
        RustVecU8Own E.Block (c.selfPtr + 0xf8#64) .full ppk.baseKey ∗
        ptsToU32 (c.selfPtr + 0x110#64) .full 1#32 ∗ ptsToU32 (c.selfPtr + 0x114#64) .full oldId ∗
        ptsToU64 (c.selfPtr + 0x118#64) .full ppk.timestamp ∗
        ptsToU32 (c.selfPtr + 0x120#64) .full ppk.signedPreKeyId ∗ ptsTo (c.selfPtr + 0x124#64) .full padEnd ∗
        ProstBufCursorOwn c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur1.length)) cur1 ∗
        ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa) ⊢
        c.wp 131 [.int .w64 c.selfPtr, .int .w64 c.bufPtrPtr, .int .w64 (key &&& 7#64),
          .int .w64 (c.selfPtr + 0xf8#64), .int .w64 d1, .int .w64 (BitVec.ofNat 64 targetRem), .v128 v] := by
    intro oldId
    prog_enter; prog_steps
    refine wpProgOps_call_ext_gpr1
      (xs := [BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32), c.selfPtr + 0x114#64, c.bufPtrPtr])
      (F := ptsToUninit c.slot 152 ∗ SsWithoutPpkOwn E.Block c.selfPtr sd ∗
        RustVecU8Own E.Block (c.selfPtr + 0xf8#64) .full ppk.baseKey ∗
        ptsToU32 (c.selfPtr + 0x110#64) .full 1#32 ∗
        ptsToU64 (c.selfPtr + 0x118#64) .full ppk.timestamp ∗
        ptsToU32 (c.selfPtr + 0x120#64) .full ppk.signedPreKeyId ∗ ptsTo (c.selfPtr + 0x124#64) .full padEnd)
      rfl (ss_ext_int32_merge c wt (key &&& 7#64) (c.selfPtr + 0x114#64) oldId cur1 pa sa
        hwt8 (add_off_bound h344 (by decide)) hcur1_le hcur1_drop hbs_cap hbnd hpa_ve hsa_ve) rfl rfl ?_ ?_
    · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl)); sep_perm
    · intro r0; rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
      refine wpOps_isaRaw_preserveLow64 rfl fun v' hv' => ?_
      have hv1' : v'.truncate 64 = 1#64 := hv'.trans hv
      rcases hm : mergeInt32 wt cur1 with _ | ⟨vNew, cur2⟩
      · simp only [List.headD]
        refine Entails.trans (sepConj_mono_left _
            (Entails.trans (by sep_perm : _ ⊢ ProstDecodeErr0Own E.Block r0 ∗ _)
              (sepConj_mono_left _ (err0_peek_nz E.Block r0)))) ?_
        rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
        refine pure_sepConj_elim_left fun hnz => ?_
        have hmf_n : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = none := by
          rw [htag1]; simp [mergePendingPreKeyField, hm]
        obtain ⟨hres, hpo, hso⟩ := herr_field hmf_n
        rw [htag1] at hpo hso; simp only [ProtoMergeEnv.ppkFieldP, ProtoMergeEnv.ppkFieldS] at hpo hso
        prog_steps_block; prog_branch_false by simp [hnz]
        rw [uninit152_split_8_144 c.slot]
        prog_steps_block; prog_steps_block
        refine Entails.trans ?_
          (ppk_b158_err c sd padEnd r0 (ssSymAddr pl 32) 13#64 (ssSymAddr pl 30) 10#64
            { ppk with preKeyId := some oldId } (pa - E.err72P) (sa - E.err72S)
            h344 hpad4 hres (by omega) (by omega))
        dsimp only [PpkOwn, OptPpkIdOwn]; sep_perm
      · simp only [List.headD]
        rw [AtomSep.sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hr0, hcur2_le, hcur2_drop⟩ => ?_
        subst hr0; prog_steps_block; prog_steps_block; prog_steps_block
        have hmf_s : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 =
            some ({ ppk with preKeyId := some vNew }, cur2) := by
          rw [htag1]; simp [mergePendingPreKeyField, hm]
        obtain ⟨k, _, hk⟩ := mergePendingPreKeyField_some_drop hmf_s
        have hcur2_le1 : cur2.length ≤ cur1.length := by rw [hk, List.length_drop]; omega
        refine Entails.trans ?_
          (hcont v' hv1' { ppk with preKeyId := some vNew } cur2 pa sa hmf_s
            hcur2_le hcur2_drop hcur2_le1 (by omega) (by omega))
        dsimp only [PpkState, PpkOwn, OptPpkIdOwn]; sep_perm
  dsimp only [PpkState, PpkOwn]
  rcases hopt : ppk.preKeyId with _ | oldId
  · dsimp only [OptPpkIdOwn]
    refine Entails.trans (by sep_perm : _ ⊢
      (∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗
        ptsToU32 (c.selfPtr + 0x110#64) .full 0#32 ∗ ptsTo (c.selfPtr + 0x114#64) .full padId) ∗ _) ?_
    refine sepExists_sep_elim fun padId => ?_
    rw [AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun hpid4 => ?_
    prog_steps_block
    have h8 := ptsTo_join_u32_pad4 (c.selfPtr + 0x110#64) 0#32 padId hpid4
    rw [show (c.selfPtr + 0x110#64) + 4#64 = c.selfPtr + 0x114#64 by bv_omega] at h8
    sep_rw [h8]
    prog_steps_block
    have hsplit := ptsToU64_one_split (c.selfPtr + 0x110#64)
    rw [show (c.selfPtr + 0x110#64) + 4#64 = c.selfPtr + 0x114#64 by bv_omega] at hsplit
    refine Entails.trans ?_ (hB131 0#32)
    rw [hv]; dsimp only [Val.encodeLE, ptsToU64] at hsplit ⊢
    sep_rw [hsplit]; sep_perm
  · dsimp only [OptPpkIdOwn]
    prog_steps_block
    exact Entails.trans (by sep_perm) (hB131 oldId)

private theorem ppk_b122_tag2 (c : SSCtx E) (sd : ProtoSessionData) (padEnd : List (BitVec 8))
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : padEnd.length = 4)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (targetRem : Nat) (d1 : BitVec 64) (v : BitVec 128) (hv : v.truncate 64 = 1#64)
    (wt : WireType) (tag : Nat) (key : BitVec 64)
    (ppk : ProtoPendingPreKeyData) (cur1 : List (BitVec 8)) (pa sa : Nat) (htag2 : tag = 2)
    (hwt_bv : (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32)).truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hbp_ge : E.bytesP wt cur1 ≤ pa) (hbs_ge : E.bytesS wt cur1 ≤ sa)
    (herr_field : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = none →
      c.res = none ∧ c.physOut + E.ppkFieldP ppk tag wt cur1 ≤ pa ∧
        c.slotsOut + E.ppkFieldS ppk tag wt cur1 ≤ sa)
    (hcont : ∀ (v' : BitVec 128), v'.truncate 64 = 1#64 →
      ∀ (ppk1 : ProtoPendingPreKeyData) (cur2 : List (BitVec 8)) (pa1 sa1 : Nat),
      mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some (ppk1, cur2) →
      cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) → cur2.length ≤ cur1.length →
      pa - E.ppkFieldP ppk tag wt cur1 ≤ pa1 → sa - E.ppkFieldS ppk tag wt cur1 ≤ sa1 →
      PpkState c sd ppk1 padEnd cur2 pa1 sa1 ⊢
        c.wp 107 [.int .w64 c.selfPtr, .int .w64 c.bufPtrPtr, .int .w64 (c.selfPtr + 0xf8#64),
          .int .w64 d1, .int .w64 (BitVec.ofNat 64 targetRem), .v128 v']) :
    PpkState c sd ppk padEnd cur1 pa sa ⊢
      c.wp 122 [.int .w64 c.selfPtr, .int .w64 c.bufPtrPtr, .int .w64 (key &&& 7#64),
        .int .w64 (c.selfPtr + 0xf8#64), .int .w64 d1, .int .w64 (BitVec.ofNat 64 targetRem), .v128 v] := by
  dsimp only [PpkState, PpkOwn]
  have hwt8 : (key &&& 7#64).truncate 8 = BitVec.ofNat 8 wt.toNat := by
    have htr : (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32)).truncate 8 = (key &&& 7#64).truncate 8 := by bv_solve
    rw [← htr]; exact hwt_bv
  prog_enter; prog_steps
  refine wpProgOps_call_ext_gpr1
    (xs := [BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32), c.selfPtr + 0xf8#64, c.bufPtrPtr])
    (F := ptsToUninit c.slot 152 ∗ SsWithoutPpkOwn E.Block c.selfPtr sd ∗
      OptPpkIdOwn c.selfPtr ppk.preKeyId ∗ ptsToU64 (c.selfPtr + 0x118#64) .full ppk.timestamp ∗
      ptsToU32 (c.selfPtr + 0x120#64) .full ppk.signedPreKeyId ∗ ptsTo (c.selfPtr + 0x124#64) .full padEnd)
    rfl (ss_ext_bytes_merge c wt (key &&& 7#64) (c.selfPtr + 0xf8#64) ppk.baseKey cur1 pa sa
      hwt8 hcur1_le hcur1_drop hbs_cap hbnd hbp_ge hbs_ge) rfl rfl ?_ ?_
  · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl)); sep_perm
  · intro r0; rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
    refine wpOps_isaRaw_preserveLow64 rfl fun v' hv' => ?_
    have hv1' : v'.truncate 64 = 1#64 := hv'.trans hv
    rcases hm : mergeBytes wt cur1 with _ | ⟨vNew, cur2⟩
    · simp only [List.headD]
      refine Entails.trans (sepConj_mono_left _
          (Entails.trans (by sep_perm : _ ⊢ ProstDecodeErr0Own E.Block r0 ∗ _)
            (sepConj_mono_left _ (err0_peek_nz E.Block r0)))) ?_
      rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun hnz => ?_
      have hmf_n : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = none := by
        rw [htag2]; simp [mergePendingPreKeyField, hm]
      obtain ⟨hres, hpo, hso⟩ := herr_field hmf_n
      rw [htag2] at hpo hso; simp only [ProtoMergeEnv.ppkFieldP, ProtoMergeEnv.ppkFieldS] at hpo hso
      prog_steps_block; prog_branch_false by simp [hnz]
      rw [uninit152_split_8_144 c.slot]
      prog_steps_block; prog_steps_block
      refine Entails.trans ?_
        (ppk_b158_err c sd padEnd r0 (ssSymAddr pl 32) 13#64 (ssSymAddr pl 34) 8#64 ppk
          (pa - E.bytesP wt cur1 + E.errPushP) (sa - E.bytesS wt cur1 + E.errPushS)
          h344 hpad4 hres (by omega) (by omega))
      dsimp only [PpkOwn]; sep_perm
    · simp only [List.headD]
      rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hr0, hcur2_le, hcur2_drop⟩ => ?_
      subst hr0; prog_steps_block; prog_steps_block; prog_steps_block
      have hmf_s : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some ({ ppk with baseKey := vNew }, cur2) := by
        rw [htag2]; simp [mergePendingPreKeyField, hm]
      obtain ⟨k, _, hk⟩ := mergePendingPreKeyField_some_drop hmf_s
      have hcur2_le1 : cur2.length ≤ cur1.length := by rw [hk, List.length_drop]; omega
      refine Entails.trans ?_
        (hcont v' hv1' { ppk with baseKey := vNew } cur2 (pa - E.bytesP wt cur1) (sa - E.bytesS wt cur1)
          hmf_s hcur2_le hcur2_drop hcur2_le1
          (by rw [htag2]; simp only [ProtoMergeEnv.ppkFieldP]; omega)
          (by rw [htag2]; simp only [ProtoMergeEnv.ppkFieldS]; omega))
      dsimp only [PpkState, PpkOwn]; sep_perm

private theorem ppk_b124_gt2 (c : SSCtx E) (sd : ProtoSessionData) (padEnd : List (BitVec 8))
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : padEnd.length = 4) (hd32 : c.depth < 2 ^ 32)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (targetRem : Nat) (d1 : BitVec 64) (hd1_eq : d1.truncate 32 = BitVec.ofNat 32 (c.depth - 1))
    (v : BitVec 128) (hv : v.truncate 64 = 1#64) (wt : WireType) (tag : Nat) (key : BitVec 64)
    (ppk : ProtoPendingPreKeyData) (cur1 : List (BitVec 8)) (pa sa : Nat)
    (htag29 : tag < 2 ^ 29) (htgt2 : 2 < tag)
    (htag_eq32 : key.truncate 32 >>> 3 = BitVec.ofNat 32 tag)
    (htag_toNat : (key.truncate 32 >>> 3).toNat = tag)
    (hwt_bv : (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32)).truncate 8 = BitVec.ofNat 8 wt.toNat)
    (htag_bv : (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)).truncate 32 = BitVec.ofNat 32 tag)
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hpa_ve : E.errP ≤ pa) (hsa_ve : E.errS ≤ sa)
    (herr_field : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = none →
      c.res = none ∧ c.physOut + E.ppkFieldP ppk tag wt cur1 ≤ pa ∧
        c.slotsOut + E.ppkFieldS ppk tag wt cur1 ≤ sa)
    (hcont : ∀ (v' : BitVec 128), v'.truncate 64 = 1#64 →
      ∀ (ppk1 : ProtoPendingPreKeyData) (cur2 : List (BitVec 8)) (pa1 sa1 : Nat),
      mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some (ppk1, cur2) →
      cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) → cur2.length ≤ cur1.length →
      pa - E.ppkFieldP ppk tag wt cur1 ≤ pa1 → sa - E.ppkFieldS ppk tag wt cur1 ≤ sa1 →
      PpkState c sd ppk1 padEnd cur2 pa1 sa1 ⊢
        c.wp 107 [.int .w64 c.selfPtr, .int .w64 c.bufPtrPtr, .int .w64 (c.selfPtr + 0xf8#64),
          .int .w64 d1, .int .w64 (BitVec.ofNat 64 targetRem), .v128 v']) :
    PpkState c sd ppk padEnd cur1 pa sa ⊢
      c.wp 124 [.int .w64 c.selfPtr, .int .w64 (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)),
        .int .w64 c.bufPtrPtr, .int .w64 (key &&& 7#64), .int .w64 (c.selfPtr + 0xf8#64),
        .int .w64 d1, .int .w64 (BitVec.ofNat 64 targetRem), .v128 v] := by
  have ⟨hep, hes⟩ := E.err_sum_eq
  have hwt8 : (key &&& 7#64).truncate 8 = BitVec.ofNat 8 wt.toNat := by
    have htr : (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32)).truncate 8 = (key &&& 7#64).truncate 8 := by bv_solve
    rw [← htr]; exact hwt_bv
  prog_steps_block
  by_cases ht3 : tag = 3
  · prog_branch_true by simp only [beq_iff_eq]; rw [htag_eq32, ht3]
    dsimp only [PpkState, PpkOwn]
    prog_enter; prog_steps
    refine wpProgOps_call_ext_gpr1
      (xs := [BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32), c.selfPtr + 0x120#64, c.bufPtrPtr])
      (F := ptsToUninit c.slot 152 ∗ SsWithoutPpkOwn E.Block c.selfPtr sd ∗
        RustVecU8Own E.Block (c.selfPtr + 0xf8#64) .full ppk.baseKey ∗
        OptPpkIdOwn c.selfPtr ppk.preKeyId ∗ ptsToU64 (c.selfPtr + 0x118#64) .full ppk.timestamp ∗
        ptsTo (c.selfPtr + 0x124#64) .full padEnd)
      rfl (ss_ext_int32_merge c wt (key &&& 7#64) (c.selfPtr + 0x120#64) ppk.signedPreKeyId cur1 pa sa
        hwt8 (add_off_bound h344 (by decide)) hcur1_le hcur1_drop hbs_cap hbnd hpa_ve hsa_ve) rfl rfl ?_ ?_
    · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl)); sep_perm
    · intro r0; rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
      refine wpOps_isaRaw_preserveLow64 rfl fun v' hv' => ?_
      have hv1' : v'.truncate 64 = 1#64 := hv'.trans hv
      rcases hm : mergeInt32 wt cur1 with _ | ⟨vNew, cur2⟩
      · simp only [List.headD]
        refine Entails.trans (sepConj_mono_left _
            (Entails.trans (by sep_perm : _ ⊢ ProstDecodeErr0Own E.Block r0 ∗ _)
              (sepConj_mono_left _ (err0_peek_nz E.Block r0)))) ?_
        rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
        refine pure_sepConj_elim_left fun hnz => ?_
        have hmf_n : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = none := by
          rw [ht3]; simp [mergePendingPreKeyField, hm]
        obtain ⟨hres, hpo, hso⟩ := herr_field hmf_n
        rw [ht3] at hpo hso; simp only [ProtoMergeEnv.ppkFieldP, ProtoMergeEnv.ppkFieldS] at hpo hso
        prog_steps_block; prog_branch_true by simp [bne_iff_ne, hnz]
        rw [uninit152_split_8_144 c.slot]
        prog_steps_block
        refine Entails.trans ?_
          (ppk_b158_err c sd padEnd r0 (ssSymAddr pl 32) 13#64 (ssSymAddr pl 35) 17#64 ppk
            (pa - E.err72P) (sa - E.err72S) h344 hpad4 hres (by omega) (by omega))
        dsimp only [PpkOwn]; sep_perm
      · simp only [List.headD]
        rw [AtomSep.sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hr0, hcur2_le, hcur2_drop⟩ => ?_
        subst hr0; prog_steps_block; prog_steps_block; prog_steps_block
        have hmf_s : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 =
            some ({ ppk with signedPreKeyId := vNew }, cur2) := by
          rw [ht3]; simp [mergePendingPreKeyField, hm]
        obtain ⟨k, _, hk⟩ := mergePendingPreKeyField_some_drop hmf_s
        have hcur2_le1 : cur2.length ≤ cur1.length := by rw [hk, List.length_drop]; omega
        refine Entails.trans ?_
          (hcont v' hv1' { ppk with signedPreKeyId := vNew } cur2 pa sa hmf_s
            hcur2_le hcur2_drop hcur2_le1 (by omega) (by omega))
        dsimp only [PpkState, PpkOwn]; sep_perm
  · prog_branch_false by
      rw [Bool.eq_false_iff]; intro heq
      exact ht3 (key_tag_eq_of_sub_eq htag_toNat (by decide) (by simpa using heq))
    prog_steps_block
    by_cases ht4 : tag = 4
    · prog_branch_false by simp only [bne_eq_false_iff_eq]; rw [htag_eq32, ht4]
      dsimp only [PpkState, PpkOwn]
      prog_enter; prog_steps
      refine wpProgOps_call_ext_gpr1
        (xs := [BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32), c.selfPtr + 0x118#64, c.bufPtrPtr])
        (F := ptsToUninit c.slot 152 ∗ SsWithoutPpkOwn E.Block c.selfPtr sd ∗
          RustVecU8Own E.Block (c.selfPtr + 0xf8#64) .full ppk.baseKey ∗
          OptPpkIdOwn c.selfPtr ppk.preKeyId ∗
          ptsToU32 (c.selfPtr + 0x120#64) .full ppk.signedPreKeyId ∗ ptsTo (c.selfPtr + 0x124#64) .full padEnd)
        rfl (ss_ext_uint64_merge c wt (key &&& 7#64) (c.selfPtr + 0x118#64) ppk.timestamp cur1 pa sa
          hwt8 (add_off_bound h344 (by decide)) hcur1_le hcur1_drop hbs_cap hbnd hpa_ve hsa_ve) rfl rfl ?_ ?_
      · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl)); sep_perm
      · intro r0; rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
        refine wpOps_isaRaw_preserveLow64 rfl fun v' hv' => ?_
        have hv1' : v'.truncate 64 = 1#64 := hv'.trans hv
        rcases hm : mergeUint64 wt cur1 with _ | ⟨vNew, cur2⟩
        · simp only [List.headD]
          refine Entails.trans (sepConj_mono_left _
              (Entails.trans (by sep_perm : _ ⊢ ProstDecodeErr0Own E.Block r0 ∗ _)
                (sepConj_mono_left _ (err0_peek_nz E.Block r0)))) ?_
          rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
          refine pure_sepConj_elim_left fun hnz => ?_
          have hmf_n : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = none := by
            rw [ht4]; simp [mergePendingPreKeyField, hm]
          obtain ⟨hres, hpo, hso⟩ := herr_field hmf_n
          rw [ht4] at hpo hso; simp only [ProtoMergeEnv.ppkFieldP, ProtoMergeEnv.ppkFieldS] at hpo hso
          prog_steps_block; prog_branch_false by simp [hnz]
          rw [uninit152_split_8_144 c.slot]
          prog_steps_block; prog_steps_block
          refine Entails.trans ?_
            (ppk_b158_err c sd padEnd r0 (ssSymAddr pl 32) 13#64 (ssSymAddr pl 33) 9#64 ppk
              (pa - E.err72P) (sa - E.err72S) h344 hpad4 hres (by omega) (by omega))
          dsimp only [PpkOwn]; sep_perm
        · simp only [List.headD]
          rw [AtomSep.sepConj_assoc]
          refine pure_sepConj_elim_left fun ⟨hr0, hcur2_le, hcur2_drop⟩ => ?_
          subst hr0; prog_steps_block; prog_steps_block; prog_steps_block
          have hmf_s : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 =
              some ({ ppk with timestamp := vNew }, cur2) := by
            rw [ht4]; simp [mergePendingPreKeyField, hm]
          obtain ⟨k, _, hk⟩ := mergePendingPreKeyField_some_drop hmf_s
          have hcur2_le1 : cur2.length ≤ cur1.length := by rw [hk, List.length_drop]; omega
          refine Entails.trans ?_
            (hcont v' hv1' { ppk with timestamp := vNew } cur2 pa sa hmf_s
              hcur2_le hcur2_drop hcur2_le1 (by omega) (by omega))
          dsimp only [PpkState, PpkOwn]; sep_perm
    · prog_branch_true by
        rw [bne_iff_ne]; intro heq
        exact ht4 (key_tag_eq_of_sub_eq htag_toNat (by decide) heq)
      exact ppk_b128_skip c sd padEnd h344 hpad4 hd32 hbs_cap hbnd targetRem d1 hd1_eq v hv wt tag key ppk
        cur1 pa sa htag29 (by omega) (by omega) ht3 ht4 hwt_bv htag_bv hcur1_le hcur1_drop
        hpa_ve hsa_ve herr_field hcont

private theorem ppk_b116_dispatch (c : SSCtx E) (sd : ProtoSessionData) (padEnd : List (BitVec 8))
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : padEnd.length = 4) (hd32 : c.depth < 2 ^ 32)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (targetRem : Nat) (d1 : BitVec 64) (hd1_eq : d1.truncate 32 = BitVec.ofNat 32 (c.depth - 1))
    (v : BitVec 128) (hv : v.truncate 64 = 1#64) (fuel : Nat) (key : BitVec 64)
    (ppk : ProtoPendingPreKeyData) (b0 : BitVec 8) (rest cur1 : List (BitVec 8)) (pa sa : Nat)
    (hnot_le : ¬ (b0 :: rest).length ≤ targetRem) (hdv : decodeVarint (b0 :: rest) = some (key, cur1))
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hpa_in : genLoopCost (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldP E.errP targetRem (fuel + 1) ppk (b0 :: rest) ≤ pa)
    (hsa_in : genLoopCost (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldS E.errS targetRem (fuel + 1) ppk (b0 :: rest) ≤ sa)
    (hpa_ve : E.errP ≤ pa) (hsa_ve : E.errS ≤ sa)
    (herr_out : decodeSubmessageLoop (mergePendingPreKeyField (c.depth - 1)) targetRem (fuel + 1) ppk (b0 :: rest) = none →
      c.res = none ∧
      c.physOut ≤ pa - genLoopCost (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldP E.errP targetRem (fuel + 1) ppk (b0 :: rest) ∧
      c.slotsOut ≤ sa - genLoopCost (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldS E.errS targetRem (fuel + 1) ppk (b0 :: rest))
    (hcontinue : ∀ (v' : BitVec 128), v'.truncate 64 = 1#64 →
      ∀ (tag : Nat) (wt : WireType) (ppk1 : ProtoPendingPreKeyData) (cur2 : List (BitVec 8)) (pa1 sa1 : Nat),
      decodeKey (b0 :: rest) = some ((tag, wt), cur1) →
      mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some (ppk1, cur2) →
      cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) → cur2.length ≤ cur1.length →
      pa - E.ppkFieldP ppk tag wt cur1 ≤ pa1 → sa - E.ppkFieldS ppk tag wt cur1 ≤ sa1 →
      PpkState c sd ppk1 padEnd cur2 pa1 sa1 ⊢
        c.wp 107 [.int .w64 c.selfPtr, .int .w64 c.bufPtrPtr, .int .w64 (c.selfPtr + 0xf8#64),
          .int .w64 d1, .int .w64 (BitVec.ofNat 64 targetRem), .v128 v']) :
    PpkState c sd ppk padEnd cur1 pa sa ⊢
      c.wp 116 [.int .w64 c.selfPtr, .int .w64 c.bufPtrPtr, .int .w64 key,
        .int .w64 (c.selfPtr + 0xf8#64), .int .w64 d1, .int .w64 (BitVec.ofNat 64 targetRem), .v128 v] := by
  have ⟨hep, hes⟩ := E.err_sum_eq
  prog_steps_block
  by_cases hhi : (key >>> 32 != 0#64) = true
  · prog_branch_true by exact hhi
    have hdk : decodeKey (b0 :: rest) = none := decodeKey_none_of_hi32 hdv hhi
    obtain ⟨hloop_n, hcostP⟩ := genLoopCost_of_decodeKey_none (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldP E.errP targetRem fuel ppk (b0 :: rest) hnot_le hdk
    obtain ⟨_, hcostS⟩ := genLoopCost_of_decodeKey_none (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldS E.errS targetRem fuel ppk (b0 :: rest) hnot_le hdk
    obtain ⟨hres, hpo, hso⟩ := herr_out hloop_n
    rw [hcostP] at hpo; rw [hcostS] at hso
    dsimp only [PpkState]
    refine Entails.trans ?_ (ss_wp_elim_bupd c 144 _)
    sep_rw [ptsTo_forget_cursor c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur1.length)) cur1]
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    rw [uninit152_split_48_104 c.slot, uninit48_split_8_8_32 c.slot]
    prog_steps_block; prog_steps_block
    have h16 := ptsTo_append (addr := c.slot) (dq := .full)
      (bs1 := leBytes64 0x8000000000000004#64) (bs2 := leBytes64 key) (by simp [leBytes64])
    rw [AtomSep.length_leBytes64] at h16
    refine Entails.trans ?_ (ss_b101_err c { sd with pendingPreKey := some ppk }
      (leBytes64 0x8000000000000004#64 ++ leBytes64 key) 32 pa sa hres (by simp [leBytes64])
      (fun pad32 h32 => by
        rw [List.append_assoc]
        exact LibsignalBinary.Proofs.Protocol.SessionMerge1.prostKindNonOwning_of_word _
          (by simp [leBytes64, h32]) (k := 4) (by decide) (by decide))
      (by omega) (by omega))
    dsimp only [PpkOwn, Val.encodeLE, ptsToU64]
    sep_rw [pack_session_with_ppk E.Block c.selfPtr sd ppk padEnd h344 hpad4]
    rw [show (leBytes64 0x8000000000000004#64 ++ leBytes64 key).length = 16 by simp [leBytes64]]
    sep_rw [← h16]; sep_perm
  · have hhi_f : (key >>> 32 != 0#64) = false := Bool.eq_false_iff.mpr hhi
    prog_branch_false by exact hhi_f
    prog_steps_block
    by_cases hwt6 : 6#64 ≤ (key &&& 7#64)
    · prog_branch_true by simp [BitVec.ule, BitVec.le_def] at hwt6 ⊢; omega
      have hdk : decodeKey (b0 :: rest) = none := decodeKey_none_of_wt_ge6 hdv hhi_f hwt6
      obtain ⟨hloop_n, hcostP⟩ := genLoopCost_of_decodeKey_none (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldP E.errP targetRem fuel ppk (b0 :: rest) hnot_le hdk
      obtain ⟨_, hcostS⟩ := genLoopCost_of_decodeKey_none (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldS E.errS targetRem fuel ppk (b0 :: rest) hnot_le hdk
      obtain ⟨hres, hpo, hso⟩ := herr_out hloop_n
      rw [hcostP] at hpo; rw [hcostS] at hso
      dsimp only [PpkState]
      refine Entails.trans ?_ (ss_wp_elim_bupd c 146 _)
      sep_rw [ptsTo_forget_cursor c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur1.length)) cur1]
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      rw [uninit152_split_48_104 c.slot, uninit48_split_8_8_32 c.slot]
      prog_steps_block
      have h16 := ptsTo_append (addr := c.slot) (dq := .full)
        (bs1 := leBytes64 0x8000000000000003#64) (bs2 := leBytes64 (key &&& 7#64)) (by simp [leBytes64])
      rw [AtomSep.length_leBytes64] at h16
      refine Entails.trans ?_ (ss_b101_err c { sd with pendingPreKey := some ppk }
        (leBytes64 0x8000000000000003#64 ++ leBytes64 (key &&& 7#64)) 32 pa sa hres (by simp [leBytes64])
        (fun pad32 h32 => by
          rw [List.append_assoc]
          exact LibsignalBinary.Proofs.Protocol.SessionMerge1.prostKindNonOwning_of_word _
            (by simp [leBytes64, h32]) (k := 3) (by decide) (by decide))
        (by omega) (by omega))
      dsimp only [PpkOwn, Val.encodeLE, ptsToU64]
      sep_rw [pack_session_with_ppk E.Block c.selfPtr sd ppk padEnd h344 hpad4]
      rw [show (leBytes64 0x8000000000000003#64 ++ leBytes64 (key &&& 7#64)).length = 16 by simp [leBytes64]]
      sep_rw [← h16]; sep_perm
    · prog_branch_false by
        rw [Bool.eq_false_iff]; intro hge
        exact hwt6 (by simpa [BitVec.ule, BitVec.le_def] using hge)
      have hlt6 : key &&& 7#64 < 6#64 := BitVec.not_le.mp hwt6
      prog_steps_block
      by_cases htag0 : (key.truncate 32 >>> 3 == 0#32) = true
      · prog_branch_true by exact htag0
        have hdk : decodeKey (b0 :: rest) = none := decodeKey_none_of_tag0 hdv hhi_f hlt6 htag0
        obtain ⟨hloop_n, hcostP⟩ := genLoopCost_of_decodeKey_none (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldP E.errP targetRem fuel ppk (b0 :: rest) hnot_le hdk
        obtain ⟨_, hcostS⟩ := genLoopCost_of_decodeKey_none (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldS E.errS targetRem fuel ppk (b0 :: rest) hnot_le hdk
        obtain ⟨hres, hpo, hso⟩ := herr_out hloop_n
        rw [hcostP] at hpo; rw [hcostS] at hso
        dsimp only [PpkState]
        refine Entails.trans ?_ (ss_wp_elim_bupd c 148 _)
        sep_rw [ptsTo_forget_cursor c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur1.length)) cur1]
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        prog_steps_block
        refine Entails.trans ?_ (ss_b100_err c { sd with pendingPreKey := some ppk } 0x8000000000000005#64 pa sa hres
          (fun pad40 h40 => LibsignalBinary.Proofs.Protocol.SessionMerge1.prostKindNonOwning_of_word _ h40 (k := 5) (by decide) (by decide))
          (by omega) (by omega))
        dsimp only [PpkOwn]
        sep_rw [pack_session_with_ppk E.Block c.selfPtr sd ppk padEnd h344 hpad4]; sep_perm
      · have htag0_f : (key.truncate 32 >>> 3 == 0#32) = false := Bool.eq_false_iff.mpr htag0
        prog_branch_false by exact htag0_f
        set tag := key.toNat / 8
        obtain ⟨wt, hwt_eq, htag_eq32, htag_ge1, htag29, hdk_s⟩ := decodeKey_some_of_valid hdv hhi_f hlt6 htag0_f
        change BitVec.truncate 32 key >>> 3 = BitVec.ofNat 32 tag at htag_eq32
        change decodeKey (b0 :: rest) = some ((tag, wt), cur1) at hdk_s
        have htag_toNat : (key.truncate 32 >>> 3).toNat = tag := by
          rw [htag_eq32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hwt_bv : (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32)).truncate 8 = BitVec.ofNat 8 wt.toNat := by
          have htr : (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32)).truncate 8 = (key &&& 7#64).truncate 8 := by bv_solve
          rw [htr, hwt_eq]; cases wt <;> decide
        have htag_bv : (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)).truncate 32 = BitVec.ofNat 32 tag := by
          have htr : (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)).truncate 32 = key.truncate 32 >>> 3 := by bv_solve
          rw [htr, htag_eq32]
        have hcostP_eq := genLoopCost_of_decodeKey_some (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldP E.errP targetRem fuel ppk (b0 :: rest) cur1 tag wt hnot_le hdk_s
        have hcostS_eq := genLoopCost_of_decodeKey_some (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldS E.errS targetRem fuel ppk (b0 :: rest) cur1 tag wt hnot_le hdk_s
        have herr_field : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = none →
            c.res = none ∧ c.physOut + E.ppkFieldP ppk tag wt cur1 ≤ pa ∧ c.slotsOut + E.ppkFieldS ppk tag wt cur1 ≤ sa := by
          intro hm
          have hln : decodeSubmessageLoop (mergePendingPreKeyField (c.depth - 1)) targetRem (fuel + 1) ppk (b0 :: rest) = none := by
            rw [decodeSubmessageLoop]; simp only [hnot_le, ↓reduceIte, hdk_s]; rw [hm]
          obtain ⟨hr, hpo, hso⟩ := herr_out hln
          rw [hcostP_eq, hm] at hpo; rw [hcostS_eq, hm] at hso
          exact ⟨hr, by omega, by omega⟩
        have hcont' : ∀ (v' : BitVec 128), v'.truncate 64 = 1#64 →
            ∀ (ppk1 : ProtoPendingPreKeyData) (cur2 : List (BitVec 8)) (pa1 sa1 : Nat),
            mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some (ppk1, cur2) →
            cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) → cur2.length ≤ cur1.length →
            pa - E.ppkFieldP ppk tag wt cur1 ≤ pa1 → sa - E.ppkFieldS ppk tag wt cur1 ≤ sa1 →
            PpkState c sd ppk1 padEnd cur2 pa1 sa1 ⊢
              c.wp 107 [.int .w64 c.selfPtr, .int .w64 c.bufPtrPtr, .int .w64 (c.selfPtr + 0xf8#64),
                .int .w64 d1, .int .w64 (BitVec.ofNat 64 targetRem), .v128 v'] :=
          fun v' hv' ppk1 cur2 pa1 sa1 hmf => hcontinue v' hv' tag wt ppk1 cur2 pa1 sa1 hdk_s hmf
        have htag_toInt : (BitVec.ofNat 32 tag).toInt = (tag : Int) := by
          rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show tag < 2 ^ 32 by omega)]
          split <;> omega
        prog_steps_block
        by_cases hgt2 : 2 < tag
        · prog_branch_true by
            rw [htag_eq32]; simp only [BitVec.slt, htag_toInt, show (2#32 : BitVec 32).toInt = 2 from rfl, decide_eq_true_eq]; omega
          exact ppk_b124_gt2 c sd padEnd h344 hpad4 hd32 hbs_cap hbnd targetRem d1 hd1_eq v hv wt tag key ppk
            cur1 pa sa htag29 hgt2 htag_eq32 htag_toNat hwt_bv htag_bv hcur1_le hcur1_drop
            hpa_ve hsa_ve herr_field hcont'
        · prog_branch_false by
            rw [htag_eq32]; simp only [BitVec.slt, htag_toInt, show (2#32 : BitVec 32).toInt = 2 from rfl, decide_eq_false_iff_not]; omega
          prog_steps_block
          by_cases ht1 : tag = 1
          · prog_branch_true by simp only [beq_iff_eq]; rw [htag_eq32, ht1]
            exact ppk_b129_tag1 c sd padEnd h344 hpad4 hbs_cap hbnd targetRem d1 v hv wt tag key ppk
              cur1 pa sa ht1 hwt_bv hcur1_le hcur1_drop hpa_ve hsa_ve herr_field hcont'
          · prog_branch_false by
              rw [Bool.eq_false_iff]; intro heq
              exact ht1 (key_tag_eq_of_sub_eq htag_toNat (by decide) (by simpa using heq))
            have ht2 : tag = 2 := by omega
            prog_steps_block
            prog_branch_false by simp only [bne_eq_false_iff_eq]; rw [htag_eq32, ht2]
            have hbp_ge : E.bytesP wt cur1 ≤ pa := by
              rw [hcostP_eq, ht2] at hpa_in; simp only [ProtoMergeEnv.ppkFieldP] at hpa_in; omega
            have hbs_ge : E.bytesS wt cur1 ≤ sa := by
              rw [hcostS_eq, ht2] at hsa_in; simp only [ProtoMergeEnv.ppkFieldS] at hsa_in; omega
            exact ppk_b122_tag2 c sd padEnd h344 hpad4 hbs_cap hbnd targetRem d1 v hv wt tag key ppk
              cur1 pa sa ht2 hwt_bv hcur1_le hcur1_drop hbp_ge hbs_ge herr_field hcont'

private theorem ppk_b112_slice (c : SSCtx E) (sd : ProtoSessionData) (padEnd : List (BitVec 8))
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : padEnd.length = 4)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (targetRem : Nat) (d1 : BitVec 64) (v : BitVec 128) (hv : v.truncate 64 = 1#64)
    (fuel : Nat) (ppk : ProtoPendingPreKeyData) (b0 : BitVec 8) (rest : List (BitVec 8)) (pa sa : Nat)
    (hbp8 : c.bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl16 : c.slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hcur_le : (b0 :: rest).length ≤ c.bs.length)
    (hdrop : b0 :: rest = c.bs.drop (c.bs.length - (b0 :: rest).length))
    (hnot_le : ¬ (b0 :: rest).length ≤ targetRem)
    (hsafe : 11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast (List.cons_ne_nil _ _)).getLsbD 7 = false)
    (hpa_ve : E.errP ≤ pa) (hsa_ve : E.errS ≤ sa)
    (herr_out : decodeSubmessageLoop (mergePendingPreKeyField (c.depth - 1)) targetRem (fuel + 1) ppk (b0 :: rest) = none →
      c.res = none ∧
      c.physOut ≤ pa - genLoopCost (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldP E.errP targetRem (fuel + 1) ppk (b0 :: rest) ∧
      c.slotsOut ≤ sa - genLoopCost (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldS E.errS targetRem (fuel + 1) ppk (b0 :: rest))
    (hB116 : ∀ (v' : BitVec 128), v'.truncate 64 = 1#64 →
      ∀ (key : BitVec 64) (cur1 : List (BitVec 8)),
      decodeVarint (b0 :: rest) = some (key, cur1) →
      cur1.length ≤ c.bs.length → cur1 = c.bs.drop (c.bs.length - cur1.length) →
      PpkState c sd ppk padEnd cur1 pa sa ⊢
        c.wp 116 [.int .w64 c.selfPtr, .int .w64 c.bufPtrPtr, .int .w64 key,
          .int .w64 (c.selfPtr + 0xf8#64), .int .w64 d1, .int .w64 (BitVec.ofNat 64 targetRem), .v128 v']) :
    (ptsToUninit c.slot 152 ∗ PpkOwn c sd ppk padEnd ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
      ptsToU64 c.slicePtr .full (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))) ∗
      ptsToU64 (c.slicePtr + 8#64) .full (BitVec.ofNat 64 (rest.length + 1)) ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa) ⊢
      c.wp 112 [.int .w64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))),
        .int .w64 (BitVec.ofNat 64 (rest.length + 1)), .int .w64 (c.selfPtr + 0xf8#64),
        .int .w64 d1, .int .w64 (BitVec.ofNat 64 targetRem), .int .w64 c.slicePtr,
        .int .w64 c.selfPtr, .int .w64 c.bufPtrPtr, .v128 v] := by
  have ⟨hep, hes⟩ := E.err_sum_eq
  rw [uninit152_split_24_128 c.slot]
  prog_enter; prog_steps
  refine wpProgOps_call_ext_gpr0
    (xs := [c.slot, c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1)),
            BitVec.ofNat 64 (rest.length + 1)])
    (F := ptsToUninit (c.slot + 24#64) 128 ∗ PpkOwn c sd ppk padEnd ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
      ptsToU64 c.slicePtr .full (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))) ∗
      ptsToU64 (c.slicePtr + 8#64) .full (BitVec.ofNat 64 (rest.length + 1)))
    rfl (ss_ext_varint_slice c (b0 :: rest) pa sa ⟨List.cons_ne_nil _ _, hsafe⟩ hcur_le hdrop hbs_cap hbnd hpa_ve hsa_ve) rfl rfl ?_ ?_
  · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl)); sep_perm
  · refine wpOps_isaRaw_preserveLow64 rfl fun v' hv' => ?_
    have hv1' : v'.truncate 64 = 1#64 := hv'.trans hv
    rcases hdv : decodeVarint (b0 :: rest) with _ | ⟨vOut, cur1⟩
    · refine sepExists_sep_elim fun boxPtr => sepExists_sep_elim fun pad8 => ?_
      rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hp8, _⟩ => ?_
      rw [ptsToU64_one_split c.slot]
      prog_steps_block; prog_steps_block
      have hdk : decodeKey (b0 :: rest) = none := decodeKey_none_of_varint_none hdv
      obtain ⟨hloop_n, hcostP⟩ := genLoopCost_of_decodeKey_none (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldP E.errP targetRem fuel ppk (b0 :: rest) hnot_le hdk
      obtain ⟨_, hcostS⟩ := genLoopCost_of_decodeKey_none (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldS E.errS targetRem fuel ppk (b0 :: rest) hnot_le hdk
      obtain ⟨hres, hpo, hso⟩ := herr_out hloop_n
      rw [hcostP] at hpo; rw [hcostS] at hso
      refine Entails.trans ?_ (ss_wp_elim_bupd c 102 _)
      dsimp only [ptsToU32, ptsToU64]
      sep_rw [forget_res24_err_152 c.slot boxPtr hp8]
      sep_rw [forget_slice16_pair c.slicePtr
        (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))) (BitVec.ofNat 64 (rest.length + 1))]
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      refine Entails.trans ?_ (ss_b102_err_le2 c { sd with pendingPreKey := some ppk } boxPtr 0
        (pa - E.err72P) (sa - E.err72S) hres (by decide) (by omega) (by omega))
      dsimp only [PpkOwn]
      sep_rw [prostDecodeErrLe_of_err0 E.Block 2 boxPtr]
      sep_rw [pack_session_with_ppk E.Block c.selfPtr sd ppk padEnd h344 hpad4]; sep_perm
    · obtain ⟨hnot_lt, hcur1_le, hcur1_drop, hcur_adv⟩ :=
        slice_varint_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop hdv
      dsimp only
      rw [ptsToU64_zero_split c.slot]
      prog_steps_block; prog_steps_block
      prog_branch_false by
        rw [Bool.eq_false_iff]; intro hlt; exact hnot_lt (by simpa [BitVec.ult] using hlt)
      prog_steps_block
      refine Entails.trans ?_ (ss_wp_elim_bupd c 115 _)
      dsimp only [ptsToU32, ptsToU64]
      sep_rw [forget_res24_ok_152 c.slot vOut (BitVec.ofNat 64 (rest.length + 1 - cur1.length))]
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      prog_steps_block
      have hptr_eq : c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1)) +
          BitVec.ofNat 64 (rest.length + 1 - cur1.length) =
          c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1) + (rest.length + 1 - cur1.length)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      refine Entails.trans ?_ (hB116 v' hv1' vOut cur1 hdv hcur1_le hcur1_drop)
      dsimp only [PpkState, Val.encodeLE, ptsToU64]
      simp only [List.length_cons]
      rw [hptr_eq]
      sep_rw [hcur_adv]; sep_perm

private theorem ppk_loop_b107 (c : SSCtx E) (sd : ProtoSessionData) (padEnd : List (BitVec 8))
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : padEnd.length = 4) (hd32 : c.depth < 2 ^ 32)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (targetRem : Nat) (d1 : BitVec 64) (hd1_eq : d1.truncate 32 = BitVec.ofNat 32 (c.depth - 1))
    (hrem_le : targetRem ≤ c.bs.length) :
    ∀ (fuel : Nat) (v : BitVec 128), v.truncate 64 = 1#64 →
    ∀ (ppk : ProtoPendingPreKeyData) (cur : List (BitVec 8)) (pa sa : Nat),
      cur.length - targetRem < fuel →
      cur.length ≤ c.bs.length → cur = c.bs.drop (c.bs.length - cur.length) →
      genLoopCost (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldP E.errP targetRem fuel ppk cur ≤ pa →
      genLoopCost (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldS E.errS targetRem fuel ppk cur ≤ sa →
      (decodeSubmessageLoop (mergePendingPreKeyField (c.depth - 1)) targetRem fuel ppk cur = none →
        c.res = none ∧
        c.physOut ≤ pa - genLoopCost (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldP E.errP targetRem fuel ppk cur ∧
        c.slotsOut ≤ sa - genLoopCost (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldS E.errS targetRem fuel ppk cur) →
      (∀ ppk' cur', decodeSubmessageLoop (mergePendingPreKeyField (c.depth - 1)) targetRem fuel ppk cur = some (ppk', cur') →
        c.res = some ({ sd with pendingPreKey := some ppk' }, cur') ∧
        c.physOut ≤ pa - genLoopCost (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldP E.errP targetRem fuel ppk cur ∧
        c.slotsOut ≤ sa - genLoopCost (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldS E.errS targetRem fuel ppk cur) →
      PpkState c sd ppk padEnd cur pa sa ⊢
        c.wp 107 [.int .w64 c.selfPtr, .int .w64 c.bufPtrPtr, .int .w64 (c.selfPtr + 0xf8#64),
          .int .w64 d1, .int .w64 (BitVec.ofNat 64 targetRem), .v128 v] := by
  have hbs_lt64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have hrem_lt64 : targetRem < 2 ^ 64 := by omega
  have ⟨hep, hes⟩ := E.err_sum_eq
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ hlt; omega
  | succ fuel ih =>
    intro v hv ppk cur pa sa hfuel hcur_le hdrop hpa_in hsa_in herr_out hok_out
    have hB116 : ∀ (b0 : BitVec 8) (rest : List (BitVec 8)), cur = b0 :: rest →
        ¬ (b0 :: rest).length ≤ targetRem → E.errP ≤ pa → E.errS ≤ sa →
        ∀ (v' : BitVec 128), v'.truncate 64 = 1#64 →
        ∀ (key : BitVec 64) (cur1 : List (BitVec 8)),
          decodeVarint (b0 :: rest) = some (key, cur1) →
          cur1.length ≤ c.bs.length → cur1 = c.bs.drop (c.bs.length - cur1.length) →
          PpkState c sd ppk padEnd cur1 pa sa ⊢
            c.wp 116 [.int .w64 c.selfPtr, .int .w64 c.bufPtrPtr, .int .w64 key,
              .int .w64 (c.selfPtr + 0xf8#64), .int .w64 d1, .int .w64 (BitVec.ofNat 64 targetRem), .v128 v'] := by
      intro b0 rest hcur_eq hnot_le hpa_ve hsa_ve v' hv' key cur1 hdv hcur1_le hcur1_drop; subst hcur_eq
      have hcur1_lt := (decodeVarint_len_drop hdv).2.1
      exact ppk_b116_dispatch c sd padEnd h344 hpad4 hd32 hbs_cap hbnd targetRem d1 hd1_eq v' hv'
        fuel key ppk b0 rest cur1 pa sa hnot_le hdv hcur1_le hcur1_drop hpa_in hsa_in hpa_ve hsa_ve herr_out
        (fun v'' hv'' tag wt ppk1 cur2 pa1 sa1 hdk_s hmf hcur2_le hcur2_drop hcur2_le1 hpa1 hsa1 => by
          have hcp := genLoopCost_of_decodeKey_some (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldP
            E.errP targetRem fuel ppk (b0 :: rest) cur1 tag wt hnot_le hdk_s
          have hcs' := genLoopCost_of_decodeKey_some (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldS
            E.errS targetRem fuel ppk (b0 :: rest) cur1 tag wt hnot_le hdk_s
          rw [hmf] at hcp hcs'; dsimp only at hcp hcs'
          have hloop_step : decodeSubmessageLoop (mergePendingPreKeyField (c.depth - 1)) targetRem (fuel + 1) ppk (b0 :: rest) =
              decodeSubmessageLoop (mergePendingPreKeyField (c.depth - 1)) targetRem fuel ppk1 cur2 := by
            rw [decodeSubmessageLoop]; simp only [hnot_le, ↓reduceIte, hdk_s]; rw [hmf]
          exact ih v'' hv'' ppk1 cur2 pa1 sa1 (by omega) hcur2_le hcur2_drop
            (by rw [hcp] at hpa_in; omega) (by rw [hcs'] at hsa_in; omega)
            (fun hn => by rw [← hloop_step] at hn; obtain ⟨hres, hpo, hso⟩ := herr_out hn; rw [hcp] at hpo; rw [hcs'] at hso; exact ⟨hres, by omega, by omega⟩)
            (fun p' c' hs => by rw [← hloop_step] at hs; obtain ⟨hres, hpo, hso⟩ := hok_out p' c' hs; rw [hcp] at hpo; rw [hcs'] at hso; exact ⟨hres, by omega, by omega⟩))
    dsimp only [PpkState, ProstBufCursorOwn]
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜c.bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ c.slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
        (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur.length)).toNat + cur.length ≤ 2 ^ 64⌝ ∗ _)
      (pure_sepConj_elim_left fun ⟨hbp8, hsl16, hcur_bd⟩ => ?_)
    prog_steps_block
    by_cases hle : cur.length ≤ targetRem
    · prog_branch_true by
        simp only [BitVec.ule, ofNat64_toNat (Nat.lt_of_le_of_lt hcur_le hbs_lt64), ofNat64_toNat hrem_lt64, decide_eq_true_eq]; exact hle
      prog_steps_block
      by_cases heq : cur.length = targetRem
      · prog_branch_true by rw [heq]; simp
        have hok_s : decodeSubmessageLoop (mergePendingPreKeyField (c.depth - 1)) targetRem (fuel + 1) ppk cur = some (ppk, cur) := by
          rw [decodeSubmessageLoop]; simp [heq]
        obtain ⟨hres, hpo, hso⟩ := hok_out ppk cur hok_s
        have hcp0 : genLoopCost (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldP E.errP targetRem (fuel + 1) ppk cur = 0 := by
          rw [genLoopCost]; simp [heq]
        have hcs0 : genLoopCost (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldS E.errS targetRem (fuel + 1) ppk cur = 0 := by
          rw [genLoopCost]; simp [heq]
        rw [hcp0] at hpo; rw [hcs0] at hso
        refine Entails.trans ?_ (ss_b142_ok c { sd with pendingPreKey := some ppk } cur hres)
        dsimp only [PpkOwn]
        sep_rw [pack_session_with_ppk E.Block c.selfPtr sd ppk padEnd h344 hpad4]
        sep_rw [pack_cursor_u64 hbp8 hsl16 hcur_bd]
        sep_rw [E.Heap_mono (pa := pa) (sa := sa) (pa' := c.physOut) (sa' := c.slotsOut) (by omega) (by omega)]; sep_perm
      · prog_branch_false by
          rw [Bool.eq_false_iff]; intro hbv
          have htn := congrArg BitVec.toNat (by simpa using hbv : BitVec.ofNat 64 cur.length = BitVec.ofNat 64 targetRem)
          rw [ofNat64_toNat (Nat.lt_of_le_of_lt hcur_le hbs_lt64), ofNat64_toNat hrem_lt64] at htn; exact heq htn
        have hln : decodeSubmessageLoop (mergePendingPreKeyField (c.depth - 1)) targetRem (fuel + 1) ppk cur = none := by
          rw [decodeSubmessageLoop]; simp [hle, heq]
        have hcp : genLoopCost (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldP E.errP targetRem (fuel + 1) ppk cur = E.errP := by
          rw [genLoopCost]; simp [hle, heq]
        have hcs : genLoopCost (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldS E.errS targetRem (fuel + 1) ppk cur = E.errS := by
          rw [genLoopCost]; simp [hle, heq]
        obtain ⟨hres, hpo, hso⟩ := herr_out hln
        rw [hcp] at hpo hpa_in; rw [hcs] at hso hsa_in
        refine Entails.trans ?_ (ss_wp_elim_bupd c 149 _)
        sep_rw [forget_slice16_pair c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur.length)) (BitVec.ofNat 64 cur.length)]
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        prog_steps_block
        refine Entails.trans ?_ (ss_b100_err c { sd with pendingPreKey := some ppk } 0x8000000000000008#64 pa sa hres
          (fun pad40 h40 => LibsignalBinary.Proofs.Protocol.SessionMerge1.prostKindNonOwning_of_word _ h40 (k := 8) (by decide) (by decide))
          (by omega) (by omega))
        dsimp only [PpkOwn]
        sep_rw [pack_session_with_ppk E.Block c.selfPtr sd ppk padEnd h344 hpad4]; sep_perm
    · prog_branch_false by
        rw [Bool.eq_false_iff]; intro hle_bv
        simp only [BitVec.ule, ofNat64_toNat (Nat.lt_of_le_of_lt hcur_le hbs_lt64), ofNat64_toNat hrem_lt64, decide_eq_true_eq] at hle_bv
        exact hle hle_bv
      have hpa_ve : E.errP ≤ pa := Nat.le_trans (genLoopCost_err_ge _ _ _ targetRem fuel ppk cur hle) hpa_in
      have hsa_ve : E.errS ≤ sa := Nat.le_trans (genLoopCost_err_ge _ _ _ targetRem fuel ppk cur hle) hsa_in
      cases hcur_eq : cur with
      | nil => rw [hcur_eq] at hle; exact absurd (Nat.zero_le _) hle
      | cons b0 rest =>
        subst hcur_eq
        have hcons := ptsTo_sub_cons_u8 (dataPtr := c.dataPtr) (dq := c.dq) hbs_cap hbnd hcur_le hdrop
        dsimp only at hcons
        rw [hcons]
        prog_steps_block
        rw [← hcons]
        by_cases hneg : (b0.signExtend 64 &&& 0x8000000000000000#64) = 0#64
        · prog_branch_false by simp [hneg]
          prog_steps_block; prog_steps_block
          have hb7 : b0.getLsbD 7 = false := lsb7_false_of_sext64_and_eq0 b0 hneg
          have hdv : decodeVarint (b0 :: rest) = some (b0.zeroExtend 64, rest) := decodeVarint_fast1 b0 rest hb7
          obtain ⟨hrest_le, hrest_drop, hcur_adv⟩ := fast1_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop
          have hptr_eq : c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1)) + 1#64 =
              c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1) + 1) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          rw [signExtend64_eq_zeroExtend64 b0 hb7]
          refine Entails.trans ?_ (hB116 b0 rest rfl hle hpa_ve hsa_ve v hv (b0.zeroExtend 64) rest hdv hrest_le hrest_drop)
          dsimp only [PpkState, Val.encodeLE, ptsToU64]
          simp only [List.length_cons]
          rw [hptr_eq]
          sep_rw [hcur_adv]; sep_perm
        · prog_branch_true by simp [bne_iff_ne, hneg]
          prog_steps_block
          by_cases h11 : 11 ≤ (b0 :: rest).length
          · prog_branch_true by
              simp only [BitVec.ult, ofNat64_toNat (Nat.lt_of_le_of_lt hcur_le hbs_lt64),
                show (0xa#64 : BitVec 64).toNat = 10 from rfl, decide_eq_true_eq]; omega
            exact Entails.trans (by sep_perm)
              (ppk_b112_slice c sd padEnd h344 hpad4 hbs_cap hbnd targetRem d1 v hv fuel ppk b0 rest pa sa
                hbp8 hsl16 hcur_le hdrop hle (Or.inl h11) hpa_ve hsa_ve herr_out
                (hB116 b0 rest rfl hle hpa_ve hsa_ve))
          · prog_branch_false by
              rw [Bool.eq_false_iff]; intro hgt
              simp only [BitVec.ult, ofNat64_toNat (Nat.lt_of_le_of_lt hcur_le hbs_lt64),
                show (0xa#64 : BitVec 64).toNat = 10 from rfl, decide_eq_true_eq] at hgt
              exact h11 (by omega)
            have hlast := ptsTo_sub_last_u8 (dataPtr := c.dataPtr) (dq := c.dq) (List.cons_ne_nil b0 rest) hbs_cap hbnd hcur_le hdrop
            dsimp only at hlast
            have hlast_addr : c.dataPtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest).length) +
                BitVec.ofNat 64 (b0 :: rest).length + 0xffffffffffffffff#64 =
                c.dataPtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest).length + (b0 :: rest).length + 18446744073709551615) := by
              simp only [BitVec.ofNat_add]; bv_omega
            rw [← hlast_addr] at hlast
            rw [hlast]
            prog_steps_block
            sep_rw [← hlast]
            by_cases hlast_lo : (((b0 :: rest).getLast (List.cons_ne_nil _ _)).signExtend 32).zeroExtend 64 &&& 0x80000000#64 = 0#64
            · prog_branch_false by simp [hlast_lo]
              exact Entails.trans (by sep_perm)
                (ppk_b112_slice c sd padEnd h344 hpad4 hbs_cap hbnd targetRem d1 v hv fuel ppk b0 rest pa sa
                  hbp8 hsl16 hcur_le hdrop hle (Or.inr (lsb7_false_of_sext32_zext64_and_eq0 _ hlast_lo))
                  hpa_ve hsa_ve herr_out (hB116 b0 rest rfl hle hpa_ve hsa_ve))
            · prog_branch_true by simp [bne_iff_ne, hlast_lo]
              prog_enter; prog_steps
              refine wpProgOps_call_ext_gpr2 (xs := [c.bufPtrPtr])
                (F := ptsToUninit c.slot 152 ∗ PpkOwn c sd ppk padEnd)
                rfl (ss_ext_varint_slow c (b0 :: rest) pa sa hcur_le hdrop hbs_cap hbnd hpa_ve hsa_ve) rfl rfl ?_ ?_
              · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
                sep_rw [pack_cursor_u64 hbp8 hsl16 hcur_bd]; sep_perm
              · intro r0 r1; rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
                refine wpOps_isaRaw_preserveLow64 rfl fun v' hv' => ?_
                have hv1' : v'.truncate 64 = 1#64 := hv'.trans hv
                rcases hdv : decodeVarint (b0 :: rest) with _ | ⟨vOut, cur1⟩
                · rw [AtomSep.sepConj_assoc]
                  refine pure_sepConj_elim_left fun ⟨hr0, _⟩ => ?_
                  subst hr0
                  prog_steps_block; prog_steps_block
                  have hdk : decodeKey (b0 :: rest) = none := decodeKey_none_of_varint_none hdv
                  obtain ⟨hloop_n, hcostP⟩ := genLoopCost_of_decodeKey_none (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldP E.errP targetRem fuel ppk (b0 :: rest) hle hdk
                  obtain ⟨_, hcostS⟩ := genLoopCost_of_decodeKey_none (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldS E.errS targetRem fuel ppk (b0 :: rest) hle hdk
                  obtain ⟨hres, hpo, hso⟩ := herr_out hloop_n
                  rw [hcostP] at hpo; rw [hcostS] at hso
                  refine Entails.trans ?_ (ss_wp_elim_bupd c 102 _)
                  sep_rw [ptsTo_forget_sliceRef c.slicePtr
                    (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest).length) + BitVec.ofNat 64 (min 10 (b0 :: rest).length))
                    ((b0 :: rest).length - min 10 (b0 :: rest).length)]
                  refine Entails.trans ?_ (AtomSep.bupd_intro _)
                  refine Entails.trans ?_ (ss_b102_err_le2 c { sd with pendingPreKey := some ppk } r1 0
                    (pa - E.err72P) (sa - E.err72S) hres (by decide) (by omega) (by omega))
                  dsimp only [PpkOwn]
                  sep_rw [prostDecodeErrLe_of_err0 E.Block 2 r1]
                  sep_rw [pack_session_with_ppk E.Block c.selfPtr sd ppk padEnd h344 hpad4]; sep_perm
                · rw [AtomSep.sepConj_assoc]
                  refine pure_sepConj_elim_left fun ⟨hr0, hr1, hcur1_le, hcur1_drop⟩ => ?_
                  subst hr0; subst hr1
                  prog_steps_block
                  refine Entails.trans ?_ (hB116 b0 rest rfl hle hpa_ve hsa_ve v' hv1' r1 cur1 hdv hcur1_le hcur1_drop)
                  dsimp only [PpkState]; sep_perm

private theorem ppk_b98_check (c : SSCtx E) (sd : ProtoSessionData) (padEnd : List (BitVec 8))
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : padEnd.length = 4) (hd32 : c.depth < 2 ^ 32)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (ppk0 : ProtoPendingPreKeyData) (hppk0 : ppk0 = sd.pendingPreKey.getD emptyPendingPreKey)
    (pa sa : Nat) (b0 : BitVec 8) (rest cur1 : List (BitVec 8)) (x4' subLen : BitVec 64)
    (hbs_eq : c.bs = b0 :: rest) (hx4' : x4'.truncate 32 = BitVec.ofNat 32 c.depth)
    (hdv : decodeVarint (b0 :: rest) = some (subLen, cur1))
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hres : c.res = mergeSessionStructureField c.depth sd 9 .lengthDelimited c.bs)
    (hpa : E.ssFieldP c.depth sd 9 .lengthDelimited c.bs ≤ pa)
    (hsa : E.ssFieldS c.depth sd 9 .lengthDelimited c.bs ≤ sa)
    (hpout : c.physOut ≤ pa - E.ssFieldP c.depth sd 9 .lengthDelimited c.bs)
    (hsout : c.slotsOut ≤ sa - E.ssFieldS c.depth sd 9 .lengthDelimited c.bs) :
    (PpkState c sd ppk0 padEnd cur1 pa sa ∗ ptsToU64 (ssSymAddr pl 26) .discarded 1#64) ⊢
      c.wp 98 [.int .w64 c.selfPtr, .int .w64 c.bufPtrPtr, .int .w64 x4',
        .int .w64 subLen, .int .w64 (c.selfPtr + 0xf8#64)] := by
  have hbs_lt64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have hcur1_lt64 : cur1.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur1_le hbs_lt64
  have hmf0 : mergeSessionStructureField c.depth sd 9 .lengthDelimited c.bs =
      (mergeLengthDelimited (mergePendingPreKeyField (c.depth - 1)) .lengthDelimited ppk0 c.bs).map
        (fun p => ({ sd with pendingPreKey := some p.1 }, p.2)) := by
    rw [hppk0]; rfl
  have hfp0 : E.ssFieldP c.depth sd 9 .lengthDelimited c.bs =
      genDelimitedCost (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldP E.errP .lengthDelimited ppk0 c.bs := by
    rw [hppk0]; rfl
  have hfs0 : E.ssFieldS c.depth sd 9 .lengthDelimited c.bs =
      genDelimitedCost (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldS E.errS .lengthDelimited ppk0 c.bs := by
    rw [hppk0]; rfl
  dsimp only [PpkState, ProstBufCursorOwn]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜c.bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ c.slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
      (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur1.length)).toNat + cur1.length ≤ 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun ⟨hbp8, hsl16, hcur_bd⟩ => ?_)
  prog_steps_block
  by_cases hge : subLen.toNat ≤ cur1.length
  · prog_branch_true by
      simp only [BitVec.ule, ofNat64_toNat hcur1_lt64, decide_eq_true_eq]; exact hge
    have hfp : E.ssFieldP c.depth sd 9 .lengthDelimited c.bs =
        E.errP + genLoopCost (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldP E.errP (cur1.length - subLen.toNat) (cur1.length + 1) ppk0 cur1 := by
      rw [hfp0, hbs_eq]; unfold genDelimitedCost; simp [hdv, Nat.not_lt.mpr hge]
    have hfs : E.ssFieldS c.depth sd 9 .lengthDelimited c.bs =
        E.errS + genLoopCost (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldS E.errS (cur1.length - subLen.toNat) (cur1.length + 1) ppk0 cur1 := by
      rw [hfs0, hbs_eq]; unfold genDelimitedCost; simp [hdv, Nat.not_lt.mpr hge]
    prog_steps_block
    rw [bv64_sub_of_le hcur1_lt64 hge]
    refine Entails.trans ?_ (ppk_loop_b107 c sd padEnd h344 hpad4 hd32 hbs_cap hbnd
      (cur1.length - subLen.toNat) (BitVec.zeroExtend 64 (x4'.truncate 32 - 1#32))
      (sub_w32_one x4' c.hd2 hd32 hx4') (by omega)
      (cur1.length + 1) ((1#64 : BitVec 64).zeroExtend 128) (by decide)
      ppk0 cur1 pa sa (by omega) hcur1_le hcur1_drop
      (by rw [hfp] at hpa; omega) (by rw [hfs] at hsa; omega)
      (fun hn => ⟨by rw [hres, hmf0, hbs_eq]; unfold mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hn],
        by rw [hfp] at hpout; omega, by rw [hfs] at hsout; omega⟩)
      (fun p' c' hs => ⟨by rw [hres, hmf0, hbs_eq]; unfold mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hs],
        by rw [hfp] at hpout; omega, by rw [hfs] at hsout; omega⟩))
    dsimp only [PpkState]; sep_rw [pack_cursor_u64 hbp8 hsl16 hcur_bd]; sep_cancel
  · prog_branch_false by
      rw [Bool.eq_false_iff]; intro hge_bv
      simp only [BitVec.ule, ofNat64_toNat hcur1_lt64, decide_eq_true_eq] at hge_bv
      exact hge hge_bv
    have hlt : cur1.length < subLen.toNat := by omega
    have hnone : c.res = none := by
      rw [hres, hmf0, hbs_eq]; unfold mergeLengthDelimited; simp [hdv, hlt]
    have hfp : E.ssFieldP c.depth sd 9 .lengthDelimited c.bs = E.errP := by
      rw [hfp0, hbs_eq]; unfold genDelimitedCost; simp [hdv, hlt]
    have hfs : E.ssFieldS c.depth sd 9 .lengthDelimited c.bs = E.errS := by
      rw [hfs0, hbs_eq]; unfold genDelimitedCost; simp [hdv, hlt]
    rw [hfp] at hpa hpout; rw [hfs] at hsa hsout
    refine Entails.trans ?_ (ss_wp_elim_bupd c 99 _)
    sep_rw [forget_slice16_pair c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur1.length)) (BitVec.ofNat 64 cur1.length)]
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    prog_steps_block
    refine Entails.trans ?_ (ss_b100_err c { sd with pendingPreKey := some ppk0 } 0x8000000000000007#64 pa sa hnone
      (fun pad40 h40 => LibsignalBinary.Proofs.Protocol.SessionMerge1.prostKindNonOwning_of_word _ h40 (k := 7) (by decide) (by decide))
      (by omega) (by omega))
    dsimp only [PpkOwn]
    sep_rw [pack_session_with_ppk E.Block c.selfPtr sd ppk0 padEnd h344 hpad4]; sep_cancel

private theorem ppk_b62_slice (c : SSCtx E) (sd : ProtoSessionData) (padEnd : List (BitVec 8))
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : padEnd.length = 4) (hd32 : c.depth < 2 ^ 32)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (ppk0 : ProtoPendingPreKeyData) (hppk0 : ppk0 = sd.pendingPreKey.getD emptyPendingPreKey)
    (pa sa : Nat) (b0 : BitVec 8) (rest : List (BitVec 8)) (x4' : BitVec 64)
    (hbs_eq : c.bs = b0 :: rest)
    (hbp8 : c.bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl16 : c.slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hx4' : x4'.truncate 32 = BitVec.ofNat 32 c.depth)
    (hsafe : 11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast (List.cons_ne_nil _ _)).getLsbD 7 = false)
    (hres : c.res = mergeSessionStructureField c.depth sd 9 .lengthDelimited c.bs)
    (hpa : E.ssFieldP c.depth sd 9 .lengthDelimited c.bs ≤ pa)
    (hsa : E.ssFieldS c.depth sd 9 .lengthDelimited c.bs ≤ sa)
    (hpout : c.physOut ≤ pa - E.ssFieldP c.depth sd 9 .lengthDelimited c.bs)
    (hsout : c.slotsOut ≤ sa - E.ssFieldS c.depth sd 9 .lengthDelimited c.bs)
    (hpa_ve : E.errP ≤ pa) (hsa_ve : E.errS ≤ sa) :
    (ptsToUninit c.slot 152 ∗ PpkOwn c sd ppk0 padEnd ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToU64 c.slicePtr .full c.dataPtr ∗
      ptsToU64 (c.slicePtr + 8#64) .full (BitVec.ofNat 64 (rest.length + 1)) ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa ∗ ptsToU64 (ssSymAddr pl 26) .discarded 1#64) ⊢
      c.wp 62 [.int .w64 c.dataPtr, .int .w64 (BitVec.ofNat 64 (rest.length + 1)),
        .int .w64 (c.selfPtr + 0xf8#64), .int .w64 c.slicePtr, .int .w64 x4',
        .int .w64 c.selfPtr, .int .w64 c.bufPtrPtr] := by
  have ⟨hep, hes⟩ := E.err_sum_eq
  rw [uninit152_split_24_128 c.slot]
  prog_enter; prog_steps
  have hcur_le : (b0 :: rest).length ≤ c.bs.length := by rw [hbs_eq]
  have hcur_drop : b0 :: rest = c.bs.drop (c.bs.length - (b0 :: rest).length) := by rw [hbs_eq]; simp
  have hcall := ss_ext_varint_slice c (b0 :: rest) pa sa
    ⟨List.cons_ne_nil _ _, hsafe⟩ hcur_le hcur_drop hbs_cap hbnd hpa_ve hsa_ve
  have hcur0 : c.dataPtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest).length) = c.dataPtr := by rw [hbs_eq]; simp
  have hlen0 : (b0 :: rest).length = rest.length + 1 := rfl
  dsimp only at hcall
  rw [hcur0, hlen0] at hcall
  refine wpProgOps_call_ext_gpr0
    (xs := [c.slot, c.dataPtr, BitVec.ofNat 64 (rest.length + 1)])
    (F := ptsToUninit (c.slot + 24#64) 128 ∗ PpkOwn c sd ppk0 padEnd ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToU64 c.slicePtr .full c.dataPtr ∗
      ptsToU64 (c.slicePtr + 8#64) .full (BitVec.ofNat 64 (rest.length + 1)) ∗
      ptsToU64 (ssSymAddr pl 26) .discarded 1#64)
    rfl hcall rfl rfl ?_ ?_
  · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl)); sep_perm
  · rcases hdv : decodeVarint (b0 :: rest) with _ | ⟨vOut, cur1⟩
    · refine sepExists_sep_elim fun boxPtr => sepExists_sep_elim fun pad8 => ?_
      rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hp8, _⟩ => ?_
      rw [ptsToU64_one_split c.slot]
      prog_steps_block; prog_steps_block
      have hnone : c.res = none := by
        rw [hres, hbs_eq]; dsimp only [mergeSessionStructureField, mergeLengthDelimited]; rw [← hppk0, hdv]; rfl
      have hfp : E.ssFieldP c.depth sd 9 .lengthDelimited c.bs = E.errP := by
        rw [hbs_eq]; dsimp only [ProtoMergeEnv.ssFieldP, genDelimitedCost]; rw [← hppk0, hdv]; rfl
      have hfs : E.ssFieldS c.depth sd 9 .lengthDelimited c.bs = E.errS := by
        rw [hbs_eq]; dsimp only [ProtoMergeEnv.ssFieldS, genDelimitedCost]; rw [← hppk0, hdv]; rfl
      rw [hfp] at hpout; rw [hfs] at hsout
      refine Entails.trans ?_ (ss_wp_elim_bupd c 102 _)
      dsimp only [ptsToU32, ptsToU64]
      sep_rw [forget_res24_err_152 c.slot boxPtr hp8]
      sep_rw [forget_slice16_pair c.slicePtr c.dataPtr (BitVec.ofNat 64 (rest.length + 1))]
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      refine Entails.trans ?_ (ss_b102_err_le2 c { sd with pendingPreKey := some ppk0 } boxPtr 0
        (pa - E.err72P) (sa - E.err72S) hnone (by decide) (by omega) (by omega))
      dsimp only [PpkOwn]
      sep_rw [prostDecodeErrLe_of_err0 E.Block 2 boxPtr]
      sep_rw [pack_session_with_ppk E.Block c.selfPtr sd ppk0 padEnd h344 hpad4]; sep_cancel
    · obtain ⟨hnot_lt, hcur1_le, hcur1_drop, hcur_adv⟩ :=
        slice_varint_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hcur_drop hdv
      dsimp only
      rw [ptsToU64_zero_split c.slot]
      prog_steps_block; prog_steps_block
      prog_branch_false by
        rw [Bool.eq_false_iff]; intro hlt; exact hnot_lt (by simpa [BitVec.ult] using hlt)
      prog_steps_block
      refine Entails.trans ?_ (ss_wp_elim_bupd c 97 _)
      dsimp only [ptsToU32, ptsToU64]
      sep_rw [forget_res24_ok_152 c.slot vOut (BitVec.ofNat 64 (rest.length + 1 - cur1.length))]
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      prog_steps_block
      refine Entails.trans ?_ (ppk_b98_check c sd padEnd h344 hpad4 hd32 hbs_cap hbnd ppk0 hppk0 pa sa
        b0 rest cur1 (BitVec.zeroExtend 64 (x4'.truncate 32)) vOut hbs_eq (bv_zext32_trunc32 x4' hx4')
        hdv hcur1_le hcur1_drop hres hpa hsa hpout hsout)
      dsimp only [PpkState, Val.encodeLE, ptsToU64]
      have hzero : c.bs.length - (rest.length + 1) = 0 := by rw [hbs_eq]; simp
      simp only [hzero, Nat.zero_add] at hcur_adv
      sep_rw [hcur_adv]; sep_perm

private theorem ppk_b39_delim (c : SSCtx E) (sd : ProtoSessionData) (padEnd : List (BitVec 8))
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : padEnd.length = 4) (hd32 : c.depth < 2 ^ 32)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (ppk0 : ProtoPendingPreKeyData) (hppk0 : ppk0 = sd.pendingPreKey.getD emptyPendingPreKey)
    (pa sa : Nat) (wt : WireType) (x2 x4 : BitVec 64)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat) (hx4 : x4.truncate 32 = BitVec.ofNat 32 c.depth)
    (hres : c.res = mergeSessionStructureField c.depth sd 9 wt c.bs)
    (hpa : E.ssFieldP c.depth sd 9 wt c.bs ≤ pa) (hsa : E.ssFieldS c.depth sd 9 wt c.bs ≤ sa)
    (hpout : c.physOut ≤ pa - E.ssFieldP c.depth sd 9 wt c.bs)
    (hsout : c.slotsOut ≤ sa - E.ssFieldS c.depth sd 9 wt c.bs) :
    (ptsToUninit c.slot 152 ∗ PpkOwn c sd ppk0 padEnd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa ∗ ptsToU64 (ssSymAddr pl 26) .discarded 1#64) ⊢
      c.wp 39 [.int .w64 c.selfPtr, .int .w64 x2, .int .w64 c.bufPtrPtr, .int .w64 x4,
        .int .w64 (c.selfPtr + 0xf8#64)] := by
  have ⟨hep, hes⟩ := E.err_sum_eq
  have hbs_lt64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have hpa_ve : E.errP ≤ pa := by
    have hge := genDelimitedCost_err_ge (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldP E.errP wt ppk0 c.bs
    have : E.ssFieldP c.depth sd 9 wt c.bs = genDelimitedCost (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldP E.errP wt ppk0 c.bs := by rw [hppk0]; rfl
    omega
  have hsa_ve : E.errS ≤ sa := by
    have hge := genDelimitedCost_err_ge (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldS E.errS wt ppk0 c.bs
    have : E.ssFieldS c.depth sd 9 wt c.bs = genDelimitedCost (mergePendingPreKeyField (c.depth - 1)) E.ppkFieldS E.errS wt ppk0 c.bs := by rw [hppk0]; rfl
    omega
  prog_steps_block
  by_cases hwt : wt = .lengthDelimited
  · subst hwt
    have h32 : (x2.truncate 32 &&& 0xff#32) = 2#32 := by have h8 : x2.truncate 8 = 2#8 := hx2; bv_solve
    prog_branch_false by simp [h32]
    dsimp only [ProstBufCursorOwn]
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜c.bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ c.slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
        c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64⌝ ∗ _)
      (pure_sepConj_elim_left fun ⟨hbp8, hsl16, _⟩ => ?_)
    prog_steps_block
    cases hbs_eq : c.bs with
    | nil =>
      prog_branch_true by simp
      have hnone : c.res = none := by
        rw [hres, hbs_eq]; dsimp only [mergeSessionStructureField, mergeLengthDelimited]
        simp [CryptoVerification.LibsignalProtoCodec.decodeVarint, CryptoVerification.LibsignalProtoCodec.decodeVarintAux]
      have hfp : E.ssFieldP c.depth sd 9 .lengthDelimited c.bs = E.errP := by
        rw [hbs_eq]; dsimp only [ProtoMergeEnv.ssFieldP, genDelimitedCost]
        simp [CryptoVerification.LibsignalProtoCodec.decodeVarint, CryptoVerification.LibsignalProtoCodec.decodeVarintAux]
      have hfs : E.ssFieldS c.depth sd 9 .lengthDelimited c.bs = E.errS := by
        rw [hbs_eq]; dsimp only [ProtoMergeEnv.ssFieldS, genDelimitedCost]
        simp [CryptoVerification.LibsignalProtoCodec.decodeVarint, CryptoVerification.LibsignalProtoCodec.decodeVarintAux]
      rw [hfp] at hpout; rw [hfs] at hsout
      refine Entails.trans ?_ (ss_wp_elim_bupd c 55 _)
      sep_rw [forget_slice16_pair c.slicePtr c.dataPtr (BitVec.ofNat 64 ([] : List (BitVec 8)).length)]
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      prog_steps_block
      refine Entails.trans ?_ (by simpa [hbs_eq] using (ss_b100_err c { sd with pendingPreKey := some ppk0 } 0x8000000000000001#64 pa sa hnone
        (fun pad40 h40 => LibsignalBinary.Proofs.Protocol.SessionMerge1.prostKindNonOwning_of_word _ h40 (k := 1) (by decide) (by decide))
        (by omega) (by omega)))
      dsimp only [PpkOwn]
      sep_rw [pack_session_with_ppk E.Block c.selfPtr sd ppk0 padEnd h344 hpad4]; sep_cancel
    | cons b0 rest =>
      prog_branch_false by
        rw [Bool.eq_false_iff]; intro heq
        have htn := congrArg BitVec.toNat (by simpa using heq : BitVec.ofNat 64 (rest.length + 1) = 0#64)
        rw [ofNat64_toNat (by rw [← List.length_cons, ← hbs_eq]; exact hbs_lt64)] at htn; simp at htn
      have hcur_le : (b0 :: rest).length ≤ c.bs.length := by rw [hbs_eq]
      have hcur_drop : b0 :: rest = c.bs.drop (c.bs.length - (b0 :: rest).length) := by rw [hbs_eq]; simp
      have hcons := ptsTo_sub_cons_u8 (dataPtr := c.dataPtr) (dq := c.dq) hbs_cap hbnd hcur_le hcur_drop
      simp only [hbs_eq, List.length_cons, Nat.sub_self, BitVec.add_zero] at hcons
      rw [hcons]
      prog_steps_block
      rw [← hcons]
      by_cases hneg : (b0.signExtend 64 &&& 0x8000000000000000#64) = 0#64
      · prog_branch_false by simp [hneg]
        prog_steps_block; prog_steps_block
        have hb7 : b0.getLsbD 7 = false := lsb7_false_of_sext64_and_eq0 b0 hneg
        have hdv : decodeVarint (b0 :: rest) = some (b0.zeroExtend 64, rest) := decodeVarint_fast1 b0 rest hb7
        obtain ⟨hrest_le, hrest_drop, hcur_adv⟩ := fast1_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hcur_drop
        simp only [hbs_eq, List.length_cons, Nat.sub_self, Nat.zero_add] at hcur_adv
        rw [signExtend64_eq_zeroExtend64 b0 hb7]
        refine Entails.trans ?_ (ppk_b98_check c sd padEnd h344 hpad4 hd32 hbs_cap hbnd ppk0 hppk0 pa sa
          b0 rest rest x4 (b0.zeroExtend 64) hbs_eq hx4 hdv hrest_le hrest_drop hres hpa hsa hpout hsout)
        dsimp only [PpkState, Val.encodeLE, ptsToU64]
        simp only [hbs_eq, List.length_cons, Nat.add_sub_cancel_left] at hcur_adv ⊢
        sep_rw [hcur_adv]; sep_perm
      · prog_branch_true by simp [bne_iff_ne, hneg]
        prog_steps_block
        by_cases h11 : 11 ≤ (b0 :: rest).length
        · prog_branch_true by
            simp only [BitVec.ult, ofNat64_toNat (by rw [hbs_eq] at hbs_lt64; exact hbs_lt64),
              show (0xa#64 : BitVec 64).toNat = 10 from rfl, decide_eq_true_eq]; omega
          refine Entails.trans ?_
            (by simpa [hbs_eq] using (ppk_b62_slice c sd padEnd h344 hpad4 hd32 hbs_cap hbnd ppk0 hppk0 pa sa
              b0 rest (BitVec.zeroExtend 64 (x4.truncate 32)) hbs_eq hbp8 hsl16
              (bv_zext32_trunc32 x4 hx4) (Or.inl h11) hres hpa hsa hpout hsout hpa_ve hsa_ve))
          simp only [List.length_cons]; sep_perm
        · prog_branch_false by
            rw [Bool.eq_false_iff]; intro hgt
            simp only [BitVec.ult, ofNat64_toNat (by rw [hbs_eq] at hbs_lt64; exact hbs_lt64),
              show (0xa#64 : BitVec 64).toNat = 10 from rfl, decide_eq_true_eq] at hgt
            exact h11 (by omega)
          have hlast := ptsTo_sub_last_u8 (dataPtr := c.dataPtr) (dq := c.dq) (List.cons_ne_nil b0 rest) hbs_cap hbnd hcur_le hcur_drop
          simp only [hbs_eq, List.length_cons, Nat.sub_self, BitVec.add_zero] at hlast
          have hlast_addr : c.dataPtr + BitVec.ofNat 64 (b0 :: rest).length + 0xffffffffffffffff#64 =
              c.dataPtr + BitVec.ofNat 64 (0 + (rest.length + 1) + 18446744073709551615) := by
            rw [List.length_cons]; simp only [BitVec.ofNat_add]; bv_omega
          rw [← hlast_addr] at hlast
          rw [hlast]
          prog_steps_block
          sep_rw [← hlast]
          by_cases hlast_lo : (((b0 :: rest).getLast (List.cons_ne_nil _ _)).signExtend 32).zeroExtend 64 &&& 0x80000000#64 = 0#64
          · prog_branch_false by simp [hlast_lo]
            refine Entails.trans ?_
              (by simpa [hbs_eq] using (ppk_b62_slice c sd padEnd h344 hpad4 hd32 hbs_cap hbnd ppk0 hppk0 pa sa
                b0 rest (BitVec.zeroExtend 64 (x4.truncate 32)) hbs_eq hbp8 hsl16
                (bv_zext32_trunc32 x4 hx4) (Or.inr (lsb7_false_of_sext32_zext64_and_eq0 _ hlast_lo))
                hres hpa hsa hpout hsout hpa_ve hsa_ve))
            simp only [List.length_cons]; sep_perm
          · prog_branch_true by simp [bne_iff_ne, hlast_lo]
            prog_enter; prog_steps
            refine wpProgOps_call_ext_gpr2 (xs := [c.bufPtrPtr])
              (F := ptsToUninit c.slot 152 ∗ PpkOwn c sd ppk0 padEnd ∗ ptsToU64 (ssSymAddr pl 26) .discarded 1#64)
              rfl (by simpa [hbs_eq] using (ss_ext_varint_slow c (b0 :: rest) pa sa hcur_le hcur_drop hbs_cap hbnd hpa_ve hsa_ve)) rfl rfl ?_ ?_
            · have hbd0 : c.dataPtr.toNat + (b0 :: rest).length ≤ 2 ^ 64 := by rw [← hbs_eq]; exact hbnd
              refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
              sep_rw [pack_cursor_u64 hbp8 hsl16 hbd0]; sep_perm
            · intro r0 r1; rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
              rcases hdv : decodeVarint (b0 :: rest) with _ | ⟨vOut, cur1⟩
              · rw [AtomSep.sepConj_assoc]
                refine pure_sepConj_elim_left fun ⟨hr0, hr1_nz⟩ => ?_
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hr0 hr1_nz ⊢
                subst hr0
                prog_steps_block; prog_steps_block; prog_branch_true by simp [bne_iff_ne, hr1_nz]
                have hnone : c.res = none := by
                  rw [hres, hbs_eq]; dsimp only [mergeSessionStructureField, mergeLengthDelimited]; rw [← hppk0, hdv]; rfl
                have hfp : E.ssFieldP c.depth sd 9 .lengthDelimited c.bs = E.errP := by
                  rw [hbs_eq]; dsimp only [ProtoMergeEnv.ssFieldP, genDelimitedCost]; rw [← hppk0, hdv]; rfl
                have hfs : E.ssFieldS c.depth sd 9 .lengthDelimited c.bs = E.errS := by
                  rw [hbs_eq]; dsimp only [ProtoMergeEnv.ssFieldS, genDelimitedCost]; rw [← hppk0, hdv]; rfl
                rw [hfp] at hpout; rw [hfs] at hsout
                refine Entails.trans ?_ (ss_wp_elim_bupd c 102 _)
                sep_rw [ptsTo_forget_sliceRef c.slicePtr
                  (c.dataPtr + BitVec.ofNat 64 (min 10 (rest.length + 1)))
                  (rest.length + 1 - min 10 (rest.length + 1))]
                refine Entails.trans ?_ (AtomSep.bupd_intro _)
                refine Entails.trans ?_ (by simpa [hbs_eq] using (ss_b102_err_le2 c { sd with pendingPreKey := some ppk0 } r1 0
                  (pa - E.err72P) (sa - E.err72S) hnone (by decide) (by omega) (by omega)))
                dsimp only [PpkOwn]
                sep_rw [prostDecodeErrLe_of_err0 E.Block 2 r1]
                sep_rw [pack_session_with_ppk E.Block c.selfPtr sd ppk0 padEnd h344 hpad4]; sep_cancel
              · rw [AtomSep.sepConj_assoc]
                refine pure_sepConj_elim_left fun ⟨hr0, hr1, hcur1_le, hcur1_drop⟩ => ?_
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hr0 hr1 ⊢
                subst hr0; subst hr1
                prog_steps_block
                refine Entails.trans ?_
                  (ppk_b98_check c sd padEnd h344 hpad4 hd32 hbs_cap hbnd ppk0 hppk0 pa sa
                    b0 rest cur1 (BitVec.zeroExtend 64 (x4.truncate 32)) r1 hbs_eq
                    (bv_zext32_trunc32 x4 hx4)
                    hdv (by rw [hbs_eq]; exact hcur1_le) (by rw [hbs_eq]; exact hcur1_drop) hres hpa hsa hpout hsout)
                dsimp only [PpkState]; simp only [hbs_eq, List.length_cons]; sep_perm
  · prog_branch_true by
      rw [bne_iff_ne]; intro heq; exact hwt (wt_eq_lengthDelimited_of_eq2 hx2 heq)
    have hnone : c.res = none := by
      rw [hres]; dsimp only [mergeSessionStructureField, mergeLengthDelimited]; simp [hwt]
    have hfp : E.ssFieldP c.depth sd 9 wt c.bs = E.errP := by
      dsimp only [ProtoMergeEnv.ssFieldP, genDelimitedCost]; simp [hwt]
    have hfs : E.ssFieldS c.depth sd 9 wt c.bs = E.errS := by
      dsimp only [ProtoMergeEnv.ssFieldS, genDelimitedCost]; simp [hwt]
    rw [hfp] at hpa hpout; rw [hfs] at hsa hsout
    refine Entails.trans ?_ (ss_wp_elim_bupd c 51 _)
    sep_rw [ptsTo_forget_cursor c.bufPtrPtr c.slicePtr c.dataPtr c.bs]
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    refine Entails.trans ?_ (ss_b51_err c { sd with pendingPreKey := some ppk0 } x2 pa sa hnone (by omega) (by omega))
    dsimp only [PpkOwn]
    sep_rw [pack_session_with_ppk E.Block c.selfPtr sd ppk0 padEnd h344 hpad4]; sep_cancel

private theorem ss_arm_tag9_b37 (c : SSCtx E) (sd : ProtoSessionData) (wt : WireType)
    (x2 x4 : BitVec 64) (pa sa : Nat)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat) (hx4 : x4.truncate 32 = BitVec.ofNat 32 c.depth)
    (hd32 : c.depth < 2 ^ 32)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hres : c.res = mergeSessionStructureField c.depth sd 9 wt c.bs)
    (hpa : E.ssFieldP c.depth sd 9 wt c.bs ≤ pa) (hsa : E.ssFieldS c.depth sd 9 wt c.bs ≤ sa)
    (hpout : c.physOut ≤ pa - E.ssFieldP c.depth sd 9 wt c.bs)
    (hsout : c.slotsOut ≤ sa - E.ssFieldS c.depth sd 9 wt c.bs) :
    (ptsToUninit c.slot 152 ∗ SessionStructureOwn E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa ∗ ptsToU64 (ssSymAddr pl 26) .discarded 1#64) ⊢
      c.wp 37 [.int .w64 c.selfPtr, .int .w64 x2, .int .w64 c.bufPtrPtr, .int .w64 x4] := by
  sep_rw [unpack_session_ppk E.Block c.selfPtr sd]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜c.selfPtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun h344 => ?_)
  rcases hpk : sd.pendingPreKey with _ | ppk
  · dsimp only [OptPendingPreKeyOwn]
    refine Entails.trans (by sep_perm : _ ⊢
      (∃ₛ tail : List (BitVec 8), ⌜(c.selfPtr + 0xf8#64).toNat + 48 ≤ 2 ^ 64 ∧ tail.length = 40⌝ ∗
        ptsToU64 (c.selfPtr + 0xf8#64) .full vecNoneNicheWord ∗
        ptsTo ((c.selfPtr + 0xf8#64) + 8#64) .full tail) ∗ _) ?_
    refine sepExists_sep_elim fun tail => ?_
    rw [AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, ht40⟩ => ?_
    prog_steps_block
    refine Entails.trans ?_ (ss_wp_elim_bupd c 38 _)
    sep_rw [opt_ppk_none_to_init (c.selfPtr + 0xf8#64) tail ht40]
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    rw [show (c.selfPtr + 0xf8#64) + 16#64 = c.selfPtr + 0x108#64 by bv_omega,
        show (c.selfPtr + 0xf8#64) + 24#64 = c.selfPtr + 0x110#64 by bv_omega,
        show (c.selfPtr + 0xf8#64) + 28#64 = c.selfPtr + 0x114#64 by bv_omega,
        show (c.selfPtr + 0xf8#64) + 32#64 = c.selfPtr + 0x118#64 by bv_omega,
        show (c.selfPtr + 0xf8#64) + 40#64 = c.selfPtr + 0x120#64 by bv_omega,
        show (c.selfPtr + 0xf8#64) + 44#64 = c.selfPtr + 0x124#64 by bv_omega]
    prog_steps_block
    have hv128 : ptsTo (c.selfPtr + 0xf8#64) .full (leBytes128 0x10000000000000000#128) =
        ptsToU64 (c.selfPtr + 0xf8#64) .full 0#64 ∗ ptsToU64 ((c.selfPtr + 0xf8#64) + 8#64) .full 1#64 := by
      have h := ptsTo_append (addr := c.selfPtr + 0xf8#64) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64) (by decide)
      rw [AtomSep.length_leBytes64] at h
      have heq : leBytes128 0x10000000000000000#128 = leBytes64 0#64 ++ leBytes64 1#64 := by decide
      rw [heq]; exact h
    have hvec0 := pack_empty_vec_u8 E.Block (c.selfPtr + 0xf8#64) (add_off_bound h344 (by decide))
    rw [show (c.selfPtr + 0xf8#64) + 16#64 = c.selfPtr + 0x108#64 by bv_omega] at hvec0
    have hid0 := pack_optPpkId_none c.selfPtr ((tail.drop 20).take 4) (by simp [ht40])
    refine Entails.trans ?_ (ppk_b39_delim c sd (tail.drop 36) h344 (by simp [ht40]) hd32 hbs_cap hbnd
      emptyPendingPreKey (by rw [hpk]; rfl) pa sa wt x2 x4 hx2 hx4 hres hpa hsa hpout hsout)
    dsimp only [PpkOwn, emptyPendingPreKey, Val.encodeLE]
    rw [hv128]; sep_rw [hvec0]; sep_rw [hid0]; sep_perm
  · sep_rw [unpack_opt_ppk_some E.Block c.selfPtr ppk]
    refine sepExists_sep_elim fun padEnd => ?_
    rw [AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, hpad4⟩ => ?_
    refine Entails.trans (by sep_perm : _ ⊢ RustVecU8Own E.Block (c.selfPtr + 0xf8#64) .full ppk.baseKey ∗ _)
      (rustVecU8Own_elim fun cap bp h24 hle hc63 hne_bp hbp_bd => ?_)
    have hcap_ne : BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := cap_add1_ne_zero64 cap hc63
    prog_steps_block; prog_branch_true by simp [bne_iff_ne, hcap_ne]
    have hvec : (ptsToU64 (c.selfPtr + 0xf8#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 ((c.selfPtr + 0xf8#64) + 8#64) .full bp ∗
        ptsToU64 ((c.selfPtr + 0xf8#64) + 16#64) .full (BitVec.ofNat 64 ppk.baseKey.length) ∗
        (if cap = 0 then AtomSep.emp else ptsTo bp .full ppk.baseKey ∗
          ptsToUninit (bp + BitVec.ofNat 64 ppk.baseKey.length) (cap - ppk.baseKey.length) ∗
          E.Block bp cap)) ⊢
        RustVecU8Own E.Block (c.selfPtr + 0xf8#64) .full ppk.baseKey := by
      rw [rustVecU8Own_unfold]
      refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ bp)
      simp only [↓reduceIte]
      exact pure_sepConj_intro_left ⟨h24, hle, hc63, hne_bp, hbp_bd⟩ Entails.rfl
    refine Entails.trans ?_ (ppk_b39_delim c sd padEnd h344 hpad4 hd32 hbs_cap hbnd
      ppk (by rw [hpk]; rfl) pa sa wt x2 x4 hx2 hx4 hres hpa hsa hpout hsout)
    dsimp only [PpkOwn]; sep_rw [hvec]; sep_perm

end V5Blocks

/-! ## 6. RO Extraction & Top-Level `P029` / `P031` Theorems -/

open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)

private theorem ro_jt_extract {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hjt : ctx ⊢ RODataAtomLoaded sessionStructureMergeFieldJtAtom pl) :
    ctx ⊢ ptsTo (ssSymAddr pl 0) .discarded ssJtBytes := by
  have h := AtomSep.roDataAtomLoaded_extract_slice (atom := sessionStructureMergeFieldJtAtom)
    (pl := pl) (off := 0) (len := 15) (by decide)
  have hbytes : sessionStructureMergeFieldJtAtom.bytes.take 15 = ssJtBytes := by decide
  have hid : sessionStructureMergeFieldJtAtom.id = { unit := "libsignal_protocol", idx := 55 } := rfl
  dsimp only [ssSymAddr]; rw [← hid]
  exact Entails.trans hjt (by simpa [hbytes] using h)

private theorem ro_cst16_off0_extract {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hmro : ctx ⊢ ProtocolMergedRoCtx pl) :
    ctx ⊢ ptsTo (ssSymAddr pl 8) .discarded (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) := by
  have h1 : ctx ⊢ RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off0Atom pl :=
    Entails.trans hmro (by unfold ProtocolMergedRoCtx; sep_cancel)
  have h2 := AtomSep.roDataAtomLoaded_extract_slice (atom := LibsignalBinary.Generated.Protocol.cst16_off0Atom)
    (pl := pl) (off := 0) (len := 16) (by decide)
  have hbytes : LibsignalBinary.Generated.Protocol.cst16_off0Atom.bytes.take 16 =
      leBytes64 0#64 ++ leBytes64 vecNoneNicheWord := by decide
  have hid : LibsignalBinary.Generated.Protocol.cst16_off0Atom.id = { unit := "libsignal_protocol", idx := 1167 } := rfl
  dsimp only [ssSymAddr]; rw [← hid]
  exact Entails.trans h1 (by simpa [hbytes] using h2)

private theorem ro_cst8_off0_extract {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hmro : ctx ⊢ ProtocolMergedRoCtx pl) :
    ctx ⊢ ptsToU64 (ssSymAddr pl 26) .discarded 1#64 := by
  have h1 : ctx ⊢ RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst8_off0Atom pl :=
    Entails.trans hmro (by unfold ProtocolMergedRoCtx; sep_cancel)
  have h2 := AtomSep.roDataAtomLoaded_extract_slice (atom := LibsignalBinary.Generated.Protocol.cst8_off0Atom)
    (pl := pl) (off := 0) (len := 8) (by decide)
  have hbytes : LibsignalBinary.Generated.Protocol.cst8_off0Atom.bytes.take 8 = leBytes64 1#64 := by decide
  have hid : LibsignalBinary.Generated.Protocol.cst8_off0Atom.id = { unit := "libsignal_protocol", idx := 1125 } := rfl
  dsimp only [ssSymAddr, ptsToU64]; rw [← hid]
  exact Entails.trans h1 (by simpa [hbytes] using h2)

private theorem ss_ctx_extract_ro {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hjt : ctx ⊢ RODataAtomLoaded sessionStructureMergeFieldJtAtom pl)
    (hmro : ctx ⊢ ProtocolMergedRoCtx pl) :
    ctx ⊢
      ptsTo (ssSymAddr pl 0) .discarded ssJtBytes ∗
      ptsTo (ssSymAddr pl 8) .discarded (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) ∗
      ptsToU64 (ssSymAddr pl 26) .discarded 1#64 := by
  conv_lhs => rw [AtomSep.pers_dup ctx]
  refine AtomSep.sepConj_mono (ro_jt_extract hjt) ?_
  conv_lhs => rw [AtomSep.pers_dup ctx]
  exact AtomSep.sepConj_mono (ro_cst16_off0_extract hmro) (ro_cst8_off0_extract hmro)

/-- Unified `ProtoMergeEnv`-parameterized `AbiCallOk` for `<SessionStructure as Message>::merge_field` (`P029`). -/
theorem session_structure_merge_field_unified_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (E : ProtoMergeEnv onExit pl ctx)
    (depth tag : Nat) (wt : WireType)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (sd : ProtoSessionData) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hmro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr sessionStructureMergeFieldAtom.id) ctx
      (uSessionStructureMergeFieldSpec E depth tag wt selfPtr bufPtrPtr slicePtr dataPtr
        dq sd bs physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hjt : ctx ⊢ RODataAtomLoaded sessionStructureMergeFieldJtAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hcm : ctx ⊢ CodeAtomLoaded chainMergeAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)
  by_cases hskip : tag = 8 ∨ tag = 12 ∨ 16 ≤ tag
  · exact ss_skip_arms_ok E depth tag wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs
      physAvail slotsAvail hpl hcode hjt hskip
  · by_cases hd2 : 2 ≤ depth
    · let physOut := physAvail - E.ssFieldP depth sd tag wt bs
      let slotsOut := slotsAvail - E.ssFieldS depth sd tag wt bs
      let preFn : List (BitVec 64) → SepProp := fun xs =>
        ⌜xs.getD 0 0#64 = selfPtr ∧
          (xs.getD 1 0#64).truncate 32 = BitVec.ofNat 32 tag ∧
          (xs.getD 2 0#64).truncate 8 = BitVec.ofNat 8 wt.toNat ∧
          xs.getD 3 0#64 = bufPtrPtr ∧
          (xs.getD 4 0#64).truncate 32 = BitVec.ofNat 32 depth ∧
          1 ≤ tag ∧ tag < 2 ^ 29 ∧ 2 ≤ depth ∧ depth < 2 ^ 32 ∧
          bs.length ≤ E.lenCap ∧ ssMaxVecLen sd + bs.length ≤ E.lenCap ∧
          E.ssFieldP depth sd tag wt bs ≤ physAvail ∧
          E.ssFieldS depth sd tag wt bs ≤ slotsAvail⌝ ∗
        SessionStructureOwn E.Block selfPtr .full sd ∗
        ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
        ptsTo dataPtr dq bs ∗ E.Heap physAvail slotsAvail
      let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs =>
        match mergeSessionStructureField depth sd tag wt bs with
        | some (sd', bs') =>
          ⌜rs.getD 0 0#64 = 0#64⌝ ∗ SessionStructureOwn E.Block selfPtr .full sd' ∗
          ProstBufCursorOwn bufPtrPtr slicePtr
            (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
          ptsTo dataPtr dq bs ∗ E.Heap physOut slotsOut
        | none =>
          ∃ₛ sdErr : ProtoSessionData, SessionStructureOwn E.Block selfPtr .full sdErr ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
            ptsTo dataPtr dq bs ∗ ProstDecodeErrLeOwn E.Block 3 (rs.getD 0 0#64) ∗
            E.ErrHeap 2 physOut slotsOut
      refine abiCallOk_of_wpProgCall_gpr (sym := ssEntrySym) (ccId := 0) (nArgs := 5) (nRets := 1)
        (tp := 0#64) (ssProg_linked (E.ssSubStack depth) hpl hcode) rfl
        (by dsimp only [ssStackOf, ssEntrySym, uSessionStructureMergeFieldSpec]
            simp only [beq_self_eq_true, ↓reduceIte]; have := E.ss_stackNeed_eq depth; omega)
        preFn postFn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
      intro xs hLen
      match xs, hLen with
      | [a0, a1, a2, a3, a4], _ =>
        refine Entails.trans (sepConj_mono_left _ (ss_ctx_extract_ro hjt hmro)) ?_
        prog_inline; intro ab _
        dsimp only [ProofLib.V4.wpFnTerm]
        rw [show ssL2NoJump26.allocas = [{ size := 160, align := 8 }] from rfl,
            show ssL2NoJump26.entry = 0 from rfl]
        dsimp only [midAllocaRes, ProofLib.Core.V5.midAllocaResAux, preFn]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        change (_ ∗ (⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 160 ∗ AtomSep.emp)) ⊢ _
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗
          ⌜a0 = selfPtr ∧ a1.truncate 32 = BitVec.ofNat 32 tag ∧
            a2.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ a3 = bufPtrPtr ∧
            a4.truncate 32 = BitVec.ofNat 32 depth ∧
            1 ≤ tag ∧ tag < 2 ^ 29 ∧ 2 ≤ depth ∧ depth < 2 ^ 32 ∧
            bs.length ≤ E.lenCap ∧ ssMaxVecLen sd + bs.length ≤ E.lenCap ∧
            E.ssFieldP depth sd tag wt bs ≤ physAvail ∧
            E.ssFieldS depth sd tag wt bs ≤ slotsAvail⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun hab0 => pure_sepConj_elim_left fun hpre => ?_
        obtain ⟨hx0, hx1, hx2, hx3, hx4, ht1, ht29, _, hd32, hbs_cap, hmax, hpa_in, hsa_in⟩ := hpre
        subst a0 a3
        have hbs_cap_p : bs.length ≤ PROTO_LEN_CAP := Nat.le_trans hbs_cap E.lenCap_le
        have hle15 : tag ≤ 15 := by omega
        let c : SSCtx E := {
          depth := depth, ab := ab, selfPtr := selfPtr, bufPtrPtr := bufPtrPtr,
          slicePtr := slicePtr, dataPtr := dataPtr, dq := dq, bs := bs,
          res := mergeSessionStructureField depth sd tag wt bs,
          physOut := physOut, slotsOut := slotsOut, hab0 := hab0, hd2 := hd2,
          hpl := hpl, halloc := halloc, hcm := hcm, hrt := hrt }
        have hpost_mono : ∀ rv : List Val,
            (c.retPost rv ∗ ptsToUninit (ab 0) 8) ⊢
              |==> ((AtomSep.IPM.IpmLogic.sepConj (AtomSep.IPM.IpmLogic.pure ((ab 0).toNat + 160 ≤ 2 ^ 64))
                  (AtomSep.IPM.IpmLogic.sepConj (AtomSep.IPM.IpmLogic.ptsToUninit (ab 0) 160) AtomSep.IPM.IpmLogic.emp)) ∗
                matchGprList 1 rv (postFn [selfPtr, a1, a2, bufPtrPtr, a4])) := by
          intro rv
          dsimp only [SSCtx.retPost, SSCtx.postBody, postFn, c]
          refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)
          change _ ⊢ (⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 160 ∗ AtomSep.emp) ∗
            matchGprList 1 rv _
          have h160 := uninit160_split_8_152 (ab 0)
          dsimp only [SSCtx.slot, c]
          cases hres : mergeSessionStructureField depth sd tag wt bs with
          | some p =>
            rcases p with ⟨sd', bs'⟩
            dsimp only
            refine Entails.trans (by sep_perm : _ ⊢ ⌜rv = [.int .w64 0#64]⌝ ∗ _)
              (pure_sepConj_elim_left fun hrv => ?_)
            subst hrv
            dsimp only [matchGprList]
            simp only [List.getD_cons_zero]
            refine Entails.trans ?_ (AtomSep.sepConj_mono
              (pure_sepConj_intro_left hab0 (by rw [h160, AtomSep.sepConj_emp]; exact Entails.rfl))
              (pure_sepConj_intro_left trivial Entails.rfl))
            sep_perm
          | none =>
            dsimp only
            refine Entails.trans (by sep_perm : _ ⊢
              (∃ₛ r0 : BitVec 64, ⌜rv = [.int .w64 r0]⌝ ∗
                ∃ₛ sdErr : ProtoSessionData, SessionStructureOwn E.Block selfPtr .full sdErr ∗
                  ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
                  ptsTo dataPtr dq bs ∗ ProstDecodeErrLeOwn E.Block 3 r0 ∗ E.ErrHeap 2 physOut slotsOut) ∗
              (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 152)) ?_
            refine sepExists_sep_elim fun r0 => ?_
            rw [AtomSep.sepConj_assoc]
            refine pure_sepConj_elim_left fun hrv => ?_
            subst hrv
            dsimp only [matchGprList]
            simp only [List.getD_cons_zero]
            refine Entails.trans ?_ (AtomSep.sepConj_mono
              (pure_sepConj_intro_left hab0 (by rw [h160, AtomSep.sepConj_emp]; exact Entails.rfl))
              Entails.rfl)
            sep_perm
        refine Entails.trans ?_ (wpBlockTerm_mono_sep hpost_mono hpost_mono)
        refine Entails.trans ?_ (wpBlockTerm_frame_r (ptsToUninit (ab 0) 8)
          (hSys := (ProofLib.Arm64.V5.instHasSyscallFrameArm64ProgArch .erased .erased ssProg
            (ssExt onExit pl ctx (E.ssSubStack depth)) { tlsBase := 0#64 } (fun o _ => onExit o)).1 _ _))
        sep_rw [uninit160_split_8_152 (ab 0)]
        refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm (ptsToUninit (ab 0) 8) _))
          (sepConj_mono_left _ ?_)
        sep_rw [cursor_peek_bnd bufPtrPtr slicePtr dataPtr bs]
        refine Entails.trans (by sep_perm : _ ⊢ ⌜dataPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ _)
          (pure_sepConj_elim_left fun hbnd => ?_)
        change _ ⊢ c.wp 0 [.int .w64 selfPtr, .int .w64 a1, .int .w64 a2, .int .w64 bufPtrPtr, .int .w64 a4]
        prog_steps_block
        prog_branch_false by
          rw [Bool.eq_false_iff]; intro hgt
          simp only [BitVec.ult, hx1, tag_sub1_toNat ht1 ht29,
            show (0xe#32 : BitVec 32).toNat = 14 from rfl, decide_eq_true_eq] at hgt
          omega
        rw [tag_sub1_zext64 hx1 ht1 ht29]
        sep_rw [ssJtBytes_focus (ssSymAddr pl 0) (tag - 1) (by omega)]
        have hc_res : c.res = mergeSessionStructureField depth sd tag wt bs := rfl
        have hc_po : c.physOut ≤ physAvail - E.ssFieldP depth sd tag wt bs := Nat.le_refl _
        have hc_so : c.slotsOut ≤ slotsAvail - E.ssFieldS depth sd tag wt bs := Nat.le_refl _
        match tag, ht1, hle15, hskip with
        | 1, _, _, _ =>
          have hjt0 : ptsTo (ssSymAddr pl 0 + BitVec.ofNat 64 (1 - 1)) .discarded [ssJtBytes[1 - 1]] =
              ptsTo (ssSymAddr pl 0) .discarded [0x00#8] := by simp
          sep_rw [hjt0]
          prog_steps_block
          refine Entails.trans ?_ (ss_arm_tag1_b2 c wt a2 sd physAvail slotsAvail hx2 hbs_cap_p hbnd hc_res hpa_in hsa_in hc_po hc_so)
          sep_cancel
        | 2, _, _, _ =>
          prog_steps_block
          refine Entails.trans ?_ (ss_arm_tag2_b26 c wt a2 sd physAvail slotsAvail hx2 hbs_cap_p hbnd hc_res hpa_in hsa_in hc_po hc_so)
          sep_cancel
        | 3, _, _, _ =>
          prog_steps_block
          refine Entails.trans ?_ (ss_arm_tag3_b24 c wt a2 sd physAvail slotsAvail hx2 hbs_cap_p hbnd hc_res hpa_in hsa_in hc_po hc_so)
          sep_cancel
        | 4, _, _, _ =>
          prog_steps_block
          refine Entails.trans ?_ (ss_arm_tag4_b21 c wt a2 sd physAvail slotsAvail hx2 hbs_cap_p hbnd hc_res hpa_in hsa_in hc_po hc_so)
          sep_cancel
        | 5, _, _, _ =>
          prog_steps_block
          refine Entails.trans ?_ (ss_arm_tag5_b6 c wt a2 sd physAvail slotsAvail hx2 hbs_cap_p hbnd hc_res hpa_in hsa_in hc_po hc_so)
          sep_cancel
        | 6, _, _, _ =>
          prog_steps_block
          refine Entails.trans ?_ (ss_arm_tag6_b11 c wt a2 a4 sd physAvail slotsAvail hpl hcm hrt hx2 hx4 hd32 hbs_cap hmax hc_res hpa_in hsa_in hc_po hc_so)
          sep_cancel
        | 7, _, _, _ =>
          prog_steps_block
          refine Entails.trans ?_ (ss_arm_tag7_b28 c wt a2 a4 sd physAvail slotsAvail hpl hcm halloc hrt hx2 hx4 hd32 hbs_cap hmax hc_res hpa_in hsa_in hc_po hc_so)
          sep_cancel
        | 9, _, _, _ =>
          prog_steps_block
          refine Entails.trans ?_ (ss_arm_tag9_b37 c sd wt a2 a4 physAvail slotsAvail hx2 hx4 hd32 hbs_cap_p hbnd hc_res hpa_in hsa_in hc_po hc_so)
          sep_cancel
        | 10, _, _, _ =>
          prog_steps_block
          refine Entails.trans ?_ (ss_arm_tag10_b45 c wt a2 sd physAvail slotsAvail hx2 hbs_cap_p hbnd hc_res hpa_in hsa_in hc_po hc_so)
          sep_cancel
        | 11, _, _, _ =>
          prog_steps_block
          refine Entails.trans ?_ (ss_arm_tag11_b43 c wt a2 sd physAvail slotsAvail hx2 hbs_cap_p hbnd hc_res hpa_in hsa_in hc_po hc_so)
          sep_cancel
        | 13, _, _, _ =>
          prog_steps_block
          refine Entails.trans ?_ (ss_arm_tag13_b4 c wt a2 sd physAvail slotsAvail hx2 hbs_cap_p hbnd hc_res hpa_in hsa_in hc_po hc_so)
          sep_cancel
        | 14, _, _, _ =>
          prog_steps_block
          refine Entails.trans ?_ (ss_arm_tag14_b15 c sd wt a2 a4 physAvail slotsAvail hx2 hx4 hd32 hbs_cap_p hbnd hc_res hpa_in hsa_in hc_po hc_so)
          sep_cancel
        | 15, _, _, _ =>
          prog_steps_block
          refine Entails.trans ?_ (ss_arm_tag15_b8 c wt a2 sd physAvail slotsAvail hx2 hbs_cap_p hbnd hc_res hpa_in hsa_in hc_po hc_so)
          sep_cancel
    · apply AbiCallOk.of_exact_stack; intro rb _
      dsimp only [uSessionStructureMergeFieldSpec]
      refine AtomSep.Reaches.mono_pre (by sep_perm :
          _ ⊢ ⌜rb.x0 = selfPtr ∧ rb.x1.truncate 32 = BitVec.ofNat 32 tag ∧
            rb.x2.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x3 = bufPtrPtr ∧
            rb.x4.truncate 32 = BitVec.ofNat 32 depth ∧ 1 ≤ tag ∧ tag < 2 ^ 29 ∧
            2 ≤ depth ∧ depth < 2 ^ 32 ∧ bs.length ≤ E.lenCap ∧
            ssMaxVecLen sd + bs.length ≤ E.lenCap ∧
            E.ssFieldP depth sd tag wt bs ≤ physAvail ∧
            E.ssFieldS depth sd tag wt bs ≤ slotsAvail⌝ ∗ _)
        (AtomSep.Reaches.pure_left fun ⟨_, _, _, _, _, _, _, hd2', _⟩ => absurd hd2' hd2)

/-- Top-level `AbiCallOk` for `<SessionStructure as Message>::merge_field::<&mut &[u8]>` (`P029`, `703i`). -/
theorem session_structure_merge_field_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (depth tag : Nat) (wt : WireType)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (sd : ProtoSessionData) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hmro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolMergeExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr sessionStructureMergeFieldAtom.id) ctx
      (sessionStructureMergeFieldSpec m depth tag wt selfPtr bufPtrPtr slicePtr dataPtr
        dq sd bs physAvail slotsAvail) := by
  let E := ProtoMergeEnv.ofMallocng m hext hpl halloc hrt hm
  have hP := ofMallocng_ssFieldP_eq m hext hpl halloc hrt hm depth sd tag wt bs
  have hS := ofMallocng_ssFieldS_eq m hext hpl halloc hrt hm depth sd tag wt bs
  have hStk := E.chainSubStack_eq_of_stacks m depth rfl rfl rfl
  refine AbiCallOk.conseq
    (spec := uSessionStructureMergeFieldSpec E depth tag wt selfPtr bufPtrPtr slicePtr dataPtr
      dq sd bs physAvail slotsAvail)
    (by dsimp only [uSessionStructureMergeFieldSpec, sessionStructureMergeFieldSpec]; omega)
    (fun rb => ?_) (fun _ rb' => ?_)
    (session_structure_merge_field_unified_ok E depth tag wt selfPtr bufPtrPtr slicePtr dataPtr
      dq sd bs physAvail slotsAvail hpl halloc hcodecs hsess hmro hrt)
  · dsimp only [sessionStructureMergeFieldSpec, uSessionStructureMergeFieldSpec, E]
    rw [hP, hS]; exact Entails.rfl
  · dsimp only [uSessionStructureMergeFieldSpec, sessionStructureMergeFieldSpec, E]
    rw [hP, hS]
    cases mergeSessionStructureField depth sd tag wt bs with
    | some p =>
      rcases p with ⟨sd', bs'⟩; dsimp only [ProtoMergeEnv.ofMallocng]
      refine pure_sepConj_elim_left fun hr0 => ?_
      refine Entails.trans ?_ (sepExists_intro _ (physAvail - ssMergeFieldPhys depth sd tag wt bs))
      refine Entails.trans ?_ (sepExists_intro _ (slotsAvail - ssMergeFieldSlots depth sd tag wt bs))
      exact pure_sepConj_intro_left ⟨hr0, Nat.le_refl _, Nat.le_refl _⟩ (by sep_perm)
    | none =>
      dsimp only [ProtoMergeEnv.ofMallocng]
      refine AtomSep.sepExists_elim fun sdErr => ?_
      refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ pa, ∃ₛ sa, ⌜physAvail - ssMergeFieldPhys depth sd tag wt bs ≤ pa ∧
          slotsAvail - ssMergeFieldSlots depth sd tag wt bs ≤ sa⌝ ∗ m.Heap pa sa) ∗ _) ?_
      refine sepExists_sep_elim fun pa => sepExists_sep_elim fun sa => ?_
      rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun hp => ?_
      refine Entails.trans ?_ (sepExists_intro _ sdErr)
      refine Entails.trans ?_ (sepExists_intro _ pa)
      refine Entails.trans ?_ (sepExists_intro _ sa)
      exact pure_sepConj_intro_left hp (by sep_perm)

/-- Convenience `ProtocolCarvedCtx` wrapper for `P029` `session_structure_merge_field_ok`. -/
theorem session_structure_merge_field_carved_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (depth tag : Nat) (wt : WireType)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (sd : ProtoSessionData) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcarved : ctx ⊢ ProtocolCarvedCtx pl)
    (hmro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolMergeExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr sessionStructureMergeFieldAtom.id) ctx
      (sessionStructureMergeFieldSpec m depth tag wt selfPtr bufPtrPtr slicePtr dataPtr
        dq sd bs physAvail slotsAvail) :=
  session_structure_merge_field_ok m depth tag wt selfPtr bufPtrPtr slicePtr dataPtr
    dq sd bs physAvail slotsAvail hpl
    (Entails.trans hcarved ProtocolCarvedCtx.toAllocDrop)
    (Entails.trans (Entails.trans hcarved ProtocolCarvedCtx.toCodecs) protocolCodecsCtx_to_coreNoTryFrom)
    (Entails.trans (Entails.trans hcarved ProtocolCarvedCtx.toSession) protocolSessionCtx_to_core)
    hmro hrt hm hext

/-- Convenience `ProtocolCarvedCtx` wrapper for `P031` `chain_merge_atom_ok`. -/
theorem chain_merge_carved_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (wt : WireType) (depth : Nat) (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcarved : ctx ⊢ ProtocolCarvedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolMergeExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr chainMergeAtom.id) ctx
      (chainMergeSpec m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail) :=
  chain_merge_atom_ok m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail
    hpl
    (Entails.trans (Entails.trans hcarved ProtocolCarvedCtx.toCodecs)
      (by unfold ProtocolCodecsCtx; sep_cancel))
    (Entails.trans hcarved ProtocolCarvedCtx.toAllocDrop)
    hrt hm hext

end LibsignalBinary.Proofs.Protocol.SessionMerge
