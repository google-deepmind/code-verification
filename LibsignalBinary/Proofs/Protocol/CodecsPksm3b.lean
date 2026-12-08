/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2c -- proof-setup: allow-public-import
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.FnSound
import ProofLib.VDec.Lift.AbiBridge
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CoreKeysAddr
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b
import LibsignalBinary.Proofs.Protocol.CodecsPksm3a
import LibsignalBinary.Proofs.Protocol.CodecsPksm4a
import LibsignalBinary.Proofs.Protocol.CodecsPksmVDecBase
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.PksmTryFromDecomp

/-!
# `P028` (`PreKeySignalMessage::try_from`) VDec Post-Decode Pipeline (`Protocol.CodecsPksm3b`)

Proves `pksm_join_at_474` (`B83..B160 -> B96`, `+0x474..+0x51c`) for `P028`
(`PreKeySignalMessage::try_from`) via `ProofLib.VDec` (`liftFnBlock_reaches_sp` over
`GeneratedLean.VDec.PksmTryFromDecomp`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksm3b

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiCallOk MachineRegs CalleeSavedPreserved Reaches
  StackBelow emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append
  ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_sepConj
  sepConj_assoc emp_sepConj sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists sepExists_intro sepExists_elim sepImp_mp
  pure_sepConj_intro_left pure_sepConj_elim_left pers_dup affine_elim
  roDataAtomLoaded_realizes_bytes
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustAllocSym rustDeallocSym rustNoAllocShimSym
  rdlAllocSpec rustNoAllocShimSpec)
open CryptoGames.LibsignalSession (PublicKey IdentityKey SignalMessage SignalProtocolError
  preKyberVersion currentVersion)
open CryptoGames.LibsignalSessionApi (KyberPayload ProtoPreKeySignalMessage PreKeySignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.RecordCodecs (decodeIdentityKey)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (decodeProto kyberOk kyberPayloadOf pksmParse)
open LibsignalBinary.Generated.Protocol (cst16_off560Atom cst16_off560AtomId cst16_off570Atom cst16_off570AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_572AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_573AtomId)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCoreCtx ProtocolAllocDropCtx maxLogLevelFilterSym ro_alias_cst16_off560)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolRatchetCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word speTagBaseWord
  isSpeCopyTag RustBoxSliceOwn RustVecU8Own PublicKeyAt IdentityKeyAt ResultNeg2Own
  SignalMessageOwn SignalMessageResultOwn ProstDecodeErrorBoxOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.AllocGrow (BoxSliceRetOwn rustBoxSliceOwn_of_ret
  boxSliceTryCloneAtom boxSliceTryCloneSpec box_slice_try_clone_ratchet_ok vecIntoBoxedSliceAtom)
open LibsignalBinary.Proofs.Protocol.CoreCurve (CurvePubKeyResultOwn publicKeyDeserializeSym
  publicKeyDeserializeSpec public_key_deserialize_sym_ok)
open LibsignalBinary.Proofs.Protocol.CoreKeysAddr (identityKeyTryFromSym identityKeyDecodeSpec
  identity_key_try_from_sym_ok)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueDecodeErrorAtom dropGlueDecodeErrorBoxSpec
  drop_glue_decode_error_box_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (list_len32_expand deser_cases
  dropGlueSpeAtom dropGlueSpeCopySpec drop_glue_spe_copy_le27_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (OptU32WordAt FlatU32WordAt optU32Tag optU32WordAt_to_flat)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (RdlReallocShrinkOk
  freeBlockNoRefundSpec dealloc_no_refund_in_runtime_ctx
  vecIntoBoxedPhysCost vecIntoBoxedSlotsCost vecIntoBoxedSliceBudgetSpec vec_into_boxed_slice_budget_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (Simd9To15Eq)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (pksmTryFromAtom signalMessageTryFromSym
  OptPreKeyIdAt OptKyberPayloadOwn PreKeySignalMessageOwn PreKeySignalMessageOptOwn signalMessageTryFromSpec)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2a (PksmFieldsBounded pksmPostPhys pksmPostSlots pksmSubStackNeed
  PksmCalleeSavedArea PksmProtoFieldsOwn PksmPostLoopRegs vb_lt_48_iff vb_gt_79_iff vb_ge_64_iff
  sub1_cmn3_hi_pos pksmOptNone_of_copyTag pksmOptNone_of_string24 speOwn_unpack48)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2c (PksmLoopJoinAt474)
open LibsignalBinary.Proofs.Protocol.CodecsPksm3a (OptVecHeapOwn CleanupVecOwn SomeCleanupVecOwn
  OptBoxSliceRegOwn VecBorrowRest add_off_bd pksm_post_subStack_bounds pksm_post_heap_bounds
  optVecU8_to_words optVecHeapOwn_some_to_cleanup someCleanup_to_cleanup optVecHeapOwn_to_cleanup
  optVecHeapOwn_info optVecHeapOwn_borrow optVecHeapOwn_close_borrow repack_rustVecU8_from_heapOwn
  boxSliceRetOwn_ptr_ne_zero pksmParse_none_of_missing pksmParse_none_of_deser_err
  pksmParse_none_of_kyber_false pksmParse_none_of_ik_err pksmParse_none_of_sm_err pksmParse_some_of_ok
  bv64_ne_zero_of_pos sub1_cmn3_hi_zero_or_niche cmn2_ne_of_ne_neg2 w64_readSlice0_eq
  and1_optU32Tag_32 csel_optU32_getD reconstruct_32_from_16_16 reconstruct_32_direct
  reconstruct_48_spe_ik reconstruct_48_q3 reconstruct_112_q7 unpack_signalMessage_8_112
  pack_sret_none_wand pack_baseKey_32 pack_optKyber_at_90)
open LibsignalBinary.Proofs.Protocol.CodecsPksm4a (ptsToU32_pair_eq pack_optPreKeyId cmn1_false_of_lt63)
open LibsignalBinary.Proofs.Protocol.CodecsPksmVDecBase (pksmLayoutRegions pksmCalleeSlots
  pksm_framePrivateOwn_of_callee simdMask_fe_of_simd9To15 irReachesExit_alloca0_congr irFnAlloca0)
open GeneratedLean.VDec.PksmTryFromDecomp (pksmTryFromMachCFG pksmTryFromHints pksmTryFromIR
  pksmTryFrom_decompiled pksmTryFrom_all64 pksmTryFrom_noVen)
open VDec.IR (CalleeEnv IRCallSpec IRReachesExit Val)
open VDec.Lift (calleeEnvOfList calleeAbiEnv_ofList CalleeAbiEnv CalleeAbiEnvTailSp
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_abi_sret calleeEntryOk_data
  abiCallSpec abiCallSpecSret FnHints FnLiftState FnStateRel
  initFnBlockState blockStackArgs allocaBaseOf liftFnBlock_reaches_sp
  checkFnDecompiled_withMaxCalleeStack allBlockIn64_withMaxCalleeStack
  checkFnMachAtom_mono_got checkFnMachAtom_noGot gotSlotsOk_of_noGot)

/-! ## 1. Small Spatial, `.rodata`, & BitVec Helpers -/

private theorem forget_ptsTo (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr n := by
  rw [← h]; exact ptsTo_uninit_of_full addr bs

private theorem forget_u64 (addr w : BitVec 64) : ptsToU64 addr .full w ⊢ |==> ptsToUninit addr 8 :=
  forget_ptsTo addr (leBytes64 w) 8 (by simp [leBytes64])

private theorem forget_u32 (addr : BitVec 64) (w : BitVec 32) : ptsToU32 addr .full w ⊢ |==> ptsToUninit addr 4 :=
  forget_ptsTo addr (leBytes32 w) 4 (by simp [leBytes32])

private theorem uninit_merge (addr : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) :
    (ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n) ⊢ ptsToUninit addr (m + n) := by
  rw [ptsToUninit_add h]; exact Entails.rfl

private theorem uninit_split (addr : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) :
    ptsToUninit addr (m + n) ⊢ (ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n) := by
  rw [ptsToUninit_add h]; exact Entails.rfl

private def Pksm3bRO (pl : LinkPlacement) : SepProp :=
  ptsToU128 (pl.atomAddr cst16_off560AtomId) .discarded (word128OfBytesLE cst16_off560Atom.bytes 0) ∗
  ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_573AtomId) .discarded lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.bytes ∗
  ptsToU128 (pl.atomAddr cst16_off570AtomId) .discarded (word128OfBytesLE cst16_off570Atom.bytes 0) ∗
  ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_572AtomId) .discarded lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.bytes

private theorem pksm3bRO_of_codecs {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) :
    ctx ⊢ Pksm3bRO pl := by
  have h560_b : cst16_off560Atom.bytes = leBytes128 (word128OfBytesLE cst16_off560Atom.bytes 0) := by decide
  have h560 : ctx ⊢ ptsToU128 (pl.atomAddr cst16_off560AtomId) .discarded (word128OfBytesLE cst16_off560Atom.bytes 0) := by
    dsimp only [ptsToU128]; rw [← h560_b]
    exact Entails.trans (Entails.trans (Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)) (ro_alias_cst16_off560 hpl))
      (roDataAtomLoaded_realizes_bytes cst16_off560Atom pl)
  have h573 : ctx ⊢ ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_573AtomId) .discarded lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.bytes :=
    Entails.trans (Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel))
      (roDataAtomLoaded_realizes_bytes lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom pl)
  have h570_b : cst16_off570Atom.bytes = leBytes128 (word128OfBytesLE cst16_off570Atom.bytes 0) := by decide
  have h570 : ctx ⊢ ptsToU128 (pl.atomAddr cst16_off570AtomId) .discarded (word128OfBytesLE cst16_off570Atom.bytes 0) := by
    dsimp only [ptsToU128]; rw [← h570_b]
    exact Entails.trans (Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel))
      (roDataAtomLoaded_realizes_bytes cst16_off570Atom pl)
  have h572 : ctx ⊢ ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_572AtomId) .discarded lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.bytes :=
    Entails.trans (Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel))
      (roDataAtomLoaded_realizes_bytes lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom pl)
  have hdup : ctx ⊢ ctx ∗ ctx ∗ ctx ∗ ctx := by
    refine Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx ?_)
    refine Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx ?_)
    exact Entails.of_eq (pers_dup ctx)
  exact Entails.trans hdup (sepConj_mono h560 (sepConj_mono h573 (sepConj_mono h570 h572)))

private theorem drop_ro4 (a0 a1 a2 a3 : BitVec 64) :
    (ptsToU128 a0 .discarded (word128OfBytesLE cst16_off560Atom.bytes 0) ∗
     ptsTo a1 .discarded lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.bytes ∗
     ptsToU128 a2 .discarded (word128OfBytesLE cst16_off570Atom.bytes 0) ∗
     ptsTo a3 .discarded lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.bytes) ⊢ emp := affine_elim _

private theorem pksm3bRO_elim (pl : LinkPlacement) : Pksm3bRO pl ⊢ emp := affine_elim _

private theorem pack_cst16_560_sret {block : BitVec 64 → Nat → SepProp} {sretPtr : BitVec 64}
    {tail232 : List (BitVec 8)} (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64) (ht : tail232.length = 232) :
    (ptsTo sretPtr .full (leBytes128 (word128OfBytesLE cst16_off560Atom.bytes 0)) ∗
      ptsTo (sretPtr + 16#64) .full tail232) ⊢ PreKeySignalMessageOptOwn block sretPtr none := by
  have hcst : leBytes128 (word128OfBytesLE cst16_off560Atom.bytes 0) =
      leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 2#64) := by decide
  have ht_eq : tail232 = tail232.take 40 ++ tail232.drop 40 := (List.take_append_drop 40 tail232).symm
  rw [hcst, ptsTo_append (by dsimp [leBytes64]; omega), show (leBytes64 vecNoneNicheWord).length = 8 from rfl]
  conv => lhs; arg 2; rw [ht_eq]
  rw [ptsTo_append (by simp [ht]), show (tail232.take 40).length = 40 by simp [ht],
      show (sretPtr + 16#64) + 40#64 = sretPtr + 0x38#64 by bv_omega]
  simp only [sepConj_assoc]
  exact pksmOptNone_of_copyTag block sretPtr 2 (tail232.take 40) (tail232.drop 40) hsret (by decide) (by simp [ht]) (by simp [ht])

private theorem pack_cst16_570_sret {block : BitVec 64 → Nat → SepProp} {sretPtr bufPtr : BitVec 64}
    {strBs tail15 tail192 : List (BitVec 8)} (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hstr_pos : 1 ≤ strBs.length) (hstr63 : strBs.length < 2 ^ 63)
    (hnz : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + strBs.length ≤ 2 ^ 64)
    (ht15 : tail15.length = 15) (ht192 : tail192.length = 192) :
    (ptsTo sretPtr .full (leBytes128 (word128OfBytesLE cst16_off570Atom.bytes 0)) ∗
      ptsToU64 (sretPtr + 0x10#64) .full (BitVec.ofNat 64 strBs.length) ∗
      ptsToU64 (sretPtr + 0x18#64) .full bufPtr ∗
      ptsToU64 (sretPtr + 0x20#64) .full (BitVec.ofNat 64 strBs.length) ∗
      ptsTo (sretPtr + 0x28#64) .full [3#8] ∗ ptsTo (sretPtr + 0x29#64) .full tail15 ∗
      ptsTo (sretPtr + 0x38#64) .full tail192 ∗
      ptsTo bufPtr .full strBs ∗ block bufPtr strBs.length) ⊢ PreKeySignalMessageOptOwn block sretPtr none := by
  have hcst : leBytes128 (word128OfBytesLE cst16_off570Atom.bytes 0) =
      leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 24#64) := by decide
  rw [hcst, ptsTo_append (by dsimp [leBytes64]; omega), show (leBytes64 vecNoneNicheWord).length = 8 from rfl]
  have h28 : (ptsTo (sretPtr + 0x28#64) .full [3#8] ∗ ptsTo (sretPtr + 0x29#64) .full tail15) = ptsTo (sretPtr + 40#64) .full (3#8 :: tail15) := by
    have h := (ptsTo_append (addr := sretPtr + 0x28#64) (dq := .full) (bs1 := [3#8]) (bs2 := tail15) (by simp [ht15])).symm
    rwa [show ([3#8] : List (BitVec 8)).length = 1 from rfl, show (sretPtr + 0x28#64) + 1#64 = sretPtr + 0x29#64 by bv_omega] at h
  have hvec : (ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 strBs.length) ∗ ptsToU64 (sretPtr + 24#64) .full bufPtr ∗
      ptsToU64 (sretPtr + 32#64) .full (BitVec.ofNat 64 strBs.length) ∗ ptsTo bufPtr .full strBs ∗ block bufPtr strBs.length) ⊢
      RustVecU8Own block (sretPtr + 16#64) .full strBs := by
    dsimp only [RustVecU8Own]
    let V : Nat → BitVec 64 → SepProp := fun c p =>
      ⌜(sretPtr + 16#64).toNat + 24 ≤ 2 ^ 64 ∧ strBs.length ≤ c ∧ c < 2 ^ 63 ∧ p ≠ 0#64 ∧ p.toNat + c ≤ 2 ^ 64⌝ ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 c) ∗ ptsToU64 ((sretPtr + 16#64) + 8#64) .full p ∗
      ptsToU64 ((sretPtr + 16#64) + 16#64) .full (BitVec.ofNat 64 strBs.length) ∗
      (if c = 0 then emp else ptsTo p .full strBs ∗ (if (Dfrac.full : Dfrac) = .full then ptsToUninit (p + BitVec.ofNat 64 strBs.length) (c - strBs.length) ∗ block p c else emp))
    refine Entails.trans ?_ (Entails.trans (sepExists_intro (V strBs.length) bufPtr) (sepExists_intro (fun c => sepExists (V c)) strBs.length))
    dsimp only [V]; simp only [show ¬(strBs.length = 0) by omega, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
    rw [show (sretPtr + 16#64) + 8#64 = sretPtr + 24#64 by bv_omega, show (sretPtr + 16#64) + 16#64 = sretPtr + 32#64 by bv_omega]
    exact pure_sepConj_intro_left ⟨add_off_bd (tot := 248) hsret (by omega), Nat.le_refl _, hstr63, hnz, hbnd⟩ (by sep_frame)
  refine Entails.trans (show _ ⊢ ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + 24#64) ∗
      (ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 strBs.length) ∗ ptsToU64 (sretPtr + 24#64) .full bufPtr ∗
       ptsToU64 (sretPtr + 32#64) .full (BitVec.ofNat 64 strBs.length) ∗ ptsTo bufPtr .full strBs ∗ block bufPtr strBs.length) ∗
      (ptsTo (sretPtr + 0x28#64) .full [3#8] ∗ ptsTo (sretPtr + 0x29#64) .full tail15) ∗ ptsTo (sretPtr + 0x38#64) .full tail192 by
      dsimp only [ptsToU64]; sep_perm) ?_
  rw [h28]; sep_rw [hvec]; exact Entails.trans (by sep_perm) (pksmOptNone_of_string24 block sretPtr strBs (3#8 :: tail15) tail192 hsret (by simp [ht15]) ht192)

private theorem sub1_lt_of_zero_or_niche {capW : BitVec 64} (h : capW = vecNoneNicheWord ∨ capW = 0#64) :
    ((AtomSep.subPState capW 1#64).n != (AtomSep.subPState capW 1#64).v) = true := by
  rcases h with rfl | rfl <;> decide

private theorem sub1_lt_of_pos {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) :
    ((AtomSep.subPState (BitVec.ofNat 64 cap) 1#64).n != (AtomSep.subPState (BitVec.ofNat 64 cap) 1#64).v) = false := by
  have hlt : ConditionHolds .LT (AtomSep.subPState (BitVec.ofNat 64 cap) 1#64) = false := by
    rw [AtomSep.conditionHolds_LT_subPState]
    have htn : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [BitVec.slt, BitVec.toInt, htn, show (1#64 : BitVec 64).toNat = 1 from rfl, decide_eq_false_iff_not]; omega
  exact hlt

private theorem sub1_cmn3_hi_flag_zero_or_niche {capW : BitVec 64} (h : capW = vecNoneNicheWord ∨ capW = 0#64) :
    ((AtomSep.addPState (capW - 1#64) 3#64).c && !(AtomSep.addPState (capW - 1#64) 3#64).z) = true := by
  rcases h with rfl | rfl <;> decide

private theorem sub1_cmn3_hi_flag_pos {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) :
    ((AtomSep.addPState (BitVec.ofNat 64 cap - 1#64) 3#64).c && !(AtomSep.addPState (BitVec.ofNat 64 cap - 1#64) 3#64).z) = false := by
  have h := sub1_cmn3_hi_pos h1 h63; unfold ConditionHolds at h; exact h

private theorem sub1_cmn2_cs_zero_or_niche {capW : BitVec 64} (h : capW = vecNoneNicheWord ∨ capW = 0#64) :
    (AtomSep.addPState (capW - 1#64) 2#64).c = true := by
  rcases h with rfl | rfl <;> decide

private theorem sub1_cmn2_cs_pos {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) :
    (AtomSep.addPState (BitVec.ofNat 64 cap - 1#64) 2#64).c = false := by
  have h : ConditionHolds .CS (AtomSep.addPState (BitVec.ofNat 64 cap - 1#64) 2#64) = false :=
    LibsignalBinary.Proofs.Protocol.CodecsPksm2a.sub1_cmn2_hs_pos h1 h63
  exact h

private theorem add2_ne_zero_of_opt {capW : BitVec 64}
    (h : capW = vecNoneNicheWord ∨ ∃ cap : Nat, capW = BitVec.ofNat 64 cap ∧ cap < 2 ^ 63) :
    (!(AtomSep.addPState capW 2#64).z) = true := by
  rw [show (AtomSep.addPState capW 2#64).z = (capW + 2#64 == 0#64) from AtomSep.conditionHolds_EQ_addPState _ _]
  rcases h with rfl | ⟨cap, rfl, h63⟩
  · decide
  · simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
    intro heq
    have ht := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (2#64 : BitVec 64).toNat = 2 from rfl,
        show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : cap + 2 < 2 ^ 64)] at ht
    omega

private theorem add1_eq_zero_of_lt63 {cap : Nat} (h63 : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap + 1#64 == 0#64) = false := by
  simp only [beq_eq_false_iff_ne]; intro heq
  have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : cap + 1 < 2 ^ 64)] at ht
  omega

private theorem unfold_cleanup (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64) :
    CleanupVecOwn block capW ptrW ⊢
      ∃ₛ allocCap : Nat, ⌜(allocCap = 0 ∧ (capW = vecNoneNicheWord ∨ capW = 0#64)) ∨
        (1 ≤ allocCap ∧ allocCap < 2 ^ 63 ∧ capW = BitVec.ofNat 64 allocCap ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + allocCap ≤ 2 ^ 64)⌝ ∗
        (if allocCap = 0 then emp else ptsToUninit ptrW allocCap ∗ block ptrW allocCap) := Entails.rfl

private theorem unfold_someCleanup (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64) :
    SomeCleanupVecOwn block capW ptrW ⊢
      ∃ₛ allocCap : Nat, ⌜(allocCap = 0 ∧ capW = 0#64) ∨
        (1 ≤ allocCap ∧ allocCap < 2 ^ 63 ∧ capW = BitVec.ofNat 64 allocCap ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + allocCap ≤ 2 ^ 64)⌝ ∗
        (if allocCap = 0 then emp else ptsToUninit ptrW allocCap ∗ block ptrW allocCap) := Entails.rfl

private theorem bupd_pair {P Q P' Q' : SepProp} (h1 : P ⊢ |==> P') (h2 : Q ⊢ |==> Q') :
    (P ∗ Q) ⊢ |==> (P' ∗ Q') := Entails.trans (sepConj_mono h1 h2) (bupd_sepConj _ _)

private theorem reclaim_frame_50_58 (spF ptrBk ptrMsg : BitVec 64) :
    (ptsToUninit (spF + 12#64) 68 ∗ ptsToU64 (spF + 0x50#64) .full ptrBk ∗
     ptsToU64 (spF + 0x58#64) .full ptrMsg ∗ ptsToUninit (spF + 0x60#64) 400) ⊢
      |==> ptsToUninit (spF + 12#64) 484 := by
  refine Entails.trans (bupd_pair (bupd_intro _) (bupd_pair (forget_u64 _ ptrBk) (bupd_pair (forget_u64 _ ptrMsg) (bupd_intro _)))) (bupd_mono ?_)
  have h : ptsToUninit (spF + 12#64) 484 =
      (ptsToUninit (spF + 12#64) 68 ∗ ptsToUninit (spF + 0x50#64) 8 ∗ ptsToUninit (spF + 0x58#64) 8 ∗ ptsToUninit (spF + 0x60#64) 400) := by
    rw [ptsToUninit_add (addr := spF + 12#64) (m := 68) (n := 416) (by decide),
        ptsToUninit_add (addr := spF + 12#64 + 68#64) (m := 8) (n := 408) (by decide),
        ptsToUninit_add (addr := spF + 12#64 + 68#64 + 8#64) (m := 8) (n := 400) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h]; sep_perm

private theorem reclaim_frame_50 (spF ptrBk : BitVec 64) :
    (ptsToUninit (spF + 12#64) 68 ∗ ptsToU64 (spF + 0x50#64) .full ptrBk ∗ ptsToUninit (spF + 0x58#64) 408) ⊢
      |==> ptsToUninit (spF + 12#64) 484 := by
  refine Entails.trans (bupd_pair (bupd_intro _) (bupd_pair (forget_u64 _ ptrBk) (bupd_intro _))) (bupd_mono ?_)
  have h : ptsToUninit (spF + 12#64) 484 =
      (ptsToUninit (spF + 12#64) 68 ∗ ptsToUninit (spF + 0x50#64) 8 ∗ ptsToUninit (spF + 0x58#64) 408) := by
    rw [ptsToUninit_add (addr := spF + 12#64) (m := 68) (n := 416) (by decide),
        ptsToUninit_add (addr := spF + 12#64 + 68#64) (m := 8) (n := 408) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h]; sep_perm

private theorem reclaim_frame_58 (spF ptrMsg : BitVec 64) :
    (ptsToU64 (spF + 0x58#64) .full ptrMsg ∗ ptsToUninit (spF + 0x60#64) 400) ⊢
      |==> ptsToUninit (spF + 0x58#64) 408 := by
  refine Entails.trans (bupd_pair (forget_u64 _ ptrMsg) (bupd_intro _)) (bupd_mono ?_)
  rw [show spF + 0x60#64 = (spF + 0x58#64) + 8#64 by bv_omega]
  exact uninit_merge (spF + 0x58#64) 8 400 (by decide)

private theorem split_sret_248_err (sretPtr : BitVec 64) :
    ptsToUninit sretPtr 248 ⊢
      ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 16 ∗
      ptsToUninit (sretPtr + 32#64) 8 ∗ ptsToUninit (sretPtr + 40#64) 1 ∗
      ptsToUninit (sretPtr + 41#64) 15 ∗ ptsToUninit (sretPtr + 56#64) 192 := by
  rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 232) (by decide),
      ptsToUninit_add (addr := sretPtr + 16#64) (m := 16) (n := 216) (by decide),
      ptsToUninit_add (addr := sretPtr + 16#64 + 16#64) (m := 8) (n := 208) (by decide),
      ptsToUninit_add (addr := sretPtr + 16#64 + 16#64 + 8#64) (m := 1) (n := 207) (by decide),
      ptsToUninit_add (addr := sretPtr + 16#64 + 16#64 + 8#64 + 1#64) (m := 15) (n := 192) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl

/-! ## 2. VDec Post-Decode Callee Environment (`pksmPostCallees`) -/

private abbrev pksmPostCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (bsLen smPhys smSlots smStack : Nat) : CalleeEnv :=
  calleeEnvOfList pl pksmTryFromMachCFG.symSigs [
    fun _ => False, -- 0: decode_varint_slow
    -- 1: rust_alloc (2, 1)
    fun s => ∃ pa sa, s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed),
    -- 2: rust_dealloc (3, 0)
    fun s => ∃ ptr req pa sa, s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed),
    -- 3: rust_no_alloc_shim (0, 0)
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun _ => False, -- 4: DecodeError::push
    -- 5: PublicKey::deserialize (sret, 2, 0)
    fun s => ∃ sretPtr slicePtr dq bs, s = abiCallSpecSret 2 0 (publicKeyDeserializeSpec sretPtr slicePtr dq bs),
    -- 6: SignalMessage::try_from (sret, 2, 0)
    fun s => ∃ sretSm sliceSm dqSm bsSm paSm saSm, bsSm.length ≤ bsLen ∧
      s = abiCallSpecSret 2 0 (signalMessageTryFromSpec m.Heap m.Block sretSm sliceSm dqSm bsSm paSm saSm smPhys smSlots smStack),
    fun _ => False, -- 7: DecodeError::from
    -- 8: IdentityKey::try_from (sret, 2, 0)
    fun s => ∃ sretPtr slicePtr dq bs, s = abiCallSpecSret 2 0 (identityKeyDecodeSpec m.Block sretPtr slicePtr dq bs),
    -- 9: drop_glue<SignalProtocolError> (1, 1)
    fun s => ∃ selfPtr tag payload40, s = abiCallSpec 1 1 (dropGlueSpeCopySpec selfPtr tag payload40),
    -- 10: drop_glue<DecodeError> (1, 0)
    fun s => ∃ boxPtr maxStackCap pa sa, s = abiCallSpec 1 0 (dropGlueDecodeErrorBoxSpec m.Heap m.Block boxPtr maxStackCap pa sa m.freeStackNeed),
    fun _ => False, -- 11: skip_field
    fun _ => False, -- 12: bytes::merge
    fun _ => False, -- 13: int32::merge
    -- 14: Box::try_clone_from_ref_in (2, 2)
    fun s => ∃ slicePtr dq bs pa sa, s = abiCallSpec 2 2 (boxSliceTryCloneSpec m.Heap m.Block slicePtr dq bs pa sa m.mallocStackNeed),
    -- 15: Vec::into_boxed_slice (1, 2)
    fun s => ∃ selfPtr bs pa sa, s = abiCallSpec 1 2 (vecIntoBoxedSliceBudgetSpec m.Heap m.Block selfPtr bs pa sa (m.freeStackNeed.max (Nat.max 64 m.reallocStackNeed))),
    fun _ => False, -- 16: decode_varint_slice
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False
  ]

private theorem pksmPostCallees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {bsLen subStack smPhys smSlots smStack : Nat}
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hshrink : RdlReallocShrinkOk ctx m)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hsm_ok : ∀ sretSm sliceSm dqSm bsSm paSm saSm, bsSm.length ≤ bsLen →
      AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx (signalMessageTryFromSpec m.Heap m.Block sretSm sliceSm dqSm bsSm paSm saSm smPhys smSlots smStack))
    (hsub : pksmSubStackNeed m smStack ≤ subStack) :
    CalleeAbiEnv onExit pksmTryFromAtom pl ctx subStack
      pksmTryFromMachCFG.symSigs (pksmPostCallees m bsLen smPhys smSlots smStack) pksmTryFromMachCFG.sretSyms := by
  have hnv : ∀ {sym},
      ∀ r ∈ pksmTryFromAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.target = sym →
        pl.veneerAt pksmTryFromAtom.id r.offset = none :=
    fun {_} => pksmTryFrom_noVen pl (fun off _ => hpl.no_veneers pksmTryFromAtom.id off)
  have hstk := pksm_post_subStack_bounds m hsub
  apply calleeAbiEnv_ofList
  intro i P hget
  match i with
  | 1 =>
    cases hget
    exact calleeEntryOk_abi (symId := 1) (symName := rustAllocSym) rfl hnv
      fun _ ⟨pa, sa, hs⟩ => ⟨_, hs, {}, hstk.2.2.2.2.1, rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm⟩
  | 2 =>
    cases hget
    exact calleeEntryOk_abi (symId := 2) (symName := rustDeallocSym) rfl hnv
      fun _ ⟨ptr, req, pa, sa, hs⟩ => ⟨_, hs, {}, hstk.1, dealloc_no_refund_in_runtime_ctx m ptr req pa sa hpl hrt hm⟩
  | 3 =>
    cases hget
    exact calleeEntryOk_abi (symId := 3) (symName := rustNoAllocShimSym) rfl hnv
      fun _ hs => ⟨_, hs, {}, Nat.zero_le _, rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt⟩
  | 5 =>
    cases hget
    exact calleeEntryOk_abi_sret (symId := 5) (symName := publicKeyDeserializeSym) rfl hnv
      fun _ ⟨sretPtr, slicePtr, dq, bs, hs⟩ =>
        ⟨_, hs, {}, Nat.zero_le _, public_key_deserialize_sym_ok sretPtr slicePtr dq bs hpl hcore hlog hlog_align hlog_bnd⟩
  | 6 =>
    cases hget
    exact calleeEntryOk_abi_sret (symId := 6) (symName := signalMessageTryFromSym) rfl hnv
      fun _ ⟨sretSm, sliceSm, dqSm, bsSm, paSm, saSm, hle, hs⟩ =>
        ⟨_, hs, {}, hstk.2.2.2.2.2.2.1, hsm_ok sretSm sliceSm dqSm bsSm paSm saSm hle⟩
  | 8 =>
    cases hget
    exact calleeEntryOk_abi_sret (symId := 8) (symName := identityKeyTryFromSym) rfl hnv
      fun _ ⟨sretPtr, slicePtr, dq, bs, hs⟩ =>
        ⟨_, hs, {}, hstk.2.2.2.2.2.1, identity_key_try_from_sym_ok m.Block sretPtr slicePtr dq bs hpl hcore hlog hlog_align hlog_bnd⟩
  | 9 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 9) (calleeId := dropGlueSpeAtom.id) (by decide) hnv
      fun _ ⟨selfPtr, tag, payload40, hs⟩ =>
        ⟨_, hs, {}, hstk.2.2.1, drop_glue_spe_copy_le27_atom_ok selfPtr tag payload40 halloc⟩
  | 10 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 10) (calleeId := dropGlueDecodeErrorAtom.id) (by decide) hnv
      fun _ ⟨boxPtr, maxStackCap, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hstk.2.1, drop_glue_decode_error_box_atom_ok m boxPtr maxStackCap pa sa hpl halloc hrt hm⟩
  | 14 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 14) (calleeId := boxSliceTryCloneAtom.id) (by decide) hnv
      fun _ ⟨slicePtr, dq, bs, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hstk.2.2.2.2.2.2.2, box_slice_try_clone_ratchet_ok m slicePtr dq bs pa sa hpl hratchet hrt hm⟩
  | 15 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 15) (calleeId := vecIntoBoxedSliceAtom.id) (by decide) hnv
      fun _ ⟨selfPtr, bs, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hstk.2.2.2.1, vec_into_boxed_slice_budget_atom_ok m selfPtr bs pa sa hpl halloc hrt hm hshrink⟩
  | 0 | 4 | 7 | 11 | 12 | 13 | 16
  | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 =>
    cases hget; exact calleeEntryOk_data

/-! ## 3. Shared Environment & Linear Cleanup Ladders (`B137`, `B113`, `B155`, `B152`, `B129`, `B84`) -/

private structure PksmPostEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) where
  spF : BitVec 64
  sretPtr : BitVec 64
  slicePtr : BitVec 64
  dqSlice : Dfrac
  vb : BitVec 8
  protoBs : List (BitVec 8)
  smStack : Nat
  smPhys : Nat
  smSlots : Nat
  paOut : Nat
  saOut : Nat
  PostRest : SepProp
  PostBody : SepProp
  hsp608 : spF.toNat + 608 ≤ 2 ^ 64
  hspF_al : spF.toNat % 16 = 0
  hsret : sretPtr.toNat + 248 ≤ 2 ^ 64
  hbs32 : (vb :: protoBs).length < 2 ^ 32
  hslice_bd : slicePtr.toNat + (vb :: protoBs).length ≤ 2 ^ 64
  hlo : ¬ (vb.zeroExtend 32 < 48#32)
  hhi : ¬ (79#32 < vb.zeroExtend 32)
  hPostOut : ∀ pa sa, paOut ≤ pa → saOut ≤ sa →
    PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse (vb :: protoBs)) ∗
      (ptsTo slicePtr dqSlice (vb :: protoBs) ∗ PostRest) ∗ m.Heap pa sa ⊢ PostBody

private abbrev PksmPostEnv.callees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (e : PksmPostEnv ctx m) : CalleeEnv :=
  pksmPostCallees m (e.vb :: e.protoBs).length e.smPhys e.smSlots e.smStack

private abbrev PksmPostEnv.ab {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (e : PksmPostEnv ctx m) :
    VDec.IR.AllocaId → BitVec 64 := fun _ => e.spF + 12#64

private abbrev PksmPostEnv.irPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (e : PksmPostEnv ctx m) :
    List Val → SepProp := fun _ => ptsToUninit (e.spF + 12#64) 484 ∗ e.PostBody

private abbrev PksmPostEnv.irTailPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (e : PksmPostEnv ctx m) :
    List Val → SepProp := fun _ => e.PostBody

private abbrev PksmPostEnv.exitHook {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (_e : PksmPostEnv ctx m) :
    VDec.IR.BlockId → List Val → SepProp → Prop := fun _ _ _ => False

private theorem pksm_sym30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (e : PksmPostEnv ctx m) :
    e.callees.symAddr 30 = pl.atomAddr cst16_off560AtomId := by
  change pl.atomAddr _ + 0#64 = _; exact BitVec.add_zero _

private theorem pksm_sym31 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (e : PksmPostEnv ctx m) :
    e.callees.symAddr 31 = pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_573AtomId := by
  change pl.atomAddr _ + 0#64 = _; exact BitVec.add_zero _

private theorem pksm_sym32 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (e : PksmPostEnv ctx m) :
    e.callees.symAddr 32 = pl.atomAddr cst16_off570AtomId := by
  change pl.atomAddr _ + 0#64 = _; exact BitVec.add_zero _

private theorem pksm_sym33 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (e : PksmPostEnv ctx m) :
    e.callees.symAddr 33 = pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_572AtomId := by
  change pl.atomAddr _ + 0#64 = _; exact BitVec.add_zero _

private theorem pksm_b96_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmPostEnv ctx m) :
    IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 96 []
      (ptsToUninit (e.spF + 12#64) 484 ∗ e.PostBody) := by
  ir_enter; exact Entails.rfl

private theorem pksm_b137_dealloc_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Out : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmPostEnv ctx m) {ptr : BitVec 64} {allocCap : Nat}
    (hnz : ptr ≠ 0#64) (hOut : Out ∗ m.Heap e.paOut e.saOut ⊢ e.PostBody) :
    IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 137
      [.i64 ptr, .i64 (BitVec.ofNat 64 allocCap)]
      (ptsToUninit (e.spF + 12#64) 484 ∗ ptsToUninit ptr allocCap ∗ m.Block ptr allocCap ∗
        m.Heap e.paOut e.saOut ∗ Out) := by
  ir_enter
  ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr allocCap e.paOut e.saOut m.freeStackNeed))
  · ir_steps
    exact IRReachesExit.conseq (by sep_rw [hOut]; sep_perm) (pksm_b96_ret e)
  · exact ⟨ptr, allocCap, e.paOut, e.saOut, rfl⟩

private theorem pksm_b113_cleanup1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Out : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmPostEnv ctx m) {capW ptrW : BitVec 64}
    (hOut : Out ∗ m.Heap e.paOut e.saOut ⊢ e.PostBody) :
    IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 113
      [.i64 capW, .i64 ptrW]
      (ptsToUninit (e.spF + 12#64) 484 ∗ CleanupVecOwn m.Block capW ptrW ∗
        m.Heap e.paOut e.saOut ∗ Out) := by
  dsimp only [CleanupVecOwn]; ir_exists allocCap; ir_pure_left hor; ir_enter
  rcases hor with ⟨rfl, h0⟩ | ⟨h1, h63, rfl, hnz, _⟩
  · simp only [↓reduceIte]; ir_branch hb
    · exact IRReachesExit.conseq (by sep_rw [hOut]; sep_perm) (pksm_b96_ret e)
    · exfalso; rw [sub1_cmn3_hi_flag_zero_or_niche h0] at hb; cases hb
  · simp only [show allocCap ≠ 0 by omega, ↓reduceIte]; ir_branch hb
    · exfalso; rw [sub1_cmn3_hi_flag_pos h1 h63] at hb; cases hb
    · ir_enter
      exact IRReachesExit.conseq (by sep_perm) (pksm_b137_dealloc_ret e hnz hOut)

set_option hygiene false in
local macro "pksm_cleanup_free_next" capW:term "," ptrW:term "," zLm:term "," pLm:term "," cont:term : tactic =>
  `(tactic| (
    ir_sep_apply (unfold_cleanup m.Block $capW $ptrW); ir_exists cTmp; ir_pure_left hor; ir_enter
    rcases hor with ⟨rfl, h0⟩ | ⟨h1, h63, rfl, hnz, _⟩
    · simp only [↓reduceIte]; try ir_steps; ir_branch hb
      · exact IRReachesExit.conseq (by sep_perm) $cont
      · exfalso; rw [$zLm h0] at hb; cases hb
    · simp only [show cTmp ≠ 0 by omega, ↓reduceIte]; try ir_steps; ir_branch hb
      · exfalso; rw [$pLm h1 h63] at hb; cases hb
      · ir_enter
        ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block $ptrW cTmp e.paOut e.saOut m.freeStackNeed))
        · ir_steps; exact IRReachesExit.conseq (by sep_perm) $cont
        · exact ⟨$ptrW, cTmp, e.paOut, e.saOut, rfl⟩))

set_option hygiene false in
local macro "pksm_cleanup_free_pre" capW:term "," ptrW:term "," zLm:term "," pLm:term "," pre:tactic "," cont:term : tactic =>
  `(tactic| (
    ir_sep_apply (unfold_cleanup m.Block $capW $ptrW); ir_exists cTmp; ir_pure_left hor; ir_enter
    rcases hor with ⟨rfl, h0⟩ | ⟨h1, h63, rfl, hnz, _⟩
    · simp only [↓reduceIte]; try ir_steps; ir_branch hb
      · $pre; exact IRReachesExit.conseq (by sep_perm) $cont
      · exfalso; rw [$zLm h0] at hb; cases hb
    · simp only [show cTmp ≠ 0 by omega, ↓reduceIte]; try ir_steps; ir_branch hb
      · exfalso; rw [$pLm h1 h63] at hb; cases hb
      · ir_enter
        ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block $ptrW cTmp e.paOut e.saOut m.freeStackNeed))
        · ir_steps; $pre; exact IRReachesExit.conseq (by sep_perm) $cont
        · exact ⟨$ptrW, cTmp, e.paOut, e.saOut, rfl⟩))

set_option hygiene false in
local macro "pksm_some_cleanup_free_next" capW:term "," ptrW:term "," cont:term : tactic =>
  `(tactic| (
    ir_sep_apply (unfold_someCleanup m.Block $capW $ptrW); ir_exists cTmp; ir_pure_left hor; ir_enter
    rcases hor with ⟨rfl, rfl⟩ | ⟨h1, h63, rfl, hnz, _⟩
    · simp only [↓reduceIte]; try ir_steps; ir_branch hb
      · exact IRReachesExit.conseq (by sep_perm) $cont
      · exfalso; revert hb; decide
    · simp only [show cTmp ≠ 0 by omega, ↓reduceIte]; try ir_steps; ir_branch hb
      · exfalso; rw [bv64_ne_zero_of_pos h1 h63] at hb; cases hb
      · ir_enter; try ir_steps
        ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block $ptrW cTmp e.paOut e.saOut m.freeStackNeed))
        · ir_steps; exact IRReachesExit.conseq (by sep_perm) $cont
        · exact ⟨$ptrW, cTmp, e.paOut, e.saOut, rfl⟩))

set_option hygiene false in
local macro "pksm_some_cleanup_free_pre" capW:term "," ptrW:term "," pre:tactic "," cont:term : tactic =>
  `(tactic| (
    ir_sep_apply (unfold_someCleanup m.Block $capW $ptrW); ir_exists cTmp; ir_pure_left hor; ir_enter
    rcases hor with ⟨rfl, rfl⟩ | ⟨h1, h63, rfl, hnz, _⟩
    · simp only [↓reduceIte]; try ir_steps; ir_branch hb
      · $pre; exact IRReachesExit.conseq (by sep_perm) $cont
      · exfalso; revert hb; decide
    · simp only [show cTmp ≠ 0 by omega, ↓reduceIte]; try ir_steps; ir_branch hb
      · exfalso; rw [bv64_ne_zero_of_pos h1 h63] at hb; cases hb
      · ir_enter; try ir_steps
        ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block $ptrW cTmp e.paOut e.saOut m.freeStackNeed))
        · ir_steps; $pre; exact IRReachesExit.conseq (by sep_perm) $cont
        · exact ⟨$ptrW, cTmp, e.paOut, e.saOut, rfl⟩))

private theorem pksm_b157_cleanup2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Out : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmPostEnv ctx m) {capIk ptrIk capBk ptrBk : BitVec 64}
    (hOut : Out ∗ m.Heap e.paOut e.saOut ⊢ e.PostBody) :
    IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 157
      [.i64 capIk, .i64 capBk, .i64 ptrIk]
      (ptsToUninit (e.spF + 12#64) 68 ∗ ptsToU64 (e.spF + 0x50#64) .full ptrBk ∗
        ptsToUninit (e.spF + 0x58#64) 408 ∗
        SomeCleanupVecOwn m.Block capIk ptrIk ∗ SomeCleanupVecOwn m.Block capBk ptrBk ∗
        m.Heap e.paOut e.saOut ∗ Out) := by
  have h159 : ∀ (cBk : BitVec 64),
      IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 159 [.i64 cBk]
        (ptsToUninit (e.spF + 12#64) 68 ∗ ptsToU64 (e.spF + 0x50#64) .full ptrBk ∗
          ptsToUninit (e.spF + 0x58#64) 408 ∗
          SomeCleanupVecOwn m.Block cBk ptrBk ∗ m.Heap e.paOut e.saOut ∗ Out) := by
    intro cBk; ir_sep_apply (unfold_someCleanup m.Block cBk ptrBk); ir_exists capB; ir_pure_left hor; ir_enter
    rcases hor with ⟨rfl, rfl⟩ | ⟨h1, h63, rfl, hnz, _⟩
    · simp only [↓reduceIte]; ir_branch hb
      · ir_sep_apply (reclaim_frame_50 e.spF ptrBk)
        exact IRReachesExit.conseq (by sep_rw [hOut]; sep_perm) (pksm_b96_ret e)
      · exfalso; revert hb; decide
    · simp only [show capB ≠ 0 by omega, ↓reduceIte]; ir_branch hb
      · exfalso; rw [bv64_ne_zero_of_pos h1 h63] at hb; cases hb
      · ir_enter; ir_steps
        ir_sep_apply (reclaim_frame_50 e.spF ptrBk)
        exact IRReachesExit.conseq (by sep_perm) (pksm_b137_dealloc_ret e hnz hOut)
  pksm_some_cleanup_free_next capIk, ptrIk, (h159 capBk)

private theorem pksm_b156_dealloc_msg {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Out : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmPostEnv ctx m) {capMsg : Nat} {ptrMsg capIk ptrIk capBk ptrBk : BitVec 64}
    (hnz : ptrMsg ≠ 0#64) (hOut : Out ∗ m.Heap e.paOut e.saOut ⊢ e.PostBody) :
    IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 156
      [.i64 (BitVec.ofNat 64 capMsg), .i64 capIk, .i64 capBk, .i64 ptrIk]
      (ptsToUninit (e.spF + 12#64) 68 ∗ ptsToU64 (e.spF + 0x50#64) .full ptrBk ∗
        ptsToU64 (e.spF + 0x58#64) .full ptrMsg ∗ ptsToUninit (e.spF + 0x60#64) 400 ∗
        ptsToUninit ptrMsg capMsg ∗ m.Block ptrMsg capMsg ∗
        SomeCleanupVecOwn m.Block capIk ptrIk ∗ SomeCleanupVecOwn m.Block capBk ptrBk ∗
        m.Heap e.paOut e.saOut ∗ Out) := by
  ir_enter; ir_steps
  ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptrMsg capMsg e.paOut e.saOut m.freeStackNeed))
  · ir_steps; ir_sep_apply (reclaim_frame_58 e.spF ptrMsg)
    exact IRReachesExit.conseq (by sep_perm) (pksm_b157_cleanup2 (ptrBk := ptrBk) e hOut)
  · exact ⟨ptrMsg, capMsg, e.paOut, e.saOut, rfl⟩

private theorem pksm_b155_cleanup3 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Out : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmPostEnv ctx m) {capMsg ptrMsg capIk ptrIk capBk ptrBk : BitVec 64}
    (hOut : Out ∗ m.Heap e.paOut e.saOut ⊢ e.PostBody) :
    IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 155
      [.i64 capMsg, .i64 capIk, .i64 capBk, .i64 ptrIk]
      (ptsToUninit (e.spF + 12#64) 68 ∗ ptsToU64 (e.spF + 0x50#64) .full ptrBk ∗
        ptsToU64 (e.spF + 0x58#64) .full ptrMsg ∗ ptsToUninit (e.spF + 0x60#64) 400 ∗
        SomeCleanupVecOwn m.Block capMsg ptrMsg ∗ SomeCleanupVecOwn m.Block capIk ptrIk ∗
        SomeCleanupVecOwn m.Block capBk ptrBk ∗ m.Heap e.paOut e.saOut ∗ Out) := by
  ir_sep_apply (unfold_someCleanup m.Block capMsg ptrMsg); ir_exists capM; ir_pure_left hor; ir_enter
  rcases hor with ⟨rfl, rfl⟩ | ⟨h1, h63, rfl, hnz, _⟩
  · simp only [↓reduceIte]; ir_branch hb
    · ir_sep_apply (reclaim_frame_58 e.spF ptrMsg)
      exact IRReachesExit.conseq (by sep_perm) (pksm_b157_cleanup2 (ptrBk := ptrBk) e hOut)
    · exfalso; revert hb; decide
  · simp only [show capM ≠ 0 by omega, ↓reduceIte]; ir_branch hb
    · exfalso; rw [bv64_ne_zero_of_pos h1 h63] at hb; cases hb
    · exact IRReachesExit.conseq (by sep_perm) (pksm_b156_dealloc_msg (ptrBk := ptrBk) e hnz hOut)

private theorem pksm_b154_dealloc_to_155 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Out : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmPostEnv ctx m) {ptr : BitVec 64} {allocCap : Nat}
    {capMsg ptrMsg capIk ptrIk capBk ptrBk : BitVec 64}
    (hnz : ptr ≠ 0#64) (hOut : Out ∗ m.Heap e.paOut e.saOut ⊢ e.PostBody) :
    IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 154
      [.i64 ptr, .i64 (BitVec.ofNat 64 allocCap), .i64 capMsg, .i64 capIk, .i64 capBk, .i64 ptrIk]
      (ptsToUninit (e.spF + 12#64) 68 ∗ ptsToU64 (e.spF + 0x50#64) .full ptrBk ∗
        ptsToU64 (e.spF + 0x58#64) .full ptrMsg ∗ ptsToUninit (e.spF + 0x60#64) 400 ∗
        ptsToUninit ptr allocCap ∗ m.Block ptr allocCap ∗
        SomeCleanupVecOwn m.Block capMsg ptrMsg ∗ SomeCleanupVecOwn m.Block capIk ptrIk ∗
        SomeCleanupVecOwn m.Block capBk ptrBk ∗ m.Heap e.paOut e.saOut ∗ Out) := by
  ir_enter
  ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr allocCap e.paOut e.saOut m.freeStackNeed))
  · ir_steps; exact IRReachesExit.conseq (by sep_perm) (pksm_b155_cleanup3 (ptrMsg := ptrMsg) (ptrBk := ptrBk) e hOut)
  · exact ⟨ptr, allocCap, e.paOut, e.saOut, rfl⟩

private theorem pksm_b152_cleanup_kyber {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Out : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmPostEnv ctx m) {kp : KyberPayload}
    {kybPtr kybLen capMsg ptrMsg capIk ptrIk capBk ptrBk : BitVec 64}
    (hOut : Out ∗ m.Heap e.paOut e.saOut ⊢ e.PostBody) :
    IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 152
      [.i64 kybLen, .i64 capMsg, .i64 kybPtr, .i64 capIk, .i64 capBk, .i64 ptrIk]
      (ptsToUninit (e.spF + 12#64) 68 ∗ ptsToU64 (e.spF + 0x50#64) .full ptrBk ∗
        ptsToU64 (e.spF + 0x58#64) .full ptrMsg ∗ ptsToUninit (e.spF + 0x60#64) 400 ∗
        BoxSliceRetOwn m.Block kybPtr kybLen kp.ciphertext ∗
        SomeCleanupVecOwn m.Block capMsg ptrMsg ∗ SomeCleanupVecOwn m.Block capIk ptrIk ∗
        SomeCleanupVecOwn m.Block capBk ptrBk ∗ m.Heap e.paOut e.saOut ∗ Out) := by
  dsimp only [BoxSliceRetOwn]; ir_pure_left ⟨h63, hnz, _, hlen⟩; ir_enter
  by_cases hz : kp.ciphertext.length = 0
  · simp only [hz, ↓reduceIte] at hlen ⊢; subst hlen
    ir_branch hb
    · exact IRReachesExit.conseq (by sep_perm) (pksm_b155_cleanup3 (ptrMsg := ptrMsg) (ptrBk := ptrBk) e hOut)
    · exfalso; revert hb; decide
  · simp only [hz, ↓reduceIte]; subst hlen
    ir_branch hb
    · exfalso; rw [bv64_ne_zero_of_pos (by omega) h63] at hb; cases hb
    · ir_enter
      ir_sep_apply (forget_ptsTo kybPtr kp.ciphertext kp.ciphertext.length rfl)
      exact IRReachesExit.conseq (by sep_perm) (pksm_b154_dealloc_to_155 (ptrMsg := ptrMsg) (ptrBk := ptrBk) e hnz hOut)

private theorem pksm_b131_cleanup3 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Out : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmPostEnv ctx m) {capIk ptrIk capBk ptrBk capKct ptrKct : BitVec 64}
    (hOut : Out ∗ m.Heap e.paOut e.saOut ⊢ e.PostBody) :
    IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 131
      [.i64 capIk, .i64 capBk, .i64 ptrIk, .i64 capKct, .i64 ptrKct]
      (ptsToUninit (e.spF + 12#64) 68 ∗ ptsToU64 (e.spF + 0x50#64) .full ptrBk ∗
        ptsToUninit (e.spF + 0x58#64) 408 ∗
        SomeCleanupVecOwn m.Block capIk ptrIk ∗ SomeCleanupVecOwn m.Block capBk ptrBk ∗
        CleanupVecOwn m.Block capKct ptrKct ∗ m.Heap e.paOut e.saOut ∗ Out) := by
  have h135 : IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 135
      [.i64 capKct, .i64 ptrKct]
      (ptsToUninit (e.spF + 12#64) 484 ∗ CleanupVecOwn m.Block capKct ptrKct ∗ m.Heap e.paOut e.saOut ∗ Out) := by
    dsimp only [CleanupVecOwn]; ir_exists capK; ir_pure_left hor; ir_enter
    rcases hor with ⟨rfl, h0⟩ | ⟨h1, h63, rfl, hnz, _⟩
    · simp only [↓reduceIte]; ir_branch hb
      · exact IRReachesExit.conseq (by sep_rw [hOut]; sep_perm) (pksm_b96_ret e)
      · exfalso; rw [sub1_cmn3_hi_flag_zero_or_niche h0] at hb; cases hb
    · simp only [show capK ≠ 0 by omega, ↓reduceIte]; ir_branch hb
      · exfalso; rw [sub1_cmn3_hi_flag_pos h1 h63] at hb; cases hb
      · ir_enter
        exact IRReachesExit.conseq (by sep_perm) (pksm_b137_dealloc_ret e hnz hOut)
  have h133 : IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 133
      [.i64 capBk, .i64 capKct, .i64 ptrKct]
      (ptsToUninit (e.spF + 12#64) 68 ∗ ptsToU64 (e.spF + 0x50#64) .full ptrBk ∗
        ptsToUninit (e.spF + 0x58#64) 408 ∗
        SomeCleanupVecOwn m.Block capBk ptrBk ∗ CleanupVecOwn m.Block capKct ptrKct ∗
        m.Heap e.paOut e.saOut ∗ Out) := by
    pksm_some_cleanup_free_pre capBk, ptrBk, ir_sep_apply (reclaim_frame_50 e.spF ptrBk), h135
  pksm_some_cleanup_free_next capIk, ptrIk, h133

private theorem pksm_b129_cleanup4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Out : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmPostEnv ctx m) {capMsg ptrMsg capIk ptrIk capBk ptrBk capKct ptrKct : BitVec 64}
    (hOut : Out ∗ m.Heap e.paOut e.saOut ⊢ e.PostBody) :
    IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 129
      [.i64 capMsg, .i64 capIk, .i64 ptrMsg, .i64 capBk, .i64 ptrIk, .i64 capKct, .i64 ptrKct]
      (ptsToUninit (e.spF + 12#64) 68 ∗ ptsToU64 (e.spF + 0x50#64) .full ptrBk ∗
        ptsToUninit (e.spF + 0x58#64) 408 ∗
        SomeCleanupVecOwn m.Block capMsg ptrMsg ∗ SomeCleanupVecOwn m.Block capIk ptrIk ∗
        SomeCleanupVecOwn m.Block capBk ptrBk ∗ CleanupVecOwn m.Block capKct ptrKct ∗
        m.Heap e.paOut e.saOut ∗ Out) := by
  pksm_some_cleanup_free_next capMsg, ptrMsg, (pksm_b131_cleanup3 (ptrBk := ptrBk) e hOut)

private theorem pksm_b84_decode_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmPostEnv ctx m) {capKct ptrKct capBk ptrBk capIk ptrIk capMsg ptrMsg errPtr : BitVec 64}
    (_herrNz : errPtr ≠ 0#64) (hdec : decodeProto e.protoBs = none) :
    IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 84
      [.i64 ptrMsg, .i64 capKct, .i64 capBk, .i64 ptrKct, .i64 ptrBk, .i64 capIk,
       .i64 capMsg, .i64 ptrIk, .i64 errPtr, .i64 e.sretPtr]
      (Pksm3bRO pl ∗ ptsToUninit (e.spF + 12#64) 484 ∗ ptsToUninit e.sretPtr 248 ∗
        ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗ e.PostRest ∗
        CleanupVecOwn m.Block capKct ptrKct ∗ CleanupVecOwn m.Block capBk ptrBk ∗
        CleanupVecOwn m.Block capIk ptrIk ∗ CleanupVecOwn m.Block capMsg ptrMsg ∗
        ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗ m.Heap e.paOut e.saOut) := by
  have hlo' : ¬ (e.vb >>> 4 < preKyberVersion) := fun h => e.hlo ((vb_lt_48_iff e.vb).mpr h)
  have hhi' : ¬ (currentVersion < e.vb >>> 4) := fun h => e.hhi ((vb_gt_79_iff e.vb).mpr h)
  have hp_none : pksmParse (e.vb :: e.protoBs) = none := by unfold pksmParse; simp [hlo', hhi', hdec]
  have h94 : IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 94
      [.i64 errPtr, .i64 e.sretPtr]
      (Pksm3bRO pl ∗ ptsToUninit (e.spF + 12#64) 484 ∗ ptsToUninit e.sretPtr 248 ∗
        ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗ e.PostRest ∗
        ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗ m.Heap e.paOut e.saOut) := by
    ir_enter
    ir_call (abiCallSpec 1 0 (dropGlueDecodeErrorBoxSpec m.Heap m.Block errPtr 4 e.paOut e.saOut m.freeStackNeed))
    · ir_sep_apply (uninit_split e.sretPtr 16 232 (by decide))
      ir_materialize_uninit (e.sretPtr + 16#64), tail232, ht232
      dsimp only [Pksm3bRO]
      rw [← pksm_sym30 e, ← pksm_sym31 e, ← pksm_sym32 e, ← pksm_sym33 e]
      ir_steps; ir_enter; ir_steps
      ir_sep_apply (pack_cst16_560_sret (block := m.Block) e.hsret ht232)
      ir_sep_apply (show PreKeySignalMessageOptOwn m.Block e.sretPtr none ∗
          (ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗ e.PostRest) ∗ m.Heap e.paOut e.saOut ⊢ e.PostBody by
        rw [← hp_none]; exact e.hPostOut e.paOut e.saOut (Nat.le_refl _) (Nat.le_refl _))
      ir_sep_apply (drop_ro4 (e.callees.symAddr 30) (e.callees.symAddr 31) (e.callees.symAddr 32) (e.callees.symAddr 33))
      exact IRReachesExit.conseq (by sep_perm) (pksm_b96_ret e)
    · exact ⟨errPtr, 4, e.paOut, e.saOut, rfl⟩
  have h90 : IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 90
      [.i64 capMsg, .i64 errPtr, .i64 ptrMsg, .i64 e.sretPtr]
      (Pksm3bRO pl ∗ ptsToUninit (e.spF + 12#64) 484 ∗ ptsToUninit e.sretPtr 248 ∗
        ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗ e.PostRest ∗
        CleanupVecOwn m.Block capMsg ptrMsg ∗ ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗ m.Heap e.paOut e.saOut) := by
    pksm_cleanup_free_next capMsg, ptrMsg, sub1_lt_of_zero_or_niche, sub1_lt_of_pos, h94
  have h88 : IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 88
      [.i64 capIk, .i64 capMsg, .i64 ptrIk, .i64 errPtr, .i64 ptrMsg, .i64 e.sretPtr]
      (Pksm3bRO pl ∗ ptsToUninit (e.spF + 12#64) 484 ∗ ptsToUninit e.sretPtr 248 ∗
        ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗ e.PostRest ∗
        CleanupVecOwn m.Block capIk ptrIk ∗ CleanupVecOwn m.Block capMsg ptrMsg ∗
        ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗ m.Heap e.paOut e.saOut) := by
    pksm_cleanup_free_next capIk, ptrIk, sub1_lt_of_zero_or_niche, sub1_lt_of_pos, h90
  have h86 : IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 86
      [.i64 capBk, .i64 capIk, .i64 ptrBk, .i64 capMsg, .i64 ptrIk, .i64 errPtr, .i64 ptrMsg, .i64 e.sretPtr]
      (Pksm3bRO pl ∗ ptsToUninit (e.spF + 12#64) 484 ∗ ptsToUninit e.sretPtr 248 ∗
        ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗ e.PostRest ∗
        CleanupVecOwn m.Block capBk ptrBk ∗ CleanupVecOwn m.Block capIk ptrIk ∗ CleanupVecOwn m.Block capMsg ptrMsg ∗
        ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗ m.Heap e.paOut e.saOut) := by
    pksm_cleanup_free_next capBk, ptrBk, sub1_lt_of_zero_or_niche, sub1_lt_of_pos, h88
  pksm_cleanup_free_next capKct, ptrKct, sub1_lt_of_zero_or_niche, sub1_lt_of_pos, h86

/-! ## 4. Post-Decode Error Epilogues (`B105`, `B109`, `B123`, `B149`, `B102`) -/

private theorem pksm_b105_missing_bk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmPostEnv ctx m) {capKct ptrKct capIk ptrIk capMsg ptrMsg : BitVec 64}
    (hp_none : pksmParse (e.vb :: e.protoBs) = none) :
    IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 105
      [.i64 capKct, .i64 e.sretPtr, .i64 capIk, .i64 ptrMsg, .i64 ptrKct, .i64 capMsg, .i64 ptrIk]
      (Pksm3bRO pl ∗ ptsToUninit (e.spF + 12#64) 484 ∗ ptsToUninit e.sretPtr 248 ∗
        ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗ e.PostRest ∗
        CleanupVecOwn m.Block capKct ptrKct ∗ CleanupVecOwn m.Block capIk ptrIk ∗
        CleanupVecOwn m.Block capMsg ptrMsg ∗ m.Heap e.paOut e.saOut) := by
  have hOut : (PreKeySignalMessageOptOwn m.Block e.sretPtr none ∗ (ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗ e.PostRest)) ∗
      m.Heap e.paOut e.saOut ⊢ e.PostBody := by
    rw [← hp_none]; exact Entails.trans (by sep_perm) (e.hPostOut e.paOut e.saOut (Nat.le_refl _) (Nat.le_refl _))
  have h107 : IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 107
      [.i64 capIk, .i64 capMsg, .i64 ptrMsg, .i64 ptrIk]
      (ptsToUninit (e.spF + 12#64) 484 ∗ PreKeySignalMessageOptOwn m.Block e.sretPtr none ∗
        ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗ e.PostRest ∗
        CleanupVecOwn m.Block capIk ptrIk ∗ CleanupVecOwn m.Block capMsg ptrMsg ∗ m.Heap e.paOut e.saOut) := by
    pksm_cleanup_free_next capIk, ptrIk, sub1_cmn3_hi_flag_zero_or_niche, sub1_cmn3_hi_flag_pos, (pksm_b113_cleanup1 e hOut)
  ir_sep_apply (uninit_split e.sretPtr 16 232 (by decide))
  ir_materialize_uninit (e.sretPtr + 16#64), tail232, ht232
  dsimp only [Pksm3bRO]
  rw [← pksm_sym30 e, ← pksm_sym31 e, ← pksm_sym32 e, ← pksm_sym33 e]
  pksm_cleanup_free_pre capKct, ptrKct, sub1_cmn3_hi_flag_zero_or_niche, sub1_cmn3_hi_flag_pos,
    (ir_sep_apply (pack_cst16_560_sret (block := m.Block) e.hsret ht232);
     ir_sep_apply (drop_ro4 (e.callees.symAddr 30) (e.callees.symAddr 31) (e.callees.symAddr 32) (e.callees.symAddr 33))),
    h107

private theorem pksm_b109_missing_ik {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmPostEnv ctx m) {capBk ptrBk capKct ptrKct capMsg ptrMsg : BitVec 64}
    (hp_none : pksmParse (e.vb :: e.protoBs) = none) :
    IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 109
      [.i64 e.sretPtr, .i64 capBk, .i64 capKct, .i64 capMsg, .i64 ptrKct]
      (Pksm3bRO pl ∗ ptsToUninit (e.spF + 12#64) 68 ∗ ptsToU64 (e.spF + 0x50#64) .full ptrBk ∗
        ptsToU64 (e.spF + 0x58#64) .full ptrMsg ∗ ptsToUninit (e.spF + 0x60#64) 400 ∗
        ptsToUninit e.sretPtr 248 ∗ ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗ e.PostRest ∗
        SomeCleanupVecOwn m.Block capBk ptrBk ∗ CleanupVecOwn m.Block capKct ptrKct ∗
        CleanupVecOwn m.Block capMsg ptrMsg ∗ m.Heap e.paOut e.saOut) := by
  have hOut : (PreKeySignalMessageOptOwn m.Block e.sretPtr none ∗ (ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗ e.PostRest)) ∗
      m.Heap e.paOut e.saOut ⊢ e.PostBody := by
    rw [← hp_none]; exact Entails.trans (by sep_perm) (e.hPostOut e.paOut e.saOut (Nat.le_refl _) (Nat.le_refl _))
  have h111 : IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 111
      [.i64 capKct, .i64 capMsg, .i64 ptrKct]
      (ptsToUninit (e.spF + 12#64) 68 ∗ ptsToU64 (e.spF + 0x50#64) .full ptrBk ∗
        ptsToU64 (e.spF + 0x58#64) .full ptrMsg ∗ ptsToUninit (e.spF + 0x60#64) 400 ∗
        PreKeySignalMessageOptOwn m.Block e.sretPtr none ∗ ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗ e.PostRest ∗
        CleanupVecOwn m.Block capKct ptrKct ∗ CleanupVecOwn m.Block capMsg ptrMsg ∗ m.Heap e.paOut e.saOut) := by
    pksm_cleanup_free_pre capKct, ptrKct, sub1_cmn3_hi_flag_zero_or_niche, sub1_cmn3_hi_flag_pos,
      ir_sep_apply (reclaim_frame_50_58 e.spF ptrBk ptrMsg), (pksm_b113_cleanup1 e hOut)
  ir_sep_apply (uninit_split e.sretPtr 16 232 (by decide))
  ir_materialize_uninit (e.sretPtr + 16#64), tail232, ht232
  dsimp only [Pksm3bRO]
  rw [← pksm_sym30 e, ← pksm_sym31 e, ← pksm_sym32 e, ← pksm_sym33 e]
  pksm_some_cleanup_free_pre capBk, ptrBk,
    (ir_sep_apply (pack_cst16_560_sret (block := m.Block) e.hsret ht232);
     ir_sep_apply (drop_ro4 (e.callees.symAddr 30) (e.callees.symAddr 31) (e.callees.symAddr 32) (e.callees.symAddr 33))),
    h111

private theorem pksm_b123_err68 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmPostEnv ctx m) {capKct ptrKct capMsg ptrMsg capIk ptrIk capBk ptrBk : BitVec 64}
    {pa sa : Nat} (hpa : mallocPhysCost 68 + e.paOut ≤ pa) (hsa : mallocSlotsCost 68 + e.saOut ≤ sa)
    (hp_none : pksmParse (e.vb :: e.protoBs) = none) :
    IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 123
      [.i64 e.sretPtr, .i64 capKct, .i64 capMsg, .i64 ptrKct, .i64 capIk, .i64 capBk, .i64 ptrIk]
      (Pksm3bRO pl ∗ ptsToUninit (e.spF + 12#64) 68 ∗ ptsToU64 (e.spF + 0x50#64) .full ptrBk ∗
        ptsToU64 (e.spF + 0x58#64) .full ptrMsg ∗ ptsToUninit (e.spF + 0x60#64) 400 ∗
        ptsToUninit e.sretPtr 248 ∗ ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗ e.PostRest ∗
        CleanupVecOwn m.Block capKct ptrKct ∗ SomeCleanupVecOwn m.Block capMsg ptrMsg ∗
        SomeCleanupVecOwn m.Block capIk ptrIk ∗ SomeCleanupVecOwn m.Block capBk ptrBk ∗ m.Heap pa sa) := by
  have hOut : (PreKeySignalMessageOptOwn m.Block e.sretPtr none ∗ (ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗ e.PostRest)) ∗
      m.Heap e.paOut e.saOut ⊢ e.PostBody := by
    rw [← hp_none]; exact Entails.trans (by sep_perm) (e.hPostOut e.paOut e.saOut (Nat.le_refl _) (Nat.le_refl _))
  ir_enter
  ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
  · ir_steps
    ir_call (abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    · ir_pure_left ⟨hbufNe, _, _, hbufBnd⟩
      ir_steps; ir_branch hoom
      · exfalso; rw [beq_iff_eq] at hoom; exact hbufNe hoom
      · ir_enter
        ir_sep_apply (m.Heap_mono (by omega : e.paOut ≤ pa - mallocPhysCost 68) (by omega : e.saOut ≤ sa - mallocSlotsCost 68))
        ir_sep_apply (show ptsToUninit r0 68 ⊢ ptsToUninit r0 32 ∗ ptsToUninit (r0 + 32#64) 32 ∗ ptsToUninit (r0 + 64#64) 4 by
          rw [ptsToUninit_add (addr := r0) (m := 32) (n := 36) (by decide),
              ptsToUninit_add (addr := r0 + 32#64) (m := 32) (n := 4) (by decide),
              show (r0 + 32#64) + 32#64 = r0 + 64#64 by bv_omega]; exact Entails.rfl)
        ir_sep_apply (split_sret_248_err e.sretPtr)
        ir_materialize_uninit (e.sretPtr + 41#64), tail15, ht15
        ir_materialize_uninit (e.sretPtr + 56#64), tail192, ht192
        have h573_len : lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.bytes.length = 68 := rfl
        dsimp only [Pksm3bRO]
        rw [← pksm_sym30 e, ← pksm_sym31 e, ← pksm_sym32 e, ← pksm_sym33 e]
        ir_sep_apply (unfold_cleanup m.Block capKct ptrKct); ir_exists cK; ir_pure_left hor
        let raw573 := lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.bytes
        let c0 := List.take 32 raw573
        let c1 := List.take 32 (List.drop 32 raw573)
        let c2w : BitVec 32 := (0x6573#32 &&& 0xffff#32) ||| 0x746e0000#32
        have hjoin68 : (ptsTo r0 .full c0 ∗ ptsTo (r0 + 32#64) .full c1 ∗ ptsToU32 (r0 + 64#64) .full c2w) ⊢
            ptsTo r0 .full (c0 ++ c1 ++ leBytes32 c2w) := by
          dsimp only [ptsToU32]
          have j1 := (ptsTo_append (addr := r0) (dq := .full) (bs1 := c0) (bs2 := c1) (by decide)).symm
          have j2 := (ptsTo_append (addr := r0) (dq := .full) (bs1 := c0 ++ c1) (bs2 := leBytes32 c2w) (by decide)).symm
          change ptsTo r0 .full c0 ∗ ptsTo (r0 + 32#64) .full c1 = _ at j1
          change ptsTo r0 .full (c0 ++ c1) ∗ ptsTo (r0 + 64#64) .full (leBytes32 c2w) = _ at j2
          sep_rw [Entails.of_eq j1, Entails.of_eq j2]; exact Entails.rfl
        have hlen68 : (c0 ++ c1 ++ leBytes32 c2w).length = 68 := rfl
        have hp570 := pack_cst16_570_sret (block := m.Block) (sretPtr := e.sretPtr) (bufPtr := r0)
          (strBs := c0 ++ c1 ++ leBytes32 c2w) (tail15 := tail15) (tail192 := tail192) e.hsret
          (by rw [hlen68]; decide) (by rw [hlen68]; decide) hbufNe (by rw [hlen68]; exact hbufBnd) ht15 ht192
        rw [hlen68] at hp570
        have hpack68 : (ptsTo e.sretPtr .full (leBytes128 (word128OfBytesLE cst16_off570Atom.bytes 0)) ∗
            ptsToU64 (e.sretPtr + 16#64) .full (BitVec.zeroExtend 64 68#32) ∗
            ptsToU64 ((e.sretPtr + 16#64) + 8#64) .full r0 ∗
            ptsToU64 (e.sretPtr + 32#64) .full (BitVec.zeroExtend 64 68#32) ∗
            ptsToU8 (e.sretPtr + 40#64) .full (BitVec.truncate 8 3#32) ∗ ptsTo (e.sretPtr + 41#64) .full tail15 ∗
            ptsTo (e.sretPtr + 56#64) .full tail192 ∗
            ptsTo r0 .full c0 ∗ ptsTo (r0 + 32#64) .full c1 ∗ ptsToU32 (r0 + 64#64) .full c2w ∗
            m.Block r0 (BitVec.zeroExtend 64 68#32).toNat) ⊢ PreKeySignalMessageOptOwn m.Block e.sretPtr none := by
          rw [show (e.sretPtr + 16#64) + 8#64 = e.sretPtr + 24#64 by bv_omega,
              show BitVec.zeroExtend 64 68#32 = 68#64 from rfl, show BitVec.truncate 8 3#32 = 3#8 from rfl]
          dsimp only [ptsToU8]; sep_rw [hjoin68]; exact Entails.trans (by sep_perm) hp570
        rcases hor with ⟨rfl, h0⟩ | ⟨h1, h63, rfl, hnz, _⟩
        · simp only [↓reduceIte]; ir_steps; ir_branch hb
          · ir_sep_apply hpack68
            ir_sep_apply (drop_ro4 (e.callees.symAddr 30) (e.callees.symAddr 31) (e.callees.symAddr 32) (e.callees.symAddr 33))
            exact IRReachesExit.conseq (by sep_perm) (pksm_b155_cleanup3 (ptrMsg := ptrMsg) (ptrBk := ptrBk) e hOut)
          · exfalso; rw [sub1_cmn2_cs_zero_or_niche h0] at hb; cases hb
        · simp only [show cK ≠ 0 by omega, ↓reduceIte]; ir_steps; ir_branch hb
          · exfalso; rw [sub1_cmn2_cs_pos h1 h63] at hb; cases hb
          · ir_sep_apply hpack68
            ir_sep_apply (drop_ro4 (e.callees.symAddr 30) (e.callees.symAddr 31) (e.callees.symAddr 32) (e.callees.symAddr 33))
            ir_enter
            exact IRReachesExit.conseq (by sep_perm) (pksm_b154_dealloc_to_155 (ptrMsg := ptrMsg) (ptrBk := ptrBk) e hnz hOut)
    · exact ⟨pa, sa, rfl⟩
    · refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
      · change mallocPhysCost 68 ≤ pa; omega
      · change mallocSlotsCost 68 ≤ sa; omega
  · rfl

private theorem pksm_b149_err54 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmPostEnv ctx m) {capMsg ptrMsg capIk ptrIk capBk ptrBk : BitVec 64}
    {pa sa : Nat} (hpa : mallocPhysCost 54 + e.paOut ≤ pa) (hsa : mallocSlotsCost 54 + e.saOut ≤ sa)
    (hp_none : pksmParse (e.vb :: e.protoBs) = none) :
    IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 149
      [.i64 e.sretPtr, .i64 capMsg, .i64 capIk, .i64 capBk, .i64 ptrIk]
      (Pksm3bRO pl ∗ ptsToUninit (e.spF + 12#64) 68 ∗ ptsToU64 (e.spF + 0x50#64) .full ptrBk ∗
        ptsToU64 (e.spF + 0x58#64) .full ptrMsg ∗ ptsToUninit (e.spF + 0x60#64) 400 ∗
        ptsToUninit e.sretPtr 248 ∗ ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗ e.PostRest ∗
        SomeCleanupVecOwn m.Block capMsg ptrMsg ∗ SomeCleanupVecOwn m.Block capIk ptrIk ∗
        SomeCleanupVecOwn m.Block capBk ptrBk ∗ m.Heap pa sa) := by
  have hOut : (PreKeySignalMessageOptOwn m.Block e.sretPtr none ∗ (ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗ e.PostRest)) ∗
      m.Heap e.paOut e.saOut ⊢ e.PostBody := by
    rw [← hp_none]; exact Entails.trans (by sep_perm) (e.hPostOut e.paOut e.saOut (Nat.le_refl _) (Nat.le_refl _))
  ir_enter
  ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
  · ir_steps
    ir_call (abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    · ir_pure_left ⟨hbufNe, _, _, hbufBnd⟩
      ir_steps; ir_branch hoom
      · exfalso; rw [beq_iff_eq] at hoom; exact hbufNe hoom
      · ir_enter
        ir_sep_apply (m.Heap_mono (by omega : e.paOut ≤ pa - mallocPhysCost 54) (by omega : e.saOut ≤ sa - mallocSlotsCost 54))
        ir_sep_apply (show ptsToUninit r0 54 ⊢ ptsToUninit r0 32 ∗ ptsToUninit (r0 + 32#64) 16 ∗ ptsToUninit (r0 + 48#64) 6 by
          rw [ptsToUninit_add (addr := r0) (m := 32) (n := 22) (by decide),
              ptsToUninit_add (addr := r0 + 32#64) (m := 16) (n := 6) (by decide),
              show (r0 + 32#64) + 16#64 = r0 + 48#64 by bv_omega]; exact Entails.rfl)
        ir_sep_apply (split_sret_248_err e.sretPtr)
        ir_materialize_uninit (e.sretPtr + 41#64), tail15, ht15
        ir_materialize_uninit (e.sretPtr + 56#64), tail192, ht192
        have h572_len : lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.bytes.length = 54 := rfl
        dsimp only [Pksm3bRO]
        rw [← pksm_sym30 e, ← pksm_sym31 e, ← pksm_sym32 e, ← pksm_sym33 e]
        let raw572 := lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.bytes
        let d0 := List.take 32 raw572
        let d1 := leBytes128 (word128OfBytesLE (List.take 16 (List.drop 32 raw572)) 0)
        let d2 := leBytes64 (word64OfBytesLE (List.drop 46 raw572) 0)
        ir_steps
        have hjoin54 : (ptsTo r0 .full d0 ∗
            ptsTo (r0 + 32#64) .full (List.take 14 d1) ∗ ptsToU64 (r0 + 46#64) .full (word64OfBytesLE (List.drop 46 raw572) 0)) ⊢
            ptsTo r0 .full (d0 ++ d1.take 14 ++ d2) := by
          dsimp only [ptsToU64]
          have j1 := (ptsTo_append (addr := r0) (dq := .full) (bs1 := d0) (bs2 := d1.take 14) (by decide)).symm
          have j2 := (ptsTo_append (addr := r0) (dq := .full) (bs1 := d0 ++ d1.take 14) (bs2 := d2) (by decide)).symm
          change ptsTo r0 .full d0 ∗ ptsTo (r0 + 32#64) .full (d1.take 14) = _ at j1
          change ptsTo r0 .full (d0 ++ d1.take 14) ∗ ptsTo (r0 + 46#64) .full d2 = _ at j2
          sep_rw [Entails.of_eq j1, Entails.of_eq j2]; exact Entails.rfl
        have hlen54 : (d0 ++ d1.take 14 ++ d2).length = 54 := rfl
        have hp570 := pack_cst16_570_sret (block := m.Block) (sretPtr := e.sretPtr) (bufPtr := r0)
          (strBs := d0 ++ d1.take 14 ++ d2) (tail15 := tail15) (tail192 := tail192) e.hsret
          (by rw [hlen54]; decide) (by rw [hlen54]; decide) hbufNe (by rw [hlen54]; exact hbufBnd) ht15 ht192
        rw [hlen54] at hp570
        ir_sep_apply hjoin54
        ir_sep_apply (show (ptsTo e.sretPtr .full (leBytes128 (word128OfBytesLE cst16_off570Atom.bytes 0)) ∗
            ptsToU64 (e.sretPtr + 16#64) .full (BitVec.zeroExtend 64 54#32) ∗
            ptsToU64 ((e.sretPtr + 16#64) + 8#64) .full r0 ∗
            ptsToU64 (e.sretPtr + 32#64) .full (BitVec.zeroExtend 64 54#32) ∗
            ptsToU8 (e.sretPtr + 40#64) .full (BitVec.truncate 8 3#32) ∗ ptsTo (e.sretPtr + 41#64) .full tail15 ∗
            ptsTo (e.sretPtr + 56#64) .full tail192 ∗
            ptsTo r0 .full (d0 ++ d1.take 14 ++ d2) ∗
            m.Block r0 (BitVec.zeroExtend 64 54#32).toNat) ⊢ PreKeySignalMessageOptOwn m.Block e.sretPtr none by
          rw [show (e.sretPtr + 16#64) + 8#64 = e.sretPtr + 24#64 by bv_omega,
              show BitVec.zeroExtend 64 54#32 = 54#64 from rfl, show BitVec.truncate 8 3#32 = 3#8 from rfl]
          dsimp only [ptsToU8]; exact Entails.trans (by sep_perm) hp570)
        ir_sep_apply (drop_ro4 (e.callees.symAddr 30) (e.callees.symAddr 31) (e.callees.symAddr 32) (e.callees.symAddr 33))
        exact IRReachesExit.conseq (by sep_perm) (pksm_b155_cleanup3 (ptrMsg := ptrMsg) (ptrBk := ptrBk) e hOut)
    · exact ⟨pa, sa, rfl⟩
    · refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
      · change mallocPhysCost 54 ≤ pa; omega
      · change mallocSlotsCost 54 ≤ sa; omega
  · rfl

private theorem curve_err_tag_peek (p : BitVec 64) (err : SignalProtocolError)
    (hsh : err = .noKeyTypeIdentifier ∨ (∃ t, err = .badKeyType t) ∨ (∃ n, err = .badKeyLength n)) :
    CurvePubKeyResultOwn p .full (.error err) ⊢
      ptsToU8 p .full 1#8 ∗ (ptsToU8 p .full 1#8 -∗ CurvePubKeyResultOwn p .full (.error err)) := by
  rcases hsh with rfl | ⟨t, rfl⟩ | ⟨n, rfl⟩ <;>
  · dsimp only [CurvePubKeyResultOwn]
    refine sepExists_elim fun p7 => sepExists_elim fun tail => pure_sepConj_elim_left fun hp => ?_
    refine Entails.trans (by sep_perm) (sepConj_mono_right _ (AtomSep.sepImp_intro ?_))
    refine Entails.trans ?_ (sepExists_intro _ p7)
    refine Entails.trans ?_ (sepExists_intro _ tail)
    exact pure_sepConj_intro_left hp (by sep_perm)

private theorem pksm_b128_deser_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmPostEnv ctx m) {tag : Nat} {v0 v1 capMsg ptrMsg capIk ptrIk capBk ptrBk capKct ptrKct : BitVec 64}
    (hcopy : isSpeCopyTag tag = true) (hp_none : pksmParse (e.vb :: e.protoBs) = none) :
    IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 128
      [.i64 v0, .i64 v1, .i64 e.sretPtr, .i64 (speTagBaseWord + BitVec.ofNat 64 tag),
       .i64 capMsg, .i64 capIk, .i64 ptrMsg, .i64 capBk, .i64 ptrIk, .i64 capKct, .i64 ptrKct]
      (ptsToUninit (e.spF + 12#64) 68 ∗ ptsToU64 (e.spF + 0x50#64) .full ptrBk ∗
        ptsToUninit (e.spF + 0x58#64) 408 ∗
        ptsToUninit e.sretPtr 248 ∗ ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗ e.PostRest ∗
        SomeCleanupVecOwn m.Block capMsg ptrMsg ∗ SomeCleanupVecOwn m.Block capIk ptrIk ∗
        SomeCleanupVecOwn m.Block capBk ptrBk ∗ CleanupVecOwn m.Block capKct ptrKct ∗
        m.Heap e.paOut e.saOut) := by
  have hOut : (PreKeySignalMessageOptOwn m.Block e.sretPtr none ∗ (ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗ e.PostRest)) ∗
      m.Heap e.paOut e.saOut ⊢ e.PostBody := by
    rw [← hp_none]; exact Entails.trans (by sep_perm) (e.hPostOut e.paOut e.saOut (Nat.le_refl _) (Nat.le_refl _))
  ir_enter
  ir_sep_apply (show ptsToUninit e.sretPtr 248 ⊢ ptsToUninit e.sretPtr 8 ∗ ptsToUninit (e.sretPtr + 8#64) 16 ∗
      ptsToUninit (e.sretPtr + 24#64) 32 ∗ ptsToUninit (e.sretPtr + 56#64) 192 by
    rw [ptsToUninit_add (addr := e.sretPtr) (m := 8) (n := 240) (by decide),
        ptsToUninit_add (addr := e.sretPtr + 8#64) (m := 16) (n := 224) (by decide),
        ptsToUninit_add (addr := e.sretPtr + 8#64 + 16#64) (m := 32) (n := 192) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl)
  ir_materialize_uninit (e.sretPtr + 24#64), tail32, ht32
  ir_materialize_uninit (e.sretPtr + 56#64), tail192, ht192
  ir_steps
  let w2 := v1 ||| (v0 &&& 255#64)
  have hj40 : (ptsToU64 (e.sretPtr + 16#64) .full w2 ∗ ptsTo (e.sretPtr + 24#64) .full tail32) =
      ptsTo (e.sretPtr + 16#64) .full (leBytes64 w2 ++ tail32) := by
    have h := (ptsTo_append (addr := e.sretPtr + 16#64) (dq := .full) (bs1 := leBytes64 w2) (bs2 := tail32) (by simp [leBytes64, ht32])).symm
    rwa [show (leBytes64 w2).length = 8 from rfl, show (e.sretPtr + 16#64) + 8#64 = e.sretPtr + 24#64 by bv_omega] at h
  have hpack := pksmOptNone_of_copyTag m.Block e.sretPtr tag (leBytes64 w2 ++ tail32) tail192
    e.hsret hcopy (by simp [leBytes64, ht32]) ht192
  ir_sep_rw [hj40]; ir_sep_apply hpack
  exact IRReachesExit.conseq (by sep_perm) (pksm_b129_cleanup4 (Out := PreKeySignalMessageOptOwn m.Block e.sretPtr none ∗ (ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗ e.PostRest)) (ptrBk := ptrBk) e hOut)

private theorem pksm_b102_deser_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmPostEnv ctx m) {err : SignalProtocolError}
    {capMsg ptrMsg capIk ptrIk capBk ptrBk capKct ptrKct : BitVec 64}
    (hsh : err = .noKeyTypeIdentifier ∨ (∃ t, err = .badKeyType t) ∨ (∃ n, err = .badKeyLength n))
    (hp_none : pksmParse (e.vb :: e.protoBs) = none) :
    IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 102
      [.i64 e.sretPtr, .i64 capMsg, .i64 capIk, .i64 capBk, .i64 ptrIk, .i64 capKct, .i64 ptrKct]
      (ptsToUninit (e.spF + 12#64) 68 ∗ ptsToU64 (e.spF + 0x50#64) .full ptrBk ∗
        ptsToU64 (e.spF + 0x58#64) .full ptrMsg ∗ ptsToUninit (e.spF + 0x60#64) 200 ∗
        CurvePubKeyResultOwn (e.spF + 0x128#64) .full (.error err) ∗ ptsToUninit (e.spF + 0x150#64) 160 ∗
        ptsToUninit e.sretPtr 248 ∗ ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗ e.PostRest ∗
        SomeCleanupVecOwn m.Block capMsg ptrMsg ∗ SomeCleanupVecOwn m.Block capIk ptrIk ∗
        SomeCleanupVecOwn m.Block capBk ptrBk ∗ CleanupVecOwn m.Block capKct ptrKct ∗
        m.Heap e.paOut e.saOut) := by
  let z7 : List (BitVec 8) := [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]
  have hu64_sp : ∀ (w : BitVec 64) (b : BitVec 8), leBytes64 w = b :: z7 →
      ptsToU64 (e.spF + 0x130#64) .full w = (ptsTo (e.spF + 0x130#64) .full [b] ∗ ptsTo (e.spF + 0x131#64) .full z7) := by
    dsimp only [ptsToU64]; intro w b hw; rw [hw, show b :: z7 = [b] ++ z7 from rfl]
    have h := ptsTo_append (addr := e.spF + 0x130#64) (dq := .full) (bs1 := [b]) (bs2 := z7) (by dsimp [z7]; omega)
    rwa [show ([b] : List (BitVec 8)).length = 1 from rfl, show (e.spF + 0x130#64) + 1#64 = e.spF + 0x131#64 by bv_omega] at h
  rcases hsh with rfl | ⟨t, rfl⟩ | ⟨n, rfl⟩
  · dsimp only [CurvePubKeyResultOwn]; ir_exists pad7; ir_exists tail24; ir_pure_left ⟨_, hp7, ht24⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_sep_rw [hu64_sp 0#64 0#8 rfl]; ir_enter; ir_steps; ir_branch hb1
    · exfalso; revert hb1; decide
    ir_enter; ir_steps; ir_branch hb2
    · exfalso; revert hb2; decide
    ir_enter; ir_undef _v0
    ir_alloca_reclaim (e.spF + 0x58#64), 408, [8, 200, 1, 7, 1, 7, 24, 160]
    exact IRReachesExit.conseq (by sep_perm) (pksm_b128_deser_err (ptrBk := ptrBk) e (tag := 7) (by decide) hp_none)
  · dsimp only [CurvePubKeyResultOwn]; ir_exists pad7; ir_exists tail30; ir_pure_left ⟨_, hp7, ht30⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have h1t : ptsTo (e.spF + 0x130#64) .full [1#8, t] = (ptsTo (e.spF + 0x130#64) .full [1#8] ∗ ptsTo (e.spF + 0x131#64) .full [t]) := by
      have h := ptsTo_append (addr := e.spF + 0x130#64) (dq := .full) (bs1 := [1#8]) (bs2 := [t]) (by simp)
      rwa [show ([1#8] : List (BitVec 8)).length = 1 from rfl, show (e.spF + 0x130#64) + 1#64 = e.spF + 0x131#64 by bv_omega] at h
    ir_sep_rw [h1t]; ir_enter; ir_steps; ir_branch hb1
    · exfalso; revert hb1; decide
    ir_enter; ir_steps; ir_branch hb2
    swap; · exfalso; revert hb2; decide
    ir_enter; ir_steps
    ir_alloca_reclaim (e.spF + 0x58#64), 408, [8, 200, 1, 7, 1, 1, 30, 160]
    exact IRReachesExit.conseq (by sep_perm) (pksm_b128_deser_err (ptrBk := ptrBk) e (tag := 8) (by decide) hp_none)
  · dsimp only [CurvePubKeyResultOwn]; ir_exists pad7; ir_exists tail16; ir_pure_left ⟨_, hp7, ht16⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_sep_rw [hu64_sp 2#64 2#8 rfl]; ir_enter; ir_steps; ir_branch hb1
    swap; · exfalso; revert hb1; decide
    ir_enter; ir_steps; ir_branch hb2
    · exfalso; revert hb2; decide
    ir_enter; ir_steps
    ir_alloca_reclaim (e.spF + 0x58#64), 408, [8, 200, 1, 7, 1, 7, 8, 16, 160]
    exact IRReachesExit.conseq (by sep_perm) (pksm_b128_deser_err (ptrBk := ptrBk) e (tag := 9) (by decide) hp_none)

/-! ## 5. `IdentityKey::try_from`, `SignalMessage::try_from`, `Box::try_clone`, & 248-Byte Pack (`B140..B151`) -/

private def PksmBaseKeySpillVDec (spF : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    SepProp :=
  ptsToU32 (spF + 0x0c#64) .full (b7.zeroExtend 32) ∗
  ptsToU32 (spF + 0x44#64) .full (b8.zeroExtend 32) ∗
  ptsTo (spF + 0x48#64) .full [b15, b16, b17, b18, b19, b20, b21, b22] ∗
  ptsTo (spF + 0x60#64) .full [b23, b24, b25, b26, b27, b28, b29, b30] ∗
  ptsTo (spF + 0x68#64) .full [b31] ∗
  ptsTo (spF + 0x70#64) .full [b9, b10, b11, b12] ∗
  ptsTo (spF + 0x74#64) .full [b13, b14] ∗
  ptsTo (spF + 0x78#64) .full [b0, b1, b2, b3, b4, b5, b6]

private theorem split_sret_248_vdec (sretPtr : BitVec 64) :
    ptsToUninit sretPtr 248 ⊢
      (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 0x08#64) 16 ∗ ptsToUninit (sretPtr + 0x18#64) 16 ∗
       ptsToUninit (sretPtr + 0x28#64) 16 ∗ ptsToUninit (sretPtr + 0x38#64) 16 ∗ ptsToUninit (sretPtr + 0x48#64) 16 ∗
       ptsToUninit (sretPtr + 0x58#64) 16 ∗ ptsToUninit (sretPtr + 0x68#64) 16 ∗ ptsToUninit (sretPtr + 0x78#64) 8 ∗
       ptsToUninit (sretPtr + 0x80#64) 16 ∗ ptsToUninit (sretPtr + 0x90#64) 16 ∗ ptsToUninit (sretPtr + 0xa0#64) 4 ∗
       ptsToUninit (sretPtr + 0xa4#64) 4 ∗ ptsToUninit (sretPtr + 0xa8#64) 4 ∗ ptsToUninit (sretPtr + 0xac#64) 3 ∗
       ptsToUninit (sretPtr + 0xaf#64) 1 ∗ ptsToUninit (sretPtr + 0xb0#64) 1 ∗ ptsToUninit (sretPtr + 0xb1#64) 4 ∗
       ptsToUninit (sretPtr + 0xb5#64) 2 ∗ ptsToUninit (sretPtr + 0xb7#64) 8 ∗ ptsToUninit (sretPtr + 0xbf#64) 8 ∗
       ptsToUninit (sretPtr + 0xc7#64) 1 ∗ ptsToUninit (sretPtr + 0xc8#64) 16 ∗ ptsToUninit (sretPtr + 0xd8#64) 16 ∗
       ptsToUninit (sretPtr + 0xe8#64) 8 ∗ ptsToUninit (sretPtr + 0xf0#64) 1 ∗ ptsToUninit (sretPtr + 0xf1#64) 7) := by
  apply Entails.of_eq
  rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 240) (by decide), ptsToUninit_add (addr := sretPtr + 8#64) (m := 16) (n := 224) (by decide), ptsToUninit_add (addr := sretPtr + 8#64 + 16#64) (m := 16) (n := 208) (by decide), ptsToUninit_add (addr := sretPtr + 8#64 + 16#64 + 16#64) (m := 16) (n := 192) (by decide), ptsToUninit_add (addr := sretPtr + 8#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 176) (by decide), ptsToUninit_add (addr := sretPtr + 8#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 160) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := sretPtr + 0x58#64) (m := 16) (n := 144) (by decide), ptsToUninit_add (addr := sretPtr + 0x58#64 + 16#64) (m := 16) (n := 128) (by decide), ptsToUninit_add (addr := sretPtr + 0x58#64 + 16#64 + 16#64) (m := 8) (n := 120) (by decide), ptsToUninit_add (addr := sretPtr + 0x58#64 + 16#64 + 16#64 + 8#64) (m := 16) (n := 104) (by decide), ptsToUninit_add (addr := sretPtr + 0x58#64 + 16#64 + 16#64 + 8#64 + 16#64) (m := 16) (n := 88) (by decide), ptsToUninit_add (addr := sretPtr + 0x58#64 + 16#64 + 16#64 + 8#64 + 16#64 + 16#64) (m := 4) (n := 84) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := sretPtr + 0xa4#64) (m := 4) (n := 80) (by decide), ptsToUninit_add (addr := sretPtr + 0xa4#64 + 4#64) (m := 4) (n := 76) (by decide), ptsToUninit_add (addr := sretPtr + 0xa4#64 + 4#64 + 4#64) (m := 3) (n := 73) (by decide), ptsToUninit_add (addr := sretPtr + 0xa4#64 + 4#64 + 4#64 + 3#64) (m := 1) (n := 72) (by decide), ptsToUninit_add (addr := sretPtr + 0xa4#64 + 4#64 + 4#64 + 3#64 + 1#64) (m := 1) (n := 71) (by decide), ptsToUninit_add (addr := sretPtr + 0xa4#64 + 4#64 + 4#64 + 3#64 + 1#64 + 1#64) (m := 4) (n := 67) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := sretPtr + 0xb5#64) (m := 2) (n := 65) (by decide), ptsToUninit_add (addr := sretPtr + 0xb5#64 + 2#64) (m := 8) (n := 57) (by decide), ptsToUninit_add (addr := sretPtr + 0xb5#64 + 2#64 + 8#64) (m := 8) (n := 49) (by decide), ptsToUninit_add (addr := sretPtr + 0xb5#64 + 2#64 + 8#64 + 8#64) (m := 1) (n := 48) (by decide), ptsToUninit_add (addr := sretPtr + 0xb5#64 + 2#64 + 8#64 + 8#64 + 1#64) (m := 16) (n := 32) (by decide), ptsToUninit_add (addr := sretPtr + 0xb5#64 + 2#64 + 8#64 + 8#64 + 1#64 + 16#64) (m := 16) (n := 16) (by decide), ptsToUninit_add (addr := sretPtr + 0xb5#64 + 2#64 + 8#64 + 8#64 + 1#64 + 16#64 + 16#64) (m := 8) (n := 8) (by decide), ptsToUninit_add (addr := sretPtr + 0xb5#64 + 2#64 + 8#64 + 8#64 + 1#64 + 16#64 + 16#64 + 8#64) (m := 1) (n := 7) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem word64OfBytesLE_u32_pair (a b : BitVec 32) :
    word64OfBytesLE (leBytes32 a ++ leBytes32 b) 0 = b ++ a := by
  have h0 : word32OfBytesLE (leBytes32 a ++ leBytes32 b) 0 = a := by
    have := AtomSep.Pure.word32OfBytesLE_leBytes32 a
    simpa [word32OfBytesLE, leBytes32] using this
  have h4 : word32OfBytesLE (leBytes32 a ++ leBytes32 b) 4 = b := by
    have := AtomSep.Pure.word32OfBytesLE_leBytes32 b
    simpa [word32OfBytesLE, leBytes32] using this
  simp only [word64OfBytesLE, Nat.zero_add, h0, h4]

private theorem w64_lo_u32_pair (a b : BitVec 32) :
    BitVec.truncate 32 (word64OfBytesLE (leBytes32 a ++ leBytes32 b) 0) = a := by
  rw [word64OfBytesLE_u32_pair]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  simp [hi]

private theorem w64_hi_u32_pair (a b : BitVec 32) :
    BitVec.truncate 32 (word64OfBytesLE (leBytes32 a ++ leBytes32 b) 0 >>> 32) = b := by
  rw [word64OfBytesLE_u32_pair]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
  simp [hi, show ¬ (32 + i < 32) by omega, show 32 + i - 32 = i by omega]

private theorem pack_u32_pair_le64 (a b : BitVec 32) :
    leBytes64 (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) = leBytes32 a ++ leBytes32 b := by
  have heq : a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32) = word64OfBytesLE (leBytes32 a ++ leBytes32 b) 0 := by
    rw [word64OfBytesLE_u32_pair]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    by_cases h32 : i < 32
    · simp [hi, h32]
    · simp [hi, h32, show 32 ≤ i by omega, show i - 32 < 32 by omega, show i - 32 < 64 by omega]
  rw [heq]; exact AtomSep.Pure.leBytes64_word64OfBytesLE (xs := leBytes32 a ++ leBytes32 b) (off := 0) (by simp [leBytes32])

private theorem b142_clone_and_pack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmPostEnv ctx m) (pOut : ProtoPreKeySignalMessage)
    (baseKey idKey : PublicKey) (inner : SignalMessage) (raw112 : List (BitVec 8))
    (sid kpkVal pkVal : BitVec 32) (msgLen pqCap pa_sm sa_sm : Nat)
    (capBk ptrBk capIk ptrIk capMsg ptrMsg kyberPtr kyberLen : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (hbs_eq : baseKey.bytes.toList = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31])
    (hraw112 : raw112.length = 112)
    (hkpk_v : ∀ k, pOut.kyberPreKeyId = some k → kpkVal = k)
    (hpk_v : ∀ v, pOut.preKeyId = some v → pkVal = v)
    (hpa_sm : mallocPhysCost (e.vb :: e.protoBs).length + e.paOut ≤ pa_sm)
    (hsa_sm : mallocSlotsCost (e.vb :: e.protoBs).length + e.saOut ≤ sa_sm)
    (hparse_ok : pksmParse (e.vb :: e.protoBs) = some
      { messageVersion := e.vb >>> 4, registrationId := pOut.registrationId.getD 0#32, preKeyId := pOut.preKeyId,
        signedPreKeyId := sid, kyberPayload := kyberPayloadOf pOut.kyberPreKeyId pOut.kyberCiphertext,
        baseKey := baseKey, identityKey := ⟨idKey⟩, message := inner, serialized := e.vb :: e.protoBs }) :
    IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 142
      [.i64 e.slicePtr, .i64 (BitVec.ofNat 64 (e.vb :: e.protoBs).length), .i64 e.sretPtr,
       .i64 (BitVec.ofNat 64 pqCap), .i64 kyberPtr, .i64 (e.vb.zeroExtend 64),
       .i64 capMsg, .i64 capIk, .i64 capBk, .i64 ptrIk]
      (PksmBaseKeySpillVDec e.spF b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 ∗
        ptsToU32 (e.spF + 0x10#64) .full kpkVal ∗ ptsToU32 (e.spF + 0x14#64) .full (optU32Tag pOut.preKeyId) ∗
        ptsToU32 (e.spF + 0x18#64) .full pkVal ∗ ptsToU32 (e.spF + 0x1c#64) .full sid ∗
        ptsToU64 (e.spF + 0x20#64) .full (BitVec.ofNat 64 msgLen) ∗ ptsToUninit (e.spF + 0x28#64) 8 ∗
        ptsToU32 (e.spF + 0x30#64) .full (optU32Tag pOut.registrationId) ∗ ptsToU32 (e.spF + 0x34#64) .full (pOut.registrationId.getD 0#32) ∗
        ptsToU64 (e.spF + 0x38#64) .full kyberLen ∗ ptsToUninit (e.spF + 0x40#64) 4 ∗
        ptsToU64 (e.spF + 0x50#64) .full ptrBk ∗ ptsToU64 (e.spF + 0x58#64) .full ptrMsg ∗
        ptsToUninit (e.spF + 0x69#64) 7 ∗ ptsToUninit (e.spF + 0x76#64) 2 ∗ ptsToUninit (e.spF + 0x7f#64) 1 ∗
        ptsTo (e.spF + 0x80#64) .full idKey.bytes.toList ∗
        ptsTo (e.spF + 0xa0#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice raw112 0 16) 0)) ∗
        ptsTo (e.spF + 0xb0#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice raw112 16 16) 0)) ∗
        ptsTo (e.spF + 0xc0#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice raw112 32 16) 0)) ∗
        ptsToUninit (e.spF + 0xd0#64) 32 ∗ ptsToUninit (e.spF + 0xf0#64) 32 ∗ ptsToUninit (e.spF + 0x110#64) 32 ∗
        ptsTo (e.spF + 0x130#64) .full raw112 ∗ ptsToUninit (e.spF + 0x1a0#64) 80 ∗
        ((ptsToU64 e.sretPtr .full (BitVec.ofNat 64 pqCap) ∗ ptsTo (e.sretPtr + 8#64) .full raw112) -∗
          SignalMessageOwn m.Block e.sretPtr .full inner inner.addresses) ∗
        ptsToUninit e.sretPtr 248 ∗ ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗
        SomeCleanupVecOwn m.Block capBk ptrBk ∗ SomeCleanupVecOwn m.Block capIk ptrIk ∗
        SomeCleanupVecOwn m.Block capMsg ptrMsg ∗
        OptBoxSliceRegOwn m.Block kyberPtr kyberLen (kyberPayloadOf pOut.kyberPreKeyId pOut.kyberCiphertext) ∗
        m.Heap pa_sm sa_sm ∗ e.PostRest) := by
  have hid_len : idKey.bytes.toList.length = 32 := idKey.bytes.toList_length
  have hbs_ne0 : (e.vb :: e.protoBs).length ≠ 0 := by simp
  have hbs_max : (e.vb :: e.protoBs).length ≤ MAX_MALLOC_REQ := by
    have := e.hbs32; unfold MAX_MALLOC_REQ; omega
  have hpa_pos : mallocPhysCost (e.vb :: e.protoBs).length ≤ pa_sm := by omega
  have hsa_pos : mallocSlotsCost (e.vb :: e.protoBs).length ≤ sa_sm := by omega
  ir_enter
  -- Load raw112[48..112] into spF + 0xd0..0x110, then call Box::try_clone (14)
  ir_steps
  have hrec112 := reconstruct_112_q7 raw112 (e.spF + 0xa0#64) hraw112
  dsimp only [AtomSep.Pure.readSlice] at hrec112 ⊢
  rw [show (e.spF + 0xa0#64) + 16#64 = e.spF + 0xb0#64 by bv_omega,
      show (e.spF + 0xa0#64) + 32#64 = e.spF + 0xc0#64 by bv_omega,
      show (e.spF + 0xa0#64) + 48#64 = e.spF + 0xd0#64 by bv_omega,
      show (e.spF + 0xa0#64) + 64#64 = e.spF + 0xe0#64 by bv_omega,
      show (e.spF + 0xa0#64) + 80#64 = e.spF + 0xf0#64 by bv_omega,
      show (e.spF + 0xa0#64) + 96#64 = (e.spF + 0xf0#64) + 16#64 by bv_omega,
      List.take_of_length_le (show (raw112.drop 96).length ≤ 16 by simp [hraw112])] at hrec112
  ir_sep_apply hrec112
  ir_alloca_reclaim (e.spF + 0x110#64), 224, [32, 112, 80]
  ir_call (abiCallSpec 2 2 (boxSliceTryCloneSpec m.Heap m.Block e.slicePtr e.dqSlice (e.vb :: e.protoBs) pa_sm sa_sm m.mallocStackNeed))
  · ir_sep_apply boxSliceRetOwn_ptr_ne_zero
    ir_pure_left hret_nz
    ir_steps; ir_branch hoom
    · exfalso; rw [beq_iff_eq] at hoom; exact hret_nz hoom
    · ir_enter
      ir_sep_apply (split_sret_248_vdec e.sretPtr)
      ir_materialize_uninit (e.sretPtr + 0xa4#64), pad4, hpad4
      ir_materialize_uninit (e.sretPtr + 0xf1#64), pad7, hpad7
      dsimp only [PksmBaseKeySpillVDec]
      -- Combine (sp+0x0c, sp+0x10) and (sp+0x14, sp+0x18) into 8-byte slots for B143's X64 loads
      have hp0c : (ptsToU32 (e.spF + 0x0c#64) .full (b7.zeroExtend 32) ∗ ptsToU32 (e.spF + 0x10#64) .full kpkVal) =
          ptsTo (e.spF + 0x0c#64) .full (leBytes32 (b7.zeroExtend 32) ++ leBytes32 kpkVal) := by
        have h := ptsToU32_pair_eq (e.spF + 0x0c#64) (b7.zeroExtend 32) kpkVal
        rwa [show (e.spF + 0x0c#64) + 4#64 = e.spF + 0x10#64 by bv_omega] at h
      have hp14 : (ptsToU32 (e.spF + 0x14#64) .full (optU32Tag pOut.preKeyId) ∗ ptsToU32 (e.spF + 0x18#64) .full pkVal) =
          ptsTo (e.spF + 0x14#64) .full (leBytes32 (optU32Tag pOut.preKeyId) ++ leBytes32 pkVal) := by
        have h := ptsToU32_pair_eq (e.spF + 0x14#64) (optU32Tag pOut.preKeyId) pkVal
        rwa [show (e.spF + 0x14#64) + 4#64 = e.spF + 0x18#64 by bv_omega] at h
      ir_sep_rw [hp0c, hp14]
      ir_steps; ir_enter; ir_steps
      -- Now at IRReachesExit B145! Pack all non-0xf0 fields + reclaim stack frame before B145's 4 ops + condBr
      ir_sep_rw [hp0c.symm, hp14.symm]
      have hsm_q7 := reconstruct_112_q7 raw112 (e.sretPtr + 8#64) hraw112
      dsimp only [AtomSep.Pure.readSlice] at hsm_q7
      rw [List.take_of_length_le (show (raw112.drop 96).length ≤ 16 by simp [hraw112]),
          show (e.sretPtr + 8#64) + 16#64 = e.sretPtr + 24#64 by bv_omega,
          show (e.sretPtr + 8#64) + 32#64 = e.sretPtr + 40#64 by bv_omega,
          show (e.sretPtr + 8#64) + 48#64 = e.sretPtr + 56#64 by bv_omega,
          show (e.sretPtr + 8#64) + 64#64 = e.sretPtr + 72#64 by bv_omega,
          show (e.sretPtr + 8#64) + 80#64 = e.sretPtr + 88#64 by bv_omega,
          show (e.sretPtr + 8#64) + 96#64 = e.sretPtr + 104#64 by bv_omega] at hsm_q7
      have hsm_mp : (ptsToU64 e.sretPtr .full (BitVec.ofNat 64 pqCap) ∗ ptsTo (e.sretPtr + 8#64) .full raw112 ∗
          ((ptsToU64 e.sretPtr .full (BitVec.ofNat 64 pqCap) ∗ ptsTo (e.sretPtr + 8#64) .full raw112) -∗
            SignalMessageOwn m.Block e.sretPtr .full inner inner.addresses)) ⊢
          SignalMessageOwn m.Block e.sretPtr .full inner inner.addresses := by
        rw [← sepConj_assoc, AtomSep.sepConj_comm]; exact sepImp_mp _ _
      have hik_pk := reconstruct_32_from_16_16 idKey.bytes.toList (e.sretPtr + 0xc8#64) hid_len
      dsimp only [AtomSep.Pure.readSlice] at hik_pk
      rw [List.drop_zero, List.take_of_length_le (show (idKey.bytes.toList.drop 16).length ≤ 16 by simp [hid_len]),
          show (e.sretPtr + 0xc8#64) + 16#64 = e.sretPtr + 0xd8#64 by bv_omega] at hik_pk
      have hik_at : ptsTo (e.sretPtr + 0xc8#64) .full idKey.bytes.toList ⊢ IdentityKeyAt (e.sretPtr + 0xc8#64) .full ⟨idKey⟩ :=
        pure_sepConj_intro_left (add_off_bd (tot := 248) e.hsret (by omega)) Entails.rfl
      have hser_box : (ptsToU64 (e.sretPtr + 0x80#64) .full r0 ∗ ptsToU64 (e.sretPtr + 0x88#64) .full r1 ∗
          BoxSliceRetOwn m.Block r0 r1 (e.vb :: e.protoBs)) ⊢
          RustBoxSliceOwn m.Block (e.sretPtr + 0x80#64) .full (e.vb :: e.protoBs) := by
        have h := rustBoxSliceOwn_of_ret (block := m.Block) (hdrPtr := e.sretPtr + 0x80#64) (retPtr := r0) (retLen := r1)
          (bs := e.vb :: e.protoBs) (add_off_bd (tot := 248) e.hsret (by omega))
        rwa [show (e.sretPtr + 0x80#64) + 8#64 = e.sretPtr + 0x88#64 by bv_omega] at h
      have hkyb_pack := pack_optKyber_at_90 m.Block (e.sretPtr + 0x90#64) kyberPtr kyberLen kpkVal pad4
        pOut.kyberPreKeyId pOut.kyberCiphertext (add_off_bd (tot := 248) e.hsret (by omega)) hpad4 hkpk_v
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hkyb_pack
      have hbk_pack := pack_baseKey_32 (e.sretPtr + 0xa8#64) baseKey
        b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
        (add_off_bd (tot := 248) e.hsret (by omega)) hbs_eq
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbk_pack
      -- Simplify the pair-packed fields at sret+0x78 and sret+0xe8 and byte fields
      have hw0c_hi := w64_hi_u32_pair (b7.zeroExtend 32) kpkVal
      have hw14_lo := w64_lo_u32_pair (optU32Tag pOut.preKeyId) pkVal
      have hw14_hi := w64_hi_u32_pair (optU32Tag pOut.preKeyId) pkVal
      have h78_eq : ptsToU64 (e.sretPtr + 0x78#64) .full
          (((optU32Tag pOut.preKeyId &&& 1#32).zeroExtend 64) ||| (pkVal.zeroExtend 64 <<< 32)) =
          ptsTo (e.sretPtr + 0x78#64) .full (leBytes32 (optU32Tag pOut.preKeyId) ++ leBytes32 pkVal) := by
        rw [and1_optU32Tag_32]; dsimp only [ptsToU64]; rw [pack_u32_pair_le64]
      have he8_eq : ptsToU64 (e.sretPtr + 0xe8#64) .full
          (((pOut.registrationId.getD 0#32).zeroExtend 64) ||| (sid.zeroExtend 64 <<< 32)) =
          (ptsToU32 (e.sretPtr + 0xe8#64) .full (pOut.registrationId.getD 0#32) ∗ ptsToU32 (e.sretPtr + 0xec#64) .full sid) := by
        dsimp only [ptsToU64]; rw [pack_u32_pair_le64, ← ptsToU32_pair_eq]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hopk := pack_optPreKeyId (e.sretPtr + 0x78#64) (optU32Tag pOut.preKeyId) pkVal pOut.preKeyId
        (add_off_bd (tot := 248) e.hsret (by omega)) (by cases hp : pOut.preKeyId with | none => rfl | some v => exact ⟨rfl, hpk_v v hp⟩)
      have hpm_pack : (SignalMessageOwn m.Block e.sretPtr .full inner inner.addresses ∗ OptPreKeyIdAt (e.sretPtr + 0x78#64) .full pOut.preKeyId ∗
          RustBoxSliceOwn m.Block (e.sretPtr + 0x80#64) .full (e.vb :: e.protoBs) ∗ OptKyberPayloadOwn m.Block (e.sretPtr + 0x90#64) .full (kyberPayloadOf pOut.kyberPreKeyId pOut.kyberCiphertext) ∗
          PublicKeyAt (e.sretPtr + 0xa8#64) .full baseKey ∗ IdentityKeyAt (e.sretPtr + 0xc8#64) .full ⟨idKey⟩ ∗
          ptsToU32 (e.sretPtr + 0xe8#64) .full (pOut.registrationId.getD 0#32) ∗ ptsToU32 (e.sretPtr + 0xec#64) .full sid ∗
          ptsToU8 (e.sretPtr + 0xf0#64) .full (e.vb >>> 4) ∗ ptsTo (e.sretPtr + 0xf1#64) .full pad7) ⊢
          PreKeySignalMessageOptOwn m.Block e.sretPtr (pksmParse (e.vb :: e.protoBs)) := by
        rw [hparse_ok]; unfold PreKeySignalMessageOptOwn PreKeySignalMessageOwn
        refine Entails.trans ?_ (sepExists_intro _ pad7)
        exact pure_sepConj_intro_left ⟨e.hsret, hpad7⟩ (by sep_frame)
      -- Simplify stored byte values from B143..B145
      have hb7_tr : BitVec.truncate 8 (word64OfBytesLE (leBytes32 (b7.zeroExtend 32) ++ leBytes32 kpkVal) 0) = b7 := by
        rw [word64OfBytesLE_u32_pair]; apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
        simp [hi, show i < 32 by omega]
      have hbk_vdec : (ptsTo (e.sretPtr + 0xa8#64) .full (List.take 3 (leBytes32 (word32OfBytesLE [b0, b1, b2, b3] 0))) ∗
          ptsToU32 (e.sretPtr + 0xab#64) .full (word32OfBytesLE [b3, b4, b5, b6] 0) ∗
          ptsToU8 (e.sretPtr + 0xaf#64) .full b7 ∗ ptsToU8 (e.sretPtr + 0xb0#64) .full b8 ∗
          ptsToU32 (e.sretPtr + 0xb1#64) .full (word32OfBytesLE [b9, b10, b11, b12] 0) ∗
          AtomSep.ptsToU16 (e.sretPtr + 0xb5#64) .full (BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE [b13, b14] 0))) ∗
          ptsToU64 (e.sretPtr + 0xb7#64) .full (word64OfBytesLE [b15, b16, b17, b18, b19, b20, b21, b22] 0) ∗
          ptsToU64 (e.sretPtr + 0xbf#64) .full (word64OfBytesLE [b23, b24, b25, b26, b27, b28, b29, b30] 0) ∗
          ptsToU8 (e.sretPtr + 0xc7#64) .full (BitVec.truncate 8 (BitVec.zeroExtend 32 b31))) ⊢
          PublicKeyAt (e.sretPtr + 0xa8#64) .full baseKey := by
        dsimp only [ptsToU64, ptsToU32, AtomSep.ptsToU16, ptsToU8]
        rw [show BitVec.truncate 8 (BitVec.zeroExtend 32 b31) = b31 by bv_omega,
            show BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE [b13, b14] 0)) = word16OfBytesLE [b13, b14] 0 by bv_omega,
            AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b0, b1, b2, b3]) (off := 0) (by simp),
            AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b3, b4, b5, b6]) (off := 0) (by simp),
            AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b9, b10, b11, b12]) (off := 0) (by simp),
            AtomSep.Pure.leBytes16_word16OfBytesLE (xs := [b13, b14]) (off := 0) (by simp),
            AtomSep.Pure.leBytes64_word64OfBytesLE (xs := [b15, b16, b17, b18, b19, b20, b21, b22]) (off := 0) (by simp),
            AtomSep.Pure.leBytes64_word64OfBytesLE (xs := [b23, b24, b25, b26, b27, b28, b29, b30]) (off := 0) (by simp)]
        dsimp only [List.take, List.drop]; exact hbk_pack
      simp only [hw0c_hi, hw14_lo, hw14_hi, hb7_tr,
        List.take_take, List.drop_take, List.drop_drop,
        Nat.min_eq_left (by decide : 16 ≤ 32), show 32 - 16 = 16 from rfl,
        show 48 + 16 = 64 from rfl, show 80 + 16 = 96 from rfl,
        show List.drop 3 [b0, b1, b2, b3, b4, b5, b6] = [b3, b4, b5, b6] from rfl,
        show List.take 4 [b0, b1, b2, b3, b4, b5, b6] = [b0, b1, b2, b3] from rfl,
        show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b8)) = b8 by bv_omega,
        show ∀ x : BitVec 32, BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x from fun _ => by bv_omega]
      ir_sep_rw [h78_eq, he8_eq]
      ir_sep_apply hsm_q7; ir_sep_apply hsm_mp; ir_sep_apply hopk; ir_sep_apply hser_box
      ir_sep_apply hkyb_pack; ir_sep_apply hbk_vdec; ir_sep_apply hik_pk; ir_sep_apply hik_at
      -- Reclaim stack frame (idKey + raw112 + PksmBaseKeySpillVDec + scratch slots)
      ir_alloca_reclaim (e.spF + 12#64), 68, [4, 4, 4, 4, 4, 8, 8, 4, 4, 8, 4, 4, 8]
      ir_alloca_reclaim (e.spF + 0x60#64), 400, [8, 1, 7, 4, 2, 2, 7, 1, 32, 112, 224]
      ir_sep_apply (m.Heap_mono (by simp only [show (e.vb :: e.protoBs).length ≠ 0 by simp, ↓reduceIte]; omega : e.paOut ≤ pa_sm - (if (e.vb :: e.protoBs).length = 0 then 0 else mallocPhysCost (e.vb :: e.protoBs).length))
        (by simp only [show (e.vb :: e.protoBs).length ≠ 0 by simp, ↓reduceIte]; omega : e.saOut ≤ sa_sm - (if (e.vb :: e.protoBs).length = 0 then 0 else mallocSlotsCost (e.vb :: e.protoBs).length)))
      have hOut : (PreKeySignalMessageOptOwn m.Block e.sretPtr (pksmParse (e.vb :: e.protoBs)) ∗
          (ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗ e.PostRest)) ∗ m.Heap e.paOut e.saOut ⊢ e.PostBody :=
        Entails.trans (by sep_perm) (e.hPostOut e.paOut e.saOut (Nat.le_refl _) (Nat.le_refl _))
      have hvb_sh : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 e.vb) >>> (4 % 32))) = e.vb >>> 4 := by
        generalize e.vb = b; revert b; decide
      ir_sep_apply (unfold_someCleanup m.Block capMsg ptrMsg); ir_exists capM; ir_pure_left hor
      ir_enter; ir_steps; rw [hvb_sh]
      rcases hor with ⟨rfl, rfl⟩ | ⟨h1, h63, rfl, hnz, _⟩
      · simp only [↓reduceIte]; ir_branch hb
        · exfalso; revert hb; decide
        · ir_sep_apply hpm_pack; ir_enter; ir_sep_apply (reclaim_frame_58 e.spF ptrMsg)
          exact IRReachesExit.conseq (by sep_perm) (pksm_b157_cleanup2 (ptrBk := ptrBk) e hOut)
      · simp only [show capM ≠ 0 by omega, ↓reduceIte]; ir_branch hb
        · ir_sep_apply hpm_pack
          exact IRReachesExit.conseq (by sep_perm) (pksm_b156_dealloc_msg (ptrBk := ptrBk) e hnz hOut)
        · exfalso; rw [bne_eq_false_iff_eq] at hb; have h := bv64_ne_zero_of_pos h1 h63; simp [hb] at h
  · exact ⟨e.slicePtr, e.dqSlice, e.vb :: e.protoBs, pa_sm, sa_sm, rfl⟩
  · refine ⟨rfl, rfl, hbs_max, e.hslice_bd, ?_⟩
    simp only [hbs_ne0, ↓reduceIte]; exact ⟨hpa_pos, hsa_pos⟩

private theorem pksm_b140_ik_sm {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmPostEnv ctx m) (pOut : ProtoPreKeySignalMessage)
    (bkBs ikBs msgBs : List (BitVec 8)) (baseKey : PublicKey)
    (sid kpkVal pkVal regVal : BitVec 32) (pa sa : Nat)
    (capBk ptrBk capIk ptrIk capMsg ptrMsg kyberPtr kyberLen : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (hbs_eq : baseKey.bytes.toList = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31])
    (hdec : decodeProto e.protoBs = some pOut) (hpb : PksmFieldsBounded (e.vb :: e.protoBs).length pOut)
    (hbk : pOut.baseKey = some bkBs) (hik : pOut.identityKey = some ikBs)
    (hmsg : pOut.message = some msgBs) (hsid : pOut.signedPreKeyId = some sid)
    (hkyb : kyberOk (e.vb >>> 4) pOut = true) (hdes_bk : PublicKey.deserialize bkBs = .ok baseKey)
    (hkpk_v : ∀ k, pOut.kyberPreKeyId = some k → kpkVal = k)
    (hpk_v : ∀ v, pOut.preKeyId = some v → pkVal = v)
    (hreg_v : ∀ v, pOut.registrationId = some v → regVal = v)
    (hpa : mallocPhysCost (e.vb :: e.protoBs).length + e.smPhys + e.paOut ≤ pa)
    (hsa : mallocSlotsCost (e.vb :: e.protoBs).length + e.smSlots + e.saOut ≤ sa) :
    IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 140
      [.i64 ptrIk, .i64 e.sretPtr, .i64 kyberPtr, .i64 kyberLen, .i64 e.slicePtr,
       .i64 (BitVec.ofNat 64 (e.vb :: e.protoBs).length), .i64 capMsg, .i64 capIk,
       .i64 (e.vb.zeroExtend 64), .i64 capBk]
      (PksmBaseKeySpillVDec e.spF b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 ∗
        ptsToU32 (e.spF + 0x10#64) .full kpkVal ∗ ptsToU32 (e.spF + 0x14#64) .full (optU32Tag pOut.preKeyId) ∗
        ptsToU32 (e.spF + 0x18#64) .full pkVal ∗ ptsToU32 (e.spF + 0x1c#64) .full sid ∗
        ptsToU64 (e.spF + 0x20#64) .full (BitVec.ofNat 64 msgBs.length) ∗ ptsToUninit (e.spF + 0x28#64) 8 ∗
        ptsToU32 (e.spF + 0x30#64) .full (optU32Tag pOut.registrationId) ∗ ptsToU32 (e.spF + 0x34#64) .full regVal ∗
        ptsToU64 (e.spF + 0x38#64) .full (BitVec.ofNat 64 ikBs.length) ∗ ptsToUninit (e.spF + 0x40#64) 4 ∗
        ptsToU64 (e.spF + 0x50#64) .full ptrBk ∗ ptsToU64 (e.spF + 0x58#64) .full ptrMsg ∗
        ptsToUninit (e.spF + 0x69#64) 7 ∗ ptsToUninit (e.spF + 0x76#64) 2 ∗ ptsToUninit (e.spF + 0x7f#64) 1 ∗
        ptsToUninit (e.spF + 0x80#64) 368 ∗
        ptsToUninit e.sretPtr 248 ∗ ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗
        SomeCleanupVecOwn m.Block capBk ptrBk ∗ OptVecHeapOwn m.Block capIk ptrIk (some ikBs) ∗
        OptVecHeapOwn m.Block capMsg ptrMsg (some msgBs) ∗
        OptBoxSliceRegOwn m.Block kyberPtr kyberLen (kyberPayloadOf pOut.kyberPreKeyId pOut.kyberCiphertext) ∗
        m.Heap pa sa ∗ e.PostRest) := by
  have hlo' : ¬ (e.vb >>> 4 < preKyberVersion) := fun h => e.hlo ((vb_lt_48_iff e.vb).mpr h)
  have hhi' : ¬ (currentVersion < e.vb >>> 4) := fun h => e.hhi ((vb_gt_79_iff e.vb).mpr h)
  have h128_48 : (e.spF + 0x128#64).toNat + 48 ≤ 2 ^ 64 := add_off_bd (tot := 608) e.hsp608 (by omega)
  have h128_120 : (e.spF + 0x128#64).toNat + 120 ≤ 2 ^ 64 := add_off_bd (tot := 608) e.hsp608 (by omega)
  have hik_lt63 : ikBs.length < 2 ^ 63 := Nat.lt_of_le_of_lt (hpb.2.2.1 ikBs hik) (Nat.lt_trans e.hbs32 (by decide))
  have hmsg_le : msgBs.length ≤ (e.vb :: e.protoBs).length := hpb.2.2.2 msgBs hmsg
  have hmsg_lt32 : msgBs.length < 2 ^ 32 := Nat.lt_of_le_of_lt hmsg_le e.hbs32
  ir_enter
  have h80_sp : ptsToUninit (e.spF + 0x80#64) 368 =
      (ptsToUninit (e.spF + 0x80#64) 32 ∗ ptsToUninit (e.spF + 0xa0#64) 136 ∗
       ptsToUninit (e.spF + 0x128#64) 48 ∗ ptsToUninit (e.spF + 0x158#64) 152) := by
    rw [ptsToUninit_add (addr := e.spF + 0x80#64) (m := 32) (n := 336) (by decide),
        ptsToUninit_add (addr := e.spF + 0x80#64 + 32#64) (m := 136) (n := 200) (by decide),
        ptsToUninit_add (addr := e.spF + 0x80#64 + 32#64 + 136#64) (m := 48) (n := 152) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hp30 : (ptsToU32 (e.spF + 0x30#64) .full (optU32Tag pOut.registrationId) ∗ ptsToU32 (e.spF + 0x34#64) .full regVal) =
      ptsTo (e.spF + 0x30#64) .full (leBytes32 (optU32Tag pOut.registrationId) ++ leBytes32 regVal) := by
    have h := ptsToU32_pair_eq (e.spF + 0x30#64) (optU32Tag pOut.registrationId) regVal
    rwa [show (e.spF + 0x30#64) + 4#64 = e.spF + 0x34#64 by bv_omega] at h
  ir_sep_rw [h80_sp, hp30]
  -- Borrow ikBs for IdentityKey::try_from (call 8) before stepping straight to call 8
  ir_sep_apply (optVecHeapOwn_borrow m.Block capIk ptrIk ikBs)
  ir_exists allocIk; ir_pure_left ⟨hcw_ik, hle_ik, h63_ik, hnz_ik, hbnd_ik, hbs_ik⟩
  ir_steps
  have hw30_lo := w64_lo_u32_pair (optU32Tag pOut.registrationId) regVal
  have hw30_hi := w64_hi_u32_pair (optU32Tag pOut.registrationId) regVal
  simp only [hw30_lo, hw30_hi, csel_optU32_getD pOut.registrationId regVal hreg_v]
  ir_call (abiCallSpecSret 2 0 (identityKeyDecodeSpec m.Block (e.spF + 0x128#64) ptrIk .full ikBs))
  · ir_sep_apply (optVecHeapOwn_close_borrow m.Block capIk ptrIk allocIk ikBs hcw_ik hle_ik h63_ik hnz_ik hbnd_ik)
    cases hdes_ik : PublicKey.deserialize ikBs with
    | error errIk =>
      have hdec_ik : decodeIdentityKey ikBs = .error errIk := by unfold decodeIdentityKey; simp [hdes_ik]; rfl
      rw [hdec_ik]; dsimp only [ResultNeg2Own]
      ir_sep_apply (speOwn_unpack48 (block := m.Block) (err := errIk) (e.spF + 0x128#64) (e.sretPtr + 8#64)
        (add_off_bd (tot := 248) e.hsret (by omega)))
      ir_exists raw48; ir_pure_left ⟨hraw48, hne_neg2⟩
      ir_sep_apply (optVecHeapOwn_some_to_cleanup m.Block capMsg ptrMsg msgBs)
      ir_steps; rw [show word64OfBytesLE (List.take 8 raw48) 0 = word64OfBytesLE raw48 0 from w64_readSlice0_eq raw48 (by omega)]
      ir_branch hb_ik
      · ir_enter
        ir_sep_apply (show ptsToUninit e.sretPtr 248 ⊢ ptsToUninit e.sretPtr 16 ∗ ptsToUninit (e.sretPtr + 16#64) 32 ∗
            ptsToUninit (e.sretPtr + 48#64) 8 ∗ ptsToUninit (e.sretPtr + 56#64) 192 by
          rw [ptsToUninit_add (addr := e.sretPtr) (m := 16) (n := 232) (by decide),
              ptsToUninit_add (addr := e.sretPtr + 16#64) (m := 32) (n := 200) (by decide),
              ptsToUninit_add (addr := e.sretPtr + 16#64 + 32#64) (m := 8) (n := 192) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl)
        ir_materialize_uninit (e.sretPtr + 56#64), tail192, ht192
        have hp_none := pksmParse_none_of_ik_err hlo' hhi' hdec hbk hik hmsg hsid hkyb hdes_bk hdes_ik
        have hOut : (PreKeySignalMessageOptOwn m.Block e.sretPtr none ∗
            (ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗ e.PostRest)) ∗ m.Heap e.paOut e.saOut ⊢ e.PostBody := by
          rw [← hp_none]; exact Entails.trans (by sep_perm) (e.hPostOut e.paOut e.saOut (Nat.le_refl _) (Nat.le_refl _))
        have hrec48 := reconstruct_48_spe_ik raw48 (e.sretPtr + 8#64) hraw48
        dsimp only [AtomSep.Pure.readSlice] at hrec48
        rw [show (e.sretPtr + 8#64) + 8#64 = e.sretPtr + 16#64 by bv_omega,
            show (e.sretPtr + 8#64) + 24#64 = (e.sretPtr + 16#64) + 16#64 by bv_omega,
            show (e.sretPtr + 8#64) + 40#64 = e.sretPtr + 48#64 by bv_omega] at hrec48
        cases hkOpt : kyberPayloadOf pOut.kyberPreKeyId pOut.kyberCiphertext with
        | none =>
          dsimp only [OptBoxSliceRegOwn]; ir_pure_left hkp0; subst hkp0
          ir_steps; ir_branch hb_k
          · exfalso; revert hb_k; decide
          ir_enter
          simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]; rw [List.take_of_length_le (show (raw48.drop 40).length ≤ 8 by simp [hraw48])] at hrec48
          ir_sep_apply hrec48
          ir_sep_apply (pack_sret_none_wand e.hsret ht192)
          dsimp only [PksmBaseKeySpillVDec]
          ir_alloca_reclaim (e.spF + 12#64), 68, [4, 4, 4, 4, 4, 8, 8, 4, 4, 8, 4, 4, 8]
          ir_alloca_reclaim (e.spF + 0x60#64), 400, [8, 1, 7, 4, 2, 2, 7, 1, 16, 16, 136, 48, 152]
          ir_sep_apply (m.Heap_mono (by omega : e.paOut ≤ pa) (by omega : e.saOut ≤ sa))
          exact IRReachesExit.conseq (by sep_perm) (pksm_b155_cleanup3 (ptrMsg := ptrMsg) (ptrBk := ptrBk) e hOut)
        | some kp =>
          dsimp only [OptBoxSliceRegOwn]
          ir_sep_apply boxSliceRetOwn_ptr_ne_zero; ir_pure_left hkp_nz
          ir_steps; ir_branch hb_k
          · simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]; rw [List.take_of_length_le (show (raw48.drop 40).length ≤ 8 by simp [hraw48])] at hrec48
            ir_sep_apply hrec48
            ir_sep_apply (pack_sret_none_wand e.hsret ht192)
            dsimp only [PksmBaseKeySpillVDec]
            ir_alloca_reclaim (e.spF + 12#64), 68, [4, 4, 4, 4, 4, 8, 8, 4, 4, 8, 4, 4, 8]
            ir_alloca_reclaim (e.spF + 0x60#64), 400, [8, 1, 7, 4, 2, 2, 7, 1, 16, 16, 136, 48, 152]
            ir_sep_apply (m.Heap_mono (by omega : e.paOut ≤ pa) (by omega : e.saOut ≤ sa))
            exact IRReachesExit.conseq (by sep_perm) (pksm_b152_cleanup_kyber (kp := kp) (ptrMsg := ptrMsg) (ptrBk := ptrBk) e hOut)
          · exfalso; rw [bne_eq_false_iff_eq] at hb_k; exact hkp_nz hb_k
      · exfalso
        have htrue := cmn2_ne_of_ne_neg2 hne_neg2
        unfold ConditionHolds at htrue; simp only [hb_ik] at htrue; cases htrue
    | ok idKey =>
      have hdec_ik : decodeIdentityKey ikBs = .ok ⟨idKey⟩ := by unfold decodeIdentityKey; simp [hdes_ik]; rfl
      rw [hdec_ik]; dsimp only [ResultNeg2Own]; simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
      rw [show (296 : BitVec 64) + 8#64 = 0x130#64 by decide, show (296 : BitVec 64) + 40#64 = 0x150#64 by decide]
      ir_exists pad8; ir_pure_left ⟨_, _, hpad8⟩; dsimp only [IdentityKeyAt, PublicKeyAt]; ir_pure_left _
      have hid_len : idKey.bytes.toList.length = 32 := idKey.bytes.toList_length
      ir_steps; ir_branch hb_ik
      · exfalso; revert hb_ik; decide
      ir_enter
      -- Normalize regId tag/val slots at spF + 48 and spF + 52 back to ptsToU32
      have hreg_tag_rw : ptsTo (e.spF + 48#64) .full (List.take 4 (leBytes32 (optU32Tag pOut.registrationId) ++ leBytes32 regVal)) =
          ptsToU32 (e.spF + 48#64) .full (optU32Tag pOut.registrationId) := by
        rw [List.take_left' (show (leBytes32 (optU32Tag pOut.registrationId)).length = 4 by simp)]; rfl
      have hreg_val_rw : ptsTo (e.spF + (12 + BitVec.ofInt 64 40)) .full (leBytes32 (pOut.registrationId.getD 0#32)) =
          ptsToU32 (e.spF + 52#64) .full (pOut.registrationId.getD 0#32) := by
        rw [show (12 : BitVec 64) + BitVec.ofInt 64 40 = 52#64 by decide]; rfl
      ir_sep_rw [hreg_tag_rw, hreg_val_rw]
      ir_sep_apply (forget_u64 (e.spF + 0x128#64) resultOkNeg2Word)
      ir_sep_apply (forget_ptsTo (e.spF + 0x130#64) idKey.bytes.toList 32 hid_len)
      ir_sep_apply (forget_ptsTo (e.spF + 0x150#64) pad8 8 hpad8)
      ir_sep_apply (show (ptsToUninit (e.spF + 0x128#64) 8 ∗ ptsToUninit (e.spF + 0x130#64) 32 ∗
          ptsToUninit (e.spF + 0x150#64) 8 ∗ ptsToUninit (e.spF + 0x158#64) 152) ⊢
          ptsToUninit (e.spF + 0x128#64) 120 ∗ ptsToUninit (e.spF + 0x1a0#64) 80 by
        apply Entails.of_eq
        have h1 : ptsToUninit (e.spF + 0x128#64) 200 =
            (ptsToUninit (e.spF + 0x128#64) 8 ∗ ptsToUninit (e.spF + 0x130#64) 32 ∗
             ptsToUninit (e.spF + 0x150#64) 8 ∗ ptsToUninit (e.spF + 0x158#64) 152) := by
          rw [ptsToUninit_add (addr := e.spF + 0x128#64) (m := 8) (n := 192) (by decide),
              ptsToUninit_add (addr := e.spF + 0x128#64 + 8#64) (m := 32) (n := 160) (by decide),
              ptsToUninit_add (addr := e.spF + 0x128#64 + 8#64 + 32#64) (m := 8) (n := 152) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        have h2 : ptsToUninit (e.spF + 0x128#64) 200 =
            (ptsToUninit (e.spF + 0x128#64) 120 ∗ ptsToUninit (e.spF + 0x1a0#64) 80) := by
          rw [ptsToUninit_add (addr := e.spF + 0x128#64) (m := 120) (n := 80) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        exact h1.symm.trans h2)
      ir_sep_apply (show ptsToUninit (e.spF + 0xa0#64) 136 ⊢ ptsToUninit (e.spF + 0xa0#64) 32 ∗
          ptsToUninit (e.spF + 0xc0#64) 16 ∗ ptsToUninit (e.spF + 0xd0#64) 32 ∗
          ptsToUninit (e.spF + 0xf0#64) 32 ∗ ptsToUninit (e.spF + 0x110#64) 24 by
        rw [ptsToUninit_add (addr := e.spF + 0xa0#64) (m := 32) (n := 104) (by decide),
            ptsToUninit_add (addr := e.spF + 0xa0#64 + 32#64) (m := 16) (n := 88) (by decide),
            ptsToUninit_add (addr := e.spF + 0xa0#64 + 32#64 + 16#64) (m := 32) (n := 56) (by decide),
            ptsToUninit_add (addr := e.spF + 0xa0#64 + 32#64 + 16#64 + 32#64) (m := 32) (n := 24) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl)
      -- Borrow msgBs for SignalMessage::try_from (call 6)
      ir_sep_apply (optVecHeapOwn_borrow m.Block capMsg ptrMsg msgBs)
      ir_exists allocMsg; ir_pure_left ⟨hcw_m, hle_m, h63_m, hnz_m, hbnd_m, hbs_m⟩
      ir_steps
      ir_call (abiCallSpecSret 2 0 (signalMessageTryFromSpec m.Heap m.Block (e.spF + 0x128#64) ptrMsg .full msgBs pa sa e.smPhys e.smSlots e.smStack))
      · ir_exists pa_sm; ir_exists sa_sm; ir_pure_left ⟨hpa_sm, hsa_sm⟩
        ir_sep_apply (optVecHeapOwn_close_borrow m.Block capMsg ptrMsg allocMsg msgBs hcw_m hle_m h63_m hnz_m hbnd_m)
        cases htry_sm : SignalMessage.tryFrom protoSignalCodec msgBs with
        | error errSm =>
          dsimp only [SignalMessageResultOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
          rw [show (296 : BitVec 64) + 8#64 = 0x130#64 by decide, show (296 : BitVec 64) + 56#64 = 0x160#64 by decide]
          ir_exists tail64; ir_pure_left ⟨_, ht64⟩
          ir_sep_apply (speOwn_unpack48 (block := m.Block) (err := errSm) (e.spF + 0x130#64) (e.sretPtr + 8#64)
            (add_off_bd (tot := 248) e.hsret (by omega)))
          ir_exists raw48; ir_pure_left ⟨hraw48, _⟩
          ir_steps; ir_branch hb_sm
          swap; · exfalso; revert hb_sm; decide
          ir_enter
          ir_sep_apply (show ptsToUninit e.sretPtr 248 ⊢ ptsToUninit e.sretPtr 8 ∗ ptsToUninit (e.sretPtr + 8#64) 16 ∗
              ptsToUninit (e.sretPtr + 24#64) 16 ∗ ptsToUninit (e.sretPtr + 40#64) 16 ∗ ptsToUninit (e.sretPtr + 56#64) 192 by
            rw [ptsToUninit_add (addr := e.sretPtr) (m := 8) (n := 240) (by decide),
                ptsToUninit_add (addr := e.sretPtr + 8#64) (m := 16) (n := 224) (by decide),
                ptsToUninit_add (addr := e.sretPtr + 8#64 + 16#64) (m := 16) (n := 208) (by decide),
                ptsToUninit_add (addr := e.sretPtr + 8#64 + 16#64 + 16#64) (m := 16) (n := 192) (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl)
          ir_materialize_uninit (e.sretPtr + 56#64), tail192, ht192
          have hrec48_pack :
              (ptsToU64 e.sretPtr .full 18446744073709551615#64 ∗
               ptsTo (e.sretPtr + 8#64) .full (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE (raw48.take 16) 0)) 0)) ∗
               ptsTo (e.sretPtr + 24#64) .full (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE ((raw48.drop 16).take 16) 0)) 0)) ∗
               ptsTo (e.sretPtr + 40#64) .full (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE (raw48.drop 32) 0)) 0)) ∗
               (ptsTo (e.sretPtr + 8#64) .full raw48 -∗ DefsLayout.SignalProtocolErrorAnyOwn m.Block (e.sretPtr + 8#64) .full) ∗
               ptsTo (e.sretPtr + 56#64) .full tail192) ⊢
              PreKeySignalMessageOptOwn m.Block e.sretPtr none := by
            have hl16 : ∀ (xs : List (BitVec 8)), xs.length = 16 →
                leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE xs 0)) 0) = xs := by
              intro xs hxs
              rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := xs) (off := 0) (by omega),
                  List.drop_zero, List.take_of_length_le (by omega)]
              rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := xs) (off := 0) (by omega),
                  List.drop_zero, List.take_of_length_le (by omega)]
            rw [hl16 _ (by simp [hraw48]), hl16 _ (by simp [hraw48]), hl16 _ (by simp [hraw48])]
            have hj1 := (ptsTo_append (addr := e.sretPtr + 24#64) (dq := .full)
              (bs1 := (raw48.drop 16).take 16) (bs2 := raw48.drop 32) (by simp [hraw48])).symm
            rw [show ((raw48.drop 16).take 16).length = 16 by simp [hraw48],
                show (e.sretPtr + 24#64) + 16#64 = e.sretPtr + 40#64 by bv_omega,
                show (raw48.drop 16).take 16 ++ raw48.drop 32 = raw48.drop 16 by
                  rw [← List.drop_drop (i := 16) (j := 16) (l := raw48), List.take_append_drop]] at hj1
            have hj2 := (ptsTo_append (addr := e.sretPtr + 8#64) (dq := .full)
              (bs1 := raw48.take 16) (bs2 := raw48.drop 16) (by simp [hraw48])).symm
            rw [show (raw48.take 16).length = 16 by simp [hraw48],
                show (e.sretPtr + 8#64) + 16#64 = e.sretPtr + 24#64 by bv_omega, List.take_append_drop] at hj2
            refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 e.sretPtr .full vecNoneNicheWord ∗
              (ptsTo (e.sretPtr + 8#64) .full (raw48.take 16) ∗ (ptsTo (e.sretPtr + 24#64) .full ((raw48.drop 16).take 16) ∗
               ptsTo (e.sretPtr + 40#64) .full (raw48.drop 32))) ∗
              (ptsTo (e.sretPtr + 8#64) .full raw48 -∗ DefsLayout.SignalProtocolErrorAnyOwn m.Block (e.sretPtr + 8#64) .full) ∗
              ptsTo (e.sretPtr + 56#64) .full tail192) ?_
            rw [hj1, hj2]; exact pack_sret_none_wand e.hsret ht192
          have hp_none := pksmParse_none_of_sm_err hlo' hhi' hdec hbk hik hmsg hsid hkyb hdes_bk hdes_ik htry_sm
          have hOut : (PreKeySignalMessageOptOwn m.Block e.sretPtr none ∗
              (ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗ e.PostRest)) ∗ m.Heap e.paOut e.saOut ⊢ e.PostBody := by
            rw [← hp_none]; exact Entails.trans (by sep_perm) (e.hPostOut e.paOut e.saOut (Nat.le_refl _) (Nat.le_refl _))
          cases hkOpt : kyberPayloadOf pOut.kyberPreKeyId pOut.kyberCiphertext with
          | none =>
            dsimp only [OptBoxSliceRegOwn]; ir_pure_left hkp0; subst hkp0
            ir_steps; ir_branch hb_k
            swap; · exfalso; revert hb_k; decide
            ir_sep_apply hrec48_pack
            dsimp only [PksmBaseKeySpillVDec]
            ir_alloca_reclaim (e.spF + 12#64), 68, [4, 4, 4, 4, 4, 8, 8, 4, 4, 8, 4, 4, 8]
            ir_alloca_reclaim (e.spF + 0x60#64), 400, [8, 1, 7, 4, 2, 2, 7, 1, 32, 16, 16, 16, 32, 32, 24, 8, 48, 64, 80]
            ir_sep_apply (m.Heap_mono (by omega : e.paOut ≤ pa_sm) (by omega : e.saOut ≤ sa_sm))
            exact IRReachesExit.conseq (by sep_perm) (pksm_b155_cleanup3 (ptrMsg := ptrMsg) (ptrBk := ptrBk) e hOut)
          | some kp =>
            dsimp only [OptBoxSliceRegOwn]
            ir_sep_apply boxSliceRetOwn_ptr_ne_zero; ir_pure_left hkp_nz
            ir_steps; ir_branch hb_k
            · exfalso; rw [beq_iff_eq] at hb_k; exact hkp_nz hb_k
            · ir_sep_apply hrec48_pack
              dsimp only [PksmBaseKeySpillVDec]
              ir_alloca_reclaim (e.spF + 12#64), 68, [4, 4, 4, 4, 4, 8, 8, 4, 4, 8, 4, 4, 8]
              ir_alloca_reclaim (e.spF + 0x60#64), 400, [8, 1, 7, 4, 2, 2, 7, 1, 32, 16, 16, 16, 32, 32, 24, 8, 48, 64, 80]
              ir_sep_apply (m.Heap_mono (by omega : e.paOut ≤ pa_sm) (by omega : e.saOut ≤ sa_sm))
              exact IRReachesExit.conseq (by sep_perm) (pksm_b152_cleanup_kyber (kp := kp) (ptrMsg := ptrMsg) (ptrBk := ptrBk) e hOut)
        | ok inner =>
          dsimp only
          have hunp := unpack_signalMessage_8_112 m.Block inner inner.addresses (e.spF + 0x128#64) e.sretPtr (by have := e.hsret; omega)
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at hunp
          ir_sep_apply hunp
          ir_exists pqCap; ir_exists raw112; ir_pure_left ⟨hpq63, hraw112⟩
          ir_steps; ir_branch hb_sm
          · exfalso
            rw [show (AtomSep.addPState (BitVec.ofNat 64 pqCap) 1#64).z = (BitVec.ofNat 64 pqCap + 1#64 == 0#64) from
              AtomSep.conditionHolds_EQ_addPState _ _] at hb_sm
            rw [add1_eq_zero_of_lt63 hpq63] at hb_sm; cases hb_sm
          · ir_sep_apply (forget_u64 (e.spF + 0x128#64) (BitVec.ofNat 64 pqCap))
            ir_sep_apply (show (ptsToUninit (e.spF + 0x110#64) 24 ∗ ptsToUninit (e.spF + 0x128#64) 8) ⊢
                ptsToUninit (e.spF + 0x110#64) 32 by
              rw [show e.spF + 0x128#64 = (e.spF + 0x110#64) + 24#64 by bv_omega]
              exact uninit_merge (e.spF + 0x110#64) 24 8 (by decide))
            have hparse_ok := pksmParse_some_of_ok hlo' hhi' hdec hbk hik hmsg hsid hkyb hdes_bk hdes_ik htry_sm
            have hb142 := b142_clone_and_pack e pOut baseKey idKey inner raw112 sid kpkVal pkVal msgBs.length pqCap pa_sm sa_sm
              capBk ptrBk capIk ptrIk capMsg ptrMsg kyberPtr kyberLen
              b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
              hbs_eq hraw112 hkpk_v hpk_v (by omega) (by omega) hparse_ok
            dsimp only [AtomSep.Pure.readSlice] at hb142
            simp only [List.drop_zero] at hb142
            rw [show e.spF + (160 : BitVec 64) + (16 : BitVec 64) = e.spF + 176#64 by bv_omega]
            exact IRReachesExit.conseq (by sep_perm) hb142
      · exact ⟨e.spF + 0x128#64, ptrMsg, .full, msgBs, pa, sa, hmsg_le, rfl⟩
      · exact ⟨by bv_omega, rfl, rfl, hmsg_lt32, by have := e.hspF_al; have := e.hsp608; bv_omega, h128_120, hbs_m, by omega, by omega⟩
  · exact ⟨e.spF + 0x128#64, ptrIk, .full, ikBs, rfl⟩
  · exact ⟨by bv_omega, rfl, rfl, hik_lt63, h128_48, hbs_ik⟩

/-! ## 6. Required Fields, `PublicKey::deserialize`, `kyberOk`, & `B83` Dispatch (`B83`, `B92..B139`) -/

private theorem pksm_b117_kyber {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmPostEnv ctx m) (pOut : ProtoPreKeySignalMessage)
    (bkBs ikBs msgBs : List (BitVec 8)) (baseKey : PublicKey)
    (sid kpkVal pkVal regVal : BitVec 32) (pa sa : Nat)
    (capKct ptrKct lenKct capBk ptrBk capIk ptrIk capMsg ptrMsg : BitVec 64)
    (hdec : decodeProto e.protoBs = some pOut) (hpb : PksmFieldsBounded (e.vb :: e.protoBs).length pOut)
    (hbk : pOut.baseKey = some bkBs) (hik : pOut.identityKey = some ikBs)
    (hmsg : pOut.message = some msgBs) (hsid : pOut.signedPreKeyId = some sid)
    (hdes_bk : PublicKey.deserialize bkBs = .ok baseKey)
    (hkpk_v : ∀ k, pOut.kyberPreKeyId = some k → kpkVal = k)
    (hpk_v : ∀ v, pOut.preKeyId = some v → pkVal = v)
    (hreg_v : ∀ v, pOut.registrationId = some v → regVal = v)
    (hkct_len : ∀ v, pOut.kyberCiphertext = some v → lenKct = BitVec.ofNat 64 v.length)
    (hpa : pksmPostPhys (e.vb :: e.protoBs).length + e.smPhys + e.paOut ≤ pa)
    (hsa : pksmPostSlots + e.smSlots + e.saOut ≤ sa) :
    IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 117
      [.i64 capKct, .i64 (e.vb.zeroExtend 64), .i64 ptrKct, .i64 e.sretPtr,
       .i64 ptrIk, .i64 capMsg, .i64 capIk, .i64 e.slicePtr,
       .i64 (BitVec.ofNat 64 (e.vb :: e.protoBs).length), .i64 capBk]
      (Pksm3bRO pl ∗ ptsToUninit (e.spF + 12#64) 4 ∗
        ptsToU32 (e.spF + 0x10#64) .full kpkVal ∗ ptsToU32 (e.spF + 0x14#64) .full (optU32Tag pOut.preKeyId) ∗
        ptsToU32 (e.spF + 0x18#64) .full pkVal ∗ ptsToU32 (e.spF + 0x1c#64) .full sid ∗
        ptsToU64 (e.spF + 0x20#64) .full (BitVec.ofNat 64 msgBs.length) ∗ ptsToU64 (e.spF + 0x28#64) .full lenKct ∗
        ptsToU32 (e.spF + 0x30#64) .full (optU32Tag pOut.registrationId) ∗ ptsToU32 (e.spF + 0x34#64) .full regVal ∗
        ptsToU64 (e.spF + 0x38#64) .full (BitVec.ofNat 64 ikBs.length) ∗ ptsToUninit (e.spF + 0x40#64) 4 ∗
        ptsToU32 (e.spF + 0x44#64) .full (optU32Tag pOut.kyberPreKeyId) ∗ ptsToU64 (e.spF + 0x48#64) .full (BitVec.ofNat 64 bkBs.length) ∗
        ptsToU64 (e.spF + 0x50#64) .full ptrBk ∗ ptsToU64 (e.spF + 0x58#64) .full ptrMsg ∗
        ptsToUninit (e.spF + 0x60#64) 200 ∗ ptsToU8 (e.spF + 0x128#64) .full 0#8 ∗
        ptsTo (e.spF + 0x129#64) .full baseKey.bytes.toList ∗ ptsToUninit (e.spF + 0x149#64) 167 ∗
        ptsToUninit e.sretPtr 248 ∗ ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗
        SomeCleanupVecOwn m.Block capBk ptrBk ∗ OptVecHeapOwn m.Block capIk ptrIk (some ikBs) ∗
        OptVecHeapOwn m.Block capMsg ptrMsg (some msgBs) ∗ OptVecHeapOwn m.Block capKct ptrKct pOut.kyberCiphertext ∗
        m.Heap pa sa ∗ e.PostRest) := by
  have hlo' : ¬ (e.vb >>> 4 < preKyberVersion) := fun h => e.hlo ((vb_lt_48_iff e.vb).mpr h)
  have hhi' : ¬ (currentVersion < e.vb >>> 4) := fun h => e.hhi ((vb_gt_79_iff e.vb).mpr h)
  have hlen_ne0 : (e.vb :: e.protoBs).length ≠ 0 := by simp
  rcases list_len32_expand baseKey.bytes.toList_length with
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
     b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, hbs_eq⟩
  ir_enter
  rw [hbs_eq]
  -- Split spF + 0x60 (200B) for baseKey spill stores
  ir_sep_apply (show ptsToUninit (e.spF + 0x60#64) 200 ⊢ ptsToUninit (e.spF + 0x60#64) 8 ∗
      ptsToUninit (e.spF + 0x68#64) 1 ∗ ptsToUninit (e.spF + 0x69#64) 7 ∗ ptsToUninit (e.spF + 0x70#64) 4 ∗
      ptsToUninit (e.spF + 0x74#64) 2 ∗ ptsToUninit (e.spF + 0x76#64) 2 ∗ ptsToUninit (e.spF + 0x78#64) 4 ∗
      ptsToUninit (e.spF + 0x7c#64) 3 ∗ ptsToUninit (e.spF + 0x7f#64) 1 ∗ ptsToUninit (e.spF + 0x80#64) 168 by
    rw [ptsToUninit_add (addr := e.spF + 0x60#64) (m := 8) (n := 192) (by decide),
        ptsToUninit_add (addr := e.spF + 0x60#64 + 8#64) (m := 1) (n := 191) (by decide),
        ptsToUninit_add (addr := e.spF + 0x60#64 + 8#64 + 1#64) (m := 7) (n := 184) (by decide),
        ptsToUninit_add (addr := e.spF + 0x60#64 + 8#64 + 1#64 + 7#64) (m := 4) (n := 180) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [ptsToUninit_add (addr := e.spF + 0x74#64) (m := 2) (n := 178) (by decide),
        ptsToUninit_add (addr := e.spF + 0x74#64 + 2#64) (m := 2) (n := 176) (by decide),
        ptsToUninit_add (addr := e.spF + 0x74#64 + 2#64 + 2#64) (m := 4) (n := 172) (by decide),
        ptsToUninit_add (addr := e.spF + 0x74#64 + 2#64 + 2#64 + 4#64) (m := 3) (n := 169) (by decide),
        ptsToUninit_add (addr := e.spF + 0x74#64 + 2#64 + 2#64 + 4#64 + 3#64) (m := 1) (n := 168) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl)
  -- Step ops 0..17 up to overlapping store at spF + 0x7b
  ir_steps
  -- Merge spF + 0x78 ([b0,b1,b2] ++ [b3,b4,b5,b6]) after branching on hkpk
  have h78_join : (ptsTo (e.spF + 0x78#64) .full [b0, b1, b2] ∗
      ptsTo (e.spF + 0x7b#64) .full [b3, b4, b5, b6]) ⊢
      ptsTo (e.spF + 0x78#64) .full [b0, b1, b2, b3, b4, b5, b6] := by
    have j := (ptsTo_append (addr := e.spF + 0x78#64) (dq := .full) (bs1 := [b0, b1, b2]) (bs2 := [b3, b4, b5, b6]) (by simp)).symm
    rw [show ([b0, b1, b2] : List (BitVec 8)).length = 3 from rfl, show (e.spF + 0x78#64) + 3#64 = e.spF + 0x7b#64 by bv_omega] at j
    exact Entails.of_eq j
  have hspill_pack : (ptsToU32 (e.spF + 0x0c#64) .full (b7.zeroExtend 32) ∗
      ptsToU32 (e.spF + 0x44#64) .full (b8.zeroExtend 32) ∗
      ptsToU64 (e.spF + 0x48#64) .full (word64OfBytesLE [b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30] 0) ∗
      ptsToU64 (e.spF + 0x60#64) .full (word64OfBytesLE [b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30] 8) ∗
      ptsToU8 (e.spF + 0x68#64) .full (BitVec.truncate 8 (BitVec.zeroExtend 32 b31)) ∗
      ptsToU32 (e.spF + 0x70#64) .full (word32OfBytesLE [b9, b10, b11, b12] 0) ∗
      AtomSep.ptsToU16 (e.spF + 0x74#64) .full (BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE [b13, b14] 0))) ∗
      ptsTo (e.spF + 0x78#64) .full (List.take 3 (leBytes32 (word32OfBytesLE [b0, b1, b2, b3] 0))) ∗
      ptsToU32 (e.spF + 12#64 + BitVec.ofInt 64 111) .full (word32OfBytesLE [b3, b4, b5, b6] 0)) ⊢
      PksmBaseKeySpillVDec e.spF b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 := by
    dsimp only [PksmBaseKeySpillVDec, ptsToU64, ptsToU32, AtomSep.ptsToU16, ptsToU8]
    rw [show e.spF + 12#64 + BitVec.ofInt 64 111 = e.spF + 0x7b#64 by bv_omega,
        show BitVec.truncate 8 (BitVec.zeroExtend 32 b31) = b31 by bv_omega,
        show BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE [b13, b14] 0)) = word16OfBytesLE [b13, b14] 0 by bv_omega,
        AtomSep.Pure.leBytes64_word64OfBytesLE (xs := [b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30]) (off := 0) (by simp),
        AtomSep.Pure.leBytes64_word64OfBytesLE (xs := [b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30]) (off := 8) (by simp),
        AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b9, b10, b11, b12]) (off := 0) (by simp),
        AtomSep.Pure.leBytes16_word16OfBytesLE (xs := [b13, b14]) (off := 0) (by simp),
        AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b0, b1, b2, b3]) (off := 0) (by simp),
        AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b3, b4, b5, b6]) (off := 0) (by simp)]
    dsimp only [List.take, List.drop]
    sep_rw [h78_join]; sep_perm
  have hbds0 := pksm_post_heap_bounds (bsLen := (e.vb :: e.protoBs).length) [] (Nat.zero_le _)
  -- Branch on pOut.kyberPreKeyId (optU32Tag == 1)
  cases hkpk : pOut.kyberPreKeyId with
  | none =>
    dsimp only [optU32Tag]; ir_branch hb_kpk
    swap; · exfalso; revert hb_kpk; decide
    ir_sep_apply (optVecHeapOwn_info m.Block capKct ptrKct pOut.kyberCiphertext)
    ir_pure_left hinfo; ir_enter
    rcases hinfo with ⟨hkct, rfl⟩ | ⟨kctBs, capK, hkct, rfl, _, hcap63⟩
    · rw [hkct]
      ir_branch hb_niche
      swap; · exfalso; revert hb_niche; decide
      -- B138: kyberPreKeyId = none, kyberCiphertext = none => check version >= 4 (vb >= 0x40)
      ir_enter
      by_cases hv4 : ¬ (e.vb >>> 4 ≤ preKyberVersion)
      · have hge64 : 64#32 ≤ e.vb.zeroExtend 32 := (vb_ge_64_iff e.hlo e.hhi).mpr hv4
        have hcs : (AtomSep.subPState (BitVec.truncate 32 (e.vb.zeroExtend 64)) 0x40#32).c = true := by
          revert hge64; generalize e.vb = b; revert b; decide
        ir_branch hb_v4
        · -- B149: err54 (version >= 4 requires kyber!)
          have hkyb_f : kyberOk (e.vb >>> 4) pOut = false := by
            unfold kyberOk; simp [hkpk, hkct, hv4]
          have hp_none := pksmParse_none_of_kyber_false hlo' hhi' hdec hbk hik hmsg hsid hkyb_f
          ir_sep_apply (optVecHeapOwn_some_to_cleanup m.Block capMsg ptrMsg msgBs)
          ir_sep_apply (optVecHeapOwn_some_to_cleanup m.Block capIk ptrIk ikBs)
          ir_sep_apply (show OptVecHeapOwn m.Block vecNoneNicheWord ptrKct none ⊢ emp by
            dsimp only [OptVecHeapOwn]; exact pure_sepConj_elim_left fun _ => Entails.rfl)
          ir_alloca_reclaim (e.spF + 12#64), 68, [4, 4, 4, 4, 4, 8, 8, 4, 4, 8, 4, 4, 8]
          ir_alloca_reclaim (e.spF + 0x60#64), 400, [8, 1, 7, 4, 2, 2, 3, 4, 1, 168, 1, 32, 167]
          exact IRReachesExit.conseq (by sep_perm) (pksm_b149_err54 (ptrMsg := ptrMsg) (ptrBk := ptrBk) (pa := pa) (sa := sa) e (by omega) (by omega) hp_none)
        · exfalso; rw [hcs] at hb_v4; cases hb_v4
      · have hv4' : e.vb >>> 4 ≤ preKyberVersion := Classical.not_not.mp hv4
        have hlt64 : ¬ (64#32 ≤ e.vb.zeroExtend 32) := fun h => hv4 ((vb_ge_64_iff e.hlo e.hhi).mp h)
        have hcs : (AtomSep.subPState (BitVec.truncate 32 (e.vb.zeroExtend 64)) 0x40#32).c = false := by
          revert hlt64; generalize e.vb = b; revert b; decide
        ir_branch hb_v4
        · exfalso; rw [hcs] at hb_v4; cases hb_v4
        · -- B139 → B140 (kyber = none, pre-kyber version)
          have hkyb_t : kyberOk (e.vb >>> 4) pOut = true := by unfold kyberOk; simp [hkpk, hkct, hv4']
          ir_enter
          ir_alloca_reclaim (e.spF + 0x80#64), 368, [168, 1, 32, 167]
          ir_sep_apply (forget_u32 (e.spF + 0x44#64) 0#32)
          ir_sep_apply (forget_u64 (e.spF + 0x48#64) (BitVec.ofNat 64 bkBs.length))
          ir_sep_apply (forget_u64 (e.spF + 0x28#64) lenKct)
          ir_sep_apply (show OptVecHeapOwn m.Block vecNoneNicheWord ptrKct none ⊢ emp by
            dsimp only [OptVecHeapOwn]; exact pure_sepConj_elim_left fun _ => Entails.rfl)
          ir_sep_apply (pksm3bRO_elim pl)
          simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.headD]
          ir_steps
          try simp only [show BitVec.truncate 32 (BitVec.zeroExtend 64 (b7.zeroExtend 32)) = b7.zeroExtend 32 by bv_omega,
            show BitVec.truncate 32 (BitVec.zeroExtend 64 (b8.zeroExtend 32)) = b8.zeroExtend 32 by bv_omega]
          have hkyb_own : emp ⊢ OptBoxSliceRegOwn m.Block 0#64 ptrKct (kyberPayloadOf pOut.kyberPreKeyId pOut.kyberCiphertext) := by
            rw [hkpk, hkct]; dsimp only [kyberPayloadOf, OptBoxSliceRegOwn]; exact pure_sepConj_intro_left rfl Entails.rfl
          ir_sep_apply hkyb_own
          have hpa' : mallocPhysCost (e.vb :: e.protoBs).length + e.smPhys + e.paOut ≤ pa := by
            simp only [hlen_ne0, ↓reduceIte] at hbds0; omega
          have hsa' : mallocSlotsCost (e.vb :: e.protoBs).length + e.smSlots + e.saOut ≤ sa := by
            simp only [hlen_ne0, ↓reduceIte] at hbds0; omega
          ir_sep_apply hspill_pack
          exact IRReachesExit.conseq (by sep_perm)
            (pksm_b140_ik_sm e pOut bkBs ikBs msgBs baseKey sid kpkVal pkVal regVal pa sa
              capBk ptrBk capIk ptrIk capMsg ptrMsg 0#64 ptrKct
              b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
              hbs_eq hdec hpb hbk hik hmsg hsid hkyb_t hdes_bk hkpk_v hpk_v hreg_v hpa' hsa')
    · rw [hkct]
      ir_branch hb_niche
      · exfalso
        rw [show (AtomSep.addPState (BitVec.ofNat 64 capK) 1#64).z = _ from AtomSep.conditionHolds_EQ_addPState _ _,
            add1_eq_zero_of_lt63 hcap63] at hb_niche; cases hb_niche
      · -- B123: err68 (kyberPreKeyId = none, kyberCiphertext = some)
        have hkyb_f : kyberOk (e.vb >>> 4) pOut = false := by unfold kyberOk; simp [hkpk, hkct]
        have hp_none := pksmParse_none_of_kyber_false hlo' hhi' hdec hbk hik hmsg hsid hkyb_f
        ir_sep_apply (optVecHeapOwn_some_to_cleanup m.Block capMsg ptrMsg msgBs)
        ir_sep_apply (optVecHeapOwn_some_to_cleanup m.Block capIk ptrIk ikBs)
        ir_sep_apply (optVecHeapOwn_to_cleanup m.Block (BitVec.ofNat 64 capK) ptrKct (some kctBs))
        ir_alloca_reclaim (e.spF + 12#64), 68, [4, 4, 4, 4, 4, 8, 8, 4, 4, 8, 4, 4, 8]
        ir_alloca_reclaim (e.spF + 0x60#64), 400, [8, 1, 7, 4, 2, 2, 3, 4, 1, 168, 1, 32, 167]
        exact IRReachesExit.conseq (by sep_perm) (pksm_b123_err68 (ptrMsg := ptrMsg) (ptrBk := ptrBk) (pa := pa) (sa := sa) e (by omega) (by omega) hp_none)
  | some kpkId =>
    dsimp only [optU32Tag]; ir_branch hb_kpk
    · exfalso; revert hb_kpk; decide
    ir_sep_apply (optVecHeapOwn_info m.Block capKct ptrKct pOut.kyberCiphertext)
    ir_pure_left hinfo; ir_enter
    rcases hinfo with ⟨hkct, rfl⟩ | ⟨kctBs, capK, hkct, rfl, _, hcap63⟩
    · rw [hkct]
      ir_branch hb_niche
      · -- B123: err68 (kyberPreKeyId = some, kyberCiphertext = none)
        have hkyb_f : kyberOk (e.vb >>> 4) pOut = false := by unfold kyberOk; simp [hkpk, hkct]
        have hp_none := pksmParse_none_of_kyber_false hlo' hhi' hdec hbk hik hmsg hsid hkyb_f
        ir_sep_apply (optVecHeapOwn_some_to_cleanup m.Block capMsg ptrMsg msgBs)
        ir_sep_apply (optVecHeapOwn_some_to_cleanup m.Block capIk ptrIk ikBs)
        ir_sep_apply (optVecHeapOwn_to_cleanup m.Block vecNoneNicheWord ptrKct none)
        ir_alloca_reclaim (e.spF + 12#64), 68, [4, 4, 4, 4, 4, 8, 8, 4, 4, 8, 4, 4, 8]
        ir_alloca_reclaim (e.spF + 0x60#64), 400, [8, 1, 7, 4, 2, 2, 3, 4, 1, 168, 1, 32, 167]
        exact IRReachesExit.conseq (by sep_perm) (pksm_b123_err68 (ptrMsg := ptrMsg) (ptrBk := ptrBk) (pa := pa) (sa := sa) e (by omega) (by omega) hp_none)
      · exfalso; revert hb_niche; decide
    · rw [hkct]
      ir_branch hb_niche
      · exfalso
        rw [show (AtomSep.addPState (BitVec.ofNat 64 capK) 1#64).z = _ from AtomSep.conditionHolds_EQ_addPState _ _,
            add1_eq_zero_of_lt63 hcap63] at hb_niche; cases hb_niche
      · -- B119: Vec::into_boxed_slice (call 15) → B140
        have hkyb_t : kyberOk (e.vb >>> 4) pOut = true := by unfold kyberOk; simp [hkpk, hkct]
        have hkct_le : kctBs.length ≤ (e.vb :: e.protoBs).length := hpb.1 kctBs hkct
        have hkct_max : kctBs.length ≤ MAX_MALLOC_REQ := by have := e.hbs32; unfold MAX_MALLOC_REQ; omega
        have hbds := pksm_post_heap_bounds kctBs hkct_le; simp only [hlen_ne0, ↓reduceIte] at hbds
        ir_enter
        ir_alloca_reclaim (e.spF + 0x80#64), 368, [168, 1, 32, 167]
        ir_sep_apply (forget_u32 (e.spF + 0x44#64) 1#32)
        ir_sep_apply (forget_u64 (e.spF + 0x48#64) (BitVec.ofNat 64 bkBs.length))
        ir_sep_apply (show ptsToUninit (e.spF + 0x80#64) 368 ⊢ ptsToUninit (e.spF + 0x80#64) 168 ∗
            ptsToUninit (e.spF + 0x128#64) 16 ∗ ptsToUninit (e.spF + 0x138#64) 8 ∗ ptsToUninit (e.spF + 0x140#64) 176 by
          rw [ptsToUninit_add (addr := e.spF + 0x80#64) (m := 168) (n := 200) (by decide),
              ptsToUninit_add (addr := e.spF + 0x80#64 + 168#64) (m := 16) (n := 184) (by decide),
              ptsToUninit_add (addr := e.spF + 0x80#64 + 168#64 + 16#64) (m := 8) (n := 176) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl)
        ir_steps
        rw [hkct_len kctBs hkct]
        have hrep_vec := repack_rustVecU8_from_heapOwn m.Block (hdr := e.spF + 0x128#64) (capW := BitVec.ofNat 64 capK)
          (ptrW := ptrKct) (bs := kctBs) (add_off_bd (tot := 608) e.hsp608 (by omega))
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrep_vec
        ir_sep_apply hrep_vec
        ir_call (abiCallSpec 1 2 (vecIntoBoxedSliceBudgetSpec m.Heap m.Block (e.spF + 0x128#64) kctBs pa sa (m.freeStackNeed.max (Nat.max 64 m.reallocStackNeed))))
        · ir_exists pa_b; ir_exists sa_b; ir_pure_left ⟨hpa_b, hsa_b⟩
          ir_steps
          ir_sep_apply (forget_u64 (e.spF + 0x28#64) (BitVec.ofNat 64 kctBs.length))
          ir_sep_apply (pksm3bRO_elim pl)
          ir_sep_apply (show (ptsToUninit (e.spF + 0x80#64) 168 ∗ ptsToUninit (e.spF + 0x128#64) 24 ∗ ptsToUninit (e.spF + 0x140#64) 176) ⊢
              ptsToUninit (e.spF + 0x80#64) 368 by
            apply Entails.of_eq; symm
            rw [ptsToUninit_add (addr := e.spF + 0x80#64) (m := 168) (n := 200) (by decide),
                ptsToUninit_add (addr := e.spF + 0x80#64 + 168#64) (m := 24) (n := 176) (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
  )
          have hkp_eq : kyberPayloadOf pOut.kyberPreKeyId pOut.kyberCiphertext = some { preKeyId := kpkId, ciphertext := kctBs } := by
            simp [kyberPayloadOf, hkpk, hkct]
          simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.headD,
            show ∀ x : BitVec 32, BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x from fun _ => by bv_omega]
          ir_sep_apply hspill_pack
          exact IRReachesExit.conseq (by rw [hkp_eq]; dsimp only [OptBoxSliceRegOwn]; sep_perm)
            (pksm_b140_ik_sm e pOut bkBs ikBs msgBs baseKey sid kpkVal pkVal regVal pa_b sa_b
              capBk ptrBk capIk ptrIk capMsg ptrMsg r0 r1
              b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
              hbs_eq hdec hpb hbk hik hmsg hsid hkyb_t hdes_bk hkpk_v hpk_v hreg_v (by omega) (by omega))
        · exact ⟨e.spF + 0x128#64, kctBs, pa, sa, rfl⟩
        · exact ⟨by bv_omega, hkct_max, by omega, by omega⟩

private theorem pksm_b92_decode_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmPostEnv ctx m) (pOut : ProtoPreKeySignalMessage) (pa sa : Nat)
    (capKct ptrKct lenKct capBk ptrBk lenBk capIk ptrIk lenIk capMsg ptrMsg lenMsg : BitVec 64)
    (regVal pkVal sidVal kpkVal : BitVec 32)
    (hdec : decodeProto e.protoBs = some pOut) (hpb : PksmFieldsBounded (e.vb :: e.protoBs).length pOut)
    (hkct_len : ∀ v, pOut.kyberCiphertext = some v → lenKct = BitVec.ofNat 64 v.length)
    (hbk_len : ∀ v, pOut.baseKey = some v → lenBk = BitVec.ofNat 64 v.length)
    (hik_len : ∀ v, pOut.identityKey = some v → lenIk = BitVec.ofNat 64 v.length)
    (hmsg_len : ∀ v, pOut.message = some v → lenMsg = BitVec.ofNat 64 v.length)
    (hreg_v : ∀ v, pOut.registrationId = some v → regVal = v)
    (hpk_v : ∀ v, pOut.preKeyId = some v → pkVal = v)
    (hsid_v : ∀ v, pOut.signedPreKeyId = some v → sidVal = v)
    (hkpk_v : ∀ v, pOut.kyberPreKeyId = some v → kpkVal = v)
    (hpa : pksmPostPhys (e.vb :: e.protoBs).length + e.smPhys + e.paOut ≤ pa)
    (hsa : pksmPostSlots + e.smSlots + e.saOut ≤ sa) :
    IRReachesExit pksmTryFromIR e.callees (fun _ => e.spF + 12#64) e.irPost e.irTailPost e.exitHook 92
      [.i64 capKct, .i64 capBk, .i64 ptrKct, .i64 e.sretPtr, .i64 ptrMsg, .i64 ptrBk,
       .i64 capIk, .i64 capMsg, .i64 ptrIk, .i64 (e.vb.zeroExtend 64), .i64 e.slicePtr,
       .i64 (BitVec.ofNat 64 (e.vb :: e.protoBs).length)]
      (Pksm3bRO pl ∗ ptsToUninit (e.spF + 12#64) 284 ∗
        ptsToU64 (e.spF + 0x128#64) .full capKct ∗ ptsToU64 (e.spF + 0x130#64) .full ptrKct ∗ ptsToU64 (e.spF + 0x138#64) .full lenKct ∗
        ptsToU64 (e.spF + 0x140#64) .full capBk ∗ ptsToU64 (e.spF + 0x148#64) .full ptrBk ∗ ptsToU64 (e.spF + 0x150#64) .full lenBk ∗
        ptsToU64 (e.spF + 0x158#64) .full capIk ∗ ptsToU64 (e.spF + 0x160#64) .full ptrIk ∗ ptsToU64 (e.spF + 0x168#64) .full lenIk ∗
        ptsToU64 (e.spF + 0x170#64) .full capMsg ∗ ptsToU64 (e.spF + 0x178#64) .full ptrMsg ∗ ptsToU64 (e.spF + 0x180#64) .full lenMsg ∗
        ptsToU32 (e.spF + 0x188#64) .full (optU32Tag pOut.registrationId) ∗ ptsToU32 (e.spF + 0x18c#64) .full regVal ∗
        ptsToU32 (e.spF + 0x190#64) .full (optU32Tag pOut.preKeyId) ∗ ptsToU32 (e.spF + 0x194#64) .full pkVal ∗
        ptsToU32 (e.spF + 0x198#64) .full (optU32Tag pOut.signedPreKeyId) ∗ ptsToU32 (e.spF + 0x19c#64) .full sidVal ∗
        ptsToU32 (e.spF + 0x1a0#64) .full (optU32Tag pOut.kyberPreKeyId) ∗ ptsToU32 (e.spF + 0x1a4#64) .full kpkVal ∗
        ptsToUninit (e.spF + 0x1a8#64) 72 ∗
        ptsToUninit e.sretPtr 248 ∗ ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗
        OptVecHeapOwn m.Block capKct ptrKct pOut.kyberCiphertext ∗ OptVecHeapOwn m.Block capBk ptrBk pOut.baseKey ∗
        OptVecHeapOwn m.Block capIk ptrIk pOut.identityKey ∗ OptVecHeapOwn m.Block capMsg ptrMsg pOut.message ∗
        m.Heap pa sa ∗ e.PostRest) := by
  have hlo' : ¬ (e.vb >>> 4 < preKyberVersion) := fun h => e.hlo ((vb_lt_48_iff e.vb).mpr h)
  have hhi' : ¬ (currentVersion < e.vb >>> 4) := fun h => e.hhi ((vb_gt_79_iff e.vb).mpr h)
  have h128_48 : (e.spF + 0x128#64).toNat + 48 ≤ 2 ^ 64 := add_off_bd (tot := 608) e.hsp608 (by omega)
  have h128_40 : (e.spF + 0x128#64).toNat + 40 ≤ 2 ^ 64 := by omega
  ir_sep_apply (optVecHeapOwn_info m.Block capKct ptrKct pOut.kyberCiphertext)
  ir_pure_left hinfo_k
  have hne2 := add2_ne_zero_of_opt (hinfo_k.imp And.right fun ⟨_, c, _, hcw, _, h63⟩ => ⟨c, hcw, h63⟩)
  ir_enter; ir_branch hb92
  · -- B97: load all proto words + store speTagBaseWord+2 at spF+0x128
    ir_sep_apply (optVecHeapOwn_info m.Block capBk ptrBk pOut.baseKey); ir_pure_left hinfo_bk
    ir_enter
    have hp188 := ptsToU32_pair_eq (e.spF + 0x188#64) (optU32Tag pOut.registrationId) regVal
    have hp190 := ptsToU32_pair_eq (e.spF + 0x190#64) (optU32Tag pOut.preKeyId) pkVal
    have hp198 := ptsToU32_pair_eq (e.spF + 0x198#64) (optU32Tag pOut.signedPreKeyId) sidVal
    have hp1a0 := ptsToU32_pair_eq (e.spF + 0x1a0#64) (optU32Tag pOut.kyberPreKeyId) kpkVal
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp188 hp190 hp198 hp1a0
    ir_sep_rw [hp188, hp190, hp198, hp1a0]
    ir_steps
    rcases hinfo_bk with ⟨hbk, rfl⟩ | ⟨bkBs, capB, hbk, rfl, _, h63B⟩
    · rw [hbk]
      ir_branch hb_bk
      · -- B105: missing baseKey
        ir_alloca_reclaim (e.spF + 12#64), 484, [284, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 72]
        ir_sep_apply (show OptVecHeapOwn m.Block vecNoneNicheWord ptrBk none ⊢ emp by
          dsimp only [OptVecHeapOwn]; exact pure_sepConj_elim_left fun _ => Entails.rfl)
        ir_sep_apply (optVecHeapOwn_to_cleanup m.Block capKct ptrKct pOut.kyberCiphertext)
        ir_sep_apply (optVecHeapOwn_to_cleanup m.Block capIk ptrIk pOut.identityKey)
        ir_sep_apply (optVecHeapOwn_to_cleanup m.Block capMsg ptrMsg pOut.message)
        ir_sep_apply (m.Heap_mono (by omega : e.paOut ≤ pa) (by omega : e.saOut ≤ sa))
        have hp_none := pksmParse_none_of_missing hlo' hhi' hdec (Or.inl hbk)
        exact IRReachesExit.conseq (by sep_perm) (pksm_b105_missing_bk e hp_none)
      · exfalso; revert hb_bk; decide
    · rw [hbk]
      ir_branch hb_bk
      · exfalso
        rw [show (AtomSep.addPState (BitVec.ofNat 64 capB) 1#64).z = _ from AtomSep.conditionHolds_EQ_addPState _ _,
            add1_eq_zero_of_lt63 h63B] at hb_bk; cases hb_bk
      -- B98: spill fields into spF + 0x10..0x58, call drop_glue<SPE> (9), check identityKey
      ir_enter
      ir_alloca_reclaim (e.spF + 0x130#64), 40, [8, 8, 8, 8, 8]
      ir_alloca_reclaim (e.spF + 0x158#64), 152, [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 72]
      ir_sep_apply (show ptsToUninit (e.spF + 12#64) 284 ⊢ ptsToUninit (e.spF + 12#64) 4 ∗
          ptsToUninit (e.spF + 0x10#64) 8 ∗ ptsToUninit (e.spF + 0x18#64) 8 ∗ ptsToUninit (e.spF + 0x20#64) 16 ∗
          ptsToUninit (e.spF + 0x30#64) 8 ∗ ptsToUninit (e.spF + 0x38#64) 8 ∗ ptsToUninit (e.spF + 0x40#64) 4 ∗
          ptsToUninit (e.spF + 0x44#64) 4 ∗ ptsToUninit (e.spF + 0x48#64) 16 ∗ ptsToUninit (e.spF + 0x58#64) 8 ∗
          ptsToUninit (e.spF + 0x60#64) 200 by
        rw [ptsToUninit_add (addr := e.spF + 12#64) (m := 4) (n := 280) (by decide),
            ptsToUninit_add (addr := e.spF + 12#64 + 4#64) (m := 8) (n := 272) (by decide),
            ptsToUninit_add (addr := e.spF + 12#64 + 4#64 + 8#64) (m := 8) (n := 264) (by decide),
            ptsToUninit_add (addr := e.spF + 12#64 + 4#64 + 8#64 + 8#64) (m := 16) (n := 248) (by decide),
            ptsToUninit_add (addr := e.spF + 12#64 + 4#64 + 8#64 + 8#64 + 16#64) (m := 8) (n := 240) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [ptsToUninit_add (addr := e.spF + 0x38#64) (m := 8) (n := 232) (by decide),
            ptsToUninit_add (addr := e.spF + 0x38#64 + 8#64) (m := 4) (n := 228) (by decide),
            ptsToUninit_add (addr := e.spF + 0x38#64 + 8#64 + 4#64) (m := 4) (n := 224) (by decide),
            ptsToUninit_add (addr := e.spF + 0x38#64 + 8#64 + 4#64 + 4#64) (m := 16) (n := 208) (by decide),
            ptsToUninit_add (addr := e.spF + 0x38#64 + 8#64 + 4#64 + 4#64 + 16#64) (m := 8) (n := 200) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl)
      ir_materialize_uninit (e.spF + 0x130#64), p40_1, hp40_1
      ir_steps
      ir_call (abiCallSpec 1 1 (dropGlueSpeCopySpec (e.spF + 0x128#64) 2 p40_1))
      · ir_sep_apply (uninit_split (e.spF + 0x128#64) 8 40 (by decide))
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        ir_sep_apply (optVecHeapOwn_info m.Block capIk ptrIk pOut.identityKey); ir_pure_left hinfo_ik
        ir_steps
        have hu_lo := w64_lo_u32_pair
        have hu_hi := w64_hi_u32_pair
        have htr_z : ∀ x : BitVec 32, BitVec.truncate 32 (x.zeroExtend 64) = x := by intro x; bv_omega
        simp only [hu_lo, hu_hi, htr_z]
        have split_pair : ∀ (p : BitVec 64) (a b : BitVec 32),
            ptsToU64 p .full (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) =
            (ptsToU32 p .full a ∗ ptsToU32 (p + 4#64) .full b) := by
          intro p a b; dsimp only [ptsToU64]; rw [pack_u32_pair_le64, ← ptsToU32_pair_eq]
        -- Check pOut.identityKey
        rcases hinfo_ik with ⟨hik, rfl⟩ | ⟨ikBs, capI, hik, rfl, _, h63I⟩
        · rw [hik]
          ir_branch hb_ik
          · -- B109: missing identityKey
            ir_alloca_reclaim (e.spF + 12#64), 68, [4, 8, 8, 8, 8, 8, 8, 4, 4, 8]
            ir_alloca_reclaim (e.spF + 0x60#64), 400, [200, 8, 40, 152]
            ir_sep_apply (show OptVecHeapOwn m.Block vecNoneNicheWord ptrIk none ⊢ emp by
              dsimp only [OptVecHeapOwn]; exact pure_sepConj_elim_left fun _ => Entails.rfl)
            ir_sep_apply (optVecHeapOwn_some_to_cleanup m.Block (BitVec.ofNat 64 capB) ptrBk bkBs)
            ir_sep_apply (optVecHeapOwn_to_cleanup m.Block capKct ptrKct pOut.kyberCiphertext)
            ir_sep_apply (optVecHeapOwn_to_cleanup m.Block capMsg ptrMsg pOut.message)
            ir_sep_apply (m.Heap_mono (by omega : e.paOut ≤ pa) (by omega : e.saOut ≤ sa))
            have hp_none := pksmParse_none_of_missing hlo' hhi' hdec (Or.inr (Or.inl hik))
            rw [show e.spF + (OfNat.ofNat 72 + OfNat.ofNat 8) = e.spF + 80#64 by bv_omega]
            exact IRReachesExit.conseq (by sep_perm) (pksm_b109_missing_ik (ptrMsg := ptrMsg) (ptrBk := ptrBk) e hp_none)
          · exfalso; revert hb_ik; decide
        · rw [hik]
          ir_branch hb_ik
          · exfalso
            rw [show (AtomSep.addPState (BitVec.ofNat 64 capI) 1#64).z = _ from AtomSep.conditionHolds_EQ_addPState _ _,
                add1_eq_zero_of_lt63 h63I] at hb_ik; cases hb_ik
          -- B99: call drop_glue<SPE> (9), check message
          ir_sep_rw [split_pair (e.spF + 0x10#64) kpkVal (optU32Tag pOut.preKeyId),
            split_pair (e.spF + 0x18#64) pkVal sidVal,
            split_pair (e.spF + 0x30#64) (optU32Tag pOut.registrationId) regVal]
          simp only [BitVec.add_assoc,
            show (72 : BitVec 64) + 8 = 80 from rfl,
            show (32 : BitVec 64) + 8 = 40 from rfl,
            show (296 : BitVec 64) + 8 = 304 from rfl,
            show (16 : BitVec 64) + 4 = 20 from rfl,
            show (24 : BitVec 64) + 4 = 28 from rfl,
            show (48 : BitVec 64) + 4 = 52 from rfl]
          ir_enter
          ir_materialize_uninit (e.spF + 0x130#64), p40_2, hp40_2
          ir_call (abiCallSpec 1 1 (dropGlueSpeCopySpec (e.spF + 0x128#64) 2 p40_2))
          · ir_sep_apply (uninit_split (e.spF + 0x128#64) 8 40 (by decide))
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
            ir_sep_apply (optVecHeapOwn_info m.Block capMsg ptrMsg pOut.message); ir_pure_left hinfo_msg
            ir_steps
            rcases hinfo_msg with ⟨hmsg, rfl⟩ | ⟨msgBs, capM, hmsg, rfl, _, h63M⟩
            · rw [hmsg]
              ir_branch hb_msg
              · -- B115 → B131: missing message
                ir_enter
                ir_sep_apply (uninit_split e.sretPtr 16 232 (by decide))
                ir_materialize_uninit (e.sretPtr + 16#64), tail232, ht232
                dsimp only [Pksm3bRO]
                rw [← pksm_sym30 e, ← pksm_sym31 e, ← pksm_sym32 e, ← pksm_sym33 e]; ir_steps
                ir_sep_apply (pack_cst16_560_sret (block := m.Block) e.hsret ht232)
                ir_sep_apply (drop_ro4 (e.callees.symAddr 30) (e.callees.symAddr 31) (e.callees.symAddr 32) (e.callees.symAddr 33))
                ir_alloca_reclaim (e.spF + 12#64), 68, [4, 4, 4, 4, 4, 8, 8, 4, 4, 8, 4, 4, 8]
                ir_alloca_reclaim (e.spF + 0x58#64), 408, [8, 200, 8, 40, 152]
                ir_sep_apply (show OptVecHeapOwn m.Block vecNoneNicheWord ptrMsg none ⊢ emp by
                  dsimp only [OptVecHeapOwn]; exact pure_sepConj_elim_left fun _ => Entails.rfl)
                ir_sep_apply (optVecHeapOwn_some_to_cleanup m.Block (BitVec.ofNat 64 capB) ptrBk bkBs)
                ir_sep_apply (optVecHeapOwn_some_to_cleanup m.Block (BitVec.ofNat 64 capI) ptrIk ikBs)
                ir_sep_apply (optVecHeapOwn_to_cleanup m.Block capKct ptrKct pOut.kyberCiphertext)
                ir_sep_apply (m.Heap_mono (by omega : e.paOut ≤ pa) (by omega : e.saOut ≤ sa))
                have hp_none := pksmParse_none_of_missing hlo' hhi' hdec (Or.inr (Or.inr (Or.inl hmsg)))
                have hOut : (PreKeySignalMessageOptOwn m.Block e.sretPtr none ∗
                    (ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗ e.PostRest)) ∗ m.Heap e.paOut e.saOut ⊢ e.PostBody := by
                  rw [← hp_none]; exact Entails.trans (by sep_perm) (e.hPostOut e.paOut e.saOut (Nat.le_refl _) (Nat.le_refl _))
                exact IRReachesExit.conseq (by sep_perm) (pksm_b131_cleanup3 (ptrBk := ptrBk) e hOut)
              · exfalso; revert hb_msg; decide
            · rw [hmsg]
              ir_branch hb_msg
              · exfalso
                rw [show (AtomSep.addPState (BitVec.ofNat 64 capM) 1#64).z = _ from AtomSep.conditionHolds_EQ_addPState _ _,
                    add1_eq_zero_of_lt63 h63M] at hb_msg; cases hb_msg
              -- B100: call drop_glue<SPE> (9), check signedPreKeyId
              ir_enter
              ir_materialize_uninit (e.spF + 0x130#64), p40_3, hp40_3
              ir_call (abiCallSpec 1 1 (dropGlueSpeCopySpec (e.spF + 0x128#64) 2 p40_3))
              · ir_sep_apply (uninit_split (e.spF + 0x128#64) 8 40 (by decide))
                simp only [BitVec.add_assoc, BitVec.reduceAdd]
                ir_steps
                cases hsid : pOut.signedPreKeyId with
                | none =>
                  dsimp only [optU32Tag]; ir_branch hb_sid
                  · -- B116 → B129: missing signedPreKeyId
                    ir_enter
                    ir_sep_apply (uninit_split e.sretPtr 16 232 (by decide))
                    ir_materialize_uninit (e.sretPtr + 16#64), tail232, ht232
                    dsimp only [Pksm3bRO]
                    rw [← pksm_sym30 e, ← pksm_sym31 e, ← pksm_sym32 e, ← pksm_sym33 e]; ir_steps
                    ir_sep_apply (pack_cst16_560_sret (block := m.Block) e.hsret ht232)
                    ir_sep_apply (drop_ro4 (e.callees.symAddr 30) (e.callees.symAddr 31) (e.callees.symAddr 32) (e.callees.symAddr 33))
                    ir_alloca_reclaim (e.spF + 12#64), 68, [4, 4, 4, 4, 4, 8, 8, 4, 4, 8, 4, 4, 8]
                    ir_alloca_reclaim (e.spF + 0x58#64), 408, [8, 200, 8, 40, 152]
                    ir_sep_apply (optVecHeapOwn_some_to_cleanup m.Block (BitVec.ofNat 64 capB) ptrBk bkBs)
                    ir_sep_apply (optVecHeapOwn_some_to_cleanup m.Block (BitVec.ofNat 64 capI) ptrIk ikBs)
                    ir_sep_apply (optVecHeapOwn_some_to_cleanup m.Block (BitVec.ofNat 64 capM) ptrMsg msgBs)
                    ir_sep_apply (optVecHeapOwn_to_cleanup m.Block capKct ptrKct pOut.kyberCiphertext)
                    ir_sep_apply (m.Heap_mono (by omega : e.paOut ≤ pa) (by omega : e.saOut ≤ sa))
                    have hp_none := pksmParse_none_of_missing hlo' hhi' hdec (Or.inr (Or.inr (Or.inr hsid)))
                    have hOut : (PreKeySignalMessageOptOwn m.Block e.sretPtr none ∗
                        (ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗ e.PostRest)) ∗ m.Heap e.paOut e.saOut ⊢ e.PostBody := by
                      rw [← hp_none]; exact Entails.trans (by sep_perm) (e.hPostOut e.paOut e.saOut (Nat.le_refl _) (Nat.le_refl _))
                    exact IRReachesExit.conseq (by sep_perm) (pksm_b129_cleanup4 (Out := PreKeySignalMessageOptOwn m.Block e.sretPtr none ∗ (ptsTo e.slicePtr e.dqSlice (e.vb :: e.protoBs) ∗ e.PostRest)) (ptrBk := ptrBk) e hOut)
                  · exfalso; revert hb_sid; decide
                | some sid =>
                  dsimp only [optU32Tag]; ir_branch hb_sid
                  · exfalso; revert hb_sid; decide
                  -- B101: call drop_glue<SPE> (9), then PublicKey::deserialize (5)
                  ir_enter
                  ir_materialize_uninit (e.spF + 0x130#64), p40_4, hp40_4
                  ir_call (abiCallSpec 1 1 (dropGlueSpeCopySpec (e.spF + 0x128#64) 2 p40_4))
                  · ir_sep_apply (uninit_split (e.spF + 0x128#64) 40 8 (by decide))
                    ir_sep_apply (show (ptsToUninit ((e.spF + 0x128#64) + 40#64) 8 ∗ ptsToUninit (e.spF + 0x158#64) 152) ⊢
                        ptsToUninit (e.spF + 0x150#64) 160 by
                      rw [show (e.spF + 0x128#64) + 40#64 = e.spF + 0x150#64 by bv_omega,
                          show e.spF + 0x158#64 = (e.spF + 0x150#64) + 8#64 by bv_omega]
                      exact uninit_merge (e.spF + 0x150#64) 8 152 (by decide))
                    ir_sep_apply (optVecHeapOwn_borrow m.Block (BitVec.ofNat 64 capB) ptrBk bkBs)
                    ir_exists allocBk; ir_pure_left ⟨hcw_b, hle_b, h63_b, hnz_b, hbnd_b, hbs_b⟩
                    rw [hbk_len bkBs hbk, hik_len ikBs hik, hmsg_len msgBs hmsg, hsid_v sid hsid]
                    have hbk_lt63 : bkBs.length < 2 ^ 63 := Nat.lt_of_le_of_lt (hpb.2.1 bkBs hbk) (Nat.lt_trans e.hbs32 (by decide))
                    ir_steps
                    ir_call (abiCallSpecSret 2 0 (publicKeyDeserializeSpec (e.spF + 0x128#64) ptrBk .full bkBs))
                    · ir_sep_apply (optVecHeapOwn_close_borrow m.Block (BitVec.ofNat 64 capB) ptrBk allocBk bkBs hcw_b hle_b h63_b hnz_b hbnd_b)
                      have hcases : (∃ baseKey, PublicKey.deserialize bkBs = .ok baseKey) ∨
                          ∃ err, PublicKey.deserialize bkBs = .error err ∧
                            (err = .noKeyTypeIdentifier ∨ (∃ t, err = .badKeyType t) ∨ (∃ n, err = .badKeyLength n)) :=
                        match deser_cases bkBs with
                        | .inl h => .inl h
                        | .inr (.inl h) => .inr ⟨_, h, .inl rfl⟩
                        | .inr (.inr (.inl ⟨t, h⟩)) => .inr ⟨_, h, .inr (.inl ⟨t, rfl⟩)⟩
                        | .inr (.inr (.inr ⟨n, h⟩)) => .inr ⟨_, h, .inr (.inr ⟨n, rfl⟩)⟩
                      rcases hcases with ⟨baseKey, hdes_ok⟩ | ⟨err, herr, hsh⟩
                      · rw [hdes_ok]; dsimp only [CurvePubKeyResultOwn, PublicKeyAt]; ir_exists pad7; ir_pure_left ⟨_, hp7⟩; ir_pure_left _
                        simp only [BitVec.add_assoc]
                        ir_steps; ir_branch hb_des
                        swap; · exfalso; revert hb_des; decide
                        ir_sep_apply (forget_ptsTo (e.spF + 0x149#64) pad7 7 hp7)
                        ir_sep_apply (show (ptsToUninit (e.spF + 0x149#64) 7 ∗ ptsToUninit (e.spF + 0x150#64) 160) ⊢
                            ptsToUninit (e.spF + 0x149#64) 167 by
                          rw [show e.spF + 0x150#64 = (e.spF + 0x149#64) + 7#64 by bv_omega]
                          exact uninit_merge (e.spF + 0x149#64) 7 160 (by decide))
                        exact IRReachesExit.conseq (by sep_perm)
                          (pksm_b117_kyber e pOut bkBs ikBs msgBs baseKey sid kpkVal pkVal regVal pa sa
                            capKct ptrKct lenKct (BitVec.ofNat 64 capB) ptrBk (BitVec.ofNat 64 capI) ptrIk
                            (BitVec.ofNat 64 capM) ptrMsg hdec hpb hbk hik hmsg hsid hdes_ok
                            hkpk_v hpk_v hreg_v hkct_len hpa hsa)
                      · rw [herr]; ir_sep_apply (curve_err_tag_peek (e.spF + 0x128#64) _ hsh)
                        ir_steps; ir_branch hb_des
                        · exfalso; revert hb_des; decide
                        ir_sep_apply (show (ptsToU8 (e.spF + 0x128#64) .full 1#8 ∗ (ptsToU8 (e.spF + 0x128#64) .full 1#8 -∗ CurvePubKeyResultOwn (e.spF + 0x128#64) .full (.error err))) ⊢ CurvePubKeyResultOwn (e.spF + 0x128#64) .full (.error err) by rw [AtomSep.sepConj_comm]; exact sepImp_mp _ _)
                        ir_sep_apply (pksm3bRO_elim pl)
                        ir_sep_apply (optVecHeapOwn_some_to_cleanup m.Block (BitVec.ofNat 64 capI) ptrIk ikBs)
                        ir_sep_apply (optVecHeapOwn_some_to_cleanup m.Block (BitVec.ofNat 64 capM) ptrMsg msgBs)
                        ir_sep_apply (optVecHeapOwn_to_cleanup m.Block capKct ptrKct pOut.kyberCiphertext)
                        ir_sep_apply (m.Heap_mono (by omega : e.paOut ≤ pa) (by omega : e.saOut ≤ sa))
                        ir_alloca_reclaim (e.spF + 12#64), 68, [4, 4, 4, 4, 4, 8, 8, 4, 4, 8, 4, 4, 8]
                        have hp_none := pksmParse_none_of_deser_err hlo' hhi' hdec hbk hik hmsg hsid herr
                        exact IRReachesExit.conseq (by sep_perm) (pksm_b102_deser_err (ptrMsg := ptrMsg) (ptrBk := ptrBk) e hsh hp_none)
                    · exact ⟨e.spF + 0x128#64, ptrBk, .full, bkBs, rfl⟩
                    · exact ⟨by bv_omega, rfl, rfl, hbk_lt63, h128_40, hbs_b⟩
                  · exact ⟨e.spF + 0x128#64, 2, p40_4, rfl⟩
                  · exact ⟨by bv_omega, h128_48, by decide, by decide, hp40_4⟩
              · exact ⟨e.spF + 0x128#64, 2, p40_3, rfl⟩
              · exact ⟨by bv_omega, h128_48, by decide, by decide, hp40_3⟩
          · exact ⟨e.spF + 0x128#64, 2, p40_2, rfl⟩
          · exact ⟨by bv_omega, h128_48, by decide, by decide, hp40_2⟩
      · exact ⟨e.spF + 0x128#64, 2, p40_1, rfl⟩
      · exact ⟨by bv_omega, h128_48, by decide, by decide, hp40_1⟩
  · exfalso; rw [hne2] at hb92; cases hb92

/-! ## 7. Machine-Level Lifting (`pksm_join_at_474`) -/

private def pksmBi83 : VDec.Lift.FnBlockInHint :=
  { spOff := (-608),
    symLocs := [(.gpr 29#5, .entrySp (-96)),
      (.slot 0, .savedD .d8), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30),
      (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26),
      (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23),
      (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20),
      (.slot 13, .savedCallee .x19)],
    ssaLocs := [(.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 27#5, .i64),
      (.gpr 21#5, .i64), (.gpr 20#5, .i64)],
    hasFlags := false, dSaved := 0xfe#8 }

private def pksmLayout0 : VDec.Lift.FrameLayout :=
  { frameSize := 608, maxCalleeStack := 0, regions := pksmLayoutRegions, stackArgsBytes := 0 }

private theorem pksm_bi83_eq : pksmTryFromHints.blockIns[83]? = some pksmBi83 := by decide
private theorem pksm_mb83_eq :
    pksmTryFromMachCFG.blocks[83]? = some GeneratedLean.VDec.PksmTryFromDecomp.pksmTryFrom_blk_83 := by decide
private theorem pksm_layout_eq : pksmTryFromHints.layout = pksmLayout0 := by decide
private theorem pksm_layout_fs : pksmTryFromHints.layout.frameSize = 608 := by rw [pksm_layout_eq]; rfl
private theorem pksm_layout_regs : pksmTryFromHints.layout.regions = pksmLayoutRegions := by rw [pksm_layout_eq]; rfl
private theorem pksm_layout_alloca0 :
    (VDec.Lift.FrameLayout.allocaOffAux 0 pksmTryFromHints.layout.regions).getD 0 = 12 := by
  rw [pksm_layout_eq]; decide
private theorem pksm_fn_alloca0 : irFnAlloca0 pksmTryFromIR = true := by decide

private def pksmInit83 : FnLiftState × List VDec.IR.Ty :=
  (initFnBlockState pksmLayout0 pksmBi83).get (by decide)
private def pksmSt83 : FnLiftState := pksmInit83.1
private def pksmPt83 : List VDec.IR.Ty := pksmInit83.2

private theorem pksm_init83_eq (subStack : Nat) :
    initFnBlockState { pksmTryFromHints.layout with maxCalleeStack := subStack } pksmBi83 =
      some (pksmSt83, pksmPt83) := by
  rw [pksm_layout_eq]; change initFnBlockState pksmLayout0 pksmBi83 = some pksmInit83; exact (Option.some_get _).symm

private theorem pksm_st83_slots : pksmSt83.slots = pksmCalleeSlots := by decide
private theorem pksm_st83_nextId : pksmSt83.nextId = 5 := by decide
private theorem pksm_st83_spOff : pksmSt83.spOff = -608 := by decide
private theorem pksm_st83_dSaved : pksmSt83.dSaved = 0xfe#8 := by decide
private theorem pksm_st83_flags : pksmSt83.flags = none := by decide

private theorem pksm_b83_fnStateRel (pl : LinkPlacement) (subStack : Nat)
    (rb0 r : MachineRegs) (spF sretPtr slicePtr errPtr : BitVec 64) (bsLen : Nat) (verByte : BitVec 8)
    (hsp0 : rb0.sp.toNat % 16 = 0) (h608_sp : 608 ≤ rb0.sp.toNat) (hspF : rb0.sp - 608#64 = spF)
    (hregs : PksmPostLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte) (hx24 : r.x24 = errPtr) :
    FnStateRel pl { pksmTryFromHints.layout with maxCalleeStack := subStack } rb0 pksmSt83
      [.i64 errPtr, .i64 sretPtr, .i64 (verByte.zeroExtend 64), .i64 slicePtr, .i64 (BitVec.ofNat 64 bsLen)].reverse
      r (pl.atomAddr pksmTryFromAtom.id) := by
  rw [pksm_layout_eq]
  rcases hregs with ⟨hsp, hx29, hx19, hx20, hx21, hx27, hsimd⟩
  have hspec83 := VDec.Lift.initFnBlockState_spec (pksm_init83_eq 0)
  refine {
    depth := hspec83.1
    vdepth := hspec83.2.1
    slots_len := by rw [pksm_st83_slots]; rfl
    len_eq := by rw [pksm_st83_nextId]; rfl
    sp_bound := h608_sp
    sp_align := hsp0
    sp_eq := by rw [pksm_st83_spOff, hsp, ← hspF]; bv_omega
    sp_range := by rw [pksm_st83_spOff]; change -(Int.ofNat 608) ≤ (-608) ∧ (-608 : Int) ≤ 0; decide
    sp_off_align := by rw [pksm_st83_spOff]; decide
    d_saved := by rw [pksm_st83_dSaved]; exact simdMask_fe_of_simd9To15 hsimd
    gpr_ok := by
      intro idx sv _ hget; rw [pksm_st83_nextId]
      rcases idx with ⟨k, hk⟩; change pksmSt83.gpr.get k = some sv at hget
      interval_cases k <;> (try (rw [show pksmSt83.gpr.get _ = none from by decide] at hget; cases hget))
      · have hsv : sv = .ssa 1 .i64 := Option.some.inj (hget.symm.trans (by decide))
        subst hsv; refine ⟨by dsimp [VDec.Lift.symValWf]; omega, ?_⟩
        change Val.i64 sretPtr = Val.i64 r.x19; rw [hx19]
      · have hsv : sv = .ssa 4 .i64 := Option.some.inj (hget.symm.trans (by decide))
        subst hsv; refine ⟨by dsimp [VDec.Lift.symValWf]; omega, ?_⟩
        change Val.i64 (BitVec.ofNat 64 bsLen) = Val.i64 r.x20; rw [hx20]
      · have hsv : sv = .ssa 3 .i64 := Option.some.inj (hget.symm.trans (by decide))
        subst hsv; refine ⟨by dsimp [VDec.Lift.symValWf]; omega, ?_⟩
        change Val.i64 slicePtr = Val.i64 r.x21; rw [hx21]
      · have hsv : sv = .ssa 0 .i64 := Option.some.inj (hget.symm.trans (by decide))
        subst hsv; refine ⟨by dsimp [VDec.Lift.symValWf]; omega, ?_⟩
        change Val.i64 errPtr = Val.i64 r.x24; rw [hx24]
      · have hsv : sv = .ssa 2 .i64 := Option.some.inj (hget.symm.trans (by decide))
        subst hsv; refine ⟨by dsimp [VDec.Lift.symValWf]; omega, ?_⟩
        change Val.i64 (verByte.zeroExtend 64) = Val.i64 r.x27; rw [hx27]
      · have hsv : sv = .entrySp (-96) := Option.some.inj (hget.symm.trans (by decide))
        subst hsv; refine ⟨by dsimp [VDec.Lift.symValWf], ?_⟩
        change r.x29 = rb0.sp + BitVec.ofInt 64 (-96); rw [hx29, ← hspF]; bv_omega
    vreg_ok := by
      intro idx id hget; rcases idx with ⟨k, hk⟩; change pksmSt83.vreg.get k = some id at hget
      interval_cases k <;> (rw [show pksmSt83.vreg.get _ = none from by decide] at hget; cases hget)
    slots_wf := by
      intro id sv hget; rw [pksm_st83_slots] at hget; rw [pksm_st83_nextId]
      rcases id with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp [pksmCalleeSlots] at hget <;> subst hget <;> dsimp [VDec.Lift.symValWf]
    flags_ok := by intro id hget; rw [pksm_st83_flags] at hget; cases hget
  }

/-- VDec post-decode pipeline (`B83..B160 -> B96`, `+0x474..+0x51c`) establishing `PksmLoopJoinAt474`. -/
theorem pksm_join_at_474 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx PostRest PostBody : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 : MachineRegs) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (vb : BitVec 8) (protoBs : List (BitVec 8)) (smStack smPhys smSlots paOut saOut : Nat)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hshrink : RdlReallocShrinkOk ctx m)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hsm_ok : ∀ sretSm sliceSm dqSm bsSm paSm saSm, bsSm.length ≤ (vb :: protoBs).length →
      AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx (signalMessageTryFromSpec m.Heap m.Block sretSm sliceSm dqSm bsSm paSm saSm smPhys smSlots smStack))
    (hsp0 : rb0.sp.toNat % 16 = 0) (h608_sp : 608 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64) (hbs32 : (vb :: protoBs).length < 2 ^ 32)
    (hslice_bd : slicePtr.toNat + (vb :: protoBs).length ≤ 2 ^ 64)
    (hlo : ¬ (vb.zeroExtend 32 < 48#32)) (hhi : ¬ (79#32 < vb.zeroExtend 32))
    (hPostOut : ∀ pa sa, paOut ≤ pa → saOut ≤ sa →
      PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse (vb :: protoBs)) ∗
        (ptsTo slicePtr dqSlice (vb :: protoBs) ∗ PostRest) ∗ m.Heap pa sa ⊢ PostBody) :
    PksmLoopJoinAt474 ctx m rb0 (rb0.sp - 608#64) sretPtr slicePtr (slicePtr + 1#64) dqSlice
      (vb :: protoBs).length (pksmSubStackNeed m smStack) vb protoBs
      (pksmPostPhys (vb :: protoBs).length + smPhys + paOut) (pksmPostSlots + smSlots + saOut)
      (ptsTo slicePtr dqSlice [vb] ∗ ptsToUninit sretPtr 248 ∗ PostRest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (608 + pksmSubStackNeed m smStack) ∗ PostBody) := by
  intro r pa sa hregs hpa hsa
  let spF := rb0.sp - 608#64
  have hspF_bd : spF.toNat + 608 ≤ 2 ^ 64 := by dsimp [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp [spF]; bv_omega
  have hrecomb : (ptsTo slicePtr dqSlice [vb] ∗ ptsTo (slicePtr + 1#64) dqSlice protoBs) = ptsTo slicePtr dqSlice (vb :: protoBs) := by
    have h := (ptsTo_append (addr := slicePtr) (dq := dqSlice) (bs1 := [vb]) (bs2 := protoBs) (by simp only [List.length_cons, List.length_nil] at hslice_bd ⊢; omega)).symm
    rwa [show ([vb] : List (BitVec 8)).length = 1 from rfl] at h
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)
  have hro : ctx ⊢ Pksm3bRO pl := pksm3bRO_of_codecs hpl hcodecs
  let subStack := pksmSubStackNeed m smStack
  let hints' : FnHints := { pksmTryFromHints with layout := { pksmTryFromHints.layout with maxCalleeStack := subStack } }
  have hdec' := checkFnDecompiled_withMaxCalleeStack subStack pksmTryFrom_decompiled
  have ⟨hmach, hlift⟩ := Bool.and_eq_true _ _ |>.mp hdec'
  have hdecGot : VDec.Lift.checkFnDecompiledGotAt pksmTryFromAtom pksmTryFromMachCFG hints' pksmTryFromIR .sysv = true :=
    Bool.and_eq_true _ _ |>.mpr ⟨checkFnMachAtom_mono_got hmach, hlift⟩
  have hnoGot : pksmTryFromMachCFG.hasGotRelocs = false := checkFnMachAtom_noGot hmach
  have hall64' : hints'.allBlockIn64 = true := allBlockIn64_withMaxCalleeStack subStack pksmTryFrom_all64
  have hfs' : hints'.layout.frameSize = 608 := pksm_layout_fs
  have hregs' : hints'.layout.regions = pksmLayoutRegions := pksm_layout_regs
  have hab0_eq : (fun _ => spF + 12#64) 0 = allocaBaseOf hints'.layout rb0.sp 0 := by
    unfold allocaBaseOf
    have hoff : (VDec.Lift.FrameLayout.allocaOffAux 0 hints'.layout.regions).getD 0 = 12 := pksm_layout_alloca0
    rw [hfs', hoff, show BitVec.ofNat 64 608 = 608#64 from rfl]
  let env : PksmPostEnv ctx m :=
    ⟨spF, sretPtr, slicePtr, dqSlice, vb, protoBs, smStack, smPhys, smSlots, paOut, saOut,
     PostRest, PostBody, hspF_bd, hspF_al, hsret, hbs32, hslice_bd, hlo, hhi, hPostOut⟩
  have hcalleesSp : CalleeAbiEnvTailSp onExit pksmTryFromAtom pl ctx hints'.layout.maxCalleeStack
      (hints'.layout.frameSize + hints'.layout.maxCalleeStack)
      (rb0.sp - BitVec.ofNat 64 hints'.layout.frameSize) rb0.sp
      pksmTryFromMachCFG.symSigs env.callees pksmTryFromMachCFG.sretSyms .sysv :=
    ((pksmPostCallees_ok m hpl hcore halloc hratchet hlog hrt hm hshrink hlog_align hlog_bnd hsm_ok (Nat.le_refl _)).toTail (Nat.le_add_left _ _)).toSp _ _
  have hinit83 : initFnBlockState hints'.layout pksmBi83 = some (pksmSt83, pksmPt83) := pksm_init83_eq subStack
  have hba83 : blockStackArgs hints'.layout pksmBi83 = some [] := by
    change blockStackArgs { pksmTryFromHints.layout with maxCalleeStack := subStack } pksmBi83 = some []
    rw [pksm_layout_eq]; change blockStackArgs pksmLayout0 pksmBi83 = some []; decide
  have hRetAlloca : ∀ retVals, env.irPost retVals ⊢ |==>
      (VDec.IR.allocasUninit (allocaBaseOf hints'.layout rb0.sp) hints'.layout.allocaSizes 0 ∗
        (if hints'.layout.allocaSizes.isEmpty then env.irPost retVals else env.irTailPost retVals)) := by
    intro _; dsimp only [PksmPostEnv.irPost, PksmPostEnv.irTailPost, hints']
    have hasz : ({ pksmTryFromHints.layout with maxCalleeStack := subStack } : VDec.Lift.FrameLayout).allocaSizes = [484] := by
      rw [pksm_layout_eq]; change pksmLayout0.allocaSizes = [484]; decide
    rw [hasz]; dsimp only [List.isEmpty, VDec.IR.allocasUninit, env]; rw [← hab0_eq]; simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp]; exact bupd_intro _
  have hRetPost : ∀ (rb' : MachineRegs) (retVals : List Val),
      AtomSep.CalleeSavedPreservedFor .sysv rb0 rb' →
      VDec.Lift.valsMatchRetRegs rb' hints'.retRegs retVals →
      (regsOwn rb' ∗ StackBelow rb0.sp (hints'.layout.frameSize + hints'.layout.maxCalleeStack) ∗
        VDec.Lift.stackArgsOwn rb0.sp .full [] ∗
        (if hints'.layout.allocaSizes.isEmpty then env.irPost retVals else env.irTailPost retVals)) ⊢
        |==> (⌜rb0.x30 = rb0.x30⌝ ∗ ∃ₛ rb'', ⌜CalleeSavedPreserved rb0 rb''⌝ ∗
          regsOwn rb'' ∗ StackBelow rb0.sp (608 + subStack) ∗ PostBody) := by
    intro rb' _ hcs _
    have hasz : hints'.layout.allocaSizes = [484] := by dsimp only [hints']; rw [pksm_layout_eq]; change pksmLayout0.allocaSizes = [484]; decide
    rw [hasz, hfs']; dsimp only [List.isEmpty, PksmPostEnv.irTailPost, VDec.Lift.stackArgsOwn, VDec.Lift.stackArgsOwnAux, hints', env]
    simp only [Bool.false_eq_true, ↓reduceIte, emp_sepConj]
    refine Entails.trans ?_ (bupd_intro _)
    refine pure_sepConj_intro_left trivial (Entails.trans ?_ (sepExists_intro _ rb'))
    exact pure_sepConj_intro_left hcs (by sep_perm)
  have hlift_b83 : ∀ (errPtr : BitVec 64) (P : SepProp), r.x24 = errPtr →
      IRReachesExit pksmTryFromIR env.callees (fun _ => spF + 12#64) env.irPost env.irTailPost env.exitHook 83
        [.i64 errPtr, .i64 sretPtr, .i64 (vb.zeroExtend 64), .i64 slicePtr, .i64 (BitVec.ofNat 64 (vb :: protoBs).length)] P →
      Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x474#64)
        (ctx ∗ regsOwn r ∗ StackBelow spF subStack ∗ PksmCalleeSavedArea spF rb0 ∗
          ptsToUninit spF 12 ∗ ptsToUninit (spF + 0x1f8#64) 8 ∗ P)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (608 + subStack) ∗ PostBody) := by
    intro errPtr P hx24 hir
    have hblock := liftFnBlock_reaches_sp
      (onExit := onExit) (pl := pl) (ctx := ctx) (flavor := .sysv)
      (atom := pksmTryFromAtom) (m := pksmTryFromMachCFG) (hints := hints') (fn := pksmTryFromIR)
      (callees := env.callees) (rb0 := rb0) (dq := .full) (stackVals := [])
      (irPost := env.irPost) (irTailPost := env.irTailPost) (exitHook := env.exitHook)
      (finalPost := fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (608 + subStack) ∗ PostBody)
      (bid := 83) (hctx := hcode) (hgot := gotSlotsOk_of_noGot hnoGot) (hdec := hdecGot) (hall64 := hall64')
      (hsp_bound := by rw [hfs']; exact h608_sp) (hcallees := hcalleesSp)
      (hreach := irReachesExit_alloca0_congr hab0_eq pksm_fn_alloca0 hir)
      (hRetAlloca := hRetAlloca) (hRetPost := hRetPost) (hExitHook := fun _ _ _ _ _ _ _ _ _ h => False.elim h)
      (hmb := pksm_mb83_eq) (hbin := pksm_bi83_eq) (hinit := hinit83) (hba := hba83)
      (hrel := pksm_b83_fnStateRel pl subStack rb0 r spF sretPtr slicePtr errPtr (vb :: protoBs).length vb hsp0 h608_sp rfl hregs hx24)
      (hsa := ⟨by dsimp only [hints', VDec.Lift.FrameLayout.numStackArgs]; rw [pksm_layout_eq]; rfl, fun _ _ h => by simp at h⟩)
    have hpc83 : pl.atomAddr pksmTryFromAtom.id + BitVec.ofNat 64 GeneratedLean.VDec.PksmTryFromDecomp.pksmTryFrom_blk_83.startOff =
        pl.atomAddr pksmTryFromAtom.id + 0x474#64 := rfl
    have hpriv := pksm_framePrivateOwn_of_callee (pl := pl) (lay := hints'.layout) (rb0 := rb0)
      (env := [.i64 errPtr, .i64 sretPtr, .i64 (vb.zeroExtend 64), .i64 slicePtr, .i64 (BitVec.ofNat 64 (vb :: protoBs).length)].reverse)
      (nextId := pksmSt83.nextId) (atomBase := pl.atomAddr pksmTryFromAtom.id) hfs' hregs' pksm_st83_slots rfl
    rw [hpc83, hfs', show BitVec.ofNat 64 608 = 608#64 from rfl] at hblock
    exact Reaches.mono_pre (by dsimp only [VDec.Lift.stackArgsOwn, VDec.Lift.stackArgsOwnAux]; sep_rw [hpriv]; sep_perm) hblock
  have h280_296 : (ptsToUninit spF 280 ∗ ptsToUninit (spF + 0x118#64) 16) ⊢ (ptsToUninit spF 12 ∗ ptsToUninit (spF + 12#64) 284) := by
    have h1 : ptsToUninit spF 296 = (ptsToUninit spF 280 ∗ ptsToUninit (spF + 0x118#64) 16) := by
      rw [ptsToUninit_add (addr := spF) (m := 280) (n := 16) (by decide)]
    have h2 : ptsToUninit spF 296 = (ptsToUninit spF 12 ∗ ptsToUninit (spF + 12#64) 284) := by
      rw [ptsToUninit_add (addr := spF) (m := 12) (n := 284) (by decide)]
    rw [← h1, h2]; exact Entails.rfl
  cases hdec : decodeProto protoBs with
  | some pOut =>
    intro hx24_0 hpb
    have hir83 : IRReachesExit pksmTryFromIR env.callees (fun _ => spF + 12#64) env.irPost env.irTailPost env.exitHook 83
        [.i64 0#64, .i64 sretPtr, .i64 (vb.zeroExtend 64), .i64 slicePtr, .i64 (BitVec.ofNat 64 (vb :: protoBs).length)]
        (Pksm3bRO pl ∗ ptsToUninit (spF + 12#64) 284 ∗ PksmProtoFieldsOwn m.Block spF pOut ∗
          ptsToUninit (spF + 0x1a8#64) 72 ∗ ptsToUninit sretPtr 248 ∗ ptsTo slicePtr dqSlice (vb :: protoBs) ∗
          m.Heap pa sa ∗ PostRest) := by
      ir_enter; unfold PksmProtoFieldsOwn
      ir_sep_apply (optVecU8_to_words m.Block (spF + 0x128#64) pOut.kyberCiphertext)
      ir_exists capKct; ir_exists ptrKct; ir_exists lenKct; ir_pure_left ⟨_, hkct_len⟩
      ir_sep_apply (optVecU8_to_words m.Block (spF + 0x140#64) pOut.baseKey)
      ir_exists capBk; ir_exists ptrBk; ir_exists lenBk; ir_pure_left ⟨_, hbk_len⟩
      ir_sep_apply (optVecU8_to_words m.Block (spF + 0x158#64) pOut.identityKey)
      ir_exists capIk; ir_exists ptrIk; ir_exists lenIk; ir_pure_left ⟨_, hik_len⟩
      ir_sep_apply (optVecU8_to_words m.Block (spF + 0x170#64) pOut.message)
      ir_exists capMsg; ir_exists ptrMsg; ir_exists lenMsg; ir_pure_left ⟨_, hmsg_len⟩
      ir_sep_apply (optU32WordAt_to_flat (spF + 0x188#64) .full pOut.registrationId); dsimp only [FlatU32WordAt]
      ir_exists regVal; ir_pure_left ⟨_, hreg_v⟩
      ir_sep_apply (optU32WordAt_to_flat (spF + 0x190#64) .full pOut.preKeyId); dsimp only [FlatU32WordAt]
      ir_exists pkVal; ir_pure_left ⟨_, hpk_v⟩
      ir_sep_apply (optU32WordAt_to_flat (spF + 0x198#64) .full pOut.signedPreKeyId); dsimp only [FlatU32WordAt]
      ir_exists sidVal; ir_pure_left ⟨_, hsid_v⟩
      ir_sep_apply (optU32WordAt_to_flat (spF + 0x1a0#64) .full pOut.kyberPreKeyId); dsimp only [FlatU32WordAt]
      ir_exists kpkVal; ir_pure_left ⟨_, hkpk_v⟩
      simp only [BitVec.add_assoc, ← BitVec.ofNat_eq_ofNat]
      dsimp only [env]; ir_steps; ir_branch hb
      swap; · exfalso; revert hb; decide
      exact IRReachesExit.conseq (by sep_perm)
        (pksm_b92_decode_ok env pOut pa sa capKct ptrKct lenKct capBk ptrBk lenBk capIk ptrIk lenIk
          capMsg ptrMsg lenMsg regVal pkVal sidVal kpkVal hdec hpb hkct_len hbk_len hik_len hmsg_len
          hreg_v hpk_v hsid_v hkpk_v hpa hsa)
    refine Reaches.mono_pre ?_ (hlift_b83 0#64 _ hx24_0 hir83)
    have hctx_ro : ctx ⊢ ctx ∗ Pksm3bRO pl := Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hro)
    sep_rw [hctx_ro, h280_296, Entails.of_eq hrecomb]; sep_perm
  | none =>
    intro hx24_nz pErr
    have hir83 : IRReachesExit pksmTryFromIR env.callees (fun _ => spF + 12#64) env.irPost env.irTailPost env.exitHook 83
        [.i64 r.x24, .i64 sretPtr, .i64 (vb.zeroExtend 64), .i64 slicePtr, .i64 (BitVec.ofNat 64 (vb :: protoBs).length)]
        (Pksm3bRO pl ∗ ptsToUninit (spF + 12#64) 284 ∗ PksmProtoFieldsOwn m.Block spF pErr ∗
          ptsToUninit (spF + 0x1a8#64) 72 ∗ ptsToUninit sretPtr 248 ∗ ptsTo slicePtr dqSlice (vb :: protoBs) ∗
          ProstDecodeErrorBoxOwn m.Block 4 r.x24 ∗ m.Heap pa sa ∗ PostRest) := by
      ir_enter; unfold PksmProtoFieldsOwn
      ir_sep_apply (optVecU8_to_words m.Block (spF + 0x128#64) pErr.kyberCiphertext)
      ir_exists capKct; ir_exists ptrKct; ir_exists lenKct; ir_pure_left _
      ir_sep_apply (optVecU8_to_words m.Block (spF + 0x140#64) pErr.baseKey)
      ir_exists capBk; ir_exists ptrBk; ir_exists lenBk; ir_pure_left _
      ir_sep_apply (optVecU8_to_words m.Block (spF + 0x158#64) pErr.identityKey)
      ir_exists capIk; ir_exists ptrIk; ir_exists lenIk; ir_pure_left _
      ir_sep_apply (optVecU8_to_words m.Block (spF + 0x170#64) pErr.message)
      ir_exists capMsg; ir_exists ptrMsg; ir_exists lenMsg; ir_pure_left _
      ir_sep_apply (optU32WordAt_to_flat (spF + 0x188#64) .full pErr.registrationId); dsimp only [FlatU32WordAt]
      ir_exists regVal; ir_pure_left _
      ir_sep_apply (optU32WordAt_to_flat (spF + 0x190#64) .full pErr.preKeyId); dsimp only [FlatU32WordAt]
      ir_exists pkVal; ir_pure_left _
      ir_sep_apply (optU32WordAt_to_flat (spF + 0x198#64) .full pErr.signedPreKeyId); dsimp only [FlatU32WordAt]
      ir_exists sidVal; ir_pure_left _
      ir_sep_apply (optU32WordAt_to_flat (spF + 0x1a0#64) .full pErr.kyberPreKeyId); dsimp only [FlatU32WordAt]
      ir_exists kpkVal; ir_pure_left _
      simp only [BitVec.add_assoc, ← BitVec.ofNat_eq_ofNat]
      dsimp only [env]; ir_steps; ir_branch hb
      · exfalso; rw [beq_iff_eq] at hb; exact hx24_nz hb
      · -- Reclaim all 484B of alloca0 before entering B84
        ir_sep_apply (optVecHeapOwn_to_cleanup m.Block capKct ptrKct pErr.kyberCiphertext)
        ir_sep_apply (optVecHeapOwn_to_cleanup m.Block capBk ptrBk pErr.baseKey)
        ir_sep_apply (optVecHeapOwn_to_cleanup m.Block capIk ptrIk pErr.identityKey)
        ir_sep_apply (optVecHeapOwn_to_cleanup m.Block capMsg ptrMsg pErr.message)
        ir_sep_apply (m.Heap_mono (by omega : paOut ≤ pa) (by omega : saOut ≤ sa))
        ir_alloca_reclaim (spF + 12#64), 484, [284, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 72]
        exact IRReachesExit.conseq (by sep_perm) (pksm_b84_decode_err env hx24_nz hdec)
    refine Reaches.mono_pre ?_ (hlift_b83 r.x24 _ rfl hir83)
    have hctx_ro : ctx ⊢ ctx ∗ Pksm3bRO pl := Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hro)
    sep_rw [hctx_ro, h280_296, Entails.of_eq hrecomb]; sep_perm

end LibsignalBinary.Proofs.Protocol.CodecsPksm3b
