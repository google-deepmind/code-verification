/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
import ProofLib.IPM
import ProofLib.VDec.V2
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMerge1a
import LibsignalBinary.Proofs.Protocol.SessionMerge1
import LibsignalBinary.Proofs.Protocol.SessionMerge3a
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import GeneratedLean.VDec.ChainMergeDecomp

/-!
# Unified `P031` (`Chain::merge`) VDec V2 Proof & `AbiCallOk` (`Protocol.SessionMerge3`)

Completes `prost::encoding::message::merge::<Chain, &mut &[u8]>` (`P031`, `634` insns) via
`ProofLib.VDec.V2` (`GeneratedLean.VDec.ChainMergeDecomp`), proving unified `chain_merge_unified_ok`
over `ProtoMergeEnv` and `ChainCapMode`, and instantiating `chain_merge_plus128_ok` and
`chain_merge_atom_ok` via `ProtoMergeEnv.ofMallocng`, for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.SessionMerge3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk StackBelow MachineRegs SepProp SepPersistent Dfrac Entails Reaches
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit regsOwn
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
  pure_sepConj_intro_left pure_sepConj_elim_left sepExists_intro sepExists_mono
  sepExists_sepConj_left sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_assoc sepConj_left_comm sepConj_emp emp_sepConj
  pers_eq_self pers_dup_box
)
open AtomSep.ABI.V2 (
  AbiVal CallSig CallSpec FnSpecAt RegLoc AtomVeneersLoaded atomVeneersLoaded_of_noVeneers
  fnSpecAt_of_abiCallOk_ofAbiSpec abiCallOk_of_fnSpecAt_conseq
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey mergeBytes)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx
  decodeVarintSlowSym decodeErrorFromKindSym decodeErrorPushSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord ProstKindNonOwning ProstStackEntry ProstDecodeErrorInnerOwn
  RustVecU8Own ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn
  VecProtoMessageKeyOwn ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  SliceRefOwn prostDecodeErrorFromCallSpec prostDecodeErrorPushCallSpec
  prostPushCapAfter prostPushPhysAfter prostPushSlotsAfter
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProstBufCursorOwn ProstDecodeErr0Own prostDecodeErr0Own_peek_nz
)
open LibsignalBinary.Proofs.Protocol.AllocGrow (growOneChainSym rawVecGrowOneCap)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp ofNat64_toNat)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (
  PROTO_LEN_CAP emptyChainKey emptyMessageKey decodeSubmessageLoop mergeLengthDelimited
  mergeInt32 mergeMessageKeyField mergeChainKeyField mergeChainField mergeChain skipUnknownAt
  chainMergePhys chainMergeSlots decodeKey_some_drop mergeBytes_some_drop
  mergeLengthDelimited_some_drop skipField_some_drop
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (
  ProstDecodeErrLeOwn mergeChainField_some_drop decodeVarint_fast1
  prostDecodeErrLe_of_err0 prostKindNonOwning_of_word
  reloc_protoMessageKey protoMessageKeySliceOwn_append drop_chain
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  ProtocolMergeExtDeps chainMergeAtom chainMergeSubStack chainMergeSpec
  ofNat64_eq_zero_iff freeBlockNoRefundSpec dealloc_no_refund_ok
  prostDecodeErrLe_of_inner0 prostDecodeErrLe_after_push
  decodeKey_none_of_hi32 decodeKey_none_of_wt_ge6 decodeKey_none_of_tag0 decodeKey_some_of_valid
  ptsTo_cons_u8
)
open LibsignalBinary.Proofs.Protocol.SessionMerge3a (
  decodeVarint_len_drop relocAny_mkSlice
  leBytes128_of_len16 leBytes64_of_len8 split_bytes_104 ptsTo_chunks_104 uninit_chunks_104
  madd_104_eq
)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (proto_cap_lt64)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (
  ptsTo_sub_cons_u8 ptsTo_sub_last_u8
  fast1_cursor_advance_u64 slice_varint_cursor_advance_u64
  pack_cursor_u64 pack_empty_vec_u8 decodeKey_none_of_varint_none
)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  genLoopCost genDelimitedCost ChainCapMode exactVecCap exactVecCap_ge_four_of_pos uAllocStack
  VecProtoMessageKeyExactCapOwn ProtoChainModeMksOwn ProtoChainModeOwn protoChainModeOwn_to_own
  protoChainModeOwn_eq pack_chain_mode_fields pack_chain_mode_with_ck
  pack_chain_mode_after_push unpack_chain_mode_for_push
  uSubDecodeVarintSliceSpec uSubDecodeVarintSlowSpec uSubInt32MergeSpec
  uSubBytesMergeSpec uSubSkipFieldSpec uGrow104FreshSpec uGrow104GrowSpec
  ProtoMergeEnv ofMallocng_chainMergeP_eq ofMallocng_chainMergeS_eq uChainMergeSpec
)
open VDec.IR (AllocaId Val)
open VDec.Lift (FrameLayout)
open VDec.V2 (wpBlock)
open GeneratedLean.VDec.ChainMergeDecomp (
  chainMergeMachCFG chainMergeHints chainMergeIR chainMerge_decompiled
)

attribute [local irreducible] chainMergeSubStack

public theorem stackBelow_peek (sp : BitVec 64) (n : Nat) :
    StackBelow sp n ⊢ ⌜n ≤ sp.toNat⌝ ∗ StackBelow sp n := by
  have h := AtomSep.stackBelow_split_bottom (sp := sp) (cap := n) (need := n) (Nat.le_refl n)
  rw [Nat.sub_self, AtomSep.ptsToUninit_zero] at h
  conv_lhs => rw [h]
  sep_frame

/-! ## 1. O(1) V2 CallCfg, `Mod16` Lift Bridge, Context, & Pure Helpers -/

private abbrev g0 : List RegLoc := []
private abbrev g1 : List RegLoc := [.x 0]
private abbrev g2 : List RegLoc := [.x 0, .x 1]
private abbrev g3 : List RegLoc := [.x 0, .x 1, .x 2]
private abbrev g4 : List RegLoc := [.x 0, .x 1, .x 2, .x 3]
private abbrev g5 : List RegLoc := [.x 0, .x 1, .x 2, .x 3, .x 4]

private abbrev cmCfg (pl : LinkPlacement) (mcs : Nat) : VDec.V2.CallCfg :=
  VDec.V2.CallCfg.ofFn pl chainMergeMachCFG chainMergeHints mcs .sysv

private abbrev cmStaticCfg : VDec.V2.CallCfg :=
  { symAddr := fun _ => 0#64
    symSig? := VDec.V2.symSigOfSigs chainMergeMachCFG.symSigs
    maxCalleeStack := 0, maxTailStack := 0
    sretSyms := chainMergeMachCFG.sretSyms
    retCount := chainMergeHints.retRegs.length
    symSimdSig := VDec.Lift.symSimdSigOf chainMergeMachCFG.symSimdSigs
    vretCount := chainMergeHints.retVRegs.length }

private abbrev cmTarget (pl : LinkPlacement) (sym : Nat) : BitVec 64 :=
  match chainMergeMachCFG.symSigs[sym]? with
  | some (.sym s _, _, _) => pl.symAddr s
  | some (.atom id _, _, _) => pl.atomAddr id
  | none => 0#64

private theorem checkCall_cm (pl : LinkPlacement) {mcs sym st : Nat} {aLocs rLocs : List RegLoc}
    (h0 : cmStaticCfg.checkCall (some sym) aLocs.length rLocs.length
      { argLocs := aLocs, retLocs := rLocs, stackNeed := 0 } false 0 0 = true)
    (hle : st ≤ mcs) :
    VDec.V2.arm64V2Arch.checkCall (cmCfg pl mcs) (some sym) aLocs.length rLocs.length
      { argLocs := aLocs, retLocs := rLocs, stackNeed := st } false 0 0 = true := by
  dsimp only [VDec.V2.arm64V2Arch, cmCfg, cmStaticCfg, VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall, CallSig.fitsCall] at h0 ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0 ⊢
  exact ⟨h0.1, ⟨⟨h0.2.1.1, hle⟩, h0.2.2⟩⟩

set_option hygiene false in
local macro "v2_call_c" mcs:term:max sym:num aLocs:ident rLocs:ident abi:term:max hok:term:max " stack " hst:tactic : tactic => `(tactic| (
  have hle_tmp : ($abi).stackNeed ≤ $mcs := ?_
  swap
  $hst
  have hchk_tmp := checkCall_cm pl (mcs := $mcs) (sym := $sym) (aLocs := $aLocs) (rLocs := $rLocs) (st := ($abi).stackNeed) (by decide) hle_tmp
  have hcal_spec_tmp : _ ⊢ AtomSep.ABI.V2.FnSpecAt onExit (cmTarget pl $sym)
      (CallSpec.ofAbiSpec { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $abi) :=
    fnSpecAt_of_abiCallOk_ofAbiSpec (onExit := onExit) { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $hok
  dsimp only [cmTarget, chainMergeMachCFG] at hcal_spec_tmp
  iDestruct (hcal_spec_tmp) with [#hctx] as #hcal_tmp
  wp_call (CallSpec.ofAbiSpec { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $abi)
  clear hle_tmp hchk_tmp hcal_spec_tmp
  dsimp only [CallSpec.ofAbiSpec, g0, g1, g2, g3, g4, g5, CallSig.regsOfVals, RegLoc.write, AbiVal.as64, AtomSep.ABI.V2.writeGpr8]))

private theorem p031_noGot : chainMergeMachCFG.gotTargets = [] := by decide +kernel
private theorem p031_entry0 : chainMergeMachCFG.entryOff = 0 := by decide +kernel
private theorem p031_allocas : chainMergeIR.allocas = [152] := rfl
private theorem p031_entry : chainMergeIR.entry = 0 := rfl
private theorem p031_chkShape :
    VDec.V2.checkFnCallSpecShape chainMergeMachCFG chainMergeHints chainMergeIR g4 g1 = true := by
  decide +kernel

private theorem cm_ab0_bound {ab : AllocaId → BitVec 64}
    (hab : (ab 0).toNat + 152 ≤ Arm64.USER_VA_LIMIT) :
    (ab 0).toNat + 152 ≤ 2 ^ 64 :=
  Nat.le_trans hab (by decide)

private theorem cm_ab0_off_bound {ab : AllocaId → BitVec 64}
    (hab : (ab 0).toNat + 152 ≤ Arm64.USER_VA_LIMIT)
    {off sz : Nat} (h : off + sz ≤ 152) (_hpos : 0 < sz := by omega) :
    (ab 0 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have h152 := cm_ab0_bound hab
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem uninit_join_eq {p q : BitVec 64} {m n : Nat}
    (hq : q = p + BitVec.ofNat 64 m) (h : m + n ≤ 2 ^ 64) :
    (ptsToUninit p m ∗ ptsToUninit q n) = ptsToUninit p (m + n) := by
  subst hq; exact (ptsToUninit_add (addr := p) (m := m) (n := n) h).symm

local macro "close_uninit_split" : tactic => `(tactic| (
  try simp only [← sepConj_assoc]
  repeat' (rw [uninit_join_eq (by bv_omega) (by omega)]; try simp only [Nat.reduceAdd])))

private theorem forget_ptsTo {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst h; exact ptsTo_uninit_of_full p bs

private theorem forget_u64 (p v : BitVec 64) :
    ptsTo p .full (leBytes64 v) ⊢ |==> ptsToUninit p 8 :=
  forget_ptsTo (AtomSep.Pure.leBytes64_length v)

private theorem forget_u32 (p : BitVec 64) (v : BitVec 32) :
    ptsTo p .full (leBytes32 v) ⊢ |==> ptsToUninit p 4 :=
  forget_ptsTo (AtomSep.Pure.leBytes32_length v)

private theorem forget_sliceRef (p d : BitVec 64) (len : Nat) :
    SliceRefOwn p d len ⊢ |==> ptsToUninit p 16 := by
  dsimp only [SliceRefOwn, ptsToU64]
  iStart as [h0 h1]
  iMod (forget_u64 _ _) with [h0] as u0
  iMod (forget_u64 _ _) with [h1] as u1
  iModIntro
  iApply (show (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8) ⊢ ptsToUninit p 16 by
    exact Entails.of_eq (by close_uninit_split)); iFrame

private theorem forget_cursor (bp sl d : BitVec 64) (cur : List (BitVec 8)) :
    ProstBufCursorOwn bp sl d cur ⊢ |==> (ptsTo bp .full (leBytes64 sl) ∗ ptsToUninit sl 16) := by
  dsimp only [ProstBufCursorOwn, ptsToU64]
  iStart as [%_hp [hbp [h0 h1]]]
  iMod (forget_u64 _ _) with [h0] as u0
  iMod (forget_u64 _ _) with [h1] as u1
  iModIntro
  iSplitL [hbp]; · iExact hbp
  iApply (show (ptsToUninit sl 8 ∗ ptsToUninit (sl + 8#64) 8) ⊢ ptsToUninit sl 16 by
    exact Entails.of_eq (by close_uninit_split)); iFrame

private theorem forget_vec_hdr (p capVal ptr lenVal : BitVec 64) :
    (ptsTo p .full (leBytes64 capVal) ∗ ptsTo (p + 8#64) .full (leBytes64 ptr) ∗
      ptsTo (p + 16#64) .full (leBytes64 lenVal)) ⊢ |==> ptsToUninit p 24 := by
  iStart as [h0 [h1 h2]]
  iMod (forget_u64 _ _) with [h0] as u0
  iMod (forget_u64 _ _) with [h1] as u1
  iMod (forget_u64 _ _) with [h2] as u2
  iModIntro
  iApply (show (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) ⊢ ptsToUninit p 24 by
    exact Entails.of_eq (by close_uninit_split)); iFrame

private theorem ptsTo_join_word_pad40 (p w : BitVec 64) (pad : List (BitVec 8)) (hpad : pad.length = 40) :
    (ptsTo p .full (leBytes64 w) ∗ ptsTo (p + 8#64) .full pad) = ptsTo p .full (leBytes64 w ++ pad) := by
  symm; rw [ptsTo_append (by simp [leBytes64, hpad]), AtomSep.Pure.leBytes64_length]

private theorem u16_of_8_8 (p : BitVec 64) :
    (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8) ⊢ ptsToUninit p 16 :=
  Entails.of_eq (by close_uninit_split)

private theorem forget_u64_pair (p v0 v1 : BitVec 64) :
    (ptsTo p .full (leBytes64 v0) ∗ ptsTo (p + 8#64) .full (leBytes64 v1)) ⊢
      |==> ptsToUninit p 16 := by
  iStart as [h0 h1]
  iMod (forget_u64 _ _) with [h0] as u0
  iMod (forget_u64 _ _) with [h1] as u1
  iModIntro; iApply (u16_of_8_8 p); iFrame

private theorem u152_to_8_144 (p : BitVec 64) :
    ptsToUninit p 152 ⊢ (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 144) :=
  Entails.of_eq (by symm; close_uninit_split)

private theorem u152_of_8_144 (p : BitVec 64) :
    (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 144) ⊢ ptsToUninit p 152 :=
  Entails.of_eq (by close_uninit_split)

private theorem u152_to_24_128 (p : BitVec 64) :
    ptsToUninit p 152 ⊢ (ptsToUninit p 24 ∗ ptsToUninit (p + 24#64) 128) :=
  Entails.of_eq (by symm; close_uninit_split)

private theorem u152_of_8_8_8_128 (p : BitVec 64) :
    (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 128) ⊢
      ptsToUninit p 152 :=
  Entails.of_eq (by close_uninit_split)

private theorem u152_to_8_40_104 (p : BitVec 64) :
    ptsToUninit p 152 ⊢ (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 40 ∗ ptsToUninit (p + 48#64) 104) :=
  Entails.of_eq (by symm; close_uninit_split)

private theorem u152_to_8_8_32_104 (p : BitVec 64) :
    ptsToUninit p 152 ⊢ (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 32 ∗ ptsToUninit (p + 48#64) 104) :=
  Entails.of_eq (by symm; close_uninit_split)

private theorem u152_to_16_32_104 (p : BitVec 64) :
    ptsToUninit p 152 ⊢ (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 32 ∗ ptsToUninit (p + 48#64) 104) :=
  Entails.of_eq (by symm; close_uninit_split)

private theorem u152_to_8_1_1_38_104 (p : BitVec 64) :
    ptsToUninit p 152 ⊢
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 1 ∗ ptsToUninit (p + 10#64) 38 ∗ ptsToUninit (p + 48#64) 104) :=
  Entails.of_eq (by symm; close_uninit_split)

private theorem u152_of_104_48 (p : BitVec 64) :
    (ptsToUninit p 104 ∗ ptsToUninit (p + 104#64) 48) ⊢ ptsToUninit p 152 :=
  Entails.of_eq (by close_uninit_split)

private theorem u48_to_8_40 (p : BitVec 64) :
    ptsToUninit (p + 104#64) 48 ⊢ (ptsToUninit (p + 104#64) 8 ∗ ptsToUninit (p + 112#64) 40) :=
  Entails.of_eq (by symm; close_uninit_split)

private theorem u48_of_8_40 (p : BitVec 64) :
    (ptsToUninit (p + 104#64) 8 ∗ ptsToUninit (p + 112#64) 40) ⊢ ptsToUninit (p + 104#64) 48 :=
  Entails.of_eq (by close_uninit_split)

private theorem u48_to_8_8_32 (p : BitVec 64) :
    ptsToUninit (p + 104#64) 48 ⊢
      (ptsToUninit (p + 104#64) 8 ∗ ptsToUninit (p + 112#64) 8 ∗ ptsToUninit (p + 120#64) 32) :=
  Entails.of_eq (by symm; close_uninit_split)

private theorem u48_to_24_24 (p : BitVec 64) :
    ptsToUninit (p + 104#64) 48 ⊢ (ptsToUninit (p + 104#64) 24 ∗ ptsToUninit (p + 128#64) 24) :=
  Entails.of_eq (by symm; close_uninit_split)

private theorem u48_of_8_8_8_24 (p : BitVec 64) :
    (ptsToUninit (p + 104#64) 8 ∗ ptsToUninit (p + 112#64) 8 ∗ ptsToUninit (p + 120#64) 8 ∗ ptsToUninit (p + 128#64) 24) ⊢
      ptsToUninit (p + 104#64) 48 :=
  Entails.of_eq (by close_uninit_split)


private theorem u152_of_48_104 (p : BitVec 64) :
    (ptsToUninit p 48 ∗ ptsToUninit (p + 48#64) 104) ⊢ ptsToUninit p 152 :=
  Entails.of_eq (by close_uninit_split)

private theorem ptsTo_join_word_pad32_112 (p w : BitVec 64) (pad : List (BitVec 8)) (hpad : pad.length = 32) :
    (ptsTo (p + 112#64) .full (leBytes64 w) ∗ ptsTo (p + 120#64) .full pad) =
      ptsTo (p + 112#64) .full (leBytes64 w ++ pad) := by
  symm; rw [ptsTo_append (by simp [leBytes64, hpad]), AtomSep.Pure.leBytes64_length,
    show (p + 112#64) + 8#64 = p + 120#64 by bv_omega]


private theorem ptsTo_join_pair_pad32 (p w0 w1 : BitVec 64) (pad : List (BitVec 8)) (hpad : pad.length = 32) :
    (ptsTo p .full (leBytes64 w0) ∗ ptsTo (p + 8#64) .full (leBytes64 w1) ∗ ptsTo (p + 16#64) .full pad) =
      ptsTo p .full (leBytes64 w0 ++ (leBytes64 w1 ++ pad)) := by
  have h16 : (p + 8#64) + 8#64 = p + 16#64 := by bv_omega
  symm; rw [ptsTo_append (by simp [leBytes64, hpad]), AtomSep.Pure.leBytes64_length,
    ptsTo_append (by simp [leBytes64, hpad]), AtomSep.Pure.leBytes64_length, h16]

private theorem ptsTo_join_wt_pad38 (p w : BitVec 64) (b0 b1 : BitVec 8) (pad : List (BitVec 8))
    (hpad : pad.length = 38) :
    (ptsTo p .full (leBytes64 w) ∗ ptsTo (p + 8#64) .full [b0] ∗ ptsTo (p + 9#64) .full [b1] ∗ ptsTo (p + 10#64) .full pad) =
      ptsTo p .full (leBytes64 w ++ (b0 :: b1 :: pad)) := by
  symm
  rw [ptsTo_append (by simp [leBytes64, hpad]), AtomSep.Pure.leBytes64_length]
  have h1 : ptsTo (p + 8#64) .full (b0 :: b1 :: pad) =
      (ptsTo (p + 8#64) .full [b0] ∗ ptsTo (p + 9#64) .full (b1 :: pad)) := by
    rw [show b0 :: b1 :: pad = [b0] ++ (b1 :: pad) from rfl, ptsTo_append (by simp [hpad])]
    simp [show (p + 8#64) + 1#64 = p + 9#64 by bv_omega]
  have h2 : ptsTo (p + 9#64) .full (b1 :: pad) =
      (ptsTo (p + 9#64) .full [b1] ∗ ptsTo (p + 10#64) .full pad) := by
    rw [show b1 :: pad = [b1] ++ pad from rfl, ptsTo_append (by simp [hpad])]
    simp [show (p + 9#64) + 1#64 = p + 10#64 by bv_omega]
  rw [h1, h2]

private theorem ptsToU64_zero_split (p : BitVec 64) :
    ptsTo p .full (leBytes64 0#64) = (ptsTo p .full (leBytes32 0#32) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32)) := by
  rw [show leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 by decide, ptsTo_append (by decide)]; rfl

private theorem ptsToU64_one_split (p : BitVec 64) :
    ptsTo p .full (leBytes64 1#64) = (ptsTo p .full (leBytes32 1#32) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32)) := by
  rw [show leBytes64 1#64 = leBytes32 1#32 ++ leBytes32 0#32 by decide, ptsTo_append (by decide)]; rfl

private theorem forget_res24_ok_152 (p v1 v2 : BitVec 64) :
    (ptsTo p .full (leBytes32 0#32) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32) ∗
      ptsTo (p + 8#64) .full (leBytes64 v1) ∗ ptsTo (p + 16#64) .full (leBytes64 v2) ∗
      ptsToUninit (p + 24#64) 128) ⊢ |==> ptsToUninit p 152 := by
  iStart as [h0a [h0b [h8 [h16 h24]]]]
  iDestruct (Entails.of_eq (ptsToU64_zero_split p).symm) with [h0a h0b] as h0
  iMod (forget_u64 _ _) with [h0] as u0
  iMod (forget_u64 _ _) with [h8] as u8
  iMod (forget_u64 _ _) with [h16] as u16
  iModIntro; iApply (u152_of_8_8_8_128 p); iFrame

private theorem forget_res24_err_152 (p boxPtr : BitVec 64) {pad8 : List (BitVec 8)} (hpad8 : pad8.length = 8) :
    (ptsTo p .full (leBytes32 1#32) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32) ∗
      ptsTo (p + 8#64) .full (leBytes64 boxPtr) ∗ ptsTo (p + 16#64) .full pad8 ∗
      ptsToUninit (p + 24#64) 128) ⊢ |==> ptsToUninit p 152 := by
  iStart as [h0a [h0b [h8 [h16 h24]]]]
  iDestruct (Entails.of_eq (ptsToU64_one_split p).symm) with [h0a h0b] as h0
  iMod (forget_u64 _ _) with [h0] as u0
  iMod (forget_u64 _ _) with [h8] as u8
  iMod (forget_ptsTo hpad8) with [h16] as u16
  iModIntro; iApply (u152_of_8_8_8_128 p); iFrame

private theorem forget_res24_ok_48 (p v1 v2 : BitVec 64) :
    (ptsTo (p + 104#64) .full (leBytes32 0#32) ∗ ptsTo (p + BitVec.ofNat 64 (104 + 4)) .full (leBytes32 0#32) ∗
      ptsTo (p + 112#64) .full (leBytes64 v1) ∗ ptsTo (p + 120#64) .full (leBytes64 v2) ∗
      ptsToUninit (p + 128#64) 24) ⊢ |==> ptsToUninit (p + 104#64) 48 := by
  rw [show p + BitVec.ofNat 64 (104 + 4) = (p + 104#64) + 4#64 by bv_omega]
  iStart as [h0a [h0b [h8 [h16 h24]]]]
  iDestruct (Entails.of_eq (ptsToU64_zero_split (p + 104#64)).symm) with [h0a h0b] as h0
  iMod (forget_u64 _ _) with [h0] as u0
  iMod (forget_u64 _ _) with [h8] as u8
  iMod (forget_u64 _ _) with [h16] as u16
  iModIntro; iApply (u48_of_8_8_8_24 p); iFrame

private theorem forget_res24_err_48 (p boxPtr : BitVec 64) {pad8 : List (BitVec 8)} (hpad8 : pad8.length = 8) :
    (ptsTo (p + 104#64) .full (leBytes32 1#32) ∗ ptsTo (p + BitVec.ofNat 64 (104 + 4)) .full (leBytes32 0#32) ∗
      ptsTo (p + 112#64) .full (leBytes64 boxPtr) ∗ ptsTo (p + 120#64) .full pad8 ∗
      ptsToUninit (p + 128#64) 24) ⊢ |==> ptsToUninit (p + 104#64) 48 := by
  rw [show p + BitVec.ofNat 64 (104 + 4) = (p + 104#64) + 4#64 by bv_omega]
  iStart as [h0a [h0b [h8 [h16 h24]]]]
  iDestruct (Entails.of_eq (ptsToU64_one_split (p + 104#64)).symm) with [h0a h0b] as h0
  iMod (forget_u64 _ _) with [h0] as u0
  iMod (forget_u64 _ _) with [h8] as u8
  iMod (forget_ptsTo hpad8) with [h16] as u16
  iModIntro; iApply (u48_of_8_8_8_24 p); iFrame

private theorem lsb7_false_of_sext32_zext64_lsb31_false (b : BitVec 8)
    (h : ((b.signExtend 32).zeroExtend 64).getLsbD 31 = false) : b.getLsbD 7 = false := by
  revert b h; decide

private theorem cur_head_add (dataPtr : BitVec 64) (bsLen restLen : Nat) (h : restLen + 1 ≤ bsLen)
    (hbs : bsLen < 2 ^ 64) :
    (dataPtr + BitVec.ofNat 64 (bsLen - (restLen + 1))) + 1#64 =
      dataPtr + BitVec.ofNat 64 (bsLen - restLen) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, ofNat64_toNat (by omega), show (1#64 : BitVec 64).toNat = 1 from rfl,
      ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem cur_last_eq_sub (dataPtr : BitVec 64) (bsLen curLen : Nat) :
    dataPtr + BitVec.ofNat 64 (bsLen - curLen + curLen + 18446744073709551615) =
      (dataPtr + BitVec.ofNat 64 (bsLen - curLen)) + BitVec.ofNat 64 curLen + 0xffffffffffffffff#64 := by
  simp only [BitVec.ofNat_add, BitVec.add_assoc]

private theorem grow_mk_cap_bounds {len capMax : Nat} (hlen : len < capMax)
    (hcapMax : capMax ≤ PROTO_LEN_CAP) (h1 : 1 ≤ len) :
    let newCap := rawVecGrowOneCap len
    len < newCap ∧ newCap < 2 ^ 63 ∧ 104 * newCap < 2 ^ 63 := by
  have hcap_val : PROTO_LEN_CAP = 67108864 := rfl
  dsimp only [rawVecGrowOneCap]
  have hnc_gt : len < (2 * len).max 4 := by rw [Nat.max_eq_max]; omega
  have hnc_le : (2 * len).max 4 ≤ 2 * 67108864 := by rw [Nat.max_eq_max, Nat.max_le]; omega
  have h63 : (2 : Nat) ^ 63 = 9223372036854775808 := rfl
  exact ⟨hnc_gt, by omega, by omega⟩

private theorem pack_mk_own (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (mk : ProtoMessageKeyData) (pad4 : List (BitVec 8))
    (h104 : p.toNat + 104 ≤ 2 ^ 64) (hpad4 : pad4.length = 4) :
    (RustVecU8Own block p .full mk.cipherKey ∗ RustVecU8Own block (p + 24#64) .full mk.macKey ∗
     RustVecU8Own block (p + 48#64) .full mk.iv ∗ RustVecU8Own block (p + 72#64) .full mk.seed ∗
     ptsTo (p + 96#64) .full (leBytes32 mk.index) ∗ ptsTo (p + 100#64) .full pad4) ⊢
      ProtoMessageKeyOwn block p .full mk := by
  unfold ProtoMessageKeyOwn ptsToU32
  iStart as [h0 [h1 [h2 [h3 [h4 h5]]]]]
  iExists pad4; iSplit; · exact ⟨h104, hpad4⟩
  iFrame

private theorem ipm_grab {P Q : SepProp} : (P ∗ (P -∗ Q)) ⊢ Q :=
  AtomSep.sepImp_mp_symm P Q

private theorem decodeSubmessageLoop_len_eq {α : Type}
    (mergeField : α → Nat → WireType → List (BitVec 8) → Option (α × List (BitVec 8)))
    (targetRem fuel : Nat) (st st' : α) (cur cur' : List (BitVec 8))
    (h : decodeSubmessageLoop mergeField targetRem fuel st cur = some (st', cur')) :
    cur'.length = targetRem := by
  induction fuel generalizing st cur with
  | zero => simp [decodeSubmessageLoop] at h
  | succ f ih =>
    simp only [decodeSubmessageLoop] at h; split at h
    · split at h
      · cases h; assumption
      · cases h
    · cases hdk : decodeKey cur with
      | none => simp [hdk] at h
      | some p =>
        rcases p with ⟨⟨t, w⟩, r⟩; simp [hdk] at h
        cases hmf : mergeField st t w r with
        | none => simp [hmf] at h
        | some q => rcases q with ⟨s1, r1⟩; simp [hmf] at h; exact ih s1 r1 h

private theorem mergeMessageKeyField_some_drop (d : Nat) (mk : ProtoMessageKeyData) (tag : Nat) (wt : WireType)
    (cur : List (BitVec 8)) (mk' : ProtoMessageKeyData) (cur' : List (BitVec 8))
    (h : mergeMessageKeyField d mk tag wt cur = some (mk', cur')) : ∃ k ≤ cur.length, cur' = cur.drop k := by
  unfold mergeMessageKeyField at h; split at h
  · cases hmi : mergeInt32 wt cur with
    | none => simp [hmi] at h
    | some p =>
      rcases p with ⟨v, r⟩; simp [hmi] at h; rcases h with ⟨_, rfl⟩
      unfold mergeInt32 at hmi; cases wt <;> simp [CodecsProstSpecs.mergeVarintField] at hmi
      rcases hmi with ⟨_, hdv, _⟩
      cases hd : decodeVarint cur with
      | none => simp [hd] at hdv
      | some q =>
        rcases q with ⟨_, r2⟩; simp [hd] at hdv; rcases hdv with ⟨_, rfl⟩
        have ⟨_, _, h3⟩ := decodeVarint_len_drop hd; exact ⟨cur.length - r2.length, by omega, h3⟩
  · cases hmb : mergeBytes wt cur with
    | none => simp [hmb] at h
    | some p => rcases p with ⟨_, r⟩; simp [hmb] at h; rcases h with ⟨_, rfl⟩; have ⟨k, _, hk, hd⟩ := mergeBytes_some_drop hmb; exact ⟨k, hk, hd⟩
  · cases hmb : mergeBytes wt cur with
    | none => simp [hmb] at h
    | some p => rcases p with ⟨_, r⟩; simp [hmb] at h; rcases h with ⟨_, rfl⟩; have ⟨k, _, hk, hd⟩ := mergeBytes_some_drop hmb; exact ⟨k, hk, hd⟩
  · cases hmb : mergeBytes wt cur with
    | none => simp [hmb] at h
    | some p => rcases p with ⟨_, r⟩; simp [hmb] at h; rcases h with ⟨_, rfl⟩; have ⟨k, _, hk, hd⟩ := mergeBytes_some_drop hmb; exact ⟨k, hk, hd⟩
  · cases hmb : mergeBytes wt cur with
    | none => simp [hmb] at h
    | some p => rcases p with ⟨_, r⟩; simp [hmb] at h; rcases h with ⟨_, rfl⟩; have ⟨k, _, hk, hd⟩ := mergeBytes_some_drop hmb; exact ⟨k, hk, hd⟩
  · cases hsk : skipUnknownAt d tag wt cur with
    | none => simp [hsk] at h
    | some r =>
      simp [hsk] at h; rcases h with ⟨_, rfl⟩
      have ⟨k, hk, hd⟩ := skipField_some_drop (2 * cur.length + 2) d tag wt cur r hsk
      exact ⟨k, hk, hd⟩

private theorem mergeChainKeyField_some_drop (d : Nat) (ck : ProtoChainKeyData) (tag : Nat) (wt : WireType)
    (cur : List (BitVec 8)) (ck' : ProtoChainKeyData) (cur' : List (BitVec 8))
    (h : mergeChainKeyField d ck tag wt cur = some (ck', cur')) : ∃ k ≤ cur.length, cur' = cur.drop k := by
  unfold mergeChainKeyField at h; split at h
  · cases hmi : mergeInt32 wt cur with
    | none => simp [hmi] at h
    | some p =>
      rcases p with ⟨v, r⟩; simp [hmi] at h; rcases h with ⟨_, rfl⟩
      unfold mergeInt32 at hmi; cases wt <;> simp [CodecsProstSpecs.mergeVarintField] at hmi
      rcases hmi with ⟨_, hdv, _⟩
      cases hd : decodeVarint cur with
      | none => simp [hd] at hdv
      | some q =>
        rcases q with ⟨_, r2⟩; simp [hd] at hdv; rcases hdv with ⟨_, rfl⟩
        have ⟨_, _, h3⟩ := decodeVarint_len_drop hd; exact ⟨cur.length - r2.length, by omega, h3⟩
  · cases hmb : mergeBytes wt cur with
    | none => simp [hmb] at h
    | some p => rcases p with ⟨_, r⟩; simp [hmb] at h; rcases h with ⟨_, rfl⟩; have ⟨k, _, hk, hd⟩ := mergeBytes_some_drop hmb; exact ⟨k, hk, hd⟩
  · cases hsk : skipUnknownAt d tag wt cur with
    | none => simp [hsk] at h
    | some r =>
      simp [hsk] at h; rcases h with ⟨_, rfl⟩
      have ⟨k, hk, hd⟩ := skipField_some_drop (2 * cur.length + 2) d tag wt cur r hsk
      exact ⟨k, hk, hd⟩

private def ckLoopCostP {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx)
    (depth rem n : Nat) (ck : ProtoChainKeyData) (cur : List (BitVec 8)) : Nat :=
  genLoopCost (mergeChainKeyField (depth - 2)) E.ckFieldP E.errP rem (n + 1) ck cur

private def ckLoopCostS {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx)
    (depth rem n : Nat) (ck : ProtoChainKeyData) (cur : List (BitVec 8)) : Nat :=
  genLoopCost (mergeChainKeyField (depth - 2)) E.ckFieldS E.errS rem (n + 1) ck cur

private def chainLoopCostP {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx)
    (mode : ChainCapMode) (depth rem n : Nat) (ch : ProtoChainData) (cur : List (BitVec 8)) : Nat :=
  genLoopCost (mergeChainField depth) (E.chainFieldP mode depth) E.errP rem (n + 1) ch cur

private def chainLoopCostS {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx)
    (mode : ChainCapMode) (depth rem n : Nat) (ch : ProtoChainData) (cur : List (BitVec 8)) : Nat :=
  genLoopCost (mergeChainField depth) (E.chainFieldS mode depth) E.errS rem (n + 1) ch cur

private theorem genLoopCost_fuel_eq {α : Type}
    {step : α → Nat → WireType → List (BitVec 8) → Option (α × List (BitVec 8))}
    (hdrop : ∀ s t w r s' r', step s t w r = some (s', r') → ∃ k ≤ r.length, r' = r.drop k)
    (cost : α → Nat → WireType → List (BitVec 8) → Nat) (errC targetRem : Nat)
    (s : α) (bs : List (BitVec 8)) (f1 f2 : Nat)
    (hf1 : bs.length < f1) (hf2 : bs.length < f2) :
    genLoopCost step cost errC targetRem f1 s bs = genLoopCost step cost errC targetRem f2 s bs := by
  induction hlen : bs.length using Nat.strong_induction_on generalizing bs s f1 f2 with
  | h n ih =>
    rcases f1 with _ | f1'; · omega
    rcases f2 with _ | f2'; · omega
    simp only [genLoopCost]
    split
    · rfl
    · cases hdk : decodeKey bs with
      | none => rfl
      | some p =>
        rcases p with ⟨⟨t, w⟩, r⟩; dsimp only
        cases hs : step s t w r with
        | none => rfl
        | some q =>
          rcases q with ⟨s', r'⟩; dsimp only
          have ⟨k1, hk1_pos, hk1_le, hdk_r, _, _⟩ := decodeKey_some_drop hdk
          have ⟨k2, hk2, hs_r⟩ := hdrop s t w r s' r' hs
          have hr'_lt : r'.length < bs.length := by rw [hs_r, List.length_drop, hdk_r, List.length_drop]; omega
          congr 1; exact ih r'.length (by omega) s' r' f1' f2' (by omega) (by omega) rfl

private theorem vec_uninit_join {p : BitVec 64} {len cap : Nat}
    (hle : len ≤ cap) (hbd : p.toNat + cap ≤ 2 ^ 64) :
    (ptsToUninit p len ∗ ptsToUninit (p + BitVec.ofNat 64 len) (cap - len)) ⊢ ptsToUninit p cap := by
  have h := (ptsToUninit_add (addr := p) (m := len) (n := cap - len) (by omega)).symm
  rw [Nat.add_sub_of_le hle] at h; exact Entails.of_eq h

private theorem ptsTo_focus_cur_last (slicePtr : BitVec 64) (dq : Dfrac)
    (bs cur : List (BitVec 8)) (hne : cur ≠ [])
    (hle : cur.length ≤ bs.length) (hdrop : cur = bs.drop (bs.length - cur.length))
    (hbs64 : bs.length < 2 ^ 64) :
    ptsTo slicePtr dq bs =
      (ptsTo slicePtr dq (bs.take (bs.length - 1)) ∗
       ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - cur.length) +
         BitVec.ofNat 64 cur.length + 0xffffffffffffffff#64) dq [cur.getLast hne]) := by
  have hpos : 0 < cur.length := List.length_pos_of_ne_nil hne
  have hbs_pos : 0 < bs.length := by omega
  have hbs_ne : bs ≠ [] := List.ne_nil_of_length_pos hbs_pos
  have hlast_eq : bs.getLast hbs_ne = cur.getLast hne := by
    have h1 := List.getLast_drop (l := bs) (i := bs.length - cur.length) (by rw [← hdrop]; exact hne)
    simp only [← hdrop] at h1; exact h1.symm
  have hsplit : bs = bs.take (bs.length - 1) ++ [cur.getLast hne] := by
    rw [← hlast_eq]
    have hdrop1 : bs.drop (bs.length - 1) = [bs.getLast hbs_ne] := by
      cases hrev : bs.reverse with
      | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hbs_ne
      | cons x xs =>
        have hbs_eq : bs = xs.reverse ++ [x] := by have := congrArg List.reverse hrev; simpa using this
        have hx : bs.getLast hbs_ne = x := by simp [hbs_eq]
        rw [hx, hbs_eq]; simp
    conv_lhs => rw [← List.take_append_drop (bs.length - 1) bs]
    rw [hdrop1]
  have haddr : slicePtr + BitVec.ofNat 64 (bs.length - cur.length) +
      BitVec.ofNat 64 cur.length + 0xffffffffffffffff#64 =
      slicePtr + BitVec.ofNat 64 (bs.take (bs.length - 1)).length := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
    have hsum : BitVec.ofNat 64 (bs.length - cur.length) + BitVec.ofNat 64 cur.length =
        BitVec.ofNat 64 bs.length := by rw [← BitVec.ofNat_add, Nat.sub_add_cancel hle]
    have hm1 : BitVec.ofNat 64 bs.length + 0xffffffffffffffff#64 = BitVec.ofNat 64 (bs.length - 1) := by
      rw [show bs.length = (bs.length - 1) + 1 by omega, BitVec.ofNat_add]; bv_omega
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 (bs.length - cur.length)), hsum, hm1]
  rw [haddr]; conv_lhs => rw [hsplit]
  exact ptsTo_append (addr := slicePtr) (dq := dq) (bs1 := bs.take (bs.length - 1))
    (bs2 := [cur.getLast hne]) (by simp; omega)

private theorem decodeSubmessageLoop_fuel_eq {α : Type}
    {step : α → Nat → WireType → List (BitVec 8) → Option (α × List (BitVec 8))}
    (hdrop : ∀ s t w r s' r', step s t w r = some (s', r') → ∃ k ≤ r.length, r' = r.drop k)
    (targetRem : Nat) (s : α) (bs : List (BitVec 8)) (f1 f2 : Nat)
    (hf1 : bs.length < f1) (hf2 : bs.length < f2) :
    decodeSubmessageLoop step targetRem f1 s bs = decodeSubmessageLoop step targetRem f2 s bs := by
  induction hlen : bs.length using Nat.strong_induction_on generalizing bs s f1 f2 with
  | h n ih =>
    rcases f1 with _ | f1'; · omega
    rcases f2 with _ | f2'; · omega
    simp only [decodeSubmessageLoop]
    split
    · rfl
    · cases hdk : decodeKey bs with
      | none => rfl
      | some p =>
        rcases p with ⟨⟨t, w⟩, r⟩; dsimp only
        cases hs : step s t w r with
        | none => rfl
        | some q =>
          rcases q with ⟨s', r'⟩; dsimp only
          have ⟨k1, hk1_pos, hk1_le, hdk_r, _, _⟩ := decodeKey_some_drop hdk
          have ⟨k2, hk2, hs_r⟩ := hdrop s t w r s' r' hs
          have hr'_lt : r'.length < bs.length := by rw [hs_r, List.length_drop, hdk_r, List.length_drop]; omega
          exact ih r'.length (by omega) s' r' f1' f2' (by omega) (by omega) rfl

private theorem unpack_vec_u8 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Own block p .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ ptr : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptr ≠ 0#64 ∧ ptr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
        ptsTo (p + 8#64) .full (leBytes64 ptr) ∗
        ptsTo (p + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        (if cap = 0 then emp else ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap) := by
  dsimp only [RustVecU8Own, ptsToU64]; simp only [↓reduceIte]; exact Entails.rfl

private theorem wpBlock_mono_post {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {fn : VDec.IR.IRFn} {ab : AllocaId → BitVec 64}
    {p1 p2 t1 t2 : List Val → SepProp}
    (hp : ∀ rv, p1 rv ⊢ p2 rv) (ht : ∀ rv, t1 rv ⊢ t2 rv)
    (bid : VDec.IR.BlockId) (args : List Val) :
    wpBlock onExit cfg fn ab p1 bid args t1 ⊢ wpBlock onExit cfg fn ab p2 bid args t2 := by
  let L := VDec.V2.arm64V2Arch.logic
  unfold wpBlock VDec.V2.wpBlockG
  apply L.sepForallT_intro; intro K
  apply L.sepImp_intro; rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun hcl => ?_
  apply L.sepImp_intro
  have hstep : ∀ b a, L.Entails
      (VDec.V2.wpBlockStepG VDec.V2.arm64V2Arch onExit cfg fn ab p1 t1 K b a)
      (VDec.V2.wpBlockStepG VDec.V2.arm64V2Arch onExit cfg fn ab p2 t2 K b a) := fun b a => by
    unfold VDec.V2.wpBlockStepG
    cases fn.blocks[b]? with
    | none => exact L.entails_rfl
    | some blk => exact VDec.V2.wpOpsG_mono fun _ => VDec.V2.wpTermG_mono (A := VDec.V2.arm64V2Arch) (fun _ _ => L.entails_rfl) hp ht
  have hI :
      L.Entails
        (L.pers (L.sepForallT fun b => L.sepForallT fun a =>
          L.sepImp (VDec.V2.wpBlockStepG VDec.V2.arm64V2Arch onExit cfg fn ab p2 t2 K b a) (K b a)))
        (L.pers (L.sepForallT fun b => L.sepForallT fun a =>
          L.sepImp (VDec.V2.wpBlockStepG VDec.V2.arm64V2Arch onExit cfg fn ab p1 t1 K b a) (K b a))) :=
    L.pers_mono (L.sepForallT_intro fun b => L.sepForallT_intro fun a =>
      L.sepImp_intro (L.entails_trans (L.sepConj_mono_right _ (hstep b a))
        (L.entails_trans (L.sepConj_mono_left _
          (L.entails_trans (L.sepForallT_elim _ b) (L.sepForallT_elim _ a)))
          (L.sepImp_mp _ _))))
  have hpwe : L.Entails (L.sepImp (L.pure (∀ b a, VDec.V2.ClosedWPG (L := L) (K b a)))
      (L.sepImp (L.pers (L.sepForallT fun b => L.sepForallT fun a =>
        L.sepImp (VDec.V2.wpBlockStepG VDec.V2.arm64V2Arch onExit cfg fn ab p1 t1 K b a) (K b a))) (K bid args)))
      (L.sepImp (L.pers (L.sepForallT fun b => L.sepForallT fun a =>
        L.sepImp (VDec.V2.wpBlockStepG VDec.V2.arm64V2Arch onExit cfg fn ab p1 t1 K b a) (K b a))) (K bid args)) := by
    rw [← L.sepConj_emp (L.sepImp _ _)]
    exact L.entails_trans (L.sepConj_mono_right _ (L.pure_intro hcl)) (L.sepImp_mp _ _)
  exact L.entails_trans (L.sepConj_mono_right _ hI)
    (L.entails_trans (L.sepConj_mono_left _
      (L.entails_trans (L.sepForallT_elim _ K) hpwe))
      (L.sepImp_mp _ _))

/-! ## 2. Parametric Error-Path `AbiSpec`s & Shared Context -/

private theorem u_dealloc_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (t : Nat) (ht2 : t ≤ 2)
    (ptr : BitVec 64) (req errP errS : Nat) (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") ctx
      (freeBlockNoRefundSpec (E.ErrHeap t) E.Block ptr req errP errS E.freeStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine E.enter_err_no_alloc (srcTier := t) (targetTier := t) (errPIn := errP) (errSIn := errS)
    (errPOut := errP) (errSOut := errS) (Nat.le_refl _) ht2 (Nat.le_refl _) (Nat.le_refl _)
    (by dsimp only [freeBlockNoRefundSpec]; sep_perm)
    fun mErr paE saE paFloorE saFloorE hBlk _ _ hf _ hmErr hpaE hsaE hHeap => ?_
  have hcall := dealloc_no_refund_ok mErr ptr req paE saE hpl hrt hmErr
  refine Reaches.mono_pre (by dsimp only [freeBlockNoRefundSpec]; rw [hBlk, hf]; sep_perm)
    (Reaches.mono_post (fun _ => by
      dsimp only [freeBlockNoRefundSpec]; rw [hf]
      exact sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (hHeap paE saE hpaE hsaE)))))
      (hcall rb mErr.freeStackNeed hsp (Nat.le_refl _)))

private def uErrFromSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (t : Nat)
    (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa sa : Nat) : AbiSpec where
  stackNeed := 32 + E.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = kindPtr ∧ t ≤ 2 ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ kindBytes.length = 48 ∧
      E.err72P ≤ pa ∧ E.err72S ≤ sa⌝ ∗ ptsTo kindPtr .full kindBytes ∗ E.Heap pa sa
  post := fun _ rb' =>
    ptsTo kindPtr .full kindBytes ∗ ProstDecodeErrorInnerOwn E.Block rb'.x0 kindBytes 0 [] ∗
    E.ErrHeap t (pa - E.err72P) (sa - E.err72S)

private theorem u_err_from_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (t : Nat)
    (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr decodeErrorFromKindSym) ctx (uErrFromSpec E t kindPtr kindBytes pa sa) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.mono_pre (by dsimp only [uErrFromSpec]; sep_perm :
      _ ⊢ ⌜rb.x0 = kindPtr ∧ t ≤ 2 ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ kindBytes.length = 48 ∧
        E.err72P ≤ pa ∧ E.err72S ≤ sa⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + E.mallocStackNeed) ∗ ptsTo kindPtr .full kindBytes ∗ E.Heap pa sa))
    (Reaches.pure_left fun ⟨hx0, ht2, h48, hkb, hpa, hsa⟩ => ?_)
  refine E.enter_err72_from_heap (paCur := pa) (saCur := sa) (errPOut := pa - E.err72P) (errSOut := sa - E.err72S)
    (targetTier := t) ht2 (by omega) (by omega) (by sep_perm)
    fun mErr paE saE paFloorE saFloorE hBlk hm _ _ hext _ hpaE hsaE hHeap => ?_
  have hcall := hext.prost_err_from_ok kindPtr .full kindBytes paE saE
  refine Reaches.mono_pre (by
      dsimp only [prostDecodeErrorFromCallSpec]; rw [hm]
      rw [pure_eq_emp ⟨hx0, h48, hkb, by omega, by omega⟩, emp_sepConj]; sep_perm)
    (Reaches.mono_post (fun _ => by
      dsimp only [uErrFromSpec, prostDecodeErrorFromCallSpec]; rw [hBlk, hm]
      exact sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hHeap _ _ (by omega) (by omega))))))))
      (hcall rb (32 + mErr.mallocStackNeed) hsp (Nat.le_refl _)))

private def uErrPushSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (t : Nat)
    (selfPtr boxPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (cap : Nat) (es : List ProstStackEntry) (entry : ProstStackEntry) (errPIn errSIn : Nat) : AbiSpec where
  stackNeed := 176 + Nat.max E.mallocStackNeed E.reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = entry.msgPtr ∧ rb.x2 = entry.msgLen ∧
      rb.x3 = entry.fieldPtr ∧ rb.x4 = entry.fieldLen ∧
      ((cap = 0 ∧ es = [] ∧ t = 0 ∧ E.errPushP ≤ errPIn ∧ E.errPushS ≤ errSIn) ∨
       (cap = 4 ∧ es.length < 4 ∧ t ≤ 1))⌝ ∗
    ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrorInnerOwn E.Block boxPtr kindBytes cap es ∗ E.ErrHeap t errPIn errSIn
  post := fun _ _ =>
    ptsToU64 selfPtr .full boxPtr ∗
    ProstDecodeErrorInnerOwn E.Block boxPtr kindBytes 4 (es ++ [entry]) ∗
    E.ErrHeap 1 (if cap = 0 then errPIn - E.errPushP else errPIn) (if cap = 0 then errSIn - E.errPushS else errSIn)

private theorem u_err_push_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (t : Nat)
    (selfPtr boxPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (cap : Nat) (es : List ProstStackEntry) (entry : ProstStackEntry) (errPIn errSIn : Nat) :
    AbiCallOk onExit (pl.symAddr decodeErrorPushSym) ctx
      (uErrPushSpec E t selfPtr boxPtr kindBytes cap es entry errPIn errSIn) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.mono_pre (by dsimp only [uErrPushSpec]; sep_perm :
      _ ⊢ ⌜rb.x0 = selfPtr ∧ rb.x1 = entry.msgPtr ∧ rb.x2 = entry.msgLen ∧
        rb.x3 = entry.fieldPtr ∧ rb.x4 = entry.fieldLen ∧
        ((cap = 0 ∧ es = [] ∧ t = 0 ∧ E.errPushP ≤ errPIn ∧ E.errPushS ≤ errSIn) ∨
         (cap = 4 ∧ es.length < 4 ∧ t ≤ 1))⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (176 + Nat.max E.mallocStackNeed E.reallocStackNeed) ∗
          ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrorInnerOwn E.Block boxPtr kindBytes cap es ∗ E.ErrHeap t errPIn errSIn))
    (Reaches.pure_left fun ⟨hx0, hx1, hx2, hx3, hx4, hcase⟩ => ?_)
  rcases hcase with ⟨rfl, rfl, rfl, hpa, hsa⟩ | ⟨rfl, hlt, ht1⟩
  · refine E.enter_err_from_tier (srcTier := 0) (targetTier := 1) (errPIn := errPIn) (errSIn := errSIn)
      (errPOut := errPIn - E.errPushP) (errSOut := errSIn - E.errPushS) (by decide) (by decide) (by omega) (by omega)
      (by sep_perm) fun mErr paE saE paFloorE saFloorE hBlk hm hr _ hext _ hpaE hsaE hHeap => ?_
    have hcall := hext.prost_err_push_ok selfPtr .full boxPtr kindBytes 0 [] entry paE saE
    have hbud : LibsignalBinary.Proofs.Protocol.DefsSpecsWire.ProstPushBudgetOk 0 0 paE saE := by
      dsimp only [LibsignalBinary.Proofs.Protocol.DefsSpecsWire.ProstPushBudgetOk,
        LibsignalBinary.Proofs.Protocol.DefsSpecsWire.ProstGrowBudgetOk,
        LibsignalBinary.Proofs.Protocol.DefsSpecsWire.prostRawVecGrowOneCap]
      have h128 : 32 * Nat.max 4 (2 * 0) = 128 := by decide
      rw [h128]; refine ⟨by decide, by omega, by omega⟩
    refine Reaches.mono_pre (by
        dsimp only [prostDecodeErrorPushCallSpec]; rw [hBlk, hm, hr]
        rw [pure_eq_emp ⟨hx0, hx1, hx2, hx3, hx4, hbud⟩, emp_sepConj]; sep_perm)
      (Reaches.mono_post (fun _ => by
        dsimp only [uErrPushSpec, prostDecodeErrorPushCallSpec, prostPushCapAfter, prostPushPhysAfter,
          prostPushSlotsAfter, LibsignalBinary.Proofs.Protocol.DefsSpecsWire.prostGrowPhysAfter,
          LibsignalBinary.Proofs.Protocol.DefsSpecsWire.prostGrowSlotsAfter,
          LibsignalBinary.Proofs.Protocol.DefsSpecsWire.prostRawVecGrowOneCap]
        have h128 : 32 * Nat.max 4 (2 * 0) = 128 := by decide
        rw [hBlk, hm, hr]; simp only [↓reduceIte, List.length_nil, h128, Nat.lt_irrefl]
        exact sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hHeap _ _ (by omega) (by omega))))))))
        (hcall rb (176 + Nat.max mErr.mallocStackNeed mErr.reallocStackNeed) hsp (Nat.le_refl _)))
  · refine E.enter_err_no_alloc (srcTier := t) (targetTier := 1) (errPIn := errPIn) (errSIn := errSIn)
      (errPOut := errPIn) (errSOut := errSIn) ht1 (by decide) (Nat.le_refl _) (Nat.le_refl _)
      (by sep_perm) fun mErr paE saE paFloorE saFloorE hBlk hm hr _ hext _ hpaE hsaE hHeap => ?_
    have hcall := hext.prost_err_push_ok selfPtr .full boxPtr kindBytes 4 es entry paE saE
    have hbud : LibsignalBinary.Proofs.Protocol.DefsSpecsWire.ProstPushBudgetOk 4 es.length paE saE := by
      dsimp only [LibsignalBinary.Proofs.Protocol.DefsSpecsWire.ProstPushBudgetOk]; simp [hlt]
    refine Reaches.mono_pre (by
        dsimp only [prostDecodeErrorPushCallSpec]; rw [hBlk, hm, hr]
        rw [pure_eq_emp ⟨hx0, hx1, hx2, hx3, hx4, hbud⟩, emp_sepConj]; sep_perm)
      (Reaches.mono_post (fun _ => by
        dsimp only [uErrPushSpec, prostDecodeErrorPushCallSpec, prostPushCapAfter, prostPushPhysAfter, prostPushSlotsAfter]
        rw [hBlk, hm, hr]; simp only [hlt, ↓reduceIte, show ¬((4 : Nat) = 0) by decide]
        exact sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hHeap paE saE hpaE hsaE)))))))
        (hcall rb (176 + Nat.max mErr.mallocStackNeed mErr.reallocStackNeed) hsp (Nat.le_refl _)))

private structure CMCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) where
  mode : ChainCapMode
  depth : Nat
  ab : AllocaId → BitVec 64
  hab : (ab 0).toNat + 152 ≤ Arm64.USER_VA_LIMIT
  chainPtr : BitVec 64
  bufPtrPtr : BitVec 64
  slicePtr : BitVec 64
  dataPtr : BitVec 64
  dq : Dfrac
  bs : List (BitVec 8)
  res : Option (ProtoChainData × List (BitVec 8))
  physOut : Nat
  slotsOut : Nat
  hd2 : 2 ≤ depth
  hd32 : depth < 2 ^ 32
  hpl : ProtocolPlacementCore pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl

private abbrev CMCtx.mcs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {E : ProtoMergeEnv onExit pl ctx}
    (c : CMCtx E) : Nat :=
  E.chainSubStack c.depth

private abbrev CMCtx.tailPost : List Val → SepProp := fun _ => ⌜False⌝

private abbrev CMCtx.retPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {E : ProtoMergeEnv onExit pl ctx}
    (c : CMCtx E) : List Val → SepProp := fun rv =>
  (∃ₛ ret0 : BitVec 64, ⌜rv = [.i64 ret0]⌝ ∗
    match c.res with
    | some (ch', bs') =>
      ⌜ret0 = 0#64⌝ ∗ ProtoChainModeOwn c.mode E.Block c.chainPtr .full ch' ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - bs'.length)) bs' ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap c.physOut c.slotsOut
    | none =>
      ∃ₛ chErr : ProtoChainData, ProtoChainOwn E.Block c.chainPtr .full chErr ∗
        ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
        ProstDecodeErrLeOwn E.Block 2 ret0 ∗ E.ErrHeap 1 c.physOut c.slotsOut) ∗
  ptsToUninit (c.ab 0) 152

section CMProofs
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {E : ProtoMergeEnv onExit pl ctx} (c : CMCtx E)

private abbrev CMCtx.wp (bid : VDec.IR.BlockId) (args : List Val) : SepProp :=
  wpBlock onExit (cmCfg pl c.mcs) chainMergeIR c.ab c.retPost bid args CMCtx.tailPost

private abbrev CMCtx.cur (cur : List (BitVec 8)) : SepProp :=
  ProstBufCursorOwn c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur.length)) cur

private abbrev CMCtx.chain (ch : ProtoChainData) : SepProp :=
  ProtoChainModeOwn c.mode E.Block c.chainPtr .full ch

private theorem CMCtx.stk_slice :
    80 + 32 + E.mallocStackNeed ≤ c.mcs := (E.chainSubStack_bounds c.depth c.hd2).1
private theorem CMCtx.stk_slow :
    96 + E.mallocStackNeed ≤ c.mcs := (E.chainSubStack_bounds c.depth c.hd2).2.1
private theorem CMCtx.stk_int32 :
    192 + E.mallocStackNeed ≤ c.mcs := (E.chainSubStack_bounds c.depth c.hd2).2.2.1
private theorem CMCtx.stk_bytes :
    224 + (176 + uAllocStack E.mallocStackNeed E.reallocStackNeed E.freeStackNeed) ≤ c.mcs :=
  (E.chainSubStack_bounds c.depth c.hd2).2.2.2.1
private theorem CMCtx.stk_skip
    {sd : Nat} (hsd : sd ≤ c.depth - 1) :
    96 * (sd + 1) + 192 + E.mallocStackNeed ≤ c.mcs := by
  dsimp only [CMCtx.mcs]
  have h1 := (E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.1
  have h2 : 96 * (sd + 1) ≤ 96 * ((c.depth - 1) + 1) := Nat.mul_le_mul_left 96 (by omega)
  omega
private theorem CMCtx.stk_growF :
    112 + E.mallocStackNeed ≤ c.mcs := (E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.1
private theorem CMCtx.stk_growG :
    112 + Nat.max 64 E.reallocStackNeed ≤ c.mcs := (E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.1
private theorem CMCtx.stk_from :
    32 + E.mallocStackNeed ≤ c.mcs := (E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.2.1
private theorem CMCtx.stk_push :
    176 + Nat.max E.mallocStackNeed E.reallocStackNeed ≤ c.mcs :=
  (E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.2.2.1
private theorem CMCtx.stk_free :
    E.freeStackNeed ≤ c.mcs := (E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.2.2.2

/-! ## 3. Shared Exit & Error Cascade (`b17, b15..b16, b146..b180`) -/

private theorem cm_exit_ok
    (ch' : ProtoChainData) (bs' : List (BitVec 8)) (paCur saCur : Nat)
    (hres : c.res = some (ch', bs')) (hpa : c.physOut ≤ paCur) (hsa : c.slotsOut ≤ saCur) :
    (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain ch' ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - bs'.length)) bs' ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
    c.wp 17 [.i64 0#64] := by
  iStart as [#hctx [hab0 [hch [hcur [hdata hheap]]]]]
  wp_ret
  dsimp only [CMCtx.retPost]; rw [hres]; dsimp only
  iDestruct (E.Heap_mono hpa hsa) with [hheap] as hheap
  iSplitR [hab0]; swap; · iExact hab0
  iExists 0#64; iSplit; · rfl
  iSplit; · rfl
  iFrame

private theorem cm_exit_err_17
    (t : Nat) (errPtr : BitVec 64) (ch : ProtoChainData) (errP errS : Nat)
    (hres : c.res = none) (ht1 : t ≤ 1) (hpa : c.physOut ≤ errP) (hsa : c.slotsOut ≤ errS) :
    (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain ch ∗
      ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErrLeOwn E.Block 2 errPtr ∗ E.ErrHeap t errP errS)) ⊢
    c.wp 17 [.i64 errPtr] := by
  iStart as [#hctx [hab0 [hch [hbp [hsl [hdata [herr hheap]]]]]]]
  wp_ret
  dsimp only [CMCtx.retPost, ptsToU64]; rw [hres]; dsimp only
  iDestruct (protoChainModeOwn_to_own c.mode E.Block c.chainPtr .full ch) with [hch] as hch
  iDestruct (E.ErrHeap_mono ht1 hpa hsa) with [hheap] as hheap
  iSplitR [hab0]; swap; · iExact hab0
  iExists errPtr; iSplit; · rfl
  iExists ch; iFrame

private theorem cm_err_160
    (t cap : Nat) (errPtr mPtr mLen fPtr fLen : BitVec 64)
    (ch : ProtoChainData) (kindBytes : List (BitVec 8)) (es : List ProstStackEntry) (errP errS : Nat)
    (hres : c.res = none) (hk : ProstKindNonOwning kindBytes)
    (hcase : (cap = 0 ∧ es = [] ∧ t = 0 ∧ c.physOut + E.errPushP ≤ errP ∧ c.slotsOut + E.errPushS ≤ errS) ∨
             (cap = 4 ∧ es.length ≤ 1 ∧ t ≤ 1 ∧ c.physOut ≤ errP ∧ c.slotsOut ≤ errS)) :
    (□ ctx ∗ (ptsTo (c.ab 0) .full (leBytes64 errPtr) ∗ ptsToUninit (c.ab 0 + 8#64) 144 ∗
      c.chain ch ∗
      ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErrorInnerOwn E.Block errPtr kindBytes cap es ∗ E.ErrHeap t errP errS)) ⊢
    c.wp 160 [.i64 mPtr, .i64 mLen, .i64 fPtr, .i64 fLen] := by
  let ent : ProstStackEntry := ⟨mPtr, mLen, fPtr, fLen⟩
  have hpre : (cap = 0 ∧ es = [] ∧ t = 0 ∧ E.errPushP ≤ errP ∧ E.errPushS ≤ errS) ∨
      (cap = 4 ∧ es.length < 4 ∧ t ≤ 1) := by
    rcases hcase with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, _, _⟩
    · exact Or.inl ⟨h1, h2, h3, by omega, by omega⟩
    · exact Or.inr ⟨h1, by omega, h3⟩
  iStart as [#hctx [ha0 [ha8 [hch [hbp [hsl [hdata [herr hheap]]]]]]]]
  wp_steps
  v2_call_c c.mcs 2 g5 g0 (uErrPushSpec E t (c.ab 0) errPtr kindBytes cap es ent errP errS)
    (u_err_push_ok E t (c.ab 0) errPtr kindBytes cap es ent errP errS)
    stack (dsimp only [uErrPushSpec]; exact c.stk_push)
  dsimp only [uErrPushSpec, ent, ptsToU64]
  iSplitL [ha0 herr hheap]
  · iSplit; · exact ⟨rfl, rfl, rfl, rfl, rfl, hpre⟩
    iFrame
  iIntros [ha0 [herr hheap]]
  wp_steps; wp_jump
  iMod (forget_u64 _ _) with [ha0] as ua0
  iDestruct (u152_of_8_144 (c.ab 0)) with [ua0 ha8] as hab0
  have hle : es.length + 1 ≤ 2 := by rcases hcase with ⟨_, rfl, _, _, _⟩ | ⟨_, h2, _, _, _⟩ <;> simp; omega
  have hcap4 : prostPushCapAfter cap es.length = 4 := by
    rcases hcase with ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, h2, _, _, _⟩ <;>
      simp [prostPushCapAfter, LibsignalBinary.Proofs.Protocol.DefsSpecsWire.prostRawVecGrowOneCap]
    omega
  iDestruct (show ProstDecodeErrorInnerOwn E.Block errPtr kindBytes 4 (es ++ [ent]) ⊢ ProstDecodeErrLeOwn E.Block 2 errPtr by
    rw [← hcap4]; exact prostDecodeErrLe_after_push E.Block 2 errPtr kindBytes cap es ent hk hle hcap4) with [herr] as herr
  have hpa' : c.physOut ≤ if cap = 0 then errP - E.errPushP else errP := by
    rcases hcase with ⟨rfl, _, _, h4, _⟩ | ⟨rfl, _, _, h4, _⟩ <;> simp <;> omega
  have hsa' : c.slotsOut ≤ if cap = 0 then errS - E.errPushS else errS := by
    rcases hcase with ⟨rfl, _, _, _, h5⟩ | ⟨rfl, _, _, _, h5⟩ <;> simp <;> omega
  iApply (cm_exit_err_17 c 1 errPtr ch _ _ hres (Nat.le_refl _) hpa' hsa'); iFrame

private theorem cm_err_160_of_err0
    (errPtr mPtr mLen fPtr fLen : BitVec 64) (ch : ProtoChainData) (errP errS : Nat)
    (hres : c.res = none) (hpa : c.physOut + E.errPushP ≤ errP) (hsa : c.slotsOut + E.errPushS ≤ errS) :
    (□ ctx ∗ (ptsTo (c.ab 0) .full (leBytes64 errPtr) ∗ ptsToUninit (c.ab 0 + 8#64) 144 ∗
      c.chain ch ∗
      ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 errP errS)) ⊢
    c.wp 160 [.i64 mPtr, .i64 mLen, .i64 fPtr, .i64 fLen] := by
  iStart as [#hctx [ha0 [ha8 [hch [hbp [hsl [hdata [herr hheap]]]]]]]]
  dsimp only [ProstDecodeErr0Own]
  iDestruct herr as ⟨%kb, %hk, herr⟩
  iApply (cm_err_160 c 0 0 errPtr mPtr mLen fPtr fLen ch kb [] errP errS hres hk (Or.inl ⟨rfl, rfl, rfl, hpa, hsa⟩)); iFrame

private theorem cm_err_16
    (ch : ProtoChainData) (kindBytes : List (BitVec 8)) (paCur saCur : Nat)
    (hres : c.res = none) (hkb : kindBytes.length = 48) (hk : ProstKindNonOwning kindBytes)
    (hpa : c.physOut + E.err72P ≤ paCur) (hsa : c.slotsOut + E.err72S ≤ saCur) :
    (□ ctx ∗ (ptsTo (c.ab 0) .full kindBytes ∗ ptsToUninit (c.ab 0 + 48#64) 104 ∗
      c.chain ch ∗
      ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      E.Heap paCur saCur)) ⊢
    c.wp 16 [] := by
  have hab0 := cm_ab0_bound c.hab
  iStart as [#hctx [hkbMem [ha48 [hch [hbp [hsl [hdata hheap]]]]]]]
  wp_steps
  v2_call_c c.mcs 4 g1 g1 (uErrFromSpec E 1 (c.ab 0) kindBytes paCur saCur)
    (u_err_from_ok E 1 (c.ab 0) kindBytes paCur saCur)
    stack (dsimp only [uErrFromSpec]; exact c.stk_from)
  dsimp only [uErrFromSpec]
  iSplitL [hkbMem hheap]
  · iSplit; · exact ⟨rfl, by decide, by omega, hkb, by omega, by omega⟩
    iFrame
  iIntros %errPtr [hkbMem [herr hheap]]
  wp_jump
  iMod (forget_ptsTo hkb) with [hkbMem] as u48
  iDestruct (u152_of_48_104 (c.ab 0)) with [u48 ha48] as hab0
  iDestruct (prostDecodeErrLe_of_inner0 E.Block 2 errPtr kindBytes hk) with [herr] as herr
  iApply (cm_exit_err_17 c 1 errPtr ch (paCur - E.err72P) (saCur - E.err72S) hres (Nat.le_refl _) (by omega) (by omega)); iFrame

private theorem cm_err_15
    (k : Nat) (w : BitVec 64) (ch : ProtoChainData) (paCur saCur : Nat)
    (hres : c.res = none) (hk : k < 11) (hw : w = speTagBaseWord + BitVec.ofNat 64 k)
    (hpa : c.physOut + E.err72P ≤ paCur) (hsa : c.slotsOut + E.err72S ≤ saCur) :
    (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain ch ∗
      ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      E.Heap paCur saCur)) ⊢
    c.wp 15 [.i64 w] := by
  iStart as [#hctx [hab0 [hch [hbp [hsl [hdata hheap]]]]]]
  iDestruct (u152_to_8_40_104 (c.ab 0)) with [hab0] as [u0 [u8 ha48]]
  iMaterialize u8 as ⟨%pad, %hpad, hpadMem⟩
  wp_steps; wp_jump
  iDestruct (Entails.of_eq (ptsTo_join_word_pad40 (c.ab 0) w pad hpad)) with [u0 hpadMem] as hkbMem
  iApply (cm_err_16 c ch (leBytes64 w ++ pad) paCur saCur hres (by simp [leBytes64, hpad])
    (prostKindNonOwning_of_word pad hpad hk hw) hpa hsa); iFrame

private theorem cm_err_148
    (t cap : Nat) (errPtr : BitVec 64) (ch : ProtoChainData) (kindBytes : List (BitVec 8))
    (es : List ProstStackEntry) (errP errS : Nat)
    (hres : c.res = none) (hk : ProstKindNonOwning kindBytes)
    (hcase : (cap = 0 ∧ es = [] ∧ t = 0 ∧ c.physOut + E.errPushP ≤ errP ∧ c.slotsOut + E.errPushS ≤ errS) ∨
             (cap = 4 ∧ es.length ≤ 1 ∧ t ≤ 1 ∧ c.physOut ≤ errP ∧ c.slotsOut ≤ errS)) :
    (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain ch ∗
      ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErrorInnerOwn E.Block errPtr kindBytes cap es ∗ E.ErrHeap t errP errS)) ⊢
    c.wp 148 [.i64 errPtr] := by
  iStart as [#hctx [hab0 [hch [hbp [hsl [hdata [herr hheap]]]]]]]
  iDestruct (u152_to_8_144 (c.ab 0)) with [hab0] as [u0 ha8]
  wp_steps; wp_jump
  iApply (cm_err_160 c t cap errPtr _ _ _ _ ch kindBytes es errP errS hres hk hcase); iFrame

private theorem cm_err_148_of_err0
    (errPtr : BitVec 64) (ch : ProtoChainData) (errP errS : Nat)
    (hres : c.res = none) (hpa : c.physOut + E.errPushP ≤ errP) (hsa : c.slotsOut + E.errPushS ≤ errS) :
    (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain ch ∗
      ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 errP errS)) ⊢
    c.wp 148 [.i64 errPtr] := by
  iStart as [#hctx [hab0 [hch [hbp [hsl [hdata [herr hheap]]]]]]]
  dsimp only [ProstDecodeErr0Own]; iDestruct herr as ⟨%kb, %hk, herr⟩
  iApply (cm_err_148 c 0 0 errPtr ch kb [] errP errS hres hk (Or.inl ⟨rfl, rfl, rfl, hpa, hsa⟩)); iFrame

private theorem cm_err_147
    (ch : ProtoChainData) (kindBytes : List (BitVec 8)) (paCur saCur : Nat)
    (hres : c.res = none) (hkb : kindBytes.length = 48) (hk : ProstKindNonOwning kindBytes)
    (hpa : c.physOut + E.errP ≤ paCur) (hsa : c.slotsOut + E.errS ≤ saCur) :
    (□ ctx ∗ (ptsTo (c.ab 0) .full kindBytes ∗ ptsToUninit (c.ab 0 + 48#64) 104 ∗
      c.chain ch ∗
      ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      E.Heap paCur saCur)) ⊢
    c.wp 147 [] := by
  have hab0 := cm_ab0_bound c.hab
  have hsum := E.err_sum_eq
  iStart as [#hctx [hkbMem [ha48 [hch [hbp [hsl [hdata hheap]]]]]]]
  wp_steps
  v2_call_c c.mcs 4 g1 g1 (uErrFromSpec E 0 (c.ab 0) kindBytes paCur saCur)
    (u_err_from_ok E 0 (c.ab 0) kindBytes paCur saCur)
    stack (dsimp only [uErrFromSpec]; exact c.stk_from)
  dsimp only [uErrFromSpec]
  iSplitL [hkbMem hheap]
  · iSplit; · exact ⟨rfl, by decide, by omega, hkb, by omega, by omega⟩
    iFrame
  iIntros %errPtr [hkbMem [herr hheap]]
  wp_jump
  iMod (forget_ptsTo hkb) with [hkbMem] as u48
  iDestruct (u152_of_48_104 (c.ab 0)) with [u48 ha48] as hab0
  iApply (cm_err_148 c 0 0 errPtr ch kindBytes [] (paCur - E.err72P) (saCur - E.err72S) hres hk (Or.inl ⟨rfl, rfl, rfl, by omega, by omega⟩)); iFrame

private theorem cm_err_146
    (k : Nat) (w : BitVec 64) (ch : ProtoChainData) (paCur saCur : Nat)
    (hres : c.res = none) (hk : k < 11) (hw : w = speTagBaseWord + BitVec.ofNat 64 k)
    (hpa : c.physOut + E.errP ≤ paCur) (hsa : c.slotsOut + E.errS ≤ saCur) :
    (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain ch ∗
      ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      E.Heap paCur saCur)) ⊢
    c.wp 146 [.i64 w] := by
  iStart as [#hctx [hab0 [hch [hbp [hsl [hdata hheap]]]]]]
  iDestruct (u152_to_8_40_104 (c.ab 0)) with [hab0] as [u0 [u8 ha48]]
  iMaterialize u8 as ⟨%pad, %hpad, hpadMem⟩
  wp_steps; wp_jump
  iDestruct (Entails.of_eq (ptsTo_join_word_pad40 (c.ab 0) w pad hpad)) with [u0 hpadMem] as hkbMem
  iApply (cm_err_147 c ch (leBytes64 w ++ pad) paCur saCur hres (by simp [leBytes64, hpad])
    (prostKindNonOwning_of_word pad hpad hk hw) hpa hsa); iFrame

private theorem cm_err_166
    (errPtr mPtr mLen fPtr fLen : BitVec 64) (ch : ProtoChainData) (errP errS : Nat)
    (hres : c.res = none) (hpa : c.physOut + E.errPushP ≤ errP) (hsa : c.slotsOut + E.errPushS ≤ errS) :
    (□ ctx ∗ (ptsTo (c.ab 0) .full (leBytes64 errPtr) ∗ ptsToUninit (c.ab 0 + 8#64) 144 ∗
      c.chain ch ∗
      ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 errP errS)) ⊢
    c.wp 166 [.i64 mPtr, .i64 mLen, .i64 fPtr, .i64 fLen] := by
  let ent : ProstStackEntry := ⟨mPtr, mLen, fPtr, fLen⟩
  iStart as [#hctx [ha0 [ha8 [hch [hbp [hsl [hdata [herr hheap]]]]]]]]
  dsimp only [ProstDecodeErr0Own]; iDestruct herr as ⟨%kb, %hk, herr⟩
  wp_steps
  v2_call_c c.mcs 2 g5 g0 (uErrPushSpec E 0 (c.ab 0) errPtr kb 0 [] ent errP errS)
    (u_err_push_ok E 0 (c.ab 0) errPtr kb 0 [] ent errP errS)
    stack (dsimp only [uErrPushSpec]; exact c.stk_push)
  dsimp only [uErrPushSpec, ent, ptsToU64]
  iSplitL [ha0 herr hheap]
  · iSplit; · exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, by omega, by omega⟩⟩
    iFrame
  iIntros [ha0 [herr hheap]]
  simp only [↓reduceIte, List.nil_append]
  wp_steps; wp_jump
  iMod (forget_u64 _ _) with [ha0] as ua0
  iDestruct (u152_of_8_144 (c.ab 0)) with [ua0 ha8] as hab0
  iApply (cm_err_148 c 1 4 errPtr ch kb [ent] (errP - E.errPushP) (errS - E.errPushS) hres hk (Or.inr ⟨rfl, by simp, Nat.le_refl _, by omega, by omega⟩)); iFrame

private theorem cm_err_159
    (t cap : Nat) (errPtr : BitVec 64) (ch : ProtoChainData) (kindBytes : List (BitVec 8))
    (es : List ProstStackEntry) (errP errS : Nat)
    (hres : c.res = none) (hk : ProstKindNonOwning kindBytes)
    (hcase : (cap = 0 ∧ es = [] ∧ t = 0 ∧ c.physOut + E.errPushP ≤ errP ∧ c.slotsOut + E.errPushS ≤ errS) ∨
             (cap = 4 ∧ es.length ≤ 1 ∧ t ≤ 1 ∧ c.physOut ≤ errP ∧ c.slotsOut ≤ errS)) :
    (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain ch ∗
      ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErrorInnerOwn E.Block errPtr kindBytes cap es ∗ E.ErrHeap t errP errS)) ⊢
    c.wp 159 [.i64 errPtr] := by
  iStart as [#hctx [hab0 [hch [hbp [hsl [hdata [herr hheap]]]]]]]
  iDestruct (u152_to_8_144 (c.ab 0)) with [hab0] as [u0 ha8]
  wp_steps; wp_jump
  iApply (cm_err_160 c t cap errPtr _ _ _ _ ch kindBytes es errP errS hres hk hcase); iFrame

set_option hygiene false in
local macro "cm_drop_mk_vec" off:num ht2:ident k:ident : tactic => `(tactic| (
  iDestruct (unpack_vec_u8 E.Block (c.ab 0 + BitVec.ofNat 64 $off) _) with [hv] as ⟨%vCap, %vPtr, %hvP, hdrop0, hdrop1, hdrop2, hdropR⟩
  obtain ⟨_, hvLe, hv63, hvNz, hvBd⟩ := hvP
  have hvOff1 : (c.ab 0 + BitVec.ofNat 64 $off) + 8#64 = c.ab 0 + BitVec.ofNat 64 ($off + 8) := by bv_omega
  have hvOff2 : (c.ab 0 + BitVec.ofNat 64 $off) + 16#64 = c.ab 0 + BitVec.ofNat 64 ($off + 16) := by bv_omega
  rw [hvOff1, hvOff2]
  wp_steps
  wp_branch hvZero
  · have h0 : vCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hvZero
    subst h0; simp only [↓reduceIte]; iClear hdropR
    rw [← hvOff1, ← hvOff2]
    iMod (forget_vec_hdr _ _ _ _) with [hdrop0 hdrop1 hdrop2] as hdropOut
    iApply ($k); iFrame
  · have hnz : vCap ≠ 0 := fun h0 => by subst h0; simp at hvZero
    simp only [hnz, ↓reduceIte]
    iDestruct hdropR as [hvBs [hvU hvBlk]]
    wp_steps
    iMod (forget_ptsTo rfl) with [hvBs] as hvU0
    iDestruct (vec_uninit_join hvLe hvBd) with [hvU0 hvU] as hvFull
    v2_call_c c.mcs 1 g3 g0 (freeBlockNoRefundSpec (E.ErrHeap t) E.Block vPtr vCap errP errS E.freeStackNeed)
      (u_dealloc_err_ok E t $ht2 vPtr vCap errP errS c.hpl c.hrt)
      stack (dsimp only [freeBlockNoRefundSpec]; exact c.stk_free)
    dsimp only [freeBlockNoRefundSpec]
    iSplitL [hvFull hvBlk hheap]
    · iSplit; · exact ⟨rfl, hvNz⟩
      iFrame
    iIntros hheap
    wp_jump
    rw [← hvOff1, ← hvOff2]
    iMod (forget_vec_hdr _ _ _ _) with [hdrop0 hdrop1 hdrop2] as hdropOut
    iApply ($k); iFrame))

private theorem cm_err_151
    (t cap : Nat) (errPtr : BitVec 64) (ch : ProtoChainData) (mk : ProtoMessageKeyData)
    (kindBytes : List (BitVec 8)) (es : List ProstStackEntry) (errP errS : Nat)
    (hres : c.res = none) (hk : ProstKindNonOwning kindBytes)
    (hcase : (cap = 0 ∧ es = [] ∧ t = 0 ∧ c.physOut + E.errPushP ≤ errP ∧ c.slotsOut + E.errPushS ≤ errS) ∨
             (cap = 4 ∧ es.length ≤ 1 ∧ t ≤ 1 ∧ c.physOut ≤ errP ∧ c.slotsOut ≤ errS)) :
    (□ ctx ∗ (ProtoMessageKeyOwn E.Block (c.ab 0) .full mk ∗ ptsToUninit (c.ab 0 + 104#64) 48 ∗
      c.chain ch ∗
      ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErrorInnerOwn E.Block errPtr kindBytes cap es ∗ E.ErrHeap t errP errS)) ⊢
    c.wp 151 [.i64 errPtr] := by
  have ht2 : t ≤ 2 := by rcases hcase with ⟨_, _, rfl, _, _⟩ | ⟨_, _, ht1, _, _⟩ <;> omega
  have h64 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
  iStart as [#hctx [hmk [ha104 [hch [hbp [hsl [hdata [herr hheap]]]]]]]]
  dsimp only [ProtoMessageKeyOwn, ptsToU32]
  iDestruct hmk as ⟨%pad4, %hmkP, hv0, hv1, hv2, hv3, hidx, hpad⟩
  obtain ⟨_, hpad4⟩ := hmkP
  have hstep159 : (□ ctx ∗ (ptsToUninit (c.ab 0) 24 ∗ ptsToUninit (c.ab 0 + 24#64) 24 ∗
      ptsToUninit (c.ab 0 + 48#64) 24 ∗ ptsToUninit (c.ab 0 + 72#64) 24 ∗
      ptsTo (c.ab 0 + 96#64) .full (leBytes32 mk.index) ∗ ptsTo (c.ab 0 + 100#64) .full pad4 ∗
      ptsToUninit (c.ab 0 + 104#64) 48 ∗ c.chain ch ∗
      ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErrorInnerOwn E.Block errPtr kindBytes cap es ∗ E.ErrHeap t errP errS)) ⊢
      c.wp 159 [.i64 errPtr] := by
    iStart as [#hctx [u0 [u24 [u48 [u72 [hidx [hpad [ha104 [hch [hbp [hsl [hdata [herr hheap]]]]]]]]]]]]]
    iMod (forget_u32 _ _) with [hidx] as u96
    iMod (forget_ptsTo hpad4) with [hpad] as u100
    iDestruct (show (ptsToUninit (c.ab 0) 24 ∗ ptsToUninit (c.ab 0 + 24#64) 24 ∗
        ptsToUninit (c.ab 0 + 48#64) 24 ∗ ptsToUninit (c.ab 0 + 72#64) 24 ∗
        ptsToUninit (c.ab 0 + 96#64) 4 ∗ ptsToUninit (c.ab 0 + 100#64) 4 ∗
        ptsToUninit (c.ab 0 + 104#64) 48) ⊢ ptsToUninit (c.ab 0) 152 by
      exact Entails.of_eq (by close_uninit_split)) with [u0 u24 u48 u72 u96 u100 ha104] as hab0
    iApply (cm_err_159 c t cap errPtr ch kindBytes es errP errS hres hk hcase); iFrame
  have hstep157 : (□ ctx ∗ (ptsToUninit (c.ab 0) 24 ∗ ptsToUninit (c.ab 0 + 24#64) 24 ∗
      ptsToUninit (c.ab 0 + 48#64) 24 ∗ RustVecU8Own E.Block (c.ab 0 + 72#64) .full mk.seed ∗
      ptsTo (c.ab 0 + 96#64) .full (leBytes32 mk.index) ∗ ptsTo (c.ab 0 + 100#64) .full pad4 ∗
      ptsToUninit (c.ab 0 + 104#64) 48 ∗ c.chain ch ∗
      ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErrorInnerOwn E.Block errPtr kindBytes cap es ∗ E.ErrHeap t errP errS)) ⊢
      c.wp 157 [.i64 errPtr] := by
    iStart as [#hctx [u0 [u24 [u48 [hv [hidx [hpad [ha104 [hch [hbp [hsl [hdata [herr hheap]]]]]]]]]]]]]
    cm_drop_mk_vec 72 ht2 hstep159
  have hstep155 : (□ ctx ∗ (ptsToUninit (c.ab 0) 24 ∗ ptsToUninit (c.ab 0 + 24#64) 24 ∗
      RustVecU8Own E.Block (c.ab 0 + 48#64) .full mk.iv ∗ RustVecU8Own E.Block (c.ab 0 + 72#64) .full mk.seed ∗
      ptsTo (c.ab 0 + 96#64) .full (leBytes32 mk.index) ∗ ptsTo (c.ab 0 + 100#64) .full pad4 ∗
      ptsToUninit (c.ab 0 + 104#64) 48 ∗ c.chain ch ∗
      ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErrorInnerOwn E.Block errPtr kindBytes cap es ∗ E.ErrHeap t errP errS)) ⊢
      c.wp 155 [.i64 errPtr] := by
    iStart as [#hctx [u0 [u24 [hv [hv3 [hidx [hpad [ha104 [hch [hbp [hsl [hdata [herr hheap]]]]]]]]]]]]]
    cm_drop_mk_vec 48 ht2 hstep157
  have hstep153 : (□ ctx ∗ (ptsToUninit (c.ab 0) 24 ∗ RustVecU8Own E.Block (c.ab 0 + 24#64) .full mk.macKey ∗
      RustVecU8Own E.Block (c.ab 0 + 48#64) .full mk.iv ∗ RustVecU8Own E.Block (c.ab 0 + 72#64) .full mk.seed ∗
      ptsTo (c.ab 0 + 96#64) .full (leBytes32 mk.index) ∗ ptsTo (c.ab 0 + 100#64) .full pad4 ∗
      ptsToUninit (c.ab 0 + 104#64) 48 ∗ c.chain ch ∗
      ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErrorInnerOwn E.Block errPtr kindBytes cap es ∗ E.ErrHeap t errP errS)) ⊢
      c.wp 153 [.i64 errPtr] := by
    iStart as [#hctx [u0 [hv [hv2 [hv3 [hidx [hpad [ha104 [hch [hbp [hsl [hdata [herr hheap]]]]]]]]]]]]]
    cm_drop_mk_vec 24 ht2 hstep155
  iDestruct (unpack_vec_u8 E.Block (c.ab 0) mk.cipherKey) with [hv0] as ⟨%vCap, %vPtr, %hvP, hv00, hv01, hv02, hvRest⟩
  obtain ⟨_, hvLe, hv63, hvNz, hvBd⟩ := hvP
  wp_steps
  wp_branch hvZero
  · have h0 : vCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hvZero
    subst h0; simp only [↓reduceIte]; iClear hvRest
    iMod (forget_vec_hdr _ _ _ _) with [hv00 hv01 hv02] as u0
    iApply (hstep153); iFrame
  · have hnz : vCap ≠ 0 := fun h0 => by subst h0; simp at hvZero
    simp only [hnz, ↓reduceIte]
    iDestruct hvRest as [hvBs [hvU hvBlk]]
    wp_steps
    iMod (forget_ptsTo rfl) with [hvBs] as hvU0
    iDestruct (vec_uninit_join hvLe hvBd) with [hvU0 hvU] as hvFull
    v2_call_c c.mcs 1 g3 g0 (freeBlockNoRefundSpec (E.ErrHeap t) E.Block vPtr vCap errP errS E.freeStackNeed)
      (u_dealloc_err_ok E t ht2 vPtr vCap errP errS c.hpl c.hrt)
      stack (dsimp only [freeBlockNoRefundSpec]; exact c.stk_free)
    dsimp only [freeBlockNoRefundSpec]
    iSplitL [hvFull hvBlk hheap]
    · iSplit; · exact ⟨rfl, hvNz⟩
      iFrame
    iIntros hheap
    wp_jump
    iMod (forget_vec_hdr _ _ _ _) with [hv00 hv01 hv02] as u0
    iApply (hstep153); iFrame

private theorem cm_err_151_of_err0
    (errPtr : BitVec 64) (ch : ProtoChainData) (mk : ProtoMessageKeyData) (errP errS : Nat)
    (hres : c.res = none) (hpa : c.physOut + E.errPushP ≤ errP) (hsa : c.slotsOut + E.errPushS ≤ errS) :
    (□ ctx ∗ (ProtoMessageKeyOwn E.Block (c.ab 0) .full mk ∗ ptsToUninit (c.ab 0 + 104#64) 48 ∗
      c.chain ch ∗
      ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 errP errS)) ⊢
    c.wp 151 [.i64 errPtr] := by
  iStart as [#hctx [hmk [ha104 [hch [hbp [hsl [hdata [herr hheap]]]]]]]]
  dsimp only [ProstDecodeErr0Own]; iDestruct herr as ⟨%kb, %hk, herr⟩
  iApply (cm_err_151 c 0 0 errPtr ch mk kb [] errP errS hres hk (Or.inl ⟨rfl, rfl, rfl, hpa, hsa⟩)); iFrame

private theorem cm_err_150_pad40
    (k : Nat) (w : BitVec 64) (ch : ProtoChainData) (mk : ProtoMessageKeyData) (pad : List (BitVec 8))
    (paCur saCur : Nat) (hres : c.res = none) (hpad : pad.length = 40) (hk : k < 11)
    (hw : w = speTagBaseWord + BitVec.ofNat 64 k)
    (hpa : c.physOut + E.errP ≤ paCur) (hsa : c.slotsOut + E.errS ≤ saCur) :
    (□ ctx ∗ (ProtoMessageKeyOwn E.Block (c.ab 0) .full mk ∗ ptsToUninit (c.ab 0 + 104#64) 8 ∗
      ptsTo (c.ab 0 + 112#64) .full pad ∗ c.chain ch ∗
      ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      E.Heap paCur saCur)) ⊢
    c.wp 150 [.i64 w] := by
  have hb104 := cm_ab0_off_bound c.hab (off := 104) (sz := 48) (by omega)
  have hsum := E.err_sum_eq
  iStart as [#hctx [hmk [u104 [hpadMem [hch [hbp [hsl [hdata hheap]]]]]]]]
  wp_steps
  rw [show BitVec.ofNat 64 (152 + 18446744073709551568) = 104#64 from rfl]
  wp_steps
  have hj := ptsTo_join_word_pad40 (c.ab 0 + 104#64) w pad hpad
  rw [show (c.ab 0 + 104#64) + 8#64 = c.ab 0 + 112#64 by bv_omega] at hj
  iDestruct (Entails.of_eq hj) with [u104 hpadMem] as h48
  v2_call_c c.mcs 4 g1 g1 (uErrFromSpec E 0 (c.ab 0 + 104#64) (leBytes64 w ++ pad) paCur saCur)
    (u_err_from_ok E 0 (c.ab 0 + 104#64) (leBytes64 w ++ pad) paCur saCur)
    stack (dsimp only [uErrFromSpec]; exact c.stk_from)
  dsimp only [uErrFromSpec]
  iSplitL [h48 hheap]
  · iSplit; · exact ⟨rfl, by decide, hb104, by simp [leBytes64, hpad], by omega, by omega⟩
    iFrame
  iIntros %errPtr [h48 [herr hheap]]
  wp_steps; wp_jump
  iMod (forget_ptsTo (show (leBytes64 w ++ pad).length = 48 by simp [leBytes64, hpad])) with [h48] as ha104
  iApply (cm_err_151 c 0 0 errPtr ch mk (leBytes64 w ++ pad) [] (paCur - E.err72P) (saCur - E.err72S) hres
    (prostKindNonOwning_of_word pad hpad hk hw) (Or.inl ⟨rfl, rfl, rfl, by omega, by omega⟩)); iFrame

private theorem cm_err_150
    (k : Nat) (w : BitVec 64) (ch : ProtoChainData) (mk : ProtoMessageKeyData) (paCur saCur : Nat)
    (hres : c.res = none) (hk : k < 11) (hw : w = speTagBaseWord + BitVec.ofNat 64 k)
    (hpa : c.physOut + E.errP ≤ paCur) (hsa : c.slotsOut + E.errS ≤ saCur) :
    (□ ctx ∗ (ProtoMessageKeyOwn E.Block (c.ab 0) .full mk ∗ ptsToUninit (c.ab 0 + 104#64) 48 ∗
      c.chain ch ∗
      ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      E.Heap paCur saCur)) ⊢
    c.wp 150 [.i64 w] := by
  iStart as [#hctx [hmk [ha104 [hch [hbp [hsl [hdata hheap]]]]]]]
  iDestruct (u48_to_8_40 (c.ab 0)) with [ha104] as [u104 u112]
  iMaterialize u112 as ⟨%pad, %hpad, hpadMem⟩
  iApply (cm_err_150_pad40 c k w ch mk pad paCur saCur hres hpad hk hw hpa hsa); iFrame

private theorem cm_err_180
    (errPtr mPtr mLen fPtr fLen : BitVec 64) (ch : ProtoChainData) (mk : ProtoMessageKeyData)
    (errP errS : Nat) (hres : c.res = none)
    (hpa : c.physOut + E.errPushP ≤ errP) (hsa : c.slotsOut + E.errPushS ≤ errS) :
    (□ ctx ∗ (ProtoMessageKeyOwn E.Block (c.ab 0) .full mk ∗ ptsTo (c.ab 0 + 104#64) .full (leBytes64 errPtr) ∗
      ptsToUninit (c.ab 0 + 112#64) 40 ∗ c.chain ch ∗
      ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 errP errS)) ⊢
    c.wp 180 [.i64 mPtr, .i64 mLen, .i64 fPtr, .i64 fLen] := by
  let ent : ProstStackEntry := ⟨mPtr, mLen, fPtr, fLen⟩
  iStart as [#hctx [hmk [h104 [u112 [hch [hbp [hsl [hdata [herr hheap]]]]]]]]]
  dsimp only [ProstDecodeErr0Own]; iDestruct herr as ⟨%kb, %hk, herr⟩
  wp_steps
  v2_call_c c.mcs 2 g5 g0 (uErrPushSpec E 0 (c.ab 0 + 104#64) errPtr kb 0 [] ent errP errS)
    (u_err_push_ok E 0 (c.ab 0 + 104#64) errPtr kb 0 [] ent errP errS)
    stack (dsimp only [uErrPushSpec]; exact c.stk_push)
  dsimp only [uErrPushSpec, ent, ptsToU64]
  iSplitL [h104 herr hheap]
  · iSplit; · exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, by omega, by omega⟩⟩
    iFrame
  iIntros [h104 [herr hheap]]
  simp only [↓reduceIte, List.nil_append]
  wp_steps
  rw [show BitVec.ofNat 64 (152 + 18446744073709551568) = 104#64 from rfl]
  wp_steps; wp_jump
  iMod (forget_u64 _ _) with [h104] as u104
  iDestruct (u48_of_8_40 (c.ab 0)) with [u104 u112] as ha104
  iApply (cm_err_151 c 1 4 errPtr ch mk kb [ent] (errP - E.errPushP) (errS - E.errPushS) hres hk (Or.inr ⟨rfl, by simp, Nat.le_refl _, by omega, by omega⟩)); iFrame

private theorem cm_err_170
    (wtVal : BitVec 64) (ch : ProtoChainData) (paCur saCur : Nat)
    (hres : c.res = none) (hpa : c.physOut + E.errP ≤ paCur) (hsa : c.slotsOut + E.errS ≤ saCur) :
    (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain ch ∗
      ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      E.Heap paCur saCur)) ⊢
    c.wp 170 [.i64 wtVal] := by
  have hb104 := cm_ab0_off_bound c.hab (off := 104) (sz := 48) (by omega)
  have hsum := E.err_sum_eq
  iStart as [#hctx [hab0 [hch [hbp [hsl [hdata hheap]]]]]]
  iDestruct (show ptsToUninit (c.ab 0) 152 ⊢
      ptsToUninit (c.ab 0) 104 ∗ ptsToUninit (c.ab 0 + 104#64) 8 ∗ ptsToUninit (c.ab 0 + 112#64) 1 ∗
      ptsToUninit (c.ab 0 + 113#64) 1 ∗ ptsToUninit (c.ab 0 + 114#64) 38 by
    exact Entails.of_eq (by symm; close_uninit_split)) with [hab0] as [u0 [u104 [u112 [u113 u114]]]]
  iMaterialize u114 as ⟨%pad, %hpad, hpadMem⟩
  wp_steps
  rw [show BitVec.ofNat 64 (152 + 18446744073709551576) = 112#64 from rfl]
  wp_steps
  rw [show BitVec.ofNat 64 (152 + 18446744073709551577) = 113#64 from rfl]
  wp_steps
  rw [show BitVec.ofNat 64 (152 + 18446744073709551568) = 104#64 from rfl]
  wp_steps
  let w : BitVec 64 := 4#64 &&& 281474976710655#64 ||| 9223372036854775808#64 ||| 2#64
  let kb : List (BitVec 8) := leBytes64 w ++ (BitVec.truncate 8 wtVal :: BitVec.truncate 8 2#32 :: pad)
  have hj := ptsTo_join_wt_pad38 (c.ab 0 + 104#64) w (BitVec.truncate 8 wtVal) (BitVec.truncate 8 2#32) pad hpad
  rw [show (c.ab 0 + 104#64) + 8#64 = c.ab 0 + 112#64 by bv_omega,
      show (c.ab 0 + 104#64) + 9#64 = c.ab 0 + 113#64 by bv_omega,
      show (c.ab 0 + 104#64) + 10#64 = c.ab 0 + 114#64 by bv_omega] at hj
  iDestruct (Entails.of_eq hj) with [u104 u112 u113 hpadMem] as h48
  v2_call_c c.mcs 4 g1 g1 (uErrFromSpec E 0 (c.ab 0 + 104#64) kb paCur saCur)
    (u_err_from_ok E 0 (c.ab 0 + 104#64) kb paCur saCur)
    stack (dsimp only [uErrFromSpec]; exact c.stk_from)
  dsimp only [uErrFromSpec]
  iSplitL [h48 hheap]
  · iSplit; · exact ⟨rfl, by decide, hb104, by simp [kb, leBytes64, hpad], by omega, by omega⟩
    iFrame
  iIntros %errPtr [h48 [herr hheap]]
  wp_steps; wp_jump
  iMod (forget_ptsTo (show kb.length = 48 by simp [kb, leBytes64, hpad])) with [h48] as u104_48
  iDestruct (u152_of_104_48 (c.ab 0)) with [u0 u104_48] as hab0
  have hkw : ProstKindNonOwning kb :=
    prostKindNonOwning_of_word (k := 6) _ (by simp [hpad]) (by decide) (by dsimp only [w, speTagBaseWord]; decide)
  iApply (cm_err_159 c 0 0 errPtr ch kb [] (paCur - E.err72P) (saCur - E.err72S) hres hkw (Or.inl ⟨rfl, rfl, rfl, by omega, by omega⟩)); iFrame

private theorem pack_ck_err_147_pair
    (k : Nat) (w0 w1 : BitVec 64) (ch : ProtoChainData) (paCur saCur : Nat)
    (hres : c.res = none) (hk : k < 11) (hw : w0 = speTagBaseWord + BitVec.ofNat 64 k)
    (hpa : c.physOut + E.errP ≤ paCur) (hsa : c.slotsOut + E.errS ≤ saCur) :
    (□ ctx ∗ (ptsTo (c.ab 0) .full (leBytes64 w0) ∗ ptsTo (c.ab 0 + 8#64) .full (leBytes64 w1) ∗
      ptsToUninit (c.ab 0 + 16#64) 32 ∗ ptsToUninit (c.ab 0 + 48#64) 104 ∗
      c.chain ch ∗
      ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      E.Heap paCur saCur)) ⊢
    c.wp 147 [] := by
  iStart as [#hctx [h0 [h8 [u16 [ha48 [hch [hbp [hsl [hdata hheap]]]]]]]]]
  iMaterialize u16 as ⟨%pad32, %hpad32, hpadMem⟩
  iDestruct (Entails.of_eq (ptsTo_join_pair_pad32 (c.ab 0) w0 w1 pad32 hpad32)) with [h0 h8 hpadMem] as hkb
  iApply (cm_err_147 c ch (leBytes64 w0 ++ (leBytes64 w1 ++ pad32)) paCur saCur hres
    (by simp [leBytes64, hpad32])
    (prostKindNonOwning_of_word (leBytes64 w1 ++ pad32) (by simp [leBytes64, hpad32]) hk hw) hpa hsa); iFrame

private theorem pack_err_16_pair
    (k : Nat) (w0 w1 : BitVec 64) (ch : ProtoChainData) (paCur saCur : Nat)
    (hres : c.res = none) (hk : k < 11) (hw : w0 = speTagBaseWord + BitVec.ofNat 64 k)
    (hpa : c.physOut + E.err72P ≤ paCur) (hsa : c.slotsOut + E.err72S ≤ saCur) :
    (□ ctx ∗ (ptsTo (c.ab 0) .full (leBytes64 w0) ∗ ptsTo (c.ab 0 + 8#64) .full (leBytes64 w1) ∗
      ptsToUninit (c.ab 0 + 16#64) 32 ∗ ptsToUninit (c.ab 0 + 48#64) 104 ∗
      c.chain ch ∗
      ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      E.Heap paCur saCur)) ⊢
    c.wp 16 [] := by
  iStart as [#hctx [h0 [h8 [u16 [ha48 [hch [hbp [hsl [hdata hheap]]]]]]]]]
  iMaterialize u16 as ⟨%pad32, %hpad32, hpadMem⟩
  iDestruct (Entails.of_eq (ptsTo_join_pair_pad32 (c.ab 0) w0 w1 pad32 hpad32)) with [h0 h8 hpadMem] as hkb
  iApply (cm_err_16 c ch (leBytes64 w0 ++ (leBytes64 w1 ++ pad32)) paCur saCur hres
    (by simp [leBytes64, hpad32])
    (prostKindNonOwning_of_word (leBytes64 w1 ++ pad32) (by simp [leBytes64, hpad32]) hk hw) hpa hsa); iFrame

/-! ## 4. `MessageKey` Push (`b125..b127`), Field Dispatch (`b69`), Loop (`b60`), & Tag 4 (`b38`) -/

private theorem cm_copy_mk_126
    (cap' : Nat) (bufPtr' d1 d2 tRem : BitVec 64)
    (mk : ProtoMessageKeyData) (ch : ProtoChainData) (pa' sa' : Nat) (Frame : SepProp)
    (hch104 : c.chainPtr.toNat + 104 ≤ 2 ^ 64)
    (hlt_cap : ch.messageKeys.length < cap')
    (hc63 : cap' < 2 ^ 63) (h104c63 : 104 * cap' < 2 ^ 63)
    (hbp_ne : bufPtr' ≠ 0#64) (hbp_al : bufPtr'.toNat % 8 = 0)
    (hbp_bd : bufPtr'.toNat + 104 * cap' ≤ 2 ^ 64)
    (hk : (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ RustVecU8Own E.Block c.chainPtr .full ch.senderRatchetKey ∗
        RustVecU8Own E.Block (c.chainPtr + 24#64) .full ch.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyExactCapOwn E.Block (c.chainPtr + 48#64) .full cap' (ch.messageKeys ++ [mk]) ∗
        OptProtoChainKeyOwn E.Block (c.chainPtr + 72#64) .full ch.chainKey ∗
        E.Heap pa' sa' ∗ Frame)) ⊢
      c.wp 45 [.i64 0#64, .i64 c.bufPtrPtr, .i64 tRem, .i64 c.chainPtr, .i64 1#64, .i64 d1, .i64 d2]) :
    (□ ctx ∗ (ProtoMessageKeyOwn E.Block (c.ab 0) .full mk ∗ ptsToUninit (c.ab 0 + 104#64) 48 ∗
      RustVecU8Own E.Block c.chainPtr .full ch.senderRatchetKey ∗
      RustVecU8Own E.Block (c.chainPtr + 24#64) .full ch.senderRatchetKeyPrivate ∗
      ptsTo (c.chainPtr + 48#64) .full (leBytes64 (BitVec.ofNat 64 cap')) ∗
      ptsTo (c.chainPtr + 56#64) .full (leBytes64 bufPtr') ∗
      ptsTo (c.chainPtr + 64#64) .full (leBytes64 (BitVec.ofNat 64 ch.messageKeys.length)) ∗
      ProtoMessageKeySliceOwn E.Block bufPtr' .full ch.messageKeys ∗
      ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (cap' - ch.messageKeys.length)) ∗
      E.Block bufPtr' (104 * cap') ∗
      OptProtoChainKeyOwn E.Block (c.chainPtr + 72#64) .full ch.chainKey ∗
      E.Heap pa' sa' ∗ Frame)) ⊢
    c.wp 126 [.i64 c.chainPtr, .i64 (BitVec.ofNat 64 ch.messageKeys.length), .i64 c.bufPtrPtr, .i64 tRem, .i64 1#64, .i64 d1, .i64 d2] := by
  let len := ch.messageKeys.length
  let dst := bufPtr' + BitVec.ofNat 64 (104 * len)
  have h64 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
  have h104_lt64 : 104 * len < 2 ^ 64 := by dsimp only [len]; omega
  have hdst104 : dst.toNat + 104 ≤ 2 ^ 64 := by
    dsimp only [dst]
    rw [BitVec.toNat_add, ofNat64_toNat h104_lt64, Nat.mod_eq_of_lt (by dsimp only [len]; omega)]
    dsimp only [len]; omega
  have hu_tail : ptsToUninit dst (104 * (cap' - len)) =
      (ptsToUninit dst 104 ∗ ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (len + 1))) (104 * (cap' - (len + 1)))) := by
    have hsplit := ptsToUninit_add (addr := dst) (m := 104) (n := 104 * (cap' - (len + 1))) (by dsimp only [len]; omega)
    have hadd : dst + 104#64 = bufPtr' + BitVec.ofNat 64 (104 * (len + 1)) := by
      dsimp only [dst]; rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, ofNat64_toNat h104_lt64, show (104#64 : BitVec 64).toNat = 104 from rfl,
          ofNat64_toNat (by dsimp only [len]; omega), Nat.mod_eq_of_lt (by dsimp only [len]; omega)]; omega
    rw [hadd] at hsplit; rwa [show 104 + 104 * (cap' - (len + 1)) = 104 * (cap' - len) by dsimp only [len]; omega] at hsplit
  iStart as [#hctx [hmk [ha104 [hsrk [hsrkp [hcap [hptr [hlen [hslice [huTail [hblk [hck [hheap hfr]]]]]]]]]]]]]
  iDestruct (reloc_protoMessageKey E.Block .full mk (c.ab 0) dst hdst104) with [hmk] as ⟨%mkRaw, %hraw104, hsrcRaw, hwand⟩
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hcat⟩ := split_bytes_104 hraw104
  have hsrc_sp : ptsTo (c.ab 0) .full mkRaw =
      (ptsTo (c.ab 0) .full c0 ∗
       ptsTo (c.ab 0 + 16#64) .full c1 ∗
       ptsTo (c.ab 0 + 32#64) .full c2 ∗
       ptsTo (c.ab 0 + 48#64) .full c3 ∗
       ptsTo (c.ab 0 + 64#64) .full c4 ∗
       ptsTo (c.ab 0 + 80#64) .full c5 ∗
       ptsTo (c.ab 0 + 96#64) .full c6) := by
    rw [hcat]; exact ptsTo_chunks_104 (c.ab 0) .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6
  have hdst_comb :
      (ptsTo dst .full (leBytes128 (word128OfBytesLE c0 0)) ∗
       ptsTo (dst + 16#64) .full (leBytes128 (word128OfBytesLE c1 0)) ∗
       ptsTo (dst + 32#64) .full (leBytes128 (word128OfBytesLE c2 0)) ∗
       ptsTo (dst + 48#64) .full (leBytes128 (word128OfBytesLE c3 0)) ∗
       ptsTo (dst + 64#64) .full (leBytes128 (word128OfBytesLE c4 0)) ∗
       ptsTo (dst + 80#64) .full (leBytes128 (word128OfBytesLE c5 0)) ∗
       ptsTo (dst + 96#64) .full (leBytes64 (word64OfBytesLE c6 0))) = ptsTo dst .full mkRaw := by
    symm; rw [hcat, ptsTo_chunks_104 dst .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6]
    rw [leBytes128_of_len16 hc0, leBytes128_of_len16 hc1, leBytes128_of_len16 hc2,
        leBytes128_of_len16 hc3, leBytes128_of_len16 hc4, leBytes128_of_len16 hc5, leBytes64_of_len8 hc6]
  iDestruct (Entails.of_eq hsrc_sp) with [hsrcRaw] as [s0 [s1 [s2 [s3 [s4 [s5 s6]]]]]]
  iDestruct (Entails.of_eq hu_tail) with [huTail] as [hdstU huRest]
  iDestruct (Entails.of_eq (uninit_chunks_104 dst hdst104)) with [hdstU] as [d0 [d1u [d2u [d3u [d4u [d5u d6u]]]]]]
  iDestruct (Entails.rfl) with [ha104 hsrk hsrkp hcap hslice huRest hblk hck hheap hfr hwand] as hkeep
  have hmadd : bufPtr' + BitVec.ofNat 64 ch.messageKeys.length * BitVec.zeroExtend 64 (104#32) = dst :=
    madd_104_eq bufPtr' len h104_lt64
  have hlen_succ : BitVec.ofNat 64 len + 1#64 = BitVec.ofNat 64 (len + 1) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, ofNat64_toNat (by omega),
      show (1#64 : BitVec 64).toNat = 1 from rfl, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  rw [hmadd]
  wp_steps; wp_jump
  rw [hlen_succ]
  iDestruct hkeep as [ha104 [hsrk [hsrkp [hcap [hslice [huRest [hblk [hck [hheap [hfr hwand]]]]]]]]]]
  iDestruct (Entails.of_eq hdst_comb) with [d0 d1u d2u d3u d4u d5u d6u] as hdstRaw
  iDestruct (Entails.of_eq hsrc_sp.symm) with [s0 s1 s2 s3 s4 s5 s6] as hsrcRaw
  iDestruct (ipm_grab (P := ptsTo dst .full mkRaw)) with [hdstRaw hwand] as hdstMk
  iDestruct (Entails.of_eq (protoMessageKeySliceOwn_append E.Block .full ch.messageKeys mk bufPtr' h104_lt64).symm)
    with [hslice hdstMk] as hslice'
  iMod (forget_ptsTo hraw104) with [hsrcRaw] as ha0_104
  iDestruct (u152_of_104_48 (c.ab 0)) with [ha0_104 ha104] as hab0
  have hc_ne0 : cap' ≠ 0 := by omega
  iDestruct (show (ptsTo (c.chainPtr + 48#64) .full (leBytes64 (BitVec.ofNat 64 cap')) ∗
      ptsTo (c.chainPtr + 56#64) .full (leBytes64 bufPtr') ∗
      ptsTo (c.chainPtr + 64#64) .full (leBytes64 (BitVec.ofNat 64 (len + 1))) ∗
      ProtoMessageKeySliceOwn E.Block bufPtr' .full (ch.messageKeys ++ [mk]) ∗
      ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (len + 1))) (104 * (cap' - (len + 1))) ∗
      E.Block bufPtr' (104 * cap')) ⊢
      VecProtoMessageKeyExactCapOwn E.Block (c.chainPtr + 48#64) .full cap' (ch.messageKeys ++ [mk]) by
    unfold VecProtoMessageKeyExactCapOwn ptsToU64
    have hhdr24 : (c.chainPtr + 48#64).toNat + 24 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    iStart as [x0 [x1 [x2 [x3 [x4 x5]]]]]
    iExists bufPtr'; simp only [hc_ne0, ↓reduceIte, List.length_append, List.length_singleton]
    iSplit; · exact ⟨hhdr24, by omega, hc63, h104c63, hbp_ne, hbp_al, hbp_bd⟩
    rw [show (c.chainPtr + 48#64) + 8#64 = c.chainPtr + 56#64 by bv_omega,
        show (c.chainPtr + 48#64) + 16#64 = c.chainPtr + 64#64 by bv_omega]
    iFrame) with [hcap hptr hlen hslice' huRest hblk] as hvec
  iApply (hk); iFrame

private theorem cm_mk_push_125
    (d1 d2 tRem : BitVec 64) (mk : ProtoMessageKeyData) (ch : ProtoChainData)
    (paCur saCur : Nat) (Frame : SepProp)
    (hlen_cap : ch.messageKeys.length < E.lenCap)
    (hpa_in : E.grow104P c.mode ch.messageKeys.length ≤ paCur)
    (hsa_in : E.grow104S c.mode ch.messageKeys.length ≤ saCur)
    (hk : ∀ paNext saNext : Nat,
      paCur - E.grow104P c.mode ch.messageKeys.length ≤ paNext →
      saCur - E.grow104S c.mode ch.messageKeys.length ≤ saNext →
      (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain
          { ch with messageKeys := ch.messageKeys ++ [mk] } ∗ E.Heap paNext saNext ∗ Frame)) ⊢
      c.wp 45 [.i64 0#64, .i64 c.bufPtrPtr, .i64 tRem, .i64 c.chainPtr, .i64 1#64, .i64 d1, .i64 d2]) :
    (□ ctx ∗ (ProtoMessageKeyOwn E.Block (c.ab 0) .full mk ∗ ptsToUninit (c.ab 0 + 104#64) 48 ∗
      c.chain ch ∗ E.Heap paCur saCur ∗ Frame)) ⊢
    c.wp 125 [.i64 c.chainPtr, .i64 c.bufPtrPtr, .i64 tRem, .i64 1#64, .i64 d1, .i64 d2] := by
  have h64 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
  iStart as [#hctx [hmk [ha104 [hch [hheap hfr]]]]]
  iDestruct (unpack_chain_mode_for_push c.mode E.Block c.chainPtr ch) with [hch] as
    ⟨%cap, %hchP, hsrk, hsrkp, hvec, hck⟩
  obtain ⟨hch104, hcap_mode⟩ := hchP
  dsimp only [VecProtoMessageKeyExactCapOwn, ptsToU64]
  iDestruct hvec as ⟨%bufPtr, %hvecP, hcap, hptr, hlen, hvecRest⟩
  obtain ⟨hhdr24, hle_cap, hc63, h104c63, hbp_ne, hbp_al, hbp_bd⟩ := hvecP
  rw [show (c.chainPtr + 48#64) + 8#64 = c.chainPtr + 56#64 by bv_omega,
      show (c.chainPtr + 48#64) + 16#64 = c.chainPtr + 64#64 by bv_omega]
  wp_steps
  wp_branch heq
  · have hcap_eq : ch.messageKeys.length = cap := by
      simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at heq
      have ht := congrArg BitVec.toNat heq
      rwa [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at ht
    by_cases hc0 : cap = 0
    · have hnil : ch.messageKeys = [] := List.eq_nil_of_length_eq_zero (hcap_eq.trans hc0)
      subst hc0
      have hpa_f : E.grow104P c.mode 0 ≤ paCur := by rwa [hnil, List.length_nil] at hpa_in
      have hsa_f : E.grow104S c.mode 0 ≤ saCur := by rwa [hnil, List.length_nil] at hsa_in
      simp only [↓reduceIte, hnil, List.length_nil]; iClear hvecRest
      wp_steps
      v2_call_c c.mcs 3 g1 g0
        (uGrow104FreshSpec E.Heap E.Block E.mallocStackNeed (E.grow104P c.mode 0) (E.grow104S c.mode 0) (c.chainPtr + 48#64) bufPtr paCur saCur)
        (E.grow_104_fresh_ok c.mode (c.chainPtr + 48#64) bufPtr paCur saCur)
        stack (dsimp only [uGrow104FreshSpec]; exact c.stk_growF)
      dsimp only [uGrow104FreshSpec, ptsToU64]
      rw [show (c.chainPtr + 48#64) + 8#64 = c.chainPtr + 56#64 by bv_omega]
      iSplitL [hcap hptr hheap]
      · iSplit; · exact ⟨rfl, by omega, hpa_f, hsa_f⟩
        iFrame
      iIntros ⟨%newPtr, %hnpP, hcap, hptr, huNew, hblkNew, hheap⟩
      obtain ⟨hnp_ne, hnp_al16, _, hnp_bd⟩ := hnpP
      wp_jump
      iApply (cm_copy_mk_126 c 4 newPtr d1 d2 tRem mk { ch with messageKeys := [] }
        (paCur - E.grow104P c.mode 0) (saCur - E.grow104S c.mode 0) Frame
        hch104 (by simp) (by decide) (by decide) hnp_ne (by omega) hnp_bd (by
          iStart as [#hctx [hab0 [hsrk [hsrkp [hvec' [hck [hheap hfr]]]]]]]
          iDestruct (pack_chain_mode_after_push c.mode E.Block c.chainPtr { ch with messageKeys := [] } mk 4 hch104 (fun _ => rfl))
            with [hsrk hsrkp hvec' hck] as hch'
          have hch_eq : ({ { ch with messageKeys := [] } with messageKeys := [] ++ [mk] } : ProtoChainData) =
              { ch with messageKeys := ch.messageKeys ++ [mk] } := by simp [hnil]
          rw [hch_eq]
          iApply (hk _ _ (by rw [hnil, List.length_nil]) (by rw [hnil, List.length_nil])); iFrame))
      dsimp only [ProtoMessageKeySliceOwn]; simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]
      iSplitL []; · iExact #hctx
      iSplitL [hmk]; · iExact hmk
      iSplitL [ha104]; · iExact ha104
      iSplitL [hsrk]; · iExact hsrk
      iSplitL [hsrkp]; · iExact hsrkp
      iSplitL [hcap]; · iExact hcap
      iSplitL [hptr]; · iExact hptr
      iSplitL [hlen]; · iExact hlen
      iSplitL []; · iPureIntro
      iFrame
    · have h1 : 1 ≤ ch.messageKeys.length := by omega
      obtain ⟨hnc_gt, hnc63, h104nc63⟩ := grow_mk_cap_bounds hlen_cap E.lenCap_le h1
      simp only [hc0, ↓reduceIte]
      iDestruct hvecRest as [hslice [huTail hblk]]
      iDestruct (relocAny_mkSlice E.Block .full ch.messageKeys (by omega) bufPtr) with [hslice] as
        ⟨%sliceRaw, %Hslice, %hslP, hrawMem, hHslice⟩
      obtain ⟨hsl_len, hsl_restore⟩ := hslP
      subst hcap_eq
      let newCap := rawVecGrowOneCap ch.messageKeys.length
      have hu_zero : ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * ch.messageKeys.length))
          (104 * (ch.messageKeys.length - ch.messageKeys.length)) =
          ptsToUninit (bufPtr + BitVec.ofNat 64 sliceRaw.length) (104 * ch.messageKeys.length - sliceRaw.length) := by
        rw [hsl_len, Nat.sub_self, Nat.sub_self]
      rw [hu_zero]
      wp_steps
      v2_call_c c.mcs 3 g1 g0
        (uGrow104GrowSpec E.Heap E.Block E.reallocStackNeed E.lenCap c.mode
          (E.grow104P c.mode ch.messageKeys.length) (E.grow104S c.mode ch.messageKeys.length)
          (c.chainPtr + 48#64) bufPtr sliceRaw ch.messageKeys.length paCur saCur)
        (E.grow_104_grow_ok c.mode (c.chainPtr + 48#64) bufPtr sliceRaw ch.messageKeys.length paCur saCur)
        stack (dsimp only [uGrow104GrowSpec]; exact c.stk_growG)
      dsimp only [uGrow104GrowSpec, ptsToU64]
      rw [show (c.chainPtr + 48#64) + 8#64 = c.chainPtr + 56#64 by bv_omega]
      iSplitL [hcap hptr hrawMem huTail hblk hheap]
      · iSplit; · exact ⟨rfl, by omega, h1, hlen_cap, hcap_mode, hbp_ne, by omega, hpa_in, hsa_in⟩
        iFrame
      iIntros ⟨%newPtr, %hnpP, hcap, hptr, hrawNew, huNew, hblkNew, hheap⟩
      obtain ⟨hnp_ne, hnp_al16, _, hnp_bd⟩ := hnpP
      wp_jump
      rw [hsl_len, show 104 * newCap - 104 * ch.messageKeys.length = 104 * (newCap - ch.messageKeys.length) by
        dsimp [newCap]; omega]
      iDestruct (hsl_restore newPtr (by dsimp [newCap] at *; omega)) with [hrawNew hHslice] as hsliceNew
      iApply (cm_copy_mk_126 c newCap newPtr d1 d2 tRem mk ch
        (paCur - E.grow104P c.mode ch.messageKeys.length) (saCur - E.grow104S c.mode ch.messageKeys.length) Frame
        hch104 hnc_gt hnc63 h104nc63 hnp_ne (by omega) (by dsimp [newCap] at *; omega) (by
          iStart as [#hctx [hab0 [hsrk [hsrkp [hvec' [hck [hheap hfr]]]]]]]
          iDestruct (pack_chain_mode_after_push c.mode E.Block c.chainPtr ch mk newCap hch104
            (fun hm_f => by
              have hf := hcap_mode hm_f
              have h4 : 4 ≤ exactVecCap ch.messageKeys.length := exactVecCap_ge_four_of_pos h1
              rw [exactVecCap]; simp only [← hf, ↓reduceIte, hc0]
              dsimp only [newCap, rawVecGrowOneCap]; rw [Nat.max_eq_max, Nat.max_eq_left (by omega)]))
            with [hsrk hsrkp hvec' hck] as hch'
          iApply (hk _ _ (Nat.le_refl _) (Nat.le_refl _)); iFrame))
      iFrame
  · have hlt_cap : ch.messageKeys.length < cap := by
      have hne : ch.messageKeys.length ≠ cap := fun h => by subst h; simp at heq
      omega
    have hc_ne0 : cap ≠ 0 := by omega
    simp only [hc_ne0, ↓reduceIte]
    iDestruct hvecRest as [hslice [huTail hblk]]
    iApply (cm_copy_mk_126 c cap bufPtr d1 d2 tRem mk ch paCur saCur Frame
      hch104 hlt_cap hc63 h104c63 hbp_ne hbp_al hbp_bd (by
        iStart as [#hctx [hab0 [hsrk [hsrkp [hvec' [hck [hheap hfr]]]]]]]
        iDestruct (pack_chain_mode_after_push c.mode E.Block c.chainPtr ch mk cap hch104
          (fun hm_f => by
            have hf := hcap_mode hm_f
            rw [exactVecCap]; simp only [← hf, show ¬(ch.messageKeys.length = cap) by omega, ↓reduceIte]))
          with [hsrk hsrkp hvec' hck] as hch'
        iApply (hk paCur saCur (Nat.sub_le _ _) (Nat.sub_le _ _)); iFrame))
    iFrame

set_option hygiene false in
local macro "cm_mk_bytes_arm" tagN:num addr:term:max hvec:ident curBs:term:max upd:term:max : tactic => `(tactic| (
  have hpa_b : E.bytesP wt cur1 ≤ paCur := by
    rw [hcostP_eq, show E.mkFieldP mk $tagN wt cur1 = E.bytesP wt cur1 from rfl] at hpa_in; omega
  have hsa_b : E.bytesS wt cur1 ≤ saCur := by
    rw [hcostS_eq, show E.mkFieldS mk $tagN wt cur1 = E.bytesS wt cur1 from rfl] at hsa_in; omega
  dsimp only [ProtoMessageKeyOwn, ptsToU32]
  iDestruct hmk as ⟨%pad4, %hmkP, hv0, hv1, hv2, hv3, hidx, hpad⟩
  obtain ⟨hmk104, hpad4⟩ := hmkP
  wp_steps
  v2_call_c c.mcs 6 g3 g1
    (uSubBytesMergeSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.reallocStackNeed E.freeStackNeed
      E.errPushP E.errPushS E.bytesP E.bytesS wt $addr
      c.bufPtrPtr c.slicePtr c.dataPtr c.dq $curBs c.bs cur1 paCur saCur)
    (E.sub_bytes_merge_ok wt $addr c.bufPtrPtr c.slicePtr c.dataPtr c.dq $curBs c.bs cur1 paCur saCur)
    stack (dsimp only [uSubBytesMergeSpec]; exact c.stk_bytes)
  dsimp only [uSubBytesMergeSpec]
  iSplitL [$hvec hcur hdata hheap]
  · iSplit; · exact ⟨hwt_tr8, rfl, rfl, hcur1_le, hcur1_drop, hbs_cap, hbnd, hpa_b, hsa_b⟩
    iFrame
  iIntros %r0 hbmPost
  cases hmb : mergeBytes wt cur1 with
  | some p =>
    rcases p with ⟨val, cur2⟩; dsimp only
    iDestruct hbmPost as [%hbmP [hvec' [hcur2 [hdata hheap]]]]
    obtain ⟨hr0, hcur2_le, hcur2_drop⟩ := hbmP; subst hr0
    wp_steps
    wp_branch hnz; · exfalso; revert hnz; decide
    wp_steps; wp_jump
    have ⟨_, _, _, hdrop2⟩ := mergeBytes_some_drop hmb
    iApply (ipm_grab (P := ProtoMessageKeyOwn E.Block (c.ab 0) .full ($upd val)))
    iSplitR [ha104 hch hcur2 hdata hheap]
    · iApply (pack_mk_own E.Block (c.ab 0) ($upd val) pad4 hmk104 hpad4); iFrame
    iIntros hmk'
    iApply (hrec ($upd val) cur2 (paCur - E.bytesP wt cur1) (saCur - E.bytesS wt cur1)
      (E.bytesP wt cur1) (E.bytesS wt cur1) (by simp only [mergeMessageKeyField, hmb, Option.map_some]) rfl rfl
      (by rw [hdrop2, List.length_drop]; omega) hcur2_le hcur2_drop (Nat.le_refl _) (Nat.le_refl _))
    iFrame
  | none =>
    dsimp only
    iDestruct hbmPost as [hvec' [hbp [hsl [hdata [herr hheap]]]]]
    obtain ⟨hres, hpo, hso⟩ := hmk_none_cost (E.bytesP wt cur1) (E.bytesS wt cur1)
      (by simp only [mergeMessageKeyField, hmb, Option.map_none]) rfl rfl
    wp_steps
    wp_branch hnz
    · iApply (ipm_grab (P := ProtoMessageKeyOwn E.Block (c.ab 0) .full mk))
      iSplitR [ha104 hch hbp hsl hdata herr hheap]
      · iApply (pack_mk_own E.Block (c.ab 0) mk pad4 hmk104 hpad4); iFrame
      iIntros hmk'
      iDestruct (u48_to_8_40 (c.ab 0)) with [ha104] as [u104 u112]
      wp_steps
      rw [show BitVec.ofNat 64 (152 + 18446744073709551568) = 104#64 from rfl]
      wp_steps; wp_jump
      dsimp only [ptsToU64]
      iApply (cm_err_180 c r0 _ _ _ _ ch mk (paCur - E.bytesP wt cur1 + E.errPushP) (saCur - E.bytesS wt cur1 + E.errPushS)
        hres (by omega) (by omega)); iFrame
    · have hr0_0 : r0 = 0#64 := bne_eq_false_iff_eq.mp hnz
      iDestruct (prostDecodeErr0Own_peek_nz E.Block r0) with [herr] as [%hr0_nz _]
      exact False.elim (hr0_nz hr0_0)))

-- Shared proof for prost's `decode_varint_slice` into the 48-byte `ab0+104` scratch slot (`MessageKey` loop & Tag 4). 
set_option hygiene false in
local macro "cm_varint_slice_48" hafter:ident herr_tac:tactic : tactic => `(tactic| (
  iDestruct (u48_to_24_24 (c.ab 0)) with [ha104] as [u104 u128]
  wp_steps
  v2_call_c c.mcs 8 g3 g0
    (uSubDecodeVarintSliceSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.errP E.errS E.err72P E.err72S
      (c.ab 0 + 104#64) c.dataPtr c.dq c.bs (b0 :: rest) paCur saCur)
    (E.sub_decode_varint_slice_ok (c.ab 0 + 104#64) c.dataPtr c.dq c.bs (b0 :: rest) paCur saCur)
    stack (dsimp only [uSubDecodeVarintSliceSpec]; exact c.stk_slice)
  dsimp only [uSubDecodeVarintSliceSpec]
  iSplitL [u104 hdata hheap]
  · iSplit; · exact ⟨rfl, by simp, by simp, ⟨List.cons_ne_nil _ _, hsafe⟩, hcur_le, hdrop, hbs_cap,
      cm_ab0_off_bound c.hab (off := 104) (sz := 24) (by omega), hbnd, hpa_ve, hsa_ve⟩
    iFrame
  iIntros hdvPost
  cases hdv : decodeVarint (b0 :: rest) with
  | some p =>
    rcases p with ⟨vOut, cur1⟩; dsimp only
    iDestruct hdvPost as [h104 [h112 [h120 [hdata hheap]]]]
    obtain ⟨hnlt, hcur1_le, hcur1_drop, hcur_adv⟩ := slice_varint_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop hdv
    dsimp only [ptsToU64]
    iDestruct (Entails.of_eq (ptsToU64_zero_split (c.ab 0 + 104#64))) with [h104] as [h104lo h104hi]
    rw [show (c.ab 0 + 104#64) + 8#64 = c.ab 0 + 112#64 by bv_omega,
        show (c.ab 0 + 104#64) + 16#64 = c.ab 0 + 120#64 by bv_omega]
    wp_steps
    rw [show BitVec.ofNat 64 (152 + 18446744073709551568) = 104#64 from rfl]
    wp_steps
    wp_branch hbit; · exfalso; simp at hbit
    wp_steps
    rw [show BitVec.ofNat 64 (152 + 18446744073709551584) = 120#64 from rfl]
    wp_steps
    wp_branch hcc
    · exfalso; exact hnlt (by simpa [AtomSep.conditionHolds_CC_subPState, BitVec.lt_def] using hcc)
    · wp_steps
      rw [show BitVec.ofNat 64 (152 + 18446744073709551576) = 112#64 from rfl]
      wp_steps; wp_jump; wp_steps; wp_jump
      iMod (forget_res24_ok_48 (c.ab 0) _ _) with [h104lo h104hi h112 h120 u128] as ha104
      simp only [List.length_cons] at hcur_adv ⊢
      iDestruct (hcur_adv) with [hbp hs0 hs1] as hcur
      iApply ($hafter vOut cur1 hdv hcur1_le hcur1_drop); iFrame
  | none =>
    dsimp only
    iDestruct hdvPost as ⟨%boxPtr, %pad8, %hbP, h104, h112, h120, herr, hdata, hheap⟩
    obtain ⟨hpad8, _⟩ := hbP
    dsimp only [ptsToU64]
    iDestruct (Entails.of_eq (ptsToU64_one_split (c.ab 0 + 104#64))) with [h104] as [h104lo h104hi]
    rw [show (c.ab 0 + 104#64) + 8#64 = c.ab 0 + 112#64 by bv_omega,
        show (c.ab 0 + 104#64) + 16#64 = c.ab 0 + 120#64 by bv_omega]
    wp_steps
    rw [show BitVec.ofNat 64 (152 + 18446744073709551568) = 104#64 from rfl]
    wp_steps
    wp_branch hbit; swap; · exfalso; simp at hbit
    wp_steps
    rw [show BitVec.ofNat 64 (152 + 18446744073709551576) = 112#64 from rfl]
    wp_steps; wp_jump
    iMod (forget_res24_err_48 (c.ab 0) _ hpad8) with [h104lo h104hi h112 h120 u128] as ha104
    iMod (forget_u64_pair c.slicePtr _ _) with [hs0 hs1] as hsl
    $herr_tac))

-- Shared proof for prost's `decode_varint_slice` into the 152-byte `ab0` scratch slot (`ChainKey`, Tag 3, & outer loop). 
set_option hygiene false in
local macro "cm_varint_slice_152" hafter:ident herr_tac:tactic : tactic => `(tactic| (
  iDestruct (u152_to_24_128 (c.ab 0)) with [hab0] as [u0 u24]
  wp_steps
  v2_call_c c.mcs 8 g3 g0
    (uSubDecodeVarintSliceSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.errP E.errS E.err72P E.err72S
      (c.ab 0) c.dataPtr c.dq c.bs (b0 :: rest) paCur saCur)
    (E.sub_decode_varint_slice_ok (c.ab 0) c.dataPtr c.dq c.bs (b0 :: rest) paCur saCur)
    stack (dsimp only [uSubDecodeVarintSliceSpec]; exact c.stk_slice)
  dsimp only [uSubDecodeVarintSliceSpec]
  iSplitL [u0 hdata hheap]
  · iSplit; · exact ⟨rfl, by simp, by simp, ⟨hne, hsafe⟩, hcur_le, hdrop, hbs_cap,
      (by simpa using cm_ab0_off_bound c.hab (off := 0) (sz := 24) (by omega)), hbnd, hpa_ve, hsa_ve⟩
    iFrame
  iIntros hdvPost
  cases hdv : decodeVarint (b0 :: rest) with
  | some p =>
    rcases p with ⟨vOut, cur1⟩; dsimp only
    iDestruct hdvPost as [h0 [h8 [h16 [hdata hheap]]]]
    obtain ⟨hnlt, hcur1_le, hcur1_drop, hcur_adv⟩ := slice_varint_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop hdv
    dsimp only [ptsToU64]
    iDestruct (Entails.of_eq (ptsToU64_zero_split (c.ab 0))) with [h0] as [h0lo h0hi]
    wp_steps
    wp_branch hbit; · exfalso; simp at hbit
    wp_steps
    wp_branch hcc
    · exfalso; exact hnlt (by simpa [AtomSep.conditionHolds_CC_subPState, BitVec.lt_def] using hcc)
    · wp_steps; wp_jump; wp_steps; wp_jump
      iMod (forget_res24_ok_152 (c.ab 0) _ _) with [h0lo h0hi h8 h16 u24] as hab0
      simp only [List.length_cons] at hcur_adv ⊢
      iDestruct (hcur_adv) with [hbp hs0 hs1] as hcur
      iApply ($hafter vOut cur1 hdv hcur1_le hcur1_drop); iFrame
  | none =>
    dsimp only
    iDestruct hdvPost as ⟨%boxPtr, %pad8, %hbP, h0, h8, h16, herr, hdata, hheap⟩
    obtain ⟨hpad8, _⟩ := hbP
    dsimp only [ptsToU64]
    iDestruct (Entails.of_eq (ptsToU64_one_split (c.ab 0))) with [h0] as [h0lo h0hi]
    wp_steps
    wp_branch hbit; swap; · exfalso; simp at hbit
    wp_steps; wp_jump
    iMod (forget_res24_err_152 (c.ab 0) _ hpad8) with [h0lo h0hi h8 h16 u24] as hab0
    iMod (forget_u64_pair c.slicePtr _ _) with [hs0 hs1] as hsl
    $herr_tac))

-- Shared proof for prost's 3-path varint decoder (fast 1-byte / slice ≥11 or terminating last byte / slow fallback). 
set_option hygiene false in
local macro "cm_varint_3path" hafter:ident herr_slow:tactic : tactic => `(tactic| (
  have hcons_bs := ptsTo_sub_cons_u8 (dq := c.dq) hbs_cap hbnd hcur_le hdrop
  dsimp only [ptsToU8] at hcons_bs; simp only [List.length_cons] at hcons_bs
  iDestruct (Entails.of_eq hcons_bs) with [hdata] as [hpre [hb0 hpost]]
  wp_steps
  rw [show c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1) + 1) =
      c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1)) + 1#64 by
    simp only [BitVec.ofNat_add, BitVec.add_assoc]]
  iDestruct (Entails.of_eq hcons_bs.symm) with [hpre hb0 hpost] as hdata
  wp_branch hmsb
  · wp_steps
    wp_branch hhi10
    · have h11 : 11 ≤ (b0 :: rest).length := by
        have h' : 10 < (BitVec.ofNat 64 (rest.length + 1)).toNat := by
          simpa [AtomSep.conditionHolds_HI_subPState, BitVec.lt_def] using hhi10
        rw [ofNat64_toNat hcur_lt64] at h'; simp; omega
      iApply (hslice_sub (Or.inl h11)); iFrame
    · have hlast_bs := ptsTo_focus_cur_last c.dataPtr c.dq c.bs (b0 :: rest) hne hcur_le hdrop hbs_lt64
      simp only [List.length_cons] at hlast_bs
      iDestruct (Entails.of_eq hlast_bs) with [hdata] as [hpreL hlastB]
      wp_steps
      rw [cur_last_eq_sub c.dataPtr c.bs.length (rest.length + 1)]
      iDestruct (Entails.of_eq hlast_bs.symm) with [hpreL hlastB] as hdata
      wp_branch hlast31
      · have hcur_pack := pack_cursor_u64 hbp8 hsl16 (cur := b0 :: rest) hcur_bnd
        simp only [List.length_cons] at hcur_pack
        iDestruct (hcur_pack) with [hbp hs0 hs1] as hcur
        wp_steps
        v2_call_c c.mcs 0 g1 g2
          (uSubDecodeVarintSlowSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.errP E.errS E.err72P E.err72S
            c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs (b0 :: rest) paCur saCur)
          (E.sub_decode_varint_slow_ok c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs (b0 :: rest) paCur saCur)
          stack (dsimp only [uSubDecodeVarintSlowSpec]; exact c.stk_slow)
        dsimp only [uSubDecodeVarintSlowSpec]
        iSplitL [hcur hdata hheap]
        · iSplit; · exact ⟨rfl, hcur_le, hdrop, hbs_cap, hbnd, hpa_ve, hsa_ve⟩
          iFrame
        iIntros %r0 %r1 hslowPost
        cases hdv : decodeVarint (b0 :: rest) with
        | some p =>
          rcases p with ⟨vOut, cur1⟩; dsimp only
          iDestruct hslowPost as [%hsP [hcur1 [hdata hheap]]]
          obtain ⟨hr0, hr1, hcur1_le, hcur1_drop⟩ := hsP; subst hr0; rw [hr1]
          wp_steps
          wp_branch hbit; swap; · exfalso; simp at hbit
          iApply ($hafter vOut cur1 hdv hcur1_le hcur1_drop); iFrame
        | none =>
          dsimp only; iDestruct hslowPost as [%hsP [hbp [hslRef [hdata [herr hheap]]]]]
          obtain ⟨hr0, hr1_nz⟩ := hsP; subst hr0
          wp_steps
          wp_branch hbit; · exfalso; simp at hbit
          $herr_slow
      · have hb7 := lsb7_false_of_sext32_zext64_lsb31_false ((b0 :: rest).getLast hne) (by simpa using hlast31)
        iApply (hslice_sub (Or.inr hb7)); iFrame
  · have hdv := decodeVarint_fast1 (rest := rest) (by simpa using hmsb)
    obtain ⟨hr_le, hr_drop, hcur_adv⟩ := fast1_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop
    wp_steps; wp_jump; wp_steps; wp_jump
    rw [show c.bs.length - (rest.length + 1) + 1 = c.bs.length - rest.length by simp at hcur_le; omega]
    have hcur_adv' : (ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗
        ptsTo c.slicePtr .full (leBytes64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - rest.length))) ∗
        ptsTo (c.slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (rest.length + 1) - 1#64))) ⊢
        c.cur rest := by
      have h := hcur_adv
      rwa [show c.bs.length - (rest.length + 1) + 1 = c.bs.length - rest.length by simp at hcur_le; omega] at h
    iDestruct (hcur_adv') with [hbp hs0 hs1] as hcur1
    iApply ($hafter (b0.signExtend 64) rest hdv hr_le hr_drop); iFrame))

private theorem cm_mk_skip_88
    (targetRem mkRem : Nat) (d1 d2 key : BitVec 64) (tag : Nat) (wt : WireType)
    (ch : ProtoChainData) (mk : ProtoMessageKeyData) (cur1 : List (BitVec 8))
    (paCur saCur : Nat)
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (htag29 : tag < 2 ^ 29)
    (hwt_tr8 : (key &&& 7#64).truncate 8 = BitVec.ofNat 8 wt.toNat)
    (htag_tr32 : BitVec.truncate 32 (BitVec.zeroExtend 64 ((key.truncate 32) >>> 3)) = BitVec.ofNat 32 tag)
    (h1 : tag ≠ 1) (h2 : tag ≠ 2) (h3 : tag ≠ 3) (h4 : tag ≠ 4) (h5 : tag ≠ 5)
    (hpa_s : E.errP ≤ paCur) (hsa_s : E.errS ≤ saCur)
    (hrec : ∀ (mk2 : ProtoMessageKeyData) (cur2 : List (BitVec 8)) (pa2 sa2 fp fs : Nat),
      mergeMessageKeyField (c.depth - 2) mk tag wt cur1 = some (mk2, cur2) →
      E.mkFieldP mk tag wt cur1 = fp → E.mkFieldS mk tag wt cur1 = fs →
      cur2.length ≤ cur1.length → cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
      paCur - fp ≤ pa2 → saCur - fs ≤ sa2 →
      (□ ctx ∗ (ProtoMessageKeyOwn E.Block (c.ab 0) .full mk2 ∗ ptsToUninit (c.ab 0 + 104#64) 48 ∗
        c.chain ch ∗
        c.cur cur2 ∗
        ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa2 sa2)) ⊢
      c.wp 60 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 mkRem), .i64 c.chainPtr,
            .i64 (BitVec.ofNat 64 targetRem), .i64 d2, .i64 1#64, .i64 d1])
    (hmk_none_cost : ∀ (fp fs : Nat),
      mergeMessageKeyField (c.depth - 2) mk tag wt cur1 = none →
      E.mkFieldP mk tag wt cur1 = fp → E.mkFieldS mk tag wt cur1 = fs →
      c.res = none ∧ c.physOut ≤ paCur - (E.errP + fp + E.grow104P c.mode ch.messageKeys.length) ∧
        c.slotsOut ≤ saCur - (E.errS + fs + E.grow104S c.mode ch.messageKeys.length)) :
    (□ ctx ∗ (ProtoMessageKeyOwn E.Block (c.ab 0) .full mk ∗ ptsToUninit (c.ab 0 + 104#64) 48 ∗
      c.chain ch ∗
      c.cur cur1 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
    c.wp 88 [.i64 c.bufPtrPtr, .i64 d2, .i64 (key &&& 7#64), .i64 (BitVec.zeroExtend 64 ((key.truncate 32) >>> 3)),
          .i64 (BitVec.ofNat 64 mkRem), .i64 c.chainPtr, .i64 (BitVec.ofNat 64 targetRem), .i64 1#64, .i64 d1] := by
  have hsum := E.err_sum_eq
  have hmf_eq : mergeMessageKeyField (c.depth - 2) mk tag wt cur1 =
      (skipUnknownAt (c.depth - 2) tag wt cur1).map fun r => (mk, r) := by
    match tag, h1, h2, h3, h4, h5 with | 0, _, _, _, _, _ | _ + 6, _, _, _, _, _ => rfl
  have hfp : E.mkFieldP mk tag wt cur1 = E.errP := by
    match tag, h1, h2, h3, h4, h5 with | 0, _, _, _, _, _ | _ + 6, _, _, _, _, _ => rfl
  have hfs : E.mkFieldS mk tag wt cur1 = E.errS := by
    match tag, h1, h2, h3, h4, h5 with | 0, _, _, _, _, _ | _ + 6, _, _, _, _, _ => rfl
  iStart as [#hctx [hmk [ha104 [hch [hcur [hdata hheap]]]]]]
  wp_steps
  v2_call_c c.mcs 5 g4 g1
    (uSubSkipFieldSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.errP E.errS E.err72P E.err72S
      wt tag (c.depth - 2) c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs cur1 paCur saCur)
    (E.sub_skip_field_ok wt tag (c.depth - 2) c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs cur1 paCur saCur)
    stack (dsimp only [uSubSkipFieldSpec]; exact c.stk_skip (by omega))
  dsimp only [uSubSkipFieldSpec]
  iSplitL [hcur hdata hheap]
  · iSplit
    · exact ⟨hwt_tr8, htag_tr32, rfl,
        by rw [← hd2_eq]; clear *- ; bv_solve, htag29, by have := c.hd32; omega, hcur1_le, hcur1_drop, hbs_cap, hbnd, hpa_s, hsa_s⟩
    iFrame
  iIntros %r0 hskPost
  cases hsk : skipUnknownAt (c.depth - 2) tag wt cur1 with
  | some cur2 =>
    dsimp only; iDestruct hskPost as [%hskP [hcur2 [hdata hheap]]]
    obtain ⟨hr0, hcur2_le, hcur2_drop⟩ := hskP; subst hr0
    wp_steps
    wp_branch hz
    · have ⟨_, _, hdrop2⟩ := skipField_some_drop (2 * cur1.length + 2) (c.depth - 2) tag wt cur1 cur2 hsk
      iApply (hrec mk cur2 paCur saCur E.errP E.errS (by rw [hmf_eq, hsk]; rfl) hfp hfs
        (by rw [hdrop2, List.length_drop]; omega) hcur2_le hcur2_drop (by omega) (by omega)); iFrame
    · exfalso; simp at hz
  | none =>
    dsimp only; iDestruct hskPost as [%hr0_nz [hbp [hsl [hdata [herr hheap]]]]]
    wp_steps
    wp_branch hz; · exfalso; exact hr0_nz (beq_iff_eq.mp hz)
    wp_steps; wp_jump
    obtain ⟨hres, hpo, hso⟩ := hmk_none_cost E.errP E.errS (by rw [hmf_eq, hsk]; rfl) hfp hfs
    dsimp only [ptsToU64]
    iApply (cm_err_151_of_err0 c r0 ch mk (paCur - E.err72P) (saCur - E.err72S) hres (by omega) (by omega)); iFrame

private theorem cm_mk_field_73
    (targetRem mkRem fuel : Nat) (d1 d2 key : BitVec 64) (tag : Nat) (wt : WireType)
    (ch : ProtoChainData) (mk : ProtoMessageKeyData) (b0 : BitVec 8) (rest cur1 : List (BitVec 8))
    (paCur saCur : Nat)
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (htag_gt2 : 2 < tag) (htag29 : tag < 2 ^ 29)
    (hwt_tr8 : (key &&& 7#64).truncate 8 = BitVec.ofNat 8 wt.toNat)
    (htag_eq_iff : ∀ k : Nat, k < 2 ^ 31 → (((key.truncate 32) >>> 3) = BitVec.ofNat 32 k ↔ tag = k))
    (htag_tr32 : BitVec.truncate 32 (BitVec.zeroExtend 64 ((key.truncate 32) >>> 3)) = BitVec.ofNat 32 tag)
    (hpa_in : genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldP E.errP mkRem (fuel + 1) mk (b0 :: rest) +
      E.grow104P c.mode ch.messageKeys.length ≤ paCur)
    (hsa_in : genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldS E.errS mkRem (fuel + 1) mk (b0 :: rest) +
      E.grow104S c.mode ch.messageKeys.length ≤ saCur)
    (hcostP_eq : genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldP E.errP mkRem (fuel + 1) mk (b0 :: rest) =
      E.errP + E.mkFieldP mk tag wt cur1 + match mergeMessageKeyField (c.depth - 2) mk tag wt cur1 with
      | none => 0
      | some (mk', cur2) => genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldP E.errP mkRem fuel mk' cur2)
    (hcostS_eq : genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldS E.errS mkRem (fuel + 1) mk (b0 :: rest) =
      E.errS + E.mkFieldS mk tag wt cur1 + match mergeMessageKeyField (c.depth - 2) mk tag wt cur1 with
      | none => 0
      | some (mk', cur2) => genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldS E.errS mkRem fuel mk' cur2)
    (hrec : ∀ (mk2 : ProtoMessageKeyData) (cur2 : List (BitVec 8)) (pa2 sa2 fp fs : Nat),
      mergeMessageKeyField (c.depth - 2) mk tag wt cur1 = some (mk2, cur2) →
      E.mkFieldP mk tag wt cur1 = fp → E.mkFieldS mk tag wt cur1 = fs →
      cur2.length ≤ cur1.length → cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
      paCur - fp ≤ pa2 → saCur - fs ≤ sa2 →
      (□ ctx ∗ (ProtoMessageKeyOwn E.Block (c.ab 0) .full mk2 ∗ ptsToUninit (c.ab 0 + 104#64) 48 ∗
        c.chain ch ∗
        c.cur cur2 ∗
        ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa2 sa2)) ⊢
      c.wp 60 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 mkRem), .i64 c.chainPtr,
            .i64 (BitVec.ofNat 64 targetRem), .i64 d2, .i64 1#64, .i64 d1])
    (hmk_none_cost : ∀ (fp fs : Nat),
      mergeMessageKeyField (c.depth - 2) mk tag wt cur1 = none →
      E.mkFieldP mk tag wt cur1 = fp → E.mkFieldS mk tag wt cur1 = fs →
      c.res = none ∧ c.physOut ≤ paCur - (E.errP + fp + E.grow104P c.mode ch.messageKeys.length) ∧
        c.slotsOut ≤ saCur - (E.errS + fs + E.grow104S c.mode ch.messageKeys.length)) :
    (□ ctx ∗ (ProtoMessageKeyOwn E.Block (c.ab 0) .full mk ∗ ptsToUninit (c.ab 0 + 104#64) 48 ∗
      c.chain ch ∗
      c.cur cur1 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
    c.wp 73 [.i64 (BitVec.zeroExtend 64 ((key.truncate 32) >>> 3)), .i64 c.bufPtrPtr, .i64 (key &&& 7#64),
          .i64 (BitVec.ofNat 64 mkRem), .i64 d2, .i64 c.chainPtr,
          .i64 (BitVec.ofNat 64 targetRem), .i64 1#64, .i64 d1] := by
  have hsum := E.err_sum_eq
  iStart as [#hctx [hmk [ha104 [hch [hcur [hdata hheap]]]]]]
  wp_steps
  wp_branch heq3
  · have ht3 : tag = 3 := (htag_eq_iff 3 (by decide)).mp (by
      have h := heq3; simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at h
      clear *- h; bv_solve)
    subst ht3; cm_mk_bytes_arm 3 (c.ab 0 + 24#64) hv1 (mk.macKey) (fun v => { mk with macKey := v })
  · have hne3 : tag ≠ 3 := fun h => by
      have h1 := (htag_eq_iff 3 (by decide)).mpr h
      have h2 : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 key) >>> 3) = 3#32 := by clear *- h1; bv_solve
      simp [AtomSep.conditionHolds_EQ_subPState, h2] at heq3
    wp_steps
    wp_branch heq4
    · have ht4 : tag = 4 := (htag_eq_iff 4 (by decide)).mp (by
        have h := heq4; simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at h
        clear *- h; bv_solve)
      subst ht4; cm_mk_bytes_arm 4 (c.ab 0 + 48#64) hv2 (mk.iv) (fun v => { mk with iv := v })
    · have hne4 : tag ≠ 4 := fun h => by
        have h1 := (htag_eq_iff 4 (by decide)).mpr h
        have h2 : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 key) >>> 3) = 4#32 := by clear *- h1; bv_solve
        simp [AtomSep.conditionHolds_EQ_subPState, h2] at heq4
      wp_steps
      wp_branch hne5
      · have hne5' : tag ≠ 5 := fun h => by
          have h1 := (htag_eq_iff 5 (by decide)).mpr h
          have h2 : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 key) >>> 3) = 5#32 := by clear *- h1; bv_solve
          simp [AtomSep.conditionHolds_NE_subPState, h2] at hne5
        have hpa_s : E.errP ≤ paCur := by
          have hfp : E.mkFieldP mk tag wt cur1 = E.errP := by
            match tag, (by omega : tag ≠ 1), (by omega : tag ≠ 2), hne3, hne4, hne5' with | 0, _, _, _, _, _ | _ + 6, _, _, _, _, _ => rfl
          rw [hcostP_eq, hfp] at hpa_in; omega
        have hsa_s : E.errS ≤ saCur := by
          have hfs : E.mkFieldS mk tag wt cur1 = E.errS := by
            match tag, (by omega : tag ≠ 1), (by omega : tag ≠ 2), hne3, hne4, hne5' with | 0, _, _, _, _, _ | _ + 6, _, _, _, _, _ => rfl
          rw [hcostS_eq, hfs] at hsa_in; omega
        iApply (cm_mk_skip_88 c targetRem mkRem d1 d2 key tag wt ch mk cur1 paCur saCur
          hd2_eq hbs_cap hbnd hcur1_le hcur1_drop htag29 hwt_tr8 htag_tr32
          (by omega) (by omega) hne3 hne4 hne5' hpa_s hsa_s hrec hmk_none_cost); iFrame
      · have ht5 : tag = 5 := (htag_eq_iff 5 (by decide)).mp (by
          have h := hne5; simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at h
          clear *- h; bv_solve)
        subst ht5; cm_mk_bytes_arm 5 (c.ab 0 + 72#64) hv3 (mk.seed) (fun v => { mk with seed := v })

private theorem cm_mk_field_69
    (targetRem mkRem fuel : Nat) (d1 d2 key : BitVec 64)
    (ch : ProtoChainData) (mk : ProtoMessageKeyData) (b0 : BitVec 8) (rest cur1 : List (BitVec 8))
    (paCur saCur : Nat)
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hnle : ¬((b0 :: rest).length ≤ mkRem))
    (hdv : decodeVarint (b0 :: rest) = some (key, cur1))
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hpa_in : genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldP E.errP mkRem (fuel + 1) mk (b0 :: rest) +
      E.grow104P c.mode ch.messageKeys.length ≤ paCur)
    (hsa_in : genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldS E.errS mkRem (fuel + 1) mk (b0 :: rest) +
      E.grow104S c.mode ch.messageKeys.length ≤ saCur)
    (herr_out : decodeSubmessageLoop (mergeMessageKeyField (c.depth - 2)) mkRem (fuel + 1) mk (b0 :: rest) = none →
      c.res = none ∧
      c.physOut ≤ paCur - (genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldP E.errP mkRem (fuel + 1) mk (b0 :: rest) +
        E.grow104P c.mode ch.messageKeys.length) ∧
      c.slotsOut ≤ saCur - (genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldS E.errS mkRem (fuel + 1) mk (b0 :: rest) +
        E.grow104S c.mode ch.messageKeys.length))
    (hnext : ∀ (tag : Nat) (wt : WireType) (mk2 : ProtoMessageKeyData) (cur2 : List (BitVec 8)) (pa2 sa2 : Nat),
      decodeKey (b0 :: rest) = some ((tag, wt), cur1) →
      mergeMessageKeyField (c.depth - 2) mk tag wt cur1 = some (mk2, cur2) →
      cur2.length ≤ cur1.length → cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
      paCur - E.mkFieldP mk tag wt cur1 ≤ pa2 → saCur - E.mkFieldS mk tag wt cur1 ≤ sa2 →
      (□ ctx ∗ (ProtoMessageKeyOwn E.Block (c.ab 0) .full mk2 ∗ ptsToUninit (c.ab 0 + 104#64) 48 ∗
        c.chain ch ∗
        c.cur cur2 ∗
        ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa2 sa2)) ⊢
      c.wp 60 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 mkRem), .i64 c.chainPtr,
            .i64 (BitVec.ofNat 64 targetRem), .i64 d2, .i64 1#64, .i64 d1]) :
    (□ ctx ∗ (ProtoMessageKeyOwn E.Block (c.ab 0) .full mk ∗ ptsToUninit (c.ab 0 + 104#64) 48 ∗
      c.chain ch ∗
      c.cur cur1 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
    c.wp 69 [.i64 key, .i64 c.bufPtrPtr, .i64 d2, .i64 (BitVec.ofNat 64 mkRem), .i64 c.chainPtr,
          .i64 (BitVec.ofNat 64 targetRem), .i64 1#64, .i64 d1] := by
  have hsum := E.err_sum_eq
  have hcostP_n : ∀ hnone : decodeKey (b0 :: rest) = none,
      genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldP E.errP mkRem (fuel + 1) mk (b0 :: rest) = E.errP := by
    intro h; rw [genLoopCost]; simp only [hnle, ↓reduceIte, h]
  have hcostS_n : ∀ hnone : decodeKey (b0 :: rest) = none,
      genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldS E.errS mkRem (fuel + 1) mk (b0 :: rest) = E.errS := by
    intro h; rw [genLoopCost]; simp only [hnle, ↓reduceIte, h]
  have hloop_n : ∀ hnone : decodeKey (b0 :: rest) = none,
      decodeSubmessageLoop (mergeMessageKeyField (c.depth - 2)) mkRem (fuel + 1) mk (b0 :: rest) = none := by
    intro h; rw [decodeSubmessageLoop]; simp only [hnle, ↓reduceIte, h]
  iStart as [#hctx [hmk [ha104 [hch [hcur [hdata hheap]]]]]]
  wp_steps
  wp_branch hhi32
  · have hdk := decodeKey_none_of_hi32 hdv (by simpa using hhi32)
    obtain ⟨hres, hpa_out, hsa_out⟩ := herr_out (hloop_n hdk)
    rw [hcostP_n hdk] at hpa_in hpa_out; rw [hcostS_n hdk] at hsa_in hsa_out
    iMod (forget_cursor _ _ _ _) with [hcur] as [hbp hsl]
    iDestruct (u48_to_8_8_32 (c.ab 0)) with [ha104] as [u104 [u112 u120]]
    iMaterialize u120 as ⟨%pad32, %hpad32, hpad32Mem⟩
    wp_steps
    rw [show BitVec.ofNat 64 (152 + 18446744073709551576) = 112#64 from rfl]
    wp_steps; wp_jump
    iDestruct (Entails.of_eq (ptsTo_join_word_pad32_112 (c.ab 0) (key) pad32 hpad32)) with [u112 hpad32Mem] as hpad40
    iApply (cm_err_150_pad40 c 4 _ ch mk (leBytes64 key ++ pad32) paCur saCur hres (by simp [leBytes64, hpad32])
      (by decide) (by dsimp only [speTagBaseWord]; decide) (by omega) (by omega)); iFrame
  · have hhi_f : (key >>> 32 != 0#64) = false := by simpa using hhi32
    wp_steps
    wp_branch hwt6
    · have hdk := decodeKey_none_of_wt_ge6 hdv hhi_f (by simpa [AtomSep.conditionHolds_CS_subPState, BitVec.le_def] using hwt6)
      obtain ⟨hres, hpa_out, hsa_out⟩ := herr_out (hloop_n hdk)
      rw [hcostP_n hdk] at hpa_in hpa_out; rw [hcostS_n hdk] at hsa_in hsa_out
      iMod (forget_cursor _ _ _ _) with [hcur] as [hbp hsl]
      iDestruct (u48_to_8_8_32 (c.ab 0)) with [ha104] as [u104 [u112 u120]]
      iMaterialize u120 as ⟨%pad32, %hpad32, hpad32Mem⟩
      wp_steps
      rw [show BitVec.ofNat 64 (152 + 18446744073709551576) = 112#64 from rfl]
      wp_steps; wp_jump
      have h40 : (ptsTo (c.ab 0 + 112#64) .full (leBytes64 (key &&& 7#64)) ∗ ptsTo (c.ab 0 + 120#64) .full pad32) =
          ptsTo (c.ab 0 + 112#64) .full (leBytes64 (key &&& 7#64) ++ pad32) := by
        symm; rw [ptsTo_append (by simp [leBytes64, hpad32]), AtomSep.Pure.leBytes64_length,
          show (c.ab 0 + 112#64) + 8#64 = c.ab 0 + 120#64 by bv_omega]
      iDestruct (Entails.of_eq h40) with [u112 hpad32Mem] as hpad40
      iApply (cm_err_150_pad40 c 3 _ ch mk (leBytes64 (key &&& 7#64) ++ pad32) paCur saCur hres (by simp [leBytes64, hpad32])
        (by decide) (by dsimp only [speTagBaseWord]; decide) (by omega) (by omega)); iFrame
    · have hlt6 : key &&& 7#64 < 6#64 := by simpa [AtomSep.conditionHolds_CS_subPState, BitVec.lt_def] using hwt6
      wp_steps
      wp_branch htag0
      · have hdk := decodeKey_none_of_tag0 hdv hhi_f hlt6 (by simpa [AtomSep.conditionHolds_EQ_subPState] using htag0)
        obtain ⟨hres, hpa_out, hsa_out⟩ := herr_out (hloop_n hdk)
        rw [hcostP_n hdk] at hpa_in hpa_out; rw [hcostS_n hdk] at hsa_in hsa_out
        iMod (forget_cursor _ _ _ _) with [hcur] as [hbp hsl]
        wp_steps; wp_jump
        iApply (cm_err_150 c 5 _ ch mk paCur saCur hres (by decide) (by dsimp only [speTagBaseWord]; decide)
          (by omega) (by omega)); iFrame
      · obtain ⟨wt, hwt_eq, htag_bv32, htag_pos, htag29, hdk⟩ := decodeKey_some_of_valid hdv hhi_f hlt6
          (by simpa [AtomSep.conditionHolds_EQ_subPState] using htag0)
        generalize htag_def : key.toNat / 8 = tag at htag_bv32 htag_pos htag29 hdk
        have hwt_tr8 : (key &&& 7#64).truncate 8 = BitVec.ofNat 8 wt.toNat := by rw [hwt_eq]; cases wt <;> decide
        have hcostP_eq : genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldP E.errP mkRem (fuel + 1) mk (b0 :: rest) =
            E.errP + E.mkFieldP mk tag wt cur1 + match mergeMessageKeyField (c.depth - 2) mk tag wt cur1 with
            | none => 0
            | some (mk', cur2) => genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldP E.errP mkRem fuel mk' cur2 := by
          rw [genLoopCost]; simp only [hnle, ↓reduceIte, hdk]; cases mergeMessageKeyField (c.depth - 2) mk tag wt cur1 <;> rfl
        have hcostS_eq : genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldS E.errS mkRem (fuel + 1) mk (b0 :: rest) =
            E.errS + E.mkFieldS mk tag wt cur1 + match mergeMessageKeyField (c.depth - 2) mk tag wt cur1 with
            | none => 0
            | some (mk', cur2) => genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldS E.errS mkRem fuel mk' cur2 := by
          rw [genLoopCost]; simp only [hnle, ↓reduceIte, hdk]; cases mergeMessageKeyField (c.depth - 2) mk tag wt cur1 <;> rfl
        have hloop_eq : decodeSubmessageLoop (mergeMessageKeyField (c.depth - 2)) mkRem (fuel + 1) mk (b0 :: rest) =
            match mergeMessageKeyField (c.depth - 2) mk tag wt cur1 with
            | none => none
            | some (mk', cur2) => decodeSubmessageLoop (mergeMessageKeyField (c.depth - 2)) mkRem fuel mk' cur2 := by
          rw [decodeSubmessageLoop]; simp only [hnle, ↓reduceIte, hdk]; cases mergeMessageKeyField (c.depth - 2) mk tag wt cur1 <;> rfl
        have hrec : ∀ (mk2 : ProtoMessageKeyData) (cur2 : List (BitVec 8)) (pa2 sa2 fp fs : Nat),
            mergeMessageKeyField (c.depth - 2) mk tag wt cur1 = some (mk2, cur2) →
            E.mkFieldP mk tag wt cur1 = fp → E.mkFieldS mk tag wt cur1 = fs →
            cur2.length ≤ cur1.length → cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
            paCur - fp ≤ pa2 → saCur - fs ≤ sa2 →
            (□ ctx ∗ (ProtoMessageKeyOwn E.Block (c.ab 0) .full mk2 ∗ ptsToUninit (c.ab 0 + 104#64) 48 ∗
              c.chain ch ∗
              c.cur cur2 ∗
              ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa2 sa2)) ⊢
            c.wp 60 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 mkRem), .i64 c.chainPtr,
                  .i64 (BitVec.ofNat 64 targetRem), .i64 d2, .i64 1#64, .i64 d1] :=
          fun mk2 cur2 pa2 sa2 fp fs hm hfp hfs h1 h2 h3 h4 h5 =>
            hnext tag wt mk2 cur2 pa2 sa2 hdk hm h1 h2 h3 (by rw [hfp]; exact h4) (by rw [hfs]; exact h5)
        have hmk_none_cost : ∀ (fp fs : Nat),
            mergeMessageKeyField (c.depth - 2) mk tag wt cur1 = none →
            E.mkFieldP mk tag wt cur1 = fp → E.mkFieldS mk tag wt cur1 = fs →
            c.res = none ∧ c.physOut ≤ paCur - (E.errP + fp + E.grow104P c.mode ch.messageKeys.length) ∧
              c.slotsOut ≤ saCur - (E.errS + fs + E.grow104S c.mode ch.messageKeys.length) := by
          intro fp fs hm hfp hfs
          obtain ⟨hres, hpo, hso⟩ := herr_out (by rw [hloop_eq, hm])
          rw [hcostP_eq, hfp, hm] at hpo; rw [hcostS_eq, hfs, hm] at hso
          exact ⟨hres, by omega, by omega⟩
        have htag_eq_iff : ∀ k : Nat, k < 2 ^ 31 → (((key.truncate 32) >>> 3) = BitVec.ofNat 32 k ↔ tag = k) := by
          intro k hk; rw [htag_bv32]; constructor
          · intro h; have ht := congrArg BitVec.toNat h
            rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
          · intro h; rw [h]
        have htag_tr32 : BitVec.truncate 32 (BitVec.zeroExtend 64 ((key.truncate 32) >>> 3)) = BitVec.ofNat 32 tag := by
          rw [htag_bv32]; clear *- ; bv_solve
        wp_steps
        wp_branch hle2
        · have htag_le2 : tag ≤ 2 := by
            have h2i : (2#32 : BitVec 32).toInt = 2 := rfl
            simp only [AtomSep.conditionHolds_LE_subPState, htag_tr32, BitVec.sle, h2i,
              BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, decide_eq_true_eq] at hle2
            split at hle2 <;> omega
          wp_steps
          wp_branch heq1
          · have ht1 : tag = 1 := (htag_eq_iff 1 (by decide)).mp (by
              have h := heq1; simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at h
              clear *- h; bv_solve)
            subst ht1
            have hpa_s : E.errP ≤ paCur := by rw [hcostP_eq] at hpa_in; omega
            have hsa_s : E.errS ≤ saCur := by rw [hcostS_eq] at hsa_in; omega
            dsimp only [ProtoMessageKeyOwn, ptsToU32]
            iDestruct hmk as ⟨%pad4, %hmkP, hv0, hv1, hv2, hv3, hidx, hpad⟩
            obtain ⟨hmk104, hpad4⟩ := hmkP
            wp_steps
            v2_call_c c.mcs 7 g3 g1
              (uSubInt32MergeSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.errP E.errS E.err72P E.err72S
                wt (c.ab 0 + 96#64) c.bufPtrPtr c.slicePtr c.dataPtr c.dq mk.index c.bs cur1 paCur saCur)
              (E.sub_int32_merge_ok wt (c.ab 0 + 96#64) c.bufPtrPtr c.slicePtr c.dataPtr c.dq mk.index c.bs cur1 paCur saCur)
              stack (dsimp only [uSubInt32MergeSpec]; exact c.stk_int32)
            dsimp only [uSubInt32MergeSpec, ptsToU32]
            iSplitL [hidx hcur hdata hheap]
            · iSplit; · exact ⟨hwt_tr8, rfl, rfl, cm_ab0_off_bound c.hab (off := 96) (sz := 4) (by omega),
                hcur1_le, hcur1_drop, hbs_cap, hbnd, hpa_s, hsa_s⟩
              iFrame
            iIntros %r0 hmiPost
            cases hmi : mergeInt32 wt cur1 with
            | some p =>
              rcases p with ⟨val, cur2⟩; dsimp only
              iDestruct hmiPost as [%hmiP [hidx' [hcur2 [hdata hheap]]]]
              obtain ⟨hr0, hcur2_le, hcur2_drop⟩ := hmiP; subst hr0
              wp_steps
              wp_branch hnz; · exfalso; simp at hnz
              wp_steps; wp_jump
              have hcur2_len : cur2.length ≤ cur1.length := by
                unfold mergeInt32 at hmi; cases wt <;> simp [CodecsProstSpecs.mergeVarintField] at hmi
                rcases hmi with ⟨_, hdv2, _⟩
                cases hdv2' : decodeVarint cur1 with
                | none => simp [hdv2'] at hdv2
                | some q => simp [hdv2'] at hdv2; rcases hdv2 with ⟨_, rfl⟩; exact Nat.le_of_lt (decodeVarint_len_drop hdv2').2.1
              iDestruct (pack_mk_own E.Block (c.ab 0) { mk with index := val } pad4 hmk104 hpad4)
                with [hv0 hv1 hv2 hv3 hidx' hpad] as hmk'
              iApply (hrec { mk with index := val } cur2 paCur saCur E.errP E.errS
                (by unfold mergeMessageKeyField; simp [hmi]) rfl rfl hcur2_len hcur2_le hcur2_drop (by omega) (by omega)); iFrame
            | none =>
              dsimp only; iDestruct hmiPost as [hidx [hbp [hsl [hdata [herr hheap]]]]]
              obtain ⟨hres, hpo, hso⟩ := hmk_none_cost E.errP E.errS (by unfold mergeMessageKeyField; simp [hmi]) rfl rfl
              wp_steps
              wp_branch hnz
              · iDestruct (pack_mk_own E.Block (c.ab 0) mk pad4 hmk104 hpad4) with [hv0 hv1 hv2 hv3 hidx hpad] as hmk'
                iDestruct (u48_to_8_40 (c.ab 0)) with [ha104] as [u104 u112]
                wp_steps
                rw [show BitVec.ofNat 64 (152 + 18446744073709551568) = 104#64 from rfl]
                wp_steps; wp_jump
                dsimp only [ptsToU64]
                iApply (cm_err_180 c r0 _ _ _ _ ch mk (paCur - E.err72P) (saCur - E.err72S) hres (by omega) (by omega)); iFrame
              · have hr0_0 : r0 = 0#64 := by simpa using hnz
                iDestruct (prostDecodeErr0Own_peek_nz E.Block r0) with [herr] as [%hr0_nz _]
                exact False.elim (hr0_nz hr0_0)
          · have hne1 : tag ≠ 1 := fun h => by
              have h1 := (htag_eq_iff 1 (by decide)).mpr h
              have h2 : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 key) >>> 3) = 1#32 := by clear *- h1; bv_solve
              simp [AtomSep.conditionHolds_EQ_subPState, h2] at heq1
            have ht2 : tag = 2 := by omega
            subst ht2
            wp_steps
            wp_branch hne2
            · exfalso
              have h1 := (htag_eq_iff 2 (by decide)).mpr rfl
              have h2 : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 key) >>> 3) = 2#32 := by clear *- h1; bv_solve
              simp [AtomSep.conditionHolds_NE_subPState, h2] at hne2
            cm_mk_bytes_arm 2 (c.ab 0) hv0 (mk.cipherKey) (fun v => { mk with cipherKey := v })
        · have htag_gt2 : 2 < tag := by
            have h2i : (2#32 : BitVec 32).toInt = 2 := rfl
            simp only [AtomSep.conditionHolds_LE_subPState, htag_tr32, BitVec.sle, h2i,
              BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hle2
            split at hle2 <;> omega
          iApply (cm_mk_field_73 c targetRem mkRem fuel d1 d2 key tag wt ch mk b0 rest cur1 paCur saCur
            hd2_eq hbs_cap hbnd hcur1_le hcur1_drop htag_gt2 htag29 hwt_tr8
            htag_eq_iff htag_tr32 hpa_in hsa_in hcostP_eq hcostS_eq hrec hmk_none_cost); iFrame

private theorem cm_mk_loop_60
    (targetRem mkRem : Nat) (d1 d2 : BitVec 64) (ch : ProtoChainData)
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hmkRem_le : mkRem ≤ c.bs.length) (hlen_cap : ch.messageKeys.length < E.lenCap) :
    ∀ (fuel : Nat) (mk : ProtoMessageKeyData) (cur : List (BitVec 8)) (paCur saCur : Nat),
      cur.length - mkRem < fuel → cur.length ≤ c.bs.length → cur = c.bs.drop (c.bs.length - cur.length) →
      genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldP E.errP mkRem fuel mk cur +
        E.grow104P c.mode ch.messageKeys.length ≤ paCur →
      genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldS E.errS mkRem fuel mk cur +
        E.grow104S c.mode ch.messageKeys.length ≤ saCur →
      (decodeSubmessageLoop (mergeMessageKeyField (c.depth - 2)) mkRem fuel mk cur = none →
        c.res = none ∧
        c.physOut ≤ paCur - (genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldP E.errP mkRem fuel mk cur +
          E.grow104P c.mode ch.messageKeys.length) ∧
        c.slotsOut ≤ saCur - (genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldS E.errS mkRem fuel mk cur +
          E.grow104S c.mode ch.messageKeys.length)) →
      (∀ mk' cur', decodeSubmessageLoop (mergeMessageKeyField (c.depth - 2)) mkRem fuel mk cur = some (mk', cur') →
        cur'.length = mkRem ∧
        ∀ pa' sa',
          paCur - (genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldP E.errP mkRem fuel mk cur +
            E.grow104P c.mode ch.messageKeys.length) ≤ pa' →
          saCur - (genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldS E.errS mkRem fuel mk cur +
            E.grow104S c.mode ch.messageKeys.length) ≤ sa' →
          (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain
              { ch with messageKeys := ch.messageKeys ++ [mk'] } ∗
            ProstBufCursorOwn c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur'.length)) cur' ∗
            ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa' sa')) ⊢
          c.wp 45 [.i64 0#64, .i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem), .i64 c.chainPtr,
                .i64 1#64, .i64 d1, .i64 d2]) →
      (□ ctx ∗ (ProtoMessageKeyOwn E.Block (c.ab 0) .full mk ∗ ptsToUninit (c.ab 0 + 104#64) 48 ∗
        c.chain ch ∗
        c.cur cur ∗
        ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
      c.wp 60 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 mkRem), .i64 c.chainPtr,
            .i64 (BitVec.ofNat 64 targetRem), .i64 d2, .i64 1#64, .i64 d1] := by
  have hbs_lt64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have hrem_lt64 : mkRem < 2 ^ 64 := by omega
  have hsum := E.err_sum_eq
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hfuel; omega
  | succ fuel ih =>
    intro mk cur paCur saCur hfuel hcur_le hdrop hpa_in hsa_in herr_out hok_out
    have hcur_lt64 : cur.length < 2 ^ 64 := by omega
    iStart as [#hctx [hmk [ha104 [hch [hcur [hdata hheap]]]]]]
    dsimp only [CMCtx.cur, ProstBufCursorOwn, ptsToU64]
    iDestruct hcur as [%hcurP [hbp [hs0 hs1]]]
    obtain ⟨hbp8, hsl16, hcur_bnd⟩ := hcurP
    wp_steps
    wp_branch hls
    · have hle : cur.length ≤ mkRem := by
        have h' : (BitVec.ofNat 64 cur.length).toNat ≤ (BitVec.ofNat 64 mkRem).toNat := by
          simpa [AtomSep.conditionHolds_LS_subPState, BitVec.le_def] using hls
        rwa [ofNat64_toNat hcur_lt64, ofNat64_toNat hrem_lt64] at h'
      wp_steps
      wp_branch hne
      · have hlt : cur.length < mkRem := by
          have hneq : cur.length ≠ mkRem := fun heq => by subst heq; simp [AtomSep.conditionHolds_NE_subPState] at hne
          omega
        have hloop_n : decodeSubmessageLoop (mergeMessageKeyField (c.depth - 2)) mkRem (fuel + 1) mk cur = none := by
          simp [decodeSubmessageLoop, hle, Nat.ne_of_lt hlt]
        have hcostP : genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldP E.errP mkRem (fuel + 1) mk cur = E.errP := by
          simp [genLoopCost, hle, Nat.ne_of_lt hlt]
        have hcostS : genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldS E.errS mkRem (fuel + 1) mk cur = E.errS := by
          simp [genLoopCost, hle, Nat.ne_of_lt hlt]
        obtain ⟨hres, hpa_out, hsa_out⟩ := herr_out hloop_n
        rw [hcostP] at hpa_in hpa_out; rw [hcostS] at hsa_in hsa_out
        wp_steps; wp_jump
        iMod (forget_u64_pair c.slicePtr _ _) with [hs0 hs1] as hsl
        iApply (cm_err_150 c 8 _ ch mk paCur saCur hres (by decide) (by dsimp only [speTagBaseWord]; decide)
          (by omega) (by omega)); iFrame
      · have heq : cur.length = mkRem := by
          have hbv : BitVec.ofNat 64 cur.length = BitVec.ofNat 64 mkRem := by
            simpa [AtomSep.conditionHolds_NE_subPState] using hne
          have ht := congrArg BitVec.toNat hbv
          rwa [ofNat64_toNat hcur_lt64, ofNat64_toNat hrem_lt64] at ht
        have hloop_s : decodeSubmessageLoop (mergeMessageKeyField (c.depth - 2)) mkRem (fuel + 1) mk cur = some (mk, cur) := by
          simp [decodeSubmessageLoop, heq]
        have hcostP : genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldP E.errP mkRem (fuel + 1) mk cur = 0 := by
          simp [genLoopCost, heq]
        have hcostS : genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldS E.errS mkRem (fuel + 1) mk cur = 0 := by
          simp [genLoopCost, heq]
        rw [hcostP, Nat.zero_add] at hpa_in; rw [hcostS, Nat.zero_add] at hsa_in
        have ⟨_, hcont⟩ := hok_out mk cur hloop_s
        rw [hcostP, Nat.zero_add] at hcont; rw [hcostS, Nat.zero_add] at hcont
        iDestruct (pack_cursor_u64 hbp8 hsl16 hcur_bnd) with [hbp hs0 hs1] as hcur
        iApply (cm_mk_push_125 c d1 d2 (BitVec.ofNat 64 targetRem) mk ch paCur saCur
          (c.cur cur ∗ ptsTo c.dataPtr c.dq c.bs)
          hlen_cap hpa_in hsa_in fun paNext saNext hpaN hsaN => by
            iStart as [#hctx [hab0 [hch' [hheap [hcur hdata]]]]]
            iApply (hcont paNext saNext hpaN hsaN); iFrame)
        iFrame
    · have hnle : ¬(cur.length ≤ mkRem) := by
        have h' : ¬((BitVec.ofNat 64 cur.length).toNat ≤ (BitVec.ofNat 64 mkRem).toNat) := by
          simpa [AtomSep.conditionHolds_LS_subPState, BitVec.le_def] using hls
        rw [ofNat64_toNat hcur_lt64, ofNat64_toNat hrem_lt64] at h'; exact h'
      rcases cur with _ | ⟨b0, rest⟩; · simp at hnle
      simp only [List.length_cons] at hcur_lt64 hcur_bnd ⊢
      have hne : b0 :: rest ≠ [] := List.cons_ne_nil _ _
      have hcostP_n : ∀ hnone : decodeKey (b0 :: rest) = none,
          genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldP E.errP mkRem (fuel + 1) mk (b0 :: rest) = E.errP := by
        intro h; rw [genLoopCost]; simp only [hnle, ↓reduceIte, h]
      have hcostS_n : ∀ hnone : decodeKey (b0 :: rest) = none,
          genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldS E.errS mkRem (fuel + 1) mk (b0 :: rest) = E.errS := by
        intro h; rw [genLoopCost]; simp only [hnle, ↓reduceIte, h]
      have hloop_n : ∀ hnone : decodeKey (b0 :: rest) = none,
          decodeSubmessageLoop (mergeMessageKeyField (c.depth - 2)) mkRem (fuel + 1) mk (b0 :: rest) = none := by
        intro h; rw [decodeSubmessageLoop]; simp only [hnle, ↓reduceIte, h]
      have hafter_key : ∀ (key : BitVec 64) (cur1 : List (BitVec 8)),
          decodeVarint (b0 :: rest) = some (key, cur1) → cur1.length ≤ c.bs.length →
          cur1 = c.bs.drop (c.bs.length - cur1.length) →
          (□ ctx ∗ (ProtoMessageKeyOwn E.Block (c.ab 0) .full mk ∗ ptsToUninit (c.ab 0 + 104#64) 48 ∗
            c.chain ch ∗
            c.cur cur1 ∗
            ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
          c.wp 69 [.i64 key, .i64 c.bufPtrPtr, .i64 d2, .i64 (BitVec.ofNat 64 mkRem), .i64 c.chainPtr,
                .i64 (BitVec.ofNat 64 targetRem), .i64 1#64, .i64 d1] := by
        intro key cur1 hdv hcur1_le hcur1_drop
        obtain ⟨_, hcur1_lt, _⟩ := decodeVarint_len_drop hdv
        exact cm_mk_field_69 c targetRem mkRem fuel d1 d2 key ch mk b0 rest cur1 paCur saCur
          hd2_eq hbs_cap hbnd hnle hdv hcur1_le hcur1_drop hpa_in hsa_in herr_out
          fun tag wt mk2 cur2 pa2 sa2 hdk hm hlen2 hle2 hdrop2 hpa2 hsa2 => by
            have hcostP_eq : genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldP E.errP mkRem (fuel + 1) mk (b0 :: rest) =
                E.errP + E.mkFieldP mk tag wt cur1 + genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldP E.errP mkRem fuel mk2 cur2 := by
              rw [genLoopCost]; simp only [hnle, ↓reduceIte, hdk, hm]
            have hcostS_eq : genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldS E.errS mkRem (fuel + 1) mk (b0 :: rest) =
                E.errS + E.mkFieldS mk tag wt cur1 + genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldS E.errS mkRem fuel mk2 cur2 := by
              rw [genLoopCost]; simp only [hnle, ↓reduceIte, hdk, hm]
            have hloop_eq : decodeSubmessageLoop (mergeMessageKeyField (c.depth - 2)) mkRem (fuel + 1) mk (b0 :: rest) =
                decodeSubmessageLoop (mergeMessageKeyField (c.depth - 2)) mkRem fuel mk2 cur2 := by
              rw [decodeSubmessageLoop]; simp only [hnle, ↓reduceIte, hdk, hm]
            exact ih mk2 cur2 pa2 sa2 (by omega) hle2 hdrop2
              (by rw [hcostP_eq] at hpa_in; omega) (by rw [hcostS_eq] at hsa_in; omega)
              (fun hn => by
                obtain ⟨hres, hpo, hso⟩ := herr_out (by rw [hloop_eq]; exact hn)
                rw [hcostP_eq] at hpo; rw [hcostS_eq] at hso; exact ⟨hres, by omega, by omega⟩)
              (fun mk' cur' hs => by
                obtain ⟨hl, hc⟩ := hok_out mk' cur' (by rw [hloop_eq]; exact hs)
                rw [hcostP_eq] at hc; rw [hcostS_eq] at hc; exact ⟨hl, fun pa' sa' hp hs' => hc pa' sa' (by omega) (by omega)⟩)
      have hpa_ve : E.errP ≤ paCur := by
        simp only [genLoopCost, hnle, ↓reduceIte] at hpa_in
        cases hd : decodeKey (b0 :: rest) <;> simp only [hd] at hpa_in <;> omega
      have hsa_ve : E.errS ≤ saCur := by
        simp only [genLoopCost, hnle, ↓reduceIte] at hsa_in
        cases hd : decodeKey (b0 :: rest) <;> simp only [hd] at hsa_in <;> omega
      have hslice_sub : (11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast hne).getLsbD 7 = false) →
          (□ ctx ∗ (ProtoMessageKeyOwn E.Block (c.ab 0) .full mk ∗ ptsToUninit (c.ab 0 + 104#64) 48 ∗
            c.chain ch ∗
            ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗
            ptsTo c.slicePtr .full (leBytes64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1)))) ∗
            ptsTo (c.slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (rest.length + 1))) ∗
            ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
          c.wp 65 [.i64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))), .i64 (BitVec.ofNat 64 (rest.length + 1)),
                .i64 c.slicePtr, .i64 c.bufPtrPtr, .i64 d2, .i64 (BitVec.ofNat 64 mkRem), .i64 c.chainPtr,
                .i64 (BitVec.ofNat 64 targetRem), .i64 1#64, .i64 d1] := by
        intro hsafe
        iStart as [#hctx [hmk [ha104 [hch [hbp [hs0 [hs1 [hdata hheap]]]]]]]]
        cm_varint_slice_48 hafter_key (
          have hdk := decodeKey_none_of_varint_none hdv
          obtain ⟨hres, hpo, hso⟩ := herr_out (hloop_n hdk)
          rw [hcostP_n hdk] at hpa_in hpo; rw [hcostS_n hdk] at hsa_in hso
          iApply (cm_err_151_of_err0 c boxPtr ch mk (paCur - E.err72P) (saCur - E.err72S) hres (by omega) (by omega)); iFrame)
      cm_varint_3path hafter_key (
        wp_jump
        have hdk := decodeKey_none_of_varint_none hdv
        obtain ⟨hres, hpo, hso⟩ := herr_out (hloop_n hdk)
        rw [hcostP_n hdk] at hpa_in hpo; rw [hcostS_n hdk] at hsa_in hso
        iMod (forget_sliceRef _ _ _) with [hslRef] as hsl
        dsimp only [ptsToU64]
        iApply (cm_err_151_of_err0 c r1 ch mk (paCur - E.err72P) (saCur - E.err72S) hres (by omega) (by omega)); iFrame)

private theorem cm_split_mk_152 (a : BitVec 64) :
    ptsToUninit a 152 ⊢
      ptsToUninit a 16 ∗ ptsToUninit (a + 16#64) 16 ∗ ptsToUninit (a + 32#64) 8 ∗
      ptsToUninit (a + 40#64) 16 ∗ ptsToUninit (a + 56#64) 8 ∗
      ptsToUninit (a + 64#64) 16 ∗ ptsToUninit (a + 80#64) 16 ∗
      ptsToUninit (a + 96#64) 4 ∗ ptsToUninit (a + 100#64) 4 ∗ ptsToUninit (a + 104#64) 48 := by
  exact Entails.of_eq (by symm; close_uninit_split)

private theorem cm_tag4_slice_sub
    (targetRem : Nat) (d1 d2 : BitVec 64)
    (ch : ProtoChainData) (b0 : BitVec 8) (rest : List (BitVec 8)) (paCur saCur : Nat)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hbp8 : c.bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl16 : c.slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hcur_le : (b0 :: rest).length ≤ c.bs.length)
    (hdrop : b0 :: rest = c.bs.drop (c.bs.length - (b0 :: rest).length))
    (hpa_in : E.chainFieldP c.mode c.depth ch 4 .lengthDelimited (b0 :: rest) ≤ paCur)
    (hsa_in : E.chainFieldS c.mode c.depth ch 4 .lengthDelimited (b0 :: rest) ≤ saCur)
    (herr_out : mergeChainField c.depth ch 4 .lengthDelimited (b0 :: rest) = none →
      c.res = none ∧ c.physOut ≤ paCur - E.chainFieldP c.mode c.depth ch 4 .lengthDelimited (b0 :: rest) ∧
      c.slotsOut ≤ saCur - E.chainFieldS c.mode c.depth ch 4 .lengthDelimited (b0 :: rest))
    (hsafe : 11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast (List.cons_ne_nil _ _)).getLsbD 7 = false)
    (hafter_sublen : ∀ (subLen : BitVec 64) (cur1 : List (BitVec 8)),
      decodeVarint (b0 :: rest) = some (subLen, cur1) →
      cur1.length ≤ c.bs.length → cur1 = c.bs.drop (c.bs.length - cur1.length) →
      (□ ctx ∗ (ProtoMessageKeyOwn E.Block (c.ab 0) .full emptyMessageKey ∗ ptsToUninit (c.ab 0 + 104#64) 48 ∗
        c.chain ch ∗
        c.cur cur1 ∗
        ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
      c.wp 59 [.i64 c.bufPtrPtr, .i64 subLen, .i64 c.chainPtr, .i64 (BitVec.ofNat 64 targetRem),
            .i64 d2, .i64 1#64, .i64 d1]) :
    (□ ctx ∗ (ProtoMessageKeyOwn E.Block (c.ab 0) .full emptyMessageKey ∗ ptsToUninit (c.ab 0 + 104#64) 48 ∗
      c.chain ch ∗
      ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗
      ptsTo c.slicePtr .full (leBytes64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1)))) ∗
      ptsTo (c.slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (rest.length + 1))) ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
    c.wp 55 [.i64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))), .i64 (BitVec.ofNat 64 (rest.length + 1)),
          .i64 c.slicePtr, .i64 c.bufPtrPtr, .i64 c.chainPtr, .i64 (BitVec.ofNat 64 targetRem),
          .i64 d2, .i64 1#64, .i64 d1] := by
  have hsum := E.err_sum_eq
  have hpa_ve : E.errP ≤ paCur := by simp only [ProtoMergeEnv.chainFieldP, genDelimitedCost] at hpa_in; omega
  have hsa_ve : E.errS ≤ saCur := by simp only [ProtoMergeEnv.chainFieldS, genDelimitedCost] at hsa_in; omega
  iStart as [#hctx [hmk [ha104 [hch [hbp [hs0 [hs1 [hdata hheap]]]]]]]]
  cm_varint_slice_48 hafter_sublen (
    have hmf_n : mergeChainField c.depth ch 4 .lengthDelimited (b0 :: rest) = none := by
      unfold mergeChainField mergeLengthDelimited; simp [hdv]
    have hfp : E.chainFieldP c.mode c.depth ch 4 .lengthDelimited (b0 :: rest) = E.errP + E.grow104P c.mode ch.messageKeys.length := by
      unfold ProtoMergeEnv.chainFieldP genDelimitedCost; simp [hdv]
    have hfs : E.chainFieldS c.mode c.depth ch 4 .lengthDelimited (b0 :: rest) = E.errS + E.grow104S c.mode ch.messageKeys.length := by
      unfold ProtoMergeEnv.chainFieldS genDelimitedCost; simp [hdv]
    obtain ⟨hres, hpo, hso⟩ := herr_out hmf_n
    rw [hfp] at hpa_in hpo; rw [hfs] at hsa_in hso
    iApply (cm_err_151_of_err0 c boxPtr ch emptyMessageKey (paCur - E.err72P) (saCur - E.err72S) hres (by omega) (by omega)); iFrame)

private theorem cm_tag4_after_59
    (targetRem : Nat) (d1 d2 subLen : BitVec 64)
    (ch : ProtoChainData) (b0 : BitVec 8) (rest cur1 : List (BitVec 8)) (paCur saCur : Nat)
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hcur_le : (b0 :: rest).length ≤ c.bs.length)
    (hdrop : b0 :: rest = c.bs.drop (c.bs.length - (b0 :: rest).length))
    (hlen_cap : ch.messageKeys.length < E.lenCap)
    (hpa_in : E.chainFieldP c.mode c.depth ch 4 .lengthDelimited (b0 :: rest) ≤ paCur)
    (hsa_in : E.chainFieldS c.mode c.depth ch 4 .lengthDelimited (b0 :: rest) ≤ saCur)
    (herr_out : mergeChainField c.depth ch 4 .lengthDelimited (b0 :: rest) = none →
      c.res = none ∧ c.physOut ≤ paCur - E.chainFieldP c.mode c.depth ch 4 .lengthDelimited (b0 :: rest) ∧
      c.slotsOut ≤ saCur - E.chainFieldS c.mode c.depth ch 4 .lengthDelimited (b0 :: rest))
    (hok_out : ∀ ch' cur', mergeChainField c.depth ch 4 .lengthDelimited (b0 :: rest) = some (ch', cur') →
      cur'.length ≤ c.bs.length → cur' = c.bs.drop (c.bs.length - cur'.length) →
      ∀ pa' sa', paCur - E.chainFieldP c.mode c.depth ch 4 .lengthDelimited (b0 :: rest) ≤ pa' →
        saCur - E.chainFieldS c.mode c.depth ch 4 .lengthDelimited (b0 :: rest) ≤ sa' →
        (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain ch' ∗
          ProstBufCursorOwn c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur'.length)) cur' ∗
          ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa' sa')) ⊢
        c.wp 45 [.i64 0#64, .i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem), .i64 c.chainPtr,
              .i64 1#64, .i64 d1, .i64 d2])
    (hdv : decodeVarint (b0 :: rest) = some (subLen, cur1))
    (hcur1_le : cur1.length ≤ c.bs.length)
    (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length)) :
    (□ ctx ∗ (ProtoMessageKeyOwn E.Block (c.ab 0) .full emptyMessageKey ∗ ptsToUninit (c.ab 0 + 104#64) 48 ∗
      c.chain ch ∗
      c.cur cur1 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
    c.wp 59 [.i64 c.bufPtrPtr, .i64 subLen, .i64 c.chainPtr, .i64 (BitVec.ofNat 64 targetRem),
          .i64 d2, .i64 1#64, .i64 d1] := by
  have hbs_lt64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have hcur1_lt64 : cur1.length < 2 ^ 64 := by omega
  iStart as [#hctx [hmk [ha104 [hch [hcur [hdata hheap]]]]]]
  dsimp only [CMCtx.cur, ProstBufCursorOwn, ptsToU64]
  iDestruct hcur as [%hcurP' [hbp [hs0 hs1]]]
  obtain ⟨hbp8', hsl16', hcur1_bnd⟩ := hcurP'
  wp_steps
  wp_branch hcc
  · have hlt : cur1.length < subLen.toNat := by
      have h' : (BitVec.ofNat 64 cur1.length).toNat < subLen.toNat := by
        simpa [AtomSep.conditionHolds_CC_subPState, BitVec.lt_def] using hcc
      rwa [ofNat64_toNat hcur1_lt64] at h'
    have hmf_n : mergeChainField c.depth ch 4 .lengthDelimited (b0 :: rest) = none := by
      unfold mergeChainField mergeLengthDelimited; simp [hdv, hlt]
    have hfp : E.chainFieldP c.mode c.depth ch 4 .lengthDelimited (b0 :: rest) = E.errP + E.grow104P c.mode ch.messageKeys.length := by
      unfold ProtoMergeEnv.chainFieldP genDelimitedCost; simp [hdv, hlt]
    have hfs : E.chainFieldS c.mode c.depth ch 4 .lengthDelimited (b0 :: rest) = E.errS + E.grow104S c.mode ch.messageKeys.length := by
      unfold ProtoMergeEnv.chainFieldS genDelimitedCost; simp [hdv, hlt]
    obtain ⟨hres, hpo, hso⟩ := herr_out hmf_n
    rw [hfp] at hpa_in hpo; rw [hfs] at hsa_in hso
    wp_steps; wp_jump
    iMod (forget_u64_pair c.slicePtr _ _) with [hs0 hs1] as hsl
    iApply (cm_err_150 c 7 _ ch emptyMessageKey paCur saCur hres (by decide) (by dsimp only [speTagBaseWord]; decide)
      (by omega) (by omega)); iFrame
  · have hge : subLen.toNat ≤ cur1.length := by
      have h' : subLen.toNat ≤ (BitVec.ofNat 64 cur1.length).toNat := by
        simpa [AtomSep.conditionHolds_CC_subPState, BitVec.le_def] using hcc
      rwa [ofNat64_toNat hcur1_lt64] at h'
    have hsub_eq : BitVec.ofNat 64 cur1.length - subLen = BitVec.ofNat 64 (cur1.length - subLen.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [ofNat64_toNat hcur1_lt64]; exact hge)),
          ofNat64_toNat hcur1_lt64, ofNat64_toNat (by omega)]
    rw [hsub_eq]
    have hfp : E.chainFieldP c.mode c.depth ch 4 .lengthDelimited (b0 :: rest) =
        E.errP + genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldP E.errP (cur1.length - subLen.toNat) (cur1.length + 1) emptyMessageKey cur1 +
        E.grow104P c.mode ch.messageKeys.length := by
      unfold ProtoMergeEnv.chainFieldP genDelimitedCost; simp [hdv, Nat.not_lt.mpr hge]
    have hfs : E.chainFieldS c.mode c.depth ch 4 .lengthDelimited (b0 :: rest) =
        E.errS + genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldS E.errS (cur1.length - subLen.toNat) (cur1.length + 1) emptyMessageKey cur1 +
        E.grow104S c.mode ch.messageKeys.length := by
      unfold ProtoMergeEnv.chainFieldS genDelimitedCost; simp [hdv, Nat.not_lt.mpr hge]
    iDestruct (pack_cursor_u64 hbp8' hsl16' hcur1_bnd) with [hbp hs0 hs1] as hcur1
    iApply (cm_mk_loop_60 c targetRem (cur1.length - subLen.toNat) d1 d2 ch hd2_eq hbs_cap hbnd (by omega) hlen_cap
      (cur1.length + 1) emptyMessageKey cur1 paCur saCur (by omega) hcur1_le hcur1_drop
      (by rw [hfp] at hpa_in; omega) (by rw [hfs] at hsa_in; omega)
      (fun hn => by
        have hmf_n : mergeChainField c.depth ch 4 .lengthDelimited (b0 :: rest) = none := by
          unfold mergeChainField mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hn]
        obtain ⟨hres, hpo, hso⟩ := herr_out hmf_n
        rw [hfp] at hpo; rw [hfs] at hso; exact ⟨hres, by omega, by omega⟩)
      (fun mk' cur' hs => by
        have hmf_s : mergeChainField c.depth ch 4 .lengthDelimited (b0 :: rest) =
            some ({ ch with messageKeys := ch.messageKeys ++ [mk'] }, cur') := by
          unfold mergeChainField mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hs]
        have hml : mergeLengthDelimited (mergeMessageKeyField (c.depth - 2)) .lengthDelimited emptyMessageKey (b0 :: rest) = some (mk', cur') := by
          unfold mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hs]
        have ⟨k, _, hk, hdrop'⟩ := mergeLengthDelimited_some_drop (mergeMessageKeyField_some_drop (c.depth - 2)) hml
        have hdrop'' : cur' = (b0 :: rest).drop ((b0 :: rest).length - cur'.length) := by
          rw [hdrop', List.length_drop, show (b0 :: rest).length - ((b0 :: rest).length - k) = k by omega]
        obtain ⟨hcur'_le, hcur'_drop⟩ := drop_chain hcur_le hdrop (by rw [hdrop', List.length_drop]; omega) hdrop''
        refine ⟨decodeSubmessageLoop_len_eq _ _ _ _ _ _ _ hs, fun pa' sa' hpa' hsa' => ?_⟩
        rw [hfp] at hok_out; rw [hfs] at hok_out
        exact hok_out { ch with messageKeys := ch.messageKeys ++ [mk'] } cur' hmf_s hcur'_le hcur'_drop pa' sa' (by omega) (by omega)))
    iFrame

private theorem cm_tag4_38
    (targetRem : Nat) (wt : WireType) (d1 d2 : BitVec 64)
    (ch : ProtoChainData) (cur : List (BitVec 8)) (paCur saCur : Nat)
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hcur_le : cur.length ≤ c.bs.length) (hdrop : cur = c.bs.drop (c.bs.length - cur.length))
    (hlen_cap : ch.messageKeys.length < E.lenCap)
    (hpa_in : E.chainFieldP c.mode c.depth ch 4 wt cur ≤ paCur)
    (hsa_in : E.chainFieldS c.mode c.depth ch 4 wt cur ≤ saCur)
    (herr_out : mergeChainField c.depth ch 4 wt cur = none →
      c.res = none ∧ c.physOut ≤ paCur - E.chainFieldP c.mode c.depth ch 4 wt cur ∧
      c.slotsOut ≤ saCur - E.chainFieldS c.mode c.depth ch 4 wt cur)
    (hok_out : ∀ ch' cur', mergeChainField c.depth ch 4 wt cur = some (ch', cur') →
      cur'.length ≤ c.bs.length → cur' = c.bs.drop (c.bs.length - cur'.length) →
      ∀ pa' sa', paCur - E.chainFieldP c.mode c.depth ch 4 wt cur ≤ pa' →
        saCur - E.chainFieldS c.mode c.depth ch 4 wt cur ≤ sa' →
        (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain ch' ∗
          ProstBufCursorOwn c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur'.length)) cur' ∗
          ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa' sa')) ⊢
        c.wp 45 [.i64 0#64, .i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem), .i64 c.chainPtr,
              .i64 1#64, .i64 d1, .i64 d2]) :
    (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain ch ∗
      c.cur cur ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
    c.wp 38 [.i64 (BitVec.ofNat 64 wt.toNat), .i64 c.bufPtrPtr, .i64 1#64, .i64 c.chainPtr,
          .i64 (BitVec.ofNat 64 targetRem), .i64 d2, .i64 d1] := by
  have hbs_lt64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have hcur_lt64 : cur.length < 2 ^ 64 := by omega
  have hsum := E.err_sum_eq
  have hpa_ve : E.errP ≤ paCur := by simp only [ProtoMergeEnv.chainFieldP, genDelimitedCost] at hpa_in; omega
  have hsa_ve : E.errS ≤ saCur := by simp only [ProtoMergeEnv.chainFieldS, genDelimitedCost] at hsa_in; omega
  iStart as [#hctx [hab0 [hch [hcur [hdata hheap]]]]]
  wp_steps
  wp_branch hne2
  · have hwt_ne : wt ≠ .lengthDelimited := fun h => by subst h; simp [AtomSep.conditionHolds_NE_subPState, WireType.toNat] at hne2
    have hmf_n : mergeChainField c.depth ch 4 wt cur = none := by
      unfold mergeChainField mergeLengthDelimited; cases wt <;> simp at hwt_ne ⊢
    have hfp : E.chainFieldP c.mode c.depth ch 4 wt cur = E.errP + E.grow104P c.mode ch.messageKeys.length := by
      unfold ProtoMergeEnv.chainFieldP genDelimitedCost; cases wt <;> simp at hwt_ne ⊢
    have hfs : E.chainFieldS c.mode c.depth ch 4 wt cur = E.errS + E.grow104S c.mode ch.messageKeys.length := by
      unfold ProtoMergeEnv.chainFieldS genDelimitedCost; cases wt <;> simp at hwt_ne ⊢
    obtain ⟨hres, hpo, hso⟩ := herr_out hmf_n
    rw [hfp] at hpa_in hpo; rw [hfs] at hsa_in hso
    iMod (forget_cursor _ _ _ _) with [hcur] as [hbp hsl]
    iApply (cm_err_170 c (BitVec.ofNat 64 wt.toNat) ch paCur saCur hres (by omega) (by omega)); iFrame
  · have hwt : wt = .lengthDelimited := by cases wt <;> first | rfl | (exfalso; simp [AtomSep.conditionHolds_NE_subPState, WireType.toNat] at hne2)
    subst hwt
    have hab0B := cm_ab0_bound c.hab
    iDestruct (cm_split_mk_152 (c.ab 0)) with [hab0] as
      [u0 [u16 [u32 [u40 [u56 [u64 [u80 [u96 [u100 ha104]]]]]]]]]
    iMaterialize u100 as ⟨%pad4, %hpad4, hpad4Mem⟩
    dsimp only [CMCtx.cur, ProstBufCursorOwn, ptsToU64]
    iDestruct hcur as [%hcurP [hbp [hs0 hs1]]]
    obtain ⟨hbp8, hsl16, hcur_bnd⟩ := hcurP
    iDestruct (Entails.rfl) with [hch hdata hheap ha104 hs0] as hfr0
    wp_steps
    iDestruct hfr0 as [hch [hdata [hheap [ha104 hs0]]]]
    have hpack_mk0 : (ptsTo (c.ab 0) .full (leBytes64 0#64) ∗ ptsTo (c.ab 0 + 8#64) .full (leBytes64 1#64) ∗
        ptsTo (c.ab 0 + 16#64) .full (leBytes64 0#64) ∗
        ptsTo (c.ab 0 + BitVec.ofNat 64 (16 + 8)) .full (leBytes64 0#64) ∗
        ptsTo (c.ab 0 + 32#64) .full (leBytes64 1#64) ∗ ptsTo (c.ab 0 + 40#64) .full (leBytes64 0#64) ∗
        ptsTo (c.ab 0 + BitVec.ofNat 64 (40 + 8)) .full (leBytes64 0#64) ∗
        ptsTo (c.ab 0 + 56#64) .full (leBytes64 1#64) ∗ ptsTo (c.ab 0 + 64#64) .full (leBytes64 0#64) ∗
        ptsTo (c.ab 0 + BitVec.ofNat 64 (64 + 8)) .full (leBytes64 0#64) ∗
        ptsTo (c.ab 0 + 80#64) .full (leBytes64 1#64) ∗
        ptsTo (c.ab 0 + BitVec.ofNat 64 (80 + 8)) .full (leBytes64 0#64) ∗
        ptsTo (c.ab 0 + 96#64) .full (leBytes32 0#32) ∗ ptsTo (c.ab 0 + 100#64) .full pad4) ⊢
        ProtoMessageKeyOwn E.Block (c.ab 0) .full emptyMessageKey := by
      have hv0 := pack_empty_vec_u8 E.Block (c.ab 0) (by omega)
      have hv1 := pack_empty_vec_u8 E.Block (c.ab 0 + 24#64) (cm_ab0_off_bound c.hab (off := 24) (sz := 24) (by omega))
      have hv2 := pack_empty_vec_u8 E.Block (c.ab 0 + 48#64) (cm_ab0_off_bound c.hab (off := 48) (sz := 24) (by omega))
      have hv3 := pack_empty_vec_u8 E.Block (c.ab 0 + 72#64) (cm_ab0_off_bound c.hab (off := 72) (sz := 24) (by omega))
      simp only [ptsToU64, BitVec.add_assoc, BitVec.reduceAdd] at hv0 hv1 hv2 hv3
      iStart as [a0 [a1 [a2 [a3 [a4 [a5 [a6 [a7 [a8 [a9 [a10 [a11 [a12 a13]]]]]]]]]]]]]
      simp only [Nat.reduceAdd]
      iDestruct (hv0) with [a0 a1 a2] as v0
      iDestruct (hv1) with [a3 a4 a5] as v1
      iDestruct (hv2) with [a6 a7 a8] as v2
      iDestruct (hv3) with [a9 a10 a11] as v3
      iApply (pack_mk_own E.Block (c.ab 0) emptyMessageKey pad4 (by omega) hpad4); iFrame
    iApply (ipm_grab (P := ProtoMessageKeyOwn E.Block (c.ab 0) .full emptyMessageKey))
    iSplitR [hch hdata hheap ha104 hbp hs0 hs1]
    · iApply (hpack_mk0); iFrame
    iIntros hmk0
    wp_branch hlen0
    · have hcur0 : cur = [] := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff hcur_lt64).mp hlen0)
      subst hcur0
      have hmf_n : mergeChainField c.depth ch 4 .lengthDelimited [] = none := rfl
      have hfp : E.chainFieldP c.mode c.depth ch 4 .lengthDelimited [] = E.errP + E.grow104P c.mode ch.messageKeys.length := rfl
      have hfs : E.chainFieldS c.mode c.depth ch 4 .lengthDelimited [] = E.errS + E.grow104S c.mode ch.messageKeys.length := rfl
      obtain ⟨hres, hpo, hso⟩ := herr_out hmf_n
      rw [hfp] at hpa_in hpo; rw [hfs] at hsa_in hso
      wp_steps; wp_jump
      iMod (forget_u64_pair c.slicePtr _ _) with [hs0 hs1] as hsl
      iApply (cm_err_150 c 1 _ ch emptyMessageKey paCur saCur hres (by decide) (by dsimp only [speTagBaseWord]; decide)
        (by omega) (by omega)); iFrame
    · rcases cur with _ | ⟨b0, rest⟩; · simp at hlen0
      simp only [List.length_cons] at hcur_lt64 hcur_bnd ⊢
      have hne : b0 :: rest ≠ [] := List.cons_ne_nil _ _
      have hafter_sublen : ∀ (subLen : BitVec 64) (cur1 : List (BitVec 8)),
          decodeVarint (b0 :: rest) = some (subLen, cur1) → cur1.length ≤ c.bs.length →
          cur1 = c.bs.drop (c.bs.length - cur1.length) →
          (□ ctx ∗ (ProtoMessageKeyOwn E.Block (c.ab 0) .full emptyMessageKey ∗ ptsToUninit (c.ab 0 + 104#64) 48 ∗
            c.chain ch ∗
            c.cur cur1 ∗
            ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
          c.wp 59 [.i64 c.bufPtrPtr, .i64 subLen, .i64 c.chainPtr, .i64 (BitVec.ofNat 64 targetRem),
                .i64 d2, .i64 1#64, .i64 d1] := fun subLen cur1 hdv hcur1_le hcur1_drop =>
        cm_tag4_after_59 c targetRem d1 d2 subLen ch b0 rest cur1 paCur saCur hd2_eq hbs_cap hbnd
          hcur_le hdrop hlen_cap hpa_in hsa_in herr_out hok_out hdv hcur1_le hcur1_drop
      have hslice_sub : (11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast hne).getLsbD 7 = false) →
          (□ ctx ∗ (ProtoMessageKeyOwn E.Block (c.ab 0) .full emptyMessageKey ∗ ptsToUninit (c.ab 0 + 104#64) 48 ∗
            c.chain ch ∗
            ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗
            ptsTo c.slicePtr .full (leBytes64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1)))) ∗
            ptsTo (c.slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (rest.length + 1))) ∗
            ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
          c.wp 55 [.i64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))), .i64 (BitVec.ofNat 64 (rest.length + 1)),
                .i64 c.slicePtr, .i64 c.bufPtrPtr, .i64 c.chainPtr, .i64 (BitVec.ofNat 64 targetRem),
                .i64 d2, .i64 1#64, .i64 d1] := fun hsafe =>
        cm_tag4_slice_sub c targetRem d1 d2 ch b0 rest paCur saCur hbs_cap hbnd hbp8 hsl16
          hcur_le hdrop hpa_in hsa_in herr_out hsafe hafter_sublen
      cm_varint_3path hafter_sublen (
        wp_steps
        wp_branch hz; · exfalso; exact hr1_nz (beq_iff_eq.mp hz)
        wp_steps; wp_jump
        have hmf_n : mergeChainField c.depth ch 4 .lengthDelimited (b0 :: rest) = none := by
          unfold mergeChainField mergeLengthDelimited; simp [hdv]
        have hfp : E.chainFieldP c.mode c.depth ch 4 .lengthDelimited (b0 :: rest) = E.errP + E.grow104P c.mode ch.messageKeys.length := by
          unfold ProtoMergeEnv.chainFieldP genDelimitedCost; simp [hdv]
        have hfs : E.chainFieldS c.mode c.depth ch 4 .lengthDelimited (b0 :: rest) = E.errS + E.grow104S c.mode ch.messageKeys.length := by
          unfold ProtoMergeEnv.chainFieldS genDelimitedCost; simp [hdv]
        obtain ⟨hres, hpo, hso⟩ := herr_out hmf_n
        rw [hfp] at hpa_in hpo; rw [hfs] at hsa_in hso
        iMod (forget_sliceRef _ _ _) with [hslRef] as hsl
        dsimp only [ptsToU64]
        iApply (cm_err_151_of_err0 c r1 ch emptyMessageKey (paCur - E.err72P) (saCur - E.err72S) hres (by omega) (by omega)); iFrame)


/-! ## 5. `ChainKey` Field Dispatch (`b111`), Loop (`b102`), & Tag 3 (`b47`) -/

private theorem cm_ck_field_111
    (outerRem ckRem : Nat) (key d1 d2 : BitVec 64)
    (ch : ProtoChainData) (ck : ProtoChainKeyData) (cur cur1 : List (BitVec 8)) (paCur saCur : Nat)
    (hch_ck : ch.chainKey = some ck)
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (_hcur_le : cur.length ≤ c.bs.length) (hcur1_le : cur1.length ≤ c.bs.length)
    (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hdv : decodeVarint cur = some (key, cur1))
    (hpa_in : ckLoopCostP E c.depth ckRem cur.length ck cur ≤ paCur)
    (hsa_in : ckLoopCostS E c.depth ckRem cur.length ck cur ≤ saCur)
    (hnle : ¬ cur.length ≤ ckRem)
    (herr_out : decodeSubmessageLoop (mergeChainKeyField (c.depth - 2)) ckRem (cur.length + 1) ck cur = none →
      c.res = none ∧
      c.physOut ≤ paCur - ckLoopCostP E c.depth ckRem cur.length ck cur ∧
      c.slotsOut ≤ saCur - ckLoopCostS E c.depth ckRem cur.length ck cur)
    (hrec : ∀ (ck' : ProtoChainKeyData) (cur2 : List (BitVec 8)) (pa' sa' fP fS : Nat),
      ∀ tag wt, decodeKey cur = some ((tag, wt), cur1) →
        mergeChainKeyField (c.depth - 2) ck tag wt cur1 = some (ck', cur2) →
        fP = E.ckFieldP ck tag wt cur1 → fS = E.ckFieldS ck tag wt cur1 →
        cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
        paCur - fP ≤ pa' → saCur - fS ≤ sa' →
        (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain { ch with chainKey := some ck' } ∗
          c.cur cur2 ∗
          ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa' sa')) ⊢
        c.wp 102 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 ckRem), .i64 (BitVec.ofNat 64 outerRem),
               .i64 c.chainPtr, .i64 d2, .i64 1#64, .i64 d1]) :
    (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain ch ∗
      c.cur cur1 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
    c.wp 111 [.i64 key, .i64 c.chainPtr, .i64 c.bufPtrPtr, .i64 d2,
           .i64 (BitVec.ofNat 64 ckRem), .i64 (BitVec.ofNat 64 outerRem), .i64 1#64, .i64 d1] := by
  have hloop_dk : ∀ (hdk : decodeKey cur = none),
      decodeSubmessageLoop (mergeChainKeyField (c.depth - 2)) ckRem (cur.length + 1) ck cur = none := fun hdk => by
    simp [decodeSubmessageLoop, hnle, hdk]
  have hcostP_dk : ∀ (hdk : decodeKey cur = none), ckLoopCostP E c.depth ckRem cur.length ck cur = E.errP := fun hdk => by
    simp [ckLoopCostP, genLoopCost, hnle, hdk]
  have hcostS_dk : ∀ (hdk : decodeKey cur = none), ckLoopCostS E c.depth ckRem cur.length ck cur = E.errS := fun hdk => by
    simp [ckLoopCostS, genLoopCost, hnle, hdk]
  have hcur_forget : ∀ (p : BitVec 64) (l : List (BitVec 8)),
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr p l ⊢
        |==> (ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsToUninit c.slicePtr 16) := fun p l => by
    dsimp only [ProstBufCursorOwn, ptsToU64]
    iStart as [%_hp [hbp [hs0 hs1]]]
    iMod (forget_u64 _ _) with [hs0] as u0; iMod (forget_u64 _ _) with [hs1] as u8
    iModIntro; iSplitL [hbp]; · iExact hbp
    iApply (show (ptsToUninit c.slicePtr 8 ∗ ptsToUninit (c.slicePtr + 8#64) 8) ⊢ ptsToUninit c.slicePtr 16 by
      exact Entails.of_eq (by close_uninit_split)); iFrame
  have hsum := E.err_sum_eq
  iStart as [#hctx [hab0 [hch [hcur [hdata hheap]]]]]
  wp_steps
  wp_branch hhi32
  · have hdk := decodeKey_none_of_hi32 hdv (by simpa [bne_iff_ne] using hhi32)
    obtain ⟨hres, hpo, hso⟩ := herr_out (hloop_dk hdk)
    rw [hcostP_dk hdk] at hpa_in hpo; rw [hcostS_dk hdk] at hsa_in hso
    iDestruct (u152_to_8_8_32_104 (c.ab 0)) with [hab0] as [u0 [u8 [u16 ha48]]]
    iMod (hcur_forget _ _) with [hcur] as [hbp hsl]
    wp_steps; wp_jump; wp_steps; wp_jump
    iApply (pack_ck_err_147_pair c 4 _ key ch paCur saCur hres (by decide) rfl (by omega) (by omega)); iFrame
  · have hhi_f : (key >>> 32 != 0#64) = false := by simpa using hhi32
    wp_steps
    wp_branch hwt_cs
    · have hge6 : 6#64 ≤ key &&& 7#64 := by
        simpa [AtomSep.conditionHolds_CS_subPState, BitVec.le_def] using hwt_cs
      have hdk := decodeKey_none_of_wt_ge6 hdv hhi_f hge6
      obtain ⟨hres, hpo, hso⟩ := herr_out (hloop_dk hdk)
      rw [hcostP_dk hdk] at hpa_in hpo; rw [hcostS_dk hdk] at hsa_in hso
      iDestruct (u152_to_16_32_104 (c.ab 0)) with [hab0] as [u016 [u16 ha48]]
      iMod (hcur_forget _ _) with [hcur] as [hbp hsl]
      wp_steps; wp_jump
      iApply (pack_ck_err_147_pair c 3 _ (key &&& 7#64) ch paCur saCur hres (by decide) rfl (by omega) (by omega)); iFrame
    · have hlt6 : key &&& 7#64 < 6#64 := by
        simpa [AtomSep.conditionHolds_CS_subPState, BitVec.lt_def] using hwt_cs
      wp_steps
      wp_branch htag0
      · have hdk := decodeKey_none_of_tag0 hdv hhi_f hlt6 (by simpa [AtomSep.conditionHolds_EQ_subPState] using htag0)
        obtain ⟨hres, hpo, hso⟩ := herr_out (hloop_dk hdk)
        rw [hcostP_dk hdk] at hpa_in hpo; rw [hcostS_dk hdk] at hsa_in hso
        iMod (hcur_forget _ _) with [hcur] as [hbp hsl]
        wp_steps; wp_jump
        iApply (cm_err_146 c 5 _ ch paCur saCur hres (by decide)
          (by dsimp only [speTagBaseWord]; decide) (by omega) (by omega)); iFrame
      · obtain ⟨wt, hwt_bv64, htag_bv32, htag_pos, htag29, hdk⟩ := decodeKey_some_of_valid hdv hhi_f hlt6
          (by simpa [AtomSep.conditionHolds_EQ_subPState] using htag0)
        generalize htag_def : key.toNat / 8 = tag at htag_bv32 htag_pos htag29 hdk
        have hwt_tr8_or : BitVec.truncate 8 (BitVec.zeroExtend 64 (0#32 ||| BitVec.truncate 32 (key &&& 7#64))) =
            BitVec.ofNat 8 wt.toNat := by
          rw [hwt_bv64]; cases wt <;> decide
        have hwt_tr8 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (key &&& 7#64))) =
            BitVec.ofNat 8 wt.toNat := by
          rw [hwt_bv64]; cases wt <;> decide
        have htag_tr32 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 key >>> 3)) = BitVec.ofNat 32 tag := by
          rw [htag_bv32]; clear *- ; bv_solve
        have hck_none : ∀ (fP fS : Nat), mergeChainKeyField (c.depth - 2) ck tag wt cur1 = none →
            fP = E.ckFieldP ck tag wt cur1 → fS = E.ckFieldS ck tag wt cur1 →
            c.res = none ∧ c.physOut ≤ paCur - (E.errP + fP) ∧ c.slotsOut ≤ saCur - (E.errS + fS) := fun fP fS hmn hfP hfS => by
          have hln : decodeSubmessageLoop (mergeChainKeyField (c.depth - 2)) ckRem (cur.length + 1) ck cur = none := by
            rw [decodeSubmessageLoop]; simp only [hnle, ↓reduceIte, hdk, hmn]
          have hcp : ckLoopCostP E c.depth ckRem cur.length ck cur = E.errP + fP := by
            rw [ckLoopCostP, genLoopCost]; simp only [hnle, ↓reduceIte, hdk, hmn, ← hfP, Nat.add_zero]
          have hcs : ckLoopCostS E c.depth ckRem cur.length ck cur = E.errS + fS := by
            rw [ckLoopCostS, genLoopCost]; simp only [hnle, ↓reduceIte, hdk, hmn, ← hfS, Nat.add_zero]
          obtain ⟨hr, hp, hs⟩ := herr_out hln; rw [hcp] at hp; rw [hcs] at hs; exact ⟨hr, hp, hs⟩
        have hcostP_ge : E.errP + E.ckFieldP ck tag wt cur1 ≤ paCur := by
          have h1 : E.errP + E.ckFieldP ck tag wt cur1 ≤ ckLoopCostP E c.depth ckRem cur.length ck cur := by
            rw [ckLoopCostP, genLoopCost]; simp only [hnle, ↓reduceIte, hdk]
            cases mergeChainKeyField (c.depth - 2) ck tag wt cur1 <;> simp
          omega
        have hcostS_ge : E.errS + E.ckFieldS ck tag wt cur1 ≤ saCur := by
          have h1 : E.errS + E.ckFieldS ck tag wt cur1 ≤ ckLoopCostS E c.depth ckRem cur.length ck cur := by
            rw [ckLoopCostS, genLoopCost]; simp only [hnle, ↓reduceIte, hdk]
            cases mergeChainKeyField (c.depth - 2) ck tag wt cur1 <;> simp
          omega
        dsimp only [CMCtx.chain]; rw [protoChainModeOwn_eq]
        iDestruct hch as [%hch104 [hsrk [hsrkp [hmks hckOpt]]]]
        rw [hch_ck]; dsimp only [OptProtoChainKeyOwn]
        iDestruct hckOpt as ⟨%pad4, %hckP, hckKey, hckIdx, hckPad⟩
        obtain ⟨h72_32, hpad4⟩ := hckP
        have hch_pack_ck : ∀ ck',
            (RustVecU8Own E.Block c.chainPtr .full ch.senderRatchetKey ∗
             RustVecU8Own E.Block (c.chainPtr + 24#64) .full ch.senderRatchetKeyPrivate ∗
             ProtoChainModeMksOwn c.mode E.Block (c.chainPtr + 48#64) .full ch.messageKeys ∗
             RustVecU8Own E.Block (c.chainPtr + 72#64) .full ck'.key ∗
             ptsToU32 (c.chainPtr + 96#64) .full ck'.index ∗
             ptsTo (c.chainPtr + 100#64) .full pad4) ⊢
            c.chain { ch with chainKey := some ck' } := fun ck' =>
          pack_chain_mode_with_ck c.mode E.Block c.chainPtr ch ck' pad4 hch104 h72_32 hpad4
        have hch_same : { ch with chainKey := some ck } = ch := by cases ch; simp at hch_ck; subst hch_ck; rfl
        rw [show (c.chainPtr + 72#64) + 24#64 = c.chainPtr + 96#64 by bv_omega,
            show (c.chainPtr + 72#64) + 28#64 = c.chainPtr + 100#64 by bv_omega]
        wp_steps; rw [htag_tr32]
        wp_branch heq1
        · have ht1 : tag = 1 := by
            simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at heq1
            have ht := congrArg BitVec.toNat heq1
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (1#32 : BitVec 32).toNat = 1 from rfl] at ht; exact ht
          subst ht1
          have hpa_i : E.errP ≤ paCur := by omega
          have hsa_i : E.errS ≤ saCur := by omega
          wp_steps
          v2_call_c c.mcs 7 g3 g1
            (uSubInt32MergeSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.errP E.errS E.err72P E.err72S
              wt (c.chainPtr + 96#64) c.bufPtrPtr c.slicePtr c.dataPtr c.dq ck.index c.bs cur1 paCur saCur)
            (E.sub_int32_merge_ok wt (c.chainPtr + 96#64) c.bufPtrPtr c.slicePtr c.dataPtr c.dq ck.index c.bs cur1 paCur saCur)
            stack (dsimp only [uSubInt32MergeSpec]; exact c.stk_int32)
          dsimp only [uSubInt32MergeSpec]
          iSplitL [hckIdx hcur hdata hheap]
          · iSplit; · exact ⟨hwt_tr8, rfl, rfl, by have := hch104; bv_omega, hcur1_le, hcur1_drop, hbs_cap, hbnd, hpa_i, hsa_i⟩
            iFrame
          iIntros %r0 hiPost
          cases hmi : mergeInt32 wt cur1 with
          | some p =>
            rcases p with ⟨v', cur2⟩; dsimp only
            iDestruct hiPost as [%hiP [hckIdx' [hcur2 [hdata hheap]]]]
            obtain ⟨hr0, hcur2_le, hcur2_drop⟩ := hiP; subst hr0
            wp_steps
            wp_branch hz; swap; · exfalso; simp at hz
            wp_steps
            wp_branch hnz; · exfalso; simp at hnz
            iDestruct (hch_pack_ck { ck with index := v' }) with [hsrk hsrkp hmks hckKey hckIdx' hckPad] as hch'
            iApply (hrec { ck with index := v' } cur2 paCur saCur E.errP E.errS 1 wt hdk
              (by unfold mergeChainKeyField; simp [hmi]) rfl rfl hcur2_le hcur2_drop (by omega) (by omega)); iFrame
          | none =>
            dsimp only
            iDestruct hiPost as [hckIdx' [hbp [hsl [hdata [herr hheap]]]]]
            obtain ⟨hres, hpo, hso⟩ := hck_none E.errP E.errS
              (by unfold mergeChainKeyField; simp [hmi]) rfl rfl
            wp_steps
            wp_branch hz
            · have hr0_0 : r0 = 0#64 := by simpa using hz
              iDestruct (prostDecodeErr0Own_peek_nz E.Block r0) with [herr] as [%hr0_nz _]
              exact False.elim (hr0_nz hr0_0)
            · wp_jump
              iDestruct (u152_to_8_144 (c.ab 0)) with [hab0] as [u0 ha8]
              wp_steps; wp_jump
              iDestruct (hch_pack_ck ck) with [hsrk hsrkp hmks hckKey hckIdx' hckPad] as hch'
              rw [hch_same]
              dsimp only [ptsToU64]
              iApply (cm_err_166 c r0 _ _ _ _ ch (paCur - E.err72P) (saCur - E.err72S)
                hres (by omega) (by omega)); iFrame
        · have hne1 : tag ≠ 1 := fun h => by subst h; simp at heq1
          wp_steps; rw [htag_tr32]
          wp_branch hne2
          · have hne2' : tag ≠ 2 := fun h => by subst h; simp at hne2
            have hfp : E.ckFieldP ck tag wt cur1 = E.errP := by
              unfold ProtoMergeEnv.ckFieldP; match tag, hne2' with | 0, _ | 1, _ | _ + 3, _ => rfl
            have hfs : E.ckFieldS ck tag wt cur1 = E.errS := by
              unfold ProtoMergeEnv.ckFieldS; match tag, hne2' with | 0, _ | 1, _ | _ + 3, _ => rfl
            have hpa_sk : E.errP ≤ paCur := by omega
            have hsa_sk : E.errS ≤ saCur := by omega
            have hd2_tr : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 d2)) =
                BitVec.ofNat 32 (c.depth - 2) := by
              rw [← hd2_eq]; clear *- ; bv_solve
            wp_steps
            v2_call_c c.mcs 5 g4 g1
              (uSubSkipFieldSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.errP E.errS E.err72P E.err72S
                wt tag (c.depth - 2) c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs cur1 paCur saCur)
              (E.sub_skip_field_ok wt tag (c.depth - 2) c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs cur1 paCur saCur)
              stack (dsimp only [uSubSkipFieldSpec]; exact c.stk_skip (by omega))
            dsimp only [uSubSkipFieldSpec]
            iSplitL [hcur hdata hheap]
            · iSplit; · exact ⟨hwt_tr8, htag_tr32, rfl, hd2_tr, htag29, by have := c.hd32; omega,
                hcur1_le, hcur1_drop, hbs_cap, hbnd, hpa_sk, hsa_sk⟩
              iFrame
            iIntros %r0 hskPost
            iDestruct (hch_pack_ck ck) with [hsrk hsrkp hmks hckKey hckIdx hckPad] as hch'
            cases hsk : skipUnknownAt (c.depth - 2) tag wt cur1 with
            | some cur2 =>
              dsimp only
              iDestruct hskPost as [%hskP [hcur2 [hdata hheap]]]
              obtain ⟨hr0, hcur2_le, hcur2_drop⟩ := hskP; subst hr0
              wp_jump; wp_steps
              wp_branch hnz; · exfalso; simp at hnz
              iApply (hrec ck cur2 paCur saCur E.errP E.errS tag wt hdk
                (by unfold mergeChainKeyField; simp [hsk]) hfp.symm hfs.symm
                hcur2_le hcur2_drop (by omega) (by omega)); iFrame
            | none =>
              dsimp only
              iDestruct hskPost as [%hr0_nz [hbp [hsl [hdata [herr hheap]]]]]
              obtain ⟨hres, hpo, hso⟩ := hck_none E.errP E.errS
                (by unfold mergeChainKeyField; simp [hsk]) hfp.symm hfs.symm
              rw [hch_same]
              wp_jump; wp_steps
              wp_branch hnz
              · dsimp only [ptsToU64]
                iApply (cm_err_148_of_err0 c r0 ch (paCur - E.err72P) (saCur - E.err72S)
                  hres (by omega) (by omega)); iFrame
              · exfalso; exact hr0_nz (by simpa using hnz)
          · have ht2 : tag = 2 := by
              simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at hne2
              have ht := congrArg BitVec.toNat hne2
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (2#32 : BitVec 32).toNat = 2 from rfl] at ht; exact ht
            subst ht2
            have hpa_b : E.bytesP wt cur1 ≤ paCur := by
              have h1 := hcostP_ge; simp only [ProtoMergeEnv.ckFieldP] at h1; omega
            have hsa_b : E.bytesS wt cur1 ≤ saCur := by
              have h1 := hcostS_ge; simp only [ProtoMergeEnv.ckFieldS] at h1; omega
            wp_steps
            v2_call_c c.mcs 6 g3 g1
              (uSubBytesMergeSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.reallocStackNeed E.freeStackNeed
                E.errPushP E.errPushS E.bytesP E.bytesS wt (c.chainPtr + 72#64)
                c.bufPtrPtr c.slicePtr c.dataPtr c.dq ck.key c.bs cur1 paCur saCur)
              (E.sub_bytes_merge_ok wt (c.chainPtr + 72#64) c.bufPtrPtr c.slicePtr c.dataPtr c.dq ck.key c.bs cur1 paCur saCur)
              stack (dsimp only [uSubBytesMergeSpec]; exact c.stk_bytes)
            dsimp only [uSubBytesMergeSpec]
            iSplitL [hckKey hcur hdata hheap]
            · iSplit; · exact ⟨hwt_tr8, rfl, rfl, hcur1_le, hcur1_drop, hbs_cap, hbnd, hpa_b, hsa_b⟩
              iFrame
            iIntros %r0 hbmPost
            cases hmb : mergeBytes wt cur1 with
            | some p =>
              rcases p with ⟨val, cur2⟩; dsimp only
              iDestruct hbmPost as [%hbmP [hckKey' [hcur2 [hdata hheap]]]]
              obtain ⟨hr0, hcur2_le, hcur2_drop⟩ := hbmP; subst hr0
              wp_steps
              wp_branch hz; swap; · exfalso; simp at hz
              wp_steps
              wp_branch hnz; · exfalso; simp at hnz
              iDestruct (hch_pack_ck { ck with key := val }) with [hsrk hsrkp hmks hckKey' hckIdx hckPad] as hch'
              iApply (hrec { ck with key := val } cur2 _ _ (E.bytesP wt cur1) (E.bytesS wt cur1) 2 wt hdk
                (by unfold mergeChainKeyField; simp [hmb]) rfl rfl hcur2_le hcur2_drop (Nat.le_refl _) (Nat.le_refl _)); iFrame
            | none =>
              dsimp only
              iDestruct hbmPost as [hckKey' [hbp [hsl [hdata [herr hheap]]]]]
              obtain ⟨hres, hpo, hso⟩ := hck_none (E.bytesP wt cur1) (E.bytesS wt cur1)
                (by unfold mergeChainKeyField; simp [hmb]) rfl rfl
              wp_steps
              wp_branch hz
              · have hr0_0 : r0 = 0#64 := by simpa using hz
                iDestruct (prostDecodeErr0Own_peek_nz E.Block r0) with [herr] as [%hr0_nz _]
                exact False.elim (hr0_nz hr0_0)
              · wp_jump
                iDestruct (u152_to_8_144 (c.ab 0)) with [hab0] as [u0 ha8]
                wp_steps; wp_jump
                iDestruct (hch_pack_ck ck) with [hsrk hsrkp hmks hckKey' hckIdx hckPad] as hch'
                rw [hch_same]
                dsimp only [ptsToU64]
                iApply (cm_err_166 c r0 _ _ _ _ ch (paCur - E.bytesP wt cur1 + E.errPushP) (saCur - E.bytesS wt cur1 + E.errPushS)
                  hres (by omega) (by omega)); iFrame

private theorem cm_ck_loop_102
    (outerRem ckRem : Nat) (d1 d2 : BitVec 64) (ch : ProtoChainData)
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hckRem_le : ckRem ≤ c.bs.length) :
    ∀ (fuel : Nat) (ck : ProtoChainKeyData) (cur : List (BitVec 8)) (paCur saCur : Nat),
      cur.length < fuel →
      cur.length ≤ c.bs.length → cur = c.bs.drop (c.bs.length - cur.length) →
      ckLoopCostP E c.depth ckRem cur.length ck cur ≤ paCur →
      ckLoopCostS E c.depth ckRem cur.length ck cur ≤ saCur →
      (decodeSubmessageLoop (mergeChainKeyField (c.depth - 2)) ckRem fuel ck cur = none →
        c.res = none ∧
        c.physOut ≤ paCur - ckLoopCostP E c.depth ckRem cur.length ck cur ∧
        c.slotsOut ≤ saCur - ckLoopCostS E c.depth ckRem cur.length ck cur) →
      (∀ ck' cur',
        decodeSubmessageLoop (mergeChainKeyField (c.depth - 2)) ckRem fuel ck cur = some (ck', cur') →
        cur'.length = ckRem ∧
        ∀ pa' sa',
          paCur - ckLoopCostP E c.depth ckRem cur.length ck cur ≤ pa' →
          saCur - ckLoopCostS E c.depth ckRem cur.length ck cur ≤ sa' →
          (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain { ch with chainKey := some ck' } ∗
            ProstBufCursorOwn c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur'.length)) cur' ∗
            ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa' sa')) ⊢
          c.wp 19 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 outerRem), .i64 c.chainPtr,
                .i64 1#64, .i64 d1, .i64 d2]) →
      (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain { ch with chainKey := some ck } ∗
        c.cur cur ∗
        ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
      c.wp 102 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 ckRem), .i64 (BitVec.ofNat 64 outerRem),
             .i64 c.chainPtr, .i64 d2, .i64 1#64, .i64 d1] := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hlt; omega
  | succ f ih =>
    intro ck cur paCur saCur hlt hcur_le hdrop hpa_in hsa_in herr_out hok_out
    have hbs_lt64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
    have hcur_lt64 : cur.length < 2 ^ 64 := by omega
    have hckRem_lt64 : ckRem < 2 ^ 64 := by omega
    have hloop_eq : decodeSubmessageLoop (mergeChainKeyField (c.depth - 2)) ckRem (f + 1) ck cur =
        decodeSubmessageLoop (mergeChainKeyField (c.depth - 2)) ckRem (cur.length + 1) ck cur :=
      decodeSubmessageLoop_fuel_eq (mergeChainKeyField_some_drop (c.depth - 2)) ckRem ck cur (f + 1) (cur.length + 1) hlt (Nat.lt_succ_self _)
    iStart as [#hctx [hab0 [hch [hcur [hdata hheap]]]]]
    dsimp only [CMCtx.cur, ProstBufCursorOwn, ptsToU64]
    iDestruct hcur as [%hcurP [hbp [hs0 hs1]]]
    obtain ⟨hbp8, hsl16, hcur_bnd⟩ := hcurP
    wp_steps
    wp_branch hls
    · have hle : cur.length ≤ ckRem := by
        have h' : (BitVec.ofNat 64 cur.length).toNat ≤ (BitVec.ofNat 64 ckRem).toNat := by
          simpa [AtomSep.conditionHolds_LS_subPState, BitVec.le_def] using hls
        rwa [ofNat64_toNat hcur_lt64, ofNat64_toNat hckRem_lt64] at h'
      wp_branch hne
      · have hneq : cur.length ≠ ckRem := fun heq => by subst heq; simp at hne
        have hloop_n : decodeSubmessageLoop (mergeChainKeyField (c.depth - 2)) ckRem (f + 1) ck cur = none := by
          simp [decodeSubmessageLoop, hle, hneq]
        have hcp : ckLoopCostP E c.depth ckRem cur.length ck cur = E.errP := by
          simp [ckLoopCostP, genLoopCost, hle, hneq]
        have hcs : ckLoopCostS E c.depth ckRem cur.length ck cur = E.errS := by
          simp [ckLoopCostS, genLoopCost, hle, hneq]
        obtain ⟨hres, hpo, hso⟩ := herr_out hloop_n
        rw [hcp] at hpa_in hpo; rw [hcs] at hsa_in hso
        wp_steps; wp_jump
        iMod (forget_u64_pair c.slicePtr _ _) with [hs0 hs1] as hsl
        iApply (cm_err_146 c 8 _ { ch with chainKey := some ck } paCur saCur hres (by decide)
          (by dsimp only [speTagBaseWord]; decide) (by omega) (by omega)); iFrame
      · have heq : cur.length = ckRem := by
          simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at hne
          have ht := congrArg BitVec.toNat hne
          rwa [ofNat64_toNat hcur_lt64, ofNat64_toNat hckRem_lt64] at ht
        have hloop_s : decodeSubmessageLoop (mergeChainKeyField (c.depth - 2)) ckRem (f + 1) ck cur = some (ck, cur) := by
          simp [decodeSubmessageLoop, heq]
        have hcp : ckLoopCostP E c.depth ckRem cur.length ck cur = 0 := by
          simp [ckLoopCostP, genLoopCost, heq]
        have hcs : ckLoopCostS E c.depth ckRem cur.length ck cur = 0 := by
          simp [ckLoopCostS, genLoopCost, heq]
        obtain ⟨_, hcont⟩ := hok_out ck cur hloop_s
        wp_steps; wp_jump
        iDestruct (pack_cursor_u64 hbp8 hsl16 hcur_bnd) with [hbp hs0 hs1] as hcur
        iApply (hcont paCur saCur (by rw [hcp]; omega) (by rw [hcs]; omega)); iFrame
    · have hnle : ¬ cur.length ≤ ckRem := by
        have h' : (BitVec.ofNat 64 ckRem).toNat < (BitVec.ofNat 64 cur.length).toNat := by
          simpa [AtomSep.conditionHolds_LS_subPState, BitVec.lt_def] using hls
        rw [ofNat64_toNat hcur_lt64, ofNat64_toNat hckRem_lt64] at h'; omega
      rcases cur with _ | ⟨b0, rest⟩
      · simp at hnle
      have hne : b0 :: rest ≠ [] := List.cons_ne_nil _ _
      have hloop_n : decodeKey (b0 :: rest) = none →
          decodeSubmessageLoop (mergeChainKeyField (c.depth - 2)) ckRem (f + 1) ck (b0 :: rest) = none := fun hdk => by
        rw [decodeSubmessageLoop]; simp only [hnle, ↓reduceIte, hdk]
      have hcostP_n : decodeKey (b0 :: rest) = none → ckLoopCostP E c.depth ckRem (b0 :: rest).length ck (b0 :: rest) = E.errP := fun hdk => by
        rw [ckLoopCostP, genLoopCost]; simp only [hnle, ↓reduceIte, hdk]
      have hcostS_n : decodeKey (b0 :: rest) = none → ckLoopCostS E c.depth ckRem (b0 :: rest).length ck (b0 :: rest) = E.errS := fun hdk => by
        rw [ckLoopCostS, genLoopCost]; simp only [hnle, ↓reduceIte, hdk]
      have hpa_ve : E.errP ≤ paCur := by
        have h1 : E.errP ≤ ckLoopCostP E c.depth ckRem (b0 :: rest).length ck (b0 :: rest) := by
          rw [ckLoopCostP, genLoopCost]; simp only [hnle, ↓reduceIte]
          cases decodeKey (b0 :: rest) with
          | none => exact Nat.le_refl _
          | some p => rcases p with ⟨⟨t, w⟩, r⟩; dsimp only; omega
        omega
      have hsa_ve : E.errS ≤ saCur := by
        have h1 : E.errS ≤ ckLoopCostS E c.depth ckRem (b0 :: rest).length ck (b0 :: rest) := by
          rw [ckLoopCostS, genLoopCost]; simp only [hnle, ↓reduceIte]
          cases decodeKey (b0 :: rest) with
          | none => exact Nat.le_refl _
          | some p => rcases p with ⟨⟨t, w⟩, r⟩; dsimp only; omega
        omega
      have hsum := E.err_sum_eq
      have hafter_key : ∀ (key : BitVec 64) (cur1 : List (BitVec 8)),
          decodeVarint (b0 :: rest) = some (key, cur1) →
          cur1.length ≤ c.bs.length → cur1 = c.bs.drop (c.bs.length - cur1.length) →
          (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain { ch with chainKey := some ck } ∗
            c.cur cur1 ∗
            ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
          c.wp 111 [.i64 key, .i64 c.chainPtr, .i64 c.bufPtrPtr, .i64 d2,
                 .i64 (BitVec.ofNat 64 ckRem), .i64 (BitVec.ofNat 64 outerRem), .i64 1#64, .i64 d1] := by
        intro key cur1 hdv hcur1_le hcur1_drop
        exact cm_ck_field_111 c outerRem ckRem key d1 d2 { ch with chainKey := some ck } ck (b0 :: rest) cur1 paCur saCur
          rfl hd2_eq hbs_cap hbnd hcur_le hcur1_le hcur1_drop hdv hpa_in hsa_in hnle
          (fun hn => herr_out (hloop_eq.trans hn))
          (fun ck' cur2 pa' sa' fP fS tag wt hdk hmf hfP hfS hcur2_le hcur2_drop hpa' hsa' => by
            have ⟨k1, hk1_pos, hk1, hd1, _, _⟩ := decodeKey_some_drop hdk
            have ⟨k2, hk2, hd2'⟩ := mergeChainKeyField_some_drop (c.depth - 2) ck tag wt cur1 ck' cur2 hmf
            have hcur2_lt : cur2.length < (b0 :: rest).length := by rw [hd2', List.length_drop, hd1, List.length_drop]; omega
            have hcp_step : ckLoopCostP E c.depth ckRem (b0 :: rest).length ck (b0 :: rest) =
                E.errP + fP + ckLoopCostP E c.depth ckRem cur2.length ck' cur2 := by
              have h1 : ckLoopCostP E c.depth ckRem (b0 :: rest).length ck (b0 :: rest) =
                  E.errP + fP + genLoopCost (mergeChainKeyField (c.depth - 2)) E.ckFieldP E.errP ckRem (b0 :: rest).length ck' cur2 := by
                rw [ckLoopCostP, genLoopCost]; simp only [hnle, ↓reduceIte, hdk, hmf, hfP]
              rw [h1]; congr 1
              exact genLoopCost_fuel_eq (mergeChainKeyField_some_drop (c.depth - 2)) _ _ _ _ _ _ _ (by omega) (by omega)
            have hcs_step : ckLoopCostS E c.depth ckRem (b0 :: rest).length ck (b0 :: rest) =
                E.errS + fS + ckLoopCostS E c.depth ckRem cur2.length ck' cur2 := by
              have h1 : ckLoopCostS E c.depth ckRem (b0 :: rest).length ck (b0 :: rest) =
                  E.errS + fS + genLoopCost (mergeChainKeyField (c.depth - 2)) E.ckFieldS E.errS ckRem (b0 :: rest).length ck' cur2 := by
                rw [ckLoopCostS, genLoopCost]; simp only [hnle, ↓reduceIte, hdk, hmf, hfS]
              rw [h1]; congr 1
              exact genLoopCost_fuel_eq (mergeChainKeyField_some_drop (c.depth - 2)) _ _ _ _ _ _ _ (by omega) (by omega)
            exact ih ck' cur2 pa' sa' (by omega) hcur2_le hcur2_drop (by rw [hcp_step] at hpa_in; omega)
              (by rw [hcs_step] at hsa_in; omega)
              (fun hn2 => by
                have hln : decodeSubmessageLoop (mergeChainKeyField (c.depth - 2)) ckRem (f + 1) ck (b0 :: rest) = none := by
                  rw [decodeSubmessageLoop]; simp only [hnle, ↓reduceIte, hdk, hmf, hn2]
                obtain ⟨hr, hp, hs⟩ := herr_out hln
                rw [hcp_step] at hp; rw [hcs_step] at hs; exact ⟨hr, by omega, by omega⟩)
              (fun ck2 cur3 hs2 => by
                have hls2 : decodeSubmessageLoop (mergeChainKeyField (c.depth - 2)) ckRem (f + 1) ck (b0 :: rest) = some (ck2, cur3) := by
                  rw [decodeSubmessageLoop]; simp only [hnle, ↓reduceIte, hdk, hmf, hs2]
                obtain ⟨hl3, hcont⟩ := hok_out ck2 cur3 hls2
                exact ⟨hl3, fun pa3 sa3 hpa3 hsa3 =>
                  hcont pa3 sa3 (by rw [hcp_step]; omega) (by rw [hcs_step]; omega)⟩))
      simp only [List.length_cons] at hcur_lt64 hcur_bnd ⊢
      have hslice_sub : (11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast hne).getLsbD 7 = false) →
          (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain { ch with chainKey := some ck } ∗
            ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗
            ptsTo c.slicePtr .full (leBytes64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1)))) ∗
            ptsTo (c.slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (rest.length + 1))) ∗
            ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
          c.wp 107 [.i64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))), .i64 (BitVec.ofNat 64 (rest.length + 1)),
                 .i64 c.slicePtr, .i64 c.chainPtr, .i64 c.bufPtrPtr, .i64 d2,
                 .i64 (BitVec.ofNat 64 ckRem), .i64 (BitVec.ofNat 64 outerRem), .i64 1#64, .i64 d1] := by
        intro hsafe
        iStart as [#hctx [hab0 [hch [hbp [hs0 [hs1 [hdata hheap]]]]]]]
        cm_varint_slice_152 hafter_key (
          have hdk := decodeKey_none_of_varint_none hdv
          obtain ⟨hres, hpo, hso⟩ := herr_out (hloop_n hdk)
          rw [hcostP_n hdk] at hpa_in hpo; rw [hcostS_n hdk] at hsa_in hso
          iApply (cm_err_148_of_err0 c boxPtr { ch with chainKey := some ck } (paCur - E.err72P) (saCur - E.err72S)
            hres (by omega) (by omega)); iFrame)
      cm_varint_3path hafter_key (
        wp_jump
        have hdk := decodeKey_none_of_varint_none hdv
        obtain ⟨hres, hpo, hso⟩ := herr_out (hloop_n hdk)
        rw [hcostP_n hdk] at hpa_in hpo; rw [hcostS_n hdk] at hsa_in hso
        iMod (forget_sliceRef _ _ _) with [hslRef] as hsl
        dsimp only [ptsToU64]
        iApply (cm_err_148_of_err0 c r1 { ch with chainKey := some ck } (paCur - E.err72P) (saCur - E.err72S)
          hres (by omega) (by omega)); iFrame)

private theorem cm_tag3_49
    (targetRem : Nat) (wt : WireType) (d1 d2 : BitVec 64)
    (ch : ProtoChainData) (cur : List (BitVec 8)) (paCur saCur : Nat)
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hcur_le : cur.length ≤ c.bs.length) (hdrop : cur = c.bs.drop (c.bs.length - cur.length))
    (hpa_in : E.chainFieldP c.mode c.depth ch 3 wt cur ≤ paCur)
    (hsa_in : E.chainFieldS c.mode c.depth ch 3 wt cur ≤ saCur)
    (herr_out : mergeChainField c.depth ch 3 wt cur = none →
      c.res = none ∧ c.physOut ≤ paCur - E.chainFieldP c.mode c.depth ch 3 wt cur ∧
      c.slotsOut ≤ saCur - E.chainFieldS c.mode c.depth ch 3 wt cur)
    (hok_out : ∀ ch' cur', mergeChainField c.depth ch 3 wt cur = some (ch', cur') →
      cur'.length ≤ c.bs.length → cur' = c.bs.drop (c.bs.length - cur'.length) →
      ∀ pa' sa', paCur - E.chainFieldP c.mode c.depth ch 3 wt cur ≤ pa' →
        saCur - E.chainFieldS c.mode c.depth ch 3 wt cur ≤ sa' →
        (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain ch' ∗
          ProstBufCursorOwn c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur'.length)) cur' ∗
          ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa' sa')) ⊢
        c.wp 19 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem), .i64 c.chainPtr,
              .i64 1#64, .i64 d1, .i64 d2]) :
    (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗
      c.chain { ch with chainKey := some (ch.chainKey.getD emptyChainKey) } ∗
      c.cur cur ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
    c.wp 49 [.i64 (BitVec.ofNat 64 wt.toNat), .i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem),
          .i64 c.chainPtr, .i64 d2, .i64 1#64, .i64 d1] := by
  have hbs_lt64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have hcur_lt64 : cur.length < 2 ^ 64 := by omega
  have hsum := E.err_sum_eq
  let ck0 : ProtoChainKeyData := ch.chainKey.getD emptyChainKey
  have hpa_ve : E.errP ≤ paCur := by simp only [ProtoMergeEnv.chainFieldP, genDelimitedCost] at hpa_in; omega
  have hsa_ve : E.errS ≤ saCur := by simp only [ProtoMergeEnv.chainFieldS, genDelimitedCost] at hsa_in; omega
  change (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain { ch with chainKey := some ck0 } ∗
      c.cur cur ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢ _
  · iStart as [#hctx [hab0 [hch [hcur [hdata hheap]]]]]
    wp_steps
    wp_branch hne2
    · have hwt_ne : wt ≠ .lengthDelimited := fun h => by subst h; simp [AtomSep.conditionHolds_NE_subPState, WireType.toNat] at hne2
      have hmf_n : mergeChainField c.depth ch 3 wt cur = none := by
        unfold mergeChainField mergeLengthDelimited; cases wt <;> simp at hwt_ne ⊢
      have hfp : E.chainFieldP c.mode c.depth ch 3 wt cur = E.errP := by
        unfold ProtoMergeEnv.chainFieldP genDelimitedCost; cases wt <;> simp at hwt_ne ⊢
      have hfs : E.chainFieldS c.mode c.depth ch 3 wt cur = E.errS := by
        unfold ProtoMergeEnv.chainFieldS genDelimitedCost; cases wt <;> simp at hwt_ne ⊢
      obtain ⟨hres, hpo, hso⟩ := herr_out hmf_n
      rw [hfp] at hpa_in hpo; rw [hfs] at hsa_in hso
      dsimp only [CMCtx.cur, ProstBufCursorOwn, ptsToU64]
      iDestruct hcur as [%_hp [hbp [hs0 hs1]]]
      iMod (forget_u64_pair c.slicePtr _ _) with [hs0 hs1] as hsl
      iDestruct (u152_to_8_1_1_38_104 (c.ab 0)) with [hab0] as [u0 [u8 [u9 [u10 ha48]]]]
      iMaterialize u10 as ⟨%pad38, %hpad38, hpadMem⟩
      wp_steps; wp_jump; wp_steps; wp_jump
      let w : BitVec 64 := 4#64 &&& 281474976710655#64 ||| 9223372036854775808#64 ||| 2#64
      let kb : List (BitVec 8) := leBytes64 w ++ (BitVec.truncate 8 (BitVec.ofNat 64 wt.toNat) :: BitVec.truncate 8 2#32 :: pad38)
      iDestruct (Entails.of_eq (ptsTo_join_wt_pad38 (c.ab 0) w (BitVec.truncate 8 (BitVec.ofNat 64 wt.toNat)) (BitVec.truncate 8 2#32) pad38 hpad38))
        with [u0 u8 u9 hpadMem] as hkbMem
      have hkw : ProstKindNonOwning kb :=
        prostKindNonOwning_of_word (k := 6) _ (by simp [hpad38]) (by decide) (by dsimp only [w, speTagBaseWord]; decide)
      iApply (cm_err_147 c { ch with chainKey := some ck0 } kb paCur saCur hres
        (by simp [kb, leBytes64, hpad38]) hkw (by omega) (by omega)); iFrame
    · have hwt2 : wt = .lengthDelimited := by
        simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at hne2
        cases wt <;> first | rfl | simp [WireType.toNat] at hne2
      subst hwt2
      dsimp only [CMCtx.cur, ProstBufCursorOwn, ptsToU64]
      iDestruct hcur as [%hcurP [hbp [hs0 hs1]]]
      obtain ⟨hbp8, hsl16, hcur_bnd⟩ := hcurP
      wp_steps
      wp_branch hlen0
      · have hcur0 : cur = [] := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff hcur_lt64).mp hlen0)
        subst hcur0
        have hmf_n : mergeChainField c.depth ch 3 .lengthDelimited [] = none := rfl
        have hfp : E.chainFieldP c.mode c.depth ch 3 .lengthDelimited [] = E.errP := rfl
        have hfs : E.chainFieldS c.mode c.depth ch 3 .lengthDelimited [] = E.errS := rfl
        obtain ⟨hres, hpo, hso⟩ := herr_out hmf_n
        rw [hfp] at hpa_in hpo; rw [hfs] at hsa_in hso
        wp_steps; wp_jump
        iMod (forget_u64_pair c.slicePtr _ _) with [hs0 hs1] as hsl
        iApply (cm_err_146 c 1 _ { ch with chainKey := some ck0 } paCur saCur hres (by decide)
          (by dsimp only [speTagBaseWord]; decide) (by omega) (by omega)); iFrame
      · rcases cur with _ | ⟨b0, rest⟩; · simp at hlen0
        simp only [List.length_cons] at hcur_lt64 hcur_bnd ⊢
        have hne : b0 :: rest ≠ [] := List.cons_ne_nil _ _
        have hafter_sublen : ∀ (subLen : BitVec 64) (cur1 : List (BitVec 8)),
            decodeVarint (b0 :: rest) = some (subLen, cur1) → cur1.length ≤ c.bs.length →
            cur1 = c.bs.drop (c.bs.length - cur1.length) →
            (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain { ch with chainKey := some ck0 } ∗
              c.cur cur1 ∗
              ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
            c.wp 98 [.i64 c.bufPtrPtr, .i64 subLen, .i64 (BitVec.ofNat 64 targetRem), .i64 c.chainPtr,
                  .i64 d2, .i64 1#64, .i64 d1] := by
          intro subLen cur1 hdv hcur1_le hcur1_drop
          have hcur1_lt64 : cur1.length < 2 ^ 64 := by omega
          iStart as [#hctx [hab0 [hch [hcur [hdata hheap]]]]]
          dsimp only [CMCtx.cur, ProstBufCursorOwn, ptsToU64]
          iDestruct hcur as [%hcurP' [hbp [hs0 hs1]]]
          obtain ⟨hbp8', hsl16', hcur1_bnd⟩ := hcurP'
          wp_steps
          wp_branch hcs
          · have hge : subLen.toNat ≤ cur1.length := by
              have h' : subLen.toNat ≤ (BitVec.ofNat 64 cur1.length).toNat := by
                simpa [AtomSep.conditionHolds_CS_subPState, BitVec.le_def] using hcs
              rwa [ofNat64_toNat hcur1_lt64] at h'
            have hsub_eq : BitVec.ofNat 64 cur1.length - subLen = BitVec.ofNat 64 (cur1.length - subLen.toNat) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [ofNat64_toNat hcur1_lt64]; exact hge)),
                  ofNat64_toNat hcur1_lt64, ofNat64_toNat (by omega)]
            rw [hsub_eq]
            have hfp : E.chainFieldP c.mode c.depth ch 3 .lengthDelimited (b0 :: rest) =
                E.errP + ckLoopCostP E c.depth (cur1.length - subLen.toNat) cur1.length ck0 cur1 := by
              unfold ProtoMergeEnv.chainFieldP genDelimitedCost ckLoopCostP; simp [hdv, Nat.not_lt.mpr hge, ck0]
            have hfs : E.chainFieldS c.mode c.depth ch 3 .lengthDelimited (b0 :: rest) =
                E.errS + ckLoopCostS E c.depth (cur1.length - subLen.toNat) cur1.length ck0 cur1 := by
              unfold ProtoMergeEnv.chainFieldS genDelimitedCost ckLoopCostS; simp [hdv, Nat.not_lt.mpr hge, ck0]
            iDestruct (pack_cursor_u64 hbp8' hsl16' hcur1_bnd) with [hbp hs0 hs1] as hcur1
            iApply (cm_ck_loop_102 c targetRem (cur1.length - subLen.toNat) d1 d2 ch hd2_eq hbs_cap hbnd (by omega)
              (cur1.length + 1) ck0 cur1 paCur saCur (by omega) hcur1_le hcur1_drop
              (by rw [hfp] at hpa_in; omega) (by rw [hfs] at hsa_in; omega)
              (fun hn => by
                have hmf_n : mergeChainField c.depth ch 3 .lengthDelimited (b0 :: rest) = none := by
                  unfold mergeChainField mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hn, ck0]
                obtain ⟨hres, hpo, hso⟩ := herr_out hmf_n
                rw [hfp] at hpo; rw [hfs] at hso; exact ⟨hres, by omega, by omega⟩)
              (fun ck' cur' hs => by
                have hmf_s : mergeChainField c.depth ch 3 .lengthDelimited (b0 :: rest) =
                    some ({ ch with chainKey := some ck' }, cur') := by
                  unfold mergeChainField mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hs, ck0]
                have hml : mergeLengthDelimited (mergeChainKeyField (c.depth - 2)) .lengthDelimited ck0 (b0 :: rest) = some (ck', cur') := by
                  unfold mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hs]
                have ⟨k, _, hk, hdrop'⟩ := mergeLengthDelimited_some_drop (mergeChainKeyField_some_drop (c.depth - 2)) hml
                have hdrop'' : cur' = (b0 :: rest).drop ((b0 :: rest).length - cur'.length) := by
                  rw [hdrop', List.length_drop, show (b0 :: rest).length - ((b0 :: rest).length - k) = k by omega]
                obtain ⟨hcur'_le, hcur'_drop⟩ := drop_chain hcur_le hdrop (by rw [hdrop', List.length_drop]; omega) hdrop''
                refine ⟨decodeSubmessageLoop_len_eq _ _ _ _ _ _ _ hs, fun pa' sa' hpa' hsa' => ?_⟩
                rw [hfp] at hok_out; rw [hfs] at hok_out
                exact hok_out { ch with chainKey := some ck' } cur' hmf_s hcur'_le hcur'_drop pa' sa' (by omega) (by omega)))
            iFrame
          · have hlt : cur1.length < subLen.toNat := by
              have h' : (BitVec.ofNat 64 cur1.length).toNat < subLen.toNat := by
                simpa [AtomSep.conditionHolds_CS_subPState, BitVec.lt_def] using hcs
              rwa [ofNat64_toNat hcur1_lt64] at h'
            have hmf_n : mergeChainField c.depth ch 3 .lengthDelimited (b0 :: rest) = none := by
              unfold mergeChainField mergeLengthDelimited; simp [hdv, hlt]
            have hfp : E.chainFieldP c.mode c.depth ch 3 .lengthDelimited (b0 :: rest) = E.errP := by
              unfold ProtoMergeEnv.chainFieldP genDelimitedCost; simp [hdv, hlt]
            have hfs : E.chainFieldS c.mode c.depth ch 3 .lengthDelimited (b0 :: rest) = E.errS := by
              unfold ProtoMergeEnv.chainFieldS genDelimitedCost; simp [hdv, hlt]
            obtain ⟨hres, hpo, hso⟩ := herr_out hmf_n
            rw [hfp] at hpa_in hpo; rw [hfs] at hsa_in hso
            wp_jump; wp_steps; wp_jump
            iMod (forget_u64_pair c.slicePtr _ _) with [hs0 hs1] as hsl
            iApply (cm_err_146 c 7 _ { ch with chainKey := some ck0 } paCur saCur hres (by decide)
              (by dsimp only [speTagBaseWord]; decide) (by omega) (by omega)); iFrame
        have hslice_sub : (11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast hne).getLsbD 7 = false) →
            (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain { ch with chainKey := some ck0 } ∗
              ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗
              ptsTo c.slicePtr .full (leBytes64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1)))) ∗
              ptsTo (c.slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (rest.length + 1))) ∗
              ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
            c.wp 94 [.i64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))), .i64 (BitVec.ofNat 64 (rest.length + 1)),
                  .i64 c.slicePtr, .i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem), .i64 c.chainPtr,
                  .i64 d2, .i64 1#64, .i64 d1] := by
          intro hsafe
          iStart as [#hctx [hab0 [hch [hbp [hs0 [hs1 [hdata hheap]]]]]]]
          cm_varint_slice_152 hafter_sublen (
            have hmf_n : mergeChainField c.depth ch 3 .lengthDelimited (b0 :: rest) = none := by
              unfold mergeChainField mergeLengthDelimited; simp [hdv]
            have hfp : E.chainFieldP c.mode c.depth ch 3 .lengthDelimited (b0 :: rest) = E.errP := by
              unfold ProtoMergeEnv.chainFieldP genDelimitedCost; simp [hdv]
            have hfs : E.chainFieldS c.mode c.depth ch 3 .lengthDelimited (b0 :: rest) = E.errS := by
              unfold ProtoMergeEnv.chainFieldS genDelimitedCost; simp [hdv]
            obtain ⟨hres, hpo, hso⟩ := herr_out hmf_n
            rw [hfp] at hpa_in hpo; rw [hfs] at hsa_in hso
            iApply (cm_err_148_of_err0 c boxPtr { ch with chainKey := some ck0 } (paCur - E.err72P) (saCur - E.err72S)
              hres (by omega) (by omega)); iFrame)
        cm_varint_3path hafter_sublen (
          wp_steps
          wp_branch hz; · exfalso; exact hr1_nz (beq_iff_eq.mp hz)
          wp_jump
          have hmf_n : mergeChainField c.depth ch 3 .lengthDelimited (b0 :: rest) = none := by
            unfold mergeChainField mergeLengthDelimited; simp [hdv]
          have hfp : E.chainFieldP c.mode c.depth ch 3 .lengthDelimited (b0 :: rest) = E.errP := by
            unfold ProtoMergeEnv.chainFieldP genDelimitedCost; simp [hdv]
          have hfs : E.chainFieldS c.mode c.depth ch 3 .lengthDelimited (b0 :: rest) = E.errS := by
            unfold ProtoMergeEnv.chainFieldS genDelimitedCost; simp [hdv]
          obtain ⟨hres, hpo, hso⟩ := herr_out hmf_n
          rw [hfp] at hpa_in hpo; rw [hfs] at hsa_in hso
          iMod (forget_sliceRef _ _ _) with [hslRef] as hsl
          dsimp only [ptsToU64]
          iApply (cm_err_148_of_err0 c r1 { ch with chainKey := some ck0 } (paCur - E.err72P) (saCur - E.err72S)
            hres (by omega) (by omega)); iFrame)

private theorem cm_tag3_47
    (targetRem : Nat) (wt : WireType) (d1 d2 : BitVec 64)
    (ch : ProtoChainData) (cur : List (BitVec 8)) (paCur saCur : Nat)
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hcur_le : cur.length ≤ c.bs.length) (hdrop : cur = c.bs.drop (c.bs.length - cur.length))
    (hpa_in : E.chainFieldP c.mode c.depth ch 3 wt cur ≤ paCur)
    (hsa_in : E.chainFieldS c.mode c.depth ch 3 wt cur ≤ saCur)
    (herr_out : mergeChainField c.depth ch 3 wt cur = none →
      c.res = none ∧ c.physOut ≤ paCur - E.chainFieldP c.mode c.depth ch 3 wt cur ∧
      c.slotsOut ≤ saCur - E.chainFieldS c.mode c.depth ch 3 wt cur)
    (hok_out : ∀ ch' cur', mergeChainField c.depth ch 3 wt cur = some (ch', cur') →
      cur'.length ≤ c.bs.length → cur' = c.bs.drop (c.bs.length - cur'.length) →
      ∀ pa' sa', paCur - E.chainFieldP c.mode c.depth ch 3 wt cur ≤ pa' →
        saCur - E.chainFieldS c.mode c.depth ch 3 wt cur ≤ sa' →
        (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain ch' ∗
          ProstBufCursorOwn c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur'.length)) cur' ∗
          ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa' sa')) ⊢
        c.wp 19 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem), .i64 c.chainPtr,
              .i64 1#64, .i64 d1, .i64 d2]) :
    (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain ch ∗
      c.cur cur ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
    c.wp 47 [.i64 c.chainPtr, .i64 (BitVec.ofNat 64 wt.toNat), .i64 1#64, .i64 c.bufPtrPtr,
          .i64 (BitVec.ofNat 64 targetRem), .i64 d2, .i64 d1] := by
  have hb49 := cm_tag3_49 c targetRem wt d1 d2 ch cur paCur saCur hd2_eq hbs_cap hbnd hcur_le hdrop
    hpa_in hsa_in herr_out hok_out
  iStart as [#hctx [hab0 [hch [hcur [hdata hheap]]]]]
  dsimp only [CMCtx.chain]; rw [protoChainModeOwn_eq]
  iDestruct hch as [%hch104 [hsrk [hsrkp [hmks hckOpt]]]]
  cases hck_case : ch.chainKey with
  | some ck =>
    dsimp only [OptProtoChainKeyOwn]
    iDestruct hckOpt as ⟨%pad4, %hckP, hckKey, hidx, hpad⟩
    obtain ⟨h72_32, hpad4⟩ := hckP
    iDestruct (unpack_vec_u8 E.Block (c.chainPtr + 72#64) ck.key) with [hckKey] as ⟨%vCap, %vPtr, %hvP, hv0, hv1, hv2, hvRest⟩
    obtain ⟨hv24, hvLe, hv63, hvNz, hvBd⟩ := hvP
    wp_steps
    wp_branch hne_m1
    · iApply (hb49)
      iSplitL []; · iExact #hctx
      iSplitL [hab0]; · iExact hab0
      iSplitR [hcur hdata hheap]
      · rw [hck_case]; dsimp only [Option.getD]
        iApply (pack_chain_mode_with_ck c.mode E.Block c.chainPtr ch ck pad4 hch104 h72_32 hpad4)
        iSplitL [hsrk]; · iExact hsrk
        iSplitL [hsrkp]; · iExact hsrkp
        iSplitL [hmks]; · iExact hmks
        iSplitR [hidx hpad]
        · dsimp only [RustVecU8Own, ptsToU64]
          iExists vCap, vPtr; iSplit; · exact ⟨hv24, hvLe, hv63, hvNz, hvBd⟩
          rw [show c.chainPtr + BitVec.ofNat 64 (72 + 8) = (c.chainPtr + 72#64) + 8#64 by bv_omega,
              show c.chainPtr + BitVec.ofNat 64 (72 + 16) = (c.chainPtr + 72#64) + 16#64 by bv_omega]
          iFrame
        · rw [show c.chainPtr + BitVec.ofNat 64 (72 + 24) = (c.chainPtr + 72#64) + 24#64 by bv_omega,
              show c.chainPtr + BitVec.ofNat 64 (72 + 28) = (c.chainPtr + 72#64) + 28#64 by bv_omega]
          iFrame
      · iFrame
    · exfalso
      have h1 : BitVec.ofNat 64 vCap + 1#64 = 0#64 := by
        simpa [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] using hne_m1
      have ht := congrArg BitVec.toNat h1
      have h64 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
      rw [BitVec.toNat_add, ofNat64_toNat (by omega), show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at ht; omega
  | none =>
    dsimp only [OptProtoChainKeyOwn, ptsToU64]
    iDestruct hckOpt as ⟨%tail24, %htP, htag, htail⟩
    obtain ⟨h72_32, htail24⟩ := htP
    wp_steps
    wp_branch hne_m1; · exfalso; simp [vecNoneNicheWord] at hne_m1
    iMod (forget_u64 _ _) with [htag] as u72
    iMod (forget_ptsTo htail24) with [htail] as u80
    iDestruct (show (ptsToUninit (c.chainPtr + 72#64) 8 ∗ ptsToUninit (c.chainPtr + BitVec.ofNat 64 (72 + 8)) 24) ⊢
        ptsToUninit (c.chainPtr + 72#64) 16 ∗
        ptsToUninit (c.chainPtr + 88#64) 8 ∗ ptsToUninit (c.chainPtr + 96#64) 4 ∗ ptsToUninit (c.chainPtr + 100#64) 4 by
      rw [show (72 + 8 : Nat) = 80 from rfl]
      exact Entails.of_eq (by
        rw [show (ptsToUninit (c.chainPtr + 72#64) 8 ∗ ptsToUninit (c.chainPtr + 80#64) 24) =
              ptsToUninit (c.chainPtr + 72#64) 32 by close_uninit_split]
        symm; close_uninit_split)) with [u72 u80] as [u72_16 [u88 [u96 u100]]]
    iMaterialize u100 as ⟨%pad4, %hpad4, hpadMem⟩
    iDestruct (Entails.rfl) with [hab0 hsrk hsrkp hmks hcur hdata hheap hpadMem] as hfr
    wp_steps; wp_jump
    rw [show BitVec.ofNat 64 (72 + 8) = 80#64 from rfl]
    iDestruct hfr as [hab0 [hsrk [hsrkp [hmks [hcur [hdata [hheap hpadMem]]]]]]]
    have hhv0 := pack_empty_vec_u8 E.Block (c.chainPtr + 72#64) (by omega)
    simp only [ptsToU64, BitVec.add_assoc, BitVec.reduceAdd] at hhv0
    iApply (hb49)
    iSplitL []; · iExact #hctx
    iSplitL [hab0]; · iExact hab0
    iSplitR [hcur hdata hheap]
    · rw [hck_case]; dsimp only [Option.getD]
      iApply (pack_chain_mode_with_ck c.mode E.Block c.chainPtr ch emptyChainKey pad4 hch104 h72_32 hpad4)
      iSplitL [hsrk]; · iExact hsrk
      iSplitL [hsrkp]; · iExact hsrkp
      iSplitL [hmks]; · iExact hmks
      iSplitR [u96 hpadMem]
      · iApply (hhv0); iFrame
      · dsimp only [ptsToU32]; iFrame
    · iFrame


/-! ## 6. Outer `Chain` Field Dispatch (`b28`), Loop (`b19`), Entry (`b0`), & Public Exports -/

private theorem cm_outer_field_32
    (targetRem : Nat) (key d1 d2 : BitVec 64) (tag : Nat) (wt : WireType)
    (ch : ProtoChainData) (cur cur1 : List (BitVec 8)) (paCur saCur : Nat)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hcur1_le : cur1.length ≤ c.bs.length)
    (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hcur1_lt : cur1.length < cur.length)
    (hmks_cap : ch.messageKeys.length + cur.length ≤ E.lenCap)
    (htag_pos : 1 ≤ tag) (hle2 : tag ≤ 2) (htag29 : tag < 2 ^ 29)
    (hdk : decodeKey cur = some ((tag, wt), cur1))
    (hwt_tr8 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (key &&& 7#64))) = BitVec.ofNat 8 wt.toNat)
    (htag_tr32 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 key >>> 3)) = BitVec.ofNat 32 tag)
    (hcostP_ge : E.errP + E.chainFieldP c.mode c.depth ch tag wt cur1 ≤ paCur)
    (hcostS_ge : E.errS + E.chainFieldS c.mode c.depth ch tag wt cur1 ≤ saCur)
    (hcf_none : ∀ (fP fS : Nat), mergeChainField c.depth ch tag wt cur1 = none →
      fP = E.chainFieldP c.mode c.depth ch tag wt cur1 → fS = E.chainFieldS c.mode c.depth ch tag wt cur1 →
      c.res = none ∧ c.physOut ≤ paCur - (E.errP + fP) ∧ c.slotsOut ≤ saCur - (E.errS + fS))
    (hrec : ∀ (ch' : ProtoChainData) (cur2 : List (BitVec 8)) (pa2 sa2 fP fS tag' : Nat) (wt' : WireType),
      decodeKey cur = some ((tag', wt'), cur1) → mergeChainField c.depth ch tag' wt' cur1 = some (ch', cur2) →
      fP = E.chainFieldP c.mode c.depth ch tag' wt' cur1 → fS = E.chainFieldS c.mode c.depth ch tag' wt' cur1 →
      cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
      ch'.messageKeys.length + cur2.length ≤ E.lenCap → paCur - fP ≤ pa2 → saCur - fS ≤ sa2 →
      (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain ch' ∗
        c.cur cur2 ∗
        ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa2 sa2)) ⊢
      c.wp 19 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem), .i64 c.chainPtr,
            .i64 1#64, .i64 d1, .i64 d2]) :
    (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain ch ∗
      c.cur cur1 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
    c.wp 32 [.i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 key >>> 3)), .i64 (key &&& 7#64),
          .i64 c.chainPtr, .i64 c.bufPtrPtr, .i64 d1, .i64 (BitVec.ofNat 64 targetRem),
          .i64 1#64, .i64 d2] := by
  have hsum := E.err_sum_eq
  iStart as [#hctx [hab0 [hch [hcur [hdata hheap]]]]]
  wp_steps; rw [htag_tr32]
  wp_branch heq1
  · have ht1 : tag = 1 := by
      simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at heq1
      have ht := congrArg BitVec.toNat heq1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (1#32 : BitVec 32).toNat = 1 from rfl] at ht; exact ht
    subst ht1
    have hpa_b : E.bytesP wt cur1 ≤ paCur := by
      have h1 := hcostP_ge; simp only [ProtoMergeEnv.chainFieldP] at h1; omega
    have hsa_b : E.bytesS wt cur1 ≤ saCur := by
      have h1 := hcostS_ge; simp only [ProtoMergeEnv.chainFieldS] at h1; omega
    dsimp only [CMCtx.chain]; rw [protoChainModeOwn_eq]; iDestruct hch as [%hch104 [hsrk [hsrkp [hmks hckOpt]]]]
    wp_steps
    v2_call_c c.mcs 6 g3 g1
      (uSubBytesMergeSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.reallocStackNeed E.freeStackNeed
        E.errPushP E.errPushS E.bytesP E.bytesS wt c.chainPtr
        c.bufPtrPtr c.slicePtr c.dataPtr c.dq ch.senderRatchetKey c.bs cur1 paCur saCur)
      (E.sub_bytes_merge_ok wt c.chainPtr c.bufPtrPtr c.slicePtr c.dataPtr c.dq ch.senderRatchetKey c.bs cur1 paCur saCur)
      stack (dsimp only [uSubBytesMergeSpec]; exact c.stk_bytes)
    dsimp only [uSubBytesMergeSpec]
    iSplitL [hsrk hcur hdata hheap]
    · iSplit; · exact ⟨hwt_tr8, rfl, rfl, hcur1_le, hcur1_drop, hbs_cap, hbnd, hpa_b, hsa_b⟩
      iFrame
    iIntros %r0 hbmPost
    cases hmb : mergeBytes wt cur1 with
    | some p =>
      rcases p with ⟨val, cur2⟩; dsimp only
      iDestruct hbmPost as [%hbmP [hsrk' [hcur2 [hdata hheap]]]]
      obtain ⟨hr0, hcur2_le, hcur2_drop⟩ := hbmP; subst hr0
      have ⟨_, _, _, hdrop2⟩ := mergeBytes_some_drop hmb
      wp_steps; wp_branch hnz; · exfalso; simp at hnz
      wp_steps; wp_branch hz; swap; · exfalso; simp at hz
      iDestruct (pack_chain_mode_fields c.mode E.Block c.chainPtr { ch with senderRatchetKey := val } hch104)
        with [hsrk' hsrkp hmks hckOpt] as hch'
      iApply (hrec { ch with senderRatchetKey := val } cur2 _ _ (E.bytesP wt cur1) (E.bytesS wt cur1) 1 wt hdk
        (by unfold mergeChainField; simp [hmb]) rfl rfl hcur2_le hcur2_drop
        (by simp [hdrop2, List.length_drop]; omega) (Nat.le_refl _) (Nat.le_refl _)); iFrame
    | none =>
      dsimp only
      iDestruct hbmPost as [hsrk' [hbp [hsl [hdata [herr hheap]]]]]
      obtain ⟨hres, hpo, hso⟩ := hcf_none (E.bytesP wt cur1) (E.bytesS wt cur1)
        (by unfold mergeChainField; simp [hmb]) rfl rfl
      wp_steps
      wp_branch hnz
      · iDestruct (u152_to_8_144 (c.ab 0)) with [hab0] as [u0 ha8]
        wp_steps; wp_jump
        iDestruct (pack_chain_mode_fields c.mode E.Block c.chainPtr ch hch104) with [hsrk' hsrkp hmks hckOpt] as hch'
        dsimp only [ptsToU64]
        iApply (cm_err_160_of_err0 c r0 _ _ _ _ ch (paCur - E.bytesP wt cur1 + E.errPushP)
          (saCur - E.bytesS wt cur1 + E.errPushS) hres (by omega) (by omega)); iFrame
      · have hr0_0 : r0 = 0#64 := by simpa using hnz
        iDestruct (prostDecodeErr0Own_peek_nz E.Block r0) with [herr] as [%hr0_nz _]
        exact False.elim (hr0_nz hr0_0)
  · have hne1 : tag ≠ 1 := fun h => by subst h; simp at heq1
    wp_steps; rw [htag_tr32]
    wp_branch hne2
    · exfalso; have hne2' : tag ≠ 2 := fun h => by subst h; simp at hne2
      omega
    · have ht2 : tag = 2 := by
        simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at hne2
        have ht := congrArg BitVec.toNat hne2
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (2#32 : BitVec 32).toNat = 2 from rfl] at ht; exact ht
      subst ht2
      have hpa_b : E.bytesP wt cur1 ≤ paCur := by
        have h1 := hcostP_ge; simp only [ProtoMergeEnv.chainFieldP] at h1; omega
      have hsa_b : E.bytesS wt cur1 ≤ saCur := by
        have h1 := hcostS_ge; simp only [ProtoMergeEnv.chainFieldS] at h1; omega
      dsimp only [CMCtx.chain]; rw [protoChainModeOwn_eq]; iDestruct hch as [%hch104 [hsrk [hsrkp [hmks hckOpt]]]]
      wp_steps
      v2_call_c c.mcs 6 g3 g1
        (uSubBytesMergeSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.reallocStackNeed E.freeStackNeed
          E.errPushP E.errPushS E.bytesP E.bytesS wt (c.chainPtr + 24#64)
          c.bufPtrPtr c.slicePtr c.dataPtr c.dq ch.senderRatchetKeyPrivate c.bs cur1 paCur saCur)
        (E.sub_bytes_merge_ok wt (c.chainPtr + 24#64) c.bufPtrPtr c.slicePtr c.dataPtr c.dq ch.senderRatchetKeyPrivate c.bs cur1 paCur saCur)
        stack (dsimp only [uSubBytesMergeSpec]; exact c.stk_bytes)
      dsimp only [uSubBytesMergeSpec]
      iSplitL [hsrkp hcur hdata hheap]
      · iSplit; · exact ⟨hwt_tr8, rfl, rfl, hcur1_le, hcur1_drop, hbs_cap, hbnd, hpa_b, hsa_b⟩
        iFrame
      iIntros %r0 hbmPost
      cases hmb : mergeBytes wt cur1 with
      | some p =>
        rcases p with ⟨val, cur2⟩; dsimp only
        iDestruct hbmPost as [%hbmP [hsrkp' [hcur2 [hdata hheap]]]]
        obtain ⟨hr0, hcur2_le, hcur2_drop⟩ := hbmP; subst hr0
        have ⟨_, _, _, hdrop2⟩ := mergeBytes_some_drop hmb
        wp_steps; wp_branch hz; swap; · exfalso; simp at hz
        wp_steps; wp_branch hz2; swap; · exfalso; simp at hz2
        iDestruct (pack_chain_mode_fields c.mode E.Block c.chainPtr { ch with senderRatchetKeyPrivate := val } hch104)
          with [hsrk hsrkp' hmks hckOpt] as hch'
        iApply (hrec { ch with senderRatchetKeyPrivate := val } cur2 _ _ (E.bytesP wt cur1) (E.bytesS wt cur1) 2 wt hdk
          (by unfold mergeChainField; simp [hmb]) rfl rfl hcur2_le hcur2_drop
          (by simp [hdrop2, List.length_drop]; omega) (Nat.le_refl _) (Nat.le_refl _)); iFrame
      | none =>
        dsimp only
        iDestruct hbmPost as [hsrkp' [hbp [hsl [hdata [herr hheap]]]]]
        obtain ⟨hres, hpo, hso⟩ := hcf_none (E.bytesP wt cur1) (E.bytesS wt cur1)
          (by unfold mergeChainField; simp [hmb]) rfl rfl
        wp_steps
        wp_branch hz
        · have hr0_0 : r0 = 0#64 := by simpa using hz
          iDestruct (prostDecodeErr0Own_peek_nz E.Block r0) with [herr] as [%hr0_nz _]
          exact False.elim (hr0_nz hr0_0)
        · wp_jump
          iDestruct (u152_to_8_144 (c.ab 0)) with [hab0] as [u0 ha8]
          wp_steps; wp_jump
          iDestruct (pack_chain_mode_fields c.mode E.Block c.chainPtr ch hch104) with [hsrk hsrkp' hmks hckOpt] as hch'
          dsimp only [ptsToU64]
          iApply (cm_err_160_of_err0 c r0 _ _ _ _ ch (paCur - E.bytesP wt cur1 + E.errPushP)
            (saCur - E.bytesS wt cur1 + E.errPushS) hres (by omega) (by omega)); iFrame

private theorem cm_outer_field_28
    (targetRem : Nat) (key d1 d2 : BitVec 64)
    (ch : ProtoChainData) (cur cur1 : List (BitVec 8)) (paCur saCur : Nat)
    (hd1_eq : d1.truncate 32 = BitVec.ofNat 32 (c.depth - 1))
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (_hcur_le : cur.length ≤ c.bs.length) (hcur1_le : cur1.length ≤ c.bs.length)
    (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hmks_cap : ch.messageKeys.length + cur.length ≤ E.lenCap)
    (hdv : decodeVarint cur = some (key, cur1))
    (hpa_in : chainLoopCostP E c.mode c.depth targetRem cur.length ch cur ≤ paCur)
    (hsa_in : chainLoopCostS E c.mode c.depth targetRem cur.length ch cur ≤ saCur)
    (hnle : ¬ cur.length ≤ targetRem)
    (herr_out : decodeSubmessageLoop (mergeChainField c.depth) targetRem (cur.length + 1) ch cur = none →
      c.res = none ∧
      c.physOut ≤ paCur - chainLoopCostP E c.mode c.depth targetRem cur.length ch cur ∧
      c.slotsOut ≤ saCur - chainLoopCostS E c.mode c.depth targetRem cur.length ch cur)
    (hrec : ∀ (ch' : ProtoChainData) (cur2 : List (BitVec 8)) (pa' sa' fP fS : Nat),
      ∀ tag wt, decodeKey cur = some ((tag, wt), cur1) →
        mergeChainField c.depth ch tag wt cur1 = some (ch', cur2) →
        fP = E.chainFieldP c.mode c.depth ch tag wt cur1 →
        fS = E.chainFieldS c.mode c.depth ch tag wt cur1 →
        cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
        ch'.messageKeys.length + cur2.length ≤ E.lenCap →
        paCur - fP ≤ pa' → saCur - fS ≤ sa' →
        (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain ch' ∗
          c.cur cur2 ∗
          ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa' sa')) ⊢
        c.wp 19 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem), .i64 c.chainPtr,
              .i64 1#64, .i64 d1, .i64 d2]) :
    (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain ch ∗
      c.cur cur1 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
    c.wp 28 [.i64 key, .i64 c.chainPtr, .i64 c.bufPtrPtr, .i64 1#64, .i64 d1,
          .i64 (BitVec.ofNat 64 targetRem), .i64 d2] := by
  have hsum := E.err_sum_eq
  have hloop_dk : ∀ (hdk : decodeKey cur = none),
      decodeSubmessageLoop (mergeChainField c.depth) targetRem (cur.length + 1) ch cur = none := fun hdk => by
    simp [decodeSubmessageLoop, hnle, hdk]
  have hcostP_dk : ∀ (hdk : decodeKey cur = none), chainLoopCostP E c.mode c.depth targetRem cur.length ch cur = E.errP := fun hdk => by
    simp [chainLoopCostP, genLoopCost, hnle, hdk]
  have hcostS_dk : ∀ (hdk : decodeKey cur = none), chainLoopCostS E c.mode c.depth targetRem cur.length ch cur = E.errS := fun hdk => by
    simp [chainLoopCostS, genLoopCost, hnle, hdk]
  have hcur_forget : ∀ (p : BitVec 64) (l : List (BitVec 8)),
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr p l ⊢
        |==> (ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsToUninit c.slicePtr 16) := fun p l => by
    dsimp only [ProstBufCursorOwn, ptsToU64]
    iStart as [%_hp [hbp [hs0 hs1]]]
    iMod (forget_u64 _ _) with [hs0] as u0; iMod (forget_u64 _ _) with [hs1] as u8
    iModIntro; iSplitL [hbp]; · iExact hbp
    iApply (show (ptsToUninit c.slicePtr 8 ∗ ptsToUninit (c.slicePtr + 8#64) 8) ⊢ ptsToUninit c.slicePtr 16 by
      exact Entails.of_eq (by close_uninit_split)); iFrame
  iStart as [#hctx [hab0 [hch [hcur [hdata hheap]]]]]
  wp_steps
  wp_branch hhi32
  · have hdk := decodeKey_none_of_hi32 hdv (by simpa [bne_iff_ne] using hhi32)
    obtain ⟨hres, hpo, hso⟩ := herr_out (hloop_dk hdk)
    rw [hcostP_dk hdk] at hpa_in hpo; rw [hcostS_dk hdk] at hsa_in hso
    iDestruct (u152_to_8_8_32_104 (c.ab 0)) with [hab0] as [u0 [u8 [u16 ha48]]]
    iMod (hcur_forget _ _) with [hcur] as [hbp hsl]
    wp_steps; wp_jump; wp_steps; wp_jump
    iApply (pack_err_16_pair c 4 _ key ch paCur saCur hres (by decide) rfl (by omega) (by omega)); iFrame
  · have hhi_f : (key >>> 32 != 0#64) = false := by simpa using hhi32
    wp_steps
    wp_branch hwt_cs
    · have hge6 : 6#64 ≤ key &&& 7#64 := by
        simpa [AtomSep.conditionHolds_CS_subPState, BitVec.le_def] using hwt_cs
      have hdk := decodeKey_none_of_wt_ge6 hdv hhi_f hge6
      obtain ⟨hres, hpo, hso⟩ := herr_out (hloop_dk hdk)
      rw [hcostP_dk hdk] at hpa_in hpo; rw [hcostS_dk hdk] at hsa_in hso
      iDestruct (u152_to_16_32_104 (c.ab 0)) with [hab0] as [u016 [u16 ha48]]
      iMod (hcur_forget _ _) with [hcur] as [hbp hsl]
      wp_steps; wp_jump
      iApply (pack_err_16_pair c 3 _ (key &&& 7#64) ch paCur saCur hres (by decide) rfl (by omega) (by omega)); iFrame
    · have hlt6 : key &&& 7#64 < 6#64 := by
        simpa [AtomSep.conditionHolds_CS_subPState, BitVec.lt_def] using hwt_cs
      wp_steps
      wp_branch htag0
      · have hdk := decodeKey_none_of_tag0 hdv hhi_f hlt6 (by simpa [AtomSep.conditionHolds_EQ_subPState] using htag0)
        obtain ⟨hres, hpo, hso⟩ := herr_out (hloop_dk hdk)
        rw [hcostP_dk hdk] at hpa_in hpo; rw [hcostS_dk hdk] at hsa_in hso
        iMod (hcur_forget _ _) with [hcur] as [hbp hsl]
        wp_steps; wp_jump
        iApply (cm_err_15 c 5 _ ch paCur saCur hres (by decide)
          (by dsimp only [speTagBaseWord]; decide) (by omega) (by omega)); iFrame
      · obtain ⟨wt, hwt_bv64, htag_bv32, htag_pos, htag29, hdk⟩ := decodeKey_some_of_valid hdv hhi_f hlt6
          (by simpa [AtomSep.conditionHolds_EQ_subPState] using htag0)
        generalize htag_def : key.toNat / 8 = tag at htag_bv32 htag_pos htag29 hdk
        have ⟨_, hcur1_lt, _⟩ := decodeVarint_len_drop hdv
        have hwt_tr8_or : BitVec.truncate 8 (BitVec.zeroExtend 64 (0#32 ||| BitVec.truncate 32 (key &&& 7#64))) =
            BitVec.ofNat 8 wt.toNat := by
          rw [hwt_bv64]; cases wt <;> decide
        have hwt_tr8 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (key &&& 7#64))) =
            BitVec.ofNat 8 wt.toNat := by
          rw [hwt_bv64]; cases wt <;> decide
        have htag_tr32 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 key >>> 3)) = BitVec.ofNat 32 tag := by
          rw [htag_bv32]; clear *- ; bv_solve
        have hcf_none : ∀ (fP fS : Nat), mergeChainField c.depth ch tag wt cur1 = none →
            fP = E.chainFieldP c.mode c.depth ch tag wt cur1 → fS = E.chainFieldS c.mode c.depth ch tag wt cur1 →
            c.res = none ∧ c.physOut ≤ paCur - (E.errP + fP) ∧ c.slotsOut ≤ saCur - (E.errS + fS) := fun fP fS hmn hfP hfS => by
          have hln : decodeSubmessageLoop (mergeChainField c.depth) targetRem (cur.length + 1) ch cur = none := by
            rw [decodeSubmessageLoop]; simp only [hnle, ↓reduceIte, hdk, hmn]
          have hcp : chainLoopCostP E c.mode c.depth targetRem cur.length ch cur = E.errP + fP := by
            rw [chainLoopCostP, genLoopCost]; simp only [hnle, ↓reduceIte, hdk, hmn, ← hfP, Nat.add_zero]
          have hcs : chainLoopCostS E c.mode c.depth targetRem cur.length ch cur = E.errS + fS := by
            rw [chainLoopCostS, genLoopCost]; simp only [hnle, ↓reduceIte, hdk, hmn, ← hfS, Nat.add_zero]
          obtain ⟨hr, hp, hs⟩ := herr_out hln; rw [hcp] at hp; rw [hcs] at hs; exact ⟨hr, hp, hs⟩
        have hcostP_ge : E.errP + E.chainFieldP c.mode c.depth ch tag wt cur1 ≤ paCur := by
          have h1 : E.errP + E.chainFieldP c.mode c.depth ch tag wt cur1 ≤ chainLoopCostP E c.mode c.depth targetRem cur.length ch cur := by
            rw [chainLoopCostP, genLoopCost]; simp only [hnle, ↓reduceIte, hdk]
            cases mergeChainField c.depth ch tag wt cur1 <;> simp
          omega
        have hcostS_ge : E.errS + E.chainFieldS c.mode c.depth ch tag wt cur1 ≤ saCur := by
          have h1 : E.errS + E.chainFieldS c.mode c.depth ch tag wt cur1 ≤ chainLoopCostS E c.mode c.depth targetRem cur.length ch cur := by
            rw [chainLoopCostS, genLoopCost]; simp only [hnle, ↓reduceIte, hdk]
            cases mergeChainField c.depth ch tag wt cur1 <;> simp
          omega
        have hskip_42 : tag ≠ 1 → tag ≠ 2 → tag ≠ 3 → tag ≠ 4 →
            (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain ch ∗
              c.cur cur1 ∗
              ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
            c.wp 42 [.i64 (key &&& 7#64), .i64 c.bufPtrPtr, .i64 d1, .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 key >>> 3)),
                  .i64 (BitVec.ofNat 64 targetRem), .i64 c.chainPtr, .i64 1#64, .i64 d2] := by
          intro h1 h2 h3 h4
          have hfp : E.chainFieldP c.mode c.depth ch tag wt cur1 = E.errP := by
            unfold ProtoMergeEnv.chainFieldP; match tag, h1, h2, h3, h4 with | 0, _, _, _, _ | _ + 5, _, _, _, _ => rfl
          have hfs : E.chainFieldS c.mode c.depth ch tag wt cur1 = E.errS := by
            unfold ProtoMergeEnv.chainFieldS; match tag, h1, h2, h3, h4 with | 0, _, _, _, _ | _ + 5, _, _, _, _ => rfl
          have hd1_tr : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 d1)) =
              BitVec.ofNat 32 (c.depth - 1) := by rw [← hd1_eq]; clear *- ; bv_solve
          iStart as [#hctx [hab0 [hch [hcur [hdata hheap]]]]]
          wp_steps
          v2_call_c c.mcs 5 g4 g1
            (uSubSkipFieldSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.errP E.errS E.err72P E.err72S
              wt tag (c.depth - 1) c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs cur1 paCur saCur)
            (E.sub_skip_field_ok wt tag (c.depth - 1) c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs cur1 paCur saCur)
            stack (dsimp only [uSubSkipFieldSpec]; exact c.stk_skip (Nat.le_refl _))
          dsimp only [uSubSkipFieldSpec]
          iSplitL [hcur hdata hheap]
          · iSplit; · exact ⟨hwt_tr8, htag_tr32, rfl, hd1_tr, htag29, by have := c.hd32; omega,
              hcur1_le, hcur1_drop, hbs_cap, hbnd, by omega, by omega⟩
            iFrame
          iIntros %r0 hskPost
          cases hsk : skipUnknownAt (c.depth - 1) tag wt cur1 with
          | some cur2 =>
            dsimp only
            iDestruct hskPost as [%hskP [hcur2 [hdata hheap]]]
            obtain ⟨hr0, hcur2_le, hcur2_drop⟩ := hskP; subst hr0
            have ⟨k2, hk2, hdrop2⟩ := skipField_some_drop (2 * cur1.length + 2) (c.depth - 1) tag wt cur1 cur2 hsk
            wp_steps
            wp_branch hz; swap; · exfalso; simp at hz
            iApply (hrec ch cur2 paCur saCur E.errP E.errS tag wt hdk
              (by unfold mergeChainField; simp [hsk]) hfp.symm hfs.symm hcur2_le hcur2_drop
              (by rw [hdrop2, List.length_drop]; omega) (by omega) (by omega)); iFrame
          | none =>
            dsimp only
            iDestruct hskPost as [%hr0_nz [hbp [hsl [hdata [herr hheap]]]]]
            obtain ⟨hres, hpo, hso⟩ := hcf_none E.errP E.errS
              (by unfold mergeChainField; simp [hsk]) hfp.symm hfs.symm
            wp_steps
            wp_branch hz
            · exfalso; exact hr0_nz (by simpa using hz)
            · wp_jump
              iDestruct (prostDecodeErrLe_of_err0 E.Block 2 r0) with [herr] as herr
              dsimp only [ptsToU64]
              iApply (cm_exit_err_17 c 0 r0 ch (paCur - E.err72P) (saCur - E.err72S) hres (by omega) (by omega) (by omega)); iFrame
        wp_steps; rw [htag_tr32]
        wp_branch hgt2
        · have hgt2' : 2 < tag := by
            have h2i : (2#32 : BitVec 32).toInt = 2 := rfl
            simp only [AtomSep.conditionHolds_GT_subPState, BitVec.slt, h2i,
              BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, decide_eq_true_eq] at hgt2
            split at hgt2 <;> omega
          wp_steps; rw [htag_tr32]
          wp_branch heq3
          · have ht3 : tag = 3 := by
              simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at heq3
              have ht := congrArg BitVec.toNat heq3
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (3#32 : BitVec 32).toNat = 3 from rfl] at ht; exact ht
            subst ht3; rw [hwt_bv64]
            iApply (cm_tag3_47 c targetRem wt d1 d2 ch cur1 paCur saCur hd2_eq hbs_cap hbnd hcur1_le hcur1_drop
              (by omega) (by omega)
              (fun hn => by obtain ⟨hr, hp, hs⟩ := hcf_none _ _ hn rfl rfl; exact ⟨hr, by omega, by omega⟩)
              (fun ch' cur2 hmf hcur2_le hcur2_drop pa' sa' hpa' hsa' => by
                have ⟨⟨k2, hk2, hdrop2⟩, _⟩ := mergeChainField_some_drop hmf
                have hmk_eq : ch'.messageKeys = ch.messageKeys := by
                  unfold mergeChainField at hmf; dsimp only at hmf
                  cases hml : mergeLengthDelimited (mergeChainKeyField (c.depth - 2)) wt (ch.chainKey.getD emptyChainKey) cur1 with
                  | none => simp [hml] at hmf
                  | some p => simp [hml] at hmf; rcases hmf with ⟨rfl, _⟩; rfl
                exact hrec ch' cur2 pa' sa' _ _ 3 wt hdk hmf rfl rfl hcur2_le hcur2_drop
                  (by rw [hmk_eq, hdrop2, List.length_drop]; omega) hpa' hsa')); iFrame
          · have hne3 : tag ≠ 3 := fun h => by subst h; simp at heq3
            wp_steps; rw [htag_tr32]
            wp_branch hne4
            · have hne4' : tag ≠ 4 := fun h => by subst h; simp at hne4
              iApply (hskip_42 (by omega) (by omega) hne3 hne4'); iFrame
            · have ht4 : tag = 4 := by
                simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at hne4
                have ht := congrArg BitVec.toNat hne4
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (4#32 : BitVec 32).toNat = 4 from rfl] at ht; exact ht
              subst ht4; rw [hwt_bv64]
              iApply (cm_tag4_38 c targetRem wt d1 d2 ch cur1 paCur saCur hd2_eq hbs_cap hbnd hcur1_le hcur1_drop
                (by omega) (by omega) (by omega)
                (fun hn => by obtain ⟨hr, hp, hs⟩ := hcf_none _ _ hn rfl rfl; exact ⟨hr, by omega, by omega⟩)
                (fun ch' cur2 hmf hcur2_le hcur2_drop pa' sa' hpa' hsa' => by
                  have ⟨⟨k2, hk2, hdrop2⟩, _⟩ := mergeChainField_some_drop hmf
                  have hmk_len : ch'.messageKeys.length = ch.messageKeys.length + 1 := by
                    unfold mergeChainField at hmf; dsimp only at hmf
                    cases hml : mergeLengthDelimited (mergeMessageKeyField (c.depth - 2)) wt emptyMessageKey cur1 with
                    | none => simp [hml] at hmf
                    | some p => simp [hml] at hmf; rcases hmf with ⟨rfl, _⟩; simp
                  iStart as [#hctx [hab0 [hch' [hcur2 [hdata hheap]]]]]
                  wp_steps; wp_branch hz; swap; · exfalso; simp at hz
                  iApply (hrec ch' cur2 pa' sa' _ _ 4 wt hdk hmf rfl rfl hcur2_le hcur2_drop
                    (by rw [hmk_len, hdrop2, List.length_drop]; omega) hpa' hsa'); iFrame)); iFrame
        · have hle2 : tag ≤ 2 := by
            have h2i : (2#32 : BitVec 32).toInt = 2 := rfl
            simp only [AtomSep.conditionHolds_GT_subPState, BitVec.slt, h2i,
              BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hgt2
            split at hgt2 <;> omega
          iApply (cm_outer_field_32 c targetRem key d1 d2 tag wt ch cur cur1 paCur saCur
            hbs_cap hbnd hcur1_le hcur1_drop hcur1_lt hmks_cap htag_pos hle2 htag29
            hdk hwt_tr8 htag_tr32 hcostP_ge hcostS_ge hcf_none hrec); iFrame

private theorem cm_outer_loop_19
    (targetRem : Nat) (d1 d2 : BitVec 64)
    (hd1_eq : d1.truncate 32 = BitVec.ofNat 32 (c.depth - 1))
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (htRem_le : targetRem ≤ c.bs.length) :
    ∀ (fuel : Nat) (ch : ProtoChainData) (cur : List (BitVec 8)) (paCur saCur : Nat),
      cur.length < fuel →
      cur.length ≤ c.bs.length → cur = c.bs.drop (c.bs.length - cur.length) →
      ch.messageKeys.length + cur.length ≤ E.lenCap →
      chainLoopCostP E c.mode c.depth targetRem cur.length ch cur ≤ paCur →
      chainLoopCostS E c.mode c.depth targetRem cur.length ch cur ≤ saCur →
      c.res = decodeSubmessageLoop (mergeChainField c.depth) targetRem fuel ch cur →
      c.physOut ≤ paCur - chainLoopCostP E c.mode c.depth targetRem cur.length ch cur →
      c.slotsOut ≤ saCur - chainLoopCostS E c.mode c.depth targetRem cur.length ch cur →
      (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain ch ∗
        c.cur cur ∗
        ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
      c.wp 19 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem), .i64 c.chainPtr,
            .i64 1#64, .i64 d1, .i64 d2] := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hlt; omega
  | succ f ih =>
    intro ch cur paCur saCur hlt hcur_le hdrop hmks_cap hpa_in hsa_in hres_eq hpo hso
    have hbs_lt64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
    have hcur_lt64 : cur.length < 2 ^ 64 := by omega
    have htRem_lt64 : targetRem < 2 ^ 64 := by omega
    have hsum := E.err_sum_eq
    have hloop_eq : decodeSubmessageLoop (mergeChainField c.depth) targetRem (f + 1) ch cur =
        decodeSubmessageLoop (mergeChainField c.depth) targetRem (cur.length + 1) ch cur :=
      decodeSubmessageLoop_fuel_eq (fun _ _ _ _ _ _ h => (mergeChainField_some_drop h).1) targetRem ch cur (f + 1) (cur.length + 1) hlt (Nat.lt_succ_self _)
    iStart as [#hctx [hab0 [hch [hcur [hdata hheap]]]]]
    dsimp only [CMCtx.cur, ProstBufCursorOwn, ptsToU64]
    iDestruct hcur as [%hcurP [hbp [hs0 hs1]]]
    obtain ⟨hbp8, hsl16, hcur_bnd⟩ := hcurP
    wp_steps
    wp_branch hls
    · have hle : cur.length ≤ targetRem := by
        have h' : (BitVec.ofNat 64 cur.length).toNat ≤ (BitVec.ofNat 64 targetRem).toNat := by
          simpa [AtomSep.conditionHolds_LS_subPState, BitVec.le_def] using hls
        rwa [ofNat64_toNat hcur_lt64, ofNat64_toNat htRem_lt64] at h'
      wp_branch hne
      · have hneq : cur.length ≠ targetRem := fun heq => by subst heq; simp at hne
        have hres_n : c.res = none := by rw [hres_eq]; simp [decodeSubmessageLoop, hle, hneq]
        have hcp : chainLoopCostP E c.mode c.depth targetRem cur.length ch cur = E.errP := by
          simp [chainLoopCostP, genLoopCost, hle, hneq]
        have hcs : chainLoopCostS E c.mode c.depth targetRem cur.length ch cur = E.errS := by
          simp [chainLoopCostS, genLoopCost, hle, hneq]
        rw [hcp] at hpa_in hpo; rw [hcs] at hsa_in hso
        wp_steps; wp_jump
        iMod (forget_u64_pair c.slicePtr _ _) with [hs0 hs1] as hsl
        iApply (cm_err_15 c 8 _ ch paCur saCur hres_n (by decide)
          (by dsimp only [speTagBaseWord]; decide) (by omega) (by omega)); iFrame
      · have heq : cur.length = targetRem := by
          simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at hne
          have ht := congrArg BitVec.toNat hne
          rwa [ofNat64_toNat hcur_lt64, ofNat64_toNat htRem_lt64] at ht
        have hres_s : c.res = some (ch, cur) := by rw [hres_eq]; simp [decodeSubmessageLoop, heq]
        have hcp : chainLoopCostP E c.mode c.depth targetRem cur.length ch cur = 0 := by
          simp [chainLoopCostP, genLoopCost, heq]
        have hcs : chainLoopCostS E c.mode c.depth targetRem cur.length ch cur = 0 := by
          simp [chainLoopCostS, genLoopCost, heq]
        rw [hcp] at hpo; rw [hcs] at hso
        wp_steps; wp_jump
        iDestruct (pack_cursor_u64 hbp8 hsl16 hcur_bnd) with [hbp hs0 hs1] as hcur
        iApply (cm_exit_ok c ch cur paCur saCur hres_s (by omega) (by omega)); iFrame
    · have hnle : ¬ cur.length ≤ targetRem := by
        have h' : (BitVec.ofNat 64 targetRem).toNat < (BitVec.ofNat 64 cur.length).toNat := by
          simpa [AtomSep.conditionHolds_LS_subPState, BitVec.lt_def] using hls
        rw [ofNat64_toNat hcur_lt64, ofNat64_toNat htRem_lt64] at h'; omega
      rcases cur with _ | ⟨b0, rest⟩
      · simp at hnle
      have hne : b0 :: rest ≠ [] := List.cons_ne_nil _ _
      have hres_n : decodeKey (b0 :: rest) = none → c.res = none := fun hdk => by
        rw [hres_eq, decodeSubmessageLoop]; simp only [hnle, ↓reduceIte, hdk]
      have hcostP_n : decodeKey (b0 :: rest) = none →
          chainLoopCostP E c.mode c.depth targetRem (b0 :: rest).length ch (b0 :: rest) = E.errP := fun hdk => by
        rw [chainLoopCostP, genLoopCost]; simp only [hnle, ↓reduceIte, hdk]
      have hcostS_n : decodeKey (b0 :: rest) = none →
          chainLoopCostS E c.mode c.depth targetRem (b0 :: rest).length ch (b0 :: rest) = E.errS := fun hdk => by
        rw [chainLoopCostS, genLoopCost]; simp only [hnle, ↓reduceIte, hdk]
      have hpa_ve : E.errP ≤ paCur := by
        have h1 : E.errP ≤ chainLoopCostP E c.mode c.depth targetRem (b0 :: rest).length ch (b0 :: rest) := by
          rw [chainLoopCostP, genLoopCost]; simp only [hnle, ↓reduceIte]
          cases decodeKey (b0 :: rest) with
          | none => exact Nat.le_refl _
          | some p => rcases p with ⟨⟨t, w⟩, r⟩; dsimp only; omega
        omega
      have hsa_ve : E.errS ≤ saCur := by
        have h1 : E.errS ≤ chainLoopCostS E c.mode c.depth targetRem (b0 :: rest).length ch (b0 :: rest) := by
          rw [chainLoopCostS, genLoopCost]; simp only [hnle, ↓reduceIte]
          cases decodeKey (b0 :: rest) with
          | none => exact Nat.le_refl _
          | some p => rcases p with ⟨⟨t, w⟩, r⟩; dsimp only; omega
        omega
      have hafter_key : ∀ (key : BitVec 64) (cur1 : List (BitVec 8)),
          decodeVarint (b0 :: rest) = some (key, cur1) →
          cur1.length ≤ c.bs.length → cur1 = c.bs.drop (c.bs.length - cur1.length) →
          (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain ch ∗
            c.cur cur1 ∗
            ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
          c.wp 28 [.i64 key, .i64 c.chainPtr, .i64 c.bufPtrPtr, .i64 1#64, .i64 d1,
                .i64 (BitVec.ofNat 64 targetRem), .i64 d2] := by
        intro key cur1 hdv hcur1_le hcur1_drop
        exact cm_outer_field_28 c targetRem key d1 d2 ch (b0 :: rest) cur1 paCur saCur
          hd1_eq hd2_eq hbs_cap hbnd hcur_le hcur1_le hcur1_drop hmks_cap hdv hpa_in hsa_in hnle
          (fun hn => ⟨hres_eq.trans (hloop_eq.trans hn), hpo, hso⟩)
          (fun ch' cur2 pa' sa' fP fS tag wt hdk hmf hfP hfS hcur2_le hcur2_drop hmks2 hpa' hsa' => by
            have ⟨k1, hk1_pos, hk1, hd1, _, _⟩ := decodeKey_some_drop hdk
            have ⟨⟨k2, hk2, hd2'⟩, _⟩ := mergeChainField_some_drop hmf
            have hcur2_lt : cur2.length < (b0 :: rest).length := by rw [hd2', List.length_drop, hd1, List.length_drop]; omega
            have hcp_step : chainLoopCostP E c.mode c.depth targetRem (b0 :: rest).length ch (b0 :: rest) =
                E.errP + fP + chainLoopCostP E c.mode c.depth targetRem cur2.length ch' cur2 := by
              have h1 : chainLoopCostP E c.mode c.depth targetRem (b0 :: rest).length ch (b0 :: rest) =
                  E.errP + fP + genLoopCost (mergeChainField c.depth) (E.chainFieldP c.mode c.depth) E.errP targetRem (b0 :: rest).length ch' cur2 := by
                rw [chainLoopCostP, genLoopCost]; simp only [hnle, ↓reduceIte, hdk, hmf, hfP]
              rw [h1]; congr 1
              exact genLoopCost_fuel_eq (fun _ _ _ _ _ _ h => (mergeChainField_some_drop h).1) _ _ _ _ _ _ _ (by omega) (by omega)
            have hcs_step : chainLoopCostS E c.mode c.depth targetRem (b0 :: rest).length ch (b0 :: rest) =
                E.errS + fS + chainLoopCostS E c.mode c.depth targetRem cur2.length ch' cur2 := by
              have h1 : chainLoopCostS E c.mode c.depth targetRem (b0 :: rest).length ch (b0 :: rest) =
                  E.errS + fS + genLoopCost (mergeChainField c.depth) (E.chainFieldS c.mode c.depth) E.errS targetRem (b0 :: rest).length ch' cur2 := by
                rw [chainLoopCostS, genLoopCost]; simp only [hnle, ↓reduceIte, hdk, hmf, hfS]
              rw [h1]; congr 1
              exact genLoopCost_fuel_eq (fun _ _ _ _ _ _ h => (mergeChainField_some_drop h).1) _ _ _ _ _ _ _ (by omega) (by omega)
            have hres2 : c.res = decodeSubmessageLoop (mergeChainField c.depth) targetRem f ch' cur2 := by
              rw [hres_eq, decodeSubmessageLoop]; simp only [hnle, ↓reduceIte, hdk, hmf]
            exact ih ch' cur2 pa' sa' (by omega) hcur2_le hcur2_drop hmks2
              (by rw [hcp_step] at hpa_in; omega) (by rw [hcs_step] at hsa_in; omega)
              hres2 (by rw [hcp_step] at hpo; omega) (by rw [hcs_step] at hso; omega))
      simp only [List.length_cons] at hcur_lt64 hcur_bnd ⊢
      have hslice_sub : (11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast hne).getLsbD 7 = false) →
          (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain ch ∗
            ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗
            ptsTo c.slicePtr .full (leBytes64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1)))) ∗
            ptsTo (c.slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (rest.length + 1))) ∗
            ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
          c.wp 24 [.i64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))), .i64 (BitVec.ofNat 64 (rest.length + 1)),
                .i64 c.slicePtr, .i64 c.chainPtr, .i64 c.bufPtrPtr, .i64 1#64, .i64 d1,
                .i64 (BitVec.ofNat 64 targetRem), .i64 d2] := by
        intro hsafe
        iStart as [#hctx [hab0 [hch [hbp [hs0 [hs1 [hdata hheap]]]]]]]
        cm_varint_slice_152 hafter_key (
          have hdk := decodeKey_none_of_varint_none hdv
          have hrn := hres_n hdk
          rw [hcostP_n hdk] at hpa_in hpo; rw [hcostS_n hdk] at hsa_in hso
          iDestruct (prostDecodeErrLe_of_err0 E.Block 2 boxPtr) with [herr] as herr
          iApply (cm_exit_err_17 c 0 boxPtr ch (paCur - E.err72P) (saCur - E.err72S) hrn (by omega) (by omega) (by omega)); iFrame)
      cm_varint_3path hafter_key (
        wp_jump
        have hdk := decodeKey_none_of_varint_none hdv
        have hrn := hres_n hdk
        rw [hcostP_n hdk] at hpa_in hpo; rw [hcostS_n hdk] at hsa_in hso
        iMod (forget_sliceRef _ _ _) with [hslRef] as hsl
        iDestruct (prostDecodeErrLe_of_err0 E.Block 2 r1) with [herr] as herr
        dsimp only [ptsToU64]
        iApply (cm_exit_err_17 c 0 r1 ch (paCur - E.err72P) (saCur - E.err72S) hrn (by omega) (by omega) (by omega)); iFrame)

private theorem cm_entry_after_13
    (ch : ProtoChainData) (pa0 sa0 : Nat) (subLen v3' : BitVec 64) (cur1 : List (BitVec 8))
    (hd32 : c.depth < 2 ^ 32) (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP)
    (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hmks_cap : ch.messageKeys.length + c.bs.length ≤ E.lenCap)
    (hpa_in : E.chainMergeP c.mode c.depth .lengthDelimited ch c.bs ≤ pa0)
    (hsa_in : E.chainMergeS c.mode c.depth .lengthDelimited ch c.bs ≤ sa0)
    (hres_eq : c.res = mergeChain c.depth .lengthDelimited ch c.bs)
    (hpo : c.physOut ≤ pa0 - E.chainMergeP c.mode c.depth .lengthDelimited ch c.bs + E.errPushP)
    (hso : c.slotsOut ≤ sa0 - E.chainMergeS c.mode c.depth .lengthDelimited ch c.bs + E.errPushS)
    (hv3' : v3'.truncate 32 = BitVec.ofNat 32 c.depth)
    (hdv : decodeVarint c.bs = some (subLen, cur1)) (hcur1_le : cur1.length ≤ c.bs.length)
    (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length)) :
    (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain ch ∗
      c.cur cur1 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa0 sa0)) ⊢
    c.wp 13 [.i64 c.bufPtrPtr, .i64 subLen, .i64 v3', .i64 c.chainPtr] := by
  have hbs_lt64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have hcur1_lt64 : cur1.length < 2 ^ 64 := by omega
  have hsum := E.err_sum_eq
  iStart as [#hctx [hab0 [hch [hcur [hdata hheap]]]]]
  dsimp only [CMCtx.cur, ProstBufCursorOwn, ptsToU64]
  iDestruct hcur as [%hcurP' [hbp [hs0 hs1]]]
  obtain ⟨hbp8', hsl16', hcur1_bnd⟩ := hcurP'
  wp_steps
  wp_branch hcs
  · have hge : subLen.toNat ≤ cur1.length := by
      have h' : subLen.toNat ≤ (BitVec.ofNat 64 cur1.length).toNat := by
        simpa [AtomSep.conditionHolds_CS_subPState, BitVec.le_def] using hcs
      rwa [ofNat64_toNat hcur1_lt64] at h'
    have hsub_eq : BitVec.ofNat 64 cur1.length - subLen = BitVec.ofNat 64 (cur1.length - subLen.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [ofNat64_toNat hcur1_lt64]; exact hge)),
          ofNat64_toNat hcur1_lt64, ofNat64_toNat (by omega)]
    have hcp : E.chainMergeP c.mode c.depth .lengthDelimited ch c.bs =
        E.errP + chainLoopCostP E c.mode c.depth (cur1.length - subLen.toNat) cur1.length ch cur1 := by
      unfold ProtoMergeEnv.chainMergeP genDelimitedCost chainLoopCostP; simp [hdv, Nat.not_lt.mpr hge]
    have hcs' : E.chainMergeS c.mode c.depth .lengthDelimited ch c.bs =
        E.errS + chainLoopCostS E c.mode c.depth (cur1.length - subLen.toNat) cur1.length ch cur1 := by
      unfold ProtoMergeEnv.chainMergeS genDelimitedCost chainLoopCostS; simp [hdv, Nat.not_lt.mpr hge]
    have hres' : c.res = decodeSubmessageLoop (mergeChainField c.depth) (cur1.length - subLen.toNat) (cur1.length + 1) ch cur1 := by
      rw [hres_eq]; unfold mergeChain mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge]
    have hd2 := c.hd2
    have hd1_eq : (BitVec.zeroExtend 64 (BitVec.truncate 32 v3' - 1#32)).truncate 32 = BitVec.ofNat 32 (c.depth - 1) := by
      rw [hv3']; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth]
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (1#32 : BitVec 32).toNat = 1 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd32]; omega)),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd32, show (1#32 : BitVec 32).toNat = 1 from rfl,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hd2_eq : (BitVec.zeroExtend 64 (BitVec.truncate 32 v3' - 2#32)).truncate 32 = BitVec.ofNat 32 (c.depth - 2) := by
      rw [hv3']; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth]
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (2#32 : BitVec 32).toNat = 2 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd32]; omega)),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd32, show (2#32 : BitVec 32).toNat = 2 from rfl,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    wp_steps; wp_jump
    rw [hsub_eq, show BitVec.zeroExtend 64 (1#32 : BitVec 32) = 1#64 from rfl]
    iDestruct (pack_cursor_u64 hbp8' hsl16' hcur1_bnd) with [hbp hs0 hs1] as hcur1
    iApply (cm_outer_loop_19 c (cur1.length - subLen.toNat)
      (BitVec.zeroExtend 64 (BitVec.truncate 32 v3' - 1#32))
      (BitVec.zeroExtend 64 (BitVec.truncate 32 v3' - 2#32))
      hd1_eq hd2_eq hbs_cap hbnd (by omega)
      (cur1.length + 1) ch cur1 pa0 sa0 (by omega) hcur1_le hcur1_drop (by omega)
      (by rw [hcp] at hpa_in; omega) (by rw [hcs'] at hsa_in; omega) hres'
      (by rw [hcp] at hpo; omega) (by rw [hcs'] at hso; omega)); iFrame
  · have hlt : cur1.length < subLen.toNat := by
      have h' : (BitVec.ofNat 64 cur1.length).toNat < subLen.toNat := by
        simpa [AtomSep.conditionHolds_CS_subPState, BitVec.lt_def] using hcs
      rwa [ofNat64_toNat hcur1_lt64] at h'
    have hres_n : c.res = none := by rw [hres_eq]; unfold mergeChain mergeLengthDelimited; simp [hdv, hlt]
    have hcp : E.chainMergeP c.mode c.depth .lengthDelimited ch c.bs = E.errP := by
      unfold ProtoMergeEnv.chainMergeP genDelimitedCost; simp [hdv, hlt]
    have hcs' : E.chainMergeS c.mode c.depth .lengthDelimited ch c.bs = E.errS := by
      unfold ProtoMergeEnv.chainMergeS genDelimitedCost; simp [hdv, hlt]
    rw [hcp] at hpa_in hpo; rw [hcs'] at hsa_in hso
    wp_steps; wp_jump
    iMod (forget_u64_pair c.slicePtr _ _) with [hs0 hs1] as hsl
    iApply (cm_err_15 c 7 _ ch pa0 sa0 hres_n (by decide)
      (by dsimp only [speTagBaseWord]; decide) (by omega) (by omega)); iFrame

private theorem cm_entry_slice_8
    (v3 : BitVec 64) (ch : ProtoChainData) (pa0 sa0 : Nat) (b0 : BitVec 8) (rest : List (BitVec 8))
    (hv3 : v3.truncate 32 = BitVec.ofNat 32 c.depth)
    (hd32 : c.depth < 2 ^ 32) (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP)
    (hbp8 : c.bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl16 : c.slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hmks_cap : ch.messageKeys.length + c.bs.length ≤ E.lenCap)
    (hpa_in : E.chainMergeP c.mode c.depth .lengthDelimited ch c.bs ≤ pa0)
    (hsa_in : E.chainMergeS c.mode c.depth .lengthDelimited ch c.bs ≤ sa0)
    (hres_eq : c.res = mergeChain c.depth .lengthDelimited ch c.bs)
    (hpo : c.physOut ≤ pa0 - E.chainMergeP c.mode c.depth .lengthDelimited ch c.bs + E.errPushP)
    (hso : c.slotsOut ≤ sa0 - E.chainMergeS c.mode c.depth .lengthDelimited ch c.bs + E.errPushS)
    (hbs_eq : c.bs = b0 :: rest) (hsafe : 11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast (List.cons_ne_nil _ _)).getLsbD 7 = false) :
    (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain ch ∗
      ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗
      ptsTo c.slicePtr .full (leBytes64 c.dataPtr) ∗
      ptsTo (c.slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (rest.length + 1))) ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa0 sa0)) ⊢
    c.wp 8 [.i64 c.dataPtr, .i64 (BitVec.ofNat 64 (rest.length + 1)), .i64 c.slicePtr,
         .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 v3)), .i64 c.bufPtrPtr, .i64 c.chainPtr] := by
  have hsum := E.err_sum_eq
  have hpa_ve : E.errP ≤ pa0 := by simp only [ProtoMergeEnv.chainMergeP, genDelimitedCost] at hpa_in; omega
  have hsa_ve : E.errS ≤ sa0 := by simp only [ProtoMergeEnv.chainMergeS, genDelimitedCost] at hsa_in; omega
  have hv3_zext : (BitVec.zeroExtend 64 (BitVec.truncate 32 v3)).truncate 32 = BitVec.ofNat 32 c.depth := by
    rw [← hv3]; apply BitVec.eq_of_toNat_eq; simp
  have hne' : b0 :: rest ≠ [] := List.cons_ne_nil _ _
  have hcur_le' : (b0 :: rest).length ≤ c.bs.length := by rw [hbs_eq]
  have hdrop' : b0 :: rest = c.bs.drop (c.bs.length - (b0 :: rest).length) := by simp [hbs_eq]
  iStart as [#hctx [hab0 [hch [hbp [hs0 [hs1 [hdata hheap]]]]]]]
  iDestruct (u152_to_24_128 (c.ab 0)) with [hab0] as [u0 u24]
  wp_steps
  v2_call_c c.mcs 8 g3 g0
    (uSubDecodeVarintSliceSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.errP E.errS E.err72P E.err72S
      (c.ab 0) c.dataPtr c.dq c.bs (b0 :: rest) pa0 sa0)
    (E.sub_decode_varint_slice_ok (c.ab 0) c.dataPtr c.dq c.bs (b0 :: rest) pa0 sa0)
    stack (dsimp only [uSubDecodeVarintSliceSpec]; exact c.stk_slice)
  dsimp only [uSubDecodeVarintSliceSpec]
  iSplitL [u0 hdata hheap]
  · iSplit; · exact ⟨rfl, by simp [hbs_eq], by simp, ⟨hne', hsafe⟩, hcur_le', hdrop', hbs_cap,
      (by simpa using cm_ab0_off_bound c.hab (off := 0) (sz := 24) (by omega)), hbnd, hpa_ve, hsa_ve⟩
    iFrame
  iIntros hdvPost
  cases hdv : decodeVarint (b0 :: rest) with
  | some p =>
    rcases p with ⟨subLen, cur1⟩; dsimp only
    iDestruct hdvPost as [h0 [h8 [h16 [hdata hheap]]]]
    obtain ⟨hnlt, hcur1_le, hcur1_drop, hcur_adv⟩ := slice_varint_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le' hdrop' hdv
    dsimp only [ptsToU64]
    iDestruct (Entails.of_eq (ptsToU64_zero_split (c.ab 0))) with [h0] as [h0lo h0hi]
    wp_steps
    wp_branch hbit; swap; · exfalso; simp at hbit
    wp_steps
    wp_branch hcc
    · exfalso; exact hnlt (by simpa [AtomSep.conditionHolds_CC_subPState, BitVec.lt_def] using hcc)
    · wp_steps; wp_jump; wp_steps; wp_jump
      iMod (forget_res24_ok_152 (c.ab 0) _ _) with [h0lo h0hi h8 h16 u24] as hab0
      dsimp only [ptsToU64] at hcur_adv
      simp only [hbs_eq, List.length_cons, Nat.sub_self, Nat.zero_add, BitVec.add_zero] at hcur_adv ⊢
      iDestruct (hcur_adv) with [hbp hs0 hs1] as hcur1
      iApply (cm_entry_after_13 c ch pa0 sa0 subLen _ cur1 hd32 hbs_cap hbnd hmks_cap hpa_in hsa_in hres_eq hpo hso
        (by rw [← hv3_zext]; apply BitVec.eq_of_toNat_eq; simp) (by rw [hbs_eq]; exact hdv) hcur1_le hcur1_drop)
      dsimp only [CMCtx.cur]; simp only [hbs_eq, List.length_cons]; iFrame
  | none =>
    dsimp only
    iDestruct hdvPost as ⟨%boxPtr, %pad8, %hbP, h0, h8, h16, herr, hdata, hheap⟩
    obtain ⟨hpad8, _⟩ := hbP
    dsimp only [ptsToU64]
    iDestruct (Entails.of_eq (ptsToU64_one_split (c.ab 0))) with [h0] as [h0lo h0hi]
    wp_steps
    wp_branch hbit; · exfalso; simp at hbit
    wp_steps; wp_jump
    have hdv' : decodeVarint c.bs = none := by rw [hbs_eq]; exact hdv
    have hres_n : c.res = none := by rw [hres_eq]; unfold mergeChain mergeLengthDelimited; simp [hdv']
    have hcp : E.chainMergeP c.mode c.depth .lengthDelimited ch c.bs = E.errP := by
      unfold ProtoMergeEnv.chainMergeP genDelimitedCost; simp [hdv']
    have hcs' : E.chainMergeS c.mode c.depth .lengthDelimited ch c.bs = E.errS := by
      unfold ProtoMergeEnv.chainMergeS genDelimitedCost; simp [hdv']
    rw [hcp] at hpa_in hpo; rw [hcs'] at hsa_in hso
    iMod (forget_res24_err_152 (c.ab 0) _ hpad8) with [h0lo h0hi h8 h16 u24] as hab0
    iMod (forget_u64_pair c.slicePtr _ _) with [hs0 hs1] as hsl
    iDestruct (prostDecodeErrLe_of_err0 E.Block 2 boxPtr) with [herr] as herr
    iApply (cm_exit_err_17 c 0 boxPtr ch (pa0 - E.err72P) (sa0 - E.err72S) hres_n (by omega) (by omega) (by omega)); iFrame

private theorem cm_entry_0
    (wt : WireType) (v0 v3 : BitVec 64) (ch : ProtoChainData) (pa0 sa0 : Nat)
    (hwt : v0.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hv3 : v3.truncate 32 = BitVec.ofNat 32 c.depth)
    (hd32 : c.depth < 2 ^ 32)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP)
    (hmks_cap : ch.messageKeys.length + c.bs.length ≤ E.lenCap)
    (hpa_in : E.chainMergeP c.mode c.depth wt ch c.bs ≤ pa0)
    (hsa_in : E.chainMergeS c.mode c.depth wt ch c.bs ≤ sa0)
    (hres_eq : c.res = mergeChain c.depth wt ch c.bs)
    (hpo : c.physOut ≤ pa0 - E.chainMergeP c.mode c.depth wt ch c.bs + E.errPushP)
    (hso : c.slotsOut ≤ sa0 - E.chainMergeS c.mode c.depth wt ch c.bs + E.errPushS) :
    (□ ctx ∗ (ptsToUninit (c.ab 0) 152 ∗ c.chain ch ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗ ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa0 sa0)) ⊢
    c.wp 0 [.i64 v0, .i64 c.chainPtr, .i64 c.bufPtrPtr, .i64 v3] := by
  have hbs_lt64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have hsum := E.err_sum_eq
  have hwt_and : BitVec.truncate 32 v0 &&& 0xff#32 = BitVec.ofNat 32 wt.toNat := by
    have h8 : (BitVec.truncate 32 v0 &&& 0xff#32).toNat = (v0.truncate 8).toNat := by
      simp [BitVec.toNat_and, BitVec.toNat_setWidth]
      rw [Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.mod_mod_of_dvd _ (by decide)]
    apply BitVec.eq_of_toNat_eq; rw [h8, hwt, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have : wt.toNat < 256 := by cases wt <;> decide
    omega
  iStart as [#hctx [hab0 [hch [hcur [hdata hheap]]]]]
  dsimp only [ProstBufCursorOwn, ptsToU64]
  iDestruct hcur as [%hcurP [hbp [hs0 hs1]]]
  obtain ⟨hbp8, hsl16, hbnd⟩ := hcurP
  wp_steps; rw [hwt_and]
  wp_branch hne2
  · have hwt_ne : wt ≠ .lengthDelimited := fun h => by subst h; simp [AtomSep.conditionHolds_NE_subPState, WireType.toNat] at hne2
    have hres_n : c.res = none := by rw [hres_eq]; unfold mergeChain mergeLengthDelimited; cases wt <;> simp at hwt_ne ⊢
    have hcp : E.chainMergeP c.mode c.depth wt ch c.bs = E.errP := by
      unfold ProtoMergeEnv.chainMergeP genDelimitedCost; cases wt <;> simp at hwt_ne ⊢
    have hcs : E.chainMergeS c.mode c.depth wt ch c.bs = E.errS := by
      unfold ProtoMergeEnv.chainMergeS genDelimitedCost; cases wt <;> simp at hwt_ne ⊢
    rw [hcp] at hpa_in hpo; rw [hcs] at hsa_in hso
    iMod (forget_u64_pair c.slicePtr _ _) with [hs0 hs1] as hsl
    iDestruct (u152_to_8_1_1_38_104 (c.ab 0)) with [hab0] as [u0 [u8 [u9 [u10 ha48]]]]
    iMaterialize u10 as ⟨%pad38, %hpad38, hpadMem⟩
    wp_steps; wp_jump; wp_steps; wp_jump
    let w : BitVec 64 := 4#64 &&& 281474976710655#64 ||| 9223372036854775808#64 ||| 2#64
    let kb : List (BitVec 8) := leBytes64 w ++ (BitVec.truncate 8 v0 :: BitVec.truncate 8 2#32 :: pad38)
    iDestruct (Entails.of_eq (ptsTo_join_wt_pad38 (c.ab 0) w (BitVec.truncate 8 v0) (BitVec.truncate 8 2#32) pad38 hpad38))
      with [u0 u8 u9 hpadMem] as hkbMem
    have hkw : ProstKindNonOwning kb :=
      prostKindNonOwning_of_word (k := 6) _ (by simp [hpad38]) (by decide) (by dsimp only [w, speTagBaseWord]; decide)
    iApply (cm_err_16 c ch kb pa0 sa0 hres_n (by simp [kb, leBytes64, hpad38]) hkw (by omega) (by omega)); iFrame
  · have hwt2 : wt = .lengthDelimited := by
      simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at hne2
      cases wt <;> first | rfl | simp [WireType.toNat] at hne2
    subst hwt2
    have hpa_ve : E.errP ≤ pa0 := by simp only [ProtoMergeEnv.chainMergeP, genDelimitedCost] at hpa_in; omega
    have hsa_ve : E.errS ≤ sa0 := by simp only [ProtoMergeEnv.chainMergeS, genDelimitedCost] at hsa_in; omega
    wp_steps
    wp_branch hlen0
    · have hbs0 : c.bs = [] := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff hbs_lt64).mp hlen0)
      have hres_n : c.res = none := by rw [hres_eq, hbs0]; rfl
      have hcp : E.chainMergeP c.mode c.depth .lengthDelimited ch c.bs = E.errP := by rw [hbs0]; rfl
      have hcs : E.chainMergeS c.mode c.depth .lengthDelimited ch c.bs = E.errS := by rw [hbs0]; rfl
      rw [hcp] at hpa_in hpo; rw [hcs] at hsa_in hso
      wp_steps; wp_jump
      iMod (forget_u64_pair c.slicePtr _ _) with [hs0 hs1] as hsl
      iApply (cm_err_15 c 1 _ ch pa0 sa0 hres_n (by decide)
        (by dsimp only [speTagBaseWord]; decide) (by omega) (by omega)); iFrame
    · have hne : c.bs ≠ [] := fun h0 => by simp [h0] at hlen0
      have hv3_zext : (BitVec.zeroExtend 64 (BitVec.truncate 32 v3)).truncate 32 = BitVec.ofNat 32 c.depth := by
        rw [← hv3]; apply BitVec.eq_of_toNat_eq; simp
      rcases hbs_eq : c.bs with _ | ⟨b0, rest⟩
      · exact absurd hbs_eq hne
      have hne' : b0 :: rest ≠ [] := List.cons_ne_nil _ _
      have hcur_le' : (b0 :: rest).length ≤ c.bs.length := by rw [hbs_eq]
      have hdrop' : b0 :: rest = c.bs.drop (c.bs.length - (b0 :: rest).length) := by simp [hbs_eq]
      have hafter_sublen := fun (subLen : BitVec 64) (cur1 : List (BitVec 8)) (v3' : BitVec 64) =>
        cm_entry_after_13 c ch pa0 sa0 subLen v3' cur1 hd32 hbs_cap hbnd hmks_cap hpa_in hsa_in hres_eq hpo hso
      have hslice_sub := fun hsafe =>
        cm_entry_slice_8 c v3 ch pa0 sa0 b0 rest hv3 hd32 hbs_cap hbp8 hsl16 hbnd hmks_cap hpa_in hsa_in hres_eq hpo hso hbs_eq hsafe
      have hcons_bs : ptsTo c.dataPtr c.dq (b0 :: rest) = (ptsTo c.dataPtr c.dq [b0] ∗ ptsTo (c.dataPtr + 1#64) c.dq rest) := by
        simpa [ptsToU8] using ptsTo_cons_u8 (p := c.dataPtr) (dq := c.dq) (b := b0) (tail := rest) (by rw [← hbs_eq]; exact hbnd)
      simp only [hbs_eq, List.length_cons] at hbs_lt64 ⊢
      iDestruct (Entails.of_eq hcons_bs) with [hdata] as [hb0 hpost]
      wp_steps
      iDestruct (Entails.of_eq hcons_bs.symm) with [hb0 hpost] as hdata
      wp_branch hmsb
      · wp_steps
        wp_branch hhi10
        · have h11 : 11 ≤ (b0 :: rest).length := by
            have h' : 10 < (BitVec.ofNat 64 (rest.length + 1)).toNat := by
              simpa [AtomSep.conditionHolds_HI_subPState, BitVec.lt_def] using hhi10
            rw [ofNat64_toNat hbs_lt64] at h'; simp; omega
          iApply (hslice_sub (Or.inl h11)); iFrame
        · have hlast_bs := ptsTo_focus_cur_last c.dataPtr c.dq c.bs (b0 :: rest) hne' hcur_le' hdrop' (by rw [hbs_eq]; exact hbs_lt64)
          simp only [hbs_eq, List.length_cons, Nat.sub_self, BitVec.add_zero] at hlast_bs
          iDestruct (Entails.of_eq hlast_bs) with [hdata] as [hpreL hlastB]
          wp_steps
          rw [show c.dataPtr + BitVec.ofNat 64 (rest.length + 1 + 18446744073709551615) =
              c.dataPtr + BitVec.ofNat 64 (rest.length + 1) + 0xffffffffffffffff#64 by
            simp only [BitVec.ofNat_add, BitVec.add_assoc]]
          iDestruct (Entails.of_eq hlast_bs.symm) with [hpreL hlastB] as hdata
          wp_branch hlast31
          · have hcur_pack := pack_cursor_u64 hbp8 hsl16 (cur := b0 :: rest) (by rw [← hbs_eq]; exact hbnd)
            simp only [List.length_cons] at hcur_pack
            iDestruct (hcur_pack) with [hbp hs0 hs1] as hcur
            wp_steps
            v2_call_c c.mcs 0 g1 g2
              (uSubDecodeVarintSlowSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.errP E.errS E.err72P E.err72S
                c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs (b0 :: rest) pa0 sa0)
              (E.sub_decode_varint_slow_ok c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs (b0 :: rest) pa0 sa0)
              stack (dsimp only [uSubDecodeVarintSlowSpec]; exact c.stk_slow)
            dsimp only [uSubDecodeVarintSlowSpec]
            iSplitL [hcur hdata hheap]
            · iSplit; · exact ⟨rfl, hcur_le', hdrop', hbs_cap, hbnd, hpa_ve, hsa_ve⟩
              simp only [hbs_eq, Nat.sub_self, BitVec.add_zero]; iFrame
            iIntros %r0 %r1 hslowPost
            cases hdv : decodeVarint (b0 :: rest) with
            | some p =>
              rcases p with ⟨subLen, cur1⟩; dsimp only
              iDestruct hslowPost as [%hsP [hcur1 [hdata hheap]]]
              obtain ⟨hr0, hr1, hcur1_le, hcur1_drop⟩ := hsP; subst hr0; rw [hr1]
              wp_steps
              wp_branch hbit; swap; · exfalso; simp at hbit
              iApply (hafter_sublen subLen cur1 _ (by rw [← hv3_zext]; apply BitVec.eq_of_toNat_eq; simp)
                (by rw [hbs_eq]; exact hdv) hcur1_le hcur1_drop); iFrame
            | none =>
              dsimp only; iDestruct hslowPost as [%hsP [hbp [hslRef [hdata [herr hheap]]]]]
              obtain ⟨hr0, hr1_nz⟩ := hsP; subst hr0
              wp_steps
              wp_branch hbit; · exfalso; simp at hbit
              wp_jump
              have hdv' : decodeVarint c.bs = none := by rw [hbs_eq]; exact hdv
              have hres_n : c.res = none := by rw [hres_eq]; unfold mergeChain mergeLengthDelimited; simp [hdv']
              have hcp : E.chainMergeP c.mode c.depth .lengthDelimited ch c.bs = E.errP := by
                unfold ProtoMergeEnv.chainMergeP genDelimitedCost; simp [hdv']
              have hcs' : E.chainMergeS c.mode c.depth .lengthDelimited ch c.bs = E.errS := by
                unfold ProtoMergeEnv.chainMergeS genDelimitedCost; simp [hdv']
              rw [hcp] at hpa_in hpo; rw [hcs'] at hsa_in hso
              iMod (forget_sliceRef _ _ _) with [hslRef] as hsl
              iDestruct (prostDecodeErrLe_of_err0 E.Block 2 r1) with [herr] as herr
              dsimp only [ptsToU64]
              iApply (cm_exit_err_17 c 0 r1 ch (pa0 - E.err72P) (sa0 - E.err72S) hres_n (by omega) (by omega) (by omega)); iFrame
          · have hb7 := lsb7_false_of_sext32_zext64_lsb31_false ((b0 :: rest).getLast hne') (by simpa using hlast31)
            iApply (hslice_sub (Or.inr hb7)); iFrame
      · have hdv := decodeVarint_fast1 (rest := rest) (by simpa using hmsb)
        obtain ⟨hr_le, hr_drop, hcur_adv⟩ := fast1_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le' hdrop'
        wp_steps; wp_jump; wp_steps; wp_jump
        have hcur_adv' : (ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗
            ptsTo c.slicePtr .full (leBytes64 (c.dataPtr + 1#64)) ∗
            ptsTo (c.slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (rest.length + 1) - 1#64))) ⊢
            c.cur rest := by
          have h := hcur_adv
          dsimp only [CMCtx.cur, ptsToU64] at h ⊢
          simp only [hbs_eq, List.length_cons, Nat.sub_self, Nat.zero_add] at h ⊢
          exact h
        iDestruct (hcur_adv') with [hbp hs0 hs1] as hcur1
        iApply (hafter_sublen (b0.signExtend 64) rest v3 hv3 (by rw [hbs_eq]; exact hdv) hr_le hr_drop); iFrame

end CMProofs

public section

/-- Strengthened `Chain::merge` `AbiSpec` retaining the unused outer `mallocPhysCost 128` /
`mallocSlotsCost 128` slack so `P029` `tag = 6` (`sender_chain`) can push `"SessionStructure"`
within `ssMergeFieldPhys = chainMergePhys`. -/
@[expose] def chainMergePlus128Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 256 + chainMergeSubStack depth m
  pre := (chainMergeSpec m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail).pre
  post := fun _ rb' =>
    match mergeChain depth wt ch bs with
    | some (ch', bs') =>
      ∃ₛ pa sa : Nat,
        ⌜rb'.x0 = 0#64 ∧
          (physAvail - chainMergePhys depth wt ch bs) + mallocPhysCost 128 ≤ pa ∧
          (slotsAvail - chainMergeSlots depth wt ch bs) + mallocSlotsCost 128 ≤ sa⌝ ∗
        ProtoChainOwn m.Block chainPtr .full ch' ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
        ptsTo dataPtr dq bs ∗
        m.Heap pa sa
    | none =>
      ∃ₛ chErr : ProtoChainData, ∃ₛ pa sa : Nat,
        ⌜(physAvail - chainMergePhys depth wt ch bs) + mallocPhysCost 128 ≤ pa ∧
          (slotsAvail - chainMergeSlots depth wt ch bs) + mallocSlotsCost 128 ≤ sa⌝ ∗
        ProtoChainOwn m.Block chainPtr .full chErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗
        ProstDecodeErrLeOwn m.Block 2 rb'.x0 ∗
        m.Heap pa sa

#derive_abi_frames chainMergePlus128Spec

/-- Unified `AbiCallOk` for `prost::encoding::message::merge::<Chain, &mut &[u8]>` (`P031`, `634i`)
parameterized by `ProtoMergeEnv` and `ChainCapMode`. -/
theorem chain_merge_unified_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode)
    (wt : WireType) (depth : Nat) (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr chainMergeAtom.id) ctx
      (uChainMergeSpec E mode wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail) := by
  by_cases hd2 : 2 ≤ depth
  · have hven : ctx ⊢ AtomVeneersLoaded chainMergeAtom pl :=
      Entails.trans (AtomSep.affine_elim ctx)
        (atomVeneersLoaded_of_noVeneers (fun off => hpl.no_veneers chainMergeAtom.id off))
    let physOut := (physAvail - E.chainMergeP mode depth wt ch bs) + E.errPushP
    let slotsOut := (slotsAvail - E.chainMergeS mode depth wt ch bs) + E.errPushS
    let callSpec : CallSpec :=
      { sig := { argLocs := g4, retLocs := g1, stackNeed := 256 + E.chainSubStack depth }
        pre := fun args =>
          ⌜(CallSpec.a64 args 0).truncate 8 = BitVec.ofNat 8 wt.toNat ∧
            CallSpec.a64 args 1 = chainPtr ∧ CallSpec.a64 args 2 = bufPtrPtr ∧
            (CallSpec.a64 args 3).truncate 32 = BitVec.ofNat 32 depth ∧
            2 ≤ depth ∧ depth < 2 ^ 32 ∧
            bs.length ≤ E.lenCap ∧ ch.messageKeys.length + bs.length ≤ E.lenCap ∧
            E.chainMergeP mode depth wt ch bs ≤ physAvail ∧ E.chainMergeS mode depth wt ch bs ≤ slotsAvail⌝ ∗
          ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
          ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
          ptsTo dataPtr dq bs ∗
          E.Heap physAvail slotsAvail
        post := fun _ rets =>
          match mergeChain depth wt ch bs with
          | some (ch', bs') =>
            ⌜CallSpec.a64 rets 0 = 0#64⌝ ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch' ∗
            ProstBufCursorOwn bufPtrPtr slicePtr
              (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
            ptsTo dataPtr dq bs ∗ E.Heap physOut slotsOut
          | none =>
            ∃ₛ chErr : ProtoChainData, ProtoChainOwn E.Block chainPtr .full chErr ∗
              ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
              ProstDecodeErrLeOwn E.Block 2 (CallSpec.a64 rets 0) ∗ E.ErrHeap 1 physOut slotsOut }
    have hfn : ctx ⊢ FnSpecAt onExit (pl.atomAddr chainMergeAtom.id) callSpec := by
      refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack
        chainMergeAtom chainMergeMachCFG chainMergeHints chainMergeIR
        callSpec (E.chainSubStack depth) hcode hven chainMerge_decompiled ?_
        (hstack := rfl)
        (hnoGot := p031_noGot) (hentry0 := p031_entry0)
        (hnonnull := FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
        (hchkShape := p031_chkShape)
        (hstrong := by decide +kernel)
      intro allocaBase args hab hmatch
      dsimp only [VDec.V2.ArgsMatchSig, VDec.V2.ArgsMatchLocs, callSpec, g4] at hmatch
      rcases args with _ | ⟨v0, args1⟩; · exact False.elim hmatch
      cases v0 with | i64 a0 => _ | _ => exact False.elim hmatch.1
      rcases args1 with _ | ⟨v1, args2⟩; · exact False.elim hmatch.2
      cases v1 with | i64 a1 => _ | _ => exact False.elim hmatch.2.1
      rcases args2 with _ | ⟨v2, args3⟩; · exact False.elim hmatch.2.2
      cases v2 with | i64 a2 => _ | _ => exact False.elim hmatch.2.2.1
      rcases args3 with _ | ⟨v3, args4⟩; · exact False.elim hmatch.2.2.2
      cases v3 with | i64 a3 => _ | _ => exact False.elim hmatch.2.2.2.1
      rcases args4 with _ | ⟨_, _⟩; swap; · exact False.elim hmatch.2.2.2.2
      clear hmatch
      rw [p031_allocas] at hab
      rw [p031_allocas, p031_entry]
      dsimp only [VDec.IR.allocasUninit, callSpec, CallSpec.a64, CallSpec.listGetD, AbiVal.as64,
        VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map]
      have hab0 : (allocaBase 0).toNat + 152 ≤ Arm64.USER_VA_LIMIT := (hab 0 152 rfl).2
      iStart as [#hctx [[%hpre [hch [hcur [hdata hheap]]]] [habM hemp]]]
      iClear hemp
      obtain ⟨hwt, ha1, ha2, ha3, _, hd32, hbs_ecap, hmks_cap, hpa_in, hsa_in⟩ := hpre
      have hbs_cap : bs.length ≤ PROTO_LEN_CAP := Nat.le_trans hbs_ecap E.lenCap_le
      subst a1 a2
      let c : CMCtx E :=
        { ab := allocaBase, hab := hab0, mode, depth, hd2, hd32, chainPtr, bufPtrPtr, slicePtr, dataPtr, dq, bs,
          res := mergeChain depth wt ch bs, physOut, slotsOut, hpl, hrt }
      have hpost_ent : ∀ rv, c.retPost rv ⊢
          (callSpec.post (VDec.V2.abiValsOfVals [.i64 a0, .i64 chainPtr, .i64 bufPtrPtr, .i64 a3])
            (VDec.V2.abiValsOfVals rv) ∗ (ptsToUninit (allocaBase 0) 152 ∗ emp)) := fun rv => by
        dsimp only [CMCtx.retPost, callSpec, c]
        iStart as [⟨%ret0, %hrv, hbody⟩ hu]; subst hrv
        dsimp only [VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
          CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
        iSplitL [hbody]; · iExact hbody
        iSplitL [hu]; · iExact hu
        iPureIntro
      have htail_ent : ∀ rv, CMCtx.tailPost rv ⊢
          callSpec.post (VDec.V2.abiValsOfVals [.i64 a0, .i64 chainPtr, .i64 bufPtrPtr, .i64 a3])
            (VDec.V2.abiValsOfVals rv) := fun _ => by
        dsimp only [CMCtx.tailPost]; iStart as %hf; exact False.elim hf
      iApply (wpBlock_mono_post hpost_ent htail_ent 0 _)
      iApply (cm_entry_0 c wt a0 a3 ch physAvail slotsAvail hwt ha3 hd32 hbs_cap hmks_cap
        hpa_in hsa_in rfl (Nat.le_refl _) (Nat.le_refl _))
      iFrame
    refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) ?_ ?_ hfn
    · intro rb; dsimp only [callSpec, uChainMergeSpec, CallSig.readArgs,
        CallSpec.a64, CallSpec.listGetD, AbiVal.as64, g4, List.map, RegLoc.read, AtomSep.ABI.V2.readGpr8]
      exact Entails.rfl
    · intro _ rb' _hcs; dsimp only [callSpec, uChainMergeSpec, CallSig.readRets,
        CallSpec.a64, CallSpec.listGetD, AbiVal.as64, g1, List.map, RegLoc.read, AtomSep.ABI.V2.readGpr8, physOut, slotsOut]
      exact Entails.rfl
  · apply AbiCallOk.of_exact_stack; intro rb _
    refine Reaches.mono_pre (by dsimp only [uChainMergeSpec]; sep_perm :
      _ ⊢ ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = chainPtr ∧ rb.x2 = bufPtrPtr ∧
        rb.x3.truncate 32 = BitVec.ofNat 32 depth ∧ 2 ≤ depth ∧ depth < 2 ^ 32 ∧
        bs.length ≤ E.lenCap ∧ ch.messageKeys.length + bs.length ≤ E.lenCap ∧
        E.chainMergeP mode depth wt ch bs ≤ physAvail ∧ E.chainMergeS mode depth wt ch bs ≤ slotsAvail⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (256 + E.chainSubStack depth) ∗
        ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
        ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ E.Heap physAvail slotsAvail)) ?_
    exact Reaches.pure_left fun h => absurd h.2.2.2.2.1 hd2

theorem chain_merge_plus128_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (wt : WireType) (depth : Nat) (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolMergeExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr chainMergeAtom.id) ctx
      (chainMergePlus128Spec m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail) := by
  let E := ProtoMergeEnv.ofMallocng m hext hpl halloc hrt hm
  have hP := ofMallocng_chainMergeP_eq m hext hpl halloc hrt hm .any depth wt ch bs
  have hS := ofMallocng_chainMergeS_eq m hext hpl halloc hrt hm .any depth wt ch bs
  have hStk := E.chainSubStack_eq_of_stacks m depth rfl rfl rfl
  refine AbiCallOk.conseq
    (spec := uChainMergeSpec E .any wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail)
    (by dsimp only [uChainMergeSpec, chainMergePlus128Spec]; omega) (fun rb => ?_) (fun _ rb' => ?_)
    (chain_merge_unified_ok E .any wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail hpl hcode hrt)
  · dsimp only [chainMergePlus128Spec, chainMergeSpec, uChainMergeSpec, E]; rw [hP, hS]; exact Entails.rfl
  · dsimp only [uChainMergeSpec, chainMergePlus128Spec, E]; rw [hP, hS]
    cases mergeChain depth wt ch bs with
    | some p =>
      rcases p with ⟨ch', bs'⟩; dsimp only; refine pure_sepConj_elim_left fun hr0 => ?_
      refine Entails.trans ?_ (sepExists_intro _ ((physAvail - chainMergePhys depth wt ch bs) + mallocPhysCost 128))
      refine Entails.trans ?_ (sepExists_intro _ ((slotsAvail - chainMergeSlots depth wt ch bs) + mallocSlotsCost 128))
      exact pure_sepConj_intro_left ⟨hr0, Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl
    | none =>
      dsimp only [ProtoMergeEnv.ofMallocng]; refine sepExists_mono fun chErr => ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ((∃ₛ pa sa : Nat, ⌜(physAvail - chainMergePhys depth wt ch bs) + mallocPhysCost 128 ≤ pa ∧
            (slotsAvail - chainMergeSlots depth wt ch bs) + mallocSlotsCost 128 ≤ sa⌝ ∗ m.Heap pa sa) ∗
         (ProtoChainOwn m.Block chainPtr .full chErr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErrLeOwn m.Block 2 rb'.x0))) ?_
      rw [sepExists_sepConj_left]; refine sepExists_mono fun pa => ?_
      rw [sepExists_sepConj_left]; refine sepExists_mono fun sa => ?_; sep_perm

/-- Top-level `AbiCallOk` for `prost::encoding::message::merge::<Chain, &mut &[u8]>` (`P031`, `634i`). -/
theorem chain_merge_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (wt : WireType) (depth : Nat) (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolMergeExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr chainMergeAtom.id) ctx
      (chainMergeSpec m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail) := by
  refine AbiCallOk.conseq
    (spec := chainMergePlus128Spec m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (chain_merge_plus128_ok m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail hpl hcode halloc hrt hm hext)
  dsimp only [chainMergePlus128Spec, chainMergeSpec]
  cases mergeChain depth wt ch bs with
  | some _ =>
    exact sepExists_mono fun _ => sepExists_mono fun _ =>
      pure_sepConj_elim_left fun ⟨hr0, hp, hs⟩ => pure_sepConj_intro_left ⟨hr0, by omega, by omega⟩ Entails.rfl
  | none =>
    exact sepExists_mono fun _ => sepExists_mono fun _ => sepExists_mono fun _ =>
      pure_sepConj_elim_left fun ⟨hp, hs⟩ => pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

end

end LibsignalBinary.Proofs.Protocol.SessionMerge3
