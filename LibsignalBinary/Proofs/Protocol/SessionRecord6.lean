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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord6d -- proof-setup: allow-public-import
import ProofLib.IPM
import ProofLib.VDec.V2
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.SessionRecordDeserDecomp
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.SessionMerge1
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.SessionMerge3a
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
import LibsignalBinary.Proofs.Protocol.SessionRecord2
import LibsignalBinary.Proofs.Protocol.SessionRecord2b
import LibsignalBinary.Proofs.Protocol.SessionRecord2c
import LibsignalBinary.Proofs.Protocol.SessionRecord4a
import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs
import GeneratedLean.ProtocolAtoms

/-!
# `SessionRecord::deserialize` Top-Level Proofs (`P055`, `Protocol.SessionRecord6`)

Completes the `0-sorry` proof of `SessionRecord::deserialize` (`P055`, `378` insns) via
`ProofLib.VDec.V2` (`GeneratedLean.VDec.SessionRecordDeserDecomp`):
- `session_record_deserialize_unified_atom_ok`: parameterized over any `RecordDeserEnv`;
- `session_record_deserialize_gen_atom_ok` & `session_record_deserialize_gen_sym_ok`:
  parameterized over `RecordDeserCodecs`;
- `session_record_deserialize_atom_ok` & `session_record_deserialize_sym_ok`:
  stateless specialization for `ProtocolSessionRecordCodecs` with `AbiSpec` `100%` `rfl`-identical
  to `Cli.StoresSpecs.sessionRecordDeserializeSpec`
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.SessionRecord6

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac MachineRegs StackBelow SepProp SepPersistent Entails Reaches
  regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
  pure_sepConj_intro_left sepExists_intro sepConj_assoc emp_sepConj sepConj_emp
  sepConj_mono_left sepConj_mono_right sepConj_left_comm pers_eq_self pers_dup_box
  sepConj_mono
)
open AtomSep.ABI.V2 (
  AbiVal CallSig CallSpec FnSpecAt RegLoc fnSpecAt_of_abiCallOk_ofAbiSpec abiCallOk_of_fnSpecAt
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey mergeBytes)
open LibsignalBinary.Proofs.Runtime.Defs (rawVecGrowOne24Cap)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolSessionCoreCtx ProtocolMergedRoCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord ProstKindNonOwning ProstStackEntry
  RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  SliceRefOwn prostDecodeErrorFromCallSpec prostDecodeErrorPushCallSpec
  prostPushPhysAfter prostPushSlotsAfter
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec dropGlueSessionStructureSpec dropGlueDecodeErrorBoxSpec
  drop_glue_session_structure_atom_ok drop_glue_decode_error_box_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp pack_rustVecU8Src ptsToU64_pair_eq memcpy_in_rt ofNat64_toNat
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (dealloc_no_refund_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (
  PROTO_LEN_CAP emptySessionData decodeSubmessageLoop mergeLengthDelimited
  mergeSessionStructureField skipUnknownAt
  varintErrPhys varintErrSlots bytesFieldPhys bytesFieldSlots
  ssMergeFieldPhys ssMergeFieldSlots
  mergeBytes_some_drop skipField_some_drop mergeLengthDelimited_some_drop
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (
  ProstDecodeErrLeOwn ssMaxVecLen mergeSessionStructureField_some_drop
  decodeVarint_fast1 prostDecodeErrLe_of_err0 prostDecodeErrLe_peek_nz
  prostDecodeErrLe_to_box4 prostPushBudget_of_errLe prostKindNonOwning_of_word
  ptsTo_split_at_drop drop_chain
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  chainMergeSubStack ofNat64_eq_zero_iff
  prostDecodeErrLe_of_inner0 prostDecodeErrLe_after_push
  decodeKey_none_of_hi32 decodeKey_none_of_wt_ge6 decodeKey_none_of_tag0 decodeKey_some_of_valid
)
open LibsignalBinary.Proofs.Protocol.SessionMerge3a (decodeVarint_len_drop)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (proto_cap_lt64)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  FILE_CAP sessionRecordDeserializeSym sessionRecordDeserializeAtom
  SessionRecordDeserResultOwn sessDec mergeRecordField
  grow24Phys grow24Slots recordFieldPhys recordFieldSlots
  recordDecodePhys recordDecodeSlots ProtocolSessionRecordCodecs
  reloc_sessionRecordRaw rustVecU8SliceOwn_append
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2 (mul24_madd_eq mul24_shl_eq)
open LibsignalBinary.Proofs.Protocol.SessionRecord2b (vecU8Slice_to_raw vecU8Slice_of_raw)
open LibsignalBinary.Proofs.Protocol.SessionRecord2c (
  SessionTail320Own reloc_sessionTail320 sessionStructure_eq_head_tail320
)
open LibsignalBinary.Proofs.Protocol.SessionRecord4a (pack_empty_session_structure)
open LibsignalBinary.Proofs.Protocol.SessionRecord6a (
  sessionRecordDeserializeSpec sessDeserSubStack sessDeserStackNeed sessDeserSubStack_bounds
  RecordDeserCodecs recordFieldGenPhys recordFieldGenSlots recordDecodeGenPhys recordDecodeGenSlots
  cst16_off250_extract cst16_off250_le128 cst16_off260_extract cst16_off260_le128
  pack_deser_err_result
)
open LibsignalBinary.Proofs.Protocol.SessionRecord6d (
  grow24_file_cap_bounds uSsMergeField99Spec uGrow24FreshSpec uGrow24ReallocSpec
  RecordDeserEnv ofCodecs_Heap ofCodecs_floorP ofCodecs_floorS
  ofCodecs_recordDecodeP_eq ofCodecs_recordDecodeS_eq
)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  uSubDecodeVarintSliceSpec uSubDecodeVarintSlowSpec uSubBytesMergeSpec uSubSkipFieldSpec
  genLoopCost genDelimitedCost
)
open LibsignalBinary.Generated.Protocol (
  cst16_off250Atom cst16_off250AtomId cst16_off260Atom cst16_off260AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_181AtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCslxaXlBbp2xk_5prost5error11DecodeErrorECsaH01afIOROt_18libsignal_protocolAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureEBGAtomId
  rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECsaH01afIOROt_18libsignal_protocolAtomId
  rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECsaH01afIOROt_18libsignal_protocolAtomId
  rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message11merge_fieldQRShEBaAtomId
  rNvNtNtCslxaXlBbp2xk_5prost8encoding6varint19decode_varint_sliceAtomId
)
open VDec.IR (AllocaId AllocaBaseBoundsMod16Ok Val allocasUninit)
open VDec.Lift (FrameLayout)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open VDec.V2 (wpBlock)
open GeneratedLean.VDec.SessionRecordDeserDecomp (
  sessionRecordDeserMachCFG sessionRecordDeserHints sessionRecordDeserIR
  sessionRecordDeser_decompiled
)

attribute [local irreducible] sessDeserSubStack chainMergeSubStack

/-! ## 1. O(1) V2 CallCfg, `Mod16` Lift Bridge, Context, & Pure Helpers -/

private abbrev g0 : List RegLoc := []
private abbrev g1 : List RegLoc := [.x 0]
private abbrev g2 : List RegLoc := [.x 0, .x 1]
private abbrev g3 : List RegLoc := [.x 0, .x 1, .x 2]
private abbrev g4 : List RegLoc := [.x 0, .x 1, .x 2, .x 3]
private abbrev g5 : List RegLoc := [.x 0, .x 1, .x 2, .x 3, .x 4]
private abbrev gs2 : List RegLoc := [.sret, .x 0, .x 1]

private abbrev p055Cfg (pl : LinkPlacement) (mcs : Nat) : VDec.V2.CallCfg :=
  VDec.V2.CallCfg.ofFn pl sessionRecordDeserMachCFG sessionRecordDeserHints mcs .sysv

private abbrev p055StaticCfg : VDec.V2.CallCfg :=
  { symAddr := fun _ => 0#64
    symSig? := VDec.V2.symSigOfSigs sessionRecordDeserMachCFG.symSigs
    maxCalleeStack := 0, maxTailStack := 0
    sretSyms := sessionRecordDeserMachCFG.sretSyms
    retCount := sessionRecordDeserHints.retRegs.length
    symSimdSig := VDec.Lift.symSimdSigOf sessionRecordDeserMachCFG.symSimdSigs
    vretCount := sessionRecordDeserHints.retVRegs.length }

private abbrev p055Target (pl : LinkPlacement) (sym : Nat) : BitVec 64 :=
  match sessionRecordDeserMachCFG.symSigs[sym]? with
  | some (.sym s _, _, _) => pl.symAddr s
  | some (.atom id _, _, _) => pl.atomAddr id
  | none => 0#64

private theorem p055_checkCall (pl : LinkPlacement) (mcs : Nat) {sym st : Nat} {aLocs rLocs : List RegLoc}
    (h0 : p055StaticCfg.checkCall (some sym) aLocs.length rLocs.length
      { argLocs := aLocs, retLocs := rLocs, stackNeed := 0 } false 0 0 = true)
    (hle : st ≤ mcs) :
    VDec.V2.arm64V2Arch.checkCall (p055Cfg pl mcs) (some sym) aLocs.length rLocs.length
      { argLocs := aLocs, retLocs := rLocs, stackNeed := st } false 0 0 = true := by
  dsimp only [VDec.V2.arm64V2Arch, p055Cfg, p055StaticCfg, VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall, CallSig.fitsCall] at h0 ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0 ⊢
  exact ⟨h0.1, ⟨⟨h0.2.1.1, hle⟩, h0.2.2⟩⟩

set_option hygiene false in
local macro "v2_call_c" mcs:term:max sym:num aLocs:ident rLocs:ident abi:term:max hok:term:max " stack " hst:tactic : tactic => `(tactic| (
  have hle_tmp : ($abi).stackNeed ≤ $mcs := ?_
  swap
  $hst
  have hchk_tmp := p055_checkCall pl $mcs (sym := $sym) (aLocs := $aLocs) (rLocs := $rLocs) (st := ($abi).stackNeed) (by decide) hle_tmp
  have hcal_spec_tmp : _ ⊢ FnSpecAt onExit (p055Target pl $sym)
      (CallSpec.ofAbiSpec { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $abi) :=
    fnSpecAt_of_abiCallOk_ofAbiSpec (onExit := onExit) { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $hok
  dsimp only [p055Target, sessionRecordDeserMachCFG] at hcal_spec_tmp
  iDestruct (hcal_spec_tmp) with [#hctx] as #hcal_tmp
  wp_call (CallSpec.ofAbiSpec { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $abi)
  clear hle_tmp hchk_tmp hcal_spec_tmp
  dsimp only [CallSpec.ofAbiSpec, g0, g1, g2, g3, g4, g5, gs2, CallSig.regsOfVals, RegLoc.write, AbiVal.as64, AtomSep.ABI.V2.writeGpr8]))

set_option hygiene false in
local macro "p055_memcpy" hpl:term:max hrt:term:max bs:ident hlen:term:max dst:term:max src:term:max hdst:term:max hsrc:term:max hd:ident hs:ident : tactic => `(tactic| (
  v2_call_c (sessDeserSubStack m) 5 g3 g1 (memcpyUninitSpec .full $bs) (memcpy_in_rt .full $bs $hpl $hrt)
    stack (exact Nat.zero_le _)
  dsimp only [memcpyUninitSpec]
  iSplitL [$hd $hs]
  · iSplit; · exact ⟨by change ($bs).length = _; exact $hlen, $hdst, $hsrc⟩
    change AtomSep.IPM.EnvsEntails _ _ (ptsToUninit $dst _ ∗ ptsTo $src .full $bs)
    iFrame
  iIntros %_rmc [$hd:ident [$hs:ident %_hmc]]))

-- Shared proof for prost's `decode_varint_slice` into `ab0+1408` (`b41`, `b31`, `b6`).
set_option hygiene false in
local macro "p055_varint_slice" curV:ident hne:ident hle:ident hdrop:ident herr_none:tactic hstep_some:tactic hcont_some:tactic : tactic => `(tactic| (
  iDestruct (p055_u368_split_24_344 (c.ab 0)) with [ha1408] as [h1408_24 h1432]
  iDestruct (Entails.rfl) with [ha0 ha16 hrec h1432 hbp hs0 hs1 ha1784 hsret] as hfr
  wp_steps
  v2_call_c (sessDeserSubStack m) 11 g3 g0
    (uSubDecodeVarintSliceSpec R.Heap m.Block R.ErrHeap m.mallocStackNeed R.errP R.errS R.err72P R.err72S
      (c.ab 0 + 1408#64) c.slicePtr c.dqSlice c.bs $curV paCur saCur)
    (R.sub_decode_varint_slice_ok (c.ab 0 + 1408#64) c.slicePtr c.dqSlice c.bs $curV paCur saCur)
    stack (dsimp only [uSubDecodeVarintSliceSpec]; exact hb.2.2.2.2.2.1)
  dsimp only [uSubDecodeVarintSliceSpec]
  iSplitL [h1408_24 hslice hheap]
  · iSplit; · exact ⟨rfl, rfl, rfl, ⟨$hne, hcond⟩, $hle, $hdrop, hbs_cap, hb1408_24, hbnd, herrP_le, herrS_le⟩
    iFrame
  iIntros hdvPost
  iDestruct hfr as [ha0 ha16 hrec h1432 hbp hs0 hs1 ha1784 hsret]
  cases hdv : decodeVarint $curV with
  | none =>
    dsimp only
    iDestruct hdvPost as ⟨%errBox, %pad8, %hePure, h1408, h1416, h1424, herr, hslice, hheap⟩
    obtain ⟨hpad8, _⟩ := hePure
    rw [show (c.ab 0 + 1408#64) + 8#64 = c.ab 0 + 1416#64 by bv_omega,
        show (c.ab 0 + 1408#64) + 16#64 = c.ab 0 + 1424#64 by bv_omega]
    dsimp only [ptsToU64]
    iDestruct (Entails.of_eq (ptsToU64_1_split32 (c.ab 0 + 1408#64))) with [h1408] as [h1408lo h1408hi]
    wp_steps
    rw [show c.ab 0 + BitVec.ofNat 64 (1408 + 4) = (c.ab 0 + 1408#64) + 4#64 by bv_omega]
    iDestruct (Entails.of_eq (ptsToU64_1_split32 (c.ab 0 + 1408#64)).symm) with [h1408lo h1408hi] as h1408
    $herr_none
  | some p =>
    rcases p with ⟨vOut, curNext⟩; dsimp only
    iDestruct hdvPost as [h1408 [h1416 [h1424 [hslice hheap]]]]
    obtain ⟨_, hcurN_lt, hcurN_drop1⟩ := decodeVarint_len_drop hdv
    have hcurN_le : curNext.length ≤ c.bs.length := by omega
    have hcurN_drop : curNext = c.bs.drop (c.bs.length - curNext.length) :=
      (drop_chain $hle $hdrop (by omega) hcurN_drop1).2
    rw [show (c.ab 0 + 1408#64) + 8#64 = c.ab 0 + 1416#64 by bv_omega,
        show (c.ab 0 + 1408#64) + 16#64 = c.ab 0 + 1424#64 by bv_omega]
    dsimp only [ptsToU64]
    iDestruct (Entails.of_eq (ptsToU64_0_split32 (c.ab 0 + 1408#64))) with [h1408] as [h1408lo h1408hi]
    wp_steps
    rw [show c.ab 0 + BitVec.ofNat 64 (1408 + 4) = (c.ab 0 + 1408#64) + 4#64 by bv_omega]
    iDestruct (Entails.of_eq (ptsToU64_0_split32 (c.ab 0 + 1408#64)).symm) with [h1408lo h1408hi] as h1408
    wp_branch hb0; · exfalso; simp at hb0
    wp_steps
    try rw [show BitVec.ofNat 64 (1024 + 8) = 1032#64 from rfl]
    wp_branch hcc
    · exfalso
      have hlt : (BitVec.ofNat 64 ($curV).length).toNat < (BitVec.ofNat 64 (($curV).length - curNext.length)).toNat := by
        simpa [AtomSep.conditionHolds_CC_subPState, BitVec.lt_def] using hcc
      rw [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at hlt; omega
    · $hstep_some
      rw [show c.bs.length - ($curV).length + (($curV).length - curNext.length) = c.bs.length - curNext.length by omega,
          cursor_sub_len_eq $curV curNext (by omega) (by omega)]
      iMod (p055_forget_u368_words3 (c.ab 0) _ _ _) with [h1408 h1416 h1424 h1432] as ha1408
      have hcurN_bnd := p055_cur_tail_bound hbnd (cur := curNext) (by omega)
      $hcont_some))

-- Shared proof for prost's 3-path varint decoder (fast 1-byte / slice / slow) in `P055` (`b36`, `b17`, `b2`).
set_option hygiene false in
local macro "p055_varint_3path" hjoin:ident hne:ident hle:ident hdrop:ident hbndC:ident herr_slow:tactic hcont_slow:tactic hfast_step:tactic hcont_fast:tactic : tactic => `(tactic| (
  have hhead := ptsTo_focus_cur_head c.slicePtr c.dqSlice c.bs rest b0 hbnd $hle $hdrop
  iDestruct (Entails.of_eq hhead) with [hslice] as [hpreB [hb0 hpostB]]
  wp_steps
  rw [show c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest).length + 1) =
      c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest).length) + 1#64 by
    simp only [BitVec.ofNat_add, BitVec.add_assoc]]
  iDestruct (Entails.of_eq hhead.symm) with [hpreB hb0 hpostB] as hslice
  wp_branch hmsb
  · wp_steps
    wp_branch hhi10
    · have hge11 : 11 ≤ (b0 :: rest).length := by
        have h' : (10#64 : BitVec 64).toNat < (BitVec.ofNat 64 (b0 :: rest).length).toNat := by
          simpa [AtomSep.conditionHolds_HI_subPState] using hhi10
        rw [show (10#64 : BitVec 64).toNat = 10 from rfl, ofNat64_toNat (by omega)] at h'; omega
      iApply ($hjoin (Or.inl hge11)); iFrame
    · have hlast := ptsTo_focus_cur_last c.slicePtr c.dqSlice c.bs (b0 :: rest) $hne $hle $hdrop hbs64
      iDestruct (Entails.of_eq hlast) with [hslice] as [hpreL hlastB]
      wp_steps
      rw [show c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest).length + (b0 :: rest).length + 18446744073709551615) =
          c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest).length) + BitVec.ofNat 64 (b0 :: rest).length + 0xffffffffffffffff#64 by
        simp only [BitVec.ofNat_add, BitVec.add_assoc]]
      iDestruct (Entails.of_eq hlast.symm) with [hpreL hlastB] as hslice
      wp_branch hlast31
      · iDestruct (p055_pack_cursor h1776_8 h1024_16 $hbndC) with [hbp hs0 hs1] as hcur
        iDestruct (Entails.rfl) with [ha0 ha16 hrec ha1408 ha1784 hsret] as hfr
        wp_steps
        v2_call_c (sessDeserSubStack m) 0 g1 g2
          (uSubDecodeVarintSlowSpec R.Heap m.Block R.ErrHeap m.mallocStackNeed R.errP R.errS R.err72P R.err72S
            (c.ab 0 + 1776#64) (c.ab 0 + 1024#64) c.slicePtr c.dqSlice c.bs (b0 :: rest) paCur saCur)
          (R.sub_decode_varint_slow_ok (c.ab 0 + 1776#64) (c.ab 0 + 1024#64) c.slicePtr c.dqSlice c.bs (b0 :: rest) paCur saCur)
          stack (dsimp only [uSubDecodeVarintSlowSpec]; exact hb.2.2.2.2.2.2.1)
        dsimp only [uSubDecodeVarintSlowSpec]
        iSplitL [hcur hslice hheap]
        · iSplit; · exact ⟨rfl, $hle, $hdrop, hbs_cap, hbnd, herrP_le, herrS_le⟩
          iFrame
        iIntros %v0 %v1 hslowPost
        iDestruct hfr as [ha0 ha16 hrec ha1408 ha1784 hsret]
        cases hdv : decodeVarint (b0 :: rest) with
        | none =>
          dsimp only
          iDestruct hslowPost as [%hsP [hbp [hsl [hslice [herr hheap]]]]]
          obtain ⟨hv0, hv1_nz⟩ := hsP; subst hv0
          wp_steps
          $herr_slow
        | some p =>
          rcases p with ⟨vOut, curNext⟩; dsimp only
          iDestruct hslowPost as [%hsP [hcurN [hslice hheap]]]
          obtain ⟨hv0, hv1, hcurN_le, hcurN_drop⟩ := hsP; subst hv0; rw [hv1]
          obtain ⟨_, hcurN_lt, _⟩ := decodeVarint_len_drop hdv
          wp_steps
          wp_branch hb0; swap; · exfalso; simp at hb0
          $hcont_slow
      · have hb7 : ((b0 :: rest).getLast $hne).getLsbD 7 = false := by
          rw [← sext8_zext32_bit31_eq]; simpa using hlast31
        iApply ($hjoin (Or.inr hb7)); iFrame
  · have hdv := decodeVarint_fast1 (rest := rest) (by simpa using hmsb)
    have hr_le : rest.length ≤ c.bs.length := by have hle' := $hle; simp only [List.length_cons] at hle'; omega
    have hr_drop : rest = c.bs.drop (c.bs.length - rest.length) :=
      (drop_chain $hle $hdrop (by simp) (by simp)).2
    have hr_bnd := p055_cur_tail_bound hbnd (cur := rest) (by omega)
    $hfast_step
    rw [show c.bs.length - (b0 :: rest).length + 1 = c.bs.length - rest.length by
          have hle' := $hle; simp only [List.length_cons] at hle' ⊢; omega,
        show BitVec.ofNat 64 (b0 :: rest).length - 1#64 = BitVec.ofNat 64 rest.length by
          simp only [List.length_cons, BitVec.ofNat_add]; bv_omega];
    $hcont_fast))

/-- Specialized VDec V2 lift for `P055` that preserves `(ab 0).toNat % 16 = 0` (`AllocaBaseBoundsMod16Ok`)
    required by `RawVec::grow_one` (`uGrow24FreshSpec` / `uGrow24ReallocSpec`). -/
private theorem p055_lift_v2_mod16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mcs : Nat) (spec : CallSpec)
    (hcode : ctx ⊢ CodeAtomLoaded sessionRecordDeserializeAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded sessionRecordDeserializeAtom pl)
    (hargLocs : spec.sig.argLocs = gs2)
    (hretLocs : spec.sig.retLocs = g0)
    (hflavor : spec.sig.flavor = .sysv)
    (hstack : spec.sig.stackNeed = 1904 + mcs)
    (hmcs_pos : 0 < mcs)
    (hok : ∀ (ab : AllocaId → BitVec 64) (a0 a1 a2 : BitVec 64),
      AllocaBaseBoundsMod16Ok [1808] [0] ab →
      (□ ctx ∗ (spec.pre [.gpr a0, .gpr a1, .gpr a2] ∗ ptsToUninit (ab 0) 1808)) ⊢
        wpBlock onExit (p055Cfg pl mcs) sessionRecordDeserIR ab
          (fun _ => spec.post [.gpr a0, .gpr a1, .gpr a2] [] ∗ ptsToUninit (ab 0) 1808)
          0 [.i64 a0, .i64 a1, .i64 a2]
          (fun _ => spec.post [.gpr a0, .gpr a1, .gpr a2] [])) :
    AbiCallOk onExit (pl.atomAddr sessionRecordDeserializeAtom.id) ctx spec.toAbiSpec := by
  have hchkShape : VDec.V2.checkFnCallSpecShape sessionRecordDeserMachCFG sessionRecordDeserHints
      sessionRecordDeserIR gs2 g0 = true := by decide +kernel
  have hstrong : VDec.V2.allSigsStrong sessionRecordDeserMachCFG.symSigs = true := by decide +kernel
  have hnoGot : sessionRecordDeserMachCFG.gotTargets = [] := by decide +kernel
  have hentry0 : sessionRecordDeserMachCFG.entryOff = 0 := by decide +kernel
  have hweak := VDec.V2.allSigsStrong_ok (pl := pl) hstrong
  have hchkSpec : VDec.V2.checkFnCallSpec sessionRecordDeserMachCFG sessionRecordDeserHints
      sessionRecordDeserIR spec.sig = true := by
    unfold VDec.V2.checkFnCallSpec
    simp only [Bool.and_eq_true, decide_eq_true_eq, hargLocs, hretLocs, hstack]
    refine ⟨⟨?_, by dsimp only [sessionRecordDeserHints]; omega⟩, hchkShape⟩
    have hsub : 1904 + mcs - sessionRecordDeserHints.layout.frameSize = mcs := by
      dsimp only [sessionRecordDeserHints]; omega
    rw [hsub]
    exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ hmcs_pos
  unfold VDec.V2.checkFnCallSpec VDec.V2.checkFnCallSpecShape at hchkSpec
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchkSpec
  rcases hchkSpec with ⟨⟨hnonnull, _⟩, ⟨⟨⟨⟨hall64, hallocEq⟩, hstdRet⟩, hretEq⟩, hentry⟩⟩
  cases hentryBin : sessionRecordDeserHints.blockIns[sessionRecordDeserMachCFG.entry]? with
  | none => simp [hentryBin] at hentry
  | some entryBin =>
    simp only [hentryBin, beq_iff_eq] at hentry
    have hsub : spec.sig.stackNeed - sessionRecordDeserHints.layout.frameSize = mcs := by
      dsimp only [sessionRecordDeserHints]; omega
    let hints' : VDec.Lift.FnHints :=
      { sessionRecordDeserHints with layout := { sessionRecordDeserHints.layout with maxCalleeStack := mcs } }
    let cfg := p055Cfg pl mcs
    let callees := VDec.V2.v2CalleeEnv onExit cfg
    let irSpec : BitVec 64 → VDec.IR.IRCallSpec := fun _ =>
      { pre := fun args => ⌜VDec.V2.ArgsMatchSig spec.sig args⌝ ∗ ctx ∗ spec.pre (VDec.V2.abiValsOfVals args)
        post := fun args rv =>
          if cfg.validRets rv then spec.post (VDec.V2.abiValsOfVals args) (VDec.V2.abiValsOfVals rv)
          else ∃ₛ R : SepProp, R }
    let bridgeAbi : AbiSpec :=
      { stackNeed := spec.sig.stackNeed
        pre := fun rb => ctx ∗ spec.pre (spec.sig.readArgs rb)
        post := fun rb rb' => spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') }
    have hdec' : VDec.Lift.checkFnDecompiledGotAt sessionRecordDeserializeAtom sessionRecordDeserMachCFG
        hints' sessionRecordDeserIR spec.sig.flavor = true := by
      rw [hflavor]
      exact VDec.Lift.checkFnDecompiledGotAt_withMaxCalleeStack mcs
        (VDec.V2.checkFnDecompiledGotAt_of_checkFnDecompiled sessionRecordDeser_decompiled hentry0)
    have hgotOk : VDec.Lift.GotSlotsOk sessionRecordDeserMachCFG pl ctx := by
      intro t ht; rw [hnoGot] at ht; cases ht
    have hcallees : ∀ sp0 : BitVec 64,
        VDec.Lift.CalleeAbiEnvTailSpOn onExit sessionRecordDeserializeAtom pl ctx mcs
          (hints'.layout.frameSize + mcs)
          (sp0 - BitVec.ofNat 64 hints'.layout.frameSize) sp0
          sessionRecordDeserMachCFG.symSigs callees (· ∈ sessionRecordDeserMachCFG.liveCallOffsets)
          sessionRecordDeserMachCFG.sretSyms spec.sig.flavor sessionRecordDeserMachCFG.symSimdSigs := by
      rw [hflavor]; exact VDec.V2.v2CalleeEnv_calleeAbiEnvTailSpOn hven hweak
    have hbridge : VDec.Lift.FnAbiBridgeSp hints' entryBin irSpec bridgeAbi spec.sig.flavor := by
      refine { stackEq := ?_, pre_ok := ?_, post_ok := ?_ }
      · simp [bridgeAbi, hints', sessionRecordDeserHints, hstack]
      · intro rb0
        let args : List Val := [.i64 rb0.x8, .i64 rb0.x0, .i64 rb0.x1]
        refine Entails.trans ?_ (sepExists_intro (fun a => ⌜VDec.Lift.valsMatchEntryLocs rb0 entryBin.ssaLocs a⌝ ∗
          (irSpec rb0.sp).pre a) args)
        refine pure_sepConj_intro_left ?_ ?_
        · rw [← hentry, hargLocs]; exact ⟨rfl, rfl, rfl, trivial⟩
        · simp only [bridgeAbi, irSpec, CallSig.readArgs, hargLocs, gs2, List.map, RegLoc.read,
            AtomSep.ABI.V2.readGpr8, args, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal]
          exact pure_sepConj_intro_left (by simp [VDec.V2.ArgsMatchSig, VDec.V2.ArgsMatchLocs, hargLocs, gs2, RegLoc.matchesVal]) Entails.rfl
      · intro rb0 rb' args retVals _ hvm hret
        rw [← hentry, hargLocs] at hvm
        dsimp only [gs2, List.map, VDec.V2.regLocToEntryLoc] at hvm
        rcases args with _ | ⟨v0, args1⟩; · exact False.elim hvm
        cases v0 with | i64 a0 => _ | _ => exact False.elim hvm
        rcases args1 with _ | ⟨v1, args2⟩; · exact False.elim hvm.2
        cases v1 with | i64 a1 => _ | _ => exact False.elim hvm.2
        rcases args2 with _ | ⟨v2, args3⟩; · exact False.elim hvm.2.2
        cases v2 with | i64 a2 => _ | _ => exact False.elim hvm.2.2
        rcases args3 with _ | ⟨_, _⟩; swap; · exact False.elim hvm.2.2.2
        rcases hvm with ⟨ha0, ha1, ha2, _⟩
        have hrv_nil : retVals = [] := by
          rcases retVals with _ | _
          · rfl
          · exact False.elim hret
        subst hrv_nil
        have hv : cfg.validRets [] = true := by
          dsimp only [cfg, p055Cfg, VDec.V2.CallCfg.validRets, VDec.V2.CallCfg.ofFn, sessionRecordDeserHints]
          rfl
        simp only [irSpec, bridgeAbi, CallSig.readArgs, CallSig.readRets, hargLocs, hretLocs, gs2, g0,
          List.map, RegLoc.read, AtomSep.ABI.V2.readGpr8, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, hv, ↓reduceIte]
        have hx8 : a0 = rb0.x8 := ha0.symm
        have hx0 : a1 = rb0.x0 := ha1.symm
        have hx1 : a2 = rb0.x1 := ha2.symm
        rw [hx8, hx0, hx1]; exact Entails.rfl
    have hinv : ∀ (sp0 : BitVec 64), hints'.layout.checkValid = true →
        hints'.layout.frameSize + hints'.layout.maxCalleeStack ≤ sp0.toNat →
        sp0.toNat % 16 = 0 →
        (∀ (i sz : Nat), hints'.layout.allocaSizes[i]? = some sz →
          (VDec.Lift.allocaBaseOf hints'.layout sp0 i).toNat + sz ≤ Arm64.USER_VA_LIMIT) →
        AllocaBaseBoundsMod16Ok [1808] [0] (VDec.Lift.allocaBaseOf hints'.layout sp0) := by
      intro sp0 hvalid hcap hsp16 hva
      have hnn0 : hints'.layout.allAllocasNonNull = true := by
        simpa [hints', hsub] using hnonnull
      refine ⟨fun i sz hi => ?_, ?_⟩
      · have hi' : hints'.layout.allocaSizes[i]? = some sz := by
          have : sessionRecordDeserIR.allocas = [1808] := rfl
          rw [← this] at hi; rwa [hallocEq] at hi
        exact ⟨(VDec.Lift.allocaBaseOf_nonNull hvalid hnn0 hcap hi').2, hva i sz hi'⟩
      · exact VDec.Lift.allocaBaseOf_mod16 hvalid (by omega) hsp16
    have hirOk : ∀ sp0 : BitVec 64,
        VDec.IR.IRFnOkWith (AllocaBaseBoundsMod16Ok [1808] [0]) sessionRecordDeserIR callees (irSpec sp0) := by
      intro sp0 ab args hab
      simp only [irSpec, VDec.IR.IRReaches, sepConj_assoc]
      refine VDec.IR.IRReaches.pure_left fun hmatch => ?_
      rw [show VDec.V2.ArgsMatchSig spec.sig args = VDec.V2.ArgsMatchLocs gs2 args by
        unfold VDec.V2.ArgsMatchSig; rw [hargLocs]] at hmatch
      dsimp only [VDec.V2.ArgsMatchLocs, gs2] at hmatch
      rcases args with _ | ⟨v0, args1⟩; · exact False.elim hmatch
      cases v0 with | i64 a0 => _ | _ => exact False.elim hmatch.1
      rcases args1 with _ | ⟨v1, args2⟩; · exact False.elim hmatch.2
      cases v1 with | i64 a1 => _ | _ => exact False.elim hmatch.2.1
      rcases args2 with _ | ⟨v2, args3⟩; · exact False.elim hmatch.2.2
      cases v2 with | i64 a2 => _ | _ => exact False.elim hmatch.2.2.1
      rcases args3 with _ | ⟨_, _⟩; swap; · exact False.elim hmatch.2.2.2
      have hwp := hok ab a0 a1 a2 hab
      have hir := VDec.V2.wpBlock_sound hwp
      have hall_ne : sessionRecordDeserIR.allocas.isEmpty = false := rfl
      rw [hall_ne] at hir
      have hall_eq : allocasUninit ab sessionRecordDeserIR.allocas 0 = ptsToUninit (ab 0) 1808 := by
        simp [allocasUninit, sessionRecordDeserIR, sepConj_emp]
      have hpre_eq : (ctx ∗ (spec.pre (VDec.V2.abiValsOfVals [.i64 a0, .i64 a1, .i64 a2]) ∗
          allocasUninit ab sessionRecordDeserIR.allocas 0)) =
          (□ ctx ∗ (spec.pre [.gpr a0, .gpr a1, .gpr a2] ∗ ptsToUninit (ab 0) 1808)) := by
        rw [hall_eq, pers_eq_self ctx]; rfl
      refine VDec.IR.IRReaches.conseq (Entails.of_eq hpre_eq) ?_
      refine VDec.IR.IRReaches.mono_posts (fun rv => ?_) (fun rv => ?_) hir
      · rw [hall_eq]
        cases hv : cfg.validRets rv
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact sepConj_mono_left _ (sepExists_intro (fun R : SepProp => R) (spec.post [.gpr a0, .gpr a1, .gpr a2] []))
        · cases rv with
          | nil => simp only [↓reduceIte]; exact Entails.rfl
          | cons _ _ =>
            exfalso
            simp [cfg, VDec.V2.CallCfg.validRets, VDec.V2.validRetsG,
              VDec.V2.CallCfg.ofFn, sessionRecordDeserHints, VDec.V2.validRetValsBoolG] at hv
      · dsimp only [sessionRecordDeserIR]
        cases hv : cfg.validRets rv
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact Entails.rfl
        · cases rv with
          | nil => simp only [↓reduceIte]; exact Entails.rfl
          | cons _ _ =>
            exfalso
            simp [cfg, VDec.V2.CallCfg.validRets, VDec.V2.validRetsG,
              VDec.V2.CallCfg.ofFn, sessionRecordDeserHints, VDec.V2.validRetValsBoolG] at hv
    have hcallAddr : ∀ _ : BitVec 64,
        VDec.Lift.CalleeAddrOk onExit ctx hints'.layout.maxCalleeStack callees.hasCallAddr spec.sig.flavor := by
      rw [hflavor]; exact fun _ => VDec.V2.v2CalleeEnv_calleeAddrOk
    have habi := VDec.Lift.liftFnAtom_sound_tail_gotAt_sp_on (fun _ => AllocaBaseBoundsMod16Ok [1808] [0])
      sessionRecordDeserializeAtom sessionRecordDeserMachCFG hints' sessionRecordDeserIR
      (fun _ => callees) irSpec bridgeAbi entryBin
      hcode hgotOk hdec' hall64 hentryBin hcallees hbridge hinv hirOk hcallAddr
    rw [hentry0, BitVec.add_zero, hflavor] at habi
    rw [AbiCallOk.def_iff] at habi ⊢
    intro rb cap hsp hcap
    refine Reaches.mono_pre ?_ (habi rb cap hsp hcap)
    have hp : ctx ⊢ □ ctx := Entails.of_eq (pers_eq_self ctx).symm
    have hdup : ctx ⊢ (ctx ∗ ctx) :=
      Entails.trans hp (Entails.trans (Entails.of_eq (pers_dup_box _))
        (sepConj_mono (Entails.of_eq (pers_eq_self ctx)) (Entails.of_eq (pers_eq_self ctx))))
    refine Entails.trans (sepConj_mono_left _ hdup) ?_
    simp only [bridgeAbi, CallSpec.toAbiSpec, sepConj_assoc]
    rw [sepConj_left_comm ctx (regsOwn rb), sepConj_left_comm ctx (StackBelow rb.sp cap)]
    exact Entails.rfl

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

private theorem forget_ptsTo {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst h; exact ptsTo_uninit_of_full p bs

private theorem forget_sliceRef (p d : BitVec 64) (len : Nat) :
    SliceRefOwn p d len ⊢ |==> ptsToUninit p 16 := by
  dsimp only [SliceRefOwn, ptsToU64]
  iStart as [h0 h1]
  iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [h0] as u0
  iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [h1] as u1
  iModIntro
  rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide)]; iFrame

private theorem forget_cursor (bp sl d : BitVec 64) (cur : List (BitVec 8)) :
    ProstBufCursorOwn bp sl d cur ⊢ |==> (ptsTo bp .full (leBytes64 sl) ∗ ptsToUninit sl 16) := by
  dsimp only [ProstBufCursorOwn, ptsToU64]
  iStart as [%_hp [hbp [h0 h1]]]
  iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [h0] as u0
  iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [h1] as u1
  iModIntro
  rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide)]; iFrame

private theorem uninit_join_eq {p q : BitVec 64} {m n : Nat}
    (hq : q = p + BitVec.ofNat 64 m) (h : m + n ≤ 2 ^ 64) :
    (ptsToUninit p m ∗ ptsToUninit q n) = ptsToUninit p (m + n) := by
  subst hq; exact (ptsToUninit_add (addr := p) (m := m) (n := n) h).symm

local macro "close_uninit_split" : tactic => `(tactic| (
  try simp only [← sepConj_assoc]
  repeat' (rw [uninit_join_eq (by bv_omega) (by omega)]; try simp only [Nat.reduceAdd])))

private theorem p055_ab0_bound {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok [1808] [0] ab) :
    (ab 0).toNat + 1808 ≤ 2 ^ 64 :=
  Nat.le_trans (hab.toBoundsOk 0 1808 rfl).2 (by decide)

private theorem p055_ab0_mod16 {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok [1808] [0] ab) :
    (ab 0).toNat % 16 = 0 :=
  hab.toMod16Ok.mod16 (i := 0) (off := 0) rfl

private theorem p055_ab0_off_bound {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok [1808] [0] ab)
    {off len : Nat} (hle : off + len ≤ 1808) (_hpos : 0 < len := by omega) :
    (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have h1808 := p055_ab0_bound hab
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem p055_ab0_1040_props {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok [1808] [0] ab) :
    ab 0 + 1040#64 ≠ 0#64 ∧ (ab 0 + 1040#64).toNat % 8 = 0 ∧
    (ab 0 + 1040#64).toNat + 16 ≤ 2 ^ 64 ∧ (ab 0 + 1040#64).toNat + 24 ≤ 2 ^ 64 ∧
    (ab 0 + 1040#64).toNat + 368 ≤ 2 ^ 64 := by
  have h1808 := p055_ab0_bound hab
  have hmod := p055_ab0_mod16 hab
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have hadd : (ab 0 + 1040#64).toNat = (ab 0).toNat + 1040 := by
    rw [BitVec.toNat_add, show (1040#64 : BitVec 64).toNat = 1040 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact ⟨fun hz => by have := congrArg BitVec.toNat hz; rw [hadd] at this; simp at this,
    by omega, by omega, by omega, by omega⟩

private theorem cst250_bytes_eq :
    cst16_off250Atom.bytes = leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0) := by decide

private theorem cst260_bytes_eq :
    cst16_off260Atom.bytes = leBytes128 (word128OfBytesLE cst16_off260Atom.bytes 0) := by decide

private theorem ptsTo_u128_cst250_eq_pair64 (p : BitVec 64) :
    ptsTo p .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) =
      (ptsTo p .full (leBytes64 0#64) ∗ ptsTo (p + 8#64) .full (leBytes64 vecNoneNicheWord)) := by
  rw [cst16_off250_le128, ← ptsToU64_pair_eq]; rfl

private theorem ptsToU64_0_split32 (p : BitVec 64) :
    ptsTo p .full (leBytes64 0#64) = (ptsTo p .full (leBytes32 0#32) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32)) := by
  rw [show leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 by decide, ptsTo_append (by decide)]; rfl

private theorem ptsToU64_1_split32 (p : BitVec 64) :
    ptsTo p .full (leBytes64 1#64) = (ptsTo p .full (leBytes32 1#32) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32)) := by
  rw [show leBytes64 1#64 = leBytes32 1#32 ++ leBytes32 0#32 by decide, ptsTo_append (by decide)]; rfl

private theorem ptsTo_u128_eq_pair64 (p lo hi : BitVec 64) :
    (ptsTo p .full (leBytes64 lo) ∗ ptsTo (p + 8#64) .full (leBytes64 hi)) =
      ptsTo p .full (leBytes128 (hi ++ lo)) := by
  dsimp only [leBytes128]
  have hlo : (hi ++ lo).extractLsb' 0 64 = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i h
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, h, Nat.zero_add, decide_true, Bool.true_and, ↓reduceIte]
  have hhi : (hi ++ lo).extractLsb' 64 64 = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i h
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, h, decide_true, Bool.true_and,
      show ¬(64 + i < 64) by omega, ↓reduceIte, show 64 + i - 64 = i by omega]
  rw [hlo, hhi, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]

private theorem sext8_zext32_bit31_eq (b : BitVec 8) :
    (BitVec.zeroExtend 64 (BitVec.signExtend 32 b)).getLsbD 31 = b.getLsbD 7 := by
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
    show (31 : Nat) < 64 by decide, show (31 : Nat) < 32 by decide, show ¬(31 : Nat) < 8 by decide,
    decide_true, Bool.true_and, ↓reduceIte, BitVec.msb_eq_getLsbD_last]

private theorem ptsTo_focus_cur_head (slicePtr : BitVec 64) (dq : Dfrac)
    (bs rest : List (BitVec 8)) (b0 : BitVec 8)
    (hbnd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hle : (b0 :: rest).length ≤ bs.length)
    (hdrop : b0 :: rest = bs.drop (bs.length - (b0 :: rest).length)) :
    ptsTo slicePtr dq bs =
      (ptsTo slicePtr dq (bs.take (bs.length - (b0 :: rest).length)) ∗
       ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length)) dq [b0] ∗
       ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length) + 1#64) dq rest) := by
  have h1 := ptsTo_split_at_drop (dataPtr := slicePtr) (dq := dq) hbnd hle hdrop
  have h2 := ptsTo_append (addr := slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length))
    (dq := dq) (bs1 := [b0]) (bs2 := rest) (by simp only [List.length_cons] at hle; simp; omega)
  rw [h1]; exact congrArg _ (by simpa using h2)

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

private theorem cursor_advance_eq (slicePtr : BitVec 64) (bs cur cur' : List (BitVec 8))
    (hle : cur.length ≤ bs.length) (hle' : cur'.length ≤ cur.length) (hbs64 : bs.length < 2 ^ 64) :
    slicePtr + BitVec.ofNat 64 (bs.length - cur.length) + BitVec.ofNat 64 (cur.length - cur'.length) =
      slicePtr + BitVec.ofNat 64 (bs.length - cur'.length) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega

private theorem cursor_sub_len_eq (cur cur' : List (BitVec 8))
    (hle : cur'.length ≤ cur.length) (hcur64 : cur.length < 2 ^ 64) :
    BitVec.ofNat 64 cur.length - BitVec.ofNat 64 (cur.length - cur'.length) =
      BitVec.ofNat 64 cur'.length := by
  apply BitVec.eq_of_toNat_eq
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  rw [BitVec.toNat_sub, ofNat64_toNat (by omega), ofNat64_toNat (by omega), ofNat64_toNat (by omega)]
  omega

private theorem ofNat64_add_one_ne_zero {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n + 1#64 == 0#64) = false := by
  rw [beq_eq_false_iff_ne]; intro heq
  have hto := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
    show (0#64 : BitVec 64).toNat = 0 from rfl] at hto
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hto; omega

private theorem p055_cur_tail_bound {slicePtr : BitVec 64} {bs cur : List (BitVec 8)}
    (hbnd : slicePtr.toNat + bs.length ≤ 2 ^ 64) (hle : cur.length ≤ bs.length) :
    (slicePtr + BitVec.ofNat 64 (bs.length - cur.length)).toNat + cur.length ≤ 2 ^ 64 := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  by_cases h0 : cur.length = 0
  · rw [h0, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
  · rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem p055_pack_cursor {ab0 dataPtr : BitVec 64} {cur : List (BitVec 8)}
    (h1776 : (ab0 + 1776#64).toNat + 8 ≤ 2 ^ 64) (h1024 : (ab0 + 1024#64).toNat + 16 ≤ 2 ^ 64)
    (hbnd : dataPtr.toNat + cur.length ≤ 2 ^ 64) :
    (ptsTo (ab0 + 1776#64) .full (leBytes64 (ab0 + 1024#64)) ∗
     ptsTo (ab0 + 1024#64) .full (leBytes64 dataPtr) ∗
     ptsTo (ab0 + 1032#64) .full (leBytes64 (BitVec.ofNat 64 cur.length))) ⊢
    ProstBufCursorOwn (ab0 + 1776#64) (ab0 + 1024#64) dataPtr cur := by
  dsimp only [ProstBufCursorOwn, ptsToU64]
  rw [show (ab0 + 1024#64) + 8#64 = ab0 + 1032#64 by bv_omega]
  iStart as [a [b d]]; iSplit; · exact ⟨h1776, h1024, hbnd⟩
  iFrame

private theorem p055_pack_cursor_plus8 {ab0 dataPtr : BitVec 64} {cur : List (BitVec 8)}
    (h1776 : (ab0 + 1776#64).toNat + 8 ≤ 2 ^ 64) (h1024 : (ab0 + 1024#64).toNat + 16 ≤ 2 ^ 64)
    (hbnd : dataPtr.toNat + cur.length ≤ 2 ^ 64) :
    (ptsTo (ab0 + 1776#64) .full (leBytes64 (ab0 + 1024#64)) ∗
     ptsTo (ab0 + 1024#64) .full (leBytes64 dataPtr) ∗
     ptsTo ((ab0 + 1024#64) + 8#64) .full (leBytes64 (BitVec.ofNat 64 cur.length))) ⊢
    ProstBufCursorOwn (ab0 + 1776#64) (ab0 + 1024#64) dataPtr cur := by
  dsimp only [ProstBufCursorOwn, ptsToU64]
  iStart as [a [b d]]; iSplit; · exact ⟨h1776, h1024, hbnd⟩
  iFrame

private theorem p055_forget_slice16 (ab0 w0 w1 : BitVec 64) :
    (ptsTo (ab0 + 1024#64) .full (leBytes64 w0) ∗ ptsTo (ab0 + 1032#64) .full (leBytes64 w1)) ⊢
      |==> ptsToUninit (ab0 + 1024#64) 16 := by
  iStart as [h0 h1]
  iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [h0] as u0
  iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [h1] as u1
  iModIntro
  rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide),
      show (ab0 + 1024#64) + 8#64 = ab0 + 1032#64 by bv_omega]; iFrame

private theorem p055_u368_join_8_8_8_344 (ab0 : BitVec 64) :
    (ptsToUninit (ab0 + 1408#64) 8 ∗ ptsToUninit (ab0 + 1416#64) 8 ∗
     ptsToUninit (ab0 + 1424#64) 8 ∗ ptsToUninit (ab0 + 1432#64) 344) ⊢
    ptsToUninit (ab0 + 1408#64) 368 :=
  Entails.of_eq (by close_uninit_split)

private theorem p055_forget_u368_words3 (ab0 w0 w1 w2 : BitVec 64) :
    (ptsTo (ab0 + 1408#64) .full (leBytes64 w0) ∗ ptsTo (ab0 + 1416#64) .full (leBytes64 w1) ∗
     ptsTo (ab0 + 1424#64) .full (leBytes64 w2) ∗ ptsToUninit (ab0 + 1432#64) 344) ⊢
      |==> ptsToUninit (ab0 + 1408#64) 368 := by
  iStart as [h0 [h1 [h2 h3]]]
  iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [h0] as u0
  iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [h1] as u1
  iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [h2] as u2
  iModIntro; iApply (p055_u368_join_8_8_8_344 ab0); iFrame

private theorem p055_forget_u368_pad8 (ab0 w0 w1 : BitVec 64) {pad8 : List (BitVec 8)} (hpad : pad8.length = 8) :
    (ptsTo (ab0 + 1408#64) .full (leBytes64 w0) ∗ ptsTo (ab0 + 1416#64) .full (leBytes64 w1) ∗
     ptsTo (ab0 + 1424#64) .full pad8 ∗ ptsToUninit (ab0 + 1432#64) 344) ⊢
      |==> ptsToUninit (ab0 + 1408#64) 368 := by
  iStart as [h0 [h1 [h2 h3]]]
  iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [h0] as u0
  iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [h1] as u1
  iMod (forget_ptsTo hpad) with [h2] as u2
  iModIntro; iApply (p055_u368_join_8_8_8_344 ab0); iFrame

private theorem p055_u368_split_24_344 (ab0 : BitVec 64) :
    ptsToUninit (ab0 + 1408#64) 368 ⊢
      ptsToUninit (ab0 + 1408#64) 24 ∗ ptsToUninit (ab0 + 1432#64) 344 :=
  Entails.of_eq (by symm; close_uninit_split)

private theorem p055_u368_split_8_40_320 (ab0 : BitVec 64) :
    ptsToUninit (ab0 + 1408#64) 368 ⊢
      ptsToUninit (ab0 + 1408#64) 8 ∗ ptsToUninit (ab0 + 1416#64) 40 ∗
      ptsToUninit (ab0 + 1456#64) 320 :=
  Entails.of_eq (by symm; close_uninit_split)

private theorem p055_u368_split_8_8_32_320 (ab0 : BitVec 64) :
    ptsToUninit (ab0 + 1408#64) 368 ⊢
      ptsToUninit (ab0 + 1408#64) 8 ∗ ptsToUninit (ab0 + 1416#64) 8 ∗
      ptsToUninit (ab0 + 1424#64) 32 ∗ ptsToUninit (ab0 + 1456#64) 320 :=
  Entails.of_eq (by symm; close_uninit_split)

private theorem p055_u368_split_8_360 (ab0 : BitVec 64) :
    ptsToUninit (ab0 + 1408#64) 368 ⊢
      ptsToUninit (ab0 + 1408#64) 8 ∗ ptsToUninit (ab0 + 1416#64) 360 :=
  Entails.of_eq (by symm; close_uninit_split)

private theorem p055_u368_split_8_1_1_38_320 (ab0 : BitVec 64) :
    ptsToUninit (ab0 + 1408#64) 368 ⊢
      ptsToUninit (ab0 + 1408#64) 8 ∗ ptsToUninit (ab0 + 1416#64) 1 ∗
      ptsToUninit (ab0 + 1417#64) 1 ∗ ptsToUninit (ab0 + 1418#64) 38 ∗
      ptsToUninit (ab0 + 1456#64) 320 :=
  Entails.of_eq (by symm; close_uninit_split)

private theorem p055_u368_join_48_320 (ab0 : BitVec 64) :
    (ptsToUninit (ab0 + 1408#64) 48 ∗ ptsToUninit (ab0 + 1456#64) 320) ⊢
      ptsToUninit (ab0 + 1408#64) 368 :=
  Entails.of_eq (by close_uninit_split)

private theorem p055_u784_rejoin (ab0 : BitVec 64) :
    (ptsToUninit (ab0 + 1024#64) 16 ∗ ptsToUninit (ab0 + 1040#64) 8 ∗
     ptsToUninit (ab0 + 0x418#64) 8 ∗ ptsToUninit (ab0 + 0x420#64) 8 ∗
     ptsToUninit (ab0 + 0x428#64) 8 ∗ ptsToUninit (ab0 + 1072#64) 336 ∗
     ptsToUninit (ab0 + 1408#64) 368 ∗ ptsToUninit (ab0 + 1776#64) 8 ∗
     ptsToUninit (ab0 + 1784#64) 24) ⊢ ptsToUninit (ab0 + 1024#64) 784 :=
  Entails.of_eq (by close_uninit_split)

private theorem p055_u24_join_8_8_8 (p : BitVec 64) :
    (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) ⊢ ptsToUninit p 24 :=
  Entails.of_eq (by close_uninit_split)

private theorem p055_join_word_tail {p q : BitVec 64} (w : BitVec 64) {t : List (BitVec 8)}
    (hq : q = p + 8#64 := by bv_omega) (ht : t.length + 8 ≤ 2 ^ 64 := by omega) :
    (ptsTo p .full (leBytes64 w) ∗ ptsTo q .full t) ⊢ ptsTo p .full (leBytes64 w ++ t) := by
  subst hq
  exact Entails.of_eq (by symm; rw [ptsTo_append (by simp; omega), AtomSep.Pure.leBytes64_length])

private theorem p055_join_wt_tail38 (ab0 kw : BitVec 64) (bWt bExp : BitVec 8) {t38 : List (BitVec 8)}
    (ht38 : t38.length = 38) :
    (ptsTo (ab0 + 1408#64) .full (leBytes64 kw) ∗
     ptsTo (ab0 + 1416#64) .full [bWt] ∗ ptsTo (ab0 + 1417#64) .full [bExp] ∗
     ptsTo (ab0 + 1418#64) .full t38) ⊢
    ptsTo (ab0 + 1408#64) .full (leBytes64 kw ++ ([bWt, bExp] ++ t38)) :=
  Entails.of_eq (by
    symm
    rw [ptsTo_append (bs1 := leBytes64 kw) (bs2 := [bWt, bExp] ++ t38) (by simp [ht38]),
        show [bWt, bExp] ++ t38 = [bWt] ++ ([bExp] ++ t38) from rfl,
        ptsTo_append (bs1 := [bWt]) (bs2 := [bExp] ++ t38) (by simp [ht38]),
        ptsTo_append (bs1 := [bExp]) (bs2 := t38) (by simp [ht38])]
    simp only [AtomSep.Pure.leBytes64_length, List.length_singleton,
      show ab0 + 1408#64 + 8#64 = ab0 + 1416#64 by bv_omega,
      show ab0 + 1416#64 + 1#64 = ab0 + 1417#64 by bv_omega,
      show ab0 + 1417#64 + 1#64 = ab0 + 1418#64 by bv_omega])

private structure P055Ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {physOut slotsOut : Nat} (R : RecordDeserEnv onExit pl ctx m physOut slotsOut) where
  hpl : ProtocolPlacementCore pl
  halloc : ctx ⊢ ProtocolAllocDropCtx pl
  hro : ctx ⊢ ProtocolMergedRoCtx pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl
  hm : ctx ⊢ m.Ctx
  ab : AllocaId → BitVec 64
  hab : AllocaBaseBoundsMod16Ok [1808] [0] ab
  sretPtr : BitVec 64
  slicePtr : BitVec 64
  dqSlice : Dfrac
  bs : List (BitVec 8)
  hsret368 : sretPtr.toNat + 368 ≤ 2 ^ 64

private abbrev p055TailPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physOut slotsOut : Nat) : List Val → SepProp := fun _ =>
  ∃ₛ pa sa : Nat,
    ⌜physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗
    SessionRecordDeserResultOwn m.Block sretPtr (sessDec bs) ∗
    ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa

private abbrev p055RetPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physOut slotsOut : Nat) : List Val → SepProp := fun rv =>
  p055TailPost m sretPtr slicePtr dqSlice bs physOut slotsOut rv ∗ ptsToUninit (ab 0) 1808

section P055CtxHelpers
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  {physOut slotsOut : Nat} {R : RecordDeserEnv onExit pl ctx m physOut slotsOut}
  (c : P055Ctx (ctx := ctx) m R)

private abbrev P055Ctx.tailPost : List Val → SepProp :=
  p055TailPost m c.sretPtr c.slicePtr c.dqSlice c.bs physOut slotsOut

private abbrev P055Ctx.retPost : List Val → SepProp :=
  p055RetPost m c.ab c.sretPtr c.slicePtr c.dqSlice c.bs physOut slotsOut

private abbrev P055Ctx.wp (blk : Nat) (args : List Val) : SepProp :=
  wpBlock onExit (p055Cfg pl (sessDeserSubStack m)) sessionRecordDeserIR c.ab c.retPost
    blk args c.tailPost

private abbrev P055Ctx.loopState (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (cur : List (BitVec 8)) (pa sa : Nat) : SepProp :=
  □ ctx ∗ (ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
    ptsToUninit (c.ab 0 + 16#64) 1008 ∗
    SessionRecordRawOwn m.Block (c.ab 0 + 1040#64) .full prev curr ∗
    ptsToUninit (c.ab 0 + 1408#64) 368 ∗
    ProstBufCursorOwn (c.ab 0 + 1776#64) (c.ab 0 + 1024#64)
      (c.slicePtr + BitVec.ofNat 64 (c.bs.length - cur.length)) cur ∗
    ptsToUninit (c.ab 0 + 1784#64) 24 ∗
    ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ R.Heap pa sa)


private abbrev P055Ctx.cur (cur : List (BitVec 8)) : SepProp :=
  ProstBufCursorOwn (c.ab 0 + 1776#64) (c.ab 0 + 1024#64)
    (c.slicePtr + BitVec.ofNat 64 (c.bs.length - cur.length)) cur

private abbrev P055Ctx.errBase (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) : SepProp :=
  ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
  ptsToUninit (c.ab 0 + 16#64) 1008 ∗ ptsToUninit (c.ab 0 + 1024#64) 16 ∗
  SessionRecordRawOwn m.Block (c.ab 0 + 1040#64) .full prev curr ∗
  ptsTo (c.ab 0 + 1776#64) .full (leBytes64 (c.ab 0 + 1024#64)) ∗
  ptsToUninit (c.ab 0 + 1784#64) 24 ∗
  ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs

end P055CtxHelpers

private theorem p055_pack_rec_some (blk : BitVec 64 → Nat → SepProp) (ab0 : BitVec 64)
    (prev : List (List (BitVec 8))) (sd : ProtoSessionData)
    (h1040 : (ab0 + 1040#64).toNat + 368 ≤ 2 ^ 64) :
    (RustVecVecU8Own blk (ab0 + 1040#64) .full prev ∗
      SessionStructureOwn blk (ab0 + 1064#64) .full sd) ⊢
    SessionRecordRawOwn blk (ab0 + 1040#64) .full prev (some sd) := by
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
  rw [show (ab0 + 1040#64) + 0x18#64 = ab0 + 1064#64 by bv_omega]
  iStart as [x0 x1]; iSplit; · exact h1040
  iFrame

private def p055NonemptySpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {physOut slotsOut : Nat} (R : RecordDeserEnv onExit pl ctx m physOut slotsOut)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (pa0 sa0 : Nat) : AbiSpec where
  stackNeed := sessDeserStackNeed m
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      sretPtr.toNat + 368 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length ≤ FILE_CAP ∧ bs ≠ [] ∧
      R.recordDecodeP bs ≤ pa0 ∧ R.recordDecodeS bs ≤ sa0 ∧
      R.floorP ≤ pa0 - R.recordDecodeP bs ∧ R.floorS ≤ sa0 - R.recordDecodeS bs⌝ ∗
    ptsToUninit sretPtr 368 ∗ ptsTo slicePtr dqSlice bs ∗ R.Heap pa0 sa0
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗
      SessionRecordDeserResultOwn m.Block sretPtr (sessDec bs) ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa

/-! ## 2. Success Exit (`b60..b62 -> b84`), Error Cleanup (`b74..b83 -> b84`), & Error Pushes -/

section P055Proofs1
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  {physOut slotsOut : Nat} {R : RecordDeserEnv onExit pl ctx m physOut slotsOut}
  (c : P055Ctx (ctx := ctx) m R)

private theorem p055_b60_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (ab : AllocaId → BitVec 64) (hab : AllocaBaseBoundsMod16Ok [1808] [0] ab)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (pCap : Nat) (pBuf : BitVec 64) (cWord : BitVec 64) (tail336 : List (BitVec 8))
    (F_extra : SepProp) (paCur saCur physOut slotsOut : Nat)
    (hsret368 : sretPtr.toNat + 368 ≤ 2 ^ 64) (hres : sessDec bs = some (prev, curr))
    (htail336 : tail336.length = 336) (hpa_out : physOut ≤ paCur) (hsa_out : slotsOut ≤ saCur)
    (hcurr_word : match curr with
      | none => cWord = vecNoneNicheWord
      | some _ => ∃ cCap : Nat, cCap < 2 ^ 63 ∧ cWord = BitVec.ofNat 64 cCap)
    (hpack_res : ∀ (mid336 : List (BitVec 8)), mid336.length = 336 →
      (curr = none ∨ mid336 = tail336) →
      (ptsTo sretPtr .full (leBytes64 (BitVec.ofNat 64 pCap)) ∗
        ptsTo (sretPtr + 8#64) .full (leBytes64 pBuf) ∗
        ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 prev.length)) ∗
        ptsTo (sretPtr + BitVec.ofNat 64 (16 + 8)) .full (leBytes64 cWord) ∗
        ptsTo (sretPtr + 32#64) .full mid336 ∗ F_extra) ⊢
      SessionRecordDeserResultOwn m.Block sretPtr (some (prev, curr))) :
    (□ ctx ∗ (ptsToUninit (ab 0) 16 ∗ ptsTo (ab 0 + 16#64) .full tail336 ∗
      ptsToUninit (ab 0 + 352#64) 336 ∗ ptsToUninit (ab 0 + 688#64) 336 ∗
      ptsToUninit (ab 0 + 1024#64) 784 ∗
      ptsToUninit sretPtr 368 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur ∗ F_extra)) ⊢
    wpBlock onExit (p055Cfg pl (sessDeserSubStack m)) sessionRecordDeserIR ab
      (p055RetPost m ab sretPtr slicePtr dqSlice bs physOut slotsOut)
      60 [.i64 cWord, .i64 sretPtr, .i64 (BitVec.ofNat 64 pCap), .i64 pBuf, .i64 (BitVec.ofNat 64 prev.length)]
      (p055TailPost m sretPtr slicePtr dqSlice bs physOut slotsOut) := by
  have h16 : (ab 0 + 16#64).toNat + 336 ≤ 2 ^ 64 := p055_ab0_off_bound hab (by omega)
  have h352 : (ab 0 + 352#64).toNat + 336 ≤ 2 ^ 64 := p055_ab0_off_bound hab (by omega)
  have h688 : (ab 0 + 688#64).toNat + 336 ≤ 2 ^ 64 := p055_ab0_off_bound hab (by omega)
  have hsret32 : (sretPtr + 32#64).toNat + 336 ≤ 2 ^ 64 := by
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    rw [BitVec.toNat_add, show (32#64 : BitVec 64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hfinish : ∀ (mid336 : List (BitVec 8)), mid336.length = 336 → (curr = none ∨ mid336 = tail336) →
      (□ ctx ∗ (ptsToUninit (ab 0) 16 ∗ ptsTo (ab 0 + 16#64) .full tail336 ∗
        ptsTo (ab 0 + 352#64) .full mid336 ∗ ptsTo (ab 0 + 688#64) .full tail336 ∗
        ptsToUninit (ab 0 + 1024#64) 784 ∗
        ptsToUninit sretPtr 368 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur ∗ F_extra)) ⊢
      wpBlock onExit (p055Cfg pl (sessDeserSubStack m)) sessionRecordDeserIR ab
        (p055RetPost m ab sretPtr slicePtr dqSlice bs physOut slotsOut)
        62 [.i64 sretPtr, .i64 (BitVec.ofNat 64 pCap), .i64 pBuf, .i64 (BitVec.ofNat 64 prev.length), .i64 cWord]
        (p055TailPost m sretPtr slicePtr dqSlice bs physOut slotsOut) := by
    intro mid336 hmid hcond_mid
    iStart as [#hctx [ha0 [ha16 [ha352 [ha688 [ha1024 [hsret [hslice [hheap hF]]]]]]]]]
    iDestruct (show ptsToUninit sretPtr 368 ⊢
        ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 16 ∗ ptsToUninit (sretPtr + 32#64) 336 by
      exact Entails.of_eq (by symm; close_uninit_split)) with [hsret] as [hs0 [hs16 hs32]]
    iDestruct (Entails.rfl) with [ha0 ha16 ha688 ha1024 hslice hheap hF] as hfr
    wp_steps
    iApply (ipm_grab (P := ptsTo sretPtr .full (leBytes64 (BitVec.ofNat 64 pCap)) ∗
        ptsTo (sretPtr + 8#64) .full (leBytes64 pBuf) ∗
        ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 prev.length)) ∗
        ptsTo (sretPtr + BitVec.ofNat 64 (16 + 8)) .full (leBytes64 cWord)))
    iFrame; iIntros [hs0a [hs8a [hs16a hs24a]]]
    p055_memcpy hpl hrt mid336 hmid (sretPtr + 32#64) (ab 0 + 352#64) hsret32 h352 hs32 ha352
    wp_jump
    iDestruct hfr as [ha0 ha16 ha688 ha1024 hslice hheap hF]
    iMod (forget_ptsTo htail336) with [ha16] as ua16
    iMod (forget_ptsTo hmid) with [ha352] as ua352
    iMod (forget_ptsTo htail336) with [ha688] as ua688
    wp_ret_raw
    iDestruct (show (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 336 ∗
        ptsToUninit (ab 0 + 352#64) 336 ∗ ptsToUninit (ab 0 + 688#64) 336 ∗
        ptsToUninit (ab 0 + 1024#64) 784) ⊢ ptsToUninit (ab 0) 1808 by
      exact Entails.of_eq (by close_uninit_split)) with [ha0 ua16 ua352 ua688 ha1024] as hab0
    iDestruct (hpack_res mid336 hmid hcond_mid) with [hs0a hs8a hs16a hs24a hs32 hF] as hresOwn
    dsimp only [p055RetPost, p055TailPost]; rw [hres]
    iSplitR [hab0]; swap; · iExact hab0
    iExists paCur, saCur; iSplit; · exact ⟨hpa_out, hsa_out⟩
    iFrame
  iStart as [#hctx [ha0 [ha16 [ha352 [ha688 [ha1024 [hsret [hslice [hheap hF]]]]]]]]]
  iDestruct (Entails.rfl) with [ha0 ha352 ha1024 hsret hslice hheap hF] as hfr1
  wp_steps
  p055_memcpy hpl hrt tail336 htail336 (ab 0 + 688#64) (ab 0 + 16#64) h688 h16 ha688 ha16
  wp_steps
  iDestruct hfr1 as [ha0 ha352 ha1024 hsret hslice hheap hF]
  wp_branch hcond
  · cases curr with
    | none =>
      iMaterialize ha352 as ⟨%u336, %hu336, ha352⟩
      iApply (hfinish u336 hu336 (Or.inl rfl)); iFrame
    | some _ =>
      exfalso; rcases hcurr_word with ⟨cCap, hc63, rfl⟩
      rw [AtomSep.conditionHolds_EQ_addPState, ofNat64_add_one_ne_zero hc63] at hcond; cases hcond
  · iDestruct (Entails.rfl) with [ha0 ha16 ha1024 hsret hslice hheap hF] as hfr2
    wp_steps
    p055_memcpy hpl hrt tail336 htail336 (ab 0 + 352#64) (ab 0 + 688#64) h352 h688 ha352 ha688
    wp_jump
    iDestruct hfr2 as [ha0 ha16 ha1024 hsret hslice hheap hF]
    iApply (hfinish tail336 htail336 (Or.inr rfl)); iFrame

private theorem p055_b86_ok
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (paCur saCur : Nat)
    (hres : sessDec c.bs = some (prev, curr))
    (hflP : R.floorP ≤ paCur) (hflS : R.floorS ≤ saCur) :
    (□ ctx ∗ (ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
      ptsToUninit (c.ab 0 + 16#64) 1008 ∗ ptsToUninit (c.ab 0 + 1024#64) 16 ∗
      SessionRecordRawOwn m.Block (c.ab 0 + 1040#64) .full prev curr ∗
      ptsToUninit (c.ab 0 + 1408#64) 368 ∗
      ptsTo (c.ab 0 + 1776#64) .full (leBytes64 (c.ab 0 + 1024#64)) ∗
      ptsToUninit (c.ab 0 + 1784#64) 24 ∗
      ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ R.Heap paCur saCur)) ⊢
    c.wp 86 [.i64 c.sretPtr] := by
  have h16 : (c.ab 0 + 16#64).toNat + 336 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  have h1072 : (c.ab 0 + 1072#64).toNat + 336 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have hsret24 : c.sretPtr.toNat + 24 ≤ 2 ^ 64 := by have := c.hsret368; omega
  have hsret24_344 : (c.sretPtr + 0x18#64).toNat + 344 ≤ 2 ^ 64 := by
    have := c.hsret368
    rw [BitVec.toNat_add, show (0x18#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  dsimp only [P055Ctx.wp]
  iStart as [#hctx [ha0 [ha16 [ha1024 [hrec [ha1408 [ha1776 [ha1784 [hsret [hslice hheap]]]]]]]]]]
  iDestruct (R.exit_ok hflP hflS) with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩
  obtain ⟨hpaE, hsaE⟩ := hpaE
  dsimp only [SessionRecordRawOwn, RustVecVecU8Own, ptsToU64]
  iDestruct hrec as [%_h368 [⟨%pCap, %pBuf, %hpPure, hpCap, hpBuf, hpLen, hpRest⟩ hcurr]]
  obtain ⟨_, hpLe, hp63, hp24c, hpNe, hpAl, hpBnd⟩ := hpPure
  iDestruct (show ptsToUninit (c.ab 0 + 16#64) 1008 ⊢
      ptsToUninit (c.ab 0 + 16#64) 336 ∗ ptsToUninit (c.ab 0 + 352#64) 336 ∗
      ptsToUninit (c.ab 0 + 688#64) 336 by exact Entails.of_eq (by symm; close_uninit_split))
    with [ha16] as [ha16 [ha352 ha688]]
  rw [show (c.ab 0 + 1040#64) + 8#64 = c.ab 0 + 0x418#64 by bv_omega,
      show (c.ab 0 + 1040#64) + 16#64 = c.ab 0 + 0x420#64 by bv_omega,
      show (c.ab 0 + 1040#64) + 0x18#64 = c.ab 0 + 0x428#64 by bv_omega]
  cases curr with
  | none =>
    dsimp only [OptSessionStructureOwn, ptsToU64]
    iDestruct hcurr as ⟨%tail336, %htPure, hcTag, hcTail⟩
    obtain ⟨_, htail336⟩ := htPure
    rw [show (c.ab 0 + 0x428#64) + 8#64 = c.ab 0 + 1072#64 by bv_omega]
    iDestruct (Entails.rfl) with [ha0 ha352 ha688 ha1024 ha1408 ha1776 ha1784 hpRest hsret hslice hheap] as hfr
    wp_steps
    p055_memcpy c.hpl c.hrt tail336 htail336 (c.ab 0 + 16#64) (c.ab 0 + 1072#64) h16 h1072 ha16 hcTail
    wp_steps
    iDestruct hfr as [ha0 ha352 ha688 ha1024 ha1408 ha1776 ha1784 hpRest hsret hslice hheap]
    wp_branch hne; swap; · exfalso; simp [bne, ofNat64_add_one_ne_zero hp63] at hne
    iMod (forget_ptsTo (AtomSep.Pure.leBytes128_length _)) with [ha0] as ua0
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [hpCap] as u1040
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [hpBuf] as u1048
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [hpLen] as u1056
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [hcTag] as u1064
    iMod (forget_ptsTo htail336) with [hcTail] as u1072
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [ha1776] as u1776
    iDestruct (p055_u784_rejoin (c.ab 0))
      with [ha1024 u1040 u1048 u1056 u1064 u1072 ha1408 u1776 ha1784] as ua1024
    iApply (p055_b60_ok m c.hpl c.hrt c.ab c.hab c.sretPtr c.slicePtr c.dqSlice c.bs prev none
      pCap pBuf vecNoneNicheWord tail336
      (if pCap = 0 then emp else RustVecU8SliceOwn m.Block pBuf .full prev ∗
        ptsToUninit (pBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗ m.Block pBuf (24 * pCap))
      paE saE physOut slotsOut c.hsret368 hres htail336 hpaE hsaE rfl ?_)
    · simp only [↓reduceIte]; iFrame
    · intro mid336 hmid _
      iStart as [s0 [s8 [s16 [s24 [s32 hpR]]]]]
      dsimp only [SessionRecordDeserResultOwn, SessionRecordRawOwn, RustVecVecU8Own, OptSessionStructureOwn, ptsToU64]
      iSplit; · exact c.hsret368
      iSplitR [s24 s32]
      · iExists pCap, pBuf; simp only [↓reduceIte]; iSplit; · exact ⟨hsret24, hpLe, hp63, hp24c, hpNe, hpAl, hpBnd⟩
        iFrame
      · iExists mid336; iSplit; · exact ⟨hsret24_344, hmid⟩
        rw [show c.sretPtr + BitVec.ofNat 64 (16 + 8) = c.sretPtr + 0x18#64 by bv_omega,
            show (c.sretPtr + 0x18#64) + 8#64 = c.sretPtr + 32#64 by bv_omega]; iFrame
  | some sd =>
    dsimp only [OptSessionStructureOwn]
    iDestruct (Entails.of_eq (sessionStructure_eq_head_tail320 m.Block (c.ab 0 + 0x428#64) .full sd))
      with [hcurr] as [%_hc344 [hcli hctail]]
    dsimp only [RustVecU8Own, ptsToU64]
    iDestruct hcli as ⟨%cCap, %cBuf, %hcPure, hcCap, hcBuf, hcLen, hcRest⟩
    obtain ⟨_, hcLe, hc63, hcNe, hcBnd⟩ := hcPure
    rw [show (c.ab 0 + 0x428#64) + 8#64 = c.ab 0 + 1072#64 by bv_omega,
        show (c.ab 0 + 0x428#64) + 16#64 = c.ab 0 + 1080#64 by bv_omega,
        show (c.ab 0 + 0x428#64) + 0x18#64 = c.ab 0 + 1088#64 by bv_omega]
    have hsret48 : (c.sretPtr + 48#64).toNat + 320 ≤ 2 ^ 64 := by
      have := c.hsret368
      rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    iDestruct (reloc_sessionTail320 m.Block .full sd (c.ab 0 + 1088#64) (c.sretPtr + 48#64) hsret48)
      with [hctail] as ⟨%t320, %ht320, ht320Mem, htailBack⟩
    let tail336 := leBytes64 cBuf ++ leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length) ++ t320
    have htail336 : tail336.length = 336 := by dsimp only [tail336]; simp [ht320]
    iDestruct (show (ptsTo (c.ab 0 + 1072#64) .full (leBytes64 cBuf) ∗
        ptsTo (c.ab 0 + 1080#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
        ptsTo (c.ab 0 + 1088#64) .full t320) ⊢ ptsTo (c.ab 0 + 1072#64) .full tail336 by
      exact Entails.of_eq (by
        dsimp only [tail336]; symm
        rw [ptsTo_append (by simp [ht320]), ptsTo_append (by simp)]
        simp only [List.length_append, AtomSep.Pure.leBytes64_length, Nat.reduceAdd,
          show c.ab 0 + 1072#64 + 8#64 = c.ab 0 + 1080#64 by bv_omega,
          show c.ab 0 + 1072#64 + 16#64 = c.ab 0 + 1088#64 by bv_omega, sepConj_assoc]))
      with [hcBuf hcLen ht320Mem] as h1072Mem
    iDestruct (Entails.rfl) with [ha0 ha352 ha688 ha1024 ha1408 ha1776 ha1784 hpRest hcRest htailBack hsret hslice hheap] as hfr
    wp_steps
    p055_memcpy c.hpl c.hrt tail336 htail336 (c.ab 0 + 16#64) (c.ab 0 + 1072#64) h16 h1072 ha16 h1072Mem
    wp_steps
    iDestruct hfr as [ha0 ha352 ha688 ha1024 ha1408 ha1776 ha1784 hpRest hcRest htailBack hsret hslice hheap]
    wp_branch hne; swap; · exfalso; simp [bne, ofNat64_add_one_ne_zero hp63] at hne
    iMod (forget_ptsTo (AtomSep.Pure.leBytes128_length _)) with [ha0] as ua0
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [hpCap] as u1040
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [hpBuf] as u1048
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [hpLen] as u1056
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [hcCap] as u1064
    iMod (forget_ptsTo htail336) with [h1072Mem] as u1072
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [ha1776] as u1776
    iDestruct (p055_u784_rejoin (c.ab 0))
      with [ha1024 u1040 u1048 u1056 u1064 u1072 ha1408 u1776 ha1784] as ua1024
    iApply (p055_b60_ok m c.hpl c.hrt c.ab c.hab c.sretPtr c.slicePtr c.dqSlice c.bs prev (some sd)
      pCap pBuf (BitVec.ofNat 64 cCap) tail336
      ((if pCap = 0 then emp else RustVecU8SliceOwn m.Block pBuf .full prev ∗
          ptsToUninit (pBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗ m.Block pBuf (24 * pCap)) ∗
       (if cCap = 0 then emp else ptsTo cBuf .full sd.localIdentityPublic ∗
          ptsToUninit (cBuf + BitVec.ofNat 64 sd.localIdentityPublic.length) (cCap - sd.localIdentityPublic.length) ∗ m.Block cBuf cCap) ∗
       (ptsTo (c.sretPtr + 48#64) .full t320 -∗ SessionTail320Own m.Block (c.sretPtr + 48#64) .full sd))
      paE saE physOut slotsOut c.hsret368 hres htail336 hpaE hsaE ⟨cCap, hc63, rfl⟩ ?_)
    · simp only [↓reduceIte]; iFrame
    · intro mid336 _ hmid_eq
      rcases hmid_eq with hno | rfl; · cases hno
      iStart as [s0 [s8 [s16 [s24 [s32 [hpR [hcR htb]]]]]]]
      iDestruct (show ptsTo (c.sretPtr + 32#64) .full tail336 ⊢
          ptsTo (c.sretPtr + 32#64) .full (leBytes64 cBuf) ∗
          ptsTo (c.sretPtr + 40#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
          ptsTo (c.sretPtr + 48#64) .full t320 by
        exact Entails.of_eq (by
          dsimp only [tail336]
          rw [ptsTo_append (by simp [ht320]), ptsTo_append (by simp)]
          simp only [List.length_append, AtomSep.Pure.leBytes64_length, Nat.reduceAdd,
            show c.sretPtr + 32#64 + 8#64 = c.sretPtr + 40#64 by bv_omega,
            show c.sretPtr + 32#64 + 16#64 = c.sretPtr + 48#64 by bv_omega, sepConj_assoc]))
        with [s32] as [s32a [s40a s48a]]
      iApplyWand htb s48a as hstail
      dsimp only [SessionRecordDeserResultOwn, SessionRecordRawOwn, RustVecVecU8Own, OptSessionStructureOwn, ptsToU64]
      iSplit; · exact c.hsret368
      iSplitR [s24 s32a s40a hcR hstail]
      · iExists pCap, pBuf; simp only [↓reduceIte]; iSplit; · exact ⟨hsret24, hpLe, hp63, hp24c, hpNe, hpAl, hpBnd⟩
        iFrame
      · rw [sessionStructure_eq_head_tail320, show (c.sretPtr + 0x18#64) + 0x18#64 = c.sretPtr + 48#64 by bv_omega]
        iSplit; · exact hsret24_344
        iSplitR [hstail]; swap; · iExact hstail
        have hli := pack_rustVecU8Src (block := m.Block) (ptr := c.sretPtr + 0x18#64) (bufPtr := cBuf)
          (dq := .full) (cap := cCap) (bs := sd.localIdentityPublic) ⟨by omega, hcLe, hc63, hcNe, hcBnd⟩
        simp only [↓reduceIte, ptsToU64,
          show c.sretPtr + 0x18#64 + 8#64 = c.sretPtr + 32#64 by bv_omega,
          show c.sretPtr + 0x18#64 + 16#64 = c.sretPtr + 40#64 by bv_omega] at hli
        rw [show c.sretPtr + BitVec.ofNat 64 (16 + 8) = c.sretPtr + 0x18#64 by bv_omega]
        iApply (hli); iFrame

private theorem p055_b83_ok
    (errBox : BitVec 64) (raw368 : List (BitVec 8)) (paCur saCur : Nat)
    (hraw368 : raw368.length = 368) (hres : sessDec c.bs = none)
    (hpa_out : physOut ≤ paCur) (hsa_out : slotsOut ≤ saCur) :
    (□ ctx ∗ (ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
      ptsToUninit (c.ab 0 + 16#64) 1008 ∗ ptsToUninit (c.ab 0 + 1024#64) 16 ∗
      ptsTo (c.ab 0 + 1040#64) .full raw368 ∗ ptsToUninit (c.ab 0 + 1408#64) 368 ∗
      ptsTo (c.ab 0 + 1776#64) .full (leBytes64 (c.ab 0 + 1024#64)) ∗
      ptsToUninit (c.ab 0 + 1784#64) 24 ∗
      ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗
      ProstDecodeErrLeOwn m.Block 4 errBox ∗ m.Heap paCur saCur)) ⊢
    c.wp 83 [.i64 errBox, .i64 c.sretPtr] := by
  have hb := sessDeserSubStack_bounds m
  dsimp only [P055Ctx.wp]
  iStart as [#hctx [ha0 [ha16 [ha1024 [ha1040 [ha1408 [ha1776 [ha1784 [hsret [hslice [herr hheap]]]]]]]]]]]
  iDestruct (prostDecodeErrLe_to_box4 m.Block 4 errBox) with [herr] as herr
  iDestruct (Entails.rfl) with [ha0 ha16 ha1024 ha1040 ha1408 ha1776 ha1784 hsret hslice] as hfr
  wp_steps
  v2_call_c (sessDeserSubStack m) 6 g1 g0 (dropGlueDecodeErrorBoxSpec m.Heap m.Block errBox 4 paCur saCur m.freeStackNeed)
    (drop_glue_decode_error_box_atom_ok m errBox 4 paCur saCur c.hpl c.halloc c.hrt c.hm)
    stack (dsimp only [dropGlueDecodeErrorBoxSpec]; have := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega)
  dsimp only [dropGlueDecodeErrorBoxSpec]
  iSplitL [herr hheap]
  · iSplit; · exact rfl
    iFrame
  iIntros hheap
  iDestruct hfr as [ha0 ha16 ha1024 ha1040 ha1408 ha1776 ha1784 hsret hslice]
  iDestruct (Entails.trans c.hro (cst16_off260_extract c.hpl)) with [#hctx] as h260
  rw [cst260_bytes_eq]
  iDestruct (show ptsToUninit c.sretPtr 368 ⊢
      ptsToUninit c.sretPtr 16 ∗ ptsToUninit (c.sretPtr + 16#64) 16 ∗
      ptsToUninit (c.sretPtr + 32#64) 24 ∗ ptsToUninit (c.sretPtr + 56#64) 312 by
    exact Entails.of_eq (by symm; close_uninit_split)) with [hsret] as [hs0 [hs16 [hs32 hs56]]]
  iDestruct (Entails.rfl) with [ha0 ha16 ha1024 ha1040 ha1408 ha1776 ha1784 hslice hheap hs32 hs56] as hfr2
  wp_steps
  rw [show (p055Cfg pl (sessDeserSubStack m)).symAddr 16 = pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_181AtomId from by
        dsimp only [p055Cfg, VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs, sessionRecordDeserMachCFG]; exact BitVec.add_zero _,
      show (p055Cfg pl (sessDeserSubStack m)).symAddr 15 = pl.atomAddr cst16_off260AtomId from by
        dsimp only [p055Cfg, VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs, sessionRecordDeserMachCFG]; exact BitVec.add_zero _]
  wp_steps; wp_jump
  iClear h260
  iApply (ipm_grab (P := ptsTo c.sretPtr .full (leBytes128 (word128OfBytesLE cst16_off260Atom.bytes 0)) ∗
      ptsTo (c.sretPtr + 16#64) .full (leBytes64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_181AtomId)) ∗
      ptsTo (c.sretPtr + BitVec.ofNat 64 (16 + 8)) .full (leBytes64 (BitVec.zeroExtend 64 40#32))))
  iSplitR [hfr2]; · iFrame
  iIntros [hs0 [hs16a hs24a]]
  iDestruct hfr2 as [ha0 ha16 ha1024 ha1040 ha1408 ha1776 ha1784 hslice hheap hs32 hs56]
  iMaterialize hs32 as ⟨%u24, %hu24, hs32⟩
  iMaterialize hs56 as ⟨%t312, %ht312, hs56⟩
  iDestruct (show (ptsTo c.sretPtr .full (leBytes128 (word128OfBytesLE cst16_off260Atom.bytes 0)) ∗
      ptsTo (c.sretPtr + 16#64) .full (leBytes64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_181AtomId)) ∗
      ptsTo (c.sretPtr + BitVec.ofNat 64 (16 + 8)) .full (leBytes64 (BitVec.zeroExtend 64 40#32)) ∗
      ptsTo (c.sretPtr + 32#64) .full u24 ∗ ptsTo (c.sretPtr + 56#64) .full t312) ⊢
      SessionRecordDeserResultOwn m.Block c.sretPtr none by
    iStart as [a0 [a16 [a24 [a32 a56]]]]
    rw [cst16_off260_le128]
    iDestruct (show (ptsTo (c.sretPtr + 16#64) .full (leBytes64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_181AtomId)) ∗
        ptsTo (c.sretPtr + BitVec.ofNat 64 (16 + 8)) .full (leBytes64 (BitVec.zeroExtend 64 40#32))) ⊢
        ptsTo (c.sretPtr + 16#64) .full (leBytes64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_181AtomId) ++ leBytes64 40#64) by
      rw [show c.sretPtr + BitVec.ofNat 64 (16 + 8) = (c.sretPtr + 16#64) + 8#64 by bv_omega,
          show (BitVec.zeroExtend 64 40#32 : BitVec 64) = 40#64 from rfl]
      exact Entails.of_eq (ptsToU64_pair_eq _ _ _)) with [a16 a24] as a16p
    iApply (pack_deser_err_result m.Block c.sretPtr (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_181AtomId)
      u24 t312 c.hsret368 hu24 ht312); iFrame) with [hs0 hs16a hs24a hs32 hs56] as hresOwn
  iMod (forget_ptsTo (AtomSep.Pure.leBytes128_length _)) with [ha0] as ua0
  iMod (forget_ptsTo hraw368) with [ha1040] as ua1040
  iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [ha1776] as ua1776
  wp_ret_raw
  iDestruct (show (ptsToUninit (c.ab 0) 16 ∗ ptsToUninit (c.ab 0 + 16#64) 1008 ∗
      ptsToUninit (c.ab 0 + 1024#64) 16 ∗ ptsToUninit (c.ab 0 + 1040#64) 368 ∗
      ptsToUninit (c.ab 0 + 1408#64) 368 ∗ ptsToUninit (c.ab 0 + 1776#64) 8 ∗
      ptsToUninit (c.ab 0 + 1784#64) 24) ⊢ ptsToUninit (c.ab 0) 1808 by
    exact Entails.of_eq (by close_uninit_split)) with [ua0 ha16 ha1024 ua1040 ha1408 ua1776 ha1784] as hab0
  dsimp only [P055Ctx.retPost, P055Ctx.tailPost, p055RetPost, p055TailPost]; rw [hres]
  iSplitR [hab0]; swap; · iExact hab0
  iExists paCur, saCur; iSplit; · exact ⟨hpa_out, hsa_out⟩
  iFrame

private theorem p055_b79_loop_ok (errBox pBuf : BitVec 64) (paCur saCur : Nat) :
    ∀ (vs : List (List (BitVec 8))) (curPtr : BitVec 64) (F_done : SepProp),
      vs ≠ [] → 24 * vs.length < 2 ^ 63 → curPtr.toNat + 24 * vs.length ≤ 2 ^ 64 →
      ((□ ctx ∗ (ptsToUninit curPtr (24 * vs.length) ∗ m.Heap paCur saCur ∗ F_done)) ⊢
        c.wp 81 [.i64 errBox, .i64 c.sretPtr, .i64 pBuf]) →
      (□ ctx ∗ (RustVecU8SliceOwn m.Block curPtr .full vs ∗ m.Heap paCur saCur ∗ F_done)) ⊢
        c.wp 79 [.i64 (curPtr + 8#64), .i64 (BitVec.ofNat 64 vs.length), .i64 errBox, .i64 c.sretPtr, .i64 pBuf] := by
  have hb := sessDeserSubStack_bounds m
  intro vs
  induction vs with
  | nil => intro _ _ hne; exact False.elim (hne rfl)
  | cons v rest ih =>
    intro curPtr F_done _ hlen24 hcur_bnd hdone81
    dsimp only [P055Ctx.wp]
    iStart as [#hctx [hsl [hheap hF]]]
    dsimp only [RustVecU8SliceOwn, RustVecU8Own, ptsToU64]
    iDestruct hsl as [⟨%vCap, %vBuf, %hvPure, hvCap, hvBuf, hvLen, hvRest⟩ hslRest]
    obtain ⟨_hv24, hvLe, hv63, hvNe, hvBnd⟩ := hvPure
    have hb78 : (□ ctx ∗ (ptsToUninit curPtr 24 ∗ RustVecU8SliceOwn m.Block (curPtr + 24#64) .full rest ∗
        m.Heap paCur saCur ∗ F_done)) ⊢
        c.wp 78 [.i64 (BitVec.ofNat 64 (v :: rest).length), .i64 (curPtr + 8#64),
              .i64 errBox, .i64 c.sretPtr, .i64 pBuf] := by
      dsimp only [P055Ctx.wp]
      iStart as [#hctx [hu24 [hslR [hheap hF]]]]
      wp_steps
      wp_branch hrem1
      · simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at hrem1
        have ht := congrArg BitVec.toNat hrem1
        simp only [List.length_cons] at hlen24 ht
        rw [ofNat64_toNat (by omega), show (1#64 : BitVec 64).toNat = 1 from rfl] at ht
        have hrest_nil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hrest_nil; dsimp only [RustVecU8SliceOwn]; iClear hslR
        iApply (hdone81); iFrame
      · simp only [AtomSep.conditionHolds_EQ_subPState, beq_eq_false_iff_ne] at hrem1
        have hlen_cons : (v :: rest).length = rest.length + 1 := rfl
        have hrest_ne : rest ≠ [] := by intro hnil; subst hnil; exact hrem1 rfl
        have hrest_pos : 0 < rest.length := List.length_pos_of_ne_nil hrest_ne
        have hsub1 : BitVec.ofNat 64 (v :: rest).length - 1#64 = BitVec.ofNat 64 rest.length := by
          rw [hlen_cons, BitVec.ofNat_add]; bv_omega
        rw [hsub1, show curPtr + BitVec.ofNat 64 (8 + 24) = (curPtr + 24#64) + 8#64 by bv_omega]
        have hcur24_bnd : (curPtr + 24#64).toNat + 24 * rest.length ≤ 2 ^ 64 := by
          have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
          have hcur_c : curPtr.toNat + 24 * (rest.length + 1) ≤ 2 ^ 64 := hlen_cons ▸ hcur_bnd
          rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
        have hlen24_r : 24 * rest.length < 2 ^ 63 := by rw [hlen_cons] at hlen24; omega
        iApply (ih (curPtr + 24#64) (ptsToUninit curPtr 24 ∗ F_done) hrest_ne hlen24_r hcur24_bnd ?_)
        · iFrame
        · iStart as [#hctx [huRest [hheap [hu24 hF]]]]
          iDestruct (show (ptsToUninit curPtr 24 ∗ ptsToUninit (curPtr + 24#64) (24 * rest.length)) ⊢
              ptsToUninit curPtr (24 * (v :: rest).length) by
            rw [hlen_cons, show 24 * (rest.length + 1) = 24 + 24 * rest.length by omega,
                ptsToUninit_add (addr := curPtr) (m := 24) (by omega)]; exact Entails.rfl)
            with [hu24 huRest] as huAll
          iApply (hdone81); iFrame
    wp_steps
    rw [show BitVec.ofNat 64 (8 + 18446744073709551608) = 0#64 from rfl, BitVec.add_zero]
    wp_steps
    wp_branch hv0
    · have hvc0 : vCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hv0
      subst hvc0; simp only [↓reduceIte]; iClear hvRest
      iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [hvCap] as u0
      iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [hvBuf] as u8
      iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [hvLen] as u16
      iDestruct (show (ptsToUninit curPtr 8 ∗ ptsToUninit (curPtr + 8#64) 8 ∗ ptsToUninit (curPtr + 16#64) 8) ⊢
          ptsToUninit curPtr 24 by exact Entails.of_eq (by close_uninit_split)) with [u0 u8 u16] as hu24
      iApply (hb78); iFrame
    · have hvc_ne : vCap ≠ 0 := fun h0 => by subst h0; simp at hv0
      simp only [hvc_ne, ↓reduceIte]
      iDestruct hvRest as [hvBs [hvU hvBlk]]
      iMod (forget_ptsTo rfl) with [hvBs] as hvBsU
      iDestruct (show (ptsToUninit vBuf v.length ∗ ptsToUninit (vBuf + BitVec.ofNat 64 v.length) (vCap - v.length)) ⊢
          ptsToUninit vBuf vCap by
        rw [← ptsToUninit_add (by omega), Nat.add_sub_of_le hvLe]; exact Entails.rfl) with [hvBsU hvU] as hvCapU
      iDestruct (Entails.rfl) with [hvCap hvLen hslRest hF] as hfr
      wp_steps
      v2_call_c (sessDeserSubStack m) 1 g3 g0 (freeBlockNoRefundSpec m.Heap m.Block vBuf vCap paCur saCur m.freeStackNeed)
        (dealloc_no_refund_in_runtime_ctx m vBuf vCap paCur saCur c.hpl c.hrt c.hm)
        stack (dsimp only [freeBlockNoRefundSpec]; exact hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      dsimp only [freeBlockNoRefundSpec]
      iSplitL [hvCapU hvBlk hheap]
      · iSplit; · exact ⟨rfl, hvNe⟩
        iFrame
      iIntros hheap
      wp_jump
      iDestruct hfr as [hvCap hvLen hslRest hF]
      iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [hvCap] as u0
      iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [hvBuf] as u8
      iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [hvLen] as u16
      iDestruct (show (ptsToUninit curPtr 8 ∗ ptsToUninit (curPtr + 8#64) 8 ∗ ptsToUninit (curPtr + 16#64) 8) ⊢
          ptsToUninit curPtr 24 by exact Entails.of_eq (by close_uninit_split)) with [u0 u8 u16] as hu24
      iApply (hb78); iFrame

private theorem p055_b76_ok
    (errBox : BitVec 64) (raw368 : List (BitVec 8)) (prev : List (List (BitVec 8))) (paCur saCur : Nat)
    (hraw368 : raw368.length = 368) (hres : sessDec c.bs = none)
    (hpa_out : physOut ≤ paCur) (hsa_out : slotsOut ≤ saCur) :
    (□ ctx ∗ (ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
      ptsToUninit (c.ab 0 + 16#64) 1008 ∗ ptsToUninit (c.ab 0 + 1024#64) 16 ∗
      ptsTo (c.ab 0 + 1040#64) .full raw368 ∗
      RustVecVecU8Own m.Block (c.ab 0 + 1408#64) .full prev ∗
      ptsToUninit (c.ab 0 + 0x598#64) 344 ∗
      ptsTo (c.ab 0 + 1776#64) .full (leBytes64 (c.ab 0 + 1024#64)) ∗
      ptsToUninit (c.ab 0 + 1784#64) 24 ∗
      ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗
      ProstDecodeErrLeOwn m.Block 4 errBox ∗ m.Heap paCur saCur)) ⊢
    c.wp 76 [.i64 errBox, .i64 c.sretPtr] := by
  have hb := sessDeserSubStack_bounds m
  dsimp only [P055Ctx.wp]
  iStart as [#hctx [ha0 [ha16 [ha1024 [ha1040 [hprev [ha598 [ha1776 [ha1784 [hsret [hslice [herr hheap]]]]]]]]]]]]
  dsimp only [RustVecVecU8Own, ptsToU64]
  iDestruct hprev as ⟨%pCap, %pBuf, %hpPure, hpCap, hpBuf, hpLen, hpRest⟩
  obtain ⟨_, hpLe, hp63, hp24c, hpNe, _hpAl, hpBnd⟩ := hpPure
  rw [show (c.ab 0 + 1408#64) + 8#64 = c.ab 0 + 0x588#64 by bv_omega,
      show (c.ab 0 + 1408#64) + 16#64 = c.ab 0 + 0x590#64 by bv_omega]
  have hb81 : (□ ctx ∗ (ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
      ptsToUninit (c.ab 0 + 16#64) 1008 ∗ ptsToUninit (c.ab 0 + 1024#64) 16 ∗
      ptsTo (c.ab 0 + 1040#64) .full raw368 ∗
      ptsTo (c.ab 0 + 1408#64) .full (leBytes64 (BitVec.ofNat 64 pCap)) ∗
      ptsTo (c.ab 0 + 0x588#64) .full (leBytes64 pBuf) ∗
      ptsTo (c.ab 0 + 0x590#64) .full (leBytes64 (BitVec.ofNat 64 prev.length)) ∗
      (if pCap = 0 then emp else ptsToUninit pBuf (24 * pCap) ∗ m.Block pBuf (24 * pCap)) ∗
      ptsToUninit (c.ab 0 + 0x598#64) 344 ∗
      ptsTo (c.ab 0 + 1776#64) .full (leBytes64 (c.ab 0 + 1024#64)) ∗
      ptsToUninit (c.ab 0 + 1784#64) 24 ∗
      ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗
      ProstDecodeErrLeOwn m.Block 4 errBox ∗ m.Heap paCur saCur)) ⊢
      c.wp 81 [.i64 errBox, .i64 c.sretPtr, .i64 pBuf] := by
    dsimp only [P055Ctx.wp]
    iStart as [#hctx [ha0 [ha16 [ha1024 [ha1040 [hpCap [hpBuf [hpLen [hpU [ha598 [ha1776 [ha1784 [hsret [hslice [herr hheap]]]]]]]]]]]]]]]
    have hfinish83 : (□ ctx ∗ (ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
        ptsToUninit (c.ab 0 + 16#64) 1008 ∗ ptsToUninit (c.ab 0 + 1024#64) 16 ∗
        ptsTo (c.ab 0 + 1040#64) .full raw368 ∗
        ptsTo (c.ab 0 + 1408#64) .full (leBytes64 (BitVec.ofNat 64 pCap)) ∗
        ptsTo (c.ab 0 + 0x588#64) .full (leBytes64 pBuf) ∗
        ptsTo (c.ab 0 + 0x590#64) .full (leBytes64 (BitVec.ofNat 64 prev.length)) ∗
        ptsToUninit (c.ab 0 + 0x598#64) 344 ∗
        ptsTo (c.ab 0 + 1776#64) .full (leBytes64 (c.ab 0 + 1024#64)) ∗
        ptsToUninit (c.ab 0 + 1784#64) 24 ∗
        ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗
        ProstDecodeErrLeOwn m.Block 4 errBox ∗ m.Heap paCur saCur)) ⊢
        c.wp 83 [.i64 errBox, .i64 c.sretPtr] := by
      dsimp only [P055Ctx.wp]
      iStart as [#hctx [ha0 [ha16 [ha1024 [ha1040 [hpCap [hpBuf [hpLen [ha598 [ha1776 [ha1784 [hsret [hslice [herr hheap]]]]]]]]]]]]]]
      iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [hpCap] as u1408
      iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [hpBuf] as u1416
      iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [hpLen] as u1424
      iDestruct (show (ptsToUninit (c.ab 0 + 1408#64) 8 ∗ ptsToUninit (c.ab 0 + 0x588#64) 8 ∗
          ptsToUninit (c.ab 0 + 0x590#64) 8 ∗ ptsToUninit (c.ab 0 + 0x598#64) 344) ⊢
          ptsToUninit (c.ab 0 + 1408#64) 368 by exact Entails.of_eq (by close_uninit_split))
        with [u1408 u1416 u1424 ha598] as ha1408
      iApply (p055_b83_ok c errBox raw368 paCur saCur hraw368 hres hpa_out hsa_out); iFrame
    wp_steps
    wp_branch hcap0
    · have hp0 : pCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0
      subst hp0; simp only [↓reduceIte]; iClear hpU
      iApply (hfinish83); iFrame
    · have hp_ne0 : pCap ≠ 0 := fun h0 => by subst h0; simp at hcap0
      simp only [hp_ne0, ↓reduceIte]
      iDestruct hpU as [hpU hpBlk]
      iDestruct (Entails.rfl) with [ha0 ha16 ha1024 ha1040 hpCap hpBuf hpLen ha598 ha1776 ha1784 hsret hslice herr] as hfr
      wp_steps
      have hmul : (BitVec.ofNat 64 pCap + (BitVec.ofNat 64 pCap <<< 1)) <<< 3 = BitVec.ofNat 64 (24 * pCap) :=
        BitVec.eq_of_toNat_eq (by rw [mul24_shl_eq (by omega), ofNat64_toNat (by omega)])
      rw [hmul]
      v2_call_c (sessDeserSubStack m) 1 g3 g0 (freeBlockNoRefundSpec m.Heap m.Block pBuf (24 * pCap) paCur saCur m.freeStackNeed)
        (dealloc_no_refund_in_runtime_ctx m pBuf (24 * pCap) paCur saCur c.hpl c.hrt c.hm)
        stack (dsimp only [freeBlockNoRefundSpec]; exact hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      dsimp only [freeBlockNoRefundSpec]
      iSplitL [hpU hpBlk hheap]
      · iSplit; · exact ⟨rfl, hpNe⟩
        iFrame
      iIntros hheap
      wp_jump
      iDestruct hfr as [ha0 ha16 ha1024 ha1040 hpCap hpBuf hpLen ha598 ha1776 ha1784 hsret hslice herr]
      iApply (hfinish83); iFrame
  wp_steps
  wp_branch hlen0
  · have hp_nil : prev = [] := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff (by omega)).mp hlen0)
    subst hp_nil
    by_cases hc0 : pCap = 0
    · subst hc0; simp only [↓reduceIte, List.length_nil]
      iApply (hb81); simp only [↓reduceIte, List.length_nil]; iFrame
    · simp only [hc0, ↓reduceIte, List.length_nil, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]
      iDestruct hpRest as [hslEmpty [hpU hpBlk]]
      dsimp only [RustVecU8SliceOwn]; iClear hslEmpty
      iApply (hb81); simp only [hc0, ↓reduceIte, List.length_nil]; iFrame
  · have hp_pos : 0 < prev.length := by by_contra h0; simp [show prev.length = 0 by omega] at hlen0
    have hpc_ne0 : pCap ≠ 0 := by omega
    simp only [hpc_ne0, ↓reduceIte]
    iDestruct hpRest as [hsliceP [hpU hpBlk]]
    wp_steps; wp_jump
    iApply (p055_b79_loop_ok c errBox pBuf paCur saCur prev pBuf
      (ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
        ptsToUninit (c.ab 0 + 16#64) 1008 ∗ ptsToUninit (c.ab 0 + 1024#64) 16 ∗
        ptsTo (c.ab 0 + 1040#64) .full raw368 ∗
        ptsTo (c.ab 0 + 1408#64) .full (leBytes64 (BitVec.ofNat 64 pCap)) ∗
        ptsTo (c.ab 0 + 0x588#64) .full (leBytes64 pBuf) ∗
        ptsTo (c.ab 0 + 0x590#64) .full (leBytes64 (BitVec.ofNat 64 prev.length)) ∗
        ptsToUninit (pBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗
        m.Block pBuf (24 * pCap) ∗ ptsToUninit (c.ab 0 + 0x598#64) 344 ∗
        ptsTo (c.ab 0 + 1776#64) .full (leBytes64 (c.ab 0 + 1024#64)) ∗
        ptsToUninit (c.ab 0 + 1784#64) 24 ∗
        ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗
        ProstDecodeErrLeOwn m.Block 4 errBox)
      (List.ne_nil_of_length_pos hp_pos) (by omega) (by omega) ?_)
    · iFrame
    · iStart as [#hctx [huPrev [hheap [ha0 [ha16 [ha1024 [ha1040 [hpCap [hpBuf [hpLen [hpU [hpBlk [ha598 [ha1776 [ha1784 [hsret [hslice herr]]]]]]]]]]]]]]]]]
      iDestruct (show (ptsToUninit pBuf (24 * prev.length) ∗
          ptsToUninit (pBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length))) ⊢
          ptsToUninit pBuf (24 * pCap) by
        rw [← ptsToUninit_add (by omega), show 24 * prev.length + 24 * (pCap - prev.length) = 24 * pCap by omega]
        exact Entails.rfl) with [huPrev hpU] as hpUAll
      iApply (hb81); simp only [hpc_ne0, ↓reduceIte]; iFrame

private theorem p055_b74_ok
    (errBox : BitVec 64) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (paCur saCur : Nat) (hres : sessDec c.bs = none)
    (hpa_out : physOut ≤ paCur) (hsa_out : slotsOut ≤ saCur) :
    (□ ctx ∗ (c.errBase prev curr ∗ ptsToUninit (c.ab 0 + 1408#64) 368 ∗
      ProstDecodeErrLeOwn m.Block 4 errBox ∗ m.Heap paCur saCur)) ⊢
    c.wp 74 [.i64 errBox, .i64 c.sretPtr] := by
  have h1040 : (c.ab 0 + 1040#64).toNat + 368 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  have h1408 : (c.ab 0 + 1408#64).toNat + 368 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  have hb := sessDeserSubStack_bounds m
  dsimp only [P055Ctx.wp, P055Ctx.errBase]
  iStart as [#hctx [[ha0 [ha16 [ha1024 [hrec [ha1776 [ha1784 [hsret hslice]]]]]]] [ha1408 [herr hheap]]]]
  iDestruct (reloc_sessionRecordRaw m.Block .full prev curr (c.ab 0 + 1040#64) (c.ab 0 + 1408#64) h1408)
    with [hrec] as ⟨%raw368, %hraw368, ha1040, hrecBack⟩
  iDestruct (Entails.rfl) with [ha0 ha16 ha1024 ha1776 ha1784 hsret hslice herr hheap hrecBack] as hfr1
  wp_steps
  p055_memcpy c.hpl c.hrt raw368 hraw368 (c.ab 0 + 1408#64) (c.ab 0 + 1040#64) h1408 h1040 ha1408 ha1040
  iDestruct hfr1 as [ha0 ha16 ha1024 ha1776 ha1784 hsret hslice herr hheap hrecBack]
  iApplyWand hrecBack ha1408 as hrec1408
  dsimp only [SessionRecordRawOwn]
  iDestruct hrec1408 as [%_h1408 [hprev hcurr]]
  rw [show (c.ab 0 + 1408#64) + 0x18#64 = c.ab 0 + 0x598#64 by bv_omega]
  cases curr with
  | none =>
    dsimp only [OptSessionStructureOwn, ptsToU64]
    iDestruct hcurr as ⟨%cTail, %hcPure, hcTag, hcTail⟩
    obtain ⟨_, hcTailLen⟩ := hcPure
    wp_steps
    wp_branch hcond; swap; · exfalso; simp [vecNoneNicheWord] at hcond
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [hcTag] as u598
    iMod (forget_ptsTo hcTailLen) with [hcTail] as u5a0
    rw [show c.ab 0 + BitVec.ofNat 64 (1432 + 8) = (c.ab 0 + 0x598#64) + 8#64 by bv_omega]
    iDestruct (show (ptsToUninit (c.ab 0 + 0x598#64) 8 ∗ ptsToUninit ((c.ab 0 + 0x598#64) + 8#64) 336) ⊢
        ptsToUninit (c.ab 0 + 0x598#64) 344 by exact Entails.of_eq (by close_uninit_split)) with [u598 u5a0] as ha598
    iApply (p055_b76_ok c errBox raw368 prev paCur saCur hraw368 hres hpa_out hsa_out); iFrame
  | some sd =>
    dsimp only [OptSessionStructureOwn]
    iDestruct (Entails.of_eq (sessionStructure_eq_head_tail320 m.Block (c.ab 0 + 0x598#64) .full sd))
      with [hcurr] as [%_hc344 [hcli hctail]]
    dsimp only [RustVecU8Own, ptsToU64]
    iDestruct hcli as ⟨%cCap, %cBuf, %hcPure, hcCap, hcBuf, hcLen, hcRest⟩
    obtain ⟨hc24, hcLe, hc63, hcNe, hcBnd⟩ := hcPure
    wp_steps
    wp_branch hcond; · exfalso; rw [AtomSep.conditionHolds_EQ_addPState, ofNat64_add_one_ne_zero hc63] at hcond; cases hcond
    rw [show c.ab 0 + BitVec.ofNat 64 (1432 + 8) = (c.ab 0 + 0x598#64) + 8#64 by bv_omega,
        show c.ab 0 + BitVec.ofNat 64 (1432 + 16) = (c.ab 0 + 0x598#64) + 16#64 by bv_omega,
        show c.ab 0 + BitVec.ofNat 64 (1432 + 24) = (c.ab 0 + 0x598#64) + 0x18#64 by bv_omega]
    iDestruct (show (ptsTo (c.ab 0 + 0x598#64) .full (leBytes64 (BitVec.ofNat 64 cCap)) ∗
        ptsTo ((c.ab 0 + 0x598#64) + 8#64) .full (leBytes64 cBuf) ∗
        ptsTo ((c.ab 0 + 0x598#64) + 16#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
        (if cCap = 0 then emp else ptsTo cBuf .full sd.localIdentityPublic ∗
          ptsToUninit (cBuf + BitVec.ofNat 64 sd.localIdentityPublic.length) (cCap - sd.localIdentityPublic.length) ∗
          m.Block cBuf cCap) ∗
        SessionTail320Own m.Block ((c.ab 0 + 0x598#64) + 0x18#64) .full sd) ⊢
        SessionStructureOwn m.Block (c.ab 0 + 1432#64) .full sd by
      iStart as [x0 [x1 [x2 [x3 x4]]]]
      rw [show (1432#64 : BitVec 64) = 0x598#64 from rfl, sessionStructure_eq_head_tail320]
      iSplit; · exact p055_ab0_off_bound c.hab (off := 1432) (len := 344) (by omega)
      iSplitR [x4]; swap; · iExact x4
      have hli := pack_rustVecU8Src (block := m.Block) (ptr := c.ab 0 + 0x598#64) (bufPtr := cBuf)
        (dq := .full) (cap := cCap) (bs := sd.localIdentityPublic) ⟨hc24, hcLe, hc63, hcNe, hcBnd⟩
      simp only [↓reduceIte, ptsToU64] at hli; iApply (hli); iFrame)
      with [hcCap hcBuf hcLen hcRest hctail] as hss
    iDestruct (Entails.rfl) with [ha0 ha16 ha1024 ha1040 hprev ha1776 ha1784 hsret hslice herr] as hfr2
    wp_steps
    v2_call_c (sessDeserSubStack m) 7 g1 g0 (dropGlueSessionStructureSpec m.Heap m.Block (c.ab 0 + 1432#64) sd paCur saCur m.freeStackNeed)
      (drop_glue_session_structure_atom_ok m (c.ab 0 + 1432#64) sd paCur saCur c.hpl c.halloc c.hrt c.hm)
      stack (dsimp only [dropGlueSessionStructureSpec]; exact hb.2.2.2.2.2.2.2.2.2.2.2.2.1)
    dsimp only [dropGlueSessionStructureSpec]
    iSplitL [hss hheap]
    · iSplit; · exact rfl
      iFrame
    iIntros [ha598 hheap]
    wp_jump
    iDestruct hfr2 as [ha0 ha16 ha1024 ha1040 hprev ha1776 ha1784 hsret hslice herr]
    iApply (p055_b76_ok c errBox raw368 prev paCur saCur hraw368 hres hpa_out hsa_out); iFrame

private theorem p055_b68_ok
    (errBox msgPtr msgLen fldPtr fldLen : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (paCur saCur : Nat)
    (hres : sessDec c.bs = none)
    (hpa_push : physOut + mallocPhysCost 128 ≤ paCur) (hsa_push : slotsOut + mallocSlotsCost 128 ≤ saCur) :
    (□ ctx ∗ (c.errBase prev curr ∗
      ptsTo (c.ab 0 + 1408#64) .full (leBytes64 errBox) ∗ ptsToUninit (c.ab 0 + 1416#64) 360 ∗
      ProstDecodeErrLeOwn m.Block 3 errBox ∗ m.Heap paCur saCur)) ⊢
    c.wp 68 [.i64 msgPtr, .i64 msgLen, .i64 fldPtr, .i64 fldLen, .i64 c.sretPtr] := by
  have hb := sessDeserSubStack_bounds m
  dsimp only [P055Ctx.wp]
  iStart as [#hctx [hbase [h1408 [h1416 [herr hheap]]]]]
  dsimp only [ProstDecodeErrLeOwn]
  iDestruct herr as ⟨%kindBytes, %cap, %es, %hePure, herr⟩
  obtain ⟨hno, hcap_le, hlen_le⟩ := hePure
  have hbud := prostPushBudget_of_errLe (cap := cap) (len := es.length) (physAvail := paCur) (slotsAvail := saCur)
    hcap_le (fun h0 => hlen_le.1 (List.eq_nil_of_length_eq_zero h0))
    (fun hne => hlen_le.2 (fun h => hne (by simp [h])))
    (by split <;> omega) (by split <;> omega)
  let entry : ProstStackEntry := ⟨msgPtr, msgLen, fldPtr, fldLen⟩
  wp_steps
  v2_call_c (sessDeserSubStack m) 2 g5 g0
    (prostDecodeErrorPushCallSpec m.Heap m.Block (c.ab 0 + 1408#64) .full errBox kindBytes cap es entry paCur saCur
      (176 + Nat.max m.mallocStackNeed m.reallocStackNeed))
    (R.hext_m.prost_err_push_ok (c.ab 0 + 1408#64) .full errBox kindBytes cap es entry paCur saCur)
    stack (dsimp only [prostDecodeErrorPushCallSpec]; exact hb.2.2.2.2.2.2.2.2.2.1)
  dsimp only [prostDecodeErrorPushCallSpec, entry, ptsToU64]
  iSplitL [h1408 herr hheap]
  · iSplit; · exact ⟨rfl, rfl, rfl, rfl, rfl, hbud.1⟩
    iFrame
  iIntros [h1408 [herr hheap]]
  wp_steps; wp_jump
  iDestruct (prostDecodeErrLe_after_push m.Block 4 errBox kindBytes cap es entry hno (by omega) hbud.2.1) with [herr] as herr
  iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [h1408] as u1408
  iDestruct (show (ptsToUninit (c.ab 0 + 1408#64) 8 ∗ ptsToUninit (c.ab 0 + 1416#64) 360) ⊢
      ptsToUninit (c.ab 0 + 1408#64) 368 by exact Entails.of_eq (by close_uninit_split)) with [u1408 h1416] as ha1408
  iApply (p055_b74_ok c errBox prev curr (prostPushPhysAfter cap es.length paCur) (prostPushSlotsAfter cap es.length saCur)
    hres (by have := hbud.2.2.1; split at this <;> omega) (by have := hbud.2.2.2; split at this <;> omega)); iFrame

private theorem p055_b67_ok (errBox : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (paCur saCur : Nat)
    (hres : sessDec c.bs = none)
    (hpa_push : physOut + mallocPhysCost 128 ≤ paCur) (hsa_push : slotsOut + mallocSlotsCost 128 ≤ saCur) :
    (□ ctx ∗ (c.errBase prev curr ∗ ptsToUninit (c.ab 0 + 1408#64) 368 ∗
      ProstDecodeErrLeOwn m.Block 3 errBox ∗ m.Heap paCur saCur)) ⊢
    c.wp 67 [.i64 errBox, .i64 c.sretPtr] := by
  dsimp only [P055Ctx.wp]
  iStart as [#hctx [hbase [ha1408 [herr hheap]]]]
  iDestruct (p055_u368_split_8_360 (c.ab 0)) with [ha1408] as [h1408 h1416]
  wp_steps; wp_jump
  iApply (p055_b68_ok c errBox _ _ _ _ prev curr paCur saCur hres hpa_push hsa_push); iFrame

private theorem p055_b94_ok (errBox : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (paCur saCur : Nat)
    (hres : sessDec c.bs = none)
    (hpa_push : physOut + mallocPhysCost 128 ≤ paCur) (hsa_push : slotsOut + mallocSlotsCost 128 ≤ saCur) :
    (□ ctx ∗ (c.errBase prev curr ∗ ptsToUninit (c.ab 0 + 1408#64) 368 ∗
      ProstDecodeErrLeOwn m.Block 3 errBox ∗ m.Heap paCur saCur)) ⊢
    c.wp 94 [.i64 errBox, .i64 c.sretPtr] := by
  dsimp only [P055Ctx.wp]
  iStart as [#hctx [hbase [ha1408 [herr hheap]]]]
  iDestruct (p055_u368_split_8_360 (c.ab 0)) with [ha1408] as [h1408 h1416]
  wp_steps; wp_jump
  iApply (p055_b68_ok c errBox _ _ _ _ prev curr paCur saCur hres hpa_push hsa_push); iFrame

private theorem p055_b66_ok (kindWord : BitVec 64)
    (tail40 : List (BitVec 8)) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (paCur saCur : Nat) (ht40 : tail40.length = 40) (hno : ProstKindNonOwning (leBytes64 kindWord ++ tail40))
    (hres : sessDec c.bs = none)
    (hpa_from : physOut + mallocPhysCost 72 + mallocPhysCost 128 ≤ paCur)
    (hsa_from : slotsOut + mallocSlotsCost 72 + mallocSlotsCost 128 ≤ saCur) :
    (□ ctx ∗ (c.errBase prev curr ∗
      ptsToUninit (c.ab 0 + 1408#64) 8 ∗ ptsTo (c.ab 0 + 1416#64) .full tail40 ∗
      ptsToUninit (c.ab 0 + 1456#64) 320 ∗ m.Heap paCur saCur)) ⊢
    c.wp 66 [.i64 kindWord, .i64 c.sretPtr] := by
  have hb := sessDeserSubStack_bounds m
  have hb48 : (c.ab 0 + 1408#64).toNat + 48 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  have hlen48 : (leBytes64 kindWord ++ tail40).length = 48 := by simp [ht40]
  dsimp only [P055Ctx.wp]
  iStart as [#hctx [hbase [h1408 [h1416 [h1456 hheap]]]]]
  wp_steps
  iDestruct (p055_join_word_tail kindWord) with [h1408 h1416] as h48
  v2_call_c (sessDeserSubStack m) 4 g1 g1
    (prostDecodeErrorFromCallSpec m.Heap m.Block (c.ab 0 + 1408#64) .full (leBytes64 kindWord ++ tail40) paCur saCur (32 + m.mallocStackNeed))
    (R.hext_m.prost_err_from_ok (c.ab 0 + 1408#64) .full (leBytes64 kindWord ++ tail40) paCur saCur)
    stack (dsimp only [prostDecodeErrorFromCallSpec]; exact hb.2.2.2.2.2.2.2.2.1)
  dsimp only [prostDecodeErrorFromCallSpec]
  iSplitL [h48 hheap]
  · iSplit; · exact ⟨rfl, hb48, hlen48, by omega, by omega⟩
    iFrame
  iIntros %errBox [h48 [herr hheap]]
  wp_jump
  iDestruct (prostDecodeErrLe_of_inner0 m.Block 3 errBox (leBytes64 kindWord ++ tail40) hno) with [herr] as herr
  iMod (forget_ptsTo hlen48) with [h48] as u48
  iDestruct (p055_u368_join_48_320 (c.ab 0)) with [u48 h1456] as ha1408
  iApply (p055_b67_ok c errBox prev curr (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72) hres (by omega) (by omega)); iFrame

private theorem p055_b72_ok (kindWord : BitVec 64)
    (tail40 : List (BitVec 8)) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (paCur saCur : Nat) (ht40 : tail40.length = 40) (hno : ProstKindNonOwning (leBytes64 kindWord ++ tail40))
    (hres : sessDec c.bs = none)
    (hpa_from : physOut + mallocPhysCost 72 ≤ paCur) (hsa_from : slotsOut + mallocSlotsCost 72 ≤ saCur) :
    (□ ctx ∗ (c.errBase prev curr ∗
      ptsToUninit (c.ab 0 + 1408#64) 8 ∗ ptsTo (c.ab 0 + 1416#64) .full tail40 ∗
      ptsToUninit (c.ab 0 + 1456#64) 320 ∗ m.Heap paCur saCur)) ⊢
    c.wp 72 [.i64 kindWord, .i64 c.sretPtr] := by
  have hb := sessDeserSubStack_bounds m
  have hb48 : (c.ab 0 + 1408#64).toNat + 48 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  have hlen48 : (leBytes64 kindWord ++ tail40).length = 48 := by simp [ht40]
  dsimp only [P055Ctx.wp]
  iStart as [#hctx [hbase [h1408 [h1416 [h1456 hheap]]]]]
  wp_steps
  iDestruct (p055_join_word_tail kindWord) with [h1408 h1416] as h48
  v2_call_c (sessDeserSubStack m) 4 g1 g1
    (prostDecodeErrorFromCallSpec m.Heap m.Block (c.ab 0 + 1408#64) .full (leBytes64 kindWord ++ tail40) paCur saCur (32 + m.mallocStackNeed))
    (R.hext_m.prost_err_from_ok (c.ab 0 + 1408#64) .full (leBytes64 kindWord ++ tail40) paCur saCur)
    stack (dsimp only [prostDecodeErrorFromCallSpec]; exact hb.2.2.2.2.2.2.2.2.1)
  dsimp only [prostDecodeErrorFromCallSpec]
  iSplitL [h48 hheap]
  · iSplit; · exact ⟨rfl, hb48, hlen48, by omega, by omega⟩
    iFrame
  iIntros %errBox [h48 [herr hheap]]
  wp_jump; wp_steps; wp_jump
  iDestruct (prostDecodeErrLe_of_inner0 m.Block 4 errBox (leBytes64 kindWord ++ tail40) hno) with [herr] as herr
  iMod (forget_ptsTo hlen48) with [h48] as u48
  iDestruct (p055_u368_join_48_320 (c.ab 0)) with [u48 h1456] as ha1408
  iApply (p055_b74_ok c errBox prev curr (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72) hres (by omega) (by omega)); iFrame

private theorem p055_b85_ok (errBox : BitVec 64)
    (pad8 : List (BitVec 8)) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (paCur saCur : Nat) (hpad8 : pad8.length = 8) (hres : sessDec c.bs = none)
    (hpa_push : physOut + mallocPhysCost 128 ≤ paCur) (hsa_push : slotsOut + mallocSlotsCost 128 ≤ saCur) :
    (□ ctx ∗ (c.errBase prev curr ∗
      ptsTo (c.ab 0 + 1408#64) .full (leBytes64 1#64) ∗ ptsTo (c.ab 0 + 1416#64) .full (leBytes64 errBox) ∗
      ptsTo (c.ab 0 + 1424#64) .full pad8 ∗ ptsToUninit (c.ab 0 + 1432#64) 344 ∗
      ProstDecodeErrLeOwn m.Block 3 errBox ∗ m.Heap paCur saCur)) ⊢
    c.wp 85 [.i64 c.sretPtr] := by
  dsimp only [P055Ctx.wp]
  iStart as [#hctx [hbase [h1408 [h1416 [h1424 [h1432 [herr hheap]]]]]]]
  wp_steps; wp_jump
  iMod (p055_forget_u368_pad8 (c.ab 0) 1#64 errBox hpad8) with [h1408 h1416 h1424 h1432] as ha1408
  iApply (p055_b67_ok c errBox prev curr paCur saCur hres hpa_push hsa_push); iFrame

private theorem p055_b88_ok (errBox : BitVec 64)
    (pad8 : List (BitVec 8)) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (paCur saCur : Nat) (hpad8 : pad8.length = 8) (hres : sessDec c.bs = none)
    (hpa_out : physOut ≤ paCur) (hsa_out : slotsOut ≤ saCur) :
    (□ ctx ∗ (c.errBase prev curr ∗
      ptsTo (c.ab 0 + 1408#64) .full (leBytes64 1#64) ∗ ptsTo (c.ab 0 + 1416#64) .full (leBytes64 errBox) ∗
      ptsTo (c.ab 0 + 1424#64) .full pad8 ∗ ptsToUninit (c.ab 0 + 1432#64) 344 ∗
      ProstDecodeErrLeOwn m.Block 4 errBox ∗ m.Heap paCur saCur)) ⊢
    c.wp 88 [.i64 c.sretPtr] := by
  dsimp only [P055Ctx.wp]
  iStart as [#hctx [hbase [h1408 [h1416 [h1424 [h1432 [herr hheap]]]]]]]
  wp_steps; wp_jump
  iMod (p055_forget_u368_pad8 (c.ab 0) 1#64 errBox hpad8) with [h1408 h1416 h1424 h1432] as ha1408
  iApply (p055_b74_ok c errBox prev curr paCur saCur hres hpa_out hsa_out); iFrame
end P055Proofs1

private theorem p055_empty_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (physAvail slotsAvail codecPhys codecSlots : Nat)
    (hpl : ProtocolPlacementCore pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr sessionRecordDeserializeAtom.id) ctx
      (sessionRecordDeserializeSpec m sessDec sretPtr slicePtr dqSlice []
        physAvail slotsAvail codecPhys codecSlots) := by
  have hcode : ctx ⊢ CodeAtomLoaded sessionRecordDeserializeAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded sessionRecordDeserializeAtom pl :=
    Entails.trans (AtomSep.affine_elim ctx)
      (atomVeneersLoaded_of_noVeneers (fun off => hpl.no_veneers sessionRecordDeserializeAtom.id off))
  have hb := sessDeserSubStack_bounds m
  let callSpec : CallSpec :=
    { sig := { argLocs := gs2, retLocs := g0, stackNeed := sessDeserStackNeed m }
      pre := fun args =>
        ⌜CallSpec.a64 args 0 = sretPtr ∧ CallSpec.a64 args 1 = slicePtr ∧
          CallSpec.a64 args 2 = 0#64 ∧
          sretPtr.toNat + 368 ≤ 2 ^ 64 ∧ slicePtr.toNat + 0 ≤ 2 ^ 64 ∧
          0 ≤ FILE_CAP ∧ codecPhys ≤ physAvail ∧ codecSlots ≤ slotsAvail⌝ ∗
        ptsToUninit sretPtr 368 ∗ ptsTo slicePtr dqSlice [] ∗ m.Heap physAvail slotsAvail
      post := fun _ _ =>
        p055TailPost m sretPtr slicePtr dqSlice [] (physAvail - codecPhys) (slotsAvail - codecSlots) [] }
  have habi : AbiCallOk onExit (pl.atomAddr sessionRecordDeserializeAtom.id) ctx callSpec.toAbiSpec := by
    refine p055_lift_v2_mod16 (sessDeserSubStack m) callSpec hcode hven rfl rfl rfl
      (by dsimp only [callSpec]; exact hb.1.symm) (by omega) ?_
    intro ab a0 a1 a2 hab
    dsimp only [callSpec, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    iStart as [#hctx [[%hpre [hsret [hslice hheap]]] hab0]]
    obtain ⟨ha0_eq, ha1_eq, ha2_eq, hsret368, _, _, _, _⟩ := hpre
    subst a0 a1 a2
    iDestruct (Entails.trans hro (cst16_off250_extract hpl)) with [#hctx] as h250
    rw [cst250_bytes_eq]
    iDestruct (show ptsToUninit (ab 0) 1808 ⊢
        ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
        ptsToUninit (ab 0 + 16#64) 336 ∗ ptsToUninit (ab 0 + 352#64) 336 ∗
        ptsToUninit (ab 0 + 688#64) 336 ∗
        ptsToUninit (ab 0 + 1024#64) 8 ∗ ptsToUninit (ab 0 + 1032#64) 8 ∗
        ptsToUninit (ab 0 + 1040#64) 8 ∗ ptsToUninit (ab 0 + 1048#64) 8 ∗
        ptsToUninit (ab 0 + 1056#64) 16 ∗ ptsToUninit (ab 0 + 1072#64) 704 ∗
        ptsToUninit (ab 0 + 1776#64) 8 ∗ ptsToUninit (ab 0 + 1784#64) 24 by
      exact Entails.of_eq (by symm; close_uninit_split))
      with [hab0] as [u0 [u8 [u16 [u352 [u688 [u1024 [u1032 [u1040 [u1048 [u1056 [u1072 [u1776 u1784]]]]]]]]]]]]
    iDestruct (Entails.rfl) with [u16 u352 u688 u1072 u1784 hsret hslice hheap] as hfr
    wp_steps
    rw [show (p055Cfg pl (sessDeserSubStack m)).symAddr 12 = pl.atomAddr cst16_off250AtomId from by
      dsimp only [p055Cfg, VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs, sessionRecordDeserMachCFG]; exact BitVec.add_zero _]
    wp_steps
    iDestruct (show (ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 8) ⊢
        |==> ptsToUninit (ab 0) 16 by
      iStart as [x0 x8]; iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [x0] as u0
      iModIntro
      iApply (show (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8) ⊢ ptsToUninit (ab 0) 16 by
        exact Entails.of_eq (by close_uninit_split))
      iFrame) with [u0 u8] as >u0_16
    wp_steps
    rw [show BitVec.ofNat 64 (1808 + 18446744073709551584) = 1776#64 from rfl]
    wp_steps
    iClear h250
    iDestruct hfr as [u16 u352 u688 u1072 u1784 hsret hslice hheap]
    wp_branch hlen0; swap; · exfalso; simp at hlen0
    iMod (forget_ptsTo (AtomSep.Pure.leBytes128_length _)) with [u0_16] as ua0
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [u1024] as ua1024
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [u1032] as ua1032
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [u1040] as ua1040
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [u1048] as ua1048
    iMod (forget_ptsTo (AtomSep.Pure.leBytes128_length _)) with [u1056] as ua1056
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [u1776] as ua1776
    iDestruct (show (ptsToUninit (ab 0 + 1024#64) 8 ∗ ptsToUninit (ab 0 + 1032#64) 8 ∗
        ptsToUninit (ab 0 + 1040#64) 8 ∗ ptsToUninit (ab 0 + 1048#64) 8 ∗
        ptsToUninit (ab 0 + 1056#64) 16 ∗ ptsToUninit (ab 0 + 1072#64) 704 ∗
        ptsToUninit (ab 0 + 1776#64) 8 ∗ ptsToUninit (ab 0 + 1784#64) 24) ⊢
        ptsToUninit (ab 0 + 1024#64) 784 by exact Entails.of_eq (by close_uninit_split))
      with [ua1024 ua1032 ua1040 ua1048 ua1056 u1072 ua1776 u1784] as ua1024All
    iMaterialize u16 as ⟨%uA, %huA, ha16⟩
    wp_steps; wp_jump
    iApply (p055_b60_ok m hpl hrt ab hab sretPtr slicePtr dqSlice [] [] none 0 8#64 vecNoneNicheWord uA emp
      physAvail slotsAvail (physAvail - codecPhys) (slotsAvail - codecSlots)
      hsret368 rfl huA (Nat.sub_le _ _) (Nat.sub_le _ _) rfl ?_)
    · iSplitL []; · iExact #hctx
      iFrame
    · intro mid336 hmid _
      iStart as [s0 [s8 [s16 [s24 [s32 hemp]]]]]
      iClear hemp
      dsimp only [SessionRecordDeserResultOwn, SessionRecordRawOwn, RustVecVecU8Own, OptSessionStructureOwn, ptsToU64]
      have hsret24_344 : (sretPtr + 0x18#64).toNat + 344 ≤ 2 ^ 64 := by
        have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
        rw [BitVec.toNat_add, show (0x18#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      iSplit; · exact hsret368
      iSplitR [s24 s32]
      · iExists 0, 8#64; simp only [↓reduceIte, List.length_nil]
        iSplit; · exact ⟨by omega, Nat.le_refl _, by decide, by decide, by decide, by decide, by decide⟩
        iFrame
      · iExists mid336; iSplit; · exact ⟨hsret24_344, hmid⟩
        rw [show sretPtr + BitVec.ofNat 64 (16 + 8) = sretPtr + 0x18#64 by bv_omega,
            show (sretPtr + 0x18#64) + 8#64 = sretPtr + 32#64 by bv_omega]; iFrame
  exact AbiCallOk.conseq (Nat.le_refl _) (fun rb => by
    dsimp only [CallSpec.toAbiSpec, callSpec, sessionRecordDeserializeSpec, CallSig.readArgs,
      CallSpec.a64, CallSpec.listGetD, AbiVal.as64, gs2, List.map, RegLoc.read, List.length_nil]
    exact Entails.rfl) (fun _ _ => Entails.rfl) habi

/-! ## 3. Tag `2` (`previous_sessions: Vec<Vec<u8>>`) Handler (`b21..b25`, `b90`, `b92..b93`) -/

section P055Proofs2
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  {physOut slotsOut : Nat} {R : RecordDeserEnv onExit pl ctx m physOut slotsOut}
  (c : P055Ctx (ctx := ctx) m R)

private theorem p055_tag2_b25_ok
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (valBs bs2 : List (BitVec 8)) (newCap : Nat) (newBuf : BitVec 64) (pa2 sa2 : Nat)
    (hlt_n : prev.length < newCap) (hn63 : newCap < 2 ^ 63) (hn24 : 24 * newCap < 2 ^ 63)
    (hnNe : newBuf ≠ 0#64) (hnAl : newBuf.toNat % 8 = 0) (hnBnd : newBuf.toNat + 24 * newCap ≤ 2 ^ 64)
    (hk27 : c.loopState (prev ++ [valBs]) curr bs2 pa2 sa2 ⊢
      c.wp 27 [.i64 c.sretPtr, .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64]) :
    (□ ctx ∗ (ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
      ptsToUninit (c.ab 0 + 16#64) 1008 ∗
      ptsTo (c.ab 0 + 1040#64) .full (leBytes64 (BitVec.ofNat 64 newCap)) ∗
      ptsTo (c.ab 0 + 0x418#64) .full (leBytes64 newBuf) ∗
      ptsTo (c.ab 0 + 0x420#64) .full (leBytes64 (BitVec.ofNat 64 prev.length)) ∗
      RustVecU8SliceOwn m.Block newBuf .full prev ∗
      ptsToUninit (newBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (newCap - prev.length)) ∗
      m.Block newBuf (24 * newCap) ∗
      OptSessionStructureOwn m.Block ((c.ab 0 + 1040#64) + 0x18#64) .full curr ∗
      ptsToUninit (c.ab 0 + 1408#64) 368 ∗
      c.cur bs2 ∗
      RustVecU8Own m.Block (c.ab 0 + 1784#64) .full valBs ∗
      ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ R.Heap pa2 sa2)) ⊢
    c.wp 25 [.i64 (BitVec.ofNat 64 prev.length), .i64 24#64, .i64 c.sretPtr,
          .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord] := by
  have ⟨_, _, _, h1040_24, h1040_368⟩ := p055_ab0_1040_props c.hab
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  let elemEnd := newBuf + BitVec.ofNat 64 (24 * prev.length)
  have helem24 : elemEnd.toNat + 24 ≤ 2 ^ 64 := by
    dsimp only [elemEnd]; rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  dsimp only [P055Ctx.wp]
  iStart as [#hctx [ha0 [ha16 [hpCap [hpBuf [hpLen [hslP [hpU [hpBlk [hcurr [ha1408 [hcur [hval [hsret [hslice hheap]]]]]]]]]]]]]]]
  dsimp only [RustVecU8Own, ptsToU64]
  iDestruct hval as ⟨%vCap, %vBuf, %hvPure, hvCap, hvBuf, hvLen, hvRest⟩
  obtain ⟨_, hvLe, hv63, hvNe, hvBnd⟩ := hvPure
  iDestruct (show ptsToUninit elemEnd (24 * (newCap - prev.length)) ⊢
      ptsToUninit elemEnd 16 ∗ ptsToUninit (elemEnd + 16#64) 8 ∗
      ptsToUninit (newBuf + BitVec.ofNat 64 (24 * (prev.length + 1))) (24 * (newCap - (prev.length + 1))) by
    exact Entails.of_eq (by
      rw [show 24 * (newCap - prev.length) = 24 + 24 * (newCap - (prev.length + 1)) by omega,
          ptsToUninit_add (addr := elemEnd) (m := 24) (by omega),
          ptsToUninit_add (addr := elemEnd) (m := 16) (n := 8) (by omega),
          show elemEnd + 24#64 = newBuf + BitVec.ofNat 64 (24 * (prev.length + 1)) by
            dsimp only [elemEnd]; rw [BitVec.add_assoc, show BitVec.ofNat 64 (24 * prev.length) + 24#64 =
              BitVec.ofNat 64 (24 * (prev.length + 1)) by
                rw [show 24 * (prev.length + 1) = 24 * prev.length + 24 by omega, BitVec.ofNat_add]],
          sepConj_assoc])) with [hpU] as [he0 [he16 hpU']]
  iDestruct (Entails.of_eq (ptsTo_u128_eq_pair64 (c.ab 0 + 1784#64) (BitVec.ofNat 64 vCap) vBuf))
    with [hvCap hvBuf] as hvPair
  rw [show (c.ab 0 + 1784#64) + 16#64 = c.ab 0 + 1800#64 by bv_omega]
  generalize hraw16_eq : leBytes128 (vBuf ++ BitVec.ofNat 64 vCap) = raw16
  have hraw16_len : raw16.length = 16 := by rw [← hraw16_eq]; exact AtomSep.Pure.leBytes128_length _
  iDestruct (Entails.rfl) with [ha0 ha16 hpCap hslP hpU' hpBlk hcurr ha1408 hcur hvRest hsret hslice hheap] as hfr
  wp_steps
  rw [show BitVec.ofNat 64 (1808 + 18446744073709551592) = 1784#64 from rfl]
  wp_steps
  rw [show newBuf + BitVec.ofNat 64 prev.length * 24#64 = elemEnd by
        dsimp only [elemEnd]; rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, BitVec.mul_comm, ← BitVec.ofNat_mul],
      show BitVec.ofNat 64 (1808 + 18446744073709551608) = 1800#64 from rfl]
  wp_steps; wp_jump; subst hraw16_eq
  rw [AtomSep.Pure.word128OfBytesLE_leBytes128]
  iDestruct hfr as [ha0 ha16 hpCap hslP hpU' hpBlk hcurr ha1408 hcur hvRest hsret hslice hheap]
  iMod (forget_ptsTo (AtomSep.Pure.leBytes128_length _)) with [hvPair] as uv0
  iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [hvLen] as uv16
  iDestruct (show (ptsToUninit (c.ab 0 + 1784#64) 16 ∗ ptsToUninit (c.ab 0 + 1800#64) 8) ⊢
      ptsToUninit (c.ab 0 + 1784#64) 24 by exact Entails.of_eq (by close_uninit_split)) with [uv0 uv16] as ha1784
  iDestruct (show (ptsTo elemEnd .full (leBytes128 (vBuf ++ BitVec.ofNat 64 vCap)) ∗
      ptsTo (elemEnd + 16#64) .full (leBytes64 (BitVec.ofNat 64 valBs.length)) ∗
      (if vCap = 0 then emp else ptsTo vBuf .full valBs ∗
        ptsToUninit (vBuf + BitVec.ofNat 64 valBs.length) (vCap - valBs.length) ∗ m.Block vBuf vCap)) ⊢
      RustVecU8SliceOwn m.Block elemEnd .full [valBs] by
    iStart as [e0 [e16 er]]
    iDestruct (Entails.of_eq (ptsTo_u128_eq_pair64 elemEnd (BitVec.ofNat 64 vCap) vBuf).symm) with [e0] as [ec eb]
    dsimp only [RustVecU8SliceOwn]; rw [sepConj_emp]
    have hp := pack_rustVecU8Src (block := m.Block) (ptr := elemEnd) (bufPtr := vBuf)
      (dq := .full) (cap := vCap) (bs := valBs) ⟨helem24, hvLe, hv63, hvNe, hvBnd⟩
    simp only [↓reduceIte, ptsToU64] at hp; iApply (hp); iFrame) with [he0 he16 hvRest] as heSlice
  have hlen_add1 : BitVec.ofNat 64 (prev.length + 1) = BitVec.ofNat 64 (prev ++ [valBs]).length := by
    simp only [List.length_append, List.length_singleton]
  have hlen_add1' : BitVec.ofNat 64 prev.length + 1#64 = BitVec.ofNat 64 (prev ++ [valBs]).length := by
    simp only [List.length_append, List.length_singleton, BitVec.ofNat_add]
  have hnc_ne : newCap ≠ 0 := by omega
  iApply (hk27)
  dsimp only [P055Ctx.loopState]
  iSplitL []; · iExact #hctx
  iSplitL [ha0]; · iExact ha0
  iSplitL [ha16]; · iExact ha16
  iSplitR [ha1408 hcur ha1784 hsret hslice hheap]; swap; · iFrame
  dsimp only [SessionRecordRawOwn, RustVecVecU8Own, ptsToU64]
  iSplit; · exact h1040_368
  iSplitR [hcurr]
  · iExists newCap, newBuf; simp only [List.length_append, List.length_singleton, hnc_ne, ↓reduceIte]
    iSplit; · exact ⟨h1040_24, by omega, hn63, hn24, hnNe, hnAl, hnBnd⟩
    rw [show (c.ab 0 + 1040#64) + 8#64 = c.ab 0 + 0x418#64 by bv_omega,
        show (c.ab 0 + 1040#64) + 16#64 = c.ab 0 + 0x420#64 by bv_omega]
    try rw [hlen_add1]
    try rw [hlen_add1']
    iDestruct (Entails.of_eq (rustVecU8SliceOwn_append m.Block .full prev [valBs] newBuf (by omega)).symm)
      with [hslP heSlice] as hslAll
    iFrame
  · rw [show c.ab 0 + BitVec.ofNat 64 (1040 + 24) = (c.ab 0 + 1040#64) + 0x18#64 by bv_omega]
    iExact hcurr

private theorem p055_tag2_realloc_b24
    (bs1 bs2 valBs : List (BitVec 8)) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (pCap : Nat) (pBuf : BitVec 64) (paCur saCur : Nat)
    (heq_len : prev.length = pCap) (hc_pos : 0 < pCap) (hprev_cap : prev.length ≤ FILE_CAP)
    (hpNe : pBuf ≠ 0#64) (_hpAl : pBuf.toNat % 8 = 0) (hpBnd : pBuf.toNat + 24 * pCap ≤ 2 ^ 64)
    (hpa_in : R.bytesP .lengthDelimited bs1 + R.grow24P prev.length ≤ paCur)
    (hsa_in : R.bytesS .lengthDelimited bs1 + R.grow24S prev.length ≤ saCur)
    (hmrf_s : mergeRecordField (prev, curr) 2 .lengthDelimited bs1 = some ((prev ++ [valBs], curr), bs2))
    (hbs2_le : bs2.length ≤ c.bs.length) (hbs2_drop : bs2 = c.bs.drop (c.bs.length - bs2.length))
    (hk_b27 : ∀ (valBs bs2 : List (BitVec 8)) (paNext saNext : Nat),
      mergeRecordField (prev, curr) 2 .lengthDelimited bs1 = some ((prev ++ [valBs], curr), bs2) →
      bs2.length ≤ c.bs.length → bs2 = c.bs.drop (c.bs.length - bs2.length) →
      paCur - R.recordFieldP (prev, curr) 2 .lengthDelimited bs1 ≤ paNext →
      saCur - R.recordFieldS (prev, curr) 2 .lengthDelimited bs1 ≤ saNext →
      c.loopState (prev ++ [valBs]) curr bs2 paNext saNext ⊢
      c.wp 27 [.i64 c.sretPtr, .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64]) :
    (□ ctx ∗ (ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
      ptsToUninit (c.ab 0 + 16#64) 1008 ∗
      ptsTo (c.ab 0 + 1040#64) .full (leBytes64 (BitVec.ofNat 64 pCap)) ∗
      ptsTo (c.ab 0 + 0x418#64) .full (leBytes64 pBuf) ∗
      ptsTo (c.ab 0 + 0x420#64) .full (leBytes64 (BitVec.ofNat 64 prev.length)) ∗
      RustVecU8SliceOwn m.Block pBuf .full prev ∗
      ptsToUninit (pBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗
      m.Block pBuf (24 * pCap) ∗
      OptSessionStructureOwn m.Block (c.ab 0 + BitVec.ofNat 64 (1040 + 24)) .full curr ∗
      ptsToUninit (c.ab 0 + 1408#64) 368 ∗
      c.cur bs2 ∗
      RustVecU8Own m.Block (c.ab 0 + 1784#64) .full valBs ∗
      ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗
      R.Heap (paCur - R.bytesP .lengthDelimited bs1) (saCur - R.bytesS .lengthDelimited bs1))) ⊢
    c.wp 24 [.i64 (BitVec.ofNat 64 prev.length), .i64 24#64, .i64 c.sretPtr,
          .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord] := by
  have hb := sessDeserSubStack_bounds m
  have ⟨h1040_nz, h1040_al, h1040_16, _, _⟩ := p055_ab0_1040_props c.hab
  have hpc_fc : pCap ≤ FILE_CAP := heq_len ▸ hprev_cap
  obtain ⟨hgt_n, hn63, hn24, _⟩ := grow24_file_cap_bounds hpc_fc
  let pa1 := paCur - R.bytesP .lengthDelimited bs1
  let sa1 := saCur - R.bytesS .lengthDelimited bs1
  dsimp only [P055Ctx.wp]
  iStart as [#hctx [ha0 [ha16 [hpCap [hpBuf [hpLen [hslP [hpU [hpBlk [hcurr [ha1408 [hcur [hval [hsret [hslice hheap]]]]]]]]]]]]]]]
  iDestruct (vecU8Slice_to_raw m.Block .full prev pBuf (by rw [heq_len]; exact hpBnd))
    with [hslP] as ⟨%rawPrev, %hraw_len, hrawPrev, hrawBack⟩
  iDestruct (Entails.rfl) with [ha0 ha16 hpLen hcurr ha1408 hcur hval hsret hslice hrawBack] as hfr2
  wp_steps
  v2_call_c (sessDeserSubStack m) 3 g1 g0
    (uGrow24ReallocSpec R.Heap m.Block m.reallocStackNeed (R.grow24P pCap) (R.grow24S pCap)
      (c.ab 0 + 1040#64) pBuf pCap rawPrev pa1 sa1)
    (R.grow_24_realloc_ok (c.ab 0 + 1040#64) pBuf pCap rawPrev pa1 sa1)
    stack (dsimp only [uGrow24ReallocSpec]; exact hb.2.2.2.2.2.2.2.2.2.2.2.1)
  dsimp only [uGrow24ReallocSpec, ptsToU64]
  iSplitL [hpCap hpBuf hrawPrev hpU hpBlk hheap]
  · iSplit; · exact ⟨rfl, h1040_nz, h1040_al, h1040_16, hc_pos, hpc_fc, hpNe, by omega,
      by rw [← heq_len]; dsimp [pa1]; omega, by rw [← heq_len]; dsimp [sa1]; omega⟩
    rw [show (c.ab 0 + 1040#64) + 8#64 = c.ab 0 + 0x418#64 by bv_omega,
        show 24 * pCap - rawPrev.length = 24 * (pCap - prev.length) by omega,
        show rawPrev.length = 24 * prev.length from hraw_len]
    iFrame
  iIntros ⟨%newBuf, %hnbPure, hpCap, hpBuf, hrawNew, hpU, hpBlk, hheap⟩
  obtain ⟨hnewNe, hnewAl16, _, hnewBnd⟩ := hnbPure
  wp_jump
  iDestruct hfr2 as [ha0 ha16 hpLen hcurr ha1408 hcur hval hsret hslice hrawBack]
  rw [show c.ab 0 + BitVec.ofNat 64 (1040 + 8) = c.ab 0 + 0x418#64 by bv_omega,
      show c.ab 0 + BitVec.ofNat 64 (1040 + 24) = (c.ab 0 + 1040#64) + 0x18#64 by bv_omega]
  iDestruct (vecU8Slice_of_raw m.Block .full prev newBuf rawPrev (by rw [heq_len]; omega))
    with [hrawNew hrawBack] as hslNew
  rw [hraw_len, show 24 * rawVecGrowOne24Cap pCap - 24 * prev.length =
      24 * (rawVecGrowOne24Cap pCap - prev.length) by omega]
  iApply (p055_tag2_b25_ok c prev curr valBs bs2 (rawVecGrowOne24Cap pCap) newBuf
    (pa1 - R.grow24P pCap) (sa1 - R.grow24S pCap) (by omega) hn63 hn24 hnewNe (by omega) hnewBnd
    (hk_b27 valBs bs2 (pa1 - R.grow24P pCap) (sa1 - R.grow24S pCap) hmrf_s hbs2_le hbs2_drop
      (by simp only [pa1, RecordDeserEnv.recordFieldP]; rw [heq_len]; omega)
      (by simp only [sa1, RecordDeserEnv.recordFieldS]; rw [heq_len]; omega))); iFrame

private theorem p055_tag2_b21_ok (wt : WireType)
    (bs1 : List (BitVec 8)) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (paCur saCur : Nat)
    (hprev_cap : prev.length ≤ FILE_CAP) (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP)
    (hbnd : c.slicePtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hbs1_le : bs1.length ≤ c.bs.length) (hbs1_drop : bs1 = c.bs.drop (c.bs.length - bs1.length))
    (hpa_in : R.recordFieldP (prev, curr) 2 wt bs1 ≤ paCur)
    (hsa_in : R.recordFieldS (prev, curr) 2 wt bs1 ≤ saCur)
    (herr_none : mergeRecordField (prev, curr) 2 wt bs1 = none → sessDec c.bs = none)
    (herr_pa : mergeRecordField (prev, curr) 2 wt bs1 = none → R.floorP ≤ paCur - R.recordFieldP (prev, curr) 2 wt bs1)
    (herr_sa : mergeRecordField (prev, curr) 2 wt bs1 = none → R.floorS ≤ saCur - R.recordFieldS (prev, curr) 2 wt bs1)
    (hk_b27 : ∀ (valBs bs2 : List (BitVec 8)) (paNext saNext : Nat),
      mergeRecordField (prev, curr) 2 wt bs1 = some ((prev ++ [valBs], curr), bs2) →
      bs2.length ≤ c.bs.length → bs2 = c.bs.drop (c.bs.length - bs2.length) →
      paCur - R.recordFieldP (prev, curr) 2 wt bs1 ≤ paNext →
      saCur - R.recordFieldS (prev, curr) 2 wt bs1 ≤ saNext →
      c.loopState (prev ++ [valBs]) curr bs2 paNext saNext ⊢
      c.wp 27 [.i64 c.sretPtr, .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64]) :
    c.loopState prev curr bs1 paCur saCur ⊢
    c.wp 21 [.i64 (BitVec.ofNat 64 wt.toNat), .i64 1#64, .i64 24#64, .i64 c.sretPtr,
          .i64 8#64, .i64 vecNoneNicheWord] := by
  have hb := sessDeserSubStack_bounds m
  have ⟨h1040_nz, h1040_al, h1040_16, _h1040_24, _h1040_368⟩ := p055_ab0_1040_props c.hab
  have hb1408_48 : (c.ab 0 + 1408#64).toNat + 48 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  have hb1784_24 : (c.ab 0 + 1784#64).toNat + 24 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  dsimp only [P055Ctx.wp, P055Ctx.loopState]
  iStart as [#hctx [ha0 [ha16 [hrec [ha1408 [hcur [ha1784 [hsret [hslice hheap]]]]]]]]]
  wp_steps
  wp_branch hne_ld
  · -- `wt ≠ .lengthDelimited` -> `b90` -> `b94`
    have hwt_ne : wt ≠ .lengthDelimited := fun h => by
      subst h; simp [WireType.toNat, AtomSep.conditionHolds_NE_subPState] at hne_ld
    have hmrf_n : mergeRecordField (prev, curr) 2 wt bs1 = none := by simp [mergeRecordField, mergeBytes, hwt_ne]
    have hres_n := herr_none hmrf_n; have hpa_n := herr_pa hmrf_n; have hsa_n := herr_sa hmrf_n
    simp only [RecordDeserEnv.recordFieldP, RecordDeserEnv.recordFieldS] at hpa_in hsa_in hpa_n hsa_n
    obtain ⟨hb72p, hb72s⟩ := R.bytes_ge_err72 wt bs1
    iDestruct (R.exit_err_from_heap (paCur := paCur) (saCur := saCur)
      (by clear *- hsumP hb72p hpa_in hpa_n; omega) (by clear *- hsumS hb72s hsa_in hsa_n; omega))
      with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩
    obtain ⟨hpaE, hsaE⟩ := hpaE
    iMod (forget_cursor _ _ _ _) with [hcur] as [ha1776 ha1024]
    iDestruct (p055_u368_split_8_1_1_38_320 (c.ab 0)) with [ha1408] as [h1408 [h1416 [h1417 [h1418 h1456]]]]
    iMaterialize h1418 as ⟨%t38, %ht38, h1418⟩
    iDestruct (Entails.rfl) with [ha0 ha16 ha1024 hrec h1456 ha1776 ha1784 hsret hslice] as hfr
    wp_steps
    let kw : BitVec 64 := 4#64 &&& 281474976710655#64 ||| 9223372036854775808#64 ||| 2#64
    let bWt : BitVec 8 := BitVec.truncate 8 (BitVec.ofNat 64 wt.toNat)
    let bExp : BitVec 8 := BitVec.truncate 8 2#32
    let tail40 : List (BitVec 8) := [bWt, bExp] ++ t38
    have ht40 : tail40.length = 40 := by dsimp only [tail40]; simp [ht38]
    have hlen48 : (leBytes64 kw ++ tail40).length = 48 := by simp [ht40]
    have hno : ProstKindNonOwning (leBytes64 kw ++ tail40) :=
      prostKindNonOwning_of_word tail40 ht40 (k := 6) (by decide) (by decide)
    iDestruct (p055_join_wt_tail38 (c.ab 0) kw bWt bExp ht38) with [h1408 h1416 h1417 h1418] as h48
    v2_call_c (sessDeserSubStack m) 4 g1 g1
      (prostDecodeErrorFromCallSpec m.Heap m.Block (c.ab 0 + 1408#64) .full (leBytes64 kw ++ tail40) paE saE (32 + m.mallocStackNeed))
      (R.hext_m.prost_err_from_ok (c.ab 0 + 1408#64) .full (leBytes64 kw ++ tail40) paE saE)
      stack (dsimp only [prostDecodeErrorFromCallSpec]; exact hb.2.2.2.2.2.2.2.2.1)
    dsimp only [prostDecodeErrorFromCallSpec]
    iSplitL [h48 hheap]
    · iSplit; · exact ⟨rfl, hb1408_48, hlen48, by omega, by omega⟩
      iFrame
    iIntros %errBox [h48 [herr hheap]]
    wp_jump
    iDestruct hfr as [ha0 ha16 ha1024 hrec h1456 ha1776 ha1784 hsret hslice]
    iDestruct (prostDecodeErrLe_of_inner0 m.Block 3 errBox (leBytes64 kw ++ tail40) hno) with [herr] as herr
    iMod (forget_ptsTo hlen48) with [h48] as u48
    iDestruct (show (ptsToUninit (c.ab 0 + 1408#64) 48 ∗ ptsToUninit (c.ab 0 + 1456#64) 320) ⊢
        ptsToUninit (c.ab 0 + 1408#64) 368 by exact Entails.of_eq (by close_uninit_split)) with [u48 h1456] as ha1408
    iApply (p055_b94_ok c errBox prev curr (paE - mallocPhysCost 72) (saE - mallocSlotsCost 72) hres_n (by omega) (by omega)); dsimp only [P055Ctx.errBase]; iFrame
  · -- `wt = .lengthDelimited` -> `b22` (`bytes::merge`)
    have hwt_eq : wt = .lengthDelimited := by
      cases wt <;> first | rfl | (exfalso; simp [WireType.toNat, AtomSep.conditionHolds_NE_subPState] at hne_ld)
    subst hwt_eq
    simp only [RecordDeserEnv.recordFieldP, RecordDeserEnv.recordFieldS] at hpa_in hsa_in
    iDestruct (show ptsToUninit (c.ab 0 + 1784#64) 24 ⊢
        ptsToUninit (c.ab 0 + 1784#64) 16 ∗ ptsToUninit (c.ab 0 + 1800#64) 8 by
      exact Entails.of_eq (by symm; close_uninit_split)) with [ha1784] as [h1784_16 h1800]
    iDestruct (Entails.rfl) with [ha0 ha16 hrec ha1408 hsret] as hfr1
    wp_steps
    rw [show BitVec.ofNat 64 (1808 + 18446744073709551592) = 1784#64 from rfl]
    wp_steps
    rw [show BitVec.ofNat 64 (1808 + 18446744073709551608) = 1800#64 from rfl]
    wp_steps
    iApply (ipm_grab (P := ptsTo (c.ab 0 + 1784#64) .full (leBytes64 0#64) ∗
        ptsTo (c.ab 0 + BitVec.ofNat 64 (1784 + 8)) .full (leBytes64 1#64) ∗
        ptsTo (c.ab 0 + 1800#64) .full (leBytes64 0#64)))
    iFrame; iIntros [hv0 [hv8 hv16]]
    iDestruct (show (ptsTo (c.ab 0 + 1784#64) .full (leBytes64 0#64) ∗
        ptsTo (c.ab 0 + BitVec.ofNat 64 (1784 + 8)) .full (leBytes64 1#64) ∗
        ptsTo (c.ab 0 + 1800#64) .full (leBytes64 0#64)) ⊢ RustVecU8Own m.Block (c.ab 0 + 1784#64) .full [] by
      have hp := pack_rustVecU8Src (block := m.Block) (ptr := c.ab 0 + 1784#64) (bufPtr := 1#64)
        (dq := .full) (cap := 0) (bs := []) ⟨hb1784_24, by simp, by decide, by decide, by decide⟩
      simp only [↓reduceIte, sepConj_emp, ptsToU64,
        show c.ab 0 + 1784#64 + 8#64 = c.ab 0 + BitVec.ofNat 64 (1784 + 8) by bv_omega,
        show c.ab 0 + 1784#64 + 16#64 = c.ab 0 + 1800#64 by bv_omega] at hp
      iStart as [a [b d]]; iApply (hp); iFrame) with [hv0 hv8 hv16] as hvec0
    have hb_bm : (uSubBytesMergeSpec R.Heap m.Block R.ErrHeap m.mallocStackNeed m.reallocStackNeed m.freeStackNeed
        R.errPushP R.errPushS R.bytesP R.bytesS .lengthDelimited
        (c.ab 0 + 1784#64) (c.ab 0 + 1776#64) (c.ab 0 + 1024#64) c.slicePtr c.dqSlice [] c.bs bs1 paCur saCur).stackNeed ≤
        sessDeserSubStack m := by
      dsimp only [uSubBytesMergeSpec]
      have h := hb.2.2.2.2.1
      dsimp [CodecsProstSpecs.prostBytesMergeSubStack, AutoArm64W1S7Defs.uAllocStack] at h ⊢
      exact h
    v2_call_c (sessDeserSubStack m) 9 g3 g1
      (uSubBytesMergeSpec R.Heap m.Block R.ErrHeap m.mallocStackNeed m.reallocStackNeed m.freeStackNeed
        R.errPushP R.errPushS R.bytesP R.bytesS .lengthDelimited
        (c.ab 0 + 1784#64) (c.ab 0 + 1776#64) (c.ab 0 + 1024#64) c.slicePtr c.dqSlice [] c.bs bs1 paCur saCur)
      (R.sub_bytes_merge_ok .lengthDelimited (c.ab 0 + 1784#64) (c.ab 0 + 1776#64) (c.ab 0 + 1024#64)
        c.slicePtr c.dqSlice [] c.bs bs1 paCur saCur)
      stack (exact hb_bm)
    dsimp only [uSubBytesMergeSpec]
    iSplitL [hvec0 hcur hslice hheap]
    · iSplit; · exact ⟨rfl, rfl, rfl, hbs1_le, hbs1_drop, hbs_cap, hbnd, by omega, by omega⟩
      iFrame
    iIntros %r_bm hbmPost
    iDestruct hfr1 as [ha0 ha16 hrec ha1408 hsret]
    cases hm_b : mergeBytes .lengthDelimited bs1 with
    | none =>
      dsimp only
      have hmrf_n : mergeRecordField (prev, curr) 2 .lengthDelimited bs1 = none := by simp [mergeRecordField, hm_b]
      have hres_n := herr_none hmrf_n; have hpa_n := herr_pa hmrf_n; have hsa_n := herr_sa hmrf_n
      simp only [RecordDeserEnv.recordFieldP, RecordDeserEnv.recordFieldS] at hpa_n hsa_n
      iDestruct hbmPost as [hvecE [hbp [hslU [hslice [herr hheap]]]]]
      iDestruct (prostDecodeErrLe_of_err0 m.Block 3 r_bm) with [herr] as herr
      iDestruct (prostDecodeErrLe_peek_nz m.Block 3 r_bm) with [herr] as [%herr_nz herr]
      wp_branch hnz; swap; · exfalso; exact herr_nz (bne_eq_false_iff_eq.mp hnz)
      iDestruct (R.exit_err_from_tier (t := 0)
        (errPIn := paCur - R.bytesP .lengthDelimited bs1 + R.errPushP)
        (errSIn := saCur - R.bytesS .lengthDelimited bs1 + R.errPushS)
        (by decide) (by clear *- hpa_in hpa_n; omega) (by clear *- hsa_in hsa_n; omega))
        with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩
      obtain ⟨hpaE, hsaE⟩ := hpaE
      dsimp only [RustVecU8Own, ptsToU64]
      iDestruct hvecE as ⟨%vCap, %vBuf, %hvPure, hvCap, hvBuf, hvLen, hvRest⟩
      obtain ⟨_, _hvLe, hv63, hvNe, _hvBnd⟩ := hvPure
      have hdone94 : (□ ctx ∗ (ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
          ptsToUninit (c.ab 0 + 16#64) 1008 ∗ ptsToUninit (c.ab 0 + 1024#64) 16 ∗
          SessionRecordRawOwn m.Block (c.ab 0 + 1040#64) .full prev curr ∗
          ptsToUninit (c.ab 0 + 1408#64) 368 ∗
          ptsTo (c.ab 0 + 1776#64) .full (leBytes64 (c.ab 0 + 1024#64)) ∗
          ptsTo (c.ab 0 + 1784#64) .full (leBytes64 (BitVec.ofNat 64 vCap)) ∗
          ptsTo ((c.ab 0 + 1784#64) + 8#64) .full (leBytes64 vBuf) ∗
          ptsTo ((c.ab 0 + 1784#64) + 16#64) .full (leBytes64 0#64) ∗
          ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗
          ProstDecodeErrLeOwn m.Block 3 r_bm ∗ m.Heap paE saE)) ⊢
          c.wp 94 [.i64 r_bm, .i64 c.sretPtr] := by
        dsimp only [P055Ctx.wp]
        iStart as [#hctx [ha0 [ha16 [ha1024 [hrec [ha1408 [ha1776 [hvCap [hvBuf [hvLen [hsret [hslice [herr hheap]]]]]]]]]]]]]
        iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [hvCap] as u0
        iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [hvBuf] as u8
        iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [hvLen] as u16
        iDestruct (show (ptsToUninit (c.ab 0 + 1784#64) 8 ∗ ptsToUninit ((c.ab 0 + 1784#64) + 8#64) 8 ∗
            ptsToUninit ((c.ab 0 + 1784#64) + 16#64) 8) ⊢ ptsToUninit (c.ab 0 + 1784#64) 24 by
          exact Entails.of_eq (by close_uninit_split)) with [u0 u8 u16] as ha1784
        iApply (p055_b94_ok c r_bm prev curr paE saE hres_n hpaE hsaE); dsimp only [P055Ctx.errBase]; iFrame
      wp_steps
      rw [show BitVec.ofNat 64 (1808 + 18446744073709551592) = 1784#64 from rfl]
      wp_steps
      wp_branch hv0
      · have hvc0 : vCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hv0
        subst hvc0; simp only [↓reduceIte]; iClear hvRest
        rw [show c.ab 0 + BitVec.ofNat 64 (1784 + 8) = (c.ab 0 + 1784#64) + 8#64 by bv_omega,
            show c.ab 0 + BitVec.ofNat 64 (1784 + 16) = (c.ab 0 + 1784#64) + 16#64 by bv_omega]
        iApply (hdone94); iFrame
      · have hvc_ne : vCap ≠ 0 := fun h0 => by subst h0; simp at hv0
        simp only [hvc_ne, ↓reduceIte]
        iDestruct hvRest as [hvBs [hvU hvBlk]]
        iMod (forget_ptsTo rfl) with [hvBs] as hvBsU
        iDestruct (show (ptsToUninit vBuf 0 ∗ ptsToUninit (vBuf + 0#64) (vCap - 0)) ⊢ ptsToUninit vBuf vCap by
          simp [AtomSep.ptsToUninit_zero, emp_sepConj]; exact Entails.rfl) with [hvBsU hvU] as hvCapU
        iDestruct (Entails.rfl) with [ha0 ha16 hslU hrec ha1408 hbp hvCap hvLen hsret hslice herr] as hfr2
        wp_steps
        rw [show BitVec.ofNat 64 (1808 + 18446744073709551600) = 1792#64 from rfl,
            show c.ab 0 + BitVec.ofNat 64 (1784 + 8) = c.ab 0 + 1792#64 by bv_omega]
        wp_steps
        v2_call_c (sessDeserSubStack m) 1 g3 g0 (freeBlockNoRefundSpec m.Heap m.Block vBuf vCap paE saE m.freeStackNeed)
          (dealloc_no_refund_in_runtime_ctx m vBuf vCap paE saE c.hpl c.hrt c.hm)
          stack (dsimp only [freeBlockNoRefundSpec]; exact hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
        dsimp only [freeBlockNoRefundSpec]
        iSplitL [hvCapU hvBlk hheap]
        · iSplit; · exact ⟨rfl, hvNe⟩
          iFrame
        iIntros hheap
        wp_steps; wp_jump
        iDestruct hfr2 as [ha0 ha16 hslU hrec ha1408 hbp hvCap hvLen hsret hslice herr]
        rw [show c.ab 0 + 1792#64 = (c.ab 0 + 1784#64) + 8#64 by bv_omega,
            show c.ab 0 + BitVec.ofNat 64 (1784 + 16) = (c.ab 0 + 1784#64) + 16#64 by bv_omega]
        iApply (hdone94); iFrame
    | some p =>
      rcases p with ⟨valBs, bs2⟩; dsimp only
      have hmrf_s : mergeRecordField (prev, curr) 2 .lengthDelimited bs1 = some ((prev ++ [valBs], curr), bs2) := by
        simp [mergeRecordField, hm_b]
      iDestruct hbmPost as [%hbmPure [hval [hcur [hslice hheap]]]]
      obtain ⟨hr0, hbs2_le, hbs2_drop⟩ := hbmPure; subst r_bm
      let pa1 := paCur - R.bytesP .lengthDelimited bs1
      let sa1 := saCur - R.bytesS .lengthDelimited bs1
      wp_branch hne0; · exfalso; simp at hne0
      dsimp only [SessionRecordRawOwn, RustVecVecU8Own, ptsToU64]
      iDestruct hrec as [%_h368 [⟨%pCap, %pBuf, %hpPure, hpCap, hpBuf, hpLen, hpRest⟩ hcurr]]
      obtain ⟨_, hpLe, hp63, hp24c, hpNe, hpAl, hpBnd⟩ := hpPure
      rw [show (c.ab 0 + 1040#64) + 8#64 = c.ab 0 + 0x418#64 by bv_omega,
          show (c.ab 0 + 1040#64) + 16#64 = c.ab 0 + 0x420#64 by bv_omega]
      wp_steps
      wp_branch hcap_ne
      · have hpc_ne : pCap ≠ 0 := by
          have : prev.length ≠ pCap := fun h => by
            subst h; simp [AtomSep.conditionHolds_NE_subPState] at hcap_ne
          omega
        have hlt_p : prev.length < pCap := by
          have : prev.length ≠ pCap := fun h => by
            subst h; simp [AtomSep.conditionHolds_NE_subPState] at hcap_ne
          omega
        simp only [hpc_ne, ↓reduceIte]
        iDestruct hpRest as [hslP [hpU hpBlk]]
        rw [show c.ab 0 + BitVec.ofNat 64 (1040 + 24) = (c.ab 0 + 1040#64) + 0x18#64 by bv_omega]
        iApply (p055_tag2_b25_ok c prev curr valBs bs2 pCap pBuf pa1 sa1 hlt_p hp63 hp24c hpNe hpAl hpBnd
          (hk_b27 valBs bs2 pa1 sa1 hmrf_s hbs2_le hbs2_drop
            (by simp only [pa1, RecordDeserEnv.recordFieldP]; omega)
            (by simp only [sa1, RecordDeserEnv.recordFieldS]; omega))); iFrame
      · simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at hcap_ne
        have heq_len : prev.length = pCap := by
          have ht := congrArg BitVec.toNat hcap_ne
          rwa [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at ht
        by_cases hc0 : pCap = 0
        · subst hc0; simp only [↓reduceIte]; iClear hpRest
          have hprev_nil : prev = [] := List.eq_nil_of_length_eq_zero heq_len; subst hprev_nil
          simp only [List.length_nil] at hpa_in hsa_in
          iDestruct (Entails.rfl) with [ha0 ha16 hpLen hcurr ha1408 hcur hval hsret hslice] as hfr2
          wp_steps
          v2_call_c (sessDeserSubStack m) 3 g1 g0
            (uGrow24FreshSpec R.Heap m.Block m.mallocStackNeed (R.grow24P 0) (R.grow24S 0) (c.ab 0 + 1040#64) pBuf pa1 sa1)
            (R.grow_24_fresh_ok (c.ab 0 + 1040#64) pBuf pa1 sa1)
            stack (dsimp only [uGrow24FreshSpec]; exact hb.2.2.2.2.2.2.2.2.2.2.1)
          dsimp only [uGrow24FreshSpec, ptsToU64]
          iSplitL [hpCap hpBuf hheap]
          · iSplit; · exact ⟨rfl, h1040_nz, h1040_al, h1040_16, by dsimp [pa1]; omega, by dsimp [sa1]; omega⟩
            rw [show (c.ab 0 + 1040#64) + 8#64 = c.ab 0 + 0x418#64 by bv_omega]; iFrame
          iIntros ⟨%newBuf, %hnbPure, hpCap, hpBuf, hpU, hpBlk, hheap⟩
          obtain ⟨hnewNe, hnewAl16, _, hnewBnd⟩ := hnbPure
          wp_jump
          iDestruct hfr2 as [ha0 ha16 hpLen hcurr ha1408 hcur hval hsret hslice]
          rw [show c.ab 0 + BitVec.ofNat 64 (1040 + 8) = c.ab 0 + 0x418#64 by bv_omega,
              show c.ab 0 + BitVec.ofNat 64 (1040 + 24) = (c.ab 0 + 1040#64) + 0x18#64 by bv_omega]
          iApply (p055_tag2_b25_ok c [] curr valBs bs2 4 newBuf (pa1 - R.grow24P 0) (sa1 - R.grow24S 0)
            (by decide) (by decide) (by decide) hnewNe (by omega) hnewBnd
            (hk_b27 valBs bs2 (pa1 - R.grow24P 0) (sa1 - R.grow24S 0) hmrf_s hbs2_le hbs2_drop
              (by simp only [pa1, RecordDeserEnv.recordFieldP, List.length_nil]; omega)
              (by simp only [sa1, RecordDeserEnv.recordFieldS, List.length_nil]; omega)))
          dsimp only [RustVecU8SliceOwn]; simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
          iSplitL []; · iExact #hctx
          iFrame
        · have hc_pos : 0 < pCap := by omega
          simp only [hc0, ↓reduceIte]
          iDestruct hpRest as [hslP [hpU hpBlk]]
          iApply (p055_tag2_realloc_b24 c bs1 bs2 valBs prev curr pCap pBuf paCur saCur
            heq_len hc_pos hprev_cap hpNe hpAl hpBnd (by omega) (by omega) hmrf_s hbs2_le hbs2_drop hk_b27); iFrame

/-! ## 4. Inner `SessionStructure` Submessage Loop (`b36..b53`, `b63..b65`, `b96`) -/

private theorem p055_inner_key_b45_ok
    (prev : List (List (BitVec 8))) (targetRem fuel : Nat)
    (sd : ProtoSessionData) (cur cur1 : List (BitVec 8)) (key : BitVec 64) (paCur saCur : Nat)
    (hbs_fc : c.bs.length ≤ FILE_CAP) (hbnd : c.slicePtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hnle_tr : ¬ cur.length ≤ targetRem) (hlt_f : cur.length < fuel + 1)
    (hcur_le : cur.length ≤ c.bs.length) (_hcur_drop : cur = c.bs.drop (c.bs.length - cur.length))
    (hss_fc : ssMaxVecLen sd + cur.length ≤ FILE_CAP)
    (hdv : decodeVarint cur = some (key, cur1))
    (hcur1_lt : cur1.length < cur.length) (hcur1_le : cur1.length ≤ c.bs.length)
    (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hpa_in : genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem (fuel + 1) sd cur + R.errPushP ≤ paCur)
    (hsa_in : genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem (fuel + 1) sd cur + R.errPushS ≤ saCur)
    (herr_n : decodeSubmessageLoop (mergeSessionStructureField 99) targetRem (fuel + 1) sd cur = none → sessDec c.bs = none)
    (herr_pa : decodeSubmessageLoop (mergeSessionStructureField 99) targetRem (fuel + 1) sd cur = none →
      R.floorP ≤ paCur - (genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem (fuel + 1) sd cur + R.errPushP))
    (herr_sa : decodeSubmessageLoop (mergeSessionStructureField 99) targetRem (fuel + 1) sd cur = none →
      R.floorS ≤ saCur - (genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem (fuel + 1) sd cur + R.errPushS))
    (hk_b27 : ∀ (sd' : ProtoSessionData) (cur' : List (BitVec 8)) (paNext saNext : Nat),
      decodeSubmessageLoop (mergeSessionStructureField 99) targetRem (fuel + 1) sd cur = some (sd', cur') →
      cur'.length ≤ c.bs.length → cur' = c.bs.drop (c.bs.length - cur'.length) →
      ssMaxVecLen sd' + cur'.length ≤ ssMaxVecLen sd + cur.length →
      paCur - genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem (fuel + 1) sd cur ≤ paNext →
      saCur - genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem (fuel + 1) sd cur ≤ saNext →
      c.loopState prev (some sd') cur' paNext saNext ⊢
      c.wp 27 [.i64 c.sretPtr, .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64])
    (ih : ∀ (sd' : ProtoSessionData) (cur2 : List (BitVec 8)) (paN saN : Nat),
      cur2.length < fuel → cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
      ssMaxVecLen sd' + cur2.length ≤ FILE_CAP →
      genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem fuel sd' cur2 + R.errPushP ≤ paN →
      genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem fuel sd' cur2 + R.errPushS ≤ saN →
      (decodeSubmessageLoop (mergeSessionStructureField 99) targetRem fuel sd' cur2 = none → sessDec c.bs = none) →
      (decodeSubmessageLoop (mergeSessionStructureField 99) targetRem fuel sd' cur2 = none →
        R.floorP ≤ paN - (genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem fuel sd' cur2 + R.errPushP)) →
      (decodeSubmessageLoop (mergeSessionStructureField 99) targetRem fuel sd' cur2 = none →
        R.floorS ≤ saN - (genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem fuel sd' cur2 + R.errPushS)) →
      (∀ (sd'' : ProtoSessionData) (cur'' : List (BitVec 8)) (paNext saNext : Nat),
        decodeSubmessageLoop (mergeSessionStructureField 99) targetRem fuel sd' cur2 = some (sd'', cur'') →
        cur''.length ≤ c.bs.length → cur'' = c.bs.drop (c.bs.length - cur''.length) →
        ssMaxVecLen sd'' + cur''.length ≤ ssMaxVecLen sd' + cur2.length →
        paN - genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem fuel sd' cur2 ≤ paNext →
        saN - genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem fuel sd' cur2 ≤ saNext →
        c.loopState prev (some sd'') cur'' paNext saNext ⊢
        c.wp 27 [.i64 c.sretPtr, .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64]) →
      c.loopState prev (some sd') cur2 paN saN ⊢
      c.wp 36 [.i64 (BitVec.ofNat 64 targetRem), .i64 c.sretPtr, .i64 1#64, .i64 8#64,
            .i64 vecNoneNicheWord, .i64 24#64]) :
    c.loopState prev (some sd) cur1 paCur saCur ⊢
    c.wp 45 [.i64 key, .i64 (BitVec.ofNat 64 targetRem), .i64 c.sretPtr,
          .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64] := by
  have hb := sessDeserSubStack_bounds m
  have hbs_cap : c.bs.length ≤ PROTO_LEN_CAP := by unfold FILE_CAP at hbs_fc; unfold PROTO_LEN_CAP; omega
  have hbs64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  dsimp only [P055Ctx.wp, P055Ctx.loopState]
  iStart as [#hctx [ha0 [ha16 [hrec [ha1408 [hcur [ha1784 [hsret [hslice hheap]]]]]]]]]
  wp_steps
  wp_branch hhi
  · have hdk_n : decodeKey cur = none := decodeKey_none_of_hi32 hdv (by simpa using hhi)
    have hloop_n : decodeSubmessageLoop (mergeSessionStructureField 99) targetRem (fuel + 1) sd cur = none := by
      simp [decodeSubmessageLoop, hnle_tr, hdk_n]
    have hcostP : genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem (fuel + 1) sd cur = R.errP := by
      simp [genLoopCost, hnle_tr, hdk_n]
    have hcostS : genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem (fuel + 1) sd cur = R.errS := by
      simp [genLoopCost, hnle_tr, hdk_n]
    have hres_n := herr_n hloop_n; have hpa_n := herr_pa hloop_n; have hsa_n := herr_sa hloop_n
    rw [hcostP] at hpa_in hpa_n; rw [hcostS] at hsa_in hsa_n
    iDestruct (R.exit_err_from_heap (paCur := paCur) (saCur := saCur) (by omega) (by omega))
      with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩
    obtain ⟨hpaE, hsaE⟩ := hpaE
    iMod (forget_cursor _ _ _ _) with [hcur] as [ha1776 ha1024]
    iDestruct (p055_u368_split_8_8_32_320 (c.ab 0)) with [ha1408] as [h1408 [h1416 [h1424 h1456]]]
    iMaterialize h1424 as ⟨%t32, %ht32, h1424⟩
    wp_steps; wp_jump
    iDestruct (p055_join_word_tail (key)) with [h1416 h1424] as h40
    iApply (p055_b66_ok c _ (leBytes64 key ++ t32) prev (some sd) paE saE (by simp [ht32])
      (prostKindNonOwning_of_word (leBytes64 key ++ t32) (by simp [ht32]) (k := 4) (by decide) (by decide))
      hres_n hpaE hsaE); dsimp only [P055Ctx.errBase]; iFrame
  · wp_steps
    wp_branch hcs
    · have hge6 : 6#64 ≤ key &&& 0x7#64 := by simpa [AtomSep.conditionHolds_CS_subPState] using hcs
      have hdk_n : decodeKey cur = none := decodeKey_none_of_wt_ge6 hdv (by simpa using hhi) hge6
      have hloop_n : decodeSubmessageLoop (mergeSessionStructureField 99) targetRem (fuel + 1) sd cur = none := by
        simp [decodeSubmessageLoop, hnle_tr, hdk_n]
      have hcostP : genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem (fuel + 1) sd cur = R.errP := by
        simp [genLoopCost, hnle_tr, hdk_n]
      have hcostS : genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem (fuel + 1) sd cur = R.errS := by
        simp [genLoopCost, hnle_tr, hdk_n]
      have hres_n := herr_n hloop_n; have hpa_n := herr_pa hloop_n; have hsa_n := herr_sa hloop_n
      rw [hcostP] at hpa_in hpa_n; rw [hcostS] at hsa_in hsa_n
      iDestruct (R.exit_err_from_heap (paCur := paCur) (saCur := saCur) (by omega) (by omega))
        with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩
      obtain ⟨hpaE, hsaE⟩ := hpaE
      iMod (forget_cursor _ _ _ _) with [hcur] as [ha1776 ha1024]
      iDestruct (p055_u368_split_8_8_32_320 (c.ab 0)) with [ha1408] as [h1408 [h1416 [h1424 h1456]]]
      iMaterialize h1424 as ⟨%t32, %ht32, h1424⟩
      wp_steps; wp_jump
      iDestruct (p055_join_word_tail ((key &&& 0x7#64))) with [h1416 h1424] as h40
      iApply (p055_b66_ok c _ (leBytes64 (key &&& 0x7#64) ++ t32) prev (some sd) paE saE (by simp [ht32])
        (prostKindNonOwning_of_word (leBytes64 (key &&& 0x7#64) ++ t32) (by simp [ht32]) (k := 3) (by decide) (by decide))
        hres_n hpaE hsaE); dsimp only [P055Ctx.errBase]; iFrame
    · have hlt6 : key &&& 0x7#64 < 6#64 := by simpa [AtomSep.conditionHolds_CS_subPState] using hcs
      wp_steps
      wp_branch ht0
      · have hdk_n : decodeKey cur = none := decodeKey_none_of_tag0 hdv (by simpa using hhi) hlt6 (by simpa using ht0)
        have hloop_n : decodeSubmessageLoop (mergeSessionStructureField 99) targetRem (fuel + 1) sd cur = none := by
          simp [decodeSubmessageLoop, hnle_tr, hdk_n]
        have hcostP : genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem (fuel + 1) sd cur = R.errP := by
          simp [genLoopCost, hnle_tr, hdk_n]
        have hcostS : genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem (fuel + 1) sd cur = R.errS := by
          simp [genLoopCost, hnle_tr, hdk_n]
        have hres_n := herr_n hloop_n; have hpa_n := herr_pa hloop_n; have hsa_n := herr_sa hloop_n
        rw [hcostP] at hpa_in hpa_n; rw [hcostS] at hsa_in hsa_n
        iDestruct (R.exit_err_from_heap (paCur := paCur) (saCur := saCur) (by omega) (by omega))
          with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩
        obtain ⟨hpaE, hsaE⟩ := hpaE
        iMod (forget_cursor _ _ _ _) with [hcur] as [ha1776 ha1024]
        iDestruct (p055_u368_split_8_40_320 (c.ab 0)) with [ha1408] as [h1408 [h1416 h1456]]
        iMaterialize h1416 as ⟨%t40, %ht40, h1416⟩
        wp_steps; wp_jump
        iApply (p055_b66_ok c _ t40 prev (some sd) paE saE ht40
          (prostKindNonOwning_of_word t40 ht40 (k := 5) (by decide) (by decide)) hres_n hpaE hsaE); dsimp only [P055Ctx.errBase]; iFrame
      · obtain ⟨wt, hwt_eq, htag_eq, htag_pos, htag_29, hdk⟩ :=
          decodeKey_some_of_valid hdv (by simpa using hhi) hlt6 (by simpa using ht0)
        set tag := key.toNat / 8
        have hloop_eq : decodeSubmessageLoop (mergeSessionStructureField 99) targetRem (fuel + 1) sd cur =
            match mergeSessionStructureField 99 sd tag wt cur1 with
            | none => none
            | some (sd', cur2) => decodeSubmessageLoop (mergeSessionStructureField 99) targetRem fuel sd' cur2 := by
          rw [decodeSubmessageLoop]; simp only [hnle_tr, ↓reduceIte, hdk]
          cases mergeSessionStructureField 99 sd tag wt cur1 <;> rfl
        have hcostP_eq : genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem (fuel + 1) sd cur =
            R.errP + R.ssP sd tag wt cur1 +
              match mergeSessionStructureField 99 sd tag wt cur1 with
              | none => 0
              | some (sd', cur2) => genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem fuel sd' cur2 := by
          rw [genLoopCost]; simp only [hnle_tr, ↓reduceIte, hdk]
          cases mergeSessionStructureField 99 sd tag wt cur1 <;> rfl
        have hcostS_eq : genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem (fuel + 1) sd cur =
            R.errS + R.ssS sd tag wt cur1 +
              match mergeSessionStructureField 99 sd tag wt cur1 with
              | none => 0
              | some (sd', cur2) => genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem fuel sd' cur2 := by
          rw [genLoopCost]; simp only [hnle_tr, ↓reduceIte, hdk]
          cases mergeSessionStructureField 99 sd tag wt cur1 <;> rfl
        rw [hcostP_eq] at hpa_in; rw [hcostS_eq] at hsa_in
        dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
        iDestruct hrec as [%h1040_368 [hprevVec hss]]
        rw [show (c.ab 0 + 1040#64) + 0x18#64 = c.ab 0 + 1064#64 by bv_omega]
        have hsplit_bs := ptsTo_split_at_drop (dataPtr := c.slicePtr) (dq := c.dqSlice) hbnd hcur1_le hcur1_drop
        iDestruct (Entails.of_eq hsplit_bs) with [hslice] as [hpreBs hcur1Bs]
        iDestruct (Entails.rfl) with [ha0 ha16 hprevVec ha1408 ha1784 hsret hpreBs] as hfr
        wp_steps
        v2_call_c (sessDeserSubStack m) 10 g5 g1
          (uSsMergeField99Spec R.Heap m.Block R.ErrHeap (512 + chainMergeSubStack 99 m) R.ssP R.ssS
            tag wt (c.ab 0 + 1064#64) (c.ab 0 + 1776#64) (c.ab 0 + 1024#64)
            (c.slicePtr + BitVec.ofNat 64 (c.bs.length - cur1.length)) c.dqSlice sd cur1 paCur saCur)
          (R.merge_field_ok tag wt (c.ab 0 + 1064#64) (c.ab 0 + 1776#64) (c.ab 0 + 1024#64)
            (c.slicePtr + BitVec.ofNat 64 (c.bs.length - cur1.length)) c.dqSlice sd cur1 paCur saCur)
          stack (dsimp only [uSsMergeField99Spec]; exact hb.2.2.1)
        dsimp only [uSsMergeField99Spec]
        iSplitL [hss hcur hcur1Bs hheap]
        · have hwt_tr : (key &&& 0x7#64).truncate 8 = BitVec.ofNat 8 wt.toNat := by
            rw [hwt_eq]; apply BitVec.eq_of_toNat_eq; cases wt <;> decide
          have htag_tr : (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)).truncate 32 = BitVec.ofNat 32 tag := by
            rw [htag_eq]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
          iSplit; · exact ⟨rfl, htag_tr, hwt_tr, rfl, by decide, htag_pos, htag_29, by omega, by omega, by omega, by omega⟩
          iFrame
        iIntros %r_mf hmfPost
        iDestruct hfr as [ha0 ha16 hprevVec ha1408 ha1784 hsret hpreBs]
        cases hmf : mergeSessionStructureField 99 sd tag wt cur1 with
        | none =>
          dsimp only
          iDestruct hmfPost as ⟨%sdErr, hssErr, hbp, hslU, hcur1Bs, herr, hheap⟩
          iDestruct (Entails.of_eq hsplit_bs.symm) with [hpreBs hcur1Bs] as hslice
          iDestruct (prostDecodeErrLe_peek_nz m.Block 3 r_mf) with [herr] as [%herr_nz herr]
          have hloop_n : decodeSubmessageLoop (mergeSessionStructureField 99) targetRem (fuel + 1) sd cur = none := by
            rw [hloop_eq, hmf]
          have hres_n := herr_n hloop_n; have hpa_n := herr_pa hloop_n; have hsa_n := herr_sa hloop_n
          rw [hmf, Nat.add_zero] at hpa_in hsa_in
          rw [hcostP_eq, hmf, Nat.add_zero] at hpa_n; rw [hcostS_eq, hmf, Nat.add_zero] at hsa_n
          wp_branch hz; · exfalso; exact herr_nz (beq_iff_eq.mp hz)
          wp_jump
          iDestruct (R.exit_err_from_tier (t := 2) (errPIn := paCur - R.ssP sd tag wt cur1)
            (errSIn := saCur - R.ssS sd tag wt cur1) (by decide) (by omega) (by omega))
            with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩
          obtain ⟨hpaE, hsaE⟩ := hpaE
          iDestruct (p055_pack_rec_some m.Block (c.ab 0) prev sdErr h1040_368) with [hprevVec hssErr] as hrec
          dsimp only [ptsToU64]
          iApply (p055_b67_ok c r_mf prev (some sdErr) paE saE hres_n hpaE hsaE); dsimp only [P055Ctx.errBase]; iFrame
        | some q =>
          rcases q with ⟨sd', cur2⟩; dsimp only
          iDestruct hmfPost as [%hr0 [hss' [hcur2 [hcur1Bs hheap]]]]
          subst hr0
          obtain ⟨⟨k2, hk2_le, hcur2_drop1⟩, hss2⟩ := mergeSessionStructureField_some_drop hmf
          have hcur2_le1 : cur2.length ≤ cur1.length := by rw [hcur2_drop1, List.length_drop]; omega
          have hcur2_le : cur2.length ≤ c.bs.length := by omega
          have hcur2_drop : cur2 = c.bs.drop (c.bs.length - cur2.length) := by
            have hcur2_d : cur2 = cur1.drop (cur1.length - cur2.length) := by
              have := congrArg List.length hcur2_drop1; simp only [List.length_drop] at this
              rwa [show cur1.length - cur2.length = k2 by omega]
            exact (drop_chain hcur1_le hcur1_drop hcur2_le1 hcur2_d).2
          iDestruct (Entails.of_eq hsplit_bs.symm) with [hpreBs hcur1Bs] as hslice
          rw [cursor_advance_eq c.slicePtr c.bs cur1 cur2 hcur1_le hcur2_le1 hbs64]
          wp_branch hz; swap; · exfalso; simp at hz
          iDestruct (p055_pack_rec_some m.Block (c.ab 0) prev sd' h1040_368) with [hprevVec hss'] as hrec
          iApply (ih sd' cur2 (paCur - R.ssP sd tag wt cur1) (saCur - R.ssS sd tag wt cur1)
            (by omega) hcur2_le hcur2_drop (by omega)
            (by rw [hmf] at hpa_in; dsimp only at hpa_in; omega)
            (by rw [hmf] at hsa_in; dsimp only at hsa_in; omega)
            (fun hn => herr_n (by rw [hloop_eq, hmf]; exact hn))
            (fun hn => by have := herr_pa (by rw [hloop_eq, hmf]; exact hn); rw [hcostP_eq, hmf] at this; dsimp only at this; omega)
            (fun hn => by have := herr_sa (by rw [hloop_eq, hmf]; exact hn); rw [hcostS_eq, hmf] at this; dsimp only at this; omega)
            (fun sd'' cur'' paM saM hs'' hle'' hdr'' hss'' hpaM hsaM =>
              hk_b27 sd'' cur'' paM saM (by rw [hloop_eq, hmf]; exact hs'') hle'' hdr'' (by omega)
                (by rw [hcostP_eq, hmf]; dsimp only; omega)
                (by rw [hcostS_eq, hmf]; dsimp only; omega)))
          dsimp only [P055Ctx.loopState]
          iFrame

private theorem p055_ss_loop_b41_ok
    (prev : List (List (BitVec 8))) (targetRem : Nat) (sd : ProtoSessionData)
    (cur : List (BitVec 8)) (paCur saCur : Nat)
    (hbs_fc : c.bs.length ≤ FILE_CAP) (hbnd : c.slicePtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hcur_ne : cur ≠ []) (hcur_le : cur.length ≤ c.bs.length)
    (hcur_drop : cur = c.bs.drop (c.bs.length - cur.length))
    (herrP_le : R.errP ≤ paCur) (herrS_le : R.errS ≤ saCur)
    (hcond : 11 ≤ cur.length ∨ (cur.getLast hcur_ne).getLsbD 7 = false)
    (herr_dv : decodeVarint cur = none →
      sessDec c.bs = none ∧ R.floorP ≤ paCur - (R.errP + R.errPushP) ∧ R.floorS ≤ saCur - (R.errS + R.errPushS))
    (hkey45 : ∀ (key : BitVec 64) (cur1 : List (BitVec 8)),
      decodeVarint cur = some (key, cur1) → cur1.length < cur.length →
      cur1.length ≤ c.bs.length → cur1 = c.bs.drop (c.bs.length - cur1.length) →
      c.loopState prev (some sd) cur1 paCur saCur ⊢
      c.wp 45 [.i64 key, .i64 (BitVec.ofNat 64 targetRem), .i64 c.sretPtr,
            .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64]) :
    (□ ctx ∗ (ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
      ptsToUninit (c.ab 0 + 16#64) 1008 ∗
      SessionRecordRawOwn m.Block (c.ab 0 + 1040#64) .full prev (some sd) ∗
      ptsToUninit (c.ab 0 + 1408#64) 368 ∗
      ptsTo (c.ab 0 + 1776#64) .full (leBytes64 (c.ab 0 + 1024#64)) ∗
      ptsTo (c.ab 0 + 1024#64) .full (leBytes64 (c.slicePtr + BitVec.ofNat 64 (c.bs.length - cur.length))) ∗
      ptsTo (c.ab 0 + 1032#64) .full (leBytes64 (BitVec.ofNat 64 cur.length)) ∗
      ptsToUninit (c.ab 0 + 1784#64) 24 ∗
      ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ R.Heap paCur saCur)) ⊢
    c.wp 41 [.i64 (c.slicePtr + BitVec.ofNat 64 (c.bs.length - cur.length)), .i64 (BitVec.ofNat 64 cur.length),
          .i64 (c.ab 0 + 1024#64), .i64 c.sretPtr, .i64 (BitVec.ofNat 64 targetRem),
          .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64] := by
  have hb := sessDeserSubStack_bounds m
  have hbs_cap : c.bs.length ≤ PROTO_LEN_CAP := by unfold FILE_CAP at hbs_fc; unfold PROTO_LEN_CAP; omega
  have hbs64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  have hb1408_24 : (c.ab 0 + 1408#64).toNat + 24 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  have h1024_16 : (c.ab 0 + 1024#64).toNat + 16 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  have h1776_8 : (c.ab 0 + 1776#64).toNat + 8 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  dsimp only [P055Ctx.wp]
  iStart as [#hctx [ha0 [ha16 [hrec [ha1408 [hbp [hs0 [hs1 [ha1784 [hsret [hslice hheap]]]]]]]]]]]
  p055_varint_slice cur hcur_ne hcur_le hcur_drop (
    obtain ⟨hres_n, hpa_n, hsa_n⟩ := herr_dv hdv
    wp_branch hb0; swap; · exfalso; simp at hb0
    iDestruct (R.exit_err_from_tier (t := 0) (errPIn := paCur - R.err72P) (errSIn := saCur - R.err72S)
      (by decide) (by omega) (by omega)) with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩
    obtain ⟨hpaE, hsaE⟩ := hpaE
    iMod (p055_forget_slice16 (c.ab 0) _ _) with [hs0 hs1] as ha1024
    iDestruct (prostDecodeErrLe_of_err0 m.Block 3 errBox) with [herr] as herr
    iApply (p055_b85_ok c errBox pad8 prev (some sd) paE saE hpad8 hres_n hpaE hsaE); dsimp only [P055Ctx.errBase]; iFrame
  ) (
    wp_steps; wp_jump; rw [show c.ab 0 + 1032#64 = (c.ab 0 + 1024#64) + 8#64 by bv_omega]
    generalize h1024 : c.ab 0 + 1024#64 = p1024; wp_steps; wp_jump; subst h1024
  ) (
    iDestruct (p055_pack_cursor_plus8 h1776_8 h1024_16 hcurN_bnd) with [hbp hs0 hs1] as hcur
    iApply (hkey45 vOut curNext hdv hcurN_lt hcurN_le hcurN_drop); dsimp only [P055Ctx.loopState]; iFrame
  )

private theorem p055_inner_loop_b36_ok
    (prev : List (List (BitVec 8))) (targetRem : Nat)
    (hbs_fc : c.bs.length ≤ FILE_CAP) (hbnd : c.slicePtr.toNat + c.bs.length ≤ 2 ^ 64) (htarget : targetRem ≤ c.bs.length) :
    ∀ (fuel : Nat) (sd : ProtoSessionData) (cur : List (BitVec 8)) (paCur saCur : Nat),
      cur.length < fuel → cur.length ≤ c.bs.length → cur = c.bs.drop (c.bs.length - cur.length) →
      ssMaxVecLen sd + cur.length ≤ FILE_CAP →
      genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem fuel sd cur + R.errPushP ≤ paCur →
      genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem fuel sd cur + R.errPushS ≤ saCur →
      (decodeSubmessageLoop (mergeSessionStructureField 99) targetRem fuel sd cur = none → sessDec c.bs = none) →
      (decodeSubmessageLoop (mergeSessionStructureField 99) targetRem fuel sd cur = none →
        R.floorP ≤ paCur - (genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem fuel sd cur + R.errPushP)) →
      (decodeSubmessageLoop (mergeSessionStructureField 99) targetRem fuel sd cur = none →
        R.floorS ≤ saCur - (genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem fuel sd cur + R.errPushS)) →
      (∀ (sd' : ProtoSessionData) (cur' : List (BitVec 8)) (paNext saNext : Nat),
        decodeSubmessageLoop (mergeSessionStructureField 99) targetRem fuel sd cur = some (sd', cur') →
        cur'.length ≤ c.bs.length → cur' = c.bs.drop (c.bs.length - cur'.length) →
        ssMaxVecLen sd' + cur'.length ≤ ssMaxVecLen sd + cur.length →
        paCur - genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem fuel sd cur ≤ paNext →
        saCur - genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem fuel sd cur ≤ saNext →
        c.loopState prev (some sd') cur' paNext saNext ⊢
        c.wp 27 [.i64 c.sretPtr, .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64]) →
      c.loopState prev (some sd) cur paCur saCur ⊢
      c.wp 36 [.i64 (BitVec.ofNat 64 targetRem), .i64 c.sretPtr, .i64 1#64, .i64 8#64,
            .i64 vecNoneNicheWord, .i64 24#64] := by
  have hb := sessDeserSubStack_bounds m
  have hbs_cap : c.bs.length ≤ PROTO_LEN_CAP := by unfold FILE_CAP at hbs_fc; unfold PROTO_LEN_CAP; omega
  have hbs64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  have hb1408_24 : (c.ab 0 + 1408#64).toNat + 24 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  have h1024_16 : (c.ab 0 + 1024#64).toNat + 16 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  have h1776_8 : (c.ab 0 + 1776#64).toNat + 8 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hlt; omega
  | succ fuel ih =>
    intro sd cur paCur saCur hlt_f hcur_le hcur_drop hss_fc hpa_in hsa_in herr_n herr_pa herr_sa hk_b27
    dsimp only [P055Ctx.wp, P055Ctx.loopState]
    iStart as [#hctx [ha0 [ha16 [hrec [ha1408 [hcur [ha1784 [hsret [hslice hheap]]]]]]]]]
    dsimp only [P055Ctx.cur, ProstBufCursorOwn, ptsToU64]
    iDestruct hcur as [%hcurP [hbp [hs0 hs1]]]
    obtain ⟨_, _, hcur_bnd⟩ := hcurP
    rw [show (c.ab 0 + 1024#64) + 8#64 = c.ab 0 + 1032#64 by bv_omega]
    wp_steps
    rw [show BitVec.ofNat 64 (1808 + 18446744073709551584) = 1776#64 from rfl]
    wp_steps
    rw [show BitVec.ofNat 64 (1024 + 8) = 1032#64 from rfl]
    wp_branch hls
    · have hle_tr : cur.length ≤ targetRem := by
        have h' : (BitVec.ofNat 64 cur.length).toNat ≤ (BitVec.ofNat 64 targetRem).toNat := by
          simpa [AtomSep.conditionHolds_LS_subPState] using hls
        rwa [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at h'
      wp_branch heq
      · simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at heq
        have heq_tr : cur.length = targetRem := by
          have h' := congrArg BitVec.toNat heq; rwa [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at h'
        have hloop_ok : decodeSubmessageLoop (mergeSessionStructureField 99) targetRem (fuel + 1) sd cur = some (sd, cur) := by
          simp [decodeSubmessageLoop, heq_tr]
        have hcostP : genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem (fuel + 1) sd cur = 0 := by
          simp [genLoopCost, heq_tr]
        have hcostS : genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem (fuel + 1) sd cur = 0 := by
          simp [genLoopCost, heq_tr]
        iDestruct (p055_pack_cursor h1776_8 h1024_16 hcur_bnd) with [hbp hs0 hs1] as hcur
        iApply (hk_b27 sd cur paCur saCur hloop_ok hcur_le hcur_drop (Nat.le_refl _) (by omega) (by omega)); dsimp only [P055Ctx.loopState]; iFrame
      · have hne_tr : cur.length ≠ targetRem := fun h => by
          subst h; simp [AtomSep.conditionHolds_EQ_subPState] at heq
        have hloop_n : decodeSubmessageLoop (mergeSessionStructureField 99) targetRem (fuel + 1) sd cur = none := by
          simp [decodeSubmessageLoop, hle_tr, hne_tr]
        have hcostP : genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem (fuel + 1) sd cur = R.errP := by
          simp [genLoopCost, hle_tr, hne_tr]
        have hcostS : genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem (fuel + 1) sd cur = R.errS := by
          simp [genLoopCost, hle_tr, hne_tr]
        have hres_n := herr_n hloop_n; have hpa_n := herr_pa hloop_n; have hsa_n := herr_sa hloop_n
        rw [hcostP] at hpa_in hpa_n; rw [hcostS] at hsa_in hsa_n
        wp_jump; wp_steps; wp_jump
        iDestruct (R.exit_err_from_heap (paCur := paCur) (saCur := saCur) (by omega) (by omega))
          with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩
        obtain ⟨hpaE, hsaE⟩ := hpaE
        iMod (p055_forget_slice16 (c.ab 0) _ _) with [hs0 hs1] as ha1024
        iDestruct (p055_u368_split_8_40_320 (c.ab 0)) with [ha1408] as [h1408 [h1416 h1456]]
        iMaterialize h1416 as ⟨%t40, %ht40, h1416⟩
        iApply (p055_b66_ok c _ t40 prev (some sd) paE saE ht40
          (prostKindNonOwning_of_word t40 ht40 (k := 8) (by decide) (by decide)) hres_n hpaE hsaE); dsimp only [P055Ctx.errBase]; iFrame
    · have hgt_tr : targetRem < cur.length := by
        have h' : ¬ (BitVec.ofNat 64 cur.length).toNat ≤ (BitVec.ofNat 64 targetRem).toNat := by
          simpa [AtomSep.conditionHolds_LS_subPState] using hls
        rw [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at h'; omega
      have hnle_tr : ¬ cur.length ≤ targetRem := by omega
      have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by omega)
      have herrP_le : R.errP ≤ paCur := by
        cases hdk : decodeKey cur <;> simp only [genLoopCost, hnle_tr, hdk, ↓reduceIte] at hpa_in <;> omega
      have herrS_le : R.errS ≤ saCur := by
        cases hdk : decodeKey cur <;> simp only [genLoopCost, hnle_tr, hdk, ↓reduceIte] at hsa_in <;> omega
      have hkey45 : ∀ (key : BitVec 64) (cur1 : List (BitVec 8)),
          decodeVarint cur = some (key, cur1) → cur1.length < cur.length →
          cur1.length ≤ c.bs.length → cur1 = c.bs.drop (c.bs.length - cur1.length) →
          c.loopState prev (some sd) cur1 paCur saCur ⊢
          c.wp 45 [.i64 key, .i64 (BitVec.ofNat 64 targetRem), .i64 c.sretPtr,
                .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64] := by
        intro key cur1 hdv hcur1_lt hcur1_le hcur1_drop
        exact p055_inner_key_b45_ok c prev targetRem fuel sd cur cur1 key paCur saCur
          hbs_fc hbnd hnle_tr hlt_f hcur_le hcur_drop hss_fc hdv hcur1_lt hcur1_le hcur1_drop
          hpa_in hsa_in herr_n herr_pa herr_sa hk_b27 ih
      have hjoin_b41 := fun hcond => p055_ss_loop_b41_ok c prev targetRem sd cur paCur saCur
        hbs_fc hbnd hcur_ne hcur_le hcur_drop herrP_le herrS_le hcond
        (fun hdv => by
          have hdk_n : decodeKey cur = none := by simp [decodeKey, hdv]
          have hloop_n : decodeSubmessageLoop (mergeSessionStructureField 99) targetRem (fuel + 1) sd cur = none := by
            simp [decodeSubmessageLoop, hnle_tr, hdk_n]
          have hcostP : genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem (fuel + 1) sd cur = R.errP := by
            simp [genLoopCost, hnle_tr, hdk_n]
          have hcostS : genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem (fuel + 1) sd cur = R.errS := by
            simp [genLoopCost, hnle_tr, hdk_n]
          have hpa_n := herr_pa hloop_n; have hsa_n := herr_sa hloop_n
          rw [hcostP] at hpa_n; rw [hcostS] at hsa_n
          exact ⟨herr_n hloop_n, hpa_n, hsa_n⟩)
        hkey45
      rcases cur with _ | ⟨b0, rest⟩
      · exact absurd rfl hcur_ne
      p055_varint_3path hjoin_b41 hcur_ne hcur_le hcur_drop hcur_bnd (
        have hnle_c : ¬ rest.length + 1 ≤ targetRem := by simpa only [List.length_cons] using hnle_tr
        have hdk_n : decodeKey (b0 :: rest) = none := by simp [decodeKey, hdv]
        have hloop_n : decodeSubmessageLoop (mergeSessionStructureField 99) targetRem (fuel + 1) sd (b0 :: rest) = none := by
          simp [decodeSubmessageLoop, hnle_c, hdk_n]
        have hcostP : genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem (fuel + 1) sd (b0 :: rest) = R.errP := by
          simp [genLoopCost, hnle_c, hdk_n]
        have hcostS : genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem (fuel + 1) sd (b0 :: rest) = R.errS := by
          simp [genLoopCost, hnle_c, hdk_n]
        have hres_n := herr_n hloop_n; have hpa_n := herr_pa hloop_n; have hsa_n := herr_sa hloop_n
        rw [hcostP] at hpa_in hpa_n; rw [hcostS] at hsa_in hsa_n
        wp_branch hb0; · exfalso; simp at hb0
        wp_jump
        iDestruct (R.exit_err_from_tier (t := 0) (errPIn := paCur - R.err72P) (errSIn := saCur - R.err72S)
          (by decide) (by omega) (by omega)) with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩
        obtain ⟨hpaE, hsaE⟩ := hpaE
        iMod (forget_sliceRef _ _ _) with [hsl] as ha1024
        iDestruct (prostDecodeErrLe_of_err0 m.Block 3 v1) with [herr] as herr
        dsimp only [ptsToU64]
        iApply (p055_b67_ok c v1 prev (some sd) paE saE hres_n hpaE hsaE); dsimp only [P055Ctx.errBase]; iFrame
      ) (
        iApply (hkey45 vOut curNext hdv hcurN_lt hcurN_le hcurN_drop); dsimp only [P055Ctx.loopState]; iFrame
      ) (
        wp_steps; wp_jump; rw [show c.ab 0 + 1032#64 = (c.ab 0 + 1024#64) + 8#64 by bv_omega]
        generalize h1024 : c.ab 0 + 1024#64 = p1024; wp_steps; wp_jump; subst h1024
      ) (
        iDestruct (p055_pack_cursor_plus8 h1776_8 h1024_16 hr_bnd) with [hbp hs0 hs1] as hcur
        iApply (hkey45 (b0.signExtend 64) rest hdv (by simp) hr_le hr_drop); dsimp only [P055Ctx.loopState]; iFrame
      )

/-! ## 5. Tag `1` (`current_session: Option<SessionStructure>`) Handler (`b15..b20`, `b29..b35`, `b56..b58`, `b89`, `b91`, `b95`) -/

private theorem p055_tag1_len_b35_ok
    (bs1 cur2 : List (BitVec 8)) (subLen : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (paCur saCur : Nat)
    (hbs_fc : c.bs.length ≤ FILE_CAP) (hbnd : c.slicePtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hbs1_le : bs1.length ≤ c.bs.length)
    (hdv : decodeVarint bs1 = some (subLen, cur2))
    (hcur2_lt : cur2.length < bs1.length) (hcur2_le : cur2.length ≤ c.bs.length)
    (hcur2_drop : cur2 = c.bs.drop (c.bs.length - cur2.length))
    (hss_fc : ssMaxVecLen (curr.getD emptySessionData) + bs1.length ≤ FILE_CAP)
    (hpa_in : genDelimitedCost (mergeSessionStructureField 99) R.ssP R.errP .lengthDelimited (curr.getD emptySessionData) bs1 + R.errPushP ≤ paCur)
    (hsa_in : genDelimitedCost (mergeSessionStructureField 99) R.ssS R.errS .lengthDelimited (curr.getD emptySessionData) bs1 + R.errPushS ≤ saCur)
    (herr_none : mergeRecordField (prev, curr) 1 .lengthDelimited bs1 = none → sessDec c.bs = none)
    (herr_pa : mergeRecordField (prev, curr) 1 .lengthDelimited bs1 = none →
      R.floorP ≤ paCur - (genDelimitedCost (mergeSessionStructureField 99) R.ssP R.errP .lengthDelimited (curr.getD emptySessionData) bs1 + R.errPushP))
    (herr_sa : mergeRecordField (prev, curr) 1 .lengthDelimited bs1 = none →
      R.floorS ≤ saCur - (genDelimitedCost (mergeSessionStructureField 99) R.ssS R.errS .lengthDelimited (curr.getD emptySessionData) bs1 + R.errPushS))
    (hk_b27 : ∀ (sd' : ProtoSessionData) (bs2 : List (BitVec 8)) (paNext saNext : Nat),
      mergeRecordField (prev, curr) 1 .lengthDelimited bs1 = some ((prev, some sd'), bs2) →
      bs2.length ≤ c.bs.length → bs2 = c.bs.drop (c.bs.length - bs2.length) →
      ssMaxVecLen sd' + bs2.length ≤ ssMaxVecLen (curr.getD emptySessionData) + bs1.length →
      paCur - R.recordFieldP (prev, curr) 1 .lengthDelimited bs1 ≤ paNext →
      saCur - R.recordFieldS (prev, curr) 1 .lengthDelimited bs1 ≤ saNext →
      c.loopState prev (some sd') bs2 paNext saNext ⊢
      c.wp 27 [.i64 c.sretPtr, .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64]) :
    c.loopState prev (some (curr.getD emptySessionData)) cur2 paCur saCur ⊢
    c.wp 35 [.i64 subLen, .i64 c.sretPtr, .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64] := by
  have hbs_cap : c.bs.length ≤ PROTO_LEN_CAP := by unfold FILE_CAP at hbs_fc; unfold PROTO_LEN_CAP; omega
  have hbs64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  have h1024_16 : (c.ab 0 + 1024#64).toNat + 16 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  have h1776_8 : (c.ab 0 + 1776#64).toNat + 8 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  set sd0 := curr.getD emptySessionData
  dsimp only [P055Ctx.wp, P055Ctx.loopState]
  iStart as [#hctx [ha0 [ha16 [hrec [ha1408 [hcur [ha1784 [hsret [hslice hheap]]]]]]]]]
  dsimp only [P055Ctx.cur, ProstBufCursorOwn, ptsToU64]
  iDestruct hcur as [%hcurP [hbp [hs0 hs1]]]
  obtain ⟨_, _, hcur2_bnd⟩ := hcurP
  rw [show (c.ab 0 + 1024#64) + 8#64 = c.ab 0 + 1032#64 by bv_omega]
  wp_steps
  rw [show BitVec.ofNat 64 (1808 + 18446744073709551584) = 1776#64 from rfl]
  wp_steps
  rw [show BitVec.ofNat 64 (1024 + 8) = 1032#64 from rfl]
  wp_branch hcc
  · have hlt_sl : cur2.length < subLen.toNat := by
      have h' : (BitVec.ofNat 64 cur2.length).toNat < subLen.toNat := by
        simpa [AtomSep.conditionHolds_CC_subPState, BitVec.lt_def] using hcc
      rwa [ofNat64_toNat (by omega)] at h'
    have hmrf_n : mergeRecordField (prev, curr) 1 .lengthDelimited bs1 = none := by
      simp [mergeRecordField, mergeLengthDelimited, hdv, hlt_sl]
    have hres_n := herr_none hmrf_n; have hpa_n := herr_pa hmrf_n; have hsa_n := herr_sa hmrf_n
    have hdcP : genDelimitedCost (mergeSessionStructureField 99) R.ssP R.errP .lengthDelimited sd0 bs1 = R.errP := by
      simp [genDelimitedCost, hdv, hlt_sl]
    have hdcS : genDelimitedCost (mergeSessionStructureField 99) R.ssS R.errS .lengthDelimited sd0 bs1 = R.errS := by
      simp [genDelimitedCost, hdv, hlt_sl]
    rw [hdcP] at hpa_in hpa_n; rw [hdcS] at hsa_in hsa_n
    wp_steps; wp_jump
    iDestruct (R.exit_err_from_heap (paCur := paCur) (saCur := saCur) (by omega) (by omega))
      with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩
    obtain ⟨hpaE, hsaE⟩ := hpaE
    iMod (p055_forget_slice16 (c.ab 0) _ _) with [hs0 hs1] as ha1024
    iDestruct (p055_u368_split_8_40_320 (c.ab 0)) with [ha1408] as [h1408 [h1416 h1456]]
    iMaterialize h1416 as ⟨%t40, %ht40, h1416⟩
    iApply (p055_b66_ok c _ t40 prev (some sd0) paE saE ht40
      (prostKindNonOwning_of_word t40 ht40 (k := 7) (by decide) (by decide)) hres_n hpaE hsaE); dsimp only [P055Ctx.errBase]; iFrame
  · have hle_sl : subLen.toNat ≤ cur2.length := by
      have h' : subLen.toNat ≤ (BitVec.ofNat 64 cur2.length).toNat := by
        simpa [AtomSep.conditionHolds_CC_subPState, BitVec.le_def] using hcc
      rwa [ofNat64_toNat (by omega)] at h'
    have hnlt_sl : ¬ cur2.length < subLen.toNat := by omega
    have hsub_eq : BitVec.ofNat 64 cur2.length - subLen = BitVec.ofNat 64 (cur2.length - subLen.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [ofNat64_toNat (by omega)]; exact hle_sl)),
          ofNat64_toNat (by omega), ofNat64_toNat (by omega)]
    have hmrf_eq : mergeRecordField (prev, curr) 1 .lengthDelimited bs1 =
        (decodeSubmessageLoop (mergeSessionStructureField 99) (cur2.length - subLen.toNat)
          (cur2.length + 1) sd0 cur2).map fun (sd', r) => ((prev, some sd'), r) := by
      simp [mergeRecordField, mergeLengthDelimited, hdv, hnlt_sl, sd0]
    have hdcP : genDelimitedCost (mergeSessionStructureField 99) R.ssP R.errP .lengthDelimited sd0 bs1 =
        R.errP + genLoopCost (mergeSessionStructureField 99) R.ssP R.errP
          (cur2.length - subLen.toNat) (cur2.length + 1) sd0 cur2 := by
      simp [genDelimitedCost, hdv, hnlt_sl]
    have hdcS : genDelimitedCost (mergeSessionStructureField 99) R.ssS R.errS .lengthDelimited sd0 bs1 =
        R.errS + genLoopCost (mergeSessionStructureField 99) R.ssS R.errS
          (cur2.length - subLen.toNat) (cur2.length + 1) sd0 cur2 := by
      simp [genDelimitedCost, hdv, hnlt_sl]
    rw [hsub_eq]
    iDestruct (p055_pack_cursor h1776_8 h1024_16 hcur2_bnd) with [hbp hs0 hs1] as hcur
    iApply (p055_inner_loop_b36_ok c prev (cur2.length - subLen.toNat) hbs_fc hbnd (by omega)
      (cur2.length + 1) sd0 cur2 paCur saCur (by omega) hcur2_le hcur2_drop (by omega)
      (by rw [hdcP] at hpa_in; omega) (by rw [hdcS] at hsa_in; omega)
      (fun hn => herr_none (by rw [hmrf_eq, hn]; rfl))
      (fun hn => by have := herr_pa (by rw [hmrf_eq, hn]; rfl); rw [hdcP] at this; omega)
      (fun hn => by have := herr_sa (by rw [hmrf_eq, hn]; rfl); rw [hdcS] at this; omega)
      (fun sd' bs2 paN saN hs' hle' hdr' hss' hpaN hsaN =>
        hk_b27 sd' bs2 paN saN (by rw [hmrf_eq, hs']; rfl) hle' hdr' (by omega)
          (by simp only [RecordDeserEnv.recordFieldP]; rw [hdcP]; omega)
          (by simp only [RecordDeserEnv.recordFieldS]; rw [hdcS]; omega)))
    dsimp only [P055Ctx.loopState]
    iFrame

private theorem p055_tag1_b31_ok
    (bs1 : List (BitVec 8)) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (paCur saCur : Nat)
    (hbs_fc : c.bs.length ≤ FILE_CAP) (hbnd : c.slicePtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hbs1_ne : bs1 ≠ []) (hbs1_le : bs1.length ≤ c.bs.length)
    (hbs1_drop : bs1 = c.bs.drop (c.bs.length - bs1.length))
    (hss_fc : ssMaxVecLen (curr.getD emptySessionData) + bs1.length ≤ FILE_CAP)
    (hpa_in : genDelimitedCost (mergeSessionStructureField 99) R.ssP R.errP .lengthDelimited (curr.getD emptySessionData) bs1 + R.errPushP ≤ paCur)
    (hsa_in : genDelimitedCost (mergeSessionStructureField 99) R.ssS R.errS .lengthDelimited (curr.getD emptySessionData) bs1 + R.errPushS ≤ saCur)
    (herrP_le : R.errP ≤ paCur) (herrS_le : R.errS ≤ saCur)
    (hcond : 11 ≤ bs1.length ∨ (bs1.getLast hbs1_ne).getLsbD 7 = false)
    (herr_none : mergeRecordField (prev, curr) 1 .lengthDelimited bs1 = none → sessDec c.bs = none)
    (herr_pa : mergeRecordField (prev, curr) 1 .lengthDelimited bs1 = none →
      R.floorP ≤ paCur - (genDelimitedCost (mergeSessionStructureField 99) R.ssP R.errP .lengthDelimited (curr.getD emptySessionData) bs1 + R.errPushP))
    (herr_sa : mergeRecordField (prev, curr) 1 .lengthDelimited bs1 = none →
      R.floorS ≤ saCur - (genDelimitedCost (mergeSessionStructureField 99) R.ssS R.errS .lengthDelimited (curr.getD emptySessionData) bs1 + R.errPushS))
    (hk_b27 : ∀ (sd' : ProtoSessionData) (bs2 : List (BitVec 8)) (paNext saNext : Nat),
      mergeRecordField (prev, curr) 1 .lengthDelimited bs1 = some ((prev, some sd'), bs2) →
      bs2.length ≤ c.bs.length → bs2 = c.bs.drop (c.bs.length - bs2.length) →
      ssMaxVecLen sd' + bs2.length ≤ ssMaxVecLen (curr.getD emptySessionData) + bs1.length →
      paCur - R.recordFieldP (prev, curr) 1 .lengthDelimited bs1 ≤ paNext →
      saCur - R.recordFieldS (prev, curr) 1 .lengthDelimited bs1 ≤ saNext →
      c.loopState prev (some sd') bs2 paNext saNext ⊢
      c.wp 27 [.i64 c.sretPtr, .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64]) :
    (□ ctx ∗ (ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
      ptsToUninit (c.ab 0 + 16#64) 1008 ∗
      SessionRecordRawOwn m.Block (c.ab 0 + 1040#64) .full prev (some (curr.getD emptySessionData)) ∗
      ptsToUninit (c.ab 0 + 1408#64) 368 ∗
      ptsTo (c.ab 0 + 1776#64) .full (leBytes64 (c.ab 0 + 1024#64)) ∗
      ptsTo (c.ab 0 + 1024#64) .full (leBytes64 (c.slicePtr + BitVec.ofNat 64 (c.bs.length - bs1.length))) ∗
      ptsTo (c.ab 0 + 1032#64) .full (leBytes64 (BitVec.ofNat 64 bs1.length)) ∗
      ptsToUninit (c.ab 0 + 1784#64) 24 ∗
      ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ R.Heap paCur saCur)) ⊢
    c.wp 31 [.i64 (c.slicePtr + BitVec.ofNat 64 (c.bs.length - bs1.length)), .i64 (BitVec.ofNat 64 bs1.length),
          .i64 (c.ab 0 + 1024#64), .i64 c.sretPtr, .i64 1#64, .i64 8#64,
          .i64 vecNoneNicheWord, .i64 24#64] := by
  have hb := sessDeserSubStack_bounds m
  have hbs_cap : c.bs.length ≤ PROTO_LEN_CAP := by unfold FILE_CAP at hbs_fc; unfold PROTO_LEN_CAP; omega
  have hbs64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  have hb1408_24 : (c.ab 0 + 1408#64).toNat + 24 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  have h1024_16 : (c.ab 0 + 1024#64).toNat + 16 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  have h1776_8 : (c.ab 0 + 1776#64).toNat + 8 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  set sd0 := curr.getD emptySessionData
  dsimp only [P055Ctx.wp]
  iStart as [#hctx [ha0 [ha16 [hrec [ha1408 [hbp [hs0 [hs1 [ha1784 [hsret [hslice hheap]]]]]]]]]]]
  p055_varint_slice bs1 hbs1_ne hbs1_le hbs1_drop (
    have hmrf_n : mergeRecordField (prev, curr) 1 .lengthDelimited bs1 = none := by
      simp [mergeRecordField, mergeLengthDelimited, hdv]
    have hres_n := herr_none hmrf_n; have hpa_n := herr_pa hmrf_n; have hsa_n := herr_sa hmrf_n
    have hdcP : genDelimitedCost (mergeSessionStructureField 99) R.ssP R.errP .lengthDelimited sd0 bs1 = R.errP := by
      simp [genDelimitedCost, hdv]
    have hdcS : genDelimitedCost (mergeSessionStructureField 99) R.ssS R.errS .lengthDelimited sd0 bs1 = R.errS := by
      simp [genDelimitedCost, hdv]
    rw [hdcP] at hpa_in hpa_n; rw [hdcS] at hsa_in hsa_n
    wp_branch hb0; swap; · exfalso; simp at hb0
    iDestruct (R.exit_err_from_tier (t := 0) (errPIn := paCur - R.err72P) (errSIn := saCur - R.err72S)
      (by decide) (by omega) (by omega)) with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩
    obtain ⟨hpaE, hsaE⟩ := hpaE
    iMod (p055_forget_slice16 (c.ab 0) _ _) with [hs0 hs1] as ha1024
    iDestruct (prostDecodeErrLe_of_err0 m.Block 3 errBox) with [herr] as herr
    iApply (p055_b85_ok c errBox pad8 prev (some sd0) paE saE hpad8 hres_n hpaE hsaE); dsimp only [P055Ctx.errBase]; iFrame
  ) (
    wp_steps; wp_jump; rw [show c.ab 0 + 1032#64 = (c.ab 0 + 1024#64) + 8#64 by bv_omega]
    generalize h1024 : c.ab 0 + 1024#64 = p1024; wp_steps; wp_jump; subst h1024
  ) (
    iDestruct (p055_pack_cursor_plus8 h1776_8 h1024_16 hcurN_bnd) with [hbp hs0 hs1] as hcur
    iApply (p055_tag1_len_b35_ok c bs1 curNext vOut prev curr paCur saCur hbs_fc hbnd hbs1_le hdv
      hcurN_lt hcurN_le hcurN_drop hss_fc hpa_in hsa_in herr_none herr_pa herr_sa hk_b27); dsimp only [P055Ctx.loopState]; iFrame
  )

private theorem p055_tag1_b17_ok (wt : WireType)
    (bs1 : List (BitVec 8)) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (paCur saCur : Nat)
    (hbs_fc : c.bs.length ≤ FILE_CAP) (hbnd : c.slicePtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hbs1_le : bs1.length ≤ c.bs.length) (hbs1_drop : bs1 = c.bs.drop (c.bs.length - bs1.length))
    (hss_fc : ssMaxVecLen (curr.getD emptySessionData) + bs1.length ≤ FILE_CAP)
    (hpa_in : R.recordFieldP (prev, curr) 1 wt bs1 ≤ paCur)
    (hsa_in : R.recordFieldS (prev, curr) 1 wt bs1 ≤ saCur)
    (herr_none : mergeRecordField (prev, curr) 1 wt bs1 = none → sessDec c.bs = none)
    (herr_pa : mergeRecordField (prev, curr) 1 wt bs1 = none → R.floorP ≤ paCur - R.recordFieldP (prev, curr) 1 wt bs1)
    (herr_sa : mergeRecordField (prev, curr) 1 wt bs1 = none → R.floorS ≤ saCur - R.recordFieldS (prev, curr) 1 wt bs1)
    (hk_b27 : ∀ (sd' : ProtoSessionData) (bs2 : List (BitVec 8)) (paNext saNext : Nat),
      mergeRecordField (prev, curr) 1 wt bs1 = some ((prev, some sd'), bs2) →
      bs2.length ≤ c.bs.length → bs2 = c.bs.drop (c.bs.length - bs2.length) →
      ssMaxVecLen sd' + bs2.length ≤ ssMaxVecLen (curr.getD emptySessionData) + bs1.length →
      paCur - R.recordFieldP (prev, curr) 1 wt bs1 ≤ paNext →
      saCur - R.recordFieldS (prev, curr) 1 wt bs1 ≤ saNext →
      c.loopState prev (some sd') bs2 paNext saNext ⊢
      c.wp 27 [.i64 c.sretPtr, .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64]) :
    c.loopState prev (some (curr.getD emptySessionData)) bs1 paCur saCur ⊢
    c.wp 17 [.i64 (BitVec.ofNat 64 wt.toNat), .i64 c.sretPtr, .i64 1#64, .i64 8#64,
          .i64 vecNoneNicheWord, .i64 24#64] := by
  have hb := sessDeserSubStack_bounds m
  have hbs_cap : c.bs.length ≤ PROTO_LEN_CAP := by unfold FILE_CAP at hbs_fc; unfold PROTO_LEN_CAP; omega
  have hbs64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  have hb1408_24 : (c.ab 0 + 1408#64).toNat + 24 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  have h1024_16 : (c.ab 0 + 1024#64).toNat + 16 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  have h1776_8 : (c.ab 0 + 1776#64).toNat + 8 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  set sd0 := curr.getD emptySessionData
  simp only [RecordDeserEnv.recordFieldP, RecordDeserEnv.recordFieldS] at hpa_in hsa_in herr_pa herr_sa
  dsimp only [P055Ctx.wp, P055Ctx.loopState]
  iStart as [#hctx [ha0 [ha16 [hrec [ha1408 [hcur [ha1784 [hsret [hslice hheap]]]]]]]]]
  wp_steps
  wp_branch hne_ld
  · have hwt_ne : wt ≠ .lengthDelimited := fun h => by
      subst h; simp [WireType.toNat, AtomSep.conditionHolds_NE_subPState] at hne_ld
    have hmrf_n : mergeRecordField (prev, curr) 1 wt bs1 = none := by
      simp [mergeRecordField, mergeLengthDelimited, hwt_ne]
    have hres_n := herr_none hmrf_n; have hpa_n := herr_pa hmrf_n; have hsa_n := herr_sa hmrf_n
    have hdcP : genDelimitedCost (mergeSessionStructureField 99) R.ssP R.errP wt sd0 bs1 = R.errP := by
      simp [genDelimitedCost, hwt_ne]
    have hdcS : genDelimitedCost (mergeSessionStructureField 99) R.ssS R.errS wt sd0 bs1 = R.errS := by
      simp [genDelimitedCost, hwt_ne]
    rw [hdcP] at hpa_in hpa_n; rw [hdcS] at hsa_in hsa_n
    iDestruct (R.exit_err_from_heap (paCur := paCur) (saCur := saCur) (by omega) (by omega))
      with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩
    obtain ⟨hpaE, hsaE⟩ := hpaE
    iMod (forget_cursor _ _ _ _) with [hcur] as [ha1776 ha1024]
    iDestruct (p055_u368_split_8_1_1_38_320 (c.ab 0)) with [ha1408] as [h1408 [h1416 [h1417 [h1418 h1456]]]]
    iMaterialize h1418 as ⟨%t38, %ht38, h1418⟩
    wp_steps; wp_jump
    let bWt : BitVec 8 := BitVec.truncate 8 (BitVec.ofNat 64 wt.toNat)
    let b2 : BitVec 8 := BitVec.truncate 8 (2#32 : BitVec 32)
    iDestruct (show (ptsTo (c.ab 0 + 1416#64) .full [bWt] ∗ ptsTo (c.ab 0 + 1417#64) .full [b2] ∗
        ptsTo (c.ab 0 + 1418#64) .full t38) ⊢ ptsTo (c.ab 0 + 1416#64) .full ([bWt, b2] ++ t38) by
      exact Entails.of_eq (by
        change _ = ptsTo (c.ab 0 + 1416#64) .full ([bWt] ++ ([b2] ++ t38))
        symm; rw [ptsTo_append (by simp [ht38]), ptsTo_append (by simp [ht38])]
        simp only [List.length_singleton,
          show c.ab 0 + 1416#64 + 1#64 = c.ab 0 + 1417#64 by bv_omega,
          show c.ab 0 + 1417#64 + 1#64 = c.ab 0 + 1418#64 by bv_omega]))
      with [h1416 h1417 h1418] as h40
    iApply (p055_b66_ok c _ ([bWt, b2] ++ t38) prev (some sd0) paE saE (by simp [ht38])
      (prostKindNonOwning_of_word ([bWt, b2] ++ t38) (by simp [ht38]) (k := 6) (by decide) (by decide))
      hres_n hpaE hsaE); dsimp only [P055Ctx.errBase]; iFrame
  · have hwt_eq : wt = .lengthDelimited := by
      cases wt with
      | lengthDelimited => rfl
      | varint | sixtyFourBit | startGroup | endGroup | thirtyTwoBit =>
        exfalso; revert hne_ld; simp [WireType.toNat, AtomSep.conditionHolds_NE_subPState]
    subst hwt_eq
    dsimp only [P055Ctx.cur, ProstBufCursorOwn, ptsToU64]
    iDestruct hcur as [%hcurP [hbp [hs0 hs1]]]
    obtain ⟨_, _, hbs1_bnd⟩ := hcurP
    rw [show (c.ab 0 + 1024#64) + 8#64 = c.ab 0 + 1032#64 by bv_omega]
    wp_steps
    rw [show BitVec.ofNat 64 (1808 + 18446744073709551584) = 1776#64 from rfl]
    wp_steps
    rw [show BitVec.ofNat 64 (1024 + 8) = 1032#64 from rfl]
    wp_branch hlen0
    · have hbs1_nil : bs1 = [] := List.eq_nil_of_length_eq_zero (by
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp hlen0)
        rwa [ofNat64_toNat (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at ht)
      subst hbs1_nil
      have hdv0 : decodeVarint [] = none := rfl
      have hmrf_n : mergeRecordField (prev, curr) 1 .lengthDelimited [] = none := by
        simp [mergeRecordField, mergeLengthDelimited, hdv0]
      have hres_n := herr_none hmrf_n; have hpa_n := herr_pa hmrf_n; have hsa_n := herr_sa hmrf_n
      have hdcP : genDelimitedCost (mergeSessionStructureField 99) R.ssP R.errP .lengthDelimited sd0 [] = R.errP := by
        simp [genDelimitedCost, hdv0]
      have hdcS : genDelimitedCost (mergeSessionStructureField 99) R.ssS R.errS .lengthDelimited sd0 [] = R.errS := by
        simp [genDelimitedCost, hdv0]
      rw [hdcP] at hpa_in hpa_n; rw [hdcS] at hsa_in hsa_n
      wp_steps; wp_jump
      iDestruct (R.exit_err_from_heap (paCur := paCur) (saCur := saCur) (by omega) (by omega))
        with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩
      obtain ⟨hpaE, hsaE⟩ := hpaE
      iMod (p055_forget_slice16 (c.ab 0) _ _) with [hs0 hs1] as ha1024
      iDestruct (p055_u368_split_8_40_320 (c.ab 0)) with [ha1408] as [h1408 [h1416 h1456]]
      iMaterialize h1416 as ⟨%t40, %ht40, h1416⟩
      iApply (p055_b66_ok c _ t40 prev (some sd0) paE saE ht40
        (prostKindNonOwning_of_word t40 ht40 (k := 1) (by decide) (by decide)) hres_n hpaE hsaE); dsimp only [P055Ctx.errBase]; iFrame
    · have hbs1_ne : bs1 ≠ [] := fun h => by subst h; simp at hlen0
      have herrP_le : R.errP ≤ paCur := by unfold genDelimitedCost at hpa_in; omega
      have herrS_le : R.errS ≤ saCur := by unfold genDelimitedCost at hsa_in; omega
      have hjoin_b31 := fun hcond => p055_tag1_b31_ok c bs1 prev curr paCur saCur hbs_fc hbnd
        hbs1_ne hbs1_le hbs1_drop hss_fc hpa_in hsa_in herrP_le herrS_le hcond
        herr_none herr_pa herr_sa hk_b27
      rcases bs1 with _ | ⟨b0, rest⟩
      · exact absurd rfl hbs1_ne
      p055_varint_3path hjoin_b31 hbs1_ne hbs1_le hbs1_drop hbs1_bnd (
        have hmrf_n : mergeRecordField (prev, curr) 1 .lengthDelimited (b0 :: rest) = none := by
          simp [mergeRecordField, mergeLengthDelimited, hdv]
        have hres_n := herr_none hmrf_n; have hpa_n := herr_pa hmrf_n; have hsa_n := herr_sa hmrf_n
        have hdcP : genDelimitedCost (mergeSessionStructureField 99) R.ssP R.errP .lengthDelimited sd0 (b0 :: rest) = R.errP := by
          simp [genDelimitedCost, hdv]
        have hdcS : genDelimitedCost (mergeSessionStructureField 99) R.ssS R.errS .lengthDelimited sd0 (b0 :: rest) = R.errS := by
          simp [genDelimitedCost, hdv]
        rw [hdcP] at hpa_in hpa_n; rw [hdcS] at hsa_in hsa_n
        wp_branch hb0; · exfalso; simp at hb0
        wp_branch hz1; · exfalso; exact hv1_nz (beq_iff_eq.mp hz1)
        wp_jump
        iDestruct (R.exit_err_from_tier (t := 0) (errPIn := paCur - R.err72P) (errSIn := saCur - R.err72S)
          (by decide) (by omega) (by omega)) with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩
        obtain ⟨hpaE, hsaE⟩ := hpaE
        iMod (forget_sliceRef _ _ _) with [hsl] as ha1024
        iDestruct (prostDecodeErrLe_of_err0 m.Block 3 v1) with [herr] as herr
        dsimp only [ptsToU64]
        iApply (p055_b67_ok c v1 prev (some sd0) paE saE hres_n hpaE hsaE); dsimp only [P055Ctx.errBase]; iFrame
      ) (
        iApply (p055_tag1_len_b35_ok c (b0 :: rest) curNext vOut prev curr paCur saCur hbs_fc hbnd hbs1_le hdv
          hcurN_lt hcurN_le hcurN_drop hss_fc hpa_in hsa_in herr_none herr_pa herr_sa hk_b27); dsimp only [P055Ctx.loopState]; iFrame
      ) (
        wp_steps; wp_jump; rw [show c.ab 0 + 1032#64 = (c.ab 0 + 1024#64) + 8#64 by bv_omega]
        generalize h1024 : c.ab 0 + 1024#64 = p1024; wp_steps; wp_jump; subst h1024
      ) (
        iDestruct (p055_pack_cursor_plus8 h1776_8 h1024_16 hr_bnd) with [hbp hs0 hs1] as hcur
        iApply (p055_tag1_len_b35_ok c (b0 :: rest) rest (b0.signExtend 64) prev curr paCur saCur hbs_fc hbnd hbs1_le hdv
          (by simp) hr_le hr_drop hss_fc hpa_in hsa_in herr_none herr_pa herr_sa hk_b27); dsimp only [P055Ctx.loopState]; iFrame
      )

private theorem p055_split336 (a : BitVec 64) :
    ptsToUninit (a + 1072#64) 336 ⊢
      ptsToUninit (a + 1072#64) 8 ∗ ptsToUninit (a + BitVec.ofNat 64 (1040 + 40)) 16 ∗
      ptsToUninit (a + 1096#64) 8 ∗ ptsToUninit (a + BitVec.ofNat 64 (1040 + 64)) 16 ∗
      ptsToUninit (a + 1120#64) 8 ∗ ptsToUninit (a + BitVec.ofNat 64 (1040 + 88)) 16 ∗
      ptsToUninit (a + 1144#64) 8 ∗ ptsToUninit (a + BitVec.ofNat 64 (1040 + 112)) 16 ∗
      ptsToUninit (a + 1168#64) 8 ∗ ptsToUninit (a + BitVec.ofNat 64 (1040 + 136)) 16 ∗
      ptsToUninit (a + 1192#64) 8 ∗ ptsToUninit (a + 1200#64) 16 ∗
      ptsToUninit (a + 1216#64) 96 ∗ ptsToUninit (a + 1312#64) 8 ∗
      ptsToUninit (a + 1320#64) 40 ∗ ptsToUninit (a + 1360#64) 8 ∗
      ptsToUninit (a + 1368#64) 24 ∗ ptsToUninit (a + BitVec.ofNat 64 (1040 + 352)) 16 := by
  exact Entails.of_eq (by symm; close_uninit_split)

private theorem p055_b16_init_ok (wt : WireType)
    (prev : List (List (BitVec 8))) (Frame : SepProp)
    (hk17 : (□ ctx ∗ (ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
        SessionRecordRawOwn m.Block (c.ab 0 + 1040#64) .full prev (some emptySessionData) ∗ Frame)) ⊢
      c.wp 17 [.i64 (BitVec.ofNat 64 wt.toNat), .i64 c.sretPtr, .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64]) :
    (□ ctx ∗ (ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
      RustVecVecU8Own m.Block (c.ab 0 + 1040#64) .full prev ∗
      ptsTo (c.ab 0 + 1064#64) .full (leBytes64 vecNoneNicheWord) ∗
      ptsToUninit (c.ab 0 + 1072#64) 336 ∗ Frame)) ⊢
    c.wp 16 [.i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 (BitVec.ofNat 64 wt.toNat), .i64 c.sretPtr, .i64 24#64] := by
  have h1064_344 : (c.ab 0 + 1064#64).toNat + 344 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  have ⟨_, _, _, _, h1040_368⟩ := p055_ab0_1040_props c.hab
  dsimp only [P055Ctx.wp]
  iStart as [#hctx [ha0 [hprevVec [hcTag [u1072 hfr]]]]]
  iDestruct (p055_split336 (c.ab 0)) with [u1072] as
    [u1072 [u1080 [u1096 [u1104 [u1120 [u1128 [u1144 [u1152 [u1168 [u1176 [u1192 [u1200 [u1216 [u1312 [u1320 [u1360 [u1368 u1392]]]]]]]]]]]]]]]]]
  iMaterialize u1216 as ⟨%t96, %ht96, h1216⟩
  iMaterialize u1320 as ⟨%t40, %ht40, h1320⟩
  iMaterialize u1368 as ⟨%t24, %ht24, h1368⟩
  iDestruct (Entails.rfl) with [hprevVec hfr h1216 h1320 h1368] as hfr0
  iDestruct (Entails.rfl) with [u1152 u1144 u1168 u1176 u1192 u1200 u1312 u1360 u1392] as hfr2
  rw [← cst250_bytes_eq]
  generalize hraw250 : cst16_off250Atom.bytes = raw250
  have hraw250_len : raw250.length = 16 := by rw [← hraw250]; decide
  wp_step; wp_step
  generalize hw250 : word128OfBytesLE raw250 0 = w250
  iDestruct (Entails.rfl) with [ha0] as hfrHa0
  iDestruct (Entails.rfl) with [u1120 u1128] as hfr1b
  wp_steps
  iDestruct (Entails.rfl) with [hcTag u1072 u1096] as hfrDone1
  iDestruct hfr1b as [u1120 u1128]
  wp_steps
  iDestruct (Entails.rfl) with [u1120] as hfrDone2
  iDestruct hfr2 as [u1152 [u1144 [u1168 [u1176 [u1192 [u1200 [u1312 [u1360 u1392]]]]]]]]
  iDestruct (Entails.rfl) with [u1192 u1200 u1312 u1360 u1392] as hfr3
  wp_steps
  iDestruct (Entails.rfl) with [u1144 u1168] as hfrDone3
  iDestruct hfr3 as [u1192 [u1200 [u1312 [u1360 u1392]]]]
  wp_steps; wp_jump; subst hw250; subst hraw250
  rw [cst250_bytes_eq]
  iDestruct hfrDone3 as [u1144 u1168]
  iDestruct hfrDone2 as u1120
  iDestruct hfrDone1 as [hcTag [u1072 u1096]]
  iDestruct hfrHa0 as ha0
  iDestruct hfr0 as [hprevVec [hfr [h1216 [h1320 h1368]]]]
  iDestruct (Entails.of_eq (ptsTo_u128_cst250_eq_pair64 (c.ab 0 + 1200#64))) with [u1200] as [p1200 p1208]
  have hpack_ss := pack_empty_session_structure m.Block (c.ab 0 + 1064#64) t96 t40 t24 h1064_344 ht96 ht40 ht24
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64] at hpack_ss
  iApply (hk17)
  iSplitL []; · iExact #hctx
  iSplitL [ha0]; · iExact ha0
  iSplitR [hfr]; swap; · iExact hfr
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
  rw [show (c.ab 0 + 1040#64) + 0x18#64 = c.ab 0 + 1064#64 by bv_omega]
  simp only [Nat.reduceAdd]
  iSplit; · exact h1040_368
  iSplitL [hprevVec]; · iExact hprevVec
  iApply (hpack_ss); iFrame

private theorem p055_tag1_b15_ok (wt : WireType)
    (bs1 : List (BitVec 8)) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (paCur saCur : Nat)
    (hbs_fc : c.bs.length ≤ FILE_CAP) (hbnd : c.slicePtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hbs1_le : bs1.length ≤ c.bs.length) (hbs1_drop : bs1 = c.bs.drop (c.bs.length - bs1.length))
    (hss_fc : ssMaxVecLen (curr.getD emptySessionData) + bs1.length ≤ FILE_CAP)
    (hpa_in : R.recordFieldP (prev, curr) 1 wt bs1 ≤ paCur)
    (hsa_in : R.recordFieldS (prev, curr) 1 wt bs1 ≤ saCur)
    (herr_none : mergeRecordField (prev, curr) 1 wt bs1 = none → sessDec c.bs = none)
    (herr_pa : mergeRecordField (prev, curr) 1 wt bs1 = none → R.floorP ≤ paCur - R.recordFieldP (prev, curr) 1 wt bs1)
    (herr_sa : mergeRecordField (prev, curr) 1 wt bs1 = none → R.floorS ≤ saCur - R.recordFieldS (prev, curr) 1 wt bs1)
    (hk_b27 : ∀ (sd' : ProtoSessionData) (bs2 : List (BitVec 8)) (paNext saNext : Nat),
      mergeRecordField (prev, curr) 1 wt bs1 = some ((prev, some sd'), bs2) →
      bs2.length ≤ c.bs.length → bs2 = c.bs.drop (c.bs.length - bs2.length) →
      ssMaxVecLen sd' + bs2.length ≤ ssMaxVecLen (curr.getD emptySessionData) + bs1.length →
      paCur - R.recordFieldP (prev, curr) 1 wt bs1 ≤ paNext →
      saCur - R.recordFieldS (prev, curr) 1 wt bs1 ≤ saNext →
      c.loopState prev (some sd') bs2 paNext saNext ⊢
      c.wp 27 [.i64 c.sretPtr, .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64]) :
    c.loopState prev curr bs1 paCur saCur ⊢
    c.wp 15 [.i64 (BitVec.ofNat 64 wt.toNat), .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord,
          .i64 c.sretPtr, .i64 24#64] := by
  have h1064_344 : (c.ab 0 + 1064#64).toNat + 344 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  have ⟨_, _, _, _, h1040_368⟩ := p055_ab0_1040_props c.hab
  dsimp only [P055Ctx.wp, P055Ctx.loopState]
  iStart as [#hctx [ha0 [ha16 [hrec [ha1408 [hcur [ha1784 [hsret [hslice hheap]]]]]]]]]
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
  iDestruct hrec as [%_h368 [hprevVec hcurr]]
  rw [show (c.ab 0 + 1040#64) + 0x18#64 = c.ab 0 + 1064#64 by bv_omega]
  cases curr with
  | some sd =>
    iDestruct (Entails.of_eq (sessionStructure_eq_head_tail320 m.Block (c.ab 0 + 1064#64) .full sd))
      with [hcurr] as [%hs344 [hli htail]]
    dsimp only [RustVecU8Own, ptsToU64]
    iDestruct hli as ⟨%c0, %b0, %hc0P, hc0Cap, hc0Buf, hc0Len, hc0Rest⟩
    obtain ⟨hc0_24, hc0_le, hc0_63, hc0_ne, hc0_bnd⟩ := hc0P
    wp_steps
    wp_branch hne_m1
    · rw [show c.ab 0 + BitVec.ofNat 64 (1064 + 8) = (c.ab 0 + 1064#64) + 8#64 by bv_omega,
          show c.ab 0 + BitVec.ofNat 64 (1064 + 16) = (c.ab 0 + 1064#64) + 16#64 by bv_omega,
          show c.ab 0 + BitVec.ofNat 64 (1064 + 24) = (c.ab 0 + 1064#64) + 0x18#64 by bv_omega]
      iDestruct (show (ptsTo (c.ab 0 + 1064#64) .full (leBytes64 (BitVec.ofNat 64 c0)) ∗
          ptsTo ((c.ab 0 + 1064#64) + 8#64) .full (leBytes64 b0) ∗
          ptsTo ((c.ab 0 + 1064#64) + 16#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
          (if c0 = 0 then emp else ptsTo b0 .full sd.localIdentityPublic ∗
            ptsToUninit (b0 + BitVec.ofNat 64 sd.localIdentityPublic.length) (c0 - sd.localIdentityPublic.length) ∗
            m.Block b0 c0) ∗
          SessionTail320Own m.Block ((c.ab 0 + 1064#64) + 0x18#64) .full sd ∗
          RustVecVecU8Own m.Block (c.ab 0 + 1040#64) .full prev) ⊢
          SessionRecordRawOwn m.Block (c.ab 0 + 1040#64) .full prev (some sd) by
        iStart as [x0 [x1 [x2 [x3 [x4 x5]]]]]
        dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
        rw [show (c.ab 0 + 1040#64) + 0x18#64 = c.ab 0 + 1064#64 by bv_omega,
            sessionStructure_eq_head_tail320]
        iSplit; · exact h1040_368
        iSplitL [x5]; · iExact x5
        iSplit; · exact hs344
        iSplitR [x4]; swap; · iExact x4
        have hli := pack_rustVecU8Src (block := m.Block) (ptr := c.ab 0 + 1064#64) (bufPtr := b0)
          (dq := .full) (cap := c0) (bs := sd.localIdentityPublic) ⟨hc0_24, hc0_le, hc0_63, hc0_ne, hc0_bnd⟩
        simp only [↓reduceIte, ptsToU64] at hli
        iApply (hli); iFrame) with [hc0Cap hc0Buf hc0Len hc0Rest htail hprevVec] as hrec
      iApply (p055_tag1_b17_ok c wt bs1 prev (some sd) paCur saCur hbs_fc hbnd hbs1_le hbs1_drop
        hss_fc hpa_in hsa_in herr_none herr_pa herr_sa hk_b27); dsimp only [P055Ctx.loopState]; iFrame
    · exfalso; simp [bne, ofNat64_add_one_ne_zero hc0_63] at hne_m1
  | none =>
    dsimp only [ptsToU64]
    iDestruct hcurr as ⟨%tail336, %htP, hcTag, hcTail⟩
    obtain ⟨_, htail336⟩ := htP
    wp_steps
    wp_branch hne_m1; · exfalso; simp [vecNoneNicheWord] at hne_m1
    rw [show c.ab 0 + BitVec.ofNat 64 (1064 + 8) = c.ab 0 + 1072#64 by bv_omega]
    iMod (forget_ptsTo htail336) with [hcTail] as u1072
    iApply (p055_b16_init_ok c wt prev
      (ptsToUninit (c.ab 0 + 16#64) 1008 ∗ ptsToUninit (c.ab 0 + 1408#64) 368 ∗
       c.cur bs1 ∗
       ptsToUninit (c.ab 0 + 1784#64) 24 ∗ ptsToUninit c.sretPtr 368 ∗
       ptsTo c.slicePtr c.dqSlice c.bs ∗ R.Heap paCur saCur) ?_)
    · iFrame
    · dsimp only [P055Ctx.wp]; iStart as [#hctx [ha0 [hrec [ha16 [ha1408 [hcur [ha1784 [hsret [hslice hheap]]]]]]]]]
      iApply (p055_tag1_b17_ok c wt bs1 prev none paCur saCur hbs_fc hbnd hbs1_le hbs1_drop
        hss_fc hpa_in hsa_in herr_none herr_pa herr_sa hk_b27); dsimp only [P055Ctx.loopState]; iFrame

/-! ## 6. Outer `RecordStructure` Loop (`b2..b14`, `b26..b28`, `b54..b55`, `b69..b71`) -/

private theorem p055_outer_key_b10_ok
    (fuel : Nat) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (cur cur1 : List (BitVec 8)) (key : BitVec 64) (paCur saCur : Nat)
    (hbs_fc : c.bs.length ≤ FILE_CAP) (hbnd : c.slicePtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hnle0 : ¬ cur.length ≤ 0) (_hlt_f : cur.length < fuel + 1)
    (_hcur_le : cur.length ≤ c.bs.length) (_hcur_drop : cur = c.bs.drop (c.bs.length - cur.length))
    (hprev_fc : prev.length + cur.length ≤ FILE_CAP)
    (hss_fc : ssMaxVecLen (curr.getD emptySessionData) + cur.length ≤ FILE_CAP)
    (hdv : decodeVarint cur = some (key, cur1))
    (hcur1_lt : cur1.length < cur.length) (hcur1_le : cur1.length ≤ c.bs.length)
    (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hpa_in : genLoopCost mergeRecordField R.recordFieldP R.errP 0 (fuel + 1) (prev, curr) cur ≤ paCur)
    (hsa_in : genLoopCost mergeRecordField R.recordFieldS R.errS 0 (fuel + 1) (prev, curr) cur ≤ saCur)
    (hfl_p : R.floorP ≤ paCur - genLoopCost mergeRecordField R.recordFieldP R.errP 0 (fuel + 1) (prev, curr) cur)
    (hfl_s : R.floorS ≤ saCur - genLoopCost mergeRecordField R.recordFieldS R.errS 0 (fuel + 1) (prev, curr) cur)
    (hdec_eq : (decodeSubmessageLoop mergeRecordField 0 (fuel + 1) (prev, curr) cur).map Prod.fst = sessDec c.bs)
    (hjoin_b27 : ∀ (prev' : List (List (BitVec 8))) (curr' : Option ProtoSessionData)
      (cur' : List (BitVec 8)) (pa' sa' : Nat),
      cur'.length < cur.length → cur'.length ≤ c.bs.length →
      cur' = c.bs.drop (c.bs.length - cur'.length) →
      prev'.length + cur'.length ≤ FILE_CAP →
      ssMaxVecLen (curr'.getD emptySessionData) + cur'.length ≤ FILE_CAP →
      genLoopCost mergeRecordField R.recordFieldP R.errP 0 fuel (prev', curr') cur' ≤ pa' →
      genLoopCost mergeRecordField R.recordFieldS R.errS 0 fuel (prev', curr') cur' ≤ sa' →
      R.floorP ≤ pa' - genLoopCost mergeRecordField R.recordFieldP R.errP 0 fuel (prev', curr') cur' →
      R.floorS ≤ sa' - genLoopCost mergeRecordField R.recordFieldS R.errS 0 fuel (prev', curr') cur' →
      (decodeSubmessageLoop mergeRecordField 0 fuel (prev', curr') cur').map Prod.fst = sessDec c.bs →
      c.loopState prev' curr' cur' pa' sa' ⊢
      c.wp 27 [.i64 c.sretPtr, .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64]) :
    c.loopState prev curr cur1 paCur saCur ⊢
    c.wp 10 [.i64 key, .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 c.sretPtr, .i64 24#64] := by
  have hb := sessDeserSubStack_bounds m
  have hbs_cap : c.bs.length ≤ PROTO_LEN_CAP := by unfold FILE_CAP at hbs_fc; unfold PROTO_LEN_CAP; omega
  have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  dsimp only [P055Ctx.wp, P055Ctx.loopState]
  iStart as [#hctx [ha0 [ha16 [hrec [ha1408 [hcur [ha1784 [hsret [hslice hheap]]]]]]]]]
  wp_steps
  wp_branch hhi
  · have hdk_n : decodeKey cur = none := decodeKey_none_of_hi32 hdv (by simpa using hhi)
    have hres_n : sessDec c.bs = none := by rw [← hdec_eq]; simp [decodeSubmessageLoop, hnle0, hdk_n]
    have hcp : genLoopCost mergeRecordField R.recordFieldP R.errP 0 (fuel + 1) (prev, curr) cur = R.errP := by
      simp [genLoopCost, hnle0, hdk_n]
    have hcs' : genLoopCost mergeRecordField R.recordFieldS R.errS 0 (fuel + 1) (prev, curr) cur = R.errS := by
      simp [genLoopCost, hnle0, hdk_n]
    rw [hcp] at hpa_in hfl_p; rw [hcs'] at hsa_in hfl_s
    iDestruct (R.exit_err_from_heap (paCur := paCur) (saCur := saCur) (by omega) (by omega))
      with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩
    obtain ⟨hpaE, hsaE⟩ := hpaE
    iMod (forget_cursor _ _ _ _) with [hcur] as [ha1776 ha1024]
    iDestruct (p055_u368_split_8_8_32_320 (c.ab 0)) with [ha1408] as [h1408 [h1416 [h1424 h1456]]]
    iMaterialize h1424 as ⟨%t32, %ht32, h1424⟩
    wp_steps; wp_jump
    iDestruct (p055_join_word_tail (key)) with [h1416 h1424] as h40
    iApply (p055_b72_ok c _ (leBytes64 key ++ t32) prev curr paE saE (by simp [ht32])
      (prostKindNonOwning_of_word (leBytes64 key ++ t32) (by simp [ht32]) (k := 4) (by decide) (by decide))
      hres_n (by omega) (by omega)); dsimp only [P055Ctx.errBase]; iFrame
  · wp_steps
    wp_branch hcs
    · have hge6 : 6#64 ≤ key &&& 0x7#64 := by simpa [AtomSep.conditionHolds_CS_subPState] using hcs
      have hdk_n : decodeKey cur = none := decodeKey_none_of_wt_ge6 hdv (by simpa using hhi) hge6
      have hres_n : sessDec c.bs = none := by rw [← hdec_eq]; simp [decodeSubmessageLoop, hnle0, hdk_n]
      have hcp : genLoopCost mergeRecordField R.recordFieldP R.errP 0 (fuel + 1) (prev, curr) cur = R.errP := by
        simp [genLoopCost, hnle0, hdk_n]
      have hcs' : genLoopCost mergeRecordField R.recordFieldS R.errS 0 (fuel + 1) (prev, curr) cur = R.errS := by
        simp [genLoopCost, hnle0, hdk_n]
      rw [hcp] at hpa_in hfl_p; rw [hcs'] at hsa_in hfl_s
      iDestruct (R.exit_err_from_heap (paCur := paCur) (saCur := saCur) (by omega) (by omega))
        with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩
      obtain ⟨hpaE, hsaE⟩ := hpaE
      iMod (forget_cursor _ _ _ _) with [hcur] as [ha1776 ha1024]
      iDestruct (p055_u368_split_8_8_32_320 (c.ab 0)) with [ha1408] as [h1408 [h1416 [h1424 h1456]]]
      iMaterialize h1424 as ⟨%t32, %ht32, h1424⟩
      wp_steps; wp_jump
      iDestruct (p055_join_word_tail ((key &&& 0x7#64))) with [h1416 h1424] as h40
      iApply (p055_b72_ok c _ (leBytes64 (key &&& 0x7#64) ++ t32) prev curr paE saE (by simp [ht32])
        (prostKindNonOwning_of_word (leBytes64 (key &&& 0x7#64) ++ t32) (by simp [ht32]) (k := 3) (by decide) (by decide))
        hres_n (by omega) (by omega)); dsimp only [P055Ctx.errBase]; iFrame
    · have hlt6 : key &&& 0x7#64 < 6#64 := by simpa [AtomSep.conditionHolds_CS_subPState] using hcs
      wp_steps
      wp_branch ht0
      · have hdk_n : decodeKey cur = none := decodeKey_none_of_tag0 hdv (by simpa using hhi) hlt6 (by simpa using ht0)
        have hres_n : sessDec c.bs = none := by rw [← hdec_eq]; simp [decodeSubmessageLoop, hnle0, hdk_n]
        have hcp : genLoopCost mergeRecordField R.recordFieldP R.errP 0 (fuel + 1) (prev, curr) cur = R.errP := by
          simp [genLoopCost, hnle0, hdk_n]
        have hcs' : genLoopCost mergeRecordField R.recordFieldS R.errS 0 (fuel + 1) (prev, curr) cur = R.errS := by
          simp [genLoopCost, hnle0, hdk_n]
        rw [hcp] at hpa_in hfl_p; rw [hcs'] at hsa_in hfl_s
        iDestruct (R.exit_err_from_heap (paCur := paCur) (saCur := saCur) (by omega) (by omega))
          with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩
        obtain ⟨hpaE, hsaE⟩ := hpaE
        iMod (forget_cursor _ _ _ _) with [hcur] as [ha1776 ha1024]
        iDestruct (p055_u368_split_8_40_320 (c.ab 0)) with [ha1408] as [h1408 [h1416 h1456]]
        iMaterialize h1416 as ⟨%t40, %ht40, h1416⟩
        wp_steps; wp_jump
        iApply (p055_b72_ok c _ t40 prev curr paE saE ht40
          (prostKindNonOwning_of_word t40 ht40 (k := 5) (by decide) (by decide))
          hres_n (by omega) (by omega)); dsimp only [P055Ctx.errBase]; iFrame
      · obtain ⟨wt, hwt_eq, htag_eq, htag_pos, htag_29, hdk⟩ :=
          decodeKey_some_of_valid hdv (by simpa using hhi) hlt6 (by simpa using ht0)
        set tag := key.toNat / 8
        have hloop_eq : decodeSubmessageLoop mergeRecordField 0 (fuel + 1) (prev, curr) cur =
            match mergeRecordField (prev, curr) tag wt cur1 with
            | none => none
            | some (st', cur2) => decodeSubmessageLoop mergeRecordField 0 fuel st' cur2 := by
          rw [decodeSubmessageLoop]; simp only [hnle0, ↓reduceIte, hdk]
          cases mergeRecordField (prev, curr) tag wt cur1 <;> rfl
        have hcostP_eq : genLoopCost mergeRecordField R.recordFieldP R.errP 0 (fuel + 1) (prev, curr) cur =
            R.errP + R.recordFieldP (prev, curr) tag wt cur1 +
              match mergeRecordField (prev, curr) tag wt cur1 with
              | none => 0
              | some (st', cur2) => genLoopCost mergeRecordField R.recordFieldP R.errP 0 fuel st' cur2 := by
          rw [genLoopCost]; simp only [hnle0, ↓reduceIte, hdk]
          cases mergeRecordField (prev, curr) tag wt cur1 <;> rfl
        have hcostS_eq : genLoopCost mergeRecordField R.recordFieldS R.errS 0 (fuel + 1) (prev, curr) cur =
            R.errS + R.recordFieldS (prev, curr) tag wt cur1 +
              match mergeRecordField (prev, curr) tag wt cur1 with
              | none => 0
              | some (st', cur2) => genLoopCost mergeRecordField R.recordFieldS R.errS 0 fuel st' cur2 := by
          rw [genLoopCost]; simp only [hnle0, ↓reduceIte, hdk]
          cases mergeRecordField (prev, curr) tag wt cur1 <;> rfl
        have htag_tr : (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)).truncate 32 = BitVec.ofNat 32 tag := by
          rw [htag_eq]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
        wp_steps
        wp_branch htag2
        · have ht2 : tag = 2 := by
            simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at htag2
            have h' := congrArg BitVec.toNat htag2
            rw [htag_tr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                show (2#32 : BitVec 32).toNat = 2 from rfl] at h'; exact h'
          rw [ht2] at hloop_eq hcostP_eq hcostS_eq
          rw [hwt_eq]
          iApply (p055_tag2_b21_ok c wt cur1 prev curr paCur saCur (by omega) hbs_cap hbnd hcur1_le hcur1_drop
            (by rw [hcostP_eq] at hpa_in; omega) (by rw [hcostS_eq] at hsa_in; omega)
            (fun hn => by rw [← hdec_eq, hloop_eq, hn]; rfl)
            (fun hn => by rw [hcostP_eq, hn, Nat.add_zero] at hfl_p; omega)
            (fun hn => by rw [hcostS_eq, hn, Nat.add_zero] at hfl_s; omega)
            (fun valBs bs2 paN saN hs' hle2 hdr2 hpaN hsaN =>
              have hbs2_lt : bs2.length < cur.length := by
                have hmb : mergeBytes wt cur1 = some (valBs, bs2) := by
                  simp only [mergeRecordField] at hs'
                  cases hm : mergeBytes wt cur1 with
                  | none => rw [hm] at hs'; simp at hs'
                  | some q =>
                    rw [hm] at hs'; simp at hs'; rcases hs' with ⟨hv, hbs2⟩
                    exact congrArg some (Prod.ext hv hbs2)
                obtain ⟨k2, _, _, hdrop2⟩ := mergeBytes_some_drop hmb
                have : bs2.length ≤ cur1.length := by rw [hdrop2, List.length_drop]; omega
                omega
              hjoin_b27 (prev ++ [valBs]) curr bs2 paN saN hbs2_lt
                hle2 hdr2 (by simp; omega) (by omega)
                (by rw [hcostP_eq, hs'] at hpa_in; dsimp only at hpa_in; omega)
                (by rw [hcostS_eq, hs'] at hsa_in; dsimp only at hsa_in; omega)
                (by rw [hcostP_eq, hs'] at hfl_p; dsimp only at hfl_p; omega)
                (by rw [hcostS_eq, hs'] at hfl_s; dsimp only at hfl_s; omega)
                (by rw [← hdec_eq, hloop_eq, hs'])))
          dsimp only [P055Ctx.loopState]
          iFrame
        · have hne2 : tag ≠ 2 := fun h => by
            have h2 : (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)).truncate 32 = 2#32 := by
              rw [htag_tr]; exact congrArg (BitVec.ofNat 32) h
            rw [AtomSep.conditionHolds_EQ_subPState, h2] at htag2; simp at htag2
          wp_steps
          wp_branch htag1
          · have hne1 : tag ≠ 1 := fun h => by
              have h1 : (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)).truncate 32 = 1#32 := by
                rw [htag_tr]; exact congrArg (BitVec.ofNat 32) h
              rw [AtomSep.conditionHolds_NE_subPState, h1] at htag1; simp at htag1
            have hmrf_skip : mergeRecordField (prev, curr) tag wt cur1 =
                (skipUnknownAt 100 tag wt cur1).map fun r => ((prev, curr), r) := by
              unfold mergeRecordField; cases ht : tag with
              | zero => rfl
              | succ n => cases n with
                | zero => exact absurd ht hne1
                | succ n => cases n with | zero => exact absurd ht hne2 | succ _ => rfl
            have hrfP_skip : R.recordFieldP (prev, curr) tag wt cur1 = R.errP := by
              unfold RecordDeserEnv.recordFieldP; cases ht : tag with
              | zero => rfl
              | succ n => cases n with
                | zero => exact absurd ht hne1
                | succ n => cases n with | zero => exact absurd ht hne2 | succ _ => rfl
            have hrfS_skip : R.recordFieldS (prev, curr) tag wt cur1 = R.errS := by
              unfold RecordDeserEnv.recordFieldS; cases ht : tag with
              | zero => rfl
              | succ n => cases n with
                | zero => exact absurd ht hne1
                | succ n => cases n with | zero => exact absurd ht hne2 | succ _ => rfl
            have herrP_le : R.errP ≤ paCur := by rw [hcostP_eq] at hpa_in; omega
            have herrS_le : R.errS ≤ saCur := by rw [hcostS_eq] at hsa_in; omega
            iDestruct (Entails.rfl) with [ha0 ha16 hrec ha1408 ha1784 hsret] as hfr
            wp_steps
            v2_call_c (sessDeserSubStack m) 8 g4 g1
              (uSubSkipFieldSpec R.Heap m.Block R.ErrHeap m.mallocStackNeed R.errP R.errS R.err72P R.err72S
                wt tag 100 (c.ab 0 + 1776#64) (c.ab 0 + 1024#64) c.slicePtr c.dqSlice c.bs cur1 paCur saCur)
              (R.sub_skip_field_ok wt tag 100 (c.ab 0 + 1776#64) (c.ab 0 + 1024#64) c.slicePtr c.dqSlice c.bs cur1 paCur saCur)
              stack (dsimp only [uSubSkipFieldSpec]; exact hb.2.2.2.1)
            dsimp only [uSubSkipFieldSpec]
            iSplitL [hcur hslice hheap]
            · have hwt_tr : (key &&& 0x7#64).truncate 8 = BitVec.ofNat 8 wt.toNat := by
                rw [hwt_eq]; apply BitVec.eq_of_toNat_eq; cases wt <;> decide
              have h100_tr : (BitVec.zeroExtend 64 (0x64#32 : BitVec 32)).truncate 32 = BitVec.ofNat 32 100 := by decide
              iSplit; · exact ⟨hwt_tr, htag_tr, rfl, h100_tr, htag_29, by decide, hcur1_le, hcur1_drop,
                hbs_cap, hbnd, herrP_le, herrS_le⟩
              iFrame
            iIntros %r_sk hskPost
            iDestruct hfr as [ha0 ha16 hrec ha1408 ha1784 hsret]
            cases hsk : skipUnknownAt 100 tag wt cur1 with
            | none =>
              dsimp only
              iDestruct hskPost as [%hr_nz [hbp [ha1024 [hslice [herr hheap]]]]]
              have hmrf_n : mergeRecordField (prev, curr) tag wt cur1 = none := by rw [hmrf_skip, hsk]; rfl
              have hres_n : sessDec c.bs = none := by rw [← hdec_eq, hloop_eq, hmrf_n]; rfl
              rw [hcostP_eq, hmrf_n, hrfP_skip, Nat.add_zero] at hpa_in hfl_p
              rw [hcostS_eq, hmrf_n, hrfS_skip, Nat.add_zero] at hsa_in hfl_s
              wp_branch hnz_sk; swap; · exfalso; exact hr_nz (bne_eq_false_iff_eq.mp hnz_sk)
              wp_steps; wp_jump
              iDestruct (R.exit_err_from_tier (t := 0) (errPIn := paCur - R.err72P) (errSIn := saCur - R.err72S)
                (by decide) (by omega) (by omega)) with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩
              obtain ⟨hpaE, hsaE⟩ := hpaE
              iDestruct (prostDecodeErrLe_of_err0 m.Block 4 r_sk) with [herr] as herr
              dsimp only [ptsToU64]
              iApply (p055_b74_ok c r_sk prev curr paE saE hres_n (by omega) (by omega)); dsimp only [P055Ctx.errBase]; iFrame
            | some cur2 =>
              dsimp only
              iDestruct hskPost as [%hskP [hcur2 [hslice hheap]]]
              obtain ⟨hr0, hcur2_le, hcur2_drop⟩ := hskP; subst hr0
              have hmrf_s : mergeRecordField (prev, curr) tag wt cur1 = some ((prev, curr), cur2) := by
                rw [hmrf_skip, hsk]; rfl
              have hcur2_lt : cur2.length < cur.length := by
                have hle1 : cur2.length ≤ cur1.length := by
                  unfold skipUnknownAt at hsk
                  obtain ⟨k2, _, h2⟩ := skipField_some_drop (2 * cur1.length + 2) 100 tag wt cur1 cur2 hsk
                  rw [h2, List.length_drop]; omega
                omega
              wp_branch hnz_sk; · exfalso; simp at hnz_sk
              iApply (hjoin_b27 prev curr cur2 paCur saCur hcur2_lt hcur2_le hcur2_drop
                (by omega) (by omega)
                (by rw [hcostP_eq, hmrf_s] at hpa_in; dsimp only at hpa_in; omega)
                (by rw [hcostS_eq, hmrf_s] at hsa_in; dsimp only at hsa_in; omega)
                (by rw [hcostP_eq, hmrf_s] at hfl_p; dsimp only at hfl_p; omega)
                (by rw [hcostS_eq, hmrf_s] at hfl_s; dsimp only at hfl_s; omega)
                (by rw [← hdec_eq, hloop_eq, hmrf_s]))
              dsimp only [P055Ctx.loopState]
              iFrame
          · have ht1 : tag = 1 := by
              simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at htag1
              have h' := congrArg BitVec.toNat htag1
              rw [htag_tr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                  show (1#32 : BitVec 32).toNat = 1 from rfl] at h'; exact h'
            rw [ht1] at hloop_eq hcostP_eq hcostS_eq
            rw [hwt_eq]
            iApply (p055_tag1_b15_ok c wt cur1 prev curr paCur saCur hbs_fc hbnd hcur1_le hcur1_drop
              (by omega) (by rw [hcostP_eq] at hpa_in; omega) (by rw [hcostS_eq] at hsa_in; omega)
              (fun hn => by rw [← hdec_eq, hloop_eq, hn]; rfl)
              (fun hn => by rw [hcostP_eq, hn, Nat.add_zero] at hfl_p; omega)
              (fun hn => by rw [hcostS_eq, hn, Nat.add_zero] at hfl_s; omega)
              (fun sd' bs2 paN saN hs' hle2 hdr2 hss2 hpaN hsaN =>
                have hbs2_lt : bs2.length < cur.length := by
                  simp only [mergeRecordField, mergeLengthDelimited] at hs'
                  cases hwt : wt <;> simp [hwt] at hs'
                  cases hdv1 : decodeVarint cur1 with
                  | none => simp [hdv1] at hs'
                  | some q1 =>
                    rcases q1 with ⟨sl1, c2⟩; simp only [hdv1] at hs'
                    split at hs'
                    · simp at hs'
                    · cases hdl : decodeSubmessageLoop (mergeSessionStructureField 99) (c2.length - sl1.toNat)
                        (c2.length + 1) (curr.getD emptySessionData) c2 with
                      | none => simp [hdl] at hs'
                      | some q2 =>
                        rcases q2 with ⟨sd2, r2⟩; simp only [hdl, Option.some.injEq, Prod.mk.injEq] at hs'
                        obtain ⟨_, hr2⟩ := hs'; subst hr2
                        have hr2_len := decodeSubmessageLoop_len_eq (mergeSessionStructureField 99)
                          (c2.length - sl1.toNat) (c2.length + 1) (curr.getD emptySessionData) sd2 c2 r2 hdl
                        obtain ⟨_, hc2_lt, _⟩ := decodeVarint_len_drop hdv1
                        omega
                hjoin_b27 prev (some sd') bs2 paN saN hbs2_lt hle2 hdr2 (by omega)
                  (by dsimp only [Option.getD]; omega)
                  (by rw [hcostP_eq, hs'] at hpa_in; dsimp only at hpa_in; omega)
                  (by rw [hcostS_eq, hs'] at hsa_in; dsimp only at hsa_in; omega)
                  (by rw [hcostP_eq, hs'] at hfl_p; dsimp only at hfl_p; omega)
                  (by rw [hcostS_eq, hs'] at hfl_s; dsimp only at hfl_s; omega)
                  (by rw [← hdec_eq, hloop_eq, hs'])))
            dsimp only [P055Ctx.loopState]
            iFrame

private theorem p055_outer_loop_b2_ok
    (hbs_fc : c.bs.length ≤ FILE_CAP) (hbnd : c.slicePtr.toNat + c.bs.length ≤ 2 ^ 64) :
    ∀ (fuel : Nat) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
      (cur : List (BitVec 8)) (paCur saCur : Nat),
      cur ≠ [] → cur.length < fuel →
      cur.length ≤ c.bs.length → cur = c.bs.drop (c.bs.length - cur.length) →
      prev.length + cur.length ≤ FILE_CAP →
      ssMaxVecLen (curr.getD emptySessionData) + cur.length ≤ FILE_CAP →
      genLoopCost mergeRecordField R.recordFieldP R.errP 0 fuel (prev, curr) cur ≤ paCur →
      genLoopCost mergeRecordField R.recordFieldS R.errS 0 fuel (prev, curr) cur ≤ saCur →
      R.floorP ≤ paCur - genLoopCost mergeRecordField R.recordFieldP R.errP 0 fuel (prev, curr) cur →
      R.floorS ≤ saCur - genLoopCost mergeRecordField R.recordFieldS R.errS 0 fuel (prev, curr) cur →
      (decodeSubmessageLoop mergeRecordField 0 fuel (prev, curr) cur).map Prod.fst = sessDec c.bs →
      c.loopState prev curr cur paCur saCur ⊢
      c.wp 2 [.i64 (c.ab 0 + 1024#64), .i64 (BitVec.ofNat 64 cur.length), .i64 (c.ab 0 + 1032#64),
            .i64 c.sretPtr, .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64] := by
  have hb := sessDeserSubStack_bounds m
  have hbs_cap : c.bs.length ≤ PROTO_LEN_CAP := by unfold FILE_CAP at hbs_fc; unfold PROTO_LEN_CAP; omega
  have hbs64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  have hb1408_24 : (c.ab 0 + 1408#64).toNat + 24 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  have h1024_16 : (c.ab 0 + 1024#64).toNat + 16 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  have h1776_8 : (c.ab 0 + 1776#64).toNat + 8 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ hlt; omega
  | succ fuel ih =>
    intro prev curr cur paCur saCur hcur_ne hlt_f hcur_le hcur_drop hprev_fc hss_fc hpa_in hsa_in hfl_p hfl_s hdec_eq
    have hnle0 : ¬ cur.length ≤ 0 := by have := List.length_pos_of_ne_nil hcur_ne; omega
    have herrP_le : R.errP ≤ paCur := by
      cases hdk : decodeKey cur <;> simp only [genLoopCost, hnle0, hdk, ↓reduceIte] at hpa_in <;> omega
    have herrS_le : R.errS ≤ saCur := by
      cases hdk : decodeKey cur <;> simp only [genLoopCost, hnle0, hdk, ↓reduceIte] at hsa_in <;> omega
    have hjoin_b27 : ∀ (prev' : List (List (BitVec 8))) (curr' : Option ProtoSessionData)
        (cur' : List (BitVec 8)) (pa' sa' : Nat),
        cur'.length < cur.length → cur'.length ≤ c.bs.length →
        cur' = c.bs.drop (c.bs.length - cur'.length) →
        prev'.length + cur'.length ≤ FILE_CAP →
        ssMaxVecLen (curr'.getD emptySessionData) + cur'.length ≤ FILE_CAP →
        genLoopCost mergeRecordField R.recordFieldP R.errP 0 fuel (prev', curr') cur' ≤ pa' →
        genLoopCost mergeRecordField R.recordFieldS R.errS 0 fuel (prev', curr') cur' ≤ sa' →
        R.floorP ≤ pa' - genLoopCost mergeRecordField R.recordFieldP R.errP 0 fuel (prev', curr') cur' →
        R.floorS ≤ sa' - genLoopCost mergeRecordField R.recordFieldS R.errS 0 fuel (prev', curr') cur' →
        (decodeSubmessageLoop mergeRecordField 0 fuel (prev', curr') cur').map Prod.fst = sessDec c.bs →
        c.loopState prev' curr' cur' pa' sa' ⊢
        c.wp 27 [.i64 c.sretPtr, .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64] := by
      intro prev' curr' cur' pa' sa' hlt' hle' hdrop' hp' hss' hpa' hsa' hflp' hfls' hdec'
      dsimp only [P055Ctx.wp, P055Ctx.loopState]
      iStart as [#hctx [ha0 [ha16 [hrec [ha1408 [hcur [ha1784 [hsret [hslice hheap]]]]]]]]]
      dsimp only [P055Ctx.cur, ProstBufCursorOwn, ptsToU64]
      iDestruct hcur as [%hcurP' [hbp [hs0 hs1]]]
      obtain ⟨_, _, hcur'_bnd⟩ := hcurP'
      rw [show (c.ab 0 + 1024#64) + 8#64 = c.ab 0 + 1032#64 by bv_omega]
      wp_steps
      rw [show BitVec.ofNat 64 (1808 + 18446744073709551584) = 1776#64 from rfl]
      wp_steps
      rw [show BitVec.ofNat 64 (1024 + 8) = 1032#64 from rfl]
      wp_branch hnz
      · have hne' : cur' ≠ [] := fun h => by subst h; simp at hnz
        iDestruct (p055_pack_cursor h1776_8 h1024_16 hcur'_bnd) with [hbp hs0 hs1] as hcur
        iApply (ih prev' curr' cur' pa' sa' hne' (by omega) hle' hdrop' hp' hss' hpa' hsa' hflp' hfls' hdec'); dsimp only [P055Ctx.loopState]; iFrame
      · have hnil' : cur' = [] := List.eq_nil_of_length_eq_zero (by
          have ht := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hnz)
          rwa [ofNat64_toNat (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at ht)
        subst hnil'
        have hres_ok : sessDec c.bs = some (prev', curr') := by
          rw [← hdec']; cases fuel with | zero => omega | succ _ => rfl
        have hcp0 : genLoopCost mergeRecordField R.recordFieldP R.errP 0 fuel (prev', curr') [] = 0 := by
          cases fuel with | zero => omega | succ _ => rfl
        have hcs0 : genLoopCost mergeRecordField R.recordFieldS R.errS 0 fuel (prev', curr') [] = 0 := by
          cases fuel with | zero => omega | succ _ => rfl
        rw [hcp0, Nat.sub_zero] at hflp'; rw [hcs0, Nat.sub_zero] at hfls'
        wp_jump
        iMod (p055_forget_slice16 (c.ab 0) _ _) with [hs0 hs1] as ha1024
        iApply (p055_b86_ok c prev' curr' pa' sa' hres_ok hflp' hfls'); iFrame
    have hjoin_b10 : ∀ (key : BitVec 64) (cur1 : List (BitVec 8)),
        decodeVarint cur = some (key, cur1) → cur1.length < cur.length →
        cur1.length ≤ c.bs.length → cur1 = c.bs.drop (c.bs.length - cur1.length) →
        c.loopState prev curr cur1 paCur saCur ⊢
        c.wp 10 [.i64 key, .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 c.sretPtr, .i64 24#64] :=
      fun key cur1 hdv hlt1 hle1 hdrop1 =>
        p055_outer_key_b10_ok c fuel prev curr cur cur1 key paCur saCur hbs_fc hbnd hnle0 hlt_f hcur_le hcur_drop
          hprev_fc hss_fc hdv hlt1 hle1 hdrop1 hpa_in hsa_in hfl_p hfl_s hdec_eq hjoin_b27
    have hjoin_b6 : (11 ≤ cur.length ∨ (cur.getLast hcur_ne).getLsbD 7 = false) →
        (□ ctx ∗ (ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
          ptsToUninit (c.ab 0 + 16#64) 1008 ∗
          SessionRecordRawOwn m.Block (c.ab 0 + 1040#64) .full prev curr ∗
          ptsToUninit (c.ab 0 + 1408#64) 368 ∗
          ptsTo (c.ab 0 + 1776#64) .full (leBytes64 (c.ab 0 + 1024#64)) ∗
          ptsTo (c.ab 0 + 1024#64) .full (leBytes64 (c.slicePtr + BitVec.ofNat 64 (c.bs.length - cur.length))) ∗
          ptsTo (c.ab 0 + 1032#64) .full (leBytes64 (BitVec.ofNat 64 cur.length)) ∗
          ptsToUninit (c.ab 0 + 1784#64) 24 ∗
          ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ R.Heap paCur saCur)) ⊢
        c.wp 6 [.i64 (c.slicePtr + BitVec.ofNat 64 (c.bs.length - cur.length)), .i64 (BitVec.ofNat 64 cur.length),
              .i64 (c.ab 0 + 1032#64), .i64 (c.ab 0 + 1024#64), .i64 c.sretPtr,
              .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64] := by
      intro hcond
      dsimp only [P055Ctx.wp]
      iStart as [#hctx [ha0 [ha16 [hrec [ha1408 [hbp [hs0 [hs1 [ha1784 [hsret [hslice hheap]]]]]]]]]]]
      p055_varint_slice cur hcur_ne hcur_le hcur_drop (
        have hdk_n : decodeKey cur = none := by simp [decodeKey, hdv]
        have hres_n : sessDec c.bs = none := by rw [← hdec_eq]; simp [decodeSubmessageLoop, hnle0, hdk_n]
        have hcp : genLoopCost mergeRecordField R.recordFieldP R.errP 0 (fuel + 1) (prev, curr) cur = R.errP := by
          simp [genLoopCost, hnle0, hdk_n]
        have hcs' : genLoopCost mergeRecordField R.recordFieldS R.errS 0 (fuel + 1) (prev, curr) cur = R.errS := by
          simp [genLoopCost, hnle0, hdk_n]
        rw [hcp] at hpa_in hfl_p; rw [hcs'] at hsa_in hfl_s
        wp_branch hb0; swap; · exfalso; simp at hb0
        iDestruct (R.exit_err_from_tier (t := 0) (errPIn := paCur - R.err72P) (errSIn := saCur - R.err72S)
          (by decide) (by omega) (by omega)) with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩
        obtain ⟨hpaE, hsaE⟩ := hpaE
        iMod (p055_forget_slice16 (c.ab 0) _ _) with [hs0 hs1] as ha1024
        iDestruct (prostDecodeErrLe_of_err0 m.Block 4 errBox) with [herr] as herr
        iApply (p055_b88_ok c errBox pad8 prev curr paE saE hpad8 hres_n (by omega) (by omega)); dsimp only [P055Ctx.errBase]; iFrame
      ) (
        wp_steps; wp_jump; wp_steps; wp_jump
      ) (
        iDestruct (p055_pack_cursor h1776_8 h1024_16 hcurN_bnd) with [hbp hs0 hs1] as hcur
        iApply (hjoin_b10 vOut curNext hdv hcurN_lt hcurN_le hcurN_drop); dsimp only [P055Ctx.loopState]; iFrame
      )
    dsimp only [P055Ctx.wp, P055Ctx.loopState]
    iStart as [#hctx [ha0 [ha16 [hrec [ha1408 [hcur [ha1784 [hsret [hslice hheap]]]]]]]]]
    dsimp only [P055Ctx.cur, ProstBufCursorOwn, ptsToU64]
    iDestruct hcur as [%hcurP [hbp [hs0 hs1]]]
    obtain ⟨_, _, hcur_bnd⟩ := hcurP
    rw [show (c.ab 0 + 1024#64) + 8#64 = c.ab 0 + 1032#64 by bv_omega]
    rcases cur with _ | ⟨b0, rest⟩
    · exact absurd rfl hcur_ne
    p055_varint_3path hjoin_b6 hcur_ne hcur_le hcur_drop hcur_bnd (
      have hdk_n : decodeKey (b0 :: rest) = none := by simp [decodeKey, hdv]
      have hres_n : sessDec c.bs = none := by rw [← hdec_eq]; simp [decodeSubmessageLoop, hdk_n]
      have hcp : genLoopCost mergeRecordField R.recordFieldP R.errP 0 (fuel + 1) (prev, curr) (b0 :: rest) = R.errP := by
        simp [genLoopCost, hdk_n]
      have hcs' : genLoopCost mergeRecordField R.recordFieldS R.errS 0 (fuel + 1) (prev, curr) (b0 :: rest) = R.errS := by
        simp [genLoopCost, hdk_n]
      rw [hcp] at hpa_in hfl_p; rw [hcs'] at hsa_in hfl_s
      wp_branch hb0; · exfalso; simp at hb0
      wp_jump
      iDestruct (R.exit_err_from_tier (t := 0) (errPIn := paCur - R.err72P) (errSIn := saCur - R.err72S)
        (by decide) (by omega) (by omega)) with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩
      obtain ⟨hpaE, hsaE⟩ := hpaE
      iMod (forget_sliceRef _ _ _) with [hsl] as ha1024
      iDestruct (prostDecodeErrLe_of_err0 m.Block 4 v1) with [herr] as herr
      dsimp only [ptsToU64]
      iApply (p055_b74_ok c v1 prev curr paE saE hres_n (by omega) (by omega)); dsimp only [P055Ctx.errBase]; iFrame
    ) (
      iApply (hjoin_b10 vOut curNext hdv hcurN_lt hcurN_le hcurN_drop); dsimp only [P055Ctx.loopState]; iFrame
    ) (
      wp_steps; wp_jump; wp_steps; wp_jump
    ) (
      iDestruct (p055_pack_cursor h1776_8 h1024_16 hr_bnd) with [hbp hs0 hs1] as hcur
      iApply (hjoin_b10 (b0.signExtend 64) rest hdv (by simp) hr_le hr_drop); dsimp only [P055Ctx.loopState]; iFrame
    )

/-! ## 7. Non-Empty Entry & Public Exports (`P055`) -/

private theorem p055_nonempty_b0_ok (pa0 sa0 : Nat)
    (hbs_ne : c.bs ≠ []) (hbs_fc : c.bs.length ≤ FILE_CAP)
    (hbnd : c.slicePtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hpa0 : R.recordDecodeP c.bs ≤ pa0) (hsa0 : R.recordDecodeS c.bs ≤ sa0)
    (hflp : R.floorP ≤ pa0 - R.recordDecodeP c.bs) (hfls : R.floorS ≤ sa0 - R.recordDecodeS c.bs) :
    (□ ctx ∗ ((ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ R.Heap pa0 sa0) ∗
      ptsToUninit (c.ab 0) 1808)) ⊢
    c.wp 0 [.i64 c.sretPtr, .i64 c.slicePtr, .i64 (BitVec.ofNat 64 c.bs.length)] := by
  have hbs_cap : c.bs.length ≤ PROTO_LEN_CAP := by unfold FILE_CAP at hbs_fc; unfold PROTO_LEN_CAP; omega
  have hbs64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have h1776_8 : (c.ab 0 + 1776#64).toNat + 8 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  have h1024_16 : (c.ab 0 + 1024#64).toNat + 16 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  have h1064_344 : (c.ab 0 + 1064#64).toNat + 344 ≤ 2 ^ 64 := p055_ab0_off_bound c.hab (by omega)
  have ⟨_, _, _, h1040_24, h1040_368⟩ := p055_ab0_1040_props c.hab
  dsimp only [P055Ctx.wp]
  iStart as [#hctx [[hsret [hslice hheap]] hab0]]
  iDestruct (Entails.trans c.hro (cst16_off250_extract c.hpl)) with [#hctx] as h250
  iDestruct (show ptsToUninit (c.ab 0) 1808 ⊢
      ptsToUninit (c.ab 0) 8 ∗ ptsToUninit (c.ab 0 + 8#64) 8 ∗
      ptsToUninit (c.ab 0 + 16#64) 1008 ∗
      ptsToUninit (c.ab 0 + 1024#64) 8 ∗ ptsToUninit (c.ab 0 + 1032#64) 8 ∗
      ptsToUninit (c.ab 0 + 1040#64) 8 ∗ ptsToUninit (c.ab 0 + 1048#64) 8 ∗
      ptsToUninit (c.ab 0 + 1056#64) 16 ∗ ptsToUninit (c.ab 0 + 1072#64) 336 ∗
      ptsToUninit (c.ab 0 + 1408#64) 368 ∗
      ptsToUninit (c.ab 0 + 1776#64) 8 ∗ ptsToUninit (c.ab 0 + 1784#64) 24 by
    exact Entails.of_eq (by symm; close_uninit_split))
    with [hab0] as [u0 [u8 [u16 [u1024 [u1032 [u1040 [u1048 [u1056 [u1072 [u1408 [u1776 u1784]]]]]]]]]]]
  iDestruct (Entails.rfl) with [u16 u1072 u1408 u1784 hsret hslice hheap] as hfr
  generalize hraw250 : cst16_off250Atom.bytes = raw250
  have hraw250_len : raw250.length = 16 := by rw [← hraw250]; decide
  wp_steps
  rw [show (p055Cfg pl (sessDeserSubStack m)).symAddr 12 = pl.atomAddr cst16_off250AtomId from by
    dsimp only [p055Cfg, VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs, sessionRecordDeserMachCFG]; exact BitVec.add_zero _]
  wp_step
  generalize hw250 : word128OfBytesLE raw250 0 = w250
  iClear h250
  wp_step; wp_step; wp_step
  iDestruct (show (ptsTo (c.ab 0) .full (leBytes64 0#64) ∗ ptsToUninit (c.ab 0 + 8#64) 8) ⊢
      |==> ptsToUninit (c.ab 0) 16 by
    iStart as [x0 x8]; iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [x0] as u0
    iModIntro
    iApply (show (ptsToUninit (c.ab 0) 8 ∗ ptsToUninit (c.ab 0 + 8#64) 8) ⊢ ptsToUninit (c.ab 0) 16 by
      exact Entails.of_eq (by close_uninit_split))
    iFrame) with [u0 u8] as >u0_16
  wp_steps
  rw [show BitVec.ofNat 64 (1808 + 18446744073709551584) = 1776#64 from rfl]
  wp_steps
  subst hw250; subst hraw250
  iDestruct hfr as [u16 u1072 u1408 u1784 hsret hslice hheap]
  wp_branch hlen0
  · exfalso
    have ht := congrArg BitVec.toNat (beq_iff_eq.mp hlen0)
    rw [ofNat64_toNat (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
    exact hbs_ne (List.eq_nil_of_length_eq_zero ht)
  · wp_steps; wp_jump
    iDestruct (Entails.of_eq (ptsTo_u128_cst250_eq_pair64 (c.ab 0 + 1056#64))) with [u1056] as [u1056a u1064a]
    rw [show (c.ab 0 + 1056#64) + 8#64 = c.ab 0 + 1064#64 by bv_omega]
    iMaterialize u1072 as ⟨%t336, %ht336, h1072⟩
    iDestruct (show (ptsTo (c.ab 0 + 1040#64) .full (leBytes64 0#64) ∗
        ptsTo (c.ab 0 + 1048#64) .full (leBytes64 (BitVec.zeroExtend 64 (8#32 : BitVec 32))) ∗
        ptsTo (c.ab 0 + 1056#64) .full (leBytes64 0#64) ∗
        ptsTo (c.ab 0 + 1064#64) .full (leBytes64 vecNoneNicheWord) ∗
        ptsTo (c.ab 0 + 1072#64) .full t336) ⊢
        SessionRecordRawOwn m.Block (c.ab 0 + 1040#64) .full [] none by
      dsimp only [SessionRecordRawOwn, RustVecVecU8Own, OptSessionStructureOwn, ptsToU64]
      iStart as [x0 [x1 [x2 [x3 x4]]]]
      iSplit; · exact h1040_368
      iSplitR [x3 x4]
      · iExists 0, 8#64; simp only [↓reduceIte, List.length_nil]
        iSplit; · exact ⟨h1040_24, Nat.le_refl _, by decide, by decide, by decide, by decide, by decide⟩
        rw [show (c.ab 0 + 1040#64) + 8#64 = c.ab 0 + 1048#64 by bv_omega,
            show (c.ab 0 + 1040#64) + 16#64 = c.ab 0 + 1056#64 by bv_omega,
            show BitVec.zeroExtend 64 (8#32 : BitVec 32) = 8#64 from rfl]; iFrame
      · rw [show (c.ab 0 + 1040#64) + 0x18#64 = c.ab 0 + 1064#64 by bv_omega,
            show (c.ab 0 + 1064#64) + 8#64 = c.ab 0 + 1072#64 by bv_omega]
        iExists t336; iSplit; · exact ⟨h1064_344, ht336⟩
        iFrame)
      with [u1040 u1048 u1056a u1064a h1072] as hrec0
    iDestruct (show (ptsTo (c.ab 0 + 1776#64) .full (leBytes64 (c.ab 0 + 1024#64)) ∗
        ptsTo (c.ab 0 + 1024#64) .full (leBytes64 c.slicePtr) ∗
        ptsTo (c.ab 0 + 1032#64) .full (leBytes64 (BitVec.ofNat 64 c.bs.length))) ⊢
        ProstBufCursorOwn (c.ab 0 + 1776#64) (c.ab 0 + 1024#64)
          (c.slicePtr + BitVec.ofNat 64 (c.bs.length - c.bs.length)) c.bs by
      dsimp only [P055Ctx.cur, ProstBufCursorOwn, ptsToU64]
      simp only [Nat.sub_self, BitVec.add_zero]
      rw [show (c.ab 0 + 1024#64) + 8#64 = c.ab 0 + 1032#64 by bv_omega]
      iStart as [a [b d]]; iSplit; · exact ⟨h1776_8, h1024_16, hbnd⟩
      iFrame) with [u1776 u1024 u1032] as hcur0
    simp only [show BitVec.zeroExtend 64 (1#32 : BitVec 32) = 1#64 from rfl,
      show BitVec.zeroExtend 64 (8#32 : BitVec 32) = 8#64 from rfl,
      show BitVec.zeroExtend 64 (24#32 : BitVec 32) = 24#64 from rfl]
    iApply (p055_outer_loop_b2_ok c hbs_fc hbnd (c.bs.length + 1) [] none c.bs pa0 sa0
      hbs_ne (by omega) (Nat.le_refl _) (by simp)
      (by simp; exact hbs_fc) (by change 0 + c.bs.length ≤ FILE_CAP; omega)
      hpa0 hsa0 hflp hfls rfl)
    dsimp only [P055Ctx.loopState]
    iFrame

end P055Proofs2

private theorem p055_nonempty_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {physOut slotsOut : Nat} (R : RecordDeserEnv onExit pl ctx m physOut slotsOut)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (b0 : BitVec 8) (rest : List (BitVec 8))
    (pa0 sa0 : Nat)
    (hpa0 : R.recordDecodeP (b0 :: rest) ≤ pa0) (hsa0 : R.recordDecodeS (b0 :: rest) ≤ sa0)
    (hflp : R.floorP ≤ pa0 - R.recordDecodeP (b0 :: rest))
    (hfls : R.floorS ≤ sa0 - R.recordDecodeS (b0 :: rest))
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr sessionRecordDeserializeAtom.id) ctx
      (p055NonemptySpec m R sretPtr slicePtr dqSlice (b0 :: rest) pa0 sa0) := by
  let bs := b0 :: rest
  have hb := sessDeserSubStack_bounds m
  have hcode : ctx ⊢ CodeAtomLoaded sessionRecordDeserializeAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded sessionRecordDeserializeAtom pl :=
    Entails.trans (AtomSep.affine_elim ctx)
      (atomVeneersLoaded_of_noVeneers (fun off => hpl.no_veneers sessionRecordDeserializeAtom.id off))
  let callSpec : CallSpec :=
    { sig := { argLocs := gs2, retLocs := g0, stackNeed := sessDeserStackNeed m }
      pre := fun args =>
        ⌜CallSpec.a64 args 0 = sretPtr ∧ CallSpec.a64 args 1 = slicePtr ∧
          CallSpec.a64 args 2 = BitVec.ofNat 64 bs.length ∧
          sretPtr.toNat + 368 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
          bs.length ≤ FILE_CAP ∧ bs ≠ [] ∧
          R.recordDecodeP bs ≤ pa0 ∧ R.recordDecodeS bs ≤ sa0 ∧
          R.floorP ≤ pa0 - R.recordDecodeP bs ∧ R.floorS ≤ sa0 - R.recordDecodeS bs⌝ ∗
        ptsToUninit sretPtr 368 ∗ ptsTo slicePtr dqSlice bs ∗ R.Heap pa0 sa0
      post := fun _ _ => p055TailPost m sretPtr slicePtr dqSlice bs physOut slotsOut [] }
  have habi : AbiCallOk onExit (pl.atomAddr sessionRecordDeserializeAtom.id) ctx callSpec.toAbiSpec := by
    refine p055_lift_v2_mod16 (sessDeserSubStack m) callSpec hcode hven rfl rfl rfl hb.1.symm
      (by have := hb.2.1; omega) fun ab a0 a1 a2 hab => ?_
    dsimp only [callSpec, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    iStart as [#hctx [[%hpre [hsret [hslice hheap]]] hab0]]
    obtain ⟨ha0_eq, ha1_eq, ha2_eq, hsret368, hbnd, hbs_fc, hbs_ne, _, _, _, _⟩ := hpre
    subst ha0_eq ha1_eq ha2_eq
    let c : P055Ctx (ctx := ctx) m R :=
      { ab, hab, sretPtr := a0, slicePtr := a1, dqSlice, bs, hsret368, hpl, halloc, hro, hrt, hm }
    iApply (p055_nonempty_b0_ok c pa0 sa0 hbs_ne hbs_fc hbnd hpa0 hsa0 hflp hfls)
    iFrame
  exact AbiCallOk.conseq (Nat.le_refl _) (fun rb => by
    dsimp only [CallSpec.toAbiSpec, callSpec, p055NonemptySpec, CallSig.readArgs,
      CallSpec.a64, CallSpec.listGetD, AbiVal.as64, gs2, List.map, RegLoc.read]
    exact Entails.rfl) (fun _ _ => by
    dsimp only [CallSpec.toAbiSpec, callSpec, p055NonemptySpec, p055TailPost]
    exact Entails.rfl) habi

public section

theorem session_record_deserialize_unified_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail codecPhys codecSlots : Nat)
    (hEnter : ∀ (b0 : BitVec 8) (rest : List (BitVec 8)) (pc : BitVec 64) (P F : SepProp)
        (post : BitVec 64 → SepProp),
      bs = b0 :: rest → bs.length ≤ FILE_CAP →
      codecPhys ≤ physAvail → codecSlots ≤ slotsAvail →
      (P ⊢ m.Heap physAvail slotsAvail ∗ F) →
      (∀ (R : RecordDeserEnv onExit pl ctx m (physAvail - codecPhys) (slotsAvail - codecSlots))
         (pa0 sa0 : Nat),
        R.recordDecodeP bs ≤ pa0 → R.recordDecodeS bs ≤ sa0 →
        R.floorP ≤ pa0 - R.recordDecodeP bs → R.floorS ≤ sa0 - R.recordDecodeS bs →
        Reaches onExit pc (R.Heap pa0 sa0 ∗ F) post) →
      Reaches onExit pc P post)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr sessionRecordDeserializeAtom.id) ctx
      (sessionRecordDeserializeSpec m sessDec sretPtr slicePtr dqSlice bs
        physAvail slotsAvail codecPhys codecSlots) := by
  rcases bs with _ | ⟨b0, rest⟩
  · exact p055_empty_atom_ok m sretPtr slicePtr dqSlice physAvail slotsAvail codecPhys codecSlots
      hpl hsess hro hrt
  · apply AbiCallOk.of_exact_stack; intro rb0 hsp0
    refine Reaches.mono_pre (P' :=
      ⌜rb0.x8 = sretPtr ∧ rb0.x0 = slicePtr ∧ rb0.x1 = BitVec.ofNat 64 (b0 :: rest).length ∧
        sretPtr.toNat + 368 ≤ 2 ^ 64 ∧ slicePtr.toNat + (b0 :: rest).length ≤ 2 ^ 64 ∧
        (b0 :: rest).length ≤ FILE_CAP ∧ codecPhys ≤ physAvail ∧ codecSlots ≤ slotsAvail⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (sessDeserStackNeed m) ∗
        ptsToUninit sretPtr 368 ∗ ptsTo slicePtr dqSlice (b0 :: rest) ∗ m.Heap physAvail slotsAvail))
      (by dsimp only [sessionRecordDeserializeSpec, sessDeserStackNeed]; sep_perm) ?_
    refine Reaches.pure_left fun ⟨hsret_eq, hslice_eq, hlen_eq, hsret368, hbnd, hbs_fc, hpa_in, hsa_in⟩ => ?_
    refine hEnter b0 rest (pl.atomAddr sessionRecordDeserializeAtom.id) _ _ _ rfl hbs_fc hpa_in hsa_in
      (by sep_perm) fun R pa0 sa0 hpa0 hsa0 hflp hfls => ?_
    have hok := p055_nonempty_atom_ok m R sretPtr slicePtr dqSlice b0 rest pa0 sa0
      hpa0 hsa0 hflp hfls hpl halloc hsess hro hrt hm
    have hreach := hok rb0 (sessDeserStackNeed m) hsp0 (Nat.le_refl _)
    exact Reaches.mono_pre (by
      dsimp only [p055NonemptySpec]
      rw [pure_eq_emp ⟨hsret_eq, hslice_eq, hlen_eq, hsret368, hbnd, hbs_fc, by simp, hpa0, hsa0, hflp, hfls⟩,
          emp_sepConj]
      sep_perm) hreach

theorem session_record_deserialize_gen_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {ssPhys ssSlots : ProtoSessionData → Nat → WireType → List (BitVec 8) → Nat}
    {bPhys : Nat → Nat} {bSlots : Nat} {gPhys gSlots : Nat → Nat}
    (rc : RecordDeserCodecs onExit pl ctx m ssPhys ssSlots bPhys bSlots gPhys gSlots)
    (hb72_p : ∀ n, mallocPhysCost 72 ≤ bPhys n)
    (hb72_s : mallocSlotsCost 72 ≤ bSlots)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail codecPhys codecSlots : Nat)
    (hcp : recordDecodeGenPhys ssPhys bPhys gPhys bs ≤ codecPhys)
    (hcs : recordDecodeGenSlots ssSlots bSlots gSlots bs ≤ codecSlots)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr sessionRecordDeserializeAtom.id) ctx
      (sessionRecordDeserializeSpec m sessDec sretPtr slicePtr dqSlice bs
        physAvail slotsAvail codecPhys codecSlots) :=
  session_record_deserialize_unified_atom_ok m sretPtr slicePtr dqSlice bs
    physAvail slotsAvail codecPhys codecSlots
    (fun _ _ _ _ _ _ _ _ hpa_in hsa_in hex hk =>
      let R := RecordDeserEnv.ofCodecs m rc hb72_p hb72_s
        (physAvail - codecPhys) (slotsAvail - codecSlots)
      have hH := ofCodecs_Heap m rc hb72_p hb72_s (physAvail - codecPhys) (slotsAvail - codecSlots)
      have hfp := ofCodecs_floorP m rc hb72_p hb72_s (physAvail - codecPhys) (slotsAvail - codecSlots)
      have hfs := ofCodecs_floorS m rc hb72_p hb72_s (physAvail - codecPhys) (slotsAvail - codecSlots)
      have hdp := ofCodecs_recordDecodeP_eq m rc hb72_p hb72_s
        (physAvail - codecPhys) (slotsAvail - codecSlots) bs
      have hds := ofCodecs_recordDecodeS_eq m rc hb72_p hb72_s
        (physAvail - codecPhys) (slotsAvail - codecSlots) bs
      Reaches.mono_pre (by rw [hH]; exact hex)
        (hk R physAvail slotsAvail
          (by rw [hdp]; exact Nat.le_trans hcp hpa_in)
          (by rw [hds]; exact Nat.le_trans hcs hsa_in)
          (by rw [hfp, hdp]; exact Nat.sub_le_sub_left hcp physAvail)
          (by rw [hfs, hds]; exact Nat.sub_le_sub_left hcs slotsAvail)))
    hpl halloc hsess hro hrt hm

theorem session_record_deserialize_gen_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {ssPhys ssSlots : ProtoSessionData → Nat → WireType → List (BitVec 8) → Nat}
    {bPhys : Nat → Nat} {bSlots : Nat} {gPhys gSlots : Nat → Nat}
    (rc : RecordDeserCodecs onExit pl ctx m ssPhys ssSlots bPhys bSlots gPhys gSlots)
    (hb72_p : ∀ n, mallocPhysCost 72 ≤ bPhys n)
    (hb72_s : mallocSlotsCost 72 ≤ bSlots)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail codecPhys codecSlots : Nat)
    (hcp : recordDecodeGenPhys ssPhys bPhys gPhys bs ≤ codecPhys)
    (hcs : recordDecodeGenSlots ssSlots bSlots gSlots bs ≤ codecSlots)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr sessionRecordDeserializeSym) ctx
      (sessionRecordDeserializeSpec m sessDec sretPtr slicePtr dqSlice bs
        physAvail slotsAvail codecPhys codecSlots) := by
  unfold sessionRecordDeserializeSym; rw [hpl.sym_29]
  exact session_record_deserialize_gen_atom_ok m rc hb72_p hb72_s sretPtr slicePtr dqSlice bs
    physAvail slotsAvail codecPhys codecSlots hcp hcs hpl halloc hsess hro hrt hm

theorem recordDecodeGenPhys_stateless_eq (bs : List (BitVec 8)) :
    recordDecodeGenPhys (ssMergeFieldPhys 99) bytesFieldPhys grow24Phys bs =
      recordDecodePhys bs := by
  have hf : recordFieldGenPhys (ssMergeFieldPhys 99) bytesFieldPhys grow24Phys =
      recordFieldPhys := by funext st tag wt b; rfl
  unfold recordDecodeGenPhys recordDecodePhys; rw [hf]

theorem recordDecodeGenSlots_stateless_eq (bs : List (BitVec 8)) :
    recordDecodeGenSlots (ssMergeFieldSlots 99) bytesFieldSlots grow24Slots bs =
      recordDecodeSlots bs := by
  have hf : recordFieldGenSlots (ssMergeFieldSlots 99) bytesFieldSlots grow24Slots =
      recordFieldSlots := by funext st tag wt b; rfl
  unfold recordDecodeGenSlots recordDecodeSlots; rw [hf]

theorem session_record_deserialize_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail codecPhys codecSlots : Nat)
    (hcp : recordDecodePhys bs ≤ codecPhys)
    (hcs : recordDecodeSlots bs ≤ codecSlots)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr sessionRecordDeserializeAtom.id) ctx
      (sessionRecordDeserializeSpec m sessDec sretPtr slicePtr dqSlice bs
        physAvail slotsAvail codecPhys codecSlots) :=
  session_record_deserialize_gen_atom_ok m
    (RecordDeserCodecs.ofStateless codecs hpl.runtime hrt hm)
    (fun n => by unfold bytesFieldPhys varintErrPhys; omega)
    (by unfold bytesFieldSlots varintErrSlots; omega)
    sretPtr slicePtr dqSlice bs physAvail slotsAvail codecPhys codecSlots
    (by rwa [recordDecodeGenPhys_stateless_eq])
    (by rwa [recordDecodeGenSlots_stateless_eq])
    hpl halloc hsess hro hrt hm

theorem session_record_deserialize_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail codecPhys codecSlots : Nat)
    (hcp : recordDecodePhys bs ≤ codecPhys)
    (hcs : recordDecodeSlots bs ≤ codecSlots)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr sessionRecordDeserializeSym) ctx
      (sessionRecordDeserializeSpec m sessDec sretPtr slicePtr dqSlice bs
        physAvail slotsAvail codecPhys codecSlots) := by
  unfold sessionRecordDeserializeSym; rw [hpl.sym_29]
  exact session_record_deserialize_atom_ok m codecs sretPtr slicePtr dqSlice bs
    physAvail slotsAvail codecPhys codecSlots hcp hcs hpl halloc hsess hro hrt hm

end

end LibsignalBinary.Proofs.Protocol.SessionRecord6
