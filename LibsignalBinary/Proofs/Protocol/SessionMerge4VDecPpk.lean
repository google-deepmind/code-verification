/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.IPM -- proof-setup: allow-public-import
public import ProofLib.VDec.V2 -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge4VDecBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMerge1
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.SessionMerge3a
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import LibsignalBinary.Proofs.Protocol.SessionMerge4a
import GeneratedLean.VDec.SessionStructMergeFieldDecomp

/-!
# VDec V2 Tag 9 (`pending_pre_key`) Submessage Arm (`SessionMerge4VDecPpk`)

Proves Tag 9 (`pending_pre_key : Option<PendingPreKey>`) of
`SessionStructure::merge_field` (`P029`, blocks `B37..B42, B51, B55, B60..B63, B95..B99,
B106..B138, B141, B144, B146, B148..B149, B154..B158, B163..B165`) over
`GeneratedLean.VDec.SessionStructMergeFieldDecomp`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge4VDecPpk

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt RegLoc AbiVal fnSpecAt_of_abiCallOk_ofAbiSpec)
open AtomSep (SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add length_leBytes32
  pure_sepConj_intro_left pure_sepConj_elim_left sepExists_intro sepConj_assoc)
open AtomSep.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey mergeBytes)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own
  VecProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoPendingPreKeyData ProtoSessionData SessionStructureOwn
  ProstStackEntry ProstKindNonOwning ProstDecodeErrorInnerOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn ProstDecodeErr0Own)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (ofNat64_toNat)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP emptyPendingPreKey
  mergeInt32 mergeUint64 skipUnknownAt decodeSubmessageLoop mergeLengthDelimited
  mergePendingPreKeyField mergeSessionStructureField)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (ProstDecodeErrLeOwn
  prostDecodeErrLe_of_err0 prostKindNonOwning_of_word mergePendingPreKeyField_some_drop)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ofNat64_eq_zero_iff
  decodeKey_none_of_hi32 decodeKey_none_of_wt_ge6 decodeKey_none_of_tag0 decodeKey_some_of_valid)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (proto_cap_lt64)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (ptsTo_sub_cons_u8 ptsTo_sub_last_u8
  fast1_cursor_advance_u64 slice_varint_cursor_advance_u64 pack_cursor_u64 pack_empty_vec_u8
  decodeKey_none_of_varint_none)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (genLoopCost genDelimitedCost
  uSubDecodeVarintSliceSpec uSubDecodeVarintSlowSpec uSubInt32MergeSpec uSubUint64MergeSpec
  uSubBytesMergeSpec uSubSkipFieldSpec ProtoMergeEnv)
open LibsignalBinary.Proofs.Protocol.SessionMerge4a (add_off_bound)
open LibsignalBinary.Proofs.Protocol.SessionMerge4VDecBase (g0 g1 g2 g3 g4 g5
  ssCfg ssTarget checkCall_ss ssCfg_symAddr_28 SSCtx
  ptsTo_forget_u64 ptsTo_forget_bytes ptsTo_forget_cursor ptsTo_forget_sliceRef
  uninit16_split_8_8 uninit152_split_8_144 uninit152_split_48_104 uninit152_split_24_128
  uninit152_split_8_8_8_128 uninit48_split_8_8_32 uninit48_split_8_1_1_38
  forget_slice16_pair forget_res24_ok_152 forget_res24_err_152
  ptsTo_join_pair_pad32 ptsTo_join_wt_pad38 ptsToU64_zero_split ptsToU64_one_split
  ro_cst8_off0_extract err0_peek_nz sub_w32_one cap_add1_ne_zero rustVecU8Own_unfold
  lsb7_false_of_sext32_zext64_lsb31_false lsb7_of_sext64_getElem decodeVarint_fast1
  signExtend64_eq_zeroExtend64 wt_eq_lengthDelimited_of_ne
  uErrPushSpec u_err_push_ok
  ss_b142_ok ss_b100_err ss_b101_err ss_b102_err_le2 ss_b102_err_cap4)
open GeneratedLean.VDec.SessionStructMergeFieldDecomp (sessionStructMergeFieldMachCFG)

attribute [local irreducible] ProtoMergeEnv.ssSubStack

set_option hygiene false in
local macro "v2_call_ss" c:ident sym:num aLocs:ident rLocs:ident abi:term:max hok:term:max " stack " hst:tactic : tactic => `(tactic| (
  have hle_tmp : ($abi).stackNeed ≤ ($c).E.ssSubStack ($c).depth := ?_
  swap
  $hst
  have hchk_tmp := checkCall_ss pl (mcs := ($c).E.ssSubStack ($c).depth) (sym := $sym) (aLocs := $aLocs) (rLocs := $rLocs) (st := ($abi).stackNeed) (by decide) hle_tmp
  have hcal_spec_tmp : _ ⊢ FnSpecAt onExit (ssTarget pl $sym)
      (CallSpec.ofAbiSpec { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $abi) :=
    fnSpecAt_of_abiCallOk_ofAbiSpec (onExit := onExit) { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $hok
  dsimp only [ssTarget, sessionStructMergeFieldMachCFG] at hcal_spec_tmp
  iDestruct (hcal_spec_tmp) with [#hctx] as #hcal_tmp
  wp_call (CallSpec.ofAbiSpec { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $abi)
  clear hle_tmp hchk_tmp hcal_spec_tmp
  dsimp only [CallSpec.ofAbiSpec, g0, g1, g2, g3, g4, g5, CallSig.regsOfVals, RegLoc.write, AbiVal.as64, AtomSep.ABI.V2.writeGpr8]))

/-! ## 1. `SsWithoutPpkOwn`, `OptPpkIdOwn` & Layout Helpers -/

private def SsWithoutPpkOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block ptr .full sd.localIdentityPublic ∗
  RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
  VecProtoChainOwn block (ptr + 0x48#64) .full sd.receiverChains ∗
  RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗
  RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
  OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
  OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
  ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗
  ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId

private def OptPpkIdOwn (selfPtr : BitVec 64) (optId : Option (BitVec 32)) : SepProp :=
  match optId with
  | none =>
    ∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗
      ptsToU32 (selfPtr + 0x110#64) .full 0#32 ∗ ptsTo (selfPtr + 0x114#64) .full padId
  | some id => ptsToU32 (selfPtr + 0x110#64) .full 1#32 ∗ ptsToU32 (selfPtr + 0x114#64) .full id

private theorem unpack_session_ppk (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (sd : ProtoSessionData) :
    SessionStructureOwn block ptr .full sd ⊢
      ⌜ptr.toNat + 344 ≤ 2 ^ 64⌝ ∗ SsWithoutPpkOwn block ptr sd ∗
        OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey := by
  unfold SessionStructureOwn SsWithoutPpkOwn
  exact pure_sepConj_elim_left fun h344 => pure_sepConj_intro_left h344 (by sep_frame)

private theorem unpack_opt_ppk_some (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (ppk : ProtoPendingPreKeyData) :
    OptPendingPreKeyOwn block (selfPtr + 0xf8#64) .full (some ppk) ⊢
      ∃ₛ padEnd : List (BitVec 8),
        ⌜(selfPtr + 0xf8#64).toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4⌝ ∗
        RustVecU8Own block (selfPtr + 0xf8#64) .full ppk.baseKey ∗ OptPpkIdOwn selfPtr ppk.preKeyId ∗
        ptsToU64 (selfPtr + 0x118#64) .full ppk.timestamp ∗
        ptsToU32 (selfPtr + 0x120#64) .full ppk.signedPreKeyId ∗ ptsTo (selfPtr + 0x124#64) .full padEnd := by
  unfold OptPendingPreKeyOwn OptPpkIdOwn
  simp only [show (selfPtr + 0xf8#64) + 24#64 = selfPtr + 0x110#64 by bv_omega,
             show (selfPtr + 0xf8#64) + 28#64 = selfPtr + 0x114#64 by bv_omega,
             show (selfPtr + 0xf8#64) + 32#64 = selfPtr + 0x118#64 by bv_omega,
             show (selfPtr + 0xf8#64) + 40#64 = selfPtr + 0x120#64 by bv_omega,
             show (selfPtr + 0xf8#64) + 44#64 = selfPtr + 0x124#64 by bv_omega]
  exact Entails.rfl

private theorem pack_optPpkId_none (selfPtr : BitVec 64) (padId : List (BitVec 8))
    (hpadId : padId.length = 4) :
    (ptsToU32 (selfPtr + 0x110#64) .full 0#32 ∗ ptsTo (selfPtr + 0x114#64) .full padId) ⊢
    OptPpkIdOwn selfPtr none := by
  unfold OptPpkIdOwn; refine Entails.trans ?_ (sepExists_intro _ padId)
  exact pure_sepConj_intro_left hpadId Entails.rfl

private theorem pack_session_with_ppk (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (sd : ProtoSessionData) (ppk : ProtoPendingPreKeyData) (padEnd : List (BitVec 8))
    (h344 : selfPtr.toNat + 344 ≤ 2 ^ 64) (hpadEnd : padEnd.length = 4) :
    (SsWithoutPpkOwn block selfPtr sd ∗ RustVecU8Own block (selfPtr + 0xf8#64) .full ppk.baseKey ∗
     OptPpkIdOwn selfPtr ppk.preKeyId ∗ ptsToU64 (selfPtr + 0x118#64) .full ppk.timestamp ∗
     ptsToU32 (selfPtr + 0x120#64) .full ppk.signedPreKeyId ∗ ptsTo (selfPtr + 0x124#64) .full padEnd) ⊢
    SessionStructureOwn block selfPtr .full { sd with pendingPreKey := some ppk } := by
  have hppk48 := add_off_bound h344 (off := 0xf8) (sz := 48) (by decide)
  have hopt : (RustVecU8Own block (selfPtr + 0xf8#64) .full ppk.baseKey ∗ OptPpkIdOwn selfPtr ppk.preKeyId ∗
      ptsToU64 (selfPtr + 0x118#64) .full ppk.timestamp ∗ ptsToU32 (selfPtr + 0x120#64) .full ppk.signedPreKeyId ∗
      ptsTo (selfPtr + 0x124#64) .full padEnd) ⊢
      OptPendingPreKeyOwn block (selfPtr + 0xf8#64) .full (some ppk) := by
    unfold OptPendingPreKeyOwn OptPpkIdOwn; refine Entails.trans ?_ (sepExists_intro _ padEnd)
    simp only [show (selfPtr + 0xf8#64) + 24#64 = selfPtr + 0x110#64 by bv_omega,
               show (selfPtr + 0xf8#64) + 28#64 = selfPtr + 0x114#64 by bv_omega,
               show (selfPtr + 0xf8#64) + 32#64 = selfPtr + 0x118#64 by bv_omega,
               show (selfPtr + 0xf8#64) + 40#64 = selfPtr + 0x120#64 by bv_omega,
               show (selfPtr + 0xf8#64) + 44#64 = selfPtr + 0x124#64 by bv_omega]
    exact pure_sepConj_intro_left ⟨hppk48, hpadEnd⟩ Entails.rfl
  sep_rw [hopt]; unfold SessionStructureOwn SsWithoutPpkOwn; dsimp only
  exact pure_sepConj_intro_left h344 (by sep_frame)

attribute [local irreducible] SsWithoutPpkOwn

private theorem ptsTo_join_u32_pad4 (p : BitVec 64) (v : BitVec 32) (pad : List (BitVec 8))
    (hp : pad.length = 4) :
    (ptsToU32 p .full v ∗ ptsTo (p + 4#64) .full pad) = ptsTo p .full (leBytes32 v ++ pad) := by
  dsimp only [ptsToU32]; rw [ptsTo_append (by simp [hp]), length_leBytes32]

private theorem uninit40_split_ppk (p : BitVec 64) :
    ptsToUninit (p + 8#64) 40 =
      (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 4 ∗ ptsToUninit (p + 28#64) 4 ∗
       ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 4 ∗
       ptsToUninit (p + 44#64) 4) := by
  have h1 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 32) (by decide)
  have h2 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 24) (by decide)
  have h3 := ptsToUninit_add (addr := p + 24#64) (m := 4) (n := 20) (by decide)
  have h4 := ptsToUninit_add (addr := p + 28#64) (m := 4) (n := 16) (by decide)
  have h5 := ptsToUninit_add (addr := p + 32#64) (m := 8) (n := 8) (by decide)
  have h6 := ptsToUninit_add (addr := p + 40#64) (m := 4) (n := 4) (by decide)
  simp only [show (p + 8#64) + 8#64 = p + 16#64 by bv_omega,
             show (p + 16#64) + 8#64 = p + 24#64 by bv_omega,
             show (p + 24#64) + 4#64 = p + 28#64 by bv_omega,
             show (p + 28#64) + 4#64 = p + 32#64 by bv_omega,
             show (p + 32#64) + 8#64 = p + 40#64 by bv_omega,
             show (p + 40#64) + 4#64 = p + 44#64 by bv_omega] at h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, h4, h5, h6]

private theorem v128_preserve_trunc64 {v : BitVec 128} (hv : v.truncate 64 = 1#64) (u : BitVec 64) :
    ((((v.truncate 64).zeroExtend 128) &&& 0xffffffffffffffff#128) |||
      (u.zeroExtend 128 <<< 64)).truncate 64 = 1#64 := by
  rw [hv]; bv_solve

/-! ## 2. Inner Error Push (`B158`) & Field Loop Helpers (`B128`, `B131`, `B116`, `B112`, `B107`) -/

section PpkArm
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (c : SSCtx onExit pl ctx) (sd : ProtoSessionData)

-- Shared prost varint-slice, varint-slow, and key-error helpers for PendingPreKey (`B112`, `B62`, `B107`, `B39`, `B116`).
set_option hygiene false in
local macro "ppk_key_err_pair" w0:term:max w1:term:max kN:num hstep:tactic : tactic => `(tactic| (
  have hln : decodeSubmessageLoop (mergePendingPreKeyField (c.depth - 1)) targetRem (fuel + 1) ppk (b0 :: rest) = none := by
    rw [decodeSubmessageLoop]; simp only [hnot_le, ↓reduceIte, hdk_n]
  have hcp : genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP targetRem (fuel + 1) ppk (b0 :: rest) = c.E.errP := by
    rw [genLoopCost]; simp only [hnot_le, ↓reduceIte, hdk_n]
  have hcs' : genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS targetRem (fuel + 1) ppk (b0 :: rest) = c.E.errS := by
    rw [genLoopCost]; simp only [hnot_le, ↓reduceIte, hdk_n]
  obtain ⟨hres, hpo, hso⟩ := herr_out hln
  rw [hcp] at hpa_in hpo; rw [hcs'] at hsa_in hso
  iMod (ptsTo_forget_cursor c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur1.length)) cur1) with [hcur] as [hbuf hsl]
  iDestruct (Entails.of_eq (uninit152_split_48_104 (c.ab 0))) with [hab] as [hab48 hab104]
  iDestruct (Entails.of_eq (uninit48_split_8_8_32 (c.ab 0))) with [hab48] as [hab0 [hab8 hab16]]
  iMaterialize hab16 as ⟨%pad32, %hp32, hpad32⟩
  $hstep
  have hjoin := ptsTo_join_pair_pad32 (c.ab 0) $w0 $w1 pad32 hp32
  dsimp only [ptsToU64] at hjoin
  iDestruct (Entails.of_eq hjoin) with [hab0 hab8 hpad32] as hkb
  iDestruct (pack_session_with_ppk c.E.Block c.selfPtr sd ppk padEnd h344 hpadEnd) with [hss hbk hpid hts hspkid hpad] as hsd
  iApply (ss_b101_err c { sd with pendingPreKey := some ppk }
    (leBytes64 $w0 ++ leBytes64 $w1 ++ pad32)
    paCur saCur hres (by simp [hp32])
    (by rw [List.append_assoc]; exact prostKindNonOwning_of_word (leBytes64 $w1 ++ pad32) (by simp [hp32]) (k := $kN) (by decide) (by decide))
    (by omega) (by omega))
  iFrame!))

set_option hygiene false in
local macro "ppk_varint_slice" hpure:term:max hsome:tactic hnone:tactic : tactic => `(tactic| (
  have hstk : 112 + c.E.mallocStackNeed ≤ c.E.ssSubStack c.depth := by
    have h1 := (c.E.chainSubStack_bounds c.depth c.hd2).2.2.1; have h2 := c.stack_bounds.1; omega
  iStart as [#hctx [hab [hppk [hbuf [hsl0 [hsl8 [hdata hheap]]]]]]]
  iDestruct (Entails.of_eq (uninit152_split_24_128 (c.ab 0))) with [hab] as [hab24 hab128]
  wp_steps
  v2_call_ss c 11 g3 g0 (c.varintSliceSpec (b0 :: rest) paCur saCur)
    (c.E.sub_decode_varint_slice_ok (c.ab 0) c.dataPtr c.dq c.bs (b0 :: rest) paCur saCur)
    stack (dsimp [SSCtx.varintSliceSpec, uSubDecodeVarintSliceSpec]; exact hstk)
  iSplitL [hab24 hdata hheap]
  · dsimp only [SSCtx.varintSliceSpec, uSubDecodeVarintSliceSpec]
    iSplitL []; · iPureIntro; exact $hpure
    iFrame!
  iIntros hpost
  dsimp only [SSCtx.varintSliceSpec, uSubDecodeVarintSliceSpec]
  cases hdv : decodeVarint (b0 :: rest) with
  | some p =>
    rcases p with ⟨vOut, cur1⟩; dsimp only
    iDestruct hpost as [htag0 [hvOut [hadv [hdata hheap]]]]
    rw [ptsToU64_zero_split (c.ab 0)]
    iDestruct htag0 as [ht0a ht0b]; dsimp only [ptsToU32];
    $hsome
  | none =>
    dsimp only
    iDestruct hpost as ⟨%boxPtr, %pad8, %hp8, htag1, hbox, hpad8, herr0, hdata, hheap⟩
    obtain ⟨hpad8_len, _⟩ := hp8
    rw [ptsToU64_one_split (c.ab 0)]
    iDestruct htag1 as [ht1a ht1b]; dsimp only [ptsToU32];
    $hnone))

set_option hygiene false in
local macro "ppk_varint_slow" hle_p:term:max hdrop_p:term:max hsome:tactic hnone:tactic : tactic => `(tactic| (
  have hstk_sl : 96 + c.E.mallocStackNeed ≤ c.E.ssSubStack c.depth := by
    have h1 := (c.E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.1; have h2 := c.stack_bounds.1; omega
  wp_steps
  v2_call_ss c 0 g1 g2
    (uSubDecodeVarintSlowSpec c.E.Heap c.E.Block c.E.ErrHeap c.E.mallocStackNeed c.E.errP c.E.errS c.E.err72P c.E.err72S
      c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs (b0 :: rest) paCur saCur)
    (c.E.sub_decode_varint_slow_ok c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs (b0 :: rest) paCur saCur)
    stack (dsimp [uSubDecodeVarintSlowSpec]; exact hstk_sl)
  iSplitL [hcur hdata hheap]
  · dsimp only [uSubDecodeVarintSlowSpec]
    iSplitL []; · iPureIntro; exact ⟨rfl, $hle_p, $hdrop_p, hbs_cap, hbnd, hpa_ve, hsa_ve⟩
    iFrame!
  iIntros %r0 %r1 hpost
  dsimp only [uSubDecodeVarintSlowSpec]
  cases hdv : decodeVarint (b0 :: rest) with
  | some p =>
    rcases p with ⟨vOut, cur1⟩; dsimp only
    iDestruct hpost as [%hp [hcur [hdata hheap]]]
    obtain ⟨hr0, hr1, hcur1_le, hcur1_drop⟩ := hp; subst hr0; rw [hr1]
    wp_steps; wp_branch hbit
    · $hsome:tactic
    · exfalso; exact absurd hbit (by decide)
  | none =>
    dsimp only
    iDestruct hpost as [%hp [hbuf [hsl [hdata [herr0 hheap]]]]]
    obtain ⟨hr0, hne_r1⟩ := hp; subst hr0
    wp_steps; wp_branch hbit
    · exfalso; exact absurd hbit (by decide)
    · $hnone:tactic))

private abbrev PpkOwn (ppk : ProtoPendingPreKeyData) (padEnd : List (BitVec 8)) : SepProp :=
  SsWithoutPpkOwn c.E.Block c.selfPtr sd ∗
  RustVecU8Own c.E.Block (c.selfPtr + 0xf8#64) .full ppk.baseKey ∗
  OptPpkIdOwn c.selfPtr ppk.preKeyId ∗
  ptsToU64 (c.selfPtr + 0x118#64) .full ppk.timestamp ∗
  ptsToU32 (c.selfPtr + 0x120#64) .full ppk.signedPreKeyId ∗
  ptsTo (c.selfPtr + 0x124#64) .full padEnd

private theorem pack_ppkOwn (ppk : ProtoPendingPreKeyData) (padEnd : List (BitVec 8))
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpadEnd : padEnd.length = 4) :
    PpkOwn c sd ppk padEnd ⊢ SessionStructureOwn c.E.Block c.selfPtr .full { sd with pendingPreKey := some ppk } :=
  pack_session_with_ppk c.E.Block c.selfPtr sd ppk padEnd h344 hpadEnd

private theorem ppk_b158_err (errPtr msgPtr fieldPtr : BitVec 64) (msgLen fieldLen : BitVec 32)
    (ppk : ProtoPendingPreKeyData) (padEnd : List (BitVec 8)) (errP0 errS0 : Nat)
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpadEnd : padEnd.length = 4) (hnone : c.res = none)
    (hpo : c.physOut + c.E.errPushP ≤ errP0) (hso : c.slotsOut + c.E.errPushS ≤ errS0) :
    (□ ctx ∗ ptsToU64 (c.ab 0) .full errPtr ∗ ptsToUninit (c.ab 0 + 8#64) 144 ∗
      PpkOwn c sd ppk padEnd ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErr0Own c.E.Block errPtr ∗ c.E.ErrHeap 0 errP0 errS0) ⊢
      c.wp 158 [.i64 msgPtr, .i64 (BitVec.zeroExtend 64 msgLen),
        .i64 fieldPtr, .i64 (BitVec.zeroExtend 64 fieldLen)] := by
  let ent : ProstStackEntry := ⟨msgPtr, BitVec.zeroExtend 64 msgLen, fieldPtr, BitVec.zeroExtend 64 fieldLen⟩
  have hstk : 176 + Nat.max c.E.mallocStackNeed c.E.reallocStackNeed ≤ c.E.ssSubStack c.depth :=
    Nat.le_trans (c.E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.2.2.1 c.stack_bounds.1
  iStart as [#hctx [hab0 [hab8 [hppk [hbuf [hsl [hdata [herr0 hheap]]]]]]]]
  dsimp only [ProstDecodeErr0Own]
  iDestruct herr0 as ⟨%kindBytes, %hno, hinn⟩
  wp_steps
  v2_call_ss c 2 g5 g0 (uErrPushSpec c.E 0 1 (c.ab 0) errPtr kindBytes 0 [] ent errP0 errS0)
    (u_err_push_ok c.E 0 1 (c.ab 0) errPtr kindBytes 0 [] ent errP0 errS0) stack (dsimp [uErrPushSpec]; exact hstk)
  iSplitL [hab0 hinn hheap]
  · dsimp only [uErrPushSpec]
    iSplitL []; · iPureIntro; exact ⟨rfl, rfl, rfl, rfl, rfl, by decide, Or.inl ⟨rfl, rfl, by decide, by omega, by omega⟩⟩
    iFrame!
  dsimp only [uErrPushSpec]
  iIntros [hab0 [hinn hheap]]
  dsimp only [ptsToU64]
  wp_steps; wp_jump
  iMod (ptsTo_forget_u64 (c.ab 0) errPtr) with [hab0] as hab0
  iDestruct (Entails.of_eq (uninit152_split_8_144 (c.ab 0)).symm) with [hab0 hab8] as hab
  iDestruct (pack_ppkOwn c sd ppk padEnd h344 hpadEnd) with [hppk] as hsd
  iApply (ss_b102_err_cap4 c 1 errPtr { sd with pendingPreKey := some ppk } kindBytes [ent]
    (errP0 - c.E.errPushP) (errS0 - c.E.errPushS) hnone hno (by simp) (by decide) (by omega) (by omega))
  iFrame!

private theorem ppk_b128_skip (targetRem : Nat) (wt : WireType) (tag : Nat) (d1 key : BitVec 64)
    (v' : BitVec 128) (padEnd : List (BitVec 8)) (ppk : ProtoPendingPreKeyData) (cur1 : List (BitVec 8))
    (paCur saCur : Nat) (hv' : v'.truncate 64 = 1#64)
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpadEnd : padEnd.length = 4)
    (hd32 : c.depth < 2 ^ 32) (hd1_eq : d1.truncate 32 = BitVec.ofNat 32 (c.depth - 1))
    (htag29 : tag < 2 ^ 29)
    (hwt_bv : (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32)).truncate 8 = BitVec.ofNat 8 wt.toNat)
    (htag_bv : (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)).truncate 32 = BitVec.ofNat 32 tag)
    (hne1 : tag ≠ 1) (hne2 : tag ≠ 2) (hne3 : tag ≠ 3) (hne4 : tag ≠ 4)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hpa_ve : c.E.errP ≤ paCur) (hsa_ve : c.E.errS ≤ saCur)
    (herr_field : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = none →
      c.res = none ∧ c.physOut + c.E.ppkFieldP ppk tag wt cur1 ≤ paCur ∧
        c.slotsOut + c.E.ppkFieldS ppk tag wt cur1 ≤ saCur)
    (hcont : ∀ (cur2 : List (BitVec 8)) (v'' : BitVec 128),
      v''.truncate 64 = 1#64 →
      mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some (ppk, cur2) →
      cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
      cur2.length ≤ cur1.length →
      (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PpkOwn c sd ppk padEnd ∗
        c.cur cur2 ∗
        ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
        c.wp 107 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem), .i64 c.selfPtr,
          .i64 d1, .v128 v'', .i64 (c.selfPtr + 0xf8#64)]) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PpkOwn c sd ppk padEnd ∗
      c.cur cur1 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 128 [.i64 c.selfPtr, .i64 (key &&& 7#64), .i64 c.bufPtrPtr, .i64 d1,
        .i64 (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)),
        .i64 (BitVec.ofNat 64 targetRem), .v128 v', .i64 (c.selfPtr + 0xf8#64)] := by
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  have hmf_skip : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 =
      (skipUnknownAt (c.depth - 1) tag wt cur1).map fun r' => (ppk, r') := by
    unfold mergePendingPreKeyField
    match tag, hne1, hne2, hne3, hne4 with
    | 1, h, _, _, _ => exact absurd rfl h | 2, _, h, _, _ => exact absurd rfl h
    | 3, _, _, h, _ => exact absurd rfl h | 4, _, _, _, h => exact absurd rfl h
    | 0, _, _, _, _ => rfl | _ + 5, _, _, _, _ => rfl
  have hfp_sk : c.E.ppkFieldP ppk tag wt cur1 = c.E.errP := by
    unfold ProtoMergeEnv.ppkFieldP
    match tag, hne2 with | 2, h => exact absurd rfl h | 0, _ | 1, _ | _ + 3, _ => rfl
  have hfs_sk : c.E.ppkFieldS ppk tag wt cur1 = c.E.errS := by
    unfold ProtoMergeEnv.ppkFieldS
    match tag, hne2 with | 2, h => exact absurd rfl h | 0, _ | 1, _ | _ + 3, _ => rfl
  have hstk_sk : 96 * (c.depth - 1 + 1) + 192 + c.E.mallocStackNeed ≤ c.E.ssSubStack c.depth := by
    have h1 := c.stack_bounds.2.2.1; have hd2 := c.hd2; omega
  iStart as [#hctx [hab [hppk [hcur [hdata hheap]]]]]
  wp_steps
  v2_call_ss c 6 g4 g1
    (c.skipFieldSpec (c.depth - 1) wt tag cur1 paCur saCur)
    (c.E.sub_skip_field_ok wt tag (c.depth - 1) c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs cur1 paCur saCur)
    stack (dsimp [SSCtx.skipFieldSpec, uSubSkipFieldSpec]; exact hstk_sk)
  iSplitL [hcur hdata hheap]
  · dsimp only [SSCtx.skipFieldSpec, uSubSkipFieldSpec]
    iSplitL []; · iPureIntro; exact ⟨hwt_bv, htag_bv, rfl,
      by rw [show (BitVec.zeroExtend 64 (d1.truncate 32)).truncate 32 = d1.truncate 32 by bv_solve]; exact hd1_eq,
      htag29, by omega, hcur1_le, hcur1_drop, hbs_cap, hbnd, hpa_ve, hsa_ve⟩
    iFrame!
  iIntros %r0 hpost
  dsimp only [SSCtx.skipFieldSpec, uSubSkipFieldSpec]
  rcases hsk : skipUnknownAt (c.depth - 1) tag wt cur1 with _ | cur2
  · dsimp only
    iDestruct hpost as [%hnz [hbuf [hsl [hdata [herr0 hheap]]]]]
    wp_steps; wp_jump; wp_steps; wp_branch hz
    · exfalso; exact hnz (by simpa using hz)
    · wp_steps; wp_jump
      have hmf_n : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = none := by rw [hmf_skip, hsk]; rfl
      obtain ⟨hres, hpo, hso⟩ := herr_field hmf_n
      rw [hfp_sk] at hpo; rw [hfs_sk] at hso
      iDestruct (prostDecodeErrLe_of_err0 c.E.Block 2 r0) with [herr0] as herr
      iDestruct (pack_ppkOwn c sd ppk padEnd h344 hpadEnd) with [hppk] as hsd
      iApply (ss_b102_err_le2 c 0 r0 { sd with pendingPreKey := some ppk }
        (paCur - c.E.err72P) (saCur - c.E.err72S) hres (by decide) (by omega) (by omega))
      iFrame!
  · dsimp only
    iDestruct hpost as [%hp [hcur [hdata hheap]]]
    obtain ⟨hr0, hcur2_le, hcur2_drop⟩ := hp; subst hr0
    wp_steps; wp_jump; wp_steps; wp_branch hz
    · have hmf_s : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some (ppk, cur2) := by rw [hmf_skip, hsk]; rfl
      obtain ⟨k, hkl, hk⟩ := mergePendingPreKeyField_some_drop hmf_s
      have hcur2_le1 : cur2.length ≤ cur1.length := by rw [hk, List.length_drop]; omega
      iApply (hcont cur2 _ (v128_preserve_trunc64 hv' _) hmf_s hcur2_le hcur2_drop hcur2_le1); iFrame!
    · exfalso; simp at hz

private theorem ppk_b131_tag1 (targetRem : Nat) (wt : WireType) (tag : Nat) (d1 key : BitVec 64)
    (v' : BitVec 128) (oldId : BitVec 32) (padEnd : List (BitVec 8))
    (ppk : ProtoPendingPreKeyData) (cur1 : List (BitVec 8)) (paCur saCur : Nat)
    (hv' : v'.truncate 64 = 1#64) (htag1 : tag = 1)
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpadEnd : padEnd.length = 4)
    (hwt_bv : (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32)).truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hpa_ve : c.E.errP ≤ paCur) (hsa_ve : c.E.errS ≤ saCur)
    (herr_field : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = none →
      c.res = none ∧ c.physOut + c.E.ppkFieldP ppk tag wt cur1 ≤ paCur ∧
        c.slotsOut + c.E.ppkFieldS ppk tag wt cur1 ≤ saCur)
    (hB134 : ∀ (ppk1 : ProtoPendingPreKeyData) (cur2 : List (BitVec 8)) (v'' : BitVec 128) (pa1 sa1 : Nat),
      v''.truncate 64 = 1#64 →
      mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some (ppk1, cur2) →
      cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
      cur2.length ≤ cur1.length →
      paCur - c.E.ppkFieldP ppk tag wt cur1 ≤ pa1 → saCur - c.E.ppkFieldS ppk tag wt cur1 ≤ sa1 →
      (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PpkOwn c sd ppk1 padEnd ∗
        c.cur cur2 ∗
        ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap pa1 sa1) ⊢
        c.wp 134 [.i64 c.selfPtr, .i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem),
          .i64 d1, .v128 v'', .i64 (c.selfPtr + 0xf8#64)]) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SsWithoutPpkOwn c.E.Block c.selfPtr sd ∗
      RustVecU8Own c.E.Block (c.selfPtr + 0xf8#64) .full ppk.baseKey ∗
      ptsToU32 (c.selfPtr + 0x110#64) .full 1#32 ∗ ptsToU32 (c.selfPtr + 0x114#64) .full oldId ∗
      ptsToU64 (c.selfPtr + 0x118#64) .full ppk.timestamp ∗
      ptsToU32 (c.selfPtr + 0x120#64) .full ppk.signedPreKeyId ∗
      ptsTo (c.selfPtr + 0x124#64) .full padEnd ∗
      c.cur cur1 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 131 [.i64 c.selfPtr, .i64 (key &&& 7#64), .i64 c.bufPtrPtr,
        .i64 (BitVec.ofNat 64 targetRem), .i64 d1, .v128 v', .i64 (c.selfPtr + 0xf8#64)] := by
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  have hstk : 192 + c.E.mallocStackNeed ≤ c.E.ssSubStack c.depth :=
    Nat.le_trans (c.E.chainSubStack_bounds c.depth c.hd2).2.2.1 c.stack_bounds.1
  iStart as [#hctx [hab [hss [hbk [htag1p [holdId [hts [hspkid [hpad [hcur [hdata hheap]]]]]]]]]]]
  wp_steps
  v2_call_ss c 8 g3 g1
    (c.int32MergeSpec wt (c.selfPtr + 0x114#64) oldId cur1 paCur saCur)
    (c.E.sub_int32_merge_ok wt (c.selfPtr + 0x114#64) c.bufPtrPtr c.slicePtr c.dataPtr c.dq oldId c.bs cur1 paCur saCur)
    stack (dsimp [SSCtx.int32MergeSpec, uSubInt32MergeSpec]; exact hstk)
  iSplitL [holdId hcur hdata hheap]
  · dsimp only [SSCtx.int32MergeSpec, uSubInt32MergeSpec]
    iSplitL []; · iPureIntro; exact ⟨hwt_bv, rfl, rfl, add_off_bound h344 (by decide), hcur1_le, hcur1_drop, hbs_cap, hbnd, hpa_ve, hsa_ve⟩
    iFrame!
  iIntros %r0 hpost
  dsimp only [SSCtx.int32MergeSpec, uSubInt32MergeSpec]
  rcases hm : mergeInt32 wt cur1 with _ | ⟨v1, cur2⟩
  · dsimp only
    iDestruct hpost as [holdId [hbuf [hsl [hdata [herr0 hheap]]]]]
    iDestruct (err0_peek_nz c.E.Block r0) with [herr0] as [%hnz herr0]
    wp_steps; wp_branch hz
    · exfalso; exact hnz (by simpa using hz)
    · have hmf_n : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = none := by rw [htag1]; simp [mergePendingPreKeyField, hm]
      obtain ⟨hres, hpo, hso⟩ := herr_field hmf_n
      rw [htag1] at hpo hso; simp only [ProtoMergeEnv.ppkFieldP, ProtoMergeEnv.ppkFieldS] at hpo hso
      wp_steps; wp_jump
      iDestruct (Entails.of_eq (uninit152_split_8_144 (c.ab 0))) with [hab] as [hab0 hab8]
      wp_steps; wp_jump
      iApply (ppk_b158_err c sd r0 _ _ _ _ { ppk with preKeyId := some oldId } padEnd
        (paCur - c.E.err72P) (saCur - c.E.err72S) h344 hpadEnd hres (by omega) (by omega))
      dsimp only [PpkOwn, OptPpkIdOwn]; iFrame!
  · dsimp only
    iDestruct hpost as [%hp [hv1 [hcur [hdata hheap]]]]
    obtain ⟨hr0, hcur2_le, hcur2_drop⟩ := hp; subst hr0
    wp_steps; wp_branch hz
    · have hmf_s : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some ({ ppk with preKeyId := some v1 }, cur2) := by
        rw [htag1]; simp [mergePendingPreKeyField, hm]
      obtain ⟨k, hkl, hk⟩ := mergePendingPreKeyField_some_drop hmf_s
      have hcur2_le1 : cur2.length ≤ cur1.length := by rw [hk, List.length_drop]; omega
      iApply (hB134 { ppk with preKeyId := some v1 } cur2 _ paCur saCur (v128_preserve_trunc64 hv' _)
        hmf_s hcur2_le hcur2_drop hcur2_le1 (by omega) (by omega))
      dsimp only [PpkOwn, OptPpkIdOwn]; iFrame!
    · exfalso; simp at hz

private theorem ppk_b124_gt2 (targetRem : Nat) (wt : WireType) (tag : Nat) (d1 key : BitVec 64)
    (v' : BitVec 128) (padEnd : List (BitVec 8)) (ppk : ProtoPendingPreKeyData) (cur1 : List (BitVec 8))
    (paCur saCur : Nat) (hv' : v'.truncate 64 = 1#64)
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpadEnd : padEnd.length = 4)
    (hd32 : c.depth < 2 ^ 32) (hd1_eq : d1.truncate 32 = BitVec.ofNat 32 (c.depth - 1))
    (htag29 : tag < 2 ^ 29) (htag_eq32 : (key.truncate 32 >>> 3).toNat = tag)
    (htag_gt2 : 2 < tag)
    (hwt_bv : (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32)).truncate 8 = BitVec.ofNat 8 wt.toNat)
    (htag_bv : (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)).truncate 32 = BitVec.ofNat 32 tag)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hpa_ve : c.E.errP ≤ paCur) (hsa_ve : c.E.errS ≤ saCur)
    (herr_field : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = none →
      c.res = none ∧ c.physOut + c.E.ppkFieldP ppk tag wt cur1 ≤ paCur ∧
        c.slotsOut + c.E.ppkFieldS ppk tag wt cur1 ≤ saCur)
    (hB134 : ∀ (ppk1 : ProtoPendingPreKeyData) (cur2 : List (BitVec 8)) (v'' : BitVec 128) (pa1 sa1 : Nat),
      v''.truncate 64 = 1#64 →
      mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some (ppk1, cur2) →
      cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
      cur2.length ≤ cur1.length →
      paCur - c.E.ppkFieldP ppk tag wt cur1 ≤ pa1 → saCur - c.E.ppkFieldS ppk tag wt cur1 ≤ sa1 →
      (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PpkOwn c sd ppk1 padEnd ∗
        c.cur cur2 ∗
        ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap pa1 sa1) ⊢
        c.wp 134 [.i64 c.selfPtr, .i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem),
          .i64 d1, .v128 v'', .i64 (c.selfPtr + 0xf8#64)])
    (hcont_skip : ∀ (cur2 : List (BitVec 8)) (v'' : BitVec 128),
      v''.truncate 64 = 1#64 →
      mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some (ppk, cur2) →
      cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
      cur2.length ≤ cur1.length →
      (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PpkOwn c sd ppk padEnd ∗
        c.cur cur2 ∗
        ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
        c.wp 107 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem), .i64 c.selfPtr,
          .i64 d1, .v128 v'', .i64 (c.selfPtr + 0xf8#64)]) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PpkOwn c sd ppk padEnd ∗
      c.cur cur1 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 124 [.i64 (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)), .i64 c.selfPtr, .i64 (key &&& 7#64),
        .i64 c.bufPtrPtr, .i64 d1, .i64 (BitVec.ofNat 64 targetRem), .v128 v', .i64 (c.selfPtr + 0xf8#64)] := by
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  dsimp only [PpkOwn]
  iStart as [#hctx [hab [[hss [hbk [hpid [hts [hspkid hpad]]]]] [hcur [hdata hheap]]]]]
  wp_steps; wp_branch ht3
  · have htag3 : tag = 3 := by
      have h : key.truncate 32 >>> 3 = 3#32 := by
        have h0 := ht3; simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at h0; clear *- h0; bv_solve
      have h2 := congrArg BitVec.toNat h; rw [htag_eq32] at h2; exact h2
    have hstk : 192 + c.E.mallocStackNeed ≤ c.E.ssSubStack c.depth :=
      Nat.le_trans (c.E.chainSubStack_bounds c.depth c.hd2).2.2.1 c.stack_bounds.1
    wp_steps
    v2_call_ss c 8 g3 g1
      (c.int32MergeSpec wt (c.selfPtr + 0x120#64) ppk.signedPreKeyId cur1 paCur saCur)
      (c.E.sub_int32_merge_ok wt (c.selfPtr + 0x120#64) c.bufPtrPtr c.slicePtr c.dataPtr c.dq ppk.signedPreKeyId c.bs cur1 paCur saCur)
      stack (dsimp [SSCtx.int32MergeSpec, uSubInt32MergeSpec]; exact hstk)
    iSplitL [hspkid hcur hdata hheap]
    · dsimp only [SSCtx.int32MergeSpec, uSubInt32MergeSpec]
      iSplitL []; · iPureIntro; exact ⟨hwt_bv, rfl, rfl, add_off_bound h344 (by decide), hcur1_le, hcur1_drop, hbs_cap, hbnd, hpa_ve, hsa_ve⟩
      iFrame!
    iIntros %r0 hpost
    dsimp only [SSCtx.int32MergeSpec, uSubInt32MergeSpec]
    rcases hm : mergeInt32 wt cur1 with _ | ⟨v3, cur2⟩
    · dsimp only
      iDestruct hpost as [hspkid [hbuf [hsl [hdata [herr0 hheap]]]]]
      iDestruct (err0_peek_nz c.E.Block r0) with [herr0] as [%hnz herr0]
      wp_steps; wp_branch hz
      · have hmf_n : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = none := by rw [htag3]; simp [mergePendingPreKeyField, hm]
        obtain ⟨hres, hpo, hso⟩ := herr_field hmf_n
        rw [htag3] at hpo hso; simp only [ProtoMergeEnv.ppkFieldP, ProtoMergeEnv.ppkFieldS] at hpo hso
        iDestruct (Entails.of_eq (uninit152_split_8_144 (c.ab 0))) with [hab] as [hab0 hab8]
        wp_steps; wp_jump
        iApply (ppk_b158_err c sd r0 _ _ _ _ ppk padEnd (paCur - c.E.err72P) (saCur - c.E.err72S) h344 hpadEnd hres (by omega) (by omega))
        dsimp only [PpkOwn]; iFrame!
      · exfalso; exact hnz (by simpa using hz)
    · dsimp only
      iDestruct hpost as [%hp [hspkid [hcur [hdata hheap]]]]
      obtain ⟨hr0, hcur2_le, hcur2_drop⟩ := hp; subst hr0
      wp_steps; wp_branch hz
      · exfalso; simp at hz
      · have hmf_s : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some ({ ppk with signedPreKeyId := v3 }, cur2) := by
          rw [htag3]; simp [mergePendingPreKeyField, hm]
        obtain ⟨k, hkl, hk⟩ := mergePendingPreKeyField_some_drop hmf_s
        have hcur2_le1 : cur2.length ≤ cur1.length := by rw [hk, List.length_drop]; omega
        iApply (hB134 { ppk with signedPreKeyId := v3 } cur2 _ paCur saCur (v128_preserve_trunc64 hv' _)
          hmf_s hcur2_le hcur2_drop hcur2_le1 (by omega) (by omega))
        dsimp only [PpkOwn]; iFrame!
  · have htag_ne3 : tag ≠ 3 := fun h => by
      have h3 : key.truncate 32 >>> 3 = 3#32 := BitVec.eq_of_toNat_eq (by rw [htag_eq32]; exact h)
      simp [h3] at ht3
    wp_steps; wp_branch ht4
    · have htag_ne4 : tag ≠ 4 := fun h => by
        have h4 : key.truncate 32 >>> 3 = 4#32 := BitVec.eq_of_toNat_eq (by rw [htag_eq32]; exact h)
        simp [h4] at ht4
      iApply (ppk_b128_skip c sd targetRem wt tag d1 key v' padEnd ppk cur1 paCur saCur hv'
        h344 hpadEnd hd32 hd1_eq htag29 hwt_bv htag_bv (by omega) (by omega) htag_ne3 htag_ne4
        hbs_cap hbnd hcur1_le hcur1_drop hpa_ve hsa_ve herr_field hcont_skip)
      dsimp only [PpkOwn]; iFrame!
    · have htag4 : tag = 4 := by
        have h : key.truncate 32 >>> 3 = 4#32 := by
          have h0 := ht4; simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at h0; clear *- h0; bv_solve
        have h2 := congrArg BitVec.toNat h; rw [htag_eq32] at h2; exact h2
      have hstk : 192 + c.E.mallocStackNeed ≤ c.E.ssSubStack c.depth :=
        Nat.le_trans (c.E.chainSubStack_bounds c.depth c.hd2).2.2.1 c.stack_bounds.1
      wp_steps
      v2_call_ss c 9 g3 g1
        (c.uint64MergeSpec wt (c.selfPtr + 0x118#64) ppk.timestamp cur1 paCur saCur)
        (c.E.sub_uint64_merge_ok wt (c.selfPtr + 0x118#64) c.bufPtrPtr c.slicePtr c.dataPtr c.dq ppk.timestamp c.bs cur1 paCur saCur)
        stack (dsimp [SSCtx.uint64MergeSpec, uSubUint64MergeSpec]; exact hstk)
      iSplitL [hts hcur hdata hheap]
      · dsimp only [SSCtx.uint64MergeSpec, uSubUint64MergeSpec]
        iSplitL []; · iPureIntro; exact ⟨hwt_bv, rfl, rfl, add_off_bound h344 (by decide), hcur1_le, hcur1_drop, hbs_cap, hbnd, hpa_ve, hsa_ve⟩
        iFrame!
      iIntros %r0 hpost
      dsimp only [SSCtx.uint64MergeSpec, uSubUint64MergeSpec]
      rcases hm : mergeUint64 wt cur1 with _ | ⟨v4, cur2⟩
      · dsimp only
        iDestruct hpost as [hts [hbuf [hsl [hdata [herr0 hheap]]]]]
        iDestruct (err0_peek_nz c.E.Block r0) with [herr0] as [%hnz herr0]
        wp_steps; wp_branch hz
        · exfalso; exact hnz (by simpa using hz)
        · have hmf_n : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = none := by rw [htag4]; simp [mergePendingPreKeyField, hm]
          obtain ⟨hres, hpo, hso⟩ := herr_field hmf_n
          rw [htag4] at hpo hso; simp only [ProtoMergeEnv.ppkFieldP, ProtoMergeEnv.ppkFieldS] at hpo hso
          wp_steps; wp_jump
          iDestruct (Entails.of_eq (uninit152_split_8_144 (c.ab 0))) with [hab] as [hab0 hab8]
          wp_steps; wp_jump
          iApply (ppk_b158_err c sd r0 _ _ _ _ ppk padEnd (paCur - c.E.err72P) (saCur - c.E.err72S) h344 hpadEnd hres (by omega) (by omega))
          dsimp only [PpkOwn]; iFrame!
      · dsimp only
        iDestruct hpost as [%hp [hts [hcur [hdata hheap]]]]
        obtain ⟨hr0, hcur2_le, hcur2_drop⟩ := hp; subst hr0
        wp_steps; wp_branch hz
        · have hmf_s : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some ({ ppk with timestamp := v4 }, cur2) := by
            rw [htag4]; simp [mergePendingPreKeyField, hm]
          obtain ⟨k, hkl, hk⟩ := mergePendingPreKeyField_some_drop hmf_s
          have hcur2_le1 : cur2.length ≤ cur1.length := by rw [hk, List.length_drop]; omega
          iApply (hB134 { ppk with timestamp := v4 } cur2 _ paCur saCur (v128_preserve_trunc64 hv' _)
            hmf_s hcur2_le hcur2_drop hcur2_le1 (by omega) (by omega))
          dsimp only [PpkOwn]; iFrame!
        · exfalso; simp at hz

private theorem ppk_b122_tag2 (targetRem : Nat) (wt : WireType) (tag : Nat) (d1 key : BitVec 64)
    (v' : BitVec 128) (padEnd : List (BitVec 8)) (ppk : ProtoPendingPreKeyData) (cur1 : List (BitVec 8))
    (paCur saCur : Nat) (hv' : v'.truncate 64 = 1#64) (htag2 : tag = 2)
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpadEnd : padEnd.length = 4)
    (hwt_bv : (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32)).truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hbp_ge : c.E.bytesP wt cur1 ≤ paCur) (hbs_ge : c.E.bytesS wt cur1 ≤ saCur)
    (herr_field : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = none →
      c.res = none ∧ c.physOut + c.E.ppkFieldP ppk tag wt cur1 ≤ paCur ∧
        c.slotsOut + c.E.ppkFieldS ppk tag wt cur1 ≤ saCur)
    (hB134 : ∀ (ppk1 : ProtoPendingPreKeyData) (cur2 : List (BitVec 8)) (v'' : BitVec 128) (pa1 sa1 : Nat),
      v''.truncate 64 = 1#64 →
      mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some (ppk1, cur2) →
      cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
      cur2.length ≤ cur1.length →
      paCur - c.E.ppkFieldP ppk tag wt cur1 ≤ pa1 → saCur - c.E.ppkFieldS ppk tag wt cur1 ≤ sa1 →
      (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PpkOwn c sd ppk1 padEnd ∗
        c.cur cur2 ∗
        ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap pa1 sa1) ⊢
        c.wp 134 [.i64 c.selfPtr, .i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem),
          .i64 d1, .v128 v'', .i64 (c.selfPtr + 0xf8#64)]) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PpkOwn c sd ppk padEnd ∗
      c.cur cur1 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 122 [.i64 c.selfPtr, .i64 (key &&& 7#64), .i64 (c.selfPtr + 0xf8#64), .i64 c.bufPtrPtr,
        .i64 (BitVec.ofNat 64 targetRem), .i64 d1, .v128 v'] := by
  have hstk_b : 224 + (176 + c.E.allocStack) ≤ c.E.ssSubStack c.depth :=
    Nat.le_trans (c.E.chainSubStack_bounds c.depth c.hd2).2.2.2.1 c.stack_bounds.1
  dsimp only [PpkOwn]
  iStart as [#hctx [hab [[hss [hbk [hpid [hts [hspkid hpad]]]]] [hcur [hdata hheap]]]]]
  wp_steps
  v2_call_ss c 7 g3 g1
    (c.bytesMergeSpec wt (c.selfPtr + 0xf8#64) ppk.baseKey cur1 paCur saCur)
    (c.E.sub_bytes_merge_ok wt (c.selfPtr + 0xf8#64) c.bufPtrPtr c.slicePtr c.dataPtr c.dq ppk.baseKey c.bs cur1 paCur saCur)
    stack (dsimp [SSCtx.bytesMergeSpec, uSubBytesMergeSpec]; exact hstk_b)
  iSplitL [hbk hcur hdata hheap]
  · dsimp only [SSCtx.bytesMergeSpec, uSubBytesMergeSpec]
    iSplitL []; · iPureIntro; exact ⟨hwt_bv, rfl, rfl, hcur1_le, hcur1_drop, hbs_cap, hbnd, hbp_ge, hbs_ge⟩
    iFrame!
  iIntros %r0 hpost
  dsimp only [SSCtx.bytesMergeSpec, uSubBytesMergeSpec]
  rcases hm : mergeBytes wt cur1 with _ | ⟨v2, cur2⟩
  · dsimp only
    iDestruct hpost as [hbk [hbuf [hsl [hdata [herr0 hheap]]]]]
    iDestruct (err0_peek_nz c.E.Block r0) with [herr0] as [%hnz herr0]
    wp_steps; wp_branch hz
    · exfalso; exact hnz (by simpa using hz)
    · have hmf_n : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = none := by rw [htag2]; simp [mergePendingPreKeyField, hm]
      obtain ⟨hres, hpo, hso⟩ := herr_field hmf_n
      rw [htag2] at hpo hso; simp only [ProtoMergeEnv.ppkFieldP, ProtoMergeEnv.ppkFieldS] at hpo hso
      wp_steps; wp_jump
      iDestruct (Entails.of_eq (uninit152_split_8_144 (c.ab 0))) with [hab] as [hab0 hab8]
      wp_steps; wp_jump
      iApply (ppk_b158_err c sd r0 _ _ _ _ ppk padEnd
        (paCur - c.E.bytesP wt cur1 + c.E.errPushP) (saCur - c.E.bytesS wt cur1 + c.E.errPushS)
        h344 hpadEnd hres (by omega) (by omega))
      dsimp only [PpkOwn]; iFrame!
  · dsimp only
    iDestruct hpost as [%hp [hbk [hcur [hdata hheap]]]]
    obtain ⟨hr0, hcur2_le, hcur2_drop⟩ := hp; subst hr0
    wp_steps; wp_branch hz
    · have hmf_s : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some ({ ppk with baseKey := v2 }, cur2) := by
        rw [htag2]; simp [mergePendingPreKeyField, hm]
      obtain ⟨k, hkl, hk⟩ := mergePendingPreKeyField_some_drop hmf_s
      have hcur2_le1 : cur2.length ≤ cur1.length := by rw [hk, List.length_drop]; omega
      iApply (hB134 { ppk with baseKey := v2 } cur2 _
        (paCur - c.E.bytesP wt cur1) (saCur - c.E.bytesS wt cur1) (v128_preserve_trunc64 hv' _)
        hmf_s hcur2_le hcur2_drop hcur2_le1
        (by rw [htag2]; simp only [ProtoMergeEnv.ppkFieldP]; omega)
        (by rw [htag2]; simp only [ProtoMergeEnv.ppkFieldS]; omega))
      dsimp only [PpkOwn]; iFrame!
    · exfalso; simp at hz

private theorem ppk_b116_dispatch (targetRem fuel : Nat) (d1 key : BitVec 64) (v' : BitVec 128)
    (padEnd : List (BitVec 8)) (ppk : ProtoPendingPreKeyData) (b0 : BitVec 8) (rest cur1 : List (BitVec 8))
    (paCur saCur : Nat) (hv' : v'.truncate 64 = 1#64)
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpadEnd : padEnd.length = 4)
    (hd32 : c.depth < 2 ^ 32) (hd1_eq : d1.truncate 32 = BitVec.ofNat 32 (c.depth - 1))
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hnot_le : ¬ (b0 :: rest).length ≤ targetRem)
    (hdv : decodeVarint (b0 :: rest) = some (key, cur1))
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hpa_in : genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP targetRem (fuel + 1) ppk (b0 :: rest) ≤ paCur)
    (hsa_in : genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS targetRem (fuel + 1) ppk (b0 :: rest) ≤ saCur)
    (hpa_ve : c.E.errP ≤ paCur) (hsa_ve : c.E.errS ≤ saCur)
    (herr_out : decodeSubmessageLoop (mergePendingPreKeyField (c.depth - 1)) targetRem (fuel + 1) ppk (b0 :: rest) = none →
      c.res = none ∧
      c.physOut ≤ paCur - genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP targetRem (fuel + 1) ppk (b0 :: rest) ∧
      c.slotsOut ≤ saCur - genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS targetRem (fuel + 1) ppk (b0 :: rest))
    (hcontinue : ∀ (tag : Nat) (wt : WireType) (ppk1 : ProtoPendingPreKeyData) (cur2 : List (BitVec 8))
      (v'' : BitVec 128) (pa1 sa1 : Nat),
      v''.truncate 64 = 1#64 →
      decodeKey (b0 :: rest) = some ((tag, wt), cur1) →
      mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some (ppk1, cur2) →
      cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
      cur2.length ≤ cur1.length →
      paCur - c.E.ppkFieldP ppk tag wt cur1 ≤ pa1 →
      saCur - c.E.ppkFieldS ppk tag wt cur1 ≤ sa1 →
      (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PpkOwn c sd ppk1 padEnd ∗
        c.cur cur2 ∗
        ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap pa1 sa1) ⊢
        c.wp 107 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem), .i64 c.selfPtr,
          .i64 d1, .v128 v'', .i64 (c.selfPtr + 0xf8#64)]) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PpkOwn c sd ppk padEnd ∗
      c.cur cur1 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 116 [.i64 key, .i64 c.selfPtr, .i64 c.bufPtrPtr, .i64 d1, .v128 v',
        .i64 (c.selfPtr + 0xf8#64), .i64 (BitVec.ofNat 64 targetRem)] := by
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  dsimp only [PpkOwn]
  iStart as [#hctx [hab [[hss [hbk [hpid [hts [hspkid hpad]]]]] [hcur [hdata hheap]]]]]
  wp_steps; wp_branch hhi
  · have hdk_n : decodeKey (b0 :: rest) = none := decodeKey_none_of_hi32 hdv (by simpa using hhi)
    ppk_key_err_pair ((6#64 &&& 281474976710655#64 ||| 9223372036854775808#64) - 2#64) key 4 (wp_steps; wp_jump; wp_steps; wp_jump)
  · wp_steps; wp_branch hcs
    · have hwt_ge6' : key.toNat &&& 7 ≥ 6 := by
        have h : 6#64 ≤ (key &&& 7#64) := by simpa [AtomSep.conditionHolds_CS_subPState] using hcs
        rw [BitVec.le_def, BitVec.toNat_and] at h; simpa using h
      have hdk_n : decodeKey (b0 :: rest) = none := decodeKey_none_of_wt_ge6 hdv (by simpa using hhi) hwt_ge6'
      ppk_key_err_pair 9223372036854775811#64 (key &&& 7#64) 3 (wp_steps; wp_jump)
    · have hwt_lt6_bv : (key &&& 7#64) < 6#64 := by simpa [AtomSep.conditionHolds_CS_subPState] using hcs
      have hwt_lt6' : key.toNat &&& 7 < 6 := by
        have h := hwt_lt6_bv; rw [BitVec.lt_def, BitVec.toNat_and] at h; simpa using h
      wp_steps; wp_branch htag0
      · have hdk_n : decodeKey (b0 :: rest) = none := decodeKey_none_of_tag0 hdv (by simpa using hhi) hwt_lt6' (by simpa using htag0)
        have hln : decodeSubmessageLoop (mergePendingPreKeyField (c.depth - 1)) targetRem (fuel + 1) ppk (b0 :: rest) = none := by
          rw [decodeSubmessageLoop]; simp only [hnot_le, ↓reduceIte, hdk_n]
        have hcp : genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP targetRem (fuel + 1) ppk (b0 :: rest) = c.E.errP := by
          rw [genLoopCost]; simp only [hnot_le, ↓reduceIte, hdk_n]
        have hcs' : genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS targetRem (fuel + 1) ppk (b0 :: rest) = c.E.errS := by
          rw [genLoopCost]; simp only [hnot_le, ↓reduceIte, hdk_n]
        obtain ⟨hres, hpo, hso⟩ := herr_out hln
        rw [hcp] at hpa_in hpo; rw [hcs'] at hsa_in hso
        wp_steps; wp_jump
        iMod (ptsTo_forget_cursor c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur1.length)) cur1) with [hcur] as [hbuf hsl]
        iDestruct (pack_session_with_ppk c.E.Block c.selfPtr sd ppk padEnd h344 hpadEnd) with [hss hbk hpid hts hspkid hpad] as hsd
        iApply (ss_b100_err c _ { sd with pendingPreKey := some ppk } paCur saCur hres
          (fun pad40 hp40 => prostKindNonOwning_of_word pad40 hp40 (k := 5) (by decide) (by decide))
          (by omega) (by omega))
        iFrame!
      · obtain ⟨wt, hwt_bv64, htag_bv32, _htag_ge1, htag29, hdk_s⟩ :=
          decodeKey_some_of_valid hdv (by simpa using hhi) hwt_lt6_bv (by simpa using htag0)
        let tag := key.toNat / 8
        have htag_eq32 : (key.truncate 32 >>> 3).toNat = tag := by
          rw [htag_bv32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have htag_bv : (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)).truncate 32 = BitVec.ofNat 32 tag := by
          rw [show (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)).truncate 32 = key.truncate 32 >>> 3 by bv_solve]; exact htag_bv32
        have hwt_bv : (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32)).truncate 8 = BitVec.ofNat 8 wt.toNat := by
          rw [show (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32)).truncate 8 = (key &&& 7#64).truncate 8 by bv_solve, hwt_bv64]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
        have hcostP_eq : genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP targetRem (fuel + 1) ppk (b0 :: rest) =
            c.E.errP + c.E.ppkFieldP ppk tag wt cur1 +
              match mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 with
              | none => 0
              | some (st', bs2) => genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP targetRem fuel st' bs2 := by
          rw [genLoopCost]; simp only [hnot_le, ↓reduceIte, hdk_s]; dsimp only [tag]
          cases mergePendingPreKeyField (c.depth - 1) ppk (key.toNat / 8) wt cur1 <;> rfl
        have hcostS_eq : genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS targetRem (fuel + 1) ppk (b0 :: rest) =
            c.E.errS + c.E.ppkFieldS ppk tag wt cur1 +
              match mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 with
              | none => 0
              | some (st', bs2) => genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS targetRem fuel st' bs2 := by
          rw [genLoopCost]; simp only [hnot_le, ↓reduceIte, hdk_s]; dsimp only [tag]
          cases mergePendingPreKeyField (c.depth - 1) ppk (key.toNat / 8) wt cur1 <;> rfl
        have herr_field : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = none →
            c.res = none ∧ c.physOut + c.E.ppkFieldP ppk tag wt cur1 ≤ paCur ∧
              c.slotsOut + c.E.ppkFieldS ppk tag wt cur1 ≤ saCur := by
          intro hmf_n
          have hln : decodeSubmessageLoop (mergePendingPreKeyField (c.depth - 1)) targetRem (fuel + 1) ppk (b0 :: rest) = none := by
            rw [decodeSubmessageLoop]; simp only [hnot_le, ↓reduceIte, hdk_s]; rw [hmf_n]
          have hcp : genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP targetRem (fuel + 1) ppk (b0 :: rest) =
              c.E.errP + c.E.ppkFieldP ppk tag wt cur1 := by rw [hcostP_eq, hmf_n]; simp
          have hcs' : genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS targetRem (fuel + 1) ppk (b0 :: rest) =
              c.E.errS + c.E.ppkFieldS ppk tag wt cur1 := by rw [hcostS_eq, hmf_n]; simp
          obtain ⟨hres, hpo, hso⟩ := herr_out hln
          rw [hcp] at hpa_in hpo; rw [hcs'] at hsa_in hso
          exact ⟨hres, by omega, by omega⟩
        have hB134 : ∀ (ppk1 : ProtoPendingPreKeyData) (cur2 : List (BitVec 8)) (v'' : BitVec 128) (pa1 sa1 : Nat),
            v''.truncate 64 = 1#64 →
            mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some (ppk1, cur2) →
            cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
            cur2.length ≤ cur1.length →
            paCur - c.E.ppkFieldP ppk tag wt cur1 ≤ pa1 → saCur - c.E.ppkFieldS ppk tag wt cur1 ≤ sa1 →
            (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PpkOwn c sd ppk1 padEnd ∗
              c.cur cur2 ∗
              ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap pa1 sa1) ⊢
              c.wp 134 [.i64 c.selfPtr, .i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem),
                .i64 d1, .v128 v'', .i64 (c.selfPtr + 0xf8#64)] := by
          intro ppk1 cur2 v'' pa1 sa1 hv'' hmf hcur2_le hcur2_drop hcur2_le1 hpa1 hsa1
          iStart as [#hctx [hab [hppk [hcur [hdata hheap]]]]]
          wp_steps; wp_jump; wp_steps; wp_branch hz
          · iApply (hcontinue tag wt ppk1 cur2 v'' pa1 sa1 hv'' hdk_s hmf hcur2_le hcur2_drop hcur2_le1 hpa1 hsa1); iFrame!
          · exfalso; simp at hz
        wp_steps; wp_branch hgt2
        · have htag_gt2 : 2 < tag := by
            have h : BitVec.slt 2#32 (key.truncate 32 >>> 3) = true := by
              have h0 := hgt2; simp only [AtomSep.conditionHolds_GT_subPState] at h0; clear *- h0; bv_solve
            rw [htag_bv32, BitVec.slt, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond] at h
            simp only [BitVec.toNat_ofNat, show 2 * 2 < 2 ^ 32 by decide, ↓reduceIte] at h
            rw [Nat.mod_eq_of_lt (by omega : tag < 2 ^ 32), ite_eq_left_iff.mpr (fun hn => absurd (by omega) hn)] at h
            omega
          iApply (ppk_b124_gt2 c sd targetRem wt tag d1 key v' padEnd ppk cur1 paCur saCur hv'
            h344 hpadEnd hd32 hd1_eq htag29 htag_eq32 htag_gt2 hwt_bv htag_bv
            hbs_cap hbnd hcur1_le hcur1_drop hpa_ve hsa_ve herr_field hB134
            (fun cur2 v'' hv'' hmf hle2 hdrop2 hle1 => hcontinue tag wt ppk cur2 v'' paCur saCur hv'' hdk_s hmf hle2 hdrop2 hle1 (by omega) (by omega)))
          dsimp only [PpkOwn]; iFrame!
        · have htag_le2 : tag ≤ 2 := by
            have h : BitVec.slt 2#32 (key.truncate 32 >>> 3) = false := by
              have h0 := hgt2; simp only [AtomSep.conditionHolds_GT_subPState] at h0; clear *- h0; bv_solve
            rw [htag_bv32, BitVec.slt, decide_eq_false_iff_not, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond] at h
            simp only [BitVec.toNat_ofNat, show 2 * 2 < 2 ^ 32 by decide, ↓reduceIte] at h
            rw [Nat.mod_eq_of_lt (by omega : tag < 2 ^ 32), ite_eq_left_iff.mpr (fun hn => absurd (by omega) hn)] at h
            omega
          wp_steps; wp_branch ht1
          · have htag1 : tag = 1 := by
              have h : key.truncate 32 >>> 3 = 1#32 := by
                have h0 := ht1; simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at h0; clear *- h0; bv_solve
              have h2 := congrArg BitVec.toNat h; rw [htag_eq32] at h2; exact h2
            cases hpid_eq : ppk.preKeyId with
            | some oldId =>
              dsimp only [OptPpkIdOwn]
              iDestruct hpid as [ht1p holdId]; dsimp only [ptsToU32]
              wp_steps; wp_branch hbit
              · iApply (ppk_b131_tag1 c sd targetRem wt tag d1 key v' oldId padEnd ppk cur1 paCur saCur hv' htag1
                  h344 hpadEnd hwt_bv hbs_cap hbnd hcur1_le hcur1_drop hpa_ve hsa_ve herr_field hB134)
                dsimp only [ptsToU32]; iFrame!
              · exfalso; exact absurd hbit (by decide)
            | none =>
              dsimp only [OptPpkIdOwn]
              iDestruct hpid as ⟨%padId, %hpadId, ht0p, hpadIdM⟩
              dsimp only [ptsToU32]
              wp_steps; wp_branch hbit
              · exfalso; exact absurd hbit (by decide)
              · rw [show c.selfPtr + 0x114#64 = (c.selfPtr + 0x110#64) + 4#64 by bv_omega]
                iDestruct (Entails.of_eq (ptsTo_join_u32_pad4 (c.selfPtr + 0x110#64) 0#32 padId hpadId)) with [ht0p hpadIdM] as h110
                iMod (ptsTo_forget_bytes (c.selfPtr + 0x110#64) (leBytes32 0#32 ++ padId) 8 (by simp [hpadId])) with [h110] as h110
                wp_steps; wp_jump
                have hsp1 : ptsTo (c.selfPtr + 0x110#64) .full (leBytes64 (v'.truncate 64)) =
                    (ptsToU32 (c.selfPtr + 0x110#64) .full 1#32 ∗ ptsToU32 (c.selfPtr + 0x114#64) .full 0#32) := by
                  rw [hv']; change ptsToU64 (c.selfPtr + 0x110#64) .full 1#64 = _
                  rw [ptsToU64_one_split, show (c.selfPtr + 0x110#64) + 4#64 = c.selfPtr + 0x114#64 by bv_omega]
                iDestruct (Entails.of_eq hsp1) with [h110] as [ht1p h0id]
                iApply (ppk_b131_tag1 c sd targetRem wt tag d1 key v' 0#32 padEnd ppk cur1 paCur saCur hv' htag1
                  h344 hpadEnd hwt_bv hbs_cap hbnd hcur1_le hcur1_drop hpa_ve hsa_ve herr_field hB134)
                iFrame!
          · have htag_ne1 : tag ≠ 1 := fun h => by
              have h1 : key.truncate 32 >>> 3 = 1#32 := BitVec.eq_of_toNat_eq (by rw [htag_eq32]; exact h)
              simp [h1] at ht1
            wp_steps; wp_branch ht2
            · have htag_ne2 : tag ≠ 2 := fun h => by
                have h2 : key.truncate 32 >>> 3 = 2#32 := BitVec.eq_of_toNat_eq (by rw [htag_eq32]; exact h)
                simp [h2] at ht2
              iApply (ppk_b128_skip c sd targetRem wt tag d1 key v' padEnd ppk cur1 paCur saCur hv'
                h344 hpadEnd hd32 hd1_eq htag29 hwt_bv htag_bv htag_ne1 htag_ne2 (by omega) (by omega)
                hbs_cap hbnd hcur1_le hcur1_drop hpa_ve hsa_ve herr_field
                (fun cur2 v'' hv'' hmf hle2 hdrop2 hle1 => hcontinue tag wt ppk cur2 v'' paCur saCur hv'' hdk_s hmf hle2 hdrop2 hle1 (by omega) (by omega)))
              dsimp only [PpkOwn]; iFrame!
            · have htag2 : tag = 2 := by
                have h : key.truncate 32 >>> 3 = 2#32 := by
                  have h0 := ht2; simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at h0; clear *- h0; bv_solve
                have h2 := congrArg BitVec.toNat h; rw [htag_eq32] at h2; exact h2
              have hbp_ge : c.E.bytesP wt cur1 ≤ paCur := by
                rw [hcostP_eq, htag2] at hpa_in; simp only [ProtoMergeEnv.ppkFieldP] at hpa_in; omega
              have hbs_ge : c.E.bytesS wt cur1 ≤ saCur := by
                rw [hcostS_eq, htag2] at hsa_in; simp only [ProtoMergeEnv.ppkFieldS] at hsa_in; omega
              iApply (ppk_b122_tag2 c sd targetRem wt tag d1 key v' padEnd ppk cur1 paCur saCur hv' htag2
                h344 hpadEnd hwt_bv hbs_cap hbnd hcur1_le hcur1_drop hbp_ge hbs_ge herr_field hB134)
              dsimp only [PpkOwn]; iFrame!

private theorem ppk_b112_slice (targetRem fuel : Nat) (d1 : BitVec 64) (v128 : BitVec 128)
    (padEnd : List (BitVec 8)) (ppk : ProtoPendingPreKeyData) (b0 : BitVec 8) (rest : List (BitVec 8))
    (paCur saCur : Nat) (hv128 : v128.truncate 64 = 1#64)
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpadEnd : padEnd.length = 4)
    (hbp8 : c.bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl16 : c.slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hcur_le : (b0 :: rest).length ≤ c.bs.length) (hdrop : b0 :: rest = c.bs.drop (c.bs.length - (b0 :: rest).length))
    (hnot_le : ¬ (b0 :: rest).length ≤ targetRem)
    (hsafe : 11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast (List.cons_ne_nil _ _)).getLsbD 7 = false)
    (hpa_in : genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP targetRem (fuel + 1) ppk (b0 :: rest) ≤ paCur)
    (hsa_in : genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS targetRem (fuel + 1) ppk (b0 :: rest) ≤ saCur)
    (hpa_ve : c.E.errP ≤ paCur) (hsa_ve : c.E.errS ≤ saCur)
    (herr_out : decodeSubmessageLoop (mergePendingPreKeyField (c.depth - 1)) targetRem (fuel + 1) ppk (b0 :: rest) = none →
      c.res = none ∧
      c.physOut ≤ paCur - genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP targetRem (fuel + 1) ppk (b0 :: rest) ∧
      c.slotsOut ≤ saCur - genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS targetRem (fuel + 1) ppk (b0 :: rest))
    (hB116 : ∀ (key : BitVec 64) (cur1 : List (BitVec 8)) (v' : BitVec 128),
      v'.truncate 64 = 1#64 →
      decodeVarint (b0 :: rest) = some (key, cur1) →
      cur1.length ≤ c.bs.length → cur1 = c.bs.drop (c.bs.length - cur1.length) →
      (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PpkOwn c sd ppk padEnd ∗
        c.cur cur1 ∗
        ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
        c.wp 116 [.i64 key, .i64 c.selfPtr, .i64 c.bufPtrPtr, .i64 d1, .v128 v',
          .i64 (c.selfPtr + 0xf8#64), .i64 (BitVec.ofNat 64 targetRem)]) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PpkOwn c sd ppk padEnd ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
      ptsToU64 c.slicePtr .full (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))) ∗
      ptsToU64 (c.slicePtr + 8#64) .full (BitVec.ofNat 64 (rest.length + 1)) ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 112 [.i64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))),
        .i64 (BitVec.ofNat 64 (rest.length + 1)), .i64 c.slicePtr, .i64 c.selfPtr,
        .i64 c.bufPtrPtr, .i64 d1, .v128 v128, .i64 (c.selfPtr + 0xf8#64), .i64 (BitVec.ofNat 64 targetRem)] := by
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  ppk_varint_slice ⟨rfl, rfl, rfl, ⟨List.cons_ne_nil _ _, hsafe⟩, hcur_le, hdrop, hbs_cap,
      by simpa using c.ab0_off_bound 0 24 (by decide), hbnd, hpa_ve, hsa_ve⟩ (
    obtain ⟨hnlt, hcur1_le, hcur1_drop, hcur_adv⟩ := slice_varint_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop hdv
    wp_steps; wp_branch hbit; · exfalso; exact absurd hbit (by decide)
    dsimp only [ptsToU64]; wp_steps; wp_branch hcc
    · exfalso; exact absurd (by clear *- hcc; simp at hcc; bv_omega) hnlt
    · wp_steps; wp_jump; wp_steps; wp_jump
      iMod (forget_res24_ok_152 (c.ab 0) vOut (BitVec.ofNat 64 (rest.length + 1 - cur1.length))) with [ht0a ht0b hvOut hadv hab128] as hab
      simp only [List.length_cons]; dsimp only [ptsToU64] at hcur_adv
      iDestruct (hcur_adv) with [hbuf hsl0 hsl8] as hcur
      iApply (hB116 vOut cur1 _ (v128_preserve_trunc64 hv128 _) hdv hcur1_le hcur1_drop); iFrame!
  ) (
    wp_steps; wp_branch hbit
    · have hdk_n := decodeKey_none_of_varint_none hdv
      have hln : decodeSubmessageLoop (mergePendingPreKeyField (c.depth - 1)) targetRem (fuel + 1) ppk (b0 :: rest) = none := by
        rw [decodeSubmessageLoop]; simp only [hnot_le, ↓reduceIte, hdk_n]
      have hcp : genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP targetRem (fuel + 1) ppk (b0 :: rest) = c.E.errP := by
        rw [genLoopCost]; simp only [hnot_le, ↓reduceIte, hdk_n]
      have hcs' : genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS targetRem (fuel + 1) ppk (b0 :: rest) = c.E.errS := by
        rw [genLoopCost]; simp only [hnot_le, ↓reduceIte, hdk_n]
      obtain ⟨hres, hpo, hso⟩ := herr_out hln
      rw [hcp] at hpa_in hpo; rw [hcs'] at hsa_in hso
      dsimp only [ptsToU64]; wp_steps; wp_jump
      iMod (forget_res24_err_152 (c.ab 0) boxPtr hpad8_len) with [ht1a ht1b hbox hpad8 hab128] as hab
      iMod (forget_slice16_pair c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))) (BitVec.ofNat 64 (rest.length + 1))) with [hsl0 hsl8] as hsl
      iDestruct (prostDecodeErrLe_of_err0 c.E.Block 2 boxPtr) with [herr0] as herr
      iDestruct (pack_ppkOwn c sd ppk padEnd h344 hpadEnd) with [hppk] as hsd
      iApply (ss_b102_err_le2 c 0 boxPtr { sd with pendingPreKey := some ppk } (paCur - c.E.err72P) (saCur - c.E.err72S) hres (by decide) (by omega) (by omega)); iFrame!
    · exfalso; exact absurd hbit (by decide)
  )

private theorem ppk_loop_b107 (targetRem : Nat) (d1 : BitVec 64) (padEnd : List (BitVec 8))
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpadEnd : padEnd.length = 4)
    (hd32 : c.depth < 2 ^ 32) (hd1_eq : d1.truncate 32 = BitVec.ofNat 32 (c.depth - 1))
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hrem_le : targetRem ≤ c.bs.length) :
    ∀ (fuel : Nat) (ppk : ProtoPendingPreKeyData) (cur : List (BitVec 8))
      (v128 : BitVec 128) (paCur saCur : Nat),
      v128.truncate 64 = 1#64 →
      cur.length - targetRem < fuel →
      cur.length ≤ c.bs.length → cur = c.bs.drop (c.bs.length - cur.length) →
      genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP targetRem fuel ppk cur ≤ paCur →
      genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS targetRem fuel ppk cur ≤ saCur →
      (decodeSubmessageLoop (mergePendingPreKeyField (c.depth - 1)) targetRem fuel ppk cur = none →
        c.res = none ∧
        c.physOut ≤ paCur - genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP targetRem fuel ppk cur ∧
        c.slotsOut ≤ saCur - genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS targetRem fuel ppk cur) →
      (∀ ppk' cur', decodeSubmessageLoop (mergePendingPreKeyField (c.depth - 1)) targetRem fuel ppk cur = some (ppk', cur') →
        c.res = some ({ sd with pendingPreKey := some ppk' }, cur') ∧
        c.physOut ≤ paCur - genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP targetRem fuel ppk cur ∧
        c.slotsOut ≤ saCur - genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS targetRem fuel ppk cur) →
      (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PpkOwn c sd ppk padEnd ∗
        c.cur cur ∗
        ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
        c.wp 107 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem), .i64 c.selfPtr,
          .i64 d1, .v128 v128, .i64 (c.selfPtr + 0xf8#64)] := by
  have hbs_lt64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have hrem_lt64 : targetRem < 2 ^ 64 := by omega
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ fuel ih =>
    intro ppk cur v128 paCur saCur hv128 hfuel hcur_le hdrop hpa_in hsa_in herr_out hok_out
    have hcur_lt64 : cur.length < 2 ^ 64 := by omega
    iStart as [#hctx [hab [hppk [hcur [hdata hheap]]]]]
    dsimp only [SSCtx.cur, ProstBufCursorOwn]
    iDestruct hcur as [%hp_c [hbuf [hsl0 hsl8]]]
    obtain ⟨hbp8, hsl16, hcur_bnd⟩ := hp_c
    dsimp only [ptsToU64]
    wp_steps; wp_branch hls
    · have hle_rem : cur.length ≤ targetRem := by
        have h : BitVec.ofNat 64 cur.length ≤ BitVec.ofNat 64 targetRem := by clear *- hls; simp at hls; bv_omega
        rwa [BitVec.le_def, ofNat64_toNat hcur_lt64, ofNat64_toNat hrem_lt64] at h
      wp_steps; wp_branch hne_rem
      · have hne_n : cur.length ≠ targetRem := fun heq => by subst heq; simp at hne_rem
        have hln : decodeSubmessageLoop (mergePendingPreKeyField (c.depth - 1)) targetRem (fuel + 1) ppk cur = none := by
          simp [decodeSubmessageLoop, hle_rem, hne_n]
        have hcp : genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP targetRem (fuel + 1) ppk cur = c.E.errP := by
          simp [genLoopCost, hle_rem, hne_n]
        have hcs : genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS targetRem (fuel + 1) ppk cur = c.E.errS := by
          simp [genLoopCost, hle_rem, hne_n]
        obtain ⟨hres, hpo, hso⟩ := herr_out hln
        rw [hcp] at hpa_in hpo; rw [hcs] at hsa_in hso
        wp_steps; wp_jump
        iMod (forget_slice16_pair c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur.length)) (BitVec.ofNat 64 cur.length)) with [hsl0 hsl8] as hsl
        iDestruct (pack_ppkOwn c sd ppk padEnd h344 hpadEnd) with [hppk] as hsd
        iApply (ss_b100_err c _ { sd with pendingPreKey := some ppk } paCur saCur hres
          (fun pad40 hp40 => prostKindNonOwning_of_word pad40 hp40 (k := 8) (by decide) (by decide))
          (by omega) (by omega))
        iFrame!
      · have heq_n : cur.length = targetRem := by
          have h : BitVec.ofNat 64 cur.length = BitVec.ofNat 64 targetRem := by clear *- hne_rem; simp at hne_rem; bv_omega
          have ht := congrArg BitVec.toNat h
          rwa [ofNat64_toNat hcur_lt64, ofNat64_toNat hrem_lt64] at ht
        have hlok : decodeSubmessageLoop (mergePendingPreKeyField (c.depth - 1)) targetRem (fuel + 1) ppk cur = some (ppk, cur) := by
          simp [decodeSubmessageLoop, heq_n]
        have hcp : genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP targetRem (fuel + 1) ppk cur = 0 := by
          simp [genLoopCost, heq_n]
        have hcs : genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS targetRem (fuel + 1) ppk cur = 0 := by
          simp [genLoopCost, heq_n]
        obtain ⟨hres, hpo, hso⟩ := hok_out ppk cur hlok
        rw [hcp] at hpo; rw [hcs] at hso
        iDestruct (pack_cursor_u64 hbp8 hsl16 hcur_bnd) with [hbuf hsl0 hsl8] as hcur
        iDestruct (pack_ppkOwn c sd ppk padEnd h344 hpadEnd) with [hppk] as hsd
        iApply (ss_b142_ok c { sd with pendingPreKey := some ppk } cur paCur saCur hres (by omega) (by omega))
        iFrame!
    · have hgt_rem : targetRem < cur.length := by
        have h : BitVec.ofNat 64 targetRem < BitVec.ofNat 64 cur.length := by clear *- hls; simp at hls; bv_omega
        rwa [BitVec.lt_def, ofNat64_toNat hcur_lt64, ofNat64_toNat hrem_lt64] at h
      have hnot_le : ¬ cur.length ≤ targetRem := by omega
      cases cur with
      | nil => simp at hgt_rem
      | cons b0 rest =>
        simp only [List.length_cons] at hcur_lt64 hcur_bnd hgt_rem hfuel ⊢
        have hne : b0 :: rest ≠ [] := List.cons_ne_nil _ _
        have hpa_ve : c.E.errP ≤ paCur := by
          have : c.E.errP ≤ genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP targetRem (fuel + 1) ppk (b0 :: rest) := by
            rw [genLoopCost]; simp only [hnot_le, ↓reduceIte]; cases decodeKey (b0 :: rest) <;> dsimp only <;> omega
          omega
        have hsa_ve : c.E.errS ≤ saCur := by
          have : c.E.errS ≤ genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS targetRem (fuel + 1) ppk (b0 :: rest) := by
            rw [genLoopCost]; simp only [hnot_le, ↓reduceIte]; cases decodeKey (b0 :: rest) <;> dsimp only <;> omega
          omega
        have hB116 : ∀ (key : BitVec 64) (cur1 : List (BitVec 8)) (v' : BitVec 128),
            v'.truncate 64 = 1#64 →
            decodeVarint (b0 :: rest) = some (key, cur1) →
            cur1.length ≤ c.bs.length → cur1 = c.bs.drop (c.bs.length - cur1.length) →
            (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PpkOwn c sd ppk padEnd ∗
              c.cur cur1 ∗
              ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
              c.wp 116 [.i64 key, .i64 c.selfPtr, .i64 c.bufPtrPtr, .i64 d1, .v128 v',
                .i64 (c.selfPtr + 0xf8#64), .i64 (BitVec.ofNat 64 targetRem)] := by
          intro key cur1 v' hv' hdv hcur1_le hcur1_drop
          have hcur1_lt : cur1.length < (b0 :: rest).length :=
            (LibsignalBinary.Proofs.Protocol.SessionMerge3a.decodeVarint_len_drop hdv).2.1
          exact ppk_b116_dispatch c sd targetRem fuel d1 key v' padEnd ppk b0 rest cur1 paCur saCur hv'
            h344 hpadEnd hd32 hd1_eq hbs_cap hbnd hnot_le hdv hcur1_le hcur1_drop hpa_in hsa_in hpa_ve hsa_ve herr_out
            (fun tag wt ppk1 cur2 v'' pa1 sa1 hv'' hdk_s hmf hcur2_le hcur2_drop hcur2_le1 hpa1 hsa1 => by
              have hcp : genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP targetRem (fuel + 1) ppk (b0 :: rest) =
                  c.E.errP + c.E.ppkFieldP ppk tag wt cur1 +
                    genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP targetRem fuel ppk1 cur2 := by
                rw [genLoopCost]; simp only [hnot_le, ↓reduceIte, hdk_s]; rw [hmf]
              have hcs' : genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS targetRem (fuel + 1) ppk (b0 :: rest) =
                  c.E.errS + c.E.ppkFieldS ppk tag wt cur1 +
                    genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS targetRem fuel ppk1 cur2 := by
                rw [genLoopCost]; simp only [hnot_le, ↓reduceIte, hdk_s]; rw [hmf]
              have hloop_step : decodeSubmessageLoop (mergePendingPreKeyField (c.depth - 1)) targetRem (fuel + 1) ppk (b0 :: rest) =
                  decodeSubmessageLoop (mergePendingPreKeyField (c.depth - 1)) targetRem fuel ppk1 cur2 := by
                rw [decodeSubmessageLoop]; simp only [hnot_le, ↓reduceIte, hdk_s]; rw [hmf]
              simp only [List.length_cons] at hcur1_lt
              exact ih ppk1 cur2 v'' pa1 sa1 hv'' (by omega) hcur2_le hcur2_drop
                (by rw [hcp] at hpa_in; omega) (by rw [hcs'] at hsa_in; omega)
                (fun hn => by rw [← hloop_step] at hn; obtain ⟨hres, hpo, hso⟩ := herr_out hn; rw [hcp] at hpo; rw [hcs'] at hso; exact ⟨hres, by omega, by omega⟩)
                (fun p' c' hs => by rw [← hloop_step] at hs; obtain ⟨hres, hpo, hso⟩ := hok_out p' c' hs; rw [hcp] at hpo; rw [hcs'] at hso; exact ⟨hres, by omega, by omega⟩))
        have hsub_b0 := ptsTo_sub_cons_u8 (dataPtr := c.dataPtr) (dq := c.dq) (bs := c.bs) (b0 := b0) (rest := rest)
          hbs_cap hbnd hcur_le hdrop
        dsimp only [AtomSep.ptsToU8] at hsub_b0; simp only [List.length_cons] at hsub_b0
        iDestruct (Entails.of_eq hsub_b0) with [hdata] as [hdataP [hb0 hdataR]]
        wp_steps
        rw [show c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1) + 1) =
            c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1)) + 1#64 by
          simp only [BitVec.ofNat_add, BitVec.add_assoc]]
        iDestruct (Entails.of_eq hsub_b0.symm) with [hdataP hb0 hdataR] as hdata
        wp_branch hmsb
        · wp_steps; wp_branch hhi10
          · have h11 : 11 ≤ (b0 :: rest).length := by
              have h : 10#64 < BitVec.ofNat 64 (rest.length + 1) := by clear *- hhi10; simp at hhi10; bv_omega
              rw [BitVec.lt_def, show (10#64 : BitVec 64).toNat = 10 from rfl, ofNat64_toNat hcur_lt64] at h
              simp; omega
            iApply (ppk_b112_slice c sd targetRem fuel d1 v128 padEnd ppk b0 rest paCur saCur hv128
              h344 hpadEnd hbp8 hsl16 hbs_cap hbnd hcur_le hdrop hnot_le (Or.inl h11)
              hpa_in hsa_in hpa_ve hsa_ve herr_out hB116)
            dsimp only [ptsToU64]; iFrame!
          · have hsub_last := ptsTo_sub_last_u8 (dataPtr := c.dataPtr) (dq := c.dq) (bs := c.bs) (cur := b0 :: rest)
              hne hbs_cap hbnd hcur_le hdrop
            dsimp only [AtomSep.ptsToU8] at hsub_last; simp only [List.length_cons] at hsub_last
            have hlast_eq : ptsTo (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1) + (rest.length + 1) + 18446744073709551615)) c.dq [(b0 :: rest).getLast hne] =
                ptsTo ((c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))) + BitVec.ofNat 64 (rest.length + 1) + 0xffffffffffffffff#64) c.dq [(b0 :: rest).getLast hne] :=
              congrArg (fun a => ptsTo a c.dq [(b0 :: rest).getLast hne]) (by simp only [BitVec.ofNat_add, BitVec.add_assoc])
            iDestruct (Entails.of_eq hsub_last) with [hdata] as [hdataP [hlast hdataR]]
            rw [hlast_eq]
            wp_steps; wp_branch hlast_hi
            · iDestruct (Entails.of_eq hsub_last.symm) with [hdataP hlast hdataR] as hdata
              iDestruct (pack_cursor_u64 (cur := b0 :: rest) hbp8 hsl16 (by rw [List.length_cons]; exact hcur_bnd)) with [hbuf hsl0 hsl8] as hcur
              ppk_varint_slow hcur_le hdrop (
                iApply (hB116 vOut cur1 _ (v128_preserve_trunc64 hv128 _) hdv hcur1_le hcur1_drop); iFrame!
              ) (
                wp_steps; wp_jump; have hdk_n := decodeKey_none_of_varint_none hdv
                have hln : decodeSubmessageLoop (mergePendingPreKeyField (c.depth - 1)) targetRem (fuel + 1) ppk (b0 :: rest) = none := by
                  rw [decodeSubmessageLoop]; simp only [hnot_le, ↓reduceIte, hdk_n]
                have hcp : genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP targetRem (fuel + 1) ppk (b0 :: rest) = c.E.errP := by
                  rw [genLoopCost]; simp only [hnot_le, ↓reduceIte, hdk_n]
                have hcs' : genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS targetRem (fuel + 1) ppk (b0 :: rest) = c.E.errS := by
                  rw [genLoopCost]; simp only [hnot_le, ↓reduceIte, hdk_n]
                obtain ⟨hres, hpo, hso⟩ := herr_out hln
                rw [hcp] at hpa_in hpo; rw [hcs'] at hsa_in hso
                iMod (ptsTo_forget_sliceRef c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest).length + min 10 (b0 :: rest).length)) ((b0 :: rest).length - min 10 (b0 :: rest).length)) with [hsl] as hsl
                iDestruct (prostDecodeErrLe_of_err0 c.E.Block 2 r1) with [herr0] as herr
                iDestruct (pack_ppkOwn c sd ppk padEnd h344 hpadEnd) with [hppk] as hsd
                iApply (ss_b102_err_le2 c 0 r1 { sd with pendingPreKey := some ppk } (paCur - c.E.err72P) (saCur - c.E.err72S) hres (by decide) (by omega) (by omega)); iFrame!
              )
            · iDestruct (Entails.of_eq hsub_last.symm) with [hdataP hlast hdataR] as hdata
              have hlast_lo := lsb7_false_of_sext32_zext64_lsb31_false _ (by simpa using hlast_hi)
              iApply (ppk_b112_slice c sd targetRem fuel d1 v128 padEnd ppk b0 rest paCur saCur hv128
                h344 hpadEnd hbp8 hsl16 hbs_cap hbnd hcur_le hdrop hnot_le (Or.inr hlast_lo)
                hpa_in hsa_in hpa_ve hsa_ve herr_out hB116)
              dsimp only [ptsToU64]; iFrame!
        · have hb0_lo : b0.getLsbD 7 = false := lsb7_of_sext64_getElem hmsb
          wp_steps; wp_jump; wp_steps; wp_jump
          have hdv : decodeVarint (b0 :: rest) = some (b0.zeroExtend 64, rest) := decodeVarint_fast1 b0 rest hb0_lo
          obtain ⟨hrest_le, hrest_drop, hcur_adv⟩ := fast1_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop
          dsimp only [ptsToU64] at hcur_adv
          iDestruct (hcur_adv) with [hbuf hsl0 hsl8] as hcur
          rw [signExtend64_eq_zeroExtend64 b0 hb0_lo]
          iApply (hB116 (b0.zeroExtend 64) rest v128 hv128 hdv hrest_le hrest_drop); iFrame!

/-! ## 3. Tag 9 Entry (`B37..B42, B51, B55, B60..B63, B95..B99, B106, B163..B165`) -/

private theorem ppk_b98_check (ppk0 : ProtoPendingPreKeyData) (padEnd : List (BitVec 8))
    (b0 : BitVec 8) (rest cur1 : List (BitVec 8)) (x4' subLen : BitVec 64) (paCur saCur : Nat)
    (hmro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hbs_eq : c.bs = b0 :: rest) (hppk0 : ppk0 = sd.pendingPreKey.getD emptyPendingPreKey)
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpadEnd : padEnd.length = 4)
    (hd32 : c.depth < 2 ^ 32) (hx4' : x4'.truncate 32 = BitVec.ofNat 32 c.depth)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hdv : decodeVarint (b0 :: rest) = some (subLen, cur1))
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hres : c.res = mergeSessionStructureField c.depth sd 9 .lengthDelimited c.bs)
    (hpa : c.E.ssFieldP c.depth sd 9 .lengthDelimited c.bs ≤ paCur)
    (hsa : c.E.ssFieldS c.depth sd 9 .lengthDelimited c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 9 .lengthDelimited c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 9 .lengthDelimited c.bs) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PpkOwn c sd ppk0 padEnd ∗
      c.cur cur1 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 98 [.i64 c.bufPtrPtr, .i64 subLen, .i64 x4', .i64 c.selfPtr, .i64 (c.selfPtr + 0xf8#64)] := by
  have hbs_lt64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have hcur1_lt64 : cur1.length < 2 ^ 64 := by omega
  have hfp9 : c.E.ssFieldP c.depth sd 9 .lengthDelimited c.bs =
      genDelimitedCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP .lengthDelimited ppk0 c.bs := by
    rw [hppk0]; rfl
  have hfs9 : c.E.ssFieldS c.depth sd 9 .lengthDelimited c.bs =
      genDelimitedCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS .lengthDelimited ppk0 c.bs := by
    rw [hppk0]; rfl
  have hmf9 : mergeSessionStructureField c.depth sd 9 .lengthDelimited c.bs =
      (mergeLengthDelimited (mergePendingPreKeyField (c.depth - 1)) .lengthDelimited ppk0 c.bs).map fun (p, r) =>
        ({ sd with pendingPreKey := some p }, r) := by rw [hppk0]; rfl
  iStart as [#hctx [hab [hppk [hcur [hdata hheap]]]]]
  dsimp only [SSCtx.cur, ProstBufCursorOwn]
  iDestruct hcur as [%hp_c [hbuf [hsl0 hsl8]]]
  obtain ⟨hbp8', hsl16', hcur1_bnd⟩ := hp_c
  dsimp only [ptsToU64]
  wp_steps; wp_branch hcs
  · have hge : subLen.toNat ≤ cur1.length := by
      have h : subLen ≤ BitVec.ofNat 64 cur1.length := by clear *- hcs; simp at hcs; bv_omega
      rwa [BitVec.le_def, ofNat64_toNat hcur1_lt64] at h
    have hsub_eq : BitVec.ofNat 64 cur1.length - subLen = BitVec.ofNat 64 (cur1.length - subLen.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ofNat64_toNat hcur1_lt64]; exact hge),
          ofNat64_toNat hcur1_lt64, ofNat64_toNat (by omega)]
    have hfp : c.E.ssFieldP c.depth sd 9 .lengthDelimited c.bs =
        c.E.errP + genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP
          (cur1.length - subLen.toNat) (cur1.length + 1) ppk0 cur1 := by
      rw [hfp9, hbs_eq]; unfold genDelimitedCost; simp [hdv, Nat.not_lt.mpr hge]
    have hfs : c.E.ssFieldS c.depth sd 9 .lengthDelimited c.bs =
        c.E.errS + genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS
          (cur1.length - subLen.toNat) (cur1.length + 1) ppk0 cur1 := by
      rw [hfs9, hbs_eq]; unfold genDelimitedCost; simp [hdv, Nat.not_lt.mpr hge]
    iDestruct (ro_cst8_off0_extract hmro) with [#hctx] as [_ hro8]
    wp_steps; rw [ssCfg_symAddr_28]; wp_steps; wp_jump; rw [hsub_eq]
    iClear hro8
    iDestruct (pack_cursor_u64 hbp8' hsl16' hcur1_bnd) with [hbuf hsl0 hsl8] as hcur
    iApply (ppk_loop_b107 c sd (cur1.length - subLen.toNat) (BitVec.zeroExtend 64 (x4'.truncate 32 - 1#32)) padEnd
      h344 hpadEnd hd32 (sub_w32_one x4' c.hd2 hd32 hx4') hbs_cap hbnd (by omega)
      (cur1.length + 1) ppk0 cur1 _ paCur saCur (by decide) (by omega) hcur1_le hcur1_drop
      (by rw [hfp] at hpa; omega) (by rw [hfs] at hsa; omega)
      (fun hn => ⟨by rw [hres, hmf9, hbs_eq]; unfold mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hn],
        by rw [hfp] at hpout; omega, by rw [hfs] at hsout; omega⟩)
      (fun p' c' hs => ⟨by rw [hres, hmf9, hbs_eq]; unfold mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hs],
        by rw [hfp] at hpout; omega, by rw [hfs] at hsout; omega⟩))
    iFrame!
  · have hlt : cur1.length < subLen.toNat := by
      have h : BitVec.ofNat 64 cur1.length < subLen := by clear *- hcs; simp at hcs; bv_omega
      rwa [BitVec.lt_def, ofNat64_toNat hcur1_lt64] at h
    have hnone : c.res = none := by rw [hres, hmf9, hbs_eq]; unfold mergeLengthDelimited; simp [hdv, hlt]
    have hfp : c.E.ssFieldP c.depth sd 9 .lengthDelimited c.bs = c.E.errP := by
      rw [hfp9, hbs_eq]; unfold genDelimitedCost; simp [hdv, hlt]
    have hfs : c.E.ssFieldS c.depth sd 9 .lengthDelimited c.bs = c.E.errS := by
      rw [hfs9, hbs_eq]; unfold genDelimitedCost; simp [hdv, hlt]
    wp_steps; wp_jump
    iMod (forget_slice16_pair c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur1.length)) (BitVec.ofNat 64 cur1.length)) with [hsl0 hsl8] as hsl
    iDestruct (pack_ppkOwn c sd ppk0 padEnd h344 hpadEnd) with [hppk] as hsd
    iApply (ss_b100_err c _ { sd with pendingPreKey := some ppk0 } paCur saCur hnone
      (fun pad40 hp40 => prostKindNonOwning_of_word pad40 hp40 (k := 7) (by decide) (by decide))
      (by rw [hfp] at hpa hpout; omega) (by rw [hfs] at hsa hsout; omega))
    iFrame!

private theorem ppk_b62_slice (ppk0 : ProtoPendingPreKeyData) (padEnd : List (BitVec 8))
    (b0 : BitVec 8) (rest : List (BitVec 8)) (x4' : BitVec 64) (paCur saCur : Nat)
    (hmro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hbs_eq : c.bs = b0 :: rest) (hppk0 : ppk0 = sd.pendingPreKey.getD emptyPendingPreKey)
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpadEnd : padEnd.length = 4)
    (hbp8 : c.bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl16 : c.slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hd32 : c.depth < 2 ^ 32) (hx4' : x4'.truncate 32 = BitVec.ofNat 32 c.depth)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hsafe : 11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast (List.cons_ne_nil _ _)).getLsbD 7 = false)
    (hres : c.res = mergeSessionStructureField c.depth sd 9 .lengthDelimited c.bs)
    (hpa : c.E.ssFieldP c.depth sd 9 .lengthDelimited c.bs ≤ paCur)
    (hsa : c.E.ssFieldS c.depth sd 9 .lengthDelimited c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 9 .lengthDelimited c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 9 .lengthDelimited c.bs)
    (hpa_ve : c.E.errP ≤ paCur) (hsa_ve : c.E.errS ≤ saCur) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PpkOwn c sd ppk0 padEnd ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
      ptsToU64 c.slicePtr .full c.dataPtr ∗
      ptsToU64 (c.slicePtr + 8#64) .full (BitVec.ofNat 64 (rest.length + 1)) ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 62 [.i64 c.dataPtr, .i64 (BitVec.ofNat 64 (rest.length + 1)),
        .i64 c.slicePtr, .i64 c.selfPtr, .i64 c.bufPtrPtr, .i64 x4', .i64 (c.selfPtr + 0xf8#64)] := by
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  have hdrop0 : b0 :: rest = c.bs.drop (c.bs.length - (b0 :: rest).length) := by rw [hbs_eq]; simp
  ppk_varint_slice ⟨rfl, by rw [hbs_eq]; simp, rfl, ⟨List.cons_ne_nil _ _, hsafe⟩,
      by rw [hbs_eq], hdrop0, hbs_cap, by simpa using c.ab0_off_bound 0 24 (by decide), hbnd, hpa_ve, hsa_ve⟩ (
    obtain ⟨hnlt, hcur1_le, hcur1_drop, hcur_adv⟩ := slice_varint_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd (by rw [hbs_eq]) hdrop0 hdv
    simp only [hbs_eq, List.length_cons, Nat.sub_self, Nat.zero_add] at hcur_adv
    wp_steps; wp_branch hbit; swap; · exfalso; exact absurd hbit (by decide)
    dsimp only [ptsToU64]; wp_steps; wp_branch hcc
    · exfalso; exact absurd (by clear *- hcc; simp at hcc; bv_omega) hnlt
    · wp_steps; wp_jump; wp_steps; wp_jump
      iMod (forget_res24_ok_152 (c.ab 0) vOut (BitVec.ofNat 64 (rest.length + 1 - cur1.length))) with [ht0a ht0b hvOut hadv hab128] as hab
      have hcur_adv' : (ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
          ptsTo c.slicePtr .full (leBytes64 (c.dataPtr + BitVec.ofNat 64 (rest.length + 1 - cur1.length))) ∗
          ptsTo (c.slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (rest.length + 1) - BitVec.ofNat 64 (rest.length + 1 - cur1.length)))) ⊢
          c.cur cur1 := by
        dsimp only [SSCtx.cur]; rw [hbs_eq]; simpa [List.length_cons, ptsToU64] using hcur_adv
      iDestruct (hcur_adv') with [hbuf hsl0 hsl8] as hcur
      iApply (ppk_b98_check c sd ppk0 padEnd b0 rest cur1 (BitVec.zeroExtend 64 (x4'.truncate 32)) vOut paCur saCur
        hmro hbs_eq hppk0 h344 hpadEnd hd32 (by rw [show (BitVec.zeroExtend 64 (x4'.truncate 32)).truncate 32 = x4'.truncate 32 by bv_solve]; exact hx4')
        hbs_cap hbnd hdv hcur1_le hcur1_drop hres hpa hsa hpout hsout); iFrame!
  ) (
    wp_steps; wp_branch hbit; · exfalso; exact absurd hbit (by decide)
    have hnone : c.res = none := by rw [hres, hbs_eq]; dsimp only [mergeSessionStructureField, mergeLengthDelimited]; rw [← hppk0]; simp [hdv]
    have hfp : c.E.ssFieldP c.depth sd 9 .lengthDelimited c.bs = c.E.errP := by rw [hbs_eq]; dsimp only [ProtoMergeEnv.ssFieldP, genDelimitedCost]; rw [← hppk0]; simp [hdv]
    have hfs : c.E.ssFieldS c.depth sd 9 .lengthDelimited c.bs = c.E.errS := by rw [hbs_eq]; dsimp only [ProtoMergeEnv.ssFieldS, genDelimitedCost]; rw [← hppk0]; simp [hdv]
    dsimp only [ptsToU64]; wp_steps; wp_jump
    iMod (forget_res24_err_152 (c.ab 0) boxPtr hpad8_len) with [ht1a ht1b hbox hpad8 hab128] as hab
    iMod (forget_slice16_pair c.slicePtr c.dataPtr (BitVec.ofNat 64 (rest.length + 1))) with [hsl0 hsl8] as hsl
    iDestruct (prostDecodeErrLe_of_err0 c.E.Block 2 boxPtr) with [herr0] as herr
    iDestruct (pack_ppkOwn c sd ppk0 padEnd h344 hpadEnd) with [hppk] as hsd
    iApply (ss_b102_err_le2 c 0 boxPtr { sd with pendingPreKey := some ppk0 } (paCur - c.E.err72P) (saCur - c.E.err72S) hnone (by decide)
      (by rw [hfp] at hpa hpout; omega) (by rw [hfs] at hsa hsout; omega)); iFrame!
  )

private theorem ppk_b39_delim (wt : WireType) (ppk0 : ProtoPendingPreKeyData) (padEnd : List (BitVec 8))
    (x2 x4 : BitVec 64) (paCur saCur : Nat)
    (hmro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hppk0 : ppk0 = sd.pendingPreKey.getD emptyPendingPreKey)
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpadEnd : padEnd.length = 4)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat) (hx4 : x4.truncate 32 = BitVec.ofNat 32 c.depth)
    (hd32 : c.depth < 2 ^ 32)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hres : c.res = mergeSessionStructureField c.depth sd 9 wt c.bs)
    (hpa : c.E.ssFieldP c.depth sd 9 wt c.bs ≤ paCur) (hsa : c.E.ssFieldS c.depth sd 9 wt c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 9 wt c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 9 wt c.bs) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PpkOwn c sd ppk0 padEnd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 39 [.i64 x2, .i64 c.bufPtrPtr, .i64 x4, .i64 c.selfPtr, .i64 (c.selfPtr + 0xf8#64)] := by
  have hbs_lt64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  have hfp9 : c.E.ssFieldP c.depth sd 9 wt c.bs =
      genDelimitedCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP wt ppk0 c.bs := by rw [hppk0]; rfl
  have hfs9 : c.E.ssFieldS c.depth sd 9 wt c.bs =
      genDelimitedCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS wt ppk0 c.bs := by rw [hppk0]; rfl
  have hmf9 : mergeSessionStructureField c.depth sd 9 wt c.bs =
      (mergeLengthDelimited (mergePendingPreKeyField (c.depth - 1)) wt ppk0 c.bs).map fun (p, r) =>
        ({ sd with pendingPreKey := some p }, r) := by rw [hppk0]; rfl
  have hpa_ve : c.E.errP ≤ paCur := by
    have : c.E.errP ≤ c.E.ssFieldP c.depth sd 9 wt c.bs := by
      rw [hfp9]; unfold genDelimitedCost; split
      · cases decodeVarint c.bs with | none => exact Nat.le_refl _ | some p => dsimp only; split <;> omega
      · exact Nat.le_refl _
    omega
  have hsa_ve : c.E.errS ≤ saCur := by
    have : c.E.errS ≤ c.E.ssFieldS c.depth sd 9 wt c.bs := by
      rw [hfs9]; unfold genDelimitedCost; split
      · cases decodeVarint c.bs with | none => exact Nat.le_refl _ | some p => dsimp only; split <;> omega
      · exact Nat.le_refl _
    omega
  iStart as [#hctx [hab [hppk [hcur [hdata hheap]]]]]
  wp_steps; wp_branch hne
  · have hwt_ne : wt ≠ .lengthDelimited := by
      intro h; subst h
      have h32 : (x2.truncate 32 &&& 0xff#32) = 2#32 := by have h8 : x2.truncate 8 = 2#8 := hx2; bv_solve
      simp [h32] at hne
    have hnone : c.res = none := by rw [hres, hmf9]; unfold mergeLengthDelimited; simp [hwt_ne]
    have hfp : c.E.ssFieldP c.depth sd 9 wt c.bs = c.E.errP := by rw [hfp9]; unfold genDelimitedCost; simp [hwt_ne]
    have hfs : c.E.ssFieldS c.depth sd 9 wt c.bs = c.E.errS := by rw [hfs9]; unfold genDelimitedCost; simp [hwt_ne]
    iMod (ptsTo_forget_cursor c.bufPtrPtr c.slicePtr c.dataPtr c.bs) with [hcur] as [hbuf hsl]
    iDestruct (Entails.of_eq (uninit152_split_48_104 (c.ab 0))) with [hab] as [hab48 hab104]
    iDestruct (Entails.of_eq (uninit48_split_8_1_1_38 (c.ab 0))) with [hab48] as [h0 [h8 [h9 h10]]]
    iMaterialize h10 as ⟨%pad38, %hp38, hpad38⟩
    wp_steps; wp_jump
    have hjoin := ptsTo_join_wt_pad38 (c.ab 0) (6#64 &&& 281474976710655#64 ||| 9223372036854775808#64)
      (x2.truncate 8) ((2#32).truncate 8) pad38 hp38
    dsimp only [ptsToU64, AtomSep.ptsToU8] at hjoin
    iDestruct (Entails.of_eq hjoin) with [h0 h8 h9 hpad38] as hkb
    iDestruct (pack_ppkOwn c sd ppk0 padEnd h344 hpadEnd) with [hppk] as hsd
    iApply (ss_b101_err c { sd with pendingPreKey := some ppk0 }
      (leBytes64 (6#64 &&& 281474976710655#64 ||| 9223372036854775808#64) ++ [x2.truncate 8, (2#32).truncate 8] ++ pad38)
      paCur saCur hnone (by simp [hp38])
      (by rw [List.append_assoc]; exact prostKindNonOwning_of_word ([x2.truncate 8, (2#32).truncate 8] ++ pad38) (by simp [hp38]) (k := 6) (by decide) (by decide))
      (by rw [hfp] at hpa hpout; omega) (by rw [hfs] at hsa hsout; omega))
    iFrame!
  · have hwt2 : wt = .lengthDelimited := wt_eq_lengthDelimited_of_ne hx2 (by simpa using hne)
    subst hwt2
    dsimp only [SSCtx.cur, ProstBufCursorOwn]
    iDestruct hcur as [%hp_c [hbuf [hsl0 hsl8]]]
    obtain ⟨hbp8, hsl16, hcur_bnd⟩ := hp_c
    dsimp only [ptsToU64]
    wp_steps; wp_branch hlen0
    · have hbs0 : c.bs = [] := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff hbs_lt64).mp (by simpa using hlen0))
      have hnone : c.res = none := by rw [hres, hbs0]; rfl
      have hfp : c.E.ssFieldP c.depth sd 9 .lengthDelimited c.bs = c.E.errP := by rw [hbs0]; rfl
      have hfs : c.E.ssFieldS c.depth sd 9 .lengthDelimited c.bs = c.E.errS := by rw [hbs0]; rfl
      wp_steps; wp_jump
      iMod (forget_slice16_pair c.slicePtr c.dataPtr (BitVec.ofNat 64 c.bs.length)) with [hsl0 hsl8] as hsl
      iDestruct (pack_ppkOwn c sd ppk0 padEnd h344 hpadEnd) with [hppk] as hsd
      iApply (ss_b100_err c _ { sd with pendingPreKey := some ppk0 } paCur saCur hnone
        (fun pad40 hp40 => prostKindNonOwning_of_word pad40 hp40 (k := 1) (by decide) (by decide))
        (by rw [hfp] at hpa hpout; omega) (by rw [hfs] at hsa hsout; omega))
      iFrame!
    · cases hbs_eq : c.bs with
      | nil => rw [hbs_eq] at hlen0; simp at hlen0
      | cons b0 rest =>
        have hne_bs : b0 :: rest ≠ [] := List.cons_ne_nil _ _
        have hdrop0 : b0 :: rest = c.bs.drop (c.bs.length - (b0 :: rest).length) := by rw [hbs_eq]; simp
        have hlen_c : c.bs.length = rest.length + 1 := by rw [hbs_eq]; simp
        simp only [List.length_cons]
        have hdata_sp : ptsTo c.dataPtr c.dq (b0 :: rest) =
            (ptsTo c.dataPtr c.dq [b0] ∗ ptsTo (c.dataPtr + 1#64) c.dq rest) := by
          have := ptsTo_append (addr := c.dataPtr) (dq := c.dq) (bs1 := [b0]) (bs2 := rest)
            (by have hlt := proto_cap_lt64 hbs_cap; rw [hbs_eq] at hlt; simp at hlt ⊢; omega)
          exact this
        iDestruct (Entails.of_eq hdata_sp) with [hdata] as [hb0 hdataR]
        wp_steps
        iDestruct (Entails.of_eq hdata_sp.symm) with [hb0 hdataR] as hdata
        rw [← hbs_eq]
        wp_branch hmsb
        · wp_steps; wp_branch hhi10
          · have h11 : 11 ≤ (b0 :: rest).length := by
              have h : 10#64 < BitVec.ofNat 64 (rest.length + 1) := by clear *- hhi10; simp at hhi10; bv_omega
              rw [BitVec.lt_def, show (10#64 : BitVec 64).toNat = 10 from rfl, ofNat64_toNat (by rw [← hlen_c]; exact hbs_lt64)] at h
              simp; omega
            iApply (ppk_b62_slice c sd ppk0 padEnd b0 rest (BitVec.zeroExtend 64 (x4.truncate 32)) paCur saCur
              hmro hbs_eq hppk0 h344 hpadEnd hbp8 hsl16 hd32
              (by rw [show (BitVec.zeroExtend 64 (x4.truncate 32)).truncate 32 = x4.truncate 32 by bv_solve]; exact hx4)
              hbs_cap hbnd (Or.inl h11) hres hpa hsa hpout hsout hpa_ve hsa_ve)
            dsimp only [ptsToU64]; iFrame!
          · have hsub_last := ptsTo_sub_last_u8 (dataPtr := c.dataPtr) (dq := c.dq) (bs := c.bs) (cur := b0 :: rest)
              hne_bs hbs_cap hbnd (by rw [hbs_eq]) hdrop0
            dsimp only [AtomSep.ptsToU8] at hsub_last; simp only [hbs_eq, List.length_cons, Nat.sub_self, Nat.zero_add, BitVec.add_zero] at hsub_last
            have hlast_eq : ptsTo (c.dataPtr + BitVec.ofNat 64 (rest.length + 1 + 18446744073709551615)) c.dq [(b0 :: rest).getLast hne_bs] =
                ptsTo (c.dataPtr + BitVec.ofNat 64 (rest.length + 1) + 0xffffffffffffffff#64) c.dq [(b0 :: rest).getLast hne_bs] :=
              congrArg (fun a => ptsTo a c.dq [(b0 :: rest).getLast hne_bs]) (by simp only [BitVec.ofNat_add, BitVec.add_assoc])
            rw [hbs_eq]
            iDestruct (Entails.of_eq hsub_last) with [hdata] as [hdataP [hlast hdataR]]
            rw [hlast_eq]
            wp_steps; wp_branch hlast_hi
            · iDestruct (Entails.of_eq hsub_last.symm) with [hdataP hlast hdataR] as hdata
              rw [← hbs_eq]
              have hcur_pack : (ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsTo c.slicePtr .full (leBytes64 c.dataPtr) ∗
                  ptsTo (c.slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (rest.length + 1)))) ⊢
                  ProstBufCursorOwn c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest).length)) (b0 :: rest) := by
                rw [← hlen_c, hbs_eq, Nat.sub_self, BitVec.add_zero]
                exact pack_cursor_u64 hbp8 hsl16 (by rw [← hbs_eq]; exact hbnd)
              iDestruct (hcur_pack) with [hbuf hsl0 hsl8] as hcur
              ppk_varint_slow (by rw [hbs_eq]) hdrop0 (
                iApply (ppk_b98_check c sd ppk0 padEnd b0 rest cur1 _ vOut paCur saCur
                  hmro hbs_eq hppk0 h344 hpadEnd hd32
                  (by rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (x4.truncate 32)))).truncate 32 = x4.truncate 32 by bv_solve]; exact hx4)
                  hbs_cap hbnd hdv hcur1_le hcur1_drop hres hpa hsa hpout hsout); iFrame!
              ) (
                wp_steps; wp_branch hz1; swap; · exfalso; exact hne_r1 (by simpa using hz1)
                have hnone : c.res = none := by rw [hres, hmf9, hbs_eq]; unfold mergeLengthDelimited; simp [hdv]
                have hfp : c.E.ssFieldP c.depth sd 9 .lengthDelimited c.bs = c.E.errP := by rw [hfp9, hbs_eq]; unfold genDelimitedCost; simp [hdv]
                have hfs : c.E.ssFieldS c.depth sd 9 .lengthDelimited c.bs = c.E.errS := by rw [hfs9, hbs_eq]; unfold genDelimitedCost; simp [hdv]
                iMod (ptsTo_forget_sliceRef c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest).length + min 10 (b0 :: rest).length)) ((b0 :: rest).length - min 10 (b0 :: rest).length)) with [hsl] as hsl
                iDestruct (prostDecodeErrLe_of_err0 c.E.Block 2 r1) with [herr0] as herr
                iDestruct (pack_ppkOwn c sd ppk0 padEnd h344 hpadEnd) with [hppk] as hsd
                iApply (ss_b102_err_le2 c 0 r1 { sd with pendingPreKey := some ppk0 } (paCur - c.E.err72P) (saCur - c.E.err72S) hnone (by decide)
                  (by rw [hfp] at hpa hpout; omega) (by rw [hfs] at hsa hsout; omega)); iFrame!
              )
            · iDestruct (Entails.of_eq hsub_last.symm) with [hdataP hlast hdataR] as hdata
              rw [← hbs_eq]
              have hlast_lo := lsb7_false_of_sext32_zext64_lsb31_false _ (by simpa using hlast_hi)
              iApply (ppk_b62_slice c sd ppk0 padEnd b0 rest (BitVec.zeroExtend 64 (x4.truncate 32)) paCur saCur
                hmro hbs_eq hppk0 h344 hpadEnd hbp8 hsl16 hd32
                (by rw [show (BitVec.zeroExtend 64 (x4.truncate 32)).truncate 32 = x4.truncate 32 by bv_solve]; exact hx4)
                hbs_cap hbnd (Or.inr hlast_lo) hres hpa hsa hpout hsout hpa_ve hsa_ve)
              dsimp only [ptsToU64]; iFrame!
        · have hb0_lo : b0.getLsbD 7 = false := lsb7_of_sext64_getElem hmsb
          wp_steps; wp_jump; wp_steps; wp_jump
          have hdv : decodeVarint (b0 :: rest) = some (b0.zeroExtend 64, rest) := decodeVarint_fast1 b0 rest hb0_lo
          obtain ⟨hrest_le, hrest_drop, hcur_adv⟩ := fast1_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd (by rw [hbs_eq]) hdrop0
          simp only [hbs_eq, List.length_cons, Nat.sub_self, Nat.zero_add] at hcur_adv
          have hcur_adv' : (ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗
              ptsTo c.slicePtr .full (leBytes64 (c.dataPtr + 1#64)) ∗
              ptsTo (c.slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (rest.length + 1) - 1#64))) ⊢
              c.cur rest := by
            dsimp only [SSCtx.cur]; rw [hbs_eq]; simpa [List.length_cons, ptsToU64] using hcur_adv
          iDestruct (hcur_adv') with [hbuf hsl0 hsl8] as hcur
          rw [signExtend64_eq_zeroExtend64 b0 hb0_lo]
          iApply (ppk_b98_check c sd ppk0 padEnd b0 rest rest x4 (b0.zeroExtend 64) paCur saCur
            hmro hbs_eq hppk0 h344 hpadEnd hd32 hx4 hbs_cap hbnd hdv hrest_le hrest_drop hres hpa hsa hpout hsout)
          iFrame!

theorem ss_arm_tag9_b37 (wt : WireType) (x2 x4 : BitVec 64) (paCur saCur : Nat)
    (hmro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat) (hx4 : x4.truncate 32 = BitVec.ofNat 32 c.depth)
    (hd32 : c.depth < 2 ^ 32)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hres : c.res = mergeSessionStructureField c.depth sd 9 wt c.bs)
    (hpa : c.E.ssFieldP c.depth sd 9 wt c.bs ≤ paCur) (hsa : c.E.ssFieldS c.depth sd 9 wt c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 9 wt c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 9 wt c.bs) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 37 [.i64 c.selfPtr, .i64 x2, .i64 c.bufPtrPtr, .i64 x4] := by
  iStart as [#hctx [hab [hsd [hcur [hdata hheap]]]]]
  iDestruct (unpack_session_ppk c.E.Block c.selfPtr sd) with [hsd] as [%h344 [hss hopt]]
  cases hppk : sd.pendingPreKey with
  | some ppk =>
    iDestruct (unpack_opt_ppk_some c.E.Block c.selfPtr ppk) with [hopt] as ⟨%padEnd, %hp, hbk, hpid, hts, hspkid, hpadEnd⟩
    obtain ⟨_, hpadEnd_len⟩ := hp
    rw [rustVecU8Own_unfold]
    iDestruct hbk as ⟨%cap, %bp, %hpv, hcap, hbp, hlen, hbufM⟩
    obtain ⟨h24, hle, hc63, hbp_ne, hbp_bd⟩ := hpv
    dsimp only [ptsToU64]
    wp_steps; wp_branch hne
    · iApply (ppk_b39_delim c sd wt ppk padEnd x2 x4 paCur saCur hmro (by rw [hppk]; rfl) h344 hpadEnd_len
        hx2 hx4 hd32 hbs_cap hbnd hres hpa hsa hpout hsout)
      dsimp only [PpkOwn]
      iSplitL []; · iExact #hctx
      iSplitL [hab]; · iExact hab
      iSplitR [hcur hdata hheap]; swap; · iFrame!
      iSplitL [hss]; · iExact hss
      iSplitL [hcap hbp hlen hbufM]
      · rw [rustVecU8Own_unfold]; iExists cap; iExists bp
        iSplitL []; · iPureIntro; exact ⟨h24, hle, hc63, hbp_ne, hbp_bd⟩
        rw [show c.selfPtr + BitVec.ofNat 64 (248 + 8) = (c.selfPtr + 0xf8#64) + 8#64 by bv_omega,
            show c.selfPtr + BitVec.ofNat 64 (248 + 16) = (c.selfPtr + 0xf8#64) + 16#64 by bv_omega]
        dsimp only [ptsToU64]; iFrame!
      iFrame!
    · exfalso; dsimp only [Arm64.ConditionHolds] at hne; rw [cap_add1_ne_zero cap hc63] at hne; cases hne
  | none =>
    dsimp only [OptPendingPreKeyOwn]
    iDestruct hopt as ⟨%tail, %hp, hnic, htail⟩
    obtain ⟨_, htail_len⟩ := hp
    dsimp only [ptsToU64]
    wp_steps; wp_branch hne
    · exfalso; exact absurd hne (by decide)
    · rw [show c.selfPtr + BitVec.ofNat 64 (248 + 8) = (c.selfPtr + 0xf8#64) + 8#64 by bv_omega]
      iMod (ptsTo_forget_bytes (c.selfPtr + 0xf8#64 + 8#64) tail 40 htail_len) with [htail] as htailU
      iDestruct (Entails.of_eq (uninit40_split_ppk (c.selfPtr + 0xf8#64))) with [htailU] as
        [hu100 [hu108 [hu110 [hu114 [hu118 [hu120 hu124]]]]]]
      rw [show (c.selfPtr + 0xf8#64) + 16#64 = c.selfPtr + 0x108#64 by bv_omega]
      rw [show (c.selfPtr + 0xf8#64) + 24#64 = c.selfPtr + 0x110#64 by bv_omega]
      rw [show (c.selfPtr + 0xf8#64) + 28#64 = c.selfPtr + 0x114#64 by bv_omega]
      rw [show (c.selfPtr + 0xf8#64) + 32#64 = c.selfPtr + 0x118#64 by bv_omega]
      rw [show (c.selfPtr + 0xf8#64) + 40#64 = c.selfPtr + 0x120#64 by bv_omega]
      rw [show (c.selfPtr + 0xf8#64) + 44#64 = c.selfPtr + 0x124#64 by bv_omega]
      iMod (ptsTo_forget_u64 (c.selfPtr + 0xf8#64) vecNoneNicheWord) with [hnic] as huf8
      iDestruct (Entails.of_eq (ptsToUninit_add (addr := c.selfPtr + 0xf8#64) (m := 8) (n := 8) (by decide)).symm)
        with [huf8 hu100] as huf8_16
      iMaterialize hu114 as ⟨%padId, %hpadId, hpadIdM⟩
      iMaterialize hu124 as ⟨%padEnd, %hpadEnd, hpadEndM⟩
      wp_steps; wp_jump
      have hvec0 := pack_empty_vec_u8 c.E.Block (c.selfPtr + 0xf8#64) (add_off_bound h344 (by decide))
      simp only [ptsToU64, show (c.selfPtr + 0xf8#64) + 8#64 = c.selfPtr + BitVec.ofNat 64 (248 + 8) by bv_omega,
                 show (c.selfPtr + 0xf8#64) + 16#64 = c.selfPtr + 0x108#64 by bv_omega] at hvec0
      iApply (AtomSep.sepImp_mp_symm (RustVecU8Own c.E.Block (c.selfPtr + 0xf8#64) .full []) _)
      iSplitR [hab hss hu110 hpadIdM hu118 hu120 hpadEndM hcur hdata hheap]
      · iApply (hvec0); iFrame!
      iIntros hbk
      iDestruct (pack_optPpkId_none c.selfPtr padId hpadId) with [hu110 hpadIdM] as hpid
      iApply (ppk_b39_delim c sd wt emptyPendingPreKey padEnd x2 x4 paCur saCur hmro (by rw [hppk]; rfl) h344 hpadEnd
        hx2 hx4 hd32 hbs_cap hbnd hres hpa hsa hpout hsout)
      dsimp only [PpkOwn, emptyPendingPreKey, ptsToU64, ptsToU32]; iFrame!

end PpkArm

end LibsignalBinary.Proofs.Protocol.SessionMerge4VDecPpk
