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
# VDec V2 Tag 14 (`pending_kyber_pre_key`) Arm (`SessionMerge4VDecPkb`)

Proves tag `14` (`B15..B20, B48, B52, B56..B59, B64..B68, B73..B94, B139..B140, B143, B145, B147,
B151..B153, B159..B162`) of `SessionStructure::merge_field` over
`GeneratedLean.VDec.SessionStructMergeFieldDecomp` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge4VDecPkb

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt RegLoc AbiVal fnSpecAt_of_abiCallOk_ofAbiSpec)
open AtomSep (SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full length_leBytes64 length_leBytes32
  bupd_mono bupd_frame_r pure_sepConj_intro_left pure_sepConj_elim_left
  sepExists_intro sepConj_mono_left sepConj_assoc)
open AtomSep.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey mergeBytes)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own
  VecProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoPendingKyberData ProtoSessionData SessionStructureOwn
  ProstStackEntry ProstKindNonOwning ProstDecodeErrorInnerOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn ProstDecodeErr0Own)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (ofNat64_toNat)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP emptyPendingKyber
  mergeInt32 skipUnknownAt decodeSubmessageLoop mergeLengthDelimited
  mergePendingKyberField mergeSessionStructureField)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (ProstDecodeErrLeOwn
  prostDecodeErrLe_of_err0 prostKindNonOwning_of_word mergePendingKyberField_some_drop)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ofNat64_eq_zero_iff
  decodeKey_none_of_hi32 decodeKey_none_of_wt_ge6 decodeKey_none_of_tag0 decodeKey_some_of_valid)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (proto_cap_lt64)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (ptsTo_sub_cons_u8 ptsTo_sub_last_u8
  fast1_cursor_advance_u64 slice_varint_cursor_advance_u64 pack_cursor_u64 pack_empty_vec_u8
  decodeKey_none_of_varint_none)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (genLoopCost genDelimitedCost
  uSubDecodeVarintSliceSpec uSubDecodeVarintSlowSpec uSubInt32MergeSpec uSubBytesMergeSpec
  uSubSkipFieldSpec ProtoMergeEnv)
open LibsignalBinary.Proofs.Protocol.SessionMerge4a (add_off_bound)
open LibsignalBinary.Proofs.Protocol.SessionMerge4VDecBase (g0 g1 g2 g3 g4 g5
  ssCfg ssTarget checkCall_ss SSCtx
  ptsTo_forget_u64 ptsTo_forget_bytes ptsTo_forget_cursor ptsTo_forget_sliceRef
  uninit16_split_8_8 uninit152_split_8_144 uninit152_split_48_104 uninit152_split_24_128
  uninit152_split_8_8_8_128 uninit48_split_8_8_32 uninit48_split_8_1_1_38
  forget_slice16_pair forget_res24_ok_152 forget_res24_err_152
  ptsTo_join_pair_pad32 ptsTo_join_wt_pad38 ptsToU64_zero_split ptsToU64_one_split
  err0_peek_nz sub_w32_one cap_add1_ne_zero rustVecU8Own_unfold
  lsb7_false_of_sext32_zext64_lsb31_false lsb7_of_sext64_getElem decodeVarint_fast1
  signExtend64_eq_zeroExtend64 wt_eq_lengthDelimited_of_ne
  uErrPushSpec u_err_push_ok
  ss_b142_ok ss_b71_err_le2 ss_b71_err_cap4 ss_b70_err ss_b69_err)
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

/-! ## 1. Layout Helpers -/

private def SsWithoutPkbOwn (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block ptr .full sd.localIdentityPublic ∗
  RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
  VecProtoChainOwn block (ptr + 0x48#64) .full sd.receiverChains ∗
  RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗
  RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
  OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
  OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey ∗
  ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
  ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗
  ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId

private theorem unpack_session_pkb (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (sd : ProtoSessionData) :
    SessionStructureOwn block ptr .full sd ⊢
      ⌜ptr.toNat + 344 ≤ 2 ^ 64⌝ ∗ SsWithoutPkbOwn block ptr sd ∗
        OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey := by
  unfold SessionStructureOwn SsWithoutPkbOwn
  exact pure_sepConj_elim_left fun h344 => pure_sepConj_intro_left h344 (by sep_frame)

private theorem pack_session_with_pkb (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (sd : ProtoSessionData) (pkb : ProtoPendingKyberData) (pad : List (BitVec 8))
    (h344 : selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : pad.length = 4) :
    (SsWithoutPkbOwn block selfPtr sd ∗
     RustVecU8Own block (selfPtr + 0x128#64) .full pkb.ciphertext ∗
     ptsToU32 (selfPtr + 0x140#64) .full pkb.preKeyId ∗
     ptsTo (selfPtr + 0x144#64) .full pad) ⊢
    SessionStructureOwn block selfPtr .full { sd with pendingKyberPreKey := some pkb } := by
  have hpkb32 := add_off_bound h344 (off := 0x128) (sz := 32) (by decide)
  have hopt : (RustVecU8Own block (selfPtr + 0x128#64) .full pkb.ciphertext ∗
      ptsToU32 (selfPtr + 0x140#64) .full pkb.preKeyId ∗
      ptsTo (selfPtr + 0x144#64) .full pad) ⊢
      OptPendingKyberOwn block (selfPtr + 0x128#64) .full (some pkb) := by
    unfold OptPendingKyberOwn
    refine Entails.trans ?_ (sepExists_intro _ pad)
    simp only [show (selfPtr + 0x128#64) + 24#64 = selfPtr + 0x140#64 by bv_omega,
               show (selfPtr + 0x128#64) + 28#64 = selfPtr + 0x144#64 by bv_omega]
    exact pure_sepConj_intro_left ⟨hpkb32, hpad4⟩ Entails.rfl
  sep_rw [hopt]; unfold SessionStructureOwn SsWithoutPkbOwn; dsimp only
  exact pure_sepConj_intro_left h344 (by sep_frame)

attribute [local irreducible] SsWithoutPkbOwn

private theorem opt_pkb_none_to_init (p : BitVec 64) (tail : List (BitVec 8)) (ht24 : tail.length = 24) :
    (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail) ⊢
      |==> (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
        ptsToUninit (p + 24#64) 4 ∗ ptsTo (p + 28#64) .full (tail.drop 20)) := by
  have ht_eq : tail = tail.take 20 ++ tail.drop 20 := (List.take_append_drop 20 tail).symm
  have ht20 : (tail.take 20).length = 20 := by simp [ht24]
  have h1 : ptsTo (p + 8#64) .full tail =
      (ptsTo (p + 8#64) .full (tail.take 20) ∗ ptsTo (p + 28#64) .full (tail.drop 20)) := by
    conv_lhs => rw [ht_eq]
    rw [ptsTo_append (by simp [ht24]), ht20, show (p + 8#64) + 20#64 = p + 28#64 by bv_omega]
  have h2 : (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full (tail.take 20)) =
      ptsTo p .full (leBytes64 vecNoneNicheWord ++ tail.take 20) := by
    rw [ptsTo_append (by rw [length_leBytes64, ht20]; decide), length_leBytes64]; rfl
  rw [h1, ← sepConj_assoc, h2]
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full p _))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  rw [show (leBytes64 vecNoneNicheWord ++ tail.take 20).length = 28 by simp [ht20]]
  rw [ptsToUninit_add (addr := p) (m := 24) (n := 4) (by decide),
      ptsToUninit_add (addr := p) (m := 16) (n := 8) (by decide),
      ptsToUninit_add (addr := p) (m := 8) (n := 8) (by decide)]
  sep_perm

/-! ## 2. Inner Error Push (`B153`) & Loop Sub-Blocks (`B84`, `B80`, `B75`) -/

section PkbArm
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (c : SSCtx onExit pl ctx) (sd : ProtoSessionData)

-- Shared prost varint-slice, varint-slow, and key-error helpers for PendingKyberPreKey (`B80`, `B58`, `B75`, `B17`, `B84`).
set_option hygiene false in
local macro "pkb_key_err_pair" w0:term:max w1:term:max kN:num hstep:tactic : tactic => `(tactic| (
  have hln : decodeSubmessageLoop (mergePendingKyberField (c.depth - 1)) targetRem (fuel + 1) pkb (b0 :: rest) = none := by
    rw [decodeSubmessageLoop]; simp only [hnot_le, ↓reduceIte, hdk_n]
  have hcp : genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP targetRem (fuel + 1) pkb (b0 :: rest) = c.E.errP := by
    rw [genLoopCost]; simp only [hnot_le, ↓reduceIte, hdk_n]
  have hcs' : genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS targetRem (fuel + 1) pkb (b0 :: rest) = c.E.errS := by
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
  iDestruct (pack_session_with_pkb c.E.Block c.selfPtr sd pkb pad h344 hpad4) with [hss hct hpkid hpad] as hsd
  iApply (ss_b70_err c { sd with pendingKyberPreKey := some pkb }
    (leBytes64 $w0 ++ leBytes64 $w1 ++ pad32)
    paCur saCur hres (by simp [hp32])
    (by rw [List.append_assoc]; exact prostKindNonOwning_of_word (leBytes64 $w1 ++ pad32) (by simp [hp32]) (k := $kN) (by decide) (by decide))
    (by omega) (by omega))
  iFrame!))

set_option hygiene false in
local macro "pkb_varint_slice" hpure:term:max hsome:tactic hnone:tactic : tactic => `(tactic| (
  have hstk : 112 + c.E.mallocStackNeed ≤ c.E.ssSubStack c.depth := by
    have h1 := (c.E.chainSubStack_bounds c.depth c.hd2).2.2.1; have h2 := c.stack_bounds.1; omega
  iStart as [#hctx [hab [hpkb [hbuf [hsl0 [hsl8 [hdata hheap]]]]]]]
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
local macro "pkb_varint_slow" hle_p:term:max hdrop_p:term:max hsome:tactic hnone:tactic : tactic => `(tactic| (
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

private abbrev PkbOwn (pkb : ProtoPendingKyberData) (pad : List (BitVec 8)) : SepProp :=
  SsWithoutPkbOwn c.E.Block c.selfPtr sd ∗
  RustVecU8Own c.E.Block (c.selfPtr + 0x128#64) .full pkb.ciphertext ∗
  ptsToU32 (c.selfPtr + 0x140#64) .full pkb.preKeyId ∗
  ptsTo (c.selfPtr + 0x144#64) .full pad

private theorem pack_pkbOwn (pkb : ProtoPendingKyberData) (pad : List (BitVec 8))
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : pad.length = 4) :
    PkbOwn c sd pkb pad ⊢ SessionStructureOwn c.E.Block c.selfPtr .full { sd with pendingKyberPreKey := some pkb } :=
  pack_session_with_pkb c.E.Block c.selfPtr sd pkb pad h344 hpad4

private theorem pkb_b153_err (errPtr mPtr fPtr : BitVec 64)
    (pkb : ProtoPendingKyberData) (pad : List (BitVec 8)) (errP0 errS0 : Nat)
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : pad.length = 4) (hres : c.res = none)
    (hpa : c.physOut + c.E.errPushP ≤ errP0) (hsa : c.slotsOut + c.E.errPushS ≤ errS0) :
    (□ ctx ∗ ptsToU64 (c.ab 0) .full errPtr ∗ ptsToUninit (c.ab 0 + 8#64) 144 ∗
      PkbOwn c sd pkb pad ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErr0Own c.E.Block errPtr ∗ c.E.ErrHeap 0 errP0 errS0) ⊢
      c.wp 153 [.i64 mPtr, .i64 fPtr] := by
  let ent : ProstStackEntry := ⟨mPtr, 18#64, fPtr, 10#64⟩
  have hstk : 176 + Nat.max c.E.mallocStackNeed c.E.reallocStackNeed ≤ c.E.ssSubStack c.depth :=
    Nat.le_trans (c.E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.2.2.1 c.stack_bounds.1
  iStart as [#hctx [hab0 [hab8 [hpkb [hbuf [hsl [hdata [herr0 hheap]]]]]]]]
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
  iDestruct (pack_pkbOwn c sd pkb pad h344 hpad4) with [hpkb] as hsd
  iApply (ss_b71_err_cap4 c 1 errPtr { sd with pendingKyberPreKey := some pkb } kindBytes [ent]
    (errP0 - c.E.errPushP) (errS0 - c.E.errPushS) hres hno (by simp) (by decide) (by omega) (by omega))
  iFrame!

private theorem pkb_b89_tag2 (targetRem : Nat) (wt : WireType) (tag : Nat) (d1 key : BitVec 64)
    (pad : List (BitVec 8)) (pkb : ProtoPendingKyberData) (cur1 : List (BitVec 8))
    (paCur saCur : Nat) (htag2 : tag = 2)
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : pad.length = 4)
    (hwt_bv : (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32)).truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hbp_ge : c.E.bytesP wt cur1 ≤ paCur) (hbs_ge : c.E.bytesS wt cur1 ≤ saCur)
    (herr_field : mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = none →
      c.res = none ∧ c.physOut + c.E.pkbFieldP pkb tag wt cur1 ≤ paCur ∧
        c.slotsOut + c.E.pkbFieldS pkb tag wt cur1 ≤ saCur)
    (hcont : ∀ (pkb1 : ProtoPendingKyberData) (cur2 : List (BitVec 8)) (pa1 sa1 : Nat),
      mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = some (pkb1, cur2) →
      cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
      cur2.length ≤ cur1.length →
      paCur - c.E.pkbFieldP pkb tag wt cur1 ≤ pa1 →
      saCur - c.E.pkbFieldS pkb tag wt cur1 ≤ sa1 →
      (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PkbOwn c sd pkb1 pad ∗
        c.cur cur2 ∗
        ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap pa1 sa1) ⊢
        c.wp 75 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem), .i64 c.selfPtr, .i64 d1]) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PkbOwn c sd pkb pad ∗
      c.cur cur1 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 89 [.i64 c.selfPtr, .i64 (key &&& 7#64), .i64 c.bufPtrPtr,
        .i64 (BitVec.ofNat 64 targetRem), .i64 d1] := by
  have hstk_b : 224 + (176 + c.E.allocStack) ≤ c.E.ssSubStack c.depth :=
    Nat.le_trans (c.E.chainSubStack_bounds c.depth c.hd2).2.2.2.1 c.stack_bounds.1
  dsimp only [PkbOwn]
  iStart as [#hctx [hab [[hss [hct [hpkid hpad]]] [hcur [hdata hheap]]]]]
  wp_steps
  v2_call_ss c 7 g3 g1
    (c.bytesMergeSpec wt (c.selfPtr + 0x128#64) pkb.ciphertext cur1 paCur saCur)
    (c.E.sub_bytes_merge_ok wt (c.selfPtr + 0x128#64) c.bufPtrPtr c.slicePtr c.dataPtr c.dq pkb.ciphertext c.bs cur1 paCur saCur)
    stack (dsimp [SSCtx.bytesMergeSpec, uSubBytesMergeSpec]; exact hstk_b)
  iSplitL [hct hcur hdata hheap]
  · dsimp only [SSCtx.bytesMergeSpec, uSubBytesMergeSpec]
    iSplitL []; · iPureIntro; exact ⟨hwt_bv, rfl, rfl, hcur1_le, hcur1_drop, hbs_cap, hbnd, hbp_ge, hbs_ge⟩
    iFrame!
  iIntros %r0 hpost
  dsimp only [SSCtx.bytesMergeSpec, uSubBytesMergeSpec]
  rcases hm : mergeBytes wt cur1 with _ | ⟨v', cur2⟩
  · dsimp only
    iDestruct hpost as [hct [hbuf [hsl [hdata [herr0 hheap]]]]]
    iDestruct (err0_peek_nz c.E.Block r0) with [herr0] as [%hnz herr0]
    wp_steps; wp_branch hz
    · exfalso; exact hnz (by simpa using hz)
    · have hmf_n : mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = none := by
        rw [htag2]; simp [mergePendingKyberField, hm]
      obtain ⟨hres, hpo, hso⟩ := herr_field hmf_n
      rw [htag2] at hpo hso; simp only [ProtoMergeEnv.pkbFieldP, ProtoMergeEnv.pkbFieldS] at hpo hso
      wp_steps; wp_jump
      iDestruct (Entails.of_eq (uninit152_split_8_144 (c.ab 0))) with [hab] as [hab0 hab8]
      wp_steps; wp_jump
      iApply (pkb_b153_err c sd r0 _ _ pkb pad
        (paCur - c.E.bytesP wt cur1 + c.E.errPushP) (saCur - c.E.bytesS wt cur1 + c.E.errPushS)
        h344 hpad4 hres (by omega) (by omega))
      dsimp only [PkbOwn]; iFrame!
  · dsimp only
    iDestruct hpost as [%hp [hct [hcur [hdata hheap]]]]
    obtain ⟨hr0, hcur2_le, hcur2_drop⟩ := hp; subst hr0
    wp_steps; wp_branch hz
    · wp_steps; wp_jump
      have hmf_s : mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = some ({ pkb with ciphertext := v' }, cur2) := by
        rw [htag2]; simp [mergePendingKyberField, hm]
      obtain ⟨k, hkl, hk⟩ := mergePendingKyberField_some_drop hmf_s
      have hcur2_le1 : cur2.length ≤ cur1.length := by rw [hk, List.length_drop]; omega
      iApply (hcont { pkb with ciphertext := v' } cur2
        (paCur - c.E.bytesP wt cur1) (saCur - c.E.bytesS wt cur1) hmf_s hcur2_le hcur2_drop hcur2_le1
        (by rw [htag2]; simp only [ProtoMergeEnv.pkbFieldP]; omega)
        (by rw [htag2]; simp only [ProtoMergeEnv.pkbFieldS]; omega))
      dsimp only [PkbOwn]; iFrame!
    · exfalso; simp at hz

private theorem pkb_b84_dispatch (targetRem fuel : Nat) (d1 key : BitVec 64) (pad : List (BitVec 8))
    (pkb : ProtoPendingKyberData) (b0 : BitVec 8) (rest cur1 : List (BitVec 8)) (paCur saCur : Nat)
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : pad.length = 4)
    (hd32 : c.depth < 2 ^ 32) (hd1_eq : d1.truncate 32 = BitVec.ofNat 32 (c.depth - 1))
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hnot_le : ¬ (b0 :: rest).length ≤ targetRem)
    (hdv : decodeVarint (b0 :: rest) = some (key, cur1))
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hpa_in : genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP targetRem (fuel + 1) pkb (b0 :: rest) ≤ paCur)
    (hsa_in : genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS targetRem (fuel + 1) pkb (b0 :: rest) ≤ saCur)
    (hpa_ve : c.E.errP ≤ paCur) (hsa_ve : c.E.errS ≤ saCur)
    (herr_out : decodeSubmessageLoop (mergePendingKyberField (c.depth - 1)) targetRem (fuel + 1) pkb (b0 :: rest) = none →
      c.res = none ∧
      c.physOut ≤ paCur - genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP targetRem (fuel + 1) pkb (b0 :: rest) ∧
      c.slotsOut ≤ saCur - genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS targetRem (fuel + 1) pkb (b0 :: rest))
    (hcontinue : ∀ (tag : Nat) (wt : WireType) (pkb1 : ProtoPendingKyberData) (cur2 : List (BitVec 8)) (pa1 sa1 : Nat),
      decodeKey (b0 :: rest) = some ((tag, wt), cur1) →
      mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = some (pkb1, cur2) →
      cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
      cur2.length ≤ cur1.length →
      paCur - c.E.pkbFieldP pkb tag wt cur1 ≤ pa1 →
      saCur - c.E.pkbFieldS pkb tag wt cur1 ≤ sa1 →
      (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PkbOwn c sd pkb1 pad ∗
        c.cur cur2 ∗
        ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap pa1 sa1) ⊢
        c.wp 75 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem), .i64 c.selfPtr, .i64 d1]) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PkbOwn c sd pkb pad ∗
      c.cur cur1 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 84 [.i64 key, .i64 c.selfPtr, .i64 c.bufPtrPtr, .i64 d1, .i64 (BitVec.ofNat 64 targetRem)] := by
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  dsimp only [PkbOwn]
  iStart as [#hctx [hab [[hss [hct [hpkid hpad]]] [hcur [hdata hheap]]]]]
  wp_steps; wp_branch hhi
  · have hdk_n : decodeKey (b0 :: rest) = none := decodeKey_none_of_hi32 hdv (by simpa using hhi)
    pkb_key_err_pair ((6#64 &&& 281474976710655#64 ||| 9223372036854775808#64) - 2#64) key 4 (wp_steps; wp_jump; wp_steps; wp_jump)
  · wp_steps; wp_branch hcs
    · have hwt_ge6' : key.toNat &&& 7 ≥ 6 := by
        have h : 6#64 ≤ (key &&& 7#64) := by simpa [AtomSep.conditionHolds_CS_subPState] using hcs
        rw [BitVec.le_def, BitVec.toNat_and] at h; simpa using h
      have hdk_n : decodeKey (b0 :: rest) = none := decodeKey_none_of_wt_ge6 hdv (by simpa using hhi) hwt_ge6'
      pkb_key_err_pair 9223372036854775811#64 (key &&& 7#64) 3 (wp_steps; wp_jump)
    · have hwt_lt6_bv : (key &&& 7#64) < 6#64 := by simpa [AtomSep.conditionHolds_CS_subPState] using hcs
      have hwt_lt6' : key.toNat &&& 7 < 6 := by
        have h := hwt_lt6_bv; rw [BitVec.lt_def, BitVec.toNat_and] at h; simpa using h
      wp_steps; wp_branch htag0
      · have hdk_n : decodeKey (b0 :: rest) = none := decodeKey_none_of_tag0 hdv (by simpa using hhi) hwt_lt6' (by simpa using htag0)
        have hln : decodeSubmessageLoop (mergePendingKyberField (c.depth - 1)) targetRem (fuel + 1) pkb (b0 :: rest) = none := by
          rw [decodeSubmessageLoop]; simp only [hnot_le, ↓reduceIte, hdk_n]
        have hcp : genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP targetRem (fuel + 1) pkb (b0 :: rest) = c.E.errP := by
          rw [genLoopCost]; simp only [hnot_le, ↓reduceIte, hdk_n]
        have hcs' : genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS targetRem (fuel + 1) pkb (b0 :: rest) = c.E.errS := by
          rw [genLoopCost]; simp only [hnot_le, ↓reduceIte, hdk_n]
        obtain ⟨hres, hpo, hso⟩ := herr_out hln
        rw [hcp] at hpa_in hpo; rw [hcs'] at hsa_in hso
        wp_steps; wp_jump
        iMod (ptsTo_forget_cursor c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur1.length)) cur1) with [hcur] as [hbuf hsl]
        iDestruct (pack_session_with_pkb c.E.Block c.selfPtr sd pkb pad h344 hpad4) with [hss hct hpkid hpad] as hsd
        iApply (ss_b69_err c _ { sd with pendingKyberPreKey := some pkb } paCur saCur hres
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
        have hcostP_eq : genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP targetRem (fuel + 1) pkb (b0 :: rest) =
            c.E.errP + c.E.pkbFieldP pkb tag wt cur1 +
              match mergePendingKyberField (c.depth - 1) pkb tag wt cur1 with
              | none => 0
              | some (st', bs2) => genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP targetRem fuel st' bs2 := by
          rw [genLoopCost]; simp only [hnot_le, ↓reduceIte, hdk_s]; dsimp only [tag]
          cases mergePendingKyberField (c.depth - 1) pkb (key.toNat / 8) wt cur1 <;> rfl
        have hcostS_eq : genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS targetRem (fuel + 1) pkb (b0 :: rest) =
            c.E.errS + c.E.pkbFieldS pkb tag wt cur1 +
              match mergePendingKyberField (c.depth - 1) pkb tag wt cur1 with
              | none => 0
              | some (st', bs2) => genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS targetRem fuel st' bs2 := by
          rw [genLoopCost]; simp only [hnot_le, ↓reduceIte, hdk_s]; dsimp only [tag]
          cases mergePendingKyberField (c.depth - 1) pkb (key.toNat / 8) wt cur1 <;> rfl
        have herr_field : mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = none →
            c.res = none ∧ c.physOut + c.E.pkbFieldP pkb tag wt cur1 ≤ paCur ∧
              c.slotsOut + c.E.pkbFieldS pkb tag wt cur1 ≤ saCur := by
          intro hmf_n
          have hln : decodeSubmessageLoop (mergePendingKyberField (c.depth - 1)) targetRem (fuel + 1) pkb (b0 :: rest) = none := by
            rw [decodeSubmessageLoop]; simp only [hnot_le, ↓reduceIte, hdk_s]; rw [hmf_n]
          have hcp : genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP targetRem (fuel + 1) pkb (b0 :: rest) =
              c.E.errP + c.E.pkbFieldP pkb tag wt cur1 := by rw [hcostP_eq, hmf_n]; simp
          have hcs' : genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS targetRem (fuel + 1) pkb (b0 :: rest) =
              c.E.errS + c.E.pkbFieldS pkb tag wt cur1 := by rw [hcostS_eq, hmf_n]; simp
          obtain ⟨hres, hpo, hso⟩ := herr_out hln
          rw [hcp] at hpa_in hpo; rw [hcs'] at hsa_in hso
          exact ⟨hres, by omega, by omega⟩
        wp_steps; wp_branch ht1
        · have htag1 : tag = 1 := by
            have h : key.truncate 32 >>> 3 = 1#32 := by
              have h0 := ht1; simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at h0; clear *- h0; bv_solve
            have h2 := congrArg BitVec.toNat h; rw [htag_eq32] at h2; exact h2
          have hstk : 192 + c.E.mallocStackNeed ≤ c.E.ssSubStack c.depth :=
            Nat.le_trans (c.E.chainSubStack_bounds c.depth c.hd2).2.2.1 c.stack_bounds.1
          wp_steps
          v2_call_ss c 8 g3 g1
            (c.int32MergeSpec wt (c.selfPtr + 0x140#64) pkb.preKeyId cur1 paCur saCur)
            (c.E.sub_int32_merge_ok wt (c.selfPtr + 0x140#64) c.bufPtrPtr c.slicePtr c.dataPtr c.dq pkb.preKeyId c.bs cur1 paCur saCur)
            stack (dsimp [SSCtx.int32MergeSpec, uSubInt32MergeSpec]; exact hstk)
          iSplitL [hpkid hcur hdata hheap]
          · dsimp only [SSCtx.int32MergeSpec, uSubInt32MergeSpec]
            iSplitL []; · iPureIntro; exact ⟨hwt_bv, rfl, rfl, add_off_bound h344 (by decide), hcur1_le, hcur1_drop, hbs_cap, hbnd, hpa_ve, hsa_ve⟩
            iFrame!
          iIntros %r0 hpost
          dsimp only [SSCtx.int32MergeSpec, uSubInt32MergeSpec]
          rcases hm : mergeInt32 wt cur1 with _ | ⟨v', cur2⟩
          · dsimp only
            iDestruct hpost as [hpkid [hbuf [hsl [hdata [herr0 hheap]]]]]
            iDestruct (err0_peek_nz c.E.Block r0) with [herr0] as [%hnz herr0]
            wp_steps; wp_branch hz
            · have hmf_n : mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = none := by
                rw [htag1]; simp [mergePendingKyberField, hm]
              obtain ⟨hres, hpo, hso⟩ := herr_field hmf_n
              rw [htag1] at hpo hso; simp only [ProtoMergeEnv.pkbFieldP, ProtoMergeEnv.pkbFieldS] at hpo hso
              iDestruct (Entails.of_eq (uninit152_split_8_144 (c.ab 0))) with [hab] as [hab0 hab8]
              wp_steps; wp_jump
              iApply (pkb_b153_err c sd r0 _ _ pkb pad (paCur - c.E.err72P) (saCur - c.E.err72S) h344 hpad4 hres (by omega) (by omega))
              dsimp only [PkbOwn]; iFrame!
            · exfalso; exact hnz (by simpa using hz)
          · dsimp only
            iDestruct hpost as [%hp [hpkid [hcur [hdata hheap]]]]
            obtain ⟨hr0, hcur2_le, hcur2_drop⟩ := hp; subst hr0
            wp_steps; wp_branch hz
            · exfalso; simp at hz
            · wp_steps; wp_jump
              have hmf_s : mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = some ({ pkb with preKeyId := v' }, cur2) := by
                rw [htag1]; simp [mergePendingKyberField, hm]
              obtain ⟨k, hkl, hk⟩ := mergePendingKyberField_some_drop hmf_s
              have hcur2_le1 : cur2.length ≤ cur1.length := by rw [hk, List.length_drop]; omega
              iApply (hcontinue tag wt { pkb with preKeyId := v' } cur2 paCur saCur hdk_s hmf_s hcur2_le hcur2_drop hcur2_le1 (by omega) (by omega))
              dsimp only [PkbOwn]; iFrame!
        · have htag_ne1 : tag ≠ 1 := fun h => by
            have h1 : key.truncate 32 >>> 3 = 1#32 := BitVec.eq_of_toNat_eq (by rw [htag_eq32]; exact h)
            simp [h1] at ht1
          wp_steps; wp_branch ht2
          · have htag_ne2 : tag ≠ 2 := fun h => by
              have h2 : key.truncate 32 >>> 3 = 2#32 := BitVec.eq_of_toNat_eq (by rw [htag_eq32]; exact h)
              simp [h2] at ht2
            have hmf_skip : mergePendingKyberField (c.depth - 1) pkb tag wt cur1 =
                (skipUnknownAt (c.depth - 1) tag wt cur1).map fun r' => (pkb, r') := by
              unfold mergePendingKyberField; match tag, htag_ne1, htag_ne2 with
              | 1, h, _ => exact absurd rfl h | 2, _, h => exact absurd rfl h | 0, _, _ => rfl | _ + 3, _, _ => rfl
            have hfp_sk : c.E.pkbFieldP pkb tag wt cur1 = c.E.errP := by
              unfold ProtoMergeEnv.pkbFieldP; match tag, htag_ne2 with
              | 2, h => exact absurd rfl h | 0, _ => rfl | 1, _ => rfl | _ + 3, _ => rfl
            have hfs_sk : c.E.pkbFieldS pkb tag wt cur1 = c.E.errS := by
              unfold ProtoMergeEnv.pkbFieldS; match tag, htag_ne2 with
              | 2, h => exact absurd rfl h | 0, _ => rfl | 1, _ => rfl | _ + 3, _ => rfl
            have hstk_sk : 96 * (c.depth - 1 + 1) + 192 + c.E.mallocStackNeed ≤ c.E.ssSubStack c.depth := by
              have h1 := c.stack_bounds.2.2.1; have hd2 := c.hd2; omega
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
              wp_steps; wp_branch hz
              · have hmf_n : mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = none := by rw [hmf_skip, hsk]; rfl
                obtain ⟨hres, hpo, hso⟩ := herr_field hmf_n
                rw [hfp_sk] at hpo; rw [hfs_sk] at hso
                iDestruct (prostDecodeErrLe_of_err0 c.E.Block 2 r0) with [herr0] as herr
                iDestruct (pack_session_with_pkb c.E.Block c.selfPtr sd pkb pad h344 hpad4) with [hss hct hpkid hpad] as hsd
                iApply (ss_b71_err_le2 c 0 r0 { sd with pendingKyberPreKey := some pkb }
                  (paCur - c.E.err72P) (saCur - c.E.err72S) hres (by decide) (by omega) (by omega))
                iFrame!
              · exfalso; exact hnz (by simpa using hz)
            · dsimp only
              iDestruct hpost as [%hp [hcur [hdata hheap]]]
              obtain ⟨hr0, hcur2_le, hcur2_drop⟩ := hp; subst hr0
              wp_steps; wp_branch hz
              · exfalso; simp at hz
              · have hmf_s : mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = some (pkb, cur2) := by rw [hmf_skip, hsk]; rfl
                obtain ⟨k, hkl, hk⟩ := mergePendingKyberField_some_drop hmf_s
                have hcur2_le1 : cur2.length ≤ cur1.length := by rw [hk, List.length_drop]; omega
                iApply (hcontinue tag wt pkb cur2 paCur saCur hdk_s hmf_s hcur2_le hcur2_drop hcur2_le1 (by omega) (by omega))
                dsimp only [PkbOwn]; iFrame!
          · have htag2 : tag = 2 := by
              have h : key.truncate 32 >>> 3 = 2#32 := by
                have h0 := ht2; simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at h0; clear *- h0; bv_solve
              have h2 := congrArg BitVec.toNat h; rw [htag_eq32] at h2; exact h2
            have hbp_ge : c.E.bytesP wt cur1 ≤ paCur := by
              rw [hcostP_eq, htag2] at hpa_in; simp only [ProtoMergeEnv.pkbFieldP] at hpa_in; omega
            have hbs_ge : c.E.bytesS wt cur1 ≤ saCur := by
              rw [hcostS_eq, htag2] at hsa_in; simp only [ProtoMergeEnv.pkbFieldS] at hsa_in; omega
            iApply (pkb_b89_tag2 c sd targetRem wt tag d1 key pad pkb cur1 paCur saCur htag2
              h344 hpad4 hwt_bv hbs_cap hbnd hcur1_le hcur1_drop hbp_ge hbs_ge herr_field
              (fun pkb1 cur2 pa1 sa1 hmf hle2 hdrop2 hle1 hpa1 hsa1 =>
                hcontinue tag wt pkb1 cur2 pa1 sa1 hdk_s hmf hle2 hdrop2 hle1 hpa1 hsa1))
            dsimp only [PkbOwn]; iFrame!

private theorem pkb_b80_slice (targetRem fuel : Nat) (d1 : BitVec 64) (pad : List (BitVec 8))
    (pkb : ProtoPendingKyberData) (b0 : BitVec 8) (rest : List (BitVec 8)) (paCur saCur : Nat)
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : pad.length = 4)
    (hbp8 : c.bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl16 : c.slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hcur_le : (b0 :: rest).length ≤ c.bs.length) (hdrop : b0 :: rest = c.bs.drop (c.bs.length - (b0 :: rest).length))
    (hnot_le : ¬ (b0 :: rest).length ≤ targetRem)
    (hsafe : 11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast (List.cons_ne_nil _ _)).getLsbD 7 = false)
    (hpa_in : genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP targetRem (fuel + 1) pkb (b0 :: rest) ≤ paCur)
    (hsa_in : genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS targetRem (fuel + 1) pkb (b0 :: rest) ≤ saCur)
    (hpa_ve : c.E.errP ≤ paCur) (hsa_ve : c.E.errS ≤ saCur)
    (herr_out : decodeSubmessageLoop (mergePendingKyberField (c.depth - 1)) targetRem (fuel + 1) pkb (b0 :: rest) = none →
      c.res = none ∧
      c.physOut ≤ paCur - genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP targetRem (fuel + 1) pkb (b0 :: rest) ∧
      c.slotsOut ≤ saCur - genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS targetRem (fuel + 1) pkb (b0 :: rest))
    (hB84 : ∀ (key : BitVec 64) (cur1 : List (BitVec 8)),
      decodeVarint (b0 :: rest) = some (key, cur1) →
      cur1.length ≤ c.bs.length → cur1 = c.bs.drop (c.bs.length - cur1.length) →
      (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PkbOwn c sd pkb pad ∗
        c.cur cur1 ∗
        ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
        c.wp 84 [.i64 key, .i64 c.selfPtr, .i64 c.bufPtrPtr, .i64 d1, .i64 (BitVec.ofNat 64 targetRem)]) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PkbOwn c sd pkb pad ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
      ptsToU64 c.slicePtr .full (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))) ∗
      ptsToU64 (c.slicePtr + 8#64) .full (BitVec.ofNat 64 (rest.length + 1)) ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 80 [.i64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))),
        .i64 (BitVec.ofNat 64 (rest.length + 1)), .i64 c.slicePtr, .i64 c.selfPtr,
        .i64 c.bufPtrPtr, .i64 d1, .i64 (BitVec.ofNat 64 targetRem)] := by
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  pkb_varint_slice ⟨rfl, rfl, rfl, ⟨List.cons_ne_nil _ _, hsafe⟩, hcur_le, hdrop, hbs_cap,
      by simpa using c.ab0_off_bound 0 24 (by decide), hbnd, hpa_ve, hsa_ve⟩ (
    obtain ⟨hnlt, hcur1_le, hcur1_drop, hcur_adv⟩ := slice_varint_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop hdv
    wp_steps; wp_branch hbit; · exfalso; exact absurd hbit (by decide)
    dsimp only [ptsToU64]; wp_steps; wp_branch hcc
    · exfalso; exact absurd (by clear *- hcc; simp at hcc; bv_omega) hnlt
    · wp_steps; wp_jump; wp_steps; wp_jump
      iMod (forget_res24_ok_152 (c.ab 0) vOut (BitVec.ofNat 64 (rest.length + 1 - cur1.length))) with [ht0a ht0b hvOut hadv hab128] as hab
      simp only [List.length_cons]; dsimp only [ptsToU64] at hcur_adv
      iDestruct (hcur_adv) with [hbuf hsl0 hsl8] as hcur
      iApply (hB84 vOut cur1 hdv hcur1_le hcur1_drop); iFrame!
  ) (
    wp_steps; wp_branch hbit
    · have hdk_n := decodeKey_none_of_varint_none hdv
      have hln : decodeSubmessageLoop (mergePendingKyberField (c.depth - 1)) targetRem (fuel + 1) pkb (b0 :: rest) = none := by
        rw [decodeSubmessageLoop]; simp only [hnot_le, ↓reduceIte, hdk_n]
      have hcp : genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP targetRem (fuel + 1) pkb (b0 :: rest) = c.E.errP := by
        rw [genLoopCost]; simp only [hnot_le, ↓reduceIte, hdk_n]
      have hcs' : genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS targetRem (fuel + 1) pkb (b0 :: rest) = c.E.errS := by
        rw [genLoopCost]; simp only [hnot_le, ↓reduceIte, hdk_n]
      obtain ⟨hres, hpo, hso⟩ := herr_out hln
      rw [hcp] at hpa_in hpo; rw [hcs'] at hsa_in hso
      dsimp only [ptsToU64]; wp_steps; wp_jump
      iMod (forget_res24_err_152 (c.ab 0) boxPtr hpad8_len) with [ht1a ht1b hbox hpad8 hab128] as hab
      iMod (forget_slice16_pair c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))) (BitVec.ofNat 64 (rest.length + 1))) with [hsl0 hsl8] as hsl
      iDestruct (prostDecodeErrLe_of_err0 c.E.Block 2 boxPtr) with [herr0] as herr
      iDestruct (pack_pkbOwn c sd pkb pad h344 hpad4) with [hpkb] as hsd
      iApply (ss_b71_err_le2 c 0 boxPtr { sd with pendingKyberPreKey := some pkb } (paCur - c.E.err72P) (saCur - c.E.err72S) hres (by decide) (by omega) (by omega)); iFrame!
    · exfalso; exact absurd hbit (by decide)
  )

private theorem pkb_loop_b75 (targetRem : Nat) (d1 : BitVec 64) (pad : List (BitVec 8))
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : pad.length = 4)
    (hd32 : c.depth < 2 ^ 32) (hd1_eq : d1.truncate 32 = BitVec.ofNat 32 (c.depth - 1))
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hrem_le : targetRem ≤ c.bs.length) :
    ∀ (fuel : Nat) (pkb : ProtoPendingKyberData) (cur : List (BitVec 8)) (paCur saCur : Nat),
      cur.length - targetRem < fuel →
      cur.length ≤ c.bs.length → cur = c.bs.drop (c.bs.length - cur.length) →
      genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP targetRem fuel pkb cur ≤ paCur →
      genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS targetRem fuel pkb cur ≤ saCur →
      (decodeSubmessageLoop (mergePendingKyberField (c.depth - 1)) targetRem fuel pkb cur = none →
        c.res = none ∧
        c.physOut ≤ paCur - genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP targetRem fuel pkb cur ∧
        c.slotsOut ≤ saCur - genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS targetRem fuel pkb cur) →
      (∀ pkb' cur', decodeSubmessageLoop (mergePendingKyberField (c.depth - 1)) targetRem fuel pkb cur = some (pkb', cur') →
        c.res = some ({ sd with pendingKyberPreKey := some pkb' }, cur') ∧
        c.physOut ≤ paCur - genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP targetRem fuel pkb cur ∧
        c.slotsOut ≤ saCur - genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS targetRem fuel pkb cur) →
      (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PkbOwn c sd pkb pad ∗
        c.cur cur ∗
        ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
        c.wp 75 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem), .i64 c.selfPtr, .i64 d1] := by
  have hbs_lt64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have hrem_lt64 : targetRem < 2 ^ 64 := by omega
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ hlt; omega
  | succ fuel ih =>
    intro pkb cur paCur saCur hfuel hcur_le hdrop hpa_in hsa_in herr_out hok_out
    have hcur_lt64 : cur.length < 2 ^ 64 := by omega
    iStart as [#hctx [hab [hpkb [hcur [hdata hheap]]]]]
    dsimp only [SSCtx.cur, ProstBufCursorOwn]
    iDestruct hcur as [%hp_c [hbuf [hsl0 hsl8]]]
    obtain ⟨hbp8, hsl16, hcur_bnd⟩ := hp_c
    dsimp only [ptsToU64]
    wp_steps; wp_branch hls
    · have hle_rem : cur.length ≤ targetRem := by
        have h : BitVec.ofNat 64 cur.length ≤ BitVec.ofNat 64 targetRem := by clear *- hls; simp at hls; bv_omega
        rwa [BitVec.le_def, ofNat64_toNat hcur_lt64, ofNat64_toNat hrem_lt64] at h
      wp_steps; wp_branch heq
      · have hcur_eq : cur.length = targetRem := by
          have h : BitVec.ofNat 64 cur.length = BitVec.ofNat 64 targetRem := by clear *- heq; simpa using heq
          have := congrArg BitVec.toNat h
          rwa [ofNat64_toNat hcur_lt64, ofNat64_toNat hrem_lt64] at this
        have hloop_ok : decodeSubmessageLoop (mergePendingKyberField (c.depth - 1)) targetRem (fuel + 1) pkb cur = some (pkb, cur) := by
          simp [decodeSubmessageLoop, hcur_eq]
        have hcp : genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP targetRem (fuel + 1) pkb cur = 0 := by
          simp [genLoopCost, hcur_eq]
        have hcs : genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS targetRem (fuel + 1) pkb cur = 0 := by
          simp [genLoopCost, hcur_eq]
        obtain ⟨hres, hpo, hso⟩ := hok_out pkb cur hloop_ok
        rw [hcp] at hpo; rw [hcs] at hso
        iDestruct (pack_cursor_u64 hbp8 hsl16 hcur_bnd) with [hbuf hsl0 hsl8] as hcur
        iDestruct (pack_pkbOwn c sd pkb pad h344 hpad4) with [hpkb] as hsd
        iApply (ss_b142_ok c { sd with pendingKyberPreKey := some pkb } cur paCur saCur hres (by omega) (by omega))
        iFrame!
      · have hcur_ne : cur.length ≠ targetRem := fun h => by subst h; exact absurd heq (by simp)
        have hloop_n : decodeSubmessageLoop (mergePendingKyberField (c.depth - 1)) targetRem (fuel + 1) pkb cur = none := by
          simp [decodeSubmessageLoop, hle_rem, hcur_ne]
        have hcp : genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP targetRem (fuel + 1) pkb cur = c.E.errP := by
          simp [genLoopCost, hle_rem, hcur_ne]
        have hcs : genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS targetRem (fuel + 1) pkb cur = c.E.errS := by
          simp [genLoopCost, hle_rem, hcur_ne]
        obtain ⟨hres, hpo, hso⟩ := herr_out hloop_n
        rw [hcp] at hpa_in hpo; rw [hcs] at hsa_in hso
        wp_steps; wp_jump
        iMod (forget_slice16_pair c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur.length)) (BitVec.ofNat 64 cur.length)) with [hsl0 hsl8] as hsl
        iDestruct (pack_pkbOwn c sd pkb pad h344 hpad4) with [hpkb] as hsd
        iApply (ss_b69_err c _ { sd with pendingKyberPreKey := some pkb } paCur saCur hres
          (fun pad40 hp40 => prostKindNonOwning_of_word pad40 hp40 (k := 8) (by decide) (by decide))
          (by omega) (by omega))
        iFrame!
    · have hgt_rem : targetRem < cur.length := by
        have h : BitVec.ofNat 64 targetRem < BitVec.ofNat 64 cur.length := by clear *- hls; simp at hls; bv_omega
        rwa [BitVec.lt_def, ofNat64_toNat hrem_lt64, ofNat64_toNat hcur_lt64] at h
      have hnot_le : ¬ cur.length ≤ targetRem := by omega
      cases cur with
      | nil => simp at hgt_rem
      | cons b0 rest =>
        simp only [List.length_cons] at hcur_lt64 hcur_bnd hgt_rem hfuel ⊢
        have hne : b0 :: rest ≠ [] := List.cons_ne_nil _ _
        have hpa_ve : c.E.errP ≤ paCur := by
          have : c.E.errP ≤ genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP targetRem (fuel + 1) pkb (b0 :: rest) := by
            unfold genLoopCost; simp only [hnot_le, ↓reduceIte]
            cases decodeKey (b0 :: rest) <;> dsimp only <;> omega
          omega
        have hsa_ve : c.E.errS ≤ saCur := by
          have : c.E.errS ≤ genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS targetRem (fuel + 1) pkb (b0 :: rest) := by
            unfold genLoopCost; simp only [hnot_le, ↓reduceIte]
            cases decodeKey (b0 :: rest) <;> dsimp only <;> omega
          omega
        have hB84 : ∀ (key : BitVec 64) (cur1 : List (BitVec 8)),
            decodeVarint (b0 :: rest) = some (key, cur1) →
            cur1.length ≤ c.bs.length → cur1 = c.bs.drop (c.bs.length - cur1.length) →
            (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PkbOwn c sd pkb pad ∗
              c.cur cur1 ∗
              ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
              c.wp 84 [.i64 key, .i64 c.selfPtr, .i64 c.bufPtrPtr, .i64 d1, .i64 (BitVec.ofNat 64 targetRem)] := by
          intro key cur1 hdv hcur1_le hcur1_drop
          have hcur1_lt : cur1.length < (b0 :: rest).length :=
            (LibsignalBinary.Proofs.Protocol.SessionMerge3a.decodeVarint_len_drop hdv).2.1
          exact pkb_b84_dispatch c sd targetRem fuel d1 key pad pkb b0 rest cur1 paCur saCur
            h344 hpad4 hd32 hd1_eq hbs_cap hbnd hnot_le hdv hcur1_le hcur1_drop hpa_in hsa_in hpa_ve hsa_ve herr_out
            (fun tag wt pkb1 cur2 pa1 sa1 hdk_s hmf hcur2_le hcur2_drop hcur2_le1 hpa1 hsa1 => by
              have hcp : genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP targetRem (fuel + 1) pkb (b0 :: rest) =
                  c.E.errP + c.E.pkbFieldP pkb tag wt cur1 +
                    genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP targetRem fuel pkb1 cur2 := by
                rw [genLoopCost]; simp only [hnot_le, ↓reduceIte, hdk_s]; rw [hmf]
              have hcs' : genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS targetRem (fuel + 1) pkb (b0 :: rest) =
                  c.E.errS + c.E.pkbFieldS pkb tag wt cur1 +
                    genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS targetRem fuel pkb1 cur2 := by
                rw [genLoopCost]; simp only [hnot_le, ↓reduceIte, hdk_s]; rw [hmf]
              have hloop_step : decodeSubmessageLoop (mergePendingKyberField (c.depth - 1)) targetRem (fuel + 1) pkb (b0 :: rest) =
                  decodeSubmessageLoop (mergePendingKyberField (c.depth - 1)) targetRem fuel pkb1 cur2 := by
                rw [decodeSubmessageLoop]; simp only [hnot_le, ↓reduceIte, hdk_s]; rw [hmf]
              simp only [List.length_cons] at hcur1_lt
              exact ih pkb1 cur2 pa1 sa1 (by omega) hcur2_le hcur2_drop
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
            iApply (pkb_b80_slice c sd targetRem fuel d1 pad pkb b0 rest paCur saCur
              h344 hpad4 hbp8 hsl16 hbs_cap hbnd hcur_le hdrop hnot_le (Or.inl h11)
              hpa_in hsa_in hpa_ve hsa_ve herr_out hB84)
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
              pkb_varint_slow hcur_le hdrop (
                iApply (hB84 vOut cur1 hdv hcur1_le hcur1_drop); iFrame!
              ) (
                wp_steps; wp_jump; have hdk_n := decodeKey_none_of_varint_none hdv
                have hln : decodeSubmessageLoop (mergePendingKyberField (c.depth - 1)) targetRem (fuel + 1) pkb (b0 :: rest) = none := by
                  rw [decodeSubmessageLoop]; simp only [hnot_le, ↓reduceIte, hdk_n]
                have hcp : genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP targetRem (fuel + 1) pkb (b0 :: rest) = c.E.errP := by
                  rw [genLoopCost]; simp only [hnot_le, ↓reduceIte, hdk_n]
                have hcs' : genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS targetRem (fuel + 1) pkb (b0 :: rest) = c.E.errS := by
                  rw [genLoopCost]; simp only [hnot_le, ↓reduceIte, hdk_n]
                obtain ⟨hres, hpo, hso⟩ := herr_out hln
                rw [hcp] at hpa_in hpo; rw [hcs'] at hsa_in hso
                iMod (ptsTo_forget_sliceRef c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest).length + min 10 (b0 :: rest).length)) ((b0 :: rest).length - min 10 (b0 :: rest).length)) with [hsl] as hsl
                iDestruct (prostDecodeErrLe_of_err0 c.E.Block 2 r1) with [herr0] as herr
                iDestruct (pack_pkbOwn c sd pkb pad h344 hpad4) with [hpkb] as hsd
                iApply (ss_b71_err_le2 c 0 r1 { sd with pendingKyberPreKey := some pkb } (paCur - c.E.err72P) (saCur - c.E.err72S) hres (by decide) (by omega) (by omega)); iFrame!
              )
            · iDestruct (Entails.of_eq hsub_last.symm) with [hdataP hlast hdataR] as hdata
              have hlast_lo := lsb7_false_of_sext32_zext64_lsb31_false _ (by simpa using hlast_hi)
              iApply (pkb_b80_slice c sd targetRem fuel d1 pad pkb b0 rest paCur saCur
                h344 hpad4 hbp8 hsl16 hbs_cap hbnd hcur_le hdrop hnot_le (Or.inr hlast_lo)
                hpa_in hsa_in hpa_ve hsa_ve herr_out hB84)
              dsimp only [ptsToU64]; iFrame!
        · have hb0_lo : b0.getLsbD 7 = false := lsb7_of_sext64_getElem hmsb
          wp_steps; wp_jump; wp_steps; wp_jump
          have hdv : decodeVarint (b0 :: rest) = some (b0.zeroExtend 64, rest) := decodeVarint_fast1 b0 rest hb0_lo
          obtain ⟨hrest_le, hrest_drop, hcur_adv⟩ := fast1_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop
          dsimp only [ptsToU64] at hcur_adv
          iDestruct (hcur_adv) with [hbuf hsl0 hsl8] as hcur
          rw [signExtend64_eq_zeroExtend64 b0 hb0_lo]
          iApply (hB84 (b0.zeroExtend 64) rest hdv hrest_le hrest_drop); iFrame!

/-! ## 3. Tag 14 Entry (`B15..B20, B48, B52, B56..B68, B73, B160..B162`) -/

private theorem pkb_b67_check (pkb0 : ProtoPendingKyberData) (pad : List (BitVec 8))
    (b0 : BitVec 8) (rest cur1 : List (BitVec 8)) (x4' subLen : BitVec 64) (paCur saCur : Nat)
    (hbs_eq : c.bs = b0 :: rest) (hpkb0 : pkb0 = sd.pendingKyberPreKey.getD emptyPendingKyber)
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : pad.length = 4)
    (hd32 : c.depth < 2 ^ 32) (hx4' : x4'.truncate 32 = BitVec.ofNat 32 c.depth)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hdv : decodeVarint (b0 :: rest) = some (subLen, cur1))
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hres : c.res = mergeSessionStructureField c.depth sd 14 .lengthDelimited c.bs)
    (hpa : c.E.ssFieldP c.depth sd 14 .lengthDelimited c.bs ≤ paCur)
    (hsa : c.E.ssFieldS c.depth sd 14 .lengthDelimited c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 14 .lengthDelimited c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 14 .lengthDelimited c.bs) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PkbOwn c sd pkb0 pad ∗
      c.cur cur1 ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 67 [.i64 c.bufPtrPtr, .i64 subLen, .i64 x4', .i64 c.selfPtr] := by
  have hbs_lt64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have hcur1_lt64 : cur1.length < 2 ^ 64 := by omega
  have hfp14 : c.E.ssFieldP c.depth sd 14 .lengthDelimited c.bs =
      genDelimitedCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP .lengthDelimited pkb0 c.bs := by
    rw [hpkb0]; rfl
  have hfs14 : c.E.ssFieldS c.depth sd 14 .lengthDelimited c.bs =
      genDelimitedCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS .lengthDelimited pkb0 c.bs := by
    rw [hpkb0]; rfl
  have hmf14 : mergeSessionStructureField c.depth sd 14 .lengthDelimited c.bs =
      (mergeLengthDelimited (mergePendingKyberField (c.depth - 1)) .lengthDelimited pkb0 c.bs).map fun (p', r) =>
        ({ sd with pendingKyberPreKey := some p' }, r) := by
    rw [hpkb0]; rfl
  iStart as [#hctx [hab [hpkb [hcur [hdata hheap]]]]]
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
    have hfp : c.E.ssFieldP c.depth sd 14 .lengthDelimited c.bs =
        c.E.errP + genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP
          (cur1.length - subLen.toNat) (cur1.length + 1) pkb0 cur1 := by
      rw [hfp14, hbs_eq]; unfold genDelimitedCost; simp [hdv, Nat.not_lt.mpr hge]
    have hfs : c.E.ssFieldS c.depth sd 14 .lengthDelimited c.bs =
        c.E.errS + genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS
          (cur1.length - subLen.toNat) (cur1.length + 1) pkb0 cur1 := by
      rw [hfs14, hbs_eq]; unfold genDelimitedCost; simp [hdv, Nat.not_lt.mpr hge]
    wp_steps; wp_jump; rw [hsub_eq]
    iDestruct (pack_cursor_u64 hbp8' hsl16' hcur1_bnd) with [hbuf hsl0 hsl8] as hcur
    iApply (pkb_loop_b75 c sd (cur1.length - subLen.toNat) (BitVec.zeroExtend 64 (x4'.truncate 32 - 1#32)) pad
      h344 hpad4 hd32 (sub_w32_one x4' c.hd2 hd32 hx4') hbs_cap hbnd (by omega)
      (cur1.length + 1) pkb0 cur1 paCur saCur (by omega) hcur1_le hcur1_drop
      (by rw [hfp] at hpa; omega) (by rw [hfs] at hsa; omega)
      (fun hn => ⟨by rw [hres, hmf14, hbs_eq]; unfold mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hn],
        by rw [hfp] at hpout; omega, by rw [hfs] at hsout; omega⟩)
      (fun p' c' hs => ⟨by rw [hres, hmf14, hbs_eq]; unfold mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hs],
        by rw [hfp] at hpout; omega, by rw [hfs] at hsout; omega⟩))
    iFrame!
  · have hlt : cur1.length < subLen.toNat := by
      have h : BitVec.ofNat 64 cur1.length < subLen := by clear *- hcs; simp at hcs; bv_omega
      rwa [BitVec.lt_def, ofNat64_toNat hcur1_lt64] at h
    have hnone : c.res = none := by rw [hres, hmf14, hbs_eq]; unfold mergeLengthDelimited; simp [hdv, hlt]
    have hfp : c.E.ssFieldP c.depth sd 14 .lengthDelimited c.bs = c.E.errP := by
      rw [hfp14, hbs_eq]; unfold genDelimitedCost; simp [hdv, hlt]
    have hfs : c.E.ssFieldS c.depth sd 14 .lengthDelimited c.bs = c.E.errS := by
      rw [hfs14, hbs_eq]; unfold genDelimitedCost; simp [hdv, hlt]
    wp_steps; wp_jump
    iMod (forget_slice16_pair c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur1.length)) (BitVec.ofNat 64 cur1.length)) with [hsl0 hsl8] as hsl
    iDestruct (pack_pkbOwn c sd pkb0 pad h344 hpad4) with [hpkb] as hsd
    iApply (ss_b69_err c _ { sd with pendingKyberPreKey := some pkb0 } paCur saCur hnone
      (fun pad40 hp40 => prostKindNonOwning_of_word pad40 hp40 (k := 7) (by decide) (by decide))
      (by rw [hfp] at hpa hpout; omega) (by rw [hfs] at hsa hsout; omega))
    iFrame!

private theorem pkb_b58_slice (pkb0 : ProtoPendingKyberData) (pad : List (BitVec 8))
    (b0 : BitVec 8) (rest : List (BitVec 8)) (x4' : BitVec 64) (paCur saCur : Nat)
    (hbs_eq : c.bs = b0 :: rest) (hpkb0 : pkb0 = sd.pendingKyberPreKey.getD emptyPendingKyber)
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : pad.length = 4)
    (hbp8 : c.bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl16 : c.slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hd32 : c.depth < 2 ^ 32) (hx4' : x4'.truncate 32 = BitVec.ofNat 32 c.depth)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hsafe : 11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast (List.cons_ne_nil _ _)).getLsbD 7 = false)
    (hres : c.res = mergeSessionStructureField c.depth sd 14 .lengthDelimited c.bs)
    (hpa : c.E.ssFieldP c.depth sd 14 .lengthDelimited c.bs ≤ paCur)
    (hsa : c.E.ssFieldS c.depth sd 14 .lengthDelimited c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 14 .lengthDelimited c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 14 .lengthDelimited c.bs)
    (hpa_ve : c.E.errP ≤ paCur) (hsa_ve : c.E.errS ≤ saCur) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PkbOwn c sd pkb0 pad ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
      ptsToU64 c.slicePtr .full c.dataPtr ∗
      ptsToU64 (c.slicePtr + 8#64) .full (BitVec.ofNat 64 (rest.length + 1)) ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 58 [.i64 c.dataPtr, .i64 (BitVec.ofNat 64 (rest.length + 1)),
        .i64 c.slicePtr, .i64 c.selfPtr, .i64 c.bufPtrPtr, .i64 x4'] := by
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  have hdrop0 : b0 :: rest = c.bs.drop (c.bs.length - (b0 :: rest).length) := by rw [hbs_eq]; simp
  pkb_varint_slice ⟨rfl, by rw [hbs_eq]; simp, rfl, ⟨List.cons_ne_nil _ _, hsafe⟩,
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
      iApply (pkb_b67_check c sd pkb0 pad b0 rest cur1 (BitVec.zeroExtend 64 (x4'.truncate 32)) vOut paCur saCur
        hbs_eq hpkb0 h344 hpad4 hd32 (by rw [show (BitVec.zeroExtend 64 (x4'.truncate 32)).truncate 32 = x4'.truncate 32 by bv_solve]; exact hx4')
        hbs_cap hbnd hdv hcur1_le hcur1_drop hres hpa hsa hpout hsout); iFrame!
  ) (
    wp_steps; wp_branch hbit; · exfalso; exact absurd hbit (by decide)
    have hnone : c.res = none := by rw [hres, hbs_eq]; dsimp only [mergeSessionStructureField, mergeLengthDelimited]; rw [← hpkb0]; simp [hdv]
    have hfp : c.E.ssFieldP c.depth sd 14 .lengthDelimited c.bs = c.E.errP := by rw [hbs_eq]; dsimp only [ProtoMergeEnv.ssFieldP, genDelimitedCost]; rw [← hpkb0]; simp [hdv]
    have hfs : c.E.ssFieldS c.depth sd 14 .lengthDelimited c.bs = c.E.errS := by rw [hbs_eq]; dsimp only [ProtoMergeEnv.ssFieldS, genDelimitedCost]; rw [← hpkb0]; simp [hdv]
    dsimp only [ptsToU64]; wp_steps; wp_jump
    iMod (forget_res24_err_152 (c.ab 0) boxPtr hpad8_len) with [ht1a ht1b hbox hpad8 hab128] as hab
    iMod (forget_slice16_pair c.slicePtr c.dataPtr (BitVec.ofNat 64 (rest.length + 1))) with [hsl0 hsl8] as hsl
    iDestruct (prostDecodeErrLe_of_err0 c.E.Block 2 boxPtr) with [herr0] as herr
    iDestruct (pack_pkbOwn c sd pkb0 pad h344 hpad4) with [hpkb] as hsd
    iApply (ss_b71_err_le2 c 0 boxPtr { sd with pendingKyberPreKey := some pkb0 } (paCur - c.E.err72P) (saCur - c.E.err72S) hnone (by decide)
      (by rw [hfp] at hpa hpout; omega) (by rw [hfs] at hsa hsout; omega)); iFrame!
  )

private theorem pkb_b17_delim (wt : WireType) (pkb0 : ProtoPendingKyberData) (pad : List (BitVec 8))
    (x2 x4 : BitVec 64) (paCur saCur : Nat)
    (hpkb0 : pkb0 = sd.pendingKyberPreKey.getD emptyPendingKyber)
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : pad.length = 4)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat) (hx4 : x4.truncate 32 = BitVec.ofNat 32 c.depth)
    (hd32 : c.depth < 2 ^ 32)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hres : c.res = mergeSessionStructureField c.depth sd 14 wt c.bs)
    (hpa : c.E.ssFieldP c.depth sd 14 wt c.bs ≤ paCur) (hsa : c.E.ssFieldS c.depth sd 14 wt c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 14 wt c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 14 wt c.bs) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PkbOwn c sd pkb0 pad ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 17 [.i64 x2, .i64 c.bufPtrPtr, .i64 x4, .i64 c.selfPtr] := by
  have hbs_lt64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  have hfp14 : c.E.ssFieldP c.depth sd 14 wt c.bs =
      genDelimitedCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP wt pkb0 c.bs := by rw [hpkb0]; rfl
  have hfs14 : c.E.ssFieldS c.depth sd 14 wt c.bs =
      genDelimitedCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS wt pkb0 c.bs := by rw [hpkb0]; rfl
  have hmf14 : mergeSessionStructureField c.depth sd 14 wt c.bs =
      (mergeLengthDelimited (mergePendingKyberField (c.depth - 1)) wt pkb0 c.bs).map fun (p', r) =>
        ({ sd with pendingKyberPreKey := some p' }, r) := by rw [hpkb0]; rfl
  have hpa_ve : c.E.errP ≤ paCur := by
    have : c.E.errP ≤ c.E.ssFieldP c.depth sd 14 wt c.bs := by
      rw [hfp14]; unfold genDelimitedCost; split
      · cases decodeVarint c.bs with | none => exact Nat.le_refl _ | some p => dsimp only; split <;> omega
      · exact Nat.le_refl _
    omega
  have hsa_ve : c.E.errS ≤ saCur := by
    have : c.E.errS ≤ c.E.ssFieldS c.depth sd 14 wt c.bs := by
      rw [hfs14]; unfold genDelimitedCost; split
      · cases decodeVarint c.bs with | none => exact Nat.le_refl _ | some p => dsimp only; split <;> omega
      · exact Nat.le_refl _
    omega
  iStart as [#hctx [hab [hpkb [hcur [hdata hheap]]]]]
  wp_steps; wp_branch hne
  · have hwt_ne : wt ≠ .lengthDelimited := by
      intro h; subst h
      have h32 : (x2.truncate 32 &&& 0xff#32) = 2#32 := by have h8 : x2.truncate 8 = 2#8 := hx2; bv_solve
      simp [h32] at hne
    have hnone : c.res = none := by rw [hres, hmf14]; unfold mergeLengthDelimited; simp [hwt_ne]
    have hfp : c.E.ssFieldP c.depth sd 14 wt c.bs = c.E.errP := by rw [hfp14]; unfold genDelimitedCost; simp [hwt_ne]
    have hfs : c.E.ssFieldS c.depth sd 14 wt c.bs = c.E.errS := by rw [hfs14]; unfold genDelimitedCost; simp [hwt_ne]
    iMod (ptsTo_forget_cursor c.bufPtrPtr c.slicePtr c.dataPtr c.bs) with [hcur] as [hbuf hsl]
    iDestruct (Entails.of_eq (uninit152_split_48_104 (c.ab 0))) with [hab] as [hab48 hab104]
    iDestruct (Entails.of_eq (uninit48_split_8_1_1_38 (c.ab 0))) with [hab48] as [h0 [h8 [h9 h10]]]
    iMaterialize h10 as ⟨%pad38, %hp38, hpad38⟩
    wp_steps; wp_jump
    have hjoin := ptsTo_join_wt_pad38 (c.ab 0) (6#64 &&& 281474976710655#64 ||| 9223372036854775808#64)
      (x2.truncate 8) ((2#32).truncate 8) pad38 hp38
    dsimp only [ptsToU64, AtomSep.ptsToU8] at hjoin
    iDestruct (Entails.of_eq hjoin) with [h0 h8 h9 hpad38] as hkb
    iDestruct (pack_pkbOwn c sd pkb0 pad h344 hpad4) with [hpkb] as hsd
    iApply (ss_b70_err c { sd with pendingKyberPreKey := some pkb0 }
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
      have hfp : c.E.ssFieldP c.depth sd 14 .lengthDelimited c.bs = c.E.errP := by rw [hbs0]; rfl
      have hfs : c.E.ssFieldS c.depth sd 14 .lengthDelimited c.bs = c.E.errS := by rw [hbs0]; rfl
      wp_steps; wp_jump
      iMod (forget_slice16_pair c.slicePtr c.dataPtr (BitVec.ofNat 64 c.bs.length)) with [hsl0 hsl8] as hsl
      iDestruct (pack_pkbOwn c sd pkb0 pad h344 hpad4) with [hpkb] as hsd
      iApply (ss_b69_err c _ { sd with pendingKyberPreKey := some pkb0 } paCur saCur hnone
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
            iApply (pkb_b58_slice c sd pkb0 pad b0 rest (BitVec.zeroExtend 64 (x4.truncate 32)) paCur saCur
              hbs_eq hpkb0 h344 hpad4 hbp8 hsl16 hd32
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
              pkb_varint_slow (by rw [hbs_eq]) hdrop0 (
                iApply (pkb_b67_check c sd pkb0 pad b0 rest cur1 _ vOut paCur saCur
                  hbs_eq hpkb0 h344 hpad4 hd32
                  (by rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (x4.truncate 32)))).truncate 32 = x4.truncate 32 by bv_solve]; exact hx4)
                  hbs_cap hbnd hdv hcur1_le hcur1_drop hres hpa hsa hpout hsout); iFrame!
              ) (
                wp_steps; wp_branch hz1; swap; · exfalso; exact hne_r1 (by simpa using hz1)
                have hnone : c.res = none := by rw [hres, hmf14, hbs_eq]; unfold mergeLengthDelimited; simp [hdv]
                have hfp : c.E.ssFieldP c.depth sd 14 .lengthDelimited c.bs = c.E.errP := by rw [hfp14, hbs_eq]; unfold genDelimitedCost; simp [hdv]
                have hfs : c.E.ssFieldS c.depth sd 14 .lengthDelimited c.bs = c.E.errS := by rw [hfs14, hbs_eq]; unfold genDelimitedCost; simp [hdv]
                iMod (ptsTo_forget_sliceRef c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest).length + min 10 (b0 :: rest).length)) ((b0 :: rest).length - min 10 (b0 :: rest).length)) with [hsl] as hsl
                iDestruct (prostDecodeErrLe_of_err0 c.E.Block 2 r1) with [herr0] as herr
                iDestruct (pack_pkbOwn c sd pkb0 pad h344 hpad4) with [hpkb] as hsd
                iApply (ss_b71_err_le2 c 0 r1 { sd with pendingKyberPreKey := some pkb0 } (paCur - c.E.err72P) (saCur - c.E.err72S) hnone (by decide)
                  (by rw [hfp] at hpa hpout; omega) (by rw [hfs] at hsa hsout; omega)); iFrame!
              )
            · iDestruct (Entails.of_eq hsub_last.symm) with [hdataP hlast hdataR] as hdata
              rw [← hbs_eq]
              have hlast_lo := lsb7_false_of_sext32_zext64_lsb31_false _ (by simpa using hlast_hi)
              iApply (pkb_b58_slice c sd pkb0 pad b0 rest (BitVec.zeroExtend 64 (x4.truncate 32)) paCur saCur
                hbs_eq hpkb0 h344 hpad4 hbp8 hsl16 hd32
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
          iApply (pkb_b67_check c sd pkb0 pad b0 rest rest x4 (b0.zeroExtend 64) paCur saCur
            hbs_eq hpkb0 h344 hpad4 hd32 hx4 hbs_cap hbnd hdv hrest_le hrest_drop hres hpa hsa hpout hsout)
          iFrame!

theorem ss_arm_tag14_b15 (wt : WireType) (x2 x4 : BitVec 64) (paCur saCur : Nat)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat) (hx4 : x4.truncate 32 = BitVec.ofNat 32 c.depth)
    (hd32 : c.depth < 2 ^ 32)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hres : c.res = mergeSessionStructureField c.depth sd 14 wt c.bs)
    (hpa : c.E.ssFieldP c.depth sd 14 wt c.bs ≤ paCur) (hsa : c.E.ssFieldS c.depth sd 14 wt c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 14 wt c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 14 wt c.bs) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 15 [.i64 c.selfPtr, .i64 x2, .i64 c.bufPtrPtr, .i64 x4] := by
  iStart as [#hctx [hab [hsd [hcur [hdata hheap]]]]]
  iDestruct (unpack_session_pkb c.E.Block c.selfPtr sd) with [hsd] as [%h344 [hss hopt]]
  rcases hpk : sd.pendingKyberPreKey with _ | pkb
  · dsimp only [OptPendingKyberOwn]
    iDestruct hopt as ⟨%tail, %hp, hnic, htail⟩
    obtain ⟨_, ht24⟩ := hp
    dsimp only [ptsToU64]
    wp_steps; wp_branch hne
    · exfalso; exact absurd hne (by decide)
    · have hopt_i := opt_pkb_none_to_init (c.selfPtr + 0x128#64) tail ht24
      simp only [ptsToU64, show (c.selfPtr + 0x128#64) + 8#64 = c.selfPtr + BitVec.ofNat 64 (296 + 8) by bv_omega] at hopt_i
      iMod (hopt_i) with [hnic htail] as [hu128 [hu130 [hu138 [hu140 hpad]]]]
      have hjoin16 : (ptsToUninit (c.selfPtr + 0x128#64) 8 ∗ ptsToUninit (c.selfPtr + BitVec.ofNat 64 (296 + 8)) 8) =
          ptsToUninit (c.selfPtr + 0x128#64) 16 := by
        rw [show c.selfPtr + BitVec.ofNat 64 (296 + 8) = (c.selfPtr + 0x128#64) + 8#64 by bv_omega]
        exact uninit16_split_8_8 (c.selfPtr + 0x128#64)
      iDestruct (Entails.of_eq hjoin16) with [hu128 hu130] as hu128_16
      rw [show (c.selfPtr + 0x128#64) + 16#64 = c.selfPtr + 0x138#64 by bv_omega]
      rw [show (c.selfPtr + 0x128#64) + 24#64 = c.selfPtr + 0x140#64 by bv_omega]
      rw [show (c.selfPtr + 0x128#64) + 28#64 = c.selfPtr + 0x144#64 by bv_omega]
      wp_steps; wp_jump
      have hvec0 := pack_empty_vec_u8 c.E.Block (c.selfPtr + 0x128#64) (add_off_bound h344 (by decide))
      simp only [ptsToU64, show (c.selfPtr + 0x128#64) + 8#64 = c.selfPtr + BitVec.ofNat 64 (296 + 8) by bv_omega,
                 show (c.selfPtr + 0x128#64) + 16#64 = c.selfPtr + 0x138#64 by bv_omega] at hvec0
      iApply (AtomSep.sepImp_mp_symm (RustVecU8Own c.E.Block (c.selfPtr + 0x128#64) .full []) _)
      iSplitR [hab hss hu140 hpad hcur hdata hheap]
      · iApply (hvec0); iFrame!
      iIntros hct
      iApply (pkb_b17_delim c sd wt emptyPendingKyber (tail.drop 20) x2 x4 paCur saCur
        (by rw [hpk]; rfl) h344 (by simp [ht24]) hx2 hx4 hd32 hbs_cap hbnd hres hpa hsa hpout hsout)
      dsimp only [PkbOwn, emptyPendingKyber, ptsToU32]; iFrame!
  · dsimp only [OptPendingKyberOwn]
    iDestruct hopt as ⟨%pad, %hp, hct, hpkid, hpad⟩
    obtain ⟨_, hpad4⟩ := hp
    rw [rustVecU8Own_unfold]
    iDestruct hct as ⟨%cap, %bp, %hpv, hcap, hbp, hlen, hbufM⟩
    obtain ⟨h24, hle, hc63, hne_bp, hbp_bd⟩ := hpv
    dsimp only [ptsToU64]
    wp_steps; wp_branch hne
    · rw [show c.selfPtr + BitVec.ofNat 64 (296 + 8) = (c.selfPtr + 0x128#64) + 8#64 by bv_omega,
          show c.selfPtr + BitVec.ofNat 64 (296 + 16) = (c.selfPtr + 0x128#64) + 16#64 by bv_omega,
          show c.selfPtr + BitVec.ofNat 64 (296 + 24) = c.selfPtr + 0x140#64 by bv_omega,
          show c.selfPtr + BitVec.ofNat 64 (296 + 28) = c.selfPtr + 0x144#64 by bv_omega]
      iApply (pkb_b17_delim c sd wt pkb pad x2 x4 paCur saCur
        (by rw [hpk]; rfl) h344 hpad4 hx2 hx4 hd32 hbs_cap hbnd hres hpa hsa hpout hsout)
      dsimp only [PkbOwn]
      iSplitL []; · iExact #hctx
      iSplitL [hab]; · iExact hab
      iSplitR [hcur hdata hheap]; swap; · iFrame!
      iSplitL [hss]; · iExact hss
      iSplitL [hcap hbp hlen hbufM]
      · rw [rustVecU8Own_unfold]; iExists cap; iExists bp
        iSplitL []; · iPureIntro; exact ⟨h24, hle, hc63, hne_bp, hbp_bd⟩
        dsimp only [ptsToU64]; iFrame!
      iFrame!
    · exfalso; dsimp only [Arm64.ConditionHolds] at hne; rw [cap_add1_ne_zero cap hc63] at hne; cases hne

end PkbArm

end LibsignalBinary.Proofs.Protocol.SessionMerge4VDecPkb
