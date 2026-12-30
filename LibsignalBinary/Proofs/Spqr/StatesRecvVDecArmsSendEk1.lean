/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5StatesRecvDecomp
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `States::recv` ProofLib V5 `send_ek` Arms 1 & 3 (`StatesRecvVDecArmsSendEk1`)

ProofLib V5 proofs of:
- Arm 1 (`KeysSampled`, tag `3`, `blk 41 → {99, 42} → {100 → 102 → 103 → 104 → 174, 105 → 174, 43 → 175}`),
- Arm 3 (`Ct1Received`, tag `5`, `blk 25 → {90, 26} → {91 → 93 → 94 → 174, 27 → 95 → 174, 43 → 175}`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSendEk1
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU8 ptsToU64 ptsToUninit ptsTo_append
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (AllocaId Val V4Fn)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem States Message spqrPolyApi spqrAuthApi
)
open GeneratedLean.VDec.SpqrV5StatesRecvDecomp (
  spqrStatesRecv_ccTable spqrStatesRecv_hints spqrStatesRecv_l1 spqrStatesRecv_atom_ok
)
open LibsignalBinary.Proofs.Spqr.Defs (
  MessageOwn ChunkOwn PolyEncoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesOwn UnchunkedHeaderSentOwn UnchunkedEkSentCt1ReceivedOwn
  ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx StatesWf LogFilterOff statesRecvJtAtom
  relocatable_chunkedHeaderSentOwn relocatable_chunkedEkSentCt1Own
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SpqrChunkedRecvContracts keysSampledRecvCt1ChunkSpec ct1RecvRecvCt2ChunkSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom StatesRecvResultOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound ptsToUninit_split2)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase (
  StatesRecvAbOk statesRecvPatchFn statesRecvEnvCtx statesRecvL2
  epilogueStateBytes epilogueStateBytes_length epilogueOut_to_raw
  epilogue_174_elimUninit epilogue_174_elimBupd bupd_elim_blk174 epilogue_174_finish_ok
  hab_ab_bnd hab_ab_al8
  statesRecvJtAtom_bytes_len
  MessagePayloadOwn messageOwn_eq_split messageOwn_of_split messageOwn_close_chunk
  statesRecvResultOwn_err_epochOutOfRange
  ptsTo_bytes8_eq_u64 ptsTo_discarded_elim ptsTo_take_drop_eq
  wpOps_call_memcpy wpOps_call_dropGlue
  val_decodeLE_w128_leBytes128 ptsTo_split_out960_err
  reclaim_16_4 reclaim_abLo_24_spills
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3 (
  statesRecvTailPost statesRecvIrPost StatesRecvReaches
  wpOps_call_v5_void_args wpOps_call_v5_1_args
  ptsTo_leBytes64_eq_u64 ptsTo_bupd_uninit_len ptsToU64_bupd_uninit
  ptsTo_discarded_subslice val_decodeLE_w64_slice val_decodeLE_w128_slice
  reclaim_ab_probe_432 reclaim_self_after_drop
  epilogue174Args epilogue174PreFlex pack_epilogue_result_none
  logFilterOff_ule2 logFilterOff_repack messageOwn_open_tag_ne
  relocatable_chunkedKeysSampled_prefix relocatable_chunkedCt1Received_prefix
  epilogueSliceBytes epilogueStateBytes_take512_split epilogueStateBytes_take512_off
  epilogueStateBytes_take888_off leBytes64_word64OfBytesLE_eq_take_drop
  ptsTo_join_take_drop ptsTo_join_cells448_lo ptsTo_join_cells448_hi ptsTo_join_cells48_tail
)

attribute [local instance] epilogue_174_elimUninit epilogue_174_elimBupd

local macro "reclaim_from " base:term "," off:term : tactic =>
  `(tactic| (
    generalize hbase_p : ($base) + ($off) = _p
    have hbase_eq : ($base) = _p + (-($off)) := by rw [← hbase_p]; simp [BitVec.add_assoc]
    conv_lhs => rw [hbase_eq]; simp only [BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, BitVec.add_zero]
    prog_alloca_reclaim))

/-! ## 1. Shared Slice & Packing Helpers -/

private theorem ptsTo_take8_drop_eq_u64 (base : BitVec 64) (bs : List (BitVec 8)) (off : Nat)
    (h : off + 8 ≤ bs.length) :
    ptsToU64 (base + BitVec.ofNat 64 off) .full (word64OfBytesLE bs off) =
      ptsTo (base + BitVec.ofNat 64 off) .full ((bs.drop off).take 8) := by
  rw [← ptsTo_leBytes64_eq_u64, leBytes64_word64OfBytesLE_eq_take_drop bs off h]

private theorem take_drop_prefix_only (tag : BitVec 64) (bs : List (BitVec 8)) (k n : Nat)
    (hk : 8 ≤ k) :
    List.take n (List.drop k (leBytes64 tag ++ bs)) = List.take n (List.drop (k - 8) bs) := by
  rw [List.drop_append, AtomSep.Pure.leBytes64_length,
      List.drop_eq_nil_of_le (by simp; omega), List.nil_append]

private theorem reclaim_self_504 (selfPtr tag ep : BitVec 64)
    (bs496 tail416 : List (BitVec 8))
    (hbs496 : bs496.length = 496) (htail416 : tail416.length = 416) :
    (ptsTo selfPtr .full (leBytes64 tag ++ bs496) ∗
      ptsToU64 (selfPtr + 504#64) .full ep ∗
      ptsTo (selfPtr + 512#64) .full tail416) ⊢ |==> ptsToUninit selfPtr 928 := by
  have h504 : (leBytes64 tag ++ bs496).length = 504 := by simp [hbs496]
  prog_alloca_reclaim

private theorem reclaim_abHi_sendEk1_unchanged (ab : AllocaId → BitVec 64)
    (w128 : BitVec 128) :
    (ptsToUninit (ab 0 + 928#64) 1776 ∗
      ptsTo (ab 0 + 2704#64) .full (leBytes128 w128) ∗
      ptsToUninit (ab 0 + 2720#64) 1376) ⊢ |==> ptsToUninit (ab 0 + 928#64) 3168 := by
  have h1 : ab 0 + 2704#64 = (ab 0 + 928#64) + 1776#64 := by rw [BitVec.add_assoc]; congr 1
  have h2 : ab 0 + 2720#64 = (ab 0 + 928#64) + 1792#64 := by rw [BitVec.add_assoc]; congr 1
  rw [h1, h2]; prog_alloca_reclaim

private theorem keysSampled_pack_headerSent {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr w480 : BitVec 64)
    (res : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (bs880 b432 b448 : List (BitVec 8)) (H880 : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hbs880_len : bs880.length = 880) (hb432 : b432.length = 16) (hb448 : b448.length = 32)
    (h880_rec : ∀ dst : BitVec 64, dst.toNat + 880 ≤ 2 ^ 64 →
      (ptsTo dst .full bs880 ∗ H880) ⊢ ChunkedHeaderSentOwn block dst .full res) :
    (ptsTo outPtr .full
      (epilogueSliceBytes (word64OfBytesLE bs880 496) 4#64
        (word64OfBytesLE bs880 464) (word64OfBytesLE bs880 472)
        (word64OfBytesLE bs880 456) (word64OfBytesLE bs880 448)
        w480 bs880 b448 (bs880.drop 504)
        (leBytes128 (word128OfBytesLE bs880 480)) 0) ∗
      ptsTo (outPtr + 0x3a0#64) .full
        (leBytes64 18446744073709551615#64 ++
          (leBytes64 (word64OfBytesLE bs880 472) ++ b432)) ∗ H880) ⊢
      StatesRecvResultOwn (F := F) block outPtr .full
        (.ok { key := none, state := .headerSent res }) := by
  have hpref := epilogueStateBytes_take888_off 4#64 w480 bs880 b448 0 (by omega)
  rw [List.drop_zero, List.take_of_length_le (by omega : bs880.length ≤ 880),
      Nat.zero_add, List.take_of_length_le (l := bs880.drop 504) (by simp [hbs880_len])] at hpref
  refine pack_epilogue_result_none block outPtr 4#64 880 (.headerSent res) _ bs880
    b432 H880 (word64OfBytesLE bs880 472) hout_bnd
    (epilogueStateBytes_length hb448 (by simp [hbs880_len]) (by simp))
    (by omega) hbs880_len hb432
    (by simpa only [Nat.zero_add] using hpref)
    fun tail htail => ?_
  dsimp only [StatesOwn]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
  have h888 : BitVec.ofNat 64 (8 + 880) = 0x378#64 := by decide
  rw [h888]
  sep_rw [h880_rec (outPtr + 8#64)
    (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 880) (by omega))]
  sep_cancel

local macro "finish_sendEk1_unchanged"
    pl:ident m:ident deps:ident contracts:ident ab:ident hab:ident
    outPtr:ident selfPtr:ident msgPtr:ident dqMsg:ident dqLog:ident logVal:ident
    st:term:max ep:term:max tag:term:max jtOff:term:max jtBytes:term:max
    msg:ident H496:ident physAvail:ident slotsAvail:ident
    bs496:ident hout_bnd:ident hbs496_len:ident hselfBs:ident houtBs:ident
    habLo_reclaim:ident habHi_reclaim:ident hself_reclaim:ident
    hbuild:ident hrecv_same:ident : tactic => `(tactic| (
  prog_alloca_split ($ab 0 + 464#64) into [16, 32, 8, 8, 376, 8, 16, 1776]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [$hselfBs:ident]
  prog_enter; prog_steps_block
  simp (discharger := omega) only [ProofLib.V4.MemW.bytes, ← $hselfBs:ident,
    take_drop_prefix_only, val_decodeLE_w64_slice, val_decodeLE_w128_slice,
    Nat.reduceSub, ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w128,
    ptsTo_leBytes64_eq_u64]
  prog_materialize ($ab 0 + 464#64); intro b432 hb432
  prog_materialize ($ab 0 + 480#64); intro b448 hb448
  prog_materialize ($ab 0 + 512#64); intro b480 hb480
  prog_materialize ($ab 0 + 528#64); intro b496 hb496
  sep_rw [ptsTo_bytes8_eq_u64 ($ab 0 + 512#64) b480 hb480]
  sep_rw [ptsTo_discarded_elim (($pl).atomAddr statesRecvJtAtom.id + $jtOff) $jtBytes]
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo $outPtr .full _ ∗ _)
    (Entails.trans (sepConj_mono_left _ (ptsTo_bupd_uninit_len (addr := $outPtr) $houtBs))
      (Entails.trans (AtomSep.bupd_frame_r _ _)
        (Entails.trans (AtomSep.bupd_mono ?_)
          (bupd_elim_blk174 $deps $contracts $ab _ _ _))))
  rw [$hrecv_same:ident]
  refine Entails.trans ?_
    (epilogue_174_finish_ok $deps $contracts $ab $hab $outPtr $selfPtr
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (word64OfBytesLE $bs496 456) (word64OfBytesLE $bs496 72)
      (word64OfBytesLE $bs496 448) (word64OfBytesLE $bs496 8) (word64OfBytesLE b480 0)
      b432 b448 b496 (leBytes128 (word128OfBytesLE $bs496 480)) _ _ _
      $st (.ok { key := none, state := $st }) $H496 (MessageOwn $msgPtr $dqMsg $msg)
      (LogFilterOff $pl $dqLog $logVal) $physAvail $slotsAvail $physAvail $slotsAvail
      $hout_bnd hb432 hb448 hb496 (by simp)
      (Nat.sub_le _ _) (Nat.sub_le _ _)
      $habLo_reclaim $habHi_reclaim $hself_reclaim ?_)
  · sep_cancel
  · have hpref := epilogueStateBytes_take512_split $tag $ep (word64OfBytesLE b480 0)
      $bs496 b448 b496 0 (by omega)
    rw [List.drop_zero, List.take_of_length_le (by omega : ($bs496).length ≤ 496)] at hpref
    refine pack_epilogue_result_none ($m).Block $outPtr $tag 504 $st _ ($bs496 ++ leBytes64 $ep)
      b432 $H496 (word64OfBytesLE $bs496 472) $hout_bnd
      (epilogueStateBytes_length hb448 hb496 (by simp))
      (by omega) (by simp [$hbs496_len:ident]) hb432
      (by simpa only [epilogueSliceBytes, Nat.zero_add] using hpref)
      $hbuild))

local macro "finish_sendEk1_err43"
    F:ident pl:ident m:ident deps:ident _ab:ident
    outPtr:ident selfPtr:ident _msgPtr:ident _dqMsg:ident _dqLog:ident _logVal:ident
    sDrop:ident msg:ident physAvail:ident slotsAvail:ident
    tag:term:max jtOff:term:max jtBytes:term:max tail416:ident
    hout_bnd:ident _hself_bnd:ident htail416:ident
    outBs:ident houtBs:ident hrecv_err:ident : tactic => `(tactic| (
  rw [$hrecv_err:ident]
  sep_rw [ptsTo_split_out960_err $outPtr $outBs $houtBs]
  have htake8_len : (($outBs).take 8).length = 8 := by simp [$houtBs:ident]
  have htake1_len : ((($outBs).drop 8).take 1).length = 1 := by simp [$houtBs:ident]
  have htake16_len : ((($outBs).drop 16).take 8).length = 8 := by simp [$houtBs:ident]
  have hpad7 : ((($outBs).drop 9).take 7).length = 7 := by simp [$houtBs:ident]
  have hpad8 : ((($outBs).drop 24).take 8).length = 8 := by simp [$houtBs:ident]
  have htail928 : (($outBs).drop 32).length = 928 := by simp [$houtBs:ident]
  prog_enter; prog_steps_block
  apply wpOps_call_dropGlue
    (Own := ChunkedCt1ReceivedOwn ($m).Block ($selfPtr + 8#64) .full $sDrop)
    ($selfPtr + 8#64) 0x1f8 $physAvail $slotsAvail ($deps).dropCt1RecvSN
  · exact ⟨$selfPtr + 8#64, $sDrop, $physAvail, $slotsAvail, rfl⟩
  · exact add_ofNat_bound (ptr := $selfPtr) (n1 := 8) (n2 := 0x1f8) (by omega)
  · rfl
  · sep_frame; exact Entails.rfl
  · intro physAfter hpa
    prog_steps_block
    simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w8,
      ptsTo_leBytes64_eq_u64]
    sep_rw [ptsTo_discarded_elim (($pl).atomAddr statesRecvJtAtom.id + $jtOff) $jtBytes]
    have herr := statesRecvResultOwn_err_epochOutOfRange (F := $F) ($m).Block $outPtr ($msg).epoch
      ((($outBs).drop 9).take 7) ((($outBs).drop 24).take 8) (($outBs).drop 32)
      $hout_bnd hpad7 hpad8 htail928
    sep_rw [herr]
    have hself_err :
        (ptsToU64 $selfPtr .full $tag ∗ ptsToUninit ($selfPtr + 8#64) 504 ∗
          ptsTo ($selfPtr + 512#64) .full $tail416) ⊢ |==> ptsToUninit $selfPtr 928 :=
      reclaim_self_after_drop $selfPtr $tag 504 416 $tail416 $htail416 rfl
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 $selfPtr .full $tag ∗ ptsToUninit ($selfPtr + 8#64) 504 ∗
        ptsTo ($selfPtr + 512#64) .full $tail416) ∗ _) ?_
    refine AtomSep.goal_bupd_trans _ _ _
      (Entails.trans (sepConj_mono_left _ hself_err) (AtomSep.bupd_frame_r _ _)) ?_
    prog_alloca_reclaim
    refine Entails.trans ?_ (sepExists_intro _ physAfter)
    refine Entails.trans ?_ (sepExists_intro _ $slotsAvail)
    refine pure_sepConj_intro_left ⟨Nat.le_trans (Nat.sub_le _ _) hpa, Nat.sub_le _ _⟩ ?_
    sep_cancel))

/-! ## 2. Arm 1 (`KeysSampled`, tag `3`, `blk 41`) -/

set_option maxHeartbeats 600000 in
/-- Arm 1 (`KeysSampled`): `States::recv` via VDec (`blk 41`). -/
theorem arm_keysSampled_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (_hwf : StatesWf (.keysSampled s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.keysSampled s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.keysSampled s))
        (statesRecvSlotsNeed deps contracts (.keysSampled s))
        (statesRecvStackNeed deps contracts)) := by
  v5_statesRecv_lift deps, contracts, hctx, hpl,
    spqrStatesRecv_ccTable, spqrStatesRecv_hints, spqrStatesRecv_l1, statesRecvL2,
    spqrStatesRecv_atom_ok
  intro ab x0 x1 x2 v0 v1 v2 v3 hab
  dsimp only [statesRecvSpec]
  rw [sepConj_assoc, AtomSep.sepConj_left_comm]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hout_nn, hout_al, hout_bnd,
    hself_nn, hself_al, hself_bnd, hmsg_nn, hmsg_al, hmsg_bnd, hnp, hphys, hslots⟩ => ?_
  subst x0 x1 x2
  dsimp only [StatesOwn]
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ tail416, ⌜selfPtr.toNat + 928 ≤ 2 ^ 64 ∧ tail416.length = 416⌝ ∗
      ptsToU64 selfPtr .full 3#64 ∗
      PolyEncoderOwn m.Block (selfPtr + 8#64) .full s.sending_hdr ∗
      UnchunkedHeaderSentOwn m.Block (selfPtr + 408#64) .full s.uc ∗
      ptsTo (selfPtr + 0x200#64) .full tail416) ∗ _) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun tail416 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, htail416⟩ => ?_
  dsimp only [UnchunkedHeaderSentOwn]
  have hopen496 := relocatable_chunkedKeysSampled_prefix m.Block s (selfPtr + 8#64)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 496) (by omega))
  dsimp only at hopen496
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopen496
  have hnorm1 : selfPtr + 408#64 + 0x30#64 = selfPtr + 456#64 := by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hnorm2 : selfPtr + 408#64 + 0x48#64 = selfPtr + 480#64 := by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hnorm3 : selfPtr + 408#64 + 0x60#64 = selfPtr + 504#64 := by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hnorm1, hnorm2, hnorm3]
  sep_rw [hopen496]
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs496 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H496 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs496_len, h496_rec⟩ => ?_
  have hrec_ks : ∀ q : BitVec 64, q.toNat + 504 ≤ 2 ^ 64 →
      (ptsTo q .full bs496 ∗ ptsToU64 (q + 496#64) .full s.uc.epoch ∗ H496) ⊢
        (PolyEncoderOwn m.Block q .full s.sending_hdr ∗
         UnchunkedHeaderSentOwn m.Block (q + 0x190#64) .full s.uc) := fun q hq => by
    dsimp only [UnchunkedHeaderSentOwn]
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left
      (add_ofNat_bound (ptr := q) (n1 := 0x190) (n2 := 0x68) (by omega)) Entails.rfl))
    have h496p := h496_rec q (by omega)
    have hq1 : q + 0x190#64 + 0x30#64 = q + 448#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hq2 : q + 0x190#64 + 0x48#64 = q + 472#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hq3 : q + 0x190#64 + 0x60#64 = q + 496#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hq1, hq2, hq3]; sep_rw [h496p]; sep_perm
  have hbuild_ks : ∀ tail : List (BitVec 8), tail.length = 928 - (8 + 504) →
      (ptsToU64 outPtr .full 3#64 ∗
        (ptsTo (outPtr + 8#64) .full (bs496 ++ leBytes64 s.uc.epoch) ∗ H496) ∗
        ptsTo (outPtr + BitVec.ofNat 64 (8 + 504)) .full tail) ⊢
      StatesOwn m.Block outPtr .full (.keysSampled s) := fun tail htail => by
    dsimp only [StatesOwn]
    refine Entails.trans ?_ (sepExists_intro _ tail)
    refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
    have h512 : BitVec.ofNat 64 (8 + 504) = 0x200#64 := by decide
    rw [h512, ptsTo_append (by simp [hbs496_len])]
    have h496_bv : BitVec.ofNat 64 bs496.length = 496#64 := by rw [hbs496_len]
    rw [h496_bv, ptsTo_leBytes64_eq_u64]
    sep_rw [hrec_ks (outPtr + 8#64)
      (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 504) (by omega))]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_cancel
  have hjt_slice :
      ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ⊢
      ptsTo (pl.atomAddr statesRecvJtAtom.id + 2#64) .discarded [0x2d#8, 0x01#8] := by
    have hsub := ptsTo_discarded_subslice (pl.atomAddr statesRecvJtAtom.id)
      statesRecvJtAtom.bytes 2 2
      (by rw [statesRecvJtAtom_bytes_len]; omega)
      (by rw [statesRecvJtAtom_bytes_len]; omega)
    have heq : (statesRecvJtAtom.bytes.drop 2).take 2 = [0x2d#8, 0x01#8] := by decide +kernel
    simpa only [heq] using hsub
  sep_rw [hjt_slice]
  sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
  sep_rw [messageOwn_eq_split msgPtr dqMsg msg]
  sep_rw [ptsToUninit_split2 (ab 0) 8 4088 (by omega)]
  prog_alloca_split (ab 0 + 8#64) into [424, 8, 8, 8, 8, 2240, 16, 1376]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter
  prog_steps 7
  refine ProofLib.V4.Tactics.wpOps_assert_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_ ?_
  · simp [ProofLib.V4.envGet, ProofLib.V4.Val.asBool, ProofLib.V4.evalCorePureOp,
      ProofLib.V4.evalCmpPred, ProofLib.V4.evalBinOp, ProofLib.V4.Val.decodeLE, BitVec.add_assoc]
    decide
  prog_steps_block
  have hself_join :
      (ptsToU64 selfPtr .full 3#64 ∗ ptsTo (selfPtr + 8#64) .full bs496) =
      ptsTo selfPtr .full (leBytes64 3#64 ++ bs496) := by
    rw [ptsTo_append (by simp [hbs496_len])]
    have h8 : BitVec.ofNat 64 (leBytes64 3#64).length = 8#64 := by simp
    rw [h8]; simp only [ptsTo_leBytes64_eq_u64]
  sep_rw [hself_join]
  generalize hselfBs : (leBytes64 3#64 ++ bs496) = selfBs
  have hselfBs_len : selfBs.length = 504 := by rw [← hselfBs]; simp [hbs496_len]
  prog_materialize outPtr; intro outBs houtBs
  prog_steps_block
  simp (discharger := omega) only [ProofLib.V4.MemW.bytes, ← hselfBs,
    take_drop_prefix_only, val_decodeLE_w64_slice, val_decodeLE_w128_slice,
    Nat.reduceSub, ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w128,
    ptsTo_leBytes64_eq_u64]
  have habLo_reclaim :
      (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 424) ⊢ |==> ptsToUninit (ab 0) 432 :=
    reclaim_ab_probe_432 ab
  have hself_reclaim :
      (ptsTo selfPtr .full (leBytes64 3#64 ++ bs496) ∗
        ptsToU64 (selfPtr + 504#64) .full s.uc.epoch ∗
        ptsTo (selfPtr + 512#64) .full tail416) ⊢ |==> ptsToUninit selfPtr 928 :=
    reclaim_self_504 selfPtr 3#64 s.uc.epoch bs496 tail416 hbs496_len htail416
  have habHi_unchanged :
      (ptsToUninit (ab 0 + 928#64) 1776 ∗
        ptsTo (ab 0 + 2704#64) .full (leBytes128 (word128OfBytesLE bs496 480)) ∗
        ptsToUninit (ab 0 + 2720#64) 1376) ⊢ |==> ptsToUninit (ab 0 + 928#64) 3168 :=
    reclaim_abHi_sendEk1_unchanged ab (word128OfBytesLE bs496 480)
  by_cases heq : msg.epoch = s.uc.epoch
  · prog_branch_true by rw [heq]; simp [BitVec.ule]
    by_cases hct1 : ∃ c : CryptoVerification.LibsignalSpqrV1.Chunk, msg.payload = .ct1 c
    · rcases hct1 with ⟨c, hpay⟩
      rw [hpay]; dsimp only [MessagePayloadOwn]
      refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ p0 p1 : List (BitVec 8), ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
          ptsToU8 (msgPtr + 8#64) dqMsg 5#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
          ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1) ∗ _) ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun p0 => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun p1 => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hp0, hp1⟩ => ?_
      prog_enter; prog_steps_block
      have hgt_f : ¬ (s.uc.epoch < msg.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hrecv_unfold : States.recv K (.keysSampled s) msg =
          (do let s' ← CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic
                (s.recv_ct1_chunk msg.epoch c)
              .ok { key := none, state := .headerSent s' }) := by
        unfold States.recv
        dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.epoch]
        simp [hgt_f, hlt_f, hpay]
      rw [hrecv_unfold] at hnp ⊢
      cases hres : s.recv_ct1_chunk msg.epoch c with
      | error err =>
        simp [hres, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
          CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
          CryptoVerification.LibsignalSpqrV1.StatesError.isPanic, Bind.bind, Except.bind] at hnp
      | ok res =>
        simp only [CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Bind.bind, Except.bind]
        v5_open_log_filter pl, dqLog, logVal, hlog_le
        prog_enter; prog_steps_block
        prog_branch_true by exact logFilterOff_ule2 hlog_le
        prog_alloca_split (ab 0 + 464#64) into [464, 504, 376, 880, 16]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        prog_alloca_split (ab 0 + 928#64) into
          [8, 8, 8, 8, 16, 8, 16, 8, 16, 8, 16, 8,
           16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
           8, 8, 8, 8, 16, 8]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        prog_enter; prog_steps_block
        simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w128,
          ptsTo_leBytes64_eq_u64]
        have hlo := ptsTo_join_cells448_lo (ab 0 + 928#64) bs496 (by omega)
        have hhi := ptsTo_join_cells448_hi (ab 0 + 928#64) bs496 (by omega)
        have h48 := ptsTo_join_cells48_tail (ab 0 + 928#64) bs496 (by omega)
        have hjn1 := ptsTo_join_take_drop (ab 0 + 928#64) bs496 (n := 192) (m := 256) (by omega)
        have hjn2 := ptsTo_join_take_drop (ab 0 + 928#64) bs496 (n := 448) (m := 48) (by omega)
        rw [List.take_of_length_le (by omega : bs496.length ≤ 448 + 48)] at hjn2
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hlo hhi h48 hjn1 hjn2
        sep_rw [hlo, hhi, hjn1, h48, hjn2]
        have hpack_928 := hrec_ks (ab 0 + 928#64) (hab_ab_bnd hab 928 504 (by omega))
        have h928_496 : ab 0 + 928#64 + 496#64 = ab 0 + 1424#64 := by
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [h928_496] at hpack_928
        sep_rw [hpack_928]
        apply wpOps_call_v5_void_args (nArgs := 4)
          (abi := keysSampledRecvCt1ChunkSpec F m.Heap m.Block
            (ab 0 + 1808#64) (ab 0 + 928#64) (msgPtr + 10#64) dqMsg s msg.epoch c res
            physAvail slotsAvail (contracts.keysSampledPN s) (contracts.keysSampledSlN s)
            contracts.keysSampledSN)
          (xs := [ab 0 + 1808#64, ab 0 + 928#64, msg.epoch, msgPtr + 10#64])
          (Q := ptsToUninit (ab 0 + 1808#64) 0x370 ∗
            PolyEncoderOwn m.Block (ab 0 + 928#64) .full s.sending_hdr ∗
            UnchunkedHeaderSentOwn m.Block (ab 0 + 928#64 + 0x190#64) .full s.uc ∗
            ChunkOwn (msgPtr + 10#64) dqMsg c ∗ m.Heap physAvail slotsAvail)
        · exact ⟨ab 0 + 1808#64, ab 0 + 928#64, msgPtr + 10#64, dqMsg, s, msg.epoch, c, res,
            physAvail, slotsAvail, rfl⟩
        · rfl
        · rfl
        · dsimp only [keysSampledRecvCt1ChunkSpec,
            LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.regsOfGprList,
            List.getD_cons_zero, List.getD_cons_succ]
          simp only [statesRecvPhysNeed, statesRecvSlotsNeed] at hphys hslots
          exact pure_sepConj_intro_left
            ⟨rfl, rfl, rfl, rfl, hres,
              hab_ab_al8 hab 1808 (by decide) (by omega), hab_ab_bnd hab 1808 0x370 (by omega),
              hab_ab_al8 hab 928 (by decide) (by omega), hab_ab_bnd hab 928 0x1f8 (by omega),
              add_ofNat_bound (ptr := msgPtr) (n1 := 10) (n2 := 34) (by omega),
              hphys, hslots⟩ Entails.rfl
        · sep_frame; exact Entails.rfl
        · dsimp only [keysSampledRecvCt1ChunkSpec]
          rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun physAfter => ?_
          rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun slotsAfter => ?_
          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpa, hsa, _⟩ => ?_
          have hopen880 := relocatable_chunkedHeaderSentOwn m.Block res (ab 0 + 1808#64)
            (hab_ab_bnd hab 1808 880 (by omega))
          dsimp only at hopen880
          sep_rw [hopen880]
          rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs880 => ?_
          rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H880 => ?_
          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs880_len, h880_rec⟩ => ?_
          have h880_split := ptsTo_take_drop_eq (ab 0 + 1808#64) .full bs880 504 (by omega) (by omega)
          have h880_504 := ptsTo_take_drop_eq (ab 0 + 1808#64) .full (bs880.take 504) 496
            (by simp [hbs880_len]) (by simp [hbs880_len])
          have h880_lo := ptsTo_join_cells448_lo (ab 0 + 1808#64) bs880 (by omega)
          have h880_hi := ptsTo_join_cells448_hi (ab 0 + 1808#64) bs880 (by omega)
          have h880_48 := ptsTo_join_cells48_tail (ab 0 + 1808#64) bs880 (by omega)
          have h880_jn1 := ptsTo_join_take_drop (ab 0 + 1808#64) bs880 (n := 192) (m := 256) (by omega)
          have h880_jn2 := ptsTo_join_take_drop (ab 0 + 1808#64) bs880 (n := 448) (m := 48) (by omega)
          have h880_496 := ptsTo_take8_drop_eq_u64 (ab 0 + 1808#64) bs880 496 (by omega)
          have h880_tk496 : (bs880.take 504).take 496 = bs880.take 496 := by
            rw [List.take_take]; simp
          have h880_dp496 : (bs880.take 504).drop 496 = (bs880.drop 496).take 8 := by
            rw [List.drop_take]
          rw [h880_tk496, h880_dp496] at h880_504
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at h880_split h880_504 h880_lo h880_hi h880_48 h880_jn1 h880_jn2 h880_496
          sep_rw [h880_split, h880_504, ← h880_496, ← h880_jn2, ← h880_jn1, ← h880_lo, ← h880_hi, ← h880_48]
          prog_alloca_split (ab 0 + 8#64) into
            [40, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
             16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
          prog_alloca_split (ab 0 + 464#64) into [16, 32, 8, 8, 376, 8, 16]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          prog_steps_block
          prog_enter; prog_steps_block
          apply wpOps_call_memcpy .full (ab 0 + 528#64) (ab 0 + 2312#64) 376 (bs880.drop 504)
            (by simp [hbs880_len]) (hab_ab_bnd hab 528 376 (by omega))
            (hab_ab_bnd hab 2312 376 (by omega))
          · rfl
          · sep_frame; exact Entails.rfl
          · prog_steps_block
            prog_enter; prog_steps_block
            simp only [ptsTo_leBytes64_eq_u64]
            refine Entails.trans ?_ (bupd_elim_blk174 deps contracts ab _ _ _)
            sep_rw [ptsTo_bupd_uninit_len (addr := outPtr) houtBs, reclaim_abLo_24_spills ab]
            refine Entails.trans ?_ (AtomSep.bupd_intro _)
            sep_rw [h880_48, h880_hi]
            sep_rw [h880_lo]
            sep_rw [h880_jn1, h880_jn2, h880_496, ← h880_504, ← h880_split]
            prog_materialize (ab 0 + 464#64); intro b432 hb432
            prog_materialize (ab 0 + 480#64); intro b448 hb448
            prog_materialize (ab 0 + 512#64); intro b480 hb480
            sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 512#64) b480 hb480]
            sep_rw [logFilterOff_repack pl dqLog logVal hlog_le]
            sep_rw [messageOwn_close_chunk msgPtr dqMsg msg 5#8 c p0 p1 hmsg_bnd hp0 hp1
              (.inr (.inr (.inr (.inl ⟨hpay, rfl⟩))))]
            sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id + 2#64) [0x2d#8, 0x01#8]]
            have habHi_880 :
                (ptsToUninit (ab 0 + 928#64) 504 ∗ ptsToUninit (ab 0 + 1432#64) 376 ∗
                  ptsTo (ab 0 + 1808#64) .full bs880 ∗ ptsToUninit (ab 0 + 2688#64) 16 ∗
                  ptsTo (ab 0 + 2704#64) .full (leBytes128 (word128OfBytesLE bs496 480)) ∗
                  ptsToUninit (ab 0 + 2720#64) 1376) ⊢ |==> ptsToUninit (ab 0 + 928#64) 3168 := by
              reclaim_from (ab 0), 928#64
            refine Entails.trans ?_
              (epilogue_174_finish_ok deps contracts ab hab outPtr selfPtr
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                (word64OfBytesLE bs880 456) (word64OfBytesLE bs880 72)
                (word64OfBytesLE bs880 448) (word64OfBytesLE bs880 8) (word64OfBytesLE b480 0)
                b432 b448 (bs880.drop 504) (leBytes128 (word128OfBytesLE bs880 480)) _ _ _
                (.keysSampled s) (.ok { key := none, state := .headerSent res })
                H880 (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
                physAvail slotsAvail physAfter slotsAfter hout_bnd hb432 hb448
                (by simp [hbs880_len]) (by simp)
                (by simp only [statesRecvPhysNeed]; omega)
                (by simp only [statesRecvSlotsNeed]; omega)
                (AtomSep.bupd_intro _) habHi_880 hself_reclaim ?_)
            · sep_cancel
            · simpa only [epilogueSliceBytes, Nat.zero_add] using
                keysSampled_pack_headerSent m.Block outPtr (word64OfBytesLE b480 0) res
                  bs880 b432 b448 H880 hout_bnd hbs880_len hb432 hb448 h880_rec
    · have hne_ct1 : ∀ c, msg.payload ≠ .ct1 c := fun c h => hct1 ⟨c, h⟩
      sep_rw [messageOwn_of_split msgPtr dqMsg msg hmsg_bnd]
      sep_rw [messageOwn_open_tag_ne msgPtr dqMsg msg (· ≠ 5#8)
        (by cases h : msg.payload <;> simp_all)]
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun tag => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Rmsg => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨htag5, hclose_msg⟩ => ?_
      prog_enter; prog_steps_block
      have hne5_bv : (BitVec.zeroExtend 32 tag != 5#32) = true := by
        simp only [bne_iff_ne]
        intro h; apply htag5
        have h1 := congrArg BitVec.toNat h
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
        exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
      prog_branch_true by exact hne5_bv
      sep_rw [hclose_msg]
      have hrecv_same : States.recv K (.keysSampled s) msg =
          .ok { key := none, state := .keysSampled s } := by
        have hgt_f : ¬ (s.uc.epoch < msg.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
        have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
        cases hpay : msg.payload with
        | ct1 c => exact absurd hpay (hne_ct1 c)
        | none | hdr _ | ek _ | ekCt1Ack _ | ct1Ack _ | ct2 _ =>
          simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.epoch,
            hgt_f, hlt_f, hpay]
      finish_sendEk1_unchanged pl m deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
        (.keysSampled s) s.uc.epoch 3#64 2#64 [0x2d#8, 0x01#8] msg H496 physAvail slotsAvail
        bs496 hout_bnd hbs496_len hselfBs houtBs habLo_reclaim habHi_unchanged hself_reclaim
        hbuild_ks hrecv_same
  · by_cases hlt : msg.epoch < s.uc.epoch
    · have hlt_n : msg.epoch.toNat < s.uc.epoch.toNat := by simpa [BitVec.lt_def] using hlt
      prog_branch_false by
        have h1 : BitVec.ule s.uc.epoch msg.epoch = false := by simp [BitVec.ule]; omega
        simp [h1]
      sep_rw [messageOwn_of_split msgPtr dqMsg msg hmsg_bnd]
      prog_enter; prog_steps_block
      prog_branch_true by
        have h1 : BitVec.ule s.uc.epoch msg.epoch = false := by simp [BitVec.ule]; omega
        simp [h1]
      have hrecv_same : States.recv K (.keysSampled s) msg =
          .ok { key := none, state := .keysSampled s } := by
        have hgt_f : ¬ (s.uc.epoch < msg.epoch) := by simp only [BitVec.lt_def] at hlt ⊢; omega
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.epoch,
          hgt_f, hlt]
      finish_sendEk1_unchanged pl m deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
        (.keysSampled s) s.uc.epoch 3#64 2#64 [0x2d#8, 0x01#8] msg H496 physAvail slotsAvail
        bs496 hout_bnd hbs496_len hselfBs houtBs habLo_reclaim habHi_unchanged hself_reclaim
        hbuild_ks hrecv_same
    · have hgt : s.uc.epoch < msg.epoch := by
        simp only [BitVec.lt_def] at hlt ⊢
        have hne : msg.epoch.toNat ≠ s.uc.epoch.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        omega
      have hgt_n : s.uc.epoch.toNat < msg.epoch.toNat := by simpa [BitVec.lt_def] using hgt
      prog_branch_false by
        have h1 : BitVec.ule s.uc.epoch msg.epoch = true := by simp [BitVec.ule]; omega
        have h2 : BitVec.ule msg.epoch s.uc.epoch = false := by simp [BitVec.ule]; omega
        simp [h1, h2]
      sep_rw [messageOwn_of_split msgPtr dqMsg msg hmsg_bnd]
      prog_enter; prog_steps_block
      prog_branch_false by
        have h1 : BitVec.ule s.uc.epoch msg.epoch = true := by simp [BitVec.ule]; omega
        have h2 : BitVec.ule msg.epoch s.uc.epoch = false := by simp [BitVec.ule]; omega
        simp [h1, h2]
      sep_rw [← hself_join]
      have hpack_self := hrec_ks (selfPtr + 8#64)
        (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 504) (by omega))
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_self
      sep_rw [hpack_self]
      let sDrop : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received
          spqrPolyApi (spqrAuthApi F) :=
        { sending_ek := s.sending_hdr
          uc := { auth := s.uc.auth, dk := s.uc.ek, ct1 := s.uc.dk, epoch := s.uc.epoch } }
      have hdrop_own :
          (PolyEncoderOwn m.Block (selfPtr + 8#64) .full s.sending_hdr ∗
            UnchunkedHeaderSentOwn m.Block (selfPtr + 408#64) .full s.uc) ⊢
            ChunkedCt1ReceivedOwn m.Block (selfPtr + 8#64) .full sDrop := by
        dsimp only [ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn, UnchunkedHeaderSentOwn, sDrop]
        have h408 : selfPtr + 8#64 + 0x190#64 = selfPtr + 408#64 := by
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [h408]
        exact pure_sepConj_intro_left
          (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 504) (by omega)) Entails.rfl
      sep_rw [hdrop_own]
      have hrecv_err : States.recv K (.keysSampled s) msg =
          .error (.err (.epochOutOfRange msg.epoch)) := by
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.epoch, hgt]
      finish_sendEk1_err43 F pl m deps ab outPtr selfPtr msgPtr dqMsg dqLog logVal
        sDrop msg physAvail slotsAvail 3#64 2#64 [0x2d#8, 0x01#8] tail416
        hout_bnd hself_bnd htail416 outBs houtBs hrecv_err

/-! ## 3. Arm 3 (`Ct1Received`, tag `5`, `blk 25`) -/

set_option maxHeartbeats 600000 in
/-- Arm 3 (`Ct1Received`): `States::recv` via VDec (`blk 25`). -/
theorem arm_ct1Received_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (_hwf : StatesWf (.ct1Received s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Received s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.ct1Received s))
        (statesRecvSlotsNeed deps contracts (.ct1Received s))
        (statesRecvStackNeed deps contracts)) := by
  v5_statesRecv_lift deps, contracts, hctx, hpl,
    spqrStatesRecv_ccTable, spqrStatesRecv_hints, spqrStatesRecv_l1, statesRecvL2,
    spqrStatesRecv_atom_ok
  intro ab x0 x1 x2 v0 v1 v2 v3 hab
  dsimp only [statesRecvSpec]
  rw [sepConj_assoc, AtomSep.sepConj_left_comm]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hout_nn, hout_al, hout_bnd,
    hself_nn, hself_al, hself_bnd, hmsg_nn, hmsg_al, hmsg_bnd, hnp, hphys, hslots⟩ => ?_
  subst x0 x1 x2
  dsimp only [StatesOwn]
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ tail416, ⌜selfPtr.toNat + 928 ≤ 2 ^ 64 ∧ tail416.length = 416⌝ ∗
      ptsToU64 selfPtr .full 5#64 ∗
      ChunkedCt1ReceivedOwn m.Block (selfPtr + 8#64) .full s ∗
      ptsTo (selfPtr + 0x200#64) .full tail416) ∗ _) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun tail416 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, htail416⟩ => ?_
  dsimp only [ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn]
  have hopen496 := relocatable_chunkedCt1Received_prefix m.Block s (selfPtr + 8#64)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 496) (by omega))
  dsimp only at hopen496
  have hnorm1 : selfPtr + 8#64 + 0x190#64 + 0x30#64 = selfPtr + 8#64 + 448#64 := by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hnorm2 : selfPtr + 8#64 + 0x190#64 + 0x48#64 = selfPtr + 8#64 + 472#64 := by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hnorm1, hnorm2]
  sep_rw [hopen496]
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs496 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H496 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs496_len, h496_rec⟩ => ?_
  have hrec_ct1 : ∀ q : BitVec 64, q.toNat + 504 ≤ 2 ^ 64 →
      (ptsTo q .full bs496 ∗ ptsToU64 (q + 496#64) .full s.uc.epoch ∗ H496) ⊢
        ChunkedCt1ReceivedOwn m.Block q .full s := fun q hq => by
    dsimp only [ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn]
    refine pure_sepConj_intro_left hq ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left
      (add_ofNat_bound (ptr := q) (n1 := 0x190) (n2 := 0x68) (by omega)) Entails.rfl))
    have h496p := h496_rec q (by omega)
    have hq1 : q + 0x190#64 + 0x30#64 = q + 448#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hq2 : q + 0x190#64 + 0x48#64 = q + 472#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hq3 : q + 0x190#64 + 0x60#64 = q + 496#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hq1, hq2, hq3]; sep_rw [h496p]; sep_perm
  have hbuild_ct1 : ∀ tail : List (BitVec 8), tail.length = 928 - (8 + 504) →
      (ptsToU64 outPtr .full 5#64 ∗
        (ptsTo (outPtr + 8#64) .full (bs496 ++ leBytes64 s.uc.epoch) ∗ H496) ∗
        ptsTo (outPtr + BitVec.ofNat 64 (8 + 504)) .full tail) ⊢
      StatesOwn m.Block outPtr .full (.ct1Received s) := fun tail htail => by
    dsimp only [StatesOwn]
    refine Entails.trans ?_ (sepExists_intro _ tail)
    refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
    have h512 : BitVec.ofNat 64 (8 + 504) = 0x200#64 := by decide
    rw [h512, ptsTo_append (by simp [hbs496_len])]
    have h496_bv : BitVec.ofNat 64 bs496.length = 496#64 := by rw [hbs496_len]
    rw [h496_bv]
    sep_rw [hrec_ct1 (outPtr + 8#64)
      (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 504) (by omega))]
    sep_cancel
  have hjt_slice :
      ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ⊢
      ptsTo (pl.atomAddr statesRecvJtAtom.id + 6#64) .discarded [0xc0#8, 0x00#8] := by
    have hsub := ptsTo_discarded_subslice (pl.atomAddr statesRecvJtAtom.id)
      statesRecvJtAtom.bytes 6 2
      (by rw [statesRecvJtAtom_bytes_len]; omega)
      (by rw [statesRecvJtAtom_bytes_len]; omega)
    have heq : (statesRecvJtAtom.bytes.drop 6).take 2 = [0xc0#8, 0x00#8] := by decide +kernel
    simpa only [heq] using hsub
  sep_rw [hjt_slice]
  sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
  sep_rw [messageOwn_eq_split msgPtr dqMsg msg]
  sep_rw [ptsToUninit_split2 (ab 0) 8 4088 (by omega)]
  prog_alloca_split (ab 0 + 8#64) into [424, 8, 8, 8, 8, 2240, 16, 1376]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter
  prog_steps 7
  refine ProofLib.V4.Tactics.wpOps_assert_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_ ?_
  · simp [ProofLib.V4.envGet, ProofLib.V4.Val.asBool, ProofLib.V4.evalCorePureOp,
      ProofLib.V4.evalCmpPred, ProofLib.V4.evalBinOp, ProofLib.V4.Val.decodeLE, BitVec.add_assoc]
    decide
  prog_steps_block
  have hself_join :
      (ptsToU64 selfPtr .full 5#64 ∗ ptsTo (selfPtr + 8#64) .full bs496) =
      ptsTo selfPtr .full (leBytes64 5#64 ++ bs496) := by
    rw [ptsTo_append (by simp [hbs496_len])]
    have h8 : BitVec.ofNat 64 (leBytes64 5#64).length = 8#64 := by simp
    rw [h8]; simp only [ptsTo_leBytes64_eq_u64]
  sep_rw [hself_join]
  generalize hselfBs : (leBytes64 5#64 ++ bs496) = selfBs
  have hselfBs_len : selfBs.length = 504 := by rw [← hselfBs]; simp [hbs496_len]
  prog_materialize outPtr; intro outBs houtBs
  prog_steps_block
  simp (discharger := omega) only [ProofLib.V4.MemW.bytes, ← hselfBs,
    take_drop_prefix_only, val_decodeLE_w64_slice, val_decodeLE_w128_slice,
    Nat.reduceSub, ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w128,
    ptsTo_leBytes64_eq_u64]
  have habLo_reclaim :
      (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 424) ⊢ |==> ptsToUninit (ab 0) 432 :=
    reclaim_ab_probe_432 ab
  have hself_reclaim :
      (ptsTo selfPtr .full (leBytes64 5#64 ++ bs496) ∗
        ptsToU64 (selfPtr + 504#64) .full s.uc.epoch ∗
        ptsTo (selfPtr + 512#64) .full tail416) ⊢ |==> ptsToUninit selfPtr 928 :=
    reclaim_self_504 selfPtr 5#64 s.uc.epoch bs496 tail416 hbs496_len htail416
  have habHi_unchanged :
      (ptsToUninit (ab 0 + 928#64) 1776 ∗
        ptsTo (ab 0 + 2704#64) .full (leBytes128 (word128OfBytesLE bs496 480)) ∗
        ptsToUninit (ab 0 + 2720#64) 1376) ⊢ |==> ptsToUninit (ab 0 + 928#64) 3168 :=
    reclaim_abHi_sendEk1_unchanged ab (word128OfBytesLE bs496 480)
  by_cases heq : msg.epoch = s.uc.epoch
  · prog_branch_true by rw [heq]; simp [BitVec.ule]
    by_cases hct2 : ∃ c : CryptoVerification.LibsignalSpqrV1.Chunk, msg.payload = .ct2 c
    · rcases hct2 with ⟨c, hpay⟩
      rw [hpay]; dsimp only [MessagePayloadOwn]
      refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ p0 p1 : List (BitVec 8), ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
          ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
          ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1) ∗ _) ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun p0 => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun p1 => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hp0, hp1⟩ => ?_
      prog_enter; prog_steps_block
      have hgt_f : ¬ (s.uc.epoch < msg.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hrecv_unfold : States.recv K (.ct1Received s) msg =
          (do let s' ← CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic
                (s.recv_ct2_chunk msg.epoch c)
              .ok { key := none, state := .ekSentCt1Received s' }) := by
        unfold States.recv
        dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.epoch]
        simp [hgt_f, hlt_f, hpay]
      rw [hrecv_unfold] at hnp ⊢
      cases hres : s.recv_ct2_chunk msg.epoch c with
      | error err =>
        simp [hres, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
          CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
          CryptoVerification.LibsignalSpqrV1.StatesError.isPanic, Bind.bind, Except.bind] at hnp
      | ok res =>
        simp only [CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Bind.bind, Except.bind]
        v5_open_log_filter pl, dqLog, logVal, hlog_le
        prog_enter; prog_steps_block
        prog_branch_true by exact logFilterOff_ule2 hlog_le
        prog_alloca_split (ab 0 + 464#64) into [464, 504, 376, 504, 392]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        prog_alloca_split (ab 0 + 1808#64) into
          [8, 8, 8, 8, 16, 8, 16, 8, 16, 8, 16, 8,
           16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
           8, 8, 8, 8, 16, 8]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        prog_enter; prog_steps_block
        simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w128,
          ptsTo_leBytes64_eq_u64]
        have hlo := ptsTo_join_cells448_lo (ab 0 + 1808#64) bs496 (by omega)
        have hhi := ptsTo_join_cells448_hi (ab 0 + 1808#64) bs496 (by omega)
        have h48 := ptsTo_join_cells48_tail (ab 0 + 1808#64) bs496 (by omega)
        have hjn1 := ptsTo_join_take_drop (ab 0 + 1808#64) bs496 (n := 192) (m := 256) (by omega)
        have hjn2 := ptsTo_join_take_drop (ab 0 + 1808#64) bs496 (n := 448) (m := 48) (by omega)
        rw [List.take_of_length_le (by omega : bs496.length ≤ 448 + 48)] at hjn2
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hlo hhi h48 hjn1 hjn2
        sep_rw [hlo, hhi, hjn1, h48, hjn2]
        have hpack_1808 := hrec_ct1 (ab 0 + 1808#64) (hab_ab_bnd hab 1808 504 (by omega))
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_1808
        sep_rw [hpack_1808]
        apply wpOps_call_v5_void_args (nArgs := 4)
          (abi := ct1RecvRecvCt2ChunkSpec F m.Heap m.Block
            (ab 0 + 928#64) (ab 0 + 1808#64) (msgPtr + 10#64) dqMsg s msg.epoch c res
            physAvail slotsAvail contracts.ct1RecvPN contracts.ct1RecvSlN
            contracts.ct1RecvSN)
          (xs := [ab 0 + 928#64, ab 0 + 1808#64, msg.epoch, msgPtr + 10#64])
          (Q := ptsToUninit (ab 0 + 928#64) 0x1f8 ∗
            ChunkedCt1ReceivedOwn m.Block (ab 0 + 1808#64) .full s ∗
            ChunkOwn (msgPtr + 10#64) dqMsg c ∗ m.Heap physAvail slotsAvail)
        · exact ⟨ab 0 + 928#64, ab 0 + 1808#64, msgPtr + 10#64, dqMsg, s, msg.epoch, c, res,
            physAvail, slotsAvail, rfl⟩
        · rfl
        · rfl
        · dsimp only [ct1RecvRecvCt2ChunkSpec,
            LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.regsOfGprList,
            List.getD_cons_zero, List.getD_cons_succ]
          simp only [statesRecvPhysNeed, statesRecvSlotsNeed] at hphys hslots
          exact pure_sepConj_intro_left
            ⟨rfl, rfl, rfl, rfl, hres,
              hab_ab_al8 hab 928 (by decide) (by omega), hab_ab_bnd hab 928 0x1f8 (by omega),
              hab_ab_al8 hab 1808 (by decide) (by omega), hab_ab_bnd hab 1808 0x1f8 (by omega),
              add_ofNat_bound (ptr := msgPtr) (n1 := 10) (n2 := 34) (by omega),
              hphys, hslots⟩ Entails.rfl
        · sep_frame; exact Entails.rfl
        · dsimp only [ct1RecvRecvCt2ChunkSpec]
          rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun physAfter => ?_
          rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun slotsAfter => ?_
          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpa, hsa, _⟩ => ?_
          have hopen504 := relocatable_chunkedEkSentCt1Own m.Block res (ab 0 + 928#64)
            (hab_ab_bnd hab 928 504 (by omega))
          dsimp only at hopen504
          sep_rw [hopen504]
          rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs504 => ?_
          rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H504 => ?_
          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs504_len, h504_rec⟩ => ?_
          have h504_sp := ptsTo_take_drop_eq (ab 0 + 928#64) .full bs504 496 (by omega) (by omega)
          have h504_lo := ptsTo_join_cells448_lo (ab 0 + 928#64) bs504 (by omega)
          have h504_hi := ptsTo_join_cells448_hi (ab 0 + 928#64) bs504 (by omega)
          have h504_48 := ptsTo_join_cells48_tail (ab 0 + 928#64) bs504 (by omega)
          have h504_jn1 := ptsTo_join_take_drop (ab 0 + 928#64) bs504 (n := 192) (m := 256) (by omega)
          have h504_jn2 := ptsTo_join_take_drop (ab 0 + 928#64) bs504 (n := 448) (m := 48) (by omega)
          have h504_496 := ptsTo_take8_drop_eq_u64 (ab 0 + 928#64) bs504 496 (by omega)
          have h504_dp : bs504.drop 496 = (bs504.drop 496).take 8 := by
            rw [List.take_of_length_le (by simp [hbs504_len])]
          rw [h504_dp] at h504_sp
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at h504_sp h504_lo h504_hi h504_48 h504_jn1 h504_jn2 h504_496
          sep_rw [h504_sp, ← h504_496, ← h504_jn2, ← h504_jn1, ← h504_lo, ← h504_hi, ← h504_48]
          prog_alloca_split (ab 0 + 464#64) into [16, 32, 8, 8, 376, 8, 16]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          prog_steps_block
          prog_enter; prog_steps_block
          simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w128,
            ptsTo_leBytes64_eq_u64]
          sep_rw [h504_lo, h504_hi, h504_jn1, h504_48, h504_jn2, h504_496, ← h504_sp]
          prog_materialize (ab 0 + 464#64); intro b432 hb432
          prog_materialize (ab 0 + 480#64); intro b448 hb448
          prog_materialize (ab 0 + 512#64); intro b480 hb480
          prog_materialize (ab 0 + 528#64); intro b496 hb496
          sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 512#64) b480 hb480]
          sep_rw [logFilterOff_repack pl dqLog logVal hlog_le]
          sep_rw [messageOwn_close_chunk msgPtr dqMsg msg 6#8 c p0 p1 hmsg_bnd hp0 hp1
            (.inr (.inr (.inr (.inr ⟨hpay, rfl⟩))))]
          sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id + 6#64) [0xc0#8, 0x00#8]]
          refine Entails.trans (by sep_perm : _ ⊢ ptsTo outPtr .full _ ∗ _)
            (Entails.trans (sepConj_mono_left _ (ptsTo_bupd_uninit_len (addr := outPtr) houtBs))
              (Entails.trans (AtomSep.bupd_frame_r _ _)
                (Entails.trans (AtomSep.bupd_mono ?_)
                  (bupd_elim_blk174 deps contracts ab _ _ _))))
          have habHi_504 :
              (ptsTo (ab 0 + 928#64) .full bs504 ∗ ptsToUninit (ab 0 + 1432#64) 376 ∗
                ptsToUninit (ab 0 + 1808#64) 504 ∗ ptsToUninit (ab 0 + 2312#64) 392 ∗
                ptsTo (ab 0 + 2704#64) .full (leBytes128 (word128OfBytesLE bs496 480)) ∗
                ptsToUninit (ab 0 + 2720#64) 1376) ⊢ |==> ptsToUninit (ab 0 + 928#64) 3168 := by
            reclaim_from (ab 0), 928#64
          refine Entails.trans ?_
            (epilogue_174_finish_ok deps contracts ab hab outPtr selfPtr
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (word64OfBytesLE bs504 456) (word64OfBytesLE bs504 72)
              (word64OfBytesLE bs504 448) (word64OfBytesLE bs504 8) (word64OfBytesLE b480 0)
              b432 b448 b496 (leBytes128 (word128OfBytesLE bs504 480)) _ _ _
              (.ct1Received s) (.ok { key := none, state := .ekSentCt1Received res })
              H504 (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
              physAvail slotsAvail physAfter slotsAfter hout_bnd hb432 hb448 hb496 (by simp)
              (by simp only [statesRecvPhysNeed]; omega)
              (by simp only [statesRecvSlotsNeed]; omega)
              habLo_reclaim habHi_504 hself_reclaim ?_)
          · sep_cancel
          · have hpref := epilogueStateBytes_take512_off 6#64 (word64OfBytesLE b480 0)
              bs504 b448 b496 0 (by omega)
            rw [List.drop_zero, List.take_of_length_le (by omega : bs504.length ≤ 504)] at hpref
            refine pack_epilogue_result_none m.Block outPtr 6#64 504 (.ekSentCt1Received res) _
              bs504 b432 H504 (word64OfBytesLE bs504 472) hout_bnd
              (epilogueStateBytes_length hb448 hb496 (by simp)) (by omega) hbs504_len hb432
              (by simpa only [epilogueSliceBytes, Nat.zero_add] using hpref)
              fun tail htail => ?_
            dsimp only [StatesOwn]
            refine Entails.trans ?_ (sepExists_intro _ tail)
            refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
            have h512 : BitVec.ofNat 64 (8 + 504) = 0x200#64 := by decide
            rw [h512]
            sep_rw [h504_rec (outPtr + 8#64)
              (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 504) (by omega))]
            sep_cancel
    · have hne_ct2 : ∀ c, msg.payload ≠ .ct2 c := fun c h => hct2 ⟨c, h⟩
      sep_rw [messageOwn_of_split msgPtr dqMsg msg hmsg_bnd]
      sep_rw [messageOwn_open_tag_ne msgPtr dqMsg msg (· ≠ 6#8)
        (by cases h : msg.payload <;> simp_all)]
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun tag => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Rmsg => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨htag6, hclose_msg⟩ => ?_
      prog_enter; prog_steps_block
      have hne6_bv : (BitVec.zeroExtend 32 tag != 6#32) = true := by
        simp only [bne_iff_ne]
        intro h; apply htag6
        have h1 := congrArg BitVec.toNat h
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
        exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
      prog_branch_true by exact hne6_bv
      sep_rw [hclose_msg]
      have hrecv_same : States.recv K (.ct1Received s) msg =
          .ok { key := none, state := .ct1Received s } := by
        have hgt_f : ¬ (s.uc.epoch < msg.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
        have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
        cases hpay : msg.payload with
        | ct2 c => exact absurd hpay (hne_ct2 c)
        | none | hdr _ | ek _ | ekCt1Ack _ | ct1Ack _ | ct1 _ =>
          simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.epoch,
            hgt_f, hlt_f, hpay]
      finish_sendEk1_unchanged pl m deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
        (.ct1Received s) s.uc.epoch 5#64 6#64 [0xc0#8, 0x00#8] msg H496 physAvail slotsAvail
        bs496 hout_bnd hbs496_len hselfBs houtBs habLo_reclaim habHi_unchanged hself_reclaim
        hbuild_ct1 hrecv_same
  · by_cases hlt : msg.epoch < s.uc.epoch
    · have hlt_n : msg.epoch.toNat < s.uc.epoch.toNat := by simpa [BitVec.lt_def] using hlt
      prog_branch_false by
        have h1 : BitVec.ule s.uc.epoch msg.epoch = false := by simp [BitVec.ule]; omega
        simp [h1]
      sep_rw [messageOwn_of_split msgPtr dqMsg msg hmsg_bnd]
      prog_enter; prog_steps_block
      prog_branch_false by
        have h1 : BitVec.ule s.uc.epoch msg.epoch = false := by simp [BitVec.ule]; omega
        simp [h1]
      prog_enter
      dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList,
        ProofLib.V4.envGet, List.map]
      have hrecv_same : States.recv K (.ct1Received s) msg =
          .ok { key := none, state := .ct1Received s } := by
        have hgt_f : ¬ (s.uc.epoch < msg.epoch) := by simp only [BitVec.lt_def] at hlt ⊢; omega
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.epoch,
          hgt_f, hlt]
      finish_sendEk1_unchanged pl m deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
        (.ct1Received s) s.uc.epoch 5#64 6#64 [0xc0#8, 0x00#8] msg H496 physAvail slotsAvail
        bs496 hout_bnd hbs496_len hselfBs houtBs habLo_reclaim habHi_unchanged hself_reclaim
        hbuild_ct1 hrecv_same
    · have hgt : s.uc.epoch < msg.epoch := by
        simp only [BitVec.lt_def] at hlt ⊢
        have hne : msg.epoch.toNat ≠ s.uc.epoch.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        omega
      have hgt_n : s.uc.epoch.toNat < msg.epoch.toNat := by simpa [BitVec.lt_def] using hgt
      prog_branch_false by
        have h1 : BitVec.ule s.uc.epoch msg.epoch = true := by simp [BitVec.ule]; omega
        have h2 : BitVec.ule msg.epoch s.uc.epoch = false := by simp [BitVec.ule]; omega
        simp [h1, h2]
      sep_rw [messageOwn_of_split msgPtr dqMsg msg hmsg_bnd]
      prog_enter; prog_steps_block
      prog_branch_true by
        have h1 : BitVec.ule s.uc.epoch msg.epoch = true := by simp [BitVec.ule]; omega
        have h2 : BitVec.ule msg.epoch s.uc.epoch = false := by simp [BitVec.ule]; omega
        simp [h1, h2]
      sep_rw [← hself_join]
      have hpack_self := hrec_ct1 (selfPtr + 8#64)
        (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 504) (by omega))
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_self
      sep_rw [hpack_self]
      have hrecv_err : States.recv K (.ct1Received s) msg =
          .error (.err (.epochOutOfRange msg.epoch)) := by
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.epoch, hgt]
      finish_sendEk1_err43 F pl m deps ab outPtr selfPtr msgPtr dqMsg dqLog logVal
        s msg physAvail slotsAvail 5#64 6#64 [0xc0#8, 0x00#8] tail416
        hout_bnd hself_bnd htail416 outBs houtBs hrecv_err

end LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSendEk1
