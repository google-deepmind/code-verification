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
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `States::recv` ProofLib V5 SendCt Arms (`StatesRecvVDecArmsSendCt`)

ProofLib V5 proofs of:
- Arm 5 (`NoHeaderReceived`, tag `7`),
- Arm 9 (`Ct1Acknowledged`, tag `11`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSendCt
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU8 ptsToU64 ptsToUninit
  bupd_intro ptsTo_append
  sepConj_mono_left sepConj_mono_right sepConj_assoc
  sepExists_elim sepExists_intro pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (AllocaId Val)
open ProofLib.Arm64.V4 (arm64V4Arch)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error MlKem States Message spqrPolyApi spqrAuthApi
)
open GeneratedLean.VDec.SpqrV5StatesRecvDecomp (
  spqrStatesRecv_ccTable spqrStatesRecv_hints spqrStatesRecv_l1 spqrStatesRecv_atom_ok
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord MessageOwn ChunkOwn PolyDecoderOwn SortedSetSliceOwn
  AuthenticatorOwn SpqrByteVecOwn SpqrErrorOwn extMaxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesOwn UnchunkedNoHeaderReceivedOwn UnchunkedHeaderReceivedOwn
  UnchunkedCt1SentOwn ChunkedCt2SampledOwn
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx StatesWf LogFilterOff statesRecvJtAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SpqrChunkedRecvContracts NoHdrRecvHdrResOwn noHdrRecvHdrChunkSpec
  Ct1AckRecvEkResOwn ct1AckRecvEkChunkSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom StatesRecvResultOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase (
  StatesRecvAbOk statesRecvEnvCtx statesRecvPatchFn regsOfGprList
  epilogueStateBytes_length hab_ab_bnd hab_ab_al8
  MessagePayloadOwn messageOwn_eq_split messageOwn_of_split messageOwn_close_chunk
  statesRecvResultOwn_err_epochOutOfRange
  spqrByteVecOwn_unpack byteVecTail_zero byteVecTail_reclaim
  ptsTo_bytes8_eq_u64 ptsTo_discarded_elim
  relocatable_chunkedCt2SampledOwn
  statesRecvL2 epilogue_174_elimUninit epilogue_174_elimBupd epilogue_174_finish_ok
  blk108_err_ok bupd_elim_left reclaim_3_u64 reclaim_4_u64 reclaim_uninit_pair
  reclaim_self_tag_bs_tail ptsTo_full_eq_halves ptsToCells ptsTo_eq_ptsToCells
  ptsTo_split_cells_full bv64_beq_zero_false_of_ne
  wpOps_call_freeBlockNoRefund wpOps_call_memcpy wpOps_call_dropGlue
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3 (
  rustOrd64_v5_eval adrp_add_eq join_b528_560
  word64OfBytesLE_readSlice
  statesRecvTailPost statesRecvIrPost StatesRecvReaches
  wpOps_call_v5_void_args
  pack_epilogue_result_none
  logFilterOff_ule2 logFilterOff_ult3 logFilterOff_repack
  open_spqrErrorOwn open_noHeaderReceivedOwn open_headerReceivedOwn open_ct1AcknowledgedOwn
  messageOwn_open_tag_ne
  epilogueSliceBytes epilogueStateBytes_take464_off epilogueStateBytes_take488_off
  epilogueStateBytes_take536_off
  ptsTo_leBytes64_eq_u64 ptsTo_bupd_uninit_len ptsToU64_bupd_uninit
  val_decodeLE_w64_slice val_decodeLE_w128_slice
  reclaim_ab_probe_432
)

/-! ## 1. Local V5 Function & Shared Epilogue (`blk 174`) -/

attribute [local instance] epilogue_174_elimUninit epilogue_174_elimBupd

private theorem sepConj_pure_pull (A B : SepProp) (φ : Prop) :
    (A ∗ (⌜φ⌝ ∗ B)) = (⌜φ⌝ ∗ (A ∗ B)) :=
  AtomSep.sepConj_left_comm A ⌜φ⌝ B

private theorem sepConj_pure_pull_end (A : SepProp) (φ : Prop) :
    (A ∗ ⌜φ⌝) = (⌜φ⌝ ∗ A) :=
  AtomSep.sepConj_comm A ⌜φ⌝

private theorem bv64_add_split (a : BitVec 64) {k1 k2 k3 : BitVec 64} (h : k1 + k2 = k3) :
    a + k3 = (a + k1) + k2 := by
  rw [← h, BitVec.add_assoc]

private theorem ule_true_of_le {a b : BitVec 64} (h : a.toNat ≤ b.toNat) : a.ule b = true := by
  simp [BitVec.ule, h]

private theorem ule_false_of_gt {a b : BitVec 64} (h : b.toNat < a.toNat) : a.ule b = false := by
  simp [BitVec.ule]; omega

local macro "prep_epilogue464 " ab:term "," b432:ident "," hb432:ident ","
    b448:ident "," hb448:ident "," b480:ident "," hb480:ident ","
    b496:ident "," hb496:ident "," b880:ident "," hb880:ident : tactic =>
  `(tactic| (
    prog_alloca_split ($ab 0 + 464#64) into [16, 32, 8, 8, 376, 8, 16]
    conv_lhs => simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_materialize ($ab 0 + 464#64)
    intro $b432 $hb432
    prog_materialize ($ab 0 + 480#64)
    intro $b448 $hb448
    prog_materialize ($ab 0 + 512#64)
    intro $b480 $hb480
    prog_materialize ($ab 0 + 528#64)
    intro $b496 $hb496
    prog_materialize ($ab 0 + 912#64)
    intro $b880 $hb880
    sep_rw [ptsTo_bytes8_eq_u64 ($ab 0 + 512#64) $b480 $hb480]))

private abbrev cells456Widths : List Nat :=
  [8, 8, 8, 8, 16, 8, 16, 8, 16, 8, 16, 8,
   16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8]

private abbrev cells480Widths : List Nat :=
  [8, 8, 8, 8, 16, 8, 16, 8, 16, 8, 16, 8,
   16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
   8, 8, 8, 8]

private abbrev cells528Widths : List Nat :=
  [8, 8, 8, 8, 16, 8, 16, 8, 16, 8, 16, 8,
   16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
   8, 8, 8, 8, 16, 8, 16, 8]

local macro "drop_byteVec_ite " m:term "," cap:ident "," ptr:ident "," bs:term ","
    hle:ident "," hcap:ident "," hnn:ident "," pa:term "," sa:term "," cont:term : tactic =>
  `(tactic| (
    by_cases hc0 : $cap = 0
    · subst hc0
      conv_rhs => arg 1; simp [ProofLib.V4.Val.asInt]
      rw [ite_true]
      sep_rw [byteVecTail_zero (block := ($m).Block) (bufPtr := $ptr) (bs := $bs) $hle]
      exact Entails.trans (by sep_perm) ($cont)
    · have hc_ne := bv64_beq_zero_false_of_ne $hcap hc0
      conv_rhs => arg 1; simp [ProofLib.V4.Val.asInt, hc_ne]
      rw [ite_false]
      prog_enter
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo $ptr .full $bs ∗
            LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.ByteVecTail ($m).Block $cap $ptr ($bs).length) ∗ _)
        (bupd_elim_left (byteVecTail_reclaim $m hc0 $hle $hcap) ?_)
      prog_steps_block
      apply wpOps_call_freeBlockNoRefund $ptr $cap $pa $sa $hnn
      · rfl
      · sep_frame; exact Entails.rfl
      · dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm,
          ProofLib.V4.envGetList, ProofLib.V4.envGet]
        exact Entails.trans (by sep_perm) ($cont)))

/-! ## 2. Shared Epilogue Result Packers -/

private theorem pack_nhr_result {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr p1 p34 p35 w400 w480 : BitVec 64)
    (s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (bs bs456' b432 b448 b496 b880 : List (BitVec 8)) (H : SepProp) (off0 : Nat)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hbs_len : off0 + 456 ≤ bs.length) (hbs456' : bs456'.length = 456)
    (hb432 : b432.length = 16) (hb448 : b448.length = 32)
    (hb496 : b496.length = 376) (hb880 : b880.length = 16)
    (hslice : List.take 456 (List.drop off0 bs) = bs456')
    (hrec : ∀ dst : BitVec 64, dst.toNat + 456 ≤ 2 ^ 64 →
      (ptsTo dst .full bs456' ∗ H ⊢
        UnchunkedNoHeaderReceivedOwn block dst .full s'.uc ∗
        PolyDecoderOwn block (dst + 0x38#64) .full s'.receiving_hdr)) :
    (ptsTo outPtr .full
      (epilogueSliceBytes p1 7#64 p34 p35 w400
        (word64OfBytesLE bs (off0 + 448)) w480 bs b448 b496 b880 off0) ∗
      ptsTo (outPtr + 0x3a0#64) .full
        (leBytes64 18446744073709551615#64 ++ (leBytes64 p35 ++ b432)) ∗ H) ⊢
      StatesRecvResultOwn (F := F) block outPtr .full
        (.ok { key := none, state := .noHeaderReceived s' }) := by
  have hpref := epilogueStateBytes_take464_off 7#64 p1 p34 p35 w400 w480 bs b448 b496 b880 off0
    hbs_len
  rw [hslice] at hpref
  refine pack_epilogue_result_none block outPtr 7#64 456 (.noHeaderReceived s') _ bs456'
    b432 H p35 hout_bnd (epilogueStateBytes_length hb448 hb496 hb880)
    (by omega) hbs456' hb432 hpref fun tail htail => ?_
  dsimp only [StatesOwn]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
  have h464 : BitVec.ofNat 64 (8 + 456) = 0x1d0#64 := by decide
  rw [h464]
  have hr := hrec (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 456) (by omega))
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hr
  sep_rw [hr]; sep_cancel

private theorem pack_ct1Ack_result {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr w480 : BitVec 64)
    (s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F))
    (bs bs528' b432 b448 rem352 : List (BitVec 8)) (H : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hbs_len : 528 ≤ bs.length) (hbs528' : bs528'.length = 528)
    (hb432 : b432.length = 16) (hb448 : b448.length = 32) (hrem352 : rem352.length = 352)
    (hslice : List.take 528 bs = bs528')
    (hrec : ∀ dst : BitVec 64, dst.toNat + 528 ≤ 2 ^ 64 →
      (ptsTo dst .full bs528' ∗ H ⊢
        UnchunkedCt1SentOwn block dst .full s'.uc ∗
        PolyDecoderOwn block (dst + 0x80#64) .full s'.receiving_ek)) :
    (ptsTo outPtr .full
      (epilogueSliceBytes (word64OfBytesLE bs 496) 11#64
        (word64OfBytesLE bs 464) (word64OfBytesLE bs 472)
        (word64OfBytesLE bs 456) (word64OfBytesLE bs 448) w480 bs b448
        (leBytes128 (word128OfBytesLE bs 504) ++ (leBytes64 (word64OfBytesLE bs 520) ++ rem352))
        (leBytes128 (word128OfBytesLE bs 480)) 0) ∗
      ptsTo (outPtr + 0x3a0#64) .full
        (leBytes64 18446744073709551615#64 ++
          (leBytes64 (word64OfBytesLE bs 472) ++ b432)) ∗ H) ⊢
      StatesRecvResultOwn (F := F) block outPtr .full
        (.ok { key := none, state := .ct1Acknowledged s' }) := by
  have hb496 : (leBytes128 (word128OfBytesLE bs 504) ++
      (leBytes64 (word64OfBytesLE bs 520) ++ rem352)).length = 376 := by simp [hrem352]
  have hpref := epilogueStateBytes_take536_off 11#64 w480 bs b448 rem352 0 (by omega)
  simp only [Nat.zero_add, List.drop_zero, hslice] at hpref
  refine pack_epilogue_result_none block outPtr 11#64 528 (.ct1Acknowledged s') _ bs528'
    b432 H (word64OfBytesLE bs 472) hout_bnd (epilogueStateBytes_length hb448 hb496 (by simp))
    (by omega) hbs528' hb432 (by simpa only [Nat.zero_add] using hpref)
    fun tail htail => ?_
  dsimp only [StatesOwn]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
  have h536 : BitVec.ofNat 64 (8 + 528) = 0x218#64 := by decide
  rw [h536]
  have hr := hrec (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 528) (by omega))
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hr
  sep_rw [hr]; sep_cancel

private theorem join_niche_456_tail (base : BitVec 64) (bs456 tail : List (BitVec 8))
    (hbs : bs456.length = 456) (hbnd : 8 + (456 + tail.length) ≤ 2 ^ 64) :
    (ptsToU64 base .full vecNoneNicheWord ∗ ptsTo (base + 8#64) .full bs456 ∗
      ptsTo (base + 0x1d0#64) .full tail) ⊢
    ptsTo base .full (leBytes64 vecNoneNicheWord ++ (bs456 ++ tail)) := by
  rw [ptsTo_append (by simp [hbs]; omega), ptsTo_append (by simp [hbs]; omega)]
  have h8 : BitVec.ofNat 64 (leBytes64 vecNoneNicheWord).length = 8#64 := by decide
  have h456 : BitVec.ofNat 64 bs456.length = 456#64 := by rw [hbs]
  rw [h8, h456]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  change _ ⊢ ptsToU64 base .full vecNoneNicheWord ∗ _; sep_perm

private theorem word64_niche_prefix (rest : List (BitVec 8)) :
    word64OfBytesLE (leBytes64 vecNoneNicheWord ++ rest) 0 = vecNoneNicheWord := by
  rw [← word64OfBytesLE_readSlice _ 0]
  have htk : AtomSep.Pure.readSlice (leBytes64 vecNoneNicheWord ++ rest) 0 8 =
      leBytes64 vecNoneNicheWord := by
    dsimp only [AtomSep.Pure.readSlice]; exact List.take_left' (by simp)
  rw [htk]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _

private theorem take456_drop8_niche (bs456 tail : List (BitVec 8)) (hbs : bs456.length = 456) :
    List.take 456 (List.drop 8 (leBytes64 vecNoneNicheWord ++ (bs456 ++ tail))) = bs456 := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by simp), List.nil_append,
      show 8 - (leBytes64 vecNoneNicheWord).length = 0 by simp, List.drop_zero]
  exact List.take_left' (by omega)

/-! ## 3. Arm 5 (`NoHeaderReceived`, tag `7`) -/

section
variable {F : ShaCompress} {K : MlKem}
  {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {m : MallocngIface onExit pl}

private theorem reclaim_abHi_noHdr (ab : AllocaId → BitVec 64) (bs456 : List (BitVec 8))
    (hbs : bs456.length = 456) :
    (ptsToUninit (ab 0 + 928#64) 1776 ∗ ptsTo (ab 0 + 2704#64) .full bs456 ∗
      ptsToUninit (ab 0 + 3160#64) 936) ⊢ |==> ptsToUninit (ab 0 + 928#64) 3168 := by
  have h1 : ab 0 + 2704#64 = (ab 0 + 928#64) + 1776#64 := by rw [BitVec.add_assoc]; congr 1
  have h2 : ab 0 + 3160#64 = (ab 0 + 928#64) + 2232#64 := by rw [BitVec.add_assoc]; congr 1
  rw [h1, h2]; prog_alloca_reclaim

private theorem noHdr_blk46_err
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : StatesRecvAbOk ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (bs456 : List (BitVec 8)) (H456 selfFrame : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (h456_rec : ∀ dst : BitVec 64, dst.toNat + 456 ≤ 2 ^ 64 →
      (ptsTo dst .full bs456 ∗ H456 ⊢
        UnchunkedNoHeaderReceivedOwn m.Block dst .full s.uc ∗
        PolyDecoderOwn m.Block (dst + 0x38#64) .full s.receiving_hdr))
    (hself_rec : selfFrame ⊢ |==> ptsToUninit selfPtr 928)
    (hr : States.recv K (.noHeaderReceived s) msg = .error (.err (.epochOutOfRange msg.epoch))) :
    StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
      (.noHeaderReceived s) (States.recv K (.noHeaderReceived s) msg)
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail 46
      [.int .w64 outPtr, .int .w64 msg.epoch]
      (ptsToUninit outPtr 960 ∗ selfFrame ∗ H456 ∗ MessageOwn msgPtr dqMsg msg ∗
       m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
       ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 2696 ∗
       ptsTo (ab 0 + 2704#64) .full bs456 ∗ ptsToUninit (ab 0 + 3160#64) 936) := by
  rw [hr]
  dsimp only [StatesRecvReaches]
  sep_rw [h456_rec (ab 0 + 2704#64) (hab_ab_bnd hab 2704 456 (by omega))]
  dsimp only [UnchunkedNoHeaderReceivedOwn, AuthenticatorOwn]
  conv_lhs => simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ => ?_
  sep_rw [show PolyDecoderOwn m.Block (ab 0 + 2704#64 + 0x38#64) .full s.receiving_hdr =
      (∃ₛ pad : List (BitVec 8),
        ⌜(ab 0 + 2704#64 + 0x38#64).toNat + 0x190 ≤ 2 ^ 64 ∧
          s.receiving_hdr.pts.length = 16 ∧ s.receiving_hdr.ptsNeeded < 2 ^ 64 ∧ pad.length = 7⌝ ∗
        SortedSetSliceOwn m.Block (ab 0 + 2704#64 + 0x38#64) .full s.receiving_hdr.pts ∗
        ptsToU64 (ab 0 + 2704#64 + 0x38#64 + 0x180#64) .full (BitVec.ofNat 64 s.receiving_hdr.ptsNeeded) ∗
        ptsToU8 (ab 0 + 2704#64 + 0x38#64 + 0x188#64) .full (if s.receiving_hdr.isComplete then 1#8 else 0#8) ∗
        ptsTo (ab 0 + 2704#64 + 0x38#64 + 0x189#64) .full pad) from rfl]
  conv_lhs => simp only [AtomSep.sepExists_sepConj_left, sepConj_assoc]
  refine sepExists_elim fun decPad => pure_sepConj_elim_left fun ⟨_, hdec_pts16, _, hdec_pad7⟩ => ?_
  sep_rw [spqrByteVecOwn_unpack m.Block (ab 0 + 2704#64) s.uc.auth.rootKey]
  conv_lhs => simp only [AtomSep.sepExists_sepConj_left, sepConj_assoc,
    BitVec.add_assoc, BitVec.reduceAdd]
  refine sepExists_elim fun rkCap => sepExists_elim fun rkPtr =>
    pure_sepConj_elim_left fun ⟨_, hrk_le, hrk_cap, hrk_nn, _⟩ => ?_
  prog_alloca_split outPtr into [8, 1, 7, 8, 8, 928]
  prog_enter
  prog_materialize (outPtr + 9#64); intro pad7 hpad7
  prog_materialize (outPtr + 24#64); intro pad8 hpad8
  prog_materialize (outPtr + 32#64); intro tail928 htail928
  prog_steps_block
  conv_lhs => simp only [ProofLib.V4.Tactics.val_encodeLE_w64,
    ProofLib.V4.Tactics.val_encodeLE_w8, ptsTo_leBytes64_eq_u64]
  let resErr : CryptoVerification.LibsignalSpqrV1.StatesResult
      (CryptoVerification.LibsignalSpqrV1.V1Recv spqrPolyApi (spqrAuthApi F)) :=
    .error (.err (.epochOutOfRange msg.epoch))
  let errFrame : SepProp :=
    ptsToU64 outPtr .full 18446744073709551615#64 ∗ ptsTo (outPtr + 8#64) .full [4#8] ∗
    ptsTo (outPtr + 9#64) .full pad7 ∗ ptsToU64 (outPtr + 16#64) .full msg.epoch ∗
    ptsTo (outPtr + 24#64) .full pad8 ∗ ptsTo (outPtr + 32#64) .full tail928 ∗
    selfFrame ∗ MessageOwn msgPtr dqMsg msg ∗
    SortedSetSliceOwn m.Block (ab 0 + 2760#64) .full s.receiving_hdr.pts ∗
    ptsToU64 (ab 0 + 3144#64) .full (BitVec.ofNat 64 s.receiving_hdr.ptsNeeded) ∗
    ptsToU8 (ab 0 + 3152#64) .full (if s.receiving_hdr.isComplete then 1#8 else 0#8) ∗
    ptsTo (ab 0 + 3153#64) .full decPad ∗ ptsToUninit (ab 0 + 3160#64) 936 ∗
    LogFilterOff pl dqLog logVal ∗ ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 2696
  have hblk50 : ∀ (abMid : SepProp), (abMid ⊢ |==> ptsToUninit (ab 0 + 2704#64) 56) →
      StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
        (.noHeaderReceived s) resErr (MessageOwn msgPtr dqMsg msg)
        (LogFilterOff pl dqLog logVal) physAvail slotsAvail 50 []
        (errFrame ∗ abMid ∗ m.Heap physAvail slotsAvail) := by
    intro abMid habMid
    dsimp only [StatesRecvReaches, errFrame]
    prog_enter; prog_steps_block
    apply wpOps_call_dropGlue (Own := SortedSetSliceOwn m.Block (ab 0 + 2760#64) .full s.receiving_hdr.pts)
      (ab 0 + 2760#64) 0x180 physAvail slotsAvail deps.dropSortedSet16SN
    · exact ⟨ab 0 + 2760#64, s.receiving_hdr.pts, physAvail, slotsAvail, hdec_pts16, rfl⟩
    · exact hab_ab_bnd hab 2760 0x180 (by omega)
    · rfl
    · sep_frame; exact Entails.rfl
    · intro physAfter hpa
      prog_steps
      dsimp only [statesRecvIrPost, resErr]
      refine Entails.trans (by sep_perm : _ ⊢ abMid ∗ _) (bupd_elim_left habMid ?_)
      refine Entails.trans (by sep_perm : _ ⊢ selfFrame ∗ _) (bupd_elim_left hself_rec ?_)
      prog_alloca_reclaim
      refine Entails.trans ?_ (sepExists_intro _ physAfter)
      refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
      refine pure_sepConj_intro_left ⟨Nat.le_trans (Nat.sub_le _ _) hpa, Nat.sub_le _ _⟩ ?_
      have herr := statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
        pad7 pad8 tail928 hout_bnd hpad7 hpad8 htail928
      change _ ⊢ StatesRecvResultOwn (F := F) m.Block outPtr .full _ ∗ _
      sep_rw [show ptsTo (outPtr + 8#64) .full [4#8] = ptsToU8 (outPtr + 8#64) .full 4#8 from rfl]
      sep_rw [herr]; sep_cancel
  have hblk48 : ∀ (abRk : SepProp), (abRk ⊢ |==> ptsToUninit (ab 0 + 2704#64) 24) →
      StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
        (.noHeaderReceived s) resErr (MessageOwn msgPtr dqMsg msg)
        (LogFilterOff pl dqLog logVal) physAvail slotsAvail 48 []
        (errFrame ∗ abRk ∗ SpqrByteVecOwn m.Block (ab 0 + 2728#64) .full s.uc.auth.macKey ∗
         ptsToU64 (ab 0 + 2752#64) .full s.uc.epoch ∗ m.Heap physAvail slotsAvail) := by
    intro abRk habRk
    dsimp only [StatesRecvReaches]
    sep_rw [spqrByteVecOwn_unpack m.Block (ab 0 + 2728#64) s.uc.auth.macKey]
    conv_lhs => simp only [AtomSep.sepExists_sepConj_left, sepConj_assoc,
      BitVec.add_assoc, BitVec.reduceAdd]
    refine sepExists_elim fun mkCap => sepExists_elim fun mkPtr =>
      pure_sepConj_elim_left fun ⟨_, hmk_le, hmk_cap, hmk_nn, _⟩ => ?_
    prog_enter; prog_steps_block
    have habMid : (abRk ∗ ptsToU64 (ab 0 + 2728#64) .full (BitVec.ofNat 64 mkCap) ∗
        ptsToU64 (ab 0 + 2736#64) .full mkPtr ∗
        ptsToU64 (ab 0 + 2744#64) .full (BitVec.ofNat 64 s.uc.auth.macKey.length) ∗
        ptsToU64 (ab 0 + 2752#64) .full s.uc.epoch) ⊢ |==> ptsToUninit (ab 0 + 2704#64) 56 := by
      have hm := reclaim_4_u64 (ab 0 + 2728#64) (BitVec.ofNat 64 mkCap) mkPtr
        (BitVec.ofNat 64 s.uc.auth.macKey.length) s.uc.epoch
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
      exact reclaim_uninit_pair (ab 0 + 2704#64) (n1 := 24) (n2 := 32) habRk
        (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hm) (by omega)
    drop_byteVec_ite m, mkCap, mkPtr, s.uc.auth.macKey, hmk_le, hmk_cap, hmk_nn,
      physAvail, slotsAvail, hblk50 _ habMid
  have habRk : (ptsToU64 (ab 0 + 2704#64) .full (BitVec.ofNat 64 rkCap) ∗
      ptsToU64 (ab 0 + 2712#64) .full rkPtr ∗
      ptsToU64 (ab 0 + 2720#64) .full (BitVec.ofNat 64 s.uc.auth.rootKey.length)) ⊢
      |==> ptsToUninit (ab 0 + 2704#64) 24 := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      reclaim_3_u64 (ab 0 + 2704#64) (BitVec.ofNat 64 rkCap) rkPtr
        (BitVec.ofNat 64 s.uc.auth.rootKey.length)
  dsimp only [errFrame] at hblk48
  drop_byteVec_ite m, rkCap, rkPtr, s.uc.auth.rootKey, hrk_le, hrk_cap, hrk_nn,
    physAvail, slotsAvail, hblk48 _ habRk

private theorem noHdr_blk109_unchanged
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : StatesRecvAbOk ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (bs456 tail464 : List (BitVec 8)) (H456 : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64) (hbs456_len : bs456.length = 456)
    (htail464 : tail464.length = 464) (hepoch_self : word64OfBytesLE bs456 48 = s.uc.epoch)
    (h456_rec : ∀ dst : BitVec 64, dst.toNat + 456 ≤ 2 ^ 64 →
      (ptsTo dst .full bs456 ∗ H456 ⊢
        UnchunkedNoHeaderReceivedOwn m.Block dst .full s.uc ∗
        PolyDecoderOwn m.Block (dst + 0x38#64) .full s.receiving_hdr))
    (w1 w2 : BitVec 64)
    (hr : States.recv K (.noHeaderReceived s) msg =
      .ok { key := none, state := .noHeaderReceived s }) :
    StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
      (.noHeaderReceived s) (States.recv K (.noHeaderReceived s) msg)
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail 109
      [.int .w64 outPtr, .int .w64 w1, .int .w64 w2,
       .int .w64 (ab 0 + 2704#64), .int .w64 s.uc.epoch]
      (ptsToUninit outPtr 960 ∗ ptsToU64 selfPtr .full 7#64 ∗ ptsTo (selfPtr + 8#64) .full bs456 ∗
       ptsTo (selfPtr + 0x1d0#64) .full tail464 ∗ H456 ∗ MessageOwn msgPtr dqMsg msg ∗
       m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
       ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 2696 ∗
       ptsTo (ab 0 + 2704#64) .full bs456 ∗ ptsToUninit (ab 0 + 3160#64) 936) := by
  rw [hr]
  dsimp only [StatesRecvReaches]
  prog_alloca_split (ab 0 + 8#64) into [424, 8, 8, 8, 8, 464, 1776]
  conv_lhs => simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hsp := ptsTo_split_cells_full (ab 0 + 2704#64) .full bs456 cells456Widths
    (by decide) (by simp [cells456Widths, hbs456_len]) (by decide)
  simp only [ptsToCells, cells456Widths, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at hsp
  sep_rw [hsp]
  prog_enter
  prog_steps_block
  rename_i _u64Val _hu64Ty
  rcases LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3.val_eq_64 _hu64Ty with ⟨_u64, rfl⟩
  conv_lhs => simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ptsTo_leBytes64_eq_u64]
  sep_rw [hsp.symm]
  prog_materialize (ab 0 + 432#64)
  intro b400 hb400
  sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 432#64) b400 hb400]
  prep_epilogue464 ab, b432, hb432, b448, hb448, b480, hb480, b496, hb496, b880, hb880
  refine Entails.trans ?_
    (epilogue_174_finish_ok deps contracts ab hab outPtr selfPtr
      _u64 (word64OfBytesLE bs456 16) 7#64 (word64OfBytesLE bs456 0)
      (word64OfBytesLE bs456 24) s.uc.epoch
      (word64OfBytesLE bs456 96) (word64OfBytesLE bs456 120)
      w2 w1 18446744073709551615#64
      (word128OfBytesLE bs456 32) (word128OfBytesLE bs456 56) (word128OfBytesLE bs456 80)
      (word128OfBytesLE bs456 104) (word128OfBytesLE bs456 128) (word128OfBytesLE bs456 144)
      (word128OfBytesLE bs456 160) (word128OfBytesLE bs456 176) (word128OfBytesLE bs456 192)
      (word128OfBytesLE bs456 208) (word128OfBytesLE bs456 224) (word128OfBytesLE bs456 240)
      (word128OfBytesLE bs456 256) (word128OfBytesLE bs456 272) (word128OfBytesLE bs456 288)
      (word128OfBytesLE bs456 304) (word128OfBytesLE bs456 320) (word128OfBytesLE bs456 336)
      (word128OfBytesLE bs456 352) (word128OfBytesLE bs456 368) (word128OfBytesLE bs456 384)
      (word128OfBytesLE bs456 400) (word128OfBytesLE bs456 416) (word128OfBytesLE bs456 432)
      (word64OfBytesLE b400 0) (word64OfBytesLE bs456 72)
      (word64OfBytesLE bs456 448) (word64OfBytesLE bs456 8) (word64OfBytesLE b480 0)
      b432 b448 b496 b880
      (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 424)
      (ptsToUninit (ab 0 + 928#64) 1776 ∗ ptsTo (ab 0 + 2704#64) .full bs456 ∗
        ptsToUninit (ab 0 + 3160#64) 936)
      (ptsToU64 selfPtr .full 7#64 ∗ ptsTo (selfPtr + 8#64) .full bs456 ∗
        ptsTo (selfPtr + 0x1d0#64) .full tail464)
      (.noHeaderReceived s) (.ok { key := none, state := .noHeaderReceived s })
      H456 (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
      physAvail slotsAvail physAvail slotsAvail hout_bnd hb432 hb448 hb496 hb880
      (Nat.sub_le _ _) (Nat.sub_le _ _)
      (reclaim_ab_probe_432 ab)
      (reclaim_abHi_noHdr ab bs456 hbs456_len)
      (reclaim_self_tag_bs_tail selfPtr 7#64 456 464 bs456 tail464 hbs456_len htail464 (by omega))
      ?_)
  · sep_perm
  · simpa only [epilogueSliceBytes, Nat.zero_add, hepoch_self] using
      pack_nhr_result m.Block outPtr _u64 w2 w1 (word64OfBytesLE b400 0)
        (word64OfBytesLE b480 0) s bs456 bs456 b432 b448 b496 b880 H456 0 hout_bnd
        (by omega) hbs456_len hb432 hb448 hb496 hb880 (by simp [hbs456_len]) h456_rec

private theorem noHdr_blk107_hdr
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : StatesRecvAbOk ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (c : CryptoVerification.LibsignalSpqrV1.Chunk)
    (physAvail slotsAvail : Nat)
    (bs456 tail464 p0 p1 : List (BitVec 8)) (H456 : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 928 ≤ 2 ^ 64)
    (hmsg_bnd : msgPtr.toNat + 48 ≤ 2 ^ 64) (hwf : StatesWf (.noHeaderReceived s))
    (hphys : statesRecvPhysNeed deps contracts (.noHeaderReceived s) ≤ physAvail)
    (hslots : statesRecvSlotsNeed deps contracts (.noHeaderReceived s) ≤ slotsAvail)
    (heq : msg.epoch = s.uc.epoch) (hpay : msg.payload = .hdr c)
    (hnp : !(States.recv K (.noHeaderReceived s) msg).isPanic = true)
    (hbs456_len : bs456.length = 456) (htail464 : tail464.length = 464)
    (hp0 : p0.length = 1) (hp1 : p1.length = 4)
    (h456_rec : ∀ dst : BitVec 64, dst.toNat + 456 ≤ 2 ^ 64 →
      (ptsTo dst .full bs456 ∗ H456 ⊢
        UnchunkedNoHeaderReceivedOwn m.Block dst .full s.uc ∗
        PolyDecoderOwn m.Block (dst + 0x38#64) .full s.receiving_hdr)) :
    StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
      (.noHeaderReceived s) (States.recv K (.noHeaderReceived s) msg)
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail 107
      [.int .w64 outPtr, .int .w64 msg.epoch, .int .w64 msgPtr,
       .int .w64 (ab 0 + 2072#64), .int .w64 (selfPtr + 264#64),
       .int .w64 (ab 0 + 1808#64), .int .w64 selfPtr]
      (ptsToUninit outPtr 960 ∗ ptsToU64 selfPtr .full 7#64 ∗ ptsTo (selfPtr + 8#64) .full bs456 ∗
       ptsTo (selfPtr + 0x1d0#64) .full tail464 ∗ H456 ∗
       ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 1#8 ∗
       ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 10#64) dqMsg c ∗
       ptsTo (msgPtr + 44#64) dqMsg p1 ∗
       m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
       ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 2696 ∗
       ptsTo (ab 0 + 2704#64) .full bs456 ∗ ptsToUninit (ab 0 + 3160#64) 936) := by
  have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
  have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
  have hrecv_unfold : States.recv K (.noHeaderReceived s) msg =
      match s.recv_hdr_chunk msg.epoch c with
      | .error e => .error e
      | .ok (.stillReceiving s') => .ok { key := none, state := .noHeaderReceived s' }
      | .ok (.done hr) => .ok { key := none, state := .headerReceived hr } := by
    unfold States.recv
    dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.epoch]
    simp only [hgt_f, hlt_f, hpay, ↓reduceIte, Bind.bind, Except.bind]
    cases s.recv_hdr_chunk msg.epoch c with
    | error _ => rfl
    | ok r => cases r with | stillReceiving _ => rfl | done _ => rfl
  have hnp_inner : !(s.recv_hdr_chunk msg.epoch c).isPanic = true := by
    rw [hrecv_unfold] at hnp
    cases h0 : s.recv_hdr_chunk msg.epoch c with
    | error _ => rw [h0] at hnp; exact hnp
    | ok _ => rfl
  dsimp only [StatesRecvReaches]
  prog_alloca_split (ab 0 + 8#64) into [448, 8, 464, 456, 424, 480, 416]
  conv_lhs => simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter
  prog_steps_block
  apply wpOps_call_memcpy .full (ab 0 + 928#64) (selfPtr + 8#64) 456 bs456 hbs456_len
    (hab_ab_bnd hab 928 456 (by omega))
    (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 456) (by omega))
  · rfl
  · sep_frame; exact Entails.rfl
  · sep_rw [h456_rec (ab 0 + 928#64) (hab_ab_bnd hab 928 456 (by omega))]
    prog_steps_block
    apply wpOps_call_v5_void_args (nArgs := 4)
      (abi := noHdrRecvHdrChunkSpec F m.Heap m.Block (ab 0 + 1808#64) (ab 0 + 928#64)
        (msgPtr + 10#64) dqMsg s msg.epoch c physAvail slotsAvail
        (contracts.noHdrPN s) (contracts.noHdrSlN s) contracts.noHdrSN)
      (xs := [ab 0 + 1808#64, ab 0 + 928#64, msg.epoch, msgPtr + 10#64])
      (Q := ptsToUninit (ab 0 + 1808#64) 480 ∗
        UnchunkedNoHeaderReceivedOwn m.Block (ab 0 + 928#64) .full s.uc ∗
        PolyDecoderOwn m.Block (ab 0 + 928#64 + 0x38#64) .full s.receiving_hdr ∗
        ChunkOwn (msgPtr + 10#64) dqMsg c ∗ m.Heap physAvail slotsAvail)
    · exact ⟨ab 0 + 1808#64, ab 0 + 928#64, msgPtr + 10#64, dqMsg, s, msg.epoch, c,
        physAvail, slotsAvail, rfl⟩
    · rfl
    · rfl
    · dsimp only [noHdrRecvHdrChunkSpec, regsOfGprList]
      simp only [List.getD_cons_zero, List.getD_cons_succ, BitVec.add_assoc, BitVec.reduceAdd]
      exact pure_sepConj_intro_left
        ⟨trivial, trivial, trivial, trivial,
         hnp_inner, hwf,
         hab_ab_al8 hab 1808 (by decide) (by omega),
         hab_ab_bnd hab 1808 480 (by omega),
         hab_ab_al8 hab 928 (by decide) (by omega),
         hab_ab_bnd hab 928 456 (by omega),
         add_ofNat_bound (ptr := msgPtr) (n1 := 10) (n2 := 34) (by omega),
         by simp only [statesRecvPhysNeed] at hphys; omega,
         by simp only [statesRecvSlotsNeed] at hslots; omega⟩
        Entails.rfl
    · sep_frame; exact Entails.rfl
    · dsimp only [noHdrRecvHdrChunkSpec]
      conv_lhs => simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right,
        sepConj_assoc]
      refine sepExists_elim fun physAfter => sepExists_elim fun slotsAfter => ?_
      refine pure_sepConj_elim_left fun ⟨hpa, hsa⟩ => ?_
      have hpa' : physAvail - statesRecvPhysNeed deps contracts (.noHeaderReceived s) ≤ physAfter := by
        simp only [statesRecvPhysNeed]; omega
      have hsa' : slotsAvail - statesRecvSlotsNeed deps contracts (.noHeaderReceived s) ≤ slotsAfter := by
        simp only [statesRecvSlotsNeed]; omega
      sep_rw [messageOwn_close_chunk msgPtr dqMsg msg 1#8 c p0 p1 hmsg_bnd hp0 hp1
        (.inl ⟨hpay, rfl⟩)]
      have hreclaimHi107 : ∀ (mid480 : SepProp),
          (mid480 ⊢ |==> ptsToUninit (ab 0 + 1808#64) 480) →
          (ptsToUninit (ab 0 + 928#64) 456 ∗ ptsToUninit (ab 0 + 1384#64) 424 ∗ mid480 ∗
           ptsToUninit (ab 0 + 2288#64) 416 ∗ ptsTo (ab 0 + 2704#64) .full bs456 ∗
           ptsToUninit (ab 0 + 3160#64) 936) ⊢ |==> ptsToUninit (ab 0 + 928#64) 3168 := by
        intro mid480 hmid
        refine Entails.trans (by sep_perm : _ ⊢ mid480 ∗ _) (bupd_elim_left hmid ?_)
        have h1 : ab 0 + 1384#64 = (ab 0 + 928#64) + 456#64 := by rw [BitVec.add_assoc]; congr 1
        have h2 : ab 0 + 1808#64 = (ab 0 + 928#64) + 880#64 := by rw [BitVec.add_assoc]; congr 1
        have h3 : ab 0 + 2288#64 = (ab 0 + 928#64) + 1360#64 := by rw [BitVec.add_assoc]; congr 1
        have h4 : ab 0 + 2704#64 = (ab 0 + 928#64) + 1776#64 := by rw [BitVec.add_assoc]; congr 1
        have h5 : ab 0 + 3160#64 = (ab 0 + 928#64) + 2232#64 := by rw [BitVec.add_assoc]; congr 1
        rw [h1, h2, h3, h4, h5]; prog_alloca_reclaim
      rw [hrecv_unfold]
      cases hres : s.recv_hdr_chunk msg.epoch c with
      | error e =>
        cases e with
        | panic p =>
          rw [hres] at hnp_inner
          simp [CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
            CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hnp_inner
        | err err =>
          dsimp only [NoHdrRecvHdrResOwn]
          conv_lhs => simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right,
            sepConj_assoc]
          refine sepExists_elim fun tail448 => ?_
          conv_lhs => simp only [sepConj_assoc, sepConj_pure_pull, sepConj_pure_pull_end]
          refine pure_sepConj_elim_left fun ⟨_, htail448⟩ => ?_
          sep_rw [open_spqrErrorOwn (ab 0 + 1808#64 + 8#64) err]
          conv_lhs => simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right,
            sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
          refine sepExists_elim fun w0 => sepExists_elim fun w1 => sepExists_elim fun w2 =>
            sepExists_elim fun Rerr => ?_
          refine pure_sepConj_elim_left fun hpackErr => ?_
          prog_steps_block
          have habLo : (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 448) ⊢
              |==> ptsToUninit (ab 0) 456 := by prog_alloca_reclaim
          have habHi : (ptsToUninit (ab 0 + 464#64) 464 ∗ ptsToUninit (ab 0 + 928#64) 456 ∗
              ptsToUninit (ab 0 + 1384#64) 424 ∗ ptsToU64 (ab 0 + 1808#64) .full 18446744073709551614#64 ∗
              ptsToU64 (ab 0 + 1816#64) .full w0 ∗ ptsToU64 (ab 0 + 1824#64) .full w1 ∗
              ptsToU64 (ab 0 + 1832#64) .full w2 ∗ ptsTo (ab 0 + 1840#64) .full tail448 ∗
              ptsToUninit (ab 0 + 2288#64) 416 ∗ ptsTo (ab 0 + 2704#64) .full bs456 ∗
              ptsToUninit (ab 0 + 3160#64) 936) ⊢ |==> ptsToUninit (ab 0 + 464#64) 3632 := by
            have h1 : ab 0 + 928#64 = (ab 0 + 464#64) + 464#64 := by rw [BitVec.add_assoc]; congr 1
            have h2 : ab 0 + 1384#64 = (ab 0 + 464#64) + 920#64 := by rw [BitVec.add_assoc]; congr 1
            have h3 : ab 0 + 1808#64 = (ab 0 + 464#64) + 1344#64 := by rw [BitVec.add_assoc]; congr 1
            have h4 : ab 0 + 1816#64 = (ab 0 + 464#64) + 1352#64 := by rw [BitVec.add_assoc]; congr 1
            have h5 : ab 0 + 1824#64 = (ab 0 + 464#64) + 1360#64 := by rw [BitVec.add_assoc]; congr 1
            have h6 : ab 0 + 1832#64 = (ab 0 + 464#64) + 1368#64 := by rw [BitVec.add_assoc]; congr 1
            have h7 : ab 0 + 1840#64 = (ab 0 + 464#64) + 1376#64 := by rw [BitVec.add_assoc]; congr 1
            have h8 : ab 0 + 2288#64 = (ab 0 + 464#64) + 1824#64 := by rw [BitVec.add_assoc]; congr 1
            have h9 : ab 0 + 2704#64 = (ab 0 + 464#64) + 2240#64 := by rw [BitVec.add_assoc]; congr 1
            have h10 : ab 0 + 3160#64 = (ab 0 + 464#64) + 2696#64 := by rw [BitVec.add_assoc]; congr 1
            rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]; prog_alloca_reclaim
          refine Entails.trans ?_
            (blk108_err_ok deps contracts ab outPtr selfPtr w0 w1 w2
              (.noHeaderReceived s) err (MessageOwn msgPtr dqMsg msg)
              (LogFilterOff pl dqLog logVal) physAvail slotsAvail physAfter slotsAfter Rerr
              _ _ _ hout_bnd hpa' hsa' habLo habHi
              (reclaim_self_tag_bs_tail selfPtr 7#64 456 464 bs456 tail464 hbs456_len htail464 (by omega))
              hpackErr)
          conv_lhs => simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ptsTo_leBytes64_eq_u64,
            BitVec.add_assoc, BitVec.reduceAdd]
          sep_perm
      | ok res =>
        cases res with
        | stillReceiving s' =>
          dsimp only [NoHdrRecvHdrResOwn]
          conv_lhs => simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right,
            sepConj_assoc]
          refine sepExists_elim fun tail16 => ?_
          conv_lhs => simp only [sepConj_assoc, sepConj_pure_pull, sepConj_pure_pull_end]
          refine pure_sepConj_elim_left fun ⟨_, htail16, _⟩ => ?_
          sep_rw [show (UnchunkedNoHeaderReceivedOwn m.Block (ab 0 + 1808#64 + 8#64) .full s'.uc ∗
              PolyDecoderOwn m.Block (ab 0 + 1808#64 + 0x40#64) .full s'.receiving_hdr) ⊢
              UnchunkedNoHeaderReceivedOwn m.Block (ab 0 + 1816#64) .full s'.uc ∗
              PolyDecoderOwn m.Block (ab 0 + 1816#64 + 0x38#64) .full s'.receiving_hdr by
            simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl]
          sep_rw [open_noHeaderReceivedOwn m.Block s' (ab 0 + 1816#64)]
          conv_lhs => simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right,
            sepConj_assoc]
          refine sepExists_elim fun bs456' => sepExists_elim fun H456' => ?_
          refine pure_sepConj_elim_left fun ⟨hbs456'_len, _hcap', _hep', h456'_rec⟩ => ?_
          have hsp := ptsTo_split_cells_full (ab 0 + 1816#64) .full bs456' cells456Widths
            (by decide) (by simp [cells456Widths, hbs456'_len]) (by decide)
          simp only [ptsToCells, cells456Widths, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at hsp
          sep_rw [hsp]
          prog_alloca_split (ab 0 + 8#64) into [424, 8, 8, 8]
          conv_lhs => simp only [BitVec.add_assoc, BitVec.reduceAdd]
          prog_steps_block
          conv_rhs => arg 1; simp [vecNoneNicheWord]
          rw [ite_true]
          prog_enter
          prog_steps_block
          conv_rhs => arg 1; simp [vecNoneNicheWord]
          rw [ite_true]
          prog_enter
          prog_steps_block
          rename_i _u64Val _hu64Ty
          rcases LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3.val_eq_64 _hu64Ty with ⟨_u64, rfl⟩
          conv_lhs => simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ptsTo_leBytes64_eq_u64]
          sep_rw [hsp.symm]
          prep_epilogue464 ab, b432, hb432, b448, hb448, b480, hb480, b496, hb496, b880, hb880
          have hmid480 : (ptsToU64 (ab 0 + 1808#64) .full vecNoneNicheWord ∗
              ptsTo (ab 0 + 1816#64) .full bs456' ∗ ptsTo (ab 0 + 2272#64) .full tail16) ⊢
              |==> ptsToUninit (ab 0 + 1808#64) 480 := by
            have h1 : ab 0 + 1816#64 = (ab 0 + 1808#64) + 8#64 := by rw [BitVec.add_assoc]; congr 1
            have h2 : ab 0 + 2272#64 = (ab 0 + 1808#64) + 464#64 := by rw [BitVec.add_assoc]; congr 1
            rw [h1, h2]; prog_alloca_reclaim
          refine Entails.trans ?_
            (epilogue_174_finish_ok deps contracts ab hab outPtr selfPtr
              _u64 (word64OfBytesLE bs456' 16) 7#64 (word64OfBytesLE bs456' 0)
              (word64OfBytesLE bs456' 24) (word64OfBytesLE bs456' 48)
              (word64OfBytesLE bs456' 96) (word64OfBytesLE bs456' 120)
              (selfPtr + 264#64) vecNoneNicheWord 18446744073709551615#64
              (word128OfBytesLE bs456' 32) (word128OfBytesLE bs456' 56) (word128OfBytesLE bs456' 80)
              (word128OfBytesLE bs456' 104) (word128OfBytesLE bs456' 128) (word128OfBytesLE bs456' 144)
              (word128OfBytesLE bs456' 160) (word128OfBytesLE bs456' 176) (word128OfBytesLE bs456' 192)
              (word128OfBytesLE bs456' 208) (word128OfBytesLE bs456' 224) (word128OfBytesLE bs456' 240)
              (word128OfBytesLE bs456' 256) (word128OfBytesLE bs456' 272) (word128OfBytesLE bs456' 288)
              (word128OfBytesLE bs456' 304) (word128OfBytesLE bs456' 320) (word128OfBytesLE bs456' 336)
              (word128OfBytesLE bs456' 352) (word128OfBytesLE bs456' 368) (word128OfBytesLE bs456' 384)
              (word128OfBytesLE bs456' 400) (word128OfBytesLE bs456' 416) (word128OfBytesLE bs456' 432)
              (word64OfBytesLE bs456' 448) (word64OfBytesLE bs456' 72)
              (word64OfBytesLE bs456' 448) (word64OfBytesLE bs456' 8) (word64OfBytesLE b480 0)
              b432 b448 b496 b880
              (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 424)
              (ptsToUninit (ab 0 + 928#64) 456 ∗ ptsToUninit (ab 0 + 1384#64) 424 ∗
                (ptsToU64 (ab 0 + 1808#64) .full vecNoneNicheWord ∗
                  ptsTo (ab 0 + 1816#64) .full bs456' ∗ ptsTo (ab 0 + 2272#64) .full tail16) ∗
                ptsToUninit (ab 0 + 2288#64) 416 ∗ ptsTo (ab 0 + 2704#64) .full bs456 ∗
                ptsToUninit (ab 0 + 3160#64) 936)
              (ptsToU64 selfPtr .full 7#64 ∗ ptsTo (selfPtr + 8#64) .full bs456 ∗
                ptsTo (selfPtr + 0x1d0#64) .full tail464)
              (.noHeaderReceived s) (.ok { key := none, state := .noHeaderReceived s' })
              H456' (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
              physAvail slotsAvail physAfter slotsAfter hout_bnd hb432 hb448 hb496 hb880
              hpa' hsa'
              (reclaim_ab_probe_432 ab)
              (hreclaimHi107 _ hmid480)
              (reclaim_self_tag_bs_tail selfPtr 7#64 456 464 bs456 tail464 hbs456_len htail464 (by omega))
              ?_)
          · sep_perm
          · simpa only [epilogueSliceBytes, Nat.zero_add] using
              pack_nhr_result m.Block outPtr _u64 (selfPtr + 264#64) vecNoneNicheWord
                (word64OfBytesLE bs456' 448) (word64OfBytesLE b480 0) s' bs456' bs456'
                b432 b448 b496 b880 H456' 0 hout_bnd (by omega) hbs456'_len
                hb432 hb448 hb496 hb880 (by simp [hbs456'_len]) h456'_rec
        | done hr =>
          dsimp only [NoHdrRecvHdrResOwn]
          conv_lhs => simp only [sepConj_assoc, sepConj_pure_pull, sepConj_pure_pull_end]
          refine pure_sepConj_elim_left fun ⟨_, _⟩ => ?_
          sep_rw [open_headerReceivedOwn m.Block hr (ab 0 + 1808#64)]
          conv_lhs => simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right,
            sepConj_assoc]
          refine sepExists_elim fun bs480 => sepExists_elim fun H480 => ?_
          refine pure_sepConj_elim_left fun ⟨hbs480_len, hcap_hr, _hep_hr, h480_rec⟩ => ?_
          have hsp := ptsTo_split_cells_full (ab 0 + 1808#64) .full bs480 cells480Widths
            (by decide) (by simp [cells480Widths, hbs480_len]) (by decide)
          simp only [ptsToCells, cells480Widths, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at hsp
          sep_rw [hsp]
          prog_alloca_split (ab 0 + 8#64) into [424, 8, 8, 8]
          conv_lhs => simp only [BitVec.add_assoc, BitVec.reduceAdd]
          prog_steps_block
          have hne_m2 : word64OfBytesLE bs480 0 + 2#64 ≠ 0#64 := by
            intro h
            have h1 := congrArg BitVec.toNat h
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at h1
            omega
          conv_rhs => arg 1; simp [hne_m2]
          rw [ite_true]
          prog_enter
          prog_steps_block
          have hne_m1 : (word64OfBytesLE bs480 0 + 1#64 == 0#64) = false := by
            cases h : (word64OfBytesLE bs480 0 + 1#64 == 0#64) with
            | false => rfl
            | true =>
              have h1 := congrArg BitVec.toNat (beq_iff_eq.mp h)
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at h1
              omega
          conv_rhs => arg 1; simp [hne_m1]
          rw [ite_false]
          v5_open_log_filter pl, dqLog, logVal, hlog_le
          prog_enter
          prog_steps_block
          have hult3 : logVal.ult 3#64 = true := by
            simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.reducePow, decide_eq_true_eq]; omega
          conv_rhs => arg 1; simp [hult3]
          rw [ite_true]
          prog_enter
          prog_steps_block
          prog_enter
          prog_steps_block
          rename_i _u64Val _hu64Ty
          rcases LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3.val_eq_64 _hu64Ty with ⟨_u64, rfl⟩
          prog_enter
          dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
          conv_lhs => simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ptsTo_leBytes64_eq_u64]
          sep_rw [hsp.symm]
          sep_rw [logFilterOff_repack pl dqLog logVal hlog_le]
          conv_lhs => simp only [sepConj_assoc, sepConj_pure_pull, sepConj_pure_pull_end]
          refine pure_sepConj_elim_left fun _ => ?_
          prep_epilogue464 ab, b432, hb432, b448, hb448, b480, hb480, b496, hb496, b880, hb880
          refine Entails.trans ?_
            (epilogue_174_finish_ok deps contracts ab hab outPtr selfPtr
              _u64 (word64OfBytesLE bs480 16) 8#64 (word64OfBytesLE bs480 0)
              (word64OfBytesLE bs480 24) (word64OfBytesLE bs480 48)
              (word64OfBytesLE bs480 96) (word64OfBytesLE bs480 120)
              (word64OfBytesLE bs480 464) (word64OfBytesLE bs480 472) 18446744073709551615#64
              (word128OfBytesLE bs480 32) (word128OfBytesLE bs480 56) (word128OfBytesLE bs480 80)
              (word128OfBytesLE bs480 104) (word128OfBytesLE bs480 128) (word128OfBytesLE bs480 144)
              (word128OfBytesLE bs480 160) (word128OfBytesLE bs480 176) (word128OfBytesLE bs480 192)
              (word128OfBytesLE bs480 208) (word128OfBytesLE bs480 224) (word128OfBytesLE bs480 240)
              (word128OfBytesLE bs480 256) (word128OfBytesLE bs480 272) (word128OfBytesLE bs480 288)
              (word128OfBytesLE bs480 304) (word128OfBytesLE bs480 320) (word128OfBytesLE bs480 336)
              (word128OfBytesLE bs480 352) (word128OfBytesLE bs480 368) (word128OfBytesLE bs480 384)
              (word128OfBytesLE bs480 400) (word128OfBytesLE bs480 416) (word128OfBytesLE bs480 432)
              (word64OfBytesLE bs480 456) (word64OfBytesLE bs480 72)
              (word64OfBytesLE bs480 448) (word64OfBytesLE bs480 8) (word64OfBytesLE b480 0)
              b432 b448 b496 b880
              (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 424)
              (ptsToUninit (ab 0 + 928#64) 456 ∗ ptsToUninit (ab 0 + 1384#64) 424 ∗
                ptsTo (ab 0 + 1808#64) .full bs480 ∗
                ptsToUninit (ab 0 + 2288#64) 416 ∗ ptsTo (ab 0 + 2704#64) .full bs456 ∗
                ptsToUninit (ab 0 + 3160#64) 936)
              (ptsToU64 selfPtr .full 7#64 ∗ ptsTo (selfPtr + 8#64) .full bs456 ∗
                ptsTo (selfPtr + 0x1d0#64) .full tail464)
              (.noHeaderReceived s) (.ok { key := none, state := .headerReceived hr })
              H480 (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
              physAvail slotsAvail physAfter slotsAfter hout_bnd hb432 hb448 hb496 hb880
              hpa' hsa'
              (reclaim_ab_probe_432 ab)
              (hreclaimHi107 _ (ptsTo_bupd_uninit_len (addr := ab 0 + 1808#64) hbs480_len))
              (reclaim_self_tag_bs_tail selfPtr 7#64 456 464 bs456 tail464 hbs456_len htail464 (by omega))
              ?_)
          · sep_perm
          · have hpref := epilogueStateBytes_take488_off 8#64 _u64 (word64OfBytesLE b480 0)
              bs480 b448 b496 b880 0 (by omega)
            simp only [Nat.zero_add, List.drop_zero,
              List.take_of_length_le (by omega : bs480.length ≤ 480)] at hpref
            refine pack_epilogue_result_none m.Block outPtr 8#64 480 (.headerReceived hr) _ bs480
              b432 H480 (word64OfBytesLE bs480 472) hout_bnd
              (epilogueStateBytes_length hb448 hb496 hb880) (by omega) hbs480_len hb432
              (by simpa only [epilogueSliceBytes, BitVec.reduceZeroExtend, Nat.zero_add] using hpref)
              fun tail htail => ?_
            dsimp only [StatesOwn]
            refine Entails.trans ?_ (sepExists_intro _ tail)
            refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
            have h488 : BitVec.ofNat 64 (8 + 480) = 0x1e8#64 := by decide
            rw [h488]
            have hrec := h480_rec (outPtr + 8#64)
              (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 480) (by omega))
            simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrec
            sep_rw [hrec]; sep_cancel

end

/-- Arm 5 (`NoHeaderReceived`): `States::recv` via ProofLib V5. -/
theorem arm_noHeaderReceived_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (hwf : StatesWf (.noHeaderReceived s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.noHeaderReceived s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.noHeaderReceived s))
        (statesRecvSlotsNeed deps contracts (.noHeaderReceived s))
        (statesRecvStackNeed deps contracts)) := by
  v5_statesRecv_lift deps, contracts, hctx, hpl,
    spqrStatesRecv_ccTable, spqrStatesRecv_hints, spqrStatesRecv_l1, statesRecvL2,
    spqrStatesRecv_atom_ok
  intro ab x0 x1 x2 v0 v1 v2 v3 hab
  dsimp only [statesRecvSpec]
  conv_lhs => simp only [sepConj_assoc, sepConj_pure_pull, sepConj_pure_pull_end]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hout_nn, hout_al, hout_bnd, hself_nn, hself_al,
    hself_bnd, hmsg_nn, hmsg_al, hmsg_bnd, hnp, hphys, hslots⟩ => ?_
  subst x0 x1 x2
  dsimp only [StatesOwn]
  conv_lhs => simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun tail464 => ?_
  conv_lhs => simp only [sepConj_assoc, sepConj_pure_pull, sepConj_pure_pull_end]
  refine pure_sepConj_elim_left fun ⟨_htail_bnd, htail464⟩ => ?_
  sep_rw [show (UnchunkedNoHeaderReceivedOwn m.Block (selfPtr + 8#64) .full s.uc ∗
      PolyDecoderOwn m.Block (selfPtr + 0x40#64) .full s.receiving_hdr) ⊢
      UnchunkedNoHeaderReceivedOwn m.Block (selfPtr + 8#64) .full s.uc ∗
      PolyDecoderOwn m.Block (selfPtr + 8#64 + 0x38#64) .full s.receiving_hdr by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl]
  sep_rw [open_noHeaderReceivedOwn m.Block s (selfPtr + 8#64)]
  conv_lhs => simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun bs456 => sepExists_elim fun H456 => ?_
  conv_lhs => simp only [sepConj_assoc, sepConj_pure_pull, sepConj_pure_pull_end]
  refine pure_sepConj_elim_left fun ⟨hbs456_len, _hcap_self, hepoch_self, h456_rec⟩ => ?_
  have _hjt_len := LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.statesRecvJtAtom_bytes_len
  sep_rw [LibsignalBinary.Proofs.Spqr.RelocOwn.ptsToUninit_split2 (ab 0) 8 4088 (by omega)]
  prog_enter
  prog_steps
  rw [show arm64V4Arch.symAddr (statesRecvEnvCtx deps contracts spqrStatesRecv_ccTable ab) 0 =
        pl.atomAddr statesRecvJtAtom.id from rfl,
      show (5#64 : BitVec 64) <<< 1 = 10#64 by decide]
  sep_rw [LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3.ptsTo_discarded_subslice
    (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes 10 2 (by omega) (by omega)]
  have hjt5 : List.take 2 (List.drop 10 statesRecvJtAtom.bytes) = [0x5a#8, 0x01#8] := by decide
  rw [hjt5]
  prog_load
  rw [show ProofLib.V4.Val.decodeLE .w16 [0x5a#8, 0x01#8] = .int .w16 0x015a#16 by decide]
  prog_steps
  sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
  sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id + 10#64) [0x5a#8, 0x01#8]]
  sep_rw [messageOwn_eq_split msgPtr dqMsg msg]
  refine pure_sepConj_elim_left fun _ => ?_
  prog_alloca_split (ab 0 + 8#64) into [2696, 456, 936]
  apply wpOps_call_memcpy .full (ab 0 + 2704#64) (selfPtr + 8#64) 456 bs456 hbs456_len
    (hab_ab_bnd hab 2704 456 (by omega))
    (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 456) (by omega))
  · rfl
  · sep_frame; exact Entails.rfl
  · prog_steps
    rw [bv64_add_split (ab 0) (k1 := 2704#64) (k2 := 48#64) (k3 := 2752#64) (by decide)]
    prog_steps
    rw [val_decodeLE_w64_slice bs456 48, hepoch_self]
    by_cases heq : msg.epoch = s.uc.epoch
    · conv_rhs => arg 1; simp [ProofLib.V4.Val.ty, ProofLib.V4.Val.asInt,
        ProofLib.V4.Val.asBool, heq, ule_true_of_le (Nat.le_refl _)]
      rw [ite_true]
      by_cases hhdr : ∃ c, msg.payload = .hdr c
      · rcases hhdr with ⟨c, hpay⟩
        rw [hpay]; dsimp only [MessagePayloadOwn]
        conv_lhs => simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right,
          sepConj_assoc]
        refine sepExists_elim fun p0 => sepExists_elim fun p1 => ?_
        conv_lhs => simp only [sepConj_assoc, sepConj_pure_pull, sepConj_pure_pull_end]
        refine pure_sepConj_elim_left fun ⟨hp0, hp1⟩ => ?_
        prog_enter
        prog_steps_block
        refine Entails.trans ?_
          (noHdr_blk107_hdr deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal s msg c
            physAvail slotsAvail bs456 tail464 p0 p1 H456 hout_bnd hself_bnd hmsg_bnd hwf hphys
            hslots heq hpay hnp hbs456_len htail464 hp0 hp1 h456_rec)
        conv_lhs => simp only [ptsTo_leBytes64_eq_u64, BitVec.add_assoc, BitVec.reduceAdd]
        sep_perm
      · have hne_hdr : ∀ c, msg.payload ≠ .hdr c := fun c h => hhdr ⟨c, h⟩
        sep_rw [messageOwn_of_split msgPtr dqMsg msg hmsg_bnd]
        sep_rw [messageOwn_open_tag_ne msgPtr dqMsg msg (· ≠ 1#8)
          (by cases h : msg.payload <;> simp_all)]
        conv_lhs => simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right,
          sepConj_assoc]
        refine sepExists_elim fun mtag => sepExists_elim fun Rmsg => ?_
        refine pure_sepConj_elim_left fun ⟨hmtag_ne, hmtag_close⟩ => ?_
        prog_enter
        prog_steps_block
        have hmtag_ne32 : BitVec.setWidth 32 mtag ≠ 1#32 := by
          intro h1
          have h2 : mtag = 1#8 := BitVec.eq_of_toNat_eq (by
            have := congrArg BitVec.toNat h1
            simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow] at this ⊢
            have := mtag.isLt; omega)
          exact hmtag_ne h2
        conv_rhs => arg 1; simp [hmtag_ne32]
        rw [ite_true]
        sep_rw [hmtag_close]
        have hr : States.recv K (.noHeaderReceived s) msg =
            .ok { key := none, state := .noHeaderReceived s } := by
          have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
          have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
          cases h : msg.payload <;>
            simp_all [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.epoch]
        refine Entails.trans ?_
          (noHdr_blk109_unchanged deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
            s msg physAvail slotsAvail bs456 tail464 H456 hout_bnd hbs456_len htail464 hepoch_self
            h456_rec msg.epoch (selfPtr + 264#64) hr)
        conv_lhs => simp only [ptsTo_leBytes64_eq_u64, BitVec.add_assoc, BitVec.reduceAdd]
        sep_perm
    · by_cases hlt : msg.epoch.toNat < s.uc.epoch.toNat
      · conv_rhs => arg 1; simp [ProofLib.V4.Val.ty, ProofLib.V4.Val.asInt,
          ProofLib.V4.Val.asBool, ule_false_of_gt hlt]
        rw [ite_false]
        conv_rhs => arg 11; simp [ProofLib.V4.Val.ty, ProofLib.V4.Val.asInt,
          ProofLib.V4.Val.asBool, ProofLib.V4.W.bits, ule_false_of_gt hlt]
        prog_enter
        prog_steps_block
        sep_rw [messageOwn_of_split msgPtr dqMsg msg hmsg_bnd]
        have hr : States.recv K (.noHeaderReceived s) msg =
            .ok { key := none, state := .noHeaderReceived s } := by
          have hlt_bv : msg.epoch < s.uc.epoch := by simp [BitVec.lt_def, hlt]
          have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by simp [BitVec.lt_def]; omega
          simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.epoch,
            hgt_f, hlt_bv]
        refine Entails.trans ?_
          (noHdr_blk109_unchanged deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
            s msg physAvail slotsAvail bs456 tail464 H456 hout_bnd hbs456_len htail464 hepoch_self
            h456_rec msg.epoch (selfPtr + 264#64) hr)
        conv_lhs => simp only [ptsTo_leBytes64_eq_u64, BitVec.add_assoc, BitVec.reduceAdd]
        sep_perm
      · have hgt : s.uc.epoch.toNat < msg.epoch.toNat := by
          have hne : msg.epoch.toNat ≠ s.uc.epoch.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
          omega
        conv_rhs => arg 1; simp [ProofLib.V4.Val.ty, ProofLib.V4.Val.asInt,
          ProofLib.V4.Val.asBool, ule_true_of_le (by omega : s.uc.epoch.toNat ≤ msg.epoch.toNat),
          ule_false_of_gt hgt]
        rw [ite_false]
        conv_rhs => arg 11; simp [ProofLib.V4.Val.ty, ProofLib.V4.Val.asInt,
          ProofLib.V4.Val.asBool, ProofLib.V4.W.bits,
          ule_true_of_le (by omega : s.uc.epoch.toNat ≤ msg.epoch.toNat), ule_false_of_gt hgt]
        prog_enter
        prog_steps_block
        sep_rw [messageOwn_of_split msgPtr dqMsg msg hmsg_bnd]
        have hgt_bv : msg.epoch > s.uc.epoch := by simp [BitVec.lt_def]; omega
        have hr : States.recv K (.noHeaderReceived s) msg =
            .error (.err (.epochOutOfRange msg.epoch)) := by
          simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.epoch,
            hgt_bv]
        refine Entails.trans ?_
          (noHdr_blk46_err deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
            s msg physAvail slotsAvail bs456 H456
            (ptsToU64 selfPtr .full 7#64 ∗ ptsTo (selfPtr + 8#64) .full bs456 ∗
              ptsTo (selfPtr + 0x1d0#64) .full tail464)
            hout_bnd h456_rec
            (reclaim_self_tag_bs_tail selfPtr 7#64 456 464 bs456 tail464 hbs456_len htail464 (by omega))
            hr)
        conv_lhs => simp only [ptsTo_leBytes64_eq_u64, BitVec.add_assoc, BitVec.reduceAdd]
        sep_perm

/-! ## 4. Arm 9 (`Ct1Acknowledged`, tag `11`) -/

section
variable {F : ShaCompress} {K : MlKem}
  {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {m : MallocngIface onExit pl}

private theorem reclaim_abHi_ct1Ack (ab : AllocaId → BitVec 64) (bs528 : List (BitVec 8))
    (hbs528 : bs528.length = 528) :
    (ptsTo (ab 0 + 928#64) .full bs528 ∗ ptsToUninit (ab 0 + 1456#64) 2640) ⊢
      |==> ptsToUninit (ab 0 + 928#64) 3168 := by
  have h1 : ab 0 + 1456#64 = (ab 0 + 928#64) + 528#64 := by rw [BitVec.add_assoc]; congr 1
  rw [h1]; prog_alloca_reclaim

private theorem ct1Ack_blk84_unchanged
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : StatesRecvAbOk ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (bs528 tail392 : List (BitVec 8)) (H528 : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64) (hbs528_len : bs528.length = 528)
    (htail392 : tail392.length = 392) (hepoch_self : word64OfBytesLE bs528 120 = s.uc.epoch)
    (h528_rec : ∀ dst : BitVec 64, dst.toNat + 528 ≤ 2 ^ 64 →
      (ptsTo dst .full bs528 ∗ H528 ⊢
        UnchunkedCt1SentOwn m.Block dst .full s.uc ∗
        PolyDecoderOwn m.Block (dst + 0x80#64) .full s.receiving_ek))
    (hr : States.recv K (.ct1Acknowledged s) msg =
      .ok { key := none, state := .ct1Acknowledged s }) :
    StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
      (.ct1Acknowledged s) (States.recv K (.ct1Acknowledged s) msg)
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail 84
      [.int .w64 outPtr, .int .w64 selfPtr, .int .w64 (ab 0 + 928#64), .int .w64 s.uc.epoch]
      (ptsToUninit outPtr 960 ∗ ptsToU64 selfPtr .full 11#64 ∗ ptsTo (selfPtr + 8#64) .full bs528 ∗
       ptsTo (selfPtr + 0x218#64) .full tail392 ∗ H528 ∗ MessageOwn msgPtr dqMsg msg ∗
       m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
       ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 920 ∗
       ptsTo (ab 0 + 928#64) .full bs528 ∗ ptsToUninit (ab 0 + 1456#64) 2640) := by
  rw [hr]
  dsimp only [StatesRecvReaches]
  prog_alloca_split (ab 0 + 8#64) into [424, 8, 8, 8, 8, 16, 32, 8, 8, 16, 8, 352, 8, 16]
  conv_lhs => simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hsp := ptsTo_split_cells_full (ab 0 + 928#64) .full bs528 cells528Widths
    (by decide) (by simp [cells528Widths, hbs528_len]) (by decide)
  have hspSelf := ptsTo_split_cells_full (selfPtr + 8#64) .full bs528 cells528Widths
    (by decide) (by simp [cells528Widths, hbs528_len]) (by decide)
  simp only [ptsToCells, cells528Widths, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at hsp hspSelf
  sep_rw [hsp]
  sep_rw [hspSelf]
  prog_enter
  prog_steps_block
  conv_lhs => simp only [ProofLib.V4.Tactics.val_encodeLE_w64,
    ProofLib.V4.Tactics.val_encodeLE_w128, ptsTo_leBytes64_eq_u64]
  sep_rw [hspSelf.symm]
  sep_rw [hsp.symm]
  prog_materialize (ab 0 + 464#64)
  intro b432 hb432
  prog_materialize (ab 0 + 480#64)
  intro b448 hb448
  prog_materialize (ab 0 + 512#64)
  intro b480 hb480
  prog_materialize (ab 0 + 552#64)
  intro rem352 hrem352
  sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 512#64) b480 hb480]
  sep_rw [join_b528_560 (ab 0) (word128OfBytesLE bs528 504)
    (word64OfBytesLE bs528 520) rem352 hrem352]
  refine Entails.trans ?_
    (epilogue_174_finish_ok deps contracts ab hab outPtr selfPtr
      (word64OfBytesLE bs528 496) (word64OfBytesLE bs528 16) 11#64 (word64OfBytesLE bs528 0)
      (word64OfBytesLE bs528 24) (word64OfBytesLE bs528 48)
      (word64OfBytesLE bs528 96) s.uc.epoch
      (word64OfBytesLE bs528 464) (word64OfBytesLE bs528 472) 18446744073709551615#64
      (word128OfBytesLE bs528 32) (word128OfBytesLE bs528 56) (word128OfBytesLE bs528 80)
      (word128OfBytesLE bs528 104) (word128OfBytesLE bs528 128) (word128OfBytesLE bs528 144)
      (word128OfBytesLE bs528 160) (word128OfBytesLE bs528 176) (word128OfBytesLE bs528 192)
      (word128OfBytesLE bs528 208) (word128OfBytesLE bs528 224) (word128OfBytesLE bs528 240)
      (word128OfBytesLE bs528 256) (word128OfBytesLE bs528 272) (word128OfBytesLE bs528 288)
      (word128OfBytesLE bs528 304) (word128OfBytesLE bs528 320) (word128OfBytesLE bs528 336)
      (word128OfBytesLE bs528 352) (word128OfBytesLE bs528 368) (word128OfBytesLE bs528 384)
      (word128OfBytesLE bs528 400) (word128OfBytesLE bs528 416) (word128OfBytesLE bs528 432)
      (word64OfBytesLE bs528 456) (word64OfBytesLE bs528 72)
      (word64OfBytesLE bs528 448) (word64OfBytesLE bs528 8) (word64OfBytesLE b480 0)
      b432 b448
      (leBytes128 (word128OfBytesLE bs528 504) ++
        (leBytes64 (word64OfBytesLE bs528 520) ++ rem352))
      (leBytes128 (word128OfBytesLE bs528 480))
      (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 424)
      (ptsTo (ab 0 + 928#64) .full bs528 ∗ ptsToUninit (ab 0 + 1456#64) 2640)
      (ptsToU64 selfPtr .full 11#64 ∗ ptsTo (selfPtr + 8#64) .full bs528 ∗
        ptsTo (selfPtr + 0x218#64) .full tail392)
      (.ct1Acknowledged s) (.ok { key := none, state := .ct1Acknowledged s })
      H528 (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
      physAvail slotsAvail physAvail slotsAvail hout_bnd hb432 hb448 (by simp [hrem352]) (by simp)
      (Nat.sub_le _ _) (Nat.sub_le _ _)
      (reclaim_ab_probe_432 ab)
      (reclaim_abHi_ct1Ack ab bs528 hbs528_len)
      (reclaim_self_tag_bs_tail selfPtr 11#64 528 392 bs528 tail392 hbs528_len htail392 (by omega))
      ?_)
  · sep_perm
  · simpa only [epilogueSliceBytes, Nat.zero_add, hepoch_self] using
      pack_ct1Ack_result m.Block outPtr (word64OfBytesLE b480 0) s bs528 bs528
        b432 b448 rem352 H528 hout_bnd (by omega) hbs528_len hb432 hb448 hrem352
        (by simp [hbs528_len]) h528_rec

private theorem ct1Ack_blk11_err
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : StatesRecvAbOk ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (bs528 : List (BitVec 8)) (H528 selfFrame : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (h528_rec : ∀ dst : BitVec 64, dst.toNat + 528 ≤ 2 ^ 64 →
      (ptsTo dst .full bs528 ∗ H528 ⊢
        UnchunkedCt1SentOwn m.Block dst .full s.uc ∗
        PolyDecoderOwn m.Block (dst + 0x80#64) .full s.receiving_ek))
    (hself_rec : selfFrame ⊢ |==> ptsToUninit selfPtr 928)
    (hr : States.recv K (.ct1Acknowledged s) msg = .error (.err (.epochOutOfRange msg.epoch))) :
    StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
      (.ct1Acknowledged s) (States.recv K (.ct1Acknowledged s) msg)
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail 11
      [.int .w64 msg.epoch, .int .w64 outPtr]
      (ptsToUninit outPtr 960 ∗ selfFrame ∗ H528 ∗ MessageOwn msgPtr dqMsg msg ∗
       m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
       ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 920 ∗
       ptsTo (ab 0 + 928#64) .full bs528 ∗ ptsToUninit (ab 0 + 1456#64) 2640) := by
  rw [hr]
  dsimp only [StatesRecvReaches]
  sep_rw [h528_rec (ab 0 + 928#64) (hab_ab_bnd hab 928 528 (by omega))]
  dsimp only [UnchunkedCt1SentOwn, AuthenticatorOwn]
  conv_lhs => simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ => ?_
  sep_rw [show PolyDecoderOwn m.Block (ab 0 + 928#64 + 0x80#64) .full s.receiving_ek =
      (∃ₛ pad : List (BitVec 8),
        ⌜(ab 0 + 928#64 + 0x80#64).toNat + 0x190 ≤ 2 ^ 64 ∧
          s.receiving_ek.pts.length = 16 ∧ s.receiving_ek.ptsNeeded < 2 ^ 64 ∧ pad.length = 7⌝ ∗
        SortedSetSliceOwn m.Block (ab 0 + 928#64 + 0x80#64) .full s.receiving_ek.pts ∗
        ptsToU64 (ab 0 + 928#64 + 0x80#64 + 0x180#64) .full (BitVec.ofNat 64 s.receiving_ek.ptsNeeded) ∗
        ptsToU8 (ab 0 + 928#64 + 0x80#64 + 0x188#64) .full (if s.receiving_ek.isComplete then 1#8 else 0#8) ∗
        ptsTo (ab 0 + 928#64 + 0x80#64 + 0x189#64) .full pad) from rfl]
  conv_lhs => simp only [AtomSep.sepExists_sepConj_left, sepConj_assoc]
  refine sepExists_elim fun decPad => pure_sepConj_elim_left fun ⟨_, hdec_pts16, _, hdec_pad7⟩ => ?_
  sep_rw [spqrByteVecOwn_unpack m.Block (ab 0 + 928#64) s.uc.auth.rootKey]
  conv_lhs => simp only [AtomSep.sepExists_sepConj_left, sepConj_assoc,
    BitVec.add_assoc, BitVec.reduceAdd]
  refine sepExists_elim fun rkCap => sepExists_elim fun rkPtr =>
    pure_sepConj_elim_left fun ⟨_, hrk_le, hrk_cap, hrk_nn, _⟩ => ?_
  prog_alloca_split outPtr into [8, 1, 7, 8, 8, 928]
  prog_enter
  prog_materialize (outPtr + 9#64); intro pad7 hpad7
  prog_materialize (outPtr + 24#64); intro pad8 hpad8
  prog_materialize (outPtr + 32#64); intro tail928 htail928
  prog_steps_block
  conv_lhs => simp only [ProofLib.V4.Tactics.val_encodeLE_w64,
    ProofLib.V4.Tactics.val_encodeLE_w8, ptsTo_leBytes64_eq_u64]
  let resErr : CryptoVerification.LibsignalSpqrV1.StatesResult
      (CryptoVerification.LibsignalSpqrV1.V1Recv spqrPolyApi (spqrAuthApi F)) :=
    .error (.err (.epochOutOfRange msg.epoch))
  let errFrame : SepProp :=
    ptsToU64 outPtr .full 18446744073709551615#64 ∗ ptsTo (outPtr + 8#64) .full [4#8] ∗
    ptsTo (outPtr + 9#64) .full pad7 ∗ ptsToU64 (outPtr + 16#64) .full msg.epoch ∗
    ptsTo (outPtr + 24#64) .full pad8 ∗ ptsTo (outPtr + 32#64) .full tail928 ∗
    selfFrame ∗ MessageOwn msgPtr dqMsg msg ∗
    SortedSetSliceOwn m.Block (ab 0 + 1056#64) .full s.receiving_ek.pts ∗
    ptsToU64 (ab 0 + 1440#64) .full (BitVec.ofNat 64 s.receiving_ek.ptsNeeded) ∗
    ptsToU8 (ab 0 + 1448#64) .full (if s.receiving_ek.isComplete then 1#8 else 0#8) ∗
    ptsTo (ab 0 + 1449#64) .full decPad ∗ ptsToUninit (ab 0 + 1456#64) 2640 ∗
    LogFilterOff pl dqLog logVal ∗ ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 920
  have hblk21 : ∀ (abMid : SepProp), (abMid ⊢ |==> ptsToUninit (ab 0 + 928#64) 128) →
      StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
        (.ct1Acknowledged s) resErr (MessageOwn msgPtr dqMsg msg)
        (LogFilterOff pl dqLog logVal) physAvail slotsAvail 21 []
        (errFrame ∗ abMid ∗ m.Heap physAvail slotsAvail) := by
    intro abMid habMid
    dsimp only [StatesRecvReaches, errFrame]
    prog_enter; prog_steps_block
    apply wpOps_call_dropGlue (Own := SortedSetSliceOwn m.Block (ab 0 + 1056#64) .full s.receiving_ek.pts)
      (ab 0 + 1056#64) 0x180 physAvail slotsAvail deps.dropSortedSet16SN
    · exact ⟨ab 0 + 1056#64, s.receiving_ek.pts, physAvail, slotsAvail, hdec_pts16, rfl⟩
    · exact hab_ab_bnd hab 1056 0x180 (by omega)
    · rfl
    · sep_frame; exact Entails.rfl
    · intro physAfter hpa
      prog_steps
      dsimp only [statesRecvIrPost, resErr]
      refine Entails.trans (by sep_perm : _ ⊢ abMid ∗ _) (bupd_elim_left habMid ?_)
      refine Entails.trans (by sep_perm : _ ⊢ selfFrame ∗ _) (bupd_elim_left hself_rec ?_)
      prog_alloca_reclaim
      refine Entails.trans ?_ (sepExists_intro _ physAfter)
      refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
      refine pure_sepConj_intro_left ⟨Nat.le_trans (Nat.sub_le _ _) hpa, Nat.sub_le _ _⟩ ?_
      have herr := statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
        pad7 pad8 tail928 hout_bnd hpad7 hpad8 htail928
      change _ ⊢ StatesRecvResultOwn (F := F) m.Block outPtr .full _ ∗ _
      sep_rw [show ptsTo (outPtr + 8#64) .full [4#8] = ptsToU8 (outPtr + 8#64) .full 4#8 from rfl]
      sep_rw [herr]; sep_cancel
  have hblk19 : ∀ (ab96 : SepProp), (ab96 ⊢ |==> ptsToUninit (ab 0 + 928#64) 96) →
      StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
        (.ct1Acknowledged s) resErr (MessageOwn msgPtr dqMsg msg)
        (LogFilterOff pl dqLog logVal) physAvail slotsAvail 19 []
        (errFrame ∗ ab96 ∗ SpqrByteVecOwn m.Block (ab 0 + 1024#64) .full s.uc.ct1 ∗
         ptsToU64 (ab 0 + 1048#64) .full s.uc.epoch ∗ m.Heap physAvail slotsAvail) := by
    intro ab96 hab96
    dsimp only [StatesRecvReaches]
    sep_rw [spqrByteVecOwn_unpack m.Block (ab 0 + 1024#64) s.uc.ct1]
    conv_lhs => simp only [AtomSep.sepExists_sepConj_left, sepConj_assoc,
      BitVec.add_assoc, BitVec.reduceAdd]
    refine sepExists_elim fun cCap => sepExists_elim fun cPtr =>
      pure_sepConj_elim_left fun ⟨_, hc_le, hc_cap, hc_nn, _⟩ => ?_
    prog_enter; prog_steps_block
    have hab128 : (ab96 ∗ ptsToU64 (ab 0 + 1024#64) .full (BitVec.ofNat 64 cCap) ∗
        ptsToU64 (ab 0 + 1032#64) .full cPtr ∗
        ptsToU64 (ab 0 + 1040#64) .full (BitVec.ofNat 64 s.uc.ct1.length) ∗
        ptsToU64 (ab 0 + 1048#64) .full s.uc.epoch) ⊢ |==> ptsToUninit (ab 0 + 928#64) 128 := by
      have hm := reclaim_4_u64 (ab 0 + 1024#64) (BitVec.ofNat 64 cCap) cPtr
        (BitVec.ofNat 64 s.uc.ct1.length) s.uc.epoch
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
      exact reclaim_uninit_pair (ab 0 + 928#64) (n1 := 96) (n2 := 32) hab96
        (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hm) (by omega)
    drop_byteVec_ite m, cCap, cPtr, s.uc.ct1, hc_le, hc_cap, hc_nn,
      physAvail, slotsAvail, hblk21 _ hab128
  have hblk17 : ∀ (ab72 : SepProp), (ab72 ⊢ |==> ptsToUninit (ab 0 + 928#64) 72) →
      StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
        (.ct1Acknowledged s) resErr (MessageOwn msgPtr dqMsg msg)
        (LogFilterOff pl dqLog logVal) physAvail slotsAvail 17 []
        (errFrame ∗ ab72 ∗ SpqrByteVecOwn m.Block (ab 0 + 1000#64) .full s.uc.es ∗
         SpqrByteVecOwn m.Block (ab 0 + 1024#64) .full s.uc.ct1 ∗
         ptsToU64 (ab 0 + 1048#64) .full s.uc.epoch ∗ m.Heap physAvail slotsAvail) := by
    intro ab72 hab72
    dsimp only [StatesRecvReaches]
    sep_rw [spqrByteVecOwn_unpack m.Block (ab 0 + 1000#64) s.uc.es]
    conv_lhs => simp only [AtomSep.sepExists_sepConj_left, sepConj_assoc,
      BitVec.add_assoc, BitVec.reduceAdd]
    refine sepExists_elim fun cCap => sepExists_elim fun cPtr =>
      pure_sepConj_elim_left fun ⟨_, hc_le, hc_cap, hc_nn, _⟩ => ?_
    prog_enter; prog_steps_block
    have hab96 : (ab72 ∗ ptsToU64 (ab 0 + 1000#64) .full (BitVec.ofNat 64 cCap) ∗
        ptsToU64 (ab 0 + 1008#64) .full cPtr ∗
        ptsToU64 (ab 0 + 1016#64) .full (BitVec.ofNat 64 s.uc.es.length)) ⊢
        |==> ptsToUninit (ab 0 + 928#64) 96 := by
      have hm := reclaim_3_u64 (ab 0 + 1000#64) (BitVec.ofNat 64 cCap) cPtr
        (BitVec.ofNat 64 s.uc.es.length)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
      exact reclaim_uninit_pair (ab 0 + 928#64) (n1 := 72) (n2 := 24) hab72
        (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hm) (by omega)
    drop_byteVec_ite m, cCap, cPtr, s.uc.es, hc_le, hc_cap, hc_nn,
      physAvail, slotsAvail, hblk19 _ hab96
  have hblk15 : ∀ (ab48 : SepProp), (ab48 ⊢ |==> ptsToUninit (ab 0 + 928#64) 48) →
      StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
        (.ct1Acknowledged s) resErr (MessageOwn msgPtr dqMsg msg)
        (LogFilterOff pl dqLog logVal) physAvail slotsAvail 15 []
        (errFrame ∗ ab48 ∗ SpqrByteVecOwn m.Block (ab 0 + 976#64) .full s.uc.hdr ∗
         SpqrByteVecOwn m.Block (ab 0 + 1000#64) .full s.uc.es ∗
         SpqrByteVecOwn m.Block (ab 0 + 1024#64) .full s.uc.ct1 ∗
         ptsToU64 (ab 0 + 1048#64) .full s.uc.epoch ∗ m.Heap physAvail slotsAvail) := by
    intro ab48 hab48
    dsimp only [StatesRecvReaches]
    sep_rw [spqrByteVecOwn_unpack m.Block (ab 0 + 976#64) s.uc.hdr]
    conv_lhs => simp only [AtomSep.sepExists_sepConj_left, sepConj_assoc,
      BitVec.add_assoc, BitVec.reduceAdd]
    refine sepExists_elim fun cCap => sepExists_elim fun cPtr =>
      pure_sepConj_elim_left fun ⟨_, hc_le, hc_cap, hc_nn, _⟩ => ?_
    prog_enter; prog_steps_block
    have hab72 : (ab48 ∗ ptsToU64 (ab 0 + 976#64) .full (BitVec.ofNat 64 cCap) ∗
        ptsToU64 (ab 0 + 984#64) .full cPtr ∗
        ptsToU64 (ab 0 + 992#64) .full (BitVec.ofNat 64 s.uc.hdr.length)) ⊢
        |==> ptsToUninit (ab 0 + 928#64) 72 := by
      have hm := reclaim_3_u64 (ab 0 + 976#64) (BitVec.ofNat 64 cCap) cPtr
        (BitVec.ofNat 64 s.uc.hdr.length)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
      exact reclaim_uninit_pair (ab 0 + 928#64) (n1 := 48) (n2 := 24) hab48
        (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hm) (by omega)
    drop_byteVec_ite m, cCap, cPtr, s.uc.hdr, hc_le, hc_cap, hc_nn,
      physAvail, slotsAvail, hblk17 _ hab72
  have hblk13 : ∀ (ab24 : SepProp), (ab24 ⊢ |==> ptsToUninit (ab 0 + 928#64) 24) →
      StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
        (.ct1Acknowledged s) resErr (MessageOwn msgPtr dqMsg msg)
        (LogFilterOff pl dqLog logVal) physAvail slotsAvail 13 []
        (errFrame ∗ ab24 ∗ SpqrByteVecOwn m.Block (ab 0 + 952#64) .full s.uc.auth.macKey ∗
         SpqrByteVecOwn m.Block (ab 0 + 976#64) .full s.uc.hdr ∗
         SpqrByteVecOwn m.Block (ab 0 + 1000#64) .full s.uc.es ∗
         SpqrByteVecOwn m.Block (ab 0 + 1024#64) .full s.uc.ct1 ∗
         ptsToU64 (ab 0 + 1048#64) .full s.uc.epoch ∗ m.Heap physAvail slotsAvail) := by
    intro ab24 hab24
    dsimp only [StatesRecvReaches]
    sep_rw [spqrByteVecOwn_unpack m.Block (ab 0 + 952#64) s.uc.auth.macKey]
    conv_lhs => simp only [AtomSep.sepExists_sepConj_left, sepConj_assoc,
      BitVec.add_assoc, BitVec.reduceAdd]
    refine sepExists_elim fun cCap => sepExists_elim fun cPtr =>
      pure_sepConj_elim_left fun ⟨_, hc_le, hc_cap, hc_nn, _⟩ => ?_
    prog_enter; prog_steps_block
    have hab48 : (ab24 ∗ ptsToU64 (ab 0 + 952#64) .full (BitVec.ofNat 64 cCap) ∗
        ptsToU64 (ab 0 + 960#64) .full cPtr ∗
        ptsToU64 (ab 0 + 968#64) .full (BitVec.ofNat 64 s.uc.auth.macKey.length)) ⊢
        |==> ptsToUninit (ab 0 + 928#64) 48 := by
      have hm := reclaim_3_u64 (ab 0 + 952#64) (BitVec.ofNat 64 cCap) cPtr
        (BitVec.ofNat 64 s.uc.auth.macKey.length)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
      exact reclaim_uninit_pair (ab 0 + 928#64) (n1 := 24) (n2 := 24) hab24
        (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hm) (by omega)
    drop_byteVec_ite m, cCap, cPtr, s.uc.auth.macKey, hc_le, hc_cap, hc_nn,
      physAvail, slotsAvail, hblk15 _ hab48
  have hab24 : (ptsToU64 (ab 0 + 928#64) .full (BitVec.ofNat 64 rkCap) ∗
      ptsToU64 (ab 0 + 936#64) .full rkPtr ∗
      ptsToU64 (ab 0 + 944#64) .full (BitVec.ofNat 64 s.uc.auth.rootKey.length)) ⊢
      |==> ptsToUninit (ab 0 + 928#64) 24 := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      reclaim_3_u64 (ab 0 + 928#64) (BitVec.ofNat 64 rkCap) rkPtr
        (BitVec.ofNat 64 s.uc.auth.rootKey.length)
  dsimp only [errFrame] at hblk13
  drop_byteVec_ite m, rkCap, rkPtr, s.uc.auth.rootKey, hrk_le, hrk_cap, hrk_nn,
    physAvail, slotsAvail, hblk13 _ hab24

private abbrev cells536LoWidths : List Nat :=
  [8, 8, 8, 8, 16, 8, 16, 8, 16, 8, 16, 8,
   16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
   8, 8, 8, 8, 16, 8, 16, 8, 8]

private abbrev cells536HiWidths : List Nat :=
  [8, 8, 8, 8, 8, 16, 8, 16, 8, 16, 8, 16, 8,
   16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
   8, 8, 8, 8, 16, 8, 16, 8]

private theorem ptsTo_split_cells536_lo (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen : bs.length = 536) :
    ptsTo base dq bs = ptsToCells base dq bs 0 cells536LoWidths :=
  ptsTo_split_cells_full base dq bs cells536LoWidths (by decide) (by simp [cells536LoWidths, hlen]) (by decide)

private theorem ptsTo_split_cells536_hi (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen : bs.length = 536) :
    ptsTo base dq bs = ptsToCells base dq bs 0 cells536HiWidths :=
  ptsTo_split_cells_full base dq bs cells536HiWidths (by decide) (by simp [cells536HiWidths, hlen]) (by decide)

private theorem reclaim_abLo_ct1Ack80 (ab : AllocaId → BitVec 64)
    (p160 : SepProp) (hp160 : p160 ⊢ |==> ptsToUninit (ab 0 + 160#64) 16)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : BitVec 128) :
    (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 152 ∗ p160 ∗
     ptsTo (ab 0 + 176#64) .full (leBytes128 v0) ∗ ptsTo (ab 0 + 192#64) .full (leBytes128 v1) ∗
     ptsTo (ab 0 + 208#64) .full (leBytes128 v2) ∗ ptsTo (ab 0 + 224#64) .full (leBytes128 v3) ∗
     ptsTo (ab 0 + 240#64) .full (leBytes128 v4) ∗ ptsTo (ab 0 + 256#64) .full (leBytes128 v5) ∗
     ptsTo (ab 0 + 272#64) .full (leBytes128 v6) ∗ ptsTo (ab 0 + 288#64) .full (leBytes128 v7) ∗
     ptsTo (ab 0 + 304#64) .full (leBytes128 v8) ∗ ptsTo (ab 0 + 320#64) .full (leBytes128 v9) ∗
     ptsTo (ab 0 + 336#64) .full (leBytes128 v10) ∗ ptsTo (ab 0 + 352#64) .full (leBytes128 v11) ∗
     ptsTo (ab 0 + 368#64) .full (leBytes128 v12) ∗ ptsTo (ab 0 + 384#64) .full (leBytes128 v13) ∗
     ptsTo (ab 0 + 400#64) .full (leBytes128 v14) ∗ ptsTo (ab 0 + 416#64) .full (leBytes128 v15)) ⊢
      |==> ptsToUninit (ab 0) 432 := by
  refine Entails.trans (by sep_perm : _ ⊢ p160 ∗ _) (bupd_elim_left hp160 ?_)
  prog_alloca_reclaim

private theorem reclaim_abHi_ct1Ack80 (ab : AllocaId → BitVec 64)
    (bs528 bs536 : List (BitVec 8)) (v504 v480 : BitVec 128) (v520 : BitVec 64)
    (hbs528 : bs528.length = 528) (hbs536 : bs536.length = 536) :
    (ptsTo (ab 0 + 928#64) .full bs528 ∗ ptsToUninit (ab 0 + 1456#64) 352 ∗
     ptsToCells (ab 0 + 1808#64) (.own AtomSep.Qp.half) bs536 0 cells536LoWidths ∗
     ptsToCells (ab 0 + 1808#64) (.own AtomSep.Qp.half) bs536 0 cells536HiWidths ∗
     ptsToUninit (ab 0 + 2344#64) 1256 ∗
     ptsTo (ab 0 + 3600#64) .full (leBytes128 v504) ∗
     ptsTo (ab 0 + 3616#64) .full (leBytes64 v520) ∗
     ptsToUninit (ab 0 + 3624#64) 8 ∗
     ptsTo (ab 0 + 3632#64) .full (leBytes128 v480) ∗
     ptsToUninit (ab 0 + 3648#64) 448) ⊢
      |==> ptsToUninit (ab 0 + 928#64) 3168 := by
  have h536 : (ptsToCells (ab 0 + 1808#64) (.own AtomSep.Qp.half) bs536 0 cells536LoWidths ∗
      ptsToCells (ab 0 + 1808#64) (.own AtomSep.Qp.half) bs536 0 cells536HiWidths) ⊢
      ptsTo (ab 0 + 1808#64) .full bs536 := by
    rw [← ptsTo_split_cells536_lo _ _ _ hbs536, ← ptsTo_split_cells536_hi _ _ _ hbs536,
      ← ptsTo_full_eq_halves]; exact Entails.rfl
  sep_rw [h536]
  have h1 : ab 0 + 1456#64 = (ab 0 + 928#64) + 528#64 := by rw [BitVec.add_assoc]; congr 1
  have h2 : ab 0 + 1808#64 = (ab 0 + 928#64) + 880#64 := by rw [BitVec.add_assoc]; congr 1
  have h3 : ab 0 + 2344#64 = (ab 0 + 928#64) + 1416#64 := by rw [BitVec.add_assoc]; congr 1
  have h4 : ab 0 + 3600#64 = (ab 0 + 928#64) + 2672#64 := by rw [BitVec.add_assoc]; congr 1
  have h5 : ab 0 + 3616#64 = (ab 0 + 928#64) + 2688#64 := by rw [BitVec.add_assoc]; congr 1
  have h6 : ab 0 + 3624#64 = (ab 0 + 928#64) + 2696#64 := by rw [BitVec.add_assoc]; congr 1
  have h7 : ab 0 + 3632#64 = (ab 0 + 928#64) + 2704#64 := by rw [BitVec.add_assoc]; congr 1
  have h8 : ab 0 + 3648#64 = (ab 0 + 928#64) + 2720#64 := by rw [BitVec.add_assoc]; congr 1
  rw [h1, h2, h3, h4, h5, h6, h7, h8]; prog_alloca_reclaim

private theorem ct1Ack_blk81_done
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : StatesRecvAbOk ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi)
    (ct2s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled
      spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physAfter slotsAfter : Nat)
    (bs528 tail392 bs456 tail72 bsDone : List (BitVec 8)) (Hct2s : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hbs528_len : bs528.length = 528) (htail392 : tail392.length = 392)
    (hbs456_len : bs456.length = 456)
    (hbsDone_def : leBytes64 vecNoneNicheWord ++ (bs456 ++ tail72) = bsDone)
    (hbsDone_len : bsDone.length = 536)
    (hpa' : physAvail - statesRecvPhysNeed deps contracts (.ct1Acknowledged s) ≤ physAfter)
    (hsa' : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Acknowledged s) ≤ slotsAfter)
    (hct2s_rec : ∀ dst : BitVec 64, dst.toNat + 456 ≤ 2 ^ 64 →
      (ptsTo dst .full bs456 ∗ Hct2s ⊢ ChunkedCt2SampledOwn m.Block dst .full ct2s))
    (hw0 : word64OfBytesLE bsDone 0 = vecNoneNicheWord) :
    StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
      (.ct1Acknowledged s) (.ok { key := none, state := .ct2Sampled ct2s })
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail 81
      [.int .w64 outPtr, .int .w64 (ab 0 + 1808#64), .int .w64 msgPtr,
       .int .w64 (ab 0 + 2072#64), .int .w64 (ab 0 + 1808#64),
       .int .w64 (word64OfBytesLE bsDone 8), .int .w64 (word64OfBytesLE bsDone 0),
       .int .w64 (word64OfBytesLE bsDone 24)]
      (ptsToU64 (ab 0 + 456#64) .full (word64OfBytesLE bsDone 16) ∗
       ptsTo (ab 0 + 1808#64) .full bsDone ∗
       ptsToUninit (ab 0 + 8#64) 448 ∗
       ptsToUninit (ab 0 + 464#64) 464 ∗
       ptsToUninit (ab 0 + 2344#64) 1752 ∗
       MessageOwn msgPtr dqMsg msg ∗
       ptsToUninit (selfPtr + 8#64) 528 ∗
       m.Heap physAfter slotsAfter ∗
       LogFilterOff pl dqLog logVal ∗
       ptsToUninit outPtr 960 ∗
       ptsToU64 selfPtr .full 11#64 ∗
       ptsTo (selfPtr + 0x218#64) .full tail392 ∗
       ptsToU64 (ab 0) .full 0#64 ∗
       ptsTo (ab 0 + 928#64) .full bs528 ∗
       ptsToUninit (ab 0 + 1456#64) 352 ∗
       Hct2s) := by
  dsimp only [StatesRecvReaches]
  sep_rw [ptsTo_full_eq_halves (ab 0 + 1808#64) bsDone]
  have hlo := ptsTo_split_cells536_lo (ab 0 + 1808#64) (.own AtomSep.Qp.half) bsDone hbsDone_len
  have hhi := ptsTo_split_cells536_hi (ab 0 + 1808#64) (.own AtomSep.Qp.half) bsDone hbsDone_len
  simp only [ptsToCells, cells536LoWidths, cells536HiWidths, Nat.reduceAdd,
    BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at hlo hhi
  sep_rw [hlo]
  sep_rw [hhi]
  clear hlo hhi
  prog_alloca_split (ab 0 + 8#64) into
    [152, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8, 8, 8]
  prog_alloca_split (ab 0 + 2344#64) into [1256, 16, 8, 8, 16, 448]
  conv_lhs => simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter
  prog_steps_block
  prog_steps_block
  prog_enter
  prog_steps_block
  conv_rhs => arg 1; simp [hw0, vecNoneNicheWord]
  rw [ite_true]
  v5_open_log_filter pl, dqLog, logVal, hlog_le
  prog_enter
  prog_steps_block
  have hlog_ule : logVal.ule 2#64 = true := by
    simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.reducePow, decide_eq_true_eq]
    omega
  conv_rhs => arg 1; simp [hlog_ule]
  rw [ite_true]
  prog_enter
  prog_steps_block
  sep_rw [logFilterOff_repack pl dqLog logVal hlog_le]
  conv_lhs => simp only [sepConj_assoc, sepConj_pure_pull, sepConj_pure_pull_end]
  refine pure_sepConj_elim_left fun _ => ?_
  prep_epilogue464 ab, b432, hb432, b448, hb448, b480, hb480, b496, hb496, b880, hb880
  refine Entails.trans ?_
    (epilogue_174_finish_ok deps contracts ab hab outPtr selfPtr
      (word64OfBytesLE bsDone 496) (word64OfBytesLE bsDone 24) 12#64 (word64OfBytesLE bsDone 8)
      (word64OfBytesLE bsDone 32) (word64OfBytesLE bsDone 56)
      (word64OfBytesLE bsDone 104) (word64OfBytesLE bsDone 128)
      (word64OfBytesLE bsDone 464) (word64OfBytesLE bsDone 472) 18446744073709551615#64
      (word128OfBytesLE bsDone 40) (word128OfBytesLE bsDone 64) (word128OfBytesLE bsDone 88)
      (word128OfBytesLE bsDone 112) (word128OfBytesLE bsDone 136) (word128OfBytesLE bsDone 152)
      (word128OfBytesLE bsDone 168) (word128OfBytesLE bsDone 184) (word128OfBytesLE bsDone 200)
      (word128OfBytesLE bsDone 216) (word128OfBytesLE bsDone 232) (word128OfBytesLE bsDone 248)
      (word128OfBytesLE bsDone 264) (word128OfBytesLE bsDone 280) (word128OfBytesLE bsDone 296)
      (word128OfBytesLE bsDone 312) (word128OfBytesLE bsDone 328) (word128OfBytesLE bsDone 344)
      (word128OfBytesLE bsDone 360) (word128OfBytesLE bsDone 376) (word128OfBytesLE bsDone 392)
      (word128OfBytesLE bsDone 408) (word128OfBytesLE bsDone 424) (word128OfBytesLE bsDone 440)
      (word64OfBytesLE bsDone 456) (word64OfBytesLE bsDone 80)
      (word64OfBytesLE bsDone 456) (word64OfBytesLE bsDone 16) (word64OfBytesLE b480 0)
      b432 b448 b496 b880
      (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 152 ∗
        ptsTo (ab 0 + 160#64) .full (leBytes128 (word128OfBytesLE bsDone 424)) ∗
        ptsTo (ab 0 + 176#64) .full (leBytes128 (word128OfBytesLE bsDone 392)) ∗
        ptsTo (ab 0 + 192#64) .full (leBytes128 (word128OfBytesLE bsDone 360)) ∗
        ptsTo (ab 0 + 208#64) .full (leBytes128 (word128OfBytesLE bsDone 376)) ∗
        ptsTo (ab 0 + 224#64) .full (leBytes128 (word128OfBytesLE bsDone 408)) ∗
        ptsTo (ab 0 + 240#64) .full (leBytes128 (word128OfBytesLE bsDone 328)) ∗
        ptsTo (ab 0 + 256#64) .full (leBytes128 (word128OfBytesLE bsDone 344)) ∗
        ptsTo (ab 0 + 272#64) .full (leBytes128 (word128OfBytesLE bsDone 56)) ∗
        ptsTo (ab 0 + 288#64) .full (leBytes128 (word128OfBytesLE bsDone 296)) ∗
        ptsTo (ab 0 + 304#64) .full (leBytes128 (word128OfBytesLE bsDone 312)) ∗
        ptsTo (ab 0 + 320#64) .full (leBytes128 (word128OfBytesLE bsDone 264)) ∗
        ptsTo (ab 0 + 336#64) .full (leBytes128 (word128OfBytesLE bsDone 280)) ∗
        ptsTo (ab 0 + 352#64) .full (leBytes128 (word128OfBytesLE bsDone 248)) ∗
        ptsTo (ab 0 + 368#64) .full (leBytes128 (word128OfBytesLE bsDone 232)) ∗
        ptsTo (ab 0 + 384#64) .full (leBytes128 (word128OfBytesLE bsDone 216)) ∗
        ptsTo (ab 0 + 400#64) .full (leBytes128 (word128OfBytesLE bsDone 200)) ∗
        ptsTo (ab 0 + 416#64) .full (leBytes128 (word128OfBytesLE bsDone 440)))
      (ptsTo (ab 0 + 928#64) .full bs528 ∗ ptsToUninit (ab 0 + 1456#64) 352 ∗
        ptsToCells (ab 0 + 1808#64) (.own AtomSep.Qp.half) bsDone 0 cells536LoWidths ∗
        ptsToCells (ab 0 + 1808#64) (.own AtomSep.Qp.half) bsDone 0 cells536HiWidths ∗
        ptsToUninit (ab 0 + 2344#64) 1256 ∗
        ptsTo (ab 0 + 3600#64) .full (leBytes128 (word128OfBytesLE bsDone 504)) ∗
        ptsTo (ab 0 + 3616#64) .full (leBytes64 (word64OfBytesLE bsDone 520)) ∗
        ptsToUninit (ab 0 + 3624#64) 8 ∗
        ptsTo (ab 0 + 3632#64) .full (leBytes128 (word128OfBytesLE bsDone 480)) ∗
        ptsToUninit (ab 0 + 3648#64) 448)
      (ptsToU64 selfPtr .full 11#64 ∗ ptsToUninit (selfPtr + 8#64) 528 ∗
        ptsTo (selfPtr + 0x218#64) .full tail392)
      (.ct1Acknowledged s) (.ok { key := none, state := .ct2Sampled ct2s })
      Hct2s (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
      physAvail slotsAvail physAfter slotsAfter hout_bnd hb432 hb448 hb496 hb880
      hpa' hsa'
      (reclaim_abLo_ct1Ack80 ab _
        (ptsTo_bupd_uninit_len (addr := ab 0 + 160#64)
          (bs := leBytes128 (word128OfBytesLE bsDone 424)) (by simp))
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (reclaim_abHi_ct1Ack80 ab bs528 bsDone _ _ _ hbs528_len hbsDone_len)
      (LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3.reclaim_self_after_drop
        selfPtr 11#64 528 392 tail392 htail392 (by omega))
      ?_)
  · conv_rhs => simp only [ptsToCells, cells536LoWidths, cells536HiWidths, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
    conv_rhs => simp only [ptsTo_leBytes64_eq_u64]
    sep_perm
  · have hpack : ∀ w0 w34,
        (ptsTo outPtr .full
          (epilogueSliceBytes w0 12#64 w34 (word64OfBytesLE bsDone 472)
            (word64OfBytesLE bsDone 456) (word64OfBytesLE bsDone 456)
            (word64OfBytesLE b480 0) bsDone b448 b496 b880 8) ∗
          ptsTo (outPtr + 0x3a0#64) .full
            (leBytes64 18446744073709551615#64 ++
              (leBytes64 (word64OfBytesLE bsDone 472) ++ b432)) ∗ Hct2s) ⊢
          StatesRecvResultOwn (F := F) m.Block outPtr .full
            (.ok { key := none, state := .ct2Sampled ct2s }) := fun w0 w34 => by
      have hpref := epilogueStateBytes_take464_off 12#64 w0 w34 (word64OfBytesLE bsDone 472)
        (word64OfBytesLE bsDone 456) (word64OfBytesLE b480 0) bsDone b448 b496 b880 8 (by omega)
      rw [← hbsDone_def, take456_drop8_niche bs456 tail72 hbs456_len] at hpref
      refine pack_epilogue_result_none m.Block outPtr 12#64 456 (.ct2Sampled ct2s) _ bs456
        b432 Hct2s (word64OfBytesLE bsDone 472) hout_bnd
        (epilogueStateBytes_length hb448 hb496 hb880) (by omega) hbs456_len hb432
        (by simpa only [hbsDone_def, Nat.reduceAdd] using hpref) fun tail htail => ?_
      dsimp only [StatesOwn]
      refine Entails.trans ?_ (sepExists_intro _ tail)
      refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
      have h464 : BitVec.ofNat 64 (8 + 456) = 0x1d0#64 := by decide
      rw [h464]
      sep_rw [hct2s_rec (outPtr + 8#64)
        (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 456) (by omega))]
      sep_perm
    simp only [epilogueSliceBytes, Nat.reduceAdd] at hpack
    exact hpack _ _

private theorem ct1Ack_blk80_ek
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : StatesRecvAbOk ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (c : CryptoVerification.LibsignalSpqrV1.Chunk)
    (mtag : BitVec 8) (physAvail slotsAvail : Nat)
    (bs528 tail392 p0 p1 : List (BitVec 8)) (H528 : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 928 ≤ 2 ^ 64)
    (hmsg_bnd : msgPtr.toNat + 48 ≤ 2 ^ 64) (hself_al : selfPtr.toNat % 8 = 0)
    (hwf : StatesWf (.ct1Acknowledged s))
    (hphys : statesRecvPhysNeed deps contracts (.ct1Acknowledged s) ≤ physAvail)
    (hslots : statesRecvSlotsNeed deps contracts (.ct1Acknowledged s) ≤ slotsAvail)
    (hnp : !(States.recv K (.ct1Acknowledged s) msg).isPanic = true)
    (hbs528_len : bs528.length = 528) (htail392 : tail392.length = 392)
    (h528_rec : ∀ dst : BitVec 64, dst.toNat + 528 ≤ 2 ^ 64 →
      (ptsTo dst .full bs528 ∗ H528 ⊢
        UnchunkedCt1SentOwn m.Block dst .full s.uc ∗
        PolyDecoderOwn m.Block (dst + 0x80#64) .full s.receiving_ek))
    (hmsg_close :
      (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg mtag ∗
       ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 10#64) dqMsg c ∗
       ptsTo (msgPtr + 44#64) dqMsg p1) ⊢ MessageOwn msgPtr dqMsg msg)
    (hrecv_unfold : States.recv K (.ct1Acknowledged s) msg =
      match s.recv_ek_chunk K msg.epoch c with
      | .error e => .error e
      | .ok (.stillReceiving s') => .ok { key := none, state := .ct1Acknowledged s' }
      | .ok (.done ct2s) => .ok { key := none, state := .ct2Sampled ct2s }) :
    StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
      (.ct1Acknowledged s) (States.recv K (.ct1Acknowledged s) msg)
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail 80
      [.int .w64 msg.epoch, .int .w64 outPtr, .int .w64 selfPtr, .int .w64 msgPtr,
       .int .w64 (ab 0 + 2072#64), .int .w64 (ab 0 + 1808#64)]
      (ptsToUninit outPtr 960 ∗ ptsToU64 selfPtr .full 11#64 ∗ ptsTo (selfPtr + 8#64) .full bs528 ∗
       ptsTo (selfPtr + 0x218#64) .full tail392 ∗ H528 ∗
       ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg mtag ∗
       ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 10#64) dqMsg c ∗
       ptsTo (msgPtr + 44#64) dqMsg p1 ∗
       m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
       ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 920 ∗
       ptsTo (ab 0 + 928#64) .full bs528 ∗ ptsToUninit (ab 0 + 1456#64) 2640) := by
  have hnp_inner : !(s.recv_ek_chunk K msg.epoch c).isPanic = true := by
    rw [hrecv_unfold] at hnp
    cases h0 : s.recv_ek_chunk K msg.epoch c with
    | error _ => rw [h0] at hnp; exact hnp
    | ok _ => rfl
  dsimp only [StatesRecvReaches]
  sep_rw [h528_rec (selfPtr + 8#64) (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 528) (by omega))]
  prog_alloca_split (ab 0 + 1456#64) into [352, 536, 1752]
  conv_lhs => simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter
  prog_steps_block
  apply wpOps_call_v5_void_args (nArgs := 4)
    (abi := ct1AckRecvEkChunkSpec F K m.Heap m.Block (ab 0 + 1808#64) (selfPtr + 8#64)
      (msgPtr + 10#64) dqMsg s msg.epoch c (LogFilterOff pl dqLog logVal) physAvail slotsAvail
      (contracts.ct1AckPN s) (contracts.ct1AckSlN s) contracts.ct1AckSN)
    (xs := [ab 0 + 1808#64, selfPtr + 8#64, msg.epoch, msgPtr + 10#64])
    (Q := ptsToUninit (ab 0 + 1808#64) 0x218 ∗
      UnchunkedCt1SentOwn m.Block (selfPtr + 8#64) .full s.uc ∗
      PolyDecoderOwn m.Block (selfPtr + 136#64) .full s.receiving_ek ∗
      ChunkOwn (msgPtr + 10#64) dqMsg c ∗ m.Heap physAvail slotsAvail ∗
      LogFilterOff pl dqLog logVal)
  · exact ⟨ab 0 + 1808#64, selfPtr + 8#64, msgPtr + 10#64, dqMsg, s, msg.epoch, c,
      dqLog, logVal, physAvail, slotsAvail, rfl⟩
  · rfl
  · rfl
  · dsimp only [ct1AckRecvEkChunkSpec, regsOfGprList]
    simp only [List.getD_cons_zero, List.getD_cons_succ, BitVec.add_assoc, BitVec.reduceAdd]
    exact pure_sepConj_intro_left
      ⟨trivial, trivial, trivial, trivial,
       hnp_inner, hwf,
       hab_ab_al8 hab 1808 (by decide) (by omega),
       hab_ab_bnd hab 1808 0x218 (by omega),
       by have := add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 528) (by omega)
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          simp only [Nat.reducePow]; omega,
       add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 528) (by omega),
       add_ofNat_bound (ptr := msgPtr) (n1 := 10) (n2 := 34) (by omega),
       by simp only [statesRecvPhysNeed] at hphys; omega,
       by simp only [statesRecvSlotsNeed] at hslots; omega⟩
      Entails.rfl
  · sep_frame; exact Entails.rfl
  · dsimp only [ct1AckRecvEkChunkSpec]
    conv_lhs => simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right,
      sepConj_assoc]
    refine sepExists_elim fun physAfter => sepExists_elim fun slotsAfter => ?_
    refine pure_sepConj_elim_left fun ⟨hpa, hsa⟩ => ?_
    have hpa' : physAvail - statesRecvPhysNeed deps contracts (.ct1Acknowledged s) ≤ physAfter := by
      simp only [statesRecvPhysNeed]; omega
    have hsa' : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Acknowledged s) ≤ slotsAfter := by
      simp only [statesRecvSlotsNeed]; omega
    sep_rw [hmsg_close]
    rw [hrecv_unfold]
    cases hres : s.recv_ek_chunk K msg.epoch c with
    | error e =>
      cases e with
      | panic p =>
        rw [hres] at hnp_inner
        simp [CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
          CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hnp_inner
      | err err =>
        dsimp only [Ct1AckRecvEkResOwn]
        conv_lhs => simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right,
          sepConj_assoc]
        refine sepExists_elim fun tail504 => ?_
        conv_lhs => simp only [sepConj_assoc, sepConj_pure_pull, sepConj_pure_pull_end]
        refine pure_sepConj_elim_left fun ⟨_, htail504⟩ => ?_
        sep_rw [open_spqrErrorOwn (ab 0 + 1808#64 + 8#64) err]
        conv_lhs => simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right,
          sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
        refine sepExists_elim fun w0 => sepExists_elim fun w1 => sepExists_elim fun w2 =>
          sepExists_elim fun Rerr => ?_
        refine pure_sepConj_elim_left fun hpackErr => ?_
        prog_alloca_split (ab 0 + 8#64) into [448, 8, 464]
        conv_lhs => simp only [BitVec.add_assoc, BitVec.reduceAdd]
        prog_steps_block
        have habLo : (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 448) ⊢
            |==> ptsToUninit (ab 0) 456 := by prog_alloca_reclaim
        have habHi : (ptsToUninit (ab 0 + 464#64) 464 ∗ ptsTo (ab 0 + 928#64) .full bs528 ∗
            ptsToUninit (ab 0 + 1456#64) 352 ∗ ptsToU64 (ab 0 + 1808#64) .full 18446744073709551614#64 ∗
            ptsToU64 (ab 0 + 1816#64) .full w0 ∗ ptsToU64 (ab 0 + 1824#64) .full w1 ∗
            ptsToU64 (ab 0 + 1832#64) .full w2 ∗ ptsTo (ab 0 + 1840#64) .full tail504 ∗
            ptsToUninit (ab 0 + 2344#64) 1752) ⊢ |==> ptsToUninit (ab 0 + 464#64) 3632 := by
          have h1 : ab 0 + 928#64 = (ab 0 + 464#64) + 464#64 := by rw [BitVec.add_assoc]; congr 1
          have h2 : ab 0 + 1456#64 = (ab 0 + 464#64) + 992#64 := by rw [BitVec.add_assoc]; congr 1
          have h3 : ab 0 + 1808#64 = (ab 0 + 464#64) + 1344#64 := by rw [BitVec.add_assoc]; congr 1
          have h4 : ab 0 + 1816#64 = (ab 0 + 464#64) + 1352#64 := by rw [BitVec.add_assoc]; congr 1
          have h5 : ab 0 + 1824#64 = (ab 0 + 464#64) + 1360#64 := by rw [BitVec.add_assoc]; congr 1
          have h6 : ab 0 + 1832#64 = (ab 0 + 464#64) + 1368#64 := by rw [BitVec.add_assoc]; congr 1
          have h7 : ab 0 + 1840#64 = (ab 0 + 464#64) + 1376#64 := by rw [BitVec.add_assoc]; congr 1
          have h8 : ab 0 + 2344#64 = (ab 0 + 464#64) + 1880#64 := by rw [BitVec.add_assoc]; congr 1
          rw [h1, h2, h3, h4, h5, h6, h7, h8]; prog_alloca_reclaim
        refine Entails.trans ?_
          (blk108_err_ok deps contracts ab outPtr selfPtr w0 w1 w2
            (.ct1Acknowledged s) err (MessageOwn msgPtr dqMsg msg)
            (LogFilterOff pl dqLog logVal) physAvail slotsAvail physAfter slotsAfter Rerr
            _ _ _ hout_bnd hpa' hsa' habLo habHi
            (LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3.reclaim_self_after_drop
              selfPtr 11#64 528 392 tail392 htail392 (by omega))
            hpackErr)
        conv_lhs => simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ptsTo_leBytes64_eq_u64,
          BitVec.add_assoc, BitVec.reduceAdd]
        sep_perm
    | ok res =>
      cases res with
      | stillReceiving s' =>
        dsimp only [Ct1AckRecvEkResOwn]
        conv_lhs => simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right,
          sepConj_assoc]
        refine sepExists_elim fun tail8 => ?_
        conv_lhs => simp only [sepConj_assoc, sepConj_pure_pull, sepConj_pure_pull_end]
        refine pure_sepConj_elim_left fun ⟨_, htail8, _⟩ => ?_
        sep_rw [open_ct1AcknowledgedOwn m.Block s' (ab 0 + 1808#64)]
        conv_lhs => simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right,
          sepConj_assoc]
        refine sepExists_elim fun bs528' => sepExists_elim fun H528' => ?_
        refine pure_sepConj_elim_left fun ⟨hbs528'_len, hcap', _hep', h528'_rec⟩ => ?_
        have h536_eq : (ptsTo (ab 0 + 1808#64) .full bs528' ∗ ptsTo (ab 0 + 2336#64) .full tail8) ⊢
            ptsTo (ab 0 + 1808#64) .full (bs528' ++ tail8) := by
          rw [ptsTo_append (by simp [hbs528'_len, htail8])]
          rw [hbs528'_len]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          exact Entails.rfl
        sep_rw [h536_eq]
        generalize hbs536_def : bs528' ++ tail8 = bs536
        have hbs536_len : bs536.length = 536 := by
          rw [← hbs536_def]; simp [hbs528'_len, htail8]
        sep_rw [ptsTo_full_eq_halves (ab 0 + 1808#64) bs536]
        have hlo := ptsTo_split_cells536_lo (ab 0 + 1808#64) (.own AtomSep.Qp.half) bs536 hbs536_len
        have hhi := ptsTo_split_cells536_hi (ab 0 + 1808#64) (.own AtomSep.Qp.half) bs536 hbs536_len
        simp only [ptsToCells, cells536LoWidths, cells536HiWidths, Nat.reduceAdd,
          BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at hlo hhi
        sep_rw [hlo]
        sep_rw [hhi]
        clear hlo hhi
        prog_alloca_split (ab 0 + 8#64) into
          [152, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8, 8, 8, 8, 464]
        prog_alloca_split (ab 0 + 2344#64) into [1256, 16, 8, 8, 16, 448]
        conv_lhs => simp only [BitVec.add_assoc, BitVec.reduceAdd]
        prog_steps_block
        have hw0 : word64OfBytesLE bs536 0 = word64OfBytesLE bs528' 0 := by
          rw [← hbs536_def,
            ← LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3.word64_take0 (bs528' ++ tail8) 528 0 (by omega),
            List.take_left' (by omega)]
        have hne_m2 : (word64OfBytesLE bs536 0 + 2#64 == 0#64) = false := by
          rw [hw0]
          cases h : (word64OfBytesLE bs528' 0 + 2#64 == 0#64) with
          | false => rfl
          | true =>
            have h1 := congrArg BitVec.toNat (beq_iff_eq.mp h)
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at h1
            omega
        conv_rhs => arg 1; simp [hne_m2]
        rw [ite_false]
        prog_enter
        prog_steps_block
        prog_steps_block
        prog_enter
        prog_steps_block
        have hne_m1 : (word64OfBytesLE bs536 0 + 1#64 == 0#64) = false := by
          rw [hw0]
          cases h : (word64OfBytesLE bs528' 0 + 1#64 == 0#64) with
          | false => rfl
          | true =>
            have h1 := congrArg BitVec.toNat (beq_iff_eq.mp h)
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at h1
            omega
        conv_rhs => arg 1; simp [hne_m1]
        rw [ite_false]
        prog_alloca_split (ab 0 + 464#64) into [16, 32, 8, 8, 16, 8, 352, 8, 16]
        conv_lhs => simp only [BitVec.add_assoc, BitVec.reduceAdd]
        prog_enter
        prog_steps_block
        conv_lhs => simp only [ProofLib.V4.Tactics.val_encodeLE_w64,
          ProofLib.V4.Tactics.val_encodeLE_w128, ptsTo_leBytes64_eq_u64]
        conv_rhs => simp only [BitVec.or_self]
        prog_materialize (ab 0 + 464#64)
        intro b432 hb432
        prog_materialize (ab 0 + 480#64)
        intro b448 hb448
        prog_materialize (ab 0 + 512#64)
        intro b480 hb480
        prog_materialize (ab 0 + 552#64)
        intro rem352 hrem352
        sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 512#64) b480 hb480]
        sep_rw [join_b528_560 (ab 0) (word128OfBytesLE bs536 504)
          (word64OfBytesLE bs536 520) rem352 hrem352]
        refine Entails.trans ?_
          (epilogue_174_finish_ok deps contracts ab hab outPtr selfPtr
            (word64OfBytesLE bs536 496) (word64OfBytesLE bs536 16) 11#64 (word64OfBytesLE bs536 0)
            (word64OfBytesLE bs536 24) (word64OfBytesLE bs536 48)
            (word64OfBytesLE bs536 96) (word64OfBytesLE bs536 120)
            (word64OfBytesLE bs536 464) (word64OfBytesLE bs536 472) 18446744073709551615#64
            (word128OfBytesLE bs536 32) (word128OfBytesLE bs536 56) (word128OfBytesLE bs536 80)
            (word128OfBytesLE bs536 104) (word128OfBytesLE bs536 128) (word128OfBytesLE bs536 144)
            (word128OfBytesLE bs536 160) (word128OfBytesLE bs536 176) (word128OfBytesLE bs536 192)
            (word128OfBytesLE bs536 208) (word128OfBytesLE bs536 224) (word128OfBytesLE bs536 240)
            (word128OfBytesLE bs536 256) (word128OfBytesLE bs536 272) (word128OfBytesLE bs536 288)
            (word128OfBytesLE bs536 304) (word128OfBytesLE bs536 320) (word128OfBytesLE bs536 336)
            (word128OfBytesLE bs536 352) (word128OfBytesLE bs536 368) (word128OfBytesLE bs536 384)
            (word128OfBytesLE bs536 400) (word128OfBytesLE bs536 416) (word128OfBytesLE bs536 432)
            (word64OfBytesLE bs536 456) (word64OfBytesLE bs536 72)
            (word64OfBytesLE bs536 448) (word64OfBytesLE bs536 8) (word64OfBytesLE b480 0)
            b432 b448
            (leBytes128 (word128OfBytesLE bs536 504) ++
              (leBytes64 (word64OfBytesLE bs536 520) ++ rem352))
            (leBytes128 (word128OfBytesLE bs536 480))
            (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 152 ∗ ptsToUninit (ab 0 + 160#64) 16 ∗
              ptsTo (ab 0 + 176#64) .full (leBytes128 (word128OfBytesLE bs536 176)) ∗
              ptsTo (ab 0 + 192#64) .full (leBytes128 (word128OfBytesLE bs536 160)) ∗
              ptsTo (ab 0 + 208#64) .full (leBytes128 (word128OfBytesLE bs536 144)) ∗
              ptsTo (ab 0 + 224#64) .full (leBytes128 (word128OfBytesLE bs536 128)) ∗
              ptsTo (ab 0 + 240#64) .full (leBytes128 (word128OfBytesLE bs536 104)) ∗
              ptsTo (ab 0 + 256#64) .full (leBytes128 (word128OfBytesLE bs536 80)) ∗
              ptsTo (ab 0 + 272#64) .full (leBytes128 (word128OfBytesLE bs536 56)) ∗
              ptsTo (ab 0 + 288#64) .full (leBytes128 (word128OfBytesLE bs536 296)) ∗
              ptsTo (ab 0 + 304#64) .full (leBytes128 (word128OfBytesLE bs536 312)) ∗
              ptsTo (ab 0 + 320#64) .full (leBytes128 (word128OfBytesLE bs536 264)) ∗
              ptsTo (ab 0 + 336#64) .full (leBytes128 (word128OfBytesLE bs536 280)) ∗
              ptsTo (ab 0 + 352#64) .full (leBytes128 (word128OfBytesLE bs536 248)) ∗
              ptsTo (ab 0 + 368#64) .full (leBytes128 (word128OfBytesLE bs536 232)) ∗
              ptsTo (ab 0 + 384#64) .full (leBytes128 (word128OfBytesLE bs536 216)) ∗
              ptsTo (ab 0 + 400#64) .full (leBytes128 (word128OfBytesLE bs536 200)) ∗
              ptsTo (ab 0 + 416#64) .full (leBytes128 (word128OfBytesLE bs536 32)))
            (ptsTo (ab 0 + 928#64) .full bs528 ∗ ptsToUninit (ab 0 + 1456#64) 352 ∗
              ptsToCells (ab 0 + 1808#64) (.own AtomSep.Qp.half) bs536 0 cells536LoWidths ∗
              ptsToCells (ab 0 + 1808#64) (.own AtomSep.Qp.half) bs536 0 cells536HiWidths ∗
              ptsToUninit (ab 0 + 2344#64) 1256 ∗
              ptsTo (ab 0 + 3600#64) .full (leBytes128 (word128OfBytesLE bs536 504)) ∗
              ptsTo (ab 0 + 3616#64) .full (leBytes64 (word64OfBytesLE bs536 520)) ∗
              ptsToUninit (ab 0 + 3624#64) 8 ∗
              ptsTo (ab 0 + 3632#64) .full (leBytes128 (word128OfBytesLE bs536 480)) ∗
              ptsToUninit (ab 0 + 3648#64) 448)
            (ptsToU64 selfPtr .full 11#64 ∗ ptsToUninit (selfPtr + 8#64) 528 ∗
              ptsTo (selfPtr + 0x218#64) .full tail392)
            (.ct1Acknowledged s) (.ok { key := none, state := .ct1Acknowledged s' })
            H528' (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
            physAvail slotsAvail physAfter slotsAfter hout_bnd hb432 hb448 (by simp [hrem352])
            (by simp) hpa' hsa'
            (reclaim_abLo_ct1Ack80 ab _ (bupd_intro _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
            (reclaim_abHi_ct1Ack80 ab bs528 bs536 _ _ _ hbs528_len hbs536_len)
            (LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3.reclaim_self_after_drop
              selfPtr 11#64 528 392 tail392 htail392 (by omega))
            ?_)
        · conv_rhs => simp only [ptsToCells, cells536LoWidths, cells536HiWidths, Nat.reduceAdd,
            BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
          conv_rhs => simp only [ptsTo_leBytes64_eq_u64]
          sep_perm
        · have htk528 : List.take 528 bs536 = bs528' := by
            rw [← hbs536_def]; exact List.take_left' (by omega)
          simpa only [epilogueSliceBytes, Nat.zero_add] using
            pack_ct1Ack_result m.Block outPtr (word64OfBytesLE b480 0) s' bs536 bs528'
              b432 b448 rem352 H528' hout_bnd (by omega) hbs528'_len hb432 hb448 hrem352
              htk528 h528'_rec
      | done ct2s =>
        dsimp only [Ct1AckRecvEkResOwn]
        conv_lhs => simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right,
          sepConj_assoc]
        refine sepExists_elim fun tail72 => ?_
        conv_lhs => simp only [sepConj_assoc, sepConj_pure_pull, sepConj_pure_pull_end]
        refine pure_sepConj_elim_left fun ⟨_, htail72⟩ => ?_
        conv_lhs => simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_rw [relocatable_chunkedCt2SampledOwn m.Block ct2s (ab 0 + 1816#64)
          (hab_ab_bnd hab 1816 0x1c8 (by omega))]
        conv_lhs => simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right,
          sepConj_assoc]
        refine sepExists_elim fun bs456 => sepExists_elim fun Hct2s => ?_
        refine pure_sepConj_elim_left fun ⟨hbs456_len, hct2s_rec⟩ => ?_
        have hjoinDone := join_niche_456_tail (ab 0 + 1808#64) bs456 tail72 hbs456_len (by omega)
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoinDone
        sep_rw [hjoinDone]
        generalize hbsDone_def : leBytes64 vecNoneNicheWord ++ (bs456 ++ tail72) = bsDone
        have hbsDone_len : bsDone.length = 536 := by
          rw [← hbsDone_def]; simp [hbs456_len, htail72]
        have h32 := LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.ptsTo_take_drop_eq
          (ab 0 + 1808#64) .full bsDone 32 (by omega) (by omega)
        have hcells32 := ptsTo_eq_ptsToCells (ab 0 + 1808#64) .full bsDone [8, 8, 8, 8] 0
          (by decide) (by simp [hbsDone_len]) (by decide)
        simp only [List.sum_cons, List.sum_nil, Nat.reduceAdd, List.drop_zero, BitVec.add_zero,
          ptsToCells, BitVec.add_assoc, BitVec.reduceAdd] at hcells32
        rw [hcells32] at h32
        simp only [sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd] at h32
        sep_rw [h32]
        prog_alloca_split (ab 0 + 8#64) into [448, 8, 464]
        conv_lhs => simp only [BitVec.add_assoc, BitVec.reduceAdd]
        prog_steps_block
        have hw0 : word64OfBytesLE bsDone 0 = vecNoneNicheWord := by
          rw [← hbsDone_def]; exact word64_niche_prefix _
        conv_rhs => arg 1; simp [hw0, vecNoneNicheWord]
        rw [ite_false]
        refine Entails.trans ?_
          (ct1Ack_blk81_done deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
            s msg ct2s physAvail slotsAvail physAfter slotsAfter bs528 tail392 bs456 tail72 bsDone
            Hct2s hout_bnd hbs528_len htail392 hbs456_len hbsDone_def hbsDone_len
            hpa' hsa' hct2s_rec hw0)
        sep_rw [h32.symm]
        conv_lhs => simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ptsTo_leBytes64_eq_u64]
        sep_perm

end

/-- Arm 9 (`Ct1Acknowledged`): `States::recv` via ProofLib V5. -/
theorem arm_ct1Acknowledged_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (hwf : StatesWf (.ct1Acknowledged s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Acknowledged s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.ct1Acknowledged s))
        (statesRecvSlotsNeed deps contracts (.ct1Acknowledged s))
        (statesRecvStackNeed deps contracts)) := by
  v5_statesRecv_lift deps, contracts, hctx, hpl,
    spqrStatesRecv_ccTable, spqrStatesRecv_hints, spqrStatesRecv_l1, statesRecvL2,
    spqrStatesRecv_atom_ok
  intro ab x0 x1 x2 v0 v1 v2 v3 hab
  dsimp only [statesRecvSpec]
  conv_lhs => simp only [sepConj_assoc, sepConj_pure_pull, sepConj_pure_pull_end]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hout_nn, hout_al, hout_bnd, hself_nn, hself_al,
    hself_bnd, hmsg_nn, hmsg_al, hmsg_bnd, hnp, hphys, hslots⟩ => ?_
  subst x0 x1 x2
  dsimp only [StatesOwn]
  conv_lhs => simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun tail392 => ?_
  conv_lhs => simp only [sepConj_assoc, sepConj_pure_pull, sepConj_pure_pull_end]
  refine pure_sepConj_elim_left fun ⟨_htail_bnd, htail392⟩ => ?_
  sep_rw [show (UnchunkedCt1SentOwn m.Block (selfPtr + 8#64) .full s.uc ∗
      PolyDecoderOwn m.Block (selfPtr + 0x88#64) .full s.receiving_ek) ⊢
      UnchunkedCt1SentOwn m.Block (selfPtr + 8#64) .full s.uc ∗
      PolyDecoderOwn m.Block (selfPtr + 8#64 + 0x80#64) .full s.receiving_ek by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl]
  sep_rw [open_ct1AcknowledgedOwn m.Block s (selfPtr + 8#64)]
  conv_lhs => simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun bs528 => sepExists_elim fun H528 => ?_
  conv_lhs => simp only [sepConj_assoc, sepConj_pure_pull, sepConj_pure_pull_end]
  refine pure_sepConj_elim_left fun ⟨hbs528_len, _hcap_self, hepoch_self, h528_rec⟩ => ?_
  have _hjt_len := LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.statesRecvJtAtom_bytes_len
  sep_rw [LibsignalBinary.Proofs.Spqr.RelocOwn.ptsToUninit_split2 (ab 0) 8 4088 (by omega)]
  prog_enter
  prog_steps
  rw [show arm64V4Arch.symAddr (statesRecvEnvCtx deps contracts spqrStatesRecv_ccTable ab) 0 =
        pl.atomAddr statesRecvJtAtom.id from rfl,
      show (9#64 : BitVec 64) <<< 1 = 18#64 by decide]
  sep_rw [LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3.ptsTo_discarded_subslice
    (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes 18 2 (by omega) (by omega)]
  have hjt9 : List.take 2 (List.drop 18 statesRecvJtAtom.bytes) = [0x58#8, 0x00#8] := by decide
  rw [hjt9]
  prog_load
  rw [show ProofLib.V4.Val.decodeLE .w16 [0x58#8, 0x00#8] = .int .w16 0x0058#16 by decide]
  prog_steps
  sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
  sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id + 18#64) [0x58#8, 0x00#8]]
  sep_rw [messageOwn_eq_split msgPtr dqMsg msg]
  refine pure_sepConj_elim_left fun _ => ?_
  prog_alloca_split (ab 0 + 8#64) into [920, 528, 2640]
  conv_lhs => simp only [BitVec.add_assoc, BitVec.reduceAdd]
  apply wpOps_call_memcpy .full (ab 0 + 928#64) (selfPtr + 8#64) 528 bs528 hbs528_len
    (hab_ab_bnd hab 928 528 (by omega))
    (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 528) (by omega))
  · rfl
  · sep_frame; exact Entails.rfl
  · prog_steps
    rw [bv64_add_split (ab 0) (k1 := 928#64) (k2 := 120#64) (k3 := 1048#64) (by decide)]
    prog_steps
    rw [val_decodeLE_w64_slice bs528 120, hepoch_self]
    by_cases heq : msg.epoch = s.uc.epoch
    · conv_rhs => arg 1; simp [ProofLib.V4.Val.ty, ProofLib.V4.Val.asInt,
        ProofLib.V4.Val.asBool, heq, ule_true_of_le (Nat.le_refl _)]
      rw [ite_true]
      have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      by_cases hek : (∃ c, msg.payload = .ek c) ∨ (∃ c, msg.payload = .ekCt1Ack c)
      · have hdoEk : ∀ (c : CryptoVerification.LibsignalSpqrV1.Chunk) (mtag : BitVec 8)
            (hpay_ok : (msg.payload = .ek c ∧ mtag = 2#8) ∨ (msg.payload = .ekCt1Ack c ∧ mtag = 3#8)),
            (ptsTo (ab 0 + 928#64) .full bs528 ∗ ptsTo (selfPtr + 8#64) .full bs528 ∗
             ptsToU64 msgPtr dqMsg msg.epoch ∗ MessagePayloadOwn msgPtr dqMsg msg.payload ∗
             ptsTo (pl.atomAddr statesRecvJtAtom.id + 18#64) .discarded [88#8, 0#8] ∗
             ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 920 ∗
             ptsToUninit (ab 0 + 1456#64) 2640 ∗ H528 ∗
             ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
             ptsToUninit outPtr 960 ∗ ptsToU64 selfPtr .full 11#64 ∗
             ptsTo (selfPtr + 536#64) .full tail392 ∗ m.Heap physAvail slotsAvail ∗
             LogFilterOff pl dqLog logVal) ⊢
            ProofLib.V4.wpBlockTerm arm64V4Arch .erased
              (statesRecvEnvCtx deps contracts spqrStatesRecv_ccTable ab) {} statesRecvL2 ab
              (statesRecvIrPost deps contracts ab outPtr selfPtr (.ct1Acknowledged s)
                (States.recv K (.ct1Acknowledged s) msg) (MessageOwn msgPtr dqMsg msg)
                (LogFilterOff pl dqLog logVal) physAvail slotsAvail)
              (statesRecvTailPost deps contracts outPtr selfPtr (.ct1Acknowledged s)
                (States.recv K (.ct1Acknowledged s) msg) (MessageOwn msgPtr dqMsg msg)
                (LogFilterOff pl dqLog logVal) physAvail slotsAvail)
              (fun o _ => onExit o) 79
              [.int .w64 msg.epoch, .int .w64 outPtr, .int .w64 selfPtr, .int .w64 msgPtr,
               .int .w64 (ab 0 + 2072#64), .int .w64 (ab 0 + 1808#64),
               .int .w64 (ab 0 + 928#64), .int .w64 s.uc.epoch] := by
          intro c mtag hpay_ok
          have hpay_split : MessagePayloadOwn msgPtr dqMsg msg.payload ⊢
              ∃ₛ p0, ∃ₛ p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
                ptsToU8 (msgPtr + 8#64) dqMsg mtag ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
                ChunkOwn (msgPtr + 10#64) dqMsg c ∗ ptsTo (msgPtr + 44#64) dqMsg p1 := by
            rcases hpay_ok with ⟨hpay, rfl⟩ | ⟨hpay, rfl⟩ <;> (rw [hpay]; exact Entails.rfl)
          sep_rw [hpay_split]
          conv_lhs => simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right,
            sepConj_assoc]
          refine sepExists_elim fun p0 => sepExists_elim fun p1 => ?_
          refine pure_sepConj_elim_left fun ⟨hp0, hp1⟩ => ?_
          have hmtag_eq : (BitVec.setWidth 32 mtag &&& 6#32) = 2#32 := by
            rcases hpay_ok with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
          prog_enter
          prog_steps_block
          conv_rhs => arg 1; simp [hmtag_eq]
          rw [ite_false]
          have hrecv_unfold : States.recv K (.ct1Acknowledged s) msg =
              match s.recv_ek_chunk K msg.epoch c with
              | .error e => .error e
              | .ok (.stillReceiving s') => .ok { key := none, state := .ct1Acknowledged s' }
              | .ok (.done ct2s) => .ok { key := none, state := .ct2Sampled ct2s } := by
            rcases hpay_ok with ⟨hpay, _⟩ | ⟨hpay, _⟩ <;> (
              unfold States.recv
              dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.epoch]
              simp only [hgt_f, hlt_f, hpay, ↓reduceIte, Bind.bind, Except.bind]
              cases s.recv_ek_chunk K msg.epoch c with
              | error _ => rfl
              | ok r => cases r with | stillReceiving _ => rfl | done _ => rfl)
          have hmsg_close := messageOwn_close_chunk msgPtr dqMsg msg mtag c p0 p1 hmsg_bnd hp0 hp1
            (by rcases hpay_ok with h | h; exact .inr (.inl h); exact .inr (.inr (.inl h)))
          refine Entails.trans ?_
            (ct1Ack_blk80_ek deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal s msg c
              mtag physAvail slotsAvail bs528 tail392 p0 p1 H528 hout_bnd hself_bnd hmsg_bnd
              hself_al hwf hphys hslots hnp hbs528_len htail392 h528_rec hmsg_close hrecv_unfold)
          conv_lhs => simp only [ptsTo_leBytes64_eq_u64, BitVec.add_assoc, BitVec.reduceAdd]
          sep_perm
        rcases hek with ⟨c, h⟩ | ⟨c, h⟩
        · exact Entails.trans (by sep_perm) (hdoEk c 2#8 (Or.inl ⟨h, rfl⟩))
        · exact Entails.trans (by sep_perm) (hdoEk c 3#8 (Or.inr ⟨h, rfl⟩))
      · have hne_ek : ∀ c, msg.payload ≠ .ek c := fun c h => hek (Or.inl ⟨c, h⟩)
        have hne_eka : ∀ c, msg.payload ≠ .ekCt1Ack c := fun c h => hek (Or.inr ⟨c, h⟩)
        sep_rw [messageOwn_of_split msgPtr dqMsg msg hmsg_bnd]
        sep_rw [messageOwn_open_tag_ne msgPtr dqMsg msg
          (fun t => (BitVec.setWidth 32 t &&& 6#32) ≠ 2#32)
          (by cases h : msg.payload <;> simp_all)]
        conv_lhs => simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right,
          sepConj_assoc]
        refine sepExists_elim fun mtag => sepExists_elim fun Rmsg => ?_
        refine pure_sepConj_elim_left fun ⟨hmtag_ne, hmtag_close⟩ => ?_
        prog_enter
        prog_steps_block
        conv_rhs => arg 1; simp [hmtag_ne]
        rw [ite_true]
        sep_rw [hmtag_close]
        have hr : States.recv K (.ct1Acknowledged s) msg =
            .ok { key := none, state := .ct1Acknowledged s } := by
          cases h : msg.payload <;>
            simp_all [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.epoch]
        refine Entails.trans ?_
          (ct1Ack_blk84_unchanged deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
            s msg physAvail slotsAvail bs528 tail392 H528 hout_bnd hbs528_len htail392 hepoch_self
            h528_rec hr)
        conv_lhs => simp only [ptsTo_leBytes64_eq_u64, BitVec.add_assoc, BitVec.reduceAdd]
        sep_perm
    · by_cases hlt : msg.epoch.toNat < s.uc.epoch.toNat
      · conv_rhs => arg 1; simp [ProofLib.V4.Val.ty, ProofLib.V4.Val.asInt,
          ProofLib.V4.Val.asBool, ule_false_of_gt hlt]
        rw [ite_false]
        conv_rhs => arg 11; simp [ProofLib.V4.Val.ty, ProofLib.V4.Val.asInt,
          ProofLib.V4.Val.asBool, ProofLib.V4.W.bits, ule_false_of_gt hlt]
        prog_enter
        prog_steps_block
        sep_rw [messageOwn_of_split msgPtr dqMsg msg hmsg_bnd]
        have hr : States.recv K (.ct1Acknowledged s) msg =
            .ok { key := none, state := .ct1Acknowledged s } := by
          have hlt_bv : msg.epoch < s.uc.epoch := by simp [BitVec.lt_def, hlt]
          have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by simp [BitVec.lt_def]; omega
          simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.epoch,
            hgt_f, hlt_bv]
        refine Entails.trans ?_
          (ct1Ack_blk84_unchanged deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
            s msg physAvail slotsAvail bs528 tail392 H528 hout_bnd hbs528_len htail392 hepoch_self
            h528_rec hr)
        conv_lhs => simp only [ptsTo_leBytes64_eq_u64, BitVec.add_assoc, BitVec.reduceAdd]
        sep_perm
      · have hgt : s.uc.epoch.toNat < msg.epoch.toNat := by
          have hne : msg.epoch.toNat ≠ s.uc.epoch.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
          omega
        conv_rhs => arg 1; simp [ProofLib.V4.Val.ty, ProofLib.V4.Val.asInt,
          ProofLib.V4.Val.asBool, ule_true_of_le (by omega : s.uc.epoch.toNat ≤ msg.epoch.toNat),
          ule_false_of_gt hgt]
        rw [ite_false]
        conv_rhs => arg 11; simp [ProofLib.V4.Val.ty, ProofLib.V4.Val.asInt,
          ProofLib.V4.Val.asBool, ProofLib.V4.W.bits,
          ule_true_of_le (by omega : s.uc.epoch.toNat ≤ msg.epoch.toNat), ule_false_of_gt hgt]
        prog_enter
        prog_steps_block
        sep_rw [messageOwn_of_split msgPtr dqMsg msg hmsg_bnd]
        have hgt_bv : msg.epoch > s.uc.epoch := by simp [BitVec.lt_def]; omega
        have hr : States.recv K (.ct1Acknowledged s) msg =
            .error (.err (.epochOutOfRange msg.epoch)) := by
          simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.epoch,
            hgt_bv]
        refine Entails.trans ?_
          (ct1Ack_blk11_err deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
            s msg physAvail slotsAvail bs528 H528
            (ptsToU64 selfPtr .full 11#64 ∗ ptsTo (selfPtr + 8#64) .full bs528 ∗
              ptsTo (selfPtr + 0x218#64) .full tail392)
            hout_bnd h528_rec
            (reclaim_self_tag_bs_tail selfPtr 11#64 528 392 bs528 tail392 hbs528_len htail392 (by omega))
            hr)
        conv_lhs => simp only [ptsTo_leBytes64_eq_u64, BitVec.add_assoc, BitVec.reduceAdd]
        sep_perm

end LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSendCt
