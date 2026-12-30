/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.ProtoPB
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDropBase
public import LibsignalBinary.Proofs.Spqr.ProtoDropPb -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDropStates -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDropInner -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 Runtime `Chunked`, `States`, & `PqRatchetState` Drop Glues (`ProtoDrop`)

Completes all 22 `pqrpb` and `States` `0-sorry` `AbiCallOk` (`StatesDefs.dropGlueSpec`) contracts
in `LibsignalBinary`:
`spqr::v1::chunked::*` (5 atoms), `States` (`0x3a0` B), and `pqrpb::PqRatchetState` (`0x160` B),
plus public re-exports of `ProtoDropStates`, `ProtoDropPb`, and `ProtoDropInner`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDrop

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Entails MachineRegs Dfrac CalleeSavedPreserved emp
  ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches emp_sepConj sepConj_assoc
  sepConj_mono_left pure_sepConj_intro_left sepExists_intro sepExists_sepConj_left bupd_frame_r pers_dup)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.LibsignalSession (ShaCompress)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (PolyEncoder PqRatchetState States V1State spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn
  PolyEncoderOwn PolyDecoderOwn ChainPBOwn OptChainPBOwn VersionNegotiationPBOwn OptVersionNegotiationPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word nicheMinus3Word OptProtoAuthenticatorOwn
  OptPolyEncoderPBOwn OptPolyDecoderPBOwn UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
  ChunkedCt1SampledPBOwn V1StatePBOwn OptPqRatchetInnerPBOwn PqRatchetStatePBOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (PolyEncoderTag64Own UnchunkedKeysUnsampledOwn
  UnchunkedHeaderSentOwn UnchunkedEkSentOwn UnchunkedEkSentCt1ReceivedOwn UnchunkedNoHeaderReceivedOwn
  UnchunkedHeaderReceivedOwn UnchunkedCt1SentEkReceivedOwn UnchunkedCt2SentOwn ChunkedHeaderSentOwn
  ChunkedCt1ReceivedOwn ChunkedEkSentCt1ReceivedOwn ChunkedEkReceivedCt1SampledOwn ChunkedCt2SampledOwn
  StatesOwn dropGlueSpec)
open LibsignalBinary.Proofs.Spqr.ProtoDropBase (dropGluePqRatchetStatePbAtom dropGlueChunkedCt2SampledAtom
  dropGlueChunkedEkReceivedCt1SampledAtom dropGlueChunkedHeaderSentAtom dropGlueChunkedCt1ReceivedAtom
  dropGlueChunkedEkSentCt1ReceivedAtom dropGlueStatesAtom dropGlueStatesJtAtom ProtoDropPlacement
  ProtoDropCodeCtx dealloc_no_refund_ok dropGlueFixedSpec dropGlue_of_fixed fixed_of_dropGlue
  reaches_with_roData cap_ofNat64_eq_zero_iff ofNat64_add_k_ne_zero callee_saved_regs_eq cs_trans)
open LibsignalBinary.Proofs.Spqr.ProtoDropPb (DeallocOk patchCsRegs cs_patched cs_step1 cs_call0
  cs_call1 join_cs reaches_join_pc addr_add_nat_add uninit_split2 uninit_split3 reaches_open_niche
  reaches_open_byteVec reaches_unpeek reaches_forget_ptsTo reaches_merge_uninit reaches_forget_u64
  reaches_forget_vecHdr24 reaches_forget_niche_tail reaches_forget_chainPb_shell uninit_of_optChainParamsPb
  drop_glue_slice_epoch_pb_fixed_ok drop_glue_slice_epoch_pb_empty_fixed_ok)
open LibsignalBinary.Proofs.Spqr.ProtoDropStates (polyEncoderOwn_to_flat16 polyDecoderOwn_to_flat16
  drop_glue_poly16_flat_fixed_ok drop_glue_sorted_set16_flat_fixed_ok drop_glue_poly16_ok
  drop_glue_point16_ok drop_glue_unchunked_ct1_sent_ok)
open LibsignalBinary.Proofs.Spqr.ProtoDropInner (reaches_congr_pc emp_right_elim discard_ptsTo_elim
  slt_pos_cap_one_false reaches_peek_byteVec drop_glue_v1_state_pb_ok)

/-! ## 1. Runtime `spqr::v1::chunked::*` Drop Glues (5 Atoms) -/

set_option hygiene false in
local macro "tail_poly_encoder" _totSN:term "," encPtr:term "," callArgPtr:term "," encVal:term "," callOff:num : tactic =>
  `(tactic| (
    rw [show (0x190 : Nat) = 8 + 0x180 + 8 from rfl, uninit_split3 ($encPtr) 8 0x180 8]
    refine Reaches.bupd_left
      (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ PolyEncoderOwn m.Block $encPtr .full $encVal ∗ _)
        (Entails.trans (sepConj_mono_left _ (polyEncoderOwn_to_flat16 m.Block $encPtr $encVal)) (bupd_frame_r _ _))) ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bss => ?_
    rw [sepConj_assoc]; refine Reaches.pure_left fun hbss16 => ?_
    sym_steps to $callOff; sym_stack_free
    (try rw [addr_add_nat_add rb0.x0 8 8])
    sym_call (drop_glue_poly16_flat_fixed_ok m $callArgPtr bss physAvail slotsAvail deallocSN hbss16 hpl hctx hdealloc)))
set_option hygiene false in
local macro "tail_poly_decoder" _totSN:term "," decPtr:term "," decVal:term "," callOff:num : tactic =>
  `(tactic| (
    rw [show (0x190 : Nat) = 0x180 + 16 from rfl, uninit_split2 ($decPtr) 0x180 16]
    refine Reaches.bupd_left
      (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ PolyDecoderOwn m.Block $decPtr .full $decVal ∗ _)
        (Entails.trans (sepConj_mono_left _ (polyDecoderOwn_to_flat16 m.Block $decPtr $decVal)) (bupd_frame_r _ _))) ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bss => ?_
    rw [sepConj_assoc]; refine Reaches.pure_left fun hbss16 => ?_
    sym_steps to $callOff; sym_stack_free
    sym_call (drop_glue_sorted_set16_flat_fixed_ok m $decPtr bss physAvail slotsAvail deallocSN hbss16 hpl hctx hdealloc)))

section RtChunked
variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

/-- Verified `AbiCallOk` (`dropGlueSpec`) for `spqr::v1::chunked::send_ct::Ct2Sampled` (`0x1c8 = 456` B). -/
theorem drop_glue_chunked_ct2_sampled_ok (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) : AbiCallOk onExit (pl.atomAddr dropGlueChunkedCt2SampledAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x1c8 (ChunkedCt2SampledOwn m.Block ptr .full s) physAvail slotsAvail (32 + deallocSN)) := by
  apply dropGlue_of_fixed
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueChunkedCt2SampledAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hv1 := hpl.ven_ch_ct2_samp 0x20 (by simp); have hv2 := hpl.ven_ch_ct2_samp 0x34 (by simp); have hv3 := hpl.ven_ch_ct2_samp 0x44 (by simp)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [dropGlueFixedSpec, dropGlueSpec, ChunkedCt2SampledOwn, UnchunkedCt2SentOwn, AuthenticatorOwn]
  sym_open_inv as ⟨hx0⟩; subst hx0; generalize henc : PolyEncoderOwn m.Block rb0.x0 .full s.sending_ct2 = encOwn
  rw [show (0x1c8 : Nat) = 0x190 + 56 from rfl, uninit_split2 rb0.x0 0x190 56]; sym_stack_alloc 32
  let rbFrame : MachineRegs := { rb0 with x19 := rb0.x0, x29 := rb0.sp - 32#64, sp := rb0.sp - 32#64 }
  forget_u64 ((rb0.x0 + 0x190#64) + 0x30#64), s.uc.epoch
  step_inline_vec dropGlueChunkedCt2SampledAtom, rbFrame, (rb0.x0 + 0x190#64), s.uc.auth.rootKey, 0x14, 0x20, 0x24
  step_inline_vec dropGlueChunkedCt2SampledAtom, rbFrame, ((rb0.x0 + 0x190#64) + 24#64), s.uc.auth.macKey, 0x28, 0x34, 0x38
  merge_uninit (rb0.x0 + 0x190#64), 24, 24; merge_uninit (rb0.x0 + 0x190#64), 48, 8; subst henc
  tail_poly_encoder (32 + deallocSN), rb0.x0, (rb0.x0 + 8#64), s.sending_ct2, 0x44

theorem drop_glue_chunked_enc_4vec_fixed_ok (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (enc : PolyEncoder) (v0 v1 v2 v3 : List (BitVec 8)) (epoch : BitVec 64)
    (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) : AbiCallOk onExit (pl.atomAddr dropGlueChunkedCt1ReceivedAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x1f8
        (⌜ptr.toNat + 0x1f8 ≤ 2 ^ 64⌝ ∗ PolyEncoderOwn m.Block ptr .full enc ∗
          SpqrByteVecOwn m.Block (ptr + 0x190#64) .full v0 ∗ SpqrByteVecOwn m.Block ((ptr + 0x190#64) + 24#64) .full v1 ∗
          SpqrByteVecOwn m.Block ((ptr + 0x190#64) + 0x30#64) .full v2 ∗
          SpqrByteVecOwn m.Block ((ptr + 0x190#64) + 0x48#64) .full v3 ∗ ptsToU64 ((ptr + 0x190#64) + 0x60#64) .full epoch)
        physAvail slotsAvail (32 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueChunkedCt1ReceivedAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hv1 := hpl.ven_ch_ct1_recv 0x20 (by simp); have hv2 := hpl.ven_ch_ct1_recv 0x34 (by simp)
  have hv3 := hpl.ven_ch_ct1_recv 0x48 (by simp); have hv4 := hpl.ven_ch_ct1_recv 0x5c (by simp); have hv5 := hpl.ven_ch_ct1_recv 0x6c (by simp)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueFixedSpec, dropGlueSpec]
  sym_open_inv as ⟨hx0⟩; subst hx0; generalize henc : PolyEncoderOwn m.Block rb0.x0 .full enc = encOwn
  rw [addr_add_nat_add rb0.x0 0x190 24, addr_add_nat_add rb0.x0 0x190 0x30,
      addr_add_nat_add rb0.x0 0x190 0x48, addr_add_nat_add rb0.x0 0x190 0x60]
  rw [show (0x1f8 : Nat) = 0x190 + 104 from rfl, uninit_split2 rb0.x0 0x190 104]; sym_stack_alloc 32
  let rbFrame : MachineRegs := { rb0 with x19 := rb0.x0, x29 := rb0.sp - 32#64, sp := rb0.sp - 32#64 }
  forget_u64 (rb0.x0 + 0x1f0#64), epoch
  step_inline_vec dropGlueChunkedCt1ReceivedAtom, rbFrame, (rb0.x0 + 0x190#64), v0, 0x14, 0x20, 0x24
  step_inline_vec dropGlueChunkedCt1ReceivedAtom, rbFrame, (rb0.x0 + 0x1a8#64), v1, 0x28, 0x34, 0x38
  step_inline_vec dropGlueChunkedCt1ReceivedAtom, rbFrame, (rb0.x0 + 0x1c0#64), v2, 0x3c, 0x48, 0x4c
  step_inline_vec dropGlueChunkedCt1ReceivedAtom, rbFrame, (rb0.x0 + 0x1d8#64), v3, 0x50, 0x5c, 0x60
  rw [← addr_add_nat_add rb0.x0 0x190 24, ← addr_add_nat_add rb0.x0 0x190 0x30,
      ← addr_add_nat_add rb0.x0 0x190 0x48, ← addr_add_nat_add rb0.x0 0x190 0x60]
  merge_uninit (rb0.x0 + 0x190#64), 24, 24; merge_uninit (rb0.x0 + 0x190#64), 48, 24
  merge_uninit (rb0.x0 + 0x190#64), 72, 24; merge_uninit (rb0.x0 + 0x190#64), 96, 8; subst henc
  tail_poly_encoder (32 + deallocSN), rb0.x0, (rb0.x0 + 8#64), enc, 0x6c

omit [SepPersistent ctx] in
private theorem dropGlueFixed_conseq_own (m : MallocngIface onExit pl) {entry : BitVec 64} {ptr : BitVec 64}
    {sz pa sa sn : Nat} {own1 own2 : SepProp} (hown : own2 ⊢ own1)
    (hok : AbiCallOk onExit entry ctx (dropGlueFixedSpec m.Heap ptr sz own1 pa sa sn)) :
    AbiCallOk onExit entry ctx (dropGlueFixedSpec m.Heap ptr sz own2 pa sa sn) :=
  AbiCallOk.conseq (spec := dropGlueFixedSpec m.Heap ptr sz own1 pa sa sn) (Nat.le_refl sn)
    (fun _ => AtomSep.sepConj_mono_right _ (sepConj_mono_left _ hown)) (fun _ _ => Entails.rfl) hok

/-- Verified `AbiCallOk` (`dropGlueSpec`) for `spqr::v1::chunked::send_ek::Ct1Received` (`0x1f8 = 504` B). -/
theorem drop_glue_chunked_ct1_received_ok (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) : AbiCallOk onExit (pl.atomAddr dropGlueChunkedCt1ReceivedAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x1f8 (ChunkedCt1ReceivedOwn m.Block ptr .full s) physAvail slotsAvail (32 + deallocSN)) := by
  apply dropGlue_of_fixed
  refine dropGlueFixed_conseq_own m ?_ (drop_glue_chunked_enc_4vec_fixed_ok m ptr s.sending_ek
    s.uc.auth.rootKey s.uc.auth.macKey s.uc.dk s.uc.ct1 s.uc.epoch physAvail slotsAvail deallocSN hpl hctx hdealloc)
  dsimp only [ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn, AuthenticatorOwn]
  apply AtomSep.pure_sepConj_elim_left; intro hbnd
  refine pure_sepConj_intro_left hbnd (AtomSep.sepConj_mono_right _ ?_)
  apply AtomSep.pure_sepConj_elim_left; intro _
  simp only [sepConj_assoc]; exact AtomSep.pure_sepConj_elim_left fun _ => Entails.rfl

set_option maxHeartbeats 350000 in
/-- Verified `AbiCallOk` (`dropGlueSpec`) for `spqr::v1::chunked::send_ct::EkReceivedCt1Sampled` (`0x210 = 528` B). -/
theorem drop_glue_chunked_ek_received_ct1_sampled_ok (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) : AbiCallOk onExit (pl.atomAddr dropGlueChunkedEkReceivedCt1SampledAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x210 (ChunkedEkReceivedCt1SampledOwn m.Block ptr .full s) physAvail slotsAvail (32 + deallocSN)) := by
  apply dropGlue_of_fixed
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueChunkedEkReceivedCt1SampledAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hv1 := hpl.ven_ch_ek_ct1_samp 0x20 (by simp); have hv2 := hpl.ven_ch_ek_ct1_samp 0x34 (by simp); have hv3 := hpl.ven_ch_ek_ct1_samp 0x48 (by simp)
  have hv4 := hpl.ven_ch_ek_ct1_samp 0x5c (by simp); have hv5 := hpl.ven_ch_ek_ct1_samp 0x70 (by simp); have hv6 := hpl.ven_ch_ek_ct1_samp 0x80 (by simp)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [dropGlueFixedSpec, dropGlueSpec, ChunkedEkReceivedCt1SampledOwn, UnchunkedCt1SentEkReceivedOwn, AuthenticatorOwn]
  sym_open_inv as ⟨hx0⟩; subst hx0; generalize henc : PolyEncoderOwn m.Block rb0.x0 .full s.sending_ct1 = encOwn
  rw [addr_add_nat_add rb0.x0 0x190 24, addr_add_nat_add rb0.x0 0x190 0x30, addr_add_nat_add rb0.x0 0x190 0x48,
      addr_add_nat_add rb0.x0 0x190 0x60, addr_add_nat_add rb0.x0 0x190 0x78]
  rw [show (0x210 : Nat) = 0x190 + 128 from rfl, uninit_split2 rb0.x0 0x190 128]; sym_stack_alloc 32
  let rbFrame : MachineRegs := { rb0 with x19 := rb0.x0, x29 := rb0.sp - 32#64, sp := rb0.sp - 32#64 }
  forget_u64 (rb0.x0 + 0x208#64), s.uc.epoch
  step_inline_vec dropGlueChunkedEkReceivedCt1SampledAtom, rbFrame, (rb0.x0 + 0x190#64), s.uc.auth.rootKey, 0x14, 0x20, 0x24
  step_inline_vec dropGlueChunkedEkReceivedCt1SampledAtom, rbFrame, (rb0.x0 + 0x1a8#64), s.uc.auth.macKey, 0x28, 0x34, 0x38
  step_inline_vec dropGlueChunkedEkReceivedCt1SampledAtom, rbFrame, (rb0.x0 + 0x1c0#64), s.uc.es, 0x3c, 0x48, 0x4c
  step_inline_vec dropGlueChunkedEkReceivedCt1SampledAtom, rbFrame, (rb0.x0 + 0x1d8#64), s.uc.ek, 0x50, 0x5c, 0x60
  step_inline_vec dropGlueChunkedEkReceivedCt1SampledAtom, rbFrame, (rb0.x0 + 0x1f0#64), s.uc.ct1, 0x64, 0x70, 0x74
  rw [← addr_add_nat_add rb0.x0 0x190 24, ← addr_add_nat_add rb0.x0 0x190 0x30, ← addr_add_nat_add rb0.x0 0x190 0x48,
      ← addr_add_nat_add rb0.x0 0x190 0x60, ← addr_add_nat_add rb0.x0 0x190 0x78]
  merge_uninit (rb0.x0 + 0x190#64), 24, 24; merge_uninit (rb0.x0 + 0x190#64), 48, 24
  merge_uninit (rb0.x0 + 0x190#64), 72, 24; merge_uninit (rb0.x0 + 0x190#64), 96, 24
  merge_uninit (rb0.x0 + 0x190#64), 120, 8; subst henc
  tail_poly_encoder (32 + deallocSN), rb0.x0, (rb0.x0 + 8#64), s.sending_ct1, 0x80

/-- Verified `AbiCallOk` (`dropGlueSpec`) for `spqr::v1::chunked::send_ek::EkSentCt1Received` (`0x1f8 = 504` B). -/
theorem drop_glue_chunked_ek_sent_ct1_received_ok (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) : AbiCallOk onExit (pl.atomAddr dropGlueChunkedEkSentCt1ReceivedAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x1f8 (ChunkedEkSentCt1ReceivedOwn m.Block ptr .full s) physAvail slotsAvail (32 + deallocSN)) := by
  apply dropGlue_of_fixed
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueChunkedEkSentCt1ReceivedAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hv1 := hpl.ven_ch_ek_ct1 0x20 (by simp); have hv2 := hpl.ven_ch_ek_ct1 0x34 (by simp)
  have hv3 := hpl.ven_ch_ek_ct1 0x48 (by simp); have hv4 := hpl.ven_ch_ek_ct1 0x5c (by simp); have hv5 := hpl.ven_ch_ek_ct1 0x6c (by simp)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [dropGlueFixedSpec, dropGlueSpec, ChunkedEkSentCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn, AuthenticatorOwn]
  sym_open_inv as ⟨hx0⟩; subst hx0; generalize hdec : PolyDecoderOwn m.Block (rb0.x0 + 0x68#64) .full s.receiving_ct2 = decOwn
  rw [show (0x1f8 : Nat) = 104 + 0x190 from rfl, uninit_split2 rb0.x0 104 0x190]; sym_stack_alloc 32
  let rbFrame : MachineRegs := { rb0 with x19 := rb0.x0, x29 := rb0.sp - 32#64, sp := rb0.sp - 32#64 }
  forget_u64 (rb0.x0 + 0x60#64), s.uc.epoch
  step_inline_vec dropGlueChunkedEkSentCt1ReceivedAtom, rbFrame, rb0.x0, s.uc.auth.rootKey, 0x14, 0x20, 0x24
  step_inline_vec dropGlueChunkedEkSentCt1ReceivedAtom, rbFrame, (rb0.x0 + 24#64), s.uc.auth.macKey, 0x28, 0x34, 0x38
  step_inline_vec dropGlueChunkedEkSentCt1ReceivedAtom, rbFrame, (rb0.x0 + 0x30#64), s.uc.dk, 0x3c, 0x48, 0x4c
  step_inline_vec dropGlueChunkedEkSentCt1ReceivedAtom, rbFrame, (rb0.x0 + 0x48#64), s.uc.ct1, 0x50, 0x5c, 0x60
  merge_uninit rb0.x0, 24, 24; merge_uninit rb0.x0, 48, 24; merge_uninit rb0.x0, 72, 24
  merge_uninit rb0.x0, 96, 8; subst hdec
  tail_poly_decoder (32 + deallocSN), (rb0.x0 + 0x68#64), s.receiving_ct2, 0x6c

/-- Verified `AbiCallOk` (`dropGlueSpec`) for `spqr::v1::chunked::send_ek::HeaderSent` (`0x370 = 880` B). -/
theorem drop_glue_chunked_header_sent_ok (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) : AbiCallOk onExit (pl.atomAddr dropGlueChunkedHeaderSentAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x370 (ChunkedHeaderSentOwn m.Block ptr .full s) physAvail slotsAvail (64 + deallocSN)) := by
  apply dropGlue_of_fixed
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueChunkedHeaderSentAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hv1 := hpl.ven_ch_hdr_sent 0x20 (by simp); have hv2 := hpl.ven_ch_hdr_sent 0x34 (by simp)
  have hv3 := hpl.ven_ch_hdr_sent 0x48 (by simp); have hv4 := hpl.ven_ch_hdr_sent 0x50 (by simp); have hv5 := hpl.ven_ch_hdr_sent 0x60 (by simp)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [dropGlueFixedSpec, dropGlueSpec, ChunkedHeaderSentOwn, UnchunkedEkSentOwn, AuthenticatorOwn]
  sym_open_inv as ⟨hx0⟩; subst hx0
  generalize henc : PolyEncoderOwn m.Block rb0.x0 .full s.sending_ek = encOwn
  generalize hdec : PolyDecoderOwn m.Block (rb0.x0 + 0x1e0#64) .full s.receiving_ct1 = decOwn
  rw [addr_add_nat_add rb0.x0 0x190 24, addr_add_nat_add rb0.x0 0x190 0x30, addr_add_nat_add rb0.x0 0x190 0x48]
  rw [show (0x370 : Nat) = 0x190 + 80 + 0x190 from rfl, uninit_split3 rb0.x0 0x190 80 0x190]; sym_stack_alloc 32
  let rbFrame : MachineRegs := { rb0 with x19 := rb0.x0, x29 := rb0.sp - 32#64, sp := rb0.sp - 32#64 }
  forget_u64 (rb0.x0 + 0x1d8#64), s.uc.epoch
  step_inline_vec dropGlueChunkedHeaderSentAtom, rbFrame, (rb0.x0 + 0x190#64), s.uc.auth.rootKey, 0x14, 0x20, 0x24
  step_inline_vec dropGlueChunkedHeaderSentAtom, rbFrame, (rb0.x0 + 0x1a8#64), s.uc.auth.macKey, 0x28, 0x34, 0x38
  step_inline_vec dropGlueChunkedHeaderSentAtom, rbFrame, (rb0.x0 + 0x1c0#64), s.uc.dk, 0x3c, 0x48, 0x4c
  rw [← addr_add_nat_add rb0.x0 0x190 24, ← addr_add_nat_add rb0.x0 0x190 0x30, ← addr_add_nat_add rb0.x0 0x190 0x48]
  merge_uninit (rb0.x0 + 0x190#64), 24, 24; merge_uninit (rb0.x0 + 0x190#64), 48, 24
  merge_uninit (rb0.x0 + 0x190#64), 72, 8; subst henc
  refine Reaches.bupd_left
    (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ PolyEncoderOwn m.Block rb0.x0 .full s.sending_ek ∗ _)
      (Entails.trans (sepConj_mono_left _ (polyEncoderOwn_to_flat16 m.Block rb0.x0 s.sending_ek)) (bupd_frame_r _ _))) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bss => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun hbss16 => ?_; sym_steps to 0x50
  sym_call (drop_glue_poly16_flat_fixed_ok m (rb0.x0 + 8#64) bss physAvail slotsAvail deallocSN hbss16 hpl hctx hdealloc)
  merge_uninit rb0.x0, 8, 384; merge_uninit rb0.x0, 392, 8; subst hdec
  tail_poly_decoder (64 + deallocSN), (rb0.x0 + 0x1e0#64), s.receiving_ct1, 0x60
end RtChunked

/-! ## 2. Top-Level `States` (`0x3a0` B) & `pqrpb::PqRatchetState` (`0x160` B) Drop Glues (2 Atoms) -/

set_option hygiene false in
local macro "step_states_jt" armOff:num : tactic =>
  `(tactic| (
    refine reaches_with_roData (by rw [pers_dup ctx]; sep_perm) hcode hro (fun _hctx_sub _hcode_ro _hro_bnd => ?_)
    sym_steps 14
    refine reaches_congr_pc (pc' := pl.atomAddr dropGlueStatesAtom.id + BitVec.ofNat 64 $armOff)
      (by (try rw [BitVec.add_assoc]); rfl) ?_
    clear _hctx_sub _hcode_ro _hro_bnd
    refine Reaches.mono_pre (by kill_ro_entails (pl.atomAddr dropGlueStatesJtAtom.id), dropGlueStatesJtAtom.bytes) ?_))
set_option hygiene false in
local macro "tail_states_arm" bodySz:num "," tailSz:num "," tagVal:term "," armOff:num "," callOff:num "," thmTerm:term : tactic =>
  `(tactic| (
    dsimp only [StatesOwn]; sym_open_inv
    rw [show (0x3a0 : Nat) = 8 + $bodySz + $tailSz from rfl, uninit_split3 rb0.x0 8 $bodySz $tailSz]
    step_states_jt $armOff; forget_u64 rb0.x0, $tagVal
    forget_pts (rb0.x0 + BitVec.ofNat 64 (8 + $bodySz)), $tailSz, ‹tail.length = $tailSz›
    sym_steps to $callOff; sym_stack_free; sym_call ($thmTerm)))
set_option hygiene false in
local macro "step_states_ct1_arm" tagVal:term "," s:ident "," arrCall:term : tactic =>
  `(tactic| (
    dsimp only; sym_open_inv
    generalize hdec : PolyDecoderOwn m.Block (rb0.x0 + 0x210#64) .full ($s).receiving_ek = decOwn
    step_states_jt 0xbc; forget_u64 rb0.x0, $tagVal
    forget_pts (rb0.x0 + 0x188#64), 4, (by simp); forget_pts (rb0.x0 + 0x18c#64), 4, ‹pad1.length = 4›; sym_steps to 0xc0
    sym_call (fixed_of_dropGlue m (drop_glue_unchunked_ct1_sent_ok m (rb0.x0 + 0x190#64) ($s).uc physAvail slotsAvail deallocSN hpl hctx hdealloc))
    sym_steps to 0xc8; sym_call ($arrCall)
    merge_uninit rb0.x0, 8, 384; merge_uninit rb0.x0, 392, 4; merge_uninit rb0.x0, 396, 4
    merge_uninit rb0.x0, 400, 128; subst hdec; tail_poly_decoder (64 + deallocSN), (rb0.x0 + 0x210#64), ($s).receiving_ek, 0xd8))

section StatesArms
variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

set_option maxHeartbeats 350000 in
private theorem states_dec_arms_fixed_ok (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F))
    (hcases : (∃ s, st = .noHeaderReceived s) ∨ (∃ s, st = .headerReceived s) ∨ (∃ s, st = .ct1Acknowledged s))
    (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl)
    (hctx : ctx ⊢ ProtoDropCodeCtx pl) (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropGlueStatesAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x3a0 (StatesOwn m.Block ptr .full st) physAvail slotsAvail (64 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueStatesAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hro : ctx ⊢ RODataAtomLoaded dropGlueStatesJtAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hv68 := hpl.ven_states 0x68 (by simp); have hv78 := hpl.ven_states 0x78 (by simp)
  have hvec := hpl.ven_states 0xec (by simp); have hv100 := hpl.ven_states 0x100 (by simp); have hv110 := hpl.ven_states 0x110 (by simp)
  have hv124 := hpl.ven_states 0x124 (by simp); have hv138 := hpl.ven_states 0x138 (by simp)
  have hv14c := hpl.ven_states 0x14c (by simp); have hv15c := hpl.ven_states 0x15c (by simp)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueFixedSpec, dropGlueSpec]
  sym_open_inv as ⟨hx0⟩; subst hx0; sym_stack_alloc 32; sym_steps to 0x0c
  let rbFrame : MachineRegs := { rb0 with x19 := rb0.x0, x29 := rb0.sp - 32#64, sp := rb0.sp - 32#64 }
  rcases hcases with ⟨s, rfl⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩
  · dsimp only [StatesOwn, UnchunkedNoHeaderReceivedOwn, AuthenticatorOwn]; sym_open_inv
    generalize hdec : PolyDecoderOwn m.Block (rb0.x0 + 0x40#64) .full s.receiving_hdr = decOwn
    rw [show (0x3a0 : Nat) = 64 + 0x190 + 464 from rfl, uninit_split3 rb0.x0 64 0x190 464]
    step_states_jt 0xdc; forget_u64 rb0.x0, 7#64; forget_u64 ((rb0.x0 + 8#64) + 0x30#64), s.uc.epoch
    forget_pts (rb0.x0 + 0x1d0#64), 464, ‹tail.length = 464›
    step_inline_vec dropGlueStatesAtom, rbFrame, (rb0.x0 + 8#64), s.uc.auth.rootKey, 0xe0, 0xec, 0xf0
    step_inline_vec dropGlueStatesAtom, rbFrame, ((rb0.x0 + 8#64) + 24#64), s.uc.auth.macKey, 0xf4, 0x100, 0x104
    merge_uninit (rb0.x0 + 8#64), 24, 24; merge_uninit (rb0.x0 + 8#64), 48, 8; merge_uninit rb0.x0, 8, 56; subst hdec
    tail_poly_decoder (64 + deallocSN), (rb0.x0 + 0x40#64), s.receiving_hdr, 0x110
  · dsimp only [StatesOwn, UnchunkedHeaderReceivedOwn, AuthenticatorOwn]; sym_open_inv
    generalize hdec : PolyDecoderOwn m.Block (rb0.x0 + 0x58#64) .full s.receiving_ek = decOwn
    rw [show (0x3a0 : Nat) = 88 + 0x190 + 440 from rfl, uninit_split3 rb0.x0 88 0x190 440]
    step_states_jt 0x114; forget_u64 rb0.x0, 8#64; forget_u64 ((rb0.x0 + 8#64) + 0x48#64), s.uc.epoch
    forget_pts (rb0.x0 + 0x1e8#64), 440, ‹tail.length = 440›
    step_inline_vec dropGlueStatesAtom, rbFrame, (rb0.x0 + 8#64), s.uc.auth.rootKey, 0x118, 0x124, 0x128
    step_inline_vec dropGlueStatesAtom, rbFrame, ((rb0.x0 + 8#64) + 24#64), s.uc.auth.macKey, 0x12c, 0x138, 0x13c
    step_inline_vec dropGlueStatesAtom, rbFrame, ((rb0.x0 + 8#64) + 0x30#64), s.uc.hdr, 0x140, 0x14c, 0x150
    merge_uninit (rb0.x0 + 8#64), 24, 24; merge_uninit (rb0.x0 + 8#64), 48, 24
    merge_uninit (rb0.x0 + 8#64), 72, 8; merge_uninit rb0.x0, 8, 80; subst hdec
    tail_poly_decoder (64 + deallocSN), (rb0.x0 + 0x58#64), s.receiving_ek, 0x15c
  · dsimp only [StatesOwn]; sym_open_inv
    generalize hdec : PolyDecoderOwn m.Block (rb0.x0 + 0x88#64) .full s.receiving_ek = decOwn
    rw [show (0x3a0 : Nat) = 136 + 0x190 + 392 from rfl, uninit_split3 rb0.x0 136 0x190 392]
    step_states_jt 0x64; forget_u64 rb0.x0, 11#64; forget_pts (rb0.x0 + 0x218#64), 392, ‹tail.length = 392›; sym_steps to 0x68
    sym_call (fixed_of_dropGlue m (drop_glue_unchunked_ct1_sent_ok m (rb0.x0 + 8#64) s.uc physAvail slotsAvail deallocSN hpl hctx hdealloc))
    merge_uninit rb0.x0, 8, 128; subst hdec; tail_poly_decoder (64 + deallocSN), (rb0.x0 + 0x88#64), s.receiving_ek, 0x78

set_option maxHeartbeats 350000 in
private theorem states_ct1_ct2_fixed_ok (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F))
    (hcases : (∃ s, st = .keysUnsampled s) ∨ (∃ s, st = .ct1Sampled s) ∨ (∃ s, st = .ct2Sampled s))
    (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl)
    (hctx : ctx ⊢ ProtoDropCodeCtx pl) (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropGlueStatesAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x3a0 (StatesOwn m.Block ptr .full st) physAvail slotsAvail (64 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueStatesAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hro : ctx ⊢ RODataAtomLoaded dropGlueStatesJtAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hv8c := hpl.ven_states 0x8c (by simp); have hva8 := hpl.ven_states 0xa8 (by simp)
  have hvc0 := hpl.ven_states 0xc0 (by simp); have hvc8 := hpl.ven_states 0xc8 (by simp); have hvd8 := hpl.ven_states 0xd8 (by simp)
  have hv170 := hpl.ven_states 0x170 (by simp); have hv184 := hpl.ven_states 0x184 (by simp); have hv194 := hpl.ven_states 0x194 (by simp)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueFixedSpec, dropGlueSpec]
  sym_open_inv as ⟨hx0⟩; subst hx0; sym_stack_alloc 32; sym_steps to 0x0c
  let rbFrame : MachineRegs := { rb0 with x19 := rb0.x0, x29 := rb0.sp - 32#64, sp := rb0.sp - 32#64 }
  rcases hcases with ⟨s, rfl⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩
  · dsimp only [StatesOwn, UnchunkedKeysUnsampledOwn, AuthenticatorOwn]; sym_open_inv
    rw [show (0x3a0 : Nat) = 8 + 56 + 864 from rfl, uninit_split3 rb0.x0 8 56 864]
    step_states_jt 0x7c; forget_u64 rb0.x0, 2#64; forget_u64 ((rb0.x0 + 8#64) + 0x30#64), s.uc.epoch
    forget_pts (rb0.x0 + 0x40#64), 864, ‹tail.length = 864›
    step_inline_vec dropGlueStatesAtom, rbFrame, (rb0.x0 + 8#64), s.uc.auth.rootKey, 0x80, 0x8c, 0x90
    refine reaches_open_byteVec ((rb0.x0 + 8#64) + 24#64) s.uc.auth.macKey (by sep_frame; exact Entails.rfl)
      fun cap_mk buf_mk hlen_mk hcap_mk _ _ => ?_
    sym_steps to 0x94; sym_branch hcbz_mk
    · rcases (cap_ofNat64_eq_zero_iff hcap_mk).mp hcbz_mk with rfl; simp only [ite_true]; sym_steps to 0x1b0; sym_stack_free
      forget_hdr24 ((rb0.x0 + 8#64) + 24#64); merge_uninit (rb0.x0 + 8#64), 24, 24; merge_uninit (rb0.x0 + 8#64), 48, 8; sym_ret
    · have hc_ne : cap_mk ≠ 0 := fun h0 => by subst h0; simp at hcbz_mk
      simp only [hc_ne, ite_false]; forget_pts buf_mk, s.uc.auth.macKey.length, rfl
      merge_uninit buf_mk, s.uc.auth.macKey.length, (cap_mk - s.uc.auth.macKey.length)
      rw [show s.uc.auth.macKey.length + (cap_mk - s.uc.auth.macKey.length) = cap_mk by omega]
      sym_steps to 0xa8; sym_stack_free
      forget_hdr24 ((rb0.x0 + 8#64) + 24#64); merge_uninit (rb0.x0 + 8#64), 24, 24; merge_uninit (rb0.x0 + 8#64), 48, 8
      sym_call (dealloc_no_refund_ok m buf_mk cap_mk physAvail slotsAvail deallocSN hdealloc)
  · dsimp only [StatesOwn, PolyEncoderTag64Own]
    rw [show (0x3a0 : Nat) = 528 + 0x190 from rfl, uninit_split2 rb0.x0 528 0x190]
    cases s.sending_ct1.s with
    | points pts =>
      step_states_ct1_arm 0#64, s,
        fixed_of_dropGlue m (drop_glue_point16_ok m (rb0.x0 + 8#64) pts physAvail slotsAvail deallocSN ‹pts.length = 16› hpl hctx hdealloc)
    | polys polys =>
      step_states_ct1_arm 1#64, s,
        fixed_of_dropGlue m (drop_glue_poly16_ok m (rb0.x0 + 8#64) polys physAvail slotsAvail deallocSN ‹polys.length = 16› hpl hctx hdealloc)
  · dsimp only [StatesOwn, ChunkedCt2SampledOwn, UnchunkedCt2SentOwn, AuthenticatorOwn]; sym_open_inv
    generalize henc : PolyEncoderOwn m.Block (rb0.x0 + 8#64) .full s.sending_ct2 = encOwn
    rw [show (0x3a0 : Nat) = 8 + 0x190 + 520 from rfl, uninit_split3 rb0.x0 8 0x190 520]
    sym_steps to 0x160; forget_u64 rb0.x0, 12#64; forget_u64 (((rb0.x0 + 8#64) + 0x190#64) + 0x30#64), s.uc.epoch
    forget_pts (rb0.x0 + 0x1d0#64), 464, ‹tail.length = 464›
    step_inline_vec dropGlueStatesAtom, rbFrame, ((rb0.x0 + 8#64) + 0x190#64), s.uc.auth.rootKey, 0x164, 0x170, 0x174
    step_inline_vec dropGlueStatesAtom, rbFrame, (((rb0.x0 + 8#64) + 0x190#64) + 24#64), s.uc.auth.macKey, 0x178, 0x184, 0x188
    merge_uninit ((rb0.x0 + 8#64) + 0x190#64), 24, 24; merge_uninit ((rb0.x0 + 8#64) + 0x190#64), 48, 8
    rw [addr_add_nat_add rb0.x0 8 0x190]; merge_uninit (rb0.x0 + 0x198#64), 56, 464; subst henc
    tail_poly_encoder (64 + deallocSN), (rb0.x0 + 8#64), (rb0.x0 + 0x10#64), s.sending_ct2, 0x194
end StatesArms

/-- Verified `AbiCallOk` (`dropGlueSpec`) for `spqr::v1::chunked::states::States` (`0x3a0 = 928` B). -/
theorem drop_glue_states_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F)) (physAvail slotsAvail deallocSN : Nat)
    (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl) (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropGlueStatesAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x3a0 (StatesOwn m.Block ptr .full st) physAvail slotsAvail (64 + deallocSN)) := by
  apply dropGlue_of_fixed
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueStatesAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hro : ctx ⊢ RODataAtomLoaded dropGlueStatesJtAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hv50 := hpl.ven_states 0x50 (by simp); have hv60 := hpl.ven_states 0x60 (by simp)
  have hvb8 := hpl.ven_states 0xb8 (by simp); have hv1a4 := hpl.ven_states 0x1a4 (by simp)
  cases st with
  | keysUnsampled s => exact states_ct1_ct2_fixed_ok m ptr _ (Or.inl ⟨s, rfl⟩) physAvail slotsAvail deallocSN hpl hctx hdealloc
  | ct1Sampled s => exact states_ct1_ct2_fixed_ok m ptr _ (Or.inr (Or.inl ⟨s, rfl⟩)) physAvail slotsAvail deallocSN hpl hctx hdealloc
  | ct2Sampled s => exact states_ct1_ct2_fixed_ok m ptr _ (Or.inr (Or.inr ⟨s, rfl⟩)) physAvail slotsAvail deallocSN hpl hctx hdealloc
  | noHeaderReceived s => exact states_dec_arms_fixed_ok m ptr _ (Or.inl ⟨s, rfl⟩) physAvail slotsAvail deallocSN hpl hctx hdealloc
  | headerReceived s => exact states_dec_arms_fixed_ok m ptr _ (Or.inr (Or.inl ⟨s, rfl⟩)) physAvail slotsAvail deallocSN hpl hctx hdealloc
  | ct1Acknowledged s => exact states_dec_arms_fixed_ok m ptr _ (Or.inr (Or.inr ⟨s, rfl⟩)) physAvail slotsAvail deallocSN hpl hctx hdealloc
  | keysSampled s =>
    apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueFixedSpec, dropGlueSpec]
    sym_open_inv as ⟨hx0⟩; subst hx0; sym_stack_alloc 32; sym_steps to 0x0c
    dsimp only [StatesOwn, UnchunkedHeaderSentOwn, AuthenticatorOwn]; sym_open_inv
    rw [addr_add_nat_add rb0.x0 0x198 24, addr_add_nat_add rb0.x0 0x198 0x30,
        addr_add_nat_add rb0.x0 0x198 0x48, addr_add_nat_add rb0.x0 0x198 0x60]
    rw [show (0x3a0 : Nat) = 8 + 0x1f8 + 416 from rfl, uninit_split3 rb0.x0 8 0x1f8 416]
    step_states_jt 0x44; forget_u64 rb0.x0, 3#64; forget_pts (rb0.x0 + 0x200#64), 416, ‹tail.length = 416›
    sym_steps to 0x50; sym_stack_free
    sym_call (drop_glue_chunked_enc_4vec_fixed_ok m (rb0.x0 + 8#64) s.sending_hdr s.uc.auth.rootKey
      s.uc.auth.macKey s.uc.ek s.uc.dk s.uc.epoch physAvail slotsAvail deallocSN hpl hctx hdealloc)
  | headerSent s =>
    apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueFixedSpec, dropGlueSpec]
    sym_open_inv as ⟨hx0⟩; subst hx0; sym_stack_alloc 32; sym_steps to 0x0c
    tail_states_arm 0x370, 40, 4#64, 0xac, 0xb8,
      fixed_of_dropGlue m (drop_glue_chunked_header_sent_ok m (rb0.x0 + 8#64) s physAvail slotsAvail deallocSN hpl hctx hdealloc)
  | ct1Received s =>
    apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueFixedSpec, dropGlueSpec]
    sym_open_inv as ⟨hx0⟩; subst hx0; sym_stack_alloc 32; sym_steps to 0x0c
    tail_states_arm 0x1f8, 416, 5#64, 0x44, 0x50,
      fixed_of_dropGlue m (drop_glue_chunked_ct1_received_ok m (rb0.x0 + 8#64) s physAvail slotsAvail deallocSN hpl hctx hdealloc)
  | ekSentCt1Received s =>
    apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueFixedSpec, dropGlueSpec]
    sym_open_inv as ⟨hx0⟩; subst hx0; sym_stack_alloc 32; sym_steps to 0x0c
    tail_states_arm 0x1f8, 416, 6#64, 0x54, 0x60,
      fixed_of_dropGlue m (drop_glue_chunked_ek_sent_ct1_received_ok m (rb0.x0 + 8#64) s physAvail slotsAvail deallocSN hpl hctx hdealloc)
  | ekReceivedCt1Sampled s =>
    apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueFixedSpec, dropGlueSpec]
    sym_open_inv as ⟨hx0⟩; subst hx0; sym_stack_alloc 32; sym_steps to 0x0c
    tail_states_arm 0x210, 392, 10#64, 0x198, 0x1a4,
      fixed_of_dropGlue m (drop_glue_chunked_ek_received_ct1_sampled_ok m (rb0.x0 + 8#64) s physAvail slotsAvail deallocSN hpl hctx hdealloc)

set_option hygiene false in
local macro "finish_pq_chain_nr" rbFrameCh:ident "," ptr:term "," pb:ident : tactic =>
  `(tactic| (
    refine reaches_open_byteVec ($ptr + 0x18#64) ($pb).nextRoot (by sep_frame; exact Entails.rfl) fun cap_nr buf_nr hlen_nr hcap_nr _ _ => ?_
    sym_steps to 0x60; sym_branch hcbz_nr
    · rcases (cap_ofNat64_eq_zero_iff hcap_nr).mp hcbz_nr with rfl; simp only [ite_true]
      refine reaches_forget_chainPb_shell $ptr _ _ _ _ _ _ ($pb).currentEpoch ($pb).sendEpoch ($pb).params
        ($pb).direction (by sep_frame; exact Entails.rfl) ?_; close_join_nocall $rbFrameCh, _hnext
    · have hnr_ne : cap_nr ≠ 0 := fun h0 => by subst h0; simp at hcbz_nr
      simp only [hnr_ne, ite_false]; forget_pts buf_nr, ($pb).nextRoot.length, rfl
      merge_uninit buf_nr, ($pb).nextRoot.length, (cap_nr - ($pb).nextRoot.length)
      rw [show ($pb).nextRoot.length + (cap_nr - ($pb).nextRoot.length) = cap_nr by omega]; sym_steps to 0x6c
      sym_call (dealloc_no_refund_ok m buf_nr cap_nr physAvail slotsAvail deallocSN hdealloc)
      refine reaches_forget_chainPb_shell $ptr _ _ _ _ _ _ ($pb).currentEpoch ($pb).sendEpoch ($pb).params
        ($pb).direction (by sep_frame; exact Entails.rfl) ?_; close_join_call $rbFrameCh, hcs, _hnext))

private theorem reaches_peek_v1_tagged {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {Frame : SepProp}
    (p w : BitVec 64) (body : SepProp) (tailOff : BitVec 64) (tailLen : Nat) {post : BitVec 64 → SepProp}
    (hw : (w + 3#64 == 0#64) = false)
    (hk : ∀ (w' : BitVec 64) (r : SepProp), (w' + 3#64 == 0#64) = false →
      ((ptsToU64 p .full w' ∗ r) ⊢ (∃ₛ tail, ⌜p.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = tailLen⌝ ∗
          ptsToU64 p .full w ∗ body ∗ ptsTo (p + tailOff) .full tail)) →
      Reaches onExit pc (ptsToU64 p .full w' ∗ r ∗ Frame) post) :
    Reaches onExit pc ((∃ₛ tail, ⌜p.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = tailLen⌝ ∗
        ptsToU64 p .full w ∗ body ∗ ptsTo (p + tailOff) .full tail) ∗ Frame) post := by
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun tail => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun hp => ?_
  let r : SepProp := body ∗ ptsTo (p + tailOff) .full tail
  refine Reaches.mono_pre (by dsimp only [r]; sep_perm) (hk w r hw ?_)
  dsimp only [r]; refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left hp Entails.rfl

private theorem reaches_peek_v1StatePb {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Frame : SepProp}
    {block : BitVec 64 → Nat → SepProp} (p : BitVec 64) (v : V1State) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ V1StatePBOwn block p .full v ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), (w + 3#64 == 0#64) = false →
      ((ptsToU64 p .full w ∗ rest) ⊢ V1StatePBOwn block p .full v) →
      Reaches onExit pc (ptsToU64 p .full w ∗ rest ∗ Frame) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; rcases v with ⟨innerOpt⟩
  cases innerOpt with
  | none =>
    dsimp only [V1StatePBOwn]; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun tail => ?_
    rw [sepConj_assoc]; refine Reaches.pure_left fun hp => ?_
    refine Reaches.mono_pre (by rw [sepConj_assoc]; exact Entails.rfl) (hk nicheMinus2Word (ptsTo (p + 8#64) .full tail) (by decide) ?_)
    dsimp only [V1StatePBOwn]; refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left hp Entails.rfl
  | some s =>
    cases s with
    | keysUnsampled _ => dsimp only [V1StatePBOwn]; exact reaches_peek_v1_tagged p _ _ _ _ (by decide) hk
    | keysSampled _ => dsimp only [V1StatePBOwn]; exact reaches_peek_v1_tagged p _ _ _ _ (by decide) hk
    | headerSent _ => dsimp only [V1StatePBOwn]; exact reaches_peek_v1_tagged p _ _ _ _ (by decide) hk
    | ct1Received _ => dsimp only [V1StatePBOwn]; exact reaches_peek_v1_tagged p _ _ _ _ (by decide) hk
    | ekSentCt1Received _ => dsimp only [V1StatePBOwn]; exact reaches_peek_v1_tagged p _ _ _ _ (by decide) hk
    | noHeaderReceived _ => dsimp only [V1StatePBOwn]; exact reaches_peek_v1_tagged p _ _ _ _ (by decide) hk
    | headerReceived _ => dsimp only [V1StatePBOwn]; exact reaches_peek_v1_tagged p _ _ _ _ (by decide) hk
    | ekReceivedCt1Sampled _ => dsimp only [V1StatePBOwn]; exact reaches_peek_v1_tagged p _ _ _ _ (by decide) hk
    | ct1Acknowledged _ => dsimp only [V1StatePBOwn]; exact reaches_peek_v1_tagged p _ _ _ _ (by decide) hk
    | ct2Sampled _ => dsimp only [V1StatePBOwn]; exact reaches_peek_v1_tagged p _ _ _ _ (by decide) hk
    | ct1Sampled cs =>
      dsimp only [V1StatePBOwn, ChunkedCt1SampledPBOwn]; rw [sepConj_assoc]; refine Reaches.pure_left fun hp0 => ?_
      cases huc : cs.uc with
      | none =>
        dsimp only [OptUnchunkedCt1SentPBOwn]; rw [sepExists_sepConj_left, sepExists_sepConj_left]
        refine Reaches.exists_left fun tail => ?_; rw [sepConj_assoc, sepConj_assoc]; refine Reaches.pure_left fun hp1 => ?_
        let cTail : SepProp := OptPolyEncoderPBOwn block (p + 0x80#64) .full cs.sendingCt1 ∗ OptPolyDecoderPBOwn block (p + 0xb8#64) .full cs.receivingEk
        let rest : SepProp := ptsTo (p + 8#64) .full tail ∗ cTail
        have hrep : (ptsToU64 p .full vecNoneNicheWord ∗ rest) ⊢ V1StatePBOwn block p .full ⟨some (.ct1Sampled cs)⟩ := by
          dsimp only [V1StatePBOwn, ChunkedCt1SampledPBOwn, OptUnchunkedCt1SentPBOwn]; rw [huc]
          refine Entails.trans ?_ (pure_sepConj_intro_left hp0 Entails.rfl)
          have hex : (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail) ⊢
              (∃ₛ t, ⌜p.toNat + 0x80 ≤ 2 ^ 64 ∧ t.length = 120⌝ ∗ ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full t) := by
            refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left hp1 Entails.rfl
          exact Entails.trans (by dsimp only [rest, cTail]; sep_perm) (sepConj_mono_left cTail hex)
        exact Reaches.mono_pre (by dsimp only [rest, cTail]; sep_perm) (hk vecNoneNicheWord rest (by decide) hrep)
      | some u =>
        dsimp only [OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn]; rw [sepConj_assoc, sepConj_assoc]
        refine Reaches.pure_left fun hp1 => ?_
        refine reaches_peek_byteVec p u.hdr (by sep_frame; exact Entails.rfl) fun cap vrest hcap hvrep => ?_
        let uTail : SepProp := SpqrByteVecOwn block (p + 0x18#64) .full u.es ∗ SpqrByteVecOwn block (p + 0x30#64) .full u.ct1 ∗
          OptProtoAuthenticatorOwn block (p + 0x48#64) .full u.auth ∗ ptsToU64 (p + 0x78#64) .full u.epoch
        let cTail : SepProp := OptPolyEncoderPBOwn block (p + 0x80#64) .full cs.sendingCt1 ∗ OptPolyDecoderPBOwn block (p + 0xb8#64) .full cs.receivingEk
        let rest : SepProp := (vrest ∗ uTail) ∗ cTail
        have hrep : (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ rest) ⊢ V1StatePBOwn block p .full ⟨some (.ct1Sampled cs)⟩ := by
          dsimp only [V1StatePBOwn, ChunkedCt1SampledPBOwn, OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn]; rw [huc]
          refine Entails.trans ?_ (pure_sepConj_intro_left hp0 Entails.rfl)
          have hstep := sepConj_mono_left cTail (Entails.trans (sepConj_mono_left uTail hvrep) (pure_sepConj_intro_left hp1 Entails.rfl))
          dsimp only [rest, uTail, cTail] at hstep ⊢; simp only [sepConj_assoc] at hstep ⊢; exact hstep
        exact Reaches.mono_pre (by dsimp only [rest, uTail, cTail]; sep_perm)
          (hk (BitVec.ofNat 64 cap) rest (ofNat64_add_k_ne_zero hcap (by decide) (by decide)) hrep)

private theorem cs_after_call {f b c r a : MachineRegs}
    (h1 : CalleeSavedPreserved f b) (_h2 : CalleeSavedPreserved c r)
    (hca : CalleeSavedPreserved c a) (hbc : CalleeSavedPreserved b c := by exact {}) :
    CalleeSavedPreserved f a := cs_trans h1 (cs_trans hbc hca)

private theorem reaches_join_pq70 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (joinPc : BitVec 64) (rbFrame : MachineRegs) {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hstep : (∀ rbI, CalleeSavedPreserved { rbFrame with x20 := rbI.x20, x21 := rbI.x21 } rbI →
        Reaches onExit joinPc (regsOwn rbI ∗ Q) post) → Reaches onExit pc P post)
    (hcont : ∀ rbI, CalleeSavedPreserved { rbFrame with x20 := rbI.x20, x21 := rbI.x21 } rbI →
      Reaches onExit joinPc (regsOwn rbI ∗ Q) post) : Reaches onExit pc P post := hstep hcont

set_option maxHeartbeats 350000 in
/-- Verified `AbiCallOk` (`dropGlueSpec`) for `pqrpb::PqRatchetState` (`0x160 = 352` B). -/
theorem drop_glue_pq_ratchet_state_pb_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (st : PqRatchetState) (physAvail slotsAvail deallocSN : Nat) (hpl : ProtoDropPlacement pl)
    (hctx : ctx ⊢ ProtoDropCodeCtx pl) (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropGluePqRatchetStatePbAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x160 (PqRatchetStatePBOwn m.Block ptr .full st) physAvail slotsAvail (96 + deallocSN)) := by
  apply dropGlue_of_fixed
  have hcode : ctx ⊢ CodeAtomLoaded dropGluePqRatchetStatePbAtom pl := Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hv28 := hpl.ven_pb_pq_state 0x28 (by simp); have hv40 := hpl.ven_pb_pq_state 0x40 (by simp)
  have hv58 := hpl.ven_pb_pq_state 0x58 (by simp); have hv6c := hpl.ven_pb_pq_state 0x6c (by simp); have hv9c := hpl.ven_pb_pq_state 0x9c (by simp)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueFixedSpec, dropGlueSpec, PqRatchetStatePBOwn]
  sym_open_inv as ⟨hx0⟩; subst hx0; rw [show (0x160 : Nat) = 48 + 80 + 0xe0 from rfl, uninit_split3 rb0.x0 48 80 0xe0]
  sym_stack_alloc 48
  let rbFrame : MachineRegs := { rb0 with x19 := rb0.x0, x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 }
  join_at dropGluePqRatchetStatePbAtom, 0x2c, rbFrame =>
    cases st.versionNegotiation with
    | none =>
      dsimp only [OptVersionNegotiationPBOwn]; open_niche rb0.x0, vecNoneNicheWord, 40
      sym_steps to 0x2c; forget_niche rb0.x0, vecNoneNicheWord, 48; close_join_nocall rbFrame, _hnext
    | some vn =>
      dsimp only [OptVersionNegotiationPBOwn, VersionNegotiationPBOwn]; sym_open_inv
      have hpad_vn : pad.length = 4 := by assumption
      refine reaches_open_byteVec rb0.x0 vn.authKey (by sep_frame; exact Entails.rfl) fun cap bufPtr hlen_vn hcap63 _ _ => ?_
      have forget_vn : ∀ {pc : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp} (w0 w1 w2 : BitVec 64),
          Reaches onExit pc (ptsToUninit rb0.x0 48 ∗ R) post →
          Reaches onExit pc ((ptsToU64 rb0.x0 .full w0 ∗ ptsToU64 (rb0.x0 + 8#64) .full w1 ∗ ptsToU64 (rb0.x0 + 16#64) .full w2 ∗
            LibsignalBinary.Proofs.Spqr.Defs.OptChainParamsPBOwn (rb0.x0 + 0x18#64) .full vn.chainParams ∗
            ptsToU32 (rb0.x0 + 0x24#64) .full vn.direction ∗ ptsToU32 (rb0.x0 + 0x28#64) .full vn.minVersion ∗
            ptsTo (rb0.x0 + 0x2c#64) .full pad) ∗ R) post := by
        intro pc R post w0 w1 w2 hk; refine reaches_forget_vecHdr24 rb0.x0 w0 w1 w2 (by sep_frame; exact Entails.rfl) ?_
        refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl)
          (Entails.trans (sepConj_mono_left _ (uninit_of_optChainParamsPb (rb0.x0 + 0x18#64) vn.chainParams)) (bupd_frame_r _ _))) ?_
        forget_pts (rb0.x0 + 0x24#64), 4, (by simp); forget_pts (rb0.x0 + 0x28#64), 4, (by simp); forget_pts (rb0.x0 + 0x2c#64), 4, hpad_vn
        merge_uninit rb0.x0, 24, 12; merge_uninit rb0.x0, 36, 4; merge_uninit rb0.x0, 40, 4; merge_uninit rb0.x0, 44, 4
        exact Reaches.mono_pre (by sep_frame) hk
      by_cases hc0 : cap = 0
      · subst hc0; simp only [ite_true]; sym_steps to 0x2c
        refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) (forget_vn _ _ _ ?_); close_join_nocall rbFrame, _hnext
      · simp only [hc0, ite_false]; sym_steps to 0x1c; sym_branch hslt
        · exfalso; rw [slt_pos_cap_one_false (Nat.pos_of_ne_zero hc0) hcap63] at hslt; exact Bool.false_ne_true hslt
        · forget_pts bufPtr, vn.authKey.length, rfl; merge_uninit bufPtr, vn.authKey.length, (cap - vn.authKey.length)
          rw [show vn.authKey.length + (cap - vn.authKey.length) = cap by omega]; sym_steps to 0x28
          sym_call (dealloc_no_refund_ok m bufPtr cap physAvail slotsAvail deallocSN hdealloc)
          refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) (forget_vn _ _ _ ?_); close_join_call rbFrame, hcs, _hnext
  refine reaches_join_pq70 (pl.atomAddr dropGluePqRatchetStatePbAtom.id + 0x70#64) rbFrame
    (fun step_inner => by
      cases st.chain with
      | none =>
        dsimp only [OptChainPBOwn]; open_niche (rb0.x0 + 0x30#64), vecNoneNicheWord, 72
        sym_steps to 0x70; forget_niche (rb0.x0 + 0x30#64), vecNoneNicheWord, 80
        sym_bind_regs rbCur; exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
          (step_inner rbCur (by cases _hcsP; constructor <;> first | rfl | assumption))
      | some pb =>
        dsimp only [OptChainPBOwn, ChainPBOwn]; sym_open_inv
        have hlinks_le : pb.links.length ≤ cap := by assumption
        have hcap63 : cap < 2 ^ 63 := by omega
        simp only [↓reduceIte]
        let rbFrameCh : MachineRegs := { rbFrame with x20 := bufPtr, x21 := BitVec.ofNat 64 cap }
        join_at dropGluePqRatchetStatePbAtom, 0x70, rbFrameCh =>
          sym_steps to 0x34; sym_branch hcmn
          · exfalso; rw [ofNat64_add_k_ne_zero hcap63 (k := 1) (by decide) (by decide)] at hcmn; exact Bool.false_ne_true hcmn
          · sym_steps to 0x40
            by_cases hcap0 : cap = 0
            · subst hcap0; rw [List.eq_nil_of_length_eq_zero (by omega : pb.links.length = 0)]; simp only [ite_true, List.length_nil]
              sym_bind_regs rbAt40
              have hcspre : CalleeSavedPreserved rbFrameCh rbAt40 := by cases _hcsP; constructor <;> first | rfl | assumption
              sym_call (drop_glue_slice_epoch_pb_empty_fixed_ok m bufPtr physAvail slotsAvail deallocSN hpl hctx hdealloc)
              sym_bind_regs rbAfter0
              have _ : CalleeSavedPreserved rbFrameCh rbAfter0 :=
                cs_after_call hcspre hcs (by cases hcs; constructor <;> first | rfl | assumption)
              finish_pq_chain_nr rbFrameCh, (rb0.x0 + 0x30#64), pb
            · simp only [hcap0, ite_false]; sym_bind_regs rbAt40
              have hcspre : CalleeSavedPreserved rbFrameCh rbAt40 := by cases _hcsP; constructor <;> first | rfl | assumption
              sym_call (drop_glue_slice_epoch_pb_fixed_ok m bufPtr pb.links physAvail slotsAvail deallocSN hpl hctx hdealloc)
              sym_bind_regs rbMid
              have hcsMid : CalleeSavedPreserved rbFrameCh rbMid :=
                cs_after_call hcspre hcs (by cases hcs; constructor <;> first | rfl | assumption)
              sym_branch hcbz_cap
              · exfalso; exact hcap0 ((cap_ofNat64_eq_zero_iff hcap63).mp hcbz_cap)
              · merge_uninit bufPtr, (pb.links.length * 112), ((cap - pb.links.length) * 112)
                rw [show pb.links.length * 112 + (cap - pb.links.length) * 112 = cap * 112 by
                  have := Nat.add_sub_of_le hlinks_le; rw [← Nat.add_mul, this]]; sym_steps to 0x58
                sym_call (dealloc_no_refund_ok m bufPtr (cap * 112) physAvail slotsAvail deallocSN hdealloc)
                sym_bind_regs rbAfter1
                have _ : CalleeSavedPreserved rbFrameCh rbAfter1 :=
                  cs_after_call hcsMid hcs (by cases hcs; constructor <;> first | rfl | assumption)
                finish_pq_chain_nr rbFrameCh, (rb0.x0 + 0x30#64), pb
        exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (step_inner _ _hcsP))
    (fun rbI hcsI => ?_)
  have hcsIP := cs_patched hcsI; rw [← callee_saved_regs_eq hcsI]
  cases st.inner with
  | none =>
    dsimp only [OptPqRatchetInnerPBOwn]; open_niche (rb0.x0 + 0x80#64), nicheMinus3Word, 216
    sym_steps to 0x88; sym_stack_free; forget_niche (rb0.x0 + 0x80#64), nicheMinus3Word, 224; sym_ret
  | some inn =>
    cases inn with
    | v1 v =>
      dsimp only [OptPqRatchetInnerPBOwn]
      refine reaches_peek_v1StatePb (rb0.x0 + 0x80#64) v (by sep_frame; exact Entails.rfl) fun w _ hw3 hvrep => ?_
      sym_steps to 0x78; sym_branch hbne
      · sym_steps to 0x9c; sym_stack_free; unpeek hvrep
        sym_call (fixed_of_dropGlue m (drop_glue_v1_state_pb_ok m (rb0.x0 + 0x80#64) v physAvail slotsAvail deallocSN hpl hctx hdealloc))
      · exfalso; rw [bne, hw3] at hbne; exact Bool.false_ne_true hbne.symm

end LibsignalBinary.Proofs.Spqr.ProtoDrop
