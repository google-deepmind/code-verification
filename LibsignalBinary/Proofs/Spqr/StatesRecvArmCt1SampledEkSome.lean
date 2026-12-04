/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledStale -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom
import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledJoinAux
import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledNoneNoAck
import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledSome
import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledEkAux

/-!
# SPQR v1.6.0 `States::recv` `Ct1Sampled` `send_ct2` + `send_ct2_encoder` Step (`StatesRecvArmCt1SampledEkSome`)

Symbolic execution of `0x1edc..0x1f24` (`Ct1SentEkReceived::send_ct2` -> `send_ct2_encoder`)
handing off to `ct1Sampled_some_ack_tail` (`StatesRecvArmCt1SampledSome`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledEkSome

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Dfrac SepPersistent Entails MachineRegs Reaches CalleeSavedPreserved StackBelow
  CodeAtomLoaded ptsTo ptsToU64 ptsToUninit regsOwn bupd_intro
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  PolyEncoder PolyDecoder Message States MlKem spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1SentEkReceived Ct2Sent)
open CryptoVerification.LibsignalSpqrV1.Chunked.SendCt (send_ct2_encoder)
open LibsignalBinary.Proofs.Spqr.Defs (PolyDecoderOwn MessageOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedCt1SentEkReceivedOwn UnchunkedCt2SentOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (statesRecvAtom statesRecvSpec)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  LogFilterOff SpqrRecvPlacement relocatable_unchunkedCt2SentOwn
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SpqrChunkedRecvContracts SendCt2OutOwn
  ct1SentEkRecvSendCt2Spec_frameX16 ct1SentEkRecvSendCt2Spec_frameX30
  sendCt2EncoderSpec_frameX16 sendCt2EncoderSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  DropVecSlot leBytes64_length leBytes128_length ptsTo_merge_off
  bupd_uninit_join_off bupd_uninit_ptsTo bupd_uninit_u64
  reaches_open_exists reaches_pure_focus reaches_reloc_focus reaches_bupd_focus
  sp_sub_add_bnd_al8
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_veneer_none reaches_with_subAtom
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (FrameSavedOwn EpilogueStageOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledStale (
  le_max_chain PolyEncBodyOwn polyEncTagWord
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledJoinAux (
  reaches_drop_subAtom reaches_bind_regs
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledNoneNoAck (u_split_off)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledSome (ct1Sampled_some_ack_tail)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledEkAux (
  ct1SampledEkEntrySubAtom ct1SampledEkEntrySubAtom_ok
  send_ct2_lengths spqrByteVecOwn_open_nonempty decompose_56_q3_w1
)

attribute [local simp]
  ct1SentEkRecvSendCt2Spec_frameX16 ct1SentEkRecvSendCt2Spec_frameX30
  sendCt2EncoderSpec_frameX16 sendCt2EncoderSpec_frameX30

private theorem merge_r {base : BitVec 64} {o1 o2 n1 n2 : Nat} {b1 acc : List (BitVec 8)}
    (hb1 : b1.length = n1) (hacc : acc.length = n2)
    (ho : o1 + n1 = o2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsTo (base + BitVec.ofNat 64 o1) .full b1 ∗ ptsTo (base + BitVec.ofNat 64 o2) .full acc) =
      ptsTo (base + BitVec.ofNat 64 o1) .full (b1 ++ acc) ∧
    (b1 ++ acc).length = n1 + n2 :=
  ⟨ptsTo_merge_off base o1 o2 b1 acc (by omega) (by omega), by rw [List.length_append, hb1, hacc]⟩

set_option maxHeartbeats 400000 in
theorem ct1Sampled_some_ack_step {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (rb r : MachineRegs) (outPtr selfPtr msgPtr : BitVec 64)
    (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (d1 : PolyDecoder) (uc1 : Ct1SentEkReceived (spqrAuthApi F))
    (uc2 : Ct2Sent (spqrAuthApi F)) (ct2 mac : List (BitVec 8)) (enc2 : PolyEncoder)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (physAvail slotsAvail pa3 sa2 : Nat)
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx29 : r.x29 = (rb.sp - 0x10a0#64) + 0x1040#64)
    (hx19 : r.x19 = outPtr) (hx22 : r.x22 = (rb.sp - 0x10a0#64) + 0x710#64)
    (hx24 : r.x24 = (rb.sp - 0x10a0#64) + 0xee0#64) (hx25 : r.x25 = selfPtr)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hct1_eq : uc1.ct1 = s.uc.ct1)
    (hs2 : uc1.send_ct2 K = .ok (uc2, ct2, mac))
    (henc : send_ct2_encoder spqrPolyApi ct2 mac = .ok enc2)
    (hpa3 : contracts.sendCt2PN s.uc.ct1.length + contracts.sendCt2EncPN ≤ pa3 ∧
      physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤
        pa3 - contracts.sendCt2PN s.uc.ct1.length - contracts.sendCt2EncPN)
    (hsa2 : contracts.sendCt2SlN + contracts.sendCt2EncSlN ≤ sa2 ∧
      slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤
        sa2 - contracts.sendCt2SlN - contracts.sendCt2EncSlN)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hpl : SpqrRecvPlacement pl)
    (hrecv_eq : States.recv K (.ct1Sampled s) msg =
      .ok { key := none, state := .ct2Sampled { uc := uc2, sending_ct2 := enc2 } }) :
    let spF := rb.sp - 0x10a0#64
    let stackNeed := statesRecvStackNeed deps contracts
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x1edc#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       ptsToUninit spF 0x1b0 ∗
       EpilogueStageOwn spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
       ptsToUninit (spF + 0x3a0#64) 0x370 ∗
       ptsToUninit (spF + 0x710#64) 0x380 ∗
       PolyDecoderOwn m.Block (spF + 0xa90#64) .full d1 ∗
       ptsToUninit (spF + 0xc20#64) 0x2c0 ∗
       UnchunkedCt1SentEkReceivedOwn m.Block (spF + 0xee0#64) .full uc1 ∗
       ptsToUninit (spF + 0xf60#64) 8 ∗
       ptsToUninit (spF + 0xf68#64) 0x68 ∗
       ptsToUninit (spF + 0xfd0#64) 0x30 ∗
       FrameSavedOwn rb stackNeed ∗
       ptsToU64 selfPtr .full (polyEncTagWord s.sending_ct1) ∗
       PolyEncBodyOwn m.Block (selfPtr + 8#64) s.sending_ct1 ∗
       ptsToUninit (selfPtr + 0x190#64) 0x210 ∗
       MessageOwn msgPtr dqMsg msg ∗ m.Heap pa3 sa2 ∗ LogFilterOff pl dqLog logVal)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Sampled s) msg
          (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
          physAvail slotsAvail
          (statesRecvPhysNeed deps contracts (.ct1Sampled s))
          (statesRecvSlotsNeed deps contracts (.ct1Sampled s))
          stackNeed).post rb rb') := by
  dsimp only
  refine reaches_with_subAtom statesRecvAtom ct1SampledEkEntrySubAtom 0x1df8 0xe4 hcode rfl
    ct1SampledEkEntrySubAtom_ok fun _ _ liftAtom => ?_
  have hvec : (shiftAtomPl pl statesRecvAtom.id ct1SampledEkEntrySubAtom.id 0x1df8).veneerAt
      ct1SampledEkEntrySubAtom.id 0xec = none :=
    shiftAtomPl_veneer_none rfl (hpl.ven_states_recv 0x1ee4 (by decide))
  have hv128 : (shiftAtomPl pl statesRecvAtom.id ct1SampledEkEntrySubAtom.id 0x1df8).veneerAt
      ct1SampledEkEntrySubAtom.id 0x128 = none :=
    shiftAtomPl_veneer_none rfl (hpl.ven_states_recv 0x1f20 (by decide))
  have hs2_sn : contracts.sendCt2SN ≤ statesRecvStackNeed deps contracts - 0x10a0 := by
    unfold statesRecvStackNeed StatesRecvArmHelpers.statesRecvMaxCalleeSN
    rw [Nat.add_sub_cancel_left]
    repeat (first | apply Nat.le_max_left | apply le_max_chain)
  have henc_sn : contracts.sendCt2EncSN ≤ statesRecvStackNeed deps contracts - 0x10a0 := by
    unfold statesRecvStackNeed StatesRecvArmHelpers.statesRecvMaxCalleeSN
    rw [Nat.add_sub_cancel_left]
    repeat (first | apply Nat.le_max_left | apply le_max_chain)
  have hf68_al := sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 0xf68) (sz := 0x68)
    (by decide) (by decide) (by decide) (by decide)
  have hee0_al := sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 0xee0) (sz := 0x80)
    (by decide) (by decide) (by decide) (by decide)
  have h710_al := sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 0x710) (sz := 0x190)
    (by decide) (by decide) (by decide) (by decide)
  have h8a0_al := sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 0x8a0) (sz := 0x38)
    (by decide) (by decide) (by decide) (by decide)
  have hx29_d8 : (rb.sp - 0x10a0#64) + 0x1040#64 - 0xd8#64 = (rb.sp - 0x10a0#64) + 0xf68#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hpn_s2 : contracts.sendCt2PN uc1.ct1.length ≤ pa3 := by rw [hct1_eq]; omega
  have hsln_s2 : contracts.sendCt2SlN ≤ sa2 := by omega
  rcases send_ct2_lengths hs2 with ⟨hct2_len, hmac_len⟩
  have hr : r = { r with
      sp := rb.sp - 0x10a0#64, x29 := (rb.sp - 0x10a0#64) + 0x1040#64,
      x19 := outPtr, x22 := (rb.sp - 0x10a0#64) + 0x710#64,
      x24 := (rb.sp - 0x10a0#64) + 0xee0#64, x25 := selfPtr } := by
    cases r; dsimp only at hrsp hx29 hx19 hx22 hx24 hx25 ⊢
    subst hrsp; subst hx29; subst hx19; subst hx22; subst hx24; subst hx25; rfl
  rw [hr]
  unfold FrameSavedOwn
  sym_steps 2
  rw [hx29_d8]
  sym_call (liftAtom (contracts.send_ct2_ok
    ((rb.sp - 0x10a0#64) + 0xf68#64) ((rb.sp - 0x10a0#64) + 0xee0#64) uc1 (uc2, ct2, mac)
    dqLog logVal pa3 sa2) (by decide))
  refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro pa4
  refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro sa3
  refine reaches_pure_focus (φ := pa3 - contracts.sendCt2PN uc1.ct1.length ≤ pa4 ∧
      sa2 - contracts.sendCt2SlN ≤ sa3) ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  rintro ⟨hpa4, hsa3⟩
  rw [hct1_eq] at hpa4
  unfold SendCt2OutOwn; dsimp only
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_pure_focus (φ := ((rb.sp - 0x10a0#64) + 3944#64).toNat + 104 ≤ 2 ^ 64) (fun _ => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_reloc_focus (ptr := (rb.sp - 0x10a0#64) + 3944#64)
    (relocatable_unchunkedCt2SentOwn m.Block uc2) (by have := hf68_al.1; omega)
    (fun bsUc2 Huc2 hUc2 hrecUc2 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  rcases decompose_56_q3_w1 hUc2 with ⟨qu0, qu1, qu2, wu3, hbsUc2⟩
  refine Reaches.mono_pre
    (show _ ⊢ _ by sep_rw [spqrByteVecOwn_open_nonempty m.Block ((rb.sp - 0x10a0#64) + 4000#64) ct2 (by omega)]; exact Entails.rfl) ?_
  refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro capCt2
  refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro ptrCt2
  refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro HdropCt2
  refine reaches_pure_focus (φ := ptrCt2.toNat + ct2.length ≤ 2 ^ 64 ∧
      ((ptsTo ptrCt2 .full ct2 ∗ HdropCt2) ⊢ |==> DropVecSlot m.Block capCt2 ptrCt2)) ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  rintro ⟨hct2_bnd, hdrop_ct2⟩
  refine Reaches.mono_pre
    (show _ ⊢ _ by sep_rw [spqrByteVecOwn_open_nonempty m.Block ((rb.sp - 0x10a0#64) + 4024#64) mac (by omega)]; exact Entails.rfl) ?_
  refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro capMac
  refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro ptrMac
  refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro HdropMac
  refine reaches_pure_focus (φ := ptrMac.toNat + mac.length ≤ 2 ^ 64 ∧
      ((ptsTo ptrMac .full mac ∗ HdropMac) ⊢ |==> DropVecSlot m.Block capMac ptrMac)) ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  rintro ⟨hmac_bnd, hdrop_mac⟩
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have huc2_split : ptsTo ((rb.sp - 0x10a0#64) + 3944#64) .full bsUc2 =
      (ptsTo ((rb.sp - 0x10a0#64) + 3944#64) .full (leBytes128 qu0) ∗
       ptsTo ((rb.sp - 0x10a0#64) + 3960#64) .full (leBytes128 qu1) ∗
       ptsTo ((rb.sp - 0x10a0#64) + 3976#64) .full (leBytes128 qu2) ∗
       ptsToU64 ((rb.sp - 0x10a0#64) + 3992#64) .full wu3) := by
    rw [hbsUc2]; unfold Carbon.ptsToU64
    rcases merge_r (base := rb.sp - 0x10a0#64) (o1 := 3976) (o2 := 3992) (leBytes128_length qu2) (leBytes64_length wu3) with ⟨e1, l1⟩
    rcases merge_r (base := rb.sp - 0x10a0#64) (o1 := 3960) (o2 := 3976) (leBytes128_length qu1) l1 with ⟨e2, l2⟩
    rcases merge_r (base := rb.sp - 0x10a0#64) (o1 := 3944) (o2 := 3960) (leBytes128_length qu0) l2 with ⟨e3, _⟩
    rw [e1, e2, e3]
  rw [huc2_split]
  sep_rw [Entails.of_eq (ptsTo_merge_off (rb.sp - 0x10a0#64) 3992 4000 (leBytes64 wu3) (leBytes64 capCt2) rfl (by simp))]
  sep_rw [Entails.of_eq (ptsTo_merge_off (rb.sp - 0x10a0#64) 4008 4016 (leBytes64 ptrCt2) (leBytes64 (BitVec.ofNat 64 ct2.length)) rfl (by simp))]
  sep_rw [Entails.of_eq (ptsTo_merge_off (rb.sp - 0x10a0#64) 4024 4032 (leBytes64 capMac) (leBytes64 ptrMac) rfl (by simp))]
  rw [u_split_off (rb.sp - 0x10a0#64) (o1 := 1808) (o2 := 2208) (n1 := 400) (n2 := 496),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 2208) (o2 := 2224) (n1 := 16) (n2 := 480),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 2224) (o2 := 2240) (n1 := 16) (n2 := 464),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 2240) (o2 := 2256) (n1 := 16) (n2 := 448),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 2256) (o2 := 2264) (n1 := 8) (n2 := 440)]
  have hpn_enc : contracts.sendCt2EncPN ≤ pa4 := by omega
  have hsln_enc : contracts.sendCt2EncSlN ≤ sa3 := by omega
  sym_steps 14
  sym_call (liftAtom (contracts.send_ct2_enc_ok
    ((rb.sp - 0x10a0#64) + 1808#64) ptrCt2 ptrMac .full .full ct2 mac enc2 pa4 sa3 hct2_len hmac_len)
    (by decide))
  refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro pa5
  refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro sa4
  refine reaches_pure_focus (φ := pa4 - contracts.sendCt2EncPN ≤ pa5 ∧
      sa3 - contracts.sendCt2EncSlN ≤ sa4) ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  rintro ⟨hpa5, hsa4⟩
  have hpc : (shiftAtomPl pl statesRecvAtom.id ct1SampledEkEntrySubAtom.id 0x1df8).atomAddr
      ct1SampledEkEntrySubAtom.id + 0x12c#64 = pl.atomAddr statesRecvAtom.id + 0x1f24#64 := by
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc]
  let spF := rb.sp - 0x10a0#64
  have h8a0_merge : (ptsTo (spF + 2208#64) .full (leBytes128 qu0) ∗
      ptsTo (spF + 2224#64) .full (leBytes128 qu1) ∗
      ptsTo (spF + 2240#64) .full (leBytes128 qu2) ∗
      ptsTo (spF + 2256#64) .full (leBytes64 wu3)) = ptsTo (spF + 0x8a0#64) .full bsUc2 := by
    rw [hbsUc2]
    rcases merge_r (base := spF) (o1 := 2240) (o2 := 2256) (leBytes128_length qu2) (leBytes64_length wu3) with ⟨e1, l1⟩
    rcases merge_r (base := spF) (o1 := 2224) (o2 := 2240) (leBytes128_length qu1) l1 with ⟨e2, l2⟩
    rcases merge_r (base := spF) (o1 := 2208) (o2 := 2224) (leBytes128_length qu0) l2 with ⟨e3, _⟩
    rw [e1, e2, e3]
  sep_rw [Entails.of_eq h8a0_merge]
  have h8a0_pack : (ptsTo (spF + 0x8a0#64) .full bsUc2 ∗ Huc2) ⊢
      |==> UnchunkedCt2SentOwn m.Block (spF + 0x8a0#64) .full uc2 :=
    Entails.trans (hrecUc2 (spF + 0x8a0#64) h8a0_al.1) (bupd_intro _)
  have hc20_rec : (ptsToUninit (spF + 3104#64) 704 ∗ ptsToUninit (spF + 3808#64) 128 ∗
      ptsToUninit (spF + 3936#64) 8 ∗
      ptsTo (spF + 3944#64) .full (leBytes128 qu0) ∗
      ptsTo (spF + 3960#64) .full (leBytes128 qu1) ∗
      ptsTo (spF + 3976#64) .full (leBytes128 qu2) ∗
      ptsTo (spF + 3992#64) .full (leBytes64 wu3 ++ leBytes64 capCt2) ∗
      ptsTo (spF + 4008#64) .full (leBytes64 ptrCt2 ++ leBytes64 (BitVec.ofNat 64 ct2.length)) ∗
      ptsTo (spF + 4024#64) .full (leBytes64 capMac ++ leBytes64 ptrMac) ∗
      ptsToU64 (spF + 4040#64) .full (BitVec.ofNat 64 mac.length) ∗
      ptsToUninit (spF + 4048#64) 48) ⊢ |==> ptsToUninit (spF + 0xc20#64) 0x3e0 := by
    have s1 := bupd_uninit_join_off spF (o1 := 4040) (o2 := 4048) (n1 := 8) (n2 := 48) (n := 56)
      (bupd_uninit_u64 (spF + 4040#64) (BitVec.ofNat 64 mac.length)) (bupd_intro _)
    have s2 := bupd_uninit_join_off spF (o1 := 4024) (o2 := 4040) (n1 := 16) (n2 := 56) (n := 72)
      (bupd_uninit_ptsTo (spF + 4024#64) (leBytes64 capMac ++ leBytes64 ptrMac) rfl) s1
    have s3 := bupd_uninit_join_off spF (o1 := 4008) (o2 := 4024) (n1 := 16) (n2 := 72) (n := 88)
      (bupd_uninit_ptsTo (spF + 4008#64) (leBytes64 ptrCt2 ++ leBytes64 (BitVec.ofNat 64 ct2.length)) rfl) s2
    have s4 := bupd_uninit_join_off spF (o1 := 3992) (o2 := 4008) (n1 := 16) (n2 := 88) (n := 104)
      (bupd_uninit_ptsTo (spF + 3992#64) (leBytes64 wu3 ++ leBytes64 capCt2) rfl) s3
    have s5 := bupd_uninit_join_off spF (o1 := 3976) (o2 := 3992) (n1 := 16) (n2 := 104) (n := 120)
      (bupd_uninit_ptsTo (spF + 3976#64) (leBytes128 qu2) (leBytes128_length qu2)) s4
    have s6 := bupd_uninit_join_off spF (o1 := 3960) (o2 := 3976) (n1 := 16) (n2 := 120) (n := 136)
      (bupd_uninit_ptsTo (spF + 3960#64) (leBytes128 qu1) (leBytes128_length qu1)) s5
    have s7 := bupd_uninit_join_off spF (o1 := 3944) (o2 := 3960) (n1 := 16) (n2 := 136) (n := 152)
      (bupd_uninit_ptsTo (spF + 3944#64) (leBytes128 qu0) (leBytes128_length qu0)) s6
    have s8 := bupd_uninit_join_off spF (o1 := 3936) (o2 := 3944) (n1 := 8) (n2 := 152) (n := 160)
      (bupd_intro _) s7
    have s9 := bupd_uninit_join_off spF (o1 := 3808) (o2 := 3936) (n1 := 128) (n2 := 160) (n := 288)
      (bupd_intro _) s8
    exact Entails.trans (by sep_perm)
      (bupd_uninit_join_off spF (o1 := 3104) (o2 := 3808) (n1 := 704) (n2 := 288) (n := 992) (bupd_intro _) s9)
  refine reaches_bupd_focus hdrop_mac ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_bupd_focus hdrop_ct2 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_bupd_focus h8a0_pack ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_bupd_focus hc20_rec ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_drop_subAtom ct1SampledEkEntrySubAtom
    (shiftAtomPl pl statesRecvAtom.id ct1SampledEkEntrySubAtom.id 0x1df8) ?_
  refine reaches_bind_regs fun rCur hrCur => ?_
  exact Reaches.mono_pre
    (by unfold FrameSavedOwn; dsimp only [spF]; sep_frame; try exact Entails.rfl)
    (ct1Sampled_some_ack_tail deps contracts rb rCur outPtr selfPtr msgPtr dqMsg dqLog logVal
      s msg d1 uc2 enc2 capMac ptrMac capCt2 ptrCt2
      w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
      physAvail slotsAvail pa5 sa4
      hsp16 hsp_bnd (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      hout_al hout_bnd hself_bnd hb1d0 hb1e0 hb210 hb390
      (by omega) (by omega) hcode hpl hrecv_eq)

end LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledEkSome
