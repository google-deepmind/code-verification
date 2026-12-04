/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom
import LibsignalBinary.Proofs.Spqr.StatesRecvArmBase
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAux
import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledStale
import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledSelf
import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledJoinAux
import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledNoneNoAck
import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledEk

/-!
# SPQR v1.6.0 `States::recv` `Ct1Sampled` Arm (`StatesRecvArmCt1Sampled`)

Top-level `AbiCallOk` proof for `States.ct1Sampled` (`tagWord ∈ {0#64, 1#64}`, `0x0424`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1Sampled

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepPersistent SepProp StackBelow
  CodeAtomLoaded ptsTo ptsToU64 ptsToUninit regsOwn
  pure_sepConj_intro_left bupd_intro
)
open Carbon.ObjLink (CodeAtom LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Chunk Message MlKem States spqrAuthApi spqrPolyApi
)
open LibsignalBinary.Proofs.Spqr.Defs (MessageOwn PolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (StatesOwn UnchunkedCt1SentOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (statesRecvAtom statesRecvSpec)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  LogFilterOff SpqrRecvCodeCtx SpqrRecvPlacement StatesWf
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SpqrChunkedRecvContracts)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  bupd_uninit_join_off bupd_uninit_join_zero
  epoch_gt_decide epoch_lt_decide epoch_trichotomy
  reaches_bupd_focus reaches_open_exists reaches_pure_focus reaches_to_uninit
  statesRecvPhysNeed statesRecvSlotsNeed statesRecvStackNeed
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  checkSubCodeAtom reaches_with_subAtom shiftAtomPl shiftAtomPl_atomAddr_self
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  EpilogueStageOwn FrameSavedOwn ValidRecvTagEntry epilogueStage_reclaim prologue_dispatch_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAux (
  Ct1SentVecs78 codeCtx_statesRecv codeCtx_statesRecvJt messageOwn_expose_tag msgTagByte
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledStale (
  Ct1SampledTailOwn PolyEncBodyOwn ct1Sampled_gt_reaches polyEncTagWord polyEncoderTag64Own_split
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledSelf (
  ct1Sampled_ign_reaches ct1Sampled_lt_reaches
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledJoinAux (
  reaches_bind_regs reaches_drop_subAtom
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledNoneNoAck (polyEncTagWord_cases)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledEk (
  ct1Sampled_ek_0x1df8_reaches ct1Sampled_ek_0x1dfc_reaches
)

/-! ## 1. Sub-Atoms (`0x0424..0x0448` & `0x13ec..0x1408`) & Pure Branch Lemmas -/

private def ct1SampledEpochSubAtom : CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0x0424 }
    align := 4
    bytes := [
      0x28#8, 0x04#8, 0x41#8, 0xf9#8, 0xf4#8, 0x02#8, 0x40#8, 0xf9#8, 0x9f#8, 0x02#8, 0x08#8, 0xeb#8, 0xe8#8, 0x97#8, 0x9f#8, 0x1a#8,
      0x08#8, 0x21#8, 0x9f#8, 0x5a#8, 0x08#8, 0x1d#8, 0x00#8, 0x72#8, 0x80#8, 0x7d#8, 0x00#8, 0x54#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8,
      0x21#8, 0xbb#8, 0x00#8, 0x54#8
    ]
    relocs := [] }

set_option maxRecDepth 80000 in
private theorem ct1SampledEpochSubAtom_ok :
    checkSubCodeAtom statesRecvAtom ct1SampledEpochSubAtom 0x0424 = true := by decide

private def ct1SampledTagSubAtom : CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0x13ec }
    align := 4
    bytes := [
      0xe8#8, 0x22#8, 0x40#8, 0x39#8, 0x1f#8, 0x09#8, 0x00#8, 0x71#8, 0x20#8, 0x50#8, 0x00#8, 0x54#8, 0x1f#8, 0x0d#8, 0x00#8, 0x71#8,
      0xa1#8, 0x61#8, 0x00#8, 0x54#8, 0x3a#8, 0x00#8, 0x80#8, 0x52#8, 0x7e#8, 0x02#8, 0x00#8, 0x14#8
    ]
    relocs := [] }

set_option maxRecDepth 80000 in
private theorem ct1SampledTagSubAtom_ok :
    checkSubCodeAtom statesRecvAtom ct1SampledTagSubAtom 0x13ec = true := by decide

private theorem ct1Sampled_recv_lt {F : ShaCompress} {K : MlKem}
    {s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F)}
    {msg : Message spqrPolyApi} (hlt : msg.epoch < s.uc.epoch) :
    States.recv K (.ct1Sampled s) msg = .ok { key := none, state := .ct1Sampled s } := by
  have hep : s.epoch = s.uc.epoch := rfl
  have hng : ¬ (s.uc.epoch < msg.epoch) := by rw [BitVec.lt_def] at hlt ⊢; omega
  unfold States.recv
  simp only [hep, gt_iff_lt, hng, hlt, ↓reduceIte]

private theorem ct1Sampled_recv_ign {F : ShaCompress} {K : MlKem}
    {s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F)}
    {msg : Message spqrPolyApi} (heq : msg.epoch = s.uc.epoch)
    (hne2 : ∀ c, msg.payload ≠ .ek c) (hne3 : ∀ c, msg.payload ≠ .ekCt1Ack c) :
    States.recv K (.ct1Sampled s) msg = .ok { key := none, state := .ct1Sampled s } := by
  have hep : s.epoch = s.uc.epoch := rfl
  unfold States.recv
  cases hp : msg.payload with
  | ek c => exact False.elim (hne2 c hp)
  | ekCt1Ack c => exact False.elim (hne3 c hp)
  | _ => simp only [hep, heq, gt_iff_lt, BitVec.lt_irrefl, ↓reduceIte]

private theorem msgTagByte_ne_ek_decide {p : CryptoVerification.LibsignalSpqrV1.MessagePayload spqrPolyApi}
    (hne2 : ∀ c, p ≠ .ek c) (hne3 : ∀ c, p ≠ .ekCt1Ack c) :
    (BitVec.zeroExtend 32 (msgTagByte p) == BitVec.truncate 32 2#64) = false ∧
    (BitVec.zeroExtend 32 (msgTagByte p) == BitVec.truncate 32 3#64) = false ∧
    (BitVec.zeroExtend 32 (msgTagByte p) != BitVec.truncate 32 3#64) = true ∧
    decide (BitVec.zeroExtend 32 (msgTagByte p) = BitVec.truncate 32 2#64) = false ∧
    decide (BitVec.zeroExtend 32 (msgTagByte p) = BitVec.truncate 32 3#64) = false := by
  cases hp : p with
  | ek c => exact False.elim (hne2 c hp)
  | ekCt1Ack c => exact False.elim (hne3 c hp)
  | _ => dsimp only [msgTagByte]; simp

private theorem stack_reclaim_1000 (spF : BitVec 64)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16) :
    (ptsToUninit spF 0x1b0 ∗
     EpilogueStageOwn spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
     ptsToUninit (spF + 0x3a0#64) 0x370 ∗
     ptsToUninit (spF + 0x710#64) 0x380 ∗
     ptsToUninit (spF + 0xa90#64) 0x570) ⊢ |==> ptsToUninit spF 0x1000 := by
  have u1 := bupd_uninit_join_off spF (o1 := 1808) (o2 := 2704) (n1 := 896) (n2 := 1392) (n := 2288)
    (bupd_intro _) (bupd_intro _)
  have u2 := bupd_uninit_join_off spF (o1 := 928) (o2 := 1808) (n1 := 880) (n2 := 2288) (n := 3168)
    (bupd_intro _) u1
  have u3 := bupd_uninit_join_off spF (o1 := 432) (o2 := 928) (n1 := 496) (n2 := 3168) (n := 3664)
    (epilogueStage_reclaim spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 hb1d0 hb1e0 hb210 hb390) u2
  exact Entails.trans (by sep_perm)
    (bupd_uninit_join_zero spF (n1 := 432) (n2 := 3664) (n := 4096) (bupd_intro _) u3)

private theorem pack_ct1SampledTail {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F)) :
    (PolyEncBodyOwn block (selfPtr + 8#64) s.sending_ct1 ∗
     UnchunkedCt1SentOwn block (selfPtr + 0x190#64) .full s.uc ∗
     PolyDecoderOwn block (selfPtr + 0x210#64) .full s.receiving_ek) ⊢
      Ct1SampledTailOwn block (selfPtr + 8#64) s := by
  unfold Ct1SampledTailOwn
  have h190 : (selfPtr + 8#64) + 0x188#64 = selfPtr + 0x190#64 := by rw [BitVec.add_assoc]; rfl
  have h210 : (selfPtr + 8#64) + 0x208#64 = selfPtr + 0x210#64 := by rw [BitVec.add_assoc]; rfl
  rw [h190, h210]; exact Entails.rfl

/-! ## 2. `0x13ec..0x1408`: Equal-Epoch Payload Dispatch -/

set_option maxHeartbeats 400000 in
private theorem ct1Sampled_eq_epoch_dispatch {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (rb r : MachineRegs) (outPtr selfPtr msgPtr : BitVec 64)
    (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx29 : r.x29 = (rb.sp - 0x10a0#64) + 0x1040#64)
    (hx19 : r.x19 = outPtr) (hx1 : r.x1 = selfPtr)
    (hx20 : r.x20 = msg.epoch) (hx21 : r.x21 = polyEncTagWord s.sending_ct1)
    (hx22 : r.x22 = (rb.sp - 0x10a0#64) + 0x710#64) (hx23 : r.x23 = msgPtr)
    (hx24 : r.x24 = (rb.sp - 0x10a0#64) + 0xee0#64) (hx28 : r.x28 = selfPtr + 0x108#64)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hwf : StatesWf (.ct1Sampled s))
    (heq : msg.epoch = s.uc.epoch)
    (hnp : !(States.recv K (.ct1Sampled s) msg).isPanic = true)
    (hp_ge : statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physAvail)
    (hs_ge : statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsAvail)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hpl : SpqrRecvPlacement pl) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x13ec#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       ptsToUninit (rb.sp - 0x10a0#64) 0x1b0 ∗
       EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0x370 ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 0x710#64) 0x380 ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 0xa90#64) 0x570 ∗
       FrameSavedOwn rb (statesRecvStackNeed deps contracts) ∗
       ptsToU64 selfPtr .full (polyEncTagWord s.sending_ct1) ∗
       PolyEncBodyOwn m.Block (selfPtr + 8#64) s.sending_ct1 ∗
       UnchunkedCt1SentOwn m.Block (selfPtr + 0x190#64) .full s.uc ∗
       PolyDecoderOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek ∗
       MessageOwn msgPtr dqMsg msg ∗ m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (statesRecvStackNeed deps contracts) ∗
        (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Sampled s) msg
          (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
          physAvail slotsAvail
          (statesRecvPhysNeed deps contracts (.ct1Sampled s))
          (statesRecvSlotsNeed deps contracts (.ct1Sampled s))
          (statesRecvStackNeed deps contracts)).post rb rb') := by
  refine reaches_with_subAtom statesRecvAtom ct1SampledTagSubAtom 0x13ec 0 hcode rfl
    ct1SampledTagSubAtom_ok fun _ _ _ => ?_
  refine Reaches.mono_pre
    (show _ ⊢ _ by sep_rw [messageOwn_expose_tag msgPtr dqMsg msg]; exact Entails.rfl) ?_
  refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro restMsg
  refine reaches_pure_focus (φ := (ptsToU64 msgPtr dqMsg msg.epoch ∗
      Carbon.ptsToU8 (msgPtr + 8#64) dqMsg (msgTagByte msg.payload) ∗ restMsg) ⊢
      MessageOwn msgPtr dqMsg msg) ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  intro hmsg_pack
  have hr : r = { r with
      sp := rb.sp - 0x10a0#64, x29 := (rb.sp - 0x10a0#64) + 0x1040#64,
      x19 := outPtr, x1 := selfPtr, x20 := msg.epoch, x21 := polyEncTagWord s.sending_ct1,
      x22 := (rb.sp - 0x10a0#64) + 0x710#64, x23 := msgPtr,
      x24 := (rb.sp - 0x10a0#64) + 0xee0#64, x28 := selfPtr + 0x108#64 } := by
    cases r; dsimp only at hrsp hx29 hx19 hx1 hx20 hx21 hx22 hx23 hx24 hx28 ⊢
    subst hrsp; subst hx29; subst hx19; subst hx1; subst hx20
    subst hx21; subst hx22; subst hx23; subst hx24; subst hx28; rfl
  rw [hr]
  by_cases hek2 : ∃ chunk, msg.payload = .ek chunk
  · rcases hek2 with ⟨chunk, hp⟩
    have htag : msgTagByte msg.payload = 2#8 := by rw [hp]; rfl
    rw [htag] at hmsg_pack ⊢
    sym_steps 3
    have hpc : (shiftAtomPl pl statesRecvAtom.id ct1SampledTagSubAtom.id 0x13ec).atomAddr
        ct1SampledTagSubAtom.id + 0xa0c#64 = pl.atomAddr statesRecvAtom.id + 0x1df8#64 := by
      rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc]
    refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [hmsg_pack]; exact Entails.rfl) ?_
    refine reaches_drop_subAtom ct1SampledTagSubAtom
      (shiftAtomPl pl statesRecvAtom.id ct1SampledTagSubAtom.id 0x13ec) ?_
    refine reaches_bind_regs fun rCur hrCur => ?_
    exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
      (ct1Sampled_ek_0x1df8_reaches deps contracts rb rCur outPtr selfPtr msgPtr dqMsg dqLog logVal
        s msg chunk w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 physAvail slotsAvail
        hsp16 hsp_bnd (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
        (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
        hout_al hout_bnd hself_al hself_bnd hb1d0 hb1e0 hb210 hb390
        hwf heq hp hnp hp_ge hs_ge hcode hpl)
  · by_cases hek3 : ∃ chunk, msg.payload = .ekCt1Ack chunk
    · rcases hek3 with ⟨chunk, hp⟩
      have htag : msgTagByte msg.payload = 3#8 := by rw [hp]; rfl
      rw [htag] at hmsg_pack ⊢
      sym_steps 7
      have hpc : (shiftAtomPl pl statesRecvAtom.id ct1SampledTagSubAtom.id 0x13ec).atomAddr
          ct1SampledTagSubAtom.id + 0xa10#64 = pl.atomAddr statesRecvAtom.id + 0x1dfc#64 := by
        rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
      rw [hpc]
      refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [hmsg_pack]; exact Entails.rfl) ?_
      refine reaches_drop_subAtom ct1SampledTagSubAtom
        (shiftAtomPl pl statesRecvAtom.id ct1SampledTagSubAtom.id 0x13ec) ?_
      refine reaches_bind_regs fun rCur hrCur => ?_
      exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
        (ct1Sampled_ek_0x1dfc_reaches deps contracts rb rCur outPtr selfPtr msgPtr dqMsg dqLog logVal
          s msg chunk true w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 physAvail slotsAvail
          hsp16 hsp_bnd (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
          (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
          (by rw [hrCur]; rfl) (by rw [hrCur])
          hout_al hout_bnd hself_al hself_bnd hb1d0 hb1e0 hb210 hb390
          hwf heq (Or.inr ⟨rfl, hp⟩) hnp hp_ge hs_ge hcode hpl)
    · have hne2 : ∀ c, msg.payload ≠ .ek c := fun c hc => hek2 ⟨c, hc⟩
      have hne3 : ∀ c, msg.payload ≠ .ekCt1Ack c := fun c hc => hek3 ⟨c, hc⟩
      have hrecv_eq := ct1Sampled_recv_ign (K := K) heq hne2 hne3
      rcases msgTagByte_ne_ek_decide hne2 hne3 with ⟨hb2, hb3, hne3_b, hd2, hd3⟩
      sym_steps 2
      try simp only [hb2, hb3, hne3_b, hd2, hd3]
      sym_steps 2
      try simp only [hb2, hb3, hne3_b, hd2, hd3]
      sym_steps 1
      have hpc : (shiftAtomPl pl statesRecvAtom.id ct1SampledTagSubAtom.id 0x13ec).atomAddr
          ct1SampledTagSubAtom.id + 0xc44#64 = pl.atomAddr statesRecvAtom.id + 0x2030#64 := by
        rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
      rw [hpc]
      refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [hmsg_pack]; exact Entails.rfl) ?_
      refine reaches_bupd_focus
        (stack_reclaim_1000 (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
          hb1d0 hb1e0 hb210 hb390) ?_
        (hperm := by sep_frame; try exact Entails.rfl)
      refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [pack_ct1SampledTail m.Block selfPtr s]; exact Entails.rfl) ?_
      refine reaches_drop_subAtom ct1SampledTagSubAtom
        (shiftAtomPl pl statesRecvAtom.id ct1SampledTagSubAtom.id 0x13ec) ?_
      refine reaches_bind_regs fun rCur hrCur => ?_
      exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
        (ct1Sampled_ign_reaches deps contracts rb rCur outPtr selfPtr msgPtr dqMsg dqLog logVal
          s msg physAvail slotsAvail hsp16 hsp_bnd
          (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
          hout_al hout_bnd hself_al hself_bnd hcode hpl hrecv_eq)

/-! ## 3. Top-Level `arm_ct1Sampled_ok` (`AbiCallOk` on `statesRecvSpec`) -/

set_option maxHeartbeats 400000 in
theorem arm_ct1Sampled_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (hwf : StatesWf (.ct1Sampled s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Sampled s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.ct1Sampled s))
        (statesRecvSlotsNeed deps contracts (.ct1Sampled s))
        (statesRecvStackNeed deps contracts)) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp16
  have hcode := codeCtx_statesRecv hctx
  have hjt := codeCtx_statesRecvJt hctx
  have hstk : 0x10a0 ≤ statesRecvStackNeed deps contracts := by unfold statesRecvStackNeed; omega
  dsimp only [statesRecvSpec]
  refine reaches_pure_focus (φ :=
    rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = msgPtr ∧
    outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x3c0 ≤ 2 ^ 64 ∧
    selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧
    msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
    !((States.ct1Sampled s).recv K msg).isPanic ∧
    statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physAvail ∧
    statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsAvail)
    (fun ⟨hx0, hx1, hx2, _, hout_al, hout_bnd, _, hself_al, hself_bnd,
      _, _, _, hnp, hp_ge, hs_ge⟩ => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  unfold StatesOwn; dsimp only
  refine reaches_pure_focus (φ := selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (fun _ => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  refine Reaches.mono_pre
    (show _ ⊢ _ by sep_rw [polyEncoderTag64Own_split m.Block selfPtr s.sending_ct1]; exact Entails.rfl) ?_
  refine reaches_pure_focus (φ := selfPtr.toNat + 0x190 ≤ 2 ^ 64) (fun _ => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  have hvalid : ValidRecvTagEntry (polyEncTagWord s.sending_ct1) 0x0424#64 := by
    rcases polyEncTagWord_cases s.sending_ct1 with h0 | h1
    · rw [h0]; unfold ValidRecvTagEntry; simp
    · rw [h1]; unfold ValidRecvTagEntry; simp
  rw [← hx1] at hself_bnd hself_al
  have htag_x1 : ptsToU64 selfPtr .full (polyEncTagWord s.sending_ct1) =
      ptsToU64 rb.x1 .full (polyEncTagWord s.sending_ct1) := by rw [hx1]
  refine Reaches.mono_pre (show _ ⊢ _ by rw [htag_x1]; sep_frame; try exact Entails.rfl)
    (prologue_dispatch_ok rb (statesRecvStackNeed deps contracts)
      (polyEncTagWord s.sending_ct1) 0x0424#64 hsp16 hstk hself_bnd hself_al hcode hjt hvalid
      fun w8 w9 w10 w11 ps0 spill424 w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
        hsp424 hb1d0 hb1e0 hb210 hb390 hsp_bnd => ?_)
  rw [hx0, hx1, hx2]; rw [hx1] at hself_bnd hself_al
  refine reaches_to_uninit (rb.sp - 0x10a0#64) (bs := leBytes64 0#64 ++ spill424) 0x1b0
    (by simp [hsp424]) ?_ (hperm := by sep_frame; try exact Entails.rfl)
  -- Step 0x0424..0x0448: compare msg.epoch vs s.uc.epoch
  refine Reaches.mono_pre (show _ ⊢ ctx ∗ _ by sep_frame; try exact Entails.rfl) ?_
  refine reaches_with_subAtom statesRecvAtom ct1SampledEpochSubAtom 0x0424 0 hcode rfl
    ct1SampledEpochSubAtom_ok fun _ _ _ => ?_
  have huc_split : UnchunkedCt1SentOwn m.Block (selfPtr + 0x190#64) .full s.uc ⊢
      ⌜(selfPtr + 0x190#64).toNat + 0x80 ≤ 2 ^ 64⌝ ∗
      Ct1SentVecs78 m.Block (selfPtr + 0x190#64) s.uc ∗
      ptsToU64 (selfPtr + 520#64) .full s.uc.epoch := by
    unfold UnchunkedCt1SentOwn Ct1SentVecs78
    have h520 : (selfPtr + 0x190#64) + 0x78#64 = selfPtr + 520#64 := by rw [BitVec.add_assoc]; rfl
    rw [h520]; sep_perm
  have huc_pack : (Ct1SentVecs78 m.Block (selfPtr + 0x190#64) s.uc ∗
      ptsToU64 (selfPtr + 520#64) .full s.uc.epoch) ⊢
      UnchunkedCt1SentOwn m.Block (selfPtr + 0x190#64) .full s.uc := by
    unfold UnchunkedCt1SentOwn Ct1SentVecs78
    have h520 : (selfPtr + 0x190#64) + 0x78#64 = selfPtr + 520#64 := by rw [BitVec.add_assoc]; rfl
    rw [h520]
    exact pure_sepConj_intro_left (RelocOwn.add_ofNat_bound (n1 := 0x190) (n2 := 0x80) (by omega)) (by sep_perm)
  refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [huc_split]; exact Entails.rfl) ?_
  refine reaches_pure_focus (φ := (selfPtr + 0x190#64).toNat + 0x80 ≤ 2 ^ 64) (fun _ => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  refine Reaches.mono_pre
    (show _ ⊢ _ by sep_rw [messageOwn_expose_tag msgPtr dqMsg msg]; exact Entails.rfl) ?_
  refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro restMsg
  refine reaches_pure_focus (φ := (ptsToU64 msgPtr dqMsg msg.epoch ∗
      Carbon.ptsToU8 (msgPtr + 8#64) dqMsg (msgTagByte msg.payload) ∗ restMsg) ⊢
      MessageOwn msgPtr dqMsg msg) ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  intro hmsg_pack
  rcases epoch_trichotomy msg.epoch s.uc.epoch with heq | hgt | hlt
  · -- msg.epoch = s.uc.epoch -> 0x13ec
    have heq_dec : decide (msg.epoch ≤ s.uc.epoch) = true ∧ decide (s.uc.epoch ≤ msg.epoch) = true ∧
        decide (msg.epoch < s.uc.epoch) = false ∧ decide (s.uc.epoch < msg.epoch) = false ∧
        (msg.epoch == s.uc.epoch) = true ∧ decide (msg.epoch = s.uc.epoch) = true := by
      simp [heq]
    sym_steps 6
    try simp only [heq_dec]
    sym_steps 1
    have hpc : (shiftAtomPl pl statesRecvAtom.id ct1SampledEpochSubAtom.id 0x0424).atomAddr
        ct1SampledEpochSubAtom.id + 0xfc8#64 = pl.atomAddr statesRecvAtom.id + 0x13ec#64 := by
      rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc]
    refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [hmsg_pack]; exact Entails.rfl) ?_
    refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [huc_pack]; exact Entails.rfl) ?_
    refine reaches_drop_subAtom ct1SampledEpochSubAtom
      (shiftAtomPl pl statesRecvAtom.id ct1SampledEpochSubAtom.id 0x0424) ?_
    refine reaches_bind_regs fun rCur hrCur => ?_
    exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
      (ct1Sampled_eq_epoch_dispatch deps contracts rb rCur outPtr selfPtr msgPtr dqMsg dqLog logVal
        s msg w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 physAvail slotsAvail
        hsp16 hsp_bnd (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
        (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
        (by rw [hrCur]) (by rw [hrCur])
        hout_al hout_bnd hself_al hself_bnd hb1d0 hb1e0 hb210 hb390
        hwf heq (by simpa using hnp) hp_ge hs_ge hcode hpl)
  · -- s.uc.epoch < msg.epoch -> 0x0448
    rcases epoch_gt_decide hgt with ⟨hd_lt, hd_le, hd_le2, hd_eq⟩
    sym_steps 6
    try simp only [hd_lt, hd_le, hd_le2, hd_eq]
    sym_steps 3
    have hpc : (shiftAtomPl pl statesRecvAtom.id ct1SampledEpochSubAtom.id 0x0424).atomAddr
        ct1SampledEpochSubAtom.id + 0x24#64 = pl.atomAddr statesRecvAtom.id + 0x0448#64 := by
      rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc]
    refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [hmsg_pack]; exact Entails.rfl) ?_
    refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [huc_pack]; exact Entails.rfl) ?_
    refine reaches_bupd_focus
      (stack_reclaim_1000 (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
        hb1d0 hb1e0 hb210 hb390) ?_
      (hperm := by sep_frame; try exact Entails.rfl)
    refine reaches_drop_subAtom ct1SampledEpochSubAtom
      (shiftAtomPl pl statesRecvAtom.id ct1SampledEpochSubAtom.id 0x0424) ?_
    refine reaches_bind_regs fun rCur hrCur => ?_
    exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
      (ct1Sampled_gt_reaches deps contracts rb rCur outPtr selfPtr msgPtr dqMsg dqLog logVal
        s msg physAvail slotsAvail hsp16 hsp_bnd
        (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
        hout_al hout_bnd hself_al (by omega) hcode hpl hgt)
  · -- msg.epoch < s.uc.epoch -> 0x1ba8
    rcases epoch_lt_decide hlt with ⟨hd_lt, hd_le, hd_le2, hd_eq⟩
    sym_steps 6
    try simp only [hd_lt, hd_le, hd_le2, hd_eq]
    sym_steps 3
    have hpc : (shiftAtomPl pl statesRecvAtom.id ct1SampledEpochSubAtom.id 0x0424).atomAddr
        ct1SampledEpochSubAtom.id + 0x1784#64 = pl.atomAddr statesRecvAtom.id + 0x1ba8#64 := by
      rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc]
    refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [hmsg_pack]; exact Entails.rfl) ?_
    refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [huc_pack]; exact Entails.rfl) ?_
    refine reaches_bupd_focus
      (stack_reclaim_1000 (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
        hb1d0 hb1e0 hb210 hb390) ?_
      (hperm := by sep_frame; try exact Entails.rfl)
    refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [pack_ct1SampledTail m.Block selfPtr s]; exact Entails.rfl) ?_
    refine reaches_drop_subAtom ct1SampledEpochSubAtom
      (shiftAtomPl pl statesRecvAtom.id ct1SampledEpochSubAtom.id 0x0424) ?_
    refine reaches_bind_regs fun rCur hrCur => ?_
    exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
      (ct1Sampled_lt_reaches deps contracts rb rCur outPtr selfPtr msgPtr dqMsg dqLog logVal
        s msg physAvail slotsAvail hsp16 hsp_bnd
        (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
        hout_al hout_bnd hself_al hself_bnd hcode hpl (ct1Sampled_recv_lt hlt))

end LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1Sampled
