/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiV1Chain -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.MsgCodecDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.InitApiInner
import LibsignalBinary.Proofs.Spqr.StatesRecv
import LibsignalBinary.Proofs.Spqr.StatesFromPbWf

/-!
# SPQR v1.6.0 `spqr::recv` V1 `States::recv` & `chain_from` Dispatch (`+0x6d0 .. +0x748`)

Verifies `spqr::recv` from `+0x6d0` (`States::recv` -> `+0x9b0..+0x9cc` error or `memcpy` to
`sp + 0x3d0` + `EpochSecret` spill + `cbz x22` unreachable + fractional `OptVnRefOwn` `chain_from`
call -> `recv_at_74c`) in ([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiV1StatesRecv

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (Qp SepProp SepPersistent Dfrac Entails MachineRegs emp ptsTo ptsToU64 ptsToUninit
  regsOwn StackBelow Reaches ptsTo_append ptsToUninit_add sepConj_assoc sepConj_mono
  sepImp_mp_symm)
open Carbon.Pure (word128OfBytesLE_leBytes128)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem Epoch EpochSecret Chain VersionNegotiationPB
  PqRatchetState V1State States Message MsgPreamble PqRatchetStatePB
  V1Recv spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith recv)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn OptVersionNegotiationPBOwn
  OptChainPBOwn MessageOwn ChainResultOwn)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesDefs (StatesOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrRecvAtom StatesRecvResultOwn RecvResultOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecv (
  statesRecvCt1AckByteSpec_frameX16 statesRecvCt1AckByteSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (MessageOwnCt1AckByte)
open LibsignalBinary.Proofs.Spqr.StatesFromPbWf (states_from_pb_wf)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SimdD8To15Eq sp_off_props)
open LibsignalBinary.Proofs.Spqr.InitApiInner (split_uninit_off simd_stepN
  reaches_unpack_budget_4th reaches_drop_pure_6)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (OptVnRefOwn
  chainFromSpec_frameX16 chainFromSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (SpqrTopApiDeps recvStackNeed recvPhysNeed recvSlotsNeed)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (RecvEnv RecvRelocFacts OptVnWordOwn PreSlotOwn
  optVnPB_to_word recvV1Post RecvAt370 RecvAt9cc RecvAta50)
open LibsignalBinary.Proofs.Spqr.TopApiV1Reloc (messageOwn_to_uninit statesOwn_unpack_word0)
open LibsignalBinary.Proofs.Spqr.TopApiV1Pure (OptEpochResidualOwn
  recvV1Post_statesRecv_not_panic recvV1Post_statesRecv_err
  recvV1Post_epoch_ne_zero optEpochSecretOwn_unpack pack_recvResult_err_full)
open LibsignalBinary.Proofs.Spqr.TopApiV1Helpers (OptVnHalfResidualOwn
  optVnWordOwn_split_ref optVnWordOwn_rejoin_ref)
open LibsignalBinary.Proofs.Spqr.TopApiV1Encode (reaches_entails_4th reaches_focus_4th
  reaches_exists_4th reaches_pure_head_4th reaches_reloc_at reaches_materialize_at
  reaches_bupd_4th reaches_forget_4th reaches_forget_u64_4th reaches_merge_uninit_4th
  spF_align16 not_decide_isPanic RecvFrameRegsSaved recvFrameSavedOwn_eq simd_of_eq sn_bounds
  ptsTo_24_split_16_8 ptsTo_24_split_16_8_ptr)
open LibsignalBinary.Proofs.Spqr.TopApiV1Finish (budget_step_need budget_step_rem)
open LibsignalBinary.Proofs.Spqr.TopApiV1Chain (add_one_ne_zero_of_ne_niche recvAfterChainFromCost recv_at_74c)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  statesRecvCt1AckByteSpec_frameX16 statesRecvCt1AckByteSpec_frameX30
  chainFromSpec_frameX16 chainFromSpec_frameX30
  word128OfBytesLE_leBytes128

attribute [local irreducible]
  recvPhysNeed recvSlotsNeed recvStackNeed RecvResultOwn recv
  PreSlotOwn OptVnWordOwn OptVnRefOwn OptVnHalfResidualOwn OptEpochResidualOwn
  OptVersionNegotiationPBOwn OptChainPBOwn MessageOwn MessageOwnCt1AckByte
  StatesOwn ChainResultOwn SpqrByteVecOwn

/-! ## 1. `920` B `StatesOwn` Tail Split & Cost Unfolding Helpers -/

theorem ptsTo_920_split_24_896 (b o o16 o24 : BitVec 64) {bs : List (BitVec 8)}
    (h : bs.length = 920)
    (ho16 : o + 16#64 = o16 := by rfl) (ho24 : o + 24#64 = o24 := by rfl) :
    ptsTo (b + o) .full bs =
      (ptsTo (b + o) .full (leBytes128 (word128OfBytesLE (bs.take 24) 0)) ∗
       ptsTo (b + o16) .full (leBytes64 (word64OfBytesLE ((bs.take 24).drop 16) 0)) ∗
       ptsTo (b + o24) .full (bs.drop 24)) := by
  have ht24 : (bs.take 24).length = 24 := by simp [h]
  have ha24 : (b + o) + 24#64 = b + o24 := by subst ho24; rw [BitVec.add_assoc]
  conv_lhs => rw [← List.take_append_drop 24 bs]
  rw [ptsTo_append (by simp [h]), ht24, ha24, ptsTo_24_split_16_8 b o o16 ht24 ho16]
  simp only [sepConj_assoc]

@[expose] def recvAfterDeserCost {F : ShaCompress} (K : MlKem)
    (fpCost : V1State → Nat)
    (srCost : States spqrPolyApi (spqrAuthApi F) → Message spqrPolyApi → Nat)
    (cfCost : Option CryptoVerification.LibsignalSpqrV1.ChainPB → Option VersionNegotiationPB → Nat)
    (aeCost : Chain → EpochSecret → Nat)
    (rkCost : Chain → Epoch → BitVec 32 → Nat)
    (stPbCost : States spqrPolyApi (spqrAuthApi F) → Nat)
    (chPbCost : Chain → Nat)
    (encCost : PqRatchetState → Nat)
    (mp : MsgPreamble) (statePb : PqRatchetStatePB V1State) (pb : V1State)
    (sckaMsg : Message spqrPolyApi) : Nat :=
  fpCost pb +
  match States.from_pb spqrPolyApi (spqrAuthApi F) pb with
  | .error _ => 0
  | .ok st0 =>
    srCost st0 sckaMsg +
    match st0.recv K sckaMsg with
    | .error _ => 0
    | .ok rOut =>
      if mp.epoch == 0#64 then 0
      else
        cfCost statePb.chain statePb.versionNegotiation +
        recvAfterChainFromCost aeCost rkCost stPbCost chPbCost encCost mp statePb rOut

/-! ## 2. `States::recv` -> `chain_from` (`+0x6d0 .. +0x748`, `recv_at_6d0`) -/

set_option maxHeartbeats 400000 in
private theorem recv_at_6d0_err {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d) (hrel : RecvRelocFacts F m.Block)
    (h9cc : ∀ cur dropPre preVn preInner stVn stChain pa sa,
      RecvAt9cc e cur dropPre preVn preInner stVn stChain pa sa)
    (cur : MachineRegs) (x20Orig : BitVec 64) (dropPre : Bool)
    (preVn : Option VersionNegotiationPB) (preInner : Option PqRatchetState.Inner)
    (statePb : PqRatchetStatePB V1State)
    (err : CryptoVerification.LibsignalSpqrV1.Error) (pa2 sa2 : Nat)
    (hsp_cur : cur.sp = e.rb.sp - 0x1380#64) (hx29 : cur.x29 = e.fp)
    (hx19 : cur.x19 = e.sretPtr) (hx20 : cur.x20 = x20Orig)
    (hx27 : cur.x27 = (e.rb.sp - 0x1380#64) + 0x790#64)
    (hx28 : cur.x28 = (if dropPre then 1#64 else 0#64)) (hsimd : SimdD8To15Eq e.rb cur)
    (hrecv_err : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .error (.err err))
    (hpa_rem : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa2)
    (hsa_rem : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa2) :
    let spF := e.rb.sp - 0x1380#64
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x6d4#64)
      (ctx ∗ regsOwn cur ∗ StackBelow spF (recvStackNeed d - 0x1380) ∗ RecvFrameRegsSaved e.rb ∗
        PreSlotOwn m.Block spF x20Orig dropPre preVn preInner ∗
        OptVersionNegotiationPBOwn m.Block (spF + 0x160#64) .full statePb.versionNegotiation ∗
        OptChainPBOwn m.Block (spF + 0x190#64) .full statePb.chain ∗
        ptsToUninit (spF + 0x1e0#64) 0x1c0 ∗ ptsToUninit (spF + 0x3a0#64) 0x3f0 ∗
        StatesRecvResultOwn (F := F) m.Block (spF + 0x790#64) .full (.error (.err err)) ∗
        ptsToUninit (spF + 0xb50#64) 0x3a8 ∗ ptsToUninit (spF + 0xef8#64) 0x3a0 ∗
        ptsToUninit (spF + 0x1298#64) 0x88 ∗ ptsToUninit e.sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗ m.Heap pa2 sa2 ∗ e.extraPre)
      e.exitPost := by
  intro spF
  have hcode := e.hcode; have hspF_al := spF_align16 e.hsp e.hsp_bound
  have hsret_al := e.hsret_al; have hsret_bnd := e.hsret_bnd
  dsimp only [spF] at *
  have hcur : cur = { cur with
      sp := e.rb.sp - 0x1380#64, x29 := e.fp, x19 := e.sretPtr, x20 := x20Orig,
      x27 := (e.rb.sp - 0x1380#64) + 0x790#64,
      x28 := if dropPre then 1#64 else 0#64 } := by cases cur; simp_all
  conv in regsOwn _ => rw [hcur]
  obtain ⟨_, _, h790_bnd3c0⟩ := sp_off_props e.rb.sp 0x1380 0x790 0x3c0 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine reaches_focus_4th
    (P := StatesRecvResultOwn (F := F) m.Block ((e.rb.sp - 0x1380#64) + 0x790#64) .full (.error (.err err)))
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [StatesRecvResultOwn]
  refine reaches_exists_4th fun tail928 => ?_
  simp only [sepConj_assoc]
  refine reaches_pure_head_4th fun ⟨_, htail928⟩ => ?_
  have h798 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0x798#64 := by
    rw [BitVec.add_assoc]; rfl
  have h7b0 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 0x20#64 = (e.rb.sp - 0x1380#64) + 0x7b0#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [h798, h7b0]
  have h798_bnd24 : ((e.rb.sp - 0x1380#64) + 0x798#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [← h798]; exact add_ofNat_bound (n1 := 8) (n2 := 24) (by omega)
  refine reaches_reloc_at (by sep_frame; exact Entails.rfl)
    (hrel.reloc_err err) h798_bnd24 fun errBs Herr herr_len herr_rec => ?_
  rw [ptsTo_24_split_16_8 (e.rb.sp - 0x1380#64) 0x798#64 0x7a8#64 herr_len,
      split_uninit_off (e.rb.sp - 0x1380#64) 0x3a0#64 0x770#64 0x3d0 0x20 0x3f0,
      split_uninit_off (e.rb.sp - 0x1380#64) 0x770#64 0x788#64 24 8 0x20,
      split_uninit_off (e.rb.sp - 0x1380#64) 0x770#64 0x780#64 16 8 24]
  have hsret_split : ptsToUninit e.sretPtr 0x30 =
      (ptsToUninit e.sretPtr 8 ∗ ptsToUninit (e.sretPtr + 8#64) 16 ∗
       ptsToUninit (e.sretPtr + 0x18#64) 8 ∗ ptsToUninit (e.sretPtr + 0x20#64) 16) := by
    have h1 := ptsToUninit_add (addr := e.sretPtr) (m := 8) (n := 40) (by decide)
    have h2 := ptsToUninit_add (addr := e.sretPtr + 8#64) (m := 16) (n := 24) (by decide)
    have h3 := ptsToUninit_add (addr := e.sretPtr + 0x18#64) (m := 8) (n := 16) (by decide)
    have ha1 : (e.sretPtr + 8#64) + 16#64 = e.sretPtr + 0x18#64 := by rw [BitVec.add_assoc]; rfl
    have ha2 : (e.sretPtr + 0x18#64) + 8#64 = e.sretPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
    rw [h1, h2, ha1, h3, ha2]
  rw [hsret_split, ← h798]
  simp only [sepConj_assoc]
  sym_steps to 0x9cc
  rw [h798]
  refine reaches_materialize_at (e.sretPtr + 0x20#64) 16 (by sep_frame; exact Entails.rfl)
    fun tail16 htail16 => ?_
  have herr_pack :
      (ptsTo e.sretPtr .full (leBytes64 (-1#64)) ∗
        ptsTo (e.sretPtr + 8#64) .full (leBytes128 (word128OfBytesLE errBs 0)) ∗
        ptsTo (e.sretPtr + 0x18#64) .full (leBytes64 (word64OfBytesLE (errBs.drop 16) 0)) ∗
        Herr ∗ ptsTo (e.sretPtr + 0x20#64) .full tail16) ⊢
      RecvResultOwn m.Block e.sretPtr .full
        (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) := by
    have hm1 : (-1#64 : BitVec 64) = vecNoneNicheWord := rfl
    rw [hm1, hrecv_err]
    have ha18 : e.sretPtr + 0x18#64 = (e.sretPtr + 8#64) + 16#64 := by rw [BitVec.add_assoc]; rfl
    have hsret8_bnd24 : (e.sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := 8) (n2 := 24) (by have := e.hsret_bnd; omega)
    rw [ha18]
    refine Entails.trans ?_ (pack_recvResult_err_full m.Block e.sretPtr err tail16 e.hsret_bnd htail16)
    have hfold24 := (ptsTo_24_split_16_8_ptr (e.sretPtr + 8#64) herr_len).symm
    refine Entails.trans ?_
      (sepConj_mono Entails.rfl (sepConj_mono (herr_rec (e.sretPtr + 8#64) hsret8_bnd24) Entails.rfl))
    refine Entails.trans ?_
      (sepConj_mono Entails.rfl (sepConj_mono (sepConj_mono (Entails.of_eq hfold24) Entails.rfl) Entails.rfl))
    dsimp only [ptsToU64, vecNoneNicheWord]
    sep_perm
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) herr_pack ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x770#64) 16 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x780#64) 8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64_4th ((e.rb.sp - 0x1380#64) + 0x790#64) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x798#64) 16 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x7a8#64) 8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x7b0#64) 928 (by sep_frame; exact Entails.rfl) ?_ htail928
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xef8#64 0x1298#64 0x3a0 0x88 (0x1320 - 0xef8) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb50#64 0xef8#64 0x3a8 (0x1320 - 0xef8) (0x1320 - 0xb50) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x798#64 0x7a8#64 16 8 24 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x798#64 8 24 0x20 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x7b0#64 0x20 928 0x3c0 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0xb50#64 0x3c0 (0x1320 - 0xb50) (0x1320 - 0x790) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x770#64 0x780#64 16 8 24 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x770#64 0x788#64 24 8 0x20 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x770#64 0x790#64 0x20 (0x1320 - 0x790) (0x1320 - 0x770) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x3a0#64 0x770#64 0x3d0 (0x1320 - 0x770) (0x1320 - 0x3a0) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x1e0#64 0x3a0#64 0x1c0 (0x1320 - 0x3a0) (0x1320 - 0x1e0) (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rbCur
  refine Reaches.mono_pre ?_
    (h9cc rbCur dropPre preVn preInner statePb.versionNegotiation statePb.chain pa2 sa2
      rfl (simd_of_eq hsimd)
      (by dsimp +zetaDelta only; generalize dropPre = b; cases b <;> decide)
      hpa_rem hsa_rem)
  dsimp only [RecvEnv.spF]; rw [recvFrameSavedOwn_eq]; sep_perm

set_option maxHeartbeats 400000 in
theorem recv_at_6d0 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d) (hrel : RecvRelocFacts F m.Block)
    (h370 : ∀ cur dropPre preVn preInner pa sa, RecvAt370 e cur dropPre preVn preInner pa sa)
    (h9cc : ∀ cur dropPre preVn preInner stVn stChain pa sa,
      RecvAt9cc e cur dropPre preVn preInner stVn stChain pa sa)
    (ha50 : ∀ cur dropPre preVn preInner stVn pa sa,
      RecvAta50 e cur dropPre preVn preInner stVn pa sa)
    (cur : MachineRegs) (x20Orig : BitVec 64) (mp : MsgPreamble) (dropPre : Bool)
    (preVn : Option VersionNegotiationPB) (preInner : Option PqRatchetState.Inner)
    (statePb : PqRatchetStatePB V1State) (pb : V1State)
    (sckaMsg : Message spqrPolyApi) (st0 : States spqrPolyApi (spqrAuthApi F))
    (pa1 sa1 : Nat)
    (hsp_cur : cur.sp = e.rb.sp - 0x1380#64) (hx29 : cur.x29 = e.fp)
    (hx0 : cur.x0 = (e.rb.sp - 0x1380#64) + 0x790#64)
    (hx1 : cur.x1 = (e.rb.sp - 0x1380#64) + 0xef8#64)
    (hx2 : cur.x2 = (e.rb.sp - 0x1380#64) + 0x370#64)
    (hx19 : cur.x19 = e.sretPtr) (hx20 : cur.x20 = x20Orig)
    (hx21 : BitVec.truncate 32 cur.x21 = mp.index) (hx22 : cur.x22 = mp.epoch)
    (hx24 : cur.x24 = (e.rb.sp - 0x1380#64) + 0x790#64)
    (hx26 : cur.x26 = (e.rb.sp - 0x1380#64) + 0xef8#64)
    (hx27 : cur.x27 = (e.rb.sp - 0x1380#64) + 0x790#64)
    (hx28 : cur.x28 = (if dropPre then 1#64 else 0#64))
    (hsimd : SimdD8To15Eq e.rb cur)
    (hinner : statePb.inner = some pb)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0)
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = recvV1Post F K mp statePb)
    (hpa_need : d.statesRecvPhys st0 sckaMsg +
      (match st0.recv K sckaMsg with
       | .error _ => 0
       | .ok rOut => if mp.epoch == 0#64 then 0 else
           d.chainFromPhys statePb.chain statePb.versionNegotiation +
           recvAfterChainFromCost d.chainAddEpochPhys d.chainRecvKeyPhys
             d.statesIntoPbPhys d.chainIntoPbPhys d.encPhys mp statePb rOut) ≤ pa1)
    (hpa_rem : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa1 -
      (d.statesRecvPhys st0 sckaMsg +
        (match st0.recv K sckaMsg with
         | .error _ => 0
         | .ok rOut => if mp.epoch == 0#64 then 0 else
             d.chainFromPhys statePb.chain statePb.versionNegotiation +
             recvAfterChainFromCost d.chainAddEpochPhys d.chainRecvKeyPhys
               d.statesIntoPbPhys d.chainIntoPbPhys d.encPhys mp statePb rOut)))
    (hsa_need : d.statesRecvSlots st0 sckaMsg +
      (match st0.recv K sckaMsg with
       | .error _ => 0
       | .ok rOut => if mp.epoch == 0#64 then 0 else
           d.chainFromSlots statePb.chain statePb.versionNegotiation +
           recvAfterChainFromCost d.chainAddEpochSlots d.chainRecvKeySlots
             d.statesIntoPbSlots d.chainIntoPbSlots d.encSlots mp statePb rOut) ≤ sa1)
    (hsa_rem : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa1 -
      (d.statesRecvSlots st0 sckaMsg +
        (match st0.recv K sckaMsg with
         | .error _ => 0
         | .ok rOut => if mp.epoch == 0#64 then 0 else
             d.chainFromSlots statePb.chain statePb.versionNegotiation +
             recvAfterChainFromCost d.chainAddEpochSlots d.chainRecvKeySlots
               d.statesIntoPbSlots d.chainIntoPbSlots d.encSlots mp statePb rOut)))
    (hcost_max : d.statesRecvPhys st0 sckaMsg +
      (match st0.recv K sckaMsg with
       | .error _ => 0
       | .ok rOut => if mp.epoch == 0#64 then 0 else
           d.chainFromPhys statePb.chain statePb.versionNegotiation +
           recvAfterChainFromCost d.chainAddEpochPhys d.chainRecvKeyPhys
             d.statesIntoPbPhys d.chainIntoPbPhys d.encPhys mp statePb rOut) ≤ MAX_MALLOC_REQ) :
    let spF := e.rb.sp - 0x1380#64
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x6d0#64)
      (ctx ∗ regsOwn cur ∗ StackBelow spF (recvStackNeed d - 0x1380) ∗ RecvFrameRegsSaved e.rb ∗
        PreSlotOwn m.Block spF x20Orig dropPre preVn preInner ∗
        OptVersionNegotiationPBOwn m.Block (spF + 0x160#64) .full statePb.versionNegotiation ∗
        OptChainPBOwn m.Block (spF + 0x190#64) .full statePb.chain ∗
        ptsToUninit (spF + 0x1e0#64) 0x190 ∗
        MessageOwnCt1AckByte (spF + 0x370#64) .full sckaMsg ∗
        ptsToUninit (spF + 0x3a0#64) 0x3f0 ∗
        ptsToUninit (spF + 0x790#64) 0x3c0 ∗
        ptsToUninit (spF + 0xb50#64) 0x3a8 ∗
        StatesOwn m.Block (spF + 0xef8#64) .full st0 ∗
        ptsToUninit (spF + 0x1298#64) 0x88 ∗
        ptsToUninit e.sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
        m.Heap pa1 sa1 ∗ e.extraPre)
      e.exitPost := by
  intro spF
  have hcode := e.hcode; have hspF_al := spF_align16 e.hsp e.hsp_bound
  have hv_6d0 := e.hpl.ven_0x6d0; have hv_700 := e.hpl.ven_0x700; have hv_748 := e.hpl.ven_0x748
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hsn_cf, hsn_sr, _⟩ := sn_bounds d
  have hsn_mc : 0 ≤ recvStackNeed d - 0x1380 := Nat.zero_le _
  have hnp_post : !(recvV1Post F K mp statePb).isPanic = true :=
    not_decide_isPanic (hrecv_eq ▸ e.hno_panic)
  have hsr_np := recvV1Post_statesRecv_not_panic F K hnp_post hinner hdes hfp
  have hsr_np' : (!(st0.recv K sckaMsg).isPanic) = true := by
    revert hsr_np; cases (st0.recv K sckaMsg).isPanic <;> decide
  obtain ⟨h790_nz, h790_al, h790_bnd3c0⟩ := sp_off_props e.rb.sp 0x1380 0x790 0x3c0 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hef8_nz, hef8_al, hef8_bnd3a0⟩ := sp_off_props e.rb.sp 0x1380 0xef8 0x3a0 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h370_nz, h370_al, h370_bnd30⟩ := sp_off_props e.rb.sp 0x1380 0x370 0x30 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, _, h3d0_bnd3a0⟩ := sp_off_props e.rb.sp 0x1380 0x3d0 0x3a0 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h160_nz, h160_al, _⟩ := sp_off_props e.rb.sp 0x1380 0x160 0x30 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h190_nz, h190_al, h190_bnd50⟩ := sp_off_props e.rb.sp 0x1380 0x190 0x50 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  dsimp only [spF] at *
  have hcur : cur = { cur with
      sp := e.rb.sp - 0x1380#64, x29 := e.fp,
      x0 := (e.rb.sp - 0x1380#64) + 0x790#64, x1 := (e.rb.sp - 0x1380#64) + 0xef8#64,
      x2 := (e.rb.sp - 0x1380#64) + 0x370#64, x19 := e.sretPtr, x20 := x20Orig,
      x22 := mp.epoch, x24 := (e.rb.sp - 0x1380#64) + 0x790#64,
      x26 := (e.rb.sp - 0x1380#64) + 0xef8#64, x27 := (e.rb.sp - 0x1380#64) + 0x790#64,
      x28 := if dropPre then 1#64 else 0#64 } := by
    cases cur; simp_all
  conv in regsOwn _ => rw [hcur]
  have hsr_call := d.states_recv_ok
    ((e.rb.sp - 0x1380#64) + 0x790#64) ((e.rb.sp - 0x1380#64) + 0xef8#64)
    ((e.rb.sp - 0x1380#64) + 0x370#64) .full st0 sckaMsg pa1 sa1
    (states_from_pb_wf hfp)
  sym_call hsr_call
  have hs1 := simd_stepN (by assumption) hsimd
  refine reaches_unpack_budget_4th fun pa2 sa2 ⟨hpa2, hsa2⟩ => ?_
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
    (by sep_cancel : (emp : SepProp) ⊢ emp) ?_
  refine reaches_bupd_4th (by sep_frame; exact Entails.rfl)
    (messageOwn_to_uninit ((e.rb.sp - 0x1380#64) + 0x370#64) sckaMsg) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x1e0#64 0x370#64 0x190 0x30 0x1c0
    (by sep_frame; exact Entails.rfl) ?_
  cases hsr : st0.recv K sckaMsg with
  | error srErr =>
    cases srErr with
    | panic p => exfalso; rw [hsr] at hsr_np; cases hsr_np
    | err err =>
      rw [hsr] at hpa_need hpa_rem hsa_need hsa_rem
      dsimp only at hpa_need hpa_rem hsa_need hsa_rem
      have hrecv_err : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .error (.err err) := by
        rw [hrecv_eq]; exact recvV1Post_statesRecv_err F K hinner hdes hfp hsr
      sym_bind_regs rbErr
      refine Reaches.mono_pre ?_
        (recv_at_6d0_err m d e hrel h9cc rbErr x20Orig dropPre preVn preInner
          statePb err pa2 sa2 rfl rfl rfl rfl rfl rfl (simd_of_eq hs1) hrecv_err
          (by omega) (by omega))
      sep_perm
  | ok rOut =>
    have hep := recvV1Post_epoch_ne_zero F K hnp_post hinner hdes hfp hsr
    have hep_beq : (mp.epoch == 0#64) = false := beq_false_of_ne hep
    rw [hsr, hep_beq] at hpa_need hpa_rem hsa_need hsa_rem hcost_max
    simp only [Bool.false_eq_true, ↓reduceIte] at hpa_need hpa_rem hsa_need hsa_rem hcost_max
    dsimp only [StatesRecvResultOwn]
    have hb30 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 0x3a0#64 = (e.rb.sp - 0x1380#64) + 0xb30#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [hb30]
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
      (statesOwn_unpack_word0 m.Block ((e.rb.sp - 0x1380#64) + 0x790#64) rOut.state) ?_
    refine reaches_exists_4th fun stW0 => ?_
    refine reaches_exists_4th fun stTail => ?_
    refine reaches_exists_4th fun Hst => ?_
    simp only [sepConj_assoc]
    refine reaches_pure_head_4th fun ⟨_, hstW0_ne, hst920, hst_rec⟩ => ?_
    have h798 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0x798#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [h798, ptsTo_920_split_24_896 (e.rb.sp - 0x1380#64) 0x798#64 0x7a8#64 0x7b0#64 hst920]
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
      (optEpochSecretOwn_unpack m.Block ((e.rb.sp - 0x1380#64) + 0xb30#64) rOut.key) ?_
    refine reaches_exists_4th fun epW0 => ?_
    refine reaches_exists_4th fun epW1 => ?_
    refine reaches_exists_4th fun epQ2 => ?_
    simp only [sepConj_assoc]
    refine reaches_pure_head_4th fun hep_iff => ?_
    have hb38 : ((e.rb.sp - 0x1380#64) + 0xb30#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0xb38#64 := by
      rw [BitVec.add_assoc]; rfl
    have hb40 : ((e.rb.sp - 0x1380#64) + 0xb30#64) + 16#64 = (e.rb.sp - 0x1380#64) + 0xb40#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [hb38, hb40,
        split_uninit_off (e.rb.sp - 0x1380#64) 0x3a0#64 0x3c0#64 0x20 0x3d0 0x3f0,
        split_uninit_off (e.rb.sp - 0x1380#64) 0x3c0#64 0x3d0#64 0x10 0x3c0 0x3d0,
        split_uninit_off (e.rb.sp - 0x1380#64) 0x3d0#64 0x3f0#64 0x20 0x3a0 0x3c0,
        split_uninit_off (e.rb.sp - 0x1380#64) 0x3f0#64 0x770#64 0x380 0x20 0x3a0,
        split_uninit_off (e.rb.sp - 0x1380#64) 0x770#64 0x788#64 24 8 0x20,
        split_uninit_off (e.rb.sp - 0x1380#64) 0x770#64 0x780#64 16 8 24,
        split_uninit_off (e.rb.sp - 0x1380#64) 0x3d0#64 0x3d8#64 8 24 0x20,
        split_uninit_off (e.rb.sp - 0x1380#64) 0x3d8#64 0x3e8#64 16 8 24]
    have hd896 : (stTail.drop 24).length = 896 := by simp [hst920]
    have ha_3f0 : ((e.rb.sp - 0x1380#64) + 0x3d0#64) + 32#64 = (e.rb.sp - 0x1380#64) + 0x3f0#64 := by
      rw [BitVec.add_assoc]; rfl
    have ha_7b0 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 32#64 = (e.rb.sp - 0x1380#64) + 0x7b0#64 := by
      rw [BitVec.add_assoc]; rfl
    have h3f0_bnd : ((e.rb.sp - 0x1380#64) + 0x3f0#64).toNat + 896 ≤ 2 ^ 64 := by
      rw [← ha_3f0]; exact add_ofNat_bound (n1 := 32) (n2 := 896) (by omega)
    have h7b0_bnd : ((e.rb.sp - 0x1380#64) + 0x7b0#64).toNat + 896 ≤ 2 ^ 64 := by
      rw [← ha_7b0]; exact add_ofNat_bound (n1 := 32) (n2 := 896) (by omega)
    have hx9_ff : ((e.rb.sp - 0x1380#64) + 0x2d9#64) + 0xff#64 = (e.rb.sp - 0x1380#64) + 0x3d8#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [← h798]
    simp only [sepConj_assoc]
    sym_steps to 0x6ec
    sym_branch hbeq_sr
    · exfalso
      rw [beq_false_of_ne (add_one_ne_zero_of_ne_niche hstW0_ne)] at hbeq_sr; cases hbeq_sr
    · sym_steps
      rw [h798]
      have hmc := d.memcpy_ok .full (stTail.drop 24)
      sym_call hmc
      have hs2 := simd_stepN (by assumption) hs1
      refine reaches_drop_pure_6 ?_
      rw [← hx9_ff]
      sym_steps to 0x72c
      rw [hx9_ff]
      sym_branch hcbz_ep
      have hst_fold :
          (ptsTo ((e.rb.sp - 0x1380#64) + 0x3d0#64) .full (leBytes64 stW0) ∗
            ptsTo ((e.rb.sp - 0x1380#64) + 0x3d8#64) .full (leBytes128 (word128OfBytesLE (stTail.take 24) 0)) ∗
            ptsTo ((e.rb.sp - 0x1380#64) + 0x3e8#64) .full
              (leBytes64 (word64OfBytesLE ((stTail.take 24).drop 16) 0)) ∗
            ptsTo ((e.rb.sp - 0x1380#64) + 0x3f0#64) .full (stTail.drop 24) ∗ Hst) ⊢
          StatesOwn m.Block ((e.rb.sp - 0x1380#64) + 0x3d0#64) .full rOut.state := by
        have hsplit := ptsTo_920_split_24_896 (e.rb.sp - 0x1380#64) 0x3d8#64 0x3e8#64 0x3f0#64 hst920
        have ha3d8 : ((e.rb.sp - 0x1380#64) + 0x3d0#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0x3d8#64 := by
          rw [BitVec.add_assoc]; rfl
        refine Entails.trans ?_ (hst_rec ((e.rb.sp - 0x1380#64) + 0x3d0#64) h3d0_bnd3a0)
        dsimp only [ptsToU64]
        rw [ha3d8, hsplit]
        sep_perm
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hst_fold ?_
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x770#64) 16 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x780#64) 8 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64_4th ((e.rb.sp - 0x1380#64) + 0x790#64) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x798#64) 16 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x7a8#64) 8 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x7b0#64) 896 (by sep_frame; exact Entails.rfl) ?_ hd896
      refine reaches_forget_u64_4th ((e.rb.sp - 0x1380#64) + 0xb30#64) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64_4th ((e.rb.sp - 0x1380#64) + 0xb38#64) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb40#64) 16 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x1e0#64 0x3a0#64 0x1c0 0x20 0x1e0 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x770#64 0x780#64 16 8 24 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x770#64 0x788#64 24 8 0x20 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x798#64 0x7a8#64 16 8 24 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x798#64 8 24 0x20 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x7b0#64 0x20 896 0x3a0 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb30#64 0xb38#64 8 8 16 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb30#64 0xb40#64 16 16 0x20 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0xb30#64 0x3a0 0x20 0x3c0 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xef8#64 0x1298#64 0x3a0 0x88 (0x1320 - 0xef8) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb50#64 0xef8#64 0x3a8 (0x1320 - 0xef8) (0x1320 - 0xb50) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0xb50#64 0x3c0 (0x1320 - 0xb50) (0x1320 - 0x790) (by sep_frame; exact Entails.rfl) ?_
      rw [split_uninit_off (e.rb.sp - 0x1380#64) 0x790#64 0x7e8#64 0x58 (0x1320 - 0x7e8) (0x1320 - 0x790)]
      have h790_bnd58 : ((e.rb.sp - 0x1380#64) + 0x790#64).toNat + 0x58 ≤ 2 ^ 64 := by omega
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
        (optVnPB_to_word m.Block ((e.rb.sp - 0x1380#64) + 0x160#64) statePb.versionNegotiation) ?_
      refine reaches_exists_4th fun vnWord => ?_
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
        (optVnWordOwn_split_ref m.Block ((e.rb.sp - 0x1380#64) + 0x160#64) vnWord
          statePb.versionNegotiation h160_nz h160_al) ?_
      refine reaches_exists_4th fun optVnPtr => ?_
      simp only [sepConj_assoc]
      refine reaches_pure_head_4th fun ⟨hvn_iff, hopt_eq⟩ => ?_
      sym_steps
      refine reaches_entails_4th (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
        (sepImp_mp_symm (ptsToU64 ((e.rb.sp - 0x1380#64) + 0x160#64) (.own Qp.half) vnWord)
          (OptVnRefOwn m.Block optVnPtr (.own Qp.half) statePb.versionNegotiation ∗
            OptVnHalfResidualOwn m.Block ((e.rb.sp - 0x1380#64) + 0x160#64) vnWord
              statePb.versionNegotiation)) ?_
      simp only [sepConj_assoc]
      have hx2_cf : (if (vnWord + 1#64 == 0#64) then 0#64 else (e.rb.sp - 0x1380#64) + 0x160#64) = optVnPtr := by
        rw [hopt_eq]
        by_cases hn : vnWord = vecNoneNicheWord
        · subst hn; rfl
        · simp only [hn, ↓reduceIte, beq_false_of_ne (add_one_ne_zero_of_ne_niche hn), Bool.false_eq_true]
      rw [hx2_cf]
      have hcf_pa : d.chainFromPhys statePb.chain statePb.versionNegotiation ≤ pa2 :=
        Nat.le_trans (Nat.le_add_right _ _) (budget_step_need hpa_need hpa2)
      have hcf_sa : d.chainFromSlots statePb.chain statePb.versionNegotiation ≤ sa2 :=
        Nat.le_trans (Nat.le_add_right _ _) (budget_step_need hsa_need hsa2)
      have hcf_call := d.chain_from_ok
        ((e.rb.sp - 0x1380#64) + 0x790#64) ((e.rb.sp - 0x1380#64) + 0x190#64)
        optVnPtr (.own Qp.half) statePb.chain statePb.versionNegotiation pa2 sa2
      sym_call hcf_call
      have hs3 := simd_stepN (by assumption) hs2
      refine reaches_unpack_budget_4th fun pa3 sa3 ⟨hpa3, hsa3⟩ => ?_
      simp only [sepConj_assoc]
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
        (optVnWordOwn_rejoin_ref m.Block ((e.rb.sp - 0x1380#64) + 0x160#64)
          optVnPtr vnWord statePb.versionNegotiation hopt_eq) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x190#64 0x1e0#64 0x50 0x1e0 0x230
        (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbCur
      have hx20_rb : rbCur.x20 = x20Orig := rfl
      have hx23_rb : rbCur.x23 = vnWord := rfl
      refine Reaches.mono_pre ?_
        (recv_at_74c m d e hrel h370 ha50 rbCur mp dropPre preVn preInner statePb pb
          sckaMsg st0 rOut epW0 epW1 epQ2 pa3 sa3
          rfl rfl rfl rfl rfl rfl rfl (by simpa using hx21) rfl rfl (simd_of_eq hs3)
          hep_iff hinner hdes hfp hsr hep hrecv_eq
          (budget_step_need (budget_step_need hpa_need hpa2) hpa3)
          (budget_step_rem (budget_step_rem hpa_rem hpa2) hpa3)
          (budget_step_need (budget_step_need hsa_need hsa2) hsa3)
          (budget_step_rem (budget_step_rem hsa_rem hsa2) hsa3)
          (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_left _ _) hcost_max)))
      dsimp only [RecvEnv.spF]; rw [hx20_rb, hx23_rb, recvFrameSavedOwn_eq]; sep_perm

end LibsignalBinary.Proofs.Spqr.TopApiV1StatesRecv
