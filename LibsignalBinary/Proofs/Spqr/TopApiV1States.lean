/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiV1StatesRecv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.MsgCodecDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.InitApiInner

/-!
# SPQR v1.6.0 `spqr::recv` V1 `States::from_pb` Dispatch (`+0x66c .. +0x6cc`, `TopApiV1States`)

Verifies `spqr::recv` from `+0x66c` (`States::from_pb` -> `+0x868..+0x878` error or `memcpy` to
`sp + 0xef8` -> `recv_at_6d0`) in ([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiV1States

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs ptsTo ptsToU64 ptsToUninit
  regsOwn StackBelow Reaches ptsToUninit_add sepConj_assoc sepConj_mono)
open Carbon.Pure (word128OfBytesLE_leBytes128)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem VersionNegotiationPB
  PqRatchetState V1State States Message MsgPreamble PqRatchetStatePB
  spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith recv)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn OptVersionNegotiationPBOwn
  OptChainPBOwn)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (MessageOwnCt1AckByte)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesDefs (StatesOwn StatesResultOwn
  statesFromPbSpec_frameX16 statesFromPbSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrRecvAtom RecvResultOwn)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SimdD8To15Eq sp_off_props)
open LibsignalBinary.Proofs.Spqr.InitApiInner (split_uninit_off simd_stepN
  reaches_unpack_budget_4th reaches_drop_pure_6)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (SpqrTopApiDeps recvStackNeed recvPhysNeed recvSlotsNeed)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (RecvEnv RecvRelocFacts PreSlotOwn
  recvV1Post RecvAt370 RecvAt9cc RecvAta50)
open LibsignalBinary.Proofs.Spqr.TopApiV1Reloc (messageOwnCt1AckByte_to_uninit statesOwn_unpack_word0)
open LibsignalBinary.Proofs.Spqr.TopApiV1Pure (recvV1Post_fromPb_not_panic
  recvV1Post_fromPb_err pack_recvResult_err_full)
open LibsignalBinary.Proofs.Spqr.TopApiV1Encode (reaches_entails_4th reaches_focus_4th
  reaches_exists_4th reaches_pure_head_4th reaches_reloc_at reaches_materialize_at
  reaches_bupd_4th reaches_forget_4th reaches_forget_u64_4th reaches_merge_uninit_4th
  spF_align16 not_decide_isPanic RecvFrameRegsSaved recvFrameSavedOwn_eq simd_of_eq sn_bounds
  ptsTo_24_split_16_8 ptsTo_24_split_16_8_ptr efp_sub_30_eq_spF efp_sub_20_eq_spF)
open LibsignalBinary.Proofs.Spqr.TopApiV1Finish (budget_step_need budget_step_rem)
open LibsignalBinary.Proofs.Spqr.TopApiV1Chain (add_one_ne_zero_of_ne_niche)
open LibsignalBinary.Proofs.Spqr.TopApiV1StatesRecv (ptsTo_920_split_24_896 recvAfterDeserCost recv_at_6d0)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  statesFromPbSpec_frameX16 statesFromPbSpec_frameX30
  word128OfBytesLE_leBytes128

attribute [local irreducible]
  recvPhysNeed recvSlotsNeed recvStackNeed RecvResultOwn recv
  PreSlotOwn OptVersionNegotiationPBOwn OptChainPBOwn V1StatePBOwn
  MessageOwnCt1AckByte StatesOwn SpqrByteVecOwn

set_option maxHeartbeats 400000 in
private theorem recv_at_66c_err {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d) (hrel : RecvRelocFacts F m.Block)
    (h9cc : ∀ cur dropPre preVn preInner stVn stChain pa sa,
      RecvAt9cc e cur dropPre preVn preInner stVn stChain pa sa)
    (cur : MachineRegs) (x20Orig : BitVec 64) (dropPre : Bool)
    (preVn : Option VersionNegotiationPB) (preInner : Option PqRatchetState.Inner)
    (statePb : PqRatchetStatePB V1State) (sckaMsg : Message spqrPolyApi)
    (err : CryptoVerification.LibsignalSpqrV1.Error) (pa1 sa1 : Nat)
    (hsp_cur : cur.sp = e.rb.sp - 0x1380#64) (hx29 : cur.x29 = e.fp)
    (hx19 : cur.x19 = e.sretPtr) (hx20 : cur.x20 = x20Orig)
    (hx26 : cur.x26 = (if dropPre then 1#64 else 0#64)) (hsimd : SimdD8To15Eq e.rb cur)
    (hrecv_err : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .error (.err err))
    (hpa_rem : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa1)
    (hsa_rem : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa1) :
    let spF := e.rb.sp - 0x1380#64
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x670#64)
      (ctx ∗ regsOwn cur ∗ StackBelow spF (recvStackNeed d - 0x1380) ∗ RecvFrameRegsSaved e.rb ∗
        PreSlotOwn m.Block spF x20Orig dropPre preVn preInner ∗
        OptVersionNegotiationPBOwn m.Block (spF + 0x160#64) .full statePb.versionNegotiation ∗
        OptChainPBOwn m.Block (spF + 0x190#64) .full statePb.chain ∗
        ptsToUninit (spF + 0x1e0#64) 0x190 ∗ MessageOwnCt1AckByte (spF + 0x370#64) .full sckaMsg ∗
        ptsToUninit (spF + 0x3a0#64) 0x3f0 ∗ ptsToUninit (spF + 0x790#64) 0x3c0 ∗
        StatesResultOwn (F := F) m.Block (spF + 0xb50#64) .full (.error (.err err)) ∗
        ptsToUninit (spF + 0xef0#64) 8 ∗ ptsToUninit (spF + 0xef8#64) 0x3a0 ∗
        ptsToUninit (spF + 0x1298#64) 0x58 ∗ ptsToUninit (spF + 0x12f0#64) 16 ∗
        ptsToUninit (spF + 0x1300#64) 8 ∗ ptsToUninit (spF + 0x1308#64) 24 ∗
        ptsToUninit e.sretPtr 0x30 ∗ SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗ m.Heap pa1 sa1 ∗ e.extraPre)
      e.exitPost := by
  intro spF
  have hcode := e.hcode; have hspF_al := spF_align16 e.hsp e.hsp_bound
  have hsret_al := e.hsret_al; have hsret_bnd := e.hsret_bnd
  dsimp only [spF] at *
  have hcur : cur = { cur with
      sp := e.rb.sp - 0x1380#64, x29 := e.fp, x19 := e.sretPtr, x20 := x20Orig,
      x26 := if dropPre then 1#64 else 0#64 } := by cases cur; simp_all
  conv in regsOwn _ => rw [hcur]
  obtain ⟨_, _, hb50_bnd3a0⟩ := sp_off_props e.rb.sp 0x1380 0xb50 0x3a0 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine reaches_bupd_4th (by sep_frame; exact Entails.rfl)
    (messageOwnCt1AckByte_to_uninit ((e.rb.sp - 0x1380#64) + 0x370#64) sckaMsg) ?_
  refine reaches_focus_4th
    (P := StatesResultOwn (F := F) m.Block ((e.rb.sp - 0x1380#64) + 0xb50#64) .full (.error (.err err)))
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [StatesResultOwn]
  refine reaches_exists_4th fun tail896 => ?_
  simp only [sepConj_assoc]
  refine reaches_pure_head_4th fun ⟨_, htail896⟩ => ?_
  have hb58 : ((e.rb.sp - 0x1380#64) + 0xb50#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0xb58#64 := by
    rw [BitVec.add_assoc]; rfl
  have hb70 : ((e.rb.sp - 0x1380#64) + 0xb50#64) + 0x20#64 = (e.rb.sp - 0x1380#64) + 0xb70#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [hb58, hb70]
  have hb58_bnd24 : ((e.rb.sp - 0x1380#64) + 0xb58#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [← hb58]; exact add_ofNat_bound (n1 := 8) (n2 := 24) (by omega)
  refine reaches_reloc_at (by sep_frame; exact Entails.rfl)
    (hrel.reloc_err err) hb58_bnd24 fun errBs Herr herr_len herr_rec => ?_
  rw [ptsTo_24_split_16_8 (e.rb.sp - 0x1380#64) 0xb58#64 0xb68#64 herr_len]
  have hsret_split : ptsToUninit e.sretPtr 0x30 =
      (ptsToUninit e.sretPtr 8 ∗ ptsToUninit (e.sretPtr + 8#64) 16 ∗
       ptsToUninit (e.sretPtr + 0x18#64) 8 ∗ ptsToUninit (e.sretPtr + 0x20#64) 16) := by
    have h1 := ptsToUninit_add (addr := e.sretPtr) (m := 8) (n := 40) (by decide)
    have h2 := ptsToUninit_add (addr := e.sretPtr + 8#64) (m := 16) (n := 24) (by decide)
    have h3 := ptsToUninit_add (addr := e.sretPtr + 0x18#64) (m := 8) (n := 16) (by decide)
    have ha1 : (e.sretPtr + 8#64) + 16#64 = e.sretPtr + 0x18#64 := by rw [BitVec.add_assoc]; rfl
    have ha2 : (e.sretPtr + 0x18#64) + 8#64 = e.sretPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
    rw [h1, h2, ha1, h3, ha2]
  rw [hsret_split, ← hb58, ← efp_sub_30_eq_spF e, ← efp_sub_20_eq_spF e]
  simp only [sepConj_assoc]
  sym_steps to 0x9cc
  rw [hb58, efp_sub_30_eq_spF e, efp_sub_20_eq_spF e]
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
  refine reaches_forget_u64_4th ((e.rb.sp - 0x1380#64) + 0xb50#64) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb58#64) 16 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb68#64) 8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb70#64) 896 (by sep_frame; exact Entails.rfl) ?_ htail896
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x12f0#64) 16 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x1300#64) 8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x12f0#64 0x1300#64 16 8 24 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x12f0#64 0x1308#64 24 24 0x30 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x1298#64 0x12f0#64 0x58 0x30 0x88 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xef8#64 0x1298#64 0x3a0 0x88 (0x1320 - 0xef8) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xef0#64 0xef8#64 8 (0x1320 - 0xef8) (0x1320 - 0xef0) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb58#64 0xb68#64 16 8 24 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb50#64 0xb58#64 8 24 0x20 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb50#64 0xb70#64 0x20 896 0x3a0 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb50#64 0xef0#64 0x3a0 (0x1320 - 0xef0) (0x1320 - 0xb50) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0xb50#64 0x3c0 (0x1320 - 0xb50) (0x1320 - 0x790) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x3a0#64 0x790#64 0x3f0 (0x1320 - 0x790) (0x1320 - 0x3a0) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x1e0#64 0x370#64 0x190 0x30 0x1c0 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x1e0#64 0x3a0#64 0x1c0 (0x1320 - 0x3a0) (0x1320 - 0x1e0) (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rbCur
  refine Reaches.mono_pre ?_
    (h9cc rbCur dropPre preVn preInner statePb.versionNegotiation statePb.chain pa1 sa1
      rfl (simd_of_eq hsimd) rfl hpa_rem hsa_rem)
  dsimp only [RecvEnv.spF]; rw [recvFrameSavedOwn_eq]; sep_perm

set_option maxHeartbeats 400000 in
theorem recv_at_66c {F : ShaCompress} {K : MlKem}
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
    (sckaMsg : Message spqrPolyApi) (pa sa : Nat)
    (hsp_cur : cur.sp = e.rb.sp - 0x1380#64) (hx29 : cur.x29 = e.fp)
    (hx0 : cur.x0 = (e.rb.sp - 0x1380#64) + 0x1e0#64)
    (hx8 : cur.x8 = (e.rb.sp - 0x1380#64) + 0xb50#64)
    (hx19 : cur.x19 = e.sretPtr) (hx20 : cur.x20 = x20Orig)
    (hx21 : BitVec.truncate 32 cur.x21 = mp.index) (hx22 : cur.x22 = mp.epoch)
    (hx24 : cur.x24 = (e.rb.sp - 0x1380#64) + 0xb50#64)
    (hx26 : cur.x26 = (if dropPre then 1#64 else 0#64))
    (hx27 : cur.x27 = (e.rb.sp - 0x1380#64) + 0x790#64)
    (hsimd : SimdD8To15Eq e.rb cur)
    (hinner : statePb.inner = some pb)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = recvV1Post F K mp statePb)
    (hpa_need : recvAfterDeserCost K d.statesFromPbPhys d.statesRecvPhys d.chainFromPhys
      d.chainAddEpochPhys d.chainRecvKeyPhys d.statesIntoPbPhys d.chainIntoPbPhys d.encPhys
      mp statePb pb sckaMsg ≤ pa)
    (hpa_rem : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa -
      recvAfterDeserCost K d.statesFromPbPhys d.statesRecvPhys d.chainFromPhys
        d.chainAddEpochPhys d.chainRecvKeyPhys d.statesIntoPbPhys d.chainIntoPbPhys d.encPhys
        mp statePb pb sckaMsg)
    (hsa_need : recvAfterDeserCost K d.statesFromPbSlots d.statesRecvSlots d.chainFromSlots
      d.chainAddEpochSlots d.chainRecvKeySlots d.statesIntoPbSlots d.chainIntoPbSlots d.encSlots
      mp statePb pb sckaMsg ≤ sa)
    (hsa_rem : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa -
      recvAfterDeserCost K d.statesFromPbSlots d.statesRecvSlots d.chainFromSlots
        d.chainAddEpochSlots d.chainRecvKeySlots d.statesIntoPbSlots d.chainIntoPbSlots d.encSlots
        mp statePb pb sckaMsg)
    (hcost_max : recvAfterDeserCost K d.statesFromPbPhys d.statesRecvPhys d.chainFromPhys
      d.chainAddEpochPhys d.chainRecvKeyPhys d.statesIntoPbPhys d.chainIntoPbPhys d.encPhys
      mp statePb pb sckaMsg ≤ MAX_MALLOC_REQ) :
    let spF := e.rb.sp - 0x1380#64
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x66c#64)
      (ctx ∗ regsOwn cur ∗ StackBelow spF (recvStackNeed d - 0x1380) ∗ RecvFrameRegsSaved e.rb ∗
        PreSlotOwn m.Block spF x20Orig dropPre preVn preInner ∗
        OptVersionNegotiationPBOwn m.Block (spF + 0x160#64) .full statePb.versionNegotiation ∗
        OptChainPBOwn m.Block (spF + 0x190#64) .full statePb.chain ∗
        V1StatePBOwn m.Block (spF + 0x1e0#64) .full pb ∗
        ptsToUninit (spF + 0x2c0#64) 0xb0 ∗
        MessageOwnCt1AckByte (spF + 0x370#64) .full sckaMsg ∗
        ptsToUninit (spF + 0x3a0#64) (0x1320 - 0x3a0) ∗
        ptsToUninit e.sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
        m.Heap pa sa ∗ e.extraPre)
      e.exitPost := by
  intro spF
  have hcode := e.hcode; have hspF_al := spF_align16 e.hsp e.hsp_bound
  have hv_66c := e.hpl.ven_0x66c; have hv_6a8 := e.hpl.ven_0x6a8
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsn_fp, _⟩ := sn_bounds d
  have hsn_mc : 0 ≤ recvStackNeed d - 0x1380 := Nat.zero_le _
  have hnp_post : !(recvV1Post F K mp statePb).isPanic = true :=
    not_decide_isPanic (hrecv_eq ▸ e.hno_panic)
  have hfp_np := recvV1Post_fromPb_not_panic F K hnp_post hinner hdes
  have hfp_np' : (!(States.from_pb spqrPolyApi (spqrAuthApi F) pb).isPanic) = true := by
    revert hfp_np; cases (States.from_pb spqrPolyApi (spqrAuthApi F) pb).isPanic <;> decide
  obtain ⟨_, h1e0_al, h1e0_bnde0⟩ := sp_off_props e.rb.sp 0x1380 0x1e0 0xe0 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, hb50_al, hb50_bnd3a0⟩ := sp_off_props e.rb.sp 0x1380 0xb50 0x3a0 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, _, hef8_bnd3a0⟩ := sp_off_props e.rb.sp 0x1380 0xef8 0x3a0 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  dsimp only [spF, recvAfterDeserCost] at *
  have hcur : cur = { cur with
      sp := e.rb.sp - 0x1380#64, x29 := e.fp,
      x0 := (e.rb.sp - 0x1380#64) + 0x1e0#64, x8 := (e.rb.sp - 0x1380#64) + 0xb50#64,
      x19 := e.sretPtr, x20 := x20Orig, x22 := mp.epoch,
      x24 := (e.rb.sp - 0x1380#64) + 0xb50#64,
      x26 := if dropPre then 1#64 else 0#64,
      x27 := (e.rb.sp - 0x1380#64) + 0x790#64 } := by
    cases cur; simp_all
  conv in regsOwn _ => rw [hcur]
  rw [split_uninit_off (e.rb.sp - 0x1380#64) 0x3a0#64 0x790#64 0x3f0 (0x1320 - 0x790) (0x1320 - 0x3a0),
      split_uninit_off (e.rb.sp - 0x1380#64) 0x790#64 0xb50#64 0x3c0 (0x1320 - 0xb50) (0x1320 - 0x790),
      split_uninit_off (e.rb.sp - 0x1380#64) 0xb50#64 0xef0#64 0x3a0 (0x1320 - 0xef0) (0x1320 - 0xb50),
      split_uninit_off (e.rb.sp - 0x1380#64) 0xef0#64 0xef8#64 8 (0x1320 - 0xef8) (0x1320 - 0xef0),
      split_uninit_off (e.rb.sp - 0x1380#64) 0xef8#64 0x1298#64 0x3a0 0x88 (0x1320 - 0xef8),
      split_uninit_off (e.rb.sp - 0x1380#64) 0x1298#64 0x12f0#64 0x58 0x30 0x88,
      split_uninit_off (e.rb.sp - 0x1380#64) 0x12f0#64 0x1308#64 24 24 0x30,
      split_uninit_off (e.rb.sp - 0x1380#64) 0x12f0#64 0x1300#64 16 8 24]
  simp only [sepConj_assoc]
  have hfp_call := d.states_from_pb_ok
    ((e.rb.sp - 0x1380#64) + 0x1e0#64) ((e.rb.sp - 0x1380#64) + 0xb50#64) pb pa sa
  sym_call hfp_call
  have hs1 := simd_stepN (by assumption) hsimd
  refine reaches_unpack_budget_4th fun pa1 sa1 ⟨hpa1, hsa1⟩ => ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x1e0#64 0x2c0#64 0xe0 0xb0 0x190
    (by sep_frame; exact Entails.rfl) ?_
  cases hfp : States.from_pb spqrPolyApi (spqrAuthApi F) pb with
  | error fpErr =>
    cases fpErr with
    | panic p => exfalso; rw [hfp] at hfp_np; cases hfp_np
    | err err =>
      rw [hfp] at hpa_need hpa_rem hsa_need hsa_rem
      dsimp only at hpa_need hpa_rem hsa_need hsa_rem
      have hrecv_err : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .error (.err err) := by
        rw [hrecv_eq]; exact recvV1Post_fromPb_err F K hinner hdes hfp
      sym_bind_regs rbErr
      refine Reaches.mono_pre ?_
        (recv_at_66c_err m d e hrel h9cc rbErr x20Orig dropPre preVn preInner
          statePb sckaMsg err pa1 sa1 rfl rfl rfl rfl rfl (simd_of_eq hs1) hrecv_err
          (by omega) (by omega))
      sep_perm
  | ok st0 =>
    rw [hfp] at hpa_need hpa_rem hsa_need hsa_rem hcost_max
    dsimp only at hpa_need hpa_rem hsa_need hsa_rem hcost_max
    dsimp only [StatesResultOwn]
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
      (statesOwn_unpack_word0 m.Block ((e.rb.sp - 0x1380#64) + 0xb50#64) st0) ?_
    refine reaches_exists_4th fun stW0 => ?_
    refine reaches_exists_4th fun stTail => ?_
    refine reaches_exists_4th fun Hst => ?_
    simp only [sepConj_assoc]
    refine reaches_pure_head_4th fun ⟨_, hstW0_ne, hst920, hst_rec⟩ => ?_
    have hb58 : ((e.rb.sp - 0x1380#64) + 0xb50#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0xb58#64 := by
      rw [BitVec.add_assoc]; rfl
    have ha_ef8 : ((e.rb.sp - 0x1380#64) + 0xef8#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0xf00#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [hb58, ptsTo_920_split_24_896 (e.rb.sp - 0x1380#64) 0xb58#64 0xb68#64 0xb70#64 hst920,
        split_uninit_off (e.rb.sp - 0x1380#64) 0xef8#64 0xf18#64 0x20 0x380 0x3a0,
        split_uninit_off (e.rb.sp - 0x1380#64) 0xef8#64 0xf00#64 8 24 0x20,
        split_uninit_off (e.rb.sp - 0x1380#64) 0xf00#64 0xf10#64 16 8 24]
    have hd896 : (stTail.drop 24).length = 896 := by simp [hst920]
    have ha_f18 : ((e.rb.sp - 0x1380#64) + 0xef8#64) + 32#64 = (e.rb.sp - 0x1380#64) + 0xf18#64 := by
      rw [BitVec.add_assoc]; rfl
    have ha_b70 : ((e.rb.sp - 0x1380#64) + 0xb50#64) + 32#64 = (e.rb.sp - 0x1380#64) + 0xb70#64 := by
      rw [BitVec.add_assoc]; rfl
    have hf18_bnd : ((e.rb.sp - 0x1380#64) + 0xf18#64).toNat + 896 ≤ 2 ^ 64 := by
      rw [← ha_f18]; exact add_ofNat_bound (n1 := 32) (n2 := 896) (by omega)
    have hb70_bnd : ((e.rb.sp - 0x1380#64) + 0xb70#64).toNat + 896 ≤ 2 ^ 64 := by
      rw [← ha_b70]; exact add_ofNat_bound (n1 := 32) (n2 := 896) (by omega)
    rw [← hb58, ← efp_sub_30_eq_spF e, ← efp_sub_20_eq_spF e]
    simp only [sepConj_assoc]
    sym_steps to 0x68c
    sym_branch hbeq_fp
    · exfalso
      rw [beq_false_of_ne (add_one_ne_zero_of_ne_niche hstW0_ne)] at hbeq_fp; cases hbeq_fp
    · sym_steps
      rw [hb58]
      have hmc := d.memcpy_ok .full (stTail.drop 24)
      sym_call hmc
      have hs2 := simd_stepN (by assumption) hs1
      refine reaches_drop_pure_6 ?_
      rw [← ha_ef8]
      sym_steps
      rw [ha_ef8, efp_sub_30_eq_spF e, efp_sub_20_eq_spF e]
      have hst_fold :
          (ptsTo ((e.rb.sp - 0x1380#64) + 0xef8#64) .full (leBytes64 stW0) ∗
            ptsTo ((e.rb.sp - 0x1380#64) + 0xf00#64) .full (leBytes128 (word128OfBytesLE (stTail.take 24) 0)) ∗
            ptsTo ((e.rb.sp - 0x1380#64) + 0xf10#64) .full
              (leBytes64 (word64OfBytesLE ((stTail.take 24).drop 16) 0)) ∗
            ptsTo ((e.rb.sp - 0x1380#64) + 0xf18#64) .full (stTail.drop 24) ∗ Hst) ⊢
          StatesOwn m.Block ((e.rb.sp - 0x1380#64) + 0xef8#64) .full st0 := by
        have hsplit := ptsTo_920_split_24_896 (e.rb.sp - 0x1380#64) 0xf00#64 0xf10#64 0xf18#64 hst920
        refine Entails.trans ?_ (hst_rec ((e.rb.sp - 0x1380#64) + 0xef8#64) hef8_bnd3a0)
        dsimp only [ptsToU64]
        rw [ha_ef8, hsplit]
        sep_perm
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hst_fold ?_
      refine reaches_forget_u64_4th ((e.rb.sp - 0x1380#64) + 0xb50#64) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb58#64) 16 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb68#64) 8 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb70#64) 896 (by sep_frame; exact Entails.rfl) ?_ hd896
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x12f0#64) 16 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x1300#64) 8 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb58#64 0xb68#64 16 8 24 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb50#64 0xb58#64 8 24 0x20 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb50#64 0xb70#64 0x20 896 0x3a0 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb50#64 0xef0#64 0x3a0 8 0x3a8 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x12f0#64 0x1300#64 16 8 24 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x12f0#64 0x1308#64 24 24 0x30 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x1298#64 0x12f0#64 0x58 0x30 0x88 (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbCur
      refine Reaches.mono_pre ?_
        (recv_at_6d0 m d e hrel h370 h9cc ha50 rbCur x20Orig mp dropPre preVn preInner
          statePb pb sckaMsg st0 pa1 sa1
          rfl rfl rfl rfl rfl rfl rfl (by simpa using hx21) rfl rfl rfl rfl
          (by dsimp +zetaDelta only; generalize dropPre = b; cases b <;> decide)
          (simd_of_eq hs2) hinner hdes hfp hrecv_eq
          (budget_step_need hpa_need hpa1) (budget_step_rem hpa_rem hpa1)
          (budget_step_need hsa_need hsa1) (budget_step_rem hsa_rem hsa1)
          (Nat.le_trans (Nat.le_add_left _ _) hcost_max))
      sep_perm

end LibsignalBinary.Proofs.Spqr.TopApiV1States
