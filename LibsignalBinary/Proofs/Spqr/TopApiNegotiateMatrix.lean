/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiJoin -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.TopApiNegotiateBase
import LibsignalBinary.Proofs.Spqr.TopApiNegotiateGreater
import LibsignalBinary.Proofs.Spqr.TopApiNegotiateLessHelpers
import LibsignalBinary.Proofs.Spqr.TopApiNegotiateLess
import LibsignalBinary.Proofs.Spqr.TopApiNegotiateMatrixHelpers

/-!
# SPQR v1.6.0 `spqr::recv` Version-Negotiation Matrix (`TopApiNegotiateMatrix`)

Machine-code verification of the post-decode version-negotiation matrix (`+0x1bc .. +0x314`,
`+0x378 .. +0x390`) for **Export 32** (`spqr::recv`), dispatching across `pre.versionNegotiation`,
`pre.inner`, and `mp.version` in
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiNegotiateMatrix

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn Reaches
  sepConj_mono_left sepExists_intro sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left bupd_frame_r
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem PqRatchetState V1State
  MsgPreamble PqRatchetStatePB
  spqrDeps spqrHkdfWith
  msgPreamble stateVersion decodeState recv
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn OptChainPBOwn
  OptChainParamsPBOwn spqrErrorTag
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus3Word OptPqRatchetInnerPBOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  spqrRecvAtom RecvResultOwn
)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SimdD8To15Eq)
open LibsignalBinary.Proofs.Spqr.InitApiInner (
  split_uninit_zero split_uninit_off
)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (RecvFrameSavedOwn)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (
  SpqrTopApiDeps recvStackNeed recvPhysNeed recvSlotsNeed
  pack_recvResult_err_tag
)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (
  RecvEnv RecvRelocFacts OptVnWordOwn
  recvV1Post recvV1PhysNeed recvV1SlotsNeed
  RecvAt418 RecvAt9f4 RecvAt3b0 RecvAt3c0 RecvAt3a8 RecvAt364 RecvAt604
)
open LibsignalBinary.Proofs.Spqr.TopApiNegotiateBase (reaches_spF_props)
open LibsignalBinary.Proofs.Spqr.TopApiNegotiateGreater (recv_greater_at_1f0)
open LibsignalBinary.Proofs.Spqr.TopApiNegotiateLessHelpers (optVnWordOwn_drop_lt1)
open LibsignalBinary.Proofs.Spqr.TopApiNegotiateLess (recv_less_at_43c)
open LibsignalBinary.Proofs.Spqr.TopApiNegotiateMatrixHelpers (
  recv_eq_minVer_vn recvCost_eq_minVer_vn
  recv_eq_v0_vn recvCost_eq_v0_vn
  recv_eq_v0_novn recvCost_eq_v0_novn
  recv_eq_minVer_novn recvCost_eq_minVer_novn
  recv_eq_mismatch_novn recvCost_eq_mismatch_novn
  recv_eq_v1_eq recvPhysNeed_eq_v1_eq recvSlotsNeed_eq_v1_eq
  reaches_pull_pure_any reaches_materialize_any
  bv8_trichotomy sle_one_of_pos_lt63 ofNat64_ne_zero_of_lt63
  recv_at_394_empty recv_at_318_eq_ver
)

private theorem readSlice_leBytes32_byte0 (w : BitVec 32) :
    (Carbon.Pure.readSlice (leBytes32 w) 0 1).getD 0 0#8 = w.truncate 8 := by
  apply BitVec.eq_of_toNat_eq; simp [Carbon.Pure.readSlice, leBytes32]

attribute [local irreducible]
  recvStackNeed RecvFrameSavedOwn RecvResultOwn recv
  recvV1Post recvV1PhysNeed recvV1SlotsNeed

set_option maxHeartbeats 400000 in
theorem recv_at_1bc_matrix {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d) (hrel : RecvRelocFacts F m.Block)
    (h418 : ∀ cur pa sa, RecvAt418 e cur pa sa)
    (h9f4 : ∀ cur preVn preInner pa sa, RecvAt9f4 e cur preVn preInner pa sa)
    (h3b0 : ∀ cur vn preChain preInner pa sa, RecvAt3b0 e cur vn preChain preInner pa sa)
    (h3c0 : ∀ cur preChain preInner pa sa, RecvAt3c0 e cur preChain preInner pa sa)
    (h3a8 : ∀ cur preVn preChain preInner pa sa, RecvAt3a8 e cur preVn preChain preInner pa sa)
    (h364 : ∀ cur dropPre preVn preInner stChain pa sa,
      RecvAt364 e cur dropPre preVn preInner stChain pa sa)
    (h604 : ∀ cur mp remPtr msgRest dropPre preVn preInner statePb pb pa sa,
      RecvAt604 e cur mp remPtr msgRest dropPre preVn preInner statePb pb pa sa)
    (cur : MachineRegs) (mp : MsgPreamble) (remPtr : BitVec 64) (msgRest : SepProp)
    (pre : PqRatchetStatePB V1State) (pa sa : Nat)
    (hsp : cur.sp = e.spF) (hx29 : cur.x29 = e.fp) (hx19 : cur.x19 = e.sretPtr)
    (hx27 : cur.x27 = e.spF + 0x790#64) (hx28 : cur.x28 = e.spF + 0x2c0#64)
    (hx22 : cur.x22 = mp.epoch) (hx21 : cur.x21.truncate 32 = mp.index)
    (hx25 : cur.x25.truncate 32 = mp.version.zeroExtend 32)
    (hx24 : cur.x24 = remPtr) (hx23 : cur.x23 = BitVec.ofNat 64 mp.remaining.length)
    (hx26 : cur.x26 = nicheMinus3Word ↔ pre.inner.map PqRatchetState.Inner.v1 = none)
    (hx8 : cur.x8.truncate 32 = (stateVersion pre).toU8.zeroExtend 32)
    (hps : cur.pstate = Carbon.addPState cur.x20 1#64)
    (hsimd : SimdD8To15Eq e.rb cur)
    (hmp : msgPreamble e.msgBs = .ok mp)
    (hdec : decodeState (spqrDeps F K) e.stateBs = .ok pre)
    (hrem_lt : mp.remaining.length < 2 ^ 61)
    (hrem_ptr : mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64)
    (hrepack_msg : (ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest) ⊢
      SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs)
    (hpa_max : pa ≤ MAX_MALLOC_REQ)
    (hpa_dec : e.physAvail - d.decodePhys e.stateBs ≤ pa)
    (hsa_dec : e.slotsAvail - d.decodeSlots e.stateBs ≤ sa) :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x1bc#64)
      (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        OptVnWordOwn m.Block e.spF cur.x20 pre.versionNegotiation ∗
        OptChainPBOwn m.Block (e.spF + 0x30#64) .full pre.chain ∗
        OptPqRatchetInnerPBOwn m.Block (e.spF + 0x80#64) .full (pre.inner.map PqRatchetState.Inner.v1) ∗
        ptsToUninit (e.spF + 0x160#64) (0x1320 - 0x160) ∗
        ptsToUninit e.sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        ptsTo remPtr e.dqMsg mp.remaining ∗ msgRest ∗
        m.Heap pa sa ∗ e.extraPre)
      e.exitPost := by
  have hcode := e.hcode; have hsret_nz := e.hsret_nz; have hsret_al := e.hsret_al; have hsret_bnd := e.hsret_bnd
  refine reaches_spF_props e fun _ hal _ => ?_
  let cur1 : MachineRegs := { cur with sp := e.spF, x29 := e.fp, x19 := e.sretPtr,
                                        x27 := e.spF + 0x790#64, x28 := e.spF + 0x2c0#64,
                                        pstate := Carbon.addPState cur.x20 1#64 }
  have hcur_rw : cur = cur1 := by
    dsimp only [cur1]; cases cur; dsimp only at hsp hx29 hx19 hx27 hx28 hps
    subst hsp hx29 hx19 hx27 hx28 hps; rfl
  conv in regsOwn _ => rw [hcur_rw]
  cases hvn : pre.versionNegotiation with
  | none =>
    simp only [OptVnWordOwn, sepExists_sepConj_left, sepExists_sepConj_right]
    apply Reaches.exists_left; intro vnTail
    refine reaches_pull_pure_any (e.spF.toNat + 0x30 ≤ 2 ^ 64 ∧ vnTail.length = 40 ∧ cur.x20 = vecNoneNicheWord)
      (by sep_frame; exact Entails.rfl) fun ⟨hsp0_bnd, hvnTail, hx20_m1⟩ => ?_
    have hpack_vn_none :
        (ptsToU64 e.spF .full vecNoneNicheWord ∗ ptsTo (e.spF + 8#64) .full vnTail) ⊢
        OptVnWordOwn m.Block e.spF cur.x20 none := by
      unfold OptVnWordOwn; refine Entails.trans ?_ (sepExists_intro _ vnTail)
      exact pure_sepConj_intro_left ⟨hsp0_bnd, hvnTail, hx20_m1⟩ Entails.rfl
    sep_rw [hpack_vn_none]
    dsimp only [cur1]; rw [hx20_m1]; unfold vecNoneNicheWord
    cases hinner : pre.inner with
    | none =>
      have hx26_eq : cur.x26 = nicheMinus3Word := hx26.mpr (by simp [hinner])
      have hx8_0 : cur.x8.truncate 32 = 0#32 := by
        rw [hx8]; unfold stateVersion; rw [hinner]; rfl
      have hrecv_eq := recv_eq_v0_novn F K hmp hdec hvn hinner
      have hphys_eq : recvPhysNeed d e.stateBs e.msgBs = d.decodePhys e.stateBs :=
        recvCost_eq_v0_novn F K d.decodePhys d.encPhys d.initInnerPhys d.msgDeserPhys
          d.statesFromPbPhys d.statesRecvPhys d.statesIntoPbPhys d.chainFromPbPhys
          d.chainNewPhys d.chainFromPhys d.chainIntoPbPhys d.chainAddEpochPhys d.chainRecvKeyPhys
          hmp hdec hvn hinner
      have hslots_eq : recvSlotsNeed d e.stateBs e.msgBs = d.decodeSlots e.stateBs :=
        recvCost_eq_v0_novn F K d.decodeSlots d.encSlots d.initInnerSlots d.msgDeserSlots
          d.statesFromPbSlots d.statesRecvSlots d.statesIntoPbSlots d.chainFromPbSlots
          d.chainNewSlots d.chainFromSlots d.chainIntoPbSlots d.chainAddEpochSlots d.chainRecvKeySlots
          hmp hdec hvn hinner
      rw [hx26_eq]; unfold nicheMinus3Word
      by_cases hv0 : mp.version = 0#8
      · have hx25_0 : cur.x25.truncate 32 = 0#32 := by rw [hx25, hv0]; rfl
        have hhs : decide (BitVec.truncate 32 cur.x8 ≤ BitVec.truncate 32 cur.x25) = true := by
          rw [hx8_0, hx25_0]; decide
        have hne : (BitVec.truncate 32 cur.x25 != BitVec.truncate 32 cur.x8) = false := by
          rw [hx25_0, hx8_0]; rfl
        sym_steps to 0x394
        sep_rw [hrepack_msg]
        sym_bind_regs rbCur
        have hs_cur : SimdD8To15Eq e.rb rbCur :=
          ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq, hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
        have h394 := recv_at_394_empty m d e h3a8 rbCur pre pa sa rfl rfl
          (iff_of_true rfl (by simp [hinner])) hs_cur hrecv_eq (by omega) (by omega)
        rw [hvn, hinner] at h394
        have hx20_rb : rbCur.x20 = cur.x20 := hx20_m1.symm; rw [hx20_rb, hx20_m1] at h394
        unfold vecNoneNicheWord at h394
        exact Reaches.mono_pre (by sep_cancel) h394
      · have hhs : decide (BitVec.truncate 32 cur.x8 ≤ BitVec.truncate 32 cur.x25) = true := by
          rw [hx8_0, hx25]; apply decide_eq_true; bv_omega
        have hne : (BitVec.truncate 32 cur.x25 != BitVec.truncate 32 cur.x8) = true := by
          rw [hx25, hx8_0, bne_iff_ne]; intro hz; apply hv0; bv_omega
        sym_steps to 0x394
        sep_rw [hrepack_msg]
        sym_bind_regs rbCur
        have hs_cur : SimdD8To15Eq e.rb rbCur :=
          ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq, hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
        have h394 := recv_at_394_empty m d e h3a8 rbCur pre pa sa rfl rfl
          (iff_of_true rfl (by simp [hinner])) hs_cur hrecv_eq (by omega) (by omega)
        rw [hvn, hinner] at h394
        have hx20_rb : rbCur.x20 = cur.x20 := hx20_m1.symm; rw [hx20_rb, hx20_m1] at h394
        unfold vecNoneNicheWord at h394
        exact Reaches.mono_pre (by sep_cancel) h394
    | some pb =>
      have hx8_1 : cur.x8.truncate 32 = 1#32 := by
        rw [hx8]; unfold stateVersion; rw [hinner]; rfl
      have hx26_ne : cur.x26 ≠ nicheMinus3Word := fun hz => by have h := hx26.mp hz; simp [hinner] at h
      have hx26_add : cur.x26 + 3#64 ≠ 0#64 := by
        unfold nicheMinus3Word at hx26_ne; intro hz; apply hx26_ne; bv_omega
      have hx26_beq : (cur.x26 + 3#64 == 0#64) = false := beq_false_of_ne hx26_add
      rcases bv8_trichotomy mp.version with hv0 | hv1 | hgt
      · have hx25_0 : cur.x25.truncate 32 = 0#32 := by rw [hx25, hv0]; rfl
        have hhs : decide (BitVec.truncate 32 cur.x8 ≤ BitVec.truncate 32 cur.x25) = false := by
          rw [hx8_1, hx25_0]; decide
        have hrecv_eq := recv_eq_minVer_novn F K hmp hdec hvn hinner hv0
        have hphys_eq : recvPhysNeed d e.stateBs e.msgBs = d.decodePhys e.stateBs :=
          recvCost_eq_minVer_novn F K d.decodePhys d.encPhys d.initInnerPhys d.msgDeserPhys
            d.statesFromPbPhys d.statesRecvPhys d.statesIntoPbPhys d.chainFromPbPhys
            d.chainNewPhys d.chainFromPhys d.chainIntoPbPhys d.chainAddEpochPhys d.chainRecvKeyPhys
            hmp hdec hvn hinner hv0
        have hslots_eq : recvSlotsNeed d e.stateBs e.msgBs = d.decodeSlots e.stateBs :=
          recvCost_eq_minVer_novn F K d.decodeSlots d.encSlots d.initInnerSlots d.msgDeserSlots
            d.statesFromPbSlots d.statesRecvSlots d.statesIntoPbSlots d.chainFromPbSlots
            d.chainNewSlots d.chainFromSlots d.chainIntoPbSlots d.chainAddEpochSlots d.chainRecvKeySlots
            hmp hdec hvn hinner hv0
        rw [split_uninit_zero e.sretPtr 8#64 8 40 0x30,
            split_uninit_off e.sretPtr 8#64 9#64 1 39 40,
            split_uninit_off e.sretPtr 9#64 0x20#64 23 16 39]
        refine reaches_materialize_any (e.sretPtr + 9#64) 23
          (by sep_frame; exact Entails.rfl) fun errTail herrTail => ?_
        refine reaches_materialize_any (e.sretPtr + 0x20#64) 16
          (by sep_frame; exact Entails.rfl) fun resTail hresTail => ?_
        sym_steps to 0x3c0
        have hpack_err := pack_recvResult_err_tag m.Block e.sretPtr .minimumVersion errTail resTail
          e.hsret_bnd herrTail hresTail trivial
        rw [← hrecv_eq] at hpack_err
        unfold ptsToU64 ptsToU8 vecNoneNicheWord spqrErrorTag at hpack_err; sep_rw [hpack_err]
        sep_rw [hrepack_msg]
        have hdrop_vn := optVnWordOwn_drop_lt1 m.Block e.spF (-1#64) none rfl
        have hm1 : (-1#64 : BitVec 64) = 18446744073709551615#64 := rfl
        rw [hm1] at hdrop_vn
        refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
          (Reaches.bupd_left (Entails.trans (sepConj_mono_left _ hdrop_vn) (bupd_frame_r _ _)) ?_)
        sym_bind_regs rbCur
        have hs_cur : SimdD8To15Eq e.rb rbCur :=
          ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq, hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
        have h3c0_call := h3c0 rbCur pre.chain (some (.v1 pb)) pa sa rfl hs_cur
          (by simpa [hinner] using hx26) (by omega) (by omega)
        exact Reaches.mono_pre (by try dsimp only [Option.map]; sep_cancel) h3c0_call
      · have hx25_1 : cur.x25.truncate 32 = 1#32 := by rw [hx25, hv1]; rfl
        have hhs : decide (BitVec.truncate 32 cur.x8 ≤ BitVec.truncate 32 cur.x25) = true := by
          rw [hx8_1, hx25_1]; decide
        have hne : (BitVec.truncate 32 cur.x25 != BitVec.truncate 32 cur.x8) = false := by
          rw [hx25_1, hx8_1]; rfl
        have hmin_ok : ∀ vn, pre.versionNegotiation = some vn → ¬ (1#8 < vn.minVersion.truncate 8) := by
          intro vn h; rw [hvn] at h; cases h
        have hrecv_eq := recv_eq_v1_eq F K hmp hdec hinner hv1 hmin_ok
        have hphys_eq := recvPhysNeed_eq_v1_eq d hmp hdec hinner hv1 hmin_ok
        have hslots_eq := recvSlotsNeed_eq_v1_eq d hmp hdec hinner hv1 hmin_ok
        sym_steps to 0x318
        sym_bind_regs rbCur
        have hs_cur : SimdD8To15Eq e.rb rbCur :=
          ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq, hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
        have h318 := recv_at_318_eq_ver m d e hrel h604 rbCur mp remPtr msgRest pre pb pa sa
          rfl rfl rfl rfl hx22 hx21 hx24 hx23 hs_cur hrem_lt hrem_ptr hrepack_msg hinner
          hrecv_eq hphys_eq hslots_eq hpa_max hpa_dec hsa_dec
        rw [hvn] at h318
        have hx20_rb : rbCur.x20 = 18446744073709551615#64 := rfl; rw [hx20_rb] at h318
        exact Reaches.mono_pre (by try dsimp only [Option.map]; sep_cancel) h318
      · have hhs : decide (BitVec.truncate 32 cur.x8 ≤ BitVec.truncate 32 cur.x25) = true := by
          rw [hx8_1, hx25]; apply decide_eq_true; change 1#8 < mp.version at hgt; bv_omega
        have hne : (BitVec.truncate 32 cur.x25 != BitVec.truncate 32 cur.x8) = true := by
          rw [hx25, hx8_1, bne_iff_ne]; change 1#8 < mp.version at hgt; intro hz; bv_omega
        have hrecv_eq := recv_eq_mismatch_novn F K hmp hdec hvn hinner hgt
        have hphys_eq : recvPhysNeed d e.stateBs e.msgBs = d.decodePhys e.stateBs :=
          recvCost_eq_mismatch_novn F K d.decodePhys d.encPhys d.initInnerPhys d.msgDeserPhys
            d.statesFromPbPhys d.statesRecvPhys d.statesIntoPbPhys d.chainFromPbPhys
            d.chainNewPhys d.chainFromPhys d.chainIntoPbPhys d.chainAddEpochPhys d.chainRecvKeyPhys
            hmp hdec hvn hinner hgt
        have hslots_eq : recvSlotsNeed d e.stateBs e.msgBs = d.decodeSlots e.stateBs :=
          recvCost_eq_mismatch_novn F K d.decodeSlots d.encSlots d.initInnerSlots d.msgDeserSlots
            d.statesFromPbSlots d.statesRecvSlots d.statesIntoPbSlots d.chainFromPbSlots
            d.chainNewSlots d.chainFromSlots d.chainIntoPbSlots d.chainAddEpochSlots d.chainRecvKeySlots
            hmp hdec hvn hinner hgt
        rw [split_uninit_zero e.sretPtr 8#64 8 40 0x30,
            split_uninit_off e.sretPtr 8#64 9#64 1 39 40,
            split_uninit_off e.sretPtr 9#64 0x20#64 23 16 39]
        refine reaches_materialize_any (e.sretPtr + 9#64) 23
          (by sep_frame; exact Entails.rfl) fun errTail herrTail => ?_
        refine reaches_materialize_any (e.sretPtr + 0x20#64) 16
          (by sep_frame; exact Entails.rfl) fun resTail hresTail => ?_
        sym_steps to 0x3c0
        have hpack_err := pack_recvResult_err_tag m.Block e.sretPtr .versionMismatch errTail resTail
          e.hsret_bnd herrTail hresTail trivial
        rw [← hrecv_eq] at hpack_err
        unfold ptsToU64 ptsToU8 vecNoneNicheWord spqrErrorTag at hpack_err; sep_rw [hpack_err]
        sep_rw [hrepack_msg]
        have hdrop_vn := optVnWordOwn_drop_lt1 m.Block e.spF (-1#64) none rfl
        have hm1 : (-1#64 : BitVec 64) = 18446744073709551615#64 := rfl
        rw [hm1] at hdrop_vn
        refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
          (Reaches.bupd_left (Entails.trans (sepConj_mono_left _ hdrop_vn) (bupd_frame_r _ _)) ?_)
        sym_bind_regs rbCur
        have hs_cur : SimdD8To15Eq e.rb rbCur :=
          ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq, hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
        have h3c0_call := h3c0 rbCur pre.chain (some (.v1 pb)) pa sa rfl hs_cur
          (by simpa [hinner] using hx26) (by omega) (by omega)
        exact Reaches.mono_pre (by try dsimp only [Option.map]; sep_cancel) h3c0_call
  | some vn =>
    simp only [OptVnWordOwn, sepExists_sepConj_left, sepExists_sepConj_right]
    apply Reaches.exists_left; intro cap
    apply Reaches.exists_left; intro bufPtr
    apply Reaches.exists_left; intro pad
    refine reaches_pull_pure_any
      (e.spF.toNat + 0x30 ≤ 2 ^ 64 ∧ pad.length = 4 ∧ cur.x20 = BitVec.ofNat 64 cap ∧
        vn.authKey.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64)
      (by sep_frame; exact Entails.rfl) fun ⟨hsp0_bnd, hpad, hvnw, hlen, hcap, hnz, hbuf⟩ => ?_
    have hpack_vn_some :
        (ptsToU64 e.spF .full (BitVec.ofNat 64 cap) ∗
         ptsToU64 (e.spF + 8#64) .full bufPtr ∗
         ptsToU64 (e.spF + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
         (if cap = 0 then emp
          else ptsTo bufPtr .full vn.authKey ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
            m.Block bufPtr cap) ∗
         OptChainParamsPBOwn (e.spF + 0x18#64) .full vn.chainParams ∗
         ptsToU32 (e.spF + 0x24#64) .full vn.direction ∗
         ptsTo (e.spF + 0x28#64) .full (leBytes32 vn.minVersion) ∗
         ptsTo (e.spF + 0x2c#64) .full pad) ⊢
        OptVnWordOwn m.Block e.spF cur.x20 (some vn) := by
      unfold OptVnWordOwn ptsToU32; dsimp only
      refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      refine Entails.trans ?_ (sepExists_intro _ pad)
      exact pure_sepConj_intro_left ⟨hsp0_bnd, hpad, hvnw, hlen, hcap, hnz, hbuf⟩ Entails.rfl
    have hx20_add_ne : BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by
      have hto : (BitVec.ofNat 64 cap).toNat = cap := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      intro hz; have hm1 : BitVec.ofNat 64 cap = -1#64 := by bv_omega
      rw [hm1] at hto; simp at hto; omega
    have hx20_add_beq : (BitVec.ofNat 64 cap + 1#64 == 0#64) = false := beq_false_of_ne hx20_add_ne
    dsimp only [cur1]; rw [hvnw]
    unfold ptsToU32
    by_cases hmin : mp.version < vn.minVersion.truncate 8
    · have hmin_br : decide (BitVec.truncate 32 cur.x25 <
          BitVec.zeroExtend 32 ((Carbon.Pure.readSlice (leBytes32 vn.minVersion) 0 1).getD 0 0#8)) = true := by
        rw [hx25, readSlice_leBytes32_byte0]; apply decide_eq_true; bv_omega
      have hrecv_eq := recv_eq_minVer_vn F K hmp hdec hvn hmin
      have hphys_eq : recvPhysNeed d e.stateBs e.msgBs = d.decodePhys e.stateBs :=
        recvCost_eq_minVer_vn F K d.decodePhys d.encPhys d.initInnerPhys d.msgDeserPhys
          d.statesFromPbPhys d.statesRecvPhys d.statesIntoPbPhys d.chainFromPbPhys
          d.chainNewPhys d.chainFromPhys d.chainIntoPbPhys d.chainAddEpochPhys d.chainRecvKeyPhys
          hmp hdec hvn hmin
      have hslots_eq : recvSlotsNeed d e.stateBs e.msgBs = d.decodeSlots e.stateBs :=
        recvCost_eq_minVer_vn F K d.decodeSlots d.encSlots d.initInnerSlots d.msgDeserSlots
          d.statesFromPbSlots d.statesRecvSlots d.statesIntoPbSlots d.chainFromPbSlots
          d.chainNewSlots d.chainFromSlots d.chainIntoPbSlots d.chainAddEpochSlots d.chainRecvKeySlots
          hmp hdec hvn hmin
      rw [split_uninit_zero e.sretPtr 8#64 8 40 0x30,
          split_uninit_off e.sretPtr 8#64 9#64 1 39 40,
          split_uninit_off e.sretPtr 9#64 0x20#64 23 16 39]
      refine reaches_materialize_any (e.sretPtr + 9#64) 23
        (by sep_frame; exact Entails.rfl) fun errTail herrTail => ?_
      refine reaches_materialize_any (e.sretPtr + 0x20#64) 16
        (by sep_frame; exact Entails.rfl) fun resTail hresTail => ?_
      by_cases hcap0 : cap = 0
      · subst hcap0
        have hz0 : BitVec.ofNat 64 0 = 0#64 := rfl; rw [hz0]
        sym_steps to 0x3c0
        have hpack_err := pack_recvResult_err_tag m.Block e.sretPtr .minimumVersion errTail resTail
          e.hsret_bnd herrTail hresTail trivial
        rw [← hrecv_eq] at hpack_err
        unfold ptsToU64 ptsToU8 vecNoneNicheWord spqrErrorTag at hpack_err; sep_rw [hpack_err]
        unfold ptsToU32 at hpack_vn_some; rw [hz0] at hpack_vn_some; sep_rw [hpack_vn_some]
        sep_rw [hrepack_msg]
        have hdrop_vn := optVnWordOwn_drop_lt1 m.Block e.spF cur.x20 (some vn) (by rw [hvnw]; rfl)
        refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
          (Reaches.bupd_left (Entails.trans (sepConj_mono_left _ hdrop_vn) (bupd_frame_r _ _)) ?_)
        sym_bind_regs rbCur
        have hs_cur : SimdD8To15Eq e.rb rbCur :=
          ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq, hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
        have h3c0_call := h3c0 rbCur pre.chain (pre.inner.map PqRatchetState.Inner.v1) pa sa
          rfl hs_cur hx26 (by omega) (by omega)
        exact Reaches.mono_pre (by sep_cancel) h3c0_call
      · have hpos : 1 ≤ cap := Nat.pos_of_ne_zero hcap0
        have hsle : BitVec.sle 1#64 (BitVec.ofNat 64 cap) = true := sle_one_of_pos_lt63 hpos hcap
        have hcap_nz : BitVec.ofNat 64 cap ≠ 0#64 := ofNat64_ne_zero_of_lt63 hpos hcap
        sym_steps to 0x3b0
        have hpack_err := pack_recvResult_err_tag m.Block e.sretPtr .minimumVersion errTail resTail
          e.hsret_bnd herrTail hresTail trivial
        rw [← hrecv_eq] at hpack_err
        unfold ptsToU64 ptsToU8 vecNoneNicheWord spqrErrorTag at hpack_err; sep_rw [hpack_err]
        unfold ptsToU32 at hpack_vn_some; sep_rw [hpack_vn_some]
        sep_rw [hrepack_msg]
        sym_bind_regs rbCur
        have hs_cur : SimdD8To15Eq e.rb rbCur :=
          ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq, hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
        have h3b0_call := h3b0 rbCur vn pre.chain (pre.inner.map PqRatchetState.Inner.v1) pa sa
          rfl hs_cur hcap_nz hx26 (by omega) (by omega)
        have hx20_rb : rbCur.x20 = cur.x20 := hvnw.symm; rw [hx20_rb] at h3b0_call
        exact Reaches.mono_pre (by sep_cancel) h3b0_call
    · have hmin_br : decide (BitVec.truncate 32 cur.x25 <
          BitVec.zeroExtend 32 ((Carbon.Pure.readSlice (leBytes32 vn.minVersion) 0 1).getD 0 0#8)) = false := by
        rw [hx25, readSlice_leBytes32_byte0]; apply decide_eq_false; bv_omega
      cases hinner : pre.inner with
      | none =>
        have hx26_eq : cur.x26 = nicheMinus3Word := hx26.mpr (by simp [hinner])
        have hrecv_eq := recv_eq_v0_vn F K hmp hdec hvn hmin hinner
        have hphys_eq : recvPhysNeed d e.stateBs e.msgBs = d.decodePhys e.stateBs :=
          recvCost_eq_v0_vn F K d.decodePhys d.encPhys d.initInnerPhys d.msgDeserPhys
            d.statesFromPbPhys d.statesRecvPhys d.statesIntoPbPhys d.chainFromPbPhys
            d.chainNewPhys d.chainFromPhys d.chainIntoPbPhys d.chainAddEpochPhys d.chainRecvKeyPhys
            hmp hdec hvn hmin hinner
        have hslots_eq : recvSlotsNeed d e.stateBs e.msgBs = d.decodeSlots e.stateBs :=
          recvCost_eq_v0_vn F K d.decodeSlots d.encSlots d.initInnerSlots d.msgDeserSlots
            d.statesFromPbSlots d.statesRecvSlots d.statesIntoPbSlots d.chainFromPbSlots
            d.chainNewSlots d.chainFromSlots d.chainIntoPbSlots d.chainAddEpochSlots d.chainRecvKeySlots
            hmp hdec hvn hmin hinner
        rw [hx26_eq]; unfold nicheMinus3Word
        sym_steps to 0x394
        unfold ptsToU32 at hpack_vn_some; sep_rw [hpack_vn_some]
        sep_rw [hrepack_msg]
        sym_bind_regs rbCur
        have hs_cur : SimdD8To15Eq e.rb rbCur :=
          ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq, hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
        have h394 := recv_at_394_empty m d e h3a8 rbCur pre pa sa rfl rfl
          (iff_of_true rfl (by simp [hinner])) hs_cur hrecv_eq (by omega) (by omega)
        rw [hvn, hinner] at h394
        have hx20_rb : rbCur.x20 = cur.x20 := hvnw.symm; rw [hx20_rb] at h394
        exact Reaches.mono_pre (by sep_cancel) h394
      | some pb =>
        have hx8_1 : cur.x8.truncate 32 = 1#32 := by
          rw [hx8]; unfold stateVersion; rw [hinner]; rfl
        have hx26_ne : cur.x26 ≠ nicheMinus3Word := fun hz => by have h := hx26.mp hz; simp [hinner] at h
        have hx26_add : cur.x26 + 3#64 ≠ 0#64 := by
          unfold nicheMinus3Word at hx26_ne; intro hz; apply hx26_ne; bv_omega
        have hx26_beq : (cur.x26 + 3#64 == 0#64) = false := beq_false_of_ne hx26_add
        rcases bv8_trichotomy mp.version with hv0 | hv1 | hgt
        · have hx25_0 : cur.x25.truncate 32 = 0#32 := by rw [hx25, hv0]; rfl
          sym_steps to 0x1e0
          conv in regsOwn _ => rw [hx25_0, hx8_1]
          sym_steps to 0x43c
          unfold ptsToU32 at hpack_vn_some; sep_rw [hpack_vn_some]
          sep_rw [hrepack_msg]
          sym_bind_regs rbCur
          have hs_cur : SimdD8To15Eq e.rb rbCur :=
            ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq, hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
          have h43c := recv_less_at_43c m d e hrel h9f4 h3b0 h3c0 h364 rbCur mp pre vn pb pa sa
            rfl rfl rfl hx25_0 (by simpa [hinner] using hx26) hs_cur hmp hdec hvn hinner hmin hv0
            hpa_max hpa_dec hsa_dec
          have hx20_rb : rbCur.x20 = cur.x20 := hvnw.symm; rw [hx20_rb] at h43c
          exact Reaches.mono_pre (by try dsimp only [Option.map]; sep_cancel) h43c
        · have hx25_1 : cur.x25.truncate 32 = 1#32 := by rw [hx25, hv1]; rfl
          have hmin_ok : ∀ vn', pre.versionNegotiation = some vn' → ¬ (1#8 < vn'.minVersion.truncate 8) := by
            intro vn' h; rw [hvn] at h; injection h with heq; subst heq; simpa [hv1] using hmin
          have hrecv_eq := recv_eq_v1_eq F K hmp hdec hinner hv1 hmin_ok
          have hphys_eq := recvPhysNeed_eq_v1_eq d hmp hdec hinner hv1 hmin_ok
          have hslots_eq := recvSlotsNeed_eq_v1_eq d hmp hdec hinner hv1 hmin_ok
          sym_steps to 0x1e0
          conv in regsOwn _ => rw [hx25_1, hx8_1]
          sym_steps to 0x318
          unfold ptsToU32 at hpack_vn_some; sep_rw [hpack_vn_some]
          sym_bind_regs rbCur
          have hs_cur : SimdD8To15Eq e.rb rbCur :=
            ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq, hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
          have h318 := recv_at_318_eq_ver m d e hrel h604 rbCur mp remPtr msgRest pre pb pa sa
            rfl rfl rfl rfl hx22 hx21 hx24 hx23 hs_cur hrem_lt hrem_ptr hrepack_msg hinner
            hrecv_eq hphys_eq hslots_eq hpa_max hpa_dec hsa_dec
          rw [hvn] at h318
          have hx20_rb : rbCur.x20 = cur.x20 := hvnw.symm; rw [hx20_rb] at h318
          exact Reaches.mono_pre (by try dsimp only [Option.map]; sep_cancel) h318
        · have hgt_le_f : decide (BitVec.truncate 32 cur.x25 ≤ 1#32) = false := by
            rw [hx25]; apply decide_eq_false; change 1#8 < mp.version at hgt; bv_omega
          have hgt_le : decide (1#32 ≤ BitVec.truncate 32 cur.x25) = true := by
            rw [hx25]; apply decide_eq_true; change 1#8 < mp.version at hgt; bv_omega
          sym_steps to 0x1e0
          conv in regsOwn _ => rw [hx8_1, hgt_le_f, hgt_le]
          sym_steps to 0x1f0
          unfold ptsToU32 at hpack_vn_some; sep_rw [hpack_vn_some]
          sep_rw [hrepack_msg]
          sym_bind_regs rbCur
          have hs_cur : SimdD8To15Eq e.rb rbCur :=
            ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq, hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
          have h1f0 := recv_greater_at_1f0 m d e hrel h418 h9f4 rbCur mp pre vn pb pa sa
            rfl rfl rfl hx21 rfl rfl hs_cur hmp hdec hvn hinner hmin hgt hpa_max hpa_dec hsa_dec
          have hx20_rb : rbCur.x20 = cur.x20 := hvnw.symm; rw [hx20_rb] at h1f0
          exact Reaches.mono_pre (by try dsimp only [Option.map]; sep_cancel) h1f0

end LibsignalBinary.Proofs.Spqr.TopApiNegotiateMatrix
