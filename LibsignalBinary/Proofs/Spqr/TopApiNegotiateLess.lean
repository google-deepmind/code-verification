/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiJoin -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.TopApiNegotiateBase
import LibsignalBinary.Proofs.Spqr.TopApiNegotiateGreaterTail
import LibsignalBinary.Proofs.Spqr.TopApiNegotiateLessHelpers

/-!
# SPQR v1.6.0 `spqr::recv` `Ordering::Less` Downgrade (`+0x43c .. +0x600`, `TopApiNegotiateLess`)

Machine-code verification of the `Ordering::Less` (`msg.version < 1`, i.e., `msg.version = 0`)
downgrade branch (`+0x43c .. +0x600`, `+0x980 .. +0x9a0`) of **Export 32** (`spqr::recv`) in
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiNegotiateLess

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  Qp SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  emp_sepConj ptsTo_nil ptsTo_append
  sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left bupd_frame_r
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Version Direction ChainPB Chain
  VersionNegotiationPB PqRatchetState V1State
  MsgPreamble PqRatchetStatePB
  spqrDeps spqrHkdfWith
  msgPreamble decodeState initInner chainFrom recv
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord extMaxLogLevelFilterSym SpqrByteVecOwn OptChainPBOwn ChainOwn
  OptChainParamsPBOwn spqrErrorTag SpqrErrorOwn ChainResultOwn reaches_pull_pure_4
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus3Word OptPqRatchetInnerPBOwn)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound ptsTo_split_16 bytes_eq_leBytes64 ptsTo_80_split_add ptsTo_128_split_add
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  spqrRecvAtom RecvResultOwn initInnerPbVal spqrInitInnerSpec_frameX16 spqrInitInnerSpec_frameX30
  reaches_materialize_4th
)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SimdD8To15Eq ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Spqr.InitApiInner (split_uninit_zero split_uninit_off simd_stepN)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (
  RecvFrameSavedOwn chainFromSpec_frameX16 chainFromSpec_frameX30
  chainIntoPbCallSpec_frameX16 chainIntoPbCallSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (
  SpqrTopApiDeps recvStackNeed recvPhysNeed recvSlotsNeed
  opt_req_le_max_of_phys_avail pack_recvResult_err_tag
)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (
  RecvEnv RecvRelocFacts OptVnWordOwn PreSlotOwn RecvAt9f4 RecvAt3b0 RecvAt3c0 RecvAt364
)
open LibsignalBinary.Proofs.Spqr.TopApiNegotiateBase (
  spF_fp_sub30 recvScratch160_eq bring_to_front reaches_forget_front reaches_materialize_front
  reaches_spF_props spF_off_ok spF_self_ok reaches_unpack_exists_4th
  reaches_with_pers_3rd reaches_drop_3rd
  reaches_unpack_budget_4th reaches_clamp_budget2_4th reaches_clamp_budget3_4th
  chainOwn_word0_front ptsTo_80_chain_split pack_recvResult_err_own decodeState_vn_authKey_lt62
)
open LibsignalBinary.Proofs.Spqr.TopApiNegotiateGreaterTail (
  leBytes128_append64 ptsTo_pair128 recvFrameSavedOwn_eq sn_bounds_neg pack_recvFrameSavedOwn
  reaches_reloc_any reaches_entails_4th reaches_bupd_4th reaches_forget_4th reaches_merge_uninit_4th
)
open LibsignalBinary.Proofs.Spqr.TopApiNegotiateLessHelpers (
  halfQp optVnSome_split_half optVnSome_rejoin_half optVnWordOwn_drop_lt1
  recv_eq_less recvBranchCost_eq_less recv_at_338_empty
)

attribute [local simp]
  spqrInitInnerSpec_frameX16 spqrInitInnerSpec_frameX30
  chainFromSpec_frameX16 chainFromSpec_frameX30
  chainIntoPbCallSpec_frameX16 chainIntoPbCallSpec_frameX30

private theorem recvPhysNeed_eq_less {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl} (d : SpqrTopApiDeps F K onExit pl ctx m)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble} {pre : PqRatchetStatePB V1State}
    {vn : VersionNegotiationPB} {pb : V1State}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = some vn) (hinner : pre.inner = some pb)
    (hmin : ¬ (mp.version < vn.minVersion.truncate 8)) (hv0 : mp.version = 0#8) :
    recvPhysNeed d stateBs msgBs = d.decodePhys stateBs + match Direction.fromI32? vn.direction with
      | none => 0 | some dir => d.initInnerPhys .v0 dir vn.authKey + d.chainFromPhys pre.chain (some vn) +
          match chainFrom (spqrHkdfWith F) pre.chain (some vn) with | .error _ => 0 | .ok ch' => d.chainIntoPbPhys ch' :=
  recvBranchCost_eq_less F K d.decodePhys d.encPhys d.initInnerPhys d.msgDeserPhys d.statesFromPbPhys
    d.statesRecvPhys d.statesIntoPbPhys d.chainFromPbPhys d.chainNewPhys d.chainFromPhys d.chainIntoPbPhys
    d.chainAddEpochPhys d.chainRecvKeyPhys hmp hdec hvn hinner hmin hv0
private theorem recvSlotsNeed_eq_less {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl} (d : SpqrTopApiDeps F K onExit pl ctx m)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble} {pre : PqRatchetStatePB V1State}
    {vn : VersionNegotiationPB} {pb : V1State}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = some vn) (hinner : pre.inner = some pb)
    (hmin : ¬ (mp.version < vn.minVersion.truncate 8)) (hv0 : mp.version = 0#8) :
    recvSlotsNeed d stateBs msgBs = d.decodeSlots stateBs + match Direction.fromI32? vn.direction with
      | none => 0 | some dir => d.initInnerSlots .v0 dir vn.authKey + d.chainFromSlots pre.chain (some vn) +
          match chainFrom (spqrHkdfWith F) pre.chain (some vn) with | .error _ => 0 | .ok ch' => d.chainIntoPbSlots ch' :=
  recvBranchCost_eq_less F K d.decodeSlots d.encSlots d.initInnerSlots d.msgDeserSlots d.statesFromPbSlots
    d.statesRecvSlots d.statesIntoPbSlots d.chainFromPbSlots d.chainNewSlots d.chainFromSlots d.chainIntoPbSlots
    d.chainAddEpochSlots d.chainRecvKeySlots hmp hdec hvn hinner hmin hv0
private theorem reaches_materialize_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C Tail R : SepProp} (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hperm : Tail ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ bs : List (BitVec 8), bs.length = len → Reaches onExit pc (A ∗ B ∗ C ∗ ptsTo addr .full bs ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ Tail) post :=
  Reaches.mono_pre (by rw [← sepConj_assoc, ← sepConj_assoc]; exact sepConj_mono_right _ hperm)
    (by simp only [sepConj_assoc]; exact reaches_materialize_4th addr len hk)
private theorem reaches_pull_pure_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {S R : SepProp} (P : Prop) {post : BitVec 64 → SepProp}
    (hperm : S ⊢ ⌜P⌝ ∗ R) (hk : P → Reaches onExit pc R post) : Reaches onExit pc S post :=
  Reaches.mono_pre hperm (Reaches.pure_left hk)
private theorem reaches_front1 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {S R : SepProp} (A : SepProp) {post : BitVec 64 → SepProp}
    (hperm : S ⊢ A ∗ R) (hk : Reaches onExit pc (A ∗ R) post) : Reaches onExit pc S post := Reaches.mono_pre hperm hk
private theorem reaches_front3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {S R : SepProp} (A B C : SepProp) {post : BitVec 64 → SepProp}
    (hperm : S ⊢ A ∗ B ∗ C ∗ R) (hk : Reaches onExit pc (A ∗ B ∗ C ∗ R) post) : Reaches onExit pc S post :=
  Reaches.mono_pre hperm hk
private theorem reaches_front4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {S R : SepProp} (A B C D : SepProp) {post : BitVec 64 → SepProp}
    (hperm : S ⊢ A ∗ B ∗ C ∗ D ∗ R) (hk : Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ R) post) : Reaches onExit pc S post :=
  Reaches.mono_pre hperm hk

attribute [local irreducible]
  recvPhysNeed recvSlotsNeed recvStackNeed RecvFrameSavedOwn RecvResultOwn recv
  ChainOwn Chain.intoPb

/-! ## 1. Post-`chain_from` Success (`+0x550 .. +0x600`) -/

set_option maxHeartbeats 400000 in
private theorem recv_less_at_550 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d)
    (h364 : ∀ cur dropPre preVn preInner stChain pa sa,
      RecvAt364 e cur dropPre preVn preInner stChain pa sa)
    (cur : MachineRegs) (vn : VersionNegotiationPB) (pb : V1State)
    (ch' : Chain) (w0 : BitVec 64) (bs80 : List (BitVec 8)) (Hch : SepProp)
    (pa sa : Nat)
    (hsp : cur.sp = e.spF) (hx29 : cur.x29 = e.fp)
    (hx19 : cur.x19 = e.sretPtr) (hx8 : cur.x8 = w0)
    (hsimd : SimdD8To15Eq e.rb cur)
    (hbs80 : bs80.length = 80)
    (hrec_ch : ∀ dst : BitVec 64, dst.toNat + 0x58 ≤ 2 ^ 64 →
      (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bs80 ∗ Hch) ⊢
        ChainOwn m.Block dst .full ch')
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs =
      .ok { state := [], key := none })
    (hpa_max : pa ≤ MAX_MALLOC_REQ)
    (hphys_into : d.chainIntoPbPhys ch' ≤ pa)
    (hslots_into : d.chainIntoPbSlots ch' ≤ sa)
    (hpa_rem : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa - d.chainIntoPbPhys ch')
    (hsa_rem : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa - d.chainIntoPbSlots ch') :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x550#64)
      (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        ptsTo (e.spF + 0x370#64) .full (leBytes128 (word128OfBytesLE bs80 0)) ∗
        ptsTo (e.spF + 0x380#64) .full (leBytes64 (word64OfBytesLE bs80 16)) ∗
        ptsTo (e.spF + 0xb70#64) .full (leBytes128 (word128OfBytesLE (bs80.drop 24) 0)) ∗
        ptsTo (e.spF + 0xb80#64) .full (leBytes128 (word128OfBytesLE (bs80.drop 24) 16)) ∗
        ptsTo (e.spF + 0xb90#64) .full (leBytes128 (word128OfBytesLE (bs80.drop 24) 32)) ∗
        ptsTo (e.spF + 0xba0#64) .full (leBytes64 (word64OfBytesLE (bs80.drop 24) 48)) ∗ Hch ∗
        OptPqRatchetInnerPBOwn m.Block (e.spF + 0x790#64) .full none ∗
        OptVnWordOwn m.Block e.spF cur.x20 (some vn) ∗
        ptsToUninit (e.spF + 0x30#64) 0x50 ∗
        OptPqRatchetInnerPBOwn m.Block (e.spF + 0x80#64) .full (some (.v1 pb)) ∗
        ptsToUninit (e.spF + 0x160#64) 0x160 ∗
        ptsToUninit (e.spF + 0x2c0#64) 0x58 ∗ ptsToUninit (e.spF + 0x318#64) 0x58 ∗
        ptsToUninit (e.spF + 0x388#64) 0x408 ∗ ptsToUninit (e.spF + 0x870#64) 0x2e0 ∗
        ptsToUninit (e.spF + 0xb50#64) 32 ∗ ptsToUninit (e.spF + 0xba8#64) 0x778 ∗
        ptsToUninit e.sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
        m.Heap pa sa ∗ e.extraPre)
      e.exitPost := by
  have hcode := e.hcode
  have hsret_nz := e.hsret_nz; have hsret_al := e.hsret_al; have hsret_bnd := e.hsret_bnd; have hven_594 := e.hpl.ven_0x594
  obtain ⟨_s0, _s1, _s2, _s3, _s4, _s5, _s6, _s7, _s8, hsn_into, _s10, _s11, _s12, _s13⟩ :=
    sn_bounds_neg d
  refine reaches_spF_props e fun h16 hal hbnd => ?_
  obtain ⟨h318_nz, h318_al, h318_bnd⟩ := spF_off_ok 0x318 0x58 h16 hal hbnd
  obtain ⟨h190_nz, h190_al, h190_bnd⟩ := spF_off_ok 0x190 0x50 h16 hal hbnd
  rw [split_uninit_off e.spF 0x160#64 0x190#64 0x30 0x130 0x160,
      split_uninit_off e.spF 0x190#64 0x1e0#64 0x50 0xe0 0x130,
      split_uninit_off e.spF 0x318#64 0x320#64 8 80 0x58,
      split_uninit_off e.spF 0x320#64 0x330#64 16 64 80,
      split_uninit_off e.spF 0x330#64 0x338#64 8 56 64,
      split_uninit_off e.spF 0x338#64 0x348#64 16 40 56,
      split_uninit_off e.spF 0x348#64 0x358#64 16 24 40,
      split_uninit_off e.spF 0x358#64 0x368#64 16 8 24,
      recvFrameSavedOwn_eq]
  have hcur_rw : cur = { cur with sp := e.spF, x29 := e.fp, x19 := e.sretPtr, x8 := w0 } := by
    cases cur; dsimp only at hsp hx29 hx19 hx8; subst hsp hx29 hx19 hx8; rfl
  conv in regsOwn _ => rw [hcur_rw]
  have ha_2c0_60 : (e.spF + 0x2c0#64) + 0x60#64 = e.spF + 0x320#64 := by rw [BitVec.add_assoc]; rfl
  have ha_2c0_78 : (e.spF + 0x2c0#64) + 0x78#64 = e.spF + 0x338#64 := by rw [BitVec.add_assoc]; rfl
  have ha_2c0_88 : (e.spF + 0x2c0#64) + 0x88#64 = e.spF + 0x348#64 := by rw [BitVec.add_assoc]; rfl
  have ha_2c0_98 : (e.spF + 0x2c0#64) + 0x98#64 = e.spF + 0x358#64 := by rw [BitVec.add_assoc]; rfl
  have ha_160_30 : (e.spF + 0x160#64) + 0x30#64 = e.spF + 0x190#64 := by rw [BitVec.add_assoc]; rfl
  rw [← ha_2c0_60, ← ha_2c0_78, ← ha_2c0_88, ← ha_2c0_98]
  dsimp only [RecvEnv.spF] at hal h318_nz h318_al h318_bnd h190_nz h190_al h190_bnd ha_2c0_60 ha_2c0_78 ha_2c0_88 ha_2c0_98 ha_160_30 ⊢
  simp only [sepConj_assoc]
  sym_steps
  try unfold ptsToU64
  rw [ha_2c0_60, ha_2c0_78, ha_2c0_88, ha_2c0_98]
  have hch_dst :
      (ptsTo ((e.rb.sp - 0x1380#64) + 0x318#64) .full (leBytes64 w0) ∗
       ptsTo ((e.rb.sp - 0x1380#64) + 0x320#64) .full (leBytes128 (word128OfBytesLE bs80 0)) ∗
       ptsTo ((e.rb.sp - 0x1380#64) + 0x330#64) .full (leBytes64 (word64OfBytesLE bs80 16)) ∗
       ptsTo ((e.rb.sp - 0x1380#64) + 0x338#64) .full (leBytes128 (word128OfBytesLE (bs80.drop 24) 0)) ∗
       ptsTo ((e.rb.sp - 0x1380#64) + 0x348#64) .full (leBytes128 (word128OfBytesLE (bs80.drop 24) 16)) ∗
       ptsTo ((e.rb.sp - 0x1380#64) + 0x358#64) .full (leBytes128 (word128OfBytesLE (bs80.drop 24) 32)) ∗
       ptsTo ((e.rb.sp - 0x1380#64) + 0x368#64) .full (leBytes64 (word64OfBytesLE (bs80.drop 24) 48)) ∗ Hch) ⊢
      ChainOwn m.Block ((e.rb.sp - 0x1380#64) + 0x318#64) .full ch' := by
    have h80 := (ptsTo_80_chain_split (e.rb.sp - 0x1380#64) 0x320#64 0x330#64 0x338#64 0x348#64 0x358#64 0x368#64 hbs80).symm
    have ha : (e.rb.sp - 0x1380#64) + 0x320#64 = ((e.rb.sp - 0x1380#64) + 0x318#64) + 8#64 := by
      rw [BitVec.add_assoc]; rfl
    sep_rw [Entails.of_eq h80]; rw [ha]; exact Entails.trans (by sep_perm) (hrec_ch _ h318_bnd)
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hch_dst ?_
  have hlinks_max : 112 * ch'.links.length ≤ MAX_MALLOC_REQ :=
    opt_req_le_max_of_phys_avail (Nat.le_trans (d.chainIntoPb_phys_ge ch') (by omega)) hpa_max
  have hinto_call := d.chain_into_pb_ok (e.spF + 0x318#64) (e.spF + 0x190#64) ch' pa sa
  dsimp only [RecvEnv.spF] at hinto_call
  sym_call hinto_call
  have hs1 := simd_stepN (by assumption) hsimd
  refine reaches_clamp_budget2_4th m ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x370#64) 16 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x380#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb70#64) 16 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb80#64) 16 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb90#64) 16 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xba0#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x370#64 0x380#64 16 8 0x18 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xba0#64 0xba8#64 8 0x778 0x780 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb90#64 0xba0#64 16 0x780 0x790 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb80#64 0xb90#64 16 0x790 0x7a0 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb70#64 0xb80#64 16 0x7a0 0x7b0 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb50#64 0xb70#64 32 0x7b0 0x7d0 (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rInto
  refine reaches_front4 ctx (regsOwn rInto) (StackBelow (e.rb.sp - 0x1380#64) (recvStackNeed d - 0x1380))
    (OptPqRatchetInnerPBOwn m.Block ((e.rb.sp - 0x1380#64) + 0x790#64) .full none)
    (by sep_frame; exact Entails.rfl) ?_
  unfold OptPqRatchetInnerPBOwn; dsimp only
  refine reaches_unpack_exists_4th fun inTail => ?_
  simp only [sepConj_assoc]
  refine reaches_pull_pure_4 fun ⟨h790_bnd_e0, hinTail⟩ => ?_
  have ht_cat : inTail = inTail.take 8 ++ (inTail.drop 8).take 128 ++ inTail.drop 136 := by
    rw [List.append_assoc, show inTail.drop 136 = (inTail.drop 8).drop 128 by rw [List.drop_drop],
        List.take_append_drop, List.take_append_drop]
  have ht8 : (inTail.take 8).length = 8 := by simp [hinTail]
  have ht128 : ((inTail.drop 8).take 128).length = 128 := by simp [hinTail]
  have ht80 : (inTail.drop 136).length = 80 := by simp [hinTail]
  have h798_split :
      ptsTo (((e.rb.sp - 0x1380#64) + 0x790#64) + 8#64) .full inTail =
      (ptsToU64 ((e.rb.sp - 0x1380#64) + 0x798#64) .full (word64OfBytesLE (inTail.take 8) 0) ∗
       ptsTo ((e.rb.sp - 0x1380#64) + 0x7a0#64) .full ((inTail.drop 8).take 128) ∗
       ptsTo ((e.rb.sp - 0x1380#64) + 0x820#64) .full (inTail.drop 136)) := by
    have ha798 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0x798#64 := by
      rw [BitVec.add_assoc]; rfl
    have ha7a0 : ((e.rb.sp - 0x1380#64) + 0x798#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0x7a0#64 := by
      rw [BitVec.add_assoc]; rfl
    have ha820 : ((e.rb.sp - 0x1380#64) + 128#64) = (e.rb.sp - 0x1380#64) + 128#64 := rfl
    have ha820' : ((e.rb.sp - 0x1380#64) + 0x7a0#64) + 128#64 = (e.rb.sp - 0x1380#64) + 0x820#64 := by
      rw [BitVec.add_assoc]; rfl
    have h798_b : ((e.rb.sp - 0x1380#64) + 0x798#64).toNat + 216 ≤ 2 ^ 64 :=
      ha798 ▸ add_ofNat_bound (n1 := 8) (n2 := 216) h790_bnd_e0
    have h7a0_b : ((e.rb.sp - 0x1380#64) + 0x7a0#64).toNat + 208 ≤ 2 ^ 64 :=
      ha7a0 ▸ add_ofNat_bound (n1 := 8) (n2 := 208) h798_b
    rw [ha798]; conv_lhs => rw [ht_cat, List.append_assoc]
    rw [ptsTo_append (by rw [List.length_append]; omega), ht8, ha7a0,
        ptsTo_append (by omega), ht128, ha820']
    conv_lhs => rw [bytes_eq_leBytes64 ht8]
    rfl
  rw [h798_split]
  have h790_pair :
      (ptsToU64 ((e.rb.sp - 0x1380#64) + 0x790#64) .full nicheMinus3Word ∗
       ptsToU64 ((e.rb.sp - 0x1380#64) + 0x798#64) .full (word64OfBytesLE (inTail.take 8) 0)) =
      ptsTo ((e.rb.sp - 0x1380#64) + 0x790#64) .full
        (leBytes64 nicheMinus3Word ++ leBytes64 (word64OfBytesLE (inTail.take 8) 0)) := by
    have ha : ((e.rb.sp - 0x1380#64) + 0x790#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0x798#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [← ha, ptsToU64_pair_eq]
  refine reaches_front3 ctx (regsOwn rInto) (StackBelow (e.rb.sp - 0x1380#64) (recvStackNeed d - 0x1380))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq h790_pair) ?_
  rw [ptsTo_128_split_add (e.rb.sp - 0x1380#64) 0x7a0#64 ht128,
      ptsTo_80_split_add (e.rb.sp - 0x1380#64) 0x820#64 ht80,
      split_uninit_off (e.rb.sp - 0x1380#64) 0x160#64 0x168#64 8 40 0x30,
      split_uninit_off (e.rb.sp - 0x1380#64) 0x1e0#64 0x200#64 32 192 0xe0,
      split_uninit_off (e.rb.sp - 0x1380#64) 0x200#64 0x220#64 32 160 192,
      split_uninit_off (e.rb.sp - 0x1380#64) 0x220#64 0x240#64 32 128 160,
      split_uninit_off (e.rb.sp - 0x1380#64) 0x240#64 0x260#64 32 96 128,
      split_uninit_off (e.rb.sp - 0x1380#64) 0x260#64 0x280#64 32 64 96,
      split_uninit_off (e.rb.sp - 0x1380#64) 0x280#64 0x2a0#64 32 32 64]
  simp only [show (0x7a0#64 : BitVec 64) + 16#64 = 0x7b0#64 from rfl,
    show (0x7a0#64 : BitVec 64) + 32#64 = 0x7c0#64 from rfl,
    show (0x7a0#64 : BitVec 64) + 48#64 = 0x7d0#64 from rfl,
    show (0x7a0#64 : BitVec 64) + 64#64 = 0x7e0#64 from rfl,
    show (0x7a0#64 : BitVec 64) + 80#64 = 0x7f0#64 from rfl,
    show (0x7a0#64 : BitVec 64) + 96#64 = 0x800#64 from rfl,
    show (0x7a0#64 : BitVec 64) + 112#64 = 0x810#64 from rfl,
    show (0x820#64 : BitVec 64) + 16#64 = 0x830#64 from rfl,
    show (0x820#64 : BitVec 64) + 32#64 = 0x840#64 from rfl,
    show (0x820#64 : BitVec 64) + 48#64 = 0x850#64 from rfl,
    show (0x820#64 : BitVec 64) + 64#64 = 0x860#64 from rfl,
    sepConj_assoc]
  sym_steps to 0x5f8
  try unfold ptsToU64
  have h1e0_split :
      ptsTo ((e.rb.sp - 0x1380#64) + 0x1e0#64) .full
        (leBytes128 (word64OfBytesLE (inTail.take 8) 0 ++ nicheMinus3Word) ++
         leBytes128 (word128OfBytesLE ((inTail.drop 8).take 128) 0)) =
      (ptsTo ((e.rb.sp - 0x1380#64) + 0x1e0#64) .full (leBytes64 (-3#64)) ∗
       ptsTo ((e.rb.sp - 0x1380#64) + 0x1e8#64) .full
         (leBytes64 (word64OfBytesLE (inTail.take 8) 0)) ∗
       ptsTo ((e.rb.sp - 0x1380#64) + 0x1f0#64) .full
         (leBytes128 (word128OfBytesLE ((inTail.drop 8).take 128) 0))) := by
    rw [← ptsTo_pair128 (e.rb.sp - 0x1380#64) 0x1e0#64 0x1f0#64, leBytes128_append64,
        ← ptsToU64_pair_eq]
    have ha1e8 : ((e.rb.sp - 0x1380#64) + 0x1e0#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0x1e8#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [ha1e8, sepConj_assoc]; rfl
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq h1e0_split) ?_
  sym_steps to 0x338
  have hsrc128 := (ptsTo_128_split_add (e.rb.sp - 0x1380#64) 0x7a0#64 ht128).symm
  have hsrc80 := (ptsTo_80_split_add (e.rb.sp - 0x1380#64) 0x820#64 ht80).symm
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq hsrc128) ?_
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq hsrc80) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x790#64) 16 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x7a0#64) 128 (by sep_frame; exact Entails.rfl) ?_ (hlen := ht128)
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x820#64) 80 (by sep_frame; exact Entails.rfl) ?_ (hlen := ht80)
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x1e0#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x1e8#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x1f0#64) 16 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x200#64) 32 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x220#64) 32 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x240#64) 32 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x260#64) 32 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x280#64) 32 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x2a0#64) 32 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x1e8#64 0x1f0#64 8 16 24 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x1e0#64 0x1e8#64 8 24 32 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x280#64 0x2a0#64 32 32 64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x260#64 0x280#64 32 64 96 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x240#64 0x260#64 32 96 128 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x220#64 0x240#64 32 128 160 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x200#64 0x220#64 32 160 192 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x1e0#64 0x200#64 32 192 0xe0 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x820#64 0x870#64 80 0x2e0 0x330 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x7a0#64 0x820#64 128 0x330 0x3b0 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x7a0#64 16 0x3b0 0x3c0 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0xb50#64 0x3c0 0x7d0 0xb90 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x388#64 0x790#64 0x408 0xb90 0xf98 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x370#64 0x388#64 0x18 0xf98 0xfb0 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x318#64 0x370#64 0x58 0xfb0 0x1008 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x2c0#64 0x318#64 0x58 0x1008 0x1060 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x1e0#64 0x2c0#64 0xe0 0x1060 (0x1320 - 0x1e0) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
    (Entails.of_eq (pack_recvFrameSavedOwn d e.rb)) ?_
  sym_bind_regs rbCur
  have hs_cur : SimdD8To15Eq e.rb rbCur :=
    ⟨hs1.d8_eq, hs1.d9_eq, hs1.d10_eq, hs1.d11_eq, hs1.d12_eq, hs1.d13_eq, hs1.d14_eq, hs1.d15_eq⟩
  have h338 := recv_at_338_empty m d e h364 rbCur true (some vn) (some (.v1 pb)) (some ch'.intoPb)
    (pa - d.chainIntoPbPhys ch') (sa - d.chainIntoPbSlots ch')
    rfl rfl rfl hs_cur hrecv_eq hpa_rem hsa_rem
  have hx20_eq : rbCur.x20 = cur.x20 := rfl
  rw [hx20_eq] at h338
  refine Reaches.mono_pre ?_ h338
  dsimp only [PreSlotOwn, OptChainPBOwn, OptPqRatchetInnerPBOwn, TopApiJoin.PreInnerSomeOwn, ptsToU64, vecNoneNicheWord, RecvEnv.spF]
  simp only [↓reduceIte]; sep_cancel

/-! ## 2. Post-`chain_from` Dispatch (`+0x530 .. +0x54c`, `+0x980 .. +0x9a0`) -/

set_option maxHeartbeats 400000 in
private theorem recv_less_at_530 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d) (hrel : RecvRelocFacts F m.Block)
    (h9f4 : ∀ cur preVn preInner pa sa, RecvAt9f4 e cur preVn preInner pa sa)
    (h364 : ∀ cur dropPre preVn preInner stChain pa sa,
      RecvAt364 e cur dropPre preVn preInner stChain pa sa)
    (cur : MachineRegs) (preChain : Option ChainPB)
    (vn : VersionNegotiationPB) (pb : V1State) (pa sa : Nat)
    (hsp : cur.sp = e.spF) (hx29 : cur.x29 = e.fp) (hx19 : cur.x19 = e.sretPtr)
    (hsimd : SimdD8To15Eq e.rb cur)
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs =
      match chainFrom (spqrHkdfWith F) preChain (some vn) with
      | .error err => .error (.err err)
      | .ok _ => .ok { state := [], key := none })
    (hpa_max : pa ≤ MAX_MALLOC_REQ)
    (hphys_into : (match chainFrom (spqrHkdfWith F) preChain (some vn) with
      | .error _ => 0 | .ok ch' => d.chainIntoPbPhys ch') ≤ pa)
    (hslots_into : (match chainFrom (spqrHkdfWith F) preChain (some vn) with
      | .error _ => 0 | .ok ch' => d.chainIntoPbSlots ch') ≤ sa)
    (hpa_rem : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤
      pa - (match chainFrom (spqrHkdfWith F) preChain (some vn) with
        | .error _ => 0 | .ok ch' => d.chainIntoPbPhys ch'))
    (hsa_rem : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤
      sa - (match chainFrom (spqrHkdfWith F) preChain (some vn) with
        | .error _ => 0 | .ok ch' => d.chainIntoPbSlots ch')) :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x530#64)
      (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        ChainResultOwn m.Block (e.spF + 0xb50#64) .full (chainFrom (spqrHkdfWith F) preChain (some vn)) ∗
        OptPqRatchetInnerPBOwn m.Block (e.spF + 0x790#64) .full none ∗
        OptVnWordOwn m.Block e.spF cur.x20 (some vn) ∗
        ptsToUninit (e.spF + 0x30#64) 0x50 ∗
        OptPqRatchetInnerPBOwn m.Block (e.spF + 0x80#64) .full (some (.v1 pb)) ∗
        ptsToUninit (e.spF + 0x160#64) 0x160 ∗
        ptsToUninit (e.spF + 0x2c0#64) 0x58 ∗ ptsToUninit (e.spF + 0x318#64) 0x58 ∗
        ptsToUninit (e.spF + 0x370#64) 0x18 ∗ ptsToUninit (e.spF + 0x388#64) 0x408 ∗
        ptsToUninit (e.spF + 0x870#64) 0x2e0 ∗ ptsToUninit (e.spF + 0xba8#64) 0x778 ∗
        ptsToUninit e.sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
        m.Heap pa sa ∗ e.extraPre)
      e.exitPost := by
  have hcode := e.hcode
  have hsret_nz := e.hsret_nz; have hsret_al := e.hsret_al; have hsret_bnd := e.hsret_bnd
  refine reaches_spF_props e fun h16 hal hbnd => ?_
  have hb50_bnd := (spF_off_ok 0xb50 0x58 h16 hal hbnd).2.2
  have hb58_bnd24 := (spF_off_ok 0xb58 24 h16 hal hbnd).2.2
  have hsret8_bnd24 : (e.sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 8) (n2 := 24) (by have := e.hsret_bnd; omega)
  rw [recvFrameSavedOwn_eq]
  let cur1 : MachineRegs := { cur with sp := e.spF, x29 := e.fp, x19 := e.sretPtr }
  have hcur_rw : cur = cur1 := by
    dsimp only [cur1]; cases cur; dsimp only at hsp hx29 hx19; subst hsp hx29 hx19; rfl
  conv in regsOwn _ => rw [hcur_rw]
  dsimp only [cur1, RecvEnv.spF] at hal hb50_bnd hb58_bnd24 ⊢
  let cur1s : MachineRegs := { cur with sp := e.rb.sp - 0x1380#64, x29 := e.fp, x19 := e.sretPtr }
  simp only [sepConj_assoc]
  cases hcf : chainFrom (spqrHkdfWith F) preChain (some vn) with
  | error err =>
    rw [hcf] at hrecv_eq hphys_into hslots_into hpa_rem hsa_rem
    dsimp only [ChainResultOwn] at hrecv_eq hphys_into hslots_into hpa_rem hsa_rem ⊢
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]; apply Reaches.exists_left; intro tail56
    simp only [sepConj_assoc]
    refine reaches_pull_pure_any (((e.rb.sp - 0x1380#64) + 0xb50#64).toNat + 0x58 ≤ 2 ^ 64 ∧ tail56.length = 56)
      (by sep_frame; exact Entails.rfl) fun ⟨_, htail56⟩ => ?_
    refine reaches_front3 ctx (regsOwn cur1s) (StackBelow (e.rb.sp - 0x1380#64) (recvStackNeed d - 0x1380))
      (by sep_frame; exact Entails.rfl) ?_
    have hab58 : ((e.rb.sp - 0x1380#64) + 0xb50#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0xb58#64 := by rw [BitVec.add_assoc]; rfl
    have hab70 : ((e.rb.sp - 0x1380#64) + 0xb50#64) + 0x20#64 = (e.rb.sp - 0x1380#64) + 0xb70#64 := by rw [BitVec.add_assoc]; rfl
    rw [hab58, hab70]
    refine reaches_reloc_any (by sep_frame; exact Entails.rfl) (hrel.reloc_err err) hb58_bnd24
      fun errBs Herr herr_len herr_rec => ?_
    rw [ptsTo_split_16 ((e.rb.sp - 0x1380#64) + 0xb58#64) .full errBs (by omega) (by omega)]
    have hab68 : ((e.rb.sp - 0x1380#64) + 0xb58#64) + 16#64 = (e.rb.sp - 0x1380#64) + 0xb68#64 := by rw [BitVec.add_assoc]; rfl
    have hd16_eq := bytes_eq_leBytes64 (bs := errBs.drop 16) (by simp [herr_len])
    rw [hab68, hd16_eq, split_uninit_off (e.rb.sp - 0x1380#64) 0x370#64 0x380#64 16 8 0x18,
        split_uninit_zero e.sretPtr 8#64 8 40 0x30, split_uninit_off e.sretPtr 8#64 0x18#64 16 24 40,
        split_uninit_off e.sretPtr 0x18#64 0x20#64 8 16 24]
    refine reaches_materialize_any (e.sretPtr + 0x20#64) 16
      (by sep_frame; exact Entails.rfl) fun resTail hresTail => ?_
    refine reaches_front4 ctx (regsOwn cur1s) (StackBelow (e.rb.sp - 0x1380#64) (recvStackNeed d - 0x1380))
      (OptPqRatchetInnerPBOwn m.Block ((e.rb.sp - 0x1380#64) + 0x790#64) .full none)
      (by sep_frame; exact Entails.rfl) ?_
    unfold OptPqRatchetInnerPBOwn; dsimp only
    refine reaches_unpack_exists_4th fun inTail => ?_
    simp only [sepConj_assoc]
    refine reaches_pull_pure_4 fun ⟨_, hinTail⟩ => ?_
    have ha798 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0x798#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [ha798]; unfold ptsToU64 vecNoneNicheWord nicheMinus3Word
    rw [← hab58]; try simp only [sepConj_assoc]
    sym_steps to 0x9f4
    try unfold ptsToU64
    rw [hab58]
    have hsret_err :
        (ptsTo (e.sretPtr + 8#64) .full (leBytes128 (word128OfBytesLE errBs 0)) ∗
         ptsTo (e.sretPtr + 0x18#64) .full (leBytes64 (word64OfBytesLE (errBs.drop 16) 0)) ∗ Herr) ⊢
        SpqrErrorOwn (e.sretPtr + 8#64) .full err := by
      have ha18 : e.sretPtr + 0x18#64 = (e.sretPtr + 8#64) + 16#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha18, ← hd16_eq, ← sepConj_assoc,
          ← ptsTo_split_16 (e.sretPtr + 8#64) .full errBs (by omega) (by omega)]
      exact herr_rec (e.sretPtr + 8#64) hsret8_bnd24
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hsret_err ?_
    have hpack_res := pack_recvResult_err_own m.Block e.sretPtr err resTail e.hsret_bnd hresTail
    rw [← hrecv_eq] at hpack_res; unfold vecNoneNicheWord at hpack_res
    change (ptsTo e.sretPtr .full (leBytes64 (-1#64)) ∗
        SpqrErrorOwn (e.sretPtr + 8#64) .full err ∗
        ptsTo (e.sretPtr + 0x20#64) .full resTail) ⊢
      RecvResultOwn m.Block e.sretPtr .full
        (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) at hpack_res
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hpack_res ?_
    refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x370#64) 16 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
    refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x380#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
    refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x790#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
    refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x798#64) 216 (by sep_frame; exact Entails.rfl) ?_ (hlen := hinTail)
    refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb50#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
    refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb58#64) 16 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
    refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb68#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
    refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb70#64) 56 (by sep_frame; exact Entails.rfl) ?_ (hlen := htail56)
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x370#64 0x380#64 16 8 0x18 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x798#64 8 216 0xe0 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x870#64 0xe0 0x2e0 0x3c0 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb58#64 0xb68#64 16 8 24 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb50#64 0xb58#64 8 24 32 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb70#64 0xba8#64 56 0x778 0x7b0 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb50#64 0xb70#64 32 0x7b0 0x7d0 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0xb50#64 0x3c0 0x7d0 0xb90 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x388#64 0x790#64 0x408 0xb90 0xf98 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x370#64 0x388#64 0x18 0xf98 0xfb0 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x318#64 0x370#64 0x58 0xfb0 0x1008 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x2c0#64 0x318#64 0x58 0x1008 0x1060 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x160#64 0x2c0#64 0x160 0x1060 (0x1320 - 0x160) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
      (Entails.of_eq (pack_recvFrameSavedOwn d e.rb)) ?_
    sym_bind_regs rbCur
    have hs_cur : SimdD8To15Eq e.rb rbCur :=
      ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq,
       hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
    have h9f4_call := h9f4 rbCur (some vn) (some (.v1 pb)) pa sa rfl hs_cur (by omega) (by omega)
    have hx20_eq : rbCur.x20 = cur.x20 := rfl; rw [hx20_eq] at h9f4_call
    refine Reaches.mono_pre ?_ h9f4_call
    dsimp only [RecvEnv.spF, OptPqRatchetInnerPBOwn, TopApiJoin.PreInnerSomeOwn]; sep_cancel
  | ok ch' =>
    rw [hcf] at hrecv_eq hphys_into hslots_into hpa_rem hsa_rem
    dsimp only [ChainResultOwn] at hrecv_eq hphys_into hslots_into hpa_rem hsa_rem ⊢
    refine reaches_front1 (ChainOwn m.Block ((e.rb.sp - 0x1380#64) + 0xb50#64) .full ch')
      (by sep_frame; exact Entails.rfl)
      (chainOwn_word0_front m.Block hb50_bnd fun w0 bs80 Hch hw0_ne hbs80 hrec_ch => ?_)
    refine reaches_front3 ctx (regsOwn cur1s) (StackBelow (e.rb.sp - 0x1380#64) (recvStackNeed d - 0x1380))
      (by sep_frame; exact Entails.rfl) ?_
    have hab58 : ((e.rb.sp - 0x1380#64) + 0xb50#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0xb58#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [hab58,
        ptsTo_80_chain_split (e.rb.sp - 0x1380#64) 0xb58#64 0xb68#64 0xb70#64 0xb80#64 0xb90#64 0xba0#64 hbs80,
        split_uninit_off (e.rb.sp - 0x1380#64) 0x370#64 0x380#64 16 8 0x18]
    unfold ptsToU64
    have hw0_add : w0 + 1#64 ≠ 0#64 := by unfold vecNoneNicheWord at hw0_ne; intro hz; apply hw0_ne; bv_omega
    have hw0_beq : (w0 + 1#64 == 0#64) = false := beq_false_of_ne hw0_add
    rw [← hab58]; try simp only [sepConj_assoc]
    sym_steps to 0x550
    try unfold ptsToU64
    rw [hab58]
    refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb50#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
    refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb58#64) 16 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
    refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb68#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb58#64 0xb68#64 16 8 24 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb50#64 0xb58#64 8 24 32 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
      (Entails.of_eq (pack_recvFrameSavedOwn d e.rb)) ?_
    sym_bind_regs rbCur
    have hs_cur : SimdD8To15Eq e.rb rbCur :=
      ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq,
       hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
    have h550 := recv_less_at_550 m d e h364 rbCur vn pb ch' w0 bs80 Hch pa sa
      rfl rfl rfl rfl hs_cur hbs80 hrec_ch hrecv_eq hpa_max
      hphys_into hslots_into hpa_rem hsa_rem
    have hx20_eq : rbCur.x20 = cur.x20 := rfl; rw [hx20_eq] at h550
    refine Reaches.mono_pre ?_ h550
    dsimp only [RecvEnv.spF]; sep_cancel

/-! ## 3. `Ordering::Less` Entry (`+0x43c .. +0x530`) -/

private theorem dir_of_lt2 {v : BitVec 32} (h : v.toNat < 2) :
    ∃ dir : Direction, v = dir.toI32 ∧ Direction.fromI32? v = some dir := by
  have hor : v.toNat = 0 ∨ v.toNat = 1 := by omega
  rcases hor with h0 | h1
  · have hv : v = 0#32 := BitVec.eq_of_toNat_eq h0; subst hv; exact ⟨.a2b, rfl, rfl⟩
  · have hv : v = 1#32 := BitVec.eq_of_toNat_eq h1; subst hv; exact ⟨.b2a, rfl, rfl⟩

private theorem dir_none_of_ge2 {v : BitVec 32} (h : 2 ≤ v.toNat) :
    Direction.fromI32? v = none := by
  unfold Direction.fromI32?
  have h0 : v ≠ 0#32 := fun heq => by subst heq; bv_omega
  have h1 : v ≠ 1#32 := fun heq => by subst heq; bv_omega
  simp [h0, h1]

set_option maxHeartbeats 400000 in
theorem recv_less_at_43c {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d) (hrel : RecvRelocFacts F m.Block)
    (h9f4 : ∀ cur preVn preInner pa sa, RecvAt9f4 e cur preVn preInner pa sa)
    (h3b0 : ∀ cur vn preChain preInner pa sa, RecvAt3b0 e cur vn preChain preInner pa sa)
    (h3c0 : ∀ cur preChain preInner pa sa, RecvAt3c0 e cur preChain preInner pa sa)
    (h364 : ∀ cur dropPre preVn preInner stChain pa sa,
      RecvAt364 e cur dropPre preVn preInner stChain pa sa)
    (cur : MachineRegs) (mp : MsgPreamble)
    (pre : PqRatchetStatePB V1State) (vn : VersionNegotiationPB) (pb : V1State)
    (pa sa : Nat)
    (hsp : cur.sp = e.spF) (hx29 : cur.x29 = e.fp)
    (hx19 : cur.x19 = e.sretPtr) (hx25 : cur.x25.truncate 32 = 0#32)
    (hx26 : cur.x26 = nicheMinus3Word ↔
      (some (PqRatchetState.Inner.v1 pb) : Option PqRatchetState.Inner) = none)
    (hsimd : SimdD8To15Eq e.rb cur)
    (hmp : msgPreamble e.msgBs = .ok mp)
    (hdec : decodeState (spqrDeps F K) e.stateBs = .ok pre)
    (hvn : pre.versionNegotiation = some vn)
    (hinner : pre.inner = some pb)
    (hmin : ¬ (mp.version < vn.minVersion.truncate 8))
    (hv0 : mp.version = 0#8)
    (hpa_max : pa ≤ MAX_MALLOC_REQ)
    (hpa_dec : e.physAvail - d.decodePhys e.stateBs ≤ pa)
    (hsa_dec : e.slotsAvail - d.decodeSlots e.stateBs ≤ sa) :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x43c#64)
      (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        OptVnWordOwn m.Block e.spF cur.x20 (some vn) ∗
        OptChainPBOwn m.Block (e.spF + 0x30#64) .full pre.chain ∗
        OptPqRatchetInnerPBOwn m.Block (e.spF + 0x80#64) .full (some (.v1 pb)) ∗
        ptsToUninit (e.spF + 0x160#64) (0x1320 - 0x160) ∗
        ptsToUninit e.sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
        m.Heap pa sa ∗ e.extraPre)
      e.exitPost := by
  have hcode := e.hcode
  have hsret_nz := e.hsret_nz; have hsret_al := e.hsret_al; have hsret_bnd := e.hsret_bnd; have hven_518 := e.hpl.ven_0x518; have hven_52c := e.hpl.ven_0x52c
  have hsret_al := e.hsret_al; have hsret_bnd := e.hsret_bnd
  have hlog_al := e.hpl.max_log_align
  have hlog_bnd : (pl.symAddr extMaxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by
    have := e.hpl.max_log_bound; omega
  have hrecv_eq := recv_eq_less F K hmp hdec hvn hinner hmin hv0
  have hphys_eq := recvPhysNeed_eq_less d hmp hdec hvn hinner hmin hv0
  have hslots_eq := recvSlotsNeed_eq_less d hmp hdec hvn hinner hmin hv0
  have hphys_tot := e.hphys; have hslots_tot := e.hslots
  refine reaches_spF_props e fun h16 hal hbnd => ?_
  obtain ⟨hsp0_nz, hsp0_al, hsp0_bnd⟩ := spF_self_ok 0x30 h16 hal hbnd
  obtain ⟨h30_nz, h30_al, h30_bnd⟩ := spF_off_ok 0x30 0x50 h16 hal hbnd
  obtain ⟨h790_nz, h790_al, h790_bnd_e0⟩ := spF_off_ok 0x790 0xe0 h16 hal hbnd
  obtain ⟨hb50_nz, hb50_al, hb50_bnd⟩ := spF_off_ok 0xb50 0x58 h16 hal hbnd
  let x20Orig := cur.x20
  let cur1 : MachineRegs := { cur with sp := e.spF, x29 := e.fp, x19 := e.sretPtr }
  have hcur_rw : cur = cur1 := by
    dsimp only [cur1]; cases cur; dsimp only at hsp hx29 hx19; subst hsp hx29 hx19; rfl
  conv in regsOwn _ => rw [hcur_rw]
  rw [recvScratch160_eq e.spF,
      split_uninit_off e.spF 0x370#64 0x371#64 1 23 0x18,
      split_uninit_off e.spF 0x12f0#64 0x12f4#64 4 44 0x30]
  have hfp30 := spF_fp_sub30 e
  rw [← hfp30]
  have hlog' : ctx ⊢ ptsTo (pl.symAddr extMaxLogLevelFilterSym) .discarded (leBytes64 0#64) := e.hlog
  refine reaches_with_pers_3rd hlog' ?_
  have hx25_beq : (BitVec.truncate 32 cur.x25 == 0#32) = true := by rw [hx25]; rfl
  dsimp only [cur1]
  simp only [sepConj_assoc]
  sym_steps to 0x4ec
  refine reaches_drop_3rd ?_
  rw [hfp30]
  sep_rw [bring_to_front (ptsTo (e.spF + 0x370#64) .full [BitVec.truncate 8 cur.x25])]
  refine reaches_forget_front ?_
  have m370_1 := (split_uninit_off e.spF 0x370#64 0x371#64 1 23 0x18).symm
  sep_rw [Entails.of_eq m370_1]
  sep_rw [bring_to_front (OptVnWordOwn m.Block e.spF x20Orig (some vn))]
  unfold OptVnWordOwn; dsimp only
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro cap
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro bufPtr
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro pad
  simp only [sepConj_assoc]
  refine Reaches.pure_left fun ⟨hsp0_bnd48, hpad, hvnw, hlen, hcap, hnz, hbuf⟩ => ?_
  by_cases hdir2 : 2 ≤ vn.direction.toNat
  · have hdir_none := dir_none_of_ge2 hdir2
    rw [hdir_none] at hrecv_eq hphys_eq hslots_eq; dsimp only at hrecv_eq hphys_eq hslots_eq
    have hdir_ge2 : ¬ (vn.direction < BitVec.truncate 32 2#64) := by
      change ¬ (vn.direction < 2#32); rw [BitVec.lt_def]; change ¬ (vn.direction.toNat < 2); omega
    have hdir_dec : decide (vn.direction < BitVec.truncate 32 2#64) = false := decide_eq_false hdir_ge2
    rw [split_uninit_zero e.sretPtr 8#64 8 40 0x30,
        split_uninit_off e.sretPtr 8#64 9#64 1 39 40,
        split_uninit_off e.sretPtr 9#64 0x20#64 23 16 39]
    sep_rw [bring_to_front (ptsToUninit (e.sretPtr + 9#64) 23)]
    refine reaches_materialize_front (e.sretPtr + 9#64) 23 fun errTail herrTail => ?_
    sep_rw [bring_to_front (ptsToUninit (e.sretPtr + 0x20#64) 16)]
    refine reaches_materialize_front (e.sretPtr + 0x20#64) 16 fun resTail hresTail => ?_
    sep_rw [bring_to_front (ptsTo (e.spF + 0x12f0#64) .full (leBytes32 (BitVec.truncate 32 cur.x25)))]
    refine reaches_forget_front ?_
    have m12f0 := (split_uninit_off e.spF 0x12f0#64 0x12f4#64 4 44 0x30).symm
    have m160_all := (recvScratch160_eq e.spF).symm
    sep_rw [Entails.of_eq m12f0]; sep_rw [Entails.of_eq m160_all]
    have hpack_vn :
        (ptsToU64 e.spF .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (e.spF + 8#64) .full bufPtr ∗
         ptsToU64 (e.spF + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
         (if cap = 0 then emp else ptsTo bufPtr .full vn.authKey ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
           m.Block bufPtr cap) ∗
         OptChainParamsPBOwn (e.spF + 0x18#64) .full vn.chainParams ∗
         ptsTo (e.spF + 0x24#64) .full (leBytes32 vn.direction) ∗
         ptsToU32 (e.spF + 0x28#64) .full vn.minVersion ∗ ptsTo (e.spF + 0x2c#64) .full pad) ⊢
        OptVnWordOwn m.Block e.spF x20Orig (some vn) := by
      unfold OptVnWordOwn ptsToU32; dsimp only
      refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      refine Entails.trans ?_ (sepExists_intro _ pad)
      exact pure_sepConj_intro_left ⟨hsp0_bnd48, hpad, hvnw, hlen, hcap, hnz, hbuf⟩ Entails.rfl
    unfold ptsToU32
    dsimp only [x20Orig] at hpack_vn
    by_cases hx20_z : cur.x20 = 0#64
    · rw [hx20_z]; sym_steps to 0x3c0
      have hpack_err := pack_recvResult_err_tag m.Block e.sretPtr .stateDecode errTail resTail
        e.hsret_bnd herrTail hresTail trivial
      rw [← hrecv_eq] at hpack_err
      unfold ptsToU64 ptsToU8 vecNoneNicheWord spqrErrorTag at hpack_err; sep_rw [hpack_err]
      have hpack_vn0 := hx20_z ▸ hpack_vn
      unfold ptsToU32 at hpack_vn0; sep_rw [hpack_vn0]
      refine Reaches.bupd_left
        (Entails.trans (sepConj_mono_left _ (optVnWordOwn_drop_lt1 m.Block e.spF 0#64 (some vn) rfl))
          (bupd_frame_r _ _)) ?_
      sym_bind_regs rbCur
      have hs_cur : SimdD8To15Eq e.rb rbCur :=
        ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq, hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
      exact Reaches.mono_pre (by sep_perm)
        (h3c0 rbCur pre.chain (some (.v1 pb)) pa sa rfl hs_cur hx26 (by omega) (by omega))
    · have hx20_bne : (cur.x20 != 0#64) = true := bne_iff_ne.mpr hx20_z
      sym_steps to 0x3b0
      have hpack_err := pack_recvResult_err_tag m.Block e.sretPtr .stateDecode errTail resTail
        e.hsret_bnd herrTail hresTail trivial
      rw [← hrecv_eq] at hpack_err
      unfold ptsToU64 ptsToU8 vecNoneNicheWord spqrErrorTag at hpack_err; sep_rw [hpack_err]
      unfold ptsToU32 at hpack_vn; sep_rw [hpack_vn]
      sym_bind_regs rbCur
      have hs_cur : SimdD8To15Eq e.rb rbCur :=
        ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq, hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
      exact Reaches.mono_pre (by sep_perm)
        (h3b0 rbCur vn pre.chain (some (.v1 pb)) pa sa rfl hs_cur hx20_z hx26 (by omega) (by omega))
  · obtain ⟨dir, hvndir, hdir_some⟩ := dir_of_lt2 (Nat.lt_of_not_ge hdir2)
    rw [hdir_some] at hrecv_eq hphys_eq hslots_eq; dsimp only at hrecv_eq
    change _ = d.decodePhys e.stateBs + (_ + _ + _) at hphys_eq
    change _ = d.decodeSlots e.stateBs + (_ + _ + _) at hslots_eq
    have hdir_lt2 : vn.direction < BitVec.truncate 32 2#64 := by
      change vn.direction < 2#32; rw [BitVec.lt_def]; change vn.direction.toNat < 2; omega
    have hdir_dec : decide (vn.direction < BitVec.truncate 32 2#64) = true := decide_eq_true hdir_lt2
    have hak_lt62 : vn.authKey.length < 2 ^ 62 :=
      decodeState_vn_authKey_lt62 e.hstate_lt32 hdec hvn
    let Hheap : SepProp :=
      if cap = 0 then emp
      else ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
        m.Block bufPtr cap
    have hheap_split :
        (if cap = 0 then emp else ptsTo bufPtr .full vn.authKey ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
          m.Block bufPtr cap) =
        (ptsTo bufPtr .full vn.authKey ∗ Hheap) := by
      dsimp only [Hheap]; by_cases hc0 : cap = 0
      · have hak_nil : vn.authKey = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp [hc0, hak_nil, ptsTo_nil]
      · simp [hc0]
    have hldp8 : (ptsToU64 (e.spF + 8#64) .full bufPtr ∗
        ptsToU64 (e.spF + 16#64) .full (BitVec.ofNat 64 vn.authKey.length)) =
      ptsTo (e.spF + 8#64) .full (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 vn.authKey.length)) := by
      have ha : (e.spF + 8#64) + 8#64 = e.spF + 16#64 := by rw [BitVec.add_assoc]; rfl
      rw [← ha, ptsToU64_pair_eq]
    obtain ⟨_s0, _s1, _s2, _s3, _s4, hsn_ii, _s6, _s7, hsn_cf, _s9, _s10, _s11, _s12, _s13⟩ := sn_bounds_neg d
    rw [hheap_split, split_uninit_off e.spF 0x790#64 0x870#64 0xe0 0x80 0x160, recvFrameSavedOwn_eq]
    sym_bind_regs r4ec
    refine reaches_front3 emp (regsOwn r4ec) (StackBelow (e.rb.sp - 0x1380#64) (recvStackNeed d - 0x1380))
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq hldp8) ?_
    rw [emp_sepConj]
    have hfp30_b : e.fp - 0x30#64 = (e.rb.sp - 0x1380#64) + 0x12f0#64 := spF_fp_sub30 e
    unfold ptsToU32
    dsimp only [r4ec, RecvEnv.spF] at hal hsp0_nz hsp0_al hsp0_bnd h30_nz h30_al h30_bnd h790_nz h790_al h790_bnd_e0 hb50_nz hb50_al hb50_bnd hldp8 ⊢
    rw [← hfp30_b]; try simp only [sepConj_assoc]
    sym_steps
    rw [hfp30_b]
    have hw1_v0 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 cur.x25)) = Version.v0.toI32 := by
      rw [hx25]; rfl
    have hw2_dir : BitVec.truncate 32 (BitVec.zeroExtend 64 vn.direction) = dir.toI32 := by
      rw [hvndir]; cases dir <;> rfl
    have hak_bnd : bufPtr.toNat + vn.authKey.length ≤ 2 ^ 64 := by omega
    have hphys_ii : d.initInnerPhys .v0 dir vn.authKey ≤ pa := by omega
    have hslots_ii : d.initInnerSlots .v0 dir vn.authKey ≤ sa := by omega
    have hii_call := d.init_inner_ok (e.spF + 0x790#64) bufPtr .full .v0 dir vn.authKey pa sa
      (Or.inr hpa_max)
    dsimp only [RecvEnv.spF] at hii_call
    sym_call hii_call
    have hs1 := simd_stepN (by assumption) hsimd
    refine reaches_unpack_budget_4th fun pa1Raw sa1Raw ⟨hpa1, hsa1⟩ => ?_
    let pa1 := pa - d.initInnerPhys .v0 dir vn.authKey
    let sa1 := sa - d.initInnerSlots .v0 dir vn.authKey
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
      (m.Heap_mono hpa1 hsa1) ?_
    try simp only [sepConj_assoc]
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq hldp8.symm) ?_
    have hpack_vn_ii :
        (ptsToU64 (e.rb.sp - 0x1380#64) .full (BitVec.ofNat 64 cap) ∗
         ptsToU64 ((e.rb.sp - 0x1380#64) + 8#64) .full bufPtr ∗
         ptsToU64 ((e.rb.sp - 0x1380#64) + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
         ptsTo bufPtr .full vn.authKey ∗ Hheap ∗
         OptChainParamsPBOwn ((e.rb.sp - 0x1380#64) + 0x18#64) .full vn.chainParams ∗
         ptsTo ((e.rb.sp - 0x1380#64) + 0x24#64) .full (leBytes32 vn.direction) ∗
         ptsTo ((e.rb.sp - 0x1380#64) + 0x28#64) .full (leBytes32 vn.minVersion) ∗
         ptsTo ((e.rb.sp - 0x1380#64) + 0x2c#64) .full pad) ⊢
        OptVnWordOwn m.Block (e.rb.sp - 0x1380#64) x20Orig (some vn) := by
      have hhs := hheap_split.symm; dsimp only [RecvEnv.spF] at hhs hsp0_bnd48
      unfold OptVnWordOwn ptsToU32; dsimp only
      refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      refine Entails.trans ?_ (sepExists_intro _ pad)
      refine pure_sepConj_intro_left ⟨hsp0_bnd48, hpad, hvnw, hlen, hcap, hnz, hbuf⟩ ?_
      rw [← hhs]; sep_perm
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hpack_vn_ii ?_
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
      (optVnSome_split_half m.Block (e.rb.sp - 0x1380#64) x20Orig vn hsp0_nz hsp0_al) ?_
    try simp only [sepConj_assoc]
    sym_steps
    have hphys_cf : d.chainFromPhys pre.chain (some vn) ≤ pa1 := by omega
    have hslots_cf : d.chainFromSlots pre.chain (some vn) ≤ sa1 := by omega
    have hcf_call := d.chain_from_ok (e.spF + 0xb50#64) (e.spF + 0x30#64) e.spF
      (.own halfQp) pre.chain (some vn) pa1 sa1
    dsimp only [RecvEnv.spF] at hcf_call
    sym_call hcf_call
    have hs2 := simd_stepN (by assumption) hs1
    refine reaches_clamp_budget3_4th m ?_
    try unfold ptsToU32
    try simp only [sepConj_assoc]
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
      (optVnSome_rejoin_half m.Block (e.rb.sp - 0x1380#64) x20Orig vn) ?_
    refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x12f0#64) 4 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x12f0#64 0x12f4#64 4 44 0x30 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xba8#64 0x12f0#64 0x748 0x30 0x778 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x870#64 0x8f0#64 0x80 0x260 0x2e0 (by sep_frame; exact Entails.rfl) ?_
    dsimp only [initInnerPbVal, initInner]
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq (pack_recvFrameSavedOwn d e.rb)) ?_
    sym_bind_regs rb530
    have hs530 : SimdD8To15Eq e.rb rb530 :=
      ⟨hs2.d8_eq, hs2.d9_eq, hs2.d10_eq, hs2.d11_eq, hs2.d12_eq, hs2.d13_eq, hs2.d14_eq, hs2.d15_eq⟩
    have hpa1_max : pa1 - d.chainFromPhys pre.chain (some vn) ≤ MAX_MALLOC_REQ := by omega
    have h530 := recv_less_at_530 m d e hrel h9f4 h364 rb530 pre.chain vn pb
      (pa1 - d.chainFromPhys pre.chain (some vn)) (sa1 - d.chainFromSlots pre.chain (some vn))
      rfl rfl rfl hs530 hrecv_eq hpa1_max
      (by generalize chainFrom (spqrHkdfWith F) pre.chain (some vn) = cfRes at *; cases cfRes <;> omega)
      (by generalize chainFrom (spqrHkdfWith F) pre.chain (some vn) = cfRes at *; cases cfRes <;> omega)
      (by generalize chainFrom (spqrHkdfWith F) pre.chain (some vn) = cfRes at *; cases cfRes <;> omega)
      (by generalize chainFrom (spqrHkdfWith F) pre.chain (some vn) = cfRes at *; cases cfRes <;> omega)
    have hx20_eq : rb530.x20 = x20Orig := rfl; rw [hx20_eq] at h530
    refine Reaches.mono_pre ?_ h530
    dsimp only [RecvEnv.spF]; sep_cancel

end LibsignalBinary.Proofs.Spqr.TopApiNegotiateLess
