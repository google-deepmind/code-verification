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

/-!
# SPQR v1.6.0 `spqr::recv` `Ordering::Greater` `recv_key` & `Chain::new` (`TopApiNegotiateGreaterMid`)

Verifies the post-`chainFrom` `Chain::recv_key` join (`+0x25c .. +0x2e4`) and the `pre.chain = none`
`chainFromVersionNegotiation` / `Chain::new` path (`+0x844 .. +0x864`, `+0x958`, `+0xb70 .. +0xb8c`)
of **Export 32** (`spqr::recv`) in
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiNegotiateGreaterMid

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  emp_sepConj ptsTo_nil ptsTo_append sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Direction ChainParamsPB Chain
  VersionNegotiationPB PqRatchetState V1State
  MsgPreamble SpqrApiError SpqrApiResult
  spqrDeps spqrHkdfWith
  chainFrom chainFromVersionNegotiation recv
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeState)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn OptChainParamsPBOwn ChainOwn
  spqrErrorTag SpqrErrorOwn ChainResultOwn ByteVecResultOwn reaches_pull_pure_4
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptPqRatchetInnerPBOwn)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound ptsTo_split_16 bytes_eq_leBytes64)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec_frameX16 dropGlueSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrRecvAtom RecvResultOwn reaches_materialize_4th)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SimdD8To15Eq ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Spqr.InitApiInner (split_uninit_zero split_uninit_off simd_stepN)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (
  RecvFrameSavedOwn chainNewSpec_frameX16 chainNewSpec_frameX30
  ChainRecvKeyPostOwn chainRecvKeySpec_frameX16 chainRecvKeySpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (SpqrTopApiDeps recvStackNeed recvPhysNeed recvSlotsNeed)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (RecvEnv RecvRelocFacts OptVnWordOwn PreInnerSomeOwn RecvAt418 RecvAt9f4)
open LibsignalBinary.Proofs.Spqr.TopApiNegotiateBase (
  spF_fp_sub30 recvScratch160_eq bring_to_front reaches_forget_front reaches_materialize_front
  reaches_reloc_front reaches_spF_props spF_off_ok reaches_unpack_exists_4th
  reaches_clamp_budget_4th reaches_clamp_budget2_4th reaches_clamp_drop_4th
  chainOwn_word0_front ptsTo_80_chain_split pack_spqrError_tag pack_recvResult_err_own
)
open LibsignalBinary.Proofs.Spqr.TopApiNegotiateGreaterTail (
  recv_greater_at_95c leBytes128_append64 leBytes64_word64_leBytes64 ptsTo_pair128
  recv_greater_at_890 recvFrameSavedOwn_eq sn_bounds_neg pack_recvFrameSavedOwn
  reaches_reloc_any reaches_entails_4th reaches_forget_4th reaches_merge_uninit_4th
  spqrByteVec_words_4th
)

attribute [local irreducible]
  recvPhysNeed recvSlotsNeed recvStackNeed RecvFrameSavedOwn RecvResultOwn recv encodeState
  ChainOwn OptPqRatchetInnerPBOwn Chain.intoPb

attribute [local simp]
  chainNewSpec_frameX16 chainNewSpec_frameX30
  chainRecvKeySpec_frameX16 chainRecvKeySpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30

/-! ## 1. Post-`chainFrom` Success Join at `+0x25c` (`Chain::recv_key`) -/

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
    (hperm : S ⊢ A ∗ R) (hk : Reaches onExit pc (A ∗ R) post) : Reaches onExit pc S post :=
  Reaches.mono_pre hperm hk
private theorem reaches_front3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {S R : SepProp} (A B C : SepProp) {post : BitVec 64 → SepProp}
    (hperm : S ⊢ A ∗ B ∗ C ∗ R) (hk : Reaches onExit pc (A ∗ B ∗ C ∗ R) post) : Reaches onExit pc S post :=
  Reaches.mono_pre hperm hk

set_option maxHeartbeats 400000 in
theorem recv_greater_at_25c {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d) (hrel : RecvRelocFacts F m.Block)
    (h418 : ∀ cur pa sa, RecvAt418 e cur pa sa)
    (h9f4 : ∀ cur preVn preInner pa sa, RecvAt9f4 e cur preVn preInner pa sa)
    (cur : MachineRegs) (mp : MsgPreamble) (vn : VersionNegotiationPB) (pb : V1State)
    (ch0 : Chain) (w0 : BitVec 64) (bs80 : List (BitVec 8)) (Hch0 : SepProp) (pa sa : Nat)
    (hsp : cur.sp = e.spF) (hx29 : cur.x29 = e.fp) (hx19 : cur.x19 = e.sretPtr) (hx8 : cur.x8 = w0)
    (hx21 : cur.x21.truncate 32 = mp.index) (hx22 : cur.x22 = e.spF + 0xb50#64)
    (hx27 : cur.x27 = e.spF + 0x790#64) (hx28 : cur.x28 = e.spF + 0x2c0#64)
    (hsimd : SimdD8To15Eq e.rb cur) (hbs80 : bs80.length = 80)
    (hrec_ch0 : ∀ dst : BitVec 64, dst.toNat + 0x58 ≤ 2 ^ 64 →
      (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bs80 ∗ Hch0) ⊢ ChainOwn m.Block dst .full ch0)
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs =
      (do
        let (chain1, rawKey) ← SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) 0#64 mp.index)
        let stOut : PqRatchetState :=
          { chain := some chain1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }
        .ok { key := some rawKey, state := encodeState stOut }))
    (hpa_max : pa ≤ MAX_MALLOC_REQ)
    (hphys_need : (d.chainRecvKeyPhys ch0 0#64 mp.index +
      match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
      | .error _ => 0
      | .ok (ch1, _) => d.chainIntoPbPhys ch1 +
          d.encPhys { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }) ≤ pa)
    (hslots_need : (d.chainRecvKeySlots ch0 0#64 mp.index +
      match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
      | .error _ => 0
      | .ok (ch1, _) => d.chainIntoPbSlots ch1 +
          d.encSlots { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }) ≤ sa)
    (hpa_rem : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤
      pa - (d.chainRecvKeyPhys ch0 0#64 mp.index +
        match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
        | .error _ => 0
        | .ok (ch1, _) => d.chainIntoPbPhys ch1 +
            d.encPhys { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }))
    (hsa_rem : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤
      sa - (d.chainRecvKeySlots ch0 0#64 mp.index +
        match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
        | .error _ => 0
        | .ok (ch1, _) => d.chainIntoPbSlots ch1 +
            d.encSlots { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) })) :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x25c#64)
      (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        ptsTo (e.spF + 0xb58#64) .full bs80 ∗ Hch0 ∗
        OptVnWordOwn m.Block e.spF cur.x20 (some vn) ∗
        ptsToUninit (e.spF + 0x30#64) 0x50 ∗
        OptPqRatchetInnerPBOwn m.Block (e.spF + 0x80#64) .full (some (.v1 pb)) ∗
        ptsToUninit (e.spF + 0x160#64) 0x160 ∗ ptsToUninit (e.spF + 0x2c0#64) 0x58 ∗
        ptsToUninit (e.spF + 0x318#64) 0x58 ∗ ptsToUninit (e.spF + 0x370#64) 0x18 ∗
        ptsToUninit (e.spF + 0x388#64) 0x408 ∗ ptsToUninit (e.spF + 0x790#64) 0x160 ∗
        ptsToUninit (e.spF + 0x8f0#64) 0x260 ∗ ptsToUninit (e.spF + 0xb50#64) 8 ∗
        ptsToUninit (e.spF + 0xba8#64) 0x748 ∗ ptsToUninit (e.spF + 0x12f0#64) 0x30 ∗
        ptsToUninit e.sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
        m.Heap pa sa ∗ e.extraPre)
      e.exitPost := by
  have hcode := e.hcode; have hven_2a4 := e.hpl.ven_0x2a4; have hven_2e0 := e.hpl.ven_0x2e0
  have hsret_al := e.hsret_al; have hsret_bnd := e.hsret_bnd
  obtain ⟨_s0, _s1, _s2, _s3, _s4, _s5, _s6, _s7, _s8, _s9, hsn_rk, hsn_dropCh, _s12, _s13⟩ :=
    sn_bounds_neg d
  refine reaches_spF_props e fun h16 hal hbnd => ?_
  obtain ⟨h2c0_nz, h2c0_al, h2c0_bnd⟩ := spF_off_ok 0x2c0 0x58 h16 hal hbnd
  obtain ⟨h790_nz, h790_al, h790_bnd20⟩ := spF_off_ok 0x790 0x20 h16 hal hbnd
  have h798_bnd := (spF_off_ok 0x798 24 h16 hal hbnd).2.2
  have hsret8_bnd : (e.sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 8) (n2 := 24) (by omega)
  rw [ptsTo_80_chain_split e.spF 0xb58#64 0xb68#64 0xb70#64 0xb80#64 0xb90#64 0xba0#64 hbs80,
      split_uninit_off e.spF 0x2c0#64 0x2c8#64 8 80 0x58,
      split_uninit_off e.spF 0x2c8#64 0x2d8#64 16 64 80,
      split_uninit_off e.spF 0x2d8#64 0x2e0#64 8 56 64,
      split_uninit_off e.spF 0x2e0#64 0x300#64 32 24 56,
      split_uninit_off e.spF 0x300#64 0x310#64 16 8 24,
      split_uninit_off e.spF 0x12f0#64 0x1300#64 16 32 0x30,
      split_uninit_off e.spF 0x790#64 0x7b0#64 0x20 0x140 0x160,
      recvFrameSavedOwn_eq]
  have hcur_rw : cur = { cur with sp := e.spF, x29 := e.fp, x19 := e.sretPtr, x8 := w0,
                                   x22 := e.spF + 0xb50#64, x27 := e.spF + 0x790#64,
                                   x28 := e.spF + 0x2c0#64 } := by
    cases cur; dsimp only at hsp hx29 hx19 hx8 hx22 hx27 hx28
    subst hsp hx29 hx19 hx8 hx22 hx27 hx28; rfl
  conv in regsOwn _ => rw [hcur_rw]
  have ha_x22_8 : (e.spF + 0xb50#64) + 8#64 = e.spF + 0xb58#64 := by rw [BitVec.add_assoc]; rfl
  have ha_x28_8 : (e.spF + 0x2c0#64) + 8#64 = e.spF + 0x2c8#64 := by rw [BitVec.add_assoc]; rfl
  have hfp30 := spF_fp_sub30 e
  rw [← ha_x22_8, ← ha_x28_8, ← hfp30]
  dsimp only [RecvEnv.spF] at hal ha_x22_8 ha_x28_8 hfp30 h2c0_bnd h2c0_nz h2c0_al h790_nz h790_al h790_bnd20 h798_bnd ⊢
  simp only [sepConj_assoc]
  sym_steps
  try unfold ptsToU64
  rw [ha_x22_8, ha_x28_8, hfp30,
      ← ptsTo_pair128 (e.rb.sp - 0x1380#64) 0x2e0#64 0x2f0#64]
  try simp only [sepConj_assoc]
  have hbs_src :=
    (ptsTo_80_chain_split (e.rb.sp - 0x1380#64) 0xb58#64 0xb68#64 0xb70#64 0xb80#64 0xb90#64 0xba0#64 hbs80).symm
  have hbs_dst :
      (ptsTo ((e.rb.sp - 0x1380#64) + 0x2c0#64) .full (leBytes64 w0) ∗
       ptsTo ((e.rb.sp - 0x1380#64) + 0x2c8#64) .full (leBytes128 (word128OfBytesLE bs80 0)) ∗
       ptsTo ((e.rb.sp - 0x1380#64) + 0x2d8#64) .full (leBytes64 (word64OfBytesLE bs80 16)) ∗
       ptsTo ((e.rb.sp - 0x1380#64) + 0x2e0#64) .full (leBytes128 (word128OfBytesLE (bs80.drop 24) 0)) ∗
       ptsTo ((e.rb.sp - 0x1380#64) + 0x2f0#64) .full (leBytes128 (word128OfBytesLE (bs80.drop 24) 16)) ∗
       ptsTo ((e.rb.sp - 0x1380#64) + 0x300#64) .full (leBytes128 (word128OfBytesLE (bs80.drop 24) 32)) ∗
       ptsTo ((e.rb.sp - 0x1380#64) + 0x310#64) .full (leBytes64 (word64OfBytesLE (bs80.drop 24) 48)) ∗ Hch0) ⊢
      ChainOwn m.Block ((e.rb.sp - 0x1380#64) + 0x2c0#64) .full ch0 := by
    have h80 := (ptsTo_80_chain_split (e.rb.sp - 0x1380#64) 0x2c8#64 0x2d8#64 0x2e0#64 0x2f0#64 0x300#64 0x310#64 hbs80).symm
    have ha : (e.rb.sp - 0x1380#64) + 0x2c8#64 = ((e.rb.sp - 0x1380#64) + 0x2c0#64) + 8#64 := by
      rw [BitVec.add_assoc]; rfl
    sep_rw [Entails.of_eq h80]; rw [ha]; exact Entails.trans (by sep_perm) (hrec_ch0 _ h2c0_bnd)
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq hbs_src) ?_
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hbs_dst ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb58#64) 80 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x12f0#64) 16 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb50#64 0xb58#64 8 80 0x58
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x12f0#64 0x1300#64 16 32 0x30
    (by sep_frame; exact Entails.rfl) ?_
  have hno_rk_panic :
      !(SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) 0#64 mp.index)).isPanic := by
    have hnp := e.hno_panic; rw [hrecv_eq] at hnp
    cases hrk : ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
    | ok _ => rfl
    | error ce =>
      cases ce with
      | err _ => rfl
      | panic p => rw [hrk] at hnp; simp [SpqrApiResult.ofChainResult, SpqrApiError.ofChainError,
                                           Bind.bind, Except.bind,
                                           SpqrApiResult.isPanic, SpqrApiError.isPanic] at hnp
  have hw3_idx : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 cur.x21)) = mp.index := by
    rw [hx21]; apply BitVec.eq_of_toNat_eq; simp
  have hrk_call := d.chain_recv_key_ok (e.spF + 0x790#64) (e.spF + 0x2c0#64) ch0 0#64 mp.index pa sa
  dsimp only [RecvEnv.spF] at hrk_call
  have hphys_rk : d.chainRecvKeyPhys ch0 0#64 mp.index ≤ pa := by omega
  have hslots_rk : d.chainRecvKeySlots ch0 0#64 mp.index ≤ sa := by omega
  sym_call hrk_call
  have hs1 := simd_stepN (by assumption) hsimd
  refine reaches_clamp_budget_4th m ?_
  cases hrk : ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
  | error ce =>
    cases ce with
    | panic p =>
      rw [hrk] at hno_rk_panic
      simp [SpqrApiResult.ofChainResult, SpqrApiError.ofChainError,
            SpqrApiResult.isPanic, SpqrApiError.isPanic] at hno_rk_panic
    | err err =>
      rw [hrk] at hrecv_eq hphys_need hslots_need hpa_rem hsa_rem
      dsimp only at hphys_need hslots_need hpa_rem hsa_rem
      dsimp only [SpqrApiResult.ofChainResult, SpqrApiError.ofChainError,
        ChainRecvKeyPostOwn] at hrecv_eq ⊢
      refine reaches_unpack_exists_4th fun chErr => ?_
      unfold ByteVecResultOwn; dsimp only; simp only [sepConj_assoc]
      refine reaches_pull_pure_4 fun _ => ?_
      have ha798 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0x798#64 := by
        rw [BitVec.add_assoc]; rfl
      rw [ha798]
      refine reaches_reloc_any (by sep_frame; exact Entails.rfl) (hrel.reloc_err err) h798_bnd
        fun errBs Herr herr_len herr_rec => ?_
      rw [ptsTo_split_16 ((e.rb.sp - 0x1380#64) + 0x798#64) .full errBs (by omega) (by omega)]
      have ha7a8 : ((e.rb.sp - 0x1380#64) + 0x798#64) + 16#64 = (e.rb.sp - 0x1380#64) + 0x7a8#64 := by
        rw [BitVec.add_assoc]; rfl
      have hd16_eq := bytes_eq_leBytes64 (bs := errBs.drop 16) (by simp [herr_len])
      rw [ha7a8, hd16_eq,
          split_uninit_off (e.rb.sp - 0x1380#64) 0xb50#64 0xb60#64 16 0x48 0x58,
          split_uninit_off (e.rb.sp - 0x1380#64) 0xb60#64 0xb68#64 8 0x40 0x48,
          split_uninit_zero e.sretPtr 8#64 8 40 0x30,
          split_uninit_off e.sretPtr 8#64 0x18#64 16 24 40,
          split_uninit_off e.sretPtr 0x18#64 0x20#64 8 16 24]
      refine reaches_materialize_any (e.sretPtr + 0x20#64) 16
        (by sep_frame; exact Entails.rfl) fun resTail hresTail => ?_
      unfold ptsToU64; rw [← ha798]; simp only [sepConj_assoc]
      sym_steps
      try unfold ptsToU64
      rw [ha798]; try simp only [sepConj_assoc]
      have hdrop_ch := d.drop_chain_ok (e.spF + 0x2c0#64) chErr
        (pa - d.chainRecvKeyPhys ch0 0#64 mp.index)
        (sa - d.chainRecvKeySlots ch0 0#64 mp.index)
      dsimp only [RecvEnv.spF] at hdrop_ch
      sym_call hdrop_ch
      have hs2 := simd_stepN (by assumption) hs1
      refine reaches_clamp_drop_4th m ?_
      sym_steps to 0x9f4
      try unfold ptsToU64
      try simp only [sepConj_assoc]
      have hsret_err :
          (ptsTo (e.sretPtr + 8#64) .full (leBytes128 (word128OfBytesLE errBs 0)) ∗
            ptsTo (e.sretPtr + 0x18#64) .full (leBytes64 (word64OfBytesLE (errBs.drop 16) 0)) ∗ Herr) ⊢
          SpqrErrorOwn (e.sretPtr + 8#64) .full err := by
        have ha18 : e.sretPtr + 0x18#64 = (e.sretPtr + 8#64) + 16#64 := by rw [BitVec.add_assoc]; rfl
        rw [ha18, ← hd16_eq, ← sepConj_assoc,
            ← ptsTo_split_16 (e.sretPtr + 8#64) .full errBs (by omega) (by omega)]
        exact herr_rec (e.sretPtr + 8#64) hsret8_bnd
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hsret_err ?_
      have hpack_res := pack_recvResult_err_own m.Block e.sretPtr err resTail e.hsret_bnd hresTail
      dsimp only [Bind.bind, Except.bind] at hrecv_eq
      rw [← hrecv_eq] at hpack_res; unfold vecNoneNicheWord at hpack_res
      change (ptsTo e.sretPtr .full (leBytes64 (-1#64)) ∗
          SpqrErrorOwn (e.sretPtr + 8#64) .full err ∗
          ptsTo (e.sretPtr + 0x20#64) .full resTail) ⊢
        RecvResultOwn m.Block e.sretPtr .full
          (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) at hpack_res
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hpack_res ?_
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x790#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x798#64) 16 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x7a8#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb50#64) 16 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb60#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x798#64 0x7a8#64 16 8 24 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x798#64 8 24 0x20 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x7b0#64 0x20 0x140 0x160 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb60#64 0xb68#64 8 0x40 0x48 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb50#64 0xb60#64 16 0x48 0x58 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
        (Entails.of_eq (recvScratch160_eq (e.rb.sp - 0x1380#64)).symm) ?_
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
        (Entails.of_eq (pack_recvFrameSavedOwn d e.rb)) ?_
      sym_bind_regs rbCur
      have hs_cur : SimdD8To15Eq e.rb rbCur :=
        ⟨hs2.d8_eq, hs2.d9_eq, hs2.d10_eq, hs2.d11_eq, hs2.d12_eq, hs2.d13_eq, hs2.d14_eq, hs2.d15_eq⟩
      have hx20_eq : rbCur.x20 = cur.x20 := rfl
      have h9f4_call := h9f4 rbCur (some vn) (some (.v1 pb))
        (pa - d.chainRecvKeyPhys ch0 0#64 mp.index)
        (sa - d.chainRecvKeySlots ch0 0#64 mp.index)
        rfl hs_cur (by omega) (by omega)
      rw [hx20_eq] at h9f4_call
      refine Reaches.mono_pre ?_ h9f4_call
      unfold OptPqRatchetInnerPBOwn; dsimp only [RecvEnv.spF, PreInnerSomeOwn]; sep_perm
  | ok p =>
    rcases p with ⟨ch1, rawKey⟩
    rw [hrk] at hrecv_eq hphys_need hslots_need hpa_rem hsa_rem
    dsimp only at hphys_need hslots_need hpa_rem hsa_rem
    dsimp only [SpqrApiResult.ofChainResult, Bind.bind, Except.bind,
      ChainRecvKeyPostOwn] at hrecv_eq ⊢
    unfold ByteVecResultOwn; dsimp only; simp only [sepConj_assoc]
    refine reaches_pull_pure_4 fun _ => ?_
    have ha798 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0x798#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [ha798, ← sepConj_assoc (StackBelow _ _)]
    refine spqrByteVec_words_4th m.Block fun k0 k1 k2 Hk hk_rec => ?_
    simp only [sepConj_assoc]
    have ha7a8 : ((e.rb.sp - 0x1380#64) + 0x798#64) + 16#64 = (e.rb.sp - 0x1380#64) + 0x7a8#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [ha7a8]
    have hk01 := ptsToU64_pair_eq ((e.rb.sp - 0x1380#64) + 0x798#64) k0 k1
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq hk01) ?_
    rw [split_uninit_off (e.rb.sp - 0x1380#64) 0xb50#64 0xb60#64 16 0x48 0x58,
        split_uninit_off (e.rb.sp - 0x1380#64) 0xb60#64 0xb68#64 8 0x40 0x48]
    unfold ptsToU64; rw [← ha798]; simp only [sepConj_assoc]
    sym_steps to 0x890
    rw [ha798]; try unfold ptsToU64
    simp only [leBytes128_append64]
    refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x790#64) 8 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x798#64) 16 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x7a8#64) 8 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x798#64 0x7a8#64 16 8 24 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x798#64 8 24 0x20 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x7b0#64 0x20 0x140 0x160 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
      (Entails.of_eq (pack_recvFrameSavedOwn d e.rb)) ?_
    sym_bind_regs rbCur
    have hs_cur : SimdD8To15Eq e.rb rbCur :=
      ⟨hs1.d8_eq, hs1.d9_eq, hs1.d10_eq, hs1.d11_eq, hs1.d12_eq, hs1.d13_eq, hs1.d14_eq, hs1.d15_eq⟩
    have hp_need' : d.chainIntoPbPhys ch1 +
        d.encPhys { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) } ≤
        pa - d.chainRecvKeyPhys ch0 0#64 mp.index :=
      Nat.le_sub_of_add_le' hphys_need
    have hs_need' : d.chainIntoPbSlots ch1 +
        d.encSlots { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) } ≤
        sa - d.chainRecvKeySlots ch0 0#64 mp.index :=
      Nat.le_sub_of_add_le' hslots_need
    have hp_rem' : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤
        (pa - d.chainRecvKeyPhys ch0 0#64 mp.index) -
          (d.chainIntoPbPhys ch1 +
            d.encPhys { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }) := by
      rw [Nat.sub_sub]; exact hpa_rem
    have hs_rem' : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤
        (sa - d.chainRecvKeySlots ch0 0#64 mp.index) -
          (d.chainIntoPbSlots ch1 +
            d.encSlots { chain := some ch1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }) := by
      rw [Nat.sub_sub]; exact hsa_rem
    have h890_call := recv_greater_at_890 m d e hrel h418 rbCur vn pb ch1 rawKey k0 k1 k2 Hk
      (pa - d.chainRecvKeyPhys ch0 0#64 mp.index)
      (sa - d.chainRecvKeySlots ch0 0#64 mp.index)
      rfl rfl rfl rfl rfl hs_cur hk_rec hrecv_eq
      (by omega) hp_need' hs_need' hp_rem' hs_rem'
    refine Reaches.mono_pre ?_ h890_call
    dsimp only [RecvEnv.spF]; sep_perm

/-! ## 2. `pre.chain = none` (`+0x844 .. +0x864`, `+0x958`, `+0xb70 .. +0xb8c`: `Chain::new`) -/

private theorem dir_of_lt2 {v : BitVec 32} (h : v.toNat < 2) :
    ∃ dir : Direction, v = dir.toI32 ∧ Direction.fromI32? v = some dir := by
  have hor : v.toNat = 0 ∨ v.toNat = 1 := by omega
  rcases hor with h0 | h1
  · have hv : v = 0#32 := BitVec.eq_of_toNat_eq h0
    subst hv; exact ⟨.a2b, rfl, rfl⟩
  · have hv : v = 1#32 := BitVec.eq_of_toNat_eq h1
    subst hv; exact ⟨.b2a, rfl, rfl⟩

private theorem dir_none_of_ge2 {v : BitVec 32} (h : 2 ≤ v.toNat) :
    Direction.fromI32? v = none := by
  unfold Direction.fromI32?
  have h0 : v ≠ 0#32 := fun heq => by subst heq; bv_omega
  have h1 : v ≠ 1#32 := fun heq => by subst heq; bv_omega
  simp [h0, h1]

set_option maxHeartbeats 400000 in
theorem recv_greater_at_844 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d)
    (hrel : RecvRelocFacts F m.Block)
    (h418 : ∀ cur pa sa, RecvAt418 e cur pa sa) (h9f4 : ∀ cur preVn preInner pa sa, RecvAt9f4 e cur preVn preInner pa sa)
    (cur : MachineRegs) (mp : MsgPreamble) (vn : VersionNegotiationPB) (pb : V1State) (pa sa : Nat)
    (hsp : cur.sp = e.spF) (hx29 : cur.x29 = e.fp) (hx19 : cur.x19 = e.sretPtr)
    (hx21 : cur.x21.truncate 32 = mp.index) (hx27 : cur.x27 = e.spF + 0x790#64) (hx28 : cur.x28 = e.spF + 0x2c0#64)
    (hsimd : SimdD8To15Eq e.rb cur)
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs =
      (do
        let chain0 ← SpqrApiResult.ofError (chainFrom (spqrHkdfWith F) none (some vn))
        let (chain1, rawKey) ←
          SpqrApiResult.ofChainResult (chain0.recvKey (spqrHkdfWith F) 0#64 mp.index)
        let stOut : PqRatchetState :=
          { chain := some chain1.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }
        .ok { key := some rawKey, state := encodeState stOut }))
    (hpa_max : pa ≤ MAX_MALLOC_REQ)
    (hphys_need :
      ((match Direction.fromI32? vn.direction, vn.chainParams with
        | some dir, some cp => d.chainNewPhys vn.authKey dir cp
        | _, _ => 0) +
       match chainFrom (spqrHkdfWith F) none (some vn) with
       | .error _ => 0
       | .ok ch0 =>
         d.chainRecvKeyPhys ch0 0#64 mp.index +
         match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
         | .error _ => 0
         | .ok (ch1, _) =>
           d.chainIntoPbPhys ch1 +
           d.encPhys { chain := some ch1.intoPb, versionNegotiation := some vn,
                       inner := some (.v1 pb) }) ≤ pa)
    (hslots_need :
      ((match Direction.fromI32? vn.direction, vn.chainParams with
        | some dir, some cp => d.chainNewSlots vn.authKey dir cp
        | _, _ => 0) +
       match chainFrom (spqrHkdfWith F) none (some vn) with
       | .error _ => 0
       | .ok ch0 =>
         d.chainRecvKeySlots ch0 0#64 mp.index +
         match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
         | .error _ => 0
         | .ok (ch1, _) =>
           d.chainIntoPbSlots ch1 +
           d.encSlots { chain := some ch1.intoPb, versionNegotiation := some vn,
                        inner := some (.v1 pb) }) ≤ sa)
    (hpa_rem : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤
      pa - ((match Direction.fromI32? vn.direction, vn.chainParams with
        | some dir, some cp => d.chainNewPhys vn.authKey dir cp
        | _, _ => 0) +
       match chainFrom (spqrHkdfWith F) none (some vn) with
       | .error _ => 0
       | .ok ch0 =>
         d.chainRecvKeyPhys ch0 0#64 mp.index +
         match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
         | .error _ => 0
         | .ok (ch1, _) =>
           d.chainIntoPbPhys ch1 +
           d.encPhys { chain := some ch1.intoPb, versionNegotiation := some vn,
                       inner := some (.v1 pb) }))
    (hsa_rem : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤
      sa - ((match Direction.fromI32? vn.direction, vn.chainParams with
        | some dir, some cp => d.chainNewSlots vn.authKey dir cp
        | _, _ => 0) +
       match chainFrom (spqrHkdfWith F) none (some vn) with
       | .error _ => 0
       | .ok ch0 =>
         d.chainRecvKeySlots ch0 0#64 mp.index +
         match ch0.recvKey (spqrHkdfWith F) 0#64 mp.index with
         | .error _ => 0
         | .ok (ch1, _) =>
           d.chainIntoPbSlots ch1 +
           d.encSlots { chain := some ch1.intoPb, versionNegotiation := some vn,
                        inner := some (.v1 pb) })) :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x844#64)
      (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        OptVnWordOwn m.Block e.spF cur.x20 (some vn) ∗
        ptsToUninit (e.spF + 0x30#64) 0x50 ∗
        OptPqRatchetInnerPBOwn m.Block (e.spF + 0x80#64) .full (some (.v1 pb)) ∗
        ptsToUninit (e.spF + 0x160#64) (0x1320 - 0x160) ∗
        ptsToUninit e.sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
        m.Heap pa sa ∗ e.extraPre)
      e.exitPost := by
  have hcode := e.hcode; have hven_b7c := e.hpl.ven_0xb7c
  refine reaches_spF_props e fun h16 hal hbnd => ?_
  obtain ⟨hb50_nz, hb50_al, hb50_bnd⟩ := spF_off_ok 0xb50 0x58 h16 hal hbnd
  have hb58_bnd := (spF_off_ok 0xb58 24 h16 hal hbnd).2.2
  sep_rw [bring_to_front (OptVnWordOwn m.Block e.spF cur.x20 (some vn))]
  unfold OptVnWordOwn; dsimp only
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro cap
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro bufPtr
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro pad
  simp only [sepConj_assoc]
  refine Reaches.pure_left fun ⟨hsp0_bnd, hpad, hvnw, hlen, hcap, hnz, hbuf⟩ => ?_
  let cur1 : MachineRegs := { cur with sp := e.spF, x29 := e.fp, x19 := e.sretPtr, x27 := e.spF + 0x790#64, x28 := e.spF + 0x2c0#64 }
  have hcur_rw : cur = cur1 := by
    dsimp only [cur1]; cases cur; dsimp only at hsp hx29 hx19 hx27 hx28; subst hsp hx29 hx19 hx27 hx28; rfl
  conv in regsOwn _ => rw [hcur_rw]
  by_cases hdir2 : 2 ≤ vn.direction.toNat
  · have hdir_none := dir_none_of_ge2 hdir2
    have hcf : chainFrom (spqrHkdfWith F) none (some vn) = .error .stateDecode := by
      unfold chainFrom chainFromVersionNegotiation; dsimp only; rw [hdir_none]; rfl
    rw [hcf] at hrecv_eq; rw [hcf, hdir_none] at hpa_rem hsa_rem; dsimp only at hpa_rem hsa_rem
    dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind] at hrecv_eq
    have hdir_hi : BitVec.truncate 32 1#64 < vn.direction := by
      change 1#32 < vn.direction; rw [BitVec.lt_def]; change 1 < vn.direction.toNat; omega
    have hdir_dec : decide (BitVec.truncate 32 1#64 < vn.direction) = true := decide_eq_true hdir_hi
    rw [split_uninit_off e.spF 0x160#64 0xb58#64 0x9f8 0x7c8 (0x1320 - 0x160),
        split_uninit_off e.spF 0xb58#64 0xb70#64 24 0x7b0 0x7c8,
        split_uninit_off e.spF 0xb58#64 0xb59#64 1 23 24]
    sep_rw [bring_to_front (ptsToUninit (e.spF + 0xb59#64) 23)]
    refine reaches_materialize_front (e.spF + 0xb59#64) 23 fun tail23 htail23 => ?_
    unfold ptsToU32
    sym_steps to 0x95c
    have ha_b59 : e.spF + 0xb59#64 = (e.spF + 0xb58#64) + 1#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha_b59]
    have hpack_err := pack_spqrError_tag (e.spF + 0xb58#64) .stateDecode tail23 hb58_bnd htail23 trivial
    dsimp only [spqrErrorTag] at hpack_err
    sep_rw [hpack_err]
    have hpack_vn :
        (ptsToU64 e.spF .full (BitVec.ofNat 64 cap) ∗
         ptsToU64 (e.spF + 8#64) .full bufPtr ∗
         ptsToU64 (e.spF + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
         (if cap = 0 then emp
          else ptsTo bufPtr .full vn.authKey ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
            m.Block bufPtr cap) ∗
         OptChainParamsPBOwn (e.spF + 0x18#64) .full vn.chainParams ∗
         ptsTo (e.spF + 0x24#64) .full (leBytes32 vn.direction) ∗
         ptsTo (e.spF + 0x28#64) .full (leBytes32 vn.minVersion) ∗
         ptsTo (e.spF + 0x2c#64) .full pad) ⊢
        OptVnWordOwn m.Block e.spF cur.x20 (some vn) := by
      unfold OptVnWordOwn ptsToU32; dsimp only
      refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      refine Entails.trans ?_ (sepExists_intro _ pad)
      exact pure_sepConj_intro_left ⟨hsp0_bnd, hpad, hvnw, hlen, hcap, hnz, hbuf⟩ Entails.rfl
    sep_rw [hpack_vn]
    sym_bind_regs rbCur
    have hs_cur : SimdD8To15Eq e.rb rbCur :=
      ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq,
       hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
    refine Reaches.mono_pre (by sep_perm)
      (recv_greater_at_95c m d e hrel h9f4 rbCur vn pb .stateDecode pa sa
        rfl rfl rfl rfl hs_cur hrecv_eq
        (Nat.le_trans hpa_rem (Nat.sub_le pa _))
        (Nat.le_trans hsa_rem (Nat.sub_le sa _)))
  · obtain ⟨dir, hvndir, hdir_some⟩ := dir_of_lt2 (Nat.lt_of_not_ge hdir2)
    have hdir_le : ¬ (BitVec.truncate 32 1#64 < vn.direction) := by
      change ¬ (1#32 < vn.direction); rw [BitVec.lt_def]; change ¬ (1 < vn.direction.toNat); omega
    have hdir_dec : decide (BitVec.truncate 32 1#64 < vn.direction) = false := decide_eq_false hdir_le
    cases hcp : vn.chainParams with
    | none =>
      have hcf : chainFrom (spqrHkdfWith F) none (some vn) = .error .chainNotAvailable := by
        unfold chainFrom chainFromVersionNegotiation; dsimp only; rw [hdir_some, hcp]; rfl
      rw [hcf] at hrecv_eq; rw [hcf, hdir_some, hcp] at hpa_rem hsa_rem; dsimp only at hpa_rem hsa_rem
      dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind] at hrecv_eq
      sep_rw [bring_to_front (OptChainParamsPBOwn (e.spF + 0x18#64) .full none)]
      unfold OptChainParamsPBOwn; dsimp only
      rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro cpTail
      simp only [sepConj_assoc]
      refine Reaches.pure_left fun ⟨hcp_bnd, hcpTail⟩ => ?_
      rw [split_uninit_off e.spF 0x160#64 0xb58#64 0x9f8 0x7c8 (0x1320 - 0x160),
          split_uninit_off e.spF 0xb58#64 0xb70#64 24 0x7b0 0x7c8,
          split_uninit_off e.spF 0xb58#64 0xb59#64 1 23 24]
      sep_rw [bring_to_front (ptsToUninit (e.spF + 0xb59#64) 23)]
      refine reaches_materialize_front (e.spF + 0xb59#64) 23 fun tail23 htail23 => ?_
      unfold ptsToU32
      sym_steps to 0x95c
      have ha_b59 : e.spF + 0xb59#64 = (e.spF + 0xb58#64) + 1#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha_b59]
      have hpack_err :=
        pack_spqrError_tag (e.spF + 0xb58#64) .chainNotAvailable tail23 hb58_bnd htail23 trivial
      dsimp only [spqrErrorTag] at hpack_err
      sep_rw [hpack_err]
      have hpack_vn :
          (ptsToU64 e.spF .full (BitVec.ofNat 64 cap) ∗
           ptsToU64 (e.spF + 8#64) .full bufPtr ∗
           ptsToU64 (e.spF + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
           (if cap = 0 then emp
            else ptsTo bufPtr .full vn.authKey ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
              m.Block bufPtr cap) ∗
           ptsTo (e.spF + 0x18#64) .full (leBytes32 0#32) ∗
           ptsTo ((e.spF + 0x18#64) + 4#64) .full cpTail ∗
           ptsTo (e.spF + 0x24#64) .full (leBytes32 vn.direction) ∗
           ptsTo (e.spF + 0x28#64) .full (leBytes32 vn.minVersion) ∗
           ptsTo (e.spF + 0x2c#64) .full pad) ⊢
          OptVnWordOwn m.Block e.spF cur.x20 (some vn) := by
        unfold OptVnWordOwn OptChainParamsPBOwn ptsToU32; dsimp only; rw [hcp]; dsimp only
        refine Entails.trans ?_ (sepExists_intro _ cap)
        refine Entails.trans ?_ (sepExists_intro _ bufPtr)
        refine Entails.trans ?_ (sepExists_intro _ pad)
        refine pure_sepConj_intro_left ⟨hsp0_bnd, hpad, hvnw, hlen, hcap, hnz, hbuf⟩ ?_
        have hcp_in :
            (ptsTo (e.spF + 0x18#64) .full (leBytes32 0#32) ∗
             ptsTo ((e.spF + 0x18#64) + 4#64) .full cpTail) ⊢
            ∃ₛ tail : List (BitVec 8),
              ⌜(e.spF + 0x18#64).toNat + 12 ≤ 2 ^ 64 ∧ tail.length = 8⌝ ∗
              ptsTo (e.spF + 0x18#64) .full (leBytes32 0#32) ∗
              ptsTo ((e.spF + 0x18#64) + 4#64) .full tail := by
          refine Entails.trans ?_ (sepExists_intro _ cpTail)
          exact pure_sepConj_intro_left ⟨hcp_bnd, hcpTail⟩ Entails.rfl
        rw [← sepConj_assoc (ptsTo (e.spF + 0x18#64) .full (leBytes32 0#32))]
        sep_rw [hcp_in]; sep_perm
      sep_rw [hpack_vn]
      sym_bind_regs rbCur
      have hs_cur : SimdD8To15Eq e.rb rbCur :=
        ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq,
         hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
      refine Reaches.mono_pre (by sep_perm)
        (recv_greater_at_95c m d e hrel h9f4 rbCur vn pb .chainNotAvailable pa sa
          rfl rfl rfl rfl hs_cur hrecv_eq
          (Nat.le_trans hpa_rem (Nat.sub_le pa _))
          (Nat.le_trans hsa_rem (Nat.sub_le sa _)))
    | some cp =>
      have hcf : chainFrom (spqrHkdfWith F) none (some vn) =
          Chain.new (spqrHkdfWith F) vn.authKey dir cp := by
        unfold chainFrom chainFromVersionNegotiation; dsimp only; rw [hdir_some, hcp]; rfl
      rw [hcf] at hrecv_eq; rw [hcf, hdir_some, hcp] at hphys_need hslots_need hpa_rem hsa_rem
      dsimp only at hphys_need hslots_need hpa_rem hsa_rem
      sep_rw [bring_to_front (OptChainParamsPBOwn (e.spF + 0x18#64) .full (some cp))]
      unfold OptChainParamsPBOwn; dsimp only
      simp only [sepConj_assoc]
      refine Reaches.pure_left fun hcp_bnd => ?_
      have ha1c : (e.spF + 0x18#64) + 4#64 = e.spF + 0x1c#64 := by rw [BitVec.add_assoc]; rfl
      have ha20 : (e.spF + 0x18#64) + 8#64 = e.spF + 0x20#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha1c, ha20]
      let Hheap : SepProp :=
        if cap = 0 then emp
        else ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
          m.Block bufPtr cap
      have hheap_split :
          (if cap = 0 then emp
           else ptsTo bufPtr .full vn.authKey ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
             m.Block bufPtr cap) =
          (ptsTo bufPtr .full vn.authKey ∗ Hheap) := by
        dsimp only [Hheap]
        by_cases hc0 : cap = 0
        · have hak_nil : vn.authKey = [] := List.eq_nil_of_length_eq_zero (by omega)
          simp [hc0, hak_nil, ptsTo_nil]
        · simp [hc0]
      obtain ⟨_s0, _s1, _s2, _s3, _s4, _s5, _s6, hsn_new, _s8, _s9, _s10, _s11, _s12, _s13⟩ :=
        sn_bounds_neg d
      rw [hheap_split, recvScratch160_eq e.spF, recvFrameSavedOwn_eq]
      have hldp8 : (ptsToU64 (e.spF + 8#64) .full bufPtr ∗
          ptsToU64 (e.spF + 16#64) .full (BitVec.ofNat 64 vn.authKey.length)) =
        ptsTo (e.spF + 8#64) .full (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 vn.authKey.length)) := by
        have ha : (e.spF + 8#64) + 8#64 = e.spF + 16#64 := by rw [BitVec.add_assoc]; rfl
        rw [← ha, ptsToU64_pair_eq]
      have hldp1c : (ptsToU32 (e.spF + 0x1c#64) .full cp.maxJump ∗
          ptsToU32 (e.spF + 0x20#64) .full cp.maxOooKeys) =
        ptsTo (e.spF + 0x1c#64) .full (leBytes32 cp.maxJump ++ leBytes32 cp.maxOooKeys) := by
        unfold ptsToU32
        have h1 : (leBytes32 cp.maxJump).length = 4 := rfl
        have h2 : (leBytes32 cp.maxOooKeys).length = 4 := rfl
        have ha : (e.spF + 0x1c#64) + 4#64 = e.spF + 0x20#64 := by rw [BitVec.add_assoc]; rfl
        rw [ptsTo_append (addr := e.spF + 0x1c#64) (by rw [h1, h2]; decide), h1, ha]
      refine reaches_front3 emp (regsOwn cur1) (StackBelow (e.rb.sp - 0x1380#64) (recvStackNeed d - 0x1380))
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq hldp8) ?_
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq hldp1c) ?_
      rw [emp_sepConj]
      unfold ptsToU32 ptsToU64
      dsimp only [cur1, RecvEnv.spF] at hal hb50_nz hb50_al hb50_bnd hldp8 hldp1c ⊢
      try simp only [sepConj_assoc]
      sym_steps
      have hx3_dir : BitVec.truncate 32 (BitVec.zeroExtend 64 vn.direction) = dir.toI32 := by
        rw [hvndir]; apply BitVec.eq_of_toNat_eq; simp
      have hx4_jmp : BitVec.truncate 32 (BitVec.zeroExtend 64 cp.maxJump) = cp.maxJump := by
        apply BitVec.eq_of_toNat_eq; simp
      have hx5_ooo : BitVec.truncate 32 (BitVec.zeroExtend 64 cp.maxOooKeys) = cp.maxOooKeys := by
        apply BitVec.eq_of_toNat_eq; simp
      have hak_lt63 : vn.authKey.length < 2 ^ 63 := by omega
      have hak_bnd : bufPtr.toNat + vn.authKey.length ≤ 2 ^ 64 := by omega
      have hphys_new : d.chainNewPhys vn.authKey dir cp ≤ pa := by omega
      have hslots_new : d.chainNewSlots vn.authKey dir cp ≤ sa := by omega
      have hnew_call := d.chain_new_ok (e.spF + 0xb50#64) bufPtr .full vn.authKey dir cp pa sa
      dsimp only [RecvEnv.spF] at hnew_call
      sym_call hnew_call
      have hs1 := simd_stepN (by assumption) hsimd
      refine reaches_clamp_budget2_4th m ?_
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq hldp8.symm) ?_
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq hldp1c.symm) ?_
      unfold ptsToU32 ptsToU64
      have hpack_vn :
          (ptsTo (e.rb.sp - 0x1380#64) .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
           ptsTo ((e.rb.sp - 0x1380#64) + 8#64) .full (leBytes64 bufPtr) ∗
           ptsTo ((e.rb.sp - 0x1380#64) + 16#64) .full (leBytes64 (BitVec.ofNat 64 vn.authKey.length)) ∗
           ptsTo bufPtr .full vn.authKey ∗ Hheap ∗
           ptsTo ((e.rb.sp - 0x1380#64) + 0x18#64) .full (leBytes32 1#32) ∗
           ptsTo ((e.rb.sp - 0x1380#64) + 0x1c#64) .full (leBytes32 cp.maxJump) ∗
           ptsTo ((e.rb.sp - 0x1380#64) + 0x20#64) .full (leBytes32 cp.maxOooKeys) ∗
           ptsTo ((e.rb.sp - 0x1380#64) + 0x24#64) .full (leBytes32 vn.direction) ∗
           ptsTo ((e.rb.sp - 0x1380#64) + 0x28#64) .full (leBytes32 vn.minVersion) ∗
           ptsTo ((e.rb.sp - 0x1380#64) + 0x2c#64) .full pad) ⊢
          OptVnWordOwn m.Block (e.rb.sp - 0x1380#64) cur.x20 (some vn) := by
        have hhs := hheap_split.symm
        unfold OptVnWordOwn OptChainParamsPBOwn ptsToU32 ptsToU64; dsimp only; rw [hcp]
        dsimp only [RecvEnv.spF] at *; rw [ha1c, ha20]
        refine Entails.trans ?_ (sepExists_intro _ cap)
        refine Entails.trans ?_ (sepExists_intro _ bufPtr)
        refine Entails.trans ?_ (sepExists_intro _ pad)
        refine pure_sepConj_intro_left ⟨hsp0_bnd, hpad, hvnw, hlen, hcap, hnz, hbuf⟩ ?_
        sep_rw [pure_sepConj_intro_left hcp_bnd (Entails.rfl : ptsTo ((e.rb.sp - 0x1380#64) + 0x18#64) .full (leBytes32 1#32) ⊢ _)]
        simp only [sepConj_assoc]; rw [← hhs]; sep_perm
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hpack_vn ?_
      cases hnew : Chain.new (spqrHkdfWith F) vn.authKey dir cp with
      | error err =>
        rw [hnew] at hrecv_eq hphys_need hslots_need hpa_rem hsa_rem
        dsimp only at hphys_need hslots_need hpa_rem hsa_rem
        dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind, ChainResultOwn] at hrecv_eq ⊢
        sym_bind_regs rErr
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]; apply Reaches.exists_left; intro tail56
        simp only [sepConj_assoc]
        refine reaches_pull_pure_any (((e.rb.sp - 0x1380#64) + 0xb50#64).toNat + 0x58 ≤ 2 ^ 64 ∧ tail56.length = 56)
          (by sep_frame; exact Entails.rfl) fun ⟨_, htail56⟩ => ?_
        refine reaches_front3 ctx (regsOwn rErr) (StackBelow (e.rb.sp - 0x1380#64) (recvStackNeed d - 0x1380))
          (by sep_frame; exact Entails.rfl) ?_
        have hab58 : ((e.rb.sp - 0x1380#64) + 0xb50#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0xb58#64 := by rw [BitVec.add_assoc]; rfl
        have hab70 : ((e.rb.sp - 0x1380#64) + 0xb50#64) + 0x20#64 = (e.rb.sp - 0x1380#64) + 0xb70#64 := by rw [BitVec.add_assoc]; rfl
        rw [hab58, hab70]; unfold ptsToU64 vecNoneNicheWord; try simp only [sepConj_assoc]
        sym_steps to 0x95c
        try simp only [sepConj_assoc]
        refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb50#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
        refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb70#64) 56 (by sep_frame; exact Entails.rfl) ?_ (hlen := htail56)
        refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb70#64 0xba8#64 56 0x748 0x780 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb70#64 0x12f0#64 0x780 0x30 0x7b0 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x8f0#64 0xb50#64 0x260 8 0x268 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x8f0#64 0x160 0x268 0x3c8 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x388#64 0x790#64 0x408 0x3c8 0x7d0 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x370#64 0x388#64 0x18 0x7d0 0x7e8 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x318#64 0x370#64 0x58 0x7e8 0x840 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x2c0#64 0x318#64 0x58 0x840 0x898 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x160#64 0x2c0#64 0x160 0x898 0x9f8 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
          (Entails.of_eq (pack_recvFrameSavedOwn d e.rb)) ?_
        sym_bind_regs rbCur
        have hs_cur : SimdD8To15Eq e.rb rbCur :=
          ⟨hs1.d8_eq, hs1.d9_eq, hs1.d10_eq, hs1.d11_eq, hs1.d12_eq, hs1.d13_eq, hs1.d14_eq, hs1.d15_eq⟩
        have h95c_call := recv_greater_at_95c m d e hrel h9f4 rbCur vn pb err
          (pa - d.chainNewPhys vn.authKey dir cp) (sa - d.chainNewSlots vn.authKey dir cp)
          rfl rfl rfl rfl hs_cur hrecv_eq (by omega) (by omega)
        have hx20_eq : rbCur.x20 = cur.x20 := rfl; rw [hx20_eq] at h95c_call
        refine Reaches.mono_pre ?_ h95c_call
        dsimp only [RecvEnv.spF]; sep_cancel
      | ok ch0 =>
        rw [hnew] at hrecv_eq hphys_need hslots_need hpa_rem hsa_rem
        dsimp only at hphys_need hslots_need hpa_rem hsa_rem
        dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind, ChainResultOwn] at hrecv_eq ⊢
        sym_bind_regs rNew
        refine reaches_front1 (ChainOwn m.Block ((e.rb.sp - 0x1380#64) + 0xb50#64) .full ch0)
          (by sep_frame; exact Entails.rfl)
          (chainOwn_word0_front m.Block hb50_bnd fun w0 bs80 Hch0 hw0_ne hbs80 hrec_ch0 => ?_)
        refine reaches_front3 ctx (regsOwn rNew) (StackBelow (e.rb.sp - 0x1380#64) (recvStackNeed d - 0x1380))
          (by sep_frame; exact Entails.rfl) ?_
        have hab58 : ((e.rb.sp - 0x1380#64) + 0xb50#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0xb58#64 := by rw [BitVec.add_assoc]; rfl
        rw [hab58]; unfold ptsToU64; try simp only [sepConj_assoc]
        have hw0_add : w0 + 1#64 ≠ 0#64 := by unfold vecNoneNicheWord at hw0_ne; intro hz; apply hw0_ne; bv_omega
        have hw0_bne : (w0 + 1#64 != 0#64) = true := bne_iff_ne.mpr hw0_add
        sym_steps to 0x25c
        try simp only [sepConj_assoc]
        refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb50#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
        refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
          (Entails.of_eq (pack_recvFrameSavedOwn d e.rb)) ?_
        sym_bind_regs rbCur
        have hs_cur : SimdD8To15Eq e.rb rbCur :=
          ⟨hs1.d8_eq, hs1.d9_eq, hs1.d10_eq, hs1.d11_eq, hs1.d12_eq, hs1.d13_eq, hs1.d14_eq, hs1.d15_eq⟩
        change d.chainNewPhys vn.authKey dir cp + (_ + _) ≤ pa at hphys_need
        change d.chainNewSlots vn.authKey dir cp + (_ + _) ≤ sa at hslots_need
        have h25c_call := recv_greater_at_25c m d e hrel h418 h9f4 rbCur mp vn pb ch0 w0 bs80 Hch0
          (pa - d.chainNewPhys vn.authKey dir cp) (sa - d.chainNewSlots vn.authKey dir cp)
          rfl rfl rfl rfl hx21 rfl rfl rfl hs_cur hbs80 hrec_ch0 hrecv_eq
          (by omega) (by omega) (by omega) (by omega) (by omega)
        have hx20_eq : rbCur.x20 = cur.x20 := rfl; rw [hx20_eq] at h25c_call
        refine Reaches.mono_pre ?_ h25c_call
        dsimp only [RecvEnv.spF]; sep_cancel

end LibsignalBinary.Proofs.Spqr.TopApiNegotiateGreaterMid
