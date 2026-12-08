/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkAux -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms2

/-!
# SPQR v1.6.0 `States::recv` `SendEk::EkSentCt1Received` Helpers (`StatesRecvArmEkSentCt1Aux`)

Word-level relocators, balanced `[sp + 0x3a0 .. sp + 0x598)` slices, `Some sec` epilogue
finisher, `0x01a0` tail-jump drop exit, and `0x0ca0` self-return join for `arm_ekSentCt1Received_ok`
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 16384

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmEkSentCt1Aux

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU8 ptsToU64 ptsToUninit ptsToUninit_add regsOwn StackBelow Reaches
  emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
  bupd_intro
)
open AtomSep.Pure (leBytes128_append)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (EpochSecret MlKem spqrPolyApi spqrAuthApi States)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn PolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (EpochSecretOwn)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound relocatable_authenticatorOwn relocatable_spqrByteVecOwn relocatable_polyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedEkSentCt1ReceivedOwn UnchunkedNoHeaderReceivedOwn
  ChunkedEkSentCt1ReceivedOwn StatesOwn
  dropGlueSpec dropGlueSpec_frameX16 dropGlueSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  OptEpochSecretOwn StatesRecvResultOwn statesRecvAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  DecoderRecvWf resultErrNicheWord cap_ne_niche_words
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (EkSentCt1RecvCt2ResOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  sp_sub_toNat sp_sub_add_bnd_al8
  leBytes128_append64_simp bs_split bs_words1 bs_words4
  ptsTo_merge_zero ptsTo_merge_off
  reaches_open_exists reaches_reloc_focus reaches_bupd_focus
  bupd_uninit_ptsTo bupd_uninit_u64 bupd_uninit_join_zero bupd_uninit_join_off
  reaches_prep_epochOutOfRange_out pack_epochOutOfRange_result pack_tagged_statesOwn
  relocatable_epochSecretOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  shiftAtomPl shiftAtomPl_veneer_none reaches_with_subAtom
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  spF_mod16 SavedRegsOwn FrameSavedOwn EpilogueStageOwn
  epilogueStage_reclaim frameSaved_reclaim
  epilogueStateBytes epilogueStateBytes_length states_recv_ok_epilogue
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms (
  ekSentEntrySubAtom ekSentEntrySubAtom_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms2 (
  ekSentC48SubAtom ekSentC48SubAtom_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon (
  Words8 Words50 Words53 Words63
  bs_words3 bs_words6 bs_words7 bs_words8 bs_words50
  Words8.toBytes_length Words50.toBytes_length Words53.toBytes_length Words63.toBytes_length
  epiloguePayload456 epiloguePayload504 epilogueStateBytes_take_464
  reaches_pure_in reaches_of_abiCallOk_frame reaches_merge_ptsTo_off
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkAux (
  reaches_subAtom_in w8BytesB w8BytesB_length
  w63_s0 w63_s1 w63_s2 w63_s3
  w63_s0_length w63_s1_length w63_s2_length w63_s3_length
  extract_append64_lo extract_append64_hi reaches_refold_words63
  build_ekSentCt1_state apply_finish_504_none
)

attribute [local simp]
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
  Words8.toBytes_length Words50.toBytes_length Words53.toBytes_length Words63.toBytes_length
  w8BytesB_length w63_s0_length w63_s1_length w63_s2_length w63_s3_length

/-! ## 1. `Words63` Relocators (`EkSentCt1Received` & `.done (nhr, sec)`) -/

private theorem byteVecOwn_reloc_niche (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (v : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full v ⊢
      ∃ₛ w0 : BitVec 64, ∃ₛ w1 : BitVec 64, ∃ₛ w2 : BitVec 64, ∃ₛ H : SepProp,
        ⌜w0 ≠ vecNoneNicheWord ∧ w0 ≠ resultErrNicheWord ∧
          (∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
            (ptsTo dst .full (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)) ∗ H) ⊢
              SpqrByteVecOwn block dst .full v)⌝ ∗
        ptsTo ptr .full (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)) ∗ H := by
  unfold SpqrByteVecOwn
  apply sepExists_elim; intro cap
  apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; rintro ⟨_, hlen, hcap, hnz, hbnd_buf⟩
  let w0 := BitVec.ofNat 64 cap
  let w2 := BitVec.ofNat 64 v.length
  let bs := leBytes64 w0 ++ (leBytes64 bufPtr ++ leBytes64 w2)
  let H : SepProp :=
    if cap = 0 then emp
    else ptsTo bufPtr .full v ∗
      (if (.full : Dfrac) = .full then
        ptsToUninit (bufPtr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block bufPtr cap
       else emp)
  obtain ⟨hn1, hn2⟩ := cap_ne_niche_words hcap
  have hm1 := ptsTo_merge_off ptr 8 16 (leBytes64 bufPtr) (leBytes64 w2) rfl (by simp)
  have hm0 := ptsTo_merge_zero ptr 8 (leBytes64 w0) (leBytes64 bufPtr ++ leBytes64 w2) rfl (by simp)
  refine Entails.trans ?_ (sepExists_intro _ w0)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (sepExists_intro _ w2)
  refine Entails.trans ?_ (sepExists_intro _ H)
  refine pure_sepConj_intro_left ⟨hn1, hn2, fun dst hdst => ?_⟩ ?_
  · have hd0 := (ptsTo_merge_zero dst 8 (leBytes64 w0) (leBytes64 bufPtr ++ leBytes64 w2) rfl (by simp)).symm
    have hd1 := (ptsTo_merge_off dst 8 16 (leBytes64 bufPtr) (leBytes64 w2) rfl (by simp)).symm
    rw [hd0, hd1]
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    exact pure_sepConj_intro_left ⟨hdst, hlen, hcap, hnz, hbnd_buf⟩ (by sep_perm)
  · change (ptsTo ptr .full (leBytes64 w0) ∗ ptsTo (ptr + 8#64) .full (leBytes64 bufPtr) ∗
      ptsTo (ptr + 16#64) .full (leBytes64 w2) ∗ H) ⊢ ptsTo ptr .full bs ∗ H
    rw [← sepConj_assoc (ptsTo (ptr + 8#64) .full (leBytes64 bufPtr)), hm1, ← sepConj_assoc, hm0]
    exact Entails.rfl

private theorem merge_ptsTo_zero {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} (base : BitVec 64) (o2 : Nat)
    (b1 b2 : List (BitVec 8)) {post : BitVec 64 → SepProp}
    (hlen : b1.length = o2) (h64 : b1.length + b2.length ≤ 2 ^ 64)
    (hk : Reaches onExit pc (ptsTo base .full (b1 ++ b2) ∗ rest) post)
    (hperm : Pall ⊢
      (ptsTo base .full b1 ∗ ptsTo (base + BitVec.ofNat 64 o2) .full b2) ∗ rest := by
      sep_frame; try exact Entails.rfl) :
    Reaches onExit pc Pall post := by
  refine Reaches.mono_pre hperm ?_
  rw [ptsTo_merge_zero base o2 b1 b2 hlen h64]
  exact hk

theorem reaches_reloc_ekSentCt1_words {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F))
    {post : BitVec 64 → SepProp}
    (hptr_bnd : ptr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hk : ∀ (c : Words63) (H : SepProp),
      c.b1.w4 = s.uc.epoch →
      c.b0.w0 ≠ vecNoneNicheWord →
      c.b0.w0 ≠ resultErrNicheWord →
      (∀ dst : BitVec 64, dst.toNat + 0x1f8 ≤ 2 ^ 64 →
        (ptsTo dst .full c.toBytes ∗ H) ⊢ ChunkedEkSentCt1ReceivedOwn block dst .full s) →
      Reaches onExit pc (ptsTo ptr .full c.toBytes ∗ H ∗ rest) post)
    (hperm : Pall ⊢ ChunkedEkSentCt1ReceivedOwn block ptr .full s ∗ rest := by
      sep_frame; try exact Entails.rfl) :
    Reaches onExit pc Pall post := by
  refine Reaches.mono_pre hperm ?_
  unfold ChunkedEkSentCt1ReceivedOwn UnchunkedEkSentCt1ReceivedOwn AuthenticatorOwn
  refine reaches_pure_in (ptr.toNat + 0x1f8 ≤ 2 ^ 64) fun _ => ?_
  refine reaches_pure_in (ptr.toNat + 0x68 ≤ 2 ^ 64) fun _ => ?_
  refine reaches_pure_in (ptr.toNat + 48 ≤ 2 ^ 64) fun _ => ?_
  refine Reaches.mono_pre (by
    sep_rw [byteVecOwn_reloc_niche block ptr s.uc.auth.rootKey]; exact Entails.rfl) ?_
  refine reaches_open_exists (fun r0 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_open_exists (fun r1 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_open_exists (fun r2 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_open_exists (fun Hr => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_pure_in
    (r0 ≠ vecNoneNicheWord ∧ r0 ≠ resultErrNicheWord ∧
      (∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
        (ptsTo dst .full (leBytes64 r0 ++ (leBytes64 r1 ++ leBytes64 r2)) ∗ Hr) ⊢
          SpqrByteVecOwn block dst .full s.uc.auth.rootKey))
    fun ⟨hn1, hn2, hrec_rk⟩ => ?_
  refine reaches_reloc_focus (ptr := ptr + 24#64) (relocatable_spqrByteVecOwn block s.uc.auth.macKey)
    (add_ofNat_bound (ptr := ptr) (n1 := 24) (n2 := 24) (by omega)) (fun mkBs Hmk hmk hrec_mk => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_reloc_focus (ptr := ptr + 0x30#64) (relocatable_spqrByteVecOwn block s.uc.dk)
    (add_ofNat_bound (ptr := ptr) (n1 := 48) (n2 := 24) (by omega)) (fun dkBs Hdk hdk hrec_dk => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_reloc_focus (ptr := ptr + 0x48#64) (relocatable_spqrByteVecOwn block s.uc.ct1)
    (add_ofNat_bound (ptr := ptr) (n1 := 72) (n2 := 24) (by omega)) (fun ct1Bs Hct1 hct1 hrec_ct1 => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_reloc_focus (ptr := ptr + 0x68#64) (relocatable_polyDecoderOwn block s.receiving_ct2)
    (add_ofNat_bound (ptr := ptr) (n1 := 104) (n2 := 400) (by omega)) (fun decBs Hdec hdec hrec_dec => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  rcases bs_words3 hmk with ⟨m0, m1, m2, rfl⟩
  rcases bs_words3 hdk with ⟨d0, d1, d2, rfl⟩
  rcases bs_words3 hct1 with ⟨k0, k1, k2, rfl⟩
  rcases bs_split (n1 := 24) (n2 := 376) hdec with ⟨dh, dt, hdh, hdt, rfl⟩
  rcases bs_words3 hdh with ⟨p0, p1, p2, rfl⟩
  rcases bs_split (n1 := 64) (n2 := 312) hdt with ⟨x2, r2', hx2, hr2, rfl⟩
  rcases bs_split (n1 := 64) (n2 := 248) hr2 with ⟨x3, r3', hx3, hr3, rfl⟩
  rcases bs_split (n1 := 64) (n2 := 184) hr3 with ⟨x4, r4', hx4, hr4, rfl⟩
  rcases bs_split (n1 := 64) (n2 := 120) hr4 with ⟨x5, r5', hx5, hr5, rfl⟩
  rcases bs_split (n1 := 64) (n2 := 56) hr5 with ⟨x6, r6', hx6, hr6, rfl⟩
  rcases bs_words8 hx2 with ⟨b2, rfl⟩
  rcases bs_words8 hx3 with ⟨b3, rfl⟩
  rcases bs_words8 hx4 with ⟨b4, rfl⟩
  rcases bs_words8 hx5 with ⟨b5, rfl⟩
  rcases bs_words8 hx6 with ⟨b6, rfl⟩
  rcases bs_words7 hr6 with ⟨w0, w1, w2, w3, w4, w5, w6, rfl⟩
  let c : Words63 :=
    ⟨⟨r0, r1, r2, m0, m1, m2, d0, d1⟩,
     ⟨d2, k0, k1, k2, s.uc.epoch, p0, p1, p2⟩,
     b2, b3, b4, b5, b6, w0, w1, w2, w3, w4, w5, w6⟩
  let rkBs := leBytes64 r0 ++ (leBytes64 r1 ++ leBytes64 r2)
  let mkBs' := leBytes64 m0 ++ (leBytes64 m1 ++ leBytes64 m2)
  let dkBs' := leBytes64 d0 ++ (leBytes64 d1 ++ leBytes64 d2)
  let ct1Bs' := leBytes64 k0 ++ (leBytes64 k1 ++ leBytes64 k2)
  let decBs' := (leBytes64 p0 ++ (leBytes64 p1 ++ leBytes64 p2)) ++
    (b2.toBytes ++ (b3.toBytes ++ (b4.toBytes ++ (b5.toBytes ++ (b6.toBytes ++
      (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++
        (leBytes64 w3 ++ (leBytes64 w4 ++ (leBytes64 w5 ++ leBytes64 w6)))))))))))
  refine reaches_merge_ptsTo_off ptr 96 104 (leBytes64 s.uc.epoch) decBs' (by simp) (by simp [decBs']) ?_
  refine reaches_merge_ptsTo_off ptr 72 96 ct1Bs' (leBytes64 s.uc.epoch ++ decBs') (by simp [ct1Bs'])
    (by simp [ct1Bs', decBs']) ?_
  refine reaches_merge_ptsTo_off ptr 48 72 dkBs' (ct1Bs' ++ (leBytes64 s.uc.epoch ++ decBs')) (by simp [dkBs'])
    (by simp [dkBs', ct1Bs', decBs']) ?_
  refine reaches_merge_ptsTo_off ptr 24 48 mkBs' (dkBs' ++ (ct1Bs' ++ (leBytes64 s.uc.epoch ++ decBs')))
    (by simp [mkBs']) (by simp [mkBs', dkBs', ct1Bs', decBs']) ?_
  refine merge_ptsTo_zero ptr 24 rkBs (mkBs' ++ (dkBs' ++ (ct1Bs' ++ (leBytes64 s.uc.epoch ++ decBs'))))
    (by simp [rkBs]) (by simp [rkBs, mkBs', dkBs', ct1Bs', decBs']) ?_
  have hc_eq : rkBs ++ (mkBs' ++ (dkBs' ++ (ct1Bs' ++ (leBytes64 s.uc.epoch ++ decBs')))) = c.toBytes := by
    dsimp only [c, rkBs, mkBs', dkBs', ct1Bs', decBs', Words63.toBytes, Words8.toBytes]
    simp only [List.append_assoc]
  rw [hc_eq]
  refine Reaches.mono_pre (by sep_perm) (hk c (Hr ∗ Hmk ∗ Hdk ∗ Hct1 ∗ Hdec) rfl hn1 hn2 fun dst hdst => ?_)
  rw [← hc_eq,
      ← ptsTo_merge_zero dst 24 rkBs _ (by simp [rkBs]) (by simp [rkBs, mkBs', dkBs', ct1Bs', decBs']),
      ← ptsTo_merge_off dst 24 48 mkBs' _ (by simp [mkBs']) (by simp [mkBs', dkBs', ct1Bs', decBs']),
      ← ptsTo_merge_off dst 48 72 dkBs' _ (by simp [dkBs']) (by simp [dkBs', ct1Bs', decBs']),
      ← ptsTo_merge_off dst 72 96 ct1Bs' _ (by simp [ct1Bs']) (by simp [ct1Bs', decBs']),
      ← ptsTo_merge_off dst 96 104 (leBytes64 s.uc.epoch) decBs' (by simp) (by simp [decBs'])]
  unfold ChunkedEkSentCt1ReceivedOwn UnchunkedEkSentCt1ReceivedOwn AuthenticatorOwn
  have hrk_d := hrec_rk dst (by omega)
  have hmk_d := hrec_mk (dst + 24#64) (add_ofNat_bound (by omega))
  have hdk_d := hrec_dk (dst + 0x30#64) (add_ofNat_bound (by omega))
  have hct1_d := hrec_ct1 (dst + 0x48#64) (add_ofNat_bound (by omega))
  have hdec_d := hrec_dec (dst + 0x68#64) (add_ofNat_bound (by omega))
  refine pure_sepConj_intro_left hdst ?_
  refine Entails.trans (by sep_perm : _ ⊢
      (((ptsTo dst .full rkBs ∗ Hr) ∗ (ptsTo (dst + 24#64) .full mkBs' ∗ Hmk)) ∗
       (ptsTo (dst + 0x30#64) .full dkBs' ∗ Hdk) ∗
       (ptsTo (dst + 0x48#64) .full ct1Bs' ∗ Hct1) ∗
       ptsToU64 (dst + 0x60#64) .full s.uc.epoch) ∗
      (ptsTo (dst + 0x68#64) .full decBs' ∗ Hdec)) ?_
  refine sepConj_mono ?_ hdec_d
  refine pure_sepConj_intro_left (by omega) ?_
  refine sepConj_mono (pure_sepConj_intro_left (by omega) (sepConj_mono hrk_d hmk_d)) ?_
  exact sepConj_mono hdk_d (sepConj_mono hct1_d Entails.rfl)

@[expose] def nhrPayload456 (d : Words63) : List (BitVec 8) :=
  (leBytes64 d.b0.w1 ++ (leBytes64 d.b0.w2 ++ (leBytes64 d.b0.w3 ++
    (leBytes64 d.b0.w4 ++ (leBytes64 d.b0.w5 ++ (leBytes64 d.b0.w6 ++ leBytes64 d.b0.w7)))))) ++
  (d.b1.toBytes ++ (d.b2.toBytes ++ (d.b3.toBytes ++
    (d.b4.toBytes ++ (d.b5.toBytes ++ (d.b6.toBytes ++ (leBytes64 d.w0 ++ leBytes64 d.w1)))))))

@[simp] theorem nhrPayload456_length (d : Words63) : (nhrPayload456 d).length = 456 := by
  dsimp only [nhrPayload456]; simp

theorem reaches_reloc_done_words {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (nhr : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (sec : EpochSecret)
    {post : BitVec 64 → SepProp}
    (hk : ∀ (d : Words63) (Hnhr Hsec : SepProp),
      d.b0.w0 = vecNoneNicheWord →
      (∀ dst : BitVec 64, dst.toNat + 0x1c8 ≤ 2 ^ 64 →
        (ptsTo dst .full (nhrPayload456 d) ∗ Hnhr) ⊢
          UnchunkedNoHeaderReceivedOwn block dst .full nhr.uc ∗
          PolyDecoderOwn block (dst + 0x38#64) .full nhr.receiving_hdr) →
      (∀ dst : BitVec 64, dst.toNat + 0x20 ≤ 2 ^ 64 →
        (ptsTo dst .full (leBytes64 d.w2 ++ (leBytes64 d.w3 ++ (leBytes64 d.w4 ++ leBytes64 d.w5))) ∗ Hsec) ⊢
          EpochSecretOwn block dst .full sec) →
      Reaches onExit pc (ptsTo ptr .full d.toBytes ∗ Hnhr ∗ Hsec ∗ rest) post)
    (hperm : Pall ⊢ EkSentCt1RecvCt2ResOwn block ptr .full (.ok (.done (nhr, sec))) ∗ rest := by
      sep_frame; try exact Entails.rfl) :
    Reaches onExit pc Pall post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [EkSentCt1RecvCt2ResOwn]
  refine reaches_open_exists (fun tail8 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_pure_in
    (ptr.toNat + 0x1f8 ≤ 2 ^ 64 ∧ tail8.length = 8 ∧ DecoderRecvWf nhr.receiving_hdr)
    fun ⟨hbnd, ht8, _⟩ => ?_
  unfold UnchunkedNoHeaderReceivedOwn
  refine reaches_pure_in ((ptr + 8#64).toNat + 0x38 ≤ 2 ^ 64) fun _ => ?_
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_reloc_focus (ptr := ptr + 8#64) (relocatable_authenticatorOwn block nhr.uc.auth)
    (add_ofNat_bound (ptr := ptr) (n1 := 8) (n2 := 48) (by omega)) (fun authBs Hauth hauth hrec_auth => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_reloc_focus (ptr := ptr + 64#64) (relocatable_polyDecoderOwn block nhr.receiving_hdr)
    (add_ofNat_bound (ptr := ptr) (n1 := 64) (n2 := 400) (by omega)) (fun decBs Hdec hdec hrec_dec => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_reloc_focus (ptr := ptr + 464#64) (relocatable_epochSecretOwn block sec)
    (add_ofNat_bound (ptr := ptr) (n1 := 464) (n2 := 32) (by omega)) (fun secBs Hsec hsec hrec_sec => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  rcases bs_words6 hauth with ⟨a0, a1, a2, a3, a4, a5, rfl⟩
  rcases bs_words50 hdec with ⟨pd, rfl⟩
  rcases bs_words4 hsec with ⟨es0, es1, es2, es3, rfl⟩
  rcases bs_words1 ht8 with ⟨wtail, rfl⟩
  let d : Words63 :=
    ⟨⟨vecNoneNicheWord, a0, a1, a2, a3, a4, a5, nhr.uc.epoch⟩,
     pd.b0, pd.b1, pd.b2, pd.b3, pd.b4, pd.b5, pd.w0, pd.w1,
     es0, es1, es2, es3, wtail⟩
  let authBs' := leBytes64 a0 ++ (leBytes64 a1 ++ (leBytes64 a2 ++
    (leBytes64 a3 ++ (leBytes64 a4 ++ leBytes64 a5))))
  let secBs' := leBytes64 es0 ++ (leBytes64 es1 ++ (leBytes64 es2 ++ leBytes64 es3))
  refine reaches_merge_ptsTo_off ptr 464 496 secBs' (leBytes64 wtail)
    (by simp [secBs']) (by simp [secBs']) ?_
  refine reaches_merge_ptsTo_off ptr 64 464 pd.toBytes (secBs' ++ leBytes64 wtail)
    (by simp) (by simp [secBs']) ?_
  refine reaches_merge_ptsTo_off ptr 56 64 (leBytes64 nhr.uc.epoch)
    (pd.toBytes ++ (secBs' ++ leBytes64 wtail)) (by simp) (by simp [secBs']) ?_
  refine reaches_merge_ptsTo_off ptr 8 56 authBs'
    (leBytes64 nhr.uc.epoch ++ (pd.toBytes ++ (secBs' ++ leBytes64 wtail)))
    (by simp [authBs']) (by simp [authBs', secBs']) ?_
  refine merge_ptsTo_zero ptr 8 (leBytes64 vecNoneNicheWord)
    (authBs' ++ (leBytes64 nhr.uc.epoch ++ (pd.toBytes ++ (secBs' ++ leBytes64 wtail))))
    (by simp) (by simp [authBs', secBs']) ?_
  have hd_eq : leBytes64 vecNoneNicheWord ++
      (authBs' ++ (leBytes64 nhr.uc.epoch ++ (pd.toBytes ++ (secBs' ++ leBytes64 wtail)))) = d.toBytes := by
    dsimp only [d, authBs', secBs', Words63.toBytes, Words50.toBytes, Words8.toBytes]
    simp only [List.append_assoc]
  rw [hd_eq]
  refine Reaches.mono_pre (by sep_perm)
    (hk d (Hauth ∗ Hdec) Hsec rfl
      (fun dst hdst => ?_)
      (fun dst hdst => hrec_sec dst hdst))
  have hnhr_eq : nhrPayload456 d = (authBs' ++ leBytes64 nhr.uc.epoch) ++ pd.toBytes := by
    dsimp only [d, authBs', nhrPayload456, Words50.toBytes, Words8.toBytes]
    simp only [List.append_assoc]
  rw [hnhr_eq,
      ← ptsTo_merge_zero dst 56 (authBs' ++ leBytes64 nhr.uc.epoch) pd.toBytes
        (by simp [authBs']) (by simp [authBs']),
      ← ptsTo_merge_zero dst 48 authBs' (leBytes64 nhr.uc.epoch)
        (by simp [authBs']) (by simp [authBs'])]
  unfold UnchunkedNoHeaderReceivedOwn
  have ha := hrec_auth dst (by omega)
  have hp := hrec_dec (dst + 0x38#64) (add_ofNat_bound (by omega))
  refine Entails.trans (by sep_perm : _ ⊢
      ((ptsTo dst .full authBs' ∗ Hauth) ∗ ptsToU64 (dst + 0x30#64) .full nhr.uc.epoch) ∗
      (ptsTo (dst + 0x38#64) .full pd.toBytes ∗ Hdec)) ?_
  exact sepConj_mono (pure_sepConj_intro_left (by omega) (sepConj_mono ha Entails.rfl)) hp

/-! ## 2. Balanced Read-Only Slices for `[sp + 0x3a0 .. sp + 0x598)` (`928, 1056, 1384`) -/

@[expose] def ek3a0_s1 (c : Words63) : List (BitVec 8) :=
  (w8BytesB c.b2 ++ w8BytesB c.b3) ++ ((w8BytesB c.b4 ++ w8BytesB c.b5) ++ (w8BytesB c.b6 ++ leBytes64 c.w0))

@[expose] def ek3a0_s2 (c : Words63) : List (BitVec 8) :=
  (leBytes64 c.w1 ++ leBytes64 c.w2) ++ ((leBytes64 c.w3 ++ leBytes64 c.w4) ++ (leBytes64 c.w5 ++ leBytes64 c.w6))

@[simp] theorem ek3a0_s1_length (c : Words63) : (ek3a0_s1 c).length = 328 := by
  dsimp only [ek3a0_s1]; simp

@[simp] theorem ek3a0_s2_length (c : Words63) : (ek3a0_s2 c).length = 48 := by
  dsimp only [ek3a0_s2]; simp

theorem ptsTo_ek3a0_split (spF : BitVec 64) (c : Words63) :
    ptsTo (spF + 928#64) .full c.toBytes =
      (ptsTo (spF + 928#64) .full (w63_s0 c) ∗
       ptsTo (spF + 1056#64) .full (ek3a0_s1 c) ∗
       ptsTo (spF + 1384#64) .full (ek3a0_s2 c)) := by
  have hb : c.toBytes = w63_s0 c ++ (ek3a0_s1 c ++ ek3a0_s2 c) := by
    dsimp only [Words63.toBytes, Words8.toBytes, w63_s0, ek3a0_s1, ek3a0_s2, w8BytesB]
    simp only [List.append_assoc]
  rw [hb,
      ← ptsTo_merge_off spF 928 1056 (w63_s0 c) _ (by simp) (by simp),
      ← ptsTo_merge_off spF 1056 1384 (ek3a0_s1 c) (ek3a0_s2 c) (by simp) (by simp)]

theorem reaches_refold_ek3a0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} (spF : BitVec 64) (c : Words63) {post : BitVec 64 → SepProp}
    (hperm : Pall ⊢
      (ptsTo (spF + 928#64) .full (w63_s0 c) ∗
       ptsTo (spF + 1056#64) .full (ek3a0_s1 c) ∗
       ptsTo (spF + 1384#64) .full (ek3a0_s2 c)) ∗ rest := by sep_frame; try exact Entails.rfl)
    (hk : Reaches onExit pc (ptsTo (spF + 928#64) .full c.toBytes ∗ rest) post) :
    Reaches onExit pc Pall post :=
  Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left _ (Entails.of_eq (ptsTo_ek3a0_split spF c).symm))) hk

/-! ## 3. `0x2ccc` `Some sec` Finisher, `0x01a0` Tail-Jump Drop Exit, & `0x0ca0` Self-Return Join -/

theorem build_noHeaderReceived_state {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived spqrPolyApi (spqrAuthApi F))
    (payloadBs : List (BitVec 8)) (Hpay : SepProp)
    (hout : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hrec : ∀ dst, dst.toNat + 0x1c8 ≤ 2 ^ 64 →
      (ptsTo dst .full payloadBs ∗ Hpay) ⊢
        UnchunkedNoHeaderReceivedOwn block dst .full s.uc ∗
        PolyDecoderOwn block (dst + 0x38#64) .full s.receiving_hdr)
    (tail464 : List (BitVec 8)) (ht464 : tail464.length = 464) :
    (ptsToU64 outPtr .full 7#64 ∗ (ptsTo (outPtr + 8#64) .full payloadBs ∗ Hpay) ∗
     ptsTo (outPtr + 0x1d0#64) .full tail464) ⊢ StatesOwn block outPtr .full (.noHeaderReceived s) := by
  unfold StatesOwn
  refine Entails.trans ?_ (sepExists_intro _ tail464)
  refine pure_sepConj_intro_left ⟨by omega, ht464⟩ ?_
  have hr := hrec (outPtr + 8#64) (add_ofNat_bound (by omega))
  have hadj : (outPtr + 8#64) + 0x38#64 = outPtr + 0x40#64 := by rw [BitVec.add_assoc]; rfl
  rw [hadj] at hr
  exact Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hr)) (by sep_perm)

theorem finish_0x2ccc_456_some {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb r : MachineRegs) (stackNeed physFloor slotsFloor paAfter saAfter : Nat)
    (outPtr selfPtr : BitVec 64)
    (nhr : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived spqrPolyApi (spqrAuthApi F))
    (sec : EpochSecret)
    (payloadBs secBs : List (BitVec 8)) (Hnhr Hsec : SepProp)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    {postRest : SepProp}
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hstk : 0x10a0 ≤ stackNeed) (hrsp : r.sp = rb.sp - 0x10a0#64)
    (hx19 : r.x19 = outPtr) (hx12 : r.x12 = outPtr + 0x108#64) (hx21 : r.x21 = 7#64)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hpa : physFloor ≤ paAfter) (hsa : slotsFloor ≤ saAfter)
    (hpay_len : payloadBs.length = 456)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hpay_eq : epiloguePayload456 r w1b8 w1c0 w1c8 = payloadBs)
    (hsec_eq : leBytes64 r.x22 ++ (leBytes64 r.x20 ++ b1d0) = secBs)
    (hnhr_rec : ∀ dst, dst.toNat + 0x1c8 ≤ 2 ^ 64 →
      (ptsTo dst .full payloadBs ∗ Hnhr) ⊢
        UnchunkedNoHeaderReceivedOwn m.Block dst .full nhr.uc ∗
        PolyDecoderOwn m.Block (dst + 0x38#64) .full nhr.receiving_hdr)
    (hsec_rec : ∀ dst, dst.toNat + 0x20 ≤ 2 ^ 64 →
      (ptsTo dst .full secBs ∗ Hsec) ⊢ EpochSecretOwn m.Block dst .full sec)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x2ccc#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
       ptsToUninit (rb.sp - 0x10a0#64) 0x1b0 ∗ ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0xc60 ∗
       FrameSavedOwn rb stackNeed ∗
       (Hnhr ∗ Hsec ∗ ptsToUninit selfPtr 0x3a0 ∗ m.Heap paAfter saAfter ∗ postRest))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (∃ₛ pa sa : Nat,
          ⌜physFloor ≤ pa ∧ slotsFloor ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full
            (.ok { key := some sec, state := .noHeaderReceived nhr }) ∗
          ptsToUninit selfPtr 0x3a0 ∗ m.Heap pa sa ∗ postRest)) := by
  refine states_recv_ok_epilogue deps rb r stackNeed outPtr w1b0 w1b8 w1c0 w1c8
    b1d0 b1e0 w200 b210 b390 hsp16 hsp_bnd hstk hrsp hx19 hx12 hout_al hout_bnd
    hb1d0 hb1e0 hb210 hb390 hcode hven2d5c ?_
  let fullBs := epilogueStateBytes r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390
  have hfull : fullBs.length = 928 := epilogueStateBytes_length r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390
    hb1e0 hb210 hb390
  have hpref : fullBs.take 464 = leBytes64 7#64 ++ payloadBs := by
    dsimp only [fullBs]
    rw [epilogueStateBytes_take_464 r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390, hx21, hpay_eq]
  have hst := pack_tagged_statesOwn m.Block outPtr 7#64 456 (.noHeaderReceived nhr) fullBs payloadBs Hnhr
    hfull (by decide) hpay_len hpref
    (build_noHeaderReceived_state m.Block outPtr nhr payloadBs Hnhr hout_bnd hnhr_rec
      (fullBs.drop 464) (by simp [hfull]))
  have hsec : (ptsTo (outPtr + 0x3a0#64) .full (leBytes64 r.x22 ++ (leBytes64 r.x20 ++ b1d0)) ∗ Hsec) ⊢
      OptEpochSecretOwn m.Block (outPtr + 0x3a0#64) .full (some sec) := by
    rw [hsec_eq]
    exact hsec_rec (outPtr + 0x3a0#64) (add_ofNat_bound (by omega))
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans (by
    exact Entails.trans (by sep_perm : _ ⊢ (ptsTo outPtr .full fullBs ∗ Hnhr) ∗
      (ptsTo (outPtr + 0x3a0#64) .full (leBytes64 r.x22 ++ (leBytes64 r.x20 ++ b1d0)) ∗ Hsec) ∗
      ptsToUninit selfPtr 0x3a0 ∗ m.Heap paAfter saAfter ∗ postRest)
      (sepConj_mono hst (sepConj_mono hsec Entails.rfl))) ?_
  refine Entails.trans ?_ (sepExists_intro _ paAfter)
  refine Entails.trans ?_ (sepExists_intro _ saAfter)
  dsimp only [StatesRecvResultOwn]
  exact pure_sepConj_intro_left ⟨hpa, hsa⟩ (by sep_perm)

theorem exit_0x01a0_drop_ekSentCt1 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall postRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed physFloor slotsFloor physAvail slotsAvail : Nat)
    (outPtr selfPtr epMsg : BitVec 64)
    (dropSt : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F))
    (selfTail : List (BitVec 8)) (sp53 : Words53)
    {w1b0 w1b8 w1c0 w1c8 : BitVec 64} (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (hperm : Pall ⊢
      ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
      ptsToU64 selfPtr .full 6#64 ∗
      ChunkedEkSentCt1ReceivedOwn m.Block (selfPtr + 8#64) .full dropSt ∗
      ptsTo (selfPtr + 0x200#64) .full selfTail ∗
      ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ sp53.toBytes) ∗
      EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0x370 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 0x710#64) 0x380 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 0xa90#64) 0x570 ∗
      FrameSavedOwn rb stackNeed ∗
      m.Heap physAvail slotsAvail ∗ postRest)
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hstk : 0x10a0 ≤ stackNeed) (hdrop_sn : deps.dropEkSentCt1RecvSN ≤ stackNeed - 0x10a0)
    (hpa0 : physFloor ≤ physAvail) (hsa0 : slotsFloor ≤ slotsAvail)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (htail : selfTail.length = 416)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven1e4 : pl.veneerAt statesRecvAtom.id 0x1e4 = none)
    (hrsp : r.sp = rb.sp - 0x10a0#64 := by rfl)
    (hx8 : r.x8 = selfPtr + 8#64 := by rfl)
    (hx19 : r.x19 = outPtr := by rfl)
    (hx24 : r.x24 = epMsg := by rfl) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x1a0#64) Pall
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (∃ₛ pa sa : Nat,
          ⌜physFloor ≤ pa ∧ slotsFloor ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full
            (.error (.err (.epochOutOfRange epMsg))) ∗
          ptsToUninit selfPtr 0x3a0 ∗
          m.Heap pa sa ∗ postRest)) := by
  refine Reaches.mono_pre hperm ?_
  let spF := rb.sp - 0x10a0#64
  have hstk_rec : (ptsTo spF .full (leBytes64 0#64 ++ sp53.toBytes) ∗
      EpilogueStageOwn spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
      ptsToUninit (spF + 0x3a0#64) 0x370 ∗ ptsToUninit (spF + 0x710#64) 0x380 ∗
      ptsToUninit (spF + 0xa90#64) 0x570) ⊢ |==> ptsToUninit spF 0x1000 := by
    have hb := bupd_uninit_join_off spF (o1 := 0x710) (o2 := 0xa90) (n1 := 0x380) (n2 := 0x570) (n := 0x8f0)
      (bupd_intro _) (bupd_intro _)
    have hc := bupd_uninit_join_off spF (o1 := 0x3a0) (o2 := 0x710) (n1 := 0x370) (n2 := 0x8f0) (n := 0xc60)
      (bupd_intro _) hb
    have hd := bupd_uninit_join_off spF (o1 := 0x1b0) (o2 := 0x3a0) (n1 := 496) (n2 := 0xc60) (n := 0xe50)
      (epilogueStage_reclaim spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 hb1d0 hb1e0 hb210 hb390) hc
    exact bupd_uninit_join_zero spF (n1 := 0x1b0) (n2 := 0xe50) (n := 0x1000)
      (bupd_uninit_ptsTo spF _ (by simp)) hd
  refine reaches_bupd_focus hstk_rec ?_ (hperm := by unfold EpilogueStageOwn; sep_frame; try exact Entails.rfl)
  refine reaches_bupd_focus (bupd_uninit_u64 selfPtr 6#64) ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_bupd_focus (bupd_uninit_ptsTo (selfPtr + 0x200#64) selfTail htail) ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_prep_epochOutOfRange_out outPtr (fun pad7 pad8 tail928 hp7 hp8 ht928 => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_subAtom_in statesRecvAtom ekSentEntrySubAtom 0x118 0x88 hcode rfl
    ekSentEntrySubAtom_ok fun hsub _ liftAtom => ?_
  have hvenSub : (shiftAtomPl pl statesRecvAtom.id ekSentEntrySubAtom.id 0x118).veneerAt
      ekSentEntrySubAtom.id 0xcc = none := shiftAtomPl_veneer_none rfl hven1e4
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp16 hsp_bnd
  have hal_saved : ((rb.sp - 0x10a0#64) + 0x1000#64).toNat % 8 = 0 ∧
      ((rb.sp - 0x10a0#64) + 0x1000#64).toNat + 0xa0 ≤ 2 ^ 64 ∧
      ((rb.sp - 0x10a0#64) + 0x1000#64).toNat % 16 = 0 := by
    have hb := sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 0x1000) (sz := 0xa0)
      (by decide) (by decide) (by decide) (by decide)
    have hsub_sp := sp_sub_toNat (sp := rb.sp) (frame := 0x10a0) hsp_bnd (by decide)
    have h4096 : (0x1000#64 : BitVec 64).toNat = 4096 := rfl
    have hlt : (rb.sp - 0x10a0#64).toNat + 4096 < 2 ^ 64 := by
      rw [hsub_sp]; have := rb.sp.isLt; omega
    have hadd16 : ((rb.sp - 0x10a0#64) + 0x1000#64).toNat % 16 = 0 := by
      rw [BitVec.toNat_add, h4096, Nat.mod_eq_of_lt hlt, hsub_sp]; omega
    exact ⟨hb.2, hb.1, hadd16⟩
  have hr : r = { r with sp := rb.sp - 0x10a0#64, x8 := selfPtr + 8#64, x19 := outPtr, x24 := epMsg } := by
    cases r; dsimp only at hrsp hx8 hx19 hx24 ⊢; subst hrsp hx8 hx19 hx24; rfl
  rw [hr]
  unfold FrameSavedOwn SavedRegsOwn
  sym_steps 17; sym_step
  refine reaches_bupd_focus (frameSaved_reclaim rb stackNeed hsp_bnd hstk) ?_
    (hperm := by unfold FrameSavedOwn SavedRegsOwn; sep_frame; try exact Entails.rfl)
  let rPop : MachineRegs :=
    { r with
      x0 := selfPtr + 8#64, x8 := selfPtr + 8#64,
      x9 := BitVec.zeroExtend 64 (BitVec.truncate 32 4#64),
      x10 := 0xffffffffffffffff#64,
      x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
      x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
      x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, x30 := rb.x30,
      sp := rb.sp,
      simd :=
        { r.simd with
          v8 := BitVec.zeroExtend 128 (BitVec.truncate 64 rb.simd.v8),
          v9 := BitVec.zeroExtend 128 (BitVec.truncate 64 rb.simd.v9),
          v10 := BitVec.zeroExtend 128 (BitVec.truncate 64 rb.simd.v10),
          v11 := BitVec.zeroExtend 128 (BitVec.truncate 64 rb.simd.v11),
          v12 := BitVec.zeroExtend 128 (BitVec.truncate 64 rb.simd.v12),
          v13 := BitVec.zeroExtend 128 (BitVec.truncate 64 rb.simd.v13),
          v14 := BitVec.zeroExtend 128 (BitVec.truncate 64 rb.simd.v14),
          v15 := BitVec.zeroExtend 128 (BitVec.truncate 64 rb.simd.v15) } }
  let outDone :=
    ptsTo outPtr .full (leBytes64 0xffffffffffffffff#64) ∗
    ptsTo (outPtr + 8#64) .full [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64))] ∗
    ptsTo (outPtr + 9#64) .full pad7 ∗
    ptsTo (outPtr + 16#64) .full (leBytes64 epMsg) ∗
    ptsTo (outPtr + 24#64) .full pad8 ∗
    ptsTo (outPtr + 32#64) .full tail928
  have hdrop_full : deps.dropEkSentCt1RecvSN ≤ stackNeed := Nat.le_trans hdrop_sn (Nat.sub_le _ _)
  refine Reaches.mono_pre ?_
    (reaches_of_abiCallOk_frame (rb0 := rb) (rb := rPop)
      (liftAtom (deps.drop_chunked_ek_sent_ct1_recv_ok (selfPtr + 8#64) dropSt physAvail slotsAvail) (by decide))
      hsp16 rfl rfl
      (CalleeSavedPreserved.mk
        (d8_eq := by simp [rPop]) (d9_eq := by simp [rPop])
        (d10_eq := by simp [rPop]) (d11_eq := by simp [rPop])
        (d12_eq := by simp [rPop]) (d13_eq := by simp [rPop])
        (d14_eq := by simp [rPop]) (d15_eq := by simp [rPop]))
      hdrop_full
      (F := outDone ∗ ptsToUninit selfPtr 8 ∗ ptsToUninit (selfPtr + 0x200#64) 416 ∗ postRest)
      Entails.rfl
      (fun _ _ => by
        dsimp only [dropGlueSpec, outDone]
        rw [sepExists_sepConj_left]; apply sepExists_elim; intro paAfter
        rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hpa_le
        have hm_u : (ptsToUninit selfPtr 8 ∗ ptsToUninit (selfPtr + 8#64) 0x1f8 ∗
            ptsToUninit (selfPtr + 0x200#64) 416) = ptsToUninit selfPtr 0x3a0 := by
          have u1 := (ptsToUninit_add (addr := selfPtr + 8#64) (m := 504) (n := 416) (by decide)).symm
          have heq512 : (selfPtr + 8#64) + BitVec.ofNat 64 504 = selfPtr + 0x200#64 := by
            rw [BitVec.add_assoc]; rfl
          rw [heq512] at u1
          have u2 := (ptsToUninit_add (addr := selfPtr) (m := 8) (n := 920) (by decide)).symm
          rw [u1, u2]
        have hout_pack := pack_epochOutOfRange_result (F := F) m.Block outPtr epMsg pad7 pad8 tail928
          hout_bnd hp7 hp8 ht928
        refine Entails.trans (by sep_perm : _ ⊢
          ((ptsTo outPtr .full (leBytes64 0xffffffffffffffff#64) ∗
            ptsTo (outPtr + 8#64) .full [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64))] ∗
            ptsTo (outPtr + 9#64) .full pad7 ∗
            ptsTo (outPtr + 16#64) .full (leBytes64 epMsg) ∗
            ptsTo (outPtr + 24#64) .full pad8 ∗
            ptsTo (outPtr + 32#64) .full tail928) ∗
           (ptsToUninit selfPtr 8 ∗ ptsToUninit (selfPtr + 8#64) 0x1f8 ∗ ptsToUninit (selfPtr + 0x200#64) 416) ∗
           m.Heap paAfter slotsAvail ∗ postRest)) ?_
        rw [hm_u]
        refine Entails.trans (sepConj_mono_left _ hout_pack) ?_
        refine Entails.trans ?_ (sepExists_intro _ paAfter)
        refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
        exact pure_sepConj_intro_left ⟨Nat.le_trans hpa0 hpa_le, hsa0⟩ Entails.rfl))
  dsimp only [dropGlueSpec, rPop, outDone]
  have h8_bnd : (selfPtr + 8#64).toNat + 0x1f8 ≤ 2 ^ 64 := add_ofNat_bound (by omega)
  exact Entails.trans
    (pure_sepConj_intro_left (And.intro (rfl : rPop.x0 = selfPtr + 8#64) h8_bnd) Entails.rfl)
    (by sep_cancel)

private theorem word128_head64 (w0 w1 : BitVec 64) (rest : List (BitVec 8)) :
    word128OfBytesLE (leBytes64 w0 ++ (leBytes64 w1 ++ rest)) 0 = w1 ++ w0 := by
  have h : leBytes64 w0 ++ (leBytes64 w1 ++ rest) = leBytes128 (w1 ++ w0) ++ rest := by
    rw [leBytes128_append64_simp, List.append_assoc]
  rw [h, AtomSep.word128OfBytesLE_append_leBytes128_zero]

theorem ekSent_self_0x0ca0_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall postRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed physFloor slotsFloor physAvail slotsAvail : Nat)
    (outPtr selfPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F))
    (c : Words63) (Hself : SepProp) (selfTail : List (BitVec 8)) (sp53 : Words53)
    {w1b0 w1b8 w1c0 w1c8 : BitVec 64} (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    {s0 s1 s2 s3 : List (BitVec 8)}
    (hperm : Pall ⊢
      ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
      ptsToU64 selfPtr .full 6#64 ∗
      ptsTo (selfPtr + 8#64) .full s0 ∗
      ptsTo (selfPtr + 136#64) .full s1 ∗
      ptsTo (selfPtr + 264#64) .full s2 ∗
      ptsTo (selfPtr + 392#64) .full s3 ∗
      ptsTo (selfPtr + 512#64) .full selfTail ∗ Hself ∗
      ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ sp53.toBytes) ∗
      EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0x370 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 0x710#64) 0x380 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 0xa90#64) 0x570 ∗
      FrameSavedOwn rb stackNeed ∗
      m.Heap physAvail slotsAvail ∗ postRest)
    (h0 : s0 = w63_s0 c) (h1 : s1 = StatesRecvArmSendEkAux.w63_s1 c)
    (h2 : s2 = StatesRecvArmSendEkAux.w63_s2 c) (h3 : s3 = StatesRecvArmSendEkAux.w63_s3 c)
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hstk : 0x10a0 ≤ stackNeed)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (htail : selfTail.length = 416)
    (hpa : physFloor ≤ physAvail) (hsa : slotsFloor ≤ slotsAvail)
    (hself_rec : ∀ dst, dst.toNat + 0x1f8 ≤ 2 ^ 64 →
      (ptsTo dst .full c.toBytes ∗ Hself) ⊢ ChunkedEkSentCt1ReceivedOwn m.Block dst .full s)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none)
    (hrsp : r.sp = rb.sp - 0x10a0#64 := by rfl)
    (hx1 : r.x1 = selfPtr := by rfl)
    (hx12 : r.x12 = outPtr + 0x108#64 := by rfl)
    (hx19 : r.x19 = outPtr := by rfl)
    (hpay_eq : epiloguePayload504 { r with x20 := r.x10 } w1b0 w1b8 w1c0 w1c8
        (leBytes128 (c.w5 ++ c.w4)) = c.toBytes) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0xca0#64) Pall
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (∃ₛ pa sa : Nat,
          ⌜physFloor ≤ pa ∧ slotsFloor ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full
            (.ok { key := none, state := .ekSentCt1Received s }) ∗
          ptsToUninit selfPtr 0x3a0 ∗ m.Heap pa sa ∗ postRest)) := by
  refine Reaches.mono_pre hperm ?_
  subst h0 h1 h2 h3
  let spF := rb.sp - 0x10a0#64
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp16 hsp_bnd
  have _ := hself_al
  have _ := hb390
  have hr : r = { r with sp := spF, x1 := selfPtr, x12 := outPtr + 0x108#64, x19 := outPtr } := by
    cases r; dsimp only at hrsp hx1 hx12 hx19 ⊢; subst hrsp hx1 hx12 hx19; rfl
  rw [hr]
  refine reaches_subAtom_in statesRecvAtom ekSentC48SubAtom 0xc48 0x58 hcode rfl
    ekSentC48SubAtom_ok fun _ _ _ => ?_
  unfold EpilogueStageOwn
  dsimp only [spF, StatesRecvArmSendEkAux.w63_s3, w8BytesB]
  simp only [List.append_assoc]
  sym_block 7
  have hpc2ccc : (shiftAtomPl pl statesRecvAtom.id ekSentC48SubAtom.id 0xc48).atomAddr
      ekSentC48SubAtom.id + 0x2084#64 = pl.atomAddr statesRecvAtom.id + 0x2ccc#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc2ccc]
  refine reaches_refold_words63 selfPtr 8 136 264 392 c rfl rfl rfl (hk := ?_)
  have hself_free : (ptsToU64 selfPtr .full 6#64 ∗ ptsTo (selfPtr + 8#64) .full c.toBytes ∗
      ptsTo (selfPtr + 512#64) .full selfTail) ⊢ |==> ptsToUninit selfPtr 0x3a0 := by
    have h2 := bupd_uninit_join_off selfPtr (o1 := 8) (o2 := 512) (n1 := 504) (n2 := 416) (n := 920)
      (bupd_uninit_ptsTo _ c.toBytes (by simp)) (bupd_uninit_ptsTo _ selfTail htail)
    exact bupd_uninit_join_zero selfPtr (n1 := 8) (n2 := 920) (n := 0x3a0) (bupd_uninit_u64 _ _) h2
  refine reaches_bupd_focus hself_free ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_bupd_focus (bupd_uninit_ptsTo spF (leBytes64 0#64 ++ sp53.toBytes) (n := 0x1b0) (by simp)) ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  have hstk_hi : (ptsToUninit (spF + 0x3a0#64) 0x370 ∗ ptsToUninit (spF + 0x710#64) 0x380 ∗
      ptsToUninit (spF + 0xa90#64) 0x570) ⊢ |==> ptsToUninit (spF + 0x3a0#64) 0xc60 := by
    have h1 := bupd_uninit_join_off spF (o1 := 0x710) (o2 := 0xa90) (n1 := 0x380) (n2 := 0x570) (n := 0x8f0)
      (bupd_intro _) (bupd_intro _)
    exact bupd_uninit_join_off spF (o1 := 0x3a0) (o2 := 0x710) (n1 := 0x370) (n2 := 0x8f0) (n := 0xc60)
      (bupd_intro _) h1
  refine reaches_bupd_focus hstk_hi ?_ (hperm := by sep_frame; try exact Entails.rfl)
  exact apply_finish_504_none deps rb stackNeed physFloor slotsFloor physAvail slotsAvail
    outPtr selfPtr 6#64 (.ekSentCt1Received s) c.toBytes Hself b1d0 b1e0 w200 b210
    (by unfold EpilogueStageOwn; sep_cancel)
    hsp16 hsp_bnd hstk hout_al hout_bnd hpa hsa (by simp) hb1d0 hb1e0 hb210
    (build_ekSentCt1_state m.Block outPtr s c.toBytes Hself hout_bnd hself_rec)
    hcode hven2d5c
    (hpay_eq := by
      dsimp only [epiloguePayload504, epiloguePayload456] at hpay_eq ⊢
      set_option linter.unusedSimpArgs false in
      simp only [word128_head64, AtomSep.word128OfBytesLE_leBytes64_append_leBytes64,
        leBytes128_append, leBytes128_append64_simp,
        extract_append64_lo, extract_append64_hi, List.append_assoc] at hpay_eq ⊢
      exact hpay_eq)

end LibsignalBinary.Proofs.Spqr.StatesRecvArmEkSentCt1Aux
