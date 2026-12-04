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
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms2
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkAux

/-!
# SPQR v1.6.0 `States::recv` `SendEk::HeaderSent` Helpers (`StatesRecvArmSendEkHdrAux`)

Relocation (`c.b0.w0 ≠ 2#64`), `.jump26` drop tail-call wrapper (`apply_drop_tailcall`), and
`.stillReceiving` post-call (`0x228c..0x2ccc`) helpers for `arm_headerSent_ok` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 16384

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkHdrAux

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk AbiSpec SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim
  pure_sepConj_intro_left pure_sepConj_elim_left
  bupd_intro
)
open Carbon.Pure (leBytes128_append word64OfBytesLE_leBytes64)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrPolyApi spqrAuthApi PolyEncoder)
open LibsignalBinary.Proofs.Spqr.Defs (PolyEncoderOwn PointSliceOwn PolySliceOwn)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound relocatable_ptsTo relocatable_ptsToU32
  relocatable_spqrByteVecOwn relocatable_authenticatorOwn
  relocatable_pointSliceOwn relocatable_polySliceOwn relocatable_polyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedEkSentOwn ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (statesRecvAtom StatesRecvResultOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (polyEncoder_word0_ne_two)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  sp_sub_add_bnd_al8 memcpy_pure
  leBytes128_append64_simp bs_split bs_words1 ptsTo_merge_zero ptsTo_merge_off
  reaches_open_exists reaches_reloc_focus reaches_bupd_focus
  bupd_uninit_ptsTo bupd_uninit_join_off
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  shiftAtomPl shiftAtomPl_veneer_none
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  spF_mod16 FrameSavedOwn EpilogueStageOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms2 (
  hdrSentStill1SubAtom hdrSentStill1SubAtom_ok
  hdrSentStill2SubAtom hdrSentStill2SubAtom_ok
  ekSentAd0SubAtom ekSentAd0SubAtom_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon (
  Words8 Words50 Words53 Words63 bs_words2 bs_words3 bs_words6 bs_words50
  Words50.toBytes_length Words53.toBytes_length Words63.toBytes_length
  epiloguePayload456 epiloguePayload504 epiloguePayload880
  reaches_pure_in reaches_of_abiCallOk_frame reaches_merge_ptsTo_off
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkAux (
  reaches_subAtom_in w8BytesB
  w63_s0 w63_s1 w63_s2 w63_s3
  ptsTo_words63_off
  extract_append64_lo extract_append64_hi reaches_refold_words63
  sp53_s0 sp53_s1 sp53_s2 ptsTo_sp53_split reaches_reclaim_sp53
  apply_finish_880_none build_headerSent_state
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  Words50.toBytes_length Words53.toBytes_length Words63.toBytes_length

theorem word128_off16 (w0 w1 w2 w3 : BitVec 64) :
    word128OfBytesLE (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ leBytes64 w3))) 16 =
      w3 ++ w2 := by
  have h : leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ leBytes64 w3)) =
      leBytes128 (w1 ++ w0) ++ (leBytes64 w2 ++ leBytes64 w3) := by
    rw [leBytes128_append64_simp, List.append_assoc]
  rw [h, Carbon.word128OfBytesLE_append_leBytes128_sixteen]
  exact Carbon.word128OfBytesLE_leBytes64_append_leBytes64 w2 w3

private theorem polyEncoder_branch_split (ptr : BitVec 64) (tag idx : BitVec 32)
    (htag : tag = 0#32 ∨ tag = 1#32)
    (pad0 pad1 : List (BitVec 8)) (hp0 : pad0.length = 4) (hp1 : pad1.length = 4)
    (S : BitVec 64 → SepProp) (hS : Relocatable 384 S)
    (hbnd : ptr.toNat + 0x190 ≤ 2 ^ 64) :
    (ptsToU32 ptr .full tag ∗ ptsTo (ptr + 4#64) .full pad0 ∗
      S (ptr + 8#64) ∗ ptsToU32 (ptr + 0x188#64) .full idx ∗ ptsTo (ptr + 0x18c#64) .full pad1) ⊢
      ∃ₛ (pe : Words50) (Henc : SepProp),
        ⌜pe.b0.w0 ≠ 2#64 ∧
          (∀ dst, dst.toNat + 0x190 ≤ 2 ^ 64 →
            (ptsTo dst .full pe.toBytes ∗ Henc) ⊢
              (ptsToU32 dst .full tag ∗ ptsTo (dst + 4#64) .full pad0 ∗
                S (dst + 8#64) ∗ ptsToU32 (dst + 0x188#64) .full idx ∗
                ptsTo (dst + 0x18c#64) .full pad1))⌝ ∗
        ptsTo ptr .full pe.toBytes ∗ Henc := by
  have htag_len : (leBytes32 tag).length = 4 := rfl
  have hw0_len : (leBytes32 tag ++ pad0).length = 8 := by simp [htag_len, hp0]
  rcases bs_words1 hw0_len with ⟨w0, hw0⟩
  have hw0_ne : w0 ≠ 2#64 := by
    have hne := polyEncoder_word0_ne_two htag hp0
    rw [hw0, word64OfBytesLE_leBytes64] at hne
    exact hne
  have hm0 : (ptsToU32 ptr .full tag ∗ ptsTo (ptr + 4#64) .full pad0) =
      ptsTo ptr .full (leBytes64 w0) := by
    change (ptsTo ptr .full (leBytes32 tag) ∗ ptsTo (ptr + 4#64) .full pad0) = _
    rw [ptsTo_merge_zero ptr 4 (leBytes32 tag) pad0 htag_len (by simp [htag_len, hp0]), hw0]
  have hrel392 : Relocatable 392 (fun q =>
      (S q ∗ ptsToU32 (q + 384#64) .full idx) ∗ ptsTo (q + 388#64) .full pad1) :=
    Relocatable.seq (Relocatable.seq hS (relocatable_ptsToU32 idx)) (relocatable_ptsTo pad1 hp1)
  have hfwd392 := hrel392 (ptr + 8#64) (add_ofNat_bound (by omega))
  have hgrp : (ptsToU32 ptr .full tag ∗ ptsTo (ptr + 4#64) .full pad0 ∗
      S (ptr + 8#64) ∗ ptsToU32 (ptr + 0x188#64) .full idx ∗ ptsTo (ptr + 0x18c#64) .full pad1) ⊢
      (((S (ptr + 8#64) ∗ ptsToU32 ((ptr + 8#64) + 384#64) .full idx) ∗
          ptsTo ((ptr + 8#64) + 388#64) .full pad1) ∗
        ptsTo ptr .full (leBytes64 w0)) := by
    rw [← sepConj_assoc, hm0]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sep_perm
  refine Entails.trans hgrp (Entails.trans (sepConj_mono_left _ hfwd392) ?_)
  rw [Carbon.sepExists_sepConj_left]
  apply sepExists_elim; intro bs392
  rw [Carbon.sepExists_sepConj_left]
  apply sepExists_elim; intro Henc
  rw [sepConj_assoc, sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hbs392, hrec392⟩
  have hpe_len : (leBytes64 w0 ++ bs392).length = 400 := by simp [hbs392]
  rcases bs_words50 hpe_len with ⟨pe, hpe⟩
  have hpe_w0 : pe.b0.w0 = w0 := by
    have h64 : word64OfBytesLE (leBytes64 w0 ++ bs392) 0 = word64OfBytesLE pe.toBytes 0 :=
      congrArg (fun l => word64OfBytesLE l 0) hpe
    dsimp only [Words50.toBytes, Words8.toBytes] at h64
    simp only [List.append_assoc, Carbon.word64OfBytesLE_append_leBytes64_zero] at h64
    exact h64.symm
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo ptr .full (leBytes64 w0) ∗ ptsTo (ptr + 8#64) .full bs392) ∗ Henc) ?_
  rw [ptsTo_merge_zero ptr 8 (leBytes64 w0) bs392 (by simp) (by simp [hbs392]), hpe]
  refine Entails.trans ?_ (sepExists_intro _ pe)
  refine Entails.trans ?_ (sepExists_intro _ Henc)
  refine pure_sepConj_intro_left ⟨hpe_w0 ▸ hw0_ne, fun dst hdst => ?_⟩ Entails.rfl
  rw [← hpe, ← ptsTo_merge_zero dst 8 (leBytes64 w0) bs392 (by simp) (by simp [hbs392]),
      ← hw0, ← ptsTo_merge_zero dst 4 (leBytes32 tag) pad0 htag_len (by simp [htag_len, hp0])]
  have hr := hrec392 (dst + 8#64) (add_ofNat_bound (by omega))
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hr
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU32 dst .full tag ∗ ptsTo (dst + 4#64) .full pad0 ∗
      (ptsTo (dst + 8#64) .full bs392 ∗ Henc)) ?_
  exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hr)) (by sep_perm)

private theorem polyEncoderOwn_reloc_ne2 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (enc : PolyEncoder) :
    PolyEncoderOwn block ptr .full enc ⊢
      ∃ₛ (pe : Words50) (Henc : SepProp),
        ⌜pe.b0.w0 ≠ 2#64 ∧
          (∀ dst, dst.toNat + 0x190 ≤ 2 ^ 64 →
            (ptsTo dst .full pe.toBytes ∗ Henc) ⊢ PolyEncoderOwn block dst .full enc)⌝ ∗
        ptsTo ptr .full pe.toBytes ∗ Henc := by
  unfold PolyEncoderOwn
  apply sepExists_elim; intro pad0
  apply sepExists_elim; intro pad1
  apply pure_sepConj_elim_left; rintro ⟨hbnd, hp0, hp1⟩
  cases hs : enc.s with
  | points pts =>
    dsimp only
    refine Entails.trans (by sep_perm : _ ⊢ ⌜pts.length = 16⌝ ∗
      ptsToU32 ptr .full 0#32 ∗ PointSliceOwn block (ptr + 8#64) .full pts ∗
      ptsTo (ptr + 4#64) .full pad0 ∗ ptsToU32 (ptr + 0x188#64) .full enc.idx ∗
      ptsTo (ptr + 0x18c#64) .full pad1) ?_
    apply pure_sepConj_elim_left; intro hpts
    have hsp := polyEncoder_branch_split ptr 0#32 enc.idx (Or.inl rfl) pad0 pad1 hp0 hp1 _
      (hpts ▸ relocatable_pointSliceOwn block pts) hbnd
    refine Entails.trans (by sep_perm) (Entails.trans hsp ?_)
    apply sepExists_elim; intro pe; apply sepExists_elim; intro Henc
    apply pure_sepConj_elim_left; rintro ⟨hne, hrec⟩
    refine Entails.trans ?_ (sepExists_intro _ pe)
    refine Entails.trans ?_ (sepExists_intro _ Henc)
    refine pure_sepConj_intro_left ⟨hne, fun dst hdst => ?_⟩ Entails.rfl
    refine Entails.trans (hrec dst hdst) ?_
    refine Entails.trans ?_ (sepExists_intro _ pad0)
    refine Entails.trans ?_ (sepExists_intro _ pad1)
    refine pure_sepConj_intro_left ⟨hdst, hp0, hp1⟩ (Entails.trans (by sep_perm : _ ⊢
      ptsTo (dst + 4#64) .full pad0 ∗ ptsToU32 (dst + 0x188#64) .full enc.idx ∗
      ptsTo (dst + 0x18c#64) .full pad1 ∗
      (ptsToU32 dst .full 0#32 ∗ PointSliceOwn block (dst + 8#64) .full pts)) ?_)
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left hpts Entails.rfl)))
  | polys polys =>
    dsimp only
    refine Entails.trans (by sep_perm : _ ⊢ ⌜polys.length = 16⌝ ∗
      ptsToU32 ptr .full 1#32 ∗ PolySliceOwn block (ptr + 8#64) .full polys ∗
      ptsTo (ptr + 4#64) .full pad0 ∗ ptsToU32 (ptr + 0x188#64) .full enc.idx ∗
      ptsTo (ptr + 0x18c#64) .full pad1) ?_
    apply pure_sepConj_elim_left; intro hpolys
    have hsp := polyEncoder_branch_split ptr 1#32 enc.idx (Or.inr rfl) pad0 pad1 hp0 hp1 _
      (hpolys ▸ relocatable_polySliceOwn block polys) hbnd
    refine Entails.trans (by sep_perm) (Entails.trans hsp ?_)
    apply sepExists_elim; intro pe; apply sepExists_elim; intro Henc
    apply pure_sepConj_elim_left; rintro ⟨hne, hrec⟩
    refine Entails.trans ?_ (sepExists_intro _ pe)
    refine Entails.trans ?_ (sepExists_intro _ Henc)
    refine pure_sepConj_intro_left ⟨hne, fun dst hdst => ?_⟩ Entails.rfl
    refine Entails.trans (hrec dst hdst) ?_
    refine Entails.trans ?_ (sepExists_intro _ pad0)
    refine Entails.trans ?_ (sepExists_intro _ pad1)
    refine pure_sepConj_intro_left ⟨hdst, hp0, hp1⟩ (Entails.trans (by sep_perm : _ ⊢
      ptsTo (dst + 4#64) .full pad0 ∗ ptsToU32 (dst + 0x188#64) .full enc.idx ∗
      ptsTo (dst + 0x18c#64) .full pad1 ∗
      (ptsToU32 dst .full 1#32 ∗ PolySliceOwn block (dst + 8#64) .full polys)) ?_)
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left hpolys Entails.rfl)))

theorem reaches_reloc_hdrSent_at {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} (block : BitVec 64 → Nat → SepProp)
    (base : BitVec 64) (o0 o1 : Nat)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    {post : BitVec 64 → SepProp}
    (ho : o0 + 504 = o1)
    (hk : ∀ (c : Words63) (hdrHi : List (BitVec 8)) (Hhdr : SepProp),
      hdrHi.length = 376 →
      c.b0.w0 ≠ 2#64 →
      c.w3 = s.uc.epoch →
      (∀ dst : BitVec 64, dst.toNat + 0x370 ≤ 2 ^ 64 →
        (ptsTo dst .full (c.toBytes ++ hdrHi) ∗ Hhdr) ⊢ ChunkedHeaderSentOwn block dst .full s) →
      Reaches onExit pc
        (ptsTo (base + BitVec.ofNat 64 o0) .full c.toBytes ∗
          ptsTo (base + BitVec.ofNat 64 o1) .full hdrHi ∗ Hhdr ∗ rest) post)
    (hperm : Pall ⊢ ChunkedHeaderSentOwn block (base + BitVec.ofNat 64 o0) .full s ∗ rest := by
      sep_frame; try exact Entails.rfl) :
    Reaches onExit pc Pall post := by
  refine Reaches.mono_pre hperm ?_
  let p0 := base + BitVec.ofNat 64 o0
  unfold ChunkedHeaderSentOwn UnchunkedEkSentOwn
  refine reaches_pure_in (p0.toNat + 0x370 ≤ 2 ^ 64) fun hp0_bnd => ?_
  refine reaches_pure_in ((p0 + 0x190#64).toNat + 0x50 ≤ 2 ^ 64) fun _ => ?_
  refine Reaches.mono_pre (by
    sep_rw [polyEncoderOwn_reloc_ne2 block p0 s.sending_ek]
    exact Entails.rfl) ?_
  refine reaches_open_exists (fun pe => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_open_exists (fun Henc => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_pure_in
    (pe.b0.w0 ≠ 2#64 ∧
      (∀ dst, dst.toNat + 0x190 ≤ 2 ^ 64 →
        (ptsTo dst .full pe.toBytes ∗ Henc) ⊢ PolyEncoderOwn block dst .full s.sending_ek))
    fun ⟨hpe_ne2, hrec_enc⟩ => ?_
  have hp400 : (p0 + 0x190#64).toNat + 48 ≤ 2 ^ 64 := add_ofNat_bound (by omega)
  have hp448 : ((p0 + 0x190#64) + 0x30#64).toNat + 24 ≤ 2 ^ 64 := by
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    exact add_ofNat_bound (by omega)
  have hp480 : (p0 + 0x1e0#64).toNat + 400 ≤ 2 ^ 64 := add_ofNat_bound (by omega)
  refine reaches_reloc_focus (ptr := p0 + 0x190#64) (relocatable_authenticatorOwn block s.uc.auth)
    hp400 (fun authBs Hauth hauth hrec_auth => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_reloc_focus (ptr := (p0 + 0x190#64) + 0x30#64) (relocatable_spqrByteVecOwn block s.uc.dk)
    hp448 (fun dkBs Hdk hdk hrec_dk => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_reloc_focus (ptr := p0 + 0x1e0#64) (relocatable_polyDecoderOwn block s.receiving_ct1)
    hp480 (fun decBs Hdec hdec hrec_dec => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  rcases bs_words6 hauth with ⟨a0, a1, a2, a3, a4, a5, rfl⟩
  rcases bs_words3 hdk with ⟨d0, d1, d2, rfl⟩
  rcases bs_split (n1 := 24) (n2 := 376) hdec with ⟨decLo, hdrHi, hdec24, hhi376, rfl⟩
  rcases bs_words3 hdec24 with ⟨k0, k1, k2, rfl⟩
  let c : Words63 :=
    ⟨pe.b0, pe.b1, pe.b2, pe.b3, pe.b4, pe.b5, ⟨pe.w0, pe.w1, a0, a1, a2, a3, a4, a5⟩,
      d0, d1, d2, s.uc.epoch, k0, k1, k2⟩
  let authBs' := leBytes64 a0 ++ (leBytes64 a1 ++ (leBytes64 a2 ++
    (leBytes64 a3 ++ (leBytes64 a4 ++ leBytes64 a5))))
  let dkBs' := leBytes64 d0 ++ (leBytes64 d1 ++ leBytes64 d2)
  let decLo' := leBytes64 k0 ++ (leBytes64 k1 ++ leBytes64 k2)
  have hdec_sp : ptsTo (p0 + 0x1e0#64) .full (decLo' ++ hdrHi) =
      (ptsTo (p0 + 480#64) .full decLo' ∗ ptsTo (base + BitVec.ofNat 64 o1) .full hdrHi) := by
    have h1 : (p0 + 480#64) + 24#64 = base + BitVec.ofNat 64 o1 := by
      dsimp only [p0]; subst ho; simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hm := (ptsTo_merge_zero (p0 + 480#64) 24 decLo' hdrHi
      (by simp [decLo']) (by simp [decLo', hhi376])).symm
    rw [h1] at hm; exact hm
  have h190 : (p0 + 0x190#64) + 0x30#64 = p0 + 448#64 := by rw [BitVec.add_assoc]; rfl
  have h1d8 : (p0 + 0x190#64) + 0x48#64 = p0 + 472#64 := by rw [BitVec.add_assoc]; rfl
  rw [h190, h1d8]
  refine Reaches.mono_pre (by sep_rw [Entails.of_eq hdec_sp]; exact Entails.rfl) ?_
  refine reaches_merge_ptsTo_off p0 472 480 (leBytes64 s.uc.epoch) decLo'
    (by simp) (by simp [decLo']) ?_
  refine reaches_merge_ptsTo_off p0 448 472 dkBs' (leBytes64 s.uc.epoch ++ decLo')
    (by simp [dkBs']) (by simp [dkBs', decLo']) ?_
  refine reaches_merge_ptsTo_off p0 400 448 authBs' (dkBs' ++ (leBytes64 s.uc.epoch ++ decLo'))
    (by simp [authBs']) (by simp [authBs', dkBs', decLo']) ?_
  have hp0_z : ptsTo p0 .full pe.toBytes = ptsTo (p0 + 0#64) .full pe.toBytes := by
    rw [BitVec.add_zero]
  rw [hp0_z]
  refine reaches_merge_ptsTo_off p0 0 400 pe.toBytes
    (authBs' ++ (dkBs' ++ (leBytes64 s.uc.epoch ++ decLo')))
    (by simp) (by simp [authBs', dkBs', decLo']) ?_
  rw [BitVec.add_zero]
  have hc_eq : pe.toBytes ++ (authBs' ++ (dkBs' ++ (leBytes64 s.uc.epoch ++ decLo'))) = c.toBytes := by
    dsimp only [c, authBs', dkBs', decLo', Words50.toBytes, Words63.toBytes, Words8.toBytes]
    simp only [List.append_assoc]
  rw [hc_eq]
  refine Reaches.mono_pre (by sep_perm)
    (hk c hdrHi (Henc ∗ Hauth ∗ Hdk ∗ Hdec) hhi376 hpe_ne2 rfl fun dst hdst => ?_)
  have hc_hdr : c.toBytes ++ hdrHi =
      pe.toBytes ++ (authBs' ++ (dkBs' ++ (leBytes64 s.uc.epoch ++ (decLo' ++ hdrHi)))) := by
    rw [← hc_eq]; simp only [List.append_assoc]
  rw [hc_hdr,
      ← ptsTo_merge_zero dst 400 pe.toBytes _ (by simp) (by simp [authBs', dkBs', decLo', hhi376]),
      ← ptsTo_merge_off dst 400 448 authBs' _ (by simp [authBs']) (by simp [authBs', dkBs', decLo', hhi376]),
      ← ptsTo_merge_off dst 448 472 dkBs' _ (by simp [dkBs']) (by simp [dkBs', decLo', hhi376]),
      ← ptsTo_merge_off dst 472 480 (leBytes64 s.uc.epoch) _ (by simp) (by simp [decLo', hhi376])]
  unfold ChunkedHeaderSentOwn UnchunkedEkSentOwn
  refine pure_sepConj_intro_left hdst ?_
  have huc_bnd : (dst + 0x190#64).toNat + 0x50 ≤ 2 ^ 64 := add_ofNat_bound (by omega)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have he := hrec_enc dst (by omega)
  have ha := hrec_auth (dst + 400#64) (add_ofNat_bound (by omega))
  have hd := hrec_dk (dst + 448#64) (add_ofNat_bound (by omega))
  have hkd := hrec_dec (dst + 480#64) (add_ofNat_bound (by omega))
  refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo dst .full pe.toBytes ∗ Henc) ∗
      ((ptsTo (dst + 400#64) .full authBs' ∗ Hauth) ∗
       (ptsTo (dst + 448#64) .full dkBs' ∗ Hdk) ∗
       ptsToU64 (dst + 472#64) .full s.uc.epoch) ∗
      (ptsTo (dst + 480#64) .full (decLo' ++ hdrHi) ∗ Hdec)) ?_
  refine sepConj_mono he (sepConj_mono (pure_sepConj_intro_left huc_bnd ?_) hkd)
  exact sepConj_mono ha (sepConj_mono hd Entails.rfl)

attribute [local irreducible]
  PolyEncoderOwn ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn StatesRecvResultOwn

theorem apply_drop_tailcall {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx Pall Q : SepProp} (F P : SepProp) {spec : AbiSpec} {rb0 r1 : MachineRegs} {cap : Nat}
    (hok : AbiCallOk onExit entry ctx spec)
    (hperm : Pall ⊢ ctx ∗ regsOwn r1 ∗ StackBelow rb0.sp cap ∗ P)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hneed : spec.stackNeed ≤ cap)
    (hpre : P ⊢ spec.pre r1 ∗ F)
    (hpost : ∀ rb', CalleeSavedPreserved r1 rb' → spec.post r1 rb' ∗ F ⊢ Q)
    (hsp_eq : r1.sp = rb0.sp := by rfl) (hx30_eq : r1.x30 = rb0.x30 := by rfl)
    (hcs0 : CalleeSavedPreserved rb0 r1 := by constructor <;> simp) :
    Reaches onExit entry Pall
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗ Q) :=
  Reaches.mono_pre hperm
    (reaches_of_abiCallOk_frame (Q := fun _ => Q) hok (hsp_eq ▸ hsp0) hsp_eq hx30_eq hcs0 hneed hpre hpost)

private def spillS0 (u0 u1 u2 u3 u4 u5 : BitVec 64) (q30 q40 q50 q60 q70 q80 q90 : BitVec 128) : List (BitVec 8) :=
  leBytes64 u0 ++ (leBytes64 u1 ++ (leBytes64 u2 ++ (leBytes64 u3 ++ (leBytes64 u4 ++
    (leBytes64 u5 ++ (leBytes128 q30 ++ (leBytes128 q40 ++ (leBytes128 q50 ++
      (leBytes128 q60 ++ (leBytes128 q70 ++ (leBytes128 q80 ++ leBytes128 q90)))))))))))
private def spillS2Pre (e0 e1 e2 e3 e4 e5 e6 e7 : BitVec 64) (q180 q190 : BitVec 128) (v0 v1 : BitVec 64) : List (BitVec 8) :=
  leBytes64 e0 ++ (leBytes64 e1 ++ (leBytes64 e2 ++ (leBytes64 e3 ++ (leBytes64 e4 ++
    (leBytes64 e5 ++ (leBytes64 e6 ++ (leBytes64 e7 ++
      (leBytes128 q180 ++ (leBytes128 q190 ++ (leBytes64 v0 ++ leBytes64 v1))))))))))
private def spillS1 (qa0 qb0 qc0 qd0 qe0 qf0 q100 q110 q120 q130 : BitVec 128) : List (BitVec 8) :=
  leBytes128 qa0 ++ (leBytes128 qb0 ++ (leBytes128 qc0 ++ (leBytes128 qd0 ++
    (leBytes128 qe0 ++ (leBytes128 qf0 ++ (leBytes128 q100 ++
      (leBytes128 q110 ++ (leBytes128 q120 ++ leBytes128 q130))))))))
private def spillS2 (q140 q150 q160 q170 q180 q190 q1a0 : BitVec 128) : List (BitVec 8) :=
  leBytes128 q140 ++ (leBytes128 q150 ++ (leBytes128 q160 ++
    (leBytes128 q170 ++ (leBytes128 q180 ++ (leBytes128 q190 ++ leBytes128 q1a0)))))

private theorem hdrSent_still_reload_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall postRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed physFloor slotsFloor paAfter saAfter : Nat)
    (outPtr selfPtr : BitVec 64)
    (hs' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (c' : Words63) (hdrHi' : List (BitVec 8)) (Hhdr' : SepProp)
    {u0 u1 u2 u3 u4 u5 : BitVec 64}
    {q30 q40 q50 q60 q70 q80 q90 qa0 qb0 qc0 qd0 qe0 qf0 q100 q110 q120 q130 : BitVec 128}
    {q140 q150 q160 q170 q180 q190 q1a0 q390 : BitVec 128}
    {w1b0 w1b8 w1c0 w1c8 : BitVec 64}
    (b1d0 b1e0 : List (BitVec 8)) (w200 : BitVec 64) (b210 : List (BitVec 8))
    (hperm : Pall ⊢
      ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 0x3a0 ∗
      ptsTo ((rb.sp - 0x10a0#64) + 928#64) .full c'.toBytes ∗
      ptsTo ((rb.sp - 0x10a0#64) + 1432#64) .full hdrHi' ∗ Hhdr' ∗
      ptsTo (rb.sp - 0x10a0#64) .full (spillS0 u0 u1 u2 u3 u4 u5 q30 q40 q50 q60 q70 q80 q90) ∗
      ptsTo ((rb.sp - 0x10a0#64) + 160#64) .full (spillS1 qa0 qb0 qc0 qd0 qe0 qf0 q100 q110 q120 q130) ∗
      ptsTo ((rb.sp - 0x10a0#64) + 320#64) .full (spillS2 q140 q150 q160 q170 q180 q190 q1a0) ∗
      EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 (leBytes128 q390) ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 1808#64) 880 ∗ ptsToUninit ((rb.sp - 0x10a0#64) + 2688#64) 16 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 2704#64) 0x570 ∗ FrameSavedOwn rb stackNeed ∗
      m.Heap paAfter saAfter ∗ postRest)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 0x10a0 ≤ rb.sp.toNat) (hstk : 0x10a0 ≤ stackNeed)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hpa : physFloor ≤ paAfter) (hsa : slotsFloor ≤ saAfter) (hhi : hdrHi'.length = 376)
    (hhdr_rec : ∀ dst, dst.toNat + 0x370 ≤ 2 ^ 64 →
      (ptsTo dst .full (c'.toBytes ++ hdrHi') ∗ Hhdr') ⊢ ChunkedHeaderSentOwn m.Block dst .full hs')
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32) (hb210 : b210.length = 376)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven2374 : pl.veneerAt statesRecvAtom.id 0x2374 = none)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none)
    (hrsp : r.sp = rb.sp - 0x10a0#64 := by rfl) (hx0 : r.x0 = (rb.sp - 0x10a0#64) + 528#64 := by rfl)
    (hx1 : r.x1 = (rb.sp - 0x10a0#64) + 1432#64 := by (try rw [BitVec.add_assoc]); try rfl)
    (hx2 : r.x2 = 376#64 := by rfl) (hx19 : r.x19 = outPtr := by rfl)
    (hpay_eq :
      epiloguePayload880
        { rb with
          x2 := r.x27, x14 := r.x20, x15 := r.x21, x16 := r.x22, x17 := r.x23,
          x18 := r.x24, x20 := r.x25, x26 := r.x26, x28 := r.x28,
          simd := { rb.simd with
            v2 := qe0, v3 := q1a0, v8 := q110, v9 := q90, v10 := q80, v11 := q70,
            v12 := q60, v13 := q50, v14 := q40, v15 := q30, v16 := q150, v17 := q130,
            v18 := q100, v19 := qd0, v20 := q190, v21 := q180, v22 := q170, v23 := q160,
            v26 := q140, v27 := q120, v28 := qf0, v29 := qc0, v30 := qb0, v31 := qa0 } }
        w1b0 w1b8 w1c0 w1c8 hdrHi' (leBytes128 q390) =
      c'.toBytes ++ hdrHi') :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x2374#64) Pall
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (∃ₛ pa sa : Nat,
          ⌜physFloor ≤ pa ∧ slotsFloor ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full (.ok { key := none, state := .headerSent hs' }) ∗
          ptsToUninit selfPtr 0x3a0 ∗ m.Heap pa sa ∗ postRest)) := by
  refine Reaches.mono_pre hperm ?_
  let spF := rb.sp - 0x10a0#64
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp hsp_bound
  have hr : r = { r with
      sp := spF, x0 := spF + 528#64, x1 := spF + 1432#64, x2 := 376#64, x19 := outPtr } := by
    cases r; dsimp only at hrsp hx0 hx1 hx2 hx19 ⊢; subst hrsp hx0 hx1 hx2 hx19; rfl
  rw [hr]
  refine reaches_subAtom_in statesRecvAtom hdrSentStill1SubAtom 0x228c 0xe8 hcode rfl
    hdrSentStill1SubAtom_ok fun _ liftSym _ => ?_
  have hven2374Sub : (shiftAtomPl pl statesRecvAtom.id hdrSentStill1SubAtom.id 0x228c).veneerAt
      hdrSentStill1SubAtom.id 0xe8 = none := shiftAtomPl_veneer_none rfl hven2374
  unfold EpilogueStageOwn
  refine reaches_bupd_focus (bupd_uninit_ptsTo ((rb.sp - 0x10a0#64) + 528#64) b210 hb210) ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  have h210_al := sp_sub_add_bnd_al8 hsp hsp_bound (off := 0x210) (sz := 376)
    (by decide) (by decide) (by decide) (by decide)
  have h598_al := sp_sub_add_bnd_al8 hsp hsp_bound (off := 0x598) (sz := 376)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hmp1, hmp2, hmp3⟩ := memcpy_pure hdrHi' ((rb.sp - 0x10a0#64) + 528#64)
    ((rb.sp - 0x10a0#64) + 1432#64) 376#64 376 (by decide) hhi h210_al.1 h598_al.1
  have hmc_sn : 0 ≤ stackNeed - 4256 := Nat.zero_le _
  dsimp only [spF]; unfold FrameSavedOwn
  sym_call (liftSym (deps.memcpy_ok .full hdrHi'))
  have hpc2378 : (shiftAtomPl pl statesRecvAtom.id hdrSentStill1SubAtom.id 0x228c).atomAddr
      hdrSentStill1SubAtom.id + 0xec#64 = pl.atomAddr statesRecvAtom.id + 0x2378#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc2378]
  refine reaches_subAtom_in statesRecvAtom hdrSentStill2SubAtom 0x2378 0 hcode rfl
    hdrSentStill2SubAtom_ok fun _ _ _ => ?_
  dsimp only [spF, spillS0, spillS1, spillS2]; sym_block 23
  have hpcAd0 : (shiftAtomPl pl statesRecvAtom.id hdrSentStill2SubAtom.id 0x2378).atomAddr
      hdrSentStill2SubAtom.id - 6312#64 = pl.atomAddr statesRecvAtom.id + 0x0ad0#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  rw [hpcAd0]
  refine reaches_subAtom_in statesRecvAtom ekSentAd0SubAtom 0x0ad0 0 hcode rfl
    ekSentAd0SubAtom_ok fun _ _ _ => ?_
  sym_block 2
  have hpc2ccc : (shiftAtomPl pl statesRecvAtom.id ekSentAd0SubAtom.id 0x0ad0).atomAddr
      ekSentAd0SubAtom.id + 0x21fc#64 = pl.atomAddr statesRecvAtom.id + 0x2ccc#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc2ccc]
  refine reaches_reclaim_sp53 spF
    (h0 := by simp [leBytes128]) (h1 := by simp [leBytes128]) (h2 := by simp [leBytes128]) (hk := ?_)
  have hstk_hi : (ptsTo (spF + 928#64) .full c'.toBytes ∗ ptsTo (spF + 1432#64) .full hdrHi' ∗
      ptsToUninit (spF + 1808#64) 880 ∗ ptsToUninit (spF + 2688#64) 16 ∗
      ptsToUninit (spF + 2704#64) 0x570) ⊢ |==> ptsToUninit (spF + 0x3a0#64) 0xc60 := by
    have h1 := bupd_uninit_join_off spF (o1 := 2688) (o2 := 2704) (n1 := 16) (n2 := 0x570) (n := 1408)
      (bupd_intro _) (bupd_intro _)
    have h2 := bupd_uninit_join_off spF (o1 := 1808) (o2 := 2688) (n1 := 880) (n2 := 1408) (n := 2288)
      (bupd_intro _) h1
    have h3 := bupd_uninit_join_off spF (o1 := 1432) (o2 := 1808) (n1 := 376) (n2 := 2288) (n := 2664)
      (bupd_uninit_ptsTo _ hdrHi' hhi) h2
    exact bupd_uninit_join_off spF (o1 := 928) (o2 := 1432) (n1 := 504) (n2 := 2664) (n := 0xc60)
      (bupd_uninit_ptsTo _ c'.toBytes (by simp)) h3
  refine reaches_bupd_focus hstk_hi ?_ (hperm := by sep_frame; try exact Entails.rfl)
  exact apply_finish_880_none deps rb stackNeed physFloor slotsFloor paAfter saAfter
    outPtr selfPtr 4#64 (.headerSent hs') (c'.toBytes ++ hdrHi') Hhdr' b1d0 b1e0 w200 hdrHi'
    (by unfold EpilogueStageOwn FrameSavedOwn; sep_cancel)
    hsp hsp_bound hstk hout_al hout_bnd hpa hsa (by simp [hhi]) hb1d0 hb1e0 hhi
    (build_headerSent_state m.Block outPtr hs' (c'.toBytes ++ hdrHi') Hhdr' hout_bnd hhdr_rec)
    hcode hven2d5c
    (hpay_eq := by
      dsimp only [epiloguePayload880, epiloguePayload504, epiloguePayload456] at hpay_eq ⊢
      set_option linter.unusedSimpArgs false in
      simp only [word128_off16, leBytes128_append, leBytes128_append64_simp,
        extract_append64_lo, extract_append64_hi, List.append_assoc] at hpay_eq ⊢
      exact hpay_eq)

private theorem hdrSent_still_mid_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall postRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed physFloor slotsFloor paAfter saAfter : Nat)
    (outPtr selfPtr : BitVec 64)
    (hs' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (sp53 : Words53) (c' : Words63) (hdrHi' : List (BitVec 8)) (Hhdr' : SepProp)
    {u0 u1 u2 u3 u4 u5 e0 e1 e2 e3 e4 e5 e6 e7 v0 v1 : BitVec 64}
    {q30 q40 q50 q60 q70 q80 q90 q180 q190 : BitVec 128}
    {w1b0 w1b8 w1c0 w1c8 : BitVec 64}
    (b1d0 b1e0 : List (BitVec 8)) (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (hperm : Pall ⊢
      ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 0x3a0 ∗
      ptsTo ((rb.sp - 0x10a0#64) + 928#64) .full (w63_s0 c') ∗
      ptsTo ((rb.sp - 0x10a0#64) + 1056#64) .full (w63_s1 c') ∗
      ptsTo ((rb.sp - 0x10a0#64) + 1184#64) .full (w63_s2 c') ∗
      ptsTo ((rb.sp - 0x10a0#64) + 1312#64) .full (w63_s3 c') ∗
      ptsTo ((rb.sp - 0x10a0#64) + 1432#64) .full hdrHi' ∗ Hhdr' ∗
      ptsTo (rb.sp - 0x10a0#64) .full (spillS0 u0 u1 u2 u3 u4 u5 q30 q40 q50 q60 q70 q80 q90) ∗
      ptsTo ((rb.sp - 0x10a0#64) + 160#64) .full (sp53_s1 sp53) ∗
      ptsTo ((rb.sp - 0x10a0#64) + 320#64) .full (spillS2Pre e0 e1 e2 e3 e4 e5 e6 e7 q180 q190 v0 v1) ∗
      EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 1808#64) 880 ∗ ptsToUninit ((rb.sp - 0x10a0#64) + 2688#64) 16 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 2704#64) 0x570 ∗ FrameSavedOwn rb stackNeed ∗
      m.Heap paAfter saAfter ∗ postRest)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 0x10a0 ≤ rb.sp.toNat) (hstk : 0x10a0 ≤ stackNeed)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hpa : physFloor ≤ paAfter) (hsa : slotsFloor ≤ saAfter) (hhi : hdrHi'.length = 376)
    (hhdr_rec : ∀ dst, dst.toNat + 0x370 ≤ 2 ^ 64 →
      (ptsTo dst .full (c'.toBytes ++ hdrHi') ∗ Hhdr') ⊢ ChunkedHeaderSentOwn m.Block dst .full hs')
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven2374 : pl.veneerAt statesRecvAtom.id 0x2374 = none)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none)
    (hrsp : r.sp = rb.sp - 0x10a0#64 := by rfl) (hx0 : r.x0 = (rb.sp - 0x10a0#64) + 528#64 := by rfl)
    (hx1 : r.x1 = (rb.sp - 0x10a0#64) + 1432#64 := by (try rw [BitVec.add_assoc]); try rfl)
    (hx2 : r.x2 = 376#64 := by rfl) (hx19 : r.x19 = outPtr := by rfl)
    (hpay_pre :
      epiloguePayload880
        { rb with
          x2 := r.x27, x14 := r.x20, x15 := r.x21, x16 := r.x22, x17 := r.x23,
          x18 := r.x24, x20 := r.x25, x26 := r.x26, x28 := r.x28,
          simd := { rb.simd with
            v2 := c'.b6.w3 ++ c'.b6.w2, v3 := c'.b6.w7 ++ c'.b6.w6,
            v8 := r.simd.v1, v9 := q90, v10 := q80, v11 := q70,
            v12 := q60, v13 := q50, v14 := q40, v15 := q30,
            v16 := c'.b4.w3 ++ c'.b4.w2, v17 := c'.b4.w7 ++ c'.b4.w6,
            v18 := c'.b5.w3 ++ c'.b5.w2, v19 := c'.b5.w7 ++ c'.b5.w6,
            v20 := q190, v21 := q180, v22 := r.simd.v2, v23 := r.simd.v0,
            v26 := c'.b4.w1 ++ c'.b4.w0, v27 := c'.b4.w5 ++ c'.b4.w4,
            v28 := c'.b5.w1 ++ c'.b5.w0, v29 := c'.b5.w5 ++ c'.b5.w4,
            v30 := c'.b6.w1 ++ c'.b6.w0, v31 := c'.b6.w5 ++ c'.b6.w4 } }
        w1b0 w1b8 w1c0 w1c8 hdrHi' (leBytes128 (c'.w5 ++ c'.w4)) =
      c'.toBytes ++ hdrHi') :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x2318#64) Pall
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (∃ₛ pa sa : Nat,
          ⌜physFloor ≤ pa ∧ slotsFloor ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full (.ok { key := none, state := .headerSent hs' }) ∗
          ptsToUninit selfPtr 0x3a0 ∗ m.Heap pa sa ∗ postRest)) := by
  refine Reaches.mono_pre hperm ?_
  let spF := rb.sp - 0x10a0#64
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp hsp_bound
  rcases bs_words2 hb390 with ⟨b390_0, b390_1, rfl⟩
  have hr : r = { r with
      sp := spF, x0 := spF + 528#64, x1 := spF + 1432#64, x2 := 376#64, x19 := outPtr } := by
    cases r; dsimp only at hrsp hx0 hx1 hx2 hx19 ⊢; subst hrsp hx0 hx1 hx2 hx19; rfl
  rw [hr]
  refine reaches_subAtom_in statesRecvAtom hdrSentStill1SubAtom 0x228c 0x8c hcode rfl
    hdrSentStill1SubAtom_ok fun _ _ _ => ?_
  unfold EpilogueStageOwn
  refine Reaches.mono_pre (by
    sep_perm : _ ⊢
      CodeAtomLoaded hdrSentStill1SubAtom (shiftAtomPl pl statesRecvAtom.id hdrSentStill1SubAtom.id 0x228c) ∗
      regsOwn { r with sp := spF, x0 := spF + 528#64, x1 := spF + 1432#64, x2 := 376#64, x19 := outPtr } ∗
      ptsTo (spF + 160#64) .full (sp53_s1 sp53) ∗
      ptsTo (spF + 320#64) .full (spillS2Pre e0 e1 e2 e3 e4 e5 e6 e7 q180 q190 v0 v1) ∗
      ptsTo (spF + 1184#64) .full (w63_s2 c') ∗ ptsTo (spF + 1312#64) .full (w63_s3 c') ∗
      ptsTo (spF + 0x390#64) .full (leBytes64 b390_0 ++ leBytes64 b390_1) ∗
      (ctx ∗ ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 0x3a0 ∗
        ptsTo (spF + 928#64) .full (w63_s0 c') ∗ ptsTo (spF + 1056#64) .full (w63_s1 c') ∗
        ptsTo (spF + 1432#64) .full hdrHi' ∗ Hhdr' ∗
        ptsTo spF .full (spillS0 u0 u1 u2 u3 u4 u5 q30 q40 q50 q60 q70 q80 q90) ∗
        ptsToU64 (spF + 0x1b0#64) .full w1b0 ∗ ptsToU64 (spF + 0x1b8#64) .full w1b8 ∗
        ptsToU64 (spF + 0x1c0#64) .full w1c0 ∗ ptsToU64 (spF + 0x1c8#64) .full w1c8 ∗
        ptsTo (spF + 0x1d0#64) .full b1d0 ∗ ptsTo (spF + 0x1e0#64) .full b1e0 ∗
        ptsToU64 (spF + 0x200#64) .full w200 ∗ ptsToUninit (spF + 0x208#64) 8 ∗
        ptsTo (spF + 0x210#64) .full b210 ∗ ptsToUninit (spF + 0x388#64) 8 ∗
        ptsToUninit (spF + 1808#64) 880 ∗ ptsToUninit (spF + 2688#64) 16 ∗
        ptsToUninit (spF + 2704#64) 0x570 ∗ FrameSavedOwn rb stackNeed ∗
        m.Heap paAfter saAfter ∗ postRest)) ?_
  generalize hbg :
    (ctx ∗ ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 0x3a0 ∗
      ptsTo (spF + 928#64) .full (w63_s0 c') ∗ ptsTo (spF + 1056#64) .full (w63_s1 c') ∗
      ptsTo (spF + 1432#64) .full hdrHi' ∗ Hhdr' ∗
      ptsTo spF .full (spillS0 u0 u1 u2 u3 u4 u5 q30 q40 q50 q60 q70 q80 q90) ∗
      ptsToU64 (spF + 0x1b0#64) .full w1b0 ∗ ptsToU64 (spF + 0x1b8#64) .full w1b8 ∗
      ptsToU64 (spF + 0x1c0#64) .full w1c0 ∗ ptsToU64 (spF + 0x1c8#64) .full w1c8 ∗
      ptsTo (spF + 0x1d0#64) .full b1d0 ∗ ptsTo (spF + 0x1e0#64) .full b1e0 ∗
      ptsToU64 (spF + 0x200#64) .full w200 ∗ ptsToUninit (spF + 0x208#64) 8 ∗
      ptsTo (spF + 0x210#64) .full b210 ∗ ptsToUninit (spF + 0x388#64) 8 ∗
      ptsToUninit (spF + 1808#64) 880 ∗ ptsToUninit (spF + 2688#64) 16 ∗
      ptsToUninit (spF + 2704#64) 0x570 ∗ FrameSavedOwn rb stackNeed ∗
      m.Heap paAfter saAfter ∗ postRest) = restBg
  dsimp only [spF, sp53_s1, spillS2Pre, w63_s2, w63_s3, w8BytesB]; simp only [List.append_assoc]
  sym_block 23
  simp only [(fun q xs => (List.append_assoc (leBytes64 (BitVec.extractLsb' 0 64 q)) (leBytes64 (BitVec.extractLsb' 64 64 q)) xs).symm :
      ∀ (q : BitVec 128) (xs : List (BitVec 8)), leBytes64 (BitVec.extractLsb' 0 64 q) ++ (leBytes64 (BitVec.extractLsb' 64 64 q) ++ xs) = leBytes128 q ++ xs)]
  subst hbg
  have hpc2374 : (shiftAtomPl pl statesRecvAtom.id hdrSentStill1SubAtom.id 0x228c).atomAddr
      hdrSentStill1SubAtom.id + 0xe8#64 = pl.atomAddr statesRecvAtom.id + 0x2374#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc2374]
  refine reaches_refold_words63 spF 928 1056 1184 1312 c' rfl rfl rfl (hk := ?_)
  refine hdrSent_still_reload_ok deps rb stackNeed physFloor slotsFloor paAfter saAfter
    outPtr selfPtr hs' c' hdrHi' Hhdr' b1d0 b1e0 w200 b210
    (by dsimp only [spF, spillS0, spillS1, spillS2]; unfold EpilogueStageOwn; sep_cancel)
    hsp hsp_bound hstk hout_al hout_bnd hpa hsa hhi hhdr_rec hb1d0 hb1e0 hb210
    hcode hven2374 hven2d5c (hpay_eq := by
      dsimp only [epiloguePayload880, epiloguePayload504, epiloguePayload456] at hpay_pre ⊢; exact hpay_pre)

private theorem reaches_join2_off {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} (base : BitVec 64) (o1 o2 : Nat) {b1 b2 : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hperm : Pall ⊢ (ptsTo (base + BitVec.ofNat 64 o1) .full b1 ∗
      ptsTo (base + BitVec.ofNat 64 o2) .full b2) ∗ rest := by sep_frame; try exact Entails.rfl)
    (ho : o1 + b1.length = o2 := by simp [w8BytesB])
    (h64 : b1.length + b2.length ≤ 2 ^ 64 := by simp [w8BytesB])
    (hk : Reaches onExit pc (ptsTo (base + BitVec.ofNat 64 o1) .full (b1 ++ b2) ∗ rest) post) :
    Reaches onExit pc Pall post :=
  Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left _
    (Entails.of_eq (ptsTo_merge_off base o1 o2 b1 b2 ho h64)))) hk

set_option maxHeartbeats 800000 in
theorem hdrSent_still_post_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall postRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed physFloor slotsFloor paAfter saAfter : Nat)
    (outPtr selfPtr : BitVec 64)
    (hs' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (c' : Words63) (hdrHi' : List (BitVec 8)) (Hhdr' : SepProp) (sp53 : Words53)
    {w1b0 w1b8 w1c0 w1c8 : BitVec 64} (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (hperm : Pall ⊢
      ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 0x3a0 ∗
      ptsTo ((rb.sp - 0x10a0#64) + 928#64) .full c'.toBytes ∗
      ptsTo ((rb.sp - 0x10a0#64) + 1432#64) .full hdrHi' ∗ Hhdr' ∗
      ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ sp53.toBytes) ∗
      EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 1808#64) 880 ∗ ptsToUninit ((rb.sp - 0x10a0#64) + 2688#64) 16 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 2704#64) 0x570 ∗ FrameSavedOwn rb stackNeed ∗
      m.Heap paAfter saAfter ∗ postRest)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 0x10a0 ≤ rb.sp.toNat) (hstk : 0x10a0 ≤ stackNeed)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx8 : r.x8 = c'.b0.w0) (hx19 : r.x19 = outPtr)
    (hx21 : r.x21 = (rb.sp - 0x10a0#64) + 928#64) (hx25 : r.x25 = (rb.sp - 0x10a0#64) + 928#64)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hpa : physFloor ≤ paAfter) (hsa : slotsFloor ≤ saAfter) (hhi : hdrHi'.length = 376)
    (hhdr_rec : ∀ dst, dst.toNat + 0x370 ≤ 2 ^ 64 →
      (ptsTo dst .full (c'.toBytes ++ hdrHi') ∗ Hhdr') ⊢ ChunkedHeaderSentOwn m.Block dst .full hs')
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven2374 : pl.veneerAt statesRecvAtom.id 0x2374 = none)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x228c#64) Pall
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (∃ₛ pa sa : Nat,
          ⌜physFloor ≤ pa ∧ slotsFloor ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full (.ok { key := none, state := .headerSent hs' }) ∗
          ptsToUninit selfPtr 0x3a0 ∗ m.Heap pa sa ∗ postRest)) := by
  refine Reaches.mono_pre hperm ?_
  let spF := rb.sp - 0x10a0#64
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp hsp_bound
  have hr : r =
      { r with sp := spF, x8 := c'.b0.w0, x19 := outPtr, x21 := spF + 928#64, x25 := spF + 928#64 } := by
    cases r; dsimp only at hrsp hx8 hx19 hx21 hx25 ⊢; subst hrsp hx8 hx19 hx21 hx25; rfl
  rw [hr]
  refine reaches_subAtom_in statesRecvAtom hdrSentStill1SubAtom 0x228c 0 hcode rfl
    hdrSentStill1SubAtom_ok fun _ _ _ => ?_
  let s0a := leBytes64 0#64 ++ (leBytes64 sp53.b0.w0 ++ (leBytes64 sp53.b0.w1 ++
    (leBytes64 sp53.b0.w2 ++ (leBytes64 sp53.b0.w3 ++ leBytes64 sp53.b0.w4))))
  let s0b := leBytes64 sp53.b0.w5 ++ (leBytes64 sp53.b0.w6 ++ (leBytes64 sp53.b0.w7 ++
    (w8BytesB sp53.b1 ++ (leBytes64 sp53.b2.w0 ++ (leBytes64 sp53.b2.w1 ++ leBytes64 sp53.b2.w2)))))
  let s2a := leBytes64 sp53.b4.w7 ++ (leBytes64 sp53.b5.w0 ++ (leBytes64 sp53.b5.w1 ++
    (leBytes64 sp53.b5.w2 ++ (leBytes64 sp53.b5.w3 ++ (leBytes64 sp53.b5.w4 ++
      (leBytes64 sp53.b5.w5 ++ leBytes64 sp53.b5.w6))))))
  let s2b := leBytes64 sp53.b5.w7 ++ (leBytes64 sp53.w0 ++ (leBytes64 sp53.w1 ++
    (leBytes64 sp53.w2 ++ (leBytes64 sp53.w3 ++ leBytes64 sp53.w4))))
  let w3b := leBytes64 c'.w0 ++ (leBytes64 c'.w1 ++ (leBytes64 c'.w2 ++
    (leBytes64 c'.w3 ++ (leBytes64 c'.w4 ++ (leBytes64 c'.w5 ++ leBytes64 c'.w6)))))
  have hs0_sp : ptsTo spF .full (sp53_s0 0#64 sp53) =
      (ptsTo spF .full s0a ∗ ptsTo (spF + 48#64) .full s0b) := by
    dsimp only [sp53_s0, s0a, s0b, w8BytesB]; simp only [List.append_assoc]
    exact (ptsTo_merge_zero spF 48 s0a s0b (by simp [s0a]) (by simp [s0a, s0b, w8BytesB])).symm
  have hs2_sp : ptsTo (spF + 320#64) .full (sp53_s2 sp53) =
      (ptsTo (spF + 320#64) .full s2a ∗ ptsTo (spF + 384#64) .full s2b) := by
    dsimp only [sp53_s2, s2a, s2b, w8BytesB]; simp only [List.append_assoc]
    exact (ptsTo_merge_off spF 320 384 s2a s2b (by simp [s2a]) (by simp [s2a, s2b])).symm
  have hw3_sp : ptsTo (spF + 1312#64) .full (w63_s3 c') =
      (ptsTo (spF + 1312#64) .full (w8BytesB c'.b6) ∗ ptsTo (spF + 1376#64) .full w3b) := by
    dsimp only [w63_s3, w3b]; simp only [List.append_assoc]
    exact (ptsTo_merge_off spF 1312 1376 (w8BytesB c'.b6) w3b (by simp [w8BytesB]) (by simp [w8BytesB, w3b])).symm
  unfold EpilogueStageOwn
  refine Reaches.mono_pre (by
    sep_rw [Entails.of_eq (ptsTo_sp53_split spF 0#64 sp53)]
    sep_rw [Entails.of_eq hs0_sp]; sep_rw [Entails.of_eq hs2_sp]
    sep_rw [Entails.of_eq (ptsTo_words63_off spF 928 1056 1184 1312 c' rfl rfl rfl)]
    sep_rw [Entails.of_eq hw3_sp]; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by
    sep_perm : _ ⊢
      CodeAtomLoaded hdrSentStill1SubAtom (shiftAtomPl pl statesRecvAtom.id hdrSentStill1SubAtom.id 0x228c) ∗
      regsOwn { r with sp := spF, x8 := c'.b0.w0, x19 := outPtr, x21 := spF + 928#64, x25 := spF + 928#64 } ∗
      ptsTo (spF + 48#64) .full s0b ∗ ptsTo (spF + 384#64) .full s2b ∗
      ptsTo (spF + 928#64) .full (w63_s0 c') ∗ ptsTo (spF + 1056#64) .full (w63_s1 c') ∗
      ptsTo (spF + 1376#64) .full w3b ∗
      ptsToU64 (spF + 0x1b0#64) .full w1b0 ∗ ptsToU64 (spF + 0x1b8#64) .full w1b8 ∗
      ptsToU64 (spF + 0x1c0#64) .full w1c0 ∗ ptsToU64 (spF + 0x1c8#64) .full w1c8 ∗
      (ctx ∗ ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 0x3a0 ∗
        ptsTo spF .full s0a ∗ ptsTo (spF + 160#64) .full (sp53_s1 sp53) ∗
        ptsTo (spF + 320#64) .full s2a ∗
        ptsTo (spF + 1184#64) .full (w63_s2 c') ∗ ptsTo (spF + 1312#64) .full (w8BytesB c'.b6) ∗
        ptsTo (spF + 1432#64) .full hdrHi' ∗ Hhdr' ∗
        ptsTo (spF + 0x1d0#64) .full b1d0 ∗ ptsTo (spF + 0x1e0#64) .full b1e0 ∗
        ptsToU64 (spF + 0x200#64) .full w200 ∗ ptsToUninit (spF + 0x208#64) 8 ∗
        ptsTo (spF + 0x210#64) .full b210 ∗ ptsToUninit (spF + 0x388#64) 8 ∗ ptsTo (spF + 0x390#64) .full b390 ∗
        ptsToUninit (spF + 1808#64) 880 ∗ ptsToUninit (spF + 2688#64) 16 ∗
        ptsToUninit (spF + 2704#64) 0x570 ∗ FrameSavedOwn rb stackNeed ∗
        m.Heap paAfter saAfter ∗ postRest)) ?_
  generalize hbg :
    (ctx ∗ ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 0x3a0 ∗
      ptsTo spF .full s0a ∗ ptsTo (spF + 160#64) .full (sp53_s1 sp53) ∗ ptsTo (spF + 320#64) .full s2a ∗
      ptsTo (spF + 1184#64) .full (w63_s2 c') ∗ ptsTo (spF + 1312#64) .full (w8BytesB c'.b6) ∗
      ptsTo (spF + 1432#64) .full hdrHi' ∗ Hhdr' ∗
      ptsTo (spF + 0x1d0#64) .full b1d0 ∗ ptsTo (spF + 0x1e0#64) .full b1e0 ∗
      ptsToU64 (spF + 0x200#64) .full w200 ∗ ptsToUninit (spF + 0x208#64) 8 ∗
      ptsTo (spF + 0x210#64) .full b210 ∗ ptsToUninit (spF + 0x388#64) 8 ∗ ptsTo (spF + 0x390#64) .full b390 ∗
      ptsToUninit (spF + 1808#64) 880 ∗ ptsToUninit (spF + 2688#64) 16 ∗
      ptsToUninit (spF + 2704#64) 0x570 ∗ FrameSavedOwn rb stackNeed ∗
      m.Heap paAfter saAfter ∗ postRest) = restBg
  dsimp only [spF, s0b, s2b, w3b, w63_s0, w63_s1, w8BytesB]
  simp only [List.append_assoc]
  sym_block 35
  subst hbg
  have hpc2318 : (shiftAtomPl pl statesRecvAtom.id hdrSentStill1SubAtom.id 0x228c).atomAddr
      hdrSentStill1SubAtom.id + 0x8c#64 = pl.atomAddr statesRecvAtom.id + 0x2318#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc2318]
  refine reaches_join2_off spF 1312 1376 (h64 := by simp [w8BytesB]) (hk := ?_)
  refine reaches_join2_off spF 320 384
    (ho := by dsimp only [s2a]; simp) (h64 := by dsimp only [s2a]; simp) (hk := ?_)
  have hp0 : ptsTo spF .full s0a = ptsTo (spF + 0#64) .full s0a := by rw [BitVec.add_zero]
  refine Reaches.mono_pre (by sep_rw [Entails.of_eq hp0]; exact Entails.rfl) ?_
  refine reaches_join2_off spF 0 48
    (ho := by dsimp only [s0a]; simp) (h64 := by dsimp only [s0a]; simp) (hk := ?_)
  rw [BitVec.add_zero]
  exact hdrSent_still_mid_ok deps rb stackNeed physFloor slotsFloor paAfter saAfter
    outPtr selfPtr hs' sp53 c' hdrHi' Hhdr' b1d0 b1e0 w200 b210 b390
    (by
      dsimp only [spF, s0a, s2a, spillS0, spillS2Pre, w63_s0, w63_s1, w63_s2, w63_s3, w8BytesB]
      simp only [List.append_assoc]
      simp only [(fun q xs => (List.append_assoc (leBytes64 (BitVec.extractLsb' 0 64 q)) (leBytes64 (BitVec.extractLsb' 64 64 q)) xs).symm :
          ∀ (q : BitVec 128) (xs : List (BitVec 8)), leBytes64 (BitVec.extractLsb' 0 64 q) ++ (leBytes64 (BitVec.extractLsb' 64 64 q) ++ xs) = leBytes128 q ++ xs)]
      unfold EpilogueStageOwn; sep_cancel)
    hsp hsp_bound hstk hout_al hout_bnd hpa hsa hhi hhdr_rec hb1d0 hb1e0 hb210 hb390
    hcode hven2374 hven2d5c
    (hpay_pre := by
      dsimp only [epiloguePayload880, epiloguePayload504, epiloguePayload456,
        Words63.toBytes, Words8.toBytes]
      set_option linter.unusedSimpArgs false in
      simp only [word128_off16, leBytes128_append, leBytes128_append64_simp,
        extract_append64_lo, extract_append64_hi, List.append_assoc])

end LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkHdrAux
