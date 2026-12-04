/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiJoin -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SpqrV1.Top.StateSize

/-!
# SPQR v1.6.0 `spqr::recv` Shared Negotiation Helpers (`TopApiNegotiateBase`)

Shared stack-slot bounds, `bring_to_front` separation-logic combinators, allocator budget clamping,
`ChainOwn` / `SpqrByteVecOwn` word-level decomposition, SIMD byte-slice splits, and error packing
bridges used across `TopApiNegotiateGreater`, `TopApiNegotiateLess`, and `TopApiNegotiate` in
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiNegotiateBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit StackBelow Reaches
  emp_sepConj ptsTo_append ptsTo_uninit_of_full
  sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left pers_dup
  bupd_frame_r
)
open Carbon.Pure (leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem ChainEpoch Chain VersionNegotiationPB V1State Error
  PqRatchetStatePB spqrDeps decodeState pbToPqRatchetState
)
open CryptoVerification.SpqrV1.Top.StateSize (
  optRaw rawVN rawPqState decodeState_spqrDeps_raw_le
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn
  ChainEpochSliceOwn VecDequeChainEpochOwn ChainOwn
  spqrErrorTag SpqrErrorOwn reaches_pull_pure_4
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound relocatable_ptsTo relocatable_ptsToU32 relocatable_ptsToU64
  relocatable_spqrByteVecOwn ptsTo_split_16
  ptsTo_56_split_add ptsTo_80_split_add ptsTo_128_split_add
  reaches_reloc_4th reaches_reloc_5th
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  RecvResultOwn reaches_materialize_4th
)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (ptsTo_48_split_add)
open LibsignalBinary.Proofs.Spqr.InitApiInner (split_uninit_off)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (RecvFrameSavedOwn)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (SpqrTopApiDeps recvStackNeed)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (RecvEnv)

/-! ## 1. Stack Frame Offsets, `bring_to_front`, & `Reaches` Combinators -/

theorem spF_fp_sub30 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) :
    e.fp - 0x30#64 = e.spF + 0x12f0#64 := by
  simp [RecvEnv.fp, RecvEnv.spF, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem spF_fp_sub20 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) :
    e.fp - 0x20#64 = e.spF + 0x1300#64 := by
  simp [RecvEnv.fp, RecvEnv.spF, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem recvScratch160_eq (spF : BitVec 64) :
    ptsToUninit (spF + 0x160#64) (0x1320 - 0x160) =
      (ptsToUninit (spF + 0x160#64) 0x160 ∗
       ptsToUninit (spF + 0x2c0#64) 0x58 ∗
       ptsToUninit (spF + 0x318#64) 0x58 ∗
       ptsToUninit (spF + 0x370#64) 0x18 ∗
       ptsToUninit (spF + 0x388#64) 0x408 ∗
       ptsToUninit (spF + 0x790#64) 0x160 ∗
       ptsToUninit (spF + 0x8f0#64) 0x260 ∗
       ptsToUninit (spF + 0xb50#64) 0x58 ∗
       ptsToUninit (spF + 0xba8#64) 0x748 ∗
       ptsToUninit (spF + 0x12f0#64) 0x30) := by
  rw [split_uninit_off spF 0x160#64 0x2c0#64 0x160 0x1060 0x11c0,
      split_uninit_off spF 0x2c0#64 0x318#64 0x58 0x1008 0x1060,
      split_uninit_off spF 0x318#64 0x370#64 0x58 0xfb0 0x1008,
      split_uninit_off spF 0x370#64 0x388#64 0x18 0xf98 0xfb0,
      split_uninit_off spF 0x388#64 0x790#64 0x408 0xb90 0xf98,
      split_uninit_off spF 0x790#64 0x8f0#64 0x160 0xa30 0xb90,
      split_uninit_off spF 0x8f0#64 0xb50#64 0x260 0x7d0 0xa30,
      split_uninit_off spF 0xb50#64 0xba8#64 0x58 0x778 0x7d0,
      split_uninit_off spF 0xba8#64 0x12f0#64 0x748 0x30 0x778]

theorem bring_to_front (X : SepProp) : X ⊢ emp ∗ X :=
  (emp_sepConj X).symm ▸ Entails.rfl

theorem reaches_forget_front {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {addr : BitVec 64} {bs : List (BitVec 8)} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ptsToUninit addr bs.length ∗ rest) post) :
    Reaches onExit pc (ptsTo addr .full bs ∗ rest) post :=
  Reaches.bupd_left
    (Entails.trans (sepConj_mono_left rest (ptsTo_uninit_of_full addr bs))
      (bupd_frame_r _ rest)) hk

theorem reaches_materialize_front {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (addr : BitVec 64) (len : Nat) {rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (ptsTo addr .full bs ∗ rest) post) :
    Reaches onExit pc (ptsToUninit addr len ∗ rest) post := by
  have h1 := reaches_materialize_4th (onExit := onExit) (pc := pc) (post := post)
    (A := emp) (B := emp) (C := emp) (rest := rest)
    addr len (fun bs hbs => by simpa only [emp_sepConj] using hk bs hbs)
  simpa only [emp_sepConj] using h1

theorem reaches_reloc_front {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {sz : Nat} {P : BitVec 64 → SepProp} {ptr : BitVec 64}
    {rest : SepProp} {post : BitVec 64 → SepProp}
    (hrel : Relocatable sz P) (hbnd : ptr.toNat + sz ≤ 2 ^ 64)
    (hk : ∀ (bs : List (BitVec 8)) (H : SepProp),
      bs.length = sz →
      (∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ P dst) →
      Reaches onExit pc (ptsTo ptr .full bs ∗ H ∗ rest) post) :
    Reaches onExit pc (P ptr ∗ rest) post := by
  have h1 := reaches_reloc_4th (onExit := onExit) (pc := pc) (post := post)
    (A := emp) (B := emp) (C := emp) (rest := rest)
    hrel hbnd (fun bs H hlen hrec => by simpa only [emp_sepConj] using hk bs H hlen hrec)
  simpa only [emp_sepConj] using h1

theorem reaches_spF_props {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d)
    {pc : BitVec 64} {A B rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : 16 ≤ e.spF.toNat → e.spF.toNat % 16 = 0 → e.spF.toNat + 0x1380 < 2 ^ 64 →
      Reaches onExit pc (A ∗ B ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗ rest) post := by
  have hdup : StackBelow (e.rb.sp - 0x1380#64) (recvStackNeed d - 0x1380) ⊢
      ⌜recvStackNeed d - 0x1380 ≤ e.spF.toNat⌝ ∗
        StackBelow (e.rb.sp - 0x1380#64) (recvStackNeed d - 0x1380) := by
    unfold StackBelow RecvEnv.spF
    exact pure_sepConj_elim_left fun h =>
      pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)
  have hframe : RecvFrameSavedOwn e.rb (recvStackNeed d) ⊢
      ⌜recvStackNeed d - 0x1380 ≤ e.spF.toNat⌝ ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) := by
    unfold RecvFrameSavedOwn
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hdup)))))) ?_
    sep_perm
  refine Reaches.mono_pre
    (sepConj_mono_right A (sepConj_mono_right B (sepConj_mono_left rest hframe))) ?_
  refine Reaches.mono_pre (by sep_perm :
    (A ∗ B ∗ (⌜recvStackNeed d - 0x1380 ≤ e.spF.toNat⌝ ∗ RecvFrameSavedOwn e.rb (recvStackNeed d)) ∗ rest) ⊢
    ⌜recvStackNeed d - 0x1380 ≤ e.spF.toNat⌝ ∗ (A ∗ B ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗ rest)) ?_
  refine Reaches.pure_left fun hge => ?_
  have h16 : 16 ≤ e.spF.toNat := by
    unfold recvStackNeed at hge
    have hm : 16 ≤ Nat.max 16 (Nat.max d.deallocSN
      (Nat.max (80 + d.deallocSN)
        (Nat.max d.decodeSN
          (Nat.max d.encSN
            (Nat.max d.initInnerSN
              (Nat.max d.msgDeserSN
                (Nat.max d.statesFromPbSN
                  (Nat.max d.statesRecvSN
                    (Nat.max d.statesIntoPbSN
                      (Nat.max d.chainFromPbSN
                        (Nat.max d.chainNewSN
                          (Nat.max d.chainFromSN
                            (Nat.max d.chainIntoPbSN
                              (Nat.max d.chainAddEpochSN
                                (Nat.max d.chainRecvKeySN
                                  (Nat.max d.dropChainSN
                                    (Nat.max d.dropPbInnerSN
                                      (Nat.max d.dropStatesSN d.dropPqSN)))))))))))))))))) :=
      Nat.le_max_left _ _
    omega
  have hsub : e.spF.toNat = e.rb.sp.toNat - 0x1380 := by
    unfold RecvEnv.spF
    have hf : (0x1380#64 : BitVec 64).toNat = 0x1380 := rfl
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hf]; exact e.hsp_bound), hf]
  have hal : e.spF.toNat % 16 = 0 := by
    have hrb_al := e.hsp; have hrb_ge := e.hsp_bound; omega
  have hbnd : e.spF.toNat + 0x1380 < 2 ^ 64 := by
    have hlt := e.rb.sp.isLt; have hrb_ge := e.hsp_bound; omega
  exact hk h16 hal hbnd

theorem spF_off_ok {spF : BitVec 64} (off sz : Nat)
    (h16 : 16 ≤ spF.toNat) (hal : spF.toNat % 16 = 0) (hbnd : spF.toNat + 0x1380 < 2 ^ 64)
    (hoff8 : off % 8 = 0 := by decide) (hos : off + sz ≤ 0x1380 := by decide) :
    let p := spF + BitVec.ofNat 64 off
    p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ p.toNat + sz ≤ 2 ^ 64 := by
  intro p
  have hoff_lt : off < 2 ^ 64 := by omega
  have hto : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt]
  have hp_to : p.toNat = spF.toNat + off := by
    dsimp only [p]; rw [BitVec.toNat_add, hto, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, by omega, by omega⟩
  intro hz; rw [hz] at hp_to; simp at hp_to; omega

theorem spF_self_ok {spF : BitVec 64} (sz : Nat)
    (h16 : 16 ≤ spF.toNat) (hal : spF.toNat % 16 = 0) (hbnd : spF.toNat + 0x1380 < 2 ^ 64)
    (hsz : sz ≤ 0x1380 := by decide) :
    spF ≠ 0#64 ∧ spF.toNat % 8 = 0 ∧ spF.toNat + sz ≤ 2 ^ 64 := by
  have h := spF_off_ok 0 sz h16 hal hbnd (by decide) (by omega)
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h

theorem reaches_unpack_exists_4th {α : Type} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x : α, Reaches onExit pc (A ∗ B ∗ C ∗ Φ x ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (∃ₛ x : α, Φ x) ∗ rest) post := by
  refine Reaches.mono_pre (by sep_perm :
    (A ∗ B ∗ C ∗ (∃ₛ x : α, Φ x) ∗ rest) ⊢ (∃ₛ x : α, Φ x) ∗ (A ∗ B ∗ C ∗ rest)) ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro x
  exact Reaches.mono_pre (by sep_perm :
    (Φ x ∗ (A ∗ B ∗ C ∗ rest)) ⊢ (A ∗ B ∗ C ∗ Φ x ∗ rest)) (hk x)

theorem reaches_with_pers_3rd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C R P rest : SepProp} [SepPersistent C] {post : BitVec 64 → SepProp}
    (hp : C ⊢ P) (hk : Reaches onExit pc (C ∗ R ∗ P ∗ rest) post) :
    Reaches onExit pc (C ∗ R ∗ rest) post := by
  refine Reaches.mono_pre ?_ hk
  refine Entails.trans (sepConj_mono_left (R ∗ rest) (Entails.of_eq (pers_dup C))) ?_
  refine Entails.trans (by sep_perm : ((C ∗ C) ∗ R ∗ rest) ⊢ (C ∗ R ∗ C ∗ rest)) ?_
  exact sepConj_mono_right C (sepConj_mono_right R (sepConj_mono_left rest hp))

theorem reaches_drop_3rd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C R P rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (C ∗ R ∗ rest) post) :
    Reaches onExit pc (C ∗ R ∗ P ∗ rest) post :=
  Reaches.mono_pre (by sep_cancel) hk

theorem reaches_unpack_budget_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Nat → Nat → Prop} {Body : Nat → Nat → SepProp}
    {post : BitVec 64 → SepProp}
    (hk : ∀ pa' sa' : Nat, P pa' sa' →
      Reaches onExit pc (A ∗ B ∗ C ∗ Body pa' sa' ∗ rest) post) :
    Reaches onExit pc
      (A ∗ B ∗ C ∗ (∃ₛ pa' sa' : Nat, ⌜P pa' sa'⌝ ∗ Body pa' sa') ∗ rest) post := by
  refine reaches_unpack_exists_4th fun pa' => ?_
  refine reaches_unpack_exists_4th fun sa' => ?_
  rw [sepConj_assoc]
  exact reaches_pull_pure_4 (hk pa' sa')

theorem reaches_clamp_budget_4th {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {pc : BitVec 64}
    {A B C Body rest : SepProp} {pa pn sa sn : Nat} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (A ∗ B ∗ C ∗ Body ∗ m.Heap (pa - pn) (sa - sn) ∗ rest) post) :
    Reaches onExit pc
      (A ∗ B ∗ C ∗
        (∃ₛ pa' sa' : Nat,
          ⌜pa - pn ≤ pa' ∧ sa - sn ≤ sa'⌝ ∗ Body ∗ m.Heap pa' sa') ∗
        rest) post := by
  refine reaches_unpack_budget_4th fun pa' sa' ⟨hpa, hsa⟩ => Reaches.mono_pre ?_ hk
  refine Entails.trans (sepConj_mono_right A (sepConj_mono_right B (sepConj_mono_right C
    (sepConj_mono_left rest (sepConj_mono_right Body (m.Heap_mono hpa hsa)))))) ?_
  sep_perm

theorem reaches_clamp_budget2_4th {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {pc : BitVec 64}
    {A B C B1 B2 rest : SepProp} {pa pn sa sn : Nat} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (A ∗ B ∗ C ∗ B1 ∗ B2 ∗ m.Heap (pa - pn) (sa - sn) ∗ rest) post) :
    Reaches onExit pc
      (A ∗ B ∗ C ∗
        (∃ₛ pa' sa' : Nat,
          ⌜pa - pn ≤ pa' ∧ sa - sn ≤ sa'⌝ ∗ B1 ∗ B2 ∗ m.Heap pa' sa') ∗
        rest) post := by
  refine reaches_unpack_budget_4th fun pa' sa' ⟨hpa, hsa⟩ => Reaches.mono_pre ?_ hk
  refine Entails.trans (sepConj_mono_right A (sepConj_mono_right B (sepConj_mono_right C
    (sepConj_mono_left rest (sepConj_mono_right B1
      (sepConj_mono_right B2 (m.Heap_mono hpa hsa))))))) ?_
  sep_perm

theorem reaches_clamp_budget3_4th {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {pc : BitVec 64}
    {A B C B1 B2 B3 rest : SepProp} {pa pn sa sn : Nat} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (A ∗ B ∗ C ∗ B1 ∗ B2 ∗ B3 ∗ m.Heap (pa - pn) (sa - sn) ∗ rest) post) :
    Reaches onExit pc
      (A ∗ B ∗ C ∗
        (∃ₛ pa' sa' : Nat,
          ⌜pa - pn ≤ pa' ∧ sa - sn ≤ sa'⌝ ∗ B1 ∗ B2 ∗ B3 ∗ m.Heap pa' sa') ∗
        rest) post := by
  refine reaches_unpack_budget_4th fun pa' sa' ⟨hpa, hsa⟩ => Reaches.mono_pre ?_ hk
  refine Entails.trans (sepConj_mono_right A (sepConj_mono_right B (sepConj_mono_right C
    (sepConj_mono_left rest (sepConj_mono_right B1
      (sepConj_mono_right B2 (sepConj_mono_right B3 (m.Heap_mono hpa hsa)))))))) ?_
  sep_perm

theorem reaches_clamp_drop_4th {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {pc : BitVec 64}
    {A B C Body rest : SepProp} {pa sa : Nat} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (A ∗ B ∗ C ∗ Body ∗ m.Heap pa sa ∗ rest) post) :
    Reaches onExit pc
      (A ∗ B ∗ C ∗ (∃ₛ pa' : Nat, ⌜pa ≤ pa'⌝ ∗ Body ∗ m.Heap pa' sa) ∗ rest) post := by
  refine reaches_unpack_exists_4th fun pa' => ?_
  rw [sepConj_assoc]
  refine reaches_pull_pure_4 fun hpa => ?_
  refine Reaches.mono_pre ?_ hk
  refine Entails.trans (sepConj_mono_right A (sepConj_mono_right B (sepConj_mono_right C
    (sepConj_mono_left rest (sepConj_mono_right Body (m.Heap_mono hpa (Nat.le_refl sa))))))) ?_
  sep_perm

/-! ## 2. `SpqrByteVecOwn` & `ChainOwn` Word-Level Decomposition & SIMD Splits -/

theorem spqrByteVec_words_front (block : BitVec 64 → Nat → SepProp)
    {onExit : ProcessOutcome → Prop} {pc ptr : BitVec 64} {bs : List (BitVec 8)}
    {rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ (w0 w1 w2 : BitVec 64) (H : SepProp),
      (∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
        (ptsToU64 dst .full w0 ∗ ptsToU64 (dst + 8#64) .full w1 ∗
          ptsToU64 (dst + 16#64) .full w2 ∗ H) ⊢
        SpqrByteVecOwn block dst .full bs) →
      Reaches onExit pc
        (ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗
          ptsToU64 (ptr + 16#64) .full w2 ∗ H ∗ rest) post) :
    Reaches onExit pc (SpqrByteVecOwn block ptr .full bs ∗ rest) post := by
  unfold SpqrByteVecOwn
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro cap
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro bufPtr
  simp only [sepConj_assoc]
  refine Reaches.pure_left fun ⟨_, hlen, hcap, hnz, hbb⟩ => ?_
  exact hk (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 bs.length) _ fun dst hdst => by
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine pure_sepConj_intro_left ⟨hdst, hlen, hcap, hnz, hbb⟩ ?_
    simp only [↓reduceIte]; sep_perm

private def VecDequeHeapOwn (block : BitVec 64 → Nat → SepProp)
    (cap head : Nat) (bufPtr : BitVec 64) (links : List ChainEpoch) : SepProp :=
  if cap = 0 then emp
  else if head + links.length ≤ cap then
    ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (head * 112)) .full links ∗
    ptsToUninit bufPtr (head * 112) ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 ((head + links.length) * 112))
      ((cap - (head + links.length)) * 112) ∗
    block bufPtr (cap * 112)
  else
    let firstLen := cap - head
    let wrapLen := links.length - firstLen
    ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (head * 112)) .full
      (links.take firstLen) ∗
    ChainEpochSliceOwn block bufPtr .full (links.drop firstLen) ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 (wrapLen * 112)) ((head - wrapLen) * 112) ∗
    block bufPtr (cap * 112)

private def ChainTail80Own (block : BitVec 64 → Nat → SepProp)
    (bufPtr : BitVec 64) (head linksLen : Nat) (ch : Chain) (pad : List (BitVec 8))
    (q : BitVec 64) : SepProp :=
  ptsToU64 q .full bufPtr ∗
  ptsToU64 (q + 8#64) .full (BitVec.ofNat 64 head) ∗
  ptsToU64 (q + 0x10#64) .full (BitVec.ofNat 64 linksLen) ∗
  SpqrByteVecOwn block (q + 0x18#64) .full ch.nextRoot ∗
  ptsToU64 (q + 0x30#64) .full ch.currentEpoch ∗
  ptsToU64 (q + 0x38#64) .full ch.sendEpoch ∗
  ptsToU32 (q + 0x40#64) .full ch.params.maxJump ∗
  ptsToU32 (q + 0x44#64) .full ch.params.maxOooKeys ∗
  ptsToU32 (q + 0x48#64) .full ch.dir.toI32 ∗
  ptsTo (q + 0x4c#64) .full pad

private theorem relocatable_chainTail80Own (block : BitVec 64 → Nat → SepProp)
    (bufPtr : BitVec 64) (head linksLen : Nat) (ch : Chain)
    {pad : List (BitVec 8)} (hpad : pad.length = 4) :
    Relocatable 80 (ChainTail80Own block bufPtr head linksLen ch pad) := by
  have h1 := Relocatable.seq (relocatable_ptsToU32 ch.dir.toI32) (relocatable_ptsTo pad hpad)
  have h2 := Relocatable.seq (relocatable_ptsToU32 ch.params.maxOooKeys) h1
  have h3 := Relocatable.seq (relocatable_ptsToU32 ch.params.maxJump) h2
  have h4 := Relocatable.seq (relocatable_ptsToU64 ch.sendEpoch) h3
  have h5 := Relocatable.seq (relocatable_ptsToU64 ch.currentEpoch) h4
  have h6 := Relocatable.seq (relocatable_spqrByteVecOwn block ch.nextRoot) h5
  have h7 := Relocatable.seq (relocatable_ptsToU64 (BitVec.ofNat 64 linksLen)) h6
  have h8 := Relocatable.seq (relocatable_ptsToU64 (BitVec.ofNat 64 head)) h7
  have h9 := Relocatable.seq (relocatable_ptsToU64 bufPtr) h8
  refine Relocatable.congr (fun q _ => ?_) h9
  unfold ChainTail80Own; simp only [BitVec.add_assoc]; exact ⟨Entails.rfl, Entails.rfl⟩

theorem chainOwn_word0_front (block : BitVec 64 → Nat → SepProp)
    {onExit : ProcessOutcome → Prop} {pc ptr : BitVec 64} {ch : Chain}
    {rest : SepProp} {post : BitVec 64 → SepProp}
    (hbnd : ptr.toNat + 0x58 ≤ 2 ^ 64)
    (hk : ∀ (w0 : BitVec 64) (bs80 : List (BitVec 8)) (H : SepProp),
      w0 ≠ vecNoneNicheWord →
      bs80.length = 80 →
      (∀ dst : BitVec 64, dst.toNat + 0x58 ≤ 2 ^ 64 →
        (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bs80 ∗ H) ⊢
          ChainOwn block dst .full ch) →
      Reaches onExit pc
        (ptsToU64 ptr .full w0 ∗ ptsTo (ptr + 8#64) .full bs80 ∗ H ∗ rest) post) :
    Reaches onExit pc (ChainOwn block ptr .full ch ∗ rest) post := by
  have hunpack : ChainOwn block ptr .full ch ⊢
      ∃ₛ pad : List (BitVec 8), ∃ₛ cap : Nat, ∃ₛ head : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜pad.length = 4 ∧ ch.links.length ≤ cap ∧ cap * 112 < 2 ^ 63 ∧
          (cap = 0 → head = 0) ∧ (0 < cap → head < cap) ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 112 ≤ 2 ^ 64⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ChainTail80Own block bufPtr head ch.links.length ch pad (ptr + 8#64) ∗
        VecDequeHeapOwn block cap head bufPtr ch.links := by
    unfold ChainOwn VecDequeChainEpochOwn ChainTail80Own VecDequeHeapOwn
    refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun head => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
    simp only [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, hlen, hcap, hc0, hcpos, hnz, hal, hbb⟩ => ?_
    simp only [↓reduceIte]
    refine Entails.trans ?_ (sepExists_intro _ pad)
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ head)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine pure_sepConj_intro_left ⟨hpad, hlen, hcap, hc0, hcpos, hnz, hal, hbb⟩ ?_
    simp only [BitVec.add_assoc]; sep_perm
  refine Reaches.mono_pre (sepConj_mono_left rest hunpack) ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro pad
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro cap
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro head
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro bufPtr
  simp only [sepConj_assoc]
  refine Reaches.pure_left fun ⟨hpad, hlen, hcap, hc0, hcpos, hnz, hal, hbb⟩ => ?_
  have hw0_ne : BitVec.ofNat 64 cap ≠ vecNoneNicheWord := by
    intro heq
    have hto : (BitVec.ofNat 64 cap).toNat = cap := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [heq] at hto
    have hv : vecNoneNicheWord.toNat = 2 ^ 64 - 1 := by decide
    omega
  have hbnd80 : (ptr + 8#64).toNat + 80 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 8) (n2 := 80) hbnd
  have hrel5 := reaches_reloc_5th (onExit := onExit) (pc := pc) (post := post)
    (A := emp) (B := emp) (C := emp)
    (D := ptsToU64 ptr .full (BitVec.ofNat 64 cap))
    (rest := VecDequeHeapOwn block cap head bufPtr ch.links ∗ rest)
    (relocatable_chainTail80Own block bufPtr head ch.links.length ch hpad) hbnd80
  simp only [emp_sepConj] at hrel5
  refine hrel5 fun bs80 H80 hbs80 hrec80 => ?_
  refine Reaches.mono_pre (by sep_perm :
    (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsTo (ptr + 8#64) .full bs80 ∗
      H80 ∗ VecDequeHeapOwn block cap head bufPtr ch.links ∗ rest) ⊢
    (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsTo (ptr + 8#64) .full bs80 ∗
      (H80 ∗ VecDequeHeapOwn block cap head bufPtr ch.links) ∗ rest)) ?_
  refine hk (BitVec.ofNat 64 cap) bs80 (H80 ∗ VecDequeHeapOwn block cap head bufPtr ch.links)
    hw0_ne hbs80 fun dst hdst => ?_
  have hdst80 : (dst + 8#64).toNat + 80 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 8) (n2 := 80) hdst
  have hdst32 : dst.toNat + 0x20 ≤ 2 ^ 64 := by omega
  refine Entails.trans (by sep_perm :
    (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsTo (dst + 8#64) .full bs80 ∗
      (H80 ∗ VecDequeHeapOwn block cap head bufPtr ch.links)) ⊢
    (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗
      (ptsTo (dst + 8#64) .full bs80 ∗ H80) ∗
      VecDequeHeapOwn block cap head bufPtr ch.links)) ?_
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono_left _ (hrec80 (dst + 8#64) hdst80))) ?_
  unfold ChainOwn VecDequeChainEpochOwn ChainTail80Own VecDequeHeapOwn
  simp only [↓reduceIte, BitVec.add_assoc]
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left ⟨hdst, hpad⟩ ?_
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ cap))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ head))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ bufPtr))
  refine Entails.trans ?_ (sepConj_mono_left _
    (pure_sepConj_intro_left ⟨hdst32, hlen, hcap, hc0, hcpos, hnz, hal, hbb⟩ Entails.rfl))
  sep_perm

theorem ptsTo_48_split_zero (b : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 48) :
    ptsTo b .full bs =
      (ptsTo b .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (b + 0x10#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (b + 0x20#64) .full (leBytes128 (word128OfBytesLE bs 32))) := by
  have hs := ptsTo_48_split_add b 0#64 h
  simpa only [BitVec.add_zero, BitVec.zero_add] using hs

theorem ptsTo_80_chain_split (b o o10 o18 o28 o38 o48 : BitVec 64) {bs : List (BitVec 8)}
    (h : bs.length = 80)
    (h10 : o + 0x10#64 = o10 := by decide)
    (h18 : o + 0x18#64 = o18 := by decide)
    (h28 : o + 0x28#64 = o28 := by decide)
    (h38 : o + 0x38#64 = o38 := by decide)
    (h48 : o + 0x48#64 = o48 := by decide) :
    ptsTo (b + o) .full bs =
      (ptsTo (b + o) .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (b + o10) .full (leBytes64 (word64OfBytesLE bs 16)) ∗
       ptsTo (b + o18) .full (leBytes128 (word128OfBytesLE (bs.drop 24) 0)) ∗
       ptsTo (b + o28) .full (leBytes128 (word128OfBytesLE (bs.drop 24) 16)) ∗
       ptsTo (b + o38) .full (leBytes128 (word128OfBytesLE (bs.drop 24) 32)) ∗
       ptsTo (b + o48) .full (leBytes64 (word64OfBytesLE (bs.drop 24) 48))) := by
  rw [ptsTo_split_16 (b + o) .full bs (by omega) (by omega)]
  have ha10 : (b + o) + 16#64 = b + o10 := by rw [BitVec.add_assoc, h10]
  rw [ha10]
  have hd16 : bs.drop 16 = leBytes64 (word64OfBytesLE bs 16) ++ bs.drop 24 := by
    rw [leBytes64_word64OfBytesLE (by omega),
        show bs.drop 24 = (bs.drop 16).drop 8 by rw [List.drop_drop], List.take_append_drop]
  have hd24 : (bs.drop 24).length = 56 := by simp [h]
  have hsplit64 : ptsTo (b + o10) .full (bs.drop 16) =
      (ptsTo (b + o10) .full (leBytes64 (word64OfBytesLE bs 16)) ∗
       ptsTo (b + o18) .full (bs.drop 24)) := by
    conv_lhs => rw [hd16]
    have hl8 : (leBytes64 (word64OfBytesLE bs 16)).length = 8 := rfl
    rw [ptsTo_append (by omega), hl8]
    have ha18 : (b + o10) + 8#64 = b + o18 := by
      subst h10 h18; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    rw [ha18]
  rw [hsplit64, ptsTo_56_split_add b o18 hd24]
  have ha28 : o18 + 16#64 = o28 := by subst h18 h28; rw [BitVec.add_assoc]; rfl
  have ha38 : o18 + 32#64 = o38 := by subst h18 h38; rw [BitVec.add_assoc]; rfl
  have ha48 : o18 + 48#64 = o48 := by subst h18 h48; rw [BitVec.add_assoc]; rfl
  rw [ha28, ha38, ha48]

theorem ptsTo_224_split_add (b o : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 224) :
    ptsTo (b + o) .full bs =
      (ptsTo (b + o) .full (leBytes128 (word128OfBytesLE (bs.take 128) 0)) ∗
       ptsTo (b + (o + 0x10#64)) .full (leBytes128 (word128OfBytesLE (bs.take 128) 16)) ∗
       ptsTo (b + (o + 0x20#64)) .full (leBytes128 (word128OfBytesLE (bs.take 128) 32)) ∗
       ptsTo (b + (o + 0x30#64)) .full (leBytes128 (word128OfBytesLE (bs.take 128) 48)) ∗
       ptsTo (b + (o + 0x40#64)) .full (leBytes128 (word128OfBytesLE (bs.take 128) 64)) ∗
       ptsTo (b + (o + 0x50#64)) .full (leBytes128 (word128OfBytesLE (bs.take 128) 80)) ∗
       ptsTo (b + (o + 0x60#64)) .full (leBytes128 (word128OfBytesLE (bs.take 128) 96)) ∗
       ptsTo (b + (o + 0x70#64)) .full (leBytes128 (word128OfBytesLE (bs.take 128) 112)) ∗
       ptsTo (b + (o + 0x80#64)) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 80) 0)) ∗
       ptsTo (b + (o + 0x90#64)) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 80) 16)) ∗
       ptsTo (b + (o + 0xa0#64)) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 80) 32)) ∗
       ptsTo (b + (o + 0xb0#64)) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 80) 48)) ∗
       ptsTo (b + (o + 0xc0#64)) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 80) 64)) ∗
       ptsTo (b + (o + 0xd0#64)) .full (leBytes128 (word128OfBytesLE (bs.drop 208) 0))) := by
  have hcat1 : bs = bs.take 128 ++ bs.drop 128 := (List.take_append_drop 128 bs).symm
  have ht128 : (bs.take 128).length = 128 := by simp [h]
  have hd128 : (bs.drop 128).length = 96 := by simp [h]
  have hcat2 : bs.drop 128 = (bs.drop 128).take 80 ++ bs.drop 208 := by
    rw [show bs.drop 208 = (bs.drop 128).drop 80 by rw [List.drop_drop], List.take_append_drop]
  have ht80 : ((bs.drop 128).take 80).length = 80 := by simp [h]
  have hd208 : (bs.drop 208).length = 16 := by simp [h]
  conv_lhs => rw [hcat1]
  rw [ptsTo_append (by omega), ht128]
  have ha80 : (b + o) + 128#64 = b + (o + 0x80#64) := by rw [BitVec.add_assoc]
  rw [ha80, ptsTo_128_split_add b o ht128]
  have h96 : ptsTo (b + (o + 0x80#64)) .full (bs.drop 128) =
      (ptsTo (b + (o + 0x80#64)) .full ((bs.drop 128).take 80) ∗
       ptsTo (b + (o + 0xd0#64)) .full (leBytes128 (word128OfBytesLE (bs.drop 208) 0))) := by
    conv_lhs => rw [hcat2]
    rw [ptsTo_append (by omega), ht80]
    have had0 : (b + (o + 0x80#64)) + 80#64 = b + (o + 0xd0#64) := by
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    have heq16 : bs.drop 208 = leBytes128 (word128OfBytesLE (bs.drop 208) 0) := by
      rw [leBytes128_word128OfBytesLE (by omega)]
      simp [hd208]
    rw [had0, ← heq16]
  rw [h96, ptsTo_80_split_add b (o + 0x80#64) ht80]
  have c90 : (0x80#64 : BitVec 64) + 16#64 = 0x90#64 := rfl
  have ca0 : (0x80#64 : BitVec 64) + 32#64 = 0xa0#64 := rfl
  have cb0 : (0x80#64 : BitVec 64) + 48#64 = 0xb0#64 := rfl
  have cc0 : (0x80#64 : BitVec 64) + 64#64 = 0xc0#64 := rfl
  simp only [BitVec.add_assoc, c90, ca0, cb0, cc0, sepConj_assoc]

/-! ## 3. Error Packing & Decoded `authKey` Size Bound -/

theorem pack_spqrError_tag (errPtr : BitVec 64) (err : Error) (tail23 : List (BitVec 8))
    (hbnd : errPtr.toNat + 0x18 ≤ 2 ^ 64)
    (htail : tail23.length = 23)
    (htag_only : match err with
      | .stateDecode | .chainNotAvailable => True
      | _ => False) :
    (ptsTo errPtr .full [spqrErrorTag err] ∗ ptsTo (errPtr + 1#64) .full tail23) ⊢
      SpqrErrorOwn errPtr .full err := by
  have hjoin :
      (ptsTo errPtr .full [spqrErrorTag err] ∗ ptsTo (errPtr + 1#64) .full tail23) =
      ptsTo errPtr .full (spqrErrorTag err :: tail23) :=
    (ptsTo_append (addr := errPtr) (bs1 := [spqrErrorTag err]) (bs2 := tail23)
      (by rw [List.length_singleton, htail]; decide)).symm
  rw [hjoin]; unfold SpqrErrorOwn
  refine Entails.trans ?_ (sepExists_intro _ (spqrErrorTag err :: tail23))
  cases err <;> dsimp only at htag_only ⊢ <;> try contradiction
  all_goals
    refine pure_sepConj_intro_left ⟨hbnd, ⟨by simp [htail], rfl, trivial⟩⟩ ?_
    sep_cancel

theorem pack_recvResult_err_own (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (err : Error) (resTail : List (BitVec 8))
    (hsret_bnd : sretPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hresTail : resTail.length = 16) :
    (ptsToU64 sretPtr .full vecNoneNicheWord ∗
      SpqrErrorOwn (sretPtr + 8#64) .full err ∗
      ptsTo (sretPtr + 0x20#64) .full resTail) ⊢
    RecvResultOwn block sretPtr .full (.error (.err err)) := by
  unfold RecvResultOwn
  refine Entails.trans ?_ (sepExists_intro _ resTail)
  refine pure_sepConj_intro_left ⟨hsret_bnd, hresTail⟩ ?_
  sep_cancel

theorem decodeState_vn_authKey_lt62 {F : ShaCompress} {K : MlKem}
    {stateBs : List (BitVec 8)} {pre : PqRatchetStatePB V1State} {vn : VersionNegotiationPB}
    (hs : stateBs.length < 2 ^ 32)
    (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = some vn) :
    vn.authKey.length < 2 ^ 62 := by
  have hraw := decodeState_spqrDeps_raw_le hdec
  unfold rawPqState pbToPqRatchetState at hraw
  rw [hvn] at hraw
  dsimp only [optRaw, rawVN] at hraw
  omega

end LibsignalBinary.Proofs.Spqr.TopApiNegotiateBase
