/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.MapSpecs

/-!
# Machine Verification of `hashbrown_new` (`CaseStudies.Hashbrown.Proofs.New`)

Verifies `hashbrown_new()` (`x8 = mapPtr`): loads the 32-byte static empty-map template from
`hbNewTemplateDataAtom` (`{ ctrl = hbEmptyCtrlDataAtom, bucket_mask = 0, growth_left = 0, items = 0 }`)
via `adrp+add x9` (or linker-relaxed `nop+adr`), `ldp q0, q1, [x9]`, `stp q0, q1, [x8]`, `ret`,
establishing `U64MapOwn block mapPtr [] []`.
-/

set_option autoImplicit false

@[expose] public section

namespace CaseStudies.Hashbrown

open Arm64 Arm64.Process Carbon Carbon.ObjLink
open CaseStudies.Hashbrown.Pure

private abbrev newTemplateBytes (pl : LinkPlacement) : List (BitVec 8) :=
  leBytes64 (pl.atomAddr hbEmptyCtrlDataAtom.id) ++ List.replicate 24 0#8

private theorem newTemplate_tail_zeros (pl : LinkPlacement) :
    ∀ (n : Nat) (fuel off : Nat) (xs : List (BitVec 8)),
      n + off = 32 →
      8 ≤ off →
      n ≤ fuel →
      xs.length = n →
      dataAtomRealizesBytes hbNewTemplateDataAtom pl (pl.atomAddr hbNewTemplateDataAtom.id)
        fuel off (List.replicate n 0#8) xs = true →
      xs = List.replicate n 0#8
  | 0, _, _, xs, _, _, _, hlen, _ => List.eq_nil_of_length_eq_zero hlen
  | n + 1, 0, _, _, _, _, hfuel, _, _ => by omega
  | n + 1, fuel + 1, off, [], _, _, _, hlen, _ => by simp at hlen
  | n + 1, fuel + 1, off, b :: xs', hsum, hoff8, hfuel, hlen, hloop => by
    unfold dataAtomRealizesBytes at hloop
    have hnge : ¬ (off ≥ hbNewTemplateDataAtom.size) := by
      change ¬ (off ≥ 32); omega
    have hnone : relocSiteAt hbNewTemplateDataAtom.relocs off = none := by
      unfold hbNewTemplateDataAtom lanon_b95e6117cdb27b44b433125271dada84_1Atom relocSiteAt
      dsimp [List.find?]
      have hne : ((0 : Nat) == off) = false := beq_false_of_ne (by omega)
      rw [hne]
    simp only [hnge, ↓reduceIte, hnone, List.replicate_succ, List.headD_cons, List.tail_cons,
      Bool.and_eq_true, beq_iff_eq] at hloop
    obtain ⟨rfl, hrest⟩ := hloop
    congr 1
    exact newTemplate_tail_zeros pl n fuel (off + 1) xs' (by omega) (by omega) (by omega)
      (by simp at hlen; exact hlen) hrest

private theorem hbNewTemplateDataAtom_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded hbNewTemplateDataAtom pl ⊢
      ptsTo (pl.atomAddr hbNewTemplateDataAtom.id) .discarded (newTemplateBytes pl) := by
  unfold RODataAtomLoaded
  apply sepExists_elim; intro slice
  apply pure_sepConj_elim_left; intro hreal
  unfold dataAtomRealizesSlice at hreal
  simp only [Bool.and_eq_true, and_assoc, beq_iff_eq] at hreal
  obtain ⟨hlen, _, _, hbytes⟩ := hreal
  change slice.length = 32 at hlen
  change dataAtomRealizesBytes hbNewTemplateDataAtom pl
    (pl.atomAddr hbNewTemplateDataAtom.id) 32 0 hbNewTemplateDataAtom.bytes slice = true at hbytes
  unfold dataAtomRealizesBytes at hbytes
  have hnge0 : ¬ ((0 : Nat) ≥ hbNewTemplateDataAtom.size) := by decide
  have hrel0 : relocSiteAt hbNewTemplateDataAtom.relocs 0 =
      some { offset := 0, kind := .abs64, target := .atom hbEmptyCtrlDataAtom.id 0, addend := 0 } :=
    rfl
  simp only [hnge0, ↓reduceIte, hrel0, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
    Bool.and_eq_true, beq_iff_eq] at hbytes
  obtain ⟨⟨_, htake8⟩, htail⟩ := hbytes
  have hdrop_atom : hbNewTemplateDataAtom.bytes.drop 8 = List.replicate 24 0#8 := rfl
  rw [hdrop_atom] at htail
  have hdrop8 : slice.drop 8 = List.replicate 24 0#8 :=
    newTemplate_tail_zeros pl 24 31 8 (slice.drop 8) (by omega) (by omega) (by omega)
      (by simp [hlen]) htail
  have hslice_eq : slice = newTemplateBytes pl := by
    rw [← List.take_append_drop 8 slice, htake8, hdrop8]
    simp [newTemplateBytes]
  rw [hslice_eq]
  exact Entails.rfl

private theorem hbEmptyCtrlDataAtom_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded hbEmptyCtrlDataAtom pl ⊢
      ptsTo (pl.atomAddr hbEmptyCtrlDataAtom.id) .discarded (List.replicate 8 TAG_EMPTY) := by
  have heq : hbEmptyCtrlDataAtom.bytes = List.replicate 8 TAG_EMPTY := rfl
  rw [← heq]
  exact roDataAtomLoaded_noRelocs (atom := hbEmptyCtrlDataAtom) (pl := pl)

private theorem ptsTo_newTemplate_to_rawMapHdrOwn (pl : LinkPlacement) (mapPtr : BitVec 64) :
    ptsTo mapPtr .full (newTemplateBytes pl) ⊢
      rawMapHdrOwn mapPtr .full
        { ctrl := pl.atomAddr hbEmptyCtrlDataAtom.id
          bucketMask := 0#64
          growthLeft := 0#64
          items := 0#64 } := by
  unfold newTemplateBytes rawMapHdrOwn ptsToU64
  dsimp only
  have hz24 : List.replicate 24 (0#8 : BitVec 8) =
      leBytes64 0#64 ++ (leBytes64 0#64 ++ leBytes64 0#64) := by decide
  rw [hz24]
  rw [ptsTo_append (by simp)]
  rw [ptsTo_append (by simp)]
  rw [ptsTo_append (by simp)]
  have h8 : (leBytes64 (pl.atomAddr hbEmptyCtrlDataAtom.id)).length = 8 := by simp
  have h8z : (leBytes64 0#64).length = 8 := by simp
  rw [h8, h8z]
  have ha16 : (mapPtr + 8#64) + 8#64 = mapPtr + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha24 : (mapPtr + 16#64) + 8#64 = mapPtr + 24#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [ha16, ha24]
  exact Entails.of_eq (by ac_rfl)

private theorem simd_qpair_roundtrip {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
      Carbon.Pure.leBytes128_word128OfBytesLE (by omega)]
  simp only [List.drop_zero]
  have hdrop : (bs.drop 16).take 16 = bs.drop 16 :=
    List.take_of_length_le (by simp [hlen])
  rw [hdrop, List.take_append_drop]

private theorem swissTableInv_nil : SwissTableInv [] 0 0 :=
  Or.inl ⟨rfl, rfl, rfl⟩

private theorem refinesAssocMap_nil : RefinesAssocMap [] [] := by
  refine ⟨List.Pairwise.nil, rfl, ?_⟩
  intro k v
  constructor
  · intro h; simp [assocLookup] at h
  · rintro ⟨idx, h⟩; simp at h

/-- Atom-level contract for `hbNewAtom` (`hashbrown_new`). -/
theorem hb_new_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (hpl : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbNewAtom pl)
    (htmpl : ctx ⊢ RODataAtomLoaded hbNewTemplateDataAtom pl)
    (hempty : ctx ⊢ RODataAtomLoaded hbEmptyCtrlDataAtom pl) :
    AbiCallOk onExit (pl.atomAddr hbNewAtom.id) ctx (hbNewSpec block mapPtr) := by
  have hctx_bundle :
      ctx ⊢ CodeAtomLoaded hbNewAtom pl ∗
        ptsTo (pl.atomAddr hbNewTemplateDataAtom.id) .discarded (newTemplateBytes pl) ∗
        ptsTo (pl.atomAddr hbEmptyCtrlDataAtom.id) .discarded (List.replicate 8 TAG_EMPTY) := by
    have h1 := Entails.trans htmpl (hbNewTemplateDataAtom_ptsTo pl)
    have h2 := Entails.trans hempty (hbEmptyCtrlDataAtom_ptsTo pl)
    have hdup1 : ctx ⊢ ctx ∗ (ctx ∗ ctx) := by sep_cancel
    exact Entails.trans hdup1 (sepConj_mono hcode (sepConj_mono h1 h2))
  refine AbiCallOk.mono_ctx hctx_bundle ?_
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [hbNewSpec]
  have hpure1 :
      ((CodeAtomLoaded hbNewAtom pl ∗
          ptsTo (pl.atomAddr hbNewTemplateDataAtom.id) .discarded (newTemplateBytes pl) ∗
          ptsTo (pl.atomAddr hbEmptyCtrlDataAtom.id) .discarded (List.replicate 8 TAG_EMPTY)) ∗
        regsOwn rb ∗
        StackBelow rb.sp 0 ∗
        (⌜rb.x8 = mapPtr ∧ mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
          ptsToUninit mapPtr 32)) =
      (⌜rb.x8 = mapPtr ∧ mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
        (CodeAtomLoaded hbNewAtom pl ∗
          regsOwn rb ∗
          StackBelow rb.sp 0 ∗
          ptsTo (pl.atomAddr hbNewTemplateDataAtom.id) .discarded (newTemplateBytes pl) ∗
          ptsTo (pl.atomAddr hbEmptyCtrlDataAtom.id) .discarded (List.replicate 8 TAG_EMPTY) ∗
          ptsToUninit mapPtr 32)) := by ac_rfl
  rw [hpure1]
  refine Reaches.pure_left fun ⟨hx8, hmap_ne, hmap_al, hmap_bnd⟩ => ?_
  have hrb : rb = { rb with x8 := mapPtr } := by
    cases rb; simp at hx8; subst hx8; rfl
  let h0 : RawMapHdr :=
    { ctrl := pl.atomAddr hbEmptyCtrlDataAtom.id
      bucketMask := 0#64
      growthLeft := 0#64
      items := 0#64 }
  refine Reaches.mono_post
    (post' := fun pc' =>
      ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved { rb with x8 := mapPtr } rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp 0 ∗
          ptsTo mapPtr .full (newTemplateBytes pl) ∗
          ptsTo (pl.atomAddr hbEmptyCtrlDataAtom.id) .discarded (List.replicate 8 TAG_EMPTY))
    ?_ ?_
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    have hcs : CalleeSavedPreserved { rb with x8 := mapPtr } rb' = CalleeSavedPreserved rb rb' := by
      rw [← hrb]
    rw [hcs]
    unfold U64MapOwn
    have hhdr := ptsTo_newTemplate_to_rawMapHdrOwn pl mapPtr
    refine Entails.trans
      (sepConj_mono_right _
        (sepConj_mono_right _
          (sepConj_mono_right _
            (sepConj_mono_left _ hhdr)))) ?_
    refine Entails.trans ?_
      (sepConj_mono_right _
        (sepConj_mono_right _
          (sepConj_mono_right _
            (sepExists_intro (Φ := fun h' =>
              ⌜mapPtr ≠ 0#64 ∧
                mapPtr.toNat % 8 = 0 ∧
                mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
                SwissTableInv [] h'.growthLeft.toNat h'.items.toNat ∧
                RefinesAssocMap [] []⌝ ∗
              rawMapHdrOwn mapPtr .full h' ∗
              TableBackingOwn block h' []) h0))))
    dsimp only [h0, TableBackingOwn, List.isEmpty_nil, ite_true]
    have hp_hdr :
        mapPtr ≠ 0#64 ∧
        mapPtr.toNat % 8 = 0 ∧
        mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
        SwissTableInv [] (0#64 : BitVec 64).toNat (0#64 : BitVec 64).toNat ∧
        RefinesAssocMap [] [] :=
      ⟨hmap_ne, hmap_al, hmap_bnd, swissTableInv_nil, refinesAssocMap_nil⟩
    have hp_back :
        ([] : List BucketEntry) = [] ∧
        (0#64 : BitVec 64) = 0#64 ∧
        (0#64 : BitVec 64) = 0#64 ∧
        (0#64 : BitVec 64) = 0#64 ∧
        pl.atomAddr hbEmptyCtrlDataAtom.id ≠ 0#64 ∧
        (pl.atomAddr hbEmptyCtrlDataAtom.id).toNat % 8 = 0 ∧
        (pl.atomAddr hbEmptyCtrlDataAtom.id).toNat + 8 ≤ 2 ^ 64 :=
      ⟨rfl, rfl, rfl, rfl, hpl.empty_ctrl_nonnull, hpl.empty_ctrl_align, hpl.empty_ctrl_bound⟩
    refine Entails.trans ?_
      (sepConj_mono_right _
        (sepConj_mono_right _
          (sepConj_mono_right _
            (pure_sepConj_intro_left hp_hdr
              (sepConj_mono_right _ (pure_sepConj_intro_left hp_back Entails.rfl))))))
    exact Entails.of_eq (by ac_rfl)
  · conv => arg 3; rw [hrb]
    have hlen32 : (newTemplateBytes pl).length = 32 := by simp [newTemplateBytes]
    have _htmpl_al := hpl.new_tmpl_align
    have _htmpl_bnd := hpl.new_tmpl_bound
    sym_steps
    rw [simd_qpair_roundtrip hlen32]
    sym_ret

/-- Symbol-level contract for `hashbrown_new` matching `HashbrownMapOps.new_ok`. -/
@[fn_spec "hashbrown_new"]
theorem hb_new_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (hpl : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbNewAtom pl)
    (htmpl : ctx ⊢ RODataAtomLoaded hbNewTemplateDataAtom pl)
    (hempty : ctx ⊢ RODataAtomLoaded hbEmptyCtrlDataAtom pl) :
    AbiCallOk onExit (pl.symAddr "hashbrown_new") ctx (hbNewSpec block mapPtr) := by
  rw [hpl.sym_hb_new]
  exact hb_new_atom_ok block mapPtr hpl hcode htmpl hempty

end CaseStudies.Hashbrown

end
