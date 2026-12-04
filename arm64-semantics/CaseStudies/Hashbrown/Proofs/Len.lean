/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.MapSpecs

/-!
# Machine Verification of `hashbrown_len` (`CaseStudies.Hashbrown.Proofs.Len`)

Verifies the 2-instruction `hashbrown_len(&map)` entry point (`ldr x0, [x0, #0x18]; ret`) against
`hbLenSpec`.
-/

set_option autoImplicit false

@[expose] public section

namespace CaseStudies.Hashbrown

open Arm64 Arm64.Process Carbon Carbon.ObjLink
open CaseStudies.Hashbrown.Pure

private theorem items_eq_ofNat_map_length {entries : List BucketEntry}
    {growthLeft : Nat} {items : BitVec 64} {m : CliMap}
    (hinv : SwissTableInv entries growthLeft items.toNat)
    (href : RefinesAssocMap entries m) :
    items = BitVec.ofNat 64 m.length := by
  have hcnt : items.toNat = entries.countP BucketEntry.isFull := by
    rcases hinv with ⟨rfl, _, h0⟩ | ⟨_, _, _, _, hitems, _⟩
    · simp [h0]
    · exact hitems
  have hlen : items.toNat = m.length := hcnt.trans href.2.1
  rw [← hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Atom-level contract for `hbLenAtom` (`hashbrown_len`). -/
theorem hb_len_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hcode : ctx ⊢ CodeAtomLoaded hbLenAtom pl) :
    AbiCallOk onExit (pl.atomAddr hbLenAtom.id) ctx (hbLenSpec block mapPtr entries m) := by
  refine AbiCallOk.mono_ctx hcode ?_
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [hbLenSpec]
  unfold U64MapOwn
  have hpure1 :
      (CodeAtomLoaded hbLenAtom pl ∗
        regsOwn rb ∗
        StackBelow rb.sp 0 ∗
        (⌜rb.x0 = mapPtr⌝ ∗
          ∃ₛ h : RawMapHdr,
            ⌜mapPtr ≠ 0#64 ∧
              mapPtr.toNat % 8 = 0 ∧
              mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
              SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
              RefinesAssocMap entries m⌝ ∗
            rawMapHdrOwn mapPtr .full h ∗
            TableBackingOwn block h entries)) =
      (⌜rb.x0 = mapPtr⌝ ∗
        (∃ₛ h : RawMapHdr,
          ⌜mapPtr ≠ 0#64 ∧
            mapPtr.toNat % 8 = 0 ∧
            mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
            SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
            RefinesAssocMap entries m⌝ ∗
          (CodeAtomLoaded hbLenAtom pl ∗
            regsOwn rb ∗
            StackBelow rb.sp 0 ∗
            rawMapHdrOwn mapPtr .full h ∗
            TableBackingOwn block h entries))) := by
    have h1 :
        (CodeAtomLoaded hbLenAtom pl ∗
          regsOwn rb ∗
          StackBelow rb.sp 0 ∗
          (⌜rb.x0 = mapPtr⌝ ∗
            ∃ₛ h : RawMapHdr,
              ⌜mapPtr ≠ 0#64 ∧
                mapPtr.toNat % 8 = 0 ∧
                mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
                SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
                RefinesAssocMap entries m⌝ ∗
              rawMapHdrOwn mapPtr .full h ∗
              TableBackingOwn block h entries)) =
        (⌜rb.x0 = mapPtr⌝ ∗
          ((CodeAtomLoaded hbLenAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp 0) ∗
            ∃ₛ h : RawMapHdr,
              ⌜mapPtr ≠ 0#64 ∧
                mapPtr.toNat % 8 = 0 ∧
                mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
                SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
                RefinesAssocMap entries m⌝ ∗
              rawMapHdrOwn mapPtr .full h ∗
              TableBackingOwn block h entries)) := by ac_rfl
    rw [h1, sepExists_sepConj_right]
    congr 1
    apply sepExists_congr; intro h
    ac_rfl
  rw [hpure1]
  refine Reaches.pure_left fun hx0 => ?_
  refine Reaches.exists_left fun h => ?_
  refine Reaches.pure_left fun ⟨hmap_ne, hmap_al, hmap_bnd, hinv, href⟩ => ?_
  have hrb : rb = { rb with x0 := mapPtr } := by
    cases rb; simp at hx0; subst hx0; rfl
  have hitems_eq := items_eq_ofNat_map_length hinv href
  refine Reaches.mono_post
    (post' := fun pc' =>
      ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved { rb with x0 := mapPtr } rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp 0 ∗
          ⌜rb'.x0 = BitVec.ofNat 64 m.length⌝ ∗
          ptsToU64 mapPtr .full h.ctrl ∗
          ptsToU64 (mapPtr + 8#64) .full h.bucketMask ∗
          ptsToU64 (mapPtr + 16#64) .full h.growthLeft ∗
          ptsToU64 (mapPtr + 24#64) .full h.items ∗
          TableBackingOwn block h entries)
    ?_ ?_
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    have hcs : CalleeSavedPreserved { rb with x0 := mapPtr } rb' = CalleeSavedPreserved rb rb' := by
      rw [← hrb]
    rw [hcs]
    have hfold :
        (⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp 0 ∗
          ⌜rb'.x0 = BitVec.ofNat 64 m.length⌝ ∗
          ptsToU64 mapPtr .full h.ctrl ∗
          ptsToU64 (mapPtr + 8#64) .full h.bucketMask ∗
          ptsToU64 (mapPtr + 16#64) .full h.growthLeft ∗
          ptsToU64 (mapPtr + 24#64) .full h.items ∗
          TableBackingOwn block h entries) =
        (⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp 0 ∗
          ⌜rb'.x0 = BitVec.ofNat 64 m.length⌝ ∗
          (rawMapHdrOwn mapPtr .full h ∗ TableBackingOwn block h entries)) := by
      unfold rawMapHdrOwn; ac_rfl
    rw [hfold]
    refine Entails.trans ?_
      (sepConj_mono_right _
        (sepConj_mono_right _
          (sepConj_mono_right _
            (sepConj_mono_right _
              (sepExists_intro (Φ := fun h' =>
                ⌜mapPtr ≠ 0#64 ∧
                  mapPtr.toNat % 8 = 0 ∧
                  mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
                  SwissTableInv entries h'.growthLeft.toNat h'.items.toNat ∧
                  RefinesAssocMap entries m⌝ ∗
                rawMapHdrOwn mapPtr .full h' ∗
                TableBackingOwn block h' entries) h)))))
    refine Entails.trans ?_
      (sepConj_mono_right _
        (sepConj_mono_right _
          (sepConj_mono_right _
            (sepConj_mono_right _
              (pure_sepConj_intro_left ⟨hmap_ne, hmap_al, hmap_bnd, hinv, href⟩ Entails.rfl)))))
    exact Entails.of_eq (by ac_rfl)
  · conv => arg 3; rw [hrb]
    unfold rawMapHdrOwn
    have h24_lt : mapPtr.toNat + 24 < 2 ^ 64 := by omega
    have h24_al : (mapPtr + 24#64).toNat % 8 = 0 := by
      rw [BitVec.toNat_add]
      have h24 : (24#64 : BitVec 64).toNat = 24 := by decide
      rw [h24, Nat.mod_eq_of_lt h24_lt]
      omega
    have h24_bnd : (mapPtr + 24#64).toNat + 8 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add]
      have h24 : (24#64 : BitVec 64).toNat = 24 := by decide
      rw [h24, Nat.mod_eq_of_lt h24_lt]
      omega
    sym_steps
    rw [hitems_eq]
    sym_ret

/-- Symbol-level contract for `hashbrown_len` matching `HashbrownMapOps.len_ok`. -/
@[fn_spec "hashbrown_len"]
theorem hb_len_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hpl : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbLenAtom pl) :
    AbiCallOk onExit (pl.symAddr "hashbrown_len") ctx (hbLenSpec block mapPtr entries m) := by
  rw [hpl.sym_hb_len]
  exact hb_len_atom_ok block mapPtr entries m hcode

end CaseStudies.Hashbrown

end
