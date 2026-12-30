/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.MapSpecs
import ProofLib.Arm64.V5
import CaseStudies.Hashbrown.Generated.NewDecomp

/-!
# Machine Verification of `hashbrown_new` (`CaseStudies.Hashbrown.Proofs.V2.New`)

Verifies `hashbrown_new()` (`x8 = mapPtr`): loads the 32-byte static empty-map template from
`hbNewTemplateDataAtom` (`{ ctrl = hbEmptyCtrlDataAtom, bucket_mask = 0, growth_left = 0, items = 0 }`)
via `adrp+add x9` (or linker-relaxed `nop+adr`), `ldp q0, q1, [x9]`, `stp q0, q1, [x8]`, `ret`,
establishing `U64MapOwn block mapPtr [] []` via ProofLib V5 (`ProofLib.Arm64.V5`).
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V2

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open CaseStudies.Hashbrown.Pure CaseStudies.Hashbrown.Generated.NewDecomp

/-! ## 1. ROData Template & Pure Invariants -/

private abbrev hbNewTemplateLo (pl : LinkPlacement) : List (BitVec 8) :=
  leBytes64 (pl.atomAddr hbEmptyCtrlDataAtom.id) ++ leBytes64 0#64

private abbrev hbNewTemplateHi : List (BitVec 8) :=
  leBytes64 0#64 ++ leBytes64 0#64

private theorem hbNewTemplate_realize_eq (pl : LinkPlacement) :
    realizeRODataBytes hbNewTemplateDataAtom pl =
      hbNewTemplateLo pl ++ hbNewTemplateHi := by
  have hraw :
      realizeRODataBytes hbNewTemplateDataAtom pl =
        leBytes64 (pl.resolveTarget (.atom hbEmptyCtrlDataAtom.id 0) 0) ++
          (leBytes64 0#64 ++ (leBytes64 0#64 ++ leBytes64 0#64)) := rfl
  rw [hraw]
  have hz : BitVec.ofInt 64 0 = 0#64 := rfl
  simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hz, BitVec.add_zero,
    hbNewTemplateLo, hbNewTemplateHi, List.append_assoc]

private theorem hbNewTemplateLo_rt (pl : LinkPlacement) :
    leBytes128 (word128OfBytesLE (hbNewTemplateLo pl) 0) = hbNewTemplateLo pl := by
  have h16 : (hbNewTemplateLo pl).length = 16 := by simp [hbNewTemplateLo]
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

private theorem hbNewTemplateHi_rt : leBytes128 0#128 = hbNewTemplateHi := by decide

private theorem hbNewTemplate_ptsTo_pair (pl : LinkPlacement) :
    RODataAtomLoaded hbNewTemplateDataAtom pl ⊢
      ptsToU128 (pl.atomAddr hbNewTemplateDataAtom.id) .discarded
        (word128OfBytesLE (hbNewTemplateLo pl) 0) ∗
      ptsToU128 (pl.atomAddr hbNewTemplateDataAtom.id + 16#64) .discarded 0#128 := by
  refine Entails.trans (roDataAtomLoaded_realizes_bytes hbNewTemplateDataAtom pl) ?_
  rw [hbNewTemplate_realize_eq pl, ptsTo_append (by simp [hbNewTemplateLo, hbNewTemplateHi])]
  have h16 : (hbNewTemplateLo pl).length = 16 := by simp [hbNewTemplateLo]
  dsimp only [ptsToU128]
  rw [h16, hbNewTemplateLo_rt pl, hbNewTemplateHi_rt]
  exact Entails.rfl

private theorem hbEmptyCtrlDataAtom_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded hbEmptyCtrlDataAtom pl ⊢
      ptsTo (pl.atomAddr hbEmptyCtrlDataAtom.id) .discarded (List.replicate 8 TAG_EMPTY) := by
  have heq : hbEmptyCtrlDataAtom.bytes = List.replicate 8 TAG_EMPTY := rfl
  rw [← heq]
  exact roDataAtomLoaded_noRelocs (atom := hbEmptyCtrlDataAtom) (pl := pl)

private theorem swissTableInv_nil : SwissTableInv [] 0 0 :=
  Or.inl ⟨rfl, rfl, rfl⟩

private theorem refinesAssocMap_nil : RefinesAssocMap [] [] := by
  refine ⟨List.Pairwise.nil, rfl, fun k v => ⟨fun h => by simp [assocLookup] at h, ?_⟩⟩
  rintro ⟨idx, h⟩
  simp at h

private theorem ptsTo_pair64_split (addr a b : BitVec 64) :
    ptsTo addr .full (leBytes64 a ++ leBytes64 b) =
      (ptsTo addr .full (leBytes64 a) ∗ ptsTo (addr + 8#64) .full (leBytes64 b)) := by
  simpa using
    ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)

/-! ## 2. V5 Machine Proofs (`hb_new_atom_ok` & `hb_new_ok`) -/

private def hbNewEntrySym : SymId := 100

private def hbNewExt (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := fun s =>
    match hbNew_hints.syms.find? (fun d => d.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none => pl.atomAddr hbNewAtom.id
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False
  callConvs := hbNew_ccTable

private def hbNewProg : MidProg :=
  MidProg.add MidProg.empty hbNewEntrySym
    { fn := hbNew_l2
      cc := 0
      abPred := FrameChunksAbLayout hbNew_hints.frameSize hbNew_hints.chunks }

/-- Atom-level contract for `hbNewAtom` (`hashbrown_new`). -/
theorem hb_new_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (hpl : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbNewAtom pl)
    (htmpl : ctx ⊢ RODataAtomLoaded hbNewTemplateDataAtom pl)
    (hempty : ctx ⊢ RODataAtomLoaded hbEmptyCtrlDataAtom pl) :
    AbiCallOk onExit (pl.atomAddr hbNewAtom.id) ctx (hbNewSpec block mapPtr) := by
  have hVen : ctx ⊢ AtomVeneersLoaded hashbrown_newAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs (by
      intro r hr hk
      rcases hk with hk | hk <;> simp [hashbrown_newAtom] at hr <;> rcases hr with rfl | rfl <;> cases hk))
  have hExt : Arm64ExtSound onExit ctx (hbNewExt pl) (fun _ => 0) .sysv :=
    fun _ _ _ _ _ h => False.elim h
  have hLinked : Arm64ProgLinked onExit ctx hbNewProg (hbNewExt pl) (fun _ => 0) .sysv :=
    (arm64ProgLinked_empty hExt).add (sym := hbNewEntrySym) (cc := hbNew_cc) rfl
      (fun envCtx hSym _ _ _ =>
        hbNew_lowerSoundWith onExit pl ctx envCtx hcode hVen (fun d hd => by
          rw [hSym]; dsimp only [hbNewExt]
          simp [hbNew_hints] at hd; subst hd; rfl))
  exact abiCallOk_of_wpProgCall_sret_first (sym := hbNewEntrySym) (ccId := 0)
    (tp := 0#64) (nArgs := 0) (cc := hbNew_cc)
    (abiSpec := hbNewSpec block mapPtr)
    hLinked rfl (Nat.le_refl 0)
    (fun sret _ =>
      ⌜sret = mapPtr ∧ mapPtr ≠ 0#64 ∧
        mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToUninit mapPtr 32)
    (fun _ _ => U64MapOwn block mapPtr [] [])
    (fun _ => Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun sretPtr xs hLen => by
      match xs, hLen with
      | [], _ =>
        prog_inline; intro ab _
        refine Entails.trans (Q :=
          ⌜sretPtr = mapPtr ∧ mapPtr ≠ 0#64 ∧
            mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
          (ptsToU128 (pl.atomAddr hbNewTemplateDataAtom.id) .discarded
              (word128OfBytesLE (hbNewTemplateLo pl) 0) ∗
            ptsToU128 (pl.atomAddr hbNewTemplateDataAtom.id + 16#64) .discarded 0#128 ∗
            ptsTo (pl.atomAddr hbEmptyCtrlDataAtom.id) .discarded (List.replicate 8 TAG_EMPTY) ∗
            ptsToUninit mapPtr 16 ∗ ptsToUninit (mapPtr + 16#64) 16)) ?_ ?_
        · ipm enter as [pers hctx, [pure hpre, huninit]]
          ipm have [pers htmplLo, pers htmplHi] by
            Entails.trans htmpl (hbNewTemplate_ptsTo_pair pl)
          ipm have pers hemptyCtrl by
            Entails.trans hempty (hbEmptyCtrlDataAtom_ptsTo pl)
          ipm have [hu0, hu1] by
            ptsToUninit_add (addr := mapPtr) (m := 16) (n := 16) (by decide)
          ipm goal split left []
          · ipm goal pure; exact hpre
          · ipm frame!
        refine pure_sepConj_elim_left fun ⟨hsret, hmap_ne, hmap_al, hmap_bnd⟩ => ?_
        subst sretPtr
        prog_steps
        have hSym0 :
            (progArch arm64V4Arch .erased hbNewProg (hbNewExt pl) { tlsBase := 0#64 }
              (fun o _ => onExit o)).symAddr (hbNewExt pl) 0 =
              pl.atomAddr hbNewTemplateDataAtom.id := by
          change pl.resolveTarget (.atom hbNewTemplateDataAtom.id 0) 0 =
            pl.atomAddr hbNewTemplateDataAtom.id
          exact LinkPlacement.resolveTarget_atom_zero pl _
        rw [hSym0]
        prog_steps
        dsimp only [matchGprList, Val.encodeLE]
        rw [hbNewTemplateLo_rt pl, hbNewTemplateHi_rt]
        ipm enter as [hhi, hlo, _, _, hemptyCtrl]
        ipm have [hctrl, hmask] by ptsTo_pair64_split mapPtr (pl.atomAddr hbEmptyCtrlDataAtom.id) 0#64
        ipm have [hgl, hitems] by ptsTo_pair64_split (mapPtr + 16#64) 0#64 0#64
        have ha24 : (mapPtr + 16#64) + 8#64 = mapPtr + 24#64 := by rw [BitVec.add_assoc]; rfl
        rw [ha24]
        unfold U64MapOwn rawMapHdrOwn ptsToU64 TableBackingOwn
        ipm goal exists
          { ctrl := pl.atomAddr hbEmptyCtrlDataAtom.id
            bucketMask := 0#64
            growthLeft := 0#64
            items := 0#64 }
        simp only [List.isEmpty_nil, ↓reduceIte, true_and]
        ipm goal split
        · exact ⟨hmap_ne, hmap_al, hmap_bnd, swissTableInv_nil, refinesAssocMap_nil⟩
        · ipm goal split left [hctrl, hmask, hgl, hitems]
          · ipm frame!
          · ipm goal split
            · exact ⟨hpl.empty_ctrl_nonnull, hpl.empty_ctrl_align, hpl.empty_ctrl_bound⟩
            · ipm frame!)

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

end CaseStudies.Hashbrown.Proofs.V2

end
