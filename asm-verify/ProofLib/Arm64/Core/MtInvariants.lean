/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.MtWorld
public import Iris.BI.Updates
public import Iris.BI.LaterCredits

/-!
# Impredicative Higher-Order Invariants, Fancy Updates & Later Credits (`ProofLib.Core.MtInvariants`)

- **Layer / Role**: Internal engine logic (`ProofLib:Proof`, 0 TCB edits).
- **Purpose**: Implements Iris world satisfaction (`wsat`), Iris 4.0's later-eliminating update
  (`le_upd`) and later credits (`LaterCredits`, `BILaterCredits`, `BIBUpdLaterCredits`,
  `BIFUpdLaterCredits`, `£ n`, `lc_fupd_elim_later`), the fancy update modality
  (`fupd E1 E2 P` / `|={E1,E2}=> P` with `FUpd`, `BIFUpdate`, and `BIUpdateFUpdate` instances),
  splittable infinite namespaces (`InfiniteMask`, `Namespace`, `nsRoot`, `nsLeft`, `nsRight`,
  `nsDisjoint`), and impredicative higher-order invariants (`inv N P` where `P : MtIPropFor Extra`
  can mention machine resources, ghost state, and nested invariants) on top of
  `ProofLib.Core.MtWorld`, polymorphic over user-extensible base cameras
  `{Extra : Nat → Iris.GFunctor}`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep.MtIris

open Iris Iris.BI Iris.OFE Iris.ORA Iris.UORA Iris.CMRA View

/-! ## 0. Small BI Pure-Sep & Resource-Order Helpers -/

private abbrev iresOp {Extra : Nat → Iris.GFunctor} (a b : IResUR (MtGF Extra)) :
    IResUR (MtGF Extra) := ORA.op a b
local infixr:70 " ⊕ᵣ " => iresOp

private instance instAssocIResOp {Extra : Nat → Iris.GFunctor} :
    Std.Associative (iresOp (Extra := Extra)) :=
  ⟨fun _ _ _ => ORA.assoc.symm⟩

private instance instCommIResOp {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (iresOp (Extra := Extra)) :=
  ⟨fun _ _ => ORA.comm⟩

private theorem ordN_of_eq {Extra : Nat → Iris.GFunctor} {n : Nat} {a b : IResUR (MtGF Extra)}
    (h : a = b) : a ≼ₒ{n} b :=
  h ▸ ORA.ordN_refl _

private theorem sep_pure_intro_l {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q : MtIPropFor Extra} (hφ : φ) (h : P ⊢ Q) :
    P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono (Iris.BI.pure_intro hφ) h)

private theorem sep_pure_elim_l {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q : MtIPropFor Extra} (h : φ → P ⊢ Q) :
    iprop(⌜φ⌝ ∗ P) ⊢ Q := by
  refine Iris.BI.pure_elim φ ?_ fun hφ => ?_
  · exact (Iris.BI.sep_mono .rfl Iris.BI.Affine.affine).trans Iris.BI.sep_emp.mp
  · exact ((Iris.BI.sep_mono Iris.BI.Affine.affine .rfl).trans Iris.BI.emp_sep.mp).trans (h hφ)

/-- Lift raw `UPred.ownM (resAt i γ x)` into unit-normalized `ownUCMRA i γ x` for discrete
    unital slots. -/
theorem ownM_resAt_to_ownUCMRA {Extra : Nat → Iris.GFunctor} (i : GType) (γ : GName)
    [HasUnit (SlotElemFor Extra i)] [Unital (SlotElemFor Extra i)]
    [OrdIncN (SlotElemFor Extra i)] [Iris.OFE.Discrete (SlotElemFor Extra i)]
    (x : SlotElemFor Extra i) :
    (UPred.ownM (M := IResUR (MtGF Extra)) (resAt (Extra := Extra) i γ x) : MtIPropFor Extra) ⊢
      ownUCMRA (Extra := Extra) i γ x := by
  intro n r hord
  have hgi : (resAt (Extra := Extra) i γ x i).car γ ≼ₒ{n} (r.val i).car γ := hord i γ
  simp only [resAt, ↓reduceDIte, GenMap.singleton_map_in] at hgi
  change x ≼ getUCMRASlot i γ r.val
  unfold getUCMRASlot
  cases hlk : (r.val i).car γ with
  | none =>
    rw [hlk] at hgi
    exact False.elim hgi
  | some w =>
    rw [hlk] at hgi
    cases hgi with
    | inl hdist =>
      have hxw : x = w := Iris.OFE.Discrete.discrete_0 (hdist.le (Nat.zero_le _))
      exact ⟨HasUnit.unit, by rw [hxw, ORA.comm, Unital.unit_left_id]⟩
    | inr hord' =>
      obtain ⟨c, hc⟩ := OrdIncN.ordN_incN hord'
      have hxw : w = x • c := Iris.OFE.Discrete.discrete_0 (hc.le (Nat.zero_le _))
      exact ⟨c, hxw⟩

/-! ## 1. Enabled & Disabled Mask Ownership (`ownE` at `γ = 0`, `ownD` at `γ = 1`) -/

/-- Ghost name for disabled-invariant masks `ownD` in slot `1` (disjoint from `MaskGName = 0`). -/
abbrev DisabledMaskGName : GName := 1

/-- Own disabled-invariant mask `D : CoPset` at slot `1`, ghost name `1`. -/
def ownD {Extra : Nat → Iris.GFunctor} (D : CoPset) : MtIPropFor Extra :=
  ownUCMRA 1 DisabledMaskGName (.set D)

theorem ownD_empty {Extra : Nat → Iris.GFunctor} :
    ownD (Extra := Extra) ∅ = (iprop(emp) : MtIPropFor Extra) :=
  ownUCMRA_unit 1 DisabledMaskGName

theorem ownD_union_of_disj {Extra : Nat → Iris.GFunctor} {D1 D2 : CoPset}
    (hd : coPsetDisjBool D1 D2 = true) :
    ownD (Extra := Extra) (D1 ∪ D2) = iprop(ownD D1 ∗ ownD D2) := by
  unfold ownD
  rw [← CoPsetDisj.op_set_of_disj hd]
  exact ownUCMRA_op 1 DisabledMaskGName (.set D1) (.set D2)

theorem ownD_union {Extra : Nat → Iris.GFunctor} {D1 D2 : CoPset}
    (hd : coPsetDisjBool D1 D2 = true) :
    iprop(ownD (Extra := Extra) D1 ∗ ownD D2) = ownD (D1 ∪ D2) :=
  (ownD_union_of_disj hd).symm

theorem ownD_split {Extra : Nat → Iris.GFunctor} {D1 D2 : CoPset} (hsub : D2 ⊆ D1) :
    ownD (Extra := Extra) D1 = iprop(ownD D2 ∗ ownD (coPsetDiff D1 D2)) := by
  rw [ownD_union coPset_disj_diff, coPset_union_diff_cancel hsub]

theorem ownD_disjoint_pure {Extra : Nat → Iris.GFunctor} {D1 D2 : CoPset} :
    iprop(ownD (Extra := Extra) D1 ∗ ownD D2) ⊢ (⌜D1 ## D2⌝ : MtIPropFor Extra) := by
  unfold ownD
  rw [← ownUCMRA_op 1 DisabledMaskGName (.set D1) (.set D2)]
  refine (ownUCMRA_valid 1 DisabledMaskGName _).trans (Iris.BI.pure_mono fun hv => ?_)
  have hd := CoPsetDisj.valid_op_set_disj hv
  exact coPsetDisjBool_iff.mp hd

theorem ownD_disjoint_false {Extra : Nat → Iris.GFunctor} {D1 D2 : CoPset} {p : Pos}
    (h1 : p ∈ D1) (h2 : p ∈ D2) :
    iprop(ownD (Extra := Extra) D1 ∗ ownD D2) ⊢ (⌜False⌝ : MtIPropFor Extra) :=
  ownD_disjoint_pure.trans (Iris.BI.pure_mono fun hdisj => hdisj p ⟨h1, h2⟩)

theorem ownE_union {Extra : Nat → Iris.GFunctor} {E1 E2 : CoPset}
    (hd : coPsetDisjBool E1 E2 = true) :
    iprop(ownE (Extra := Extra) E1 ∗ ownE E2) = ownE (E1 ∪ E2) :=
  (ownE_union_of_disj hd).symm

theorem ownE_split {Extra : Nat → Iris.GFunctor} {E1 E2 : CoPset} (hsub : E2 ⊆ E1) :
    ownE (Extra := Extra) E1 = iprop(ownE E2 ∗ ownE (coPsetDiff E1 E2)) := by
  rw [ownE_union coPset_disj_diff, coPset_union_diff_cancel hsub]

theorem ownE_disjoint_pure {Extra : Nat → Iris.GFunctor} {E1 E2 : CoPset} :
    iprop(ownE (Extra := Extra) E1 ∗ ownE E2) ⊢ (⌜E1 ## E2⌝ : MtIPropFor Extra) := by
  unfold ownE ownMaskRaw
  rw [← ownUCMRA_op 1 MaskGName (.set E1) (.set E2)]
  refine (ownUCMRA_valid 1 MaskGName _).trans (Iris.BI.pure_mono fun hv => ?_)
  have hd := CoPsetDisj.valid_op_set_disj hv
  exact coPsetDisjBool_iff.mp hd

theorem ownE_disjoint_false {Extra : Nat → Iris.GFunctor} {E1 E2 : CoPset} {p : Pos}
    (h1 : p ∈ E1) (h2 : p ∈ E2) :
    iprop(ownE (Extra := Extra) E1 ∗ ownE E2) ⊢ (⌜False⌝ : MtIPropFor Extra) :=
  ownE_disjoint_pure.trans (Iris.BI.pure_mono fun hdisj => hdisj p ⟨h1, h2⟩)

/-! ## 2. Finite Invariant Table & World Satisfaction (`wsat`) -/

/-- Encode an impredicative `MtIPropFor Extra` into `Agree (Later (IPre (MtGF Extra)))`
    via `IProp.unfold`. -/
def invEncode {Extra : Nat → Iris.GFunctor} (P : MtIPropFor Extra) :
    Iris.Agree (Iris.Later (Iris.IPre (MtGF Extra))) :=
  Iris.toAgree (Iris.Later.next (IProp.unfold (MtGF Extra) P))

/-- Persistent fragment asserting that invariant index `i` holds proposition `P`. -/
def ownI {Extra : Nat → Iris.GFunctor} (i : Nat) (P : MtIPropFor Extra) : MtIPropFor Extra :=
  ownInvRaw (◯ GenMap.singleton i (invEncode P))

private instance instCoreIdInvFrag {Extra : Nat → Iris.GFunctor} (i : Nat) (P : MtIPropFor Extra) :
    CoreId (◯ GenMap.singleton i (invEncode P) : InvElemFor Extra) := by
  haveI : CoreId (GenMap.singleton i (invEncode P) : InvMapFor Extra) := by
    refine ⟨OFE.eq_dist.mpr fun n => ?_⟩
    rw [ORA.pcore_eq_core]
    change some (ORA.core (GenMap.singleton i (invEncode P) : InvMapFor Extra)) ≡{n}≡
      some (GenMap.singleton i (invEncode P))
    intro k
    change ORA.core ((GenMap.singleton i (invEncode P) : InvMapFor Extra).car k) ≡{n}≡
      (GenMap.singleton i (invEncode P) : InvMapFor Extra).car k
    by_cases hk : k = i
    · subst hk
      simp only [GenMap.singleton_map_in]
      exact OFE.Dist.rfl
    · simp only [GenMap.singleton_map_none hk]
      exact OFE.Dist.rfl
  exact Auth.instCoreIdFrag

instance instPersistentOwnI {Extra : Nat → Iris.GFunctor} (i : Nat) (P : MtIPropFor Extra) :
    Persistent (ownI i P) := by
  unfold ownI ownInvRaw
  haveI : CoreId (resAt (Extra := Extra) 0 InvGName (◯ GenMap.singleton i (invEncode P))) :=
    @resAt_coreIdFor Extra 0 InvGName (◯ GenMap.singleton i (invEncode P)) (instCoreIdInvFrag i P)
  exact UPred.ownM_persistent _

/-- Build the `InvMapFor Extra` corresponding to a finite list of `(i, P)` invariant entries. -/
def toInvTable {Extra : Nat → Iris.GFunctor} : List (Nat × MtIPropFor Extra) → InvMapFor Extra
  | [] => GenMap.empty
  | (i, P) :: rest => (toInvTable rest).alter i (some (invEncode P))

/-- `CoPset` of all positive indices allocated in `entries`. -/
def allocatedSet {Extra : Nat → Iris.GFunctor} : List (Nat × MtIPropFor Extra) → CoPset
  | [] => ∅
  | (i, _) :: rest => ({Pos.ofNat i} : CoPset) ∪ allocatedSet rest

private theorem mem_allocatedSet_iff {Extra : Nat → Iris.GFunctor}
    {entries : List (Nat × MtIPropFor Extra)} {p : Pos} :
    p ∈ allocatedSet entries ↔ ∃ i, i ∈ entries.map Prod.fst ∧ p = Pos.ofNat i := by
  induction entries with
  | nil =>
    simp [allocatedSet, CoPset.mem_empty]
  | cons hd tl ih =>
    rcases hd with ⟨i, P⟩
    simp only [allocatedSet, CoPset.in_union, CoPset.in_singleton, ih, List.map_cons, List.mem_cons]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨i, Or.inl rfl, rfl⟩
      · exact ⟨j, Or.inr hj, rfl⟩
    · rintro ⟨j, rfl | hj, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨j, hj, rfl⟩

private theorem toInvTable_lookup_none {Extra : Nat → Iris.GFunctor}
    {entries : List (Nat × MtIPropFor Extra)} {i : Nat}
    (hnot : i ∉ entries.map Prod.fst) :
    (toInvTable entries).car i = none := by
  induction entries with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨j, P⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    change Iris.alter (toInvTable tl).car j (some (invEncode P)) i = none
    simp only [Iris.alter]
    have hji : j ≠ i := fun h => hnot.1 h.symm
    simp only [hji, ↓reduceIte]
    exact ih hnot.2

private theorem toInvTable_lookup_mem {Extra : Nat → Iris.GFunctor}
    {entries : List (Nat × MtIPropFor Extra)} {i : Nat}
    {ag : Iris.Agree (Iris.Later (Iris.IPre (MtGF Extra)))}
    (h : (toInvTable entries).car i = some ag) :
    ∃ P, (i, P) ∈ entries ∧ ag = invEncode P := by
  induction entries with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨j, Q⟩
    change Iris.alter (toInvTable tl).car j (some (invEncode Q)) i = some ag at h
    simp only [Iris.alter] at h
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte] at h
      exact ⟨Q, List.mem_cons_self .., (Option.some.inj h).symm⟩
    · simp only [hji, ↓reduceIte] at h
      obtain ⟨P, hmem, heq⟩ := ih h
      exact ⟨P, List.mem_cons_of_mem _ hmem, heq⟩

/-- Single invariant slot inside `wsat`: either closed (`▷ P ∗ ownD {i}`) or currently open
    (`ownE {i}`, meaning the opener holds `ownD {i}` as its closing receipt). -/
def invSlot {Extra : Nat → Iris.GFunctor} (i : Nat) (P : MtIPropFor Extra) : MtIPropFor Extra :=
  iprop((▷ P ∗ ownD ({Pos.ofNat i} : CoPset)) ∨ ownE ({Pos.ofNat i} : CoPset))

/-- Separating conjunction of all allocated invariant slots. -/
def invSlots {Extra : Nat → Iris.GFunctor} : List (Nat × MtIPropFor Extra) → MtIPropFor Extra
  | [] => emp
  | (i, P) :: rest => iprop(invSlot i P ∗ invSlots rest)

/-- Iris World Satisfaction (`wsat`): owns the authoritative invariant table `● toInvTable entries`,
    the unallocated disabled mask `ownD (⊤ \ allocatedSet entries)`, and `invSlots entries`. -/
def wsat {Extra : Nat → Iris.GFunctor} : MtIPropFor Extra :=
  iprop(∃ (entries : List (Nat × MtIPropFor Extra)),
    ⌜(entries.map Prod.fst).Nodup⌝ ∗
    ownInvRaw (● toInvTable entries) ∗
    ownD (coPsetDiff ⊤ (allocatedSet entries)) ∗
    invSlots entries)

/-- Initialize `wsat` from the initial empty invariant store and full disabled mask `ownD ⊤`. -/
theorem wsat_init {Extra : Nat → Iris.GFunctor} :
    iprop(ownInvRaw (Extra := Extra) (● (GenMap.empty : InvMapFor Extra)) ∗ ownD ⊤) ⊢ wsat := by
  unfold wsat
  refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro ([] : List (Nat × MtIPropFor Extra)))
  have hdiff : coPsetDiff ⊤ (allocatedSet (Extra := Extra) []) = ⊤ := by
    apply CoPset.ext; intro p
    rw [coPset_mem_diff]
    simp [allocatedSet, CoPset.mem_empty]
  rw [hdiff]
  unfold toInvTable invSlots
  refine sep_pure_intro_l List.nodup_nil ?_
  exact Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mpr

/-- Initialize `wsat ∗ ownE ⊤` from the empty invariant store, full disabled mask, and full mask. -/
theorem wsat_init_full {Extra : Nat → Iris.GFunctor} :
    iprop(ownInvRaw (Extra := Extra) (● (GenMap.empty : InvMapFor Extra)) ∗ ownD ⊤ ∗ ownE ⊤) ⊢
      iprop(wsat ∗ ownE ⊤) :=
  Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono wsat_init .rfl)

/-- Empty initial invariant/disabled-mask ownership lifts into `wsat`. -/
theorem wsat_empty {Extra : Nat → Iris.GFunctor} :
    (UPred.ownM (M := IResUR (MtGF Extra))
      (resAt (Extra := Extra) 0 InvGName (● (GenMap.empty : InvMapFor Extra)) •
       resAt (Extra := Extra) 1 DisabledMaskGName (CoPsetDisj.set ⊤)) : MtIPropFor Extra) ⊢
      wsat := by
  refine (UPred.ownM_op _ _).mp.trans ?_
  exact (Iris.BI.sep_mono .rfl (ownM_resAt_to_ownUCMRA 1 DisabledMaskGName (.set ⊤))).trans wsat_init

/-- Empty initial invariant/mask resources lift into `wsat ∗ ownE ⊤`. -/
theorem wsat_empty_with_mask {Extra : Nat → Iris.GFunctor} :
    (UPred.ownM (M := IResUR (MtGF Extra))
      (resAt (Extra := Extra) 0 InvGName (● (GenMap.empty : InvMapFor Extra)) •
       (resAt (Extra := Extra) 1 DisabledMaskGName (CoPsetDisj.set ⊤) •
        resAt (Extra := Extra) 1 MaskGName (CoPsetDisj.set ⊤))) : MtIPropFor Extra) ⊢
      iprop(wsat ∗ ownE ⊤) := by
  refine (UPred.ownM_op _ _).mp.trans ?_
  refine (Iris.BI.sep_mono .rfl (UPred.ownM_op _ _).mp).trans ?_
  exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono
    (ownM_resAt_to_ownUCMRA 1 DisabledMaskGName (.set ⊤))
    (ownM_resAt_to_ownUCMRA 1 MaskGName (.set ⊤)))).trans wsat_init_full

/-- Empty initial invariant/mask/later-credit resources lift into `wsat ∗ ownE ⊤ ∗ ownLcAuth k`. -/
theorem wsat_empty_with_mask_lc {Extra : Nat → Iris.GFunctor} (k : Nat) :
    (UPred.ownM (M := IResUR (MtGF Extra))
      ((resAt (Extra := Extra) 0 InvGName (● (GenMap.empty : InvMapFor Extra)) •
        (resAt (Extra := Extra) 1 DisabledMaskGName (CoPsetDisj.set ⊤) •
         resAt (Extra := Extra) 1 MaskGName (CoPsetDisj.set ⊤))) •
       resAt (Extra := Extra) 8 LcGName (lcAuth k)) : MtIPropFor Extra) ⊢
      iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth k) := by
  refine (UPred.ownM_op _ _).mp.trans ?_
  refine (Iris.BI.sep_mono wsat_empty_with_mask (ownM_resAt_to_ownUCMRA 8 LcGName (lcAuth k))).trans ?_
  exact Iris.BI.sep_assoc.mp

/-- The initial invariant + mask resource triple is globally valid. -/
theorem wsat_empty_valid {Extra : Nat → Iris.GFunctor} :
    ✓ (resAt (Extra := Extra) 0 InvGName (● (GenMap.empty : InvMapFor Extra)) •
       (resAt (Extra := Extra) 1 DisabledMaskGName (CoPsetDisj.set ⊤) •
        resAt (Extra := Extra) 1 MaskGName (CoPsetDisj.set ⊤))) := by
  rw [ORA.valid_iff_validN]
  intro n j k
  change ✓{n} ((resAt (Extra := Extra) 0 InvGName (● (GenMap.empty : InvMapFor Extra)) j).car k •
    ((resAt (Extra := Extra) 1 DisabledMaskGName (CoPsetDisj.set ⊤) j).car k •
     (resAt (Extra := Extra) 1 MaskGName (CoPsetDisj.set ⊤) j).car k))
  by_cases hj0 : j = 0
  · subst hj0
    simp only [resAt, ↓reduceDIte, show (0 : GType) ≠ 1 by decide, GenMap.empty_map_lookup]
    by_cases hk : k = InvGName
    · subst hk
      simp only [GenMap.singleton_map_in]
      change ✓{n} (● (GenMap.empty : InvMapFor Extra) : InvElemFor Extra)
      exact Auth.auth_validN.mpr fun _ => trivial
    · simp only [GenMap.singleton_map_none hk]
      trivial
  · by_cases hj1 : j = 1
    · subst hj1
      simp only [resAt, ↓reduceDIte, hj0, GenMap.empty_map_lookup]
      by_cases hk1 : k = DisabledMaskGName
      · subst hk1
        simp only [GenMap.singleton_map_in,
          GenMap.singleton_map_none (show DisabledMaskGName ≠ MaskGName by decide)]
        trivial
      · by_cases hk0 : k = MaskGName
        · subst hk0
          simp only [GenMap.singleton_map_in, GenMap.singleton_map_none hk1]
          trivial
        · simp only [GenMap.singleton_map_none hk1, GenMap.singleton_map_none hk0]
          trivial
    · simp only [resAt, hj0, hj1, ↓reduceDIte, GenMap.empty_map_lookup]
      trivial

/-- The initial invariant + mask + later-credit resource tuple is globally valid for any `k`. -/
theorem wsat_empty_lc_valid {Extra : Nat → Iris.GFunctor} (k : Nat) :
    ✓ ((resAt (Extra := Extra) 0 InvGName (● (GenMap.empty : InvMapFor Extra)) •
        (resAt (Extra := Extra) 1 DisabledMaskGName (CoPsetDisj.set ⊤) •
         resAt (Extra := Extra) 1 MaskGName (CoPsetDisj.set ⊤))) •
       resAt (Extra := Extra) 8 LcGName (lcAuth k)) := by
  rw [ORA.valid_iff_validN]
  intro n j g
  by_cases hj8 : j = 8
  · subst hj8
    have hne0 : (8 : GType) ≠ 0 := by decide
    have hne1 : (8 : GType) ≠ 1 := by decide
    change ✓{n} (((resAt (Extra := Extra) 0 InvGName (● (GenMap.empty : InvMapFor Extra)) 8).car g •
      ((resAt (Extra := Extra) 1 DisabledMaskGName (CoPsetDisj.set ⊤) 8).car g •
       (resAt (Extra := Extra) 1 MaskGName (CoPsetDisj.set ⊤) 8).car g)) •
      (resAt (Extra := Extra) 8 LcGName (lcAuth k) 8).car g)
    simp only [resAt, hne0, hne1, ↓reduceDIte, GenMap.empty_map_lookup]
    by_cases hg : g = LcGName
    · subst hg
      simp only [GenMap.singleton_map_in]
      change ✓{n} (lcAuth k : LaterCreditUR)
      exact (lcAuth_valid k).validN
    · simp only [GenMap.singleton_map_none hg]
      trivial
  · have hws := (ORA.valid_iff_validN.mp (wsat_empty_valid (Extra := Extra))) n j g
    have hlc : (resAt (Extra := Extra) 8 LcGName (lcAuth k) j).car g = none := by
      simp [resAt, hj8, GenMap.empty_map_lookup]
    change ✓{n} (((resAt (Extra := Extra) 0 InvGName (● (GenMap.empty : InvMapFor Extra)) •
      (resAt (Extra := Extra) 1 DisabledMaskGName (CoPsetDisj.set ⊤) •
       resAt (Extra := Extra) 1 MaskGName (CoPsetDisj.set ⊤))) j).car g •
      (resAt (Extra := Extra) 8 LcGName (lcAuth k) j).car g)
    rw [hlc]
    exact ORA.validN_ne (ORA.comm.trans UORA.unit_left_id).symm.dist hws

/-! ## 3. Later-Eliminating Update (`le_upd`) & Step-Indexed Elimination -/

/-- Auxiliary bounded later-eliminating update: with `n` later credits available in `ownLcAuth n`,
    either finish immediately (under `|==> ◇`) returning `ownLcAuth n ∗ Q`, or (when `n = k + 1`)
    consume one credit and step under `▷` into `le_upd_aux k Q`. -/
def le_upd_aux {Extra : Nat → Iris.GFunctor} : Nat → MtIPropFor Extra → MtIPropFor Extra
  | 0, Q => iprop(|==> ◇ (ownLcAuth 0 ∗ Q))
  | n + 1, Q => iprop(|==> ◇ ((ownLcAuth (n + 1) ∗ Q) ∨ ▷ le_upd_aux n Q))

/-- Iris 4.0 later-eliminating update modality (`le_upd`): consumes arbitrary available later
    credits from `ownLcAuth n` to strip later modalities inside fancy updates. -/
def le_upd {Extra : Nat → Iris.GFunctor} (Q : MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(∀ n : Nat, ownLcAuth n -∗ le_upd_aux n Q)

instance le_upd_aux_ne {Extra : Nat → Iris.GFunctor} (n : Nat) :
    OFE.NonExpansive (le_upd_aux (Extra := Extra) n) where
  ne m P Q h := by
    induction n with
    | zero =>
      unfold le_upd_aux
      exact Iris.BIUpdate.bupd_ne.ne (Iris.BI.except0_ne.ne (Iris.BI.sep_ne.ne .rfl h))
    | succ k ih =>
      unfold le_upd_aux
      exact Iris.BIUpdate.bupd_ne.ne (Iris.BI.except0_ne.ne
        (Iris.BI.or_ne.ne (Iris.BI.sep_ne.ne .rfl h) (Iris.BI.later_ne.ne ih)))

instance le_upd_ne {Extra : Nat → Iris.GFunctor} :
    OFE.NonExpansive (le_upd (Extra := Extra)) where
  ne m P Q h := by
    unfold le_upd
    exact Iris.BI.forall_ne fun n => Iris.BI.wand_ne.ne .rfl ((le_upd_aux_ne n).ne h)

theorem le_upd_aux_mono {Extra : Nat → Iris.GFunctor} (n : Nat) {P Q : MtIPropFor Extra}
    (h : P ⊢ Q) : le_upd_aux n P ⊢ le_upd_aux n Q := by
  induction n with
  | zero =>
    unfold le_upd_aux
    exact Iris.BIUpdate.mono (Iris.BI.except0_mono (Iris.BI.sep_mono .rfl h))
  | succ k ih =>
    unfold le_upd_aux
    exact Iris.BIUpdate.mono (Iris.BI.except0_mono
      (Iris.BI.or_mono (Iris.BI.sep_mono .rfl h) (Iris.BI.later_mono ih)))

theorem le_upd_mono {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra} (h : P ⊢ Q) :
    le_upd P ⊢ le_upd Q := by
  unfold le_upd
  exact Iris.BI.forall_intro fun n =>
    (Iris.BI.forall_elim n).trans (Iris.BI.wand_mono .rfl (le_upd_aux_mono n h))

theorem le_upd_intro {Extra : Nat → Iris.GFunctor} {P : MtIPropFor Extra} :
    P ⊢ le_upd P := by
  unfold le_upd
  refine Iris.BI.forall_intro fun n => Iris.BI.wand_intro ?_
  cases n with
  | zero =>
    unfold le_upd_aux
    exact Iris.BI.sep_comm.mp.trans (Iris.BI.except0_intro.trans Iris.BIUpdate.intro)
  | succ k =>
    unfold le_upd_aux
    exact (Iris.BI.sep_comm.mp.trans Iris.BI.or_intro_l).trans
      (Iris.BI.except0_intro.trans Iris.BIUpdate.intro)

private theorem mt_except0_bupd {Extra : Nat → Iris.GFunctor} {P : MtIPropFor Extra} :
    iprop(◇ (|==> P)) ⊢ iprop(|==> ◇ P) :=
  Iris.except0_bupd

theorem bupd_le_upd_aux {Extra : Nat → Iris.GFunctor} (n : Nat) {P : MtIPropFor Extra} :
    iprop(|==> le_upd_aux n P) ⊢ le_upd_aux n P := by
  cases n <;> exact Iris.BIUpdate.trans

theorem bupd_le_upd {Extra : Nat → Iris.GFunctor} {P : MtIPropFor Extra} :
    iprop(|==> le_upd P) ⊢ le_upd P := by
  unfold le_upd
  refine Iris.BI.forall_intro fun n => Iris.BI.wand_intro ?_
  refine Iris.BIUpdate.frame_right.trans ?_
  refine (Iris.BIUpdate.mono ?_).trans (bupd_le_upd_aux n)
  exact (Iris.BI.sep_mono (Iris.BI.forall_elim (PROP := MtIPropFor Extra) n) .rfl).trans
    (Iris.BI.wand_elim .rfl)

theorem le_upd_bupd {Extra : Nat → Iris.GFunctor} {P : MtIPropFor Extra} :
    iprop(|==> P) ⊢ le_upd P :=
  (Iris.BIUpdate.mono le_upd_intro).trans bupd_le_upd

theorem except0_le_upd_aux {Extra : Nat → Iris.GFunctor} (n : Nat) {P : MtIPropFor Extra} :
    iprop(◇ le_upd_aux n P) ⊢ le_upd_aux n P := by
  cases n with
  | zero =>
    unfold le_upd_aux
    exact mt_except0_bupd.trans (Iris.BIUpdate.mono Iris.BI.except0_idem.mp)
  | succ k =>
    unfold le_upd_aux
    exact mt_except0_bupd.trans (Iris.BIUpdate.mono Iris.BI.except0_idem.mp)

theorem le_upd_except0 {Extra : Nat → Iris.GFunctor} {P : MtIPropFor Extra} :
    iprop(◇ (le_upd P)) ⊢ le_upd P := by
  unfold le_upd
  refine Iris.BI.forall_intro fun n => Iris.BI.wand_intro ?_
  refine ((Iris.BI.sep_mono .rfl Iris.BI.except0_intro).trans Iris.BI.except0_sep.mpr).trans ?_
  refine (Iris.BI.except0_mono ?_).trans (except0_le_upd_aux n)
  exact (Iris.BI.sep_mono (Iris.BI.forall_elim (PROP := MtIPropFor Extra) n) .rfl).trans
    (Iris.BI.wand_elim .rfl)

theorem le_upd_aux_frame_r {Extra : Nat → Iris.GFunctor} (n : Nat) {P R : MtIPropFor Extra} :
    iprop(le_upd_aux n P ∗ R) ⊢ le_upd_aux n iprop(P ∗ R) := by
  induction n with
  | zero =>
    unfold le_upd_aux
    refine Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono ?_)
    refine (Iris.BI.sep_mono .rfl Iris.BI.except0_intro).trans ?_
    refine Iris.BI.except0_sep.mpr.trans (Iris.BI.except0_mono ?_)
    exact Iris.BI.sep_assoc.mp
  | succ k ih =>
    unfold le_upd_aux
    refine Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono ?_)
    refine (Iris.BI.sep_mono .rfl Iris.BI.except0_intro).trans ?_
    refine Iris.BI.except0_sep.mpr.trans (Iris.BI.except0_mono ?_)
    refine Iris.BI.sep_or_right.mp.trans (Iris.BI.or_mono Iris.BI.sep_assoc.mp ?_)
    refine (Iris.BI.sep_mono .rfl Iris.BI.later_intro).trans ?_
    exact Iris.BI.later_sep.mpr.trans (Iris.BI.later_mono ih)

theorem le_upd_frame_r {Extra : Nat → Iris.GFunctor} {P R : MtIPropFor Extra} :
    iprop(le_upd P ∗ R) ⊢ le_upd iprop(P ∗ R) := by
  unfold le_upd
  refine Iris.BI.forall_intro fun n => Iris.BI.wand_intro ?_
  have hshuf :
      iprop(((∀ m : Nat, ownLcAuth m -∗ le_upd_aux m P) ∗ R) ∗ ownLcAuth n) ⊢
      iprop(((∀ m : Nat, ownLcAuth m -∗ le_upd_aux m P) ∗ ownLcAuth n) ∗ R) :=
    Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans Iris.BI.sep_assoc.mpr)
  refine hshuf.trans ?_
  refine (Iris.BI.sep_mono ?_ .rfl).trans (le_upd_aux_frame_r n)
  exact (Iris.BI.sep_mono (Iris.BI.forall_elim (PROP := MtIPropFor Extra) n) .rfl).trans
    (Iris.BI.wand_elim .rfl)

theorem le_upd_frame_l {Extra : Nat → Iris.GFunctor} {P R : MtIPropFor Extra} :
    iprop(R ∗ le_upd P) ⊢ le_upd iprop(R ∗ P) :=
  Iris.BI.sep_comm.mp.trans (le_upd_frame_r.trans (le_upd_mono Iris.BI.sep_comm.mp))

theorem le_upd_aux_trans {Extra : Nat → Iris.GFunctor} (n : Nat) {P : MtIPropFor Extra} :
    le_upd_aux n (le_upd P) ⊢ le_upd_aux n P := by
  induction n with
  | zero =>
    change iprop(|==> ◇ (ownLcAuth 0 ∗ le_upd P)) ⊢ le_upd_aux 0 P
    have h1 : iprop(ownLcAuth 0 ∗ le_upd P) ⊢ le_upd_aux 0 P :=
      Iris.BI.sep_comm.mp.trans ((Iris.BI.sep_mono (Iris.BI.forall_elim 0) .rfl).trans
        (Iris.BI.wand_elim .rfl))
    exact (Iris.BIUpdate.mono ((Iris.BI.except0_mono h1).trans (except0_le_upd_aux 0))).trans
      (bupd_le_upd_aux 0)
  | succ k ih =>
    change iprop(|==> ◇ ((ownLcAuth (k + 1) ∗ le_upd P) ∨ ▷ le_upd_aux k (le_upd P))) ⊢
      le_upd_aux (k + 1) P
    have hL : iprop(ownLcAuth (k + 1) ∗ le_upd P) ⊢ le_upd_aux (k + 1) P :=
      Iris.BI.sep_comm.mp.trans ((Iris.BI.sep_mono (Iris.BI.forall_elim (k + 1)) .rfl).trans
        (Iris.BI.wand_elim .rfl))
    have hR : iprop(▷ le_upd_aux k (le_upd P)) ⊢ le_upd_aux (k + 1) P :=
      ((Iris.BI.later_mono ih).trans Iris.BI.or_intro_r).trans
        (Iris.BI.except0_intro.trans Iris.BIUpdate.intro)
    exact (Iris.BIUpdate.mono ((Iris.BI.except0_mono (Iris.BI.or_elim hL hR)).trans
      (except0_le_upd_aux (k + 1)))).trans (bupd_le_upd_aux (k + 1))

theorem le_upd_trans {Extra : Nat → Iris.GFunctor} {P : MtIPropFor Extra} :
    le_upd (le_upd P) ⊢ le_upd P := by
  unfold le_upd
  exact Iris.BI.forall_intro fun n =>
    (Iris.BI.forall_elim n).trans (Iris.BI.wand_mono .rfl (le_upd_aux_trans n))

/-- Consume 1 later credit (`ownLcFrag 1`) to eliminate a `▷` modality inside `le_upd`. -/
theorem le_upd_elim_later {Extra : Nat → Iris.GFunctor} {P : MtIPropFor Extra} :
    iprop(ownLcFrag (Extra := Extra) 1 ∗ ▷ P) ⊢ le_upd P := by
  unfold le_upd
  refine Iris.BI.forall_intro fun n => Iris.BI.wand_intro ?_
  cases n with
  | zero =>
    have hshuf : iprop((ownLcFrag (Extra := Extra) 1 ∗ ▷ P) ∗ ownLcAuth 0) ⊢
        iprop((ownLcAuth 0 ∗ ownLcFrag 1) ∗ ▷ P) :=
      Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans
        (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)))
    refine hshuf.trans ?_
    refine (Iris.BI.sep_mono (ownLcAuth_frag_valid 0 1) .rfl).trans ?_
    exact sep_pure_elim_l fun h => absurd h (by omega)
  | succ k =>
    unfold le_upd_aux
    have hshuf : iprop((ownLcFrag (Extra := Extra) 1 ∗ ▷ P) ∗ ownLcAuth (k + 1)) ⊢
        iprop((ownLcAuth (k + 1) ∗ ownLcFrag 1) ∗ ▷ P) :=
      Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans
        (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)))
    refine hshuf.trans ?_
    refine (Iris.BI.sep_mono (ownLc_consume_one k) .rfl).trans ?_
    refine Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono ?_)
    have hstep : iprop(ownLcAuth (Extra := Extra) k ∗ ▷ P) ⊢ iprop(▷ le_upd_aux k P) := by
      refine (Iris.BI.sep_mono Iris.BI.later_intro .rfl).trans ?_
      refine Iris.BI.later_sep.mpr.trans (Iris.BI.later_mono ?_)
      refine Iris.BI.sep_comm.mp.trans ?_
      exact (Iris.BI.sep_mono le_upd_intro .rfl).trans
        ((Iris.BI.sep_mono (Iris.BI.forall_elim k) .rfl).trans (Iris.BI.wand_elim .rfl))
    exact (hstep.trans Iris.BI.or_intro_r).trans Iris.BI.except0_intro

/-! ### Step-Indexed Soundness Elimination Helpers (for Adequacy) -/

/-- Eliminate a basic update `|==> P` at any step index `n` with empty frame `unit`. -/
theorem bupd_elim_holds {Extra : Nat → Iris.GFunctor} {P : MtIPropFor Extra} {n : Nat}
    {x : ValidAt (IResUR (MtGF Extra)) n}
    (h : iprop(|==> P) n x) :
    ∃ y : ValidAt (IResUR (MtGF Extra)) n, P n y := by
  have hv : ✓{n} (x.val • UORA.unit) :=
    ORA.validN_ne (ORA.comm.trans UORA.unit_left_id).symm.dist x.property
  obtain ⟨y, hy_v, hPy⟩ := h n UORA.unit (Nat.le_refl n) hv
  exact ⟨⟨y, ORA.validN_op_left hy_v⟩, hPy⟩

/-- Eliminate `◇ P` at any positive step index `n + 1` (since `▷ False` is impossible at `n + 1`). -/
theorem except0_elim_holds {Extra : Nat → Iris.GFunctor} {P : MtIPropFor Extra} {n : Nat}
    {x : ValidAt (IResUR (MtGF Extra)) (n + 1)}
    (h : iprop(◇ P) (n + 1) x) :
    P (n + 1) x := by
  rcases h with hbot | hP
  · exact False.elim (hbot n (Nat.lt_succ_self n))
  · exact hP

/-- Eliminate `le_upd_aux k Q` at step index `m ≥ k + 1`, spending `k - k'` later steps
    (at most `k` credits) to produce `ownLcAuth k' ∗ Q` at step index `m - (k - k')`. -/
theorem le_upd_aux_elim_holds {Extra : Nat → Iris.GFunctor} {Q : MtIPropFor Extra}
    (k : Nat) {m : Nat} (hm : k + 1 ≤ m)
    {x : ValidAt (IResUR (MtGF Extra)) m}
    (h : le_upd_aux (Extra := Extra) k Q m x) :
    ∃ k' ≤ k, ∃ y : ValidAt (IResUR (MtGF Extra)) (m - (k - k')),
      iprop(ownLcAuth k' ∗ Q) (m - (k - k')) y := by
  induction k generalizing m with
  | zero =>
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨y, hy⟩ := bupd_elim_holds h
    have hy' := except0_elim_holds hy
    exact ⟨0, Nat.le_refl 0, y, hy'⟩
  | succ k₀ ih =>
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨y, hy⟩ := bupd_elim_holds h
    have hy' := except0_elim_holds hy
    rcases hy' with hL | hR
    · refine ⟨k₀ + 1, Nat.le_refl _, ?_⟩
      have heq : m' + 1 - (k₀ + 1 - (k₀ + 1)) = m' + 1 := by omega
      exact heq ▸ ⟨y, hL⟩
    · have hR_m' : le_upd_aux (Extra := Extra) k₀ Q m' (y.le (Nat.le_succ m')) :=
        hR m' (Nat.lt_succ_self m')
      obtain ⟨k', hk', y', hy''⟩ := ih (m := m') (by omega) hR_m'
      refine ⟨k', Nat.le_trans hk' (Nat.le_succ k₀), ?_⟩
      have heq : m' + 1 - (k₀ + 1 - k') = m' - (k₀ - k') := by omega
      exact heq ▸ ⟨y', hy''⟩

/-- Eliminate `ownLcAuth k ∗ le_upd Q` at step index `m ≥ k + 1`, spending `k - k'` credits. -/
theorem le_upd_elim_holds {Extra : Nat → Iris.GFunctor} {Q : MtIPropFor Extra}
    {k m : Nat} (hm : k + 1 ≤ m)
    {x : ValidAt (IResUR (MtGF Extra)) m}
    (h : iprop(ownLcAuth (Extra := Extra) k ∗ le_upd Q) m x) :
    ∃ k' ≤ k, ∃ y : ValidAt (IResUR (MtGF Extra)) (m - (k - k')),
      iprop(ownLcAuth k' ∗ Q) (m - (k - k')) y := by
  have hent : iprop(ownLcAuth (Extra := Extra) k ∗ le_upd Q) ⊢ le_upd_aux k Q :=
    Iris.BI.sep_comm.mp.trans ((Iris.BI.sep_mono (Iris.BI.forall_elim k) .rfl).trans
      (Iris.BI.wand_elim .rfl))
  exact le_upd_aux_elim_holds k hm (hent m x h)

/-- Zero-credit specialization of `le_upd_elim_holds` (`k = 0`, `m ≥ 1`, zero step-index drop). -/
theorem le_upd_elim_holds_zero {Extra : Nat → Iris.GFunctor} {Q : MtIPropFor Extra}
    {m : Nat} (hm : 1 ≤ m)
    {x : ValidAt (IResUR (MtGF Extra)) m}
    (h : iprop(ownLcAuth (Extra := Extra) 0 ∗ le_upd Q) m x) :
    ∃ y : ValidAt (IResUR (MtGF Extra)) m,
      iprop(ownLcAuth 0 ∗ Q) m y := by
  obtain ⟨k', hk', y, hy⟩ := le_upd_elim_holds (k := 0) hm h
  have hk0 : k' = 0 := Nat.le_zero.mp hk'
  subst hk0
  exact ⟨y, hy⟩

/-! ## 4. Fancy Update Modality (`fupd`), `BIFUpdate`, & Later Credits Instances -/

/-- Iris 4.0 fancy update modality `|={E1, E2}=> P` defined via `wsat`, `ownE`, and `le_upd`. -/
def fupd {Extra : Nat → Iris.GFunctor} (E1 E2 : CoPset) (P : MtIPropFor Extra) :
    MtIPropFor Extra :=
  iprop((wsat (Extra := Extra) ∗ ownE E1) -∗ le_upd iprop(wsat (Extra := Extra) ∗ ownE E2 ∗ P))

theorem fupd_eq {Extra : Nat → Iris.GFunctor} (E1 E2 : CoPset) (P : MtIPropFor Extra) :
    fupd (Extra := Extra) E1 E2 P =
      iprop((wsat (Extra := Extra) ∗ ownE E1) -∗
        le_upd iprop(wsat (Extra := Extra) ∗ ownE E2 ∗ P)) := by
  unfold fupd
  rfl

instance instFUpdMtIProp {Extra : Nat → Iris.GFunctor} : FUpd (MtIPropFor Extra) := ⟨fupd⟩

instance fupd_ne {Extra : Nat → Iris.GFunctor} {E1 E2 : CoPset} :
    OFE.NonExpansive (fupd (Extra := Extra) E1 E2) where
  ne _ _ _ h := by
    unfold fupd
    exact Iris.BI.wand_ne.ne .rfl
      (le_upd_ne.ne (Iris.BI.sep_ne.ne .rfl (Iris.BI.sep_ne.ne .rfl h)))

theorem fupd_intro {Extra : Nat → Iris.GFunctor} {E : CoPset} {P : MtIPropFor Extra} :
    P ⊢ fupd E E P := by
  unfold fupd
  apply Iris.BI.wand_intro
  exact (Iris.BI.sep_comm.mp.trans Iris.BI.sep_assoc.mp).trans le_upd_intro

theorem fupd_mono {Extra : Nat → Iris.GFunctor} {E1 E2 : CoPset} {P Q : MtIPropFor Extra}
    (h : P ⊢ Q) : fupd E1 E2 P ⊢ fupd E1 E2 Q := by
  unfold fupd
  apply Iris.BI.wand_intro
  exact (Iris.BI.wand_elim .rfl).trans (le_upd_mono (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl h)))

theorem fupd_trans {Extra : Nat → Iris.GFunctor} {E1 E2 E3 : CoPset} {P : MtIPropFor Extra} :
    fupd E1 E2 (fupd E2 E3 P) ⊢ fupd E1 E3 P := by
  unfold fupd
  apply Iris.BI.wand_intro
  refine (Iris.BI.wand_elim .rfl).trans ?_
  have h1 : iprop(wsat (Extra := Extra) ∗ ownE E2 ∗
      ((wsat ∗ ownE E2) -∗ le_upd iprop(wsat ∗ ownE E3 ∗ P))) ⊢
      le_upd iprop(wsat (Extra := Extra) ∗ ownE E3 ∗ P) :=
    (Iris.BI.sep_assoc.mpr.trans Iris.BI.sep_comm.mp).trans (Iris.BI.wand_elim .rfl)
  exact (le_upd_mono h1).trans le_upd_trans

theorem fupd_elim {Extra : Nat → Iris.GFunctor} {E1 E2 E3 : CoPset} {P Q : MtIPropFor Extra}
    (h : Q ⊢ fupd E2 E3 P) : fupd E1 E2 Q ⊢ fupd E1 E3 P :=
  (fupd_mono h).trans fupd_trans

theorem fupd_frame_r {Extra : Nat → Iris.GFunctor} {E1 E2 : CoPset} {P R : MtIPropFor Extra} :
    iprop(fupd E1 E2 P ∗ R) ⊢ fupd E1 E2 iprop(P ∗ R) := by
  unfold fupd
  apply Iris.BI.wand_intro
  have h1 : iprop((((wsat (Extra := Extra) ∗ ownE E1) -∗ le_upd iprop(wsat ∗ ownE E2 ∗ P)) ∗ R) ∗
        (wsat ∗ ownE E1)) ⊢
      iprop((((wsat (Extra := Extra) ∗ ownE E1) -∗ le_upd iprop(wsat ∗ ownE E2 ∗ P)) ∗
        (wsat ∗ ownE E1)) ∗ R) :=
    Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans Iris.BI.sep_assoc.mpr)
  refine h1.trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans ?_
  refine le_upd_frame_r.trans (le_upd_mono ?_)
  exact Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp)

theorem fupd_frame_l {Extra : Nat → Iris.GFunctor} {E1 E2 : CoPset} {P R : MtIPropFor Extra} :
    iprop(R ∗ fupd E1 E2 P) ⊢ fupd E1 E2 iprop(R ∗ P) :=
  Iris.BI.sep_comm.mp.trans (fupd_frame_r.trans (fupd_mono Iris.BI.sep_comm.mp))

theorem except0_fupd_elim {Extra : Nat → Iris.GFunctor} {E1 E2 : CoPset} {P : MtIPropFor Extra} :
    iprop(◇ (fupd E1 E2 P)) ⊢ fupd E1 E2 P := by
  unfold fupd
  apply Iris.BI.wand_intro
  refine (Iris.BI.sep_mono .rfl Iris.BI.except0_intro).trans ?_
  refine Iris.BI.except0_sep.mpr.trans ?_
  exact (Iris.BI.except0_mono (Iris.BI.wand_elim .rfl)).trans le_upd_except0

theorem fupd_except0 {Extra : Nat → Iris.GFunctor} {E1 E2 : CoPset} {P : MtIPropFor Extra} :
    iprop(◇ (fupd E1 E2 P)) ⊢ fupd E1 E2 P :=
  except0_fupd_elim

theorem fupd_elim_except0 {Extra : Nat → Iris.GFunctor} {E1 E2 : CoPset} {P : MtIPropFor Extra} :
    fupd E1 E2 iprop(◇ P) ⊢ fupd E1 E2 P :=
  (fupd_mono (Iris.BI.except0_mono fupd_intro)).trans ((fupd_mono except0_fupd_elim).trans fupd_trans)

theorem fupd_timeless {Extra : Nat → Iris.GFunctor} {E : CoPset} {P : MtIPropFor Extra}
    [Iris.BI.Timeless P] :
    iprop(▷ P) ⊢ fupd E E P :=
  Iris.BI.Timeless.timeless.trans ((Iris.BI.except0_mono fupd_intro).trans except0_fupd_elim)

theorem bupd_fupd {Extra : Nat → Iris.GFunctor} {E : CoPset} {P : MtIPropFor Extra} :
    iprop(|==> P) ⊢ fupd E E P := by
  unfold fupd
  apply Iris.BI.wand_intro
  refine Iris.BIUpdate.frame_right.trans ?_
  exact (Iris.BIUpdate.mono (Iris.BI.sep_comm.mp.trans Iris.BI.sep_assoc.mp)).trans le_upd_bupd

theorem fupd_mask_subseteq {Extra : Nat → Iris.GFunctor} {E1 E2 : CoPset} (hsub : E2 ⊆ E1) :
    (emp : MtIPropFor Extra) ⊢ fupd E1 E2 (fupd E2 E1 emp) := by
  unfold fupd
  apply Iris.BI.wand_intro
  refine Iris.BI.emp_sep.mp.trans ?_
  rw [ownE_split hsub]
  refine Iris.BI.Entails.trans ?_ le_upd_intro
  refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_)
  apply Iris.BI.wand_intro
  refine Iris.BI.Entails.trans ?_ le_upd_intro
  refine Iris.BI.sep_comm.mp.trans ?_
  refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
  rw [← ownE_split hsub]
  exact (Iris.BI.sep_emp (PROP := MtIPropFor Extra) (P := ownE E1)).mpr

theorem fupd_mask_frame_r_strong {Extra : Nat → Iris.GFunctor} {E1 E2 Ef : CoPset}
    {P : MtIPropFor Extra} (hd1 : E1 ## Ef) :
    fupd E1 E2 iprop(⌜E2 ## Ef⌝ → P) ⊢ fupd (E1 ∪ Ef) (E2 ∪ Ef) P := by
  have hd1b : coPsetDisjBool E1 Ef = true := coPsetDisjBool_iff.mpr hd1
  unfold fupd
  apply Iris.BI.wand_intro
  rw [ownE_union_of_disj hd1b]
  have h1 :
      iprop(((wsat (Extra := Extra) ∗ ownE E1) -∗ le_upd iprop(wsat ∗ ownE E2 ∗ (⌜E2 ## Ef⌝ → P))) ∗
            (wsat ∗ (ownE E1 ∗ ownE Ef))) ⊢
      iprop((((wsat (Extra := Extra) ∗ ownE E1) -∗ le_upd iprop(wsat ∗ ownE E2 ∗ (⌜E2 ## Ef⌝ → P))) ∗
            (wsat ∗ ownE E1)) ∗ ownE Ef) :=
    (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr).trans Iris.BI.sep_assoc.mpr
  refine h1.trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans ?_
  refine le_upd_frame_r.trans (le_upd_mono ?_)
  have hshuf :
      iprop((wsat (Extra := Extra) ∗ ownE E2 ∗ (⌜E2 ## Ef⌝ → P)) ∗ ownE Ef) ⊢
      iprop((ownE E2 ∗ ownE Ef) ∗ (wsat ∗ (⌜E2 ## Ef⌝ → P))) := by
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mp.trans
      (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp))).trans ?_
    refine (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr).trans ?_
    refine Iris.BI.sep_assoc.mpr.trans ?_
    refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans ?_
    exact Iris.BI.sep_assoc.mp
  refine hshuf.trans ?_
  have hextr :
      iprop((ownE (Extra := Extra) E2 ∗ ownE Ef) ∗ (wsat ∗ (⌜E2 ## Ef⌝ → P))) ⊢
      iprop(⌜E2 ## Ef⌝ ∧ ((ownE E2 ∗ ownE Ef) ∗ (wsat ∗ (⌜E2 ## Ef⌝ → P)))) :=
    Iris.BI.and_intro
      ((Iris.BI.sep_mono ownE_disjoint_pure Iris.BI.Affine.affine).trans Iris.BI.sep_emp.mp)
      .rfl
  refine hextr.trans (Iris.BI.pure_elim_left fun hd2 => ?_)
  have hd2b : coPsetDisjBool E2 Ef = true := coPsetDisjBool_iff.mpr hd2
  rw [ownE_union hd2b]
  have hmp : iprop(⌜E2 ## Ef⌝ → P) ⊢ P :=
    (Iris.BI.and_intro .rfl (Iris.BI.pure_intro hd2)).trans (Iris.BI.imp_elim .rfl)
  refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hmp)).trans ?_
  exact Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)

theorem fupd_mask_frame_r {Extra : Nat → Iris.GFunctor} {E1 E2 Ef : CoPset}
    {P : MtIPropFor Extra} (hd1 : coPsetDisjBool E1 Ef = true) :
    fupd E1 E2 P ⊢ fupd (E1 ∪ Ef) (E2 ∪ Ef) P :=
  (fupd_mono (Iris.BI.imp_intro Iris.BI.and_elim_l)).trans
    (fupd_mask_frame_r_strong (coPsetDisjBool_iff.mp hd1))

theorem fupd_mask_mono {Extra : Nat → Iris.GFunctor} {E1 E2 : CoPset}
    {P : MtIPropFor Extra} (hsub : E1 ⊆ E2) :
    fupd E1 E1 P ⊢ fupd E2 E2 P := by
  have h1 : fupd E1 E1 P ⊢ fupd (E1 ∪ coPsetDiff E2 E1) (E1 ∪ coPsetDiff E2 E1) P :=
    fupd_mask_frame_r coPset_disj_diff
  rwa [coPset_union_diff_cancel hsub] at h1

instance instBIFUpdateMtIProp {Extra : Nat → Iris.GFunctor} : BIFUpdate (MtIPropFor Extra) where
  ne := fupd_ne
  subset hsub := fupd_mask_subseteq hsub
  except0 := except0_fupd_elim
  mono h := fupd_mono h
  trans := fupd_trans
  mask_frame_right_strong hd1 := fupd_mask_frame_r_strong hd1
  frame_right := fupd_frame_r

instance instBIUpdateFUpdateMtIProp {Extra : Nat → Iris.GFunctor} :
    BIUpdateFUpdate (MtIPropFor Extra) where
  fupd_of_bupd := bupd_fupd

theorem fupd_mask_intro {Extra : Nat → Iris.GFunctor} {E1 E2 : CoPset}
    {P : MtIPropFor Extra} (hsub : E2 ⊆ E1) :
    iprop((fupd E2 E1 emp) -∗ P) ⊢ fupd E1 E2 P :=
  Iris.fupd_mask_intro hsub

theorem fupd_mask_intro_subseteq {Extra : Nat → Iris.GFunctor} {E1 E2 : CoPset}
    {P : MtIPropFor Extra} (hsub : E2 ⊆ E1) :
    P ⊢ fupd E1 E2 (fupd E2 E1 P) :=
  Iris.fupd_mask_intro_subseteq hsub

/-! ### Later Credits Instances (`Iris.BI.LaterCredits`) -/

instance instLaterCreditsMtIProp {Extra : Nat → Iris.GFunctor} :
    Iris.LaterCredits (MtIPropFor Extra) where
  lc n := ownLcFrag (Extra := Extra) n

instance instBILaterCreditsMtIProp {Extra : Nat → Iris.GFunctor} :
    Iris.BILaterCredits (MtIPropFor Extra) where
  toLaterCredits := instLaterCreditsMtIProp
  lc_split {n m} := by
    change ownLcFrag (Extra := Extra) (n + m) ⊣⊢ iprop(ownLcFrag n ∗ ownLcFrag m)
    rw [ownLcFrag_op n m]
    exact .rfl
  lc_timeless n := instTimelessOwnLcFrag (Extra := Extra) n
  lc_0_persistent := by
    change Iris.BI.Persistent (ownLcFrag (Extra := Extra) 0)
    rw [ownLcFrag_zero]
    infer_instance
  lc_affine _ := inferInstance

instance instBIBUpdLaterCreditsMtIProp {Extra : Nat → Iris.GFunctor} :
    Iris.BIBUpdLaterCredits (MtIPropFor Extra) where
  lc_zero := by
    change (emp : MtIPropFor Extra) ⊢ iprop(|==> ownLcFrag (Extra := Extra) 0)
    rw [ownLcFrag_zero]
    exact Iris.BIUpdate.intro

instance instBIFUpdLaterCreditsMtIProp {Extra : Nat → Iris.GFunctor} :
    Iris.BIFUpdLaterCredits (MtIPropFor Extra) where
  lc_fupd_elim_later {E} {P} := by
    refine Iris.BI.wand_intro (Iris.BI.emp_sep.mp.trans (Iris.BI.wand_intro ?_))
    change iprop(ownLcFrag (Extra := Extra) 1 ∗ ▷ P) ⊢ fupd E E P
    unfold fupd
    apply Iris.BI.wand_intro
    refine (Iris.BI.sep_mono le_upd_elim_later .rfl).trans ?_
    exact le_upd_frame_r.trans (le_upd_mono (Iris.BI.sep_comm.mp.trans Iris.BI.sep_assoc.mp))

/-! ### Fancy-Update Soundness / Adequacy Elimination Lemmas -/

/-- Eliminate `|={E1, E2}=> P` against `wsat ∗ ownE E1 ∗ ownLcAuth k` with an arbitrary frame `F`
    at step index `m ≥ k + 1`, spending `k - k'` later credits (and `k - k'` step indices). -/
theorem fupd_elim_holds_lc_frame {Extra : Nat → Iris.GFunctor} {E1 E2 : CoPset}
    {P F : MtIPropFor Extra} {k m : Nat} (hm : k + 1 ≤ m)
    {x : ValidAt (IResUR (MtGF Extra)) m}
    (h : iprop(wsat (Extra := Extra) ∗ ownE E1 ∗ ownLcAuth k ∗ (|={E1, E2}=> P) ∗ F) m x) :
    ∃ k' ≤ k, ∃ y : ValidAt (IResUR (MtGF Extra)) (m - (k - k')),
      iprop(wsat (Extra := Extra) ∗ ownE E2 ∗ ownLcAuth k' ∗ P ∗ F) (m - (k - k')) y := by
  have h1 :
      iprop(wsat (Extra := Extra) ∗ ownE E1 ∗ ownLcAuth k ∗ (|={E1, E2}=> P) ∗ F) ⊢
      iprop(ownLcAuth k ∗ le_upd iprop(wsat ∗ ownE E2 ∗ P ∗ F)) := by
    have hshuf :
        iprop(wsat (Extra := Extra) ∗ ownE E1 ∗ ownLcAuth k ∗ (|={E1, E2}=> P) ∗ F) ⊢
        iprop(ownLcAuth k ∗ ((((|={E1, E2}=> P) ∗ (wsat ∗ ownE E1)) ∗ F))) := by
      refine Iris.BI.sep_assoc.mpr.trans ?_
      refine Iris.BI.sep_comm.mp.trans ?_
      refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
      refine Iris.BI.sep_assoc.mp.trans ?_
      refine (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans ?_
      exact Iris.BI.sep_assoc.mpr
    refine hshuf.trans (Iris.BI.sep_mono .rfl ?_)
    have hstep :
        iprop((|={E1, E2}=> P) ∗ (wsat (Extra := Extra) ∗ ownE E1)) ⊢
        le_upd iprop(wsat (Extra := Extra) ∗ ownE E2 ∗ P) := by
      change iprop(fupd E1 E2 P ∗ (wsat ∗ ownE E1)) ⊢ _
      unfold fupd
      exact Iris.BI.wand_elim .rfl
    refine (Iris.BI.sep_mono hstep .rfl).trans ?_
    refine le_upd_frame_r.trans (le_upd_mono ?_)
    exact Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp)
  obtain ⟨k', hk', y, hy⟩ := le_upd_elim_holds hm (h1 m x h)
  have hre :
      iprop(ownLcAuth (Extra := Extra) k' ∗ wsat ∗ ownE E2 ∗ P ∗ F) ⊢
      iprop(wsat ∗ ownE E2 ∗ ownLcAuth k' ∗ P ∗ F) := by
    refine Iris.BI.sep_assoc.mpr.trans ?_
    refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans ?_
    refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
    refine Iris.BI.sep_assoc.mpr.trans ?_
    refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans ?_
    exact Iris.BI.sep_assoc.mp
  exact ⟨k', hk', y, hre (m - (k - k')) y hy⟩

/-- Eliminate `|={E1, E2}=> P` against `wsat ∗ ownE E1 ∗ ownLcAuth k` at step index `m ≥ k + 1`,
    spending `k - k'` later credits to obtain `wsat ∗ ownE E2 ∗ ownLcAuth k' ∗ P` at `m - (k - k')`. -/
theorem fupd_elim_holds_lc {Extra : Nat → Iris.GFunctor} {E1 E2 : CoPset}
    {P : MtIPropFor Extra} {k m : Nat} (hm : k + 1 ≤ m)
    {x : ValidAt (IResUR (MtGF Extra)) m}
    (h : iprop(wsat (Extra := Extra) ∗ ownE E1 ∗ ownLcAuth k ∗ |={E1, E2}=> P) m x) :
    ∃ k' ≤ k, ∃ y : ValidAt (IResUR (MtGF Extra)) (m - (k - k')),
      iprop(wsat (Extra := Extra) ∗ ownE E2 ∗ ownLcAuth k' ∗ P) (m - (k - k')) y := by
  have hadd :
      iprop(wsat (Extra := Extra) ∗ ownE E1 ∗ ownLcAuth k ∗ |={E1, E2}=> P) ⊢
      iprop(wsat ∗ ownE E1 ∗ ownLcAuth k ∗ (|={E1, E2}=> P) ∗ emp) :=
    Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mpr))
  obtain ⟨k', hk', y, hy⟩ := fupd_elim_holds_lc_frame (F := emp) hm (hadd m x h)
  have hdrop :
      iprop(wsat (Extra := Extra) ∗ ownE E2 ∗ ownLcAuth k' ∗ P ∗ emp) ⊢
      iprop(wsat ∗ ownE E2 ∗ ownLcAuth k' ∗ P) :=
    Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mp))
  exact ⟨k', hk', y, hdrop (m - (k - k')) y hy⟩

/-- Zero-credit fancy-update elimination (`k = 0`, `m ≥ 1`, zero step-index drop). -/
theorem fupd_elim_holds_lc0 {Extra : Nat → Iris.GFunctor} {E1 E2 : CoPset}
    {P : MtIPropFor Extra} {m : Nat} (hm : 1 ≤ m)
    {x : ValidAt (IResUR (MtGF Extra)) m}
    (h : iprop(wsat (Extra := Extra) ∗ ownE E1 ∗ ownLcAuth 0 ∗ |={E1, E2}=> P) m x) :
    ∃ y : ValidAt (IResUR (MtGF Extra)) m,
      iprop(wsat (Extra := Extra) ∗ ownE E2 ∗ ownLcAuth 0 ∗ P) m y := by
  obtain ⟨k', hk', y, hy⟩ := fupd_elim_holds_lc (k := 0) hm h
  have hk0 : k' = 0 := Nat.le_zero.mp hk'
  subst hk0
  exact ⟨y, hy⟩

/-- Pure fancy-update soundness: if `wsat ∗ ownE E1 ∗ ownLcAuth k ∗ |={E1, E2}=> ⌜φ⌝` holds at
    step index `m ≥ k + 1`, then `φ` holds in Lean's ambient logic. -/
theorem fupd_elim_holds_pure_lc {Extra : Nat → Iris.GFunctor} {E1 E2 : CoPset}
    {φ : Prop} {k m : Nat} (hm : k + 1 ≤ m)
    {x : ValidAt (IResUR (MtGF Extra)) m}
    (h : iprop(wsat (Extra := Extra) ∗ ownE E1 ∗ ownLcAuth k ∗ |={E1, E2}=> (⌜φ⌝ : MtIPropFor Extra)) m x) :
    φ := by
  obtain ⟨k', _, y, hy⟩ := fupd_elim_holds_lc hm h
  have hpure :
      iprop(wsat (Extra := Extra) ∗ ownE E2 ∗ ownLcAuth k' ∗ (⌜φ⌝ : MtIPropFor Extra)) ⊢
      (⌜φ⌝ : MtIPropFor Extra) :=
    Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_right)
  exact hpure (m - (k - k')) y hy

/-- Zero-credit framed fancy-update elimination at any positive step index `n + 1`
    (zero step-index drop; threads `ownLcAuth 0` alongside `wsat ∗ ownE E1` and frame `F`). -/
theorem fupd_elim_holds {Extra : Nat → Iris.GFunctor} {E1 E2 : CoPset}
    {P F : MtIPropFor Extra} {n : Nat}
    {x : ValidAt (IResUR (MtGF Extra)) (n + 1)}
    (h : iprop(wsat (Extra := Extra) ∗ ownE E1 ∗ ownLcAuth 0 ∗ fupd E1 E2 P ∗ F) (n + 1) x) :
    ∃ y : ValidAt (IResUR (MtGF Extra)) (n + 1),
      iprop(wsat (Extra := Extra) ∗ ownE E2 ∗ ownLcAuth 0 ∗ P ∗ F) (n + 1) y := by
  obtain ⟨k', hk', y, hy⟩ := fupd_elim_holds_lc_frame (k := 0) (Nat.succ_le_succ (Nat.zero_le n)) h
  have hk0 : k' = 0 := Nat.le_zero.mp hk'
  subst hk0
  exact ⟨y, hy⟩

/-! ## 5. Infinite Masks & Splittable Namespaces -/

/-- Predicate asserting a `CoPset` contains arbitrarily large positive indices (`Pos.ofNat i ∈ N`). -/
def InfiniteMask (N : CoPset) : Prop :=
  ∀ k : Nat, ∃ i : Nat, k ≤ i ∧ Pos.ofNat i ∈ N

theorem infiniteMask_top : InfiniteMask ⊤ :=
  fun k => ⟨k, Nat.le_refl k, CoPset.mem_full⟩

theorem infiniteMask_of_setInfinite {N : CoPset} (h : Iris.Std.LawfulSet.setInfinite N) :
    InfiniteMask N := by
  intro k
  obtain ⟨p, hpN, hpNot⟩ := h ((List.range k).map Pos.ofNat)
  have hpos : 0 < p.toNat := Pos.Pos_toNat_pos p
  have hof : Pos.ofNat (p.toNat - 1) = p := by
    apply Pos.Pos_toNat_inj
    rw [Pos.toNat_ofNat]
    omega
  refine ⟨p.toNat - 1, ?_, hof.symm ▸ hpN⟩
  by_cases hlt : p.toNat - 1 < k
  · exfalso
    apply hpNot
    exact List.mem_map.mpr ⟨p.toNat - 1, List.mem_range.mpr hlt, hof⟩
  · omega

/-- An infinite `CoPset` namespace supporting unlimited binary splitting into disjoint
    infinite sub-namespaces for allocating independent invariants. -/
structure Namespace where
  mask : CoPset
  infinite : Iris.Std.LawfulSet.setInfinite mask

/-- Root namespace covering `⊤ : CoPset`. -/
@[expose] def nsRoot : Namespace :=
  ⟨⊤, top_infinite⟩

/-- Left child sub-namespace (`CoPset.splitLeft N.mask`). -/
@[expose] def nsLeft (N : Namespace) : Namespace :=
  ⟨CoPset.splitLeft N.mask, splitLeft_infinite N.infinite⟩

/-- Right child sub-namespace (`CoPset.splitRight N.mask`). -/
@[expose] def nsRight (N : Namespace) : Namespace :=
  ⟨CoPset.splitRight N.mask, splitRight_infinite N.infinite⟩

theorem Namespace.infiniteMask (N : Namespace) : InfiniteMask N.mask :=
  infiniteMask_of_setInfinite N.infinite

theorem Namespace.sub_top (N : Namespace) : N.mask ⊆ (⊤ : CoPset) :=
  fun _ _ => CoPset.mem_full

theorem nsDisjoint (N : Namespace) : (nsLeft N).mask ## (nsRight N).mask :=
  splitLeft_disjoint_splitRight N.mask

theorem nsLeft_sub (N : Namespace) : (nsLeft N).mask ⊆ N.mask :=
  fun p hp => CoPset.elemOf_leftRaw_imp N.mask.tree p hp

theorem nsRight_sub (N : Namespace) : (nsRight N).mask ⊆ N.mask :=
  fun p hp => CoPset.elemOf_rightRaw_imp N.mask.tree p hp

theorem nsUnion (N : Namespace) : (nsLeft N).mask ∪ (nsRight N).mask = N.mask :=
  CoPset.splitLeft_union_splitRight N.mask

theorem nsRight_sub_diff_nsLeft (N : Namespace) :
    (nsRight N).mask ⊆ N.mask \ (nsLeft N).mask := by
  intro p hp
  exact CoPset.in_diff.mpr ⟨nsRight_sub N p hp, fun hl => nsDisjoint N p ⟨hl, hp⟩⟩

/-- Countably many pairwise-disjoint infinite sub-namespaces inside `N`. -/
def nsChild (N : Namespace) : Nat → Namespace
  | 0 => nsLeft N
  | k + 1 => nsChild (nsRight N) k

theorem nsChild_sub (N : Namespace) (k : Nat) : (nsChild N k).mask ⊆ N.mask := by
  induction k generalizing N with
  | zero => exact nsLeft_sub N
  | succ k ih =>
    intro p hp
    exact nsRight_sub N p (ih (nsRight N) p hp)

theorem nsChild_disjoint (N : Namespace) {i j : Nat} (hne : i ≠ j) :
    (nsChild N i).mask ## (nsChild N j).mask := by
  induction i generalizing N j with
  | zero =>
    cases j with
    | zero => exact False.elim (hne rfl)
    | succ j' =>
      intro p ⟨hi, hj⟩
      exact nsDisjoint N p ⟨hi, nsChild_sub (nsRight N) j' p hj⟩
  | succ i' ih =>
    cases j with
    | zero =>
      intro p ⟨hi, hj⟩
      exact nsDisjoint N p ⟨hj, nsChild_sub (nsRight N) i' p hi⟩
    | succ j' =>
      exact ih (nsRight N) (fun h => hne (congrArg Nat.succ h))

/-! ## 6. Impredicative Invariants (`inv`, `inv_pers`, `inv_alloc`, `inv_acc`) -/

/-- Impredicative higher-order Iris invariant `inv N P`: there exists an index `i` in mask `N`
    storing `P : MtIPropFor Extra` in the global invariant table. -/
def inv {Extra : Nat → Iris.GFunctor} (N : CoPset) (P : MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(∃ (i : Nat), ⌜Pos.ofNat i ∈ N⌝ ∗ ownI i P)

instance instPersistentInv {Extra : Nat → Iris.GFunctor} (N : CoPset) (P : MtIPropFor Extra) :
    Persistent (inv N P) := by
  unfold inv
  infer_instance

theorem inv_pers {Extra : Nat → Iris.GFunctor} (N : CoPset) (P : MtIPropFor Extra) :
    inv N P ⊢ □ inv N P :=
  Iris.BI.Persistent.persistent.trans Iris.BI.intuitionistically_iff_persistently.mpr

theorem inv_sub {Extra : Nat → Iris.GFunctor} {N1 N2 : CoPset} (hsub : N1 ⊆ N2)
    (P : MtIPropFor Extra) :
    inv N1 P ⊢ inv N2 P := by
  unfold inv
  refine Iris.BI.exists_elim fun i => sep_pure_elim_l fun hi => ?_
  exact (sep_pure_intro_l (hsub _ hi) .rfl).trans
    (Iris.BI.exists_intro (Ψ := fun j => iprop(⌜Pos.ofNat j ∈ N2⌝ ∗ ownI j P)) i)

/-- Authoritative invariant-table frame-preserving allocation update: inserting a fresh key `i`
    into `● M` yields `● (M.alter i (some a)) • ◯ (GenMap.singleton i a)`. -/
private theorem invTable_alloc_update {Extra : Nat → Iris.GFunctor} (M : InvMapFor Extra) (i : Nat)
    (a : Iris.Agree (Iris.Later (Iris.IPre (MtGF Extra))))
    (hfresh : M.car i = none) (hval : ✓ a) :
    (● M : InvElemFor Extra) ~~> ((● (M.alter i (some a))) • (◯ (GenMap.singleton i a))) := by
  apply Auth.auth_update_alloc_ord
  intro n bf hbf hv
  refine ⟨?_, ?_⟩
  · intro k
    change (GenMap.singleton i a).car k • bf.car k ≼ₒ{n} Iris.alter M.car i (some a) k
    by_cases hk : k = i
    · subst hk
      have hbf_i : bf.car k ≼ₒ{n} M.car k := hbf k
      rw [hfresh] at hbf_i
      have hbf_none : bf.car k = none := by
        cases hfk : bf.car k with
        | none => rfl
        | some _ => rw [hfk] at hbf_i; exact False.elim hbf_i
      simp only [GenMap.singleton_map_in, hbf_none, Iris.alter, ↓reduceIte]
      exact ORA.ordN_refl (some a)
    · have hik : i ≠ k := fun h => hk h.symm
      simp only [GenMap.singleton_map_none hk, Iris.alter, hik, ↓reduceIte]
      exact hbf k
  · intro k
    change ✓{n} (Iris.alter M.car i (some a) k)
    by_cases hk : k = i
    · subst hk
      simp only [Iris.alter, ↓reduceIte]
      exact hval.validN
    · have hik : i ≠ k := fun h => hk h.symm
      simp only [Iris.alter, hik, ↓reduceIte]
      exact hv k

/-- **Higher-Order Invariant Allocation (`inv_alloc`)**:
    Given `▷ P` for any `P : MtIPropFor Extra` and an infinite mask `N`, allocate `inv N P` via a
    mask-preserving fancy update `|={E}=> inv N P`. -/
theorem inv_alloc {Extra : Nat → Iris.GFunctor} (N : CoPset) (hinf : InfiniteMask N) (E : CoPset)
    (P : MtIPropFor Extra) :
    iprop(▷ P) ⊢ fupd E E (inv N P) := by
  unfold fupd wsat
  apply Iris.BI.wand_intro
  have h1 : iprop(▷ P ∗ ((∃ entries : List (Nat × MtIPropFor Extra),
        ⌜(entries.map Prod.fst).Nodup⌝ ∗
        ownInvRaw (● toInvTable entries) ∗ ownD (coPsetDiff ⊤ (allocatedSet entries)) ∗ invSlots entries) ∗
        ownE E)) ⊢
      iprop(∃ entries : List (Nat × MtIPropFor Extra), ⌜(entries.map Prod.fst).Nodup⌝ ∗ ▷ P ∗
        ownInvRaw (● toInvTable entries) ∗ ownD (coPsetDiff ⊤ (allocatedSet entries)) ∗
        invSlots entries ∗ ownE E) := by
    refine (Iris.BI.sep_mono .rfl Iris.BI.sep_exists_right.mp).trans ?_
    refine Iris.BI.sep_exists_left.mp.trans (Iris.BI.exists_mono fun entries => ?_)
    refine (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp).trans ?_
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp)).trans ?_
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp))).trans ?_
    refine Iris.BI.sep_comm.mp.trans (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_))
    exact Iris.BI.sep_comm.mp
  refine h1.trans (Iris.BI.exists_elim fun entries => ?_)
  refine sep_pure_elim_l fun hnodup => ?_
  -- Pick a fresh index `i` strictly above all keys in `entries` with `Pos.ofNat i ∈ N`
  let bound := entries.foldl (fun acc p => max acc (p.1 + 1)) 0
  obtain ⟨i, hi_ge, hiN⟩ := hinf bound
  have hnot_mem : i ∉ entries.map Prod.fst := by
    have hlt : ∀ p ∈ entries, p.1 < bound := by
      have hfold : ∀ (l : List (Nat × MtIPropFor Extra)) (init : Nat),
          (∀ x ∈ l, x.1 < l.foldl (fun acc p => max acc (p.1 + 1)) init) ∧
          init ≤ l.foldl (fun acc p => max acc (p.1 + 1)) init := by
        intro l
        induction l with
        | nil => intro init; exact ⟨fun _ h => False.elim (List.not_mem_nil h), Nat.le_refl _⟩
        | cons hd tl ih =>
          intro init
          obtain ⟨htl, hge⟩ := ih (max init (hd.1 + 1))
          refine ⟨fun x hx => ?_, Nat.le_trans (Nat.le_max_left _ _) hge⟩
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_max_right _ _) hge)
          · exact htl x hmem
      exact (hfold entries 0).1
    intro hm
    obtain ⟨p, hmem, heq⟩ := List.mem_map.mp hm
    have hltp := hlt p hmem
    omega
  have hfresh : (toInvTable entries).car i = none := toInvTable_lookup_none hnot_mem
  have hnot_alloc : Pos.ofNat i ∉ allocatedSet entries := by
    intro hm
    obtain ⟨j, hj, heq⟩ := mem_allocatedSet_iff.mp hm
    have hij : i = j := Pos.Pos_ofNat_inj heq
    exact hnot_mem (hij ▸ hj)
  have hsub_d : ({Pos.ofNat i} : CoPset) ⊆ coPsetDiff ⊤ (allocatedSet entries) := by
    intro p hp
    rw [CoPset.in_singleton] at hp; subst hp
    exact coPset_mem_diff.mpr ⟨CoPset.mem_full, hnot_alloc⟩
  have hdiff_eq :
      coPsetDiff (coPsetDiff ⊤ (allocatedSet entries)) ({Pos.ofNat i} : CoPset) =
      coPsetDiff ⊤ (allocatedSet ((i, P) :: entries)) := by
    apply CoPset.ext; intro p
    simp only [allocatedSet, coPset_mem_diff, CoPset.in_union, CoPset.in_singleton]
    constructor
    · rintro ⟨⟨htop, h1⟩, h2⟩
      exact ⟨htop, fun h => h.elim h2 h1⟩
    · rintro ⟨htop, h⟩
      exact ⟨⟨htop, fun h1 => h (Or.inr h1)⟩, fun h2 => h (Or.inl h2)⟩
  rw [ownD_split hsub_d, hdiff_eq]
  -- Authoritative frame-preserving allocation update on `ownInvRaw`
  have hupd : ownInvRaw (● toInvTable entries) ⊢
      |==> (ownInvRaw (● toInvTable ((i, P) :: entries)) ∗ ownI i P) := by
    unfold ownInvRaw ownI
    have hval_a : ✓ invEncode P :=
      ORA.valid_iff_validN.mpr fun _ => Iris.Agree.toAgree_validN
    refine (UPred.bupd_ownM_update (resAt_update
      (invTable_alloc_update (toInvTable entries) i (invEncode P) hfresh hval_a))).trans ?_
    refine Iris.BIUpdate.mono ?_
    rw [resAt_op]
    exact (UPred.ownM_op _ _).mp
  -- Assemble the updated `wsat`, `ownE E`, and `inv N P`
  have hstep :
      iprop(▷ P ∗ ownInvRaw (● toInvTable entries) ∗
        (ownD ({Pos.ofNat i} : CoPset) ∗ ownD (coPsetDiff ⊤ (allocatedSet ((i, P) :: entries)))) ∗
        invSlots entries ∗ ownE E) ⊢
      |==> iprop((∃ e' : List (Nat × MtIPropFor Extra), ⌜(e'.map Prod.fst).Nodup⌝ ∗
        ownInvRaw (● toInvTable e') ∗
        ownD (coPsetDiff ⊤ (allocatedSet e')) ∗ invSlots e') ∗ ownE E ∗ inv N P) := by
    have hre1 :
        iprop(▷ P ∗ ownInvRaw (● toInvTable entries) ∗
          (ownD ({Pos.ofNat i} : CoPset) ∗ ownD (coPsetDiff ⊤ (allocatedSet ((i, P) :: entries)))) ∗
          invSlots entries ∗ ownE E) ⊢
        iprop(ownInvRaw (● toInvTable entries) ∗
          (▷ P ∗ ownD ({Pos.ofNat i} : CoPset) ∗ ownD (coPsetDiff ⊤ (allocatedSet ((i, P) :: entries))) ∗
          invSlots entries ∗ ownE E)) := by
      refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp)).trans ?_
      refine Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)
    refine hre1.trans ((Iris.BI.sep_mono hupd .rfl).trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono ?_)))
    have hnodup' : (((i, P) :: entries).map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hnot_mem, hnodup⟩
    have hinv : ownI i P ⊢ inv N P := by
      unfold inv
      exact (sep_pure_intro_l hiN .rfl).trans
        (Iris.BI.exists_intro (Ψ := fun j => iprop(⌜Pos.ofNat j ∈ N⌝ ∗ ownI j P)) i)
    intro n x hx
    rcases hx with ⟨x1, x2, Hx, ⟨a1, a2, Ha, hAuth, hOwnI⟩, ⟨p1, p2, Hp, hLaterP, ⟨d1, d2, Hd, hDi, ⟨d3, d4, Hd2, hDrest, ⟨s1, s2, Hs, hSlots, hOwnE⟩⟩⟩⟩⟩
    have hord_all : (a1 ⊕ᵣ d3 ⊕ᵣ (p1 ⊕ᵣ d1) ⊕ᵣ s1) ⊕ᵣ (s2 ⊕ᵣ a2) ≼ₒ{n} x.val := by
      have hsub1 : (a1 ⊕ᵣ a2) ⊕ᵣ (p1 ⊕ᵣ d1 ⊕ᵣ d3 ⊕ᵣ s1 ⊕ᵣ s2) ≼ₒ{n} x.val :=
        (ORA.op_monoN_ord Ha
          ((ORA.op_monoN_ord (ORA.ordN_refl p1)
            ((ORA.op_monoN_ord (ORA.ordN_refl d1)
              ((ORA.op_monoN_ord (ORA.ordN_refl d3) Hs).trans Hd2)).trans Hd)).trans Hp)).trans Hx
      exact (ordN_of_eq (by ac_rfl)).trans hsub1
    refine ⟨a1 ⊕ᵣ d3 ⊕ᵣ (p1 ⊕ᵣ d1) ⊕ᵣ s1, s2 ⊕ᵣ a2, hord_all, ?_, ?_⟩
    · refine ⟨_, ⟨(i, P) :: entries, rfl⟩, ?_⟩
      refine ⟨UORA.unit, a1 ⊕ᵣ d3 ⊕ᵣ (p1 ⊕ᵣ d1) ⊕ᵣ s1, ordN_of_eq UORA.unit_left_id, hnodup', ?_⟩
      refine ⟨a1, d3 ⊕ᵣ (p1 ⊕ᵣ d1) ⊕ᵣ s1, ORA.ordN_refl _, hAuth, ?_⟩
      refine ⟨d3, (p1 ⊕ᵣ d1) ⊕ᵣ s1, ORA.ordN_refl _, hDrest, ?_⟩
      refine ⟨p1 ⊕ᵣ d1, s1, ORA.ordN_refl _, ?_, hSlots⟩
      exact Or.inl ⟨p1, d1, ORA.ordN_refl _, hLaterP, hDi⟩
    · refine ⟨s2, a2, ORA.ordN_refl _, hOwnE, ?_⟩
      exact hinv n ⟨a2, _⟩ hOwnI
  exact hstep.trans le_upd_bupd

/-- Allocate `inv N P` directly from `P` (using `P ⊢ ▷ P`). -/
theorem inv_alloc_now {Extra : Nat → Iris.GFunctor} (N : CoPset) (hinf : InfiniteMask N)
    (E : CoPset) (P : MtIPropFor Extra) :
    P ⊢ fupd E E (inv N P) :=
  Iris.BI.later_intro.trans (inv_alloc N hinf E P)

/-- Allocate `inv N.mask P` in a `Namespace`. -/
theorem inv_alloc_ns {Extra : Nat → Iris.GFunctor} (N : Namespace) (E : CoPset)
    (P : MtIPropFor Extra) :
    iprop(▷ P) ⊢ fupd E E (inv N.mask P) :=
  inv_alloc N.mask N.infiniteMask E P

/-! ## 7. Opening & Closing Higher-Order Invariants (`inv_acc`, `inv_acc_timeless`, `inv_acc_lc`) -/

/-- Extract the agreement between `ownInvRaw (● toInvTable entries)` and `ownI i P`:
    at any step index `n`, `(i, Q) ∈ entries` for some `Q` such that `▷ P` and `▷ Q` coincide
    at step index `n` (via `IProp.fold_unfold` + `Agree` + `Later`). -/
private theorem inv_table_lookup_later {Extra : Nat → Iris.GFunctor} {n : Nat}
    {x : ValidAt (IResUR (MtGF Extra)) n}
    {entries : List (Nat × MtIPropFor Extra)} {i : Nat} {P : MtIPropFor Extra}
    (h : iprop(ownInvRaw (● toInvTable entries) ∗ ownI i P) n x) :
    ∃ Q, (i, Q) ∈ entries ∧ iprop(▷ P) ≡{n}≡ iprop(▷ Q) := by
  have hcomb : (UPred.ownM (resAt (Extra := Extra) 0 InvGName
      ((● toInvTable entries) • (◯ GenMap.singleton i (invEncode P)))) : MtIPropFor Extra) n x := by
    rw [resAt_op]
    exact (UPred.ownM_op _ _).mpr n x h
  have hval : ✓{n} (resAt (Extra := Extra) 0 InvGName
      ((● toInvTable entries) • (◯ GenMap.singleton i (invEncode P)))) :=
    UPred.ownM_valid _ n x hcomb
  have hv0 : ✓{n} ((● toInvTable entries) • (◯ GenMap.singleton i (invEncode P)) : InvElemFor Extra) :=
    resAt_validN.mp hval
  obtain ⟨⟨c, hc⟩, _⟩ := Auth.both_validN_frame.mp hv0
  have hord_i : (GenMap.singleton i (invEncode P)).car i • c.car i ≼ₒ{n} (toInvTable entries).car i :=
    hc i
  rw [GenMap.singleton_map_in] at hord_i
  cases hlook : (toInvTable entries).car i with
  | none =>
    rw [hlook] at hord_i
    cases hci : c.car i <;> rw [hci] at hord_i <;> exact False.elim hord_i
  | some ag =>
    rw [hlook] at hord_i
    obtain ⟨Q, hmem, rfl⟩ := toInvTable_lookup_mem hlook
    refine ⟨Q, hmem, ?_⟩
    have hord_ag : invEncode P ≼ₒ{n} invEncode Q := by
      have h1 : some (invEncode P) ≼ₒ{n} some (invEncode P) • c.car i := by
        cases hci : c.car i with
        | none => exact ORA.ordN_refl _
        | some agr => exact ORA.ordN_of_ord n (IncOrd.inc_ord ⟨agr, rfl⟩)
      have h2 := ORA.ordN_trans h1 hord_i
      cases h2 with
      | inl hd => exact ORA.ordN_of_dist hd
      | inr ho => exact ho
    have hdist_later : Iris.Later.next (IProp.unfold (MtGF Extra) P) ≡{n}≡
        Iris.Later.next (IProp.unfold (MtGF Extra) Q) :=
      Iris.Agree.toAgree_ordN.mp hord_ag
    cases n with
    | zero =>
      exact UPred.later_contractive.distLater_dist (fun k hk => absurd hk (Nat.not_lt_zero k))
    | succ k =>
      have hdist_pre : IProp.unfold (MtGF Extra) P ≡{k}≡ IProp.unfold (MtGF Extra) Q :=
        hdist_later k (Nat.lt_succ_self k)
      have hdist_pq : P ≡{k}≡ Q := by
        rw [← IProp.fold_unfold (MtGF Extra) P, ← IProp.fold_unfold (MtGF Extra) Q]
        exact (IProp.fold (MtGF Extra)).ne.ne hdist_pre
      exact UPred.later_contractive.distLater_dist (distLater_succ.mpr hdist_pq)

/-- Extract a single slot `(i, Q)` out of `invSlots entries` given `(i, Q) ∈ entries`, returning
    the slot together with the wand to put any replacement `invSlot i Q` back into `invSlots entries`. -/
private theorem invSlots_extract {Extra : Nat → Iris.GFunctor}
    {entries : List (Nat × MtIPropFor Extra)} {i : Nat} {Q : MtIPropFor Extra}
    (hmem : (i, Q) ∈ entries) :
    invSlots entries ⊢ iprop(invSlot i Q ∗ (invSlot i Q -∗ invSlots entries)) := by
  induction entries with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨j, R⟩
    unfold invSlots
    rcases List.mem_cons.mp hmem with heq | htl
    · injection heq with hi hq; subst hi; subst hq
      refine Iris.BI.sep_mono .rfl ?_
      apply Iris.BI.wand_intro
      exact Iris.BI.sep_comm.mp
    · refine (Iris.BI.sep_mono .rfl (ih htl)).trans ?_
      refine Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)
      |>.trans (Iris.BI.sep_mono .rfl ?_)
      apply Iris.BI.wand_intro
      refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
      exact Iris.BI.wand_elim .rfl

/-- **Higher-Order Invariant Opening & Closing (`inv_acc`)**:
    When `N ⊆ E`, opening `inv N P` strips `N` from the mask (`E → E \ N`), provides `▷ P`,
    and returns a closing view-shift `(▷ P -∗ |={E \ N, E}=> emp)` that restores `E`. -/
theorem inv_acc {Extra : Nat → Iris.GFunctor} (N E : CoPset) (hsub : N ⊆ E)
    (P : MtIPropFor Extra) :
    inv N P ⊢ fupd E (E \ N) iprop(▷ P ∗ (▷ P -∗ fupd (E \ N) E emp)) := by
  unfold inv
  refine Iris.BI.exists_elim fun i => ?_
  refine sep_pure_elim_l fun hiN => ?_
  have hiE : Pos.ofNat i ∈ E := hsub _ hiN
  have hsub_i_E : ({Pos.ofNat i} : CoPset) ⊆ E := fun p hp => (CoPset.in_singleton.mp hp) ▸ hiE
  have hsub_EN_Ei : coPsetDiff E N ⊆ coPsetDiff E ({Pos.ofNat i} : CoPset) := by
    intro p hp
    rcases coPset_mem_diff.mp hp with ⟨hpE, hpNotN⟩
    exact coPset_mem_diff.mpr ⟨hpE, fun hpi => hpNotN ((CoPset.in_singleton.mp hpi) ▸ hiN)⟩
  unfold fupd
  apply Iris.BI.wand_intro
  intro n x hx
  -- Unpack `ownI i P`, `wsat`, and `ownE E`
  rcases hx with ⟨xi, xwe, Hx, hOwnI, ⟨xw, xe, Hwe, ⟨_, ⟨entries, rfl⟩, ⟨xnd, xw1, Hw1, hnodup, ⟨xa, xw2, Hw2, hAuth, ⟨xd, xs, Hw3, hDfree, hSlots⟩⟩⟩⟩, hOwnE⟩⟩
  have hord_base : xi ⊕ᵣ (xnd ⊕ᵣ xa ⊕ᵣ xd ⊕ᵣ xs) ⊕ᵣ xe ≼ₒ{n} x.val := by
    have hws : xnd ⊕ᵣ xa ⊕ᵣ xd ⊕ᵣ xs ≼ₒ{n} xw :=
      (ORA.op_monoN_ord (ORA.ordN_refl xnd)
        ((ORA.op_monoN_ord (ORA.ordN_refl xa) Hw3).trans Hw2)).trans Hw1
    exact (ORA.op_monoN_ord (ORA.ordN_refl xi)
      ((ORA.op_monoN_ord hws (ORA.ordN_refl xe)).trans Hwe)).trans Hx
  -- Step 1: Lookup `i` in `entries` to get `(i, Q) ∈ entries` with `▷ P ≡{n}≡ ▷ Q`
  have hAuthI_valid : ✓{n} (xa ⊕ᵣ xi) := by
    have hord : (xa ⊕ᵣ xi) ⊕ᵣ (xnd ⊕ᵣ xd ⊕ᵣ xs ⊕ᵣ xe) ≼ₒ{n} x.val :=
      (ordN_of_eq (by ac_rfl)).trans hord_base
    exact ORA.validN_op_left (ORA.validN_of_ordN hord x.property)
  have hAuthI : iprop(ownInvRaw (● toInvTable entries) ∗ ownI i P) n ⟨xa ⊕ᵣ xi, hAuthI_valid⟩ :=
    ⟨xa, xi, ORA.ordN_refl _, hAuth, hOwnI⟩
  obtain ⟨Q, hmem, hPQ_dist⟩ := inv_table_lookup_later hAuthI
  -- Step 2: Extract `invSlot i Q` from `invSlots entries`
  have hslot_ext := invSlots_extract hmem n ⟨xs, _⟩ hSlots
  rcases hslot_ext with ⟨xslot, xrest, Hxs, hSlot, hRest⟩
  -- Step 3: Split `ownE E` into `ownE {i}` + `ownE (E \ N)` + `ownE ((E \ {i}) \ (E \ N))`
  rw [ownE_split hsub_i_E, ownE_split hsub_EN_Ei] at hOwnE
  rcases hOwnE with ⟨xe_i, xe_rest, Hxe, hEi, ⟨xe_EN, xe_Nmi, Hxe2, hEEN, hENmi⟩⟩
  have hord_split : xi ⊕ᵣ (xnd ⊕ᵣ xa ⊕ᵣ xd ⊕ᵣ xslot ⊕ᵣ xrest) ⊕ᵣ (xe_i ⊕ᵣ xe_EN ⊕ᵣ xe_Nmi) ≼ₒ{n} x.val := by
    have hxe_all : xe_i ⊕ᵣ xe_EN ⊕ᵣ xe_Nmi ≼ₒ{n} xe :=
      (ORA.op_monoN_ord (ORA.ordN_refl xe_i) Hxe2).trans Hxe
    have hws_all : xnd ⊕ᵣ xa ⊕ᵣ xd ⊕ᵣ xslot ⊕ᵣ xrest ≼ₒ{n} xnd ⊕ᵣ xa ⊕ᵣ xd ⊕ᵣ xs :=
      ORA.op_monoN_ord (ORA.ordN_refl xnd)
        (ORA.op_monoN_ord (ORA.ordN_refl xa) (ORA.op_monoN_ord (ORA.ordN_refl xd) Hxs))
    exact (ORA.op_monoN_ord (ORA.ordN_refl xi) (ORA.op_monoN_ord hws_all hxe_all)).trans hord_base
  -- Step 4: Rule out right branch of `invSlot i Q` using `ownE {i}` disjointness
  have hslot_v : ✓{n} xslot := by
    have hord : xslot ⊕ᵣ (xi ⊕ᵣ xnd ⊕ᵣ xa ⊕ᵣ xd ⊕ᵣ xrest ⊕ᵣ xe_i ⊕ᵣ xe_EN ⊕ᵣ xe_Nmi) ≼ₒ{n} x.val :=
      (ordN_of_eq (by ac_rfl)).trans hord_split
    exact ORA.validN_op_left (ORA.validN_of_ordN hord x.property)
  have hLeft : iprop(▷ Q ∗ ownD ({Pos.ofNat i} : CoPset)) n ⟨xslot, hslot_v⟩ := by
    rcases hSlot with hL | hR
    · exact hL
    · exfalso
      have hv_ee : ✓{n} (xslot ⊕ᵣ xe_i) := by
        have hord : (xslot ⊕ᵣ xe_i) ⊕ᵣ (xi ⊕ᵣ xnd ⊕ᵣ xa ⊕ᵣ xd ⊕ᵣ xrest ⊕ᵣ xe_EN ⊕ᵣ xe_Nmi) ≼ₒ{n} x.val :=
          (ordN_of_eq (by ac_rfl)).trans hord_split
        exact ORA.validN_op_left (ORA.validN_of_ordN hord x.property)
      exact ownE_disjoint_false (CoPset.in_singleton.mpr rfl) (CoPset.in_singleton.mpr rfl)
        n ⟨xslot ⊕ᵣ xe_i, hv_ee⟩ ⟨xslot, xe_i, ORA.ordN_refl _, hR, hEi⟩
  rcases hLeft with ⟨xq, xdi, Hxslot, hLaterQ, hDi⟩
  have hord_full : xi ⊕ᵣ (xnd ⊕ᵣ xa ⊕ᵣ xd ⊕ᵣ (xq ⊕ᵣ xdi) ⊕ᵣ xrest) ⊕ᵣ (xe_i ⊕ᵣ xe_EN ⊕ᵣ xe_Nmi) ≼ₒ{n} x.val :=
    (ORA.op_monoN_ord (ORA.ordN_refl xi)
      (ORA.op_monoN_ord
        (ORA.op_monoN_ord (ORA.ordN_refl xnd)
          (ORA.op_monoN_ord (ORA.ordN_refl xa)
            (ORA.op_monoN_ord (ORA.ordN_refl xd)
              (ORA.op_monoN_ord Hxslot (ORA.ordN_refl xrest)))))
        (ORA.ordN_refl _))).trans hord_split
  -- Step 5: Re-pack `wsat` with `Or.inr (ownE {i})` in slot `i`, return `▷ P` + closing wand
  have hSlots'_v : ✓{n} (xrest ⊕ᵣ xe_i) := by
    have hord : (xrest ⊕ᵣ xe_i) ⊕ᵣ (xi ⊕ᵣ xnd ⊕ᵣ xa ⊕ᵣ xd ⊕ᵣ xq ⊕ᵣ xdi ⊕ᵣ xe_EN ⊕ᵣ xe_Nmi) ≼ₒ{n} x.val :=
      (ordN_of_eq (by ac_rfl)).trans hord_full
    exact ORA.validN_op_left (ORA.validN_of_ordN hord x.property)
  have hSlots' : invSlots entries n ⟨xrest ⊕ᵣ xe_i, hSlots'_v⟩ :=
    hRest n xe_i (Nat.le_refl n) hSlots'_v (Or.inr hEi)
  have hxq_v : ✓{n} xq := ORA.validN_op_left (ORA.validN_of_ordN Hxslot hslot_v)
  have hLaterP : iprop(▷ P) n ⟨xq, hxq_v⟩ :=
    (hPQ_dist n xq (Nat.le_refl n) hxq_v).mpr hLaterQ
  have hClose_v : ✓{n} (xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi) := by
    have hord : (xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi) ⊕ᵣ (xnd ⊕ᵣ xa ⊕ᵣ xd ⊕ᵣ xrest ⊕ᵣ xe_i ⊕ᵣ xe_EN ⊕ᵣ xq) ≼ₒ{n} x.val :=
      (ordN_of_eq (by ac_rfl)).trans hord_full
    exact ORA.validN_op_left (ORA.validN_of_ordN hord x.property)
  have hClose : iprop(▷ P -∗ fupd (E \ N) E emp) n ⟨xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi, hClose_v⟩ := by
    intro m1 xp Hm1 Hv1 hP_m1
    intro m2 xwe2 Hm2 Hv2 ⟨xw2, xe_EN2, Hwe2, ⟨_, ⟨entries2, rfl⟩, ⟨xnd2, xw21, Hw21, hnodup2, ⟨xa2, xw22, Hw22, hAuth2, ⟨xd2, xs2, Hw23, hDfree2, hSlots2⟩⟩⟩⟩, hEEN2⟩
    have hm_le : m2 ≤ n := Nat.le_trans Hm2 Hm1
    have hord2_base : ((xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi) ⊕ᵣ xp) ⊕ᵣ (xnd2 ⊕ᵣ xa2 ⊕ᵣ xd2 ⊕ᵣ xs2) ⊕ᵣ xe_EN2 ≼ₒ{m2}
        ((xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi) ⊕ᵣ xp) ⊕ᵣ xwe2 := by
      have hws2 : xnd2 ⊕ᵣ xa2 ⊕ᵣ xd2 ⊕ᵣ xs2 ≼ₒ{m2} xw2 :=
        (ORA.op_monoN_ord (ORA.ordN_refl xnd2)
          ((ORA.op_monoN_ord (ORA.ordN_refl xa2) Hw23).trans Hw22)).trans Hw21
      exact ORA.op_monoN_ord (ORA.ordN_refl _) ((ORA.op_monoN_ord hws2 (ORA.ordN_refl xe_EN2)).trans Hwe2)
    have hAuthI2_v : ✓{m2} (xa2 ⊕ᵣ xi) := by
      have hord : (xa2 ⊕ᵣ xi) ⊕ᵣ (xdi ⊕ᵣ xe_Nmi ⊕ᵣ xp ⊕ᵣ xnd2 ⊕ᵣ xd2 ⊕ᵣ xs2 ⊕ᵣ xe_EN2) ≼ₒ{m2}
          ((xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi) ⊕ᵣ xp) ⊕ᵣ xwe2 :=
        (ordN_of_eq (by ac_rfl)).trans hord2_base
      exact ORA.validN_op_left (ORA.validN_of_ordN hord Hv2)
    have hOwnI_m2 : ownI i P m2 ⟨xi, ORA.validN_op_right hAuthI2_v⟩ :=
      (ownI i P).mono hOwnI (ORA.ordN_refl _) hm_le
    obtain ⟨Q2, hmem2, hPQ2_dist⟩ :=
      inv_table_lookup_later (n := m2) (x := ⟨xa2 ⊕ᵣ xi, hAuthI2_v⟩) ⟨xa2, xi, ORA.ordN_refl _, hAuth2, hOwnI_m2⟩
    rcases invSlots_extract hmem2 m2 ⟨xs2, _⟩ hSlots2 with ⟨xslot2, xrest2, Hxs2, hSlot2, hRest2⟩
    have hord2_split : ((xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi) ⊕ᵣ xp) ⊕ᵣ (xnd2 ⊕ᵣ xa2 ⊕ᵣ xd2 ⊕ᵣ xslot2 ⊕ᵣ xrest2) ⊕ᵣ xe_EN2 ≼ₒ{m2}
        ((xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi) ⊕ᵣ xp) ⊕ᵣ xwe2 :=
      (ORA.op_monoN_ord (ORA.ordN_refl _)
        (ORA.op_monoN_ord
          (ORA.op_monoN_ord (ORA.ordN_refl xnd2)
            (ORA.op_monoN_ord (ORA.ordN_refl xa2) (ORA.op_monoN_ord (ORA.ordN_refl xd2) Hxs2)))
          (ORA.ordN_refl xe_EN2))).trans hord2_base
    have hslot2_v : ✓{m2} xslot2 := by
      have hord : xslot2 ⊕ᵣ (xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi ⊕ᵣ xp ⊕ᵣ xnd2 ⊕ᵣ xa2 ⊕ᵣ xd2 ⊕ᵣ xrest2 ⊕ᵣ xe_EN2) ≼ₒ{m2}
          ((xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi) ⊕ᵣ xp) ⊕ᵣ xwe2 :=
        (ordN_of_eq (by ac_rfl)).trans hord2_split
      exact ORA.validN_op_left (ORA.validN_of_ordN hord Hv2)
    have hEi2 : ownE (Extra := Extra) ({Pos.ofNat i} : CoPset) m2 ⟨xslot2, hslot2_v⟩ := by
      rcases hSlot2 with hL2 | hR2
      · exfalso
        rcases hL2 with ⟨xq2, xdi2, Hsl2, _, hDi2⟩
        have hv_dd : ✓{m2} (xdi ⊕ᵣ xdi2) := by
          have hord2_sl : ((xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi) ⊕ᵣ xp) ⊕ᵣ
              (xnd2 ⊕ᵣ xa2 ⊕ᵣ xd2 ⊕ᵣ (xq2 ⊕ᵣ xdi2) ⊕ᵣ xrest2) ⊕ᵣ xe_EN2 ≼ₒ{m2}
              ((xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi) ⊕ᵣ xp) ⊕ᵣ xwe2 :=
            (ORA.op_monoN_ord (ORA.ordN_refl _)
              (ORA.op_monoN_ord
                (ORA.op_monoN_ord (ORA.ordN_refl xnd2)
                  (ORA.op_monoN_ord (ORA.ordN_refl xa2)
                    (ORA.op_monoN_ord (ORA.ordN_refl xd2) (ORA.op_monoN_ord Hsl2 (ORA.ordN_refl xrest2)))))
                (ORA.ordN_refl xe_EN2))).trans hord2_split
          have hord : (xdi ⊕ᵣ xdi2) ⊕ᵣ (xe_Nmi ⊕ᵣ xi ⊕ᵣ xp ⊕ᵣ xnd2 ⊕ᵣ xa2 ⊕ᵣ xd2 ⊕ᵣ xq2 ⊕ᵣ xrest2 ⊕ᵣ xe_EN2) ≼ₒ{m2}
              ((xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi) ⊕ᵣ xp) ⊕ᵣ xwe2 :=
            (ordN_of_eq (by ac_rfl)).trans hord2_sl
          exact ORA.validN_op_left (ORA.validN_of_ordN hord Hv2)
        have hDi_m2 : ownD (Extra := Extra) ({Pos.ofNat i} : CoPset) m2 ⟨xdi, ORA.validN_op_left hv_dd⟩ :=
          (ownD (Extra := Extra) _).mono hDi (ORA.ordN_refl _) hm_le
        exact ownD_disjoint_false (CoPset.in_singleton.mpr rfl) (CoPset.in_singleton.mpr rfl)
          m2 ⟨xdi ⊕ᵣ xdi2, hv_dd⟩ ⟨xdi, xdi2, ORA.ordN_refl _, hDi_m2, hDi2⟩
      · exact hR2
    have hSlots2'_v : ✓{m2} (xrest2 ⊕ᵣ (xp ⊕ᵣ xdi)) := by
      have hord : (xrest2 ⊕ᵣ (xp ⊕ᵣ xdi)) ⊕ᵣ (xe_Nmi ⊕ᵣ xi ⊕ᵣ xnd2 ⊕ᵣ xa2 ⊕ᵣ xd2 ⊕ᵣ xslot2 ⊕ᵣ xe_EN2) ≼ₒ{m2}
          ((xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi) ⊕ᵣ xp) ⊕ᵣ xwe2 :=
        (ordN_of_eq (by ac_rfl)).trans hord2_split
      exact ORA.validN_op_left (ORA.validN_of_ordN hord Hv2)
    have hP_m2 : iprop(▷ P) m2 ⟨xp, ORA.validN_op_left (ORA.validN_op_right hSlots2'_v)⟩ :=
      iprop(▷ P).mono hP_m1 (ORA.ordN_refl _) Hm2
    have hQ2_m2 : iprop(▷ Q2) m2 ⟨xp, ORA.validN_op_left (ORA.validN_op_right hSlots2'_v)⟩ :=
      (hPQ2_dist m2 xp (Nat.le_refl m2) _).mp hP_m2
    have hDi_m2 : ownD (Extra := Extra) ({Pos.ofNat i} : CoPset) m2 ⟨xdi, ORA.validN_op_right (ORA.validN_op_right hSlots2'_v)⟩ :=
      (ownD (Extra := Extra) _).mono hDi (ORA.ordN_refl _) hm_le
    have hSlots2' : invSlots entries2 m2 ⟨xrest2 ⊕ᵣ (xp ⊕ᵣ xdi), hSlots2'_v⟩ :=
      hRest2 m2 (xp ⊕ᵣ xdi) (Nat.le_refl m2) hSlots2'_v (Or.inl ⟨xp, xdi, ORA.ordN_refl _, hQ2_m2, hDi_m2⟩)
    have hEfull_v : ✓{m2} (xslot2 ⊕ᵣ (xe_EN2 ⊕ᵣ xe_Nmi)) := by
      have hord : (xslot2 ⊕ᵣ (xe_EN2 ⊕ᵣ xe_Nmi)) ⊕ᵣ (xdi ⊕ᵣ xi ⊕ᵣ xp ⊕ᵣ xnd2 ⊕ᵣ xa2 ⊕ᵣ xd2 ⊕ᵣ xrest2) ≼ₒ{m2}
          ((xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi) ⊕ᵣ xp) ⊕ᵣ xwe2 :=
        (ordN_of_eq (by ac_rfl)).trans hord2_split
      exact ORA.validN_op_left (ORA.validN_of_ordN hord Hv2)
    have hENmi_m2 : ownE (Extra := Extra) (coPsetDiff (coPsetDiff E ({Pos.ofNat i} : CoPset)) (coPsetDiff E N)) m2
        ⟨xe_Nmi, ORA.validN_op_right (ORA.validN_op_right hEfull_v)⟩ :=
      (ownE (Extra := Extra) _).mono hENmi (ORA.ordN_refl _) hm_le
    have hEfull : ownE (Extra := Extra) E m2 ⟨xslot2 ⊕ᵣ (xe_EN2 ⊕ᵣ xe_Nmi), hEfull_v⟩ := by
      rw [ownE_split hsub_i_E, ownE_split hsub_EN_Ei]
      exact ⟨xslot2, xe_EN2 ⊕ᵣ xe_Nmi, ORA.ordN_refl _, hEi2, ⟨xe_EN2, xe_Nmi, ORA.ordN_refl _, hEEN2, hENmi_m2⟩⟩
    have hRes2 : iprop(wsat (Extra := Extra) ∗ ownE E ∗ emp) m2 ⟨((xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi) ⊕ᵣ xp) ⊕ᵣ xwe2, Hv2⟩ := by
      refine ⟨xnd2 ⊕ᵣ (xa2 ⊕ᵣ (xd2 ⊕ᵣ (xrest2 ⊕ᵣ (xp ⊕ᵣ xdi)))),
              (xslot2 ⊕ᵣ (xe_EN2 ⊕ᵣ xe_Nmi)) ⊕ᵣ xi, ?_, ?_, ?_⟩
      · exact (ordN_of_eq (by ac_rfl)).trans hord2_split
      · refine ⟨_, ⟨entries2, rfl⟩, ?_⟩
        refine ⟨xnd2, xa2 ⊕ᵣ (xd2 ⊕ᵣ (xrest2 ⊕ᵣ (xp ⊕ᵣ xdi))), ORA.ordN_refl _, hnodup2, ?_⟩
        exact ⟨xa2, xd2 ⊕ᵣ (xrest2 ⊕ᵣ (xp ⊕ᵣ xdi)), ORA.ordN_refl _, hAuth2,
          ⟨xd2, xrest2 ⊕ᵣ (xp ⊕ᵣ xdi), ORA.ordN_refl _, hDfree2, hSlots2'⟩⟩
      · exact ⟨xslot2 ⊕ᵣ (xe_EN2 ⊕ᵣ xe_Nmi), xi, ORA.ordN_refl _, hEfull, ORA.ordN_unit⟩
    exact le_upd_intro m2 _ hRes2
  have hRes1 : iprop(wsat (Extra := Extra) ∗ ownE (E \ N) ∗ ▷ P ∗ (▷ P -∗ fupd (E \ N) E emp)) n x := by
    refine ⟨xnd ⊕ᵣ (xa ⊕ᵣ (xd ⊕ᵣ (xrest ⊕ᵣ xe_i))), xe_EN ⊕ᵣ (xq ⊕ᵣ (xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi)), ?_, ?_, ?_⟩
    · exact (ordN_of_eq (by ac_rfl)).trans hord_full
    · refine ⟨_, ⟨entries, rfl⟩, ?_⟩
      refine ⟨xnd, xa ⊕ᵣ (xd ⊕ᵣ (xrest ⊕ᵣ xe_i)), ORA.ordN_refl _, hnodup, ?_⟩
      exact ⟨xa, xd ⊕ᵣ (xrest ⊕ᵣ xe_i), ORA.ordN_refl _, hAuth, ⟨xd, xrest ⊕ᵣ xe_i, ORA.ordN_refl _, hDfree, hSlots'⟩⟩
    · exact ⟨xe_EN, xq ⊕ᵣ (xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi), ORA.ordN_refl _, hEEN,
        ⟨xq, xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi, ORA.ordN_refl _, hLaterP, hClose⟩⟩
  exact le_upd_intro n x hRes1

/-- Convenience variant of `inv_acc` for timeless invariants: strips `▷` immediately via
    `fupd_timeless` and lifts `P` back into `▷ P` on closing. -/
theorem inv_acc_timeless {Extra : Nat → Iris.GFunctor} (N E : CoPset) (hsub : N ⊆ E)
    (P : MtIPropFor Extra) [Iris.BI.Timeless P] :
    inv N P ⊢ fupd E (E \ N) iprop(P ∗ (P -∗ fupd (E \ N) E emp)) := by
  refine (inv_acc N E hsub P).trans (fupd_elim ?_)
  have hclose : iprop(▷ P -∗ fupd (E \ N) E emp) ⊢ iprop(P -∗ fupd (E \ N) E emp) :=
    Iris.BI.wand_mono Iris.BI.later_intro .rfl
  exact (Iris.BI.sep_mono (fupd_timeless (E := E \ N)) hclose).trans fupd_frame_r

/-- Non-timeless invariant opening using 1 later credit (`£ 1`): opens `inv N P` via `inv_acc`
    and immediately eliminates `▷ P` to `P` via `lc_fupd_elim_later`. -/
theorem inv_acc_lc {Extra : Nat → Iris.GFunctor} (N E : CoPset) (hsub : N ⊆ E)
    (P : MtIPropFor Extra) :
    iprop(inv N P ∗ (£ 1 : MtIPropFor Extra)) ⊢
      fupd E (E \ N) iprop(P ∗ (P -∗ fupd (E \ N) E emp)) := by
  refine (Iris.BI.sep_mono (inv_acc N E hsub P) .rfl).trans ?_
  refine fupd_frame_r.trans (fupd_elim ?_)
  have hshuf :
      iprop((▷ P ∗ (▷ P -∗ fupd (E \ N) E emp)) ∗ (£ 1 : MtIPropFor Extra)) ⊢
      iprop(((£ 1 : MtIPropFor Extra) ∗ ▷ P) ∗ (▷ P -∗ fupd (E \ N) E emp)) :=
    Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans
      (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)))
  refine hshuf.trans ?_
  have helim : iprop((£ 1 : MtIPropFor Extra) ∗ ▷ P) ⊢ fupd (E \ N) (E \ N) P :=
    Iris.BI.wand_elim (Iris.BI.wand_entails (Iris.lc_fupd_elim_later (E := E \ N)))
  have hclose : iprop(▷ P -∗ fupd (E \ N) E emp) ⊢ iprop(P -∗ fupd (E \ N) E emp) :=
    Iris.BI.wand_mono Iris.BI.later_intro .rfl
  exact (Iris.BI.sep_mono helim hclose).trans fupd_frame_r

/-- Wand-and-implication form of `inv_acc_lc`:
    `⊢ inv N P -∗ £ 1 -∗ (⌜N ⊆ E⌝ → |={E, E \ N}=> (P ∗ (P -∗ |={E \ N, E}=> emp)))`. -/
theorem inv_acc_lc_wand {Extra : Nat → Iris.GFunctor} (N E : CoPset) (P : MtIPropFor Extra) :
    (emp : MtIPropFor Extra) ⊢
      iprop(inv N P -∗ (£ 1 : MtIPropFor Extra) -∗
        (⌜N ⊆ E⌝ → |={E, E \ N}=> (P ∗ (P -∗ |={E \ N, E}=> emp)))) := by
  refine Iris.BI.wand_intro (Iris.BI.emp_sep.mp.trans (Iris.BI.wand_intro ?_))
  refine Iris.BI.imp_intro ?_
  refine Iris.BI.and_comm.mp.trans (Iris.BI.pure_elim_left fun hsub => ?_)
  exact inv_acc_lc N E hsub P

end AtomSep.MtIris
