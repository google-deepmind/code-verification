/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Concurrent.World
public import Iris.BI.Updates
public import Iris.BI.LaterCredits

/-!
# Impredicative Invariants, Fancy Updates & Later Credits (`ProofLib.X86.Concurrent.Invariants`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib.X86:Proof`, zero `Arm64` imports).
- **Purpose**: Implements Iris world satisfaction (`wsat`), Iris 4.0's later-eliminating update
  (`le_upd`) and later credits (`LaterCredits`, `BILaterCredits`, `BIBUpdLaterCredits`,
  `BIFUpdLaterCredits`, `£ n`, `lc_zero`, `lc_succ`, `lc_fupd_elim_later`), the fancy update
  modality (`fupd E1 E2 P` / `|={E1,E2}=> P` with `FUpd`, `BIFUpdate`, `BIUpdateFUpdate`),
  adequacy elimination helpers (`fupd_elim_holds*`), splittable infinite namespaces (`Namespace`,
  `nsRoot`, `nsLeft`, `nsRight`, `nsChild`), and impredicative higher-order invariants (`inv N P`,
  `inv_alloc`, `inv_open`, `inv_open_timeless`, `inv_open_lc`) over `X86MtIPropFor Extra`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace X86.Concurrent

open Iris Iris.BI Iris.OFE Iris.ORA Iris.UORA Iris.CMRA View

/-! ## 0. Small BI & Resource-Order Helpers -/

private abbrev iresOp {Extra : ExtraGF} (a b : IResUR (X86MtGF Extra)) :
    IResUR (X86MtGF Extra) := ORA.op a b
local infixr:70 " ⊕ᵣ " => iresOp

private instance instAssocIResOp {Extra : ExtraGF} : Std.Associative (iresOp (Extra := Extra)) :=
  ⟨fun _ _ _ => ORA.assoc.symm⟩
private instance instCommIResOp {Extra : ExtraGF} : Std.Commutative (iresOp (Extra := Extra)) :=
  ⟨fun _ _ => ORA.comm⟩
private theorem ordN_of_eq {Extra : ExtraGF} {n : Nat} {a b : IResUR (X86MtGF Extra)}
    (h : a = b) : a ≼ₒ{n} b := h ▸ ORA.ordN_refl _

private theorem sep_pure_intro_l {Extra : ExtraGF} {φ : Prop} {P Q : X86MtIPropFor Extra}
    (hφ : φ) (h : P ⊢ Q) : P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono (Iris.BI.pure_intro hφ) h)

private theorem sep_pure_elim_l {Extra : ExtraGF} {φ : Prop} {P Q : X86MtIPropFor Extra}
    (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  Iris.BI.pure_elim φ
    ((Iris.BI.sep_mono .rfl Iris.BI.Affine.affine).trans Iris.BI.sep_emp.mp)
    (fun hφ => ((Iris.BI.sep_mono Iris.BI.Affine.affine .rfl).trans Iris.BI.emp_sep.mp).trans (h hφ))

/-! ## 1. Enabled & Disabled Mask Ownership (`ownE` at `γ = 0`, `ownD` at `γ = 1`) -/

abbrev DisabledMaskGName : GName := 1

/-- Own disabled-invariant mask `D : CoPset` at slot `1`, ghost name `1`. -/
def ownD {Extra : ExtraGF} (D : CoPset) : X86MtIPropFor Extra :=
  ownConstSlot 1 rfl DisabledMaskGName (.set D)

theorem ownD_empty {Extra : ExtraGF} : ownD (Extra := Extra) ∅ = (iprop(emp) : X86MtIPropFor Extra) :=
  ownConstSlot_unit 1 rfl DisabledMaskGName

theorem ownD_union_of_disj {Extra : ExtraGF} {D1 D2 : CoPset} (h : coPsetDisjBool D1 D2 = true) :
    ownD (Extra := Extra) (D1 ∪ D2) = iprop(ownD D1 ∗ ownD D2) := by
  unfold ownD; rw [← CoPsetDisj.op_set_of_disj h]
  exact ownConstSlot_op 1 rfl DisabledMaskGName (.set D1) (.set D2)

theorem ownD_split {Extra : ExtraGF} {D1 D2 : CoPset} (hsub : D2 ⊆ D1) :
    ownD (Extra := Extra) D1 = iprop(ownD D2 ∗ ownD (coPsetDiff D1 D2)) := by
  conv => lhs; rw [← coPset_union_diff_cancel hsub]
  exact ownD_union_of_disj coPset_disj_diff

theorem ownD_disjoint_pure {Extra : ExtraGF} {D1 D2 : CoPset} :
    iprop(ownD (Extra := Extra) D1 ∗ ownD D2) ⊢ ⌜D1 ## D2⌝ := by
  unfold ownD; rw [← ownConstSlot_op 1 rfl DisabledMaskGName _ _]
  exact (ownConstSlot_valid 1 rfl DisabledMaskGName _).trans
    (Iris.BI.pure_mono fun hv => coPsetDisjBool_iff.mp (CoPsetDisj.valid_op_set_disj hv))

theorem ownD_disjoint_false {Extra : ExtraGF} {D1 D2 : CoPset} {p : Pos}
    (h1 : p ∈ D1) (h2 : p ∈ D2) : iprop(ownD (Extra := Extra) D1 ∗ ownD D2) ⊢ ⌜False⌝ :=
  ownD_disjoint_pure.trans (Iris.BI.pure_mono fun hd => hd p ⟨h1, h2⟩)

theorem ownE_union {Extra : ExtraGF} {E1 E2 : CoPset} (h : coPsetDisjBool E1 E2 = true) :
    iprop(ownE (Extra := Extra) E1 ∗ ownE E2) = ownE (E1 ∪ E2) :=
  (ownE_union_of_disj h).symm

theorem ownE_split {Extra : ExtraGF} {E1 E2 : CoPset} (hsub : E2 ⊆ E1) :
    ownE (Extra := Extra) E1 = iprop(ownE E2 ∗ ownE (coPsetDiff E1 E2)) := by
  conv => lhs; rw [← coPset_union_diff_cancel hsub]
  exact ownE_union_of_disj coPset_disj_diff

theorem ownE_disjoint_pure {Extra : ExtraGF} {E1 E2 : CoPset} :
    iprop(ownE (Extra := Extra) E1 ∗ ownE E2) ⊢ ⌜E1 ## E2⌝ := by
  rw [ownE_eq, ownE_eq, ← ownConstSlot_op 1 rfl MaskGName _ _]
  exact (ownConstSlot_valid 1 rfl MaskGName _).trans
    (Iris.BI.pure_mono fun hv => coPsetDisjBool_iff.mp (CoPsetDisj.valid_op_set_disj hv))

theorem ownE_disjoint_false {Extra : ExtraGF} {E1 E2 : CoPset} {p : Pos}
    (h1 : p ∈ E1) (h2 : p ∈ E2) : iprop(ownE (Extra := Extra) E1 ∗ ownE E2) ⊢ ⌜False⌝ :=
  ownE_disjoint_pure.trans (Iris.BI.pure_mono fun hd => hd p ⟨h1, h2⟩)

/-! ## 2. Finite Invariant Table & World Satisfaction (`wsat`) -/

def invEncode {Extra : ExtraGF} (P : X86MtIPropFor Extra) :
    Iris.Agree (Iris.Later (Iris.IPre (X86MtGF Extra))) :=
  Iris.toAgree (Iris.Later.next (IProp.unfold (X86MtGF Extra) P))

def ownI {Extra : ExtraGF} (i : Nat) (P : X86MtIPropFor Extra) : X86MtIPropFor Extra :=
  ownInvRaw (◯ GenMap.singleton i (invEncode P))

private instance instCoreIdInvFrag {Extra : ExtraGF} (i : Nat) (P : X86MtIPropFor Extra) :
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
    · subst hk; simp only [GenMap.singleton_map_in]; exact OFE.Dist.rfl
    · simp only [GenMap.singleton_map_none hk]; exact OFE.Dist.rfl
  exact Auth.instCoreIdFrag

instance instPersistentOwnI {Extra : ExtraGF} (i : Nat) (P : X86MtIPropFor Extra) :
    Persistent (ownI i P) := by
  unfold ownI; rw [ownInvRaw_eq]
  haveI : CoreId (resAt (Extra := Extra) 0 InvGName (◯ GenMap.singleton i (invEncode P))) :=
    @resAt_coreIdFor Extra 0 InvGName (◯ GenMap.singleton i (invEncode P)) (instCoreIdInvFrag i P)
  exact UPred.ownM_persistent _

def toInvTable {Extra : ExtraGF} : List (Nat × X86MtIPropFor Extra) → InvMapFor Extra
  | [] => GenMap.empty
  | (i, P) :: rest => (toInvTable rest).alter i (some (invEncode P))

def allocatedSet {Extra : ExtraGF} : List (Nat × X86MtIPropFor Extra) → CoPset
  | [] => ∅
  | (i, _) :: rest => ({Pos.ofNat i} : CoPset) ∪ allocatedSet rest

private theorem mem_allocatedSet_iff {Extra : ExtraGF}
    {entries : List (Nat × X86MtIPropFor Extra)} {p : Pos} :
    p ∈ allocatedSet entries ↔ ∃ i, i ∈ entries.map Prod.fst ∧ p = Pos.ofNat i := by
  induction entries with
  | nil => simp [allocatedSet, CoPset.mem_empty]
  | cons hd tl ih =>
    rcases hd with ⟨i, P⟩
    simp only [allocatedSet, CoPset.in_union, CoPset.in_singleton, ih, List.map_cons, List.mem_cons]
    exact ⟨fun h => h.elim (fun hr => ⟨i, Or.inl rfl, hr⟩) (fun ⟨j, hj, hr⟩ => ⟨j, Or.inr hj, hr⟩),
           fun ⟨j, hj, hr⟩ => hj.elim (fun hji => Or.inl (hji ▸ hr)) (fun htl => Or.inr ⟨j, htl, hr⟩)⟩

private theorem toInvTable_lookup_none {Extra : ExtraGF}
    {entries : List (Nat × X86MtIPropFor Extra)} {i : Nat}
    (hnot : i ∉ entries.map Prod.fst) : (toInvTable entries).car i = none := by
  induction entries with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨j, P⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    change Iris.alter (toInvTable tl).car j (some (invEncode P)) i = none
    have hji : j ≠ i := fun h => hnot.1 h.symm
    simp only [Iris.alter, hji, ↓reduceIte]; exact ih hnot.2

private theorem toInvTable_lookup_mem {Extra : ExtraGF}
    {entries : List (Nat × X86MtIPropFor Extra)} {i : Nat}
    {ag : Iris.Agree (Iris.Later (Iris.IPre (X86MtGF Extra)))}
    (h : (toInvTable entries).car i = some ag) :
    ∃ P, (i, P) ∈ entries ∧ ag = invEncode P := by
  induction entries with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨j, Q⟩
    change Iris.alter (toInvTable tl).car j (some (invEncode Q)) i = some ag at h
    simp only [Iris.alter] at h
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte] at h; exact ⟨Q, List.mem_cons_self .., (Option.some.inj h).symm⟩
    · simp only [hji, ↓reduceIte] at h
      obtain ⟨P, hmem, heq⟩ := ih h; exact ⟨P, List.mem_cons_of_mem _ hmem, heq⟩

def invSlot {Extra : ExtraGF} (i : Nat) (P : X86MtIPropFor Extra) : X86MtIPropFor Extra :=
  iprop((▷ P ∗ ownD ({Pos.ofNat i} : CoPset)) ∨ ownE ({Pos.ofNat i} : CoPset))

def invSlots {Extra : ExtraGF} : List (Nat × X86MtIPropFor Extra) → X86MtIPropFor Extra
  | [] => emp
  | (i, P) :: rest => iprop(invSlot i P ∗ invSlots rest)

/-- Iris World Satisfaction (`wsat`). -/
def wsat {Extra : ExtraGF} : X86MtIPropFor Extra :=
  iprop(∃ (entries : List (Nat × X86MtIPropFor Extra)),
    ⌜(entries.map Prod.fst).Nodup⌝ ∗
    ownInvRaw (● toInvTable entries) ∗
    ownD (coPsetDiff ⊤ (allocatedSet entries)) ∗
    invSlots entries)

theorem wsat_init {Extra : ExtraGF} :
    iprop(ownInvRaw (Extra := Extra) (● (GenMap.empty : InvMapFor Extra)) ∗ ownD ⊤) ⊢ wsat := by
  unfold wsat
  refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro ([] : List (Nat × X86MtIPropFor Extra)))
  have hdiff : coPsetDiff ⊤ (allocatedSet (Extra := Extra) []) = ⊤ := by
    apply CoPset.ext; intro p; rw [coPset_mem_diff]; simp [allocatedSet, CoPset.mem_empty]
  rw [hdiff]; unfold toInvTable invSlots
  exact sep_pure_intro_l List.nodup_nil (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mpr)

theorem wsat_init_full {Extra : ExtraGF} :
    iprop(ownInvRaw (Extra := Extra) (● (GenMap.empty : InvMapFor Extra)) ∗ ownD ⊤ ∗ ownE ⊤) ⊢
      iprop(wsat ∗ ownE ⊤) :=
  Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono wsat_init .rfl)

theorem wsat_empty {Extra : ExtraGF} :
    (UPred.ownM (M := IResUR (X86MtGF Extra))
      (resAt (Extra := Extra) 0 InvGName (● (GenMap.empty : InvMapFor Extra)) •
       resAt (Extra := Extra) 1 DisabledMaskGName (CoPsetDisj.set ⊤)) : X86MtIPropFor Extra) ⊢
      wsat := by
  refine (UPred.ownM_op _ _).mp.trans ?_
  rw [← ownInvRaw_eq]
  exact (Iris.BI.sep_mono .rfl (ownM_resAt_mask_to_ownConstSlot DisabledMaskGName (.set ⊤))).trans wsat_init

theorem wsat_empty_with_mask {Extra : ExtraGF} :
    (UPred.ownM (M := IResUR (X86MtGF Extra))
      (resAt (Extra := Extra) 0 InvGName (● (GenMap.empty : InvMapFor Extra)) •
       (resAt (Extra := Extra) 1 DisabledMaskGName (CoPsetDisj.set ⊤) •
        resAt (Extra := Extra) 1 MaskGName (CoPsetDisj.set ⊤))) : X86MtIPropFor Extra) ⊢
      iprop(wsat ∗ ownE ⊤) := by
  refine (UPred.ownM_op _ _).mp.trans ((Iris.BI.sep_mono .rfl (UPred.ownM_op _ _).mp).trans ?_)
  rw [← ownInvRaw_eq]
  have hE : (UPred.ownM (M := IResUR (X86MtGF Extra))
      (resAt (Extra := Extra) 1 MaskGName (CoPsetDisj.set ⊤)) : X86MtIPropFor Extra) ⊢ ownE ⊤ := by
    rw [ownE_eq]; exact ownM_resAt_mask_to_ownConstSlot MaskGName (.set ⊤)
  exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono
    (ownM_resAt_mask_to_ownConstSlot DisabledMaskGName (.set ⊤)) hE)).trans wsat_init_full

theorem wsat_empty_with_mask_lc {Extra : ExtraGF} (k : Nat) :
    (UPred.ownM (M := IResUR (X86MtGF Extra))
      ((resAt (Extra := Extra) 0 InvGName (● (GenMap.empty : InvMapFor Extra)) •
        (resAt (Extra := Extra) 1 DisabledMaskGName (CoPsetDisj.set ⊤) •
         resAt (Extra := Extra) 1 MaskGName (CoPsetDisj.set ⊤))) •
       resAt (Extra := Extra) 3 LcGName (lcAuth k)) : X86MtIPropFor Extra) ⊢
      iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth k) :=
  (UPred.ownM_op _ _).mp.trans ((Iris.BI.sep_mono wsat_empty_with_mask
    (ownM_resAt_lc_to_ownLcAuth k)).trans Iris.BI.sep_assoc.mp)

theorem wsat_empty_valid {Extra : ExtraGF} :
    ✓ (resAt (Extra := Extra) 0 InvGName (● (GenMap.empty : InvMapFor Extra)) •
       (resAt (Extra := Extra) 1 DisabledMaskGName (CoPsetDisj.set ⊤) •
        resAt (Extra := Extra) 1 MaskGName (CoPsetDisj.set ⊤))) := by
  rw [ORA.valid_iff_validN]; intro n j k
  change ✓{n} ((resAt (Extra := Extra) 0 InvGName (● (GenMap.empty : InvMapFor Extra)) j).car k •
    ((resAt (Extra := Extra) 1 DisabledMaskGName (CoPsetDisj.set ⊤) j).car k •
     (resAt (Extra := Extra) 1 MaskGName (CoPsetDisj.set ⊤) j).car k))
  by_cases hj0 : j = 0
  · subst hj0
    rw [resAt_apply_ne_slot (show (0 : GType) ≠ 1 by decide),
        resAt_apply_ne_slot (show (0 : GType) ≠ 1 by decide)]
    by_cases hk : k = InvGName
    · subst hk; rw [resAt_apply_eq]; exact Auth.auth_validN.mpr fun _ => trivial
    · rw [resAt_apply_ne_gname 0 hk]; trivial
  · by_cases hj1 : j = 1
    · subst hj1; rw [resAt_apply_ne_slot hj0]
      by_cases hk1 : k = DisabledMaskGName
      · subst hk1; rw [resAt_apply_eq, resAt_apply_ne_gname 1 (show DisabledMaskGName ≠ MaskGName by decide)]; trivial
      · by_cases hk0 : k = MaskGName
        · subst hk0; rw [resAt_apply_eq, resAt_apply_ne_gname 1 hk1]; trivial
        · rw [resAt_apply_ne_gname 1 hk1, resAt_apply_ne_gname 1 hk0]; trivial
    · rw [resAt_apply_ne_slot hj0, resAt_apply_ne_slot hj1, resAt_apply_ne_slot hj1]; trivial

theorem wsat_empty_lc_valid {Extra : ExtraGF} (k : Nat) :
    ✓ ((resAt (Extra := Extra) 0 InvGName (● (GenMap.empty : InvMapFor Extra)) •
        (resAt (Extra := Extra) 1 DisabledMaskGName (CoPsetDisj.set ⊤) •
         resAt (Extra := Extra) 1 MaskGName (CoPsetDisj.set ⊤))) •
       resAt (Extra := Extra) 3 LcGName (lcAuth k)) := by
  rw [ORA.valid_iff_validN]; intro n j g
  by_cases hj3 : j = 3
  · subst hj3
    change ✓{n} (((resAt (Extra := Extra) 0 InvGName (● (GenMap.empty : InvMapFor Extra)) 3).car g •
      ((resAt (Extra := Extra) 1 DisabledMaskGName (CoPsetDisj.set ⊤) 3).car g •
       (resAt (Extra := Extra) 1 MaskGName (CoPsetDisj.set ⊤) 3).car g)) •
      (resAt (Extra := Extra) 3 LcGName (lcAuth k) 3).car g)
    rw [resAt_apply_ne_slot (show (3 : GType) ≠ 0 by decide),
        resAt_apply_ne_slot (show (3 : GType) ≠ 1 by decide),
        resAt_apply_ne_slot (show (3 : GType) ≠ 1 by decide)]
    by_cases hg : g = LcGName
    · subst hg; rw [resAt_apply_eq]; exact (lcAuth_valid k).validN
    · rw [resAt_apply_ne_gname 3 hg]; trivial
  · have hws := (ORA.valid_iff_validN.mp (wsat_empty_valid (Extra := Extra))) n j g
    have hlc : (resAt (Extra := Extra) 3 LcGName (lcAuth k) j).car g = none :=
      resAt_apply_ne_slot hj3 _ _ _
    change ✓{n} (((resAt (Extra := Extra) 0 InvGName (● (GenMap.empty : InvMapFor Extra)) •
      (resAt (Extra := Extra) 1 DisabledMaskGName (CoPsetDisj.set ⊤) •
       resAt (Extra := Extra) 1 MaskGName (CoPsetDisj.set ⊤))) j).car g •
      (resAt (Extra := Extra) 3 LcGName (lcAuth k) j).car g)
    rw [hlc]
    exact ORA.validN_ne (ORA.comm.trans UORA.unit_left_id).symm.dist hws

/-! ## 3. Later-Eliminating Update (`le_upd`) & Step-Indexed Elimination -/

def le_upd_aux {Extra : ExtraGF} : Nat → X86MtIPropFor Extra → X86MtIPropFor Extra
  | 0, Q => iprop(|==> ◇ (ownLcAuth 0 ∗ Q))
  | n + 1, Q => iprop(|==> ◇ ((ownLcAuth (n + 1) ∗ Q) ∨ ▷ le_upd_aux n Q))

def le_upd {Extra : ExtraGF} (Q : X86MtIPropFor Extra) : X86MtIPropFor Extra :=
  iprop(∀ n : Nat, ownLcAuth n -∗ le_upd_aux n Q)

instance le_upd_aux_ne {Extra : ExtraGF} (n : Nat) : OFE.NonExpansive (le_upd_aux (Extra := Extra) n) where
  ne m P Q h := by
    induction n with
    | zero => exact Iris.BIUpdate.bupd_ne.ne (Iris.BI.except0_ne.ne (Iris.BI.sep_ne.ne .rfl h))
    | succ k ih =>
      exact Iris.BIUpdate.bupd_ne.ne (Iris.BI.except0_ne.ne
        (Iris.BI.or_ne.ne (Iris.BI.sep_ne.ne .rfl h) (Iris.BI.later_ne.ne ih)))

instance le_upd_ne {Extra : ExtraGF} : OFE.NonExpansive (le_upd (Extra := Extra)) where
  ne _ _ _ h := Iris.BI.forall_ne fun n => Iris.BI.wand_ne.ne .rfl ((le_upd_aux_ne n).ne h)

theorem le_upd_aux_mono {Extra : ExtraGF} (n : Nat) {P Q : X86MtIPropFor Extra} (h : P ⊢ Q) :
    le_upd_aux n P ⊢ le_upd_aux n Q := by
  induction n with
  | zero => exact Iris.BIUpdate.mono (Iris.BI.except0_mono (Iris.BI.sep_mono .rfl h))
  | succ k ih =>
    exact Iris.BIUpdate.mono (Iris.BI.except0_mono (Iris.BI.or_mono (Iris.BI.sep_mono .rfl h) (Iris.BI.later_mono ih)))

theorem le_upd_mono {Extra : ExtraGF} {P Q : X86MtIPropFor Extra} (h : P ⊢ Q) :
    le_upd P ⊢ le_upd Q :=
  Iris.BI.forall_intro fun n => (Iris.BI.forall_elim n).trans (Iris.BI.wand_mono .rfl (le_upd_aux_mono n h))

theorem le_upd_intro {Extra : ExtraGF} {P : X86MtIPropFor Extra} : P ⊢ le_upd P :=
  Iris.BI.forall_intro fun n => Iris.BI.wand_intro <| match n with
    | 0 => Iris.BI.sep_comm.mp.trans (Iris.BI.except0_intro.trans Iris.BIUpdate.intro)
    | _ + 1 => (Iris.BI.sep_comm.mp.trans Iris.BI.or_intro_l).trans (Iris.BI.except0_intro.trans Iris.BIUpdate.intro)

theorem bupd_le_upd_aux {Extra : ExtraGF} (n : Nat) {P : X86MtIPropFor Extra} :
    iprop(|==> le_upd_aux n P) ⊢ le_upd_aux n P := by cases n <;> exact Iris.BIUpdate.trans

theorem bupd_le_upd {Extra : ExtraGF} {P : X86MtIPropFor Extra} : iprop(|==> le_upd P) ⊢ le_upd P :=
  Iris.BI.forall_intro fun n => Iris.BI.wand_intro (Iris.BIUpdate.frame_right.trans
    ((Iris.BIUpdate.mono ((Iris.BI.sep_mono (Iris.BI.forall_elim (PROP := X86MtIPropFor Extra) n) .rfl).trans
      (Iris.BI.wand_elim .rfl))).trans (bupd_le_upd_aux n)))

theorem le_upd_bupd {Extra : ExtraGF} {P : X86MtIPropFor Extra} : iprop(|==> P) ⊢ le_upd P :=
  (Iris.BIUpdate.mono le_upd_intro).trans bupd_le_upd

theorem except0_le_upd_aux {Extra : ExtraGF} (n : Nat) {P : X86MtIPropFor Extra} :
    iprop(◇ le_upd_aux n P) ⊢ le_upd_aux n P := by
  cases n <;> exact Iris.except0_bupd.trans (Iris.BIUpdate.mono Iris.BI.except0_idem.mp)

theorem le_upd_except0 {Extra : ExtraGF} {P : X86MtIPropFor Extra} : iprop(◇ (le_upd P)) ⊢ le_upd P :=
  Iris.BI.forall_intro fun n => Iris.BI.wand_intro
    (((Iris.BI.sep_mono .rfl Iris.BI.except0_intro).trans Iris.BI.except0_sep.mpr).trans
      ((Iris.BI.except0_mono ((Iris.BI.sep_mono (Iris.BI.forall_elim (PROP := X86MtIPropFor Extra) n) .rfl).trans
        (Iris.BI.wand_elim .rfl))).trans (except0_le_upd_aux n)))

theorem le_upd_aux_frame_r {Extra : ExtraGF} (n : Nat) {P R : X86MtIPropFor Extra} :
    iprop(le_upd_aux n P ∗ R) ⊢ le_upd_aux n iprop(P ∗ R) := by
  induction n with
  | zero =>
    exact Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono
      ((Iris.BI.sep_mono .rfl Iris.BI.except0_intro).trans
        (Iris.BI.except0_sep.mpr.trans (Iris.BI.except0_mono Iris.BI.sep_assoc.mp))))
  | succ k ih =>
    refine Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono
      ((Iris.BI.sep_mono .rfl Iris.BI.except0_intro).trans (Iris.BI.except0_sep.mpr.trans
        (Iris.BI.except0_mono (Iris.BI.sep_or_right.mp.trans (Iris.BI.or_mono Iris.BI.sep_assoc.mp ?_))))))
    exact (Iris.BI.sep_mono .rfl Iris.BI.later_intro).trans (Iris.BI.later_sep.mpr.trans (Iris.BI.later_mono ih))

theorem le_upd_frame_r {Extra : ExtraGF} {P R : X86MtIPropFor Extra} :
    iprop(le_upd P ∗ R) ⊢ le_upd iprop(P ∗ R) := by
  unfold le_upd
  refine Iris.BI.forall_intro fun n => Iris.BI.wand_intro ?_
  have hshuf :
      iprop(((∀ m : Nat, ownLcAuth m -∗ le_upd_aux m P) ∗ R) ∗ ownLcAuth n) ⊢
      iprop(((∀ m : Nat, ownLcAuth m -∗ le_upd_aux m P) ∗ ownLcAuth n) ∗ R) :=
    Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans Iris.BI.sep_assoc.mpr)
  exact hshuf.trans ((Iris.BI.sep_mono ((Iris.BI.sep_mono (Iris.BI.forall_elim (PROP := X86MtIPropFor Extra) n) .rfl).trans
    (Iris.BI.wand_elim .rfl)) .rfl).trans (le_upd_aux_frame_r n))

theorem le_upd_aux_trans {Extra : ExtraGF} (n : Nat) {P : X86MtIPropFor Extra} :
    le_upd_aux n (le_upd P) ⊢ le_upd_aux n P := by
  induction n with
  | zero =>
    have h1 : iprop(ownLcAuth 0 ∗ le_upd P) ⊢ le_upd_aux 0 P :=
      Iris.BI.sep_comm.mp.trans ((Iris.BI.sep_mono (Iris.BI.forall_elim 0) .rfl).trans (Iris.BI.wand_elim .rfl))
    exact (Iris.BIUpdate.mono ((Iris.BI.except0_mono h1).trans (except0_le_upd_aux 0))).trans (bupd_le_upd_aux 0)
  | succ k ih =>
    have hL : iprop(ownLcAuth (k + 1) ∗ le_upd P) ⊢ le_upd_aux (k + 1) P :=
      Iris.BI.sep_comm.mp.trans ((Iris.BI.sep_mono (Iris.BI.forall_elim (k + 1)) .rfl).trans (Iris.BI.wand_elim .rfl))
    have hR : iprop(▷ le_upd_aux k (le_upd P)) ⊢ le_upd_aux (k + 1) P :=
      ((Iris.BI.later_mono ih).trans Iris.BI.or_intro_r).trans (Iris.BI.except0_intro.trans Iris.BIUpdate.intro)
    exact (Iris.BIUpdate.mono ((Iris.BI.except0_mono (Iris.BI.or_elim hL hR)).trans
      (except0_le_upd_aux (k + 1)))).trans (bupd_le_upd_aux (k + 1))

theorem le_upd_trans {Extra : ExtraGF} {P : X86MtIPropFor Extra} : le_upd (le_upd P) ⊢ le_upd P :=
  Iris.BI.forall_intro fun n => (Iris.BI.forall_elim n).trans (Iris.BI.wand_mono .rfl (le_upd_aux_trans n))

theorem le_upd_elim_later {Extra : ExtraGF} {P : X86MtIPropFor Extra} :
    iprop(ownLcFrag (Extra := Extra) 1 ∗ ▷ P) ⊢ le_upd P := by
  unfold le_upd
  refine Iris.BI.forall_intro fun n => Iris.BI.wand_intro ?_
  cases n with
  | zero =>
    have hshuf : iprop((ownLcFrag (Extra := Extra) 1 ∗ ▷ P) ∗ ownLcAuth 0) ⊢
        iprop((ownLcAuth 0 ∗ ownLcFrag 1) ∗ ▷ P) :=
      Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans
        (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)))
    exact hshuf.trans ((Iris.BI.sep_mono (ownLcAuth_frag_valid 0 1) .rfl).trans
      (sep_pure_elim_l fun h => absurd h (by omega)))
  | succ k =>
    unfold le_upd_aux
    have hshuf : iprop((ownLcFrag (Extra := Extra) 1 ∗ ▷ P) ∗ ownLcAuth (k + 1)) ⊢
        iprop((ownLcAuth (k + 1) ∗ ownLcFrag 1) ∗ ▷ P) :=
      Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans
        (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)))
    refine hshuf.trans ((Iris.BI.sep_mono (ownLc_consume_one k) .rfl).trans
      (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono ?_)))
    have hstep : iprop(ownLcAuth (Extra := Extra) k ∗ ▷ P) ⊢ iprop(▷ le_upd_aux k P) :=
      (Iris.BI.sep_mono Iris.BI.later_intro .rfl).trans (Iris.BI.later_sep.mpr.trans (Iris.BI.later_mono
        (Iris.BI.sep_comm.mp.trans ((Iris.BI.sep_mono le_upd_intro .rfl).trans
          ((Iris.BI.sep_mono (Iris.BI.forall_elim k) .rfl).trans (Iris.BI.wand_elim .rfl))))))
    exact (hstep.trans Iris.BI.or_intro_r).trans Iris.BI.except0_intro

/-! ### Step-Indexed Soundness Elimination Helpers (for Adequacy) -/

theorem bupd_elim_holds {Extra : ExtraGF} {P : X86MtIPropFor Extra} {n : Nat}
    {x : ValidAt (IResUR (X86MtGF Extra)) n} (h : iprop(|==> P) n x) :
    ∃ y : ValidAt (IResUR (X86MtGF Extra)) n, P n y := by
  have hv : ✓{n} (x.val • UORA.unit) :=
    ORA.validN_ne (ORA.comm.trans UORA.unit_left_id).symm.dist x.property
  obtain ⟨y, hy_v, hPy⟩ := h n UORA.unit (Nat.le_refl n) hv
  exact ⟨⟨y, ORA.validN_op_left hy_v⟩, hPy⟩

theorem except0_elim_holds {Extra : ExtraGF} {P : X86MtIPropFor Extra} {n : Nat}
    {x : ValidAt (IResUR (X86MtGF Extra)) (n + 1)} (h : iprop(◇ P) (n + 1) x) : P (n + 1) x :=
  h.elim (fun hbot => False.elim (hbot n (Nat.lt_succ_self n))) id

theorem le_upd_aux_elim_holds {Extra : ExtraGF} {Q : X86MtIPropFor Extra}
    (k : Nat) {m : Nat} (hm : k + 1 ≤ m) {x : ValidAt (IResUR (X86MtGF Extra)) m}
    (h : le_upd_aux (Extra := Extra) k Q m x) :
    ∃ k' ≤ k, ∃ y : ValidAt (IResUR (X86MtGF Extra)) (m - (k - k')),
      iprop(ownLcAuth k' ∗ Q) (m - (k - k')) y := by
  induction k generalizing m with
  | zero =>
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨y, hy⟩ := bupd_elim_holds h
    exact ⟨0, Nat.le_refl 0, y, except0_elim_holds hy⟩
  | succ k₀ ih =>
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨y, hy⟩ := bupd_elim_holds h
    rcases except0_elim_holds hy with hL | hR
    · refine ⟨k₀ + 1, Nat.le_refl _, ?_⟩
      exact (show m' + 1 - (k₀ + 1 - (k₀ + 1)) = m' + 1 by omega) ▸ ⟨y, hL⟩
    · obtain ⟨k', hk', y', hy''⟩ := ih (m := m') (by omega) (hR m' (Nat.lt_succ_self m'))
      refine ⟨k', Nat.le_trans hk' (Nat.le_succ k₀), ?_⟩
      exact (show m' + 1 - (k₀ + 1 - k') = m' - (k₀ - k') by omega) ▸ ⟨y', hy''⟩

theorem le_upd_elim_holds {Extra : ExtraGF} {Q : X86MtIPropFor Extra}
    {k m : Nat} (hm : k + 1 ≤ m) {x : ValidAt (IResUR (X86MtGF Extra)) m}
    (h : iprop(ownLcAuth (Extra := Extra) k ∗ le_upd Q) m x) :
    ∃ k' ≤ k, ∃ y : ValidAt (IResUR (X86MtGF Extra)) (m - (k - k')),
      iprop(ownLcAuth k' ∗ Q) (m - (k - k')) y := by
  have hent : iprop(ownLcAuth (Extra := Extra) k ∗ le_upd Q) ⊢ le_upd_aux k Q :=
    Iris.BI.sep_comm.mp.trans ((Iris.BI.sep_mono (Iris.BI.forall_elim k) .rfl).trans (Iris.BI.wand_elim .rfl))
  exact le_upd_aux_elim_holds k hm (hent m x h)

/-! ## 4. Fancy Update Modality (`fupd`), `BIFUpdate`, & `BILaterCredits` -/

/-- Iris 4.0 fancy update modality `|={E1, E2}=> P` backed by `wsat`, `ownE`, and `le_upd`. -/
def fupd {Extra : ExtraGF} (E1 E2 : CoPset) (P : X86MtIPropFor Extra) : X86MtIPropFor Extra :=
  iprop((wsat ∗ ownE E1) -∗ le_upd iprop(wsat ∗ ownE E2 ∗ P))

instance instFUpdX86MtIProp {Extra : ExtraGF} : FUpd (X86MtIPropFor Extra) := ⟨fupd⟩

instance fupd_ne {Extra : ExtraGF} {E1 E2 : CoPset} : OFE.NonExpansive (fupd (Extra := Extra) E1 E2) where
  ne _ _ _ h := Iris.BI.wand_ne.ne .rfl (le_upd_ne.ne (Iris.BI.sep_ne.ne .rfl (Iris.BI.sep_ne.ne .rfl h)))

theorem fupd_intro {Extra : ExtraGF} {E : CoPset} {P : X86MtIPropFor Extra} : P ⊢ fupd E E P :=
  Iris.BI.wand_intro ((Iris.BI.sep_comm.mp.trans Iris.BI.sep_assoc.mp).trans le_upd_intro)

theorem fupd_mono {Extra : ExtraGF} {E1 E2 : CoPset} {P Q : X86MtIPropFor Extra} (h : P ⊢ Q) :
    fupd E1 E2 P ⊢ fupd E1 E2 Q :=
  Iris.BI.wand_intro ((Iris.BI.wand_elim .rfl).trans (le_upd_mono (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl h))))

theorem fupd_trans {Extra : ExtraGF} {E1 E2 E3 : CoPset} {P : X86MtIPropFor Extra} :
    fupd E1 E2 (fupd E2 E3 P) ⊢ fupd E1 E3 P :=
  Iris.BI.wand_intro ((Iris.BI.wand_elim .rfl).trans
    ((le_upd_mono ((Iris.BI.sep_assoc.mpr.trans Iris.BI.sep_comm.mp).trans (Iris.BI.wand_elim .rfl))).trans le_upd_trans))

theorem fupd_elim {Extra : ExtraGF} {E1 E2 E3 : CoPset} {P Q : X86MtIPropFor Extra}
    (h : Q ⊢ fupd E2 E3 P) : fupd E1 E2 Q ⊢ fupd E1 E3 P :=
  (fupd_mono h).trans fupd_trans

theorem fupd_frame_r {Extra : ExtraGF} {E1 E2 : CoPset} {P R : X86MtIPropFor Extra} :
    iprop(fupd E1 E2 P ∗ R) ⊢ fupd E1 E2 iprop(P ∗ R) := by
  unfold fupd; apply Iris.BI.wand_intro
  have h1 : iprop((((wsat (Extra := Extra) ∗ ownE E1) -∗ le_upd iprop(wsat ∗ ownE E2 ∗ P)) ∗ R) ∗
        (wsat ∗ ownE E1)) ⊢
      iprop((((wsat (Extra := Extra) ∗ ownE E1) -∗ le_upd iprop(wsat ∗ ownE E2 ∗ P)) ∗ (wsat ∗ ownE E1)) ∗ R) :=
    Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans Iris.BI.sep_assoc.mpr)
  exact h1.trans ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans
    (le_upd_frame_r.trans (le_upd_mono (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp)))))

theorem fupd_frame_l {Extra : ExtraGF} {E1 E2 : CoPset} {P R : X86MtIPropFor Extra} :
    iprop(R ∗ fupd E1 E2 P) ⊢ fupd E1 E2 iprop(R ∗ P) :=
  Iris.BI.sep_comm.mp.trans (fupd_frame_r.trans (fupd_mono Iris.BI.sep_comm.mp))

theorem except0_fupd_elim {Extra : ExtraGF} {E1 E2 : CoPset} {P : X86MtIPropFor Extra} :
    iprop(◇ (fupd E1 E2 P)) ⊢ fupd E1 E2 P :=
  Iris.BI.wand_intro ((Iris.BI.sep_mono .rfl Iris.BI.except0_intro).trans
    (Iris.BI.except0_sep.mpr.trans ((Iris.BI.except0_mono (Iris.BI.wand_elim .rfl)).trans le_upd_except0)))

theorem fupd_timeless {Extra : ExtraGF} {E : CoPset} {P : X86MtIPropFor Extra} [Timeless P] :
    iprop(▷ P) ⊢ fupd E E P :=
  Iris.BI.Timeless.timeless.trans ((Iris.BI.except0_mono fupd_intro).trans except0_fupd_elim)

theorem bupd_fupd {Extra : ExtraGF} {E : CoPset} {P : X86MtIPropFor Extra} :
    iprop(|==> P) ⊢ fupd E E P :=
  Iris.BI.wand_intro (Iris.BIUpdate.frame_right.trans
    ((Iris.BIUpdate.mono (Iris.BI.sep_comm.mp.trans Iris.BI.sep_assoc.mp)).trans le_upd_bupd))

theorem fupd_mask_subseteq {Extra : ExtraGF} {E1 E2 : CoPset} (hsub : E2 ⊆ E1) :
    (emp : X86MtIPropFor Extra) ⊢ fupd E1 E2 (fupd E2 E1 emp) := by
  unfold fupd; apply Iris.BI.wand_intro
  refine Iris.BI.emp_sep.mp.trans ?_
  rw [ownE_split hsub]
  refine Iris.BI.Entails.trans ?_ le_upd_intro
  refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.wand_intro ?_))
  refine Iris.BI.Entails.trans ?_ le_upd_intro
  refine Iris.BI.sep_comm.mp.trans (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_))
  rw [← ownE_split hsub]
  exact (Iris.BI.sep_emp (PROP := X86MtIPropFor Extra) (P := ownE E1)).mpr

theorem fupd_mask_frame_r_strong {Extra : ExtraGF} {E1 E2 Ef : CoPset}
    {P : X86MtIPropFor Extra} (hd1 : E1 ## Ef) :
    fupd E1 E2 iprop(⌜E2 ## Ef⌝ → P) ⊢ fupd (E1 ∪ Ef) (E2 ∪ Ef) P := by
  have hd1b : coPsetDisjBool E1 Ef = true := coPsetDisjBool_iff.mpr hd1
  unfold fupd; apply Iris.BI.wand_intro
  rw [ownE_union_of_disj hd1b]
  have h1 :
      iprop(((wsat (Extra := Extra) ∗ ownE E1) -∗ le_upd iprop(wsat ∗ ownE E2 ∗ (⌜E2 ## Ef⌝ → P))) ∗
            (wsat ∗ (ownE E1 ∗ ownE Ef))) ⊢
      iprop((((wsat (Extra := Extra) ∗ ownE E1) -∗ le_upd iprop(wsat ∗ ownE E2 ∗ (⌜E2 ## Ef⌝ → P))) ∗
            (wsat ∗ ownE E1)) ∗ ownE Ef) :=
    (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr).trans Iris.BI.sep_assoc.mpr
  refine h1.trans ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (le_upd_frame_r.trans (le_upd_mono ?_)))
  have hshuf :
      iprop((wsat (Extra := Extra) ∗ ownE E2 ∗ (⌜E2 ## Ef⌝ → P)) ∗ ownE Ef) ⊢
      iprop((ownE E2 ∗ ownE Ef) ∗ (wsat ∗ (⌜E2 ## Ef⌝ → P))) :=
    Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mp.trans
      (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp))).trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr).trans
      (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))))
  refine hshuf.trans ?_
  have hextr :
      iprop((ownE (Extra := Extra) E2 ∗ ownE Ef) ∗ (wsat ∗ (⌜E2 ## Ef⌝ → P))) ⊢
      iprop(⌜E2 ## Ef⌝ ∧ ((ownE E2 ∗ ownE Ef) ∗ (wsat ∗ (⌜E2 ## Ef⌝ → P)))) :=
    Iris.BI.and_intro ((Iris.BI.sep_mono ownE_disjoint_pure Iris.BI.Affine.affine).trans Iris.BI.sep_emp.mp) .rfl
  refine hextr.trans (Iris.BI.pure_elim_left fun hd2 => ?_)
  rw [ownE_union (coPsetDisjBool_iff.mpr hd2)]
  have hmp : iprop(⌜E2 ## Ef⌝ → P) ⊢ P :=
    (Iris.BI.and_intro .rfl (Iris.BI.pure_intro hd2)).trans (Iris.BI.imp_elim .rfl)
  exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hmp)).trans
    (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))

theorem fupd_mask_frame_r {Extra : ExtraGF} {E1 E2 Ef : CoPset} {P : X86MtIPropFor Extra}
    (hd1 : coPsetDisjBool E1 Ef = true) : fupd E1 E2 P ⊢ fupd (E1 ∪ Ef) (E2 ∪ Ef) P :=
  (fupd_mono (Iris.BI.imp_intro Iris.BI.and_elim_l)).trans
    (fupd_mask_frame_r_strong (coPsetDisjBool_iff.mp hd1))

theorem fupd_mask_mono {Extra : ExtraGF} {E1 E2 : CoPset} {P : X86MtIPropFor Extra} (hsub : E1 ⊆ E2) :
    fupd E1 E1 P ⊢ fupd E2 E2 P := by
  have h1 : fupd E1 E1 P ⊢ fupd (E1 ∪ coPsetDiff E2 E1) (E1 ∪ coPsetDiff E2 E1) P :=
    fupd_mask_frame_r coPset_disj_diff
  rwa [coPset_union_diff_cancel hsub] at h1

instance instBIFUpdateX86MtIProp {Extra : ExtraGF} : BIFUpdate (X86MtIPropFor Extra) where
  ne := fupd_ne; subset hsub := fupd_mask_subseteq hsub; except0 := except0_fupd_elim
  mono h := fupd_mono h; trans := fupd_trans
  mask_frame_right_strong hd1 := fupd_mask_frame_r_strong hd1; frame_right := fupd_frame_r

instance instBIUpdateFUpdateX86MtIProp {Extra : ExtraGF} : BIUpdateFUpdate (X86MtIPropFor Extra) where
  fupd_of_bupd := bupd_fupd

/-! ### Later Credits Instances & Direct Lemmas (`lc_zero`, `lc_succ`, `lc_fupd_elim_later`) -/

instance instLaterCreditsX86MtIProp {Extra : ExtraGF} : Iris.LaterCredits (X86MtIPropFor Extra) where
  lc n := ownLcFrag (Extra := Extra) n

instance instBILaterCreditsX86MtIProp {Extra : ExtraGF} : Iris.BILaterCredits (X86MtIPropFor Extra) where
  toLaterCredits := instLaterCreditsX86MtIProp
  lc_split {n m} := by change ownLcFrag (Extra := Extra) (n + m) ⊣⊢ iprop(ownLcFrag n ∗ ownLcFrag m); rw [ownLcFrag_op]; exact .rfl
  lc_timeless n := instTimelessOwnLcFrag (Extra := Extra) n
  lc_0_persistent := by change Persistent (ownLcFrag (Extra := Extra) 0); rw [ownLcFrag_zero]; infer_instance
  lc_affine _ := inferInstance

instance instBIBUpdLaterCreditsX86MtIProp {Extra : ExtraGF} : Iris.BIBUpdLaterCredits (X86MtIPropFor Extra) where
  lc_zero := by change (emp : X86MtIPropFor Extra) ⊢ iprop(|==> ownLcFrag (Extra := Extra) 0); rw [ownLcFrag_zero]; exact Iris.BIUpdate.intro

instance instBIFUpdLaterCreditsX86MtIProp {Extra : ExtraGF} : Iris.BIFUpdLaterCredits (X86MtIPropFor Extra) where
  lc_fupd_elim_later :=
    Iris.BI.wand_intro (Iris.BI.emp_sep.mp.trans (Iris.BI.wand_intro (Iris.BI.wand_intro
      ((Iris.BI.sep_mono le_upd_elim_later .rfl).trans
        (le_upd_frame_r.trans (le_upd_mono (Iris.BI.sep_comm.mp.trans Iris.BI.sep_assoc.mp)))))))

theorem lc_zero {Extra : ExtraGF} : lc (Extra := Extra) 0 = (iprop(emp) : X86MtIPropFor Extra) :=
  ownLcFrag_zero

theorem lc_succ {Extra : ExtraGF} (n : Nat) :
    lc (Extra := Extra) (n + 1) = iprop(lc n ∗ lc 1) :=
  ownLcFrag_op n 1

theorem lc_fupd_elim_later {Extra : ExtraGF} {E : CoPset} {P : X86MtIPropFor Extra} :
    iprop(lc (Extra := Extra) 1 ∗ ▷ P) ⊢ fupd E E P :=
  Iris.BI.wand_elim (Iris.BI.wand_entails (Iris.lc_fupd_elim_later (E := E)))

/-! ### Fancy-Update Soundness / Adequacy Elimination -/

theorem fupd_elim_holds_lc_frame {Extra : ExtraGF} {E1 E2 : CoPset}
    {P F : X86MtIPropFor Extra} {k m : Nat} (hm : k + 1 ≤ m)
    {x : ValidAt (IResUR (X86MtGF Extra)) m}
    (h : iprop(wsat (Extra := Extra) ∗ ownE E1 ∗ ownLcAuth k ∗ (|={E1, E2}=> P) ∗ F) m x) :
    ∃ k' ≤ k, ∃ y : ValidAt (IResUR (X86MtGF Extra)) (m - (k - k')),
      iprop(wsat (Extra := Extra) ∗ ownE E2 ∗ ownLcAuth k' ∗ P ∗ F) (m - (k - k')) y := by
  have h1 :
      iprop(wsat (Extra := Extra) ∗ ownE E1 ∗ ownLcAuth k ∗ (|={E1, E2}=> P) ∗ F) ⊢
      iprop(ownLcAuth k ∗ le_upd iprop(wsat ∗ ownE E2 ∗ P ∗ F)) := by
    have hshuf :
        iprop(wsat (Extra := Extra) ∗ ownE E1 ∗ ownLcAuth k ∗ (|={E1, E2}=> P) ∗ F) ⊢
        iprop(ownLcAuth k ∗ ((((|={E1, E2}=> P) ∗ (wsat ∗ ownE E1)) ∗ F))) :=
      Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_comm.mp.trans (Iris.BI.sep_assoc.mp.trans
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans
          Iris.BI.sep_assoc.mpr)))))
    refine hshuf.trans (Iris.BI.sep_mono .rfl ?_)
    have hstep : iprop((|={E1, E2}=> P) ∗ (wsat (Extra := Extra) ∗ ownE E1)) ⊢
        le_upd iprop(wsat ∗ ownE E2 ∗ P) := Iris.BI.wand_elim .rfl
    exact (Iris.BI.sep_mono hstep .rfl).trans (le_upd_frame_r.trans
      (le_upd_mono (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp))))
  obtain ⟨k', hk', y, hy⟩ := le_upd_elim_holds hm (h1 m x h)
  have hre : iprop(ownLcAuth (Extra := Extra) k' ∗ wsat ∗ ownE E2 ∗ P ∗ F) ⊢
      iprop(wsat ∗ ownE E2 ∗ ownLcAuth k' ∗ P ∗ F) :=
    Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans
      (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mpr.trans
        ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)))))
  exact ⟨k', hk', y, hre (m - (k - k')) y hy⟩

theorem fupd_elim_holds_lc {Extra : ExtraGF} {E1 E2 : CoPset} {P : X86MtIPropFor Extra}
    {k m : Nat} (hm : k + 1 ≤ m) {x : ValidAt (IResUR (X86MtGF Extra)) m}
    (h : iprop(wsat (Extra := Extra) ∗ ownE E1 ∗ ownLcAuth k ∗ |={E1, E2}=> P) m x) :
    ∃ k' ≤ k, ∃ y : ValidAt (IResUR (X86MtGF Extra)) (m - (k - k')),
      iprop(wsat (Extra := Extra) ∗ ownE E2 ∗ ownLcAuth k' ∗ P) (m - (k - k')) y := by
  have hadd : iprop(wsat (Extra := Extra) ∗ ownE E1 ∗ ownLcAuth k ∗ |={E1, E2}=> P) ⊢
      iprop(wsat ∗ ownE E1 ∗ ownLcAuth k ∗ (|={E1, E2}=> P) ∗ emp) :=
    Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mpr))
  obtain ⟨k', hk', y, hy⟩ := fupd_elim_holds_lc_frame (F := emp) hm (hadd m x h)
  have hdrop : iprop(wsat (Extra := Extra) ∗ ownE E2 ∗ ownLcAuth k' ∗ P ∗ emp) ⊢
      iprop(wsat ∗ ownE E2 ∗ ownLcAuth k' ∗ P) :=
    Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mp))
  exact ⟨k', hk', y, hdrop (m - (k - k')) y hy⟩

theorem fupd_elim_holds_pure_lc {Extra : ExtraGF} {E1 E2 : CoPset} {φ : Prop}
    {k m : Nat} (hm : k + 1 ≤ m) {x : ValidAt (IResUR (X86MtGF Extra)) m}
    (h : iprop(wsat (Extra := Extra) ∗ ownE E1 ∗ ownLcAuth k ∗ |={E1, E2}=> (⌜φ⌝ : X86MtIPropFor Extra)) m x) : φ := by
  obtain ⟨k', _, y, hy⟩ := fupd_elim_holds_lc hm h
  have hpure : iprop(wsat (Extra := Extra) ∗ ownE E2 ∗ ownLcAuth k' ∗ (⌜φ⌝ : X86MtIPropFor Extra)) ⊢
      (⌜φ⌝ : X86MtIPropFor Extra) :=
    Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_right)
  exact hpure (m - (k - k')) y hy

/-! ## 5. Infinite Masks & Splittable Namespaces (`Namespace`) -/

def InfiniteMask (N : CoPset) : Prop := ∀ k : Nat, ∃ i : Nat, k ≤ i ∧ Pos.ofNat i ∈ N

theorem infiniteMask_of_setInfinite {N : CoPset} (h : Iris.Std.LawfulSet.setInfinite N) :
    InfiniteMask N := by
  intro k
  obtain ⟨p, hpN, hpNot⟩ := h ((List.range k).map Pos.ofNat)
  have hpos : 0 < p.toNat := Pos.Pos_toNat_pos p
  have hof : Pos.ofNat (p.toNat - 1) = p := Pos.Pos_toNat_inj (by rw [Pos.toNat_ofNat]; omega)
  refine ⟨p.toNat - 1, ?_, hof.symm ▸ hpN⟩
  by_cases hlt : p.toNat - 1 < k
  · exfalso; exact hpNot (List.mem_map.mpr ⟨p.toNat - 1, List.mem_range.mpr hlt, hof⟩)
  · omega

/-- Infinite `CoPset` namespace supporting unlimited binary splitting into disjoint sub-namespaces. -/
structure Namespace where
  mask : CoPset
  infinite : Iris.Std.LawfulSet.setInfinite mask

@[expose] def nsRoot : Namespace := ⟨⊤, top_infinite⟩
@[expose] def nsLeft (N : Namespace) : Namespace := ⟨CoPset.splitLeft N.mask, splitLeft_infinite N.infinite⟩
@[expose] def nsRight (N : Namespace) : Namespace := ⟨CoPset.splitRight N.mask, splitRight_infinite N.infinite⟩

theorem Namespace.infiniteMask (N : Namespace) : InfiniteMask N.mask := infiniteMask_of_setInfinite N.infinite
theorem Namespace.sub_top (N : Namespace) : N.mask ⊆ (⊤ : CoPset) := fun _ _ => CoPset.mem_full
theorem nsDisjoint (N : Namespace) : (nsLeft N).mask ## (nsRight N).mask := splitLeft_disjoint_splitRight N.mask
theorem nsLeft_sub (N : Namespace) : (nsLeft N).mask ⊆ N.mask := fun p hp => CoPset.elemOf_leftRaw_imp N.mask.tree p hp
theorem nsRight_sub (N : Namespace) : (nsRight N).mask ⊆ N.mask := fun p hp => CoPset.elemOf_rightRaw_imp N.mask.tree p hp
theorem nsUnion (N : Namespace) : (nsLeft N).mask ∪ (nsRight N).mask = N.mask := CoPset.splitLeft_union_splitRight N.mask

theorem nsRight_sub_diff_nsLeft (N : Namespace) : (nsRight N).mask ⊆ N.mask \ (nsLeft N).mask :=
  fun p hp => CoPset.in_diff.mpr ⟨nsRight_sub N p hp, fun hl => nsDisjoint N p ⟨hl, hp⟩⟩

def nsChild (N : Namespace) : Nat → Namespace
  | 0 => nsLeft N
  | k + 1 => nsChild (nsRight N) k

theorem nsChild_sub (N : Namespace) (k : Nat) : (nsChild N k).mask ⊆ N.mask := by
  induction k generalizing N with
  | zero => exact nsLeft_sub N
  | succ k ih => exact fun p hp => nsRight_sub N p (ih (nsRight N) p hp)

theorem nsChild_disjoint (N : Namespace) {i j : Nat} (hne : i ≠ j) :
    (nsChild N i).mask ## (nsChild N j).mask := by
  induction i generalizing N j with
  | zero =>
    cases j with
    | zero => exact False.elim (hne rfl)
    | succ j' => exact fun p ⟨hi, hj⟩ => nsDisjoint N p ⟨hi, nsChild_sub (nsRight N) j' p hj⟩
  | succ i' ih =>
    cases j with
    | zero => exact fun p ⟨hi, hj⟩ => nsDisjoint N p ⟨hj, nsChild_sub (nsRight N) i' p hi⟩
    | succ j' => exact ih (nsRight N) (fun h => hne (congrArg Nat.succ h))

/-! ## 6. Impredicative Higher-Order Invariants (`inv`, `inv_alloc`, `inv_open`) -/

/-- Impredicative invariant over an arbitrary `CoPset` mask `N`. -/
def invMask {Extra : ExtraGF} (N : CoPset) (P : X86MtIPropFor Extra) : X86MtIPropFor Extra :=
  iprop(∃ (i : Nat), ⌜Pos.ofNat i ∈ N⌝ ∗ ownI i P)

/-- Impredicative higher-order Iris invariant `inv N P` in a splittable `Namespace`. -/
def inv {Extra : ExtraGF} (N : Namespace) (P : X86MtIPropFor Extra) : X86MtIPropFor Extra :=
  invMask N.mask P

instance instPersistentInvMask {Extra : ExtraGF} (N : CoPset) (P : X86MtIPropFor Extra) :
    Persistent (invMask N P) := by unfold invMask; infer_instance

instance instPersistentInv {Extra : ExtraGF} (N : Namespace) (P : X86MtIPropFor Extra) :
    Persistent (inv N P) := instPersistentInvMask N.mask P

theorem inv_pers {Extra : ExtraGF} (N : Namespace) (P : X86MtIPropFor Extra) :
    inv N P ⊢ □ inv N P :=
  Iris.BI.Persistent.persistent.trans Iris.BI.intuitionistically_iff_persistently.mpr

theorem invMask_sub {Extra : ExtraGF} {N1 N2 : CoPset} (hsub : N1 ⊆ N2) (P : X86MtIPropFor Extra) :
    invMask N1 P ⊢ invMask N2 P :=
  Iris.BI.exists_elim fun i => sep_pure_elim_l fun hi =>
    (sep_pure_intro_l (hsub _ hi) .rfl).trans
      (Iris.BI.exists_intro (Ψ := fun j => iprop(⌜Pos.ofNat j ∈ N2⌝ ∗ ownI j P)) i)

private theorem invTable_alloc_update {Extra : ExtraGF} (M : InvMapFor Extra) (i : Nat)
    (a : Iris.Agree (Iris.Later (Iris.IPre (X86MtGF Extra)))) (hfresh : M.car i = none) (hval : ✓ a) :
    (● M : InvElemFor Extra) ~~> ((● (M.alter i (some a))) • (◯ (GenMap.singleton i a))) := by
  apply Auth.auth_update_alloc_ord; intro n bf hbf hv
  refine ⟨fun k => ?_, fun k => ?_⟩
  · change (GenMap.singleton i a).car k • bf.car k ≼ₒ{n} Iris.alter M.car i (some a) k
    by_cases hk : k = i
    · subst hk
      have hbf_i : bf.car k ≼ₒ{n} M.car k := hbf k; rw [hfresh] at hbf_i
      have hbf_none : bf.car k = none := by
        cases hfk : bf.car k with | none => rfl | some _ => rw [hfk] at hbf_i; exact False.elim hbf_i
      simp only [GenMap.singleton_map_in, hbf_none, Iris.alter, ↓reduceIte]; exact ORA.ordN_refl (some a)
    · have hik : i ≠ k := fun h => hk h.symm
      simp only [GenMap.singleton_map_none hk, Iris.alter, hik, ↓reduceIte]; exact hbf k
  · change ✓{n} (Iris.alter M.car i (some a) k)
    by_cases hk : k = i
    · subst hk; simp only [Iris.alter, ↓reduceIte]; exact hval.validN
    · have hik : i ≠ k := fun h => hk h.symm
      simp only [Iris.alter, hik, ↓reduceIte]; exact hv k

theorem invMask_alloc {Extra : ExtraGF} (N : CoPset) (hinf : InfiniteMask N) (E : CoPset)
    (P : X86MtIPropFor Extra) : iprop(▷ P) ⊢ fupd E E (invMask N P) := by
  unfold fupd wsat; apply Iris.BI.wand_intro
  have h1 : iprop(▷ P ∗ ((∃ entries : List (Nat × X86MtIPropFor Extra),
        ⌜(entries.map Prod.fst).Nodup⌝ ∗ ownInvRaw (● toInvTable entries) ∗
        ownD (coPsetDiff ⊤ (allocatedSet entries)) ∗ invSlots entries) ∗ ownE E)) ⊢
      iprop(∃ entries : List (Nat × X86MtIPropFor Extra), ⌜(entries.map Prod.fst).Nodup⌝ ∗ ▷ P ∗
        ownInvRaw (● toInvTable entries) ∗ ownD (coPsetDiff ⊤ (allocatedSet entries)) ∗
        invSlots entries ∗ ownE E) :=
    (Iris.BI.sep_mono .rfl Iris.BI.sep_exists_right.mp).trans (Iris.BI.sep_exists_left.mp.trans
      (Iris.BI.exists_mono fun _ => (Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mp.trans
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp))))).trans
        (Iris.BI.sep_comm.mp.trans (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp)))))
  refine h1.trans (Iris.BI.exists_elim fun entries => sep_pure_elim_l fun hnodup => ?_)
  let bound := entries.foldl (fun acc p => max acc (p.1 + 1)) 0
  obtain ⟨i, hi_ge, hiN⟩ := hinf bound
  have hnot_mem : i ∉ entries.map Prod.fst := by
    have hfold : ∀ (l : List (Nat × X86MtIPropFor Extra)) (init : Nat),
        (∀ x ∈ l, x.1 < l.foldl (fun acc p => max acc (p.1 + 1)) init) ∧
        init ≤ l.foldl (fun acc p => max acc (p.1 + 1)) init := by
      intro l; induction l with
      | nil => intro init; exact ⟨fun _ h => False.elim (List.not_mem_nil h), Nat.le_refl _⟩
      | cons hd tl ih =>
        intro init; obtain ⟨htl, hge⟩ := ih (max init (hd.1 + 1))
        refine ⟨fun x hx => ?_, Nat.le_trans (Nat.le_max_left _ _) hge⟩
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_max_right _ _) hge)
        · exact htl x hmem
    intro hm; obtain ⟨p, hmem, heq⟩ := List.mem_map.mp hm
    have hltp := (hfold entries 0).1 p hmem; omega
  have hfresh : (toInvTable entries).car i = none := toInvTable_lookup_none hnot_mem
  have hnot_alloc : Pos.ofNat i ∉ allocatedSet entries := fun hm => by
    obtain ⟨j, hj, heq⟩ := mem_allocatedSet_iff.mp hm; exact hnot_mem ((Pos.Pos_ofNat_inj heq) ▸ hj)
  have hsub_d : ({Pos.ofNat i} : CoPset) ⊆ coPsetDiff ⊤ (allocatedSet entries) := fun p hp => by
    rw [CoPset.in_singleton] at hp; subst hp; exact coPset_mem_diff.mpr ⟨CoPset.mem_full, hnot_alloc⟩
  have hdiff_eq :
      coPsetDiff (coPsetDiff ⊤ (allocatedSet entries)) ({Pos.ofNat i} : CoPset) =
      coPsetDiff ⊤ (allocatedSet ((i, P) :: entries)) := by
    apply CoPset.ext; intro p; simp only [allocatedSet, coPset_mem_diff, CoPset.in_union, CoPset.in_singleton]
    exact ⟨fun ⟨⟨ht, h1⟩, h2⟩ => ⟨ht, fun h => h.elim h2 h1⟩, fun ⟨ht, h⟩ => ⟨⟨ht, fun h1 => h (Or.inr h1)⟩, fun h2 => h (Or.inl h2)⟩⟩
  rw [ownD_split hsub_d, hdiff_eq]
  have hupd : ownInvRaw (● toInvTable entries) ⊢
      |==> (ownInvRaw (● toInvTable ((i, P) :: entries)) ∗ ownI i P) := by
    unfold ownI; rw [ownInvRaw_eq, ownInvRaw_eq, ownInvRaw_eq]
    refine (UPred.bupd_ownM_update (resAt_update
      (invTable_alloc_update (toInvTable entries) i (invEncode P) hfresh
        (ORA.valid_iff_validN.mpr fun _ => Iris.Agree.toAgree_validN)))).trans (Iris.BIUpdate.mono ?_)
    rw [resAt_op]; exact (UPred.ownM_op _ _).mp
  have hre1 :
      iprop(▷ P ∗ ownInvRaw (● toInvTable entries) ∗
        (ownD ({Pos.ofNat i} : CoPset) ∗ ownD (coPsetDiff ⊤ (allocatedSet ((i, P) :: entries)))) ∗
        invSlots entries ∗ ownE E) ⊢
      iprop(ownInvRaw (● toInvTable entries) ∗
        (▷ P ∗ ownD ({Pos.ofNat i} : CoPset) ∗ ownD (coPsetDiff ⊤ (allocatedSet ((i, P) :: entries))) ∗
        invSlots entries ∗ ownE E)) :=
    (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp)).trans
      (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))
  refine (hre1.trans ((Iris.BI.sep_mono hupd .rfl).trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono ?_)))).trans le_upd_bupd
  have hnodup' : (((i, P) :: entries).map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hnot_mem, hnodup⟩
  have hinv : ownI i P ⊢ invMask N P :=
    (sep_pure_intro_l hiN .rfl).trans (Iris.BI.exists_intro (Ψ := fun j => iprop(⌜Pos.ofNat j ∈ N⌝ ∗ ownI j P)) i)
  intro n x hx
  rcases hx with ⟨x1, x2, Hx, ⟨a1, a2, Ha, hAuth, hOwnI⟩, ⟨p1, p2, Hp, hLaterP, ⟨d1, d2, Hd, hDi, ⟨d3, d4, Hd2, hDrest, ⟨s1, s2, Hs, hSlots, hOwnE⟩⟩⟩⟩⟩
  have hord_all : (a1 ⊕ᵣ d3 ⊕ᵣ (p1 ⊕ᵣ d1) ⊕ᵣ s1) ⊕ᵣ (s2 ⊕ᵣ a2) ≼ₒ{n} x.val :=
    (ordN_of_eq (by ac_rfl)).trans ((ORA.op_monoN_ord Ha
      ((ORA.op_monoN_ord (ORA.ordN_refl p1)
        ((ORA.op_monoN_ord (ORA.ordN_refl d1)
          ((ORA.op_monoN_ord (ORA.ordN_refl d3) Hs).trans Hd2)).trans Hd)).trans Hp)).trans Hx)
  refine ⟨a1 ⊕ᵣ d3 ⊕ᵣ (p1 ⊕ᵣ d1) ⊕ᵣ s1, s2 ⊕ᵣ a2, hord_all, ?_, ⟨s2, a2, ORA.ordN_refl _, hOwnE, hinv n ⟨a2, _⟩ hOwnI⟩⟩
  refine ⟨_, ⟨(i, P) :: entries, rfl⟩, UORA.unit, a1 ⊕ᵣ d3 ⊕ᵣ (p1 ⊕ᵣ d1) ⊕ᵣ s1, ordN_of_eq UORA.unit_left_id, hnodup',
    a1, d3 ⊕ᵣ (p1 ⊕ᵣ d1) ⊕ᵣ s1, ORA.ordN_refl _, hAuth, d3, (p1 ⊕ᵣ d1) ⊕ᵣ s1, ORA.ordN_refl _, hDrest,
    p1 ⊕ᵣ d1, s1, ORA.ordN_refl _, Or.inl ⟨p1, d1, ORA.ordN_refl _, hLaterP, hDi⟩, hSlots⟩

/-- Allocate impredicative invariant `inv N P` in namespace `N` from `▷ P`. -/
theorem inv_alloc {Extra : ExtraGF} (N : Namespace) (E : CoPset) (P : X86MtIPropFor Extra) :
    iprop(▷ P) ⊢ fupd E E (inv N P) :=
  invMask_alloc N.mask N.infiniteMask E P

/-- Allocate `inv N P` directly from `P`. -/
theorem inv_alloc_now {Extra : ExtraGF} (N : Namespace) (E : CoPset) (P : X86MtIPropFor Extra) :
    P ⊢ fupd E E (inv N P) :=
  Iris.BI.later_intro.trans (inv_alloc N E P)

private theorem inv_table_lookup_later {Extra : ExtraGF} {n : Nat}
    {x : ValidAt (IResUR (X86MtGF Extra)) n} {entries : List (Nat × X86MtIPropFor Extra)}
    {i : Nat} {P : X86MtIPropFor Extra}
    (h : iprop(ownInvRaw (● toInvTable entries) ∗ ownI i P) n x) :
    ∃ Q, (i, Q) ∈ entries ∧ iprop(▷ P) ≡{n}≡ iprop(▷ Q) := by
  have hcomb : (UPred.ownM (resAt (Extra := Extra) 0 InvGName
      ((● toInvTable entries) • (◯ GenMap.singleton i (invEncode P)))) : X86MtIPropFor Extra) n x := by
    rw [resAt_op]; unfold ownI at h; rw [ownInvRaw_eq, ownInvRaw_eq] at h
    exact (UPred.ownM_op _ _).mpr n x h
  have hv0 : ✓{n} ((● toInvTable entries) • (◯ GenMap.singleton i (invEncode P)) : InvElemFor Extra) :=
    resAt_validN.mp (UPred.ownM_valid _ n x hcomb)
  obtain ⟨⟨c, hc⟩, _⟩ := Auth.both_validN_frame.mp hv0
  have hord_i : (GenMap.singleton i (invEncode P)).car i • c.car i ≼ₒ{n} (toInvTable entries).car i := hc i
  rw [GenMap.singleton_map_in] at hord_i
  cases hlook : (toInvTable entries).car i with
  | none => rw [hlook] at hord_i; cases hci : c.car i <;> rw [hci] at hord_i <;> exact False.elim hord_i
  | some ag =>
    rw [hlook] at hord_i; obtain ⟨Q, hmem, rfl⟩ := toInvTable_lookup_mem hlook
    refine ⟨Q, hmem, ?_⟩
    have hord_ag : invEncode P ≼ₒ{n} invEncode Q := by
      have h1 : some (invEncode P) ≼ₒ{n} some (invEncode P) • c.car i := by
        cases hci : c.car i with
        | none => exact ORA.ordN_refl _
        | some agr => exact ORA.ordN_of_ord n (IncOrd.inc_ord ⟨agr, rfl⟩)
      exact (ORA.ordN_trans h1 hord_i).elim ORA.ordN_of_dist id
    have hdist_later : Iris.Later.next (IProp.unfold (X86MtGF Extra) P) ≡{n}≡
        Iris.Later.next (IProp.unfold (X86MtGF Extra) Q) := Iris.Agree.toAgree_ordN.mp hord_ag
    cases n with
    | zero => exact UPred.later_contractive.distLater_dist (fun k hk => absurd hk (Nat.not_lt_zero k))
    | succ k =>
      have hdist_pq : P ≡{k}≡ Q := by
        rw [← IProp.fold_unfold (X86MtGF Extra) P, ← IProp.fold_unfold (X86MtGF Extra) Q]
        exact (IProp.fold (X86MtGF Extra)).ne.ne (hdist_later k (Nat.lt_succ_self k))
      exact UPred.later_contractive.distLater_dist (distLater_succ.mpr hdist_pq)

private theorem invSlots_extract {Extra : ExtraGF} {entries : List (Nat × X86MtIPropFor Extra)}
    {i : Nat} {Q : X86MtIPropFor Extra} (hmem : (i, Q) ∈ entries) :
    invSlots entries ⊢ iprop(invSlot i Q ∗ (invSlot i Q -∗ invSlots entries)) := by
  induction entries with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨j, R⟩; unfold invSlots
    rcases List.mem_cons.mp hmem with heq | htl
    · injection heq with hi hq; subst hi; subst hq
      exact Iris.BI.sep_mono .rfl (Iris.BI.wand_intro Iris.BI.sep_comm.mp)
    · refine ((Iris.BI.sep_mono .rfl (ih htl)).trans
        (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))).trans
        (Iris.BI.sep_mono .rfl (Iris.BI.wand_intro (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl (Iris.BI.wand_elim .rfl)))))

/-- Open and close an impredicative invariant over an arbitrary `CoPset` mask `N ⊆ E`. -/
theorem invMask_open {Extra : ExtraGF} (N E : CoPset) (hsub : N ⊆ E) (P : X86MtIPropFor Extra) :
    invMask N P ⊢ fupd E (E \ N) iprop(▷ P ∗ (▷ P -∗ fupd (E \ N) E emp)) := by
  unfold invMask
  refine Iris.BI.exists_elim fun i => sep_pure_elim_l fun hiN => ?_
  have hiE : Pos.ofNat i ∈ E := hsub _ hiN
  have hsub_i_E : ({Pos.ofNat i} : CoPset) ⊆ E := fun p hp => (CoPset.in_singleton.mp hp) ▸ hiE
  have hsub_EN_Ei : coPsetDiff E N ⊆ coPsetDiff E ({Pos.ofNat i} : CoPset) := fun p hp =>
    let ⟨hpE, hpNotN⟩ := coPset_mem_diff.mp hp
    coPset_mem_diff.mpr ⟨hpE, fun hpi => hpNotN ((CoPset.in_singleton.mp hpi) ▸ hiN)⟩
  unfold fupd; apply Iris.BI.wand_intro; intro n x hx
  rcases hx with ⟨xi, xwe, Hx, hOwnI, ⟨xw, xe, Hwe, ⟨_, ⟨entries, rfl⟩, ⟨xnd, xw1, Hw1, hnodup, ⟨xa, xw2, Hw2, hAuth, ⟨xd, xs, Hw3, hDfree, hSlots⟩⟩⟩⟩, hOwnE⟩⟩
  have hord_base : xi ⊕ᵣ (xnd ⊕ᵣ xa ⊕ᵣ xd ⊕ᵣ xs) ⊕ᵣ xe ≼ₒ{n} x.val :=
    (ORA.op_monoN_ord (ORA.ordN_refl xi) ((ORA.op_monoN_ord ((ORA.op_monoN_ord (ORA.ordN_refl xnd)
      ((ORA.op_monoN_ord (ORA.ordN_refl xa) Hw3).trans Hw2)).trans Hw1) (ORA.ordN_refl xe)).trans Hwe)).trans Hx
  have hAuthI_v : ✓{n} (xa ⊕ᵣ xi) := by
    have hord : (xa ⊕ᵣ xi) ⊕ᵣ (xnd ⊕ᵣ xd ⊕ᵣ xs ⊕ᵣ xe) ≼ₒ{n} x.val := (ordN_of_eq (by ac_rfl)).trans hord_base
    exact ORA.validN_op_left (ORA.validN_of_ordN hord x.property)
  obtain ⟨Q, hmem, hPQ_dist⟩ := inv_table_lookup_later (⟨xa, xi, ORA.ordN_refl _, hAuth, hOwnI⟩ : iprop(ownInvRaw (● toInvTable entries) ∗ ownI i P) n ⟨xa ⊕ᵣ xi, hAuthI_v⟩)
  rcases invSlots_extract hmem n ⟨xs, _⟩ hSlots with ⟨xslot, xrest, Hxs, hSlot, hRest⟩
  rw [ownE_split hsub_i_E, ownE_split hsub_EN_Ei] at hOwnE
  rcases hOwnE with ⟨xe_i, xe_rest, Hxe, hEi, ⟨xe_EN, xe_Nmi, Hxe2, hEEN, hENmi⟩⟩
  have hord_split : xi ⊕ᵣ (xnd ⊕ᵣ xa ⊕ᵣ xd ⊕ᵣ xslot ⊕ᵣ xrest) ⊕ᵣ (xe_i ⊕ᵣ xe_EN ⊕ᵣ xe_Nmi) ≼ₒ{n} x.val :=
    (ORA.op_monoN_ord (ORA.ordN_refl xi) (ORA.op_monoN_ord
      (ORA.op_monoN_ord (ORA.ordN_refl xnd) (ORA.op_monoN_ord (ORA.ordN_refl xa) (ORA.op_monoN_ord (ORA.ordN_refl xd) Hxs)))
      ((ORA.op_monoN_ord (ORA.ordN_refl xe_i) Hxe2).trans Hxe))).trans hord_base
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
      exact ownE_disjoint_false (CoPset.in_singleton.mpr rfl) (CoPset.in_singleton.mpr rfl) n ⟨xslot ⊕ᵣ xe_i, hv_ee⟩ ⟨xslot, xe_i, ORA.ordN_refl _, hR, hEi⟩
  rcases hLeft with ⟨xq, xdi, Hxslot, hLaterQ, hDi⟩
  have hord_full : xi ⊕ᵣ (xnd ⊕ᵣ xa ⊕ᵣ xd ⊕ᵣ (xq ⊕ᵣ xdi) ⊕ᵣ xrest) ⊕ᵣ (xe_i ⊕ᵣ xe_EN ⊕ᵣ xe_Nmi) ≼ₒ{n} x.val :=
    (ORA.op_monoN_ord (ORA.ordN_refl xi) (ORA.op_monoN_ord (ORA.op_monoN_ord (ORA.ordN_refl xnd)
      (ORA.op_monoN_ord (ORA.ordN_refl xa) (ORA.op_monoN_ord (ORA.ordN_refl xd)
        (ORA.op_monoN_ord Hxslot (ORA.ordN_refl xrest))))) (ORA.ordN_refl _))).trans hord_split
  have hSlots'_v : ✓{n} (xrest ⊕ᵣ xe_i) := by
    have hord : (xrest ⊕ᵣ xe_i) ⊕ᵣ (xi ⊕ᵣ xnd ⊕ᵣ xa ⊕ᵣ xd ⊕ᵣ xq ⊕ᵣ xdi ⊕ᵣ xe_EN ⊕ᵣ xe_Nmi) ≼ₒ{n} x.val :=
      (ordN_of_eq (by ac_rfl)).trans hord_full
    exact ORA.validN_op_left (ORA.validN_of_ordN hord x.property)
  have hSlots' : invSlots entries n ⟨xrest ⊕ᵣ xe_i, hSlots'_v⟩ := hRest n xe_i (Nat.le_refl n) hSlots'_v (Or.inr hEi)
  have hxq_v : ✓{n} xq := ORA.validN_op_left (ORA.validN_of_ordN Hxslot hslot_v)
  have hLaterP : iprop(▷ P) n ⟨xq, hxq_v⟩ := (hPQ_dist n xq (Nat.le_refl n) hxq_v).mpr hLaterQ
  have hClose_v : ✓{n} (xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi) := by
    have hord : (xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi) ⊕ᵣ (xnd ⊕ᵣ xa ⊕ᵣ xd ⊕ᵣ xq ⊕ᵣ xrest ⊕ᵣ xe_i ⊕ᵣ xe_EN) ≼ₒ{n} x.val :=
      (ordN_of_eq (by ac_rfl)).trans hord_full
    exact ORA.validN_op_left (ORA.validN_of_ordN hord x.property)
  have hClose : iprop(▷ P -∗ fupd (E \ N) E emp) n ⟨xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi, hClose_v⟩ := by
    intro m1 xp Hm1 Hv1 hP_m1 m2 xwe2 Hm2 Hv2 hwe2
    have hm_le : m2 ≤ n := Nat.le_trans Hm2 Hm1
    rcases hwe2 with ⟨xw2, xe_EN2, Hwe2, ⟨_, ⟨entries2, rfl⟩, ⟨xnd2, xw21, Hw21, hnodup2, ⟨xa2, xw22, Hw22, hAuth2, ⟨xd2, xs2, Hw23, hDfree2, hSlots2⟩⟩⟩⟩, hEEN2⟩
    have hord2_base : ((xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi) ⊕ᵣ xp) ⊕ᵣ ((xnd2 ⊕ᵣ xa2 ⊕ᵣ xd2 ⊕ᵣ xs2) ⊕ᵣ xe_EN2) ≼ₒ{m2} ((xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi) ⊕ᵣ xp) ⊕ᵣ xwe2 :=
      ORA.op_monoN_ord (ORA.ordN_refl _) ((ORA.op_monoN_ord ((ORA.op_monoN_ord (ORA.ordN_refl xnd2)
        ((ORA.op_monoN_ord (ORA.ordN_refl xa2) Hw23).trans Hw22)).trans Hw21) (ORA.ordN_refl xe_EN2)).trans Hwe2)
    have hAuthI2_v : ✓{m2} (xa2 ⊕ᵣ xi) := by
      have hord : (xa2 ⊕ᵣ xi) ⊕ᵣ (xdi ⊕ᵣ xe_Nmi ⊕ᵣ xp ⊕ᵣ xnd2 ⊕ᵣ xd2 ⊕ᵣ xs2 ⊕ᵣ xe_EN2) ≼ₒ{m2} ((xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi) ⊕ᵣ xp) ⊕ᵣ xwe2 :=
        (ordN_of_eq (by ac_rfl)).trans hord2_base
      exact ORA.validN_op_left (ORA.validN_of_ordN hord Hv2)
    have hOwnI2 : ownI i P m2 ⟨xi, ORA.validN_op_right hAuthI2_v⟩ := (ownI i P).mono hOwnI (ORA.ordN_refl _) hm_le
    obtain ⟨Q2, hmem2, hPQ2_dist⟩ := inv_table_lookup_later (⟨xa2, xi, ORA.ordN_refl _, hAuth2, hOwnI2⟩ : iprop(ownInvRaw (● toInvTable entries2) ∗ ownI i P) m2 ⟨xa2 ⊕ᵣ xi, hAuthI2_v⟩)
    rcases invSlots_extract hmem2 m2 ⟨xs2, _⟩ hSlots2 with ⟨xslot2, xrest2, Hxs2, hSlot2, hRest2⟩
    have hord2_split : ((xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi) ⊕ᵣ xp) ⊕ᵣ ((xnd2 ⊕ᵣ xa2 ⊕ᵣ xd2 ⊕ᵣ xslot2 ⊕ᵣ xrest2) ⊕ᵣ xe_EN2) ≼ₒ{m2} ((xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi) ⊕ᵣ xp) ⊕ᵣ xwe2 :=
      (ORA.op_monoN_ord (ORA.ordN_refl _) (ORA.op_monoN_ord (ORA.op_monoN_ord (ORA.ordN_refl xnd2)
        (ORA.op_monoN_ord (ORA.ordN_refl xa2) (ORA.op_monoN_ord (ORA.ordN_refl xd2) Hxs2))) (ORA.ordN_refl _))).trans hord2_base
    have hslot2_v : ✓{m2} xslot2 := by
      have hord : xslot2 ⊕ᵣ (xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi ⊕ᵣ xp ⊕ᵣ xnd2 ⊕ᵣ xa2 ⊕ᵣ xd2 ⊕ᵣ xrest2 ⊕ᵣ xe_EN2) ≼ₒ{m2} ((xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi) ⊕ᵣ xp) ⊕ᵣ xwe2 :=
        (ordN_of_eq (by ac_rfl)).trans hord2_split
      exact ORA.validN_op_left (ORA.validN_of_ordN hord Hv2)
    have hEi2 : ownE (Extra := Extra) ({Pos.ofNat i} : CoPset) m2 ⟨xslot2, hslot2_v⟩ := by
      rcases hSlot2 with hL2 | hR2
      · exfalso
        rcases hL2 with ⟨xq2, xdi2, Hxslot2, _, hDi2⟩
        have hord2_sl : ((xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi) ⊕ᵣ xp) ⊕ᵣ ((xnd2 ⊕ᵣ xa2 ⊕ᵣ xd2 ⊕ᵣ (xq2 ⊕ᵣ xdi2) ⊕ᵣ xrest2) ⊕ᵣ xe_EN2) ≼ₒ{m2} ((xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi) ⊕ᵣ xp) ⊕ᵣ xwe2 :=
          (ORA.op_monoN_ord (ORA.ordN_refl _) (ORA.op_monoN_ord (ORA.op_monoN_ord (ORA.ordN_refl xnd2)
            (ORA.op_monoN_ord (ORA.ordN_refl xa2) (ORA.op_monoN_ord (ORA.ordN_refl xd2)
              (ORA.op_monoN_ord Hxslot2 (ORA.ordN_refl xrest2))))) (ORA.ordN_refl _))).trans hord2_split
        have hv_dd : ✓{m2} (xdi ⊕ᵣ xdi2) := by
          have hord : (xdi ⊕ᵣ xdi2) ⊕ᵣ (xe_Nmi ⊕ᵣ xi ⊕ᵣ xp ⊕ᵣ xnd2 ⊕ᵣ xa2 ⊕ᵣ xd2 ⊕ᵣ xq2 ⊕ᵣ xrest2 ⊕ᵣ xe_EN2) ≼ₒ{m2} ((xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi) ⊕ᵣ xp) ⊕ᵣ xwe2 :=
            (ordN_of_eq (by ac_rfl)).trans hord2_sl
          exact ORA.validN_op_left (ORA.validN_of_ordN hord Hv2)
        exact ownD_disjoint_false (CoPset.in_singleton.mpr rfl) (CoPset.in_singleton.mpr rfl) m2 ⟨xdi ⊕ᵣ xdi2, hv_dd⟩
          ⟨xdi, xdi2, ORA.ordN_refl _, (ownD (Extra := Extra) _).mono hDi (ORA.ordN_refl _) hm_le, hDi2⟩
      · exact hR2
    have hSlots2'_v : ✓{m2} (xrest2 ⊕ᵣ (xp ⊕ᵣ xdi)) := by
      have hord : (xrest2 ⊕ᵣ (xp ⊕ᵣ xdi)) ⊕ᵣ (xe_Nmi ⊕ᵣ xi ⊕ᵣ xnd2 ⊕ᵣ xa2 ⊕ᵣ xd2 ⊕ᵣ xslot2 ⊕ᵣ xe_EN2) ≼ₒ{m2} ((xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi) ⊕ᵣ xp) ⊕ᵣ xwe2 :=
        (ordN_of_eq (by ac_rfl)).trans hord2_split
      exact ORA.validN_op_left (ORA.validN_of_ordN hord Hv2)
    have hQ2_m2 : iprop(▷ Q2) m2 ⟨xp, ORA.validN_op_left (ORA.validN_op_right hSlots2'_v)⟩ :=
      (hPQ2_dist m2 xp (Nat.le_refl m2) _).mp (iprop(▷ P).mono hP_m1 (ORA.ordN_refl _) Hm2)
    have hDi_m2 : ownD (Extra := Extra) ({Pos.ofNat i} : CoPset) m2 ⟨xdi, ORA.validN_op_right (ORA.validN_op_right hSlots2'_v)⟩ :=
      (ownD (Extra := Extra) _).mono hDi (ORA.ordN_refl _) hm_le
    have hSlots2' : invSlots entries2 m2 ⟨xrest2 ⊕ᵣ (xp ⊕ᵣ xdi), hSlots2'_v⟩ :=
      hRest2 m2 (xp ⊕ᵣ xdi) (Nat.le_refl m2) hSlots2'_v (Or.inl ⟨xp, xdi, ORA.ordN_refl _, hQ2_m2, hDi_m2⟩)
    have hEfull_v : ✓{m2} (xslot2 ⊕ᵣ (xe_EN2 ⊕ᵣ xe_Nmi)) := by
      have hord : (xslot2 ⊕ᵣ (xe_EN2 ⊕ᵣ xe_Nmi)) ⊕ᵣ (xdi ⊕ᵣ xi ⊕ᵣ xp ⊕ᵣ xnd2 ⊕ᵣ xa2 ⊕ᵣ xd2 ⊕ᵣ xrest2) ≼ₒ{m2} ((xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi) ⊕ᵣ xp) ⊕ᵣ xwe2 :=
        (ordN_of_eq (by ac_rfl)).trans hord2_split
      exact ORA.validN_op_left (ORA.validN_of_ordN hord Hv2)
    have hEfull : ownE (Extra := Extra) E m2 ⟨xslot2 ⊕ᵣ (xe_EN2 ⊕ᵣ xe_Nmi), hEfull_v⟩ := by
      rw [ownE_split hsub_i_E, ownE_split hsub_EN_Ei]
      exact ⟨xslot2, xe_EN2 ⊕ᵣ xe_Nmi, ORA.ordN_refl _, hEi2,
        ⟨xe_EN2, xe_Nmi, ORA.ordN_refl _, hEEN2, (ownE (Extra := Extra) _).mono hENmi (ORA.ordN_refl _) hm_le⟩⟩
    exact le_upd_intro m2 _ ⟨xnd2 ⊕ᵣ (xa2 ⊕ᵣ (xd2 ⊕ᵣ (xrest2 ⊕ᵣ (xp ⊕ᵣ xdi)))),
      (xslot2 ⊕ᵣ (xe_EN2 ⊕ᵣ xe_Nmi)) ⊕ᵣ xi, (ordN_of_eq (by ac_rfl)).trans hord2_split,
      ⟨_, ⟨entries2, rfl⟩, xnd2, xa2 ⊕ᵣ (xd2 ⊕ᵣ (xrest2 ⊕ᵣ (xp ⊕ᵣ xdi))), ORA.ordN_refl _, hnodup2,
        xa2, xd2 ⊕ᵣ (xrest2 ⊕ᵣ (xp ⊕ᵣ xdi)), ORA.ordN_refl _, hAuth2,
        xd2, xrest2 ⊕ᵣ (xp ⊕ᵣ xdi), ORA.ordN_refl _, hDfree2, hSlots2'⟩,
      ⟨xslot2 ⊕ᵣ (xe_EN2 ⊕ᵣ xe_Nmi), xi, ORA.ordN_refl _, hEfull, ORA.ordN_unit⟩⟩
  exact le_upd_intro n x ⟨xnd ⊕ᵣ (xa ⊕ᵣ (xd ⊕ᵣ (xrest ⊕ᵣ xe_i))),
    xe_EN ⊕ᵣ (xq ⊕ᵣ (xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi)), (ordN_of_eq (by ac_rfl)).trans hord_full,
    ⟨_, ⟨entries, rfl⟩, xnd, xa ⊕ᵣ (xd ⊕ᵣ (xrest ⊕ᵣ xe_i)), ORA.ordN_refl _, hnodup,
      xa, xd ⊕ᵣ (xrest ⊕ᵣ xe_i), ORA.ordN_refl _, hAuth, xd, xrest ⊕ᵣ xe_i, ORA.ordN_refl _, hDfree, hSlots'⟩,
    ⟨xe_EN, xq ⊕ᵣ (xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi), ORA.ordN_refl _, hEEN,
      ⟨xq, xdi ⊕ᵣ xe_Nmi ⊕ᵣ xi, ORA.ordN_refl _, hLaterP, hClose⟩⟩⟩

/-- Open and close `inv N P` in namespace `N` (`N.mask ⊆ E`). -/
theorem inv_open {Extra : ExtraGF} (N : Namespace) (E : CoPset) (hsub : N.mask ⊆ E)
    (P : X86MtIPropFor Extra) :
    inv N P ⊢ fupd E (E \ N.mask) iprop(▷ P ∗ (▷ P -∗ fupd (E \ N.mask) E emp)) :=
  invMask_open N.mask E hsub P

/-- Open and close a timeless invariant `inv N P` without `▷`. -/
theorem inv_open_timeless {Extra : ExtraGF} (N : Namespace) (E : CoPset) (hsub : N.mask ⊆ E)
    (P : X86MtIPropFor Extra) [Timeless P] :
    inv N P ⊢ fupd E (E \ N.mask) iprop(P ∗ (P -∗ fupd (E \ N.mask) E emp)) := by
  refine (inv_open N E hsub P).trans (fupd_elim ?_)
  have hclose : iprop(▷ P -∗ fupd (E \ N.mask) E emp) ⊢ iprop(P -∗ fupd (E \ N.mask) E emp) :=
    Iris.BI.wand_mono Iris.BI.later_intro .rfl
  exact (Iris.BI.sep_mono (fupd_timeless (E := E \ N.mask)) hclose).trans fupd_frame_r

/-- Open a non-timeless invariant `inv N P` using 1 later credit (`£ 1`) to strip `▷ P` to `P`. -/
theorem inv_open_lc {Extra : ExtraGF} (N : Namespace) (E : CoPset) (hsub : N.mask ⊆ E)
    (P : X86MtIPropFor Extra) :
    iprop(inv N P ∗ (£ 1 : X86MtIPropFor Extra)) ⊢
      fupd E (E \ N.mask) iprop(P ∗ (P -∗ fupd (E \ N.mask) E emp)) := by
  refine (Iris.BI.sep_mono (inv_open N E hsub P) .rfl).trans (fupd_frame_r.trans (fupd_elim ?_))
  have hshuf :
      iprop((▷ P ∗ (▷ P -∗ fupd (E \ N.mask) E emp)) ∗ (£ 1 : X86MtIPropFor Extra)) ⊢
      iprop(((£ 1 : X86MtIPropFor Extra) ∗ ▷ P) ∗ (▷ P -∗ fupd (E \ N.mask) E emp)) :=
    Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans
      (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)))
  have helim : iprop((£ 1 : X86MtIPropFor Extra) ∗ ▷ P) ⊢ fupd (E \ N.mask) (E \ N.mask) P :=
    Iris.BI.wand_elim (Iris.BI.wand_entails (Iris.lc_fupd_elim_later (E := E \ N.mask)))
  have hclose : iprop(▷ P -∗ fupd (E \ N.mask) E emp) ⊢ iprop(P -∗ fupd (E \ N.mask) E emp) :=
    Iris.BI.wand_mono Iris.BI.later_intro .rfl
  exact hshuf.trans ((Iris.BI.sep_mono helim hclose).trans fupd_frame_r)

end X86.Concurrent
