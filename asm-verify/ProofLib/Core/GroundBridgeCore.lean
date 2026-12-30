/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.WorldCore
public import ProofLib.Core.GroundDefs
import Iris.BI.DerivedLaws

/-!
# ISA-Neutral Ground Partial-Heap Bridge (`ProofLib.Core.GroundBridgeCore`)

- **Layer / Role**: Internal engine model (`ProofLib:Core`, zero ISA-specific imports).
- **Purpose**: Bridges byte-granular ground partial heaps (`GroundCell`, `GroundHeap`) to the
  ISA-neutral step-indexed camera `WorldURCore V DivW` parameterized over any
  `V : LinuxCpuView State Regs` and division-width tag `DivW : Type`:
  1. Exact embedding `groundWorldCore : GroundHeap → WorldURCore V DivW` and projection
     `extractGroundHeapCore : Memory → MachineFragCore Regs LinuxUR → GhostUR → GroundHeap`
     across both physical data memory (`DataCellUR`) and authoritative
     `Nat → Option (List (BitVec 8))` ghost maps (`.authNatMap`).
  2. Composition, compatibility, disjointness, and sub-heap extraction lemmas for physical
     ground heaps, frozen pools, register fragments, and `.authNatMap` ghost state.
  3. State-independent exact holding predicate `GroundHoldsExactCore` and state-indexed holding
     predicate `GroundHoldsAtRawCore` with introduction, peeling, framing, and `bupd` elimination
     rules.
  4. World-level continuation extraction (`ground_continuation_extract_core`) and initial-state
     satisfaction (`ground_initial_sat_core`) helpers for ground adequacy.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open AsmCore AsmCore.Process

/-! ## Camera Helpers (`agreeValOpt`, `DFrac`, `MachineFragCore`, `GhostUR`) -/

private local instance instAssocCMRA {M : Type _} [Iris.CMRA M] :
    Std.Associative (Iris.ORA.op (α := M)) :=
  ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩

private local instance instCommCMRA {M : Type _} [Iris.CMRA M] :
    Std.Commutative (Iris.ORA.op (α := M)) :=
  ⟨fun _ _ => Iris.ORA.comm⟩

private theorem ucmra_unit_right_id {M : Type _} [Iris.UCMRA M] {x : M} :
    x • Iris.UORA.unit = x :=
  Iris.ORA.comm.trans Iris.UORA.unit_left_id

private theorem dfrac_not_valid_op_own_one (dq : Iris.DFrac) :
    ¬ ✓ (dq • Iris.DFrac.own 1) := by
  cases dq with
  | own q =>
    intro hv
    have hle : q.val + (1 : Iris.Qp).val ≤ 1 := hv
    have hpos : 0 < q.val := q.property
    have h1 : (1 : Iris.Qp).val = 1 := rfl
    grind
  | discard =>
    intro hv
    have hlt : (1 : Iris.Qp).val < 1 := hv
    have h1 : (1 : Iris.Qp).val = 1 := rfl
    grind
  | ownDiscard q =>
    intro hv
    have hlt : q.val + (1 : Iris.Qp).val < 1 := hv
    have hpos : 0 < q.val := q.property
    have h1 : (1 : Iris.Qp).val = 1 := rfl
    grind

private theorem dfrac_not_validN_op_own_one (dq : Iris.DFrac) :
    ¬ ✓{0} (dq • Iris.DFrac.own 1) := fun hv =>
  dfrac_not_valid_op_own_one dq (Iris.ORA.Discrete.discrete_valid hv)

private theorem dfrac_not_validN_own_one_op (dq : Iris.DFrac) :
    ¬ ✓{0} (Iris.DFrac.own 1 • dq) := fun hv =>
  dfrac_not_validN_op_own_one dq (Iris.ORA.comm (x := Iris.DFrac.own 1) (y := dq) ▸ hv)

private theorem opt_none_op_id {α : Type} [Iris.CMRA α] (x : Option α) :
    (none : Option α) • x = x := by
  cases x <;> rfl

private theorem opt_op_none_id {α : Type} [Iris.CMRA α] (x : Option α) :
    x • (none : Option α) = x := by
  cases x <;> rfl

private theorem vaAccount_unit_left_id (va : VaAccount) :
    ({} : VaAccount) • va = va :=
  Iris.UORA.unit_left_id

private theorem vaAccount_unit_right_id (va : VaAccount) :
    va • ({} : VaAccount) = va :=
  ucmra_unit_right_id

private theorem cmra_validN_op_right {M : Type _} [Iris.CMRA M] {n : Nat} {x y : M}
    (h : ✓{n} (x • y)) : ✓{n} y :=
  Iris.ORA.validN_op_left (Iris.ORA.comm (x := x) (y := y) ▸ h)

private theorem ghostUR_op_car (g1 g2 : GhostUR) (s : GhostSchemaRaw) (γ : Nat) :
    ((g1 • g2) s).car γ = (g1 s).car γ • (g2 s).car γ := rfl

private theorem ghostSingleton_authNatMap_car (γ γ' : Nat) (x : GhostSlotCMRA .authNatMap) :
    (ghostSingleton .authNatMap γ x .authNatMap).car γ' =
      (Iris.GenMap.singleton γ x).car γ' := by
  simp [ghostSingleton, Iris.discreteFunSingleton]

/-- Extract the unique agreed value from a valid discrete `Iris.Agree`. -/
@[expose] noncomputable def agreeValOpt {α : Type} (ag : Iris.Agree (DiscreteVal α)) : Option α :=
  letI := Classical.propDecidable
  if h : ∃ a : α, ag = Iris.toAgree ⟨a⟩ then some (Classical.choose h) else none

theorem agreeValOpt_toAgree {α : Type} (a : α) :
    agreeValOpt (Iris.toAgree (DiscreteVal.mk a)) = some a := by
  classical
  unfold agreeValOpt
  have hex : ∃ a' : α, Iris.toAgree (DiscreteVal.mk a) = Iris.toAgree ⟨a'⟩ := ⟨a, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  have hinj := Iris.Agree.toAgree_inj hspec
  exact congrArg Option.some (congrArg DiscreteVal.val hinj.symm)

theorem agreeValOpt_eq_some_iff {α : Type} {ag : Iris.Agree (DiscreteVal α)} {a : α} :
    agreeValOpt ag = some a ↔ ag = Iris.toAgree ⟨a⟩ := by
  constructor
  · intro h
    classical
    unfold agreeValOpt at h
    split at h
    · rename_i hex
      injection h with heq
      rw [← heq]
      exact Classical.choose_spec hex
    · nomatch h
  · rintro rfl
    exact agreeValOpt_toAgree a

theorem agreeValOpt_of_validN {α : Type} {ag : Iris.Agree (DiscreteVal α)} (hv : ✓{0} ag) :
    ∃ a : α, agreeValOpt ag = some a ∧ ag = Iris.toAgree ⟨a⟩ := by
  obtain ⟨⟨a⟩, ha⟩ := Iris.Agree.toAgree_uninj (Iris.ORA.Discrete.discrete_valid hv)
  exact ⟨a, agreeValOpt_eq_some_iff.mpr ha.symm, ha.symm⟩

/-! ## Exact Embedding `GroundHeap → WorldURCore` -/

/-- Translate a `GroundCell` into its canonical `DataCellUR` element. -/
@[expose] def groundCellToDataCell : GroundCell → DataCellUR
  | .rw b => .inr (.own 1, Iris.toAgree ⟨b⟩)
  | .ro b => .inr (.discard, Iris.toAgree ⟨b⟩)
  | .protNone => .inl (.excl ⟨.protNone⟩)
  | .lazy => .inl (.excl ⟨.lazyFree⟩)

/-- Pure-data `MachineFragCore Regs LinuxUR` owning only `dataMem` from a ground physical map. -/
@[expose] def groundPhysFragCore {Regs : Type} (phys : BitVec 64 → Option GroundCell) :
    MachineFragCore Regs LinuxUR :=
  { dataMem := fun a => (phys a).map groundCellToDataCell, os := {} }

theorem groundPhysFragCore_empty {Regs : Type} :
    groundPhysFragCore (Regs := Regs) (fun _ => none) = Iris.UORA.unit :=
  MachineFragCore.extLinux rfl rfl (funext fun _ => rfl) (funext fun _ => rfl) (funext fun _ => rfl)
    rfl rfl (funext fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem machineRelPropCore_groundPhysFragCore {State Regs : Type} (V : LinuxCpuView State Regs)
    {s : State} {phys : BitVec 64 → Option GroundCell}
    (hm : GroundHeap.PhysMatches phys (V.stateMem s)) :
    MachineRelPropCore V s (groundPhysFragCore phys) := by
  refine ⟨trivial, trivial, ?_, (fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
    trivial, Nat.zero_le _, fdsRel_unit (V.stateOs s).fs, Nat.zero_le _,
    trivial, trivial, trivial, trivial, ?_, trivial, trivial,
    (fun _ h => nomatch h), trivial, trivial, (fun _ h => nomatch h),
    icacheRelCore_unit V s, (fun _ => trivial)⟩
  · intro a c hc
    dsimp only [groundPhysFragCore] at hc
    cases hpa : phys a with
    | none => rw [hpa] at hc; nomatch hc
    | some gc =>
      rw [hpa] at hc
      injection hc with hceq; subst hceq
      have hg := hm a gc hpa
      cases gc with
      | rw b =>
        obtain ⟨hr, hp, hlf⟩ := hg
        exact ⟨Iris.DFrac.valid_own_one, b, rfl, hlf, hr, hp⟩
      | ro b =>
        obtain ⟨hr, hp, hlf⟩ := hg
        exact ⟨trivial, b, rfl, hlf, hr, hp⟩
      | protNone => exact hg
      | lazy => exact hg
  · exact ⟨.gib64, fun g' _ => by cases g' <;> exact VaPool.empty_unit,
      Or.inl VaPool.empty_unit⟩

theorem groundPhysFragCore_op_of_disjoint {Regs : Type} {h1 h2 : GroundHeap} (hd : h1.Disjoint h2) :
    groundPhysFragCore (Regs := Regs) (h1.union h2).phys =
      groundPhysFragCore h1.phys • groundPhysFragCore h2.phys := by
  refine MachineFragCore.extLinux rfl rfl ?_ (funext fun _ => rfl) (funext fun _ => rfl)
    rfl rfl (funext fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  funext a
  change ((h1.union h2).phys a).map groundCellToDataCell =
    ((h1.phys a).map groundCellToDataCell) • ((h2.phys a).map groundCellToDataCell)
  dsimp only [GroundHeap.union]
  rcases hd.1 a with h1n | h2n | ⟨b, h1ro, h2ro⟩
  · rw [h1n]; cases h2.phys a <;> rfl
  · rw [h2n]; cases h1.phys a <;> rfl
  · rw [h1ro, h2ro]
    change some (Iris.Csum.inr (Iris.DFrac.discard, Iris.toAgree (DiscreteVal.mk b))) =
      some (Iris.Csum.inr ((Iris.DFrac.discard • Iris.DFrac.discard),
        Iris.toAgree (DiscreteVal.mk b) • Iris.toAgree (DiscreteVal.mk b)))
    rw [Iris.Agree.idemp]
    rfl

/-- Build the `Iris.View NatMapViewRel` element for ghost name `γ` from a `GroundHeap`. -/
@[expose] noncomputable def groundNatMapView (h : GroundHeap) (hv : h.GhostValid) (γ : Nat) :
    Iris.View NatMapViewRel where
  auth := (h.auth γ).map fun m => (.own 1, Iris.toAgree ⟨m⟩)
  frag :=
    { car := fun k => (h.frag γ k).map fun bs => (.own 1, Iris.toAgree ⟨bs⟩)
      bound := by
        obtain ⟨BK, hBK⟩ := hv.2.1 γ
        exact ⟨BK, fun k hk => by simp [hBK k hk]⟩ }

theorem groundNatMapView_validN (h : GroundHeap) (hv : h.GhostValid) (γ : Nat) :
    ✓{0} (groundNatMapView h hv γ) := by
  dsimp only [groundNatMapView]
  cases ha : h.auth γ with
  | none =>
    simp only [Option.map_none]
    refine ⟨⟨fun k => h.frag γ k⟩, fun k x hx => ?_⟩
    dsimp only at hx
    cases hfk : h.frag γ k with
    | none => rw [hfk] at hx; nomatch hx
    | some bs =>
      rw [hfk] at hx; injection hx with heq; subst heq
      exact ⟨Iris.DFrac.valid_own_one, bs, rfl, hfk⟩
  | some m =>
    simp only [Option.map_some]
    refine ⟨Iris.DFrac.valid_own_one.validN, ⟨m⟩, .rfl, fun k x hx => ?_⟩
    dsimp only at hx
    cases hfk : h.frag γ k with
    | none => rw [hfk] at hx; nomatch hx
    | some bs =>
      rw [hfk] at hx; injection hx with heq; subst heq
      exact ⟨Iris.DFrac.valid_own_one, bs, rfl, hv.2.2 γ m k bs ha hfk⟩

/-- Embed a `GroundHeap`'s ghost component into `AtomSep.GhostUR` (zero on non-`.authNatMap` schemas). -/
@[expose] noncomputable def groundGhostUR (h : GroundHeap) (hv : h.GhostValid) : GhostUR :=
  letI := Classical.propDecidable
  fun s =>
    match s with
    | .authNatMap =>
      { car := fun γ =>
          if h.auth γ = none ∧ ∀ k, h.frag γ k = none then none
          else some (groundNatMapView h hv γ)
        bound := by
          obtain ⟨B, hB⟩ := hv.1
          exact ⟨B, fun γ hγ => by simp [hB γ hγ]⟩ }
    | .exclNat => Iris.UORA.unit
    | .exclBytes => Iris.UORA.unit
    | .agreeBytes => Iris.UORA.unit
    | .dfracNat => Iris.UORA.unit
    | .dfracBytes => Iris.UORA.unit

theorem groundGhostUR_authNatMap_car_none {h : GroundHeap} {hv : h.GhostValid} {γ : Nat}
    (he : h.auth γ = none ∧ ∀ k, h.frag γ k = none) :
    (groundGhostUR h hv .authNatMap).car γ = none := by
  dsimp only [groundGhostUR]; split
  · rfl
  · contradiction

theorem groundGhostUR_authNatMap_car_some {h : GroundHeap} {hv : h.GhostValid} {γ : Nat}
    (hne : ¬ (h.auth γ = none ∧ ∀ k, h.frag γ k = none)) :
    (groundGhostUR h hv .authNatMap).car γ = some (groundNatMapView h hv γ) := by
  dsimp only [groundGhostUR]; split
  · contradiction
  · rfl

theorem groundGhostUR_validN (h : GroundHeap) (hv : h.GhostValid) :
    ✓{0} (groundGhostUR h hv) := by
  intro s
  cases s with
  | authNatMap =>
    intro γ
    change ✓{0} ((groundGhostUR h hv .authNatMap).car γ)
    by_cases he : h.auth γ = none ∧ ∀ k, h.frag γ k = none
    · rw [groundGhostUR_authNatMap_car_none he]; trivial
    · rw [groundGhostUR_authNatMap_car_some he]; exact groundNatMapView_validN h hv γ
  | exclNat | exclBytes | agreeBytes | dfracNat | dfracBytes =>
    exact Iris.UORA.unit_valid.validN

theorem groundGhostUR_empty :
    groundGhostUR GroundHeap.empty GroundHeap.empty_ghostValid = Iris.UORA.unit := by
  funext s
  cases s with
  | authNatMap =>
    apply Iris.GenMap.ext; funext γ
    exact groundGhostUR_authNatMap_car_none ⟨rfl, fun _ => rfl⟩
  | exclNat | exclBytes | agreeBytes | dfracNat | dfracBytes => rfl

theorem groundGhostUR_op_of_disjoint {h1 h2 : GroundHeap}
    (hd : h1.Disjoint h2) (hv1 : h1.GhostValid) (hv2 : h2.GhostValid) :
    groundGhostUR (h1.union h2) (GroundHeap.ghostValid_union hd hv1 hv2) =
      groundGhostUR h1 hv1 • groundGhostUR h2 hv2 := by
  funext s
  cases s with
  | exclNat | exclBytes | agreeBytes | dfracNat | dfracBytes =>
    exact Iris.UORA.unit_left_id.symm
  | authNatMap =>
    apply Iris.GenMap.ext; funext γ
    rw [ghostUR_op_car]
    have hunion_empty :
        ((h1.union h2).auth γ = none ∧ ∀ k, (h1.union h2).frag γ k = none) ↔
        ((h1.auth γ = none ∧ ∀ k, h1.frag γ k = none) ∧
         (h2.auth γ = none ∧ ∀ k, h2.frag γ k = none)) := by
      constructor
      · rintro ⟨ha, hf⟩
        dsimp only [GroundHeap.union] at ha hf
        have ha1 : h1.auth γ = none := by cases h : h1.auth γ <;> simp_all
        have ha2 : h2.auth γ = none := by rw [ha1] at ha; exact ha
        refine ⟨⟨ha1, fun k => ?_⟩, ⟨ha2, fun k => ?_⟩⟩
        · have := hf k; cases h : h1.frag γ k <;> simp_all
        · have := hf k; cases h : h1.frag γ k <;> simp_all
      · rintro ⟨⟨ha1, hf1⟩, ⟨ha2, hf2⟩⟩
        exact ⟨by simp [GroundHeap.union, ha1, ha2], fun k => by simp [GroundHeap.union, hf1 k, hf2 k]⟩
    by_cases he1 : h1.auth γ = none ∧ ∀ k, h1.frag γ k = none
    · by_cases he2 : h2.auth γ = none ∧ ∀ k, h2.frag γ k = none
      · have he12 := hunion_empty.mpr ⟨he1, he2⟩
        rw [groundGhostUR_authNatMap_car_none he12,
            groundGhostUR_authNatMap_car_none he1,
            groundGhostUR_authNatMap_car_none he2]; rfl
      · have hne12 : ¬ ((h1.union h2).auth γ = none ∧ ∀ k, (h1.union h2).frag γ k = none) :=
          fun h => he2 (hunion_empty.mp h).2
        rw [groundGhostUR_authNatMap_car_some hne12,
            groundGhostUR_authNatMap_car_none he1,
            groundGhostUR_authNatMap_car_some he2, opt_none_op_id]
        congr 1
        dsimp only [groundNatMapView, GroundHeap.union]
        rw [he1.1]
        congr 1
        apply Iris.GenMap.ext; funext k
        simp [he1.2 k]
    · by_cases he2 : h2.auth γ = none ∧ ∀ k, h2.frag γ k = none
      · have hne12 : ¬ ((h1.union h2).auth γ = none ∧ ∀ k, (h1.union h2).frag γ k = none) :=
          fun h => he1 (hunion_empty.mp h).1
        rw [groundGhostUR_authNatMap_car_some hne12,
            groundGhostUR_authNatMap_car_some he1,
            groundGhostUR_authNatMap_car_none he2, opt_op_none_id]
        congr 1
        dsimp only [groundNatMapView, GroundHeap.union]
        congr 1
        · cases h1.auth γ <;> simp [he2.1]
        · apply Iris.GenMap.ext; funext k
          cases h1f : h1.frag γ k <;> simp [h1f, he2.2 k]
      · have hne12 : ¬ ((h1.union h2).auth γ = none ∧ ∀ k, (h1.union h2).frag γ k = none) :=
          fun h => he1 (hunion_empty.mp h).1
        rw [groundGhostUR_authNatMap_car_some hne12,
            groundGhostUR_authNatMap_car_some he1,
            groundGhostUR_authNatMap_car_some he2]
        change some _ = some (groundNatMapView h1 hv1 γ • groundNatMapView h2 hv2 γ)
        congr 1
        dsimp only [groundNatMapView, Iris.View.Op]
        change Iris.View.mk _ _ = Iris.View.mk _ _
        congr 1
        · dsimp only [GroundHeap.union]
          rcases hd.2.1 γ with h1a | h2a
          · rw [h1a]; cases h2.auth γ <;> rfl
          · rw [h2a]; cases h1.auth γ <;> rfl
        · apply Iris.GenMap.ext; funext k
          change ((h1.union h2).frag γ k).map _ =
            Iris.ORA.op ((h1.frag γ k).map _) ((h2.frag γ k).map _)
          dsimp only [GroundHeap.union]
          rcases hd.2.2.1 γ k with h1f | h2f
          · rw [h1f]; cases h2.frag γ k <;> rfl
          · rw [h2f]; cases h1.frag γ k <;> rfl

/-- Embed a valid `GroundHeap` into `WorldURCore V DivW`. -/
@[expose] noncomputable def groundWorldCore {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type)
    (h : GroundHeap) (hv : h.GhostValid) : WorldURCore V DivW :=
  (◯V (groundPhysFragCore h.phys), ((Iris.UORA.unit : StopTraceURCore State DivW), groundGhostUR h hv))

theorem groundWorldCore_empty {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type) :
    groundWorldCore V DivW GroundHeap.empty GroundHeap.empty_ghostValid = Iris.UORA.unit := by
  refine Prod.ext ?_ (Prod.ext rfl groundGhostUR_empty)
  exact congrArg Iris.View.Frag groundPhysFragCore_empty

theorem groundWorldCore_op_of_disjoint {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) {h1 h2 : GroundHeap}
    (hd : h1.Disjoint h2) (hv1 : h1.GhostValid) (hv2 : h2.GhostValid) :
    groundWorldCore V DivW (h1.union h2) (GroundHeap.ghostValid_union hd hv1 hv2) =
      groundWorldCore V DivW h1 hv1 • groundWorldCore V DivW h2 hv2 := by
  refine Prod.ext ?_ (Prod.ext Iris.UORA.unit_left_id.symm
    (groundGhostUR_op_of_disjoint hd hv1 hv2))
  exact congrArg Iris.View.Frag (groundPhysFragCore_op_of_disjoint hd)

theorem worldURCore_validN_of_rel_ghost {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type)
    {s : State} {f : MachineFragCore Regs LinuxUR} {g : GhostUR}
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s))
    (hsig : SigStateInvCore (V.stateOs s))
    (hrel : MachineRelPropCore V s f) (hg : ✓{0} g)
    (hinv : V.stateInv s := by trivial)
    (hmon : ✓ f.exclMon := by first | assumption | trivial)
    (hhw : HwMonRel V s f.hwMon := by first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    ✓{0} ((◯V f, ((Iris.UORA.unit : StopTraceURCore State DivW), g)) : WorldURCore V DivW) := by
  refine ⟨(Iris.View.frag_validN_iff (R := MachineViewRelCore V) (n := 0)).mpr ?_,
    ⟨Iris.UORA.unit_valid.validN, hg⟩⟩
  cases h : f.exclMon with
  | none => exact ⟨⟨(s, false, false)⟩, hva, hsig, hinv, hrel, (by rw [h]; trivial), hhw⟩
  | some e =>
    cases e with
    | excl v =>
      cases hv : v.val with
      | none => exact ⟨⟨(s, false, false)⟩, hva, hsig, hinv, hrel, (by rw [h]; cases v; cases hv; trivial), hhw⟩
      | some b => exact ⟨⟨(s, false, b)⟩, hva, hsig, hinv, hrel, (by rw [h]; cases v; cases hv; rfl), hhw⟩
    | invalid => rw [h] at hmon; exact False.elim hmon

private theorem hwMonRel_op_fragRegsCore {State Regs : Type} (V : LinuxCpuView State Regs)
    {s : State} {rb : Regs} {f : MachineFragCore Regs LinuxUR}
    (hmon : f.hwMon.exclMonAddr = none) (hhw : HwMonRel V s f.hwMon) :
    HwMonRel V s (fragRegsCore rb • f).hwMon := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ExclMonAddrRel (V.stateExclMon s) (some (Iris.Excl.excl ⟨none⟩) • f.hwMon.exclMonAddr)
    rw [hmon, opt_op_none_id]; trivial
  · intro ag hag
    change (none : Option (Iris.Agree (DiscreteVal AsmCore.CacheLineSize))) • f.hwMon.zvaGranule = some ag at hag
    rw [opt_none_op_id] at hag; exact hhw.2.1 ag hag
  · intro ag hag
    change (none : Option (Iris.Agree (DiscreteVal AsmCore.CacheLineSize))) • f.hwMon.cacheLine = some ag at hag
    rw [opt_none_op_id] at hag; exact hhw.2.2.1 ag hag
  · intro ag hag
    change (none : Option (Iris.Agree (DiscreteVal (BitVec 64)))) • f.hwMon.cpuBits = some ag at hag
    rw [opt_none_op_id] at hag; exact hhw.2.2.2 ag hag

theorem groundWorldCore_validN_of_matches {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) {s : State} {h : GroundHeap}
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s))
    (hsig : SigStateInvCore (V.stateOs s)) (hm : h.Matches (V.stateMem s))
    (hinv : V.stateInv s := by trivial) :
    ✓{0} (groundWorldCore V DivW h hm.2) :=
  worldURCore_validN_of_rel_ghost V DivW hva hsig (machineRelPropCore_groundPhysFragCore V hm.1)
    (groundGhostUR_validN h hm.2) hinv

/-! ## Projection `WorldURCore → GroundHeap` (`extractGroundHeapCore`) -/

/-- Project `DataCellUR` data memory at `m` to a ground physical map. -/
@[expose] def physOfDataMem (m : Memory) (dm : BitVec 64 → Option DataCellUR) :
    BitVec 64 → Option GroundCell := fun a =>
  match dm a with
  | none => none
  | some (.inl (.excl ⟨.uninit⟩)) => some (.rw (m.read8 a))
  | some (.inl (.excl ⟨.protNone⟩)) => some .protNone
  | some (.inl (.excl ⟨.protNoneZero⟩)) => some .protNone
  | some (.inl (.excl ⟨.lazyFree⟩)) => some .lazy
  | some (.inr (.own q, _)) => if q.val = 1 then some (.rw (m.read8 a)) else some (.ro (m.read8 a))
  | some (.inr (.discard, _)) => some (.ro (m.read8 a))
  | some (.inr (.ownDiscard _, _)) => some (.ro (m.read8 a))
  | some (.inl .invalid) => none
  | some .invalid => none

/-- Project `.authNatMap` authoritative maps from `GhostUR`. -/
@[expose] noncomputable def authOfGhost (g : GhostUR) :
    Nat → Option (Nat → Option (List (BitVec 8))) := fun γ =>
  match (g .authNatMap).car γ with
  | some v =>
    match v.auth with
    | some (_, ag) => agreeValOpt ag
    | none => none
  | none => none

/-- Project `.authNatMap` fragment entries from `GhostUR`. -/
@[expose] noncomputable def fragOfGhost (g : GhostUR) :
    Nat → Nat → Option (List (BitVec 8)) := fun γ k =>
  match (g .authNatMap).car γ with
  | some v =>
    match v.frag.car k with
    | some (_, ag) => agreeValOpt ag
    | none => none
  | none => none

/-- Extract a `GroundHeap` from a concrete `(m, f, g)` triple. -/
@[expose] noncomputable def extractGroundHeapCore {Regs : Type}
    (m : Memory) (f : MachineFragCore Regs LinuxUR) (g : GhostUR) : GroundHeap where
  phys := physOfDataMem m f.dataMem
  auth := authOfGhost g
  frag := fragOfGhost g

theorem physOfDataMem_matches_core {State Regs : Type} (V : LinuxCpuView State Regs)
    {s : State} {f : MachineFragCore Regs LinuxUR} (hrel : MachineRelPropCore V s f) :
    GroundHeap.PhysMatches (physOfDataMem (V.stateMem s) f.dataMem) (V.stateMem s) := by
  intro a c hc
  dsimp only [physOfDataMem] at hc
  cases hdm : f.dataMem a with
  | none => rw [hdm] at hc; nomatch hc
  | some cell =>
    rw [hdm] at hc
    have hcell := hrel.2.2.1 a cell hdm
    rcases cell with (⟨⟨tag⟩⟩ | _) | ⟨dq, ag⟩ | _
    · cases tag with
      | uninit =>
        injection hc with heq; subst heq
        exact ⟨rfl, hcell.1, hcell.2⟩
      | protNone =>
        injection hc with heq; subst heq
        exact hcell
      | protNoneZero =>
        injection hc with heq; subst heq
        exact ⟨hcell.1, hcell.2.2⟩
      | lazyFree =>
        injection hc with heq; subst heq
        exact hcell
    · nomatch hc
    · obtain ⟨_, b, _, hnlf, hr8, hperm⟩ := hcell
      cases dq with
      | own q =>
        dsimp only at hc
        split at hc
        · injection hc with heq; subst heq
          exact ⟨rfl, hperm, hnlf⟩
        · injection hc with heq; subst heq
          exact ⟨rfl, by rw [hperm]; rfl, hnlf⟩
      | discard =>
        injection hc with heq; subst heq
        exact ⟨rfl, hperm, hnlf⟩
      | ownDiscard q =>
        injection hc with heq; subst heq
        exact ⟨rfl, by rw [hperm]; rfl, hnlf⟩
    · nomatch hc

theorem ghostOf_ghostValid_core {Regs : Type} {m : Memory}
    {f : MachineFragCore Regs LinuxUR} {g : GhostUR} (hg : ✓{0} g) :
    (extractGroundHeapCore m f g).GhostValid := by
  dsimp only [extractGroundHeapCore, GroundHeap.GhostValid]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := (g .authNatMap).bound
    refine ⟨B, fun γ hγ => ⟨?_, fun k => ?_⟩⟩
    · simp [authOfGhost, hB γ hγ]
    · simp [fragOfGhost, hB γ hγ]
  · intro γ
    cases hγ : (g .authNatMap).car γ with
    | none => exact ⟨0, fun k _ => by simp [fragOfGhost, hγ]⟩
    | some v =>
      obtain ⟨BK, hBK⟩ := v.frag.bound
      exact ⟨BK, fun k hk => by simp [fragOfGhost, hγ, hBK k hk]⟩
  · intro γ mp k bs ha hf
    dsimp only [authOfGhost] at ha
    dsimp only [fragOfGhost] at hf
    cases hγ : (g .authNatMap).car γ with
    | none => rw [hγ] at ha; nomatch ha
    | some v =>
      rw [hγ] at ha hf; dsimp only at ha hf
      have hv : ✓{0} v := by
        have := hg .authNatMap γ
        rwa [hγ] at this
      cases hva : v.auth with
      | none => rw [hva] at ha; nomatch ha
      | some pa =>
        rcases pa with ⟨dqa, aga⟩
        rw [hva] at ha; dsimp only at ha
        have haga : aga = Iris.toAgree ⟨mp⟩ := agreeValOpt_eq_some_iff.mp ha
        cases hvf : v.frag.car k with
        | none => rw [hvf] at hf; nomatch hf
        | some pf =>
          rcases pf with ⟨dqf, agf⟩
          rw [hvf] at hf; dsimp only at hf
          have hagf : agf = Iris.toAgree ⟨bs⟩ := agreeValOpt_eq_some_iff.mp hf
          dsimp only [Iris.ORA.ValidN, Iris.View.ValidN] at hv
          rw [hva] at hv
          obtain ⟨_, ⟨mp'⟩, hdist, hrelv⟩ := hv
          have hmp_eq : mp' = mp := by
            have hd := hdist.symm.trans (Iris.OFE.Dist.of_eq haga)
            exact congrArg DiscreteVal.val (Iris.toAgree.inj hd)
          subst hmp_eq
          obtain ⟨_, bs', hagf', hmk⟩ := hrelv k (dqf, agf) hvf
          have hbs_eq : bs' = bs := by
            have := hagf'.symm.trans hagf
            exact congrArg DiscreteVal.val (Iris.Agree.toAgree_inj this)
          subst hbs_eq
          exact hmk

theorem extractGroundHeapCore_matches {State Regs : Type} (V : LinuxCpuView State Regs)
    {s : State} {f : MachineFragCore Regs LinuxUR} {g : GhostUR}
    (hrel : MachineRelPropCore V s f) (hg : ✓{0} g) :
    (extractGroundHeapCore (V.stateMem s) f g).Matches (V.stateMem s) :=
  ⟨physOfDataMem_matches_core V hrel, ghostOf_ghostValid_core hg⟩

theorem extractGroundHeapCore_groundWorld {Regs : Type} {m : Memory} {h : GroundHeap}
    (hm : h.Matches m) :
    extractGroundHeapCore m (groundPhysFragCore (Regs := Regs) h.phys) (groundGhostUR h hm.2) = h := by
  apply GroundHeap.ext
  · funext a
    dsimp only [extractGroundHeapCore, physOfDataMem, groundPhysFragCore]
    cases hpa : h.phys a with
    | none => rfl
    | some gc =>
      have hg := hm.1 a gc hpa
      cases gc with
      | rw b =>
        change (if (1 : Rat) = 1 then some (GroundCell.rw (m.read8 a)) else _) = some (GroundCell.rw b)
        simp [hg.1]
      | ro b =>
        change some (GroundCell.ro (m.read8 a)) = some (GroundCell.ro b)
        rw [hg.1]
      | protNone => rfl
      | lazy => rfl
  · funext γ
    dsimp only [extractGroundHeapCore, authOfGhost]
    by_cases he : h.auth γ = none ∧ ∀ k, h.frag γ k = none
    · rw [groundGhostUR_authNatMap_car_none he, he.1]
    · rw [groundGhostUR_authNatMap_car_some he]
      dsimp only [groundNatMapView]
      cases ha : h.auth γ with
      | none => rfl
      | some mp => exact agreeValOpt_toAgree mp
  · funext γ k
    dsimp only [extractGroundHeapCore, fragOfGhost]
    by_cases he : h.auth γ = none ∧ ∀ k, h.frag γ k = none
    · rw [groundGhostUR_authNatMap_car_none he, he.2 k]
    · rw [groundGhostUR_authNatMap_car_some he]
      dsimp only [groundNatMapView]
      cases hf : h.frag γ k with
      | none => rfl
      | some bs => exact agreeValOpt_toAgree bs

/-! ## Composition & Compatibility Lemmas -/

theorem machineRelPropCore_op_groundPhys {State Regs : Type} (V : LinuxCpuView State Regs)
    {s : State} {f : MachineFragCore Regs LinuxUR}
    {phys : BitVec 64 → Option GroundCell}
    (hrel : MachineRelPropCore V s f)
    (hm : GroundHeap.PhysMatches phys (V.stateMem s))
    (hdisj : ∀ a, physOfDataMem (V.stateMem s) f.dataMem a = none ∨ phys a = none ∨
      ∃ b, physOfDataMem (V.stateMem s) f.dataMem a = some (.ro b) ∧ phys a = some (.ro b)) :
    MachineRelPropCore V s (f • groundPhysFragCore phys) := by
  rcases hrel with ⟨hregs, htpidr, hdata, hcode, hanon, hbrk, hphys, hfds, hfdc,
    hstdin, hstdout, hstderr, hfs, hva, hsa, hsas, hexcl, hsm, hsp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ExclOptRel _ (f.regs • none); rwa [opt_op_none_id]
  · change DfracAgreeOptRel _ (f.tpidr • none); rwa [opt_op_none_id]
  · intro a c hc
    change (f.dataMem a • (phys a).map groundCellToDataCell) = some c at hc
    cases hfa : f.dataMem a with
    | none =>
      rw [hfa, opt_none_op_id] at hc
      exact (machineRelPropCore_groundPhysFragCore V hm).2.2.1 a c hc
    | some c1 =>
      cases hpa : phys a with
      | none =>
        rw [hfa, hpa, Option.map_none, opt_op_none_id] at hc
        injection hc with heq; subst heq
        exact hdata a c1 hfa
      | some gc =>
        have hcell1 := hdata a c1 hfa
        have hgc := hm a gc hpa
        rcases hdisj a with hfn | hpn | ⟨b, hfro, hpro⟩
        · dsimp only [physOfDataMem] at hfn
          rw [hfa] at hfn
          rcases c1 with (⟨⟨tag⟩⟩ | _) | ⟨dq1, ag1⟩ | _
          · cases tag <;> nomatch hfn
          · exact False.elim hcell1
          · cases dq1 with
            | own q => dsimp only at hfn; split at hfn <;> nomatch hfn
            | discard => nomatch hfn
            | ownDiscard _ => nomatch hfn
          · exact False.elim hcell1
        · rw [hpa] at hpn; nomatch hpn
        · rw [hpa] at hpro; injection hpro with heq; subst heq
          dsimp only [physOfDataMem] at hfro
          rw [hfa] at hfro
          rw [hfa, hpa, Option.map_some] at hc
          change some (c1 • groundCellToDataCell (.ro b)) = some c at hc
          injection hc with hceq; subst hceq
          rcases c1 with (⟨⟨tag⟩⟩ | _) | ⟨dq1, ag1⟩ | _
          · cases tag <;> nomatch hfro
          · exact False.elim hcell1
          · obtain ⟨hdq1, b1, rfl, hnlf, hr8, hperm1⟩ := hcell1
            obtain ⟨hr8', hperm', _⟩ := hgc
            have hb_eq : b1 = b := hr8.symm.trans hr8'
            subst hb_eq
            change DataCellRel (V.stateMem s) a (.inr (dq1 • .discard,
              Iris.toAgree (DiscreteVal.mk b1) • Iris.toAgree (DiscreteVal.mk b1)))
            rw [Iris.Agree.idemp]
            cases dq1 with
            | own q =>
              dsimp only at hfro
              by_cases hq1 : q.val = 1
              · simp only [hq1, ↓reduceIte] at hfro; nomatch hfro
              · have hqle : q.val ≤ 1 := hdq1
                have hqlt : q.val < 1 := by grind
                exact ⟨hqlt, b1, rfl, hnlf, hr8, hperm1⟩
            | discard =>
              exact ⟨trivial, b1, rfl, hnlf, hr8, hperm1⟩
            | ownDiscard q =>
              exact ⟨hdq1, b1, rfl, hnlf, hr8, hperm1⟩
          · exact False.elim hcell1
  · intro a ag hag
    change Iris.ORA.op (f.codeMem a) (none : Option CodeCellUR) = some ag at hag
    rw [opt_op_none_id] at hag; exact hcode a ag hag
  · intro a ag hag
    change Iris.ORA.op (f.anonMem a) (none : Option (Iris.Agree (DiscreteVal Bool))) = some ag at hag
    rw [opt_op_none_id] at hag; exact hanon a ag hag
  · change ExclOptRel _ (f.brk • none); rwa [opt_op_none_id]
  · change f.physBudget.val + 0 ≤ (V.stateOs s).physMemAvail; simpa using hphys
  · exact fdsRel_op_right_no_fs rfl rfl rfl rfl rfl rfl hfds
  · change f.fdCredit.val + 0 ≤ freeDynamicFds (V.stateOs s).fs; simpa using hfdc
  · change ExclOptRel (StdinViewRel (V.stateOs s) (f.stdout • none)) (f.stdin • none)
    rw [opt_op_none_id, opt_op_none_id]; exact hstdin
  · change ExclOptRel (StdoutViewRel (V.stateOs s) (f.stderr • none)) (f.stdout • none)
    rw [opt_op_none_id, opt_op_none_id]; exact hstdout
  · change ExclOptRel (StderrViewRel (V.stateOs s)) (f.stderr • none); rwa [opt_op_none_id]
  · change DfracAgreePredOptRel _ (f.fsEntries • none); rwa [opt_op_none_id]
  · change VaSlotsRelCore V.vaCfg (V.stateMem s) (f.vaSlots • {}); rwa [vaAccount_unit_right_id]
  · change ExclOptRel _ (f.sigActions • none); rwa [opt_op_none_id]
  · change ExclOptRel _ (f.sigAltStack • none); rwa [opt_op_none_id]
  · intro k hk
    change ExclBound.opOpt f.exclBound.bound none = some k at hk
    cases hf_b : f.exclBound.bound
    · rw [hf_b] at hk; nomatch hk
    · rw [hf_b] at hk; exact hexcl k (hf_b.trans hk)
  · change ExclOptRel _ (f.sigMask • none); rwa [opt_op_none_id]
  · refine ⟨by change ExclOptRel _ (f.sigPending • none); rw [opt_op_none_id]; exact hsp.1,
      (fun ag hag => by
        change Iris.ORA.op f.oomMode (none : Option (Iris.Agree (DiscreteVal Bool))) = some ag at hag
        rw [opt_op_none_id] at hag; exact hsp.2.1 ag hag),
      ⟨fun a ag hag => by
        change Iris.ORA.op (f.codeMem a) (none : Option CodeCellUR) = some ag at hag
        rw [opt_op_none_id] at hag; exact hsp.2.2.1.1 a ag hag,
       fun a r hr => by
        change Iris.ORA.op (f.rxStage a) (none : Option RxStageUR) = some r at hr
        rw [opt_op_none_id] at hr; exact hsp.2.2.1.2 a r hr⟩,
      fun p => by
        change MappedPageOptRel (V.stateMem s) p (f.mappedPages p • none)
        rw [opt_op_none_id]; exact hsp.2.2.2 p⟩

/-- Frozen read-only/read-execute pool fragment over `frozenDom` (identical to `memPoolFrag`
    whenever `frozenDom` contains only non-`lazyFree` `Perm.rx` / `Perm.ro` bytes). -/
@[expose] def frozenPoolFragCore {Regs : Type} (m : Memory) (frozenDom : BitVec 64 → Bool) :
    MachineFragCore Regs LinuxUR where
  dataMem := fun a =>
    if frozenDom a && (m.perm a == some Perm.ro || m.perm a == some Perm.rx) && !m.isLazyFree a then
      some (.inr (.discard, Iris.toAgree ⟨m.read8 a⟩))
    else
      none
  codeMem := fun a =>
    if frozenDom a && m.perm a == some Perm.rx && !m.isLazyFree a then
      some (Iris.toAgree ⟨m.read8 a⟩)
    else
      none
  os := {}

theorem frozenPoolFragCore_idemp {Regs : Type} (m : Memory) (frozenDom : BitVec 64 → Bool) :
    frozenPoolFragCore (Regs := Regs) m frozenDom • frozenPoolFragCore m frozenDom =
      frozenPoolFragCore m frozenDom := by
  refine MachineFragCore.extLinux rfl rfl ?_ ?_ (funext fun _ => rfl)
    rfl rfl (funext fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · funext a
    change (frozenPoolFragCore (Regs := Regs) m frozenDom).dataMem a •
      (frozenPoolFragCore (Regs := Regs) m frozenDom).dataMem a = _
    dsimp only [frozenPoolFragCore]
    split
    · change some (Iris.Csum.inr (Iris.DFrac.discard • Iris.DFrac.discard,
        Iris.toAgree (DiscreteVal.mk (m.read8 a)) • Iris.toAgree (DiscreteVal.mk (m.read8 a)))) = _
      rw [Iris.DFrac.op_discard, Iris.Agree.idemp]
    · rfl
  · funext a
    change (frozenPoolFragCore (Regs := Regs) m frozenDom).codeMem a •
      (frozenPoolFragCore (Regs := Regs) m frozenDom).codeMem a = _
    dsimp only [frozenPoolFragCore]
    split
    · change some (Iris.toAgree (DiscreteVal.mk (m.read8 a)) • Iris.toAgree (DiscreteVal.mk (m.read8 a))) = _
      rw [Iris.Agree.idemp]
    · rfl

theorem machineRelPropCore_op_frozenPool {State Regs : Type} (V : LinuxCpuView State Regs)
    {s : State} {f : MachineFragCore Regs LinuxUR} {frozenDom : BitVec 64 → Bool}
    (hrel : MachineRelPropCore V s f)
    (hfrozen : ∀ a, frozenDom a = true →
      ((V.stateMem s).perm a = some Perm.rx ∨ (V.stateMem s).perm a = some Perm.ro) ∧
      (V.stateMem s).isLazyFree a = false)
    (hicache : ∀ a, frozenDom a = true → (V.stateMem s).perm a = some Perm.rx →
      5 ≤ V.stateIcacheRank s a := by intro _ _ _; exact Nat.le_refl 5) :
    MachineRelPropCore V s (frozenPoolFragCore (V.stateMem s) frozenDom • f) := by
  rcases hrel with ⟨hregs, htpidr, hdata, hcode, hanon, hbrk, hphys, hfds, hfdc,
    hstdin, hstdout, hstderr, hfs, hva, hsa, hsas, hexcl, hsm, hsp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ExclOptRel _ (none • f.regs); rwa [opt_none_op_id]
  · change DfracAgreeOptRel _ (none • f.tpidr); rwa [opt_none_op_id]
  · intro a c hc
    change ((frozenPoolFragCore (Regs := Regs) (V.stateMem s) frozenDom).dataMem a • f.dataMem a) = some c at hc
    by_cases hdom : frozenDom a = true
    · obtain ⟨hperm_rxro, hnlf⟩ := hfrozen a hdom
      have hmp : (frozenPoolFragCore (Regs := Regs) (V.stateMem s) frozenDom).dataMem a =
          some (.inr (.discard, Iris.toAgree ⟨(V.stateMem s).read8 a⟩)) := by
        dsimp only [frozenPoolFragCore]
        have hro_t : ((V.stateMem s).perm a == some Perm.ro || (V.stateMem s).perm a == some Perm.rx) = true := by
          rcases hperm_rxro with h | h <;> rw [h] <;> decide
        simp [hdom, hro_t, hnlf]
      rw [hmp] at hc
      cases hfa : f.dataMem a with
      | none =>
        rw [hfa, opt_op_none_id] at hc
        injection hc with heq; subst heq
        refine ⟨trivial, (V.stateMem s).read8 a, rfl, hnlf, rfl, ?_⟩
        rcases hperm_rxro with h | h <;> rw [h] <;> decide
      | some c2 =>
        have hcell2 := hdata a c2 hfa
        rcases c2 with (⟨⟨tag⟩⟩ | _) | ⟨dq2, ag2⟩ | _
        · cases tag <;> rcases hperm_rxro with h | h <;>
            (dsimp only [DataCellRel] at hcell2; rw [h] at hcell2;
             first | cases hcell2.1 | cases hcell2)
        · exact False.elim hcell2
        · obtain ⟨_, b2, rfl, _, hr8, hperm2⟩ := hcell2
          cases dq2 with
          | discard =>
            rw [hfa] at hc
            change some (Iris.Csum.inr (Iris.ORA.op Iris.DFrac.discard Iris.DFrac.discard,
              Iris.ORA.op (Iris.toAgree (DiscreteVal.mk ((V.stateMem s).read8 a)))
                (Iris.toAgree (DiscreteVal.mk b2)))) = some c at hc
            rw [hr8, Iris.Agree.idemp] at hc
            injection hc with heq; subst heq
            exact ⟨trivial, b2, rfl, hnlf, hr8, hperm2⟩
          | own _ | ownDiscard _ =>
            rcases hperm_rxro with h | h <;> (rw [h] at hperm2; nomatch hperm2)
        · exact False.elim hcell2
    · have hdom_f : frozenDom a = false := Bool.eq_false_iff.mpr hdom
      have hmp : (frozenPoolFragCore (Regs := Regs) (V.stateMem s) frozenDom).dataMem a = none := by
        simp [frozenPoolFragCore, hdom_f]
      rw [hmp, opt_none_op_id] at hc
      exact hdata a c hc
  · intro a ag hag
    change ((frozenPoolFragCore (Regs := Regs) (V.stateMem s) frozenDom).codeMem a • f.codeMem a) = some ag at hag
    by_cases hrx : (frozenDom a && ((V.stateMem s).perm a == some Perm.rx) && !(V.stateMem s).isLazyFree a) = true
    · have hmp : (frozenPoolFragCore (Regs := Regs) (V.stateMem s) frozenDom).codeMem a =
          some (Iris.toAgree ⟨(V.stateMem s).read8 a⟩) := by
        dsimp only [frozenPoolFragCore]; rw [hrx]; rfl
      have hperm_rx : (V.stateMem s).perm a = some Perm.rx := by
        have h1 : ((V.stateMem s).perm a == some Perm.rx) = true := by
          simp only [Bool.and_eq_true] at hrx; exact hrx.1.2
        exact eq_of_beq h1
      have hnlf : (V.stateMem s).isLazyFree a = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrx; exact hrx.2
      rw [hmp] at hag
      cases hfa : f.codeMem a with
      | none =>
        rw [hfa, opt_op_none_id] at hag
        injection hag with heq; subst heq
        exact ⟨(V.stateMem s).read8 a, rfl, hperm_rx, hnlf, rfl⟩
      | some ag2 =>
        obtain ⟨b2, rfl, _, _, hr8⟩ := hcode a ag2 hfa
        rw [hfa] at hag
        change some (Iris.ORA.op (Iris.toAgree (DiscreteVal.mk ((V.stateMem s).read8 a)))
          (Iris.toAgree (DiscreteVal.mk b2))) = some ag at hag
        rw [hr8, Iris.Agree.idemp] at hag
        injection hag with heq; subst heq
        exact ⟨b2, rfl, hperm_rx, hnlf, hr8⟩
    · have hrx_f : (frozenDom a && ((V.stateMem s).perm a == some Perm.rx) && !(V.stateMem s).isLazyFree a) = false :=
        Bool.eq_false_iff.mpr hrx
      have hmp : (frozenPoolFragCore (Regs := Regs) (V.stateMem s) frozenDom).codeMem a = none := by
        dsimp only [frozenPoolFragCore]; rw [hrx_f]; rfl
      rw [hmp, opt_none_op_id] at hag
      exact hcode a ag hag
  · intro a ag hag
    change Iris.ORA.op (none : Option (Iris.Agree (DiscreteVal Bool))) (f.anonMem a) = some ag at hag
    rw [opt_none_op_id] at hag; exact hanon a ag hag
  · change ExclOptRel _ (none • f.brk); rwa [opt_none_op_id]
  · change 0 + f.physBudget.val ≤ (V.stateOs s).physMemAvail; simpa using hphys
  · exact fdsRel_op_left_no_fs rfl rfl rfl rfl rfl rfl hfds
  · change 0 + f.fdCredit.val ≤ freeDynamicFds (V.stateOs s).fs; simpa using hfdc
  · change ExclOptRel _ (none • f.stdin); rwa [opt_none_op_id]
  · change ExclOptRel _ (none • f.stdout); rwa [opt_none_op_id]
  · change ExclOptRel _ (none • f.stderr); rwa [opt_none_op_id]
  · change DfracAgreePredOptRel _ (none • f.fsEntries); rwa [opt_none_op_id]
  · change VaSlotsRelCore V.vaCfg (V.stateMem s) ({} • f.vaSlots); rwa [vaAccount_unit_left_id]
  · change ExclOptRel _ (none • f.sigActions); rwa [opt_none_op_id]
  · change ExclOptRel _ (none • f.sigAltStack); rwa [opt_none_op_id]
  · intro k hk
    change ExclBound.opOpt none f.exclBound.bound = some k at hk
    exact hexcl k hk
  · change ExclOptRel _ (none • f.sigMask); rwa [opt_none_op_id]
  · refine ⟨by change ExclOptRel _ (none • f.sigPending); rw [opt_none_op_id]; exact hsp.1,
      (fun ag hag => by
        change Iris.ORA.op (none : Option (Iris.Agree (DiscreteVal Bool))) f.oomMode = some ag at hag
        rw [opt_none_op_id] at hag; exact hsp.2.1 ag hag),
      ⟨fun a ag hag => by
        change Iris.ORA.op ((frozenPoolFragCore (Regs := Regs) (V.stateMem s) frozenDom).codeMem a)
          (f.codeMem a) = some ag at hag
        by_cases hdom : frozenDom a = true
        · by_cases hrx : (V.stateMem s).perm a = some Perm.rx
          · exact hicache a hdom hrx
          · have hmp : (frozenPoolFragCore (Regs := Regs) (V.stateMem s) frozenDom).codeMem a = none := by
              dsimp only [frozenPoolFragCore]
              have hne : ((V.stateMem s).perm a == some Perm.rx) = false :=
                Bool.eq_false_iff.mpr fun h => hrx (beq_iff_eq.mp h)
              simp [hne]
            rw [hmp, opt_none_op_id] at hag
            exact hsp.2.2.1.1 a ag hag
        · have hmp : (frozenPoolFragCore (Regs := Regs) (V.stateMem s) frozenDom).codeMem a = none := by
            dsimp only [frozenPoolFragCore]; simp [hdom]
          rw [hmp, opt_none_op_id] at hag
          exact hsp.2.2.1.1 a ag hag,
       fun a r hr => by
        change Iris.ORA.op (none : Option RxStageUR) (f.rxStage a) = some r at hr
        rw [opt_none_op_id] at hr; exact hsp.2.2.1.2 a r hr⟩,
      fun p => by
        change MappedPageOptRel (V.stateMem s) p (none • f.mappedPages p)
        rw [opt_none_op_id]; exact hsp.2.2.2 p⟩

theorem machineRelPropCore_op_regs {State Regs : Type} (V : LinuxCpuView State Regs)
    {s : State} {f : MachineFragCore Regs LinuxUR}
    (hregs_none : f.regs = none) (hrel : MachineRelPropCore V s f) :
    MachineRelPropCore V s (fragRegsCore (V.stateRegs s) • f) := by
  rcases hrel with ⟨_, htpidr, hdata, hcode, hanon, hbrk, hphys, hfds, hfdc,
    hstdin, hstdout, hstderr, hfs, hva, hsa, hsas, hexcl, hsm, hsp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ExclOptRel _ (Iris.ORA.op (some (Iris.Excl.excl ⟨V.stateRegs s⟩)) f.regs)
    rw [hregs_none, opt_op_none_id]; rfl
  · change DfracAgreeOptRel _ (none • f.tpidr); rwa [opt_none_op_id]
  · intro a c hc; change Iris.ORA.op (none : Option DataCellUR) (f.dataMem a) = some c at hc
    rw [opt_none_op_id] at hc; exact hdata a c hc
  · intro a ag hag; change Iris.ORA.op (none : Option CodeCellUR) (f.codeMem a) = some ag at hag
    rw [opt_none_op_id] at hag; exact hcode a ag hag
  · intro a ag hag; change Iris.ORA.op (none : Option (Iris.Agree (DiscreteVal Bool))) (f.anonMem a) = some ag at hag
    rw [opt_none_op_id] at hag; exact hanon a ag hag
  · change ExclOptRel _ (none • f.brk); rwa [opt_none_op_id]
  · change 0 + f.physBudget.val ≤ (V.stateOs s).physMemAvail; simpa using hphys
  · exact fdsRel_op_left_no_fs rfl rfl rfl rfl rfl rfl hfds
  · change 0 + f.fdCredit.val ≤ freeDynamicFds (V.stateOs s).fs; simpa using hfdc
  · change ExclOptRel _ (none • f.stdin); rwa [opt_none_op_id]
  · change ExclOptRel _ (none • f.stdout); rwa [opt_none_op_id]
  · change ExclOptRel _ (none • f.stderr); rwa [opt_none_op_id]
  · change DfracAgreePredOptRel _ (none • f.fsEntries); rwa [opt_none_op_id]
  · change VaSlotsRelCore V.vaCfg (V.stateMem s) ({} • f.vaSlots); rwa [vaAccount_unit_left_id]
  · change ExclOptRel _ (none • f.sigActions); rwa [opt_none_op_id]
  · change ExclOptRel _ (none • f.sigAltStack); rwa [opt_none_op_id]
  · intro k hk
    change ExclBound.opOpt none f.exclBound.bound = some k at hk
    exact hexcl k hk
  · change ExclOptRel _ (none • f.sigMask); rwa [opt_none_op_id]
  · refine ⟨by change ExclOptRel _ (none • f.sigPending); rw [opt_none_op_id]; exact hsp.1,
      (fun ag hag => by
        change Iris.ORA.op (none : Option (Iris.Agree (DiscreteVal Bool))) f.oomMode = some ag at hag
        rw [opt_none_op_id] at hag; exact hsp.2.1 ag hag),
      ⟨fun a ag hag => by
        change Iris.ORA.op (none : Option CodeCellUR) (f.codeMem a) = some ag at hag
        rw [opt_none_op_id] at hag; exact hsp.2.2.1.1 a ag hag,
       fun a r hr => by
        change Iris.ORA.op (none : Option RxStageUR) (f.rxStage a) = some r at hr
        rw [opt_none_op_id] at hr; exact hsp.2.2.1.2 a r hr⟩,
      fun p => by
        change MappedPageOptRel (V.stateMem s) p (none • f.mappedPages p)
        rw [opt_none_op_id]; exact hsp.2.2.2 p⟩

theorem ghostUR_validN_op_groundGhost {g : GhostUR} {h : GroundHeap}
    (hg : ✓{0} g) (hv : h.GhostValid)
    (hdisj_a : ∀ γ, authOfGhost g γ = none ∨ h.auth γ = none)
    (hdisj_f : ∀ γ k, fragOfGhost g γ k = none ∨ h.frag γ k = none)
    (hdisj_af : ∀ γ mp k bs,
      ((authOfGhost g γ = some mp ∧ h.frag γ k = some bs) ∨
       (h.auth γ = some mp ∧ fragOfGhost g γ k = some bs)) → mp k = some bs) :
    ✓{0} (g • groundGhostUR h hv) := by
  intro s
  cases s with
  | exclNat | exclBytes | agreeBytes | dfracNat | dfracBytes =>
    change ✓{0} (Iris.ORA.op (g _) Iris.UORA.unit)
    rw [ucmra_unit_right_id]
    exact hg _
  | authNatMap =>
    intro γ
    change ✓{0} (((g • groundGhostUR h hv) .authNatMap).car γ)
    rw [ghostUR_op_car]
    cases hgγ : (g .authNatMap).car γ with
    | none =>
      rw [opt_none_op_id]
      by_cases he : h.auth γ = none ∧ ∀ k, h.frag γ k = none
      · rw [groundGhostUR_authNatMap_car_none he]; trivial
      · rw [groundGhostUR_authNatMap_car_some he]; exact groundNatMapView_validN h hv γ
    | some v1 =>
      have hv1 : ✓{0} v1 := by
        have := hg .authNatMap γ; rwa [hgγ] at this
      by_cases he : h.auth γ = none ∧ ∀ k, h.frag γ k = none
      · rw [groundGhostUR_authNatMap_car_none he, opt_op_none_id]; exact hv1
      · rw [groundGhostUR_authNatMap_car_some he]
        change ✓{0} (v1 • groundNatMapView h hv γ)
        dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op]
        have hfrag_disj : ∀ k, v1.frag.car k = none ∨ h.frag γ k = none := by
          intro k
          cases hfk : v1.frag.car k with
          | none => exact .inl rfl
          | some pf =>
            rcases pf with ⟨dqf, agf⟩
            have hvf : ✓{0} agf := by
              cases hva : v1.auth with
              | none =>
                dsimp only [Iris.ORA.ValidN, Iris.View.ValidN] at hv1; rw [hva] at hv1
                obtain ⟨_, hrelv⟩ := hv1
                obtain ⟨_, bs', rfl, _⟩ := hrelv k (dqf, agf) hfk
                exact Iris.Agree.toAgree_validN
              | some pa =>
                dsimp only [Iris.ORA.ValidN, Iris.View.ValidN] at hv1; rw [hva] at hv1
                obtain ⟨_, _, _, hrelv⟩ := hv1
                obtain ⟨_, bs', rfl, _⟩ := hrelv k (dqf, agf) hfk
                exact Iris.Agree.toAgree_validN
            obtain ⟨bs1, hbs1, _⟩ := agreeValOpt_of_validN hvf
            have hfg : fragOfGhost g γ k = some bs1 := by
              simp [fragOfGhost, hgγ, hfk, hbs1]
            rcases hdisj_f γ k with h1n | h2n
            · rw [hfg] at h1n; nomatch h1n
            · exact .inr h2n
        cases hv1a : v1.auth with
        | some pa1 =>
          rcases pa1 with ⟨dq1, ag1⟩
          dsimp only [Iris.ORA.ValidN, Iris.View.ValidN] at hv1; rw [hv1a] at hv1
          obtain ⟨hdq1, ⟨mp1⟩, hdist1, hrelv1⟩ := hv1
          have hag1 : ag1 = Iris.toAgree ⟨mp1⟩ := Iris.OFE.Discrete.discrete_0 hdist1
          have hauth1 : authOfGhost g γ = some mp1 := by
            simp [authOfGhost, hgγ, hv1a, hag1, agreeValOpt_toAgree]
          have hha_none : h.auth γ = none := by
            rcases hdisj_a γ with h1n | h2n
            · rw [hauth1] at h1n; nomatch h1n
            · exact h2n
          have hv2a : (groundNatMapView h hv γ).auth = none := by
            simp [groundNatMapView, hha_none]
          rw [hv2a]
          dsimp only [Iris.optionOp]
          refine ⟨hdq1, ⟨mp1⟩, hdist1, fun k x hx => ?_⟩
          change (v1.frag.car k • (groundNatMapView h hv γ).frag.car k) = some x at hx
          rcases hfrag_disj k with h1n | h2n
          · rw [h1n, opt_none_op_id] at hx
            dsimp only [groundNatMapView] at hx
            cases hfk : h.frag γ k with
            | none => rw [hfk] at hx; nomatch hx
            | some bs =>
              rw [hfk] at hx; injection hx with heq; subst heq
              exact ⟨Iris.DFrac.valid_own_one, bs, rfl,
                hdisj_af γ mp1 k bs (.inl ⟨hauth1, hfk⟩)⟩
          · have hv2f : (groundNatMapView h hv γ).frag.car k = none := by
              simp [groundNatMapView, h2n]
            rw [hv2f, opt_op_none_id] at hx
            exact hrelv1 k x hx
        | none =>
          dsimp only [Iris.optionOp]
          dsimp only [Iris.ORA.ValidN, Iris.View.ValidN] at hv1; rw [hv1a] at hv1
          obtain ⟨⟨mp1⟩, hrelv1⟩ := hv1
          cases hha : h.auth γ with
          | some mp2 =>
            have hv2a : (groundNatMapView h hv γ).auth = some (.own 1, Iris.toAgree ⟨mp2⟩) := by
              simp [groundNatMapView, hha]
            rw [hv2a]
            refine ⟨Iris.DFrac.valid_own_one.validN (n := 0), ⟨mp2⟩, .rfl, fun k x hx => ?_⟩
            change (v1.frag.car k • (groundNatMapView h hv γ).frag.car k) = some x at hx
            rcases hfrag_disj k with h1n | h2n
            · rw [h1n, opt_none_op_id] at hx
              dsimp only [groundNatMapView] at hx
              cases hfk : h.frag γ k with
              | none => rw [hfk] at hx; nomatch hx
              | some bs =>
                rw [hfk] at hx; injection hx with heq; subst heq
                exact ⟨Iris.DFrac.valid_own_one, bs, rfl, hv.2.2 γ mp2 k bs hha hfk⟩
            · have hv2f : (groundNatMapView h hv γ).frag.car k = none := by
                simp [groundNatMapView, h2n]
              rw [hv2f, opt_op_none_id] at hx
              obtain ⟨hdqf, bs1, hagf, _⟩ := hrelv1 k x hx
              have hfg : fragOfGhost g γ k = some bs1 := by
                rcases x with ⟨dqx, agx⟩
                dsimp only at hagf
                simp [fragOfGhost, hgγ, hx, hagf, agreeValOpt_toAgree]
              exact ⟨hdqf, bs1, hagf, hdisj_af γ mp2 k bs1 (.inr ⟨hha, hfg⟩)⟩
          | none =>
            have hv2a : (groundNatMapView h hv γ).auth = none := by
              simp [groundNatMapView, hha]
            rw [hv2a]
            let mp_comb : Nat → Option (List (BitVec 8)) := fun k =>
              match v1.frag.car k with
              | some _ => mp1 k
              | none => h.frag γ k
            refine ⟨⟨mp_comb⟩, fun k x hx => ?_⟩
            change (v1.frag.car k • (groundNatMapView h hv γ).frag.car k) = some x at hx
            rcases hfrag_disj k with h1n | h2n
            · rw [h1n, opt_none_op_id] at hx
              dsimp only [groundNatMapView] at hx
              cases hfk : h.frag γ k with
              | none => rw [hfk] at hx; nomatch hx
              | some bs =>
                rw [hfk] at hx; injection hx with heq; subst heq
                exact ⟨Iris.DFrac.valid_own_one, bs, rfl, by simp [mp_comb, h1n, hfk]⟩
            · have hv2f : (groundNatMapView h hv γ).frag.car k = none := by
                simp [groundNatMapView, h2n]
              rw [hv2f, opt_op_none_id] at hx
              obtain ⟨hdqf, bs1, hagf, hmk1⟩ := hrelv1 k x hx
              exact ⟨hdqf, bs1, hagf, by simp only [mp_comb, hx]; exact hmk1⟩

/-! ## Disjointness & Sub-Heap Extraction from Products -/

theorem extractGroundHeapCore_disjoint_groundWorld {State Regs : Type}
    (V : LinuxCpuView State Regs) {s : State} {f : MachineFragCore Regs LinuxUR} {g : GhostUR}
    {hf : GroundHeap} {hfv : hf.GhostValid}
    (hrel : MachineRelPropCore V s (f • groundPhysFragCore hf.phys))
    (hg : ✓{0} (g • groundGhostUR hf hfv)) :
    (extractGroundHeapCore (V.stateMem s) f g).Disjoint hf := by
  refine ⟨fun a => ?_, fun γ => ?_, fun γ k => ?_, fun γ mp k bs hpair => ?_⟩
  · cases hfa : f.dataMem a with
    | none => exact .inl (by simp [extractGroundHeapCore, physOfDataMem, hfa])
    | some c1 =>
      cases hpa : hf.phys a with
      | none => exact .inr (.inl rfl)
      | some gc =>
        have hcomb : (f • groundPhysFragCore hf.phys).dataMem a =
            some (c1 • groundCellToDataCell gc) := by
          change (f.dataMem a • (hf.phys a).map groundCellToDataCell) = _
          rw [hfa, hpa]; rfl
        have hcell := hrel.2.2.1 a _ hcomb
        rcases c1 with (⟨⟨_⟩⟩ | _) | ⟨dq1, ag1⟩ | _
        · cases gc <;> exact False.elim hcell
        · cases gc <;> exact False.elim hcell
        · cases gc with
          | rw b =>
            obtain ⟨hdq, _⟩ := hcell
            exact False.elim (dfrac_not_valid_op_own_one dq1 hdq)
          | protNone | lazy => exact False.elim hcell
          | ro b =>
            obtain ⟨hdq, b', hag, _, hr8, _⟩ := hcell
            have hb : b' = b :=
              congrArg DiscreteVal.val (Iris.Agree.toAgree_inj
                (agree_eq_of_op_eq_toAgree (Iris.ORA.comm.trans hag)).symm)
            subst hb
            cases dq1 with
            | own q =>
              have hqlt : q.val < 1 := Iris.ORA.Valid.validN (n := 0) hdq
              have hne : q.val ≠ 1 := by grind
              exact .inr (.inr ⟨b', by simp [extractGroundHeapCore, physOfDataMem, hfa, hne, hr8], rfl⟩)
            | discard =>
              exact .inr (.inr ⟨b', by simp [extractGroundHeapCore, physOfDataMem, hfa, hr8], rfl⟩)
            | ownDiscard _ =>
              exact .inr (.inr ⟨b', by simp [extractGroundHeapCore, physOfDataMem, hfa, hr8], rfl⟩)
        · cases gc <;> exact False.elim hcell
  · cases ha : authOfGhost g γ with
    | none => exact .inl ha
    | some mp1 =>
      cases hfa : hf.auth γ with
      | none => exact .inr rfl
      | some mp2 =>
        exfalso
        dsimp only [authOfGhost] at ha
        cases hgγ : (g .authNatMap).car γ with
        | none => rw [hgγ] at ha; nomatch ha
        | some v1 =>
          rw [hgγ] at ha; dsimp only at ha
          cases hv1a : v1.auth with
          | none => rw [hv1a] at ha; nomatch ha
          | some pa1 =>
            rcases pa1 with ⟨dq1, ag1⟩
            have hne : ¬ (hf.auth γ = none ∧ ∀ k, hf.frag γ k = none) := fun h => by
              rw [hfa] at h; nomatch h.1
            have hvalid := hg .authNatMap γ
            rw [ghostUR_op_car, hgγ, groundGhostUR_authNatMap_car_some hne] at hvalid
            change ✓{0} (v1 • groundNatMapView hf hfv γ) at hvalid
            dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op] at hvalid
            have hv2a : (groundNatMapView hf hfv γ).auth = some (.own 1, Iris.toAgree ⟨mp2⟩) := by
              simp [groundNatMapView, hfa]
            rw [hv1a, hv2a] at hvalid
            exact dfrac_not_validN_op_own_one dq1 hvalid.1
  · cases hfg : fragOfGhost g γ k with
    | none => exact .inl hfg
    | some bs1 =>
      cases hff : hf.frag γ k with
      | none => exact .inr rfl
      | some bs2 =>
        exfalso
        dsimp only [fragOfGhost] at hfg
        cases hgγ : (g .authNatMap).car γ with
        | none => rw [hgγ] at hfg; nomatch hfg
        | some v1 =>
          rw [hgγ] at hfg; dsimp only at hfg
          cases hv1f : v1.frag.car k with
          | none => rw [hv1f] at hfg; nomatch hfg
          | some pf1 =>
            rcases pf1 with ⟨dq1, ag1⟩
            have hne : ¬ (hf.auth γ = none ∧ ∀ k, hf.frag γ k = none) := fun h => by
              have := h.2 k; rw [hff] at this; nomatch this
            have hvalid := hg .authNatMap γ
            rw [ghostUR_op_car, hgγ, groundGhostUR_authNatMap_car_some hne] at hvalid
            change ✓{0} (v1 • groundNatMapView hf hfv γ) at hvalid
            have hv_frag : ✓{0} ((v1 • groundNatMapView hf hfv γ).frag) := by
              dsimp only [Iris.ORA.ValidN, Iris.View.ValidN] at hvalid
              cases hva : (v1 • groundNatMapView hf hfv γ).auth with
              | none =>
                rw [hva] at hvalid; obtain ⟨a, hrelv⟩ := hvalid
                exact Iris.IsViewRel.rel_validN 0 a _ hrelv
              | some _ =>
                rw [hva] at hvalid; obtain ⟨_, a, _, hrelv⟩ := hvalid
                exact Iris.IsViewRel.rel_validN 0 a _ hrelv
            have hvk := hv_frag k
            change ✓{0} (v1.frag.car k • (groundNatMapView hf hfv γ).frag.car k) at hvk
            have hv2f : (groundNatMapView hf hfv γ).frag.car k =
                some (.own 1, Iris.toAgree ⟨bs2⟩) := by
              simp [groundNatMapView, hff]
            rw [hv1f, hv2f] at hvk
            exact dfrac_not_validN_op_own_one dq1 hvk.1
  · rcases hpair with ⟨ha1, hff⟩ | ⟨haf, hfg⟩
    · dsimp only [extractGroundHeapCore, authOfGhost] at ha1
      cases hgγ : (g .authNatMap).car γ with
      | none => rw [hgγ] at ha1; nomatch ha1
      | some v1 =>
        rw [hgγ] at ha1; dsimp only at ha1
        cases hv1a : v1.auth with
        | none => rw [hv1a] at ha1; nomatch ha1
        | some pa1 =>
          rcases pa1 with ⟨dq1, ag1⟩
          rw [hv1a] at ha1; dsimp only at ha1
          have hag1 : ag1 = Iris.toAgree ⟨mp⟩ := agreeValOpt_eq_some_iff.mp ha1
          have hne : ¬ (hf.auth γ = none ∧ ∀ k, hf.frag γ k = none) := fun h => by
            have := h.2 k; rw [hff] at this; nomatch this
          have hvalid := hg .authNatMap γ
          rw [ghostUR_op_car, hgγ, groundGhostUR_authNatMap_car_some hne] at hvalid
          change ✓{0} (v1 • groundNatMapView hf hfv γ) at hvalid
          dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op] at hvalid
          have hfa_none : hf.auth γ = none := by
            cases hfa : hf.auth γ with
            | none => rfl
            | some mp2 =>
              have hv2a : (groundNatMapView hf hfv γ).auth = some (.own 1, Iris.toAgree ⟨mp2⟩) := by
                simp [groundNatMapView, hfa]
              rw [hv1a, hv2a] at hvalid
              exact False.elim (dfrac_not_validN_op_own_one dq1 hvalid.1)
          have hv2a : (groundNatMapView hf hfv γ).auth = none := by
            simp [groundNatMapView, hfa_none]
          rw [hv1a, hv2a] at hvalid
          dsimp only [Iris.optionOp] at hvalid
          obtain ⟨_, ⟨mp'⟩, hdist, hrelv⟩ := hvalid
          have hmp_eq : mp' = mp :=
            congrArg DiscreteVal.val (Iris.toAgree.inj (hdist.symm.trans (Iris.OFE.Dist.of_eq hag1)))
          subst hmp_eq
          have hv1f_none : v1.frag.car k = none := by
            cases hvf : v1.frag.car k with
            | none => rfl
            | some pf1 =>
              rcases pf1 with ⟨dqf1, agf1⟩
              have hv_frag := (Iris.IsViewRel.rel_validN 0 (⟨mp'⟩ : NatMapAuthCarrier) _ hrelv) k
              change ✓{0} (v1.frag.car k • (groundNatMapView hf hfv γ).frag.car k) at hv_frag
              have hv2f : (groundNatMapView hf hfv γ).frag.car k =
                  some (.own 1, Iris.toAgree ⟨bs⟩) := by
                simp [groundNatMapView, hff]
              rw [hvf, hv2f] at hv_frag
              exact False.elim (dfrac_not_validN_op_own_one dqf1 hv_frag.1)
          have hfk_comb : (v1.frag • (groundNatMapView hf hfv γ).frag).car k =
              some (.own 1, Iris.toAgree ⟨bs⟩) := by
            change v1.frag.car k • (groundNatMapView hf hfv γ).frag.car k = _
            rw [hv1f_none, opt_none_op_id]; simp [groundNatMapView, hff]
          obtain ⟨_, bs', hag', hmk⟩ := hrelv k _ hfk_comb
          have hbs_eq : bs' = bs :=
            congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag'.symm)
          subst hbs_eq
          exact hmk
    · dsimp only [extractGroundHeapCore, fragOfGhost] at hfg
      cases hgγ : (g .authNatMap).car γ with
      | none => rw [hgγ] at hfg; nomatch hfg
      | some v1 =>
        rw [hgγ] at hfg; dsimp only at hfg
        cases hv1f : v1.frag.car k with
        | none => rw [hv1f] at hfg; nomatch hfg
        | some pf1 =>
          rcases pf1 with ⟨dqf1, agf1⟩
          rw [hv1f] at hfg; dsimp only at hfg
          have hagf1 : agf1 = Iris.toAgree ⟨bs⟩ := agreeValOpt_eq_some_iff.mp hfg
          have hne : ¬ (hf.auth γ = none ∧ ∀ k, hf.frag γ k = none) := fun h => by
            rw [haf] at h; nomatch h.1
          have hvalid := hg .authNatMap γ
          rw [ghostUR_op_car, hgγ, groundGhostUR_authNatMap_car_some hne] at hvalid
          change ✓{0} (v1 • groundNatMapView hf hfv γ) at hvalid
          dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op] at hvalid
          have hv2a : (groundNatMapView hf hfv γ).auth = some (.own 1, Iris.toAgree ⟨mp⟩) := by
            simp [groundNatMapView, haf]
          have hv1a_none : v1.auth = none := by
            cases hva : v1.auth with
            | none => rfl
            | some pa1 =>
              rcases pa1 with ⟨dq1, ag1⟩
              rw [hva, hv2a] at hvalid
              exact False.elim (dfrac_not_validN_op_own_one dq1 hvalid.1)
          rw [hv1a_none, hv2a] at hvalid
          dsimp only [Iris.optionOp] at hvalid
          obtain ⟨_, ⟨mp'⟩, hdist, hrelv⟩ := hvalid
          have hmp_eq : mp' = mp :=
            congrArg DiscreteVal.val (Iris.toAgree.inj hdist.symm)
          subst hmp_eq
          have hff_none : hf.frag γ k = none := by
            cases hff : hf.frag γ k with
            | none => rfl
            | some bs2 =>
              have hv_frag := (Iris.IsViewRel.rel_validN 0 (⟨mp'⟩ : NatMapAuthCarrier) _ hrelv) k
              change ✓{0} (v1.frag.car k • (groundNatMapView hf hfv γ).frag.car k) at hv_frag
              have hv2f : (groundNatMapView hf hfv γ).frag.car k =
                  some (.own 1, Iris.toAgree ⟨bs2⟩) := by
                simp [groundNatMapView, hff]
              rw [hv1f, hv2f] at hv_frag
              exact False.elim (dfrac_not_validN_op_own_one dqf1 hv_frag.1)
          have hfk_comb : (v1.frag • (groundNatMapView hf hfv γ).frag).car k =
              some (dqf1, agf1) := by
            change v1.frag.car k • (groundNatMapView hf hfv γ).frag.car k = _
            have hv2f : (groundNatMapView hf hfv γ).frag.car k = none := by
              simp [groundNatMapView, hff_none]
            rw [hv1f, hv2f, opt_op_none_id]
          obtain ⟨_, bs', hag', hmk⟩ := hrelv k _ hfk_comb
          have hbs_eq : bs' = bs :=
            congrArg DiscreteVal.val (Iris.Agree.toAgree_inj (hag'.symm.trans hagf1))
          subst hbs_eq
          exact hmk

theorem extractGroundHeapCore_sub_op_groundWorld {State Regs : Type}
    (V : LinuxCpuView State Regs) {s : State} {f : MachineFragCore Regs LinuxUR} {g : GhostUR}
    {h1 : GroundHeap} {hv1 : h1.GhostValid}
    (hrel : MachineRelPropCore V s (groundPhysFragCore h1.phys • f))
    (hg : ✓{0} (groundGhostUR h1 hv1 • g)) :
    (h1.union (extractGroundHeapCore (V.stateMem s) f g)).Sub
      (extractGroundHeapCore (V.stateMem s) (groundPhysFragCore h1.phys • f)
        (groundGhostUR h1 hv1 • g)) := by
  refine ⟨fun a c hc => ?_, fun γ mp ha => ?_, fun γ k bs hf => ?_⟩
  · dsimp only [GroundHeap.union] at hc
    dsimp only [extractGroundHeapCore, physOfDataMem]
    have hdm : (groundPhysFragCore (Regs := Regs) h1.phys • f).dataMem a =
        (h1.phys a).map groundCellToDataCell • f.dataMem a := rfl
    rw [hdm]
    cases h1a : h1.phys a with
    | none =>
      rw [h1a] at hc; dsimp only at hc
      rw [Option.map_none, opt_none_op_id]
      exact .inl hc
    | some gc =>
      rw [h1a] at hc; dsimp only at hc; injection hc with heq; subst heq
      cases hfa : f.dataMem a with
      | none =>
        rw [Option.map_some, opt_op_none_id]
        have hcell := hrel.2.2.1 a (groundCellToDataCell gc) (by
          rw [hdm, h1a, hfa]; rfl)
        cases gc with
        | rw b =>
          obtain ⟨_, b', hag, _, hr8, _⟩ := hcell
          have : b' = b := congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag.symm)
          subst this
          exact .inl (by
            change (if (1 : Rat) = 1 then some (GroundCell.rw ((V.stateMem s).read8 a)) else _) = _
            simp [hr8])
        | ro b =>
          obtain ⟨_, b', hag, _, hr8, _⟩ := hcell
          have : b' = b := congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag.symm)
          subst this; exact .inl (by dsimp only [groundCellToDataCell]; rw [hr8])
        | protNone => exact .inl rfl
        | lazy => exact .inl rfl
      | some c2 =>
        have hcomb : (groundPhysFragCore (Regs := Regs) h1.phys • f).dataMem a =
            some (groundCellToDataCell gc • c2) := by
          rw [hdm, h1a, hfa]; rfl
        have hcell := hrel.2.2.1 a _ hcomb
        cases gc with
        | rw b =>
          rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨dq2, ag2⟩ | _
          · exact False.elim hcell
          · exact False.elim hcell
          · exact False.elim (dfrac_not_valid_op_own_one dq2 (Iris.ORA.comm (x := Iris.DFrac.own 1) (y := dq2) ▸ hcell.1))
          · exact False.elim hcell
        | protNone | lazy =>
          rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨_, _⟩ | _ <;> exact False.elim hcell
        | ro b =>
          rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨dq2, ag2⟩ | _
          · exact False.elim hcell
          · exact False.elim hcell
          · obtain ⟨_, b', hag, _, hr8, _⟩ := hcell
            have hb : b' = b := congrArg DiscreteVal.val (Iris.Agree.toAgree_inj
              (agree_eq_of_op_eq_toAgree hag).symm)
            subst hb
            cases dq2 with
            | own _ => exact .inl (by change some (GroundCell.ro ((V.stateMem s).read8 a)) = some (GroundCell.ro b'); rw [hr8])
            | discard => exact .inl (by change some (GroundCell.ro ((V.stateMem s).read8 a)) = some (GroundCell.ro b'); rw [hr8])
            | ownDiscard _ => exact .inl (by change some (GroundCell.ro ((V.stateMem s).read8 a)) = some (GroundCell.ro b'); rw [hr8])
          · exact False.elim hcell
  · dsimp only [GroundHeap.union] at ha
    dsimp only [extractGroundHeapCore, authOfGhost]
    rw [ghostUR_op_car]
    cases h1a : h1.auth γ with
    | some mp1 =>
      rw [h1a] at ha; dsimp only at ha; injection ha with heq; subst heq
      have hne : ¬ (h1.auth γ = none ∧ ∀ k, h1.frag γ k = none) := fun h => by
        rw [h1a] at h; nomatch h.1
      have h1g := groundGhostUR_authNatMap_car_some (hv := hv1) hne
      rw [h1g]
      cases hgγ : (g .authNatMap).car γ with
      | none =>
        rw [opt_op_none_id]; dsimp only
        simp [groundNatMapView, h1a, agreeValOpt_toAgree]
      | some v2 =>
        have hv2a_none : v2.auth = none := by
          cases hva : v2.auth with
          | none => rfl
          | some pa2 =>
            rcases pa2 with ⟨dq2, ag2⟩
            have hvalid := hg .authNatMap γ
            rw [ghostUR_op_car, h1g, hgγ] at hvalid
            change ✓{0} (groundNatMapView h1 hv1 γ • v2) at hvalid
            dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op] at hvalid
            have hv1a : (groundNatMapView h1 hv1 γ).auth = some (.own 1, Iris.toAgree ⟨mp1⟩) := by
              simp [groundNatMapView, h1a]
            rw [hv1a, hva] at hvalid
            exact False.elim (dfrac_not_validN_own_one_op dq2 hvalid.1)
        change (match (groundNatMapView h1 hv1 γ • v2).auth with
          | some (_, ag) => agreeValOpt ag | none => none) = _
        have hop_a : (groundNatMapView h1 hv1 γ • v2).auth = (groundNatMapView h1 hv1 γ).auth • v2.auth := rfl
        rw [hop_a, hv2a_none, opt_op_none_id]
        simp [groundNatMapView, h1a, agreeValOpt_toAgree]
    | none =>
      rw [h1a] at ha; dsimp only [extractGroundHeapCore, authOfGhost] at ha
      cases hgγ : (g .authNatMap).car γ with
      | none => rw [hgγ] at ha; nomatch ha
      | some v2 =>
        rw [hgγ] at ha; dsimp only at ha
        by_cases he : h1.auth γ = none ∧ ∀ k, h1.frag γ k = none
        · rw [groundGhostUR_authNatMap_car_none he, opt_none_op_id]; exact ha
        · rw [groundGhostUR_authNatMap_car_some he]
          change (match (groundNatMapView h1 hv1 γ • v2).auth with
            | some (_, ag) => agreeValOpt ag | none => none) = _
          have hop_a : (groundNatMapView h1 hv1 γ • v2).auth = (groundNatMapView h1 hv1 γ).auth • v2.auth := rfl
          have hv1a : (groundNatMapView h1 hv1 γ).auth = none := by simp [groundNatMapView, h1a]
          rw [hop_a, hv1a, opt_none_op_id]; exact ha
  · dsimp only [GroundHeap.union] at hf
    dsimp only [extractGroundHeapCore, fragOfGhost]
    rw [ghostUR_op_car]
    cases h1f : h1.frag γ k with
    | some bs1 =>
      rw [h1f] at hf; dsimp only at hf; injection hf with heq; subst heq
      have hne : ¬ (h1.auth γ = none ∧ ∀ k, h1.frag γ k = none) := fun h => by
        have := h.2 k; rw [h1f] at this; nomatch this
      have h1g := groundGhostUR_authNatMap_car_some (hv := hv1) hne
      rw [h1g]
      cases hgγ : (g .authNatMap).car γ with
      | none =>
        rw [opt_op_none_id]; dsimp only
        simp [groundNatMapView, h1f, agreeValOpt_toAgree]
      | some v2 =>
        have hv2f_none : v2.frag.car k = none := by
          cases hvf : v2.frag.car k with
          | none => rfl
          | some pf2 =>
            rcases pf2 with ⟨dq2, ag2⟩
            have hvalid := hg .authNatMap γ
            rw [ghostUR_op_car, h1g, hgγ] at hvalid
            change ✓{0} (groundNatMapView h1 hv1 γ • v2) at hvalid
            have hv_frag : ✓{0} ((groundNatMapView h1 hv1 γ • v2).frag) := by
              dsimp only [Iris.ORA.ValidN, Iris.View.ValidN] at hvalid
              cases hva : (groundNatMapView h1 hv1 γ • v2).auth with
              | none =>
                rw [hva] at hvalid; obtain ⟨a, hrelv⟩ := hvalid
                exact Iris.IsViewRel.rel_validN 0 a _ hrelv
              | some _ =>
                rw [hva] at hvalid; obtain ⟨_, a, _, hrelv⟩ := hvalid
                exact Iris.IsViewRel.rel_validN 0 a _ hrelv
            have hvk := hv_frag k
            change ✓{0} ((groundNatMapView h1 hv1 γ).frag.car k • v2.frag.car k) at hvk
            have hv1f : (groundNatMapView h1 hv1 γ).frag.car k =
                some (.own 1, Iris.toAgree ⟨bs1⟩) := by
              simp [groundNatMapView, h1f]
            rw [hv1f, hvf] at hvk
            exact False.elim (dfrac_not_validN_own_one_op dq2 hvk.1)
        change (match (groundNatMapView h1 hv1 γ).frag.car k • v2.frag.car k with
          | some (_, ag) => agreeValOpt ag | none => none) = _
        rw [hv2f_none, opt_op_none_id]
        simp [groundNatMapView, h1f, agreeValOpt_toAgree]
    | none =>
      rw [h1f] at hf; dsimp only [extractGroundHeapCore, fragOfGhost] at hf
      cases hgγ : (g .authNatMap).car γ with
      | none => rw [hgγ] at hf; nomatch hf
      | some v2 =>
        rw [hgγ] at hf; dsimp only at hf
        by_cases he : h1.auth γ = none ∧ ∀ k, h1.frag γ k = none
        · rw [groundGhostUR_authNatMap_car_none he, opt_none_op_id]; exact hf
        · rw [groundGhostUR_authNatMap_car_some he]
          change (match (groundNatMapView h1 hv1 γ).frag.car k • v2.frag.car k with
            | some (_, ag) => agreeValOpt ag | none => none) = _
          have hv1f : (groundNatMapView h1 hv1 γ).frag.car k = none := by
            simp [groundNatMapView, h1f]
          rw [hv1f, opt_none_op_id]; exact hf

/-! ## Exact & State-Indexed Holding Predicates (`GroundHoldsExactCore`, `GroundHoldsAtRawCore`) -/

/-- State-independent exact holding predicate: `P` holds directly at `groundWorldCore V DivW h hv`. -/
@[expose] def GroundHoldsExactCore {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type)
    (h : GroundHeap) (P : Iris.UPred (WorldURCore V DivW)) : Prop :=
  ∃ (hv : h.GhostValid),
    ∀ (hw : ✓{0} (groundWorldCore V DivW h hv)), P 0 ⟨groundWorldCore V DivW h hv, hw⟩

/-- State-indexed holding predicate: `P` holds at some valid `(◯V f, ε, g)` matching `s` and
    projecting to `h` with `f.regs = none` and `f.exclMon = none`. -/
@[expose] def GroundHoldsAtRawCore {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type)
    (s : State) (h : GroundHeap) (P : Iris.UPred (WorldURCore V DivW)) : Prop :=
  ∃ (f : MachineFragCore Regs LinuxUR) (g : GhostUR) (hv : ✓{0} g)
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s))
    (hsig : SigStateInvCore (V.stateOs s)) (hinv : V.stateInv s)
    (_hregs : f.regs = none) (_hmon : f.exclMon = none)
    (_hhw_mon : f.hwMon.exclMonAddr = none) (hhw : HwMonRel V s f.hwMon)
    (hrel : MachineRelPropCore V s f),
    h = extractGroundHeapCore (V.stateMem s) f g ∧
    P 0 ⟨(◯V f, ((Iris.UORA.unit : StopTraceURCore State DivW), g)),
      worldURCore_validN_of_rel_ghost V DivW hva hsig hrel hv hinv (by rw [_hmon]; trivial) hhw⟩

namespace GroundHoldsExactCore

theorem ghostValid {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {h : GroundHeap} {P : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsExactCore V DivW h P) :
    h.GhostValid := hp.1

theorem entails {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {h : GroundHeap} {P Q : Iris.UPred (WorldURCore V DivW)}
    (hent : P ⊢ Q) (hp : GroundHoldsExactCore V DivW h P) :
    GroundHoldsExactCore V DivW h Q :=
  ⟨hp.1, fun hw => hent 0 ⟨groundWorldCore V DivW h hp.1, hw⟩ (hp.2 hw)⟩

theorem emp {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type) :
    GroundHoldsExactCore V DivW GroundHeap.empty iprop(emp) :=
  ⟨GroundHeap.empty_ghostValid,
    fun _ => Iris.IncOrd.incN_ordN ⟨_, Iris.OFE.Dist.of_eq Iris.UORA.unit_left_id.symm⟩⟩

theorem pure {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {φ : Prop} (hφ : φ) :
    GroundHoldsExactCore V DivW GroundHeap.empty iprop(⌜φ⌝) :=
  ⟨GroundHeap.empty_ghostValid, fun _ => hφ⟩

theorem ownM {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {h : GroundHeap} (hv : h.GhostValid) :
    GroundHoldsExactCore V DivW h (UPred.ownM (groundWorldCore V DivW h hv)) :=
  ⟨hv, fun _ => Iris.ORA.ordN_refl _⟩

theorem sep {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {h1 h2 : GroundHeap} {P1 P2 : Iris.UPred (WorldURCore V DivW)}
    (hd : h1.Disjoint h2)
    (hp1 : GroundHoldsExactCore V DivW h1 P1) (hp2 : GroundHoldsExactCore V DivW h2 P2) :
    GroundHoldsExactCore V DivW (h1.union h2) iprop(P1 ∗ P2) := by
  obtain ⟨hv1, h1'⟩ := hp1
  obtain ⟨hv2, h2'⟩ := hp2
  refine ⟨GroundHeap.ghostValid_union hd hv1 hv2, fun hw => ?_⟩
  have heq := groundWorldCore_op_of_disjoint V DivW hd hv1 hv2
  have hw_op : ✓{0} (groundWorldCore V DivW h1 hv1 • groundWorldCore V DivW h2 hv2) := heq ▸ hw
  have hw1 : ✓{0} (groundWorldCore V DivW h1 hv1) := Iris.ORA.validN_op_left hw_op
  have hw2 : ✓{0} (groundWorldCore V DivW h2 hv2) := cmra_validN_op_right hw_op
  exact ⟨groundWorldCore V DivW h1 hv1, groundWorldCore V DivW h2 hv2,
    Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq heq.symm), h1' hw1, h2' hw2⟩

theorem exists_intro {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {α : Sort _} {h : GroundHeap} {Φ : α → Iris.UPred (WorldURCore V DivW)}
    (x : α) (hp : GroundHoldsExactCore V DivW h (Φ x)) :
    GroundHoldsExactCore V DivW h iprop(∃ y, Φ y) :=
  ⟨hp.1, fun hw => ⟨Φ x, ⟨x, rfl⟩, hp.2 hw⟩⟩

theorem to_holdsAt {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {P : Iris.UPred (WorldURCore V DivW)}
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s))
    (hsig : SigStateInvCore (V.stateOs s))
    (hm : h.Matches (V.stateMem s))
    (hp : GroundHoldsExactCore V DivW h P)
    (hinv : V.stateInv s := by trivial) :
    GroundHoldsAtRawCore V DivW s h P := by
  obtain ⟨hv, hp'⟩ := hp
  refine ⟨groundPhysFragCore h.phys, groundGhostUR h hv, groundGhostUR_validN h hv,
    hva, hsig, hinv, rfl, rfl, rfl, hwMonRel_unit V s, machineRelPropCore_groundPhysFragCore V hm.1,
    (extractGroundHeapCore_groundWorld hm).symm,
    hp' (groundWorldCore_validN_of_matches V DivW hva hsig hm hinv)⟩

theorem sep_holdsAt {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h1 h2 : GroundHeap} {P1 P2 : Iris.UPred (WorldURCore V DivW)}
    (hd : h1.Disjoint h2) (hm1 : h1.Matches (V.stateMem s))
    (hp1 : GroundHoldsExactCore V DivW h1 P1) (hp2 : GroundHoldsAtRawCore V DivW s h2 P2) :
    GroundHoldsAtRawCore V DivW s (h1.union h2) iprop(P1 ∗ P2) := by
  obtain ⟨hv1, hp1'⟩ := hp1
  obtain ⟨f2, g2, hvg2, hva, hsig, hinv, hregs2, hmon2, hhw_mon2, hhw2, hrel2, hh2, hp2'⟩ := hp2
  have hd_sym : h2.Disjoint h1 := GroundHeap.disjoint_symm hd
  have hrel_comb : MachineRelPropCore V s (groundPhysFragCore h1.phys • f2) := by
    rw [Iris.ORA.comm]
    refine machineRelPropCore_op_groundPhys V hrel2 hm1.1 (fun a => ?_)
    simpa [hh2, extractGroundHeapCore] using hd_sym.1 a
  have hg_comb : ✓{0} (groundGhostUR h1 hv1 • g2) := by
    rw [Iris.ORA.comm]
    refine ghostUR_validN_op_groundGhost hvg2 hv1
      (fun γ => by simpa [hh2, extractGroundHeapCore] using hd_sym.2.1 γ)
      (fun γ k => by simpa [hh2, extractGroundHeapCore] using hd_sym.2.2.1 γ k)
      (fun γ mp k bs h => hd_sym.2.2.2 γ mp k bs (by simpa [hh2, extractGroundHeapCore] using h))
  have hregs_comb : (groundPhysFragCore (Regs := Regs) h1.phys • f2).regs = none := by
    change Iris.ORA.op (none : Option (Iris.Excl (DiscreteVal Regs))) f2.regs = none
    rw [hregs2]; rfl
  have hmon_comb : (groundPhysFragCore (Regs := Regs) h1.phys • f2).exclMon = none := by
    change Iris.ORA.op (none : Option (Iris.Excl (DiscreteVal (Option Bool)))) f2.exclMon = none
    rw [hmon2]; rfl
  have hhw_eq_comb : (groundPhysFragCore (Regs := Regs) h1.phys • f2).hwMon = f2.hwMon :=
    Iris.UORA.unit_left_id
  have hhw_mon_comb : (groundPhysFragCore (Regs := Regs) h1.phys • f2).hwMon.exclMonAddr = none := by
    rw [hhw_eq_comb]; exact hhw_mon2
  have hhw_comb : HwMonRel V s (groundPhysFragCore (Regs := Regs) h1.phys • f2).hwMon :=
    hhw_eq_comb.symm ▸ hhw2
  have hextract_eq :
      extractGroundHeapCore (V.stateMem s) (groundPhysFragCore h1.phys • f2)
        (groundGhostUR h1 hv1 • g2) =
        h1.union h2 := by
    rw [hh2]
    apply GroundHeap.ext
    · funext a
      dsimp only [GroundHeap.union, extractGroundHeapCore, physOfDataMem]
      have hdm : (groundPhysFragCore (Regs := Regs) h1.phys • f2).dataMem a =
          (h1.phys a).map groundCellToDataCell • f2.dataMem a := rfl
      rw [hdm]
      cases h1a : h1.phys a with
      | none =>
        rw [Option.map_none, opt_none_op_id]
      | some gc =>
        cases hfa : f2.dataMem a with
        | none =>
          rw [Option.map_some, opt_op_none_id]
          have hg := hm1.1 a gc h1a
          cases gc with
          | rw b =>
            change (if (1 : Rat) = 1 then some (GroundCell.rw ((V.stateMem s).read8 a)) else _) =
              some (GroundCell.rw b)
            simp [hg.1]
          | ro b =>
            change some (GroundCell.ro ((V.stateMem s).read8 a)) = some (GroundCell.ro b)
            rw [hg.1]
          | protNone => rfl
          | lazy => rfl
        | some c2 =>
          have hcomb := hrel_comb.2.2.1 a (groundCellToDataCell gc • c2) (by
            rw [hdm, h1a, hfa]; rfl)
          cases gc with
          | rw b =>
            rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨dq2, _⟩ | _
            · exact False.elim hcomb
            · exact False.elim hcomb
            · exact False.elim (dfrac_not_valid_op_own_one dq2
                (Iris.ORA.comm (x := Iris.DFrac.own 1) (y := dq2) ▸ hcomb.1))
            · exact False.elim hcomb
          | protNone | lazy =>
            rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨_, _⟩ | _ <;> exact False.elim hcomb
          | ro b =>
            have hg := hm1.1 a (.ro b) h1a
            rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨dq2, _⟩ | _
            · exact False.elim hcomb
            · exact False.elim hcomb
            · cases dq2 <;> exact congrArg (Option.some ∘ GroundCell.ro) hg.1
            · exact False.elim hcomb
    · funext γ
      dsimp only [GroundHeap.union, extractGroundHeapCore, authOfGhost]
      rw [ghostUR_op_car]
      cases h1a : h1.auth γ with
      | some mp1 =>
        have hne : ¬ (h1.auth γ = none ∧ ∀ k, h1.frag γ k = none) := fun h => by rw [h1a] at h; nomatch h.1
        have h1g := groundGhostUR_authNatMap_car_some (hv := hv1) hne
        rw [h1g]
        cases hgγ : (g2 .authNatMap).car γ with
        | none => rw [opt_op_none_id]; dsimp only; simp [groundNatMapView, h1a, agreeValOpt_toAgree]
        | some v2 =>
          have hv2a_none : v2.auth = none := by
            cases hva : v2.auth with
            | none => rfl
            | some pa2 =>
              rcases pa2 with ⟨dq2, _⟩
              have hv := hg_comb .authNatMap γ
              rw [ghostUR_op_car, h1g, hgγ] at hv
              change ✓{0} (groundNatMapView h1 hv1 γ • v2) at hv
              dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op] at hv
              have hv1a : (groundNatMapView h1 hv1 γ).auth = some (.own 1, Iris.toAgree ⟨mp1⟩) := by
                simp [groundNatMapView, h1a]
              rw [hv1a, hva] at hv
              exact False.elim (dfrac_not_validN_own_one_op dq2 hv.1)
          change (match (groundNatMapView h1 hv1 γ • v2).auth with
            | some (_, ag) => agreeValOpt ag | none => none) = _
          have hop_a : (groundNatMapView h1 hv1 γ • v2).auth =
              (groundNatMapView h1 hv1 γ).auth • v2.auth := rfl
          rw [hop_a, hv2a_none, opt_op_none_id]
          simp [groundNatMapView, h1a, agreeValOpt_toAgree]
      | none =>
        by_cases he : h1.auth γ = none ∧ ∀ k, h1.frag γ k = none
        · rw [groundGhostUR_authNatMap_car_none he, opt_none_op_id]
        · rw [groundGhostUR_authNatMap_car_some he]
          cases hgγ : (g2 .authNatMap).car γ with
          | none => rw [opt_op_none_id]; dsimp only; simp [groundNatMapView, h1a]
          | some v2 =>
            change (match (groundNatMapView h1 hv1 γ • v2).auth with
              | some (_, ag) => agreeValOpt ag | none => none) = _
            have hop_a : (groundNatMapView h1 hv1 γ • v2).auth =
                (groundNatMapView h1 hv1 γ).auth • v2.auth := rfl
            have hv1a : (groundNatMapView h1 hv1 γ).auth = none := by simp [groundNatMapView, h1a]
            rw [hop_a, hv1a, opt_none_op_id]
    · funext γ k
      dsimp only [GroundHeap.union, extractGroundHeapCore, fragOfGhost]
      rw [ghostUR_op_car]
      cases h1f : h1.frag γ k with
      | some bs1 =>
        have hne : ¬ (h1.auth γ = none ∧ ∀ k, h1.frag γ k = none) := fun h => by
          have := h.2 k; rw [h1f] at this; nomatch this
        have h1g := groundGhostUR_authNatMap_car_some (hv := hv1) hne
        rw [h1g]
        cases hgγ : (g2 .authNatMap).car γ with
        | none => rw [opt_op_none_id]; dsimp only; simp [groundNatMapView, h1f, agreeValOpt_toAgree]
        | some v2 =>
          have hv2f_none : v2.frag.car k = none := by
            cases hvf : v2.frag.car k with
            | none => rfl
            | some pf2 =>
              rcases pf2 with ⟨dq2, _⟩
              have hv := hg_comb .authNatMap γ
              rw [ghostUR_op_car, h1g, hgγ] at hv
              change ✓{0} (groundNatMapView h1 hv1 γ • v2) at hv
              have hv_frag : ✓{0} ((groundNatMapView h1 hv1 γ • v2).frag) := by
                dsimp only [Iris.ORA.ValidN, Iris.View.ValidN] at hv
                cases hva : (groundNatMapView h1 hv1 γ • v2).auth with
                | none => rw [hva] at hv; obtain ⟨a, hr⟩ := hv; exact Iris.IsViewRel.rel_validN 0 a _ hr
                | some _ => rw [hva] at hv; obtain ⟨_, a, _, hr⟩ := hv; exact Iris.IsViewRel.rel_validN 0 a _ hr
              have hvk := hv_frag k
              change ✓{0} ((groundNatMapView h1 hv1 γ).frag.car k • v2.frag.car k) at hvk
              have hv1f : (groundNatMapView h1 hv1 γ).frag.car k =
                  some (.own 1, Iris.toAgree ⟨bs1⟩) := by simp [groundNatMapView, h1f]
              rw [hv1f, hvf] at hvk
              exact False.elim (dfrac_not_validN_own_one_op dq2 hvk.1)
          change (match (groundNatMapView h1 hv1 γ).frag.car k • v2.frag.car k with
            | some (_, ag) => agreeValOpt ag | none => none) = _
          rw [hv2f_none, opt_op_none_id]; simp [groundNatMapView, h1f, agreeValOpt_toAgree]
      | none =>
        by_cases he : h1.auth γ = none ∧ ∀ k, h1.frag γ k = none
        · rw [groundGhostUR_authNatMap_car_none he, opt_none_op_id]
        · rw [groundGhostUR_authNatMap_car_some he]
          cases hgγ : (g2 .authNatMap).car γ with
          | none => rw [opt_op_none_id]; dsimp only; simp [groundNatMapView, h1f]
          | some v2 =>
            change (match (groundNatMapView h1 hv1 γ).frag.car k • v2.frag.car k with
              | some (_, ag) => agreeValOpt ag | none => none) = _
            have hv1f : (groundNatMapView h1 hv1 γ).frag.car k = none := by simp [groundNatMapView, h1f]
            rw [hv1f, opt_none_op_id]
  refine ⟨groundPhysFragCore h1.phys • f2, groundGhostUR h1 hv1 • g2, hg_comb,
    hva, hsig, hinv, hregs_comb, hmon_comb, hhw_mon_comb, hhw_comb, hrel_comb, hextract_eq.symm, ?_⟩
  refine ⟨groundWorldCore V DivW h1 hv1, (◯V f2, ((Iris.UORA.unit : StopTraceURCore State DivW), g2)), ?_,
    hp1' (groundWorldCore_validN_of_matches V DivW hva hsig hm1 hinv), hp2'⟩
  exact Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq (Prod.ext rfl (Prod.ext Iris.UORA.unit_left_id rfl)))

theorem or_intro_left {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {h : GroundHeap} {P Q : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsExactCore V DivW h P) :
    GroundHoldsExactCore V DivW h iprop(P ∨ Q) :=
  ⟨hp.1, fun hw => Or.inl (hp.2 hw)⟩

theorem or_intro_right {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {h : GroundHeap} {P Q : Iris.UPred (WorldURCore V DivW)}
    (hq : GroundHoldsExactCore V DivW h Q) :
    GroundHoldsExactCore V DivW h iprop(P ∨ Q) :=
  ⟨hq.1, fun hw => Or.inr (hq.2 hw)⟩

end GroundHoldsExactCore

namespace GroundHoldsAtRawCore

theorem or_elim {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {P Q : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtRawCore V DivW s h iprop(P ∨ Q)) :
    GroundHoldsAtRawCore V DivW s h P ∨ GroundHoldsAtRawCore V DivW s h Q := by
  obtain ⟨f, g, hvg, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel, hh, hPQ⟩ := hp
  rcases hPQ with hP | hQ
  · exact Or.inl ⟨f, g, hvg, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel, hh, hP⟩
  · exact Or.inr ⟨f, g, hvg, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel, hh, hQ⟩

theorem matches_mem {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {P : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtRawCore V DivW s h P) : h.Matches (V.stateMem s) := by
  obtain ⟨f, g, hvg, _, _, _, _, _, _, _, hrel, rfl, _⟩ := hp
  exact extractGroundHeapCore_matches V hrel hvg

theorem entails {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {P Q : Iris.UPred (WorldURCore V DivW)}
    (hent : P ⊢ Q) (hp : GroundHoldsAtRawCore V DivW s h P) :
    GroundHoldsAtRawCore V DivW s h Q := by
  obtain ⟨f, g, hvg, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel, hh, hP⟩ := hp
  exact ⟨f, g, hvg, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel, hh, hent 0 _ hP⟩

theorem exists_elim {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {α : Sort _} {s : State} {h : GroundHeap} {Φ : α → Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtRawCore V DivW s h iprop(∃ x, Φ x)) :
    ∃ x : α, GroundHoldsAtRawCore V DivW s h (Φ x) := by
  obtain ⟨f, g, hvg, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel, hh, Q, ⟨x, hQ⟩, hPx⟩ := hp
  subst hQ
  exact ⟨x, f, g, hvg, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel, hh, hPx⟩

theorem pure_elim {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {φ : Prop}
    (hp : GroundHoldsAtRawCore V DivW s h iprop(⌜φ⌝)) : φ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hφ⟩ := hp
  exact hφ

theorem pure_sep_elim {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {φ : Prop} {P : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtRawCore V DivW s h iprop(⌜φ⌝ ∗ P)) :
    φ ∧ GroundHoldsAtRawCore V DivW s h P := by
  obtain ⟨f, g, hvg, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel, hh, w1, w2, hdist, hφ, hP⟩ := hp
  have hle : w2 ≼ₒ{0} (◯V f, ((Iris.UORA.unit : StopTraceURCore State DivW), g)) :=
    (Iris.IncOrd.incN_ordN (Iris.ORA.incN_op_right 0 w1 w2)).trans hdist
  exact ⟨hφ, f, g, hvg, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel, hh, Iris.UPred.mono P hP hle (Nat.le_refl 0)⟩

/-- Exact peeling of an `ownM (groundWorldCore V DivW h1 hv1)` left conjunct with zero excess junk. -/
theorem peel_ownM {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h h1 : GroundHeap} {hv1 : h1.GhostValid}
    {P2 : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtRawCore V DivW s h iprop(UPred.ownM (groundWorldCore V DivW h1 hv1) ∗ P2)) :
    ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAtRawCore V DivW s h2 P2 := by
  obtain ⟨f, g, hvg, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel, hh, w1, w2, hord, hinc_ord, hP2⟩ := hp
  obtain ⟨r0, hdist⟩ := Iris.OrdIncN.ordN_incN hord
  obtain ⟨r1, hinc⟩ := Iris.OrdIncN.ordN_incN hinc_ord
  let r := r1 • r0
  have heq : (◯V f, ((Iris.UORA.unit : StopTraceURCore State DivW), g)) =
      groundWorldCore V DivW h1 hv1 • (r • w2) := by
    have h1eq := Iris.OFE.Discrete.discrete_0 hdist
    have h2eq := Iris.OFE.Discrete.discrete_0 hinc
    dsimp only [r] at h1eq h2eq ⊢
    rw [h1eq, h2eq]
    ac_rfl
  rcases h_rw2 : r • w2 with ⟨mr, str, gr⟩
  rw [h_rw2] at heq
  have hmr_eq : (◯V f : MachineURCore V) = (◯V (groundPhysFragCore h1.phys) : MachineURCore V) • mr :=
    congrArg Prod.fst heq
  have hstr_eq : (Iris.UORA.unit : StopTraceURCore State DivW) = Iris.ORA.op Iris.UORA.unit str :=
    congrArg (fun p => p.2.1) heq
  have hgr_eq : g = groundGhostUR h1 hv1 • gr := congrArg (fun p => p.2.2) heq
  have hstr_unit : str = Iris.UORA.unit := by
    rw [Iris.UORA.unit_left_id] at hstr_eq; exact hstr_eq.symm
  subst hstr_unit
  rcases mr with ⟨ma, f2⟩
  have hma_none : ma = none := by
    have ha := congrArg Iris.View.auth hmr_eq
    change none = Iris.ORA.op none ma at ha
    rw [opt_none_op_id] at ha; exact ha.symm
  subst hma_none
  have hf_eq : f = groundPhysFragCore h1.phys • f2 := congrArg Iris.View.frag hmr_eq
  have hrel_op : MachineRelPropCore V s (groundPhysFragCore h1.phys • f2) := hf_eq ▸ hrel
  have hrel2 : MachineRelPropCore V s f2 :=
    machineRelPropCore_mono V hrel_op ⟨groundPhysFragCore h1.phys, Iris.ORA.comm⟩
  have hregs2 : f2.regs = none := by
    have hr := congrArg MachineFragCore.regs hf_eq
    rw [hregs] at hr
    change none = Iris.ORA.op none f2.regs at hr
    rw [opt_none_op_id] at hr; exact hr.symm
  have hmon2 : f2.exclMon = none := by
    have hm := congrArg MachineFragCore.exclMon hf_eq
    rw [hmon] at hm
    change none = Iris.ORA.op none f2.exclMon at hm
    rw [opt_none_op_id] at hm; exact hm.symm
  have hhw_eq : f.hwMon = f2.hwMon :=
    (congrArg MachineFragCore.hwMon hf_eq).trans Iris.UORA.unit_left_id
  have hhw_mon2 : f2.hwMon.exclMonAddr = none := hhw_eq ▸ hhw_mon
  have hhw2 : HwMonRel V s f2.hwMon := hhw_eq ▸ hhw
  have hg_op : ✓{0} (groundGhostUR h1 hv1 • gr) := hgr_eq ▸ hvg
  have hgr_v : ✓{0} gr := cmra_validN_op_right hg_op
  have hP2' : P2 0 ⟨(◯V f2, ((Iris.UORA.unit : StopTraceURCore State DivW), gr)),
      worldURCore_validN_of_rel_ghost V DivW hva hsig hrel2 hgr_v hinv (by rw [hmon2]; trivial) hhw2⟩ :=
    Iris.UPred.mono P2 hP2 (Iris.IncOrd.incN_ordN ⟨r, Iris.OFE.Dist.of_eq (h_rw2.symm.trans Iris.ORA.comm)⟩) (Nat.le_refl 0)
  have hd : h1.Disjoint (extractGroundHeapCore (V.stateMem s) f2 gr) :=
    GroundHeap.disjoint_symm
      (extractGroundHeapCore_disjoint_groundWorld V
        (Iris.ORA.comm (x := groundPhysFragCore h1.phys) (y := f2) ▸ hrel_op)
        (Iris.ORA.comm (x := groundGhostUR h1 hv1) (y := gr) ▸ hg_op))
  have hsub : (h1.union (extractGroundHeapCore (V.stateMem s) f2 gr)).Sub h := by
    rw [hh, hf_eq, hgr_eq]
    exact extractGroundHeapCore_sub_op_groundWorld V hrel_op hg_op
  exact ⟨extractGroundHeapCore (V.stateMem s) f2 gr, hd, hsub,
    f2, gr, hgr_v, hva, hsig, hinv, hregs2, hmon2, hhw_mon2, hhw2, hrel2, rfl, hP2'⟩

/-- Peel a `ptsToUninit` / `fragPtsToUninitCore` left conjunct cleanly with zero excess junk. -/
theorem peel_fragPtsToUninit {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {addr : BitVec 64} {len : Nat}
    {P2 : Iris.UPred (WorldURCore V DivW)} (hlen : len ≤ 2 ^ 64)
    (hp : GroundHoldsAtRawCore V DivW s h
      iprop(ownFragCore V DivW (fragPtsToUninitCore addr len) ∗ P2)) :
    let h1 : GroundHeap :=
      { phys := fun a => if (a - addr).toNat < len then some (.rw ((V.stateMem s).read8 a)) else none }
    ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAtRawCore V DivW s h2 P2 := by
  intro h1
  obtain ⟨f, g, hvg, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel, hh, w1, w2, hord, hinc_ord, hP2⟩ := hp
  obtain ⟨r0, hdist⟩ := Iris.OrdIncN.ordN_incN hord
  obtain ⟨r1, hinc⟩ := Iris.OrdIncN.ordN_incN hinc_ord
  let r := r1 • r0
  have heq : (◯V f, ((Iris.UORA.unit : StopTraceURCore State DivW), g)) =
      machineFragWorldCore V DivW (fragPtsToUninitCore addr len) • (r • w2) := by
    have h1eq := Iris.OFE.Discrete.discrete_0 hdist
    have h2eq := Iris.OFE.Discrete.discrete_0 hinc
    dsimp only [r] at h1eq h2eq ⊢
    rw [h1eq, h2eq]
    ac_rfl
  rcases h_rw2 : r • w2 with ⟨mr, str, gr⟩
  rw [h_rw2] at heq
  have hmr_eq : (◯V f : MachineURCore V) =
      (◯V (fragPtsToUninitCore addr len) : MachineURCore V) • mr :=
    congrArg Prod.fst heq
  have hstr_eq : (Iris.UORA.unit : StopTraceURCore State DivW) = Iris.ORA.op Iris.UORA.unit str :=
    congrArg (fun p => p.2.1) heq
  have hgr_eq : g = Iris.ORA.op Iris.UORA.unit gr := congrArg (fun p => p.2.2) heq
  have hstr_unit : str = Iris.UORA.unit := by
    rw [Iris.UORA.unit_left_id] at hstr_eq; exact hstr_eq.symm
  subst hstr_unit
  rw [Iris.UORA.unit_left_id] at hgr_eq; subst hgr_eq
  rcases mr with ⟨ma, f2⟩
  have hma_none : ma = none := by
    have ha := congrArg Iris.View.auth hmr_eq
    change none = Iris.ORA.op none ma at ha; rw [opt_none_op_id] at ha; exact ha.symm
  subst hma_none
  have hf_eq : f = fragPtsToUninitCore addr len • f2 := congrArg Iris.View.frag hmr_eq
  have hrel_op : MachineRelPropCore V s (fragPtsToUninitCore addr len • f2) := hf_eq ▸ hrel
  have hrel2 : MachineRelPropCore V s f2 :=
    machineRelPropCore_mono V hrel_op ⟨fragPtsToUninitCore addr len, Iris.ORA.comm⟩
  have hregs2 : f2.regs = none := by
    have hr := congrArg MachineFragCore.regs hf_eq
    rw [hregs] at hr; change none = Iris.ORA.op none f2.regs at hr
    rw [opt_none_op_id] at hr; exact hr.symm
  have hmon2 : f2.exclMon = none := by
    have hm := congrArg MachineFragCore.exclMon hf_eq
    rw [hmon] at hm; change none = Iris.ORA.op none f2.exclMon at hm
    rw [opt_none_op_id] at hm; exact hm.symm
  have hhw_eq : f.hwMon = f2.hwMon :=
    (congrArg MachineFragCore.hwMon hf_eq).trans Iris.UORA.unit_left_id
  have hhw_mon2 : f2.hwMon.exclMonAddr = none := hhw_eq ▸ hhw_mon
  have hhw2 : HwMonRel V s f2.hwMon := hhw_eq ▸ hhw
  have hf2_disj : ∀ a, (a - addr).toNat < len → f2.dataMem a = none := by
    intro a ha
    cases hfa : f2.dataMem a with
    | none => rfl
    | some c2 =>
      have hcomb : (fragPtsToUninitCore (Regs := Regs) addr len • f2).dataMem a =
          some (Iris.ORA.op (Iris.Csum.inl (Iris.Excl.excl ⟨DataExclTag.uninit⟩)) c2) := by
        change (fragPtsToUninitCore (Regs := Regs) addr len).dataMem a • f2.dataMem a = _
        simp only [fragPtsToUninitCore, hlen, ↓reduceIte, ha, hfa]; rfl
      have hcell := hrel_op.2.2.1 a _ hcomb
      rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨_, _⟩ | _ <;> exact False.elim hcell
  have hP2' : P2 0 ⟨(◯V f2, ((Iris.UORA.unit : StopTraceURCore State DivW), g)),
      worldURCore_validN_of_rel_ghost V DivW hva hsig hrel2 hvg hinv (by rw [hmon2]; trivial) hhw2⟩ :=
    Iris.UPred.mono P2 hP2 (Iris.IncOrd.incN_ordN ⟨r, Iris.OFE.Dist.of_eq (h_rw2.symm.trans Iris.ORA.comm)⟩) (Nat.le_refl 0)
  have hd : h1.Disjoint (extractGroundHeapCore (V.stateMem s) f2 g) := by
    refine ⟨fun a => ?_, fun _ => .inl rfl, fun _ _ => .inl rfl, fun _ _ _ _ hp => ?_⟩
    · by_cases ha : (a - addr).toNat < len
      · exact .inr (.inl (by simp [extractGroundHeapCore, physOfDataMem, hf2_disj a ha]))
      · exact .inl (by simp only [h1, ha, ↓reduceIte])
    · rcases hp with ⟨h1a, _⟩ | ⟨_, h1f⟩
      · nomatch h1a
      · nomatch h1f
  have hsub : (h1.union (extractGroundHeapCore (V.stateMem s) f2 g)).Sub h := by
    rw [hh, hf_eq]
    refine ⟨fun a c hc => ?_, fun γ mp ha => ha, fun γ k bs hf => hf⟩
    dsimp only [GroundHeap.union, h1, extractGroundHeapCore, physOfDataMem] at hc ⊢
    by_cases ha : (a - addr).toNat < len
    · simp only [ha, ↓reduceIte] at hc; injection hc with heq; subst heq
      have hcomb : (fragPtsToUninitCore (Regs := Regs) addr len • f2).dataMem a =
          some (.inl (.excl ⟨.uninit⟩)) := by
        change (fragPtsToUninitCore (Regs := Regs) addr len).dataMem a • f2.dataMem a = _
        simp only [fragPtsToUninitCore, hlen, ↓reduceIte, ha, hf2_disj a ha]; rfl
      rw [hcomb]; exact .inl rfl
    · simp only [ha, ↓reduceIte] at hc
      have hcomb : (fragPtsToUninitCore (Regs := Regs) addr len • f2).dataMem a = f2.dataMem a := by
        change (fragPtsToUninitCore (Regs := Regs) addr len).dataMem a • f2.dataMem a = _
        simp only [fragPtsToUninitCore, hlen, ↓reduceIte, ha]; exact opt_none_op_id _
      rw [hcomb]; exact .inl hc
  exact ⟨extractGroundHeapCore (V.stateMem s) f2 g, hd, hsub,
    f2, g, hvg, hva, hsig, hinv, hregs2, hmon2, hhw_mon2, hhw2, hrel2, rfl, hP2'⟩

private theorem machineRelPropCore_of_ownFrag_sep {State Regs : Type}
    {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {f1 : MachineFragCore Regs LinuxUR}
    {P2 : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtRawCore V DivW s h iprop(ownFragCore V DivW f1 ∗ P2)) :
    MachineRelPropCore V s f1 := by
  obtain ⟨f, g, _, _, _, _, _, _, _, _, hrel, _, w1, w2, hord, hinc_ord, _⟩ := hp
  obtain ⟨r0, hdist⟩ := Iris.OrdIncN.ordN_incN hord
  obtain ⟨r1, hinc⟩ := Iris.OrdIncN.ordN_incN hinc_ord
  have h1 := Iris.OFE.Discrete.discrete_0 hdist
  have h2 := Iris.OFE.Discrete.discrete_0 hinc
  dsimp only at h1 h2
  have hm : (◯V f : MachineURCore V) = (◯V f1 : MachineURCore V) • ((r1.1 • w2.1) • r0.1) := by
    have hcomb : (◯V f, ((Iris.UORA.unit : StopTraceURCore State DivW), g)) =
        machineFragWorldCore V DivW f1 • ((r1 • w2) • r0) := by
      rw [h1, h2]; ac_rfl
    exact congrArg Prod.fst hcomb
  rcases hrw : (r1.1 • w2.1) • r0.1 with ⟨ma, f2⟩
  rw [hrw] at hm
  have hma : ma = none := by
    have := congrArg Iris.View.auth hm
    cases ma with
    | none => rfl
    | some _ => exact nomatch this
  subst hma
  have hf_eq : f = f1 • f2 := congrArg Iris.View.frag hm
  exact machineRelPropCore_mono V (hf_eq ▸ hrel) ⟨f2, rfl⟩

theorem fragPtsTo_len_le {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {addr : BitVec 64} {dq : Iris.DFrac}
    {bs : List (BitVec 8)} {P2 : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtRawCore V DivW s h iprop(ownFragCore V DivW (fragPtsToCore addr dq bs) ∗ P2)) :
    bs.length ≤ 2 ^ 64 := by
  have hrel := machineRelPropCore_of_ownFrag_sep hp
  exact Classical.byContradiction fun hgt => by
    have hcell := hrel.2.2.1 0#64 (.inr (.discard, badAgreeByte)) (by
      dsimp only [fragPtsToCore]; simp [hgt])
    obtain ⟨_, b, hag, _⟩ := hcell
    exact badAgreeByte_not_validN (hag ▸ Iris.Agree.toAgree_valid (a := DiscreteVal.mk b) 0)

theorem fragPtsToUninit_len_le {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {addr : BitVec 64} {len : Nat}
    {P2 : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtRawCore V DivW s h
      iprop(ownFragCore V DivW (fragPtsToUninitCore addr len) ∗ P2)) :
    len ≤ 2 ^ 64 := by
  have hrel := machineRelPropCore_of_ownFrag_sep hp
  exact Classical.byContradiction fun hgt =>
    hrel.2.2.1 0#64 .invalid (by dsimp only [fragPtsToUninitCore]; simp [hgt])

theorem fragProtNone_len_le {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {addr : BitVec 64} {len : Nat}
    {P2 : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtRawCore V DivW s h
      iprop(ownFragCore V DivW (fragProtNoneCore addr len) ∗ P2)) :
    len ≤ 2 ^ 64 := by
  have hrel := machineRelPropCore_of_ownFrag_sep hp
  exact Classical.byContradiction fun hgt =>
    hrel.2.2.1 0#64 .invalid (by dsimp only [fragProtNoneCore]; simp [hgt])

theorem fragLazyFree_len_le {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {addr : BitVec 64} {len : Nat}
    {P2 : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtRawCore V DivW s h
      iprop(ownFragCore V DivW (fragLazyFreeCore addr len) ∗ P2)) :
    len ≤ 2 ^ 64 := by
  have hrel := machineRelPropCore_of_ownFrag_sep hp
  exact Classical.byContradiction fun hgt =>
    hrel.2.2.1 0#64 .invalid (by dsimp only [fragLazyFreeCore]; simp [hgt])

private theorem machineRelPropCore_of_ownFrag {State Regs : Type}
    {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {f1 : MachineFragCore Regs LinuxUR}
    (hp : GroundHoldsAtRawCore V DivW s h (ownFragCore V DivW f1)) :
    MachineRelPropCore V s f1 := by
  obtain ⟨f, _, _, _, _, _, _, _, _, _, hrel, _, hinc_ord⟩ := hp
  obtain ⟨r1, hinc⟩ := Iris.OrdIncN.ordN_incN hinc_ord
  have h1 := Iris.OFE.Discrete.discrete_0 hinc
  dsimp only at h1
  have hm : (◯V f : MachineURCore V) = (◯V f1 : MachineURCore V) • r1.1 := congrArg Prod.fst h1
  rcases hr : r1.1 with ⟨ma, f2⟩
  rw [hr] at hm
  have hma : ma = none := by
    have := congrArg Iris.View.auth hm
    cases ma with | none => rfl | some _ => exact nomatch this
  subst hma
  have hf_eq : f = f1 • f2 := congrArg Iris.View.frag hm
  exact machineRelPropCore_mono V (hf_eq ▸ hrel) ⟨f2, rfl⟩

theorem codeAt_sound {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hp : GroundHoldsAtRawCore V DivW s h (ownFragCore V DivW (fragCodeAtCore addr bs))) :
    bs.length ≤ 2 ^ 64 ∧
    ∀ i (hi : i < bs.length),
      (V.stateMem s).perm (addr + BitVec.ofNat 64 i) = some Perm.rx ∧
      (V.stateMem s).isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      (V.stateMem s).read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi := by
  have hrel := machineRelPropCore_of_ownFrag hp
  have hlen : bs.length ≤ 2 ^ 64 := Classical.byContradiction fun hgt => by
    have hcell := hrel.2.2.2.1 0#64 badAgreeByte (by dsimp only [fragCodeAtCore]; simp [hgt])
    obtain ⟨b, hag, _⟩ := hcell
    exact badAgreeByte_not_validN (hag ▸ Iris.Agree.toAgree_valid (a := DiscreteVal.mk b) 0)
  refine ⟨hlen, fun i hi => ?_⟩
  have hsub : ((addr + BitVec.ofNat 64 i) - addr).toNat = i := by
    rw [BitVec.add_comm addr (BitVec.ofNat 64 i), BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi hlen)
  have hcell := hrel.2.2.2.1 (addr + BitVec.ofNat 64 i) (Iris.toAgree ⟨bs[i]'hi⟩) (by
    dsimp only [fragCodeAtCore]; simp [hlen, hsub, hi])
  obtain ⟨b, hag, hperm, hnlf, hr8⟩ := hcell
  have hbeq : b = bs[i]'hi := congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag.symm)
  subst hbeq
  exact ⟨hperm, hnlf, hr8⟩

theorem ptsTo_discarded_sound {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hp : GroundHoldsAtRawCore V DivW s h (ownFragCore V DivW (fragPtsToCore addr .discard bs))) :
    bs.length ≤ 2 ^ 64 ∧
    ∀ i (hi : i < bs.length),
      ((V.stateMem s).perm (addr + BitVec.ofNat 64 i)).r = true ∧
      (V.stateMem s).isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      (V.stateMem s).read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi := by
  have hrel := machineRelPropCore_of_ownFrag hp
  have hlen : bs.length ≤ 2 ^ 64 := Classical.byContradiction fun hgt => by
    have hcell := hrel.2.2.1 0#64 (.inr (.discard, badAgreeByte)) (by
      dsimp only [fragPtsToCore]; simp [hgt])
    obtain ⟨_, b, hag, _⟩ := hcell
    exact badAgreeByte_not_validN (hag ▸ Iris.Agree.toAgree_valid (a := DiscreteVal.mk b) 0)
  refine ⟨hlen, fun i hi => ?_⟩
  have hsub : ((addr + BitVec.ofNat 64 i) - addr).toNat = i := by
    rw [BitVec.add_comm addr (BitVec.ofNat 64 i), BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi hlen)
  have hcell := hrel.2.2.1 (addr + BitVec.ofNat 64 i) (.inr (.discard, Iris.toAgree ⟨bs[i]'hi⟩)) (by
    dsimp only [fragPtsToCore]; simp [hlen, hsub, hi])
  obtain ⟨_, b, hag, hnlf, hr8, hperm⟩ := hcell
  have hbeq : b = bs[i]'hi := congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag.symm)
  subst hbeq
  exact ⟨hperm, hnlf, hr8⟩

theorem tpidrOwn_sound {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {dq : Iris.DFrac} {tp : BitVec 64}
    (hp : GroundHoldsAtRawCore V DivW s h (ownFragCore V DivW (fragTpidrCore dq tp))) :
    V.stateTpidr s = tp := by
  have hrel := machineRelPropCore_of_ownFrag hp
  exact (congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hrel.2.1.2)).symm

theorem tpidrOwn_full_holdsAt {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {s : State}
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s))
    (hsig : SigStateInvCore (V.stateOs s))
    (hinv : V.stateInv s := by trivial) :
    GroundHoldsAtRawCore V DivW s GroundHeap.empty
      (ownFragCore V DivW (fragTpidrCore (.own 1) (V.stateTpidr s))) := by
  have hrel : MachineRelPropCore V s (fragTpidrCore (.own 1) (V.stateTpidr s)) := by
    refine ⟨trivial, ⟨Iris.DFrac.valid_own_one, rfl⟩,
      (fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
      (fun _ _ h => nomatch h), trivial, Nat.zero_le _, fdsRel_unit (V.stateOs s).fs, Nat.zero_le _,
      trivial, trivial, trivial, trivial, ?_, trivial, trivial, (fun _ h => nomatch h),
      trivial, trivial, (fun _ h => nomatch h), icacheRelCore_unit V s, (fun _ => trivial)⟩
    exact ⟨.gib64, fun g' _ => by cases g' <;> exact VaPool.empty_unit, Or.inl VaPool.empty_unit⟩
  refine ⟨fragTpidrCore (.own 1) (V.stateTpidr s), Iris.UORA.unit, Iris.UORA.unit_valid.validN,
    hva, hsig, hinv, rfl, rfl, rfl, hwMonRel_unit V s, hrel, ?_, Iris.ORA.ordN_refl _⟩
  exact GroundHeap.ext (funext fun _ => rfl) (funext fun _ => rfl) (funext fun _ => funext fun _ => rfl)

/-- Mint full physical-memory budget and initial VA-slot credits for state `s` on the empty
    ground heap (`GroundHeap.empty`). -/
theorem physMem_vaSlotsAt_holdsAt {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (g : VaGranularity) {s : State}
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s))
    (hsig : SigStateInvCore (V.stateOs s))
    (hinv : V.stateInv s := by trivial) :
    GroundHoldsAtRawCore V DivW s GroundHeap.empty
      iprop(ownFragCore V DivW (fragPhysMemCore (V.stateOs s).physMemAvail) ∗
            ownFragCore V DivW (fragVaSlotsAtCore g (freeVaSlotsAtCore V.vaCfg g (V.stateMem s)))) := by
  let f : MachineFragCore Regs LinuxUR :=
    fragPhysMemCore (V.stateOs s).physMemAvail •
      fragVaSlotsAtCore g (freeVaSlotsAtCore V.vaCfg g (V.stateMem s))
  have hrel : MachineRelPropCore V s f := by
    refine ⟨trivial, trivial,
      (fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
      (fun _ _ h => nomatch h), trivial, ?_,
      fdsRel_op_left_no_fs rfl rfl rfl rfl rfl rfl
        (fdsRel_of_fs_fields_eq rfl rfl rfl rfl rfl rfl (fdsRel_unit (V.stateOs s).fs)),
      Nat.zero_le _,
      trivial, trivial, trivial, trivial, ?_, trivial, trivial, (fun _ h => nomatch h),
      trivial, trivial, (fun _ h => nomatch h), icacheRelCore_unit V s, (fun _ => trivial)⟩
    · change (V.stateOs s).physMemAvail + 0 ≤ (V.stateOs s).physMemAvail
      exact Nat.le_refl _
    · have hva_eq : f.vaSlots = VaAccount.ofPool g { val := freeVaSlotsAtCore V.vaCfg g (V.stateMem s) } := by
        cases g <;> (change ({} : VaAccount) • _ = _; exact Iris.UORA.unit_left_id)
      rw [hva_eq]
      exact vaSlotsRelCore_freeVaSlots_at V.vaCfg g (V.stateMem s)
  refine ⟨f, Iris.UORA.unit, Iris.UORA.unit_valid.validN, hva, hsig, hinv, rfl, rfl, rfl, hwMonRel_unit V s, hrel, ?_, ?_⟩
  · exact GroundHeap.ext (funext fun _ => rfl) (funext fun _ => rfl) (funext fun _ => funext fun _ => rfl)
  · rw [← ownFragCore_op V DivW]
    exact Iris.ORA.ordN_refl _

/-- Eliminate `bupd` from any valid initial fragment `f0` into a `GroundHoldsAtRawCore` witness. -/
theorem of_frag_bupd {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s0 : State} {f0 : MachineFragCore Regs LinuxUR} {rb : Regs}
    {P : Iris.UPred (WorldURCore V DivW)} (hns : NoStopUPredCore V DivW P)
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s0))
    (hsig : SigStateInvCore (V.stateOs s0))
    (hrel0 : MachineRelPropCore V s0 f0)
    (hupd : ownFragCore V DivW f0 ⊢ |==> iprop(ownFragCore V DivW (fragRegsCore rb) ∗ P))
    (hinv : V.stateInv s0 := by trivial)
    (hmon0 : ✓ f0.exclMon := by first | assumption | trivial)
    (hhw0 : HwMonRel V s0 f0.hwMon := by first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    rb = V.stateRegs s0 ∧
      ∃ h, h.Matches (V.stateMem s0) ∧ GroundHoldsAtRawCore V DivW s0 h P := by
  let mon0 : Bool :=
    match f0.exclMon with
    | some (.excl ⟨some b⟩) => b
    | _ => false
  have hmon0_rel : ExclMonOptRel mon0 f0.exclMon := by
    dsimp only [mon0]
    cases h : f0.exclMon with
    | none => trivial
    | some e =>
      cases e with
      | excl v =>
        cases hv : v.val with
        | none => cases v; cases hv; trivial
        | some b => cases v; cases hv; rfl
      | invalid => rw [h] at hmon0; exact False.elim hmon0
  let x0 : WorldURCore V DivW :=
    (◯V f0, ((Iris.UORA.unit : StopTraceURCore State DivW), Iris.UORA.unit))
  let xf : WorldURCore V DivW :=
    (authStateMonCore V mon0 s0, ((Iris.UORA.unit : StopTraceURCore State DivW), Iris.UORA.unit))
  have hv0 : ✓{0} x0 :=
    worldURCore_validN_of_rel_ghost V DivW hva hsig hrel0 Iris.UORA.unit_valid.validN hinv hmon0 hhw0
  have hvf : ✓{0} (x0 • xf) := by
    refine ⟨?_, ⟨Iris.UORA.unit_valid.validN, Iris.UORA.unit_valid.validN⟩⟩
    rw [Iris.ORA.comm]
    exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore V) (n := 0)).mpr ⟨hva, hsig, hinv, hrel0, hmon0_rel, hhw0⟩
  have hown0 : ownFragCore V DivW f0 0 ⟨x0, hv0⟩ := Iris.ORA.ordN_refl _
  have hbupd := hupd 0 ⟨x0, hv0⟩ hown0
  rcases hbupd 0 xf (Nat.le_refl 0) hvf with ⟨y, hvy, w1, w2, hord, hinc_ord, hP⟩
  obtain ⟨r0, hdist⟩ := Iris.OrdIncN.ordN_incN hord
  obtain ⟨r1, hinc⟩ := Iris.OrdIncN.ordN_incN hinc_ord
  let r := r1 • r0
  have heq : y = machineFragWorldCore V DivW (fragRegsCore rb) • (r • w2) := by
    have h1 := Iris.OFE.Discrete.discrete_0 hdist
    have h2 := Iris.OFE.Discrete.discrete_0 hinc
    dsimp only [r] at h1 h2 ⊢
    rw [h1, h2]
    ac_rfl
  rcases h_rw2 : r • w2 with ⟨mr, str, gr⟩
  have hvy_op : ✓{0} ((machineFragWorldCore V DivW (fragRegsCore rb) • (mr, (str, gr))) • xf) := by
    rw [← h_rw2, ← heq]; exact hvy
  have hmr_v : ✓{0} (((◯V (fragRegsCore rb) : MachineURCore V) • mr) • authStateMonCore V mon0 s0) := hvy_op.1
  rcases mr with ⟨ma, f2⟩
  have hma_none : ma = none := by
    cases ma with
    | none => rfl
    | some pa =>
      rcases pa with ⟨dq, ag⟩
      have hcomm : ✓{0} (Iris.ORA.op
          (Iris.ORA.op (◯V (fragRegsCore rb) : MachineURCore V)
            (Iris.View.mk (some (dq, ag)) f2 : MachineURCore V))
          (authStateMonCore V mon0 s0)) := hmr_v
      dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op, authStateMonCore,
        authStateOomMonCore, Iris.optionOp] at hcomm
      exact False.elim (dfrac_not_validN_op_own_one dq hcomm.1)
  subst hma_none
  have hauth_rel : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s0) ∧
      SigStateInvCore (V.stateOs s0) ∧
      V.stateInv s0 ∧
      MachineRelPropCore V s0 (fragRegsCore rb • f2) ∧
      ExclMonOptRel mon0 (fragRegsCore rb • f2).exclMon ∧
      HwMonRel V s0 (fragRegsCore rb • f2).hwMon := by
    have hcomm : ✓{0} (Iris.ORA.op (authStateMonCore V mon0 s0) (◯V (fragRegsCore rb • f2))) :=
      Iris.ORA.comm (x := (◯V (fragRegsCore rb • f2) : MachineURCore V)) (y := authStateMonCore V mon0 s0) ▸ hmr_v
    exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore V) (n := 0)).mp hcomm
  have hrel_op : MachineRelPropCore V s0 (fragRegsCore rb • f2) := hauth_rel.2.2.2.1
  have hmon_f2 : f2.exclMon = none :=
    (exclMonOptRel_op_some_frame_none hauth_rel.2.2.2.2.1).1
  have hhw_all : HwMonRel V s0 ((fragRegsCore rb).hwMon • f2.hwMon) := hauth_rel.2.2.2.2.2
  have hhw_mon_f2 : f2.hwMon.exclMonAddr = none :=
    (exclMonAddrRel_op_some_frame_none hhw_all.1).1
  have hhw_f2 : HwMonRel V s0 f2.hwMon :=
    hwMonRel_mono_left V (Iris.ORA.comm (x := (fragRegsCore rb).hwMon) (y := f2.hwMon) ▸ hhw_all)
  have hregs_f2 : f2.regs = none := by
    cases hrf : f2.regs with
    | none => rfl
    | some e =>
      have h1 := hrel_op.1
      change ExclOptRel _ (Iris.ORA.op (some (Iris.Excl.excl ⟨rb⟩)) f2.regs) at h1
      rw [hrf] at h1; exact False.elim h1
  have hrb_eq : rb = V.stateRegs s0 := by
    have h1 := hrel_op.1
    change ExclOptRel _ (Iris.ORA.op (some (Iris.Excl.excl ⟨rb⟩)) f2.regs) at h1
    rw [hregs_f2, opt_op_none_id] at h1
    exact h1.symm
  have hrel2 : MachineRelPropCore V s0 f2 :=
    machineRelPropCore_mono V hrel_op ⟨fragRegsCore rb, Iris.ORA.comm⟩
  have hgr_v : ✓{0} gr := by
    have hg_tot : ✓{0} (Iris.ORA.op (Iris.ORA.op (Iris.UORA.unit : GhostUR) gr) Iris.UORA.unit) :=
      hvy_op.2.2
    rw [Iris.UORA.unit_left_id, ucmra_unit_right_id] at hg_tot
    exact hg_tot
  have hvy_rw2 : ✓{0} ((◯V f2 : MachineURCore V), (str, gr)) :=
    cmra_validN_op_right (Iris.ORA.validN_op_left hvy_op)
  have hP_rw2 : P 0 ⟨((◯V f2 : MachineURCore V), (str, gr)), hvy_rw2⟩ :=
    Iris.UPred.mono P hP (Iris.IncOrd.incN_ordN ⟨r, Iris.OFE.Dist.of_eq (h_rw2.symm.trans Iris.ORA.comm)⟩) (Nat.le_refl 0)
  have hP_clean : P 0 ⟨((◯V f2 : MachineURCore V), ((Iris.UORA.unit : StopTraceURCore State DivW), gr)),
      worldURCore_validN_of_rel_ghost V DivW hva hsig hrel2 hgr_v hinv (by rw [hmon_f2]; trivial) hhw_f2⟩ :=
    hns 0 _ hvy_rw2 hP_rw2
  exact ⟨hrb_eq, extractGroundHeapCore (V.stateMem s0) f2 gr,
    extractGroundHeapCore_matches V hrel2 hgr_v,
    f2, gr, hgr_v, hva, hsig, hinv, hregs_f2, hmon_f2, hhw_mon_f2, hhw_f2, hrel2, rfl, hP_clean⟩

end GroundHoldsAtRawCore

/-! ## Raw Exact-Fragment Helpers for Ground Construction -/

theorem groundPhysFragCore_fragPtsTo_full {Regs : Type} (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64) :
    groundPhysFragCore (Regs := Regs) (fun a =>
      if h : (a - addr).toNat < bs.length then some (.rw (bs[(a - addr).toNat]'h)) else none) =
      fragPtsToCore addr (.own 1) bs := by
  refine MachineFragCore.extLinux rfl rfl ?_ (funext fun _ => rfl) (funext fun _ => rfl)
    rfl rfl (funext fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  funext a
  dsimp only [groundPhysFragCore, fragPtsToCore]
  simp only [hlen, ↓reduceIte]
  split <;> rfl

theorem groundPhysFragCore_fragPtsTo_discarded {Regs : Type} (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64) :
    groundPhysFragCore (Regs := Regs) (fun a =>
      if h : (a - addr).toNat < bs.length then some (.ro (bs[(a - addr).toNat]'h)) else none) =
      fragPtsToCore addr .discard bs := by
  refine MachineFragCore.extLinux rfl rfl ?_ (funext fun _ => rfl) (funext fun _ => rfl)
    rfl rfl (funext fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  funext a
  dsimp only [groundPhysFragCore, fragPtsToCore]
  simp only [hlen, ↓reduceIte]
  split <;> rfl

theorem groundPhysFragCore_fragProtNone {Regs : Type} (addr : BitVec 64) (len : Nat)
    (hlen : len ≤ 2 ^ 64) :
    groundPhysFragCore (Regs := Regs) (fun a => if (a - addr).toNat < len then some .protNone else none) =
      fragProtNoneCore addr len := by
  refine MachineFragCore.extLinux rfl rfl ?_ (funext fun _ => rfl) (funext fun _ => rfl)
    rfl rfl (funext fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  funext a
  dsimp only [groundPhysFragCore, fragProtNoneCore]
  simp only [hlen, ↓reduceIte]
  split <;> rfl

theorem groundPhysFragCore_fragLazyFree {Regs : Type} (addr : BitVec 64) (len : Nat)
    (hlen : len ≤ 2 ^ 64) :
    groundPhysFragCore (Regs := Regs) (fun a => if (a - addr).toNat < len then some .lazy else none) =
      fragLazyFreeCore addr len := by
  refine MachineFragCore.extLinux rfl rfl ?_ (funext fun _ => rfl) (funext fun _ => rfl)
    rfl rfl (funext fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  funext a
  dsimp only [groundPhysFragCore, fragLazyFreeCore]
  simp only [hlen, ↓reduceIte]
  split <;> rfl

theorem groundGhostUR_singletonFrag (γ k : Nat) (bs : List (BitVec 8)) :
    let h : GroundHeap := { frag := fun γ' k' => if γ' = γ ∧ k' = k then some bs else none }
    have hv : h.GhostValid :=
      ⟨⟨γ + 1, fun γ' hγ' => ⟨rfl, fun k' => by simp [h]; omega⟩⟩,
       fun γ' => ⟨k + 1, fun k' hk' => by simp [h]; omega⟩,
       fun _ _ _ _ ha => nomatch ha⟩
    groundGhostUR h hv =
      ghostSingleton .authNatMap γ
        (Iris.View.Frag (Iris.GenMap.singleton k ((.own 1 : Iris.DFrac), Iris.toAgree ⟨bs⟩))) := by
  intro h hv
  funext s
  cases s with
  | exclNat | exclBytes | agreeBytes | dfracNat | dfracBytes =>
    rfl
  | authNatMap =>
    apply Iris.GenMap.ext; funext γ'
    rw [ghostSingleton_authNatMap_car]
    by_cases hγ : γ' = γ
    · subst hγ
      have hne : ¬ (h.auth γ' = none ∧ ∀ k', h.frag γ' k' = none) := fun hc => by
        have := hc.2 k; simp [h] at this
      rw [groundGhostUR_authNatMap_car_some hne, Iris.GenMap.singleton_map_in]
      congr 1
      dsimp only [groundNatMapView, Iris.View.Frag]
      change Iris.View.mk none _ = Iris.View.mk none _
      congr 1
      apply Iris.GenMap.ext; funext k'
      by_cases hk : k' = k
      · subst hk; simp [h, Iris.GenMap.singleton_map_in]
      · simp [h, hk, Iris.GenMap.singleton_map_none hk]
    · have he : h.auth γ' = none ∧ ∀ k', h.frag γ' k' = none :=
        ⟨rfl, fun k' => by simp [h, hγ]⟩
      rw [groundGhostUR_authNatMap_car_none he, Iris.GenMap.singleton_map_none hγ]

theorem groundGhostUR_singletonAuth (γ : Nat) (m : Nat → Option (List (BitVec 8))) :
    let h : GroundHeap := { auth := fun γ' => if γ' = γ then some m else none }
    have hv : h.GhostValid :=
      ⟨⟨γ + 1, fun γ' hγ' => ⟨by simp [h]; omega, fun _ => rfl⟩⟩,
       fun _ => ⟨0, fun _ _ => rfl⟩,
       fun _ _ _ _ _ hf => nomatch hf⟩
    groundGhostUR h hv =
      ghostSingleton .authNatMap γ (Iris.View.Auth (.own 1) ⟨m⟩) := by
  intro h hv
  funext s
  cases s with
  | exclNat | exclBytes | agreeBytes | dfracNat | dfracBytes =>
    rfl
  | authNatMap =>
    apply Iris.GenMap.ext; funext γ'
    rw [ghostSingleton_authNatMap_car]
    by_cases hγ : γ' = γ
    · subst hγ
      have hne : ¬ (h.auth γ' = none ∧ ∀ k', h.frag γ' k' = none) := fun hc => by
        have := hc.1; simp [h] at this
      rw [groundGhostUR_authNatMap_car_some hne, Iris.GenMap.singleton_map_in]
      congr 1
      dsimp only [groundNatMapView, Iris.View.Auth]
      change Iris.View.mk _ _ = Iris.View.mk _ _
      congr 1
      · simp [h]
    · have he : h.auth γ' = none ∧ ∀ k', h.frag γ' k' = none :=
        ⟨by simp [h, hγ], fun _ => rfl⟩
      rw [groundGhostUR_authNatMap_car_none he, Iris.GenMap.singleton_map_none hγ]

/-! ## World-Level Helpers for Ground Adequacy (Model-Independent) -/

/-- Exclusive-monitor-aware step-0 world extraction for a ground continuation over any
    `LinuxCpuView State Regs` and program-counter projection `statePc : State → BitVec 64`. -/
theorem ground_continuation_extract_mon_core {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (statePc : State → BitVec 64)
    {h_frame : GroundHeap} {hm_frame_ghost : h_frame.GhostValid}
    {P_reg : BitVec 64 → Regs → Prop}
    {R_post : BitVec 64 → Regs → Iris.UPred (WorldURCore V DivW)}
    (hns : ∀ pc' rb', NoStopUPredCore V DivW (R_post pc' rb'))
    {pc' : BitVec 64} {box : DiscreteVal (StopPredMonCore State)} {horizon : Option Nat}
    {tr : List State} {mon : Bool} {sf : State} :
    let onStop : State → Prop := fun st =>
      ∃ h_post : GroundHeap,
        P_reg (statePc st) (V.stateRegs st) ∧
        h_post.Disjoint h_frame ∧
        (h_post.union h_frame).Matches (V.stateMem st) ∧
        GroundHoldsAtRawCore V DivW st h_post (R_post (statePc st) (V.stateRegs st))
    iprop((((ownStopAllowedCore V DivW onStop ∗
          UPred.ownM (groundWorldCore V DivW h_frame hm_frame_ghost)) ∗
        (∃ rb', ⌜P_reg pc' rb'⌝ ∗ ownFragCore V DivW (fragRegsCore rb') ∗ R_post pc' rb')) ∗
        ⌜V.stateStatus sf = .Running ∧ statePc sf = pc' ∧ tr.getLast? = some sf⌝) ∗
        (StateInterpCore V DivW sf ∗ StopTraceInterpHMonCore V DivW box.val horizon tr)) ⊢
      (⌜V.stateStatus sf = .Running ∧ box.val mon tr sf⌝ : Iris.UPred (WorldURCore V DivW)) := by
  intro onStop n ⟨w, hw⟩ hsat
  have hw0_valid : ✓{0} w := Iris.ORA.validN_of_le (Nat.zero_le n) hw
  have hsat0 :
      iprop((((ownStopAllowedCore V DivW onStop ∗
            UPred.ownM (groundWorldCore V DivW h_frame hm_frame_ghost)) ∗
          (∃ rb', ⌜P_reg pc' rb'⌝ ∗ ownFragCore V DivW (fragRegsCore rb') ∗ R_post pc' rb')) ∗
          ⌜V.stateStatus sf = .Running ∧ statePc sf = pc' ∧ tr.getLast? = some sf⌝) ∗
          (StateInterpCore V DivW sf ∗ StopTraceInterpHMonCore V DivW box.val horizon tr)) 0 ⟨w, hw0_valid⟩ :=
    Iris.UPred.mono _ hsat (Iris.ORA.ordN_refl w) (Nat.zero_le n)
  rcases hsat0 with ⟨wA, wSI, hdw_ord, hA, hSI⟩
  rcases hA with ⟨wB, wPure, hdwA_ord, hB, hrun_pc⟩
  rcases hrun_pc with ⟨hsf_run, hsf_pc, _⟩
  rcases hB with ⟨wCF, wPost, hdwB_ord, hCF, Qpost, ⟨rb', hQpost⟩, hPost⟩
  subst hQpost
  rcases hCF with ⟨wStop, wFr, hdwCF_ord, hincStop_ord, hincFr_ord⟩
  rcases hPost with ⟨wPReg, wRegPost, hdwPost_ord, hPreg, hRegPost⟩
  rcases hRegPost with ⟨wRegs, wRPost, hdwRP_ord, hincRegs_ord, hRPost⟩
  rcases hSI with ⟨wState, wTrace, hdwSI_ord, hincState_ord, hincTrace_ord⟩
  obtain ⟨r0, hdw⟩ := Iris.OrdIncN.ordN_incN hdw_ord
  obtain ⟨r1, hdwA⟩ := Iris.OrdIncN.ordN_incN hdwA_ord
  obtain ⟨r2, hdwB⟩ := Iris.OrdIncN.ordN_incN hdwB_ord
  obtain ⟨r3, hdwCF⟩ := Iris.OrdIncN.ordN_incN hdwCF_ord
  obtain ⟨r4, hdwPost⟩ := Iris.OrdIncN.ordN_incN hdwPost_ord
  obtain ⟨r5, hdwRP⟩ := Iris.OrdIncN.ordN_incN hdwRP_ord
  obtain ⟨r6, hdwSI⟩ := Iris.OrdIncN.ordN_incN hdwSI_ord
  obtain ⟨rStop, hincStop⟩ := Iris.OrdIncN.ordN_incN hincStop_ord
  obtain ⟨rFr, hincFr⟩ := Iris.OrdIncN.ordN_incN hincFr_ord
  obtain ⟨rRegs, hincRegs⟩ := Iris.OrdIncN.ordN_incN hincRegs_ord
  obtain ⟨rState, hincState⟩ := Iris.OrdIncN.ordN_incN hincState_ord
  obtain ⟨rTrace, hincTrace⟩ := Iris.OrdIncN.ordN_incN hincTrace_ord
  let rRest : WorldURCore V DivW :=
    Iris.ORA.op r0 (Iris.ORA.op r1 (Iris.ORA.op r2 (Iris.ORA.op r3 (Iris.ORA.op r4
      (Iris.ORA.op r5 (Iris.ORA.op r6 (Iris.ORA.op rState (Iris.ORA.op rTrace
        (Iris.ORA.op rStop (Iris.ORA.op rFr (Iris.ORA.op rRegs (Iris.ORA.op wPure wPReg))))))))))))
  have hw_eq : w =
      Iris.ORA.op (authStateCore V sf, (authStopTraceHMonCore box.val horizon tr, (Iris.UORA.unit : GhostUR)))
        (Iris.ORA.op (Iris.UORA.unit, (fragStopAllowedCore onStop, (Iris.UORA.unit : GhostUR)))
          (Iris.ORA.op (groundWorldCore V DivW h_frame hm_frame_ghost)
            (Iris.ORA.op (machineFragWorldCore V DivW (fragRegsCore rb'))
              (Iris.ORA.op wRPost rRest)))) := by
    have e0 := Iris.OFE.Discrete.discrete_0 hdw
    have e1 := Iris.OFE.Discrete.discrete_0 hdwA
    have e2 := Iris.OFE.Discrete.discrete_0 hdwB
    have e3 := Iris.OFE.Discrete.discrete_0 hdwCF
    have e4 := Iris.OFE.Discrete.discrete_0 hdwPost
    have e5 := Iris.OFE.Discrete.discrete_0 hdwRP
    have e6 := Iris.OFE.Discrete.discrete_0 hdwSI
    have e7 := Iris.OFE.Discrete.discrete_0 hincState
    have e8 := Iris.OFE.Discrete.discrete_0 hincTrace
    have e9 := Iris.OFE.Discrete.discrete_0 hincStop
    have e10 := Iris.OFE.Discrete.discrete_0 hincFr
    have e11 := Iris.OFE.Discrete.discrete_0 hincRegs
    dsimp only at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
    have hsi_eq :
        (authStateCore V sf, (authStopTraceHMonCore box.val horizon tr, (Iris.UORA.unit : GhostUR))) =
        Iris.ORA.op
          (authStateCore V sf, ((Iris.UORA.unit : StopTraceURCore State DivW), (Iris.UORA.unit : GhostUR)))
          ((Iris.UORA.unit : MachineURCore V), (authStopTraceHMonCore box.val horizon tr, (Iris.UORA.unit : GhostUR))) :=
      Prod.ext ucmra_unit_right_id.symm
        (Prod.ext Iris.UORA.unit_left_id.symm Iris.UORA.unit_left_id.symm)
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, hsi_eq]
    dsimp only [rRest, StateInterpCore, StopTraceInterpHMonCore, ownStopAllowedCore, ownStopTraceCore,
      ownStopTraceMonCore, ownFragCore, stopTraceWorldCore, fragStopAllowedCore, fragStopTraceCore]
    ac_rfl
  have hw0 : ✓{0} w := hw0_valid
  rw [hw_eq] at hw0
  have hstop_v : ✓{0} (Iris.ORA.op (authStopTraceHMonCore (DivW := DivW) box.val horizon tr)
      (fragStopAllowedCore onStop)) := by
    have hv_st : ✓{0} (Iris.ORA.op (authStopTraceHMonCore (DivW := DivW) box.val horizon tr)
        (Iris.ORA.op (fragStopAllowedCore onStop)
          (Iris.ORA.op (groundWorldCore V DivW h_frame hm_frame_ghost).2.1
            (Iris.ORA.op (machineFragWorldCore V DivW (fragRegsCore rb')).2.1
              (Iris.ORA.op wRPost.2.1 rRest.2.1))))) := hw0.2.1
    exact Iris.ORA.validN_op_left
      (Iris.ORA.assoc (x := authStopTraceHMonCore (DivW := DivW) box.val horizon tr)
        (y := fragStopAllowedCore onStop) ▸ hv_st)
  have hbox_eq : box.val = fun _ _ st => onStop st := by
    have hrel_st := (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State DivW) (n := 0)).mp hstop_v
    have hag := hrel_st.1 (Iris.toAgree (DiscreteVal.mk (Sum.inl (fun (_ : Bool) (_ : List State) (st : State) => onStop st) : Sum (StopPredMonCore State) (Bool → State → Prop)))) rfl
    have heq : Sum.inl box.val = (Sum.inl (fun (_ : Bool) (_ : List State) (st : State) => onStop st) : Sum (StopPredMonCore State) (Bool → State → Prop)) :=
      congrArg DiscreteVal.val (Iris.toAgree.inj hag.symm)
    injection heq
  rcases wRPost with ⟨mPost, stPost, gPost⟩
  have hm_tot : ✓{0} (Iris.ORA.op (authStateCore V sf)
      (Iris.ORA.op (◯V (groundPhysFragCore h_frame.phys) : MachineURCore V)
        (Iris.ORA.op (◯V (fragRegsCore rb') : MachineURCore V) mPost))) := by
    have hv_m : ✓{0} (Iris.ORA.op (authStateCore V sf)
        (Iris.ORA.op (Iris.UORA.unit : MachineURCore V)
          (Iris.ORA.op (◯V (groundPhysFragCore h_frame.phys) : MachineURCore V)
            (Iris.ORA.op (◯V (fragRegsCore rb') : MachineURCore V)
              (Iris.ORA.op mPost rRest.1))))) := hw0.1
    rw [Iris.UORA.unit_left_id] at hv_m
    have hunit_m :
        Iris.ORA.op (authStateCore V sf)
          (Iris.ORA.op (◯V (groundPhysFragCore h_frame.phys) : MachineURCore V)
            (Iris.ORA.op (◯V (fragRegsCore rb') : MachineURCore V)
              (Iris.ORA.op mPost rRest.1))) =
        Iris.ORA.op
          (Iris.ORA.op (authStateCore V sf)
            (Iris.ORA.op (◯V (groundPhysFragCore h_frame.phys) : MachineURCore V)
              (Iris.ORA.op (◯V (fragRegsCore rb') : MachineURCore V) mPost)))
          rRest.1 := by ac_rfl
    exact Iris.ORA.validN_op_left (hunit_m ▸ hv_m)
  rcases mPost with ⟨maPost, fPost⟩
  have hmaPost_none : maPost = none := by
    cases maPost with
    | none => rfl
    | some pa =>
      rcases pa with ⟨dq, _⟩
      dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op, authStateCore, Iris.optionOp] at hm_tot
      exact False.elim (dfrac_not_validN_own_one_op dq hm_tot.1)
  subst hmaPost_none
  have hmach : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem sf) ∧
      SigStateInvCore (V.stateOs sf) ∧
      V.stateInv sf ∧
      MachineRelPropCore V sf
        (Iris.ORA.op (groundPhysFragCore h_frame.phys) (Iris.ORA.op (fragRegsCore rb') fPost)) ∧
      ExclMonOptRel false
        (Iris.ORA.op (groundPhysFragCore h_frame.phys) (Iris.ORA.op (fragRegsCore rb') fPost)).exclMon ∧
      HwMonRel V sf
        (Iris.ORA.op (groundPhysFragCore h_frame.phys) (Iris.ORA.op (fragRegsCore rb') fPost)).hwMon :=
    (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore V) (n := 0)).mp hm_tot
  obtain ⟨hsf_va, hsf_sig, hsf_inv, hrel_all, hmon_all, hhw_all⟩ := hmach
  have hmon_post : fPost.exclMon = none := by
    change ExclMonOptRel false
      (Iris.ORA.op (none : Option (Iris.Excl (DiscreteVal (Option Bool))))
        (Iris.ORA.op (some (Iris.Excl.excl ⟨none⟩)) fPost.exclMon)) at hmon_all
    rw [opt_none_op_id] at hmon_all
    exact (exclMonOptRel_op_some_frame_none hmon_all).1
  have hhw_regs_post : HwMonRel V sf ((fragRegsCore rb').hwMon • fPost.hwMon) :=
    Iris.UORA.unit_left_id (x := (fragRegsCore rb').hwMon • fPost.hwMon) ▸ hhw_all
  have hhw_mon_post : fPost.hwMon.exclMonAddr = none :=
    (exclMonAddrRel_op_some_frame_none hhw_regs_post.1).1
  have hhw_post : HwMonRel V sf fPost.hwMon :=
    hwMonRel_mono_left V (Iris.ORA.comm (x := (fragRegsCore rb').hwMon) (y := fPost.hwMon) ▸ hhw_regs_post)
  have hrel_regs_post : MachineRelPropCore V sf (Iris.ORA.op (fragRegsCore rb') fPost) :=
    machineRelPropCore_mono V hrel_all ⟨groundPhysFragCore h_frame.phys, Iris.ORA.comm⟩
  have hregs_post : fPost.regs = none := by
    cases hrf : fPost.regs with
    | none => rfl
    | some e =>
      have h1 := hrel_regs_post.1
      change ExclOptRel _ (Iris.ORA.op (some (Iris.Excl.excl ⟨rb'⟩)) fPost.regs) at h1
      rw [hrf] at h1; exact False.elim h1
  have hrb'_eq : rb' = V.stateRegs sf := by
    have h1 := hrel_regs_post.1
    change ExclOptRel _ (Iris.ORA.op (some (Iris.Excl.excl ⟨rb'⟩)) fPost.regs) at h1
    rw [hregs_post, opt_op_none_id] at h1; exact h1.symm
  have hrel_post_fr : MachineRelPropCore V sf (Iris.ORA.op fPost (groundPhysFragCore h_frame.phys)) :=
    machineRelPropCore_mono V hrel_all ⟨fragRegsCore rb', by ac_rfl⟩
  have hrel_post : MachineRelPropCore V sf fPost :=
    machineRelPropCore_mono V hrel_post_fr ⟨groundPhysFragCore h_frame.phys, rfl⟩
  have hg_post_fr : ✓{0} (gPost • groundGhostUR h_frame hm_frame_ghost) := by
    have hv_g : ✓{0} (Iris.ORA.op (Iris.UORA.unit : GhostUR)
        (Iris.ORA.op (Iris.UORA.unit : GhostUR)
          (Iris.ORA.op (groundGhostUR h_frame hm_frame_ghost)
            (Iris.ORA.op (Iris.UORA.unit : GhostUR)
              (Iris.ORA.op gPost rRest.2.2))))) := hw0.2.2
    rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id] at hv_g
    have heq_g :
        Iris.ORA.op (groundGhostUR h_frame hm_frame_ghost) (Iris.ORA.op gPost rRest.2.2) =
        Iris.ORA.op (Iris.ORA.op gPost (groundGhostUR h_frame hm_frame_ghost)) rRest.2.2 := by ac_rfl
    exact Iris.ORA.validN_op_left (heq_g ▸ hv_g)
  have hg_post : ✓{0} gPost := Iris.ORA.validN_op_left hg_post_fr
  have hwRPost_v : ✓{0} ((◯V fPost : MachineURCore V), (stPost, gPost)) := by
    have hperm :
        Iris.ORA.op (authStateCore V sf, (authStopTraceHMonCore box.val horizon tr, (Iris.UORA.unit : GhostUR)))
          (Iris.ORA.op (Iris.UORA.unit, (fragStopAllowedCore onStop, (Iris.UORA.unit : GhostUR)))
            (Iris.ORA.op (groundWorldCore V DivW h_frame hm_frame_ghost)
              (Iris.ORA.op (machineFragWorldCore V DivW (fragRegsCore rb'))
                (Iris.ORA.op ((◯V fPost : MachineURCore V), (stPost, gPost)) rRest)))) =
        Iris.ORA.op ((◯V fPost : MachineURCore V), (stPost, gPost))
          (Iris.ORA.op (authStateCore V sf, (authStopTraceHMonCore box.val horizon tr, (Iris.UORA.unit : GhostUR)))
            (Iris.ORA.op (Iris.UORA.unit, (fragStopAllowedCore onStop, (Iris.UORA.unit : GhostUR)))
              (Iris.ORA.op (groundWorldCore V DivW h_frame hm_frame_ghost)
                (Iris.ORA.op (machineFragWorldCore V DivW (fragRegsCore rb')) rRest)))) := by ac_rfl
    exact Iris.ORA.validN_op_left (hperm ▸ hw0)
  have hRPost_clean : R_post pc' rb' 0
      ⟨(◯V fPost, ((Iris.UORA.unit : StopTraceURCore State DivW), gPost)),
       worldURCore_validN_of_rel_ghost V DivW hsf_va hsf_sig hrel_post hg_post hsf_inv (by rw [hmon_post]; trivial) hhw_post⟩ :=
    hns pc' rb' 0 _ hwRPost_v hRPost
  let h_post : GroundHeap := extractGroundHeapCore (V.stateMem sf) fPost gPost
  have hd_post : h_post.Disjoint h_frame :=
    extractGroundHeapCore_disjoint_groundWorld V hrel_post_fr hg_post_fr
  have hm_post : h_post.Matches (V.stateMem sf) :=
    extractGroundHeapCore_matches V hrel_post hg_post
  have hm_frame_sf : h_frame.Matches (V.stateMem sf) := by
    have hrel_fr : MachineRelPropCore V sf (groundPhysFragCore h_frame.phys) :=
      machineRelPropCore_mono V hrel_post_fr ⟨fPost, Iris.ORA.comm⟩
    refine ⟨fun a c hc => ?_, hm_frame_ghost⟩
    have hcell := hrel_fr.2.2.1 a (groundCellToDataCell c) (by
      dsimp only [groundPhysFragCore]; rw [hc]; rfl)
    cases c with
    | rw b =>
      obtain ⟨_, b', hag, hnlf, hr8, hperm⟩ := hcell
      have : b' = b := congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag.symm)
      subst this; exact ⟨hr8, hperm, hnlf⟩
    | ro b =>
      obtain ⟨_, b', hag, hnlf, hr8, hperm⟩ := hcell
      have : b' = b := congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag.symm)
      subst this; exact ⟨hr8, hperm, hnlf⟩
    | protNone => exact hcell
    | lazy => exact hcell
  have hm_union_sf : (h_post.union h_frame).Matches (V.stateMem sf) :=
    GroundHeap.union_matches hd_post hm_post hm_frame_sf
  refine ⟨hsf_run, ?_⟩
  rw [hbox_eq]
  refine ⟨h_post, ?_, hd_post, hm_union_sf, ?_⟩
  · rw [hsf_pc, ← hrb'_eq]; exact hPreg
  · rw [hsf_pc, ← hrb'_eq]
    exact ⟨fPost, gPost, hg_post, hsf_va, hsf_sig, hsf_inv, hregs_post, hmon_post, hhw_mon_post, hhw_post, hrel_post, rfl, hRPost_clean⟩

/-- Step-0 world extraction for a ground continuation over any `LinuxCpuView State Regs` and
    program-counter projection `statePc : State → BitVec 64`. -/
theorem ground_continuation_extract_core {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (statePc : State → BitVec 64)
    {h_frame : GroundHeap} {hm_frame_ghost : h_frame.GhostValid}
    {P_reg : BitVec 64 → Regs → Prop}
    {R_post : BitVec 64 → Regs → Iris.UPred (WorldURCore V DivW)}
    (hns : ∀ pc' rb', NoStopUPredCore V DivW (R_post pc' rb'))
    {pc' : BitVec 64} {box : DiscreteVal (StopPredCore State)} {horizon : Option Nat}
    {tr : List State} {sf : State} :
    let onStop : State → Prop := fun st =>
      ∃ h_post : GroundHeap,
        P_reg (statePc st) (V.stateRegs st) ∧
        h_post.Disjoint h_frame ∧
        (h_post.union h_frame).Matches (V.stateMem st) ∧
        GroundHoldsAtRawCore V DivW st h_post (R_post (statePc st) (V.stateRegs st))
    iprop((((ownStopAllowedCore V DivW onStop ∗
          UPred.ownM (groundWorldCore V DivW h_frame hm_frame_ghost)) ∗
        (∃ rb', ⌜P_reg pc' rb'⌝ ∗ ownFragCore V DivW (fragRegsCore rb') ∗ R_post pc' rb')) ∗
        ⌜V.stateStatus sf = .Running ∧ statePc sf = pc' ∧ tr.getLast? = some sf⌝) ∗
        (StateInterpCore V DivW sf ∗ StopTraceInterpHCore V DivW box.val horizon tr)) ⊢
      (⌜V.stateStatus sf = .Running ∧ box.val tr sf⌝ : Iris.UPred (WorldURCore V DivW)) :=
  ground_continuation_extract_mon_core V DivW statePc hns (box := ⟨fun _ => box.val⟩) (mon := false)

/-- Construct an initial step-0 valid `WorldURCore V DivW` witnessing `StateInterpCore` and
    `StopTraceInterpCore` together with the frozen pool, entry registers, `P_pre`,
    `ownStopAllowedCore onStop`, and `groundWorldCore h_frame`. -/
theorem ground_initial_sat_core {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) {s0 : State}
    {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    {P_pre : Iris.UPred (WorldURCore V DivW)} {onStop : State → Prop}
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s0))
    (hsig : SigStateInvCore (V.stateOs s0))
    (hd : h_pre.Disjoint h_frame)
    (hm : (h_pre.union h_frame).Matches (V.stateMem s0))
    (hfrozen : ∀ a, frozenDom a = true →
      ((V.stateMem s0).perm a = some Perm.rx ∨ (V.stateMem s0).perm a = some Perm.ro) ∧
      (V.stateMem s0).isLazyFree a = false)
    (hpre : GroundHoldsAtRawCore V DivW s0 h_pre P_pre)
    (hicache : ∀ a, frozenDom a = true → (V.stateMem s0).perm a = some Perm.rx →
      5 ≤ V.stateIcacheRank s0 a := by intro _ _ _; exact Nat.le_refl 5) :
    ∃ (x0 : WorldURCore V DivW) (hv0 : ✓{0} x0),
      iprop((StateInterpCore V DivW s0 ∗ StopTraceInterpCore V DivW (fun _ st => onStop st) [s0]) ∗
        ((ownFragCore V DivW (frozenPoolFragCore (V.stateMem s0) frozenDom) ∗
          ownFragCore V DivW (fragRegsCore (V.stateRegs s0)) ∗ P_pre) ∗
         (ownStopAllowedCore V DivW onStop ∗
          UPred.ownM (groundWorldCore V DivW h_frame (GroundHeap.matches_union_right hd hm).2))))
        0 ⟨x0, hv0⟩ := by
  have hm_frame : h_frame.Matches (V.stateMem s0) := GroundHeap.matches_union_right hd hm
  obtain ⟨f_pre, g_pre, hvg_pre, _, _, hinv, hregs_pre, hmon_pre, hhw_mon_pre, hhw_pre, hrel_pre, hh_pre, hP_pre⟩ := hpre
  let f_pre_fr : MachineFragCore Regs LinuxUR := f_pre • groundPhysFragCore h_frame.phys
  have hrel_pre_fr : MachineRelPropCore V s0 f_pre_fr := by
    refine machineRelPropCore_op_groundPhys V hrel_pre hm_frame.1 (fun a => ?_)
    simpa [hh_pre, extractGroundHeapCore] using hd.1 a
  have hregs_pre_fr : f_pre_fr.regs = none := by
    change f_pre.regs • none = none; rw [hregs_pre]; rfl
  let f_regs_pre_fr : MachineFragCore Regs LinuxUR := fragRegsCore (V.stateRegs s0) • f_pre_fr
  have hrel_regs_pre_fr : MachineRelPropCore V s0 f_regs_pre_fr :=
    machineRelPropCore_op_regs V hregs_pre_fr hrel_pre_fr
  let f0 : MachineFragCore Regs LinuxUR := frozenPoolFragCore (V.stateMem s0) frozenDom • f_regs_pre_fr
  have hrel0 : MachineRelPropCore V s0 f0 :=
    machineRelPropCore_op_frozenPool V hrel_regs_pre_fr hfrozen hicache
  let g0 : GhostUR := g_pre • groundGhostUR h_frame hm_frame.2
  have hg0 : ✓{0} g0 :=
    ghostUR_validN_op_groundGhost hvg_pre hm_frame.2
      (fun γ => by simpa [hh_pre, extractGroundHeapCore] using hd.2.1 γ)
      (fun γ k => by simpa [hh_pre, extractGroundHeapCore] using hd.2.2.1 γ k)
      (fun γ mp k bs h => hd.2.2.2 γ mp k bs (by simpa [hh_pre, extractGroundHeapCore] using h))
  let onStopFull : StopPredCore State := fun _ st => onStop st
  let wSI : WorldURCore V DivW :=
    (authStateCore V s0, (authStopTraceCore onStopFull [s0], (Iris.UORA.unit : GhostUR)))
  let wPool : WorldURCore V DivW := machineFragWorldCore V DivW (frozenPoolFragCore (V.stateMem s0) frozenDom)
  let wRegs : WorldURCore V DivW := machineFragWorldCore V DivW (fragRegsCore (V.stateRegs s0))
  let wPre : WorldURCore V DivW := (◯V f_pre, ((Iris.UORA.unit : StopTraceURCore State DivW), g_pre))
  let wStop : WorldURCore V DivW := stopTraceWorldCore V DivW (fragStopAllowedCore onStop)
  let wFr : WorldURCore V DivW := groundWorldCore V DivW h_frame hm_frame.2
  let x0 : WorldURCore V DivW :=
    (Iris.ORA.op (authStateCore V s0) (◯V f0),
      (Iris.ORA.op (authStopTraceCore onStopFull [s0]) (fragStopAllowedCore onStop), g0))
  have hv0 : ✓{0} x0 := by
    refine ⟨?_, ⟨?_, hg0⟩⟩
    · refine (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore V) (n := 0)).mpr ⟨hva, hsig, hinv, hrel0, ?_, ?_⟩
      · change ExclMonOptRel false (none • (some (.excl ⟨none⟩) • (f_pre.exclMon • none)))
        rw [hmon_pre]; trivial
      · have hfr_hw : f_pre_fr.hwMon = f_pre.hwMon := ucmra_unit_right_id
        have hregs_hw : HwMonRel V s0 f_regs_pre_fr.hwMon :=
          hwMonRel_op_fragRegsCore V (hfr_hw ▸ hhw_mon_pre) (hfr_hw ▸ hhw_pre)
        exact Iris.UORA.unit_left_id (x := f_regs_pre_fr.hwMon).symm ▸ hregs_hw
    · refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State DivW) (n := 0)).mpr ⟨?_, ?_, ?_, EffFragCore.isErasedOnly_unit⟩
      · intro ag hag; injection hag with heq; subst heq; exact .rfl
      · intro _ h; exact nomatch h
      · intro _ _ h; exact nomatch h
  have hx0_eq : x0 = wSI • ((wPool • (wRegs • wPre)) • (wStop • wFr)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change Iris.ORA.op (authStateCore V s0) (◯V f0) =
        Iris.ORA.op (authStateCore V s0)
          (Iris.ORA.op
            (Iris.ORA.op (◯V (frozenPoolFragCore (V.stateMem s0) frozenDom))
              (Iris.ORA.op (◯V (fragRegsCore (V.stateRegs s0))) (◯V f_pre)))
            (Iris.ORA.op Iris.UORA.unit (◯V (groundPhysFragCore h_frame.phys))))
      rw [Iris.UORA.unit_left_id]
      congr 1
      change (◯V (frozenPoolFragCore (V.stateMem s0) frozenDom • (fragRegsCore (V.stateRegs s0) •
          (f_pre • groundPhysFragCore h_frame.phys))) : MachineURCore V) =
        ◯V ((frozenPoolFragCore (V.stateMem s0) frozenDom • (fragRegsCore (V.stateRegs s0) • f_pre)) •
          groundPhysFragCore h_frame.phys)
      congr 1
      rw [← Iris.ORA.assoc, ← Iris.ORA.assoc]
    · change Iris.ORA.op (authStopTraceCore (DivW := DivW) onStopFull [s0]) (fragStopAllowedCore onStop) =
        Iris.ORA.op (authStopTraceCore (DivW := DivW) onStopFull [s0])
          (Iris.ORA.op
            (Iris.ORA.op (Iris.UORA.unit : StopTraceURCore State DivW)
              (Iris.ORA.op Iris.UORA.unit Iris.UORA.unit))
            (Iris.ORA.op (fragStopAllowedCore onStop) Iris.UORA.unit))
      rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id,
          ucmra_unit_right_id]
    · change Iris.ORA.op g_pre (groundGhostUR h_frame hm_frame.2) =
        Iris.ORA.op (Iris.UORA.unit : GhostUR)
          (Iris.ORA.op
            (Iris.ORA.op Iris.UORA.unit (Iris.ORA.op Iris.UORA.unit g_pre))
            (Iris.ORA.op Iris.UORA.unit (groundGhostUR h_frame hm_frame.2)))
      rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id,
          Iris.UORA.unit_left_id]
  have hown_self : ∀ w' : WorldURCore V DivW, ∀ hw' : ✓{0} w', (UPred.ownM w') 0 ⟨w', hw'⟩ :=
    fun _ _ => Iris.ORA.ordN_refl _
  have hsi_sat : iprop(StateInterpCore V DivW s0 ∗ StopTraceInterpCore V DivW onStopFull [s0]) 0 ⟨wSI,
      Iris.ORA.validN_op_left (hx0_eq ▸ hv0)⟩ := by
    have hsi_eq :
        iprop(StateInterpCore V DivW s0 ∗ StopTraceInterpCore V DivW onStopFull [s0]) = UPred.ownM wSI := by
      unfold StateInterpCore StateInterpOomMonCore StopTraceInterpCore StopTraceInterpHCore
        StopTraceInterpHMonCore stopTraceWorldCore
      rw [← (UPred.ownM_op _ _).to_eq]
      exact congrArg UPred.ownM
        (Prod.ext ucmra_unit_right_id (Prod.ext Iris.UORA.unit_left_id Iris.UORA.unit_left_id))
    rw [hsi_eq]; exact hown_self wSI _
  refine ⟨x0, hv0, wSI, (wPool • (wRegs • wPre)) • (wStop • wFr),
    Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq hx0_eq.symm), hsi_sat, ?_⟩
  refine ⟨wPool • (wRegs • wPre), wStop • wFr, Iris.ORA.ordN_refl _, ?_, ?_⟩
  · refine ⟨wPool, wRegs • wPre, Iris.ORA.ordN_refl _, hown_self wPool _, ?_⟩
    exact ⟨wRegs, wPre, Iris.ORA.ordN_refl _, hown_self wRegs _, hP_pre⟩
  · exact ⟨wStop, wFr, Iris.ORA.ordN_refl _, hown_self wStop _, hown_self wFr _⟩

/-- Exclusive-monitor-aware and state-invariant-coupled traced world-level continuation extraction
    for `ReachesEffHistInv` / `ReachesEff` ground adequacy: given `ownEffSyncedCore true`,
    `ownMemCapCore memCap0`, `ownStopTraceCore onStop`, `frameW`, the traced postcondition
    (`P_reg`, `regsOwn`, `R_post`, `ownEffFragCore fEffPost`), an exit state invariant
    `P_inv pc' sf`, and the current state/effect interpreters, proves
    `sf.status = .Running ∧ box.val mon tr sf` where `onStop tr sf` records both `P_inv` and the
    exact `EffFragRelCore` witness on `traceEff tr`. -/
theorem ground_continuation_extract_eff_inv_mon_core {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type)
    (statePc : State → BitVec 64) (stateDit : State → Bool)
    (traceEff : List State → List (Effect DivW))
    {h_frame : GroundHeap} {hm_frame_ghost : h_frame.GhostValid}
    (memCap0 : Option Nat)
    {P_inv : BitVec 64 → State → Prop}
    {P_reg : BitVec 64 → Regs → Prop}
    {R_post : BitVec 64 → Regs → Iris.UPred (WorldURCore V DivW)}
    {fEffPost : BitVec 64 → Regs → EffFragCore DivW}
    (hns : ∀ pc' rb', NoStopUPredCore V DivW (R_post pc' rb'))
    {pc' : BitVec 64} {box : DiscreteVal (StopPredMonCore State)} {horizon : Option Nat}
    {tr : List State} {eff : List (Effect DivW)} {memCap : Option Nat} {synced : Bool}
    {mon : Bool} {sf : State} :
    let onStop : StopPredCore State := fun tr' st =>
      P_inv (statePc st) st ∧
      ∃ h_post : GroundHeap,
        P_reg (statePc st) (V.stateRegs st) ∧
        h_post.Disjoint h_frame ∧
        (h_post.union h_frame).Matches (V.stateMem st) ∧
        GroundHoldsAtRawCore V DivW st h_post (R_post (statePc st) (V.stateRegs st)) ∧
        EffFragRelCore ⟨traceEff tr', stateDit st, memCap0, true⟩
          (fEffPost (statePc st) (V.stateRegs st))
    iprop(((((ownMemCapCore V DivW memCap0 ∗ ownEffSyncedCore V DivW true) ∗
          (ownStopTraceCore V DivW onStop ∗
            UPred.ownM (groundWorldCore V DivW h_frame hm_frame_ghost))) ∗
        (∃ rb', ⌜P_reg pc' rb'⌝ ∗ ownFragCore V DivW (fragRegsCore rb') ∗
          R_post pc' rb' ∗ ownEffFragCore V DivW (fEffPost pc' rb'))) ∗
        ⌜V.stateStatus sf = .Running ∧ statePc sf = pc' ∧ P_inv pc' sf ∧ tr.getLast? = some sf ∧
          (synced = true → eff = traceEff tr)⌝) ∗
        (StateInterpCore V DivW sf ∗
          StopTraceEffInterpMonCore V DivW box.val tr true eff (stateDit sf) memCap horizon synced)) ⊢
      (⌜V.stateStatus sf = .Running ∧ box.val mon tr sf⌝ : Iris.UPred (WorldURCore V DivW)) := by
  intro onStop n ⟨w, hw⟩ hsat
  have hw0_valid : ✓{0} w := Iris.ORA.validN_of_le (Nat.zero_le n) hw
  have hsat0 :
      iprop(((((ownMemCapCore V DivW memCap0 ∗ ownEffSyncedCore V DivW true) ∗
            (ownStopTraceCore V DivW onStop ∗
              UPred.ownM (groundWorldCore V DivW h_frame hm_frame_ghost))) ∗
          (∃ rb', ⌜P_reg pc' rb'⌝ ∗ ownFragCore V DivW (fragRegsCore rb') ∗
            R_post pc' rb' ∗ ownEffFragCore V DivW (fEffPost pc' rb'))) ∗
          ⌜V.stateStatus sf = .Running ∧ statePc sf = pc' ∧ P_inv pc' sf ∧ tr.getLast? = some sf ∧
            (synced = true → eff = traceEff tr)⌝) ∗
          (StateInterpCore V DivW sf ∗
            StopTraceEffInterpMonCore V DivW box.val tr true eff (stateDit sf) memCap horizon synced))
        0 ⟨w, hw0_valid⟩ :=
    Iris.UPred.mono _ hsat (Iris.ORA.ordN_refl w) (Nat.zero_le n)
  rcases hsat0 with ⟨wA, wSI, hdw_ord, hA, hSI⟩
  rcases hA with ⟨wB, wPure, hdwA_ord, hB, hrun_pc⟩
  rcases hrun_pc with ⟨hsf_run, hsf_pc, hPinv, _, hsync⟩
  rcases hB with ⟨wFrameAll, wPost, hdwB_ord, hFrameAll, Qpost, ⟨rb', hQpost⟩, hPost⟩
  subst hQpost
  rcases hFrameAll with ⟨wCapSync, wCF, hdwFA_ord, hCapSync, hCF⟩
  rcases hCapSync with ⟨wCap, wSync, hdwCS_ord, hincCap_ord, hincSync_ord⟩
  rcases hCF with ⟨wStop, wFr, hdwCF_ord, hincStop_ord, hincFr_ord⟩
  rcases hPost with ⟨wPReg, wRegPost, hdwPost_ord, hPreg, hRegPost⟩
  rcases hRegPost with ⟨wRegs, wRPAll, hdwRP_ord, hincRegs_ord, hRPAll⟩
  rcases hRPAll with ⟨wRPost, wEffPost, hdwRPA_ord, hRPost, hincEffPost_ord⟩
  rcases hSI with ⟨wState, wTrace, hdwSI_ord, hincState_ord, hincTrace_ord⟩
  obtain ⟨r0, hdw⟩ := Iris.OrdIncN.ordN_incN hdw_ord
  obtain ⟨r1, hdwA⟩ := Iris.OrdIncN.ordN_incN hdwA_ord
  obtain ⟨r2, hdwB⟩ := Iris.OrdIncN.ordN_incN hdwB_ord
  obtain ⟨rFA, hdwFA⟩ := Iris.OrdIncN.ordN_incN hdwFA_ord
  obtain ⟨rCS, hdwCS⟩ := Iris.OrdIncN.ordN_incN hdwCS_ord
  obtain ⟨r3, hdwCF⟩ := Iris.OrdIncN.ordN_incN hdwCF_ord
  obtain ⟨r4, hdwPost⟩ := Iris.OrdIncN.ordN_incN hdwPost_ord
  obtain ⟨r5, hdwRP⟩ := Iris.OrdIncN.ordN_incN hdwRP_ord
  obtain ⟨rRPA, hdwRPA⟩ := Iris.OrdIncN.ordN_incN hdwRPA_ord
  obtain ⟨r6, hdwSI⟩ := Iris.OrdIncN.ordN_incN hdwSI_ord
  obtain ⟨rCap, hincCap⟩ := Iris.OrdIncN.ordN_incN hincCap_ord
  obtain ⟨rSync, hincSync⟩ := Iris.OrdIncN.ordN_incN hincSync_ord
  obtain ⟨rStop, hincStop⟩ := Iris.OrdIncN.ordN_incN hincStop_ord
  obtain ⟨rFr, hincFr⟩ := Iris.OrdIncN.ordN_incN hincFr_ord
  obtain ⟨rRegs, hincRegs⟩ := Iris.OrdIncN.ordN_incN hincRegs_ord
  obtain ⟨rEffPost, hincEffPost⟩ := Iris.OrdIncN.ordN_incN hincEffPost_ord
  obtain ⟨rState, hincState⟩ := Iris.OrdIncN.ordN_incN hincState_ord
  obtain ⟨rTrace, hincTrace⟩ := Iris.OrdIncN.ordN_incN hincTrace_ord
  let rRest : WorldURCore V DivW :=
    Iris.ORA.op r0 (Iris.ORA.op r1 (Iris.ORA.op r2 (Iris.ORA.op rFA (Iris.ORA.op rCS
      (Iris.ORA.op r3 (Iris.ORA.op r4 (Iris.ORA.op r5 (Iris.ORA.op rRPA (Iris.ORA.op r6
        (Iris.ORA.op rState (Iris.ORA.op rTrace (Iris.ORA.op rCap (Iris.ORA.op rSync
          (Iris.ORA.op rStop (Iris.ORA.op rFr (Iris.ORA.op rRegs (Iris.ORA.op rEffPost
            (Iris.ORA.op wPure wPReg))))))))))))))))))
  have hw_eq : w =
      Iris.ORA.op (authStateCore V sf,
          (authStopTraceEffMonCore box.val tr true eff (stateDit sf) memCap horizon synced,
            (Iris.UORA.unit : GhostUR)))
        (Iris.ORA.op (Iris.UORA.unit, (fragMemCapCore memCap0, (Iris.UORA.unit : GhostUR)))
          (Iris.ORA.op (Iris.UORA.unit, (fragEffSyncedCore true, (Iris.UORA.unit : GhostUR)))
            (Iris.ORA.op (Iris.UORA.unit, (fragStopTraceCore onStop, (Iris.UORA.unit : GhostUR)))
              (Iris.ORA.op (Iris.UORA.unit, (fragEffCore (fEffPost pc' rb'), (Iris.UORA.unit : GhostUR)))
                (Iris.ORA.op (groundWorldCore V DivW h_frame hm_frame_ghost)
                  (Iris.ORA.op (machineFragWorldCore V DivW (fragRegsCore rb'))
                    (Iris.ORA.op wRPost rRest))))))) := by
    have d0 {a b : WorldURCore V DivW} (h : Iris.OFE.Dist 0 a b) : a = b :=
      Iris.OFE.Discrete.discrete_0 h
    have e0 := d0 hdw
    have e1 := d0 hdwA
    have e2 := d0 hdwB
    have eFA := d0 hdwFA
    have eCS := d0 hdwCS
    have e3 := d0 hdwCF
    have e4 := d0 hdwPost
    have e5 := d0 hdwRP
    have eRPA := d0 hdwRPA
    have e6 := d0 hdwSI
    have e7 := d0 hincState
    have e8 := d0 hincTrace
    have eCap := d0 hincCap
    have eSync := d0 hincSync
    have e9 := d0 hincStop
    have e10 := d0 hincFr
    have e11 := d0 hincRegs
    have eEff := d0 hincEffPost
    simp only at e0 e1 e2 eFA eCS e3 e4 e5 eRPA e6 e7 e8 eCap eSync e9 e10 e11 eEff
    have hsi_eq :
        (authStateCore V sf,
          (authStopTraceEffMonCore box.val tr true eff (stateDit sf) memCap horizon synced,
            (Iris.UORA.unit : GhostUR))) =
        Iris.ORA.op
          (authStateCore V sf, ((Iris.UORA.unit : StopTraceURCore State DivW), (Iris.UORA.unit : GhostUR)))
          ((Iris.UORA.unit : MachineURCore V),
            (authStopTraceEffMonCore box.val tr true eff (stateDit sf) memCap horizon synced,
              (Iris.UORA.unit : GhostUR))) :=
      Prod.ext ucmra_unit_right_id.symm
        (Prod.ext Iris.UORA.unit_left_id.symm Iris.UORA.unit_left_id.symm)
    rw [e0, e1, e2, eFA, eCS, e3, e4, e5, eRPA, e6, e7, e8, eCap, eSync, e9, e10, e11, eEff, hsi_eq]
    dsimp only [rRest, StateInterpCore, StopTraceEffInterpMonCore, ownMemCapCore, ownEffSyncedCore,
      ownStopTraceCore, ownStopTraceMonCore, fragStopTraceCore, ownEffFragCore, ownFragCore,
      stopTraceWorldCore]
    ac_rfl
  have hw0 : ✓{0} w := hw0_valid
  rw [hw_eq] at hw0
  have hst_all : ✓{0} (Iris.ORA.op
      (authStopTraceEffMonCore box.val tr true eff (stateDit sf) memCap horizon synced)
      (Iris.ORA.op (fragMemCapCore memCap0)
        (Iris.ORA.op (fragEffSyncedCore true)
          (Iris.ORA.op (fragStopTraceCore onStop)
            (fragEffCore (fEffPost pc' rb')))))) := by
    have hv_st : ✓{0} (Iris.ORA.op
        (authStopTraceEffMonCore box.val tr true eff (stateDit sf) memCap horizon synced)
        (Iris.ORA.op (fragMemCapCore memCap0)
          (Iris.ORA.op (fragEffSyncedCore true)
            (Iris.ORA.op (fragStopTraceCore onStop)
              (Iris.ORA.op (fragEffCore (fEffPost pc' rb'))
                (Iris.ORA.op (groundWorldCore V DivW h_frame hm_frame_ghost).2.1
                  (Iris.ORA.op (machineFragWorldCore V DivW (fragRegsCore rb')).2.1
                    (Iris.ORA.op wRPost.2.1 rRest.2.1)))))))) := hw0.2.1
    have hperm :
        Iris.ORA.op (authStopTraceEffMonCore box.val tr true eff (stateDit sf) memCap horizon synced)
          (Iris.ORA.op (fragMemCapCore memCap0)
            (Iris.ORA.op (fragEffSyncedCore true)
              (Iris.ORA.op (fragStopTraceCore onStop)
                (Iris.ORA.op (fragEffCore (fEffPost pc' rb'))
                  (Iris.ORA.op (groundWorldCore V DivW h_frame hm_frame_ghost).2.1
                    (Iris.ORA.op (machineFragWorldCore V DivW (fragRegsCore rb')).2.1
                      (Iris.ORA.op wRPost.2.1 rRest.2.1))))))) =
        Iris.ORA.op
          (Iris.ORA.op (authStopTraceEffMonCore box.val tr true eff (stateDit sf) memCap horizon synced)
            (Iris.ORA.op (fragMemCapCore memCap0)
              (Iris.ORA.op (fragEffSyncedCore true)
                (Iris.ORA.op (fragStopTraceCore onStop) (fragEffCore (fEffPost pc' rb'))))))
          (Iris.ORA.op (groundWorldCore V DivW h_frame hm_frame_ghost).2.1
            (Iris.ORA.op (machineFragWorldCore V DivW (fragRegsCore rb')).2.1
              (Iris.ORA.op wRPost.2.1 rRest.2.1))) := by ac_rfl
    exact Iris.ORA.validN_op_left (hperm ▸ hv_st)
  have hstop_v : ✓{0} (Iris.ORA.op
      (authStopTraceEffMonCore box.val tr true eff (stateDit sf) memCap horizon synced)
      (fragStopTraceCore onStop)) := by
    have hperm :
        Iris.ORA.op (authStopTraceEffMonCore box.val tr true eff (stateDit sf) memCap horizon synced)
          (Iris.ORA.op (fragMemCapCore memCap0)
            (Iris.ORA.op (fragEffSyncedCore true)
              (Iris.ORA.op (fragStopTraceCore onStop) (fragEffCore (fEffPost pc' rb'))))) =
        Iris.ORA.op
          (Iris.ORA.op (authStopTraceEffMonCore box.val tr true eff (stateDit sf) memCap horizon synced)
            (fragStopTraceCore onStop))
          (Iris.ORA.op (fragMemCapCore memCap0)
            (Iris.ORA.op (fragEffSyncedCore true) (fragEffCore (fEffPost pc' rb')))) := by ac_rfl
    exact Iris.ORA.validN_op_left (hperm ▸ hst_all)
  have hbox_eq : box.val = fun _ => onStop := by
    have hrel_st := (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State DivW) (n := 0)).mp hstop_v
    have hag := hrel_st.1
      (Iris.toAgree (DiscreteVal.mk (Sum.inl (fun _ => onStop) : Sum (StopPredMonCore State) (Bool → State → Prop)))) rfl
    have heq : Sum.inl box.val =
        (Sum.inl (fun _ => onStop) : Sum (StopPredMonCore State) (Bool → State → Prop)) :=
      congrArg DiscreteVal.val (Iris.toAgree.inj hag.symm)
    injection heq
  have hcap_v : ✓{0} (Iris.ORA.op
      (authStopTraceEffMonCore box.val tr true eff (stateDit sf) memCap horizon synced)
      (fragMemCapCore memCap0)) := by
    have hperm :
        Iris.ORA.op (authStopTraceEffMonCore box.val tr true eff (stateDit sf) memCap horizon synced)
          (Iris.ORA.op (fragMemCapCore memCap0)
            (Iris.ORA.op (fragEffSyncedCore true)
              (Iris.ORA.op (fragStopTraceCore onStop) (fragEffCore (fEffPost pc' rb'))))) =
        Iris.ORA.op
          (Iris.ORA.op (authStopTraceEffMonCore box.val tr true eff (stateDit sf) memCap horizon synced)
            (fragMemCapCore memCap0))
          (Iris.ORA.op (fragEffSyncedCore true)
            (Iris.ORA.op (fragStopTraceCore onStop) (fragEffCore (fEffPost pc' rb')))) := by ac_rfl
    exact Iris.ORA.validN_op_left (hperm ▸ hst_all)
  have hcap_eq : memCap = memCap0 := by
    have hrel_st := (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State DivW) (n := 0)).mp hcap_v
    have hdist := hrel_st.2.2.2.2.2.2.2.1 (Iris.toAgree ⟨memCap0⟩) rfl
    have heq : (⟨memCap0⟩ : DiscreteVal (Option Nat)) = ⟨memCap⟩ := Iris.Agree.toAgree_injN hdist
    exact (congrArg DiscreteVal.val heq).symm
  have hsync_v : ✓{0} (Iris.ORA.op
      (authStopTraceEffMonCore box.val tr true eff (stateDit sf) memCap horizon synced)
      (fragEffSyncedCore true)) := by
    have hperm :
        Iris.ORA.op (authStopTraceEffMonCore box.val tr true eff (stateDit sf) memCap horizon synced)
          (Iris.ORA.op (fragMemCapCore memCap0)
            (Iris.ORA.op (fragEffSyncedCore true)
              (Iris.ORA.op (fragStopTraceCore onStop) (fragEffCore (fEffPost pc' rb'))))) =
        Iris.ORA.op
          (Iris.ORA.op (authStopTraceEffMonCore box.val tr true eff (stateDit sf) memCap horizon synced)
            (fragEffSyncedCore true))
          (Iris.ORA.op (fragMemCapCore memCap0)
            (Iris.ORA.op (fragStopTraceCore onStop) (fragEffCore (fEffPost pc' rb')))) := by ac_rfl
    exact Iris.ORA.validN_op_left (hperm ▸ hst_all)
  have hsync_eq : synced = true := by
    have hrel_st := (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State DivW) (n := 0)).mp hsync_v
    have hdist := hrel_st.2.2.2.2.2.2.2.2.2.2.2 (Iris.toAgree ⟨true⟩) rfl
    have heq : (⟨true⟩ : DiscreteVal Bool) = ⟨synced⟩ := Iris.Agree.toAgree_injN hdist
    exact (congrArg DiscreteVal.val heq).symm
  have heff_eq : eff = traceEff tr := hsync hsync_eq
  have heff_v : ✓{0} (Iris.ORA.op
      (authStopTraceEffMonCore box.val tr true eff (stateDit sf) memCap horizon synced)
      (fragEffCore (fEffPost pc' rb'))) := by
    have hperm :
        Iris.ORA.op (authStopTraceEffMonCore box.val tr true eff (stateDit sf) memCap horizon synced)
          (Iris.ORA.op (fragMemCapCore memCap0)
            (Iris.ORA.op (fragEffSyncedCore true)
              (Iris.ORA.op (fragStopTraceCore onStop) (fragEffCore (fEffPost pc' rb'))))) =
        Iris.ORA.op
          (Iris.ORA.op (authStopTraceEffMonCore box.val tr true eff (stateDit sf) memCap horizon synced)
            (fragEffCore (fEffPost pc' rb')))
          (Iris.ORA.op (fragMemCapCore memCap0)
            (Iris.ORA.op (fragEffSyncedCore true) (fragStopTraceCore onStop))) := by ac_rfl
    exact Iris.ORA.validN_op_left (hperm ▸ hst_all)
  have heff_rel : EffFragRelCore ⟨traceEff tr, stateDit sf, memCap0, true⟩ (fEffPost pc' rb') := by
    have hrel_st := (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State DivW) (n := 0)).mp heff_v
    have hr : EffFragRelCore ⟨eff, stateDit sf, memCap, synced⟩ (fEffPost pc' rb') := hrel_st.2.2.2
    rw [heff_eq, hcap_eq, hsync_eq] at hr
    exact hr
  rcases wRPost with ⟨mPost, stPost, gPost⟩
  have hm_tot : ✓{0} (Iris.ORA.op (authStateCore V sf)
      (Iris.ORA.op (◯V (groundPhysFragCore h_frame.phys) : MachineURCore V)
        (Iris.ORA.op (◯V (fragRegsCore rb') : MachineURCore V) mPost))) := by
    have hv_m : ✓{0} (Iris.ORA.op (authStateCore V sf)
        (Iris.ORA.op (Iris.UORA.unit : MachineURCore V)
          (Iris.ORA.op (Iris.UORA.unit : MachineURCore V)
            (Iris.ORA.op (Iris.UORA.unit : MachineURCore V)
              (Iris.ORA.op (Iris.UORA.unit : MachineURCore V)
                (Iris.ORA.op (◯V (groundPhysFragCore h_frame.phys) : MachineURCore V)
                  (Iris.ORA.op (◯V (fragRegsCore rb') : MachineURCore V)
                    (Iris.ORA.op mPost rRest.1)))))))) := hw0.1
    rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id] at hv_m
    have hunit_m :
        Iris.ORA.op (authStateCore V sf)
          (Iris.ORA.op (◯V (groundPhysFragCore h_frame.phys) : MachineURCore V)
            (Iris.ORA.op (◯V (fragRegsCore rb') : MachineURCore V)
              (Iris.ORA.op mPost rRest.1))) =
        Iris.ORA.op
          (Iris.ORA.op (authStateCore V sf)
            (Iris.ORA.op (◯V (groundPhysFragCore h_frame.phys) : MachineURCore V)
              (Iris.ORA.op (◯V (fragRegsCore rb') : MachineURCore V) mPost)))
          rRest.1 := by ac_rfl
    exact Iris.ORA.validN_op_left (hunit_m ▸ hv_m)
  rcases mPost with ⟨maPost, fPost⟩
  have hmaPost_none : maPost = none := by
    cases maPost with
    | none => rfl
    | some pa =>
      rcases pa with ⟨dq, _⟩
      dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op, authStateCore, Iris.optionOp] at hm_tot
      exact False.elim (dfrac_not_validN_own_one_op dq hm_tot.1)
  subst hmaPost_none
  have hmach : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem sf) ∧
      SigStateInvCore (V.stateOs sf) ∧
      V.stateInv sf ∧
      MachineRelPropCore V sf
        (Iris.ORA.op (groundPhysFragCore h_frame.phys) (Iris.ORA.op (fragRegsCore rb') fPost)) ∧
      ExclMonOptRel false
        (Iris.ORA.op (groundPhysFragCore h_frame.phys) (Iris.ORA.op (fragRegsCore rb') fPost)).exclMon ∧
      HwMonRel V sf
        (Iris.ORA.op (groundPhysFragCore h_frame.phys) (Iris.ORA.op (fragRegsCore rb') fPost)).hwMon :=
    (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore V) (n := 0)).mp hm_tot
  obtain ⟨hsf_va, hsf_sig, hsf_inv, hrel_all, hmon_all, hhw_all⟩ := hmach
  have hmon_post : fPost.exclMon = none := by
    change ExclMonOptRel false
      (Iris.ORA.op (none : Option (Iris.Excl (DiscreteVal (Option Bool))))
        (Iris.ORA.op (some (Iris.Excl.excl ⟨none⟩)) fPost.exclMon)) at hmon_all
    rw [opt_none_op_id] at hmon_all
    exact (exclMonOptRel_op_some_frame_none hmon_all).1
  have hhw_regs_post : HwMonRel V sf ((fragRegsCore rb').hwMon • fPost.hwMon) :=
    Iris.UORA.unit_left_id (x := (fragRegsCore rb').hwMon • fPost.hwMon) ▸ hhw_all
  have hhw_mon_post : fPost.hwMon.exclMonAddr = none :=
    (exclMonAddrRel_op_some_frame_none hhw_regs_post.1).1
  have hhw_post : HwMonRel V sf fPost.hwMon :=
    hwMonRel_mono_left V (Iris.ORA.comm (x := (fragRegsCore rb').hwMon) (y := fPost.hwMon) ▸ hhw_regs_post)
  have hrel_regs_post : MachineRelPropCore V sf (Iris.ORA.op (fragRegsCore rb') fPost) :=
    machineRelPropCore_mono V hrel_all ⟨groundPhysFragCore h_frame.phys, Iris.ORA.comm⟩
  have hregs_post : fPost.regs = none := by
    cases hrf : fPost.regs with
    | none => rfl
    | some e =>
      have h1 := hrel_regs_post.1
      change ExclOptRel _ (Iris.ORA.op (some (Iris.Excl.excl ⟨rb'⟩)) fPost.regs) at h1
      rw [hrf] at h1; exact False.elim h1
  have hrb'_eq : rb' = V.stateRegs sf := by
    have h1 := hrel_regs_post.1
    change ExclOptRel _ (Iris.ORA.op (some (Iris.Excl.excl ⟨rb'⟩)) fPost.regs) at h1
    rw [hregs_post, opt_op_none_id] at h1; exact h1.symm
  have hrel_post_fr : MachineRelPropCore V sf (Iris.ORA.op fPost (groundPhysFragCore h_frame.phys)) :=
    machineRelPropCore_mono V hrel_all ⟨fragRegsCore rb', by ac_rfl⟩
  have hrel_post : MachineRelPropCore V sf fPost :=
    machineRelPropCore_mono V hrel_post_fr ⟨groundPhysFragCore h_frame.phys, rfl⟩
  have hg_post_fr : ✓{0} (gPost • groundGhostUR h_frame hm_frame_ghost) := by
    have hv_g : ✓{0} (Iris.ORA.op (Iris.UORA.unit : GhostUR)
        (Iris.ORA.op (Iris.UORA.unit : GhostUR)
          (Iris.ORA.op (Iris.UORA.unit : GhostUR)
            (Iris.ORA.op (Iris.UORA.unit : GhostUR)
              (Iris.ORA.op (Iris.UORA.unit : GhostUR)
                (Iris.ORA.op (groundGhostUR h_frame hm_frame_ghost)
                  (Iris.ORA.op (Iris.UORA.unit : GhostUR)
                    (Iris.ORA.op gPost rRest.2.2)))))))) := hw0.2.2
    rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id,
        Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id] at hv_g
    have heq_g :
        Iris.ORA.op (groundGhostUR h_frame hm_frame_ghost) (Iris.ORA.op gPost rRest.2.2) =
        Iris.ORA.op (Iris.ORA.op gPost (groundGhostUR h_frame hm_frame_ghost)) rRest.2.2 := by ac_rfl
    exact Iris.ORA.validN_op_left (heq_g ▸ hv_g)
  have hg_post : ✓{0} gPost := Iris.ORA.validN_op_left hg_post_fr
  have hwRPost_v : ✓{0} ((◯V fPost : MachineURCore V), (stPost, gPost)) := by
    have hperm :
        Iris.ORA.op (authStateCore V sf,
            (authStopTraceEffMonCore box.val tr true eff (stateDit sf) memCap horizon synced,
              (Iris.UORA.unit : GhostUR)))
          (Iris.ORA.op (Iris.UORA.unit, (fragMemCapCore memCap0, (Iris.UORA.unit : GhostUR)))
            (Iris.ORA.op (Iris.UORA.unit, (fragEffSyncedCore true, (Iris.UORA.unit : GhostUR)))
              (Iris.ORA.op (Iris.UORA.unit, (fragStopTraceCore onStop, (Iris.UORA.unit : GhostUR)))
                (Iris.ORA.op (Iris.UORA.unit, (fragEffCore (fEffPost pc' rb'), (Iris.UORA.unit : GhostUR)))
                  (Iris.ORA.op (groundWorldCore V DivW h_frame hm_frame_ghost)
                    (Iris.ORA.op (machineFragWorldCore V DivW (fragRegsCore rb'))
                      (Iris.ORA.op ((◯V fPost : MachineURCore V), (stPost, gPost)) rRest))))))) =
        Iris.ORA.op ((◯V fPost : MachineURCore V), (stPost, gPost))
          (Iris.ORA.op (authStateCore V sf,
              (authStopTraceEffMonCore box.val tr true eff (stateDit sf) memCap horizon synced,
                (Iris.UORA.unit : GhostUR)))
            (Iris.ORA.op (Iris.UORA.unit, (fragMemCapCore memCap0, (Iris.UORA.unit : GhostUR)))
              (Iris.ORA.op (Iris.UORA.unit, (fragEffSyncedCore true, (Iris.UORA.unit : GhostUR)))
                (Iris.ORA.op (Iris.UORA.unit, (fragStopTraceCore onStop, (Iris.UORA.unit : GhostUR)))
                  (Iris.ORA.op (Iris.UORA.unit, (fragEffCore (fEffPost pc' rb'), (Iris.UORA.unit : GhostUR)))
                    (Iris.ORA.op (groundWorldCore V DivW h_frame hm_frame_ghost)
                      (Iris.ORA.op (machineFragWorldCore V DivW (fragRegsCore rb')) rRest))))))) := by ac_rfl
    exact Iris.ORA.validN_op_left (hperm ▸ hw0)
  have hRPost_clean : R_post pc' rb' 0
      ⟨(◯V fPost, ((Iris.UORA.unit : StopTraceURCore State DivW), gPost)),
       worldURCore_validN_of_rel_ghost V DivW hsf_va hsf_sig hrel_post hg_post hsf_inv (by rw [hmon_post]; trivial) hhw_post⟩ :=
    hns pc' rb' 0 _ hwRPost_v hRPost
  let h_post : GroundHeap := extractGroundHeapCore (V.stateMem sf) fPost gPost
  have hd_post : h_post.Disjoint h_frame :=
    extractGroundHeapCore_disjoint_groundWorld V hrel_post_fr hg_post_fr
  have hm_post : h_post.Matches (V.stateMem sf) :=
    extractGroundHeapCore_matches V hrel_post hg_post
  have hm_frame_sf : h_frame.Matches (V.stateMem sf) := by
    have hrel_fr : MachineRelPropCore V sf (groundPhysFragCore h_frame.phys) :=
      machineRelPropCore_mono V hrel_post_fr ⟨fPost, Iris.ORA.comm⟩
    refine ⟨fun a c hc => ?_, hm_frame_ghost⟩
    have hcell := hrel_fr.2.2.1 a (groundCellToDataCell c) (by
      dsimp only [groundPhysFragCore]; rw [hc]; rfl)
    cases c with
    | rw b =>
      obtain ⟨_, b', hag, hnlf, hr8, hperm⟩ := hcell
      have : b' = b := congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag.symm)
      subst this; exact ⟨hr8, hperm, hnlf⟩
    | ro b =>
      obtain ⟨_, b', hag, hnlf, hr8, hperm⟩ := hcell
      have : b' = b := congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag.symm)
      subst this; exact ⟨hr8, hperm, hnlf⟩
    | protNone => exact hcell
    | lazy => exact hcell
  have hm_union_sf : (h_post.union h_frame).Matches (V.stateMem sf) :=
    GroundHeap.union_matches hd_post hm_post hm_frame_sf
  refine ⟨hsf_run, ?_⟩
  rw [hbox_eq]
  refine ⟨hsf_pc ▸ hPinv, h_post, ?_, hd_post, hm_union_sf, ?_, ?_⟩
  · rw [hsf_pc, ← hrb'_eq]; exact hPreg
  · rw [hsf_pc, ← hrb'_eq]
    exact ⟨fPost, gPost, hg_post, hsf_va, hsf_sig, hsf_inv, hregs_post, hmon_post, hhw_mon_post, hhw_post, hrel_post, rfl, hRPost_clean⟩
  · rw [hsf_pc, ← hrb'_eq]; exact heff_rel

/-- State-invariant-coupled traced world-level continuation extraction for `ReachesEffHistInv`
    ground adequacy: extends `ground_continuation_extract_eff_core` with an exit state invariant
    `P_inv pc' sf` carried directly into `onStop tr sf`. -/
theorem ground_continuation_extract_eff_inv_core {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type)
    (statePc : State → BitVec 64) (stateDit : State → Bool)
    (traceEff : List State → List (Effect DivW))
    {h_frame : GroundHeap} {hm_frame_ghost : h_frame.GhostValid}
    (memCap0 : Option Nat)
    {P_inv : BitVec 64 → State → Prop}
    {P_reg : BitVec 64 → Regs → Prop}
    {R_post : BitVec 64 → Regs → Iris.UPred (WorldURCore V DivW)}
    {fEffPost : BitVec 64 → Regs → EffFragCore DivW}
    (hns : ∀ pc' rb', NoStopUPredCore V DivW (R_post pc' rb'))
    {pc' : BitVec 64} {box : DiscreteVal (StopPredCore State)} {horizon : Option Nat}
    {tr : List State} {eff : List (Effect DivW)} {memCap : Option Nat} {synced : Bool}
    {sf : State} :
    let onStop : StopPredCore State := fun tr' st =>
      P_inv (statePc st) st ∧
      ∃ h_post : GroundHeap,
        P_reg (statePc st) (V.stateRegs st) ∧
        h_post.Disjoint h_frame ∧
        (h_post.union h_frame).Matches (V.stateMem st) ∧
        GroundHoldsAtRawCore V DivW st h_post (R_post (statePc st) (V.stateRegs st)) ∧
        EffFragRelCore ⟨traceEff tr', stateDit st, memCap0, true⟩
          (fEffPost (statePc st) (V.stateRegs st))
    iprop(((((ownMemCapCore V DivW memCap0 ∗ ownEffSyncedCore V DivW true) ∗
          (ownStopTraceCore V DivW onStop ∗
            UPred.ownM (groundWorldCore V DivW h_frame hm_frame_ghost))) ∗
        (∃ rb', ⌜P_reg pc' rb'⌝ ∗ ownFragCore V DivW (fragRegsCore rb') ∗
          R_post pc' rb' ∗ ownEffFragCore V DivW (fEffPost pc' rb'))) ∗
        ⌜V.stateStatus sf = .Running ∧ statePc sf = pc' ∧ P_inv pc' sf ∧ tr.getLast? = some sf ∧
          (synced = true → eff = traceEff tr)⌝) ∗
        (StateInterpCore V DivW sf ∗
          StopTraceEffInterpCore V DivW box.val tr true eff (stateDit sf) memCap horizon synced)) ⊢
      (⌜V.stateStatus sf = .Running ∧ box.val tr sf⌝ : Iris.UPred (WorldURCore V DivW)) :=
  ground_continuation_extract_eff_inv_mon_core V DivW statePc stateDit traceEff memCap0 hns
    (box := ⟨fun _ => box.val⟩) (mon := false)

/-- Exclusive-monitor-aware traced world-level continuation extraction for `ReachesEff` ground
    adequacy: given `ownEffSyncedCore true`, `ownMemCapCore memCap0`, `ownStopTraceCore onStop`,
    `frameW`, the traced postcondition (`P_reg`, `regsOwn`, `R_post`, `ownEffFragCore fEffPost`),
    and the current state/effect interpreters, proves `sf.status = .Running ∧ box.val mon tr sf`
    where `onStop tr sf` records the exact `EffFragRelCore` witness on `traceEff tr`. -/
theorem ground_continuation_extract_eff_mon_core {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type)
    (statePc : State → BitVec 64) (stateDit : State → Bool)
    (traceEff : List State → List (Effect DivW))
    {h_frame : GroundHeap} {hm_frame_ghost : h_frame.GhostValid}
    (memCap0 : Option Nat)
    {P_reg : BitVec 64 → Regs → Prop}
    {R_post : BitVec 64 → Regs → Iris.UPred (WorldURCore V DivW)}
    {fEffPost : BitVec 64 → Regs → EffFragCore DivW}
    (hns : ∀ pc' rb', NoStopUPredCore V DivW (R_post pc' rb'))
    {pc' : BitVec 64} {box : DiscreteVal (StopPredMonCore State)} {horizon : Option Nat}
    {tr : List State} {eff : List (Effect DivW)} {memCap : Option Nat} {synced : Bool}
    {mon : Bool} {sf : State} :
    let onStop : StopPredCore State := fun tr' st =>
      ∃ h_post : GroundHeap,
        P_reg (statePc st) (V.stateRegs st) ∧
        h_post.Disjoint h_frame ∧
        (h_post.union h_frame).Matches (V.stateMem st) ∧
        GroundHoldsAtRawCore V DivW st h_post (R_post (statePc st) (V.stateRegs st)) ∧
        EffFragRelCore ⟨traceEff tr', stateDit st, memCap0, true⟩
          (fEffPost (statePc st) (V.stateRegs st))
    iprop(((((ownMemCapCore V DivW memCap0 ∗ ownEffSyncedCore V DivW true) ∗
          (ownStopTraceCore V DivW onStop ∗
            UPred.ownM (groundWorldCore V DivW h_frame hm_frame_ghost))) ∗
        (∃ rb', ⌜P_reg pc' rb'⌝ ∗ ownFragCore V DivW (fragRegsCore rb') ∗
          R_post pc' rb' ∗ ownEffFragCore V DivW (fEffPost pc' rb'))) ∗
        ⌜V.stateStatus sf = .Running ∧ statePc sf = pc' ∧ tr.getLast? = some sf ∧
          (synced = true → eff = traceEff tr)⌝) ∗
        (StateInterpCore V DivW sf ∗
          StopTraceEffInterpMonCore V DivW box.val tr true eff (stateDit sf) memCap horizon synced)) ⊢
      (⌜V.stateStatus sf = .Running ∧ box.val mon tr sf⌝ : Iris.UPred (WorldURCore V DivW)) := by
  intro onStop
  have heq :
      (fun tr' st =>
        True ∧
        ∃ h_post : GroundHeap,
          P_reg (statePc st) (V.stateRegs st) ∧
          h_post.Disjoint h_frame ∧
          (h_post.union h_frame).Matches (V.stateMem st) ∧
          GroundHoldsAtRawCore V DivW st h_post (R_post (statePc st) (V.stateRegs st)) ∧
          EffFragRelCore ⟨traceEff tr', stateDit st, memCap0, true⟩
            (fEffPost (statePc st) (V.stateRegs st))) = onStop := by
    funext tr' st; exact true_and _
  have hinv := ground_continuation_extract_eff_inv_mon_core V DivW statePc stateDit traceEff
    (h_frame := h_frame) (hm_frame_ghost := hm_frame_ghost) memCap0
    (P_inv := fun _ _ => True) (P_reg := P_reg) (R_post := R_post) (fEffPost := fEffPost)
    hns (pc' := pc') (box := box) (horizon := horizon) (tr := tr) (eff := eff)
    (memCap := memCap) (synced := synced) (mon := mon) (sf := sf)
  dsimp only [] at hinv
  rw [heq] at hinv
  refine (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl ?_) .rfl).trans hinv
  exact Iris.BI.pure_mono fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, trivial, h3, h4⟩

/-- Traced world-level continuation extraction for `ReachesEff` ground adequacy: given
    `ownEffSyncedCore true`, `ownMemCapCore memCap0`, `ownStopTraceCore onStop`, `frameW`, the
    traced postcondition (`P_reg`, `regsOwn`, `R_post`, `ownEffFragCore fEffPost`), and the
    current state/effect interpreters, proves `sf.status = .Running ∧ box.val tr sf` where
    `onStop tr sf` records the exact `EffFragRelCore` witness on `traceEff tr`. -/
theorem ground_continuation_extract_eff_core {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type)
    (statePc : State → BitVec 64) (stateDit : State → Bool)
    (traceEff : List State → List (Effect DivW))
    {h_frame : GroundHeap} {hm_frame_ghost : h_frame.GhostValid}
    (memCap0 : Option Nat)
    {P_reg : BitVec 64 → Regs → Prop}
    {R_post : BitVec 64 → Regs → Iris.UPred (WorldURCore V DivW)}
    {fEffPost : BitVec 64 → Regs → EffFragCore DivW}
    (hns : ∀ pc' rb', NoStopUPredCore V DivW (R_post pc' rb'))
    {pc' : BitVec 64} {box : DiscreteVal (StopPredCore State)} {horizon : Option Nat}
    {tr : List State} {eff : List (Effect DivW)} {memCap : Option Nat} {synced : Bool}
    {sf : State} :
    let onStop : StopPredCore State := fun tr' st =>
      ∃ h_post : GroundHeap,
        P_reg (statePc st) (V.stateRegs st) ∧
        h_post.Disjoint h_frame ∧
        (h_post.union h_frame).Matches (V.stateMem st) ∧
        GroundHoldsAtRawCore V DivW st h_post (R_post (statePc st) (V.stateRegs st)) ∧
        EffFragRelCore ⟨traceEff tr', stateDit st, memCap0, true⟩
          (fEffPost (statePc st) (V.stateRegs st))
    iprop(((((ownMemCapCore V DivW memCap0 ∗ ownEffSyncedCore V DivW true) ∗
          (ownStopTraceCore V DivW onStop ∗
            UPred.ownM (groundWorldCore V DivW h_frame hm_frame_ghost))) ∗
        (∃ rb', ⌜P_reg pc' rb'⌝ ∗ ownFragCore V DivW (fragRegsCore rb') ∗
          R_post pc' rb' ∗ ownEffFragCore V DivW (fEffPost pc' rb'))) ∗
        ⌜V.stateStatus sf = .Running ∧ statePc sf = pc' ∧ tr.getLast? = some sf ∧
          (synced = true → eff = traceEff tr)⌝) ∗
        (StateInterpCore V DivW sf ∗
          StopTraceEffInterpCore V DivW box.val tr true eff (stateDit sf) memCap horizon synced)) ⊢
      (⌜V.stateStatus sf = .Running ∧ box.val tr sf⌝ : Iris.UPred (WorldURCore V DivW)) :=
  ground_continuation_extract_eff_mon_core V DivW statePc stateDit traceEff memCap0 hns
    (box := ⟨fun _ => box.val⟩) (mon := false)

/-- Construct an initial step-0 valid `WorldURCore V DivW` witnessing `StateInterpCore` and
    synced `StopTraceEffInterpCore` together with the frozen pool, entry registers, `P_pre`,
    initial effect fragment `fEff0`, `ownMemCapCore`, `ownEffSyncedCore true`,
    `ownStopTraceCore onStop`, and `groundWorldCore h_frame`. -/
theorem ground_initial_sat_eff_core {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (stateDit : State → Bool) {s0 : State}
    {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    (memCap0 : Option Nat) {fEff0 : EffFragCore DivW}
    {P_pre : Iris.UPred (WorldURCore V DivW)} {onStop : StopPredCore State}
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s0))
    (hsig : SigStateInvCore (V.stateOs s0))
    (hd : h_pre.Disjoint h_frame)
    (hm : (h_pre.union h_frame).Matches (V.stateMem s0))
    (hfrozen : ∀ a, frozenDom a = true →
      ((V.stateMem s0).perm a = some Perm.rx ∨ (V.stateMem s0).perm a = some Perm.ro) ∧
      (V.stateMem s0).isLazyFree a = false)
    (hEff0 : EffFragRelCore ⟨[], stateDit s0, memCap0, true⟩
      (Iris.ORA.op fEff0
        (Iris.ORA.op ({ memCap := some (Iris.toAgree ⟨memCap0⟩) } : EffFragCore DivW)
          ({ synced := some (Iris.toAgree ⟨true⟩) } : EffFragCore DivW))))
    (hpre : GroundHoldsAtRawCore V DivW s0 h_pre P_pre)
    (hicache : ∀ a, frozenDom a = true → (V.stateMem s0).perm a = some Perm.rx →
      5 ≤ V.stateIcacheRank s0 a := by intro _ _ _; exact Nat.le_refl 5) :
    ∃ (x0 : WorldURCore V DivW) (hv0 : ✓{0} x0),
      iprop((StateInterpCore V DivW s0 ∗
          StopTraceEffInterpCore V DivW onStop [s0] true [] (stateDit s0) memCap0 none true) ∗
        ((ownFragCore V DivW (frozenPoolFragCore (V.stateMem s0) frozenDom) ∗
          ownFragCore V DivW (fragRegsCore (V.stateRegs s0)) ∗ P_pre ∗
          ownEffFragCore V DivW fEff0) ∗
         ((ownMemCapCore V DivW memCap0 ∗ ownEffSyncedCore V DivW true) ∗
          (ownStopTraceCore V DivW onStop ∗
           UPred.ownM (groundWorldCore V DivW h_frame (GroundHeap.matches_union_right hd hm).2)))))
        0 ⟨x0, hv0⟩ := by
  have hm_frame : h_frame.Matches (V.stateMem s0) := GroundHeap.matches_union_right hd hm
  obtain ⟨f_pre, g_pre, hvg_pre, _, _, hinv, hregs_pre, hmon_pre, hhw_mon_pre, hhw_pre, hrel_pre, hh_pre, hP_pre⟩ := hpre
  let f_pre_fr : MachineFragCore Regs LinuxUR := Iris.ORA.op f_pre (groundPhysFragCore h_frame.phys)
  have hrel_pre_fr : MachineRelPropCore V s0 f_pre_fr := by
    refine machineRelPropCore_op_groundPhys V hrel_pre hm_frame.1 (fun a => ?_)
    simpa [hh_pre, extractGroundHeapCore] using hd.1 a
  have hregs_pre_fr : f_pre_fr.regs = none := by
    change Iris.ORA.op f_pre.regs none = none; rw [hregs_pre]; rfl
  let f_regs_pre_fr : MachineFragCore Regs LinuxUR := Iris.ORA.op (fragRegsCore (V.stateRegs s0)) f_pre_fr
  have hrel_regs_pre_fr : MachineRelPropCore V s0 f_regs_pre_fr :=
    machineRelPropCore_op_regs V hregs_pre_fr hrel_pre_fr
  let f0 : MachineFragCore Regs LinuxUR := Iris.ORA.op (frozenPoolFragCore (V.stateMem s0) frozenDom) f_regs_pre_fr
  have hrel0 : MachineRelPropCore V s0 f0 :=
    machineRelPropCore_op_frozenPool V hrel_regs_pre_fr hfrozen hicache
  let g0 : GhostUR := Iris.ORA.op g_pre (groundGhostUR h_frame hm_frame.2)
  have hg0 : ✓{0} g0 :=
    ghostUR_validN_op_groundGhost hvg_pre hm_frame.2
      (fun γ => by simpa [hh_pre, extractGroundHeapCore] using hd.2.1 γ)
      (fun γ k => by simpa [hh_pre, extractGroundHeapCore] using hd.2.2.1 γ k)
      (fun γ mp k bs h => hd.2.2.2 γ mp k bs (by simpa [hh_pre, extractGroundHeapCore] using h))
  let wSI : WorldURCore V DivW :=
    (authStateCore V s0,
      (authStopTraceEffCore onStop [s0] true [] (stateDit s0) memCap0 none true, (Iris.UORA.unit : GhostUR)))
  let wPool : WorldURCore V DivW := machineFragWorldCore V DivW (frozenPoolFragCore (V.stateMem s0) frozenDom)
  let wRegs : WorldURCore V DivW := machineFragWorldCore V DivW (fragRegsCore (V.stateRegs s0))
  let wPre : WorldURCore V DivW := (◯V f_pre, ((Iris.UORA.unit : StopTraceURCore State DivW), g_pre))
  let wEff0 : WorldURCore V DivW := stopTraceWorldCore V DivW (fragEffCore fEff0)
  let wCap : WorldURCore V DivW := stopTraceWorldCore V DivW (fragMemCapCore memCap0)
  let wSync : WorldURCore V DivW := stopTraceWorldCore V DivW (fragEffSyncedCore true)
  let wStop : WorldURCore V DivW := stopTraceWorldCore V DivW (fragStopTraceCore onStop)
  let wFr : WorldURCore V DivW := groundWorldCore V DivW h_frame hm_frame.2
  let stFrag0 : StopTraceFragURCore State DivW :=
    (((some (Iris.toAgree ⟨Sum.inl (fun _ => onStop)⟩), none), fun _ => none),
      Iris.ORA.op fEff0
        (Iris.ORA.op ({ memCap := some (Iris.toAgree ⟨memCap0⟩) } : EffFragCore DivW)
          ({ synced := some (Iris.toAgree ⟨true⟩) } : EffFragCore DivW)))
  let x0 : WorldURCore V DivW :=
    (Iris.ORA.op (authStateCore V s0) (◯V f0),
      (Iris.ORA.op (authStopTraceEffCore onStop [s0] true [] (stateDit s0) memCap0 none true) (◯V stFrag0),
        g0))
  have hv0 : ✓{0} x0 := by
    refine ⟨?_, ⟨?_, hg0⟩⟩
    · refine (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore V) (n := 0)).mpr ⟨hva, hsig, hinv, hrel0, ?_, ?_⟩
      · change ExclMonOptRel false (none • (some (.excl ⟨none⟩) • (f_pre.exclMon • none)))
        rw [hmon_pre]; trivial
      · have hfr_hw : f_pre_fr.hwMon = f_pre.hwMon := ucmra_unit_right_id
        have hregs_hw : HwMonRel V s0 f_regs_pre_fr.hwMon :=
          hwMonRel_op_fragRegsCore V (hfr_hw ▸ hhw_mon_pre) (hfr_hw ▸ hhw_pre)
        exact Iris.UORA.unit_left_id (x := f_regs_pre_fr.hwMon).symm ▸ hregs_hw
    · refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State DivW) (n := 0)).mpr
        ⟨?_, ?_, ?_, hEff0⟩
      · intro ag hag; injection hag with heq; subst heq; exact .rfl
      · intro _ h; exact nomatch h
      · intro _ _ h; exact nomatch h
  have hstFrag0_eq :
      (◯V stFrag0 : StopTraceURCore State DivW) =
        Iris.ORA.op (fragEffCore fEff0)
          (Iris.ORA.op (Iris.ORA.op (fragMemCapCore memCap0) (fragEffSyncedCore true))
            (fragStopTraceCore onStop)) := by
    unfold fragEffCore fragMemCapCore fragEffSyncedCore fragStopTraceCore fragStopTraceMonCore stFrag0
    change (◯V _ : StopTraceURCore State DivW) =
      ◯V (Iris.ORA.op ((((none, none), fun _ => none), fEff0) : StopTraceFragURCore State DivW)
        (Iris.ORA.op
          (Iris.ORA.op ((((none, none), fun _ => none), { memCap := some (Iris.toAgree ⟨memCap0⟩) }) : StopTraceFragURCore State DivW)
            ((((none, none), fun _ => none), { synced := some (Iris.toAgree ⟨true⟩) }) : StopTraceFragURCore State DivW))
          ((((some (Iris.toAgree ⟨Sum.inl (fun _ => onStop)⟩), none), fun _ => none), {}) : StopTraceFragURCore State DivW)))
    congr 1
  have hx0_eq : x0 = Iris.ORA.op wSI
      (Iris.ORA.op (Iris.ORA.op wPool (Iris.ORA.op wRegs (Iris.ORA.op wPre wEff0)))
        (Iris.ORA.op (Iris.ORA.op wCap wSync) (Iris.ORA.op wStop wFr))) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change Iris.ORA.op (authStateCore V s0) (◯V f0) =
        Iris.ORA.op (authStateCore V s0)
          (Iris.ORA.op
            (Iris.ORA.op (◯V (frozenPoolFragCore (V.stateMem s0) frozenDom))
              (Iris.ORA.op (◯V (fragRegsCore (V.stateRegs s0)))
                (Iris.ORA.op (◯V f_pre) Iris.UORA.unit)))
            (Iris.ORA.op (Iris.ORA.op Iris.UORA.unit Iris.UORA.unit)
              (Iris.ORA.op Iris.UORA.unit (◯V (groundPhysFragCore h_frame.phys)))))
      rw [ucmra_unit_right_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id]
      congr 1
      change (◯V (Iris.ORA.op (frozenPoolFragCore (V.stateMem s0) frozenDom)
          (Iris.ORA.op (fragRegsCore (V.stateRegs s0))
            (Iris.ORA.op f_pre (groundPhysFragCore h_frame.phys)))) : MachineURCore V) =
        ◯V (Iris.ORA.op
          (Iris.ORA.op (frozenPoolFragCore (V.stateMem s0) frozenDom)
            (Iris.ORA.op (fragRegsCore (V.stateRegs s0)) f_pre))
          (groundPhysFragCore h_frame.phys))
      congr 1
      rw [← Iris.ORA.assoc, ← Iris.ORA.assoc]
    · change Iris.ORA.op (authStopTraceEffCore onStop [s0] true [] (stateDit s0) memCap0 none true)
          (◯V stFrag0) =
        Iris.ORA.op (authStopTraceEffCore onStop [s0] true [] (stateDit s0) memCap0 none true)
          (Iris.ORA.op
            (Iris.ORA.op (Iris.UORA.unit : StopTraceURCore State DivW)
              (Iris.ORA.op Iris.UORA.unit (Iris.ORA.op Iris.UORA.unit (fragEffCore fEff0))))
            (Iris.ORA.op (Iris.ORA.op (fragMemCapCore memCap0) (fragEffSyncedCore true))
              (Iris.ORA.op (fragStopTraceCore onStop) Iris.UORA.unit)))
      rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id,
          ucmra_unit_right_id, hstFrag0_eq]
    · change Iris.ORA.op g_pre (groundGhostUR h_frame hm_frame.2) =
        Iris.ORA.op (Iris.UORA.unit : GhostUR)
          (Iris.ORA.op
            (Iris.ORA.op Iris.UORA.unit
              (Iris.ORA.op Iris.UORA.unit (Iris.ORA.op g_pre Iris.UORA.unit)))
            (Iris.ORA.op (Iris.ORA.op Iris.UORA.unit Iris.UORA.unit)
              (Iris.ORA.op Iris.UORA.unit (groundGhostUR h_frame hm_frame.2))))
      rw [ucmra_unit_right_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id,
          Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id,
          Iris.UORA.unit_left_id]
  have hown_self : ∀ w' : WorldURCore V DivW, ∀ hw' : ✓{0} w', (UPred.ownM w') 0 ⟨w', hw'⟩ :=
    fun _ _ => Iris.ORA.ordN_refl _
  have hsi_sat : iprop(StateInterpCore V DivW s0 ∗
      StopTraceEffInterpCore V DivW onStop [s0] true [] (stateDit s0) memCap0 none true) 0 ⟨wSI,
      Iris.ORA.validN_op_left (hx0_eq ▸ hv0)⟩ := by
    have hsi_eq :
        iprop(StateInterpCore V DivW s0 ∗
          StopTraceEffInterpCore V DivW onStop [s0] true [] (stateDit s0) memCap0 none true) = UPred.ownM wSI := by
      unfold StateInterpCore StateInterpOomMonCore StopTraceEffInterpCore StopTraceEffInterpMonCore
        stopTraceWorldCore
      rw [← (UPred.ownM_op _ _).to_eq]
      exact congrArg UPred.ownM
        (Prod.ext ucmra_unit_right_id (Prod.ext Iris.UORA.unit_left_id Iris.UORA.unit_left_id))
    rw [hsi_eq]; exact hown_self wSI _
  refine ⟨x0, hv0, wSI,
    Iris.ORA.op (Iris.ORA.op wPool (Iris.ORA.op wRegs (Iris.ORA.op wPre wEff0)))
      (Iris.ORA.op (Iris.ORA.op wCap wSync) (Iris.ORA.op wStop wFr)),
    Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq hx0_eq.symm), hsi_sat, ?_⟩
  refine ⟨Iris.ORA.op wPool (Iris.ORA.op wRegs (Iris.ORA.op wPre wEff0)),
    Iris.ORA.op (Iris.ORA.op wCap wSync) (Iris.ORA.op wStop wFr), Iris.ORA.ordN_refl _, ?_, ?_⟩
  · refine ⟨wPool, Iris.ORA.op wRegs (Iris.ORA.op wPre wEff0), Iris.ORA.ordN_refl _, hown_self wPool _, ?_⟩
    refine ⟨wRegs, Iris.ORA.op wPre wEff0, Iris.ORA.ordN_refl _, hown_self wRegs _, ?_⟩
    exact ⟨wPre, wEff0, Iris.ORA.ordN_refl _, hP_pre, hown_self wEff0 _⟩
  · refine ⟨Iris.ORA.op wCap wSync, Iris.ORA.op wStop wFr, Iris.ORA.ordN_refl _, ?_, ?_⟩
    · exact ⟨wCap, wSync, Iris.ORA.ordN_refl _, hown_self wCap _, hown_self wSync _⟩
    · exact ⟨wStop, wFr, Iris.ORA.ordN_refl _, hown_self wStop _, hown_self wFr _⟩

/-! ## OOM-Mode Ground Partial-Heap Bridge (`GroundHoldsAtOomRawCore`, `GroundHoldsAtOomEnvCore`) -/

/-- Step-0 world validity from `UserVaMappedCore`, `SigStateInvCore`, `MachineRelPropOomCore`,
    and `✓{0} g`. -/
theorem worldURCore_validN_of_oom_rel_ghost {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) {allowOom : Bool} {s : State}
    {f : MachineFragCore Regs LinuxUR} {g : GhostUR}
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s))
    (hsig : SigStateInvCore (V.stateOs s))
    (hrel : MachineRelPropOomCore V allowOom s f)
    (hg : ✓{0} g)
    (hinv : V.stateInv s := by trivial)
    (hmon : ✓ f.exclMon := by first | assumption | trivial)
    (hhw : HwMonRel V s f.hwMon := by first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    ✓{0} ((◯V f : MachineURCore V), ((Iris.UORA.unit : StopTraceURCore State DivW), g)) := by
  refine ⟨(Iris.View.frag_validN_iff (R := MachineViewRelCore V) (n := 0)).mpr ?_,
    ⟨Iris.UORA.unit_valid.validN, hg⟩⟩
  cases h : f.exclMon with
  | none => exact ⟨⟨(s, allowOom, false)⟩, hva, hsig, hinv, hrel, (by rw [h]; trivial), hhw⟩
  | some e =>
    cases e with
    | excl v =>
      cases hv : v.val with
      | none => exact ⟨⟨(s, allowOom, false)⟩, hva, hsig, hinv, hrel, (by rw [h]; cases v; cases hv; trivial), hhw⟩
      | some b => exact ⟨⟨(s, allowOom, b)⟩, hva, hsig, hinv, hrel, (by rw [h]; cases v; cases hv; rfl), hhw⟩
    | invalid => rw [h] at hmon; exact False.elim hmon

private theorem stripOom_groundPhysFragCore {Regs : Type} (p : BitVec 64 → Option GroundCell) :
    (groundPhysFragCore (Regs := Regs) p).stripOom = groundPhysFragCore p :=
  MachineFragCore.extLinux rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem stripOom_frozenPoolFragCore {Regs : Type} (m : Memory) (dom : BitVec 64 → Bool) :
    (frozenPoolFragCore (Regs := Regs) m dom).stripOom = frozenPoolFragCore m dom :=
  MachineFragCore.extLinux rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem stripOom_fragRegsCore {Regs : Type} (rb : Regs) :
    (fragRegsCore rb).stripOom = fragRegsCore rb :=
  MachineFragCore.extLinux rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem extractGroundHeapCore_matches_oom {State Regs : Type}
    (V : LinuxCpuView State Regs) {allowOom : Bool} {s : State}
    {f : MachineFragCore Regs LinuxUR} {g : GhostUR}
    (hrel : MachineRelPropOomCore V allowOom s f)
    (hg : ✓{0} g) :
    (extractGroundHeapCore (V.stateMem s) f g).Matches (V.stateMem s) :=
  extractGroundHeapCore_matches V (f := f.stripOom) (machineRelPropOomCore_stripOom V hrel) hg

theorem extractGroundHeapCore_disjoint_groundWorld_oom {State Regs : Type}
    (V : LinuxCpuView State Regs) {allowOom : Bool} {s : State}
    {f : MachineFragCore Regs LinuxUR} {g : GhostUR}
    {hf : GroundHeap} {hfv : hf.GhostValid}
    (hrel : MachineRelPropOomCore V allowOom s (f • groundPhysFragCore hf.phys))
    (hg : ✓{0} (g • groundGhostUR hf hfv)) :
    (extractGroundHeapCore (V.stateMem s) f g).Disjoint hf := by
  have hst : MachineRelPropCore V s (f.stripOom • groundPhysFragCore hf.phys) := by
    have h := machineRelPropOomCore_stripOom V hrel
    rwa [stripOom_op_core, stripOom_groundPhysFragCore] at h
  exact extractGroundHeapCore_disjoint_groundWorld V (f := f.stripOom) hst hg

theorem extractGroundHeapCore_sub_op_groundWorld_oom {State Regs : Type}
    (V : LinuxCpuView State Regs) {allowOom : Bool} {s : State}
    {f : MachineFragCore Regs LinuxUR} {g : GhostUR}
    {h1 : GroundHeap} {hv1 : h1.GhostValid}
    (hrel : MachineRelPropOomCore V allowOom s (groundPhysFragCore h1.phys • f))
    (hg : ✓{0} (groundGhostUR h1 hv1 • g)) :
    (h1.union (extractGroundHeapCore (V.stateMem s) f g)).Sub
      (extractGroundHeapCore (V.stateMem s) (groundPhysFragCore h1.phys • f)
        (groundGhostUR h1 hv1 • g)) := by
  have hst : MachineRelPropCore V s (groundPhysFragCore h1.phys • f.stripOom) := by
    have h := machineRelPropOomCore_stripOom V hrel
    rwa [stripOom_op_core, stripOom_groundPhysFragCore] at h
  exact extractGroundHeapCore_sub_op_groundWorld V (f := f.stripOom) hst hg

theorem machineRelPropOomCore_op_groundPhys {State Regs : Type} (V : LinuxCpuView State Regs)
    {allowOom : Bool} {s : State} {f : MachineFragCore Regs LinuxUR}
    {p : BitVec 64 → Option GroundCell}
    (hrel : MachineRelPropOomCore V allowOom s f)
    (hm : GroundHeap.PhysMatches p (V.stateMem s))
    (hdisj : ∀ a, physOfDataMem (V.stateMem s) f.dataMem a = none ∨ p a = none ∨
      ∃ b, physOfDataMem (V.stateMem s) f.dataMem a = some (.ro b) ∧ p a = some (.ro b)) :
    MachineRelPropOomCore V allowOom s (f • groundPhysFragCore p) := by
  cases allowOom with
  | false => exact machineRelPropCore_op_groundPhys V hrel hm hdisj
  | true =>
    have hst := machineRelPropCore_op_groundPhys V (machineRelPropOomCore_stripOom V hrel) hm hdisj
    rcases hst with ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, h10, h11, h12, h13, _, h15, h16, h17, h18, h19, _, h21⟩
    refine ⟨h1, h2, h3, h4, h5, h6, trivial, h8, h9, h10, h11, h12, h13, ?_, h15, h16, h17, h18, h19, ?_, h21⟩
    · change VaSlotsRelOomCore V.vaCfg (V.stateMem s) (f.vaSlots • {})
      rw [vaAccount_unit_right_id]
      exact hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · intro ag hag
      change Iris.ORA.op f.oomMode (none : Option (Iris.Agree (DiscreteVal Bool))) = some ag at hag
      rw [opt_op_none_id] at hag
      exact hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ag hag

theorem machineRelPropOomCore_op_regs {State Regs : Type} (V : LinuxCpuView State Regs)
    {allowOom : Bool} {s : State} {f : MachineFragCore Regs LinuxUR}
    (hregs_none : f.regs = none) (hrel : MachineRelPropOomCore V allowOom s f) :
    MachineRelPropOomCore V allowOom s (fragRegsCore (V.stateRegs s) • f) := by
  cases allowOom with
  | false => exact machineRelPropCore_op_regs V hregs_none hrel
  | true =>
    have hst := machineRelPropCore_op_regs V (show f.stripOom.regs = none from hregs_none)
      (machineRelPropOomCore_stripOom V hrel)
    rcases hst with ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, h10, h11, h12, h13, _, h15, h16, h17, h18, h19, _, h21⟩
    refine ⟨h1, h2, h3, h4, h5, h6, trivial, h8, h9, h10, h11, h12, h13, ?_, h15, h16, h17, h18, h19, ?_, h21⟩
    · change VaSlotsRelOomCore V.vaCfg (V.stateMem s) ({} • f.vaSlots)
      rw [vaAccount_unit_left_id]
      exact hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · intro ag hag
      change Iris.ORA.op (none : Option (Iris.Agree (DiscreteVal Bool))) f.oomMode = some ag at hag
      rw [opt_none_op_id] at hag
      exact hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ag hag

theorem machineRelPropOomCore_op_frozenPool {State Regs : Type} (V : LinuxCpuView State Regs)
    {allowOom : Bool} {s : State} {f : MachineFragCore Regs LinuxUR} {frozenDom : BitVec 64 → Bool}
    (hrel : MachineRelPropOomCore V allowOom s f)
    (hfrozen : ∀ a, frozenDom a = true →
      ((V.stateMem s).perm a = some Perm.rx ∨ (V.stateMem s).perm a = some Perm.ro) ∧
      (V.stateMem s).isLazyFree a = false)
    (hicache : ∀ a, frozenDom a = true → (V.stateMem s).perm a = some Perm.rx →
      5 ≤ V.stateIcacheRank s a := by intro _ _ _; exact Nat.le_refl 5) :
    MachineRelPropOomCore V allowOom s (frozenPoolFragCore (V.stateMem s) frozenDom • f) := by
  cases allowOom with
  | false => exact machineRelPropCore_op_frozenPool V hrel hfrozen hicache
  | true =>
    have hst := machineRelPropCore_op_frozenPool V (machineRelPropOomCore_stripOom V hrel) hfrozen hicache
    rcases hst with ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, h10, h11, h12, h13, _, h15, h16, h17, h18, h19, _, h21⟩
    refine ⟨h1, h2, h3, h4, h5, h6, trivial, h8, h9, h10, h11, h12, h13, ?_, h15, h16, h17, h18, h19, ?_, h21⟩
    · change VaSlotsRelOomCore V.vaCfg (V.stateMem s) ({} • f.vaSlots)
      rw [vaAccount_unit_left_id]
      exact hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · intro ag hag
      change Iris.ORA.op (none : Option (Iris.Agree (DiscreteVal Bool))) f.oomMode = some ag at hag
      rw [opt_none_op_id] at hag
      exact hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ag hag

theorem machineRelPropOomCore_op_oomAllowed {State Regs : Type} (V : LinuxCpuView State Regs)
    {s : State} {f : MachineFragCore Regs LinuxUR}
    (hrel : MachineRelPropOomCore V true s f) :
    MachineRelPropOomCore V true s (fragOomAllowedCore • f) := by
  rcases hrel with ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ExclOptRel _ (none • f.regs); rwa [opt_none_op_id]
  · change DfracAgreeOptRel _ (none • f.tpidr); rwa [opt_none_op_id]
  · intro a c hc; change Iris.ORA.op (none : Option DataCellUR) (f.dataMem a) = some c at hc
    rw [opt_none_op_id] at hc; exact h3 a c hc
  · intro a ag hag; change Iris.ORA.op (none : Option CodeCellUR) (f.codeMem a) = some ag at hag
    rw [opt_none_op_id] at hag; exact h4 a ag hag
  · intro a ag hag; change Iris.ORA.op (none : Option (Iris.Agree (DiscreteVal Bool))) (f.anonMem a) = some ag at hag
    rw [opt_none_op_id] at hag; exact h5 a ag hag
  · change ExclOptRel _ (none • f.brk); rwa [opt_none_op_id]
  · exact fdsRel_op_left_no_fs rfl rfl rfl rfl rfl rfl h8
  · change 0 + f.fdCredit.val ≤ freeDynamicFds (V.stateOs s).fs; simpa using h9
  · change ExclOptRel _ (none • f.stdin); rwa [opt_none_op_id]
  · change ExclOptRel _ (none • f.stdout); rwa [opt_none_op_id]
  · change ExclOptRel _ (none • f.stderr); rwa [opt_none_op_id]
  · change DfracAgreePredOptRel _ (none • f.fsEntries); rwa [opt_none_op_id]
  · change VaSlotsRelOomCore V.vaCfg (V.stateMem s) ({} • f.vaSlots); rwa [vaAccount_unit_left_id]
  · change ExclOptRel _ (none • f.sigActions); rwa [opt_none_op_id]
  · change ExclOptRel _ (none • f.sigAltStack); rwa [opt_none_op_id]
  · intro k hk; change ExclBound.opOpt none f.exclBound.bound = some k at hk; exact h17 k hk
  · change ExclOptRel _ (none • f.sigMask); rwa [opt_none_op_id]
  · change ExclOptRel _ (none • f.sigPending); rwa [opt_none_op_id]
  · intro ag hag
    change Iris.ORA.op (some (Iris.toAgree (DiscreteVal.mk true))) f.oomMode = some ag at hag
    cases hfm : f.oomMode with
    | none => rw [hfm, opt_op_none_id] at hag; exact (Option.some.inj hag).symm
    | some ag2 =>
      have hag2 := h20 ag2 hfm
      subst hag2
      rw [hfm] at hag
      change some (Iris.toAgree (DiscreteVal.mk true) • Iris.toAgree (DiscreteVal.mk true)) = some ag at hag
      rw [Iris.Agree.idemp] at hag
      exact (Option.some.inj hag).symm
  · exact ⟨⟨fun a ag hag => h21.1.1 a ag (by
        change Iris.ORA.op (none : Option CodeCellUR) (f.codeMem a) = some ag at hag
        rwa [opt_none_op_id] at hag),
      fun a r hr => h21.1.2 a r (by
        change Iris.ORA.op (none : Option _) (f.rxStage a) = some r at hr
        rwa [opt_none_op_id] at hr)⟩,
      fun p => by
        change MappedPageOptRel (V.stateMem s) p (none • f.mappedPages p)
        rw [opt_none_op_id]; exact h21.2 p⟩

theorem machineRelPropOomCore_op_physMem {State Regs : Type} (V : LinuxCpuView State Regs)
    {s : State} {f : MachineFragCore Regs LinuxUR} (n : Nat)
    (hrel : MachineRelPropOomCore V true s f) :
    MachineRelPropOomCore V true s (fragPhysMemCore n • f) := by
  rcases hrel with ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ExclOptRel _ (none • f.regs); rwa [opt_none_op_id]
  · change DfracAgreeOptRel _ (none • f.tpidr); rwa [opt_none_op_id]
  · intro a c hc; change Iris.ORA.op (none : Option DataCellUR) (f.dataMem a) = some c at hc
    rw [opt_none_op_id] at hc; exact h3 a c hc
  · intro a ag hag; change Iris.ORA.op (none : Option CodeCellUR) (f.codeMem a) = some ag at hag
    rw [opt_none_op_id] at hag; exact h4 a ag hag
  · intro a ag hag; change Iris.ORA.op (none : Option (Iris.Agree (DiscreteVal Bool))) (f.anonMem a) = some ag at hag
    rw [opt_none_op_id] at hag; exact h5 a ag hag
  · change ExclOptRel _ (none • f.brk); rwa [opt_none_op_id]
  · exact fdsRel_op_left_no_fs rfl rfl rfl rfl rfl rfl h8
  · change 0 + f.fdCredit.val ≤ freeDynamicFds (V.stateOs s).fs; simpa using h9
  · change ExclOptRel _ (none • f.stdin); rwa [opt_none_op_id]
  · change ExclOptRel _ (none • f.stdout); rwa [opt_none_op_id]
  · change ExclOptRel _ (none • f.stderr); rwa [opt_none_op_id]
  · change DfracAgreePredOptRel _ (none • f.fsEntries); rwa [opt_none_op_id]
  · change VaSlotsRelOomCore V.vaCfg (V.stateMem s) ({} • f.vaSlots); rwa [vaAccount_unit_left_id]
  · change ExclOptRel _ (none • f.sigActions); rwa [opt_none_op_id]
  · change ExclOptRel _ (none • f.sigAltStack); rwa [opt_none_op_id]
  · intro k hk; change ExclBound.opOpt none f.exclBound.bound = some k at hk; exact h17 k hk
  · change ExclOptRel _ (none • f.sigMask); rwa [opt_none_op_id]
  · change ExclOptRel _ (none • f.sigPending); rwa [opt_none_op_id]
  · intro ag hag; change Iris.ORA.op (none : Option (Iris.Agree (DiscreteVal Bool))) f.oomMode = some ag at hag
    rw [opt_none_op_id] at hag; exact h20 ag hag
  · exact ⟨⟨fun a ag hag => h21.1.1 a ag (by
        change Iris.ORA.op (none : Option CodeCellUR) (f.codeMem a) = some ag at hag
        rwa [opt_none_op_id] at hag),
      fun a r hr => h21.1.2 a r (by
        change Iris.ORA.op (none : Option _) (f.rxStage a) = some r at hr
        rwa [opt_none_op_id] at hr)⟩,
      fun p => by
        change MappedPageOptRel (V.stateMem s) p (none • f.mappedPages p)
        rw [opt_none_op_id]; exact h21.2 p⟩

private theorem machineRelPropOomCore_op_gib64_pool {State Regs : Type} (V : LinuxCpuView State Regs)
    {s : State} {f : MachineFragCore Regs LinuxUR} (p : VaPool)
    (hbw : f.vaSlots.brkWin = none)
    (hother : ∀ g' : VaGranularity, g' ≠ .gib64 → VaPool.Empty (f.vaSlots.pool g'))
    (hrel : MachineRelPropOomCore V true s f) :
    MachineRelPropOomCore V true s
      ({ os := { vaSlots := VaAccount.ofPool .gib64 p } : MachineFragCore Regs LinuxUR } • f) := by
  rcases hrel with ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, h10, h11, h12, h13, _, h15, h16, h17, h18, h19, h20, h21⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ExclOptRel _ (none • f.regs); rwa [opt_none_op_id]
  · change DfracAgreeOptRel _ (none • f.tpidr); rwa [opt_none_op_id]
  · intro a c hc; change Iris.ORA.op (none : Option DataCellUR) (f.dataMem a) = some c at hc
    rw [opt_none_op_id] at hc; exact h3 a c hc
  · intro a ag hag; change Iris.ORA.op (none : Option CodeCellUR) (f.codeMem a) = some ag at hag
    rw [opt_none_op_id] at hag; exact h4 a ag hag
  · intro a ag hag; change Iris.ORA.op (none : Option (Iris.Agree (DiscreteVal Bool))) (f.anonMem a) = some ag at hag
    rw [opt_none_op_id] at hag; exact h5 a ag hag
  · change ExclOptRel _ (none • f.brk); rwa [opt_none_op_id]
  · exact fdsRel_op_left_no_fs rfl rfl rfl rfl rfl rfl h8
  · change 0 + f.fdCredit.val ≤ freeDynamicFds (V.stateOs s).fs; simpa using h9
  · change ExclOptRel _ (none • f.stdin); rwa [opt_none_op_id]
  · change ExclOptRel _ (none • f.stdout); rwa [opt_none_op_id]
  · change ExclOptRel _ (none • f.stderr); rwa [opt_none_op_id]
  · change DfracAgreePredOptRel _ (none • f.fsEntries); rwa [opt_none_op_id]
  · change VaSlotsRelOomCore V.vaCfg (V.stateMem s) (VaAccount.ofPool .gib64 p • f.vaSlots)
    unfold VaSlotsRelOomCore
    have hbw' : (VaAccount.ofPool .gib64 p • f.vaSlots).brkWin = none := by
      change (VaAccount.ofPool .gib64 p).brkWin • f.vaSlots.brkWin = none
      rw [VaAccount.brkWin_ofPool, hbw]; rfl
    rw [hbw']
    refine ⟨.gib64, fun g' hg' => ?_, trivial⟩
    rw [VaAccount.pool_op, VaAccount.pool_ofPool_ne p hg']
    have he := hother g' hg'
    refine ⟨?_, fun addr sz => ?_⟩
    · change 0 + (f.vaSlots.pool g').val = 0; rw [he.1]
    · change 0 + (f.vaSlots.pool g').tokens addr sz = 0; rw [he.2 addr sz]
  · change ExclOptRel _ (Iris.ORA.op (none : Option _) f.sigActions); rwa [opt_none_op_id]
  · change ExclOptRel _ (Iris.ORA.op (none : Option _) f.sigAltStack); rwa [opt_none_op_id]
  · intro k hk; change ExclBound.opOpt none f.exclBound.bound = some k at hk; exact h17 k hk
  · change ExclOptRel _ (Iris.ORA.op (none : Option _) f.sigMask); rwa [opt_none_op_id]
  · change ExclOptRel _ (Iris.ORA.op (none : Option _) f.sigPending); rwa [opt_none_op_id]
  · intro ag hag; change Iris.ORA.op (none : Option (Iris.Agree (DiscreteVal Bool))) f.oomMode = some ag at hag
    rw [opt_none_op_id] at hag; exact h20 ag hag
  · exact ⟨⟨fun a ag hag => h21.1.1 a ag (by
        change Iris.ORA.op (none : Option CodeCellUR) (f.codeMem a) = some ag at hag
        rwa [opt_none_op_id] at hag),
      fun a r hr => h21.1.2 a r (by
        change Iris.ORA.op (none : Option _) (f.rxStage a) = some r at hr
        rwa [opt_none_op_id] at hr)⟩,
      fun p => by
        change MappedPageOptRel (V.stateMem s) p (none • f.mappedPages p)
        rw [opt_none_op_id]; exact h21.2 p⟩

/-- Bridge from `DataMemRel m (groundPhysFragCore h.phys).dataMem` (preserved across `.OutOfMemory`
    transitions by `SafeRunOomInvOrCore`) back to `h.Matches m`. -/
theorem dataMemRel_groundPhysFrag_matches {m : Memory} {h : GroundHeap}
    (hdm : DataMemRel m (groundPhysFragCore (Regs := Unit) h.phys).dataMem)
    (hv : h.GhostValid) :
    h.Matches m := by
  refine ⟨fun a c hc => ?_, hv⟩
  have hcell := hdm a (groundCellToDataCell c) (by dsimp only [groundPhysFragCore]; rw [hc]; rfl)
  cases c with
  | rw b =>
    obtain ⟨_, b', hag, hnlf, hr8, hperm⟩ := hcell
    have : b' = b := congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag.symm)
    subst this; exact ⟨hr8, hperm, hnlf⟩
  | ro b =>
    obtain ⟨_, b', hag, hnlf, hr8, hperm⟩ := hcell
    have : b' = b := congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag.symm)
    subst this; exact ⟨hr8, hperm, hnlf⟩
  | protNone => exact hcell
  | lazy => exact hcell

/-- OOM-mode (`allowOom = true`) state-indexed ground-heap holding predicate: `P` holds at some
    valid `(◯V f, ε, g)` satisfying `MachineRelPropOomCore V true s f` and projecting to `h` with
    `f.regs = none`. Allows `oomAllowed`, unbounded `.gib64` `vaSlots`, and relaxed `physMem`. -/
@[expose] def GroundHoldsAtOomRawCore {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type)
    (s : State) (h : GroundHeap) (P : Iris.UPred (WorldURCore V DivW)) : Prop :=
  ∃ (f : MachineFragCore Regs LinuxUR) (g : GhostUR) (hv : ✓{0} g)
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s))
    (hsig : SigStateInvCore (V.stateOs s)) (hinv : V.stateInv s)
    (_hregs : f.regs = none) (_hmon : f.exclMon = none)
    (_hhw_mon : f.hwMon.exclMonAddr = none) (hhw : HwMonRel V s f.hwMon)
    (hrel : MachineRelPropOomCore V true s f),
    h = extractGroundHeapCore (V.stateMem s) f g ∧
    P 0 ⟨(◯V f, ((Iris.UORA.unit : StopTraceURCore State DivW), g)),
      worldURCore_validN_of_oom_rel_ghost V DivW hva hsig hrel hv hinv (by rw [_hmon]; trivial) hhw⟩

theorem GroundHoldsAtRawCore.to_oom {State Regs : Type}
    {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {P : Iris.UPred (WorldURCore V DivW)}
    [hno : NoOomUPredCore V DivW P]
    (hp : GroundHoldsAtRawCore V DivW s h P) :
    GroundHoldsAtOomRawCore V DivW s h P := by
  obtain ⟨f, g, hv, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel, hh, hP⟩ := hp
  have hrel' : MachineRelPropOomCore V true s f.stripOom :=
    machineRelPropCore_to_oom_true V (machineRelPropOomCore_stripOom V hrel) rfl
  exact ⟨f.stripOom, g, hv, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel', hh, hno.strip 0 _ _ hP⟩

/-- Clear only `oomMode` (preserving `physBudget`, `vaSlots`, and every other field) on a
    `MachineFragCore Regs LinuxUR`. -/
@[expose] def MachineFragCore.clearOomMode {Regs : Type} (f : MachineFragCore Regs LinuxUR) :
    MachineFragCore Regs LinuxUR :=
  { f with os := { f.os with oomMode := none } }

theorem clearOomMode_op_core {Regs : Type} (a b : MachineFragCore Regs LinuxUR) :
    (a • b).clearOomMode = a.clearOomMode • b.clearOomMode :=
  MachineFragCore.extLinux rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl

theorem clearOomMode_of_eq_none {Regs : Type} (b : MachineFragCore Regs LinuxUR)
    (h : b.oomMode = none) : b.clearOomMode = b :=
  MachineFragCore.extLinux rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl h.symm

theorem machineRelPropOomCore_clearOomMode {State Regs : Type} (V : LinuxCpuView State Regs)
    {allowOom : Bool} {s : State} {f : MachineFragCore Regs LinuxUR}
    (h : MachineRelPropOomCore V allowOom s f) :
    MachineRelPropOomCore V allowOom s f.clearOomMode := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, _, h21⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    (fun _ hag => nomatch hag), h21⟩

/-- Strip the authoritative component and `oomMode` (while preserving `physBudget` and `vaSlots`)
    from a `MachineURCore` element. -/
@[expose] def clearOomModeMachineURCore {State Regs : Type} {V : LinuxCpuView State Regs}
    (m : MachineURCore V) : MachineURCore V :=
  ⟨none, m.frag.clearOomMode⟩

/-- Strip `oomMode` (while preserving `physBudget`, `vaSlots`, stop-trace, and ghost components)
    from a `WorldURCore` element. -/
@[expose] def clearOomModeWorldCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (w : WorldURCore V DivW) : WorldURCore V DivW :=
  (clearOomModeMachineURCore w.1, w.2)

theorem clearOomModeMachineURCore_op {State Regs : Type} {V : LinuxCpuView State Regs}
    (m1 m2 : MachineURCore V) :
    clearOomModeMachineURCore (m1 • m2) = clearOomModeMachineURCore m1 • clearOomModeMachineURCore m2 := by
  change (⟨none, (m1.frag • m2.frag).clearOomMode⟩ : MachineURCore V) =
    ⟨none, m1.frag.clearOomMode • m2.frag.clearOomMode⟩
  rw [clearOomMode_op_core]

theorem clearOomModeWorldCore_op {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (w1 w2 : WorldURCore V DivW) :
    clearOomModeWorldCore V DivW (w1 • w2) =
      clearOomModeWorldCore V DivW w1 • clearOomModeWorldCore V DivW w2 :=
  Prod.ext (clearOomModeMachineURCore_op w1.1 w2.1) rfl

theorem clearOomModeMachineURCore_validN {State Regs : Type} {V : LinuxCpuView State Regs}
    {n : Nat} {m : MachineURCore V} (hv : ✓{n} m) :
    ✓{n} (clearOomModeMachineURCore m) := by
  rcases m with ⟨auth, frag⟩
  cases auth with
  | none =>
    rcases hv with ⟨⟨s, allowOom, mon⟩, hrel⟩
    exact ⟨DiscreteVal.mk (s, allowOom, mon), hrel.1, hrel.2.1, hrel.2.2.1, machineRelPropOomCore_clearOomMode V hrel.2.2.2.1, hrel.2.2.2.2⟩
  | some p =>
    rcases p with ⟨dq, ag⟩
    rcases hv with ⟨_, ⟨⟨s, allowOom, mon⟩, _, hrel⟩⟩
    exact ⟨DiscreteVal.mk (s, allowOom, mon), hrel.1, hrel.2.1, hrel.2.2.1, machineRelPropOomCore_clearOomMode V hrel.2.2.2.1, hrel.2.2.2.2⟩

theorem clearOomModeWorldCore_validN {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {n : Nat} {w : WorldURCore V DivW} (hv : ✓{n} w) :
    ✓{n} (clearOomModeWorldCore V DivW w) :=
  ⟨clearOomModeMachineURCore_validN hv.1, hv.2⟩

/-- Predicates that do not depend on `oomMode` or `authState` (unlike `NoOomUPredCore`, these MAY
    freely own `physMem`, `vaSlotsAt`, and `vmaTokenAt`, enabling `GroundHoldsAt.to_oom_with_oomAllowed`
    for strict allocator heaps such as `MallocngHeap`). -/
class NoStrictOomModeCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (P : Iris.UPred (WorldURCore V DivW)) : Prop where
  clear : ∀ (n : Nat) (w : WorldURCore V DivW) (hv : ✓{n} w),
    P n ⟨w, hv⟩ → P n ⟨clearOomModeWorldCore V DivW w, clearOomModeWorldCore_validN V DivW hv⟩

theorem NoStrictOomModeCore.of_ownFrag {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {b : MachineFragCore Regs LinuxUR} (hnone : b.oomMode = none) :
    NoStrictOomModeCore V DivW (ownFragCore V DivW b) where
  clear n w hv h := by
    obtain ⟨z, hz⟩ := Iris.OrdIncN.ordN_incN h
    have hweq : w = machineFragWorldCore V DivW b • z :=
      Iris.OFE.Discrete.discrete_0 (hz.le (Nat.zero_le n))
    refine Iris.IncOrd.incN_ordN ⟨clearOomModeWorldCore V DivW z, Iris.OFE.Dist.of_eq ?_⟩
    change clearOomModeWorldCore V DivW w =
      machineFragWorldCore V DivW b • clearOomModeWorldCore V DivW z
    rw [hweq, clearOomModeWorldCore_op]
    congr 1
    refine Prod.ext ?_ rfl
    change (⟨none, b.clearOomMode⟩ : MachineURCore V) = ⟨none, b⟩
    rw [clearOomMode_of_eq_none b hnone]

theorem NoStrictOomModeCore.of_ownGhostSlot {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (s : GhostSchemaRaw) (γ : Nat) (x : GhostSlotCMRA s) :
    NoStrictOomModeCore V DivW (ownGhostSlotCore V DivW s γ x) where
  clear n w hv h := by
    obtain ⟨z, hz⟩ := Iris.OrdIncN.ordN_incN h
    have hweq : w = ghostWorldCore V DivW (ghostSingleton s γ x) • z :=
      Iris.OFE.Discrete.discrete_0 (hz.le (Nat.zero_le n))
    refine Iris.IncOrd.incN_ordN ⟨clearOomModeWorldCore V DivW z, Iris.OFE.Dist.of_eq ?_⟩
    change clearOomModeWorldCore V DivW w =
      ghostWorldCore V DivW (ghostSingleton s γ x) • clearOomModeWorldCore V DivW z
    rw [hweq, clearOomModeWorldCore_op]
    rfl

instance instNoStrictOomModeCore_pure {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (φ : Prop) : NoStrictOomModeCore V DivW (iprop(⌜φ⌝) : Iris.UPred (WorldURCore V DivW)) where
  clear _ _ _ h := h

instance instNoStrictOomModeCore_true {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type) :
    NoStrictOomModeCore V DivW (iprop(True) : Iris.UPred (WorldURCore V DivW)) where
  clear _ _ _ _ := trivial

instance instNoStrictOomModeCore_false {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type) :
    NoStrictOomModeCore V DivW (iprop(False) : Iris.UPred (WorldURCore V DivW)) where
  clear _ _ _ h := h

instance instNoStrictOomModeCore_sep {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (P Q : Iris.UPred (WorldURCore V DivW))
    [hP : NoStrictOomModeCore V DivW P] [hQ : NoStrictOomModeCore V DivW Q] :
    NoStrictOomModeCore V DivW iprop(P ∗ Q) where
  clear n w hv h := by
    rcases h with ⟨x1, x2, hord, hx1, hx2⟩
    obtain ⟨z, hz⟩ := Iris.OrdIncN.ordN_incN hord
    have hweq : w = (x1 • x2) • z := Iris.OFE.Discrete.discrete_0 (hz.le (Nat.zero_le n))
    have hv12 : ✓{n} (x1 • x2) := Iris.ORA.validN_op_left (hweq ▸ hv)
    have hv1 : ✓{n} x1 := Iris.ORA.validN_op_left hv12
    have hv2 : ✓{n} x2 := Iris.ORA.validN_op_left (Iris.ORA.comm (x := x1) ▸ hv12)
    refine ⟨clearOomModeWorldCore V DivW x1, clearOomModeWorldCore V DivW x2,
      Iris.IncOrd.incN_ordN ⟨clearOomModeWorldCore V DivW z, Iris.OFE.Dist.of_eq ?_⟩,
      hP.clear n x1 hv1 hx1, hQ.clear n x2 hv2 hx2⟩
    change clearOomModeWorldCore V DivW w =
      (clearOomModeWorldCore V DivW x1 • clearOomModeWorldCore V DivW x2) •
        clearOomModeWorldCore V DivW z
    rw [hweq, clearOomModeWorldCore_op, clearOomModeWorldCore_op]

instance instNoStrictOomModeCore_or {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (P Q : Iris.UPred (WorldURCore V DivW))
    [hP : NoStrictOomModeCore V DivW P] [hQ : NoStrictOomModeCore V DivW Q] :
    NoStrictOomModeCore V DivW iprop(P ∨ Q) where
  clear n w hv h :=
    h.elim (fun h1 => Or.inl (hP.clear n w hv h1)) (fun h2 => Or.inr (hQ.clear n w hv h2))

instance instNoStrictOomModeCore_and {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (P Q : Iris.UPred (WorldURCore V DivW))
    [hP : NoStrictOomModeCore V DivW P] [hQ : NoStrictOomModeCore V DivW Q] :
    NoStrictOomModeCore V DivW iprop(P ∧ Q) where
  clear n w hv h := ⟨hP.clear n w hv h.1, hQ.clear n w hv h.2⟩

instance instNoStrictOomModeCore_exists {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {α : Sort _} (Φ : α → Iris.UPred (WorldURCore V DivW))
    [hΦ : ∀ a, NoStrictOomModeCore V DivW (Φ a)] :
    NoStrictOomModeCore V DivW (Iris.BI.BIBase.exists Φ) where
  clear n w hv h := by
    rcases h with ⟨Q, ⟨a, rfl⟩, ha⟩
    exact ⟨Φ a, ⟨a, rfl⟩, (hΦ a).clear n w hv ha⟩

/-- Lift any strict `GroundHoldsAtRawCore V DivW s h P` (for `P` not asserting `oomMode = false`,
    even if `P` owns `physMem`, `vaSlotsAt`, and `vmaTokenAt`) into OOM mode paired with
    `oomAllowed` on the exact same ground heap `h`. -/
theorem GroundHoldsAtRawCore.to_oom_with_oomAllowed {State Regs : Type}
    {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {P : Iris.UPred (WorldURCore V DivW)}
    [hno : NoStrictOomModeCore V DivW P]
    (hp : GroundHoldsAtRawCore V DivW s h P) :
    GroundHoldsAtOomRawCore V DivW s h iprop(ownFragCore V DivW fragOomAllowedCore ∗ P) := by
  obtain ⟨f, g, hv, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel, hh, hP⟩ := hp
  have hrel_st : MachineRelPropCore V s f.clearOomMode :=
    machineRelPropOomCore_clearOomMode V hrel
  have hrel_oom : MachineRelPropOomCore V true s f.clearOomMode :=
    machineRelPropCore_to_oom_true V hrel_st rfl
  let f_comb : MachineFragCore Regs LinuxUR := fragOomAllowedCore • f.clearOomMode
  have hrel_comb : MachineRelPropOomCore V true s f_comb :=
    machineRelPropOomCore_op_oomAllowed V hrel_oom
  have hregs_comb : f_comb.regs = none := by
    change Iris.ORA.op (none : Option (Iris.Excl (DiscreteVal Regs))) f.regs = none
    rw [hregs]; rfl
  have hmon_comb : f_comb.exclMon = none := by
    change Iris.ORA.op (none : Option (Iris.Excl (DiscreteVal (Option Bool)))) f.exclMon = none
    rw [hmon]; rfl
  have hhw_eq_comb : f_comb.hwMon = f.hwMon := Iris.UORA.unit_left_id
  have hhw_mon_comb : f_comb.hwMon.exclMonAddr = none := hhw_eq_comb.symm ▸ hhw_mon
  have hhw_comb : HwMonRel V s f_comb.hwMon := hhw_eq_comb.symm ▸ hhw
  have hdm_eq : f_comb.dataMem = f.dataMem := funext fun a => by
    change Iris.ORA.op (none : Option DataCellUR) (f.dataMem a) = f.dataMem a
    exact opt_none_op_id _
  have hh_comb : h = extractGroundHeapCore (V.stateMem s) f_comb g := by
    rw [hh]; unfold extractGroundHeapCore; rw [hdm_eq]
  have hP_cl : P 0 ⟨(◯V f.clearOomMode, ((Iris.UORA.unit : StopTraceURCore State DivW), g)),
      worldURCore_validN_of_oom_rel_ghost V DivW hva hsig hrel_oom hv hinv (by change ✓ f.exclMon; rw [hmon]; trivial) hhw⟩ :=
    hno.clear 0 _ _ hP
  refine ⟨f_comb, g, hv, hva, hsig, hinv, hregs_comb, hmon_comb, hhw_mon_comb, hhw_comb, hrel_comb, hh_comb, ?_⟩
  refine ⟨machineFragWorldCore V DivW fragOomAllowedCore,
    (◯V f.clearOomMode, ((Iris.UORA.unit : StopTraceURCore State DivW), g)), ?_,
    Iris.ORA.ordN_refl _, hP_cl⟩
  exact Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq
    (Prod.ext rfl (Prod.ext Iris.UORA.unit_left_id Iris.UORA.unit_left_id)))

/-- Lift any strict OOM-neutral `GroundHoldsAtRawCore V DivW s h P` into OOM mode paired with
    `oomAllowed ∗ vaSlots 1` on the exact same ground heap `h`. -/
theorem GroundHoldsAtRawCore.to_oom_with_oomAllowed_vaSlots1 {State Regs : Type}
    {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {P : Iris.UPred (WorldURCore V DivW)}
    [hno : NoOomUPredCore V DivW P]
    (hp : GroundHoldsAtRawCore V DivW s h P) :
    GroundHoldsAtOomRawCore V DivW s h
      iprop(ownFragCore V DivW fragOomAllowedCore ∗
            ownFragCore V DivW (fragVaSlotsCore 1) ∗ P) := by
  obtain ⟨f, g, hv, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel, hh, hP⟩ := hp
  have hrel_strip : MachineRelPropOomCore V true s f.stripOom :=
    machineRelPropCore_to_oom_true V (machineRelPropOomCore_stripOom V hrel) rfl
  have hrel_va : MachineRelPropOomCore V true s (fragVaSlotsCore 1 • f.stripOom) := by
    have hbw : f.stripOom.vaSlots.brkWin = none := rfl
    have hother : ∀ g' : VaGranularity, g' ≠ .gib64 → VaPool.Empty (f.stripOom.vaSlots.pool g') :=
      fun g' _ => by cases g' <;> exact VaPool.empty_unit
    exact machineRelPropOomCore_op_gib64_pool V { val := 1 } hbw hother hrel_strip
  let f_comb : MachineFragCore Regs LinuxUR := fragOomAllowedCore • (fragVaSlotsCore 1 • f.stripOom)
  have hrel_comb : MachineRelPropOomCore V true s f_comb :=
    machineRelPropOomCore_op_oomAllowed V hrel_va
  have hregs_comb : f_comb.regs = none := by
    change Iris.ORA.op (none : Option (Iris.Excl (DiscreteVal Regs)))
      (Iris.ORA.op (none : Option (Iris.Excl (DiscreteVal Regs))) f.regs) = none
    rw [hregs]; rfl
  have hmon_comb : f_comb.exclMon = none := by
    change Iris.ORA.op (none : Option (Iris.Excl (DiscreteVal (Option Bool))))
      (Iris.ORA.op (none : Option (Iris.Excl (DiscreteVal (Option Bool)))) f.exclMon) = none
    rw [hmon]; rfl
  have hhw_eq_comb : f_comb.hwMon = f.hwMon :=
    (Iris.UORA.unit_left_id (x := (fragVaSlotsCore (Regs := Regs) 1 • f.stripOom).hwMon)).trans Iris.UORA.unit_left_id
  have hhw_mon_comb : f_comb.hwMon.exclMonAddr = none := hhw_eq_comb.symm ▸ hhw_mon
  have hhw_comb : HwMonRel V s f_comb.hwMon := hhw_eq_comb.symm ▸ hhw
  have hdm_eq : f_comb.dataMem = f.dataMem := funext fun a => by
    change Iris.ORA.op (none : Option DataCellUR)
      (Iris.ORA.op (none : Option DataCellUR) (f.dataMem a)) = f.dataMem a
    rw [opt_none_op_id, opt_none_op_id]
  have hh_comb : h = extractGroundHeapCore (V.stateMem s) f_comb g := by
    rw [hh]; unfold extractGroundHeapCore; rw [hdm_eq]
  have hP_strip : P 0 ⟨(◯V f.stripOom, ((Iris.UORA.unit : StopTraceURCore State DivW), g)),
      worldURCore_validN_of_oom_rel_ghost V DivW hva hsig hrel_strip hv hinv (by change ✓ f.exclMon; rw [hmon]; trivial) hhw⟩ :=
    hno.strip 0 _ _ hP
  refine ⟨f_comb, g, hv, hva, hsig, hinv, hregs_comb, hmon_comb, hhw_mon_comb, hhw_comb, hrel_comb, hh_comb, ?_⟩
  let rStrip : WorldURCore V DivW := (◯V f.stripOom, ((Iris.UORA.unit : StopTraceURCore State DivW), g))
  let rVa : WorldURCore V DivW := machineFragWorldCore V DivW (fragVaSlotsCore 1)
  let rOom : WorldURCore V DivW := machineFragWorldCore V DivW fragOomAllowedCore
  refine ⟨rOom, Iris.ORA.op rVa rStrip, ?_, Iris.ORA.ordN_refl _, ?_⟩
  · exact Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq
      (Prod.ext rfl (Prod.ext
        (by show Iris.ORA.op (Iris.UORA.unit : StopTraceURCore State DivW)
              (Iris.ORA.op (Iris.UORA.unit : StopTraceURCore State DivW) (Iris.UORA.unit : StopTraceURCore State DivW)) =
              (Iris.UORA.unit : StopTraceURCore State DivW)
            rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id])
        (by show Iris.ORA.op (Iris.UORA.unit : GhostUR) (Iris.ORA.op (Iris.UORA.unit : GhostUR) g) = g
            rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id]))))
  · exact ⟨rVa, rStrip, Iris.ORA.ordN_refl _, Iris.ORA.ordN_refl _, hP_strip⟩

theorem GroundHoldsExactCore.to_holdsAtOom {State Regs : Type}
    {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {P : Iris.UPred (WorldURCore V DivW)}
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s))
    (hsig : SigStateInvCore (V.stateOs s))
    (hm : h.Matches (V.stateMem s))
    (hp : GroundHoldsExactCore V DivW h P)
    (hinv : V.stateInv s := by trivial) :
    GroundHoldsAtOomRawCore V DivW s h P := by
  obtain ⟨hv, hP⟩ := hp
  have hrel : MachineRelPropOomCore V true s (groundPhysFragCore h.phys) :=
    machineRelPropCore_to_oom_true V (machineRelPropCore_groundPhysFragCore V hm.1) rfl
  exact ⟨groundPhysFragCore h.phys, groundGhostUR h hv, groundGhostUR_validN h hv,
    hva, hsig, hinv, rfl, rfl, rfl, hwMonRel_unit V s, hrel, (extractGroundHeapCore_groundWorld hm).symm,
    hP (worldURCore_validN_of_oom_rel_ghost V DivW hva hsig hrel (groundGhostUR_validN h hv) hinv)⟩

theorem GroundHoldsExactCore.sep_holdsAtOom {State Regs : Type}
    {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h1 h2 : GroundHeap} {P1 P2 : Iris.UPred (WorldURCore V DivW)}
    (hd : h1.Disjoint h2) (hm1 : h1.Matches (V.stateMem s))
    (hp1 : GroundHoldsExactCore V DivW h1 P1) (hp2 : GroundHoldsAtOomRawCore V DivW s h2 P2) :
    GroundHoldsAtOomRawCore V DivW s (h1.union h2) iprop(P1 ∗ P2) := by
  obtain ⟨hv1, hp1'⟩ := hp1
  obtain ⟨f2, g2, hvg2, hva, hsig, hinv, hregs2, hmon2, hhw_mon2, hhw2, hrel2, hh2, hp2'⟩ := hp2
  have hd_sym : h2.Disjoint h1 := GroundHeap.disjoint_symm hd
  have hrel_comb : MachineRelPropOomCore V true s (groundPhysFragCore h1.phys • f2) := by
    rw [Iris.ORA.comm]
    refine machineRelPropOomCore_op_groundPhys V hrel2 hm1.1 (fun a => ?_)
    simpa [hh2, extractGroundHeapCore] using hd_sym.1 a
  have hg_comb : ✓{0} (groundGhostUR h1 hv1 • g2) := by
    rw [Iris.ORA.comm]
    refine ghostUR_validN_op_groundGhost hvg2 hv1
      (fun γ => by simpa [hh2, extractGroundHeapCore] using hd_sym.2.1 γ)
      (fun γ k => by simpa [hh2, extractGroundHeapCore] using hd_sym.2.2.1 γ k)
      (fun γ mp k bs h => hd_sym.2.2.2 γ mp k bs (by simpa [hh2, extractGroundHeapCore] using h))
  have hregs_comb : (groundPhysFragCore (Regs := Regs) h1.phys • f2).regs = none := by
    change Iris.ORA.op (none : Option (Iris.Excl (DiscreteVal Regs))) f2.regs = none
    rw [hregs2]; rfl
  have hmon_comb : (groundPhysFragCore (Regs := Regs) h1.phys • f2).exclMon = none := by
    change Iris.ORA.op (none : Option (Iris.Excl (DiscreteVal (Option Bool)))) f2.exclMon = none
    rw [hmon2]; rfl
  have hhw_eq_comb : (groundPhysFragCore (Regs := Regs) h1.phys • f2).hwMon = f2.hwMon :=
    Iris.UORA.unit_left_id
  have hhw_mon_comb : (groundPhysFragCore (Regs := Regs) h1.phys • f2).hwMon.exclMonAddr = none := by
    rw [hhw_eq_comb]; exact hhw_mon2
  have hhw_comb : HwMonRel V s (groundPhysFragCore (Regs := Regs) h1.phys • f2).hwMon :=
    hhw_eq_comb.symm ▸ hhw2
  have hextract_eq :
      extractGroundHeapCore (V.stateMem s) (groundPhysFragCore h1.phys • f2)
        (groundGhostUR h1 hv1 • g2) =
        h1.union h2 := by
    have hp2_st : GroundHoldsAtRawCore V DivW s h2 iprop(emp) :=
      ⟨f2.stripOom, g2, hvg2, hva, hsig, hinv, hregs2, hmon2, hhw_mon2, hhw2, machineRelPropOomCore_stripOom V hrel2, hh2,
        Iris.IncOrd.incN_ordN ⟨_, Iris.OFE.Dist.of_eq Iris.UORA.unit_left_id.symm⟩⟩
    have hsep := GroundHoldsExactCore.sep_holdsAt hd hm1 (GroundHoldsExactCore.ownM V DivW hv1) hp2_st
    -- Directly compare via `extractGroundHeapCore` on `stripOom` since `stripOom` preserves `dataMem`.
    have hst_comb : MachineRelPropCore V s (groundPhysFragCore h1.phys • f2.stripOom) := by
      have h := machineRelPropOomCore_stripOom V hrel_comb
      rwa [stripOom_op_core, stripOom_groundPhysFragCore] at h
    have hsub1 : (h1.union h2).Sub (extractGroundHeapCore (V.stateMem s) (groundPhysFragCore h1.phys • f2)
        (groundGhostUR h1 hv1 • g2)) := by
      rw [hh2]
      exact extractGroundHeapCore_sub_op_groundWorld_oom V hrel_comb hg_comb
    -- Show exact equality directly using the strict extraction proof on `f2.stripOom`:
    clear hsep hp2_st hsub1
    rw [hh2]
    apply GroundHeap.ext
    · funext a
      dsimp only [GroundHeap.union, extractGroundHeapCore, physOfDataMem]
      have hdm : (groundPhysFragCore (Regs := Regs) h1.phys • f2).dataMem a =
          (h1.phys a).map groundCellToDataCell • f2.dataMem a := rfl
      rw [hdm]
      cases h1a : h1.phys a with
      | none => rw [Option.map_none, opt_none_op_id]
      | some gc =>
        cases hfa : f2.dataMem a with
        | none =>
          rw [Option.map_some, opt_op_none_id]
          have hg := hm1.1 a gc h1a
          cases gc with
          | rw b =>
            change (if (1 : Rat) = 1 then some (GroundCell.rw ((V.stateMem s).read8 a)) else _) =
              some (GroundCell.rw b)
            simp [hg.1]
          | ro b =>
            change some (GroundCell.ro ((V.stateMem s).read8 a)) = some (GroundCell.ro b)
            rw [hg.1]
          | protNone => rfl
          | lazy => rfl
        | some c2 =>
          have hcomb := hst_comb.2.2.1 a (groundCellToDataCell gc • c2) (by
            change (h1.phys a).map groundCellToDataCell • f2.dataMem a = _
            rw [h1a, hfa]; rfl)
          cases gc with
          | rw b =>
            rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨dq2, _⟩ | _
            · exact False.elim hcomb
            · exact False.elim hcomb
            · exact False.elim (dfrac_not_valid_op_own_one dq2
                (Iris.ORA.comm (x := Iris.DFrac.own 1) (y := dq2) ▸ hcomb.1))
            · exact False.elim hcomb
          | protNone | lazy =>
            rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨_, _⟩ | _ <;> exact False.elim hcomb
          | ro b =>
            have hg := hm1.1 a (.ro b) h1a
            rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨dq2, _⟩ | _
            · exact False.elim hcomb
            · exact False.elim hcomb
            · cases dq2 <;> exact congrArg (Option.some ∘ GroundCell.ro) hg.1
            · exact False.elim hcomb
    · funext γ
      dsimp only [GroundHeap.union, extractGroundHeapCore, authOfGhost]
      rw [ghostUR_op_car]
      cases h1a : h1.auth γ with
      | some mp1 =>
        have hne : ¬ (h1.auth γ = none ∧ ∀ k, h1.frag γ k = none) := fun h => by rw [h1a] at h; nomatch h.1
        have h1g := groundGhostUR_authNatMap_car_some (hv := hv1) hne
        rw [h1g]
        cases hgγ : (g2 .authNatMap).car γ with
        | none => rw [opt_op_none_id]; dsimp only; simp [groundNatMapView, h1a, agreeValOpt_toAgree]
        | some v2 =>
          have hv2a_none : v2.auth = none := by
            cases hva' : v2.auth with
            | none => rfl
            | some pa2 =>
              rcases pa2 with ⟨dq2, _⟩
              have hv := hg_comb .authNatMap γ
              rw [ghostUR_op_car, h1g, hgγ] at hv
              change ✓{0} (groundNatMapView h1 hv1 γ • v2) at hv
              dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op] at hv
              have hv1a : (groundNatMapView h1 hv1 γ).auth = some (.own 1, Iris.toAgree ⟨mp1⟩) := by
                simp [groundNatMapView, h1a]
              rw [hv1a, hva'] at hv
              exact False.elim (dfrac_not_validN_own_one_op dq2 hv.1)
          change (match (groundNatMapView h1 hv1 γ • v2).auth with
            | some (_, ag) => agreeValOpt ag | none => none) = _
          have hop_a : (groundNatMapView h1 hv1 γ • v2).auth =
              (groundNatMapView h1 hv1 γ).auth • v2.auth := rfl
          rw [hop_a, hv2a_none, opt_op_none_id]
          simp [groundNatMapView, h1a, agreeValOpt_toAgree]
      | none =>
        by_cases he : h1.auth γ = none ∧ ∀ k, h1.frag γ k = none
        · rw [groundGhostUR_authNatMap_car_none he, opt_none_op_id]
        · rw [groundGhostUR_authNatMap_car_some he]
          cases hgγ : (g2 .authNatMap).car γ with
          | none => rw [opt_op_none_id]; dsimp only; simp [groundNatMapView, h1a]
          | some v2 =>
            change (match (groundNatMapView h1 hv1 γ • v2).auth with
              | some (_, ag) => agreeValOpt ag | none => none) = _
            have hop_a : (groundNatMapView h1 hv1 γ • v2).auth =
                (groundNatMapView h1 hv1 γ).auth • v2.auth := rfl
            have hv1a : (groundNatMapView h1 hv1 γ).auth = none := by simp [groundNatMapView, h1a]
            rw [hop_a, hv1a, opt_none_op_id]
    · funext γ k
      dsimp only [GroundHeap.union, extractGroundHeapCore, fragOfGhost]
      rw [ghostUR_op_car]
      cases h1f : h1.frag γ k with
      | some bs1 =>
        have hne : ¬ (h1.auth γ = none ∧ ∀ k, h1.frag γ k = none) := fun h => by
          have := h.2 k; rw [h1f] at this; nomatch this
        have h1g := groundGhostUR_authNatMap_car_some (hv := hv1) hne
        rw [h1g]
        cases hgγ : (g2 .authNatMap).car γ with
        | none => rw [opt_op_none_id]; dsimp only; simp [groundNatMapView, h1f, agreeValOpt_toAgree]
        | some v2 =>
          have hv2f_none : v2.frag.car k = none := by
            cases hvf : v2.frag.car k with
            | none => rfl
            | some pf2 =>
              rcases pf2 with ⟨dq2, _⟩
              have hv := hg_comb .authNatMap γ
              rw [ghostUR_op_car, h1g, hgγ] at hv
              change ✓{0} (groundNatMapView h1 hv1 γ • v2) at hv
              have hv_frag : ✓{0} ((groundNatMapView h1 hv1 γ • v2).frag) := by
                dsimp only [Iris.ORA.ValidN, Iris.View.ValidN] at hv
                cases hva' : (groundNatMapView h1 hv1 γ • v2).auth with
                | none => rw [hva'] at hv; obtain ⟨a, hr⟩ := hv; exact Iris.IsViewRel.rel_validN 0 a _ hr
                | some _ => rw [hva'] at hv; obtain ⟨_, a, _, hr⟩ := hv; exact Iris.IsViewRel.rel_validN 0 a _ hr
              have hvk := hv_frag k
              change ✓{0} ((groundNatMapView h1 hv1 γ).frag.car k • v2.frag.car k) at hvk
              have hv1f : (groundNatMapView h1 hv1 γ).frag.car k =
                  some (.own 1, Iris.toAgree ⟨bs1⟩) := by simp [groundNatMapView, h1f]
              rw [hv1f, hvf] at hvk
              exact False.elim (dfrac_not_validN_own_one_op dq2 hvk.1)
          change (match (groundNatMapView h1 hv1 γ).frag.car k • v2.frag.car k with
            | some (_, ag) => agreeValOpt ag | none => none) = _
          rw [hv2f_none, opt_op_none_id]; simp [groundNatMapView, h1f, agreeValOpt_toAgree]
      | none =>
        by_cases he : h1.auth γ = none ∧ ∀ k, h1.frag γ k = none
        · rw [groundGhostUR_authNatMap_car_none he, opt_none_op_id]
        · rw [groundGhostUR_authNatMap_car_some he]
          cases hgγ : (g2 .authNatMap).car γ with
          | none => rw [opt_op_none_id]; dsimp only; simp [groundNatMapView, h1f]
          | some v2 =>
            change (match (groundNatMapView h1 hv1 γ).frag.car k • v2.frag.car k with
              | some (_, ag) => agreeValOpt ag | none => none) = _
            have hv1f : (groundNatMapView h1 hv1 γ).frag.car k = none := by simp [groundNatMapView, h1f]
            rw [hv1f, opt_none_op_id]
  refine ⟨Iris.ORA.op (groundPhysFragCore h1.phys) f2, groundGhostUR h1 hv1 • g2, hg_comb,
    hva, hsig, hinv, hregs_comb, hmon_comb, hhw_mon_comb, hhw_comb, hrel_comb, hextract_eq.symm, ?_⟩
  refine ⟨groundWorldCore V DivW h1 hv1, (◯V f2, ((Iris.UORA.unit : StopTraceURCore State DivW), g2)), ?_,
    hp1' (groundWorldCore_validN_of_matches V DivW hva hsig hm1 hinv), hp2'⟩
  exact Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq (Prod.ext rfl (Prod.ext Iris.UORA.unit_left_id rfl)))

theorem GroundHoldsAtRawCore.congr_state {State Regs : Type} {V : LinuxCpuView State Regs}
    {DivW : Type} {s1 s2 : State} {h : GroundHeap} {P : Iris.UPred (WorldURCore V DivW)}
    (hmem : V.stateMem s2 = V.stateMem s1)
    (hos : V.stateOs s2 = V.stateOs s1)
    (htp : V.stateTpidr s2 = V.stateTpidr s1)
    (hexcl : V.stateExclFails s2 = V.stateExclFails s1)
    (hp : GroundHoldsAtRawCore V DivW s1 h P)
    (hicache : ∀ a, V.stateIcacheRank s1 a ≤ V.stateIcacheRank s2 a := by intro _; exact Nat.le_refl _)
    (hinv : V.stateInv s1 → V.stateInv s2 := by intro h; exact h)
    (hzva : V.stateZvaGranule s2 = V.stateZvaGranule s1 := by rfl)
    (hcl : V.stateCacheLine s2 = V.stateCacheLine s1 := by rfl)
    (hcpu : V.stateCpuBits s2 = V.stateCpuBits s1 := by rfl) :
    GroundHoldsAtRawCore V DivW s2 h P := by
  obtain ⟨f, g, hvg, hva, hsig, hinv1, hregs, hmon, hhw_mon, hhw, hrel, hh, hP⟩ := hp
  have hhw2 : HwMonRel V s2 f.hwMon :=
    ⟨by rw [hhw_mon]; trivial, hzva ▸ hhw.2.1, hcl ▸ hhw.2.2.1, hcpu ▸ hhw.2.2.2⟩
  have hrel2 : MachineRelPropCore V s2 f := by
    unfold MachineRelPropCore at hrel ⊢
    rw [machineRelPropOomCore_iff_linux] at hrel ⊢
    rcases hrel with ⟨_, htp_rel, hexcl_rel, hic_rel, hlin_rel⟩
    refine ⟨by simp [ExclOptRel, hregs], htp ▸ htp_rel, hexcl ▸ hexcl_rel,
      ⟨fun a ag hag => Nat.le_trans (hic_rel.1 a ag hag) (hicache a),
       fun a r hr => by
         obtain ⟨b, hag, hperm, hnlf, hr8, hrk⟩ := hic_rel.2 a r hr
         exact ⟨b, hag, hmem ▸ hperm, hmem ▸ hnlf, hmem ▸ hr8, Nat.le_trans hrk (hicache a)⟩⟩,
      hmem ▸ hos ▸ hlin_rel⟩
  exact ⟨f, g, hvg, hmem ▸ hva, hos ▸ hsig, hinv hinv1, hregs, hmon, hhw_mon, hhw2, hrel2, hmem ▸ hh, hP⟩

namespace GroundHoldsAtOomRawCore

theorem congr_state {State Regs : Type} {V : LinuxCpuView State Regs}
    {DivW : Type} {s1 s2 : State} {h : GroundHeap} {P : Iris.UPred (WorldURCore V DivW)}
    (hmem : V.stateMem s2 = V.stateMem s1)
    (hos : V.stateOs s2 = V.stateOs s1)
    (htp : V.stateTpidr s2 = V.stateTpidr s1)
    (hexcl : V.stateExclFails s2 = V.stateExclFails s1)
    (hp : GroundHoldsAtOomRawCore V DivW s1 h P)
    (hicache : ∀ a, V.stateIcacheRank s1 a ≤ V.stateIcacheRank s2 a := by intro _; exact Nat.le_refl _)
    (hinv : V.stateInv s1 → V.stateInv s2 := by intro h; exact h)
    (hzva : V.stateZvaGranule s2 = V.stateZvaGranule s1 := by rfl)
    (hcl : V.stateCacheLine s2 = V.stateCacheLine s1 := by rfl)
    (hcpu : V.stateCpuBits s2 = V.stateCpuBits s1 := by rfl) :
    GroundHoldsAtOomRawCore V DivW s2 h P := by
  obtain ⟨f, g, hvg, hva, hsig, hinv1, hregs, hmon, hhw_mon, hhw, hrel, hh, hP⟩ := hp
  have hhw2 : HwMonRel V s2 f.hwMon :=
    ⟨by rw [hhw_mon]; trivial, hzva ▸ hhw.2.1, hcl ▸ hhw.2.2.1, hcpu ▸ hhw.2.2.2⟩
  have hrel2 : MachineRelPropOomCore V true s2 f := by
    rw [machineRelPropOomCore_iff_linux] at hrel ⊢
    rcases hrel with ⟨_, htp_rel, hexcl_rel, hic_rel, hlin_rel⟩
    refine ⟨by simp [ExclOptRel, hregs], htp ▸ htp_rel, hexcl ▸ hexcl_rel,
      ⟨fun a ag hag => Nat.le_trans (hic_rel.1 a ag hag) (hicache a),
       fun a r hr => by
         obtain ⟨b, hag, hperm, hnlf, hr8, hrk⟩ := hic_rel.2 a r hr
         exact ⟨b, hag, hmem ▸ hperm, hmem ▸ hnlf, hmem ▸ hr8, Nat.le_trans hrk (hicache a)⟩⟩,
      hmem ▸ hos ▸ hlin_rel⟩
  exact ⟨f, g, hvg, hmem ▸ hva, hos ▸ hsig, hinv hinv1, hregs, hmon, hhw_mon, hhw2, hrel2, hmem ▸ hh, hP⟩

theorem or_elim {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {P Q : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtOomRawCore V DivW s h iprop(P ∨ Q)) :
    GroundHoldsAtOomRawCore V DivW s h P ∨ GroundHoldsAtOomRawCore V DivW s h Q := by
  obtain ⟨f, g, hvg, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel, hh, hPQ⟩ := hp
  rcases hPQ with hP | hQ
  · exact Or.inl ⟨f, g, hvg, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel, hh, hP⟩
  · exact Or.inr ⟨f, g, hvg, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel, hh, hQ⟩

theorem matches_mem {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {P : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtOomRawCore V DivW s h P) : h.Matches (V.stateMem s) := by
  obtain ⟨f, g, hvg, _, _, _, _, _, _, _, hrel, rfl, _⟩ := hp
  exact extractGroundHeapCore_matches_oom V hrel hvg

theorem entails {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {P Q : Iris.UPred (WorldURCore V DivW)}
    (hent : P ⊢ Q) (hp : GroundHoldsAtOomRawCore V DivW s h P) :
    GroundHoldsAtOomRawCore V DivW s h Q := by
  obtain ⟨f, g, hvg, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel, hh, hP⟩ := hp
  exact ⟨f, g, hvg, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel, hh, hent 0 _ hP⟩

theorem exists_elim {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {α : Sort _} {s : State} {h : GroundHeap} {Φ : α → Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtOomRawCore V DivW s h iprop(∃ x, Φ x)) :
    ∃ x : α, GroundHoldsAtOomRawCore V DivW s h (Φ x) := by
  obtain ⟨f, g, hvg, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel, hh, Q, ⟨x, hQ⟩, hPx⟩ := hp
  subst hQ
  exact ⟨x, f, g, hvg, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel, hh, hPx⟩

theorem pure_elim {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {φ : Prop}
    (hp : GroundHoldsAtOomRawCore V DivW s h iprop(⌜φ⌝)) : φ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hφ⟩ := hp
  exact hφ

theorem pure_sep_elim {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {φ : Prop} {P : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtOomRawCore V DivW s h iprop(⌜φ⌝ ∗ P)) :
    φ ∧ GroundHoldsAtOomRawCore V DivW s h P := by
  obtain ⟨f, g, hvg, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel, hh, w1, w2, hdist, hφ, hP⟩ := hp
  have hle : w2 ≼ₒ{0} (◯V f, ((Iris.UORA.unit : StopTraceURCore State DivW), g)) :=
    (Iris.IncOrd.incN_ordN (Iris.ORA.incN_op_right 0 w1 w2)).trans hdist
  exact ⟨hφ, f, g, hvg, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel, hh, Iris.UPred.mono P hP hle (Nat.le_refl 0)⟩

/-- Project any OOM-neutral predicate from `GroundHoldsAtOomRawCore` back to strict
    `GroundHoldsAtRawCore`. -/
theorem to_strict_of_noOom {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {P : Iris.UPred (WorldURCore V DivW)}
    [hno : NoOomUPredCore V DivW P]
    (hp : GroundHoldsAtOomRawCore V DivW s h P) :
    GroundHoldsAtRawCore V DivW s h P := by
  obtain ⟨f, g, hvg, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel, hh, hP⟩ := hp
  have hstrip := hno.strip 0 _ (worldURCore_validN_of_oom_rel_ghost V DivW hva hsig hrel hvg hinv (by rw [hmon]; trivial) hhw) hP
  exact ⟨f.stripOom, g, hvg, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, machineRelPropOomCore_stripOom V hrel, hh, hstrip⟩

/-- Exact peeling of an `ownM (groundWorldCore V DivW h1 hv1)` left conjunct in OOM mode. -/
theorem peel_ownM {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h h1 : GroundHeap} {hv1 : h1.GhostValid}
    {P2 : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtOomRawCore V DivW s h iprop(UPred.ownM (groundWorldCore V DivW h1 hv1) ∗ P2)) :
    ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAtOomRawCore V DivW s h2 P2 := by
  obtain ⟨f, g, hvg, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel, hh, w1, w2, hord, hinc_ord, hP2⟩ := hp
  obtain ⟨r0, hdist⟩ := Iris.OrdIncN.ordN_incN hord
  obtain ⟨r1, hinc⟩ := Iris.OrdIncN.ordN_incN hinc_ord
  let r := r1 • r0
  have heq : (◯V f, ((Iris.UORA.unit : StopTraceURCore State DivW), g)) =
      groundWorldCore V DivW h1 hv1 • (r • w2) := by
    have h1eq := Iris.OFE.Discrete.discrete_0 hdist
    have h2eq := Iris.OFE.Discrete.discrete_0 hinc
    dsimp only [r] at h1eq h2eq ⊢
    rw [h1eq, h2eq]
    ac_rfl
  rcases h_rw2 : r • w2 with ⟨mr, str, gr⟩
  rw [h_rw2] at heq
  have hmr_eq : (◯V f : MachineURCore V) = (◯V (groundPhysFragCore h1.phys) : MachineURCore V) • mr :=
    congrArg Prod.fst heq
  have hstr_eq : (Iris.UORA.unit : StopTraceURCore State DivW) = Iris.ORA.op Iris.UORA.unit str :=
    congrArg (fun p => p.2.1) heq
  have hgr_eq : g = groundGhostUR h1 hv1 • gr := congrArg (fun p => p.2.2) heq
  have hstr_unit : str = Iris.UORA.unit := by
    rw [Iris.UORA.unit_left_id] at hstr_eq; exact hstr_eq.symm
  subst hstr_unit
  rcases mr with ⟨ma, f2⟩
  have hma_none : ma = none := by
    have ha := congrArg Iris.View.auth hmr_eq
    change none = Iris.ORA.op none ma at ha
    rw [opt_none_op_id] at ha; exact ha.symm
  subst hma_none
  have hf_eq : f = groundPhysFragCore h1.phys • f2 := congrArg Iris.View.frag hmr_eq
  have hrel_op : MachineRelPropOomCore V true s (groundPhysFragCore h1.phys • f2) := hf_eq ▸ hrel
  have hrel2 : MachineRelPropOomCore V true s f2 :=
    machineRelPropOomCore_mono V hrel_op ⟨groundPhysFragCore h1.phys, Iris.ORA.comm⟩
  have hregs2 : f2.regs = none := by
    have hr := congrArg MachineFragCore.regs hf_eq
    rw [hregs] at hr
    change none = Iris.ORA.op none f2.regs at hr
    rw [opt_none_op_id] at hr; exact hr.symm
  have hmon2 : f2.exclMon = none := by
    have hm := congrArg MachineFragCore.exclMon hf_eq
    rw [hmon] at hm
    change none = Iris.ORA.op none f2.exclMon at hm
    rw [opt_none_op_id] at hm; exact hm.symm
  have hhw_eq : f.hwMon = f2.hwMon :=
    (congrArg MachineFragCore.hwMon hf_eq).trans Iris.UORA.unit_left_id
  have hhw_mon2 : f2.hwMon.exclMonAddr = none := hhw_eq ▸ hhw_mon
  have hhw2 : HwMonRel V s f2.hwMon := hhw_eq ▸ hhw
  have hg_op : ✓{0} (groundGhostUR h1 hv1 • gr) := hgr_eq ▸ hvg
  have hgr_v : ✓{0} gr := cmra_validN_op_right hg_op
  have hP2' : P2 0 ⟨(◯V f2, ((Iris.UORA.unit : StopTraceURCore State DivW), gr)),
      worldURCore_validN_of_oom_rel_ghost V DivW hva hsig hrel2 hgr_v hinv (by rw [hmon2]; trivial) hhw2⟩ :=
    Iris.UPred.mono P2 hP2 (Iris.IncOrd.incN_ordN ⟨r, Iris.OFE.Dist.of_eq (h_rw2.symm.trans Iris.ORA.comm)⟩) (Nat.le_refl 0)
  have hd : h1.Disjoint (extractGroundHeapCore (V.stateMem s) f2 gr) :=
    GroundHeap.disjoint_symm
      (extractGroundHeapCore_disjoint_groundWorld_oom V
        (Iris.ORA.comm (x := groundPhysFragCore h1.phys) (y := f2) ▸ hrel_op)
        (Iris.ORA.comm (x := groundGhostUR h1 hv1) (y := gr) ▸ hg_op))
  have hsub : (h1.union (extractGroundHeapCore (V.stateMem s) f2 gr)).Sub h := by
    rw [hh, hf_eq, hgr_eq]
    exact extractGroundHeapCore_sub_op_groundWorld_oom V hrel_op hg_op
  exact ⟨extractGroundHeapCore (V.stateMem s) f2 gr, hd, hsub,
    f2, gr, hgr_v, hva, hsig, hinv, hregs2, hmon2, hhw_mon2, hhw2, hrel2, rfl, hP2'⟩

/-- Peel a `ptsToUninit` / `fragPtsToUninitCore` left conjunct cleanly in OOM mode. -/
theorem peel_fragPtsToUninit {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {addr : BitVec 64} {len : Nat}
    {P2 : Iris.UPred (WorldURCore V DivW)} (hlen : len ≤ 2 ^ 64)
    (hp : GroundHoldsAtOomRawCore V DivW s h
      iprop(ownFragCore V DivW (fragPtsToUninitCore addr len) ∗ P2)) :
    let h1 : GroundHeap :=
      { phys := fun a => if (a - addr).toNat < len then some (.rw ((V.stateMem s).read8 a)) else none }
    ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAtOomRawCore V DivW s h2 P2 := by
  intro h1
  obtain ⟨f, g, hvg, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel, hh, w1, w2, hord, hinc_ord, hP2⟩ := hp
  obtain ⟨r0, hdist⟩ := Iris.OrdIncN.ordN_incN hord
  obtain ⟨r1, hinc⟩ := Iris.OrdIncN.ordN_incN hinc_ord
  let r := r1 • r0
  have heq : (◯V f, ((Iris.UORA.unit : StopTraceURCore State DivW), g)) =
      machineFragWorldCore V DivW (fragPtsToUninitCore addr len) • (r • w2) := by
    have h1eq := Iris.OFE.Discrete.discrete_0 hdist
    have h2eq := Iris.OFE.Discrete.discrete_0 hinc
    dsimp only [r] at h1eq h2eq ⊢
    rw [h1eq, h2eq]
    ac_rfl
  rcases h_rw2 : r • w2 with ⟨mr, str, gr⟩
  rw [h_rw2] at heq
  have hmr_eq : (◯V f : MachineURCore V) =
      (◯V (fragPtsToUninitCore addr len) : MachineURCore V) • mr :=
    congrArg Prod.fst heq
  have hstr_eq : (Iris.UORA.unit : StopTraceURCore State DivW) = Iris.ORA.op Iris.UORA.unit str :=
    congrArg (fun p => p.2.1) heq
  have hgr_eq : g = Iris.ORA.op Iris.UORA.unit gr := congrArg (fun p => p.2.2) heq
  have hstr_unit : str = Iris.UORA.unit := by
    rw [Iris.UORA.unit_left_id] at hstr_eq; exact hstr_eq.symm
  subst hstr_unit
  rw [Iris.UORA.unit_left_id] at hgr_eq; subst hgr_eq
  rcases mr with ⟨ma, f2⟩
  have hma_none : ma = none := by
    have ha := congrArg Iris.View.auth hmr_eq
    change none = Iris.ORA.op none ma at ha; rw [opt_none_op_id] at ha; exact ha.symm
  subst hma_none
  have hf_eq : f = fragPtsToUninitCore addr len • f2 := congrArg Iris.View.frag hmr_eq
  have hrel_op : MachineRelPropOomCore V true s (fragPtsToUninitCore addr len • f2) := hf_eq ▸ hrel
  have hrel2 : MachineRelPropOomCore V true s f2 :=
    machineRelPropOomCore_mono V hrel_op ⟨fragPtsToUninitCore addr len, Iris.ORA.comm⟩
  have hregs2 : f2.regs = none := by
    have hr := congrArg MachineFragCore.regs hf_eq
    rw [hregs] at hr; change none = Iris.ORA.op none f2.regs at hr
    rw [opt_none_op_id] at hr; exact hr.symm
  have hmon2 : f2.exclMon = none := by
    have hm := congrArg MachineFragCore.exclMon hf_eq
    rw [hmon] at hm; change none = Iris.ORA.op none f2.exclMon at hm
    rw [opt_none_op_id] at hm; exact hm.symm
  have hhw_eq : f.hwMon = f2.hwMon :=
    (congrArg MachineFragCore.hwMon hf_eq).trans Iris.UORA.unit_left_id
  have hhw_mon2 : f2.hwMon.exclMonAddr = none := hhw_eq ▸ hhw_mon
  have hhw2 : HwMonRel V s f2.hwMon := hhw_eq ▸ hhw
  have hf2_disj : ∀ a, (a - addr).toNat < len → f2.dataMem a = none := by
    intro a ha
    cases hfa : f2.dataMem a with
    | none => rfl
    | some c2 =>
      have hcomb : (fragPtsToUninitCore (Regs := Regs) addr len • f2).dataMem a =
          some (Iris.ORA.op (Iris.Csum.inl (Iris.Excl.excl ⟨DataExclTag.uninit⟩)) c2) := by
        change (fragPtsToUninitCore (Regs := Regs) addr len).dataMem a • f2.dataMem a = _
        simp only [fragPtsToUninitCore, hlen, ↓reduceIte, ha, hfa]; rfl
      have hcell := hrel_op.2.2.1 a _ hcomb
      rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨_, _⟩ | _ <;> exact False.elim hcell
  have hP2' : P2 0 ⟨(◯V f2, ((Iris.UORA.unit : StopTraceURCore State DivW), g)),
      worldURCore_validN_of_oom_rel_ghost V DivW hva hsig hrel2 hvg hinv (by rw [hmon2]; trivial) hhw2⟩ :=
    Iris.UPred.mono P2 hP2 (Iris.IncOrd.incN_ordN ⟨r, Iris.OFE.Dist.of_eq (h_rw2.symm.trans Iris.ORA.comm)⟩) (Nat.le_refl 0)
  have hd : h1.Disjoint (extractGroundHeapCore (V.stateMem s) f2 g) := by
    refine ⟨fun a => ?_, fun _ => .inl rfl, fun _ _ => .inl rfl, fun _ _ _ _ hp => ?_⟩
    · by_cases ha : (a - addr).toNat < len
      · exact .inr (.inl (by simp [extractGroundHeapCore, physOfDataMem, hf2_disj a ha]))
      · exact .inl (by simp only [h1, ha, ↓reduceIte])
    · rcases hp with ⟨h1a, _⟩ | ⟨_, h1f⟩
      · nomatch h1a
      · nomatch h1f
  have hsub : (h1.union (extractGroundHeapCore (V.stateMem s) f2 g)).Sub h := by
    rw [hh, hf_eq]
    refine ⟨fun a c hc => ?_, fun γ mp ha => ha, fun γ k bs hf => hf⟩
    dsimp only [GroundHeap.union, h1, extractGroundHeapCore, physOfDataMem] at hc ⊢
    by_cases ha : (a - addr).toNat < len
    · simp only [ha, ↓reduceIte] at hc; injection hc with heq; subst heq
      have hcomb : (fragPtsToUninitCore (Regs := Regs) addr len • f2).dataMem a =
          some (.inl (.excl ⟨.uninit⟩)) := by
        change (fragPtsToUninitCore (Regs := Regs) addr len).dataMem a • f2.dataMem a = _
        simp only [fragPtsToUninitCore, hlen, ↓reduceIte, ha, hf2_disj a ha]; rfl
      rw [hcomb]; exact .inl rfl
    · simp only [ha, ↓reduceIte] at hc
      have hcomb : (fragPtsToUninitCore (Regs := Regs) addr len • f2).dataMem a = f2.dataMem a := by
        change (fragPtsToUninitCore (Regs := Regs) addr len).dataMem a • f2.dataMem a = _
        simp only [fragPtsToUninitCore, hlen, ↓reduceIte, ha]; exact opt_none_op_id _
      rw [hcomb]; exact .inl hc
  exact ⟨extractGroundHeapCore (V.stateMem s) f2 g, hd, hsub,
    f2, g, hvg, hva, hsig, hinv, hregs2, hmon2, hhw_mon2, hhw2, hrel2, rfl, hP2'⟩

private theorem machineRelPropOomCore_of_ownFrag_sep {State Regs : Type}
    {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {f1 : MachineFragCore Regs LinuxUR}
    {P2 : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtOomRawCore V DivW s h iprop(ownFragCore V DivW f1 ∗ P2)) :
    MachineRelPropOomCore V true s f1 := by
  obtain ⟨f, g, _, _, _, _, _, _, _, _, hrel, _, w1, w2, hord, hinc_ord, _⟩ := hp
  obtain ⟨r0, hdist⟩ := Iris.OrdIncN.ordN_incN hord
  obtain ⟨r1, hinc⟩ := Iris.OrdIncN.ordN_incN hinc_ord
  have h1 := Iris.OFE.Discrete.discrete_0 hdist
  have h2 := Iris.OFE.Discrete.discrete_0 hinc
  dsimp only at h1 h2
  have hm : (◯V f : MachineURCore V) = (◯V f1 : MachineURCore V) • ((r1.1 • w2.1) • r0.1) := by
    have hcomb : (◯V f, ((Iris.UORA.unit : StopTraceURCore State DivW), g)) =
        machineFragWorldCore V DivW f1 • ((r1 • w2) • r0) := by
      rw [h1, h2]; ac_rfl
    exact congrArg Prod.fst hcomb
  rcases hrw : (r1.1 • w2.1) • r0.1 with ⟨ma, f2⟩
  rw [hrw] at hm
  have hma : ma = none := by
    have := congrArg Iris.View.auth hm
    cases ma with
    | none => rfl
    | some _ => exact nomatch this
  subst hma
  have hf_eq : f = f1 • f2 := congrArg Iris.View.frag hm
  exact machineRelPropOomCore_mono V (hf_eq ▸ hrel) ⟨f2, rfl⟩

private theorem machineRelPropOomCore_of_ownFrag {State Regs : Type}
    {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {f1 : MachineFragCore Regs LinuxUR}
    (hp : GroundHoldsAtOomRawCore V DivW s h (ownFragCore V DivW f1)) :
    MachineRelPropOomCore V true s f1 := by
  obtain ⟨f, _, _, _, _, _, _, _, _, _, hrel, _, hinc_ord⟩ := hp
  obtain ⟨r1, hinc⟩ := Iris.OrdIncN.ordN_incN hinc_ord
  have h1 := Iris.OFE.Discrete.discrete_0 hinc
  dsimp only at h1
  have hm : (◯V f : MachineURCore V) = (◯V f1 : MachineURCore V) • r1.1 := congrArg Prod.fst h1
  rcases hr : r1.1 with ⟨ma, f2⟩
  rw [hr] at hm
  have hma : ma = none := by
    have := congrArg Iris.View.auth hm
    cases ma with | none => rfl | some _ => exact nomatch this
  subst hma
  have hf_eq : f = f1 • f2 := congrArg Iris.View.frag hm
  exact machineRelPropOomCore_mono V (hf_eq ▸ hrel) ⟨f2, rfl⟩

theorem fragPtsTo_len_le {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {addr : BitVec 64} {dq : Iris.DFrac}
    {bs : List (BitVec 8)} {P2 : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtOomRawCore V DivW s h iprop(ownFragCore V DivW (fragPtsToCore addr dq bs) ∗ P2)) :
    bs.length ≤ 2 ^ 64 := by
  have hrel := machineRelPropOomCore_of_ownFrag_sep hp
  exact Classical.byContradiction fun hgt => by
    have hcell := hrel.2.2.1 0#64 (.inr (.discard, badAgreeByte)) (by
      dsimp only [fragPtsToCore]; simp [hgt])
    obtain ⟨_, b, hag, _⟩ := hcell
    exact badAgreeByte_not_validN (hag ▸ Iris.Agree.toAgree_valid (a := DiscreteVal.mk b) 0)

theorem fragPtsToUninit_len_le {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {addr : BitVec 64} {len : Nat}
    {P2 : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtOomRawCore V DivW s h
      iprop(ownFragCore V DivW (fragPtsToUninitCore addr len) ∗ P2)) :
    len ≤ 2 ^ 64 := by
  have hrel := machineRelPropOomCore_of_ownFrag_sep hp
  exact Classical.byContradiction fun hgt =>
    hrel.2.2.1 0#64 .invalid (by dsimp only [fragPtsToUninitCore]; simp [hgt])

theorem fragProtNone_len_le {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {addr : BitVec 64} {len : Nat}
    {P2 : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtOomRawCore V DivW s h
      iprop(ownFragCore V DivW (fragProtNoneCore addr len) ∗ P2)) :
    len ≤ 2 ^ 64 := by
  have hrel := machineRelPropOomCore_of_ownFrag_sep hp
  exact Classical.byContradiction fun hgt =>
    hrel.2.2.1 0#64 .invalid (by dsimp only [fragProtNoneCore]; simp [hgt])

theorem fragLazyFree_len_le {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {addr : BitVec 64} {len : Nat}
    {P2 : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtOomRawCore V DivW s h
      iprop(ownFragCore V DivW (fragLazyFreeCore addr len) ∗ P2)) :
    len ≤ 2 ^ 64 := by
  have hrel := machineRelPropOomCore_of_ownFrag_sep hp
  exact Classical.byContradiction fun hgt =>
    hrel.2.2.1 0#64 .invalid (by dsimp only [fragLazyFreeCore]; simp [hgt])

theorem codeAt_sound {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hp : GroundHoldsAtOomRawCore V DivW s h (ownFragCore V DivW (fragCodeAtCore addr bs))) :
    bs.length ≤ 2 ^ 64 ∧
    ∀ i (hi : i < bs.length),
      (V.stateMem s).perm (addr + BitVec.ofNat 64 i) = some Perm.rx ∧
      (V.stateMem s).isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      (V.stateMem s).read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi := by
  have hrel := machineRelPropOomCore_of_ownFrag hp
  have hlen : bs.length ≤ 2 ^ 64 := Classical.byContradiction fun hgt => by
    have hcell := hrel.2.2.2.1 0#64 badAgreeByte (by dsimp only [fragCodeAtCore]; simp [hgt])
    obtain ⟨b, hag, _⟩ := hcell
    exact badAgreeByte_not_validN (hag ▸ Iris.Agree.toAgree_valid (a := DiscreteVal.mk b) 0)
  refine ⟨hlen, fun i hi => ?_⟩
  have hsub : ((addr + BitVec.ofNat 64 i) - addr).toNat = i := by
    rw [BitVec.add_comm addr (BitVec.ofNat 64 i), BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi hlen)
  have hcell := hrel.2.2.2.1 (addr + BitVec.ofNat 64 i) (Iris.toAgree ⟨bs[i]'hi⟩) (by
    dsimp only [fragCodeAtCore]; simp [hlen, hsub, hi])
  obtain ⟨b, hag, hperm, hnlf, hr8⟩ := hcell
  have hbeq : b = bs[i]'hi := congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag.symm)
  subst hbeq
  exact ⟨hperm, hnlf, hr8⟩

theorem ptsTo_discarded_sound {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hp : GroundHoldsAtOomRawCore V DivW s h (ownFragCore V DivW (fragPtsToCore addr .discard bs))) :
    bs.length ≤ 2 ^ 64 ∧
    ∀ i (hi : i < bs.length),
      ((V.stateMem s).perm (addr + BitVec.ofNat 64 i)).r = true ∧
      (V.stateMem s).isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      (V.stateMem s).read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi := by
  have hrel := machineRelPropOomCore_of_ownFrag hp
  have hlen : bs.length ≤ 2 ^ 64 := Classical.byContradiction fun hgt => by
    have hcell := hrel.2.2.1 0#64 (.inr (.discard, badAgreeByte)) (by
      dsimp only [fragPtsToCore]; simp [hgt])
    obtain ⟨_, b, hag, _⟩ := hcell
    exact badAgreeByte_not_validN (hag ▸ Iris.Agree.toAgree_valid (a := DiscreteVal.mk b) 0)
  refine ⟨hlen, fun i hi => ?_⟩
  have hsub : ((addr + BitVec.ofNat 64 i) - addr).toNat = i := by
    rw [BitVec.add_comm addr (BitVec.ofNat 64 i), BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi hlen)
  have hcell := hrel.2.2.1 (addr + BitVec.ofNat 64 i) (.inr (.discard, Iris.toAgree ⟨bs[i]'hi⟩)) (by
    dsimp only [fragPtsToCore]; simp [hlen, hsub, hi])
  obtain ⟨_, b, hag, hnlf, hr8, hperm⟩ := hcell
  have hbeq : b = bs[i]'hi := congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag.symm)
  subst hbeq
  exact ⟨hperm, hnlf, hr8⟩

theorem tpidrOwn_sound {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {dq : Iris.DFrac} {tp : BitVec 64}
    (hp : GroundHoldsAtOomRawCore V DivW s h (ownFragCore V DivW (fragTpidrCore dq tp))) :
    V.stateTpidr s = tp := by
  have hrel := machineRelPropOomCore_of_ownFrag hp
  exact (congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hrel.2.1.2)).symm

/-- Two positive `vaSlotsAt` tokens held simultaneously in `GroundHoldsAtOomRawCore` must share the
    same VA granularity (`VaSlotsRelOomCore` single-granularity disjointness). -/
theorem vaSlots_granularity_eq {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {g1 g2 : VaGranularity} {k1 k2 : Nat}
    {P : Iris.UPred (WorldURCore V DivW)}
    (hk1 : 0 < k1) (hk2 : 0 < k2)
    (hp : GroundHoldsAtOomRawCore V DivW s h
      iprop(ownFragCore V DivW (fragVaSlotsAtCore g1 k1) ∗
            ownFragCore V DivW (fragVaSlotsAtCore g2 k2) ∗ P)) :
    g1 = g2 := by
  have hp' : GroundHoldsAtOomRawCore V DivW s h
      iprop(ownFragCore V DivW (fragVaSlotsAtCore g1 k1 • fragVaSlotsAtCore g2 k2) ∗ P) := by
    refine hp.entails ?_
    rw [ownFragCore_op]
    exact Iris.BI.sep_assoc.2
  have hrel := machineRelPropOomCore_of_ownFrag_sep hp'
  exact Classical.byContradiction fun hne =>
    vaSlotsRelOomCore_disjoint_granularity V.vaCfg hne hk1 hk2 hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Mint an arbitrary `physMem n` fragment in OOM mode on the exact same ground heap `h`
    (`physBudget` is unconstrained in `MachineRelPropOomCore V true`). -/
theorem mint_physMem {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {P : Iris.UPred (WorldURCore V DivW)} (n : Nat)
    (hp : GroundHoldsAtOomRawCore V DivW s h P) :
    GroundHoldsAtOomRawCore V DivW s h iprop(ownFragCore V DivW (fragPhysMemCore n) ∗ P) := by
  obtain ⟨f, g, hv, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel, hh, hP⟩ := hp
  let f_comb : MachineFragCore Regs LinuxUR := fragPhysMemCore n • f
  have hrel_comb : MachineRelPropOomCore V true s f_comb :=
    machineRelPropOomCore_op_physMem V n hrel
  have hregs_comb : f_comb.regs = none := by
    change Iris.ORA.op (none : Option (Iris.Excl (DiscreteVal Regs))) f.regs = none
    rw [hregs]; rfl
  have hmon_comb : f_comb.exclMon = none := by
    change Iris.ORA.op (none : Option (Iris.Excl (DiscreteVal (Option Bool)))) f.exclMon = none
    rw [hmon]; rfl
  have hhw_eq_comb : f_comb.hwMon = f.hwMon := Iris.UORA.unit_left_id
  have hhw_mon_comb : f_comb.hwMon.exclMonAddr = none := hhw_eq_comb.symm ▸ hhw_mon
  have hhw_comb : HwMonRel V s f_comb.hwMon := hhw_eq_comb.symm ▸ hhw
  have hdm_eq : f_comb.dataMem = f.dataMem := funext fun a => by
    change Iris.ORA.op (none : Option DataCellUR) (f.dataMem a) = f.dataMem a
    exact opt_none_op_id _
  have hh_comb : h = extractGroundHeapCore (V.stateMem s) f_comb g := by
    rw [hh]; unfold extractGroundHeapCore; rw [hdm_eq]
  refine ⟨f_comb, g, hv, hva, hsig, hinv, hregs_comb, hmon_comb, hhw_mon_comb, hhw_comb, hrel_comb, hh_comb, ?_⟩
  refine ⟨machineFragWorldCore V DivW (fragPhysMemCore n),
    (◯V f, ((Iris.UORA.unit : StopTraceURCore State DivW), g)), ?_,
    Iris.ORA.ordN_refl _, hP⟩
  exact Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq
    (Prod.ext rfl (Prod.ext Iris.UORA.unit_left_id Iris.UORA.unit_left_id)))

private theorem mint_gib64_pool {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {P : Iris.UPred (WorldURCore V DivW)} (p : VaPool)
    (hp : GroundHoldsAtOomRawCore V DivW s h iprop(ownFragCore V DivW (fragVaSlotsCore 1) ∗ P)) :
    GroundHoldsAtOomRawCore V DivW s h
      iprop(ownFragCore V DivW ({ os := { vaSlots := VaAccount.ofPool .gib64 p } }) ∗
            ownFragCore V DivW (fragVaSlotsCore 1) ∗ P) := by
  obtain ⟨f, g, hv, hva, hsig, hinv, hregs, hmon, hhw_mon, hhw, hrel, hh, hP⟩ := hp
  have ⟨w1, w2, hord, hinc_ord, _⟩ := hP
  obtain ⟨r0, hdist⟩ := Iris.OrdIncN.ordN_incN hord
  obtain ⟨r1, hinc⟩ := Iris.OrdIncN.ordN_incN hinc_ord
  have h1 := Iris.OFE.Discrete.discrete_0 hdist
  have h2 := Iris.OFE.Discrete.discrete_0 hinc
  dsimp only at h1 h2
  have hm : (◯V f : MachineURCore V) =
      (◯V (fragVaSlotsCore 1) : MachineURCore V) • ((r1.1 • w2.1) • r0.1) := by
    have hcomb : (◯V f, ((Iris.UORA.unit : StopTraceURCore State DivW), g)) =
        machineFragWorldCore V DivW (fragVaSlotsCore 1) • ((r1 • w2) • r0) := by
      rw [h1, h2]; ac_rfl
    exact congrArg Prod.fst hcomb
  rcases hrw : (r1.1 • w2.1) • r0.1 with ⟨ma, f2⟩
  rw [hrw] at hm
  have hma : ma = none := by
    have := congrArg Iris.View.auth hm
    cases ma with | none => rfl | some _ => exact nomatch this
  subst hma
  have hf_eq : f = fragVaSlotsCore 1 • f2 := congrArg Iris.View.frag hm
  have hgib_pos : 1 ≤ (f.vaSlots.pool .gib64).val := by
    have hpool := congrArg (fun x : MachineFragCore Regs LinuxUR => (x.vaSlots.pool .gib64).val) hf_eq
    change (f.vaSlots.pool .gib64).val = 1 + (f2.vaSlots.pool .gib64).val at hpool
    omega
  have hva_rel := hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold VaSlotsRelOomCore at hva_rel
  have hbw : f.vaSlots.brkWin = none := by
    cases hbw_c : f.vaSlots.brkWin with
    | none => rfl
    | some z =>
      rw [hbw_c] at hva_rel
      cases z with
      | invalid => exact False.elim hva_rel
      | excl _ =>
        have hemp := (hva_rel.1 .gib64).1
        omega
  rw [hbw] at hva_rel
  obtain ⟨g0, hother0, _⟩ := hva_rel
  have hg0 : g0 = .gib64 := Classical.byContradiction fun hne => by
    have hemp := (hother0 .gib64 (Ne.symm hne)).1
    omega
  subst hg0
  let fAdd : MachineFragCore Regs LinuxUR := { os := { vaSlots := VaAccount.ofPool .gib64 p } }
  let f_comb : MachineFragCore Regs LinuxUR := fAdd • f
  have hrel_comb : MachineRelPropOomCore V true s f_comb :=
    machineRelPropOomCore_op_gib64_pool V p hbw hother0 hrel
  have hregs_comb : f_comb.regs = none := by
    change Iris.ORA.op (none : Option (Iris.Excl (DiscreteVal Regs))) f.regs = none
    rw [hregs]; rfl
  have hmon_comb : f_comb.exclMon = none := by
    change Iris.ORA.op (none : Option (Iris.Excl (DiscreteVal (Option Bool)))) f.exclMon = none
    rw [hmon]; rfl
  have hhw_eq_comb : f_comb.hwMon = f.hwMon := Iris.UORA.unit_left_id
  have hhw_mon_comb : f_comb.hwMon.exclMonAddr = none := hhw_eq_comb.symm ▸ hhw_mon
  have hhw_comb : HwMonRel V s f_comb.hwMon := hhw_eq_comb.symm ▸ hhw
  have hdm_eq : f_comb.dataMem = f.dataMem := funext fun a => by
    change Iris.ORA.op (none : Option DataCellUR) (f.dataMem a) = f.dataMem a
    exact opt_none_op_id _
  have hh_comb : h = extractGroundHeapCore (V.stateMem s) f_comb g := by
    rw [hh]; unfold extractGroundHeapCore; rw [hdm_eq]
  refine ⟨f_comb, g, hv, hva, hsig, hinv, hregs_comb, hmon_comb, hhw_mon_comb, hhw_comb, hrel_comb, hh_comb, ?_⟩
  refine ⟨machineFragWorldCore V DivW fAdd,
    (◯V f, ((Iris.UORA.unit : StopTraceURCore State DivW), g)), ?_,
    Iris.ORA.ordN_refl _, hP⟩
  exact Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq
    (Prod.ext rfl (Prod.ext Iris.UORA.unit_left_id Iris.UORA.unit_left_id)))

/-- Mint additional `.gib64` `vaSlots n` in OOM mode on the exact same ground heap `h` whenever
    `vaSlots 1` already pins the VA account to `.gib64`. -/
theorem mint_vaSlots {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {P : Iris.UPred (WorldURCore V DivW)} (n : Nat)
    (hp : GroundHoldsAtOomRawCore V DivW s h iprop(ownFragCore V DivW (fragVaSlotsCore 1) ∗ P)) :
    GroundHoldsAtOomRawCore V DivW s h
      iprop(ownFragCore V DivW (fragVaSlotsCore n) ∗
            ownFragCore V DivW (fragVaSlotsCore 1) ∗ P) :=
  mint_gib64_pool { val := n } hp

/-- Mint a `.gib64` `vmaToken base sz` in OOM mode on the exact same ground heap `h` whenever
    `vaSlots 1` already pins the VA account to `.gib64`. -/
theorem mint_vmaToken {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {P : Iris.UPred (WorldURCore V DivW)}
    (base : BitVec 64) (sz : Nat)
    (hp : GroundHoldsAtOomRawCore V DivW s h iprop(ownFragCore V DivW (fragVaSlotsCore 1) ∗ P)) :
    GroundHoldsAtOomRawCore V DivW s h
      iprop(ownFragCore V DivW (fragVmaTokenCore base sz) ∗
            ownFragCore V DivW (fragVaSlotsCore 1) ∗ P) :=
  mint_gib64_pool
    { tokens := fun a l => if (sz != 0) && (a == base && l == sz) then 1 else 0 } hp

theorem anonRange_sound {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {addr : BitVec 64} {len : Nat}
    (hp : GroundHoldsAtOomRawCore V DivW s h (ownFragCore V DivW (fragAnonRangeCore addr len))) :
    len ≤ 2 ^ 64 ∧
    ∀ i, i < len →
      ((V.stateMem s).perm (addr + BitVec.ofNat 64 i)).mapped = true →
      (V.stateMem s).isAnon (addr + BitVec.ofNat 64 i) = true := by
  have hrel := machineRelPropOomCore_of_ownFrag hp
  have hlen : len ≤ 2 ^ 64 := Classical.byContradiction fun hgt => by
    have h0 := (hrel.2.2.2.2.1 0#64 badAgreeAnon (by dsimp only [fragAnonRangeCore]; simp [hgt])).1
    have hft : (false : Bool) = true :=
      congrArg DiscreteVal.val (Iris.Agree.toAgree_inj (agree_eq_of_op_eq_toAgree h0))
    cases hft
  refine ⟨hlen, fun i hi => ?_⟩
  have hbv : addr + BitVec.ofNat 64 i - addr = BitVec.ofNat 64 i := by bv_omega
  have hsub : (addr + BitVec.ofNat 64 i - addr).toNat = i := by
    rw [hbv, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  exact (hrel.2.2.2.2.1 (addr + BitVec.ofNat 64 i) (Iris.toAgree (DiscreteVal.mk true))
    (by dsimp only [fragAnonRangeCore]; simp [hlen, hsub, hi])).2.1

theorem mappedPageTok_sound {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {p : Nat}
    (hp : GroundHoldsAtOomRawCore V DivW s h (ownFragCore V DivW (fragMappedPageTokCore p))) :
    p * 4096 + 4096 ≤ 2 ^ 64 ∧
    ∀ i < 4096, ((V.stateMem s).perm (BitVec.ofNat 64 (p * 4096 + i))).mapped = true := by
  have hrel := machineRelPropOomCore_of_ownFrag hp
  have hmp := hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p
  simpa [fragMappedPageTokCore, ofLinuxCore, LinuxMemFrag.fragMappedPageTok, MappedPageOptRel] using hmp

theorem mappedPageRange_sound {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {basePage count : Nat}
    (hp : GroundHoldsAtOomRawCore V DivW s h
      (ownFragCore V DivW (fragMappedPageRangeCore basePage count))) :
    ∀ q, basePage ≤ q → q < basePage + count →
      q * 4096 + 4096 ≤ 2 ^ 64 ∧
      ∀ i < 4096, ((V.stateMem s).perm (BitVec.ofNat 64 (q * 4096 + i))).mapped = true := by
  have hrel := machineRelPropOomCore_of_ownFrag hp
  intro q hlo hhi
  have hmp := hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 q
  simpa [fragMappedPageRangeCore, ofLinuxCore, LinuxMemFrag.fragMappedPageRange,
    MappedPageOptRel, hlo, hhi] using hmp

/-- Mint persistent `oomAllowed` directly on `GroundHeap.empty` in OOM mode. -/
theorem oomAllowed_holdsAtOom {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {s : State}
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s))
    (hsig : SigStateInvCore (V.stateOs s))
    (hinv : V.stateInv s := by trivial) :
    GroundHoldsAtOomRawCore V DivW s GroundHeap.empty (ownFragCore V DivW fragOomAllowedCore) := by
  have hrel : MachineRelPropOomCore V true s fragOomAllowedCore := by
    refine ⟨trivial, trivial, (fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
      (fun _ _ h => nomatch h), trivial, trivial,
      fdsRel_of_fs_fields_eq rfl rfl rfl rfl rfl rfl (fdsRel_unit (V.stateOs s).fs), Nat.zero_le _,
      trivial, trivial, trivial, trivial, ?_, trivial, trivial, (fun _ h => nomatch h),
      trivial, trivial, (fun ag hag => (Option.some.inj hag).symm), icacheRelCore_unit V s, (fun _ => trivial)⟩
    exact ⟨.gib64, fun g' _ => by cases g' <;> exact VaPool.empty_unit, trivial⟩
  refine ⟨fragOomAllowedCore, Iris.UORA.unit, Iris.UORA.unit_valid.validN,
    hva, hsig, hinv, rfl, rfl, rfl, hwMonRel_unit V s, hrel, ?_, Iris.ORA.ordN_refl _⟩
  exact GroundHeap.ext (funext fun _ => rfl) (funext fun _ => rfl) (funext fun _ => funext fun _ => rfl)

/-- Eliminate `bupd` from any OOM-valid initial fragment `f0` into a `GroundHoldsAtOomRawCore`
    witness (allows `fragOomAllowedCore` inside `f0` and `P`). -/
theorem of_frag_bupd_oom {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s0 : State} {f0 : MachineFragCore Regs LinuxUR} {rb : Regs}
    {P : Iris.UPred (WorldURCore V DivW)} (hns : NoStopUPredCore V DivW P)
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s0))
    (hsig : SigStateInvCore (V.stateOs s0))
    (hrel0 : MachineRelPropOomCore V true s0 f0)
    (hupd : ownFragCore V DivW f0 ⊢ |==> iprop(ownFragCore V DivW (fragRegsCore rb) ∗ P))
    (hinv : V.stateInv s0 := by trivial)
    (hmon0 : ✓ f0.exclMon := by first | assumption | trivial)
    (hhw0 : HwMonRel V s0 f0.hwMon := by first | assumption | exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) :
    rb = V.stateRegs s0 ∧
      ∃ h, h.Matches (V.stateMem s0) ∧ GroundHoldsAtOomRawCore V DivW s0 h P := by
  let mon0 : Bool :=
    match f0.exclMon with
    | some (.excl ⟨some b⟩) => b
    | _ => false
  have hmon0_rel : ExclMonOptRel mon0 f0.exclMon := by
    dsimp only [mon0]
    cases h : f0.exclMon with
    | none => trivial
    | some e =>
      cases e with
      | excl v =>
        cases hv : v.val with
        | none => cases v; cases hv; trivial
        | some b => cases v; cases hv; rfl
      | invalid => rw [h] at hmon0; exact False.elim hmon0
  let x0 : WorldURCore V DivW :=
    (◯V f0, ((Iris.UORA.unit : StopTraceURCore State DivW), Iris.UORA.unit))
  let xf : WorldURCore V DivW :=
    (authStateOomMonCore V true mon0 s0, ((Iris.UORA.unit : StopTraceURCore State DivW), Iris.UORA.unit))
  have hv0 : ✓{0} x0 :=
    worldURCore_validN_of_oom_rel_ghost V DivW hva hsig hrel0 Iris.UORA.unit_valid.validN hinv hmon0 hhw0
  have hvf : ✓{0} (x0 • xf) := by
    refine ⟨?_, ⟨Iris.UORA.unit_valid.validN, Iris.UORA.unit_valid.validN⟩⟩
    rw [Iris.ORA.comm]
    exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore V) (n := 0)).mpr ⟨hva, hsig, hinv, hrel0, hmon0_rel, hhw0⟩
  have hown0 : ownFragCore V DivW f0 0 ⟨x0, hv0⟩ := Iris.ORA.ordN_refl _
  have hbupd := hupd 0 ⟨x0, hv0⟩ hown0
  rcases hbupd 0 xf (Nat.le_refl 0) hvf with ⟨y, hvy, w1, w2, hord, hinc_ord, hP⟩
  obtain ⟨r0, hdist⟩ := Iris.OrdIncN.ordN_incN hord
  obtain ⟨r1, hinc⟩ := Iris.OrdIncN.ordN_incN hinc_ord
  let r := r1 • r0
  have heq : y = machineFragWorldCore V DivW (fragRegsCore rb) • (r • w2) := by
    have h1 := Iris.OFE.Discrete.discrete_0 hdist
    have h2 := Iris.OFE.Discrete.discrete_0 hinc
    dsimp only [r] at h1 h2 ⊢
    rw [h1, h2]
    ac_rfl
  rcases h_rw2 : r • w2 with ⟨mr, str, gr⟩
  have hvy_op : ✓{0} ((machineFragWorldCore V DivW (fragRegsCore rb) • (mr, (str, gr))) • xf) := by
    rw [← h_rw2, ← heq]; exact hvy
  have hmr_v : ✓{0} (((◯V (fragRegsCore rb) : MachineURCore V) • mr) • authStateOomMonCore V true mon0 s0) := hvy_op.1
  rcases mr with ⟨ma, f2⟩
  have hma_none : ma = none := by
    cases ma with
    | none => rfl
    | some pa =>
      rcases pa with ⟨dq, ag⟩
      have hcomm : ✓{0} (Iris.ORA.op
          (Iris.ORA.op (◯V (fragRegsCore rb) : MachineURCore V)
            (Iris.View.mk (some (dq, ag)) f2 : MachineURCore V))
          (authStateOomMonCore V true mon0 s0)) := hmr_v
      dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op, authStateOomMonCore, Iris.optionOp] at hcomm
      exact False.elim (dfrac_not_validN_op_own_one dq hcomm.1)
  subst hma_none
  have hauth_rel : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s0) ∧
      SigStateInvCore (V.stateOs s0) ∧
      V.stateInv s0 ∧
      MachineRelPropOomCore V true s0 (fragRegsCore rb • f2) ∧
      ExclMonOptRel mon0 (fragRegsCore rb • f2).exclMon ∧
      HwMonRel V s0 (fragRegsCore rb • f2).hwMon := by
    have hcomm : ✓{0} (Iris.ORA.op (authStateOomMonCore V true mon0 s0) (◯V (fragRegsCore rb • f2))) :=
      Iris.ORA.comm (x := (◯V (fragRegsCore rb • f2) : MachineURCore V)) (y := authStateOomMonCore V true mon0 s0) ▸ hmr_v
    exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore V) (n := 0)).mp hcomm
  have hrel_op : MachineRelPropOomCore V true s0 (fragRegsCore rb • f2) := hauth_rel.2.2.2.1
  have hmon_f2 : f2.exclMon = none :=
    (exclMonOptRel_op_some_frame_none hauth_rel.2.2.2.2.1).1
  have hhw_all : HwMonRel V s0 ((fragRegsCore rb).hwMon • f2.hwMon) := hauth_rel.2.2.2.2.2
  have hhw_mon_f2 : f2.hwMon.exclMonAddr = none :=
    (exclMonAddrRel_op_some_frame_none hhw_all.1).1
  have hhw_f2 : HwMonRel V s0 f2.hwMon :=
    hwMonRel_mono_left V (Iris.ORA.comm (x := (fragRegsCore rb).hwMon) (y := f2.hwMon) ▸ hhw_all)
  have hregs_f2 : f2.regs = none := by
    cases hrf : f2.regs with
    | none => rfl
    | some e =>
      have h1 := hrel_op.1
      change ExclOptRel _ (Iris.ORA.op (some (Iris.Excl.excl ⟨rb⟩)) f2.regs) at h1
      rw [hrf] at h1; exact False.elim h1
  have hrb_eq : rb = V.stateRegs s0 := by
    have h1 := hrel_op.1
    change ExclOptRel _ (Iris.ORA.op (some (Iris.Excl.excl ⟨rb⟩)) f2.regs) at h1
    rw [hregs_f2, opt_op_none_id] at h1
    exact h1.symm
  have hrel2 : MachineRelPropOomCore V true s0 f2 :=
    machineRelPropOomCore_mono V hrel_op ⟨fragRegsCore rb, Iris.ORA.comm⟩
  have hgr_v : ✓{0} gr := by
    have hg_tot : ✓{0} (Iris.ORA.op (Iris.ORA.op (Iris.UORA.unit : GhostUR) gr) Iris.UORA.unit) :=
      hvy_op.2.2
    rw [Iris.UORA.unit_left_id, ucmra_unit_right_id] at hg_tot
    exact hg_tot
  have hvy_rw2 : ✓{0} ((◯V f2 : MachineURCore V), (str, gr)) :=
    cmra_validN_op_right (Iris.ORA.validN_op_left hvy_op)
  have hP_rw2 : P 0 ⟨((◯V f2 : MachineURCore V), (str, gr)), hvy_rw2⟩ :=
    Iris.UPred.mono P hP (Iris.IncOrd.incN_ordN ⟨r, Iris.OFE.Dist.of_eq (h_rw2.symm.trans Iris.ORA.comm)⟩) (Nat.le_refl 0)
  have hP_clean : P 0 ⟨((◯V f2 : MachineURCore V), ((Iris.UORA.unit : StopTraceURCore State DivW), gr)),
      worldURCore_validN_of_oom_rel_ghost V DivW hva hsig hrel2 hgr_v hinv (by rw [hmon_f2]; trivial) hhw_f2⟩ :=
    hns 0 _ hvy_rw2 hP_rw2
  exact ⟨hrb_eq, extractGroundHeapCore (V.stateMem s0) f2 gr,
    extractGroundHeapCore_matches_oom V hrel2 hgr_v,
    f2, gr, hgr_v, hva, hsig, hinv, hregs_f2, hmon_f2, hhw_mon_f2, hhw_f2, hrel2, rfl, hP_clean⟩

end GroundHoldsAtOomRawCore

/-! ## Environment-Indexed OOM Ground Bridge (`GroundHoldsAtOomEnvCore`, `SepAllocEnvCore`) -/

/-- Memory-independent matching between a `DataCellUR` cell and a ground `GroundCell`. -/
@[expose] def DataCellMatchesGroundCell : DataCellUR → GroundCell → Prop
  | .inl (.excl ⟨.uninit⟩), .rw _ => True
  | .inl (.excl ⟨.protNone⟩), .protNone => True
  | .inl (.excl ⟨.lazyFree⟩), .lazy => True
  | .inr (.own q, ag), .rw b => q.val = 1 ∧ ag = Iris.toAgree ⟨b⟩
  | .inr (.discard, ag), .ro b => ag = Iris.toAgree ⟨b⟩
  | _, _ => False

theorem dataCellRel_of_matches_groundCell {m : Memory} {a : BitVec 64}
    {c : DataCellUR} {gc : GroundCell}
    (hgc : match gc with
      | .rw b => m.read8 a = b ∧ m.perm a = some Perm.rw ∧ m.isLazyFree a = false
      | .ro b => m.read8 a = b ∧ (m.perm a).r = true ∧ m.isLazyFree a = false
      | .protNone => m.perm a = some Perm.protNone ∧ m.isLazyFree a = false
      | .lazy => m.perm a = some Perm.rw)
    (hcm : DataCellMatchesGroundCell c gc) :
    DataCellRel m a c := by
  cases c with
  | inl e =>
    cases e with
    | excl t =>
      rcases t with ⟨tag⟩
      cases tag with
      | uninit =>
        cases gc with
        | rw b => exact ⟨hgc.2.1, hgc.2.2⟩
        | ro _ | protNone | lazy => exact False.elim hcm
      | protNone =>
        cases gc with
        | protNone => exact hgc
        | rw _ | ro _ | lazy => exact False.elim hcm
      | protNoneZero =>
        cases gc <;> exact False.elim hcm
      | lazyFree =>
        cases gc with
        | lazy => exact hgc
        | rw _ | ro _ | protNone => exact False.elim hcm
    | invalid => cases gc <;> exact False.elim hcm
  | inr p =>
    rcases p with ⟨dq, ag⟩
    cases dq with
    | own q =>
      cases gc with
      | rw b =>
        rcases hcm with ⟨hq1, hag⟩
        refine ⟨show q.val ≤ 1 by rw [hq1]; decide, b, hag, hgc.2.2, hgc.1, hgc.2.1⟩
      | ro _ | protNone | lazy => exact False.elim hcm
    | discard =>
      cases gc with
      | ro b => exact ⟨trivial, b, hcm, hgc.2.2, hgc.1, hgc.2.1⟩
      | rw _ | protNone | lazy => exact False.elim hcm
    | ownDiscard _ => cases gc <;> exact False.elim hcm
  | invalid => cases gc <;> exact False.elim hcm

theorem physOfDataMem_of_matches_groundCell {m : Memory} {a : BitVec 64}
    {dm : BitVec 64 → Option DataCellUR} {hp : BitVec 64 → Option GroundCell}
    (hm : GroundHeap.PhysMatches hp m)
    (hmatch : ∀ a, match dm a, hp a with
      | none, none => True
      | some c, some gc => DataCellMatchesGroundCell c gc
      | _, _ => False) :
    physOfDataMem m dm a = hp a := by
  have ha := hmatch a
  dsimp only [physOfDataMem]
  cases hdm : dm a with
  | none =>
    rw [hdm] at ha
    cases hpa : hp a with
    | none => rfl
    | some _ => rw [hpa] at ha; exact False.elim ha
  | some c =>
    rw [hdm] at ha
    cases hpa : hp a with
    | none => rw [hpa] at ha; exact False.elim ha
    | some gc =>
      rw [hpa] at ha
      have hgc := hm a gc hpa
      cases c with
      | inl e =>
        cases e with
        | excl t =>
          rcases t with ⟨tag⟩
          cases tag with
          | uninit =>
            cases gc with
            | rw b => exact congrArg (Option.some ∘ GroundCell.rw) hgc.1
            | ro _ | protNone | lazy => exact False.elim ha
          | protNone =>
            cases gc with
            | protNone => rfl
            | rw _ | ro _ | lazy => exact False.elim ha
          | protNoneZero =>
            cases gc <;> exact False.elim ha
          | lazyFree =>
            cases gc with
            | lazy => rfl
            | rw _ | ro _ | protNone => exact False.elim ha
        | invalid => cases gc <;> exact False.elim ha
      | inr p =>
        rcases p with ⟨dq, ag⟩
        cases dq with
        | own q =>
          cases gc with
          | rw b =>
            rcases ha with ⟨hq1, _⟩
            change (if q.val = 1 then some (GroundCell.rw (m.read8 a)) else _) = some (GroundCell.rw b)
            simp [hq1, hgc.1]
          | ro _ | protNone | lazy => exact False.elim ha
        | discard =>
          cases gc with
          | ro b => exact congrArg (Option.some ∘ GroundCell.ro) hgc.1
          | rw _ | protNone | lazy => exact False.elim ha
        | ownDiscard _ => cases gc <;> exact False.elim ha
      | invalid => cases gc <;> exact False.elim ha

/-- Structural characterization of `MachineFragCore` fragments valid in an OOM allocator
    environment (no registers, code, exclusive-monitor bound, `brkWin`, or fractional `dataMem`
    shares; when `gib64Only = true`, also no non-`.gib64` VA pools). -/
@[expose] def AllocEnvFragCore {Regs : Type} (gib64Only : Bool)
    (f : MachineFragCore Regs LinuxUR) : Prop :=
  f.regs = none ∧
  f.codeMem = (fun _ => none) ∧
  f.exclBound = {} ∧
  f.vaSlots.brkWin = none ∧
  (gib64Only = true → ∀ g' : VaGranularity, g' ≠ .gib64 → VaPool.Empty (f.vaSlots.pool g')) ∧
  (∀ a dq ag, f.dataMem a = some (.inr (dq, ag)) → dq = .own 1 ∨ dq = .discard) ∧
  f.rxStage = (fun _ => none) ∧
  f.exclMon = none ∧
  f.hwMon = {} ∧
  f.mappedPages = (fun _ => none) ∧
  (∀ a, f.dataMem a ≠ some (.inl (.excl ⟨.protNoneZero⟩)))

theorem allocEnvFragCore_unit {Regs : Type} {gib64Only : Bool} :
    AllocEnvFragCore gib64Only ({} : MachineFragCore Regs LinuxUR) :=
  ⟨rfl, rfl, rfl, rfl, fun _ g' _ => by cases g' <;> exact VaPool.empty_unit,
   (fun _ _ _ h => nomatch h), rfl, rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem allocEnvFragCore_op_of_rel {State Regs : Type} {V : LinuxCpuView State Regs} {s : State}
    {gib64Only : Bool} {f1 f2 : MachineFragCore Regs LinuxUR}
    (h1 : AllocEnvFragCore gib64Only f1) (h2 : AllocEnvFragCore gib64Only f2)
    (hrel : MachineRelPropOomCore V true s (f1 • f2)) :
    AllocEnvFragCore gib64Only (f1 • f2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change f1.regs • f2.regs = none; rw [h1.1, h2.1]; rfl
  · funext a; change f1.codeMem a • f2.codeMem a = none
    rw [h1.2.1, h2.2.1]; rfl
  · change f1.exclBound • f2.exclBound = {}; rw [h1.2.2.1, h2.2.2.1]; rfl
  · change f1.vaSlots.brkWin • f2.vaSlots.brkWin = none
    rw [h1.2.2.2.1, h2.2.2.2.1]; rfl
  · intro hg64 g' hg'
    change VaPool.Empty ((f1.vaSlots • f2.vaSlots).pool g')
    rw [VaAccount.pool_op]
    have he1 := h1.2.2.2.2.1 hg64 g' hg'
    have he2 := h2.2.2.2.2.1 hg64 g' hg'
    refine ⟨?_, fun addr sz => ?_⟩
    · change (f1.vaSlots.pool g').val + (f2.vaSlots.pool g').val = 0
      rw [he1.1, he2.1]
    · change (f1.vaSlots.pool g').tokens addr sz + (f2.vaSlots.pool g').tokens addr sz = 0
      rw [he1.2 addr sz, he2.2 addr sz]
  · intro a dq ag hda
    change f1.dataMem a • f2.dataMem a = some (.inr (dq, ag)) at hda
    cases hf1 : f1.dataMem a with
    | none =>
      rw [hf1, opt_none_op_id] at hda
      exact h2.2.2.2.2.2.1 a dq ag hda
    | some c1 =>
      cases hf2 : f2.dataMem a with
      | none =>
        rw [hf2, opt_op_none_id] at hda
        exact h1.2.2.2.2.2.1 a dq ag (hf1 ▸ hda)
      | some c2 =>
        rw [hf1, hf2] at hda
        have hcell := hrel.2.2.1 a (.inr (dq, ag)) (by
          change f1.dataMem a • f2.dataMem a = _; rw [hf1, hf2]; exact hda)
        cases c1 with
        | inl _ => cases c2 <;> cases hda
        | invalid => cases c2 <;> cases hda
        | inr p1 =>
          rcases p1 with ⟨dq1, ag1⟩
          cases c2 with
          | inl _ => cases hda
          | invalid => cases hda
          | inr p2 =>
            rcases p2 with ⟨dq2, ag2⟩
            have h1d := h1.2.2.2.2.2.1 a dq1 ag1 hf1
            have h2d := h2.2.2.2.2.2.1 a dq2 ag2 hf2
            have hpair : dq1 • dq2 = dq := by
              change some (Iris.Csum.inr (dq1 • dq2, ag1 • ag2)) = some (.inr (dq, ag)) at hda
              injection hda with hc; cases hc; rfl
            rcases h1d with rfl | rfl <;> rcases h2d with rfl | rfl
            · exact False.elim (dfrac_not_valid_op_own_one (.own 1) (hpair ▸ hcell.1))
            · exact False.elim (dfrac_not_valid_op_own_one .discard
                (Iris.ORA.comm (x := Iris.DFrac.own 1) (y := .discard) ▸ (hpair ▸ hcell.1)))
            · exact False.elim (dfrac_not_valid_op_own_one .discard (hpair ▸ hcell.1))
            · exact Or.inr (by rw [← hpair]; exact Iris.DFrac.op_discard)
  · funext a; change f1.rxStage a • f2.rxStage a = none
    rw [h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1]; rfl
  · change f1.exclMon • f2.exclMon = none
    rw [h1.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1]; rfl
  · change f1.hwMon • f2.hwMon = {}
    rw [h1.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1]; rfl
  · funext p; change f1.mappedPages p • f2.mappedPages p = none
    rw [h1.2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.1]; rfl
  · intro a hda
    change f1.dataMem a • f2.dataMem a = some (.inl (.excl ⟨.protNoneZero⟩)) at hda
    cases hf1 : f1.dataMem a with
    | none =>
      rw [hf1, opt_none_op_id] at hda
      exact h2.2.2.2.2.2.2.2.2.2.2 a hda
    | some c1 =>
      cases hf2 : f2.dataMem a with
      | none =>
        rw [hf2, opt_op_none_id] at hda
        exact h1.2.2.2.2.2.2.2.2.2.2 a (hf1 ▸ hda)
      | some c2 =>
        rw [hf1, hf2] at hda
        rcases c1 with (_ | _) | ⟨_, _⟩ | _ <;> rcases c2 with (_ | _) | ⟨_, _⟩ | _ <;> cases hda

theorem allocEnvFragCore_fragPtsTo_full {Regs : Type} {gib64Only : Bool}
    (addr : BitVec 64) (bs : List (BitVec 8)) :
    AllocEnvFragCore gib64Only (fragPtsToCore (Regs := Regs) addr (.own 1) bs) := by
  refine ⟨rfl, rfl, rfl, rfl, fun _ g' _ => by cases g' <;> exact VaPool.empty_unit, fun a dq ag h => ?_, rfl, rfl, rfl, rfl, ?_⟩
  · dsimp only [fragPtsToCore] at h
    split at h
    · split at h
      · injection h with h1; injection h1 with h2; exact Or.inl (Prod.mk.inj h2).1.symm
      · cases h
    · split at h
      · injection h with h1; injection h1 with h2; exact Or.inr (Prod.mk.inj h2).1.symm
      · cases h
  · intro a h; dsimp only [fragPtsToCore] at h
    split at h <;> first | (split at h <;> cases h) | cases h

theorem allocEnvFragCore_fragPtsTo_discard {Regs : Type} {gib64Only : Bool}
    (addr : BitVec 64) (bs : List (BitVec 8)) :
    AllocEnvFragCore gib64Only (fragPtsToCore (Regs := Regs) addr .discard bs) := by
  refine ⟨rfl, rfl, rfl, rfl, fun _ g' _ => by cases g' <;> exact VaPool.empty_unit, fun a dq ag h => ?_, rfl, rfl, rfl, rfl, ?_⟩
  · dsimp only [fragPtsToCore] at h
    split at h
    · split at h
      · injection h with h1; injection h1 with h2; exact Or.inr (Prod.mk.inj h2).1.symm
      · cases h
    · split at h
      · injection h with h1; injection h1 with h2; exact Or.inr (Prod.mk.inj h2).1.symm
      · cases h
  · intro a h; dsimp only [fragPtsToCore] at h
    split at h <;> first | (split at h <;> cases h) | cases h

theorem allocEnvFragCore_fragPtsToUninit {Regs : Type} {gib64Only : Bool}
    (addr : BitVec 64) (len : Nat) :
    AllocEnvFragCore gib64Only (fragPtsToUninitCore (Regs := Regs) addr len) := by
  refine ⟨rfl, rfl, rfl, rfl, fun _ g' _ => by cases g' <;> exact VaPool.empty_unit, fun a dq ag h => ?_, rfl, rfl, rfl, rfl, ?_⟩
  · dsimp only [fragPtsToUninitCore] at h
    split at h <;> first | (split at h <;> cases h) | cases h
  · intro a h; dsimp only [fragPtsToUninitCore] at h
    split at h <;> first | (split at h <;> cases h) | cases h

theorem allocEnvFragCore_fragProtNone {Regs : Type} {gib64Only : Bool}
    (addr : BitVec 64) (len : Nat) :
    AllocEnvFragCore gib64Only (fragProtNoneCore (Regs := Regs) addr len) := by
  refine ⟨rfl, rfl, rfl, rfl, fun _ g' _ => by cases g' <;> exact VaPool.empty_unit, fun a dq ag h => ?_, rfl, rfl, rfl, rfl, ?_⟩
  · dsimp only [fragProtNoneCore] at h
    split at h <;> first | (split at h <;> cases h) | cases h
  · intro a h; dsimp only [fragProtNoneCore] at h
    split at h <;> first | (split at h <;> cases h) | cases h

theorem allocEnvFragCore_fragLazyFree {Regs : Type} {gib64Only : Bool}
    (addr : BitVec 64) (len : Nat) :
    AllocEnvFragCore gib64Only (fragLazyFreeCore (Regs := Regs) addr len) := by
  refine ⟨rfl, rfl, rfl, rfl, fun _ g' _ => by cases g' <;> exact VaPool.empty_unit, fun a dq ag h => ?_, rfl, rfl, rfl, rfl, ?_⟩
  · dsimp only [fragLazyFreeCore] at h
    split at h <;> first | (split at h <;> cases h) | cases h
  · intro a h; dsimp only [fragLazyFreeCore] at h
    split at h <;> first | (split at h <;> cases h) | cases h

theorem allocEnvFragCore_fragAnonRange {Regs : Type} {gib64Only : Bool}
    (addr : BitVec 64) (len : Nat) :
    AllocEnvFragCore gib64Only (fragAnonRangeCore (Regs := Regs) addr len) :=
  ⟨rfl, rfl, rfl, rfl, fun _ g' _ => by cases g' <;> exact VaPool.empty_unit, (fun _ _ _ h => nomatch h), rfl, rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem allocEnvFragCore_fragBrk {Regs : Type} {gib64Only : Bool}
    (brkStart curBrk : BitVec 64) :
    AllocEnvFragCore gib64Only (fragBrkCore (Regs := Regs) brkStart curBrk) :=
  ⟨rfl, rfl, rfl, rfl, fun _ g' _ => by cases g' <;> exact VaPool.empty_unit, (fun _ _ _ h => nomatch h), rfl, rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem allocEnvFragCore_fragTpidr {Regs : Type} {gib64Only : Bool}
    (dq : Iris.DFrac) (tp : BitVec 64) :
    AllocEnvFragCore gib64Only (fragTpidrCore (Regs := Regs) dq tp) :=
  ⟨rfl, rfl, rfl, rfl, fun _ g' _ => by cases g' <;> exact VaPool.empty_unit, (fun _ _ _ h => nomatch h), rfl, rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem allocEnvFragCore_fragPhysMem {Regs : Type} {gib64Only : Bool} (n : Nat) :
    AllocEnvFragCore gib64Only (fragPhysMemCore (Regs := Regs) n) :=
  ⟨rfl, rfl, rfl, rfl, fun _ g' _ => by cases g' <;> exact VaPool.empty_unit, (fun _ _ _ h => nomatch h), rfl, rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem allocEnvFragCore_fragVaSlots {Regs : Type} {gib64Only : Bool} (k : Nat) :
    AllocEnvFragCore gib64Only (fragVaSlotsCore (Regs := Regs) k) :=
  ⟨rfl, rfl, rfl, rfl, fun _ g' hg' => by cases g' with | gib64 => exact absurd rfl hg' | _ => exact VaPool.empty_unit,
   (fun _ _ _ h => nomatch h), rfl, rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem allocEnvFragCore_fragVmaToken {Regs : Type} {gib64Only : Bool}
    (base : BitVec 64) (size : Nat) :
    AllocEnvFragCore gib64Only (fragVmaTokenCore (Regs := Regs) base size) :=
  ⟨rfl, rfl, rfl, rfl, fun _ g' hg' => by cases g' with | gib64 => exact absurd rfl hg' | _ => exact VaPool.empty_unit,
   (fun _ _ _ h => nomatch h), rfl, rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem allocEnvFragCore_fragVaSlotsAt {Regs : Type} (g : VaGranularity) (k : Nat) :
    AllocEnvFragCore false (fragVaSlotsAtCore (Regs := Regs) g k) :=
  ⟨rfl, rfl, rfl, by cases g <;> rfl, (fun h => Bool.false_ne_true h |>.elim), (fun _ _ _ h => nomatch h), rfl, rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem allocEnvFragCore_fragVmaTokenAt {Regs : Type} (g : VaGranularity)
    (base : BitVec 64) (size : Nat) :
    AllocEnvFragCore false (fragVmaTokenAtCore (Regs := Regs) g base size) :=
  ⟨rfl, rfl, rfl, by cases g <;> rfl, (fun h => Bool.false_ne_true h |>.elim), (fun _ _ _ h => nomatch h), rfl, rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem allocEnvFragCore_fragOomAllowed {Regs : Type} {gib64Only : Bool} :
    AllocEnvFragCore gib64Only (fragOomAllowedCore (Regs := Regs)) :=
  ⟨rfl, rfl, rfl, rfl, fun _ g' _ => by cases g' <;> exact VaPool.empty_unit, (fun _ _ _ h => nomatch h), rfl, rfl, rfl, rfl, fun _ h => nomatch h⟩

/-- Per-4KiB-page mapped-page predicate parameterized solely by a per-byte boolean indicator
    `mappedOk : BitVec 64 → Bool` (matching `MappedPageOptRel m` when
    `mappedOk := fun a => (m.perm a).mapped`). -/
@[expose] def MappedPageOptRelPred (mappedOk : BitVec 64 → Bool) (p : Nat)
    (o : Option (Iris.Excl Unit)) : Prop :=
  match o with
  | none => True
  | some .invalid => False
  | some (.excl ()) =>
    p * 4096 + 4096 ≤ 2 ^ 64 ∧
    ∀ i < 4096, mappedOk (BitVec.ofNat 64 (p * 4096 + i)) = true

theorem mappedPageOptRel_of_pred {m : Memory} {mappedOk : BitVec 64 → Bool}
    {p : Nat} {o : Option (Iris.Excl Unit)}
    (hmapped : ∀ a, mappedOk a = true → (m.perm a).mapped = true)
    (h : MappedPageOptRelPred mappedOk p o) :
    MappedPageOptRel m p o := by
  cases o with
  | none => trivial
  | some e => cases e with
    | invalid => exact False.elim h
    | excl u => exact ⟨h.1, fun i hi => hmapped _ (h.2 i hi)⟩

/-- Structural characterization of `MachineFragCore` fragments valid in a VM-aware OOM allocator
    environment (like `AllocEnvFragCore`, but admitting non-empty `f.mappedPages` VMA-page tokens
    tracked via `mappedOk`). -/
@[expose] def AllocEnvVmFragCore {Regs : Type} (gib64Only : Bool)
    (f : MachineFragCore Regs LinuxUR) : Prop :=
  f.regs = none ∧
  f.codeMem = (fun _ => none) ∧
  f.exclBound = {} ∧
  f.vaSlots.brkWin = none ∧
  (gib64Only = true → ∀ g' : VaGranularity, g' ≠ .gib64 → VaPool.Empty (f.vaSlots.pool g')) ∧
  (∀ a dq ag, f.dataMem a = some (.inr (dq, ag)) → dq = .own 1 ∨ dq = .discard) ∧
  f.rxStage = (fun _ => none) ∧
  f.exclMon = none ∧
  f.hwMon = {} ∧
  (∀ a, f.dataMem a ≠ some (.inl (.excl ⟨.protNoneZero⟩)))

theorem AllocEnvFragCore.toVm {Regs : Type} {gib64Only : Bool}
    {f : MachineFragCore Regs LinuxUR} (h : AllocEnvFragCore gib64Only f) :
    AllocEnvVmFragCore gib64Only f :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
   h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.2.2⟩

theorem allocEnvVmFragCore_unit {Regs : Type} {gib64Only : Bool} :
    AllocEnvVmFragCore gib64Only ({} : MachineFragCore Regs LinuxUR) :=
  allocEnvFragCore_unit.toVm

theorem allocEnvVmFragCore_op_of_rel {State Regs : Type} {V : LinuxCpuView State Regs} {s : State}
    {gib64Only : Bool} {f1 f2 : MachineFragCore Regs LinuxUR}
    (h1 : AllocEnvVmFragCore gib64Only f1) (h2 : AllocEnvVmFragCore gib64Only f2)
    (hrel : MachineRelPropOomCore V true s (f1 • f2)) :
    AllocEnvVmFragCore gib64Only (f1 • f2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change f1.regs • f2.regs = none; rw [h1.1, h2.1]; rfl
  · funext a; change f1.codeMem a • f2.codeMem a = none
    rw [h1.2.1, h2.2.1]; rfl
  · change f1.exclBound • f2.exclBound = {}; rw [h1.2.2.1, h2.2.2.1]; rfl
  · change f1.vaSlots.brkWin • f2.vaSlots.brkWin = none
    rw [h1.2.2.2.1, h2.2.2.2.1]; rfl
  · intro hg64 g' hg'
    change VaPool.Empty ((f1.vaSlots • f2.vaSlots).pool g')
    rw [VaAccount.pool_op]
    have he1 := h1.2.2.2.2.1 hg64 g' hg'
    have he2 := h2.2.2.2.2.1 hg64 g' hg'
    refine ⟨?_, fun addr sz => ?_⟩
    · change (f1.vaSlots.pool g').val + (f2.vaSlots.pool g').val = 0
      rw [he1.1, he2.1]
    · change (f1.vaSlots.pool g').tokens addr sz + (f2.vaSlots.pool g').tokens addr sz = 0
      rw [he1.2 addr sz, he2.2 addr sz]
  · intro a dq ag hda
    change f1.dataMem a • f2.dataMem a = some (.inr (dq, ag)) at hda
    cases hf1 : f1.dataMem a with
    | none =>
      rw [hf1, opt_none_op_id] at hda
      exact h2.2.2.2.2.2.1 a dq ag hda
    | some c1 =>
      cases hf2 : f2.dataMem a with
      | none =>
        rw [hf2, opt_op_none_id] at hda
        exact h1.2.2.2.2.2.1 a dq ag (hf1 ▸ hda)
      | some c2 =>
        rw [hf1, hf2] at hda
        have hcell := hrel.2.2.1 a (.inr (dq, ag)) (by
          change f1.dataMem a • f2.dataMem a = _; rw [hf1, hf2]; exact hda)
        cases c1 with
        | inl _ => cases c2 <;> cases hda
        | invalid => cases c2 <;> cases hda
        | inr p1 =>
          rcases p1 with ⟨dq1, ag1⟩
          cases c2 with
          | inl _ => cases hda
          | invalid => cases hda
          | inr p2 =>
            rcases p2 with ⟨dq2, ag2⟩
            have h1d := h1.2.2.2.2.2.1 a dq1 ag1 hf1
            have h2d := h2.2.2.2.2.2.1 a dq2 ag2 hf2
            have hpair : dq1 • dq2 = dq := by
              change some (Iris.Csum.inr (dq1 • dq2, ag1 • ag2)) = some (.inr (dq, ag)) at hda
              injection hda with hc; cases hc; rfl
            rcases h1d with rfl | rfl <;> rcases h2d with rfl | rfl
            · exact False.elim (dfrac_not_valid_op_own_one (.own 1) (hpair ▸ hcell.1))
            · exact False.elim (dfrac_not_valid_op_own_one .discard
                (Iris.ORA.comm (x := Iris.DFrac.own 1) (y := .discard) ▸ (hpair ▸ hcell.1)))
            · exact False.elim (dfrac_not_valid_op_own_one .discard (hpair ▸ hcell.1))
            · exact Or.inr (by rw [← hpair]; exact Iris.DFrac.op_discard)
  · funext a; change f1.rxStage a • f2.rxStage a = none
    rw [h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1]; rfl
  · change f1.exclMon • f2.exclMon = none
    rw [h1.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1]; rfl
  · change f1.hwMon • f2.hwMon = {}
    rw [h1.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1]; rfl
  · intro a hda
    change f1.dataMem a • f2.dataMem a = some (.inl (.excl ⟨.protNoneZero⟩)) at hda
    cases hf1 : f1.dataMem a with
    | none =>
      rw [hf1, opt_none_op_id] at hda
      exact h2.2.2.2.2.2.2.2.2.2 a hda
    | some c1 =>
      cases hf2 : f2.dataMem a with
      | none =>
        rw [hf2, opt_op_none_id] at hda
        exact h1.2.2.2.2.2.2.2.2.2 a (hf1 ▸ hda)
      | some c2 =>
        rw [hf1, hf2] at hda
        rcases c1 with (_ | _) | ⟨_, _⟩ | _ <;> rcases c2 with (_ | _) | ⟨_, _⟩ | _ <;> cases hda

theorem allocEnvVmFragCore_fragMappedPageTok {Regs : Type} {gib64Only : Bool} (p : Nat) :
    AllocEnvVmFragCore gib64Only (fragMappedPageTokCore (Regs := Regs) p) :=
  ⟨rfl, rfl, rfl, rfl, fun _ g' _ => by cases g' <;> exact VaPool.empty_unit,
   (fun _ _ _ h => nomatch h), rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem allocEnvVmFragCore_fragMappedPageRange {Regs : Type} {gib64Only : Bool}
    (basePage count : Nat) :
    AllocEnvVmFragCore gib64Only (fragMappedPageRangeCore (Regs := Regs) basePage count) :=
  ⟨rfl, rfl, rfl, rfl, fun _ g' _ => by cases g' <;> exact VaPool.empty_unit,
   (fun _ _ _ h => nomatch h), rfl, rfl, rfl, fun _ h => nomatch h⟩

/-- Environment-indexed OOM-mode ground holding predicate parameterized solely by
    `(os : LinuxOsState)`, `(tp : BitVec 64)`, `(anonOk : BitVec 64 → Bool)`, and `(h : GroundHeap)`,
    matching `Specs.Dsl.AllocIfaceFor.heapEnvAnon` with zero dependence on registers, full memory,
    or `physMemAvail`. -/
@[expose] def GroundHoldsAtOomEnvCore {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type)
    (os : LinuxOsState) (tp : BitVec 64) (anonOk : BitVec 64 → Bool)
    (h : GroundHeap) (P : Iris.UPred (WorldURCore V DivW)) : Prop :=
  ∃ (f : MachineFragCore Regs LinuxUR) (g : GhostUR)
    (hvf : ✓{0} (◯V f : MachineURCore V)) (hvg : ✓{0} g),
    f.regs = none ∧
    f.exclMon = none ∧
    f.hwMon = {} ∧
    f.codeMem = (fun _ => none) ∧
    f.rxStage = (fun _ => none) ∧
    f.exclBound = {} ∧
    f.vaSlots.brkWin = none ∧
    (∀ g' : VaGranularity, g' ≠ .gib64 → VaPool.Empty (f.vaSlots.pool g')) ∧
    DfracAgreeOptRel tp f.tpidr ∧
    (∀ a, match f.dataMem a, h.phys a with
      | none, none => True
      | some c, some gc => DataCellMatchesGroundCell c gc
      | _, _ => False) ∧
    (∀ a ag, f.anonMem a = some ag →
      ag = Iris.toAgree ⟨true⟩ ∧ anonOk a = true ∧ os.isStackByte a = false) ∧
    ExclOptRel (fun p => os.brkStart = p.1 ∧ os.brk = p.2) f.brk ∧
    FdsRel os.fs f.os ∧
    f.fdCredit.val ≤ freeDynamicFds os.fs ∧
    ExclOptRel (StdinViewRel os f.stdout) f.stdin ∧
    ExclOptRel (StdoutViewRel os f.stderr) f.stdout ∧
    ExclOptRel (StderrViewRel os) f.stderr ∧
    DfracAgreePredOptRel (FsViewRel os) f.fsEntries ∧
    ExclOptRel (fun acts => os.sigActions = acts) f.sigActions ∧
    ExclOptRel (fun sas => os.sigAltStack = sas) f.sigAltStack ∧
    ExclOptRel (fun mask => os.sigMask = mask) f.sigMask ∧
    ExclOptRel (fun pend => os.sigPending = pend) f.sigPending ∧
    (∀ ag, f.oomMode = some ag → ag = Iris.toAgree (DiscreteVal.mk true)) ∧
    f.mappedPages = (fun _ => none) ∧
    h.auth = authOfGhost g ∧
    h.frag = fragOfGhost g ∧
    P 0 ⟨(◯V f, ((Iris.UORA.unit : StopTraceURCore State DivW), g)),
      ⟨hvf, Iris.UORA.unit_valid.validN, hvg⟩⟩

theorem GroundHoldsAtOomEnvCore.entails {State Regs : Type}
    {V : LinuxCpuView State Regs} {DivW : Type}
    {os : LinuxOsState} {tp : BitVec 64} {anonOk : BitVec 64 → Bool}
    {h : GroundHeap} {P Q : Iris.UPred (WorldURCore V DivW)}
    (hent : P ⊢ Q) (hp : GroundHoldsAtOomEnvCore V DivW os tp anonOk h P) :
    GroundHoldsAtOomEnvCore V DivW os tp anonOk h Q := by
  obtain ⟨f, g, hvf, hvg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, hP⟩ := hp
  exact ⟨f, g, hvf, hvg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, hent 0 _ hP⟩

/-- `GroundHoldsAtOomEnvCore` is completely invariant under changing `os.physMemAvail`. -/
theorem GroundHoldsAtOomEnvCore.with_physMemAvail {State Regs : Type}
    {V : LinuxCpuView State Regs} {DivW : Type}
    {os : LinuxOsState} {tp : BitVec 64} {anonOk : BitVec 64 → Bool}
    {h : GroundHeap} {P : Iris.UPred (WorldURCore V DivW)} (p : Nat)
    (hp : GroundHoldsAtOomEnvCore V DivW os tp anonOk h P) :
    GroundHoldsAtOomEnvCore V DivW { os with physMemAvail := p } tp anonOk h P := by
  obtain ⟨f, g, hvf, hvg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, hP⟩ := hp
  exact ⟨f, g, hvf, hvg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, hP⟩

/-- Lift any `GroundHoldsAtOomEnvCore` witness into `GroundHoldsAtOomRawCore` at a concrete
    machine state `s` matching `(os, tp, anonOk, h)`. -/
theorem GroundHoldsAtOomEnvCore.to_holdsAtOom {State Regs : Type}
    {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {os : LinuxOsState} {tp : BitVec 64} {anonOk : BitVec 64 → Bool}
    {h : GroundHeap} {P : Iris.UPred (WorldURCore V DivW)}
    (hos : V.stateOs s = os)
    (htp : V.stateTpidr s = tp)
    (hanon : ∀ a, anonOk a = true → ((V.stateMem s).perm a).mapped = true → (V.stateMem s).isAnon a = true)
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s))
    (hsig : SigStateInvCore (V.stateOs s))
    (hm : h.Matches (V.stateMem s))
    (hp : GroundHoldsAtOomEnvCore V DivW os tp anonOk h P)
    (hinv : V.stateInv s := by trivial) :
    GroundHoldsAtOomRawCore V DivW s h P := by
  obtain ⟨f, g, hvf, hvg, hregs, hmon, hhw, hcode, hrx, hexcl, hbw, hpool, htpidr, hdata, hanon_f, hbrk,
    hfds, hfdc, hstdin, hstdout, hstderr, hfs, hsa, hsas, hsm, hsp, hoom, hmp, hauth, hfrag, hP⟩ := hp
  subst hos; subst htp
  have hrel : MachineRelPropOomCore V true s f := by
    refine ⟨?_, htpidr, ?_, ?_, ?_, hbrk, trivial, hfds, hfdc, hstdin, hstdout, hstderr, hfs, ?_,
      hsa, hsas, ?_, hsm, hsp, hoom, ?_, ?_⟩
    · rw [hregs]; trivial
    · intro a c hc
      have ha := hdata a
      rw [hc] at ha
      cases hpa : h.phys a with
      | none => rw [hpa] at ha; exact False.elim ha
      | some gc =>
        rw [hpa] at ha
        exact dataCellRel_of_matches_groundCell (hm.1 a gc hpa) ha
    · intro a ag hag
      rw [hcode] at hag; cases hag
    · intro a ag hag
      obtain ⟨hag_eq, hok, hns⟩ := hanon_f a ag hag
      exact ⟨hag_eq, hanon a hok, hns⟩
    · unfold VaSlotsRelOomCore
      rw [hbw]
      exact ⟨.gib64, hpool, trivial⟩
    · intro k hk
      rw [hexcl] at hk; cases hk
    · exact ⟨(fun a ag hag => by rw [hcode] at hag; cases hag),
        (fun a r hr => by rw [hrx] at hr; cases hr)⟩
    · intro p; rw [hmp]; trivial
  have hh : h = extractGroundHeapCore (V.stateMem s) f g := by
    apply GroundHeap.ext
    · funext a
      exact (physOfDataMem_of_matches_groundCell hm.1 hdata).symm
    · exact hauth
    · exact hfrag
  exact ⟨f, g, hvg, hva, hsig, hinv, hregs, hmon, (by rw [hhw]), hhw.symm ▸ hwMonRel_unit V s, hrel, hh, hP⟩

/-- Typeclass asserting that `P` can be refined inside any OOM-valid `(f, g)` to a sub-fragment
    `(f', g')` satisfying `AllocEnvFragCore gib64Only f'`. With `gib64Only = true`, this enables
    `GroundHoldsAtOomRawCore.to_oomEnv`; with `gib64Only = false`, arbitrary `vaSlotsAt g` /
    `vmaTokenAt g` terms are admitted and can be upgraded via `SepAllocEnvCore.of_vaSlots1`. -/
class SepAllocEnvCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (gib64Only : Bool) (P : Iris.UPred (WorldURCore V DivW)) : Prop where
  refine_frag : ∀ (s : State) (f : MachineFragCore Regs LinuxUR) (g : GhostUR)
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s))
    (hsig : SigStateInvCore (V.stateOs s))
    (hinv : V.stateInv s)
    (hmon : f.exclMon = none)
    (hhw : HwMonRel V s f.hwMon)
    (hrel : MachineRelPropOomCore V true s f) (hvg : ✓{0} g),
    P 0 ⟨(◯V f, ((Iris.UORA.unit : StopTraceURCore State DivW), g)),
      worldURCore_validN_of_oom_rel_ghost V DivW hva hsig hrel hvg hinv (by rw [hmon]; trivial) hhw⟩ →
    ∃ (f' : MachineFragCore Regs LinuxUR) (g' : GhostUR)
      (hf_le : f' ≼ f) (hg_le : g' ≼ g)
      (haef : AllocEnvFragCore gib64Only f'),
      P 0 ⟨(◯V f', ((Iris.UORA.unit : StopTraceURCore State DivW), g')),
        worldURCore_validN_of_oom_rel_ghost V DivW hva hsig
          (machineRelPropOomCore_mono V hrel hf_le)
          (Iris.ORA.validN_of_inc hg_le hvg) hinv
          (by rw [haef.2.2.2.2.2.2.2.1]; trivial)
          (haef.2.2.2.2.2.2.2.2.1.symm ▸ hwMonRel_unit V s)⟩

private theorem extractGroundHeapCore_sub_of_allocEnvVm_inc {State Regs : Type}
    (V : LinuxCpuView State Regs) {s : State} {gib64Only : Bool}
    {f' f : MachineFragCore Regs LinuxUR} {g' g : GhostUR}
    (hrel : MachineRelPropOomCore V true s f) (hvg : ✓{0} g)
    (hf_le : f' ≼ f) (hg_le : g' ≼ g) (henv : AllocEnvVmFragCore gib64Only f') :
    (extractGroundHeapCore (V.stateMem s) f' g').Sub (extractGroundHeapCore (V.stateMem s) f g) := by
  obtain ⟨fr, rfl⟩ := hf_le
  obtain ⟨gr, rfl⟩ := hg_le
  refine ⟨fun a c hc => ?_, fun γ mp ha => ?_, fun γ k bs hf => ?_⟩
  · have hdm_eq : (f' • fr).dataMem a = f'.dataMem a • fr.dataMem a := rfl
    dsimp only [extractGroundHeapCore, physOfDataMem] at hc ⊢
    rw [hdm_eq]
    cases hf1 : f'.dataMem a with
    | none => rw [hf1] at hc; cases hc
    | some c1 =>
      rw [hf1] at hc
      cases hf2 : fr.dataMem a with
      | none => rw [opt_op_none_id]; exact .inl hc
      | some c2 =>
        have hcomb := hrel.2.2.1 a (c1 • c2) (by
          change f'.dataMem a • fr.dataMem a = _; rw [hf1, hf2]; rfl)
        rcases c1 with (⟨⟨tag⟩⟩ | _) | ⟨dq1, ag1⟩ | _
        · rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨_, _⟩ | _ <;> exact False.elim hcomb
        · exact False.elim (by cases hc)
        · rcases henv.2.2.2.2.2.1 a dq1 ag1 hf1 with rfl | rfl
          · rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨dq2, _⟩ | _
            · exact False.elim hcomb
            · exact False.elim hcomb
            · exact False.elim (dfrac_not_valid_op_own_one dq2
                (Iris.ORA.comm (x := Iris.DFrac.own 1) (y := dq2) ▸ hcomb.1))
            · exact False.elim hcomb
          · injection hc with hceq; subst hceq
            rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨dq2, _⟩ | _
            · exact False.elim hcomb
            · exact False.elim hcomb
            · cases dq2 <;> exact .inl rfl
            · exact False.elim hcomb
        · exact False.elim (by cases hc)
  · dsimp only [extractGroundHeapCore, authOfGhost] at ha ⊢
    rw [ghostUR_op_car]
    cases hg1 : (g' .authNatMap).car γ with
    | none => rw [hg1] at ha; cases ha
    | some v1 =>
      rw [hg1] at ha; dsimp only at ha
      cases hv1a : v1.auth with
      | none => rw [hv1a] at ha; cases ha
      | some pa1 =>
        rcases pa1 with ⟨dq1, ag1⟩
        rw [hv1a] at ha; dsimp only at ha
        cases hg2 : (gr .authNatMap).car γ with
        | none => rw [opt_op_none_id]; dsimp only; rw [hv1a]; exact ha
        | some v2 =>
          have hv : ✓{0} (v1 • v2) := by
            have h := hvg .authNatMap γ
            rw [ghostUR_op_car, hg1, hg2] at h; exact h
          cases hv2a : v2.auth with
          | none =>
            change (match v1.auth • v2.auth with | some (_, ag) => agreeValOpt ag | none => none) = some mp
            rw [hv1a, hv2a, opt_op_none_id]; exact ha
          | some pa2 =>
            rcases pa2 with ⟨dq2, ag2⟩
            dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op, Iris.optionOp] at hv
            rw [hv1a, hv2a] at hv
            obtain ⟨_, ⟨mp'⟩, hdist, _⟩ := hv
            have hag12 : ag1 • ag2 = Iris.toAgree ⟨mp'⟩ := Iris.OFE.Discrete.discrete_0 hdist
            have hag1 : ag1 = Iris.toAgree ⟨mp'⟩ := agree_eq_of_op_eq_toAgree hag12
            rw [hag1, agreeValOpt_toAgree] at ha
            injection ha with hmp; subst hmp
            change (match v1.auth • v2.auth with | some (_, ag) => agreeValOpt ag | none => none) = some mp'
            rw [hv1a, hv2a]
            change agreeValOpt (ag1 • ag2) = some mp'
            rw [hag12, agreeValOpt_toAgree]
  · dsimp only [extractGroundHeapCore, fragOfGhost] at hf ⊢
    rw [ghostUR_op_car]
    cases hg1 : (g' .authNatMap).car γ with
    | none => rw [hg1] at hf; cases hf
    | some v1 =>
      rw [hg1] at hf; dsimp only at hf
      cases hv1f : v1.frag.car k with
      | none => rw [hv1f] at hf; cases hf
      | some pf1 =>
        rcases pf1 with ⟨dq1, ag1⟩
        rw [hv1f] at hf; dsimp only at hf
        cases hg2 : (gr .authNatMap).car γ with
        | none => rw [opt_op_none_id]; dsimp only; rw [hv1f]; exact hf
        | some v2 =>
          have hv : ✓{0} (v1 • v2) := by
            have h := hvg .authNatMap γ
            rw [ghostUR_op_car, hg1, hg2] at h; exact h
          have hv_frag : ✓{0} ((v1 • v2).frag) := by
            dsimp only [Iris.ORA.ValidN, Iris.View.ValidN] at hv
            cases hva' : (v1 • v2).auth with
            | none => rw [hva'] at hv; obtain ⟨a, hr⟩ := hv; exact Iris.IsViewRel.rel_validN 0 a _ hr
            | some _ => rw [hva'] at hv; obtain ⟨_, a, _, hr⟩ := hv; exact Iris.IsViewRel.rel_validN 0 a _ hr
          cases hv2f : v2.frag.car k with
          | none =>
            change (match v1.frag.car k • v2.frag.car k with | some (_, ag) => agreeValOpt ag | none => none) = some bs
            rw [hv1f, hv2f, opt_op_none_id]; exact hf
          | some pf2 =>
            rcases pf2 with ⟨dq2, ag2⟩
            have hrel_comb : ∃ bs', ag1 • ag2 = Iris.toAgree ⟨bs'⟩ := by
              dsimp only [Iris.ORA.ValidN, Iris.View.ValidN] at hv
              have hk_some : (v1.frag • v2.frag).car k = some (dq1 • dq2, ag1 • ag2) := by
                change v1.frag.car k • v2.frag.car k = _; rw [hv1f, hv2f]; rfl
              cases hva' : (v1 • v2).auth with
              | none =>
                rw [hva'] at hv; obtain ⟨a, hr⟩ := hv
                obtain ⟨_, bs', hag', _⟩ := hr k _ hk_some
                exact ⟨bs', hag'⟩
              | some _ =>
                rw [hva'] at hv; obtain ⟨_, a, _, hr⟩ := hv
                obtain ⟨_, bs', hag', _⟩ := hr k _ hk_some
                exact ⟨bs', hag'⟩
            obtain ⟨bs', hag12⟩ := hrel_comb
            have hag1 : ag1 = Iris.toAgree ⟨bs'⟩ := agree_eq_of_op_eq_toAgree hag12
            rw [hag1, agreeValOpt_toAgree] at hf
            injection hf with hbs; subst hbs
            change (match v1.frag.car k • v2.frag.car k with | some (_, ag) => agreeValOpt ag | none => none) = some bs'
            rw [hv1f, hv2f]
            change agreeValOpt (ag1 • ag2) = some bs'
            rw [hag12, agreeValOpt_toAgree]

theorem memory_metaAnon_iff (m : Memory) (a : BitVec 64) :
    (((m.perm a).mapped = true → m.isAnon a = true)) ↔ m.metaAnon a = true := by
  dsimp only [Mem.metaAnon, Mem.perm, Mem.isAnon]
  cases hc : m.cells a with
  | none => simp [Option.mapped]
  | some c =>
    rcases c with ⟨mp, b⟩
    cases mp <;> simp [Option.mapped, VmMeta.anon]

/-- Convert any `GroundHoldsAtOomRawCore` satisfying `[SepAllocEnvCore V DivW P]` into a
    memory/register-independent `GroundHoldsAtOomEnvCore` witness on a sub-heap `h'.Sub h`. -/
theorem GroundHoldsAtOomRawCore.to_oomEnv {State Regs : Type}
    {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {P : Iris.UPred (WorldURCore V DivW)}
    [henv : SepAllocEnvCore V DivW true P]
    (hp : GroundHoldsAtOomRawCore V DivW s h P) :
    ∃ h' : GroundHeap, h'.Sub h ∧
      GroundHoldsAtOomEnvCore V DivW (V.stateOs s) (V.stateTpidr s)
        (fun a => (V.stateMem s).metaAnon a) h' P := by
  obtain ⟨f, g, hvg, hva, hsig, hinv, _, hmon, _, hhw, hrel, hh, hP⟩ := hp
  obtain ⟨f', g', hf_le, hg_le, haef, hP'⟩ := henv.refine_frag s f g hva hsig hinv hmon hhw hrel hvg hP
  have hrel' : MachineRelPropOomCore V true s f' := machineRelPropOomCore_mono V hrel hf_le
  have hvg' : ✓{0} g' := Iris.ORA.validN_of_inc hg_le hvg
  have hvf' : ✓{0} (◯V f' : MachineURCore V) :=
    ⟨⟨(s, true, false)⟩, hva, hsig, hinv, hrel', (by rw [haef.2.2.2.2.2.2.2.1]; trivial),
      haef.2.2.2.2.2.2.2.2.1.symm ▸ hwMonRel_unit V s⟩
  let h' : GroundHeap := extractGroundHeapCore (V.stateMem s) f' g'
  have hsub : h'.Sub h := by
    rw [hh]
    exact extractGroundHeapCore_sub_of_allocEnvVm_inc V hrel hvg hf_le hg_le haef.toVm
  refine ⟨h', hsub, f', g', hvf', hvg', haef.1, haef.2.2.2.2.2.2.2.1, haef.2.2.2.2.2.2.2.2.1,
    haef.2.1, haef.2.2.2.2.2.2.1, haef.2.2.1, haef.2.2.2.1,
    haef.2.2.2.2.1 rfl,
    hrel'.2.1, ?_, ?_, hrel'.2.2.2.2.2.1, hrel'.2.2.2.2.2.2.2.1, hrel'.2.2.2.2.2.2.2.2.1,
    hrel'.2.2.2.2.2.2.2.2.2.1, hrel'.2.2.2.2.2.2.2.2.2.2.1, hrel'.2.2.2.2.2.2.2.2.2.2.2.1,
    hrel'.2.2.2.2.2.2.2.2.2.2.2.2.1, hrel'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hrel'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hrel'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hrel'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hrel'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    haef.2.2.2.2.2.2.2.2.2.1,
    rfl, rfl, hP'⟩
  · intro a
    dsimp only [h', extractGroundHeapCore, physOfDataMem]
    cases hc : f'.dataMem a with
    | none => trivial
    | some c =>
      have hcell := hrel'.2.2.1 a c hc
      cases c with
      | inl e =>
        cases e with
        | excl t =>
          rcases t with ⟨tag⟩
          cases tag with
          | protNoneZero => exact False.elim (haef.2.2.2.2.2.2.2.2.2.2 a hc)
          | uninit | protNone | lazyFree => trivial
        | invalid => exact False.elim hcell
      | inr p =>
        rcases p with ⟨dq, ag⟩
        rcases haef.2.2.2.2.2.1 a dq ag hc with rfl | rfl
        · obtain ⟨_, b, hag, _, hr8, _⟩ := hcell
          change DataCellMatchesGroundCell (.inr (.own 1, ag))
            (GroundCell.rw ((V.stateMem s).read8 a))
          exact ⟨rfl, hr8.symm ▸ hag⟩
        · obtain ⟨_, b, hag, _, hr8, _⟩ := hcell
          change ag = Iris.toAgree ⟨(V.stateMem s).read8 a⟩
          exact hr8.symm ▸ hag
      | invalid => exact False.elim hcell
  · intro a ag hag
    obtain ⟨hag_eq, han, hns⟩ := hrel'.2.2.2.2.1 a ag hag
    exact ⟨hag_eq, (memory_metaAnon_iff (V.stateMem s) a).mp han, hns⟩

/-- Convert any `GroundHoldsAtOomRawCore` satisfying `[SepAllocEnvCore V DivW true P]` into a
    memory/register-independent `GroundHoldsAtOomEnvCore` witness on the **exact** ground heap `h`
    (zero sub-heap shrinking, padding `f'` with `h.phys` where `f'.dataMem a = none` and keeping `g`). -/
theorem GroundHoldsAtOomRawCore.to_oomEnv_exact {State Regs : Type}
    {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {P : Iris.UPred (WorldURCore V DivW)}
    [henv : SepAllocEnvCore V DivW true P]
    (hp : GroundHoldsAtOomRawCore V DivW s h P) :
    GroundHoldsAtOomEnvCore V DivW (V.stateOs s) (V.stateTpidr s)
      (fun a => (V.stateMem s).metaAnon a) h P := by
  obtain ⟨f, g, hvg, hva, hsig, hinv_s, _, hmon, _, hhw, hrel, hh, hP⟩ := hp
  obtain ⟨f', g', hf_le, hg_le, haef, hP'⟩ := henv.refine_frag s f g hva hsig hinv_s hmon hhw hrel hvg hP
  have hrel' : MachineRelPropOomCore V true s f' := machineRelPropOomCore_mono V hrel hf_le
  have hm_h : h.Matches (V.stateMem s) := hh ▸ extractGroundHeapCore_matches_oom V hrel hvg
  let p_pad : BitVec 64 → Option GroundCell := fun a =>
    match f'.dataMem a with
    | none => h.phys a
    | some _ => none
  let f_pad : MachineFragCore Regs LinuxUR := f' • groundPhysFragCore p_pad
  have hm_pad : GroundHeap.PhysMatches p_pad (V.stateMem s) := fun a gc hpa => by
    dsimp only [p_pad] at hpa
    cases hf'a : f'.dataMem a with
    | none => rw [hf'a] at hpa; exact hm_h.1 a gc hpa
    | some _ => rw [hf'a] at hpa; cases hpa
  have hdisj_pad : ∀ a, physOfDataMem (V.stateMem s) f'.dataMem a = none ∨ p_pad a = none ∨
      ∃ b, physOfDataMem (V.stateMem s) f'.dataMem a = some (.ro b) ∧ p_pad a = some (.ro b) := by
    intro a
    cases hf'a : f'.dataMem a with
    | none => left; simp [physOfDataMem, hf'a]
    | some _ => right; left; simp [p_pad, hf'a]
  have hrel_pad : MachineRelPropOomCore V true s f_pad :=
    machineRelPropOomCore_op_groundPhys V hrel' hm_pad hdisj_pad
  have hmon_pad : f_pad.exclMon = none := by
    change Iris.ORA.op f'.exclMon (none : Option (Iris.Excl (DiscreteVal (Option Bool)))) = none
    rw [haef.2.2.2.2.2.2.2.1, opt_op_none_id]
  have hhw_pad : f_pad.hwMon = {} := by
    change f'.hwMon • ({} : HwMonFrag) = {}
    rw [haef.2.2.2.2.2.2.2.2.1]; rfl
  have hmp_pad : f_pad.mappedPages = fun _ => none := by
    funext p
    change Iris.ORA.op (f'.mappedPages p) (none : Option (Iris.Excl Unit)) = none
    rw [haef.2.2.2.2.2.2.2.2.2.1, opt_op_none_id]
  have hvf_pad : ✓{0} (◯V f_pad : MachineURCore V) :=
    ⟨⟨(s, true, false)⟩, hva, hsig, hinv_s, hrel_pad, (by rw [hmon_pad]; trivial),
      hhw_pad.symm ▸ hwMonRel_unit V s⟩
  have hregs_pad : f_pad.regs = none := by
    change Iris.ORA.op f'.regs (none : Option (Iris.Excl (DiscreteVal Regs))) = none
    rw [haef.1, opt_op_none_id]
  have hcode_pad : f_pad.codeMem = fun _ => none := by
    funext a
    change Iris.ORA.op (f'.codeMem a) (none : Option CodeCellUR) = none
    rw [haef.2.1, opt_op_none_id]
  have hrx_pad : f_pad.rxStage = fun _ => none := by
    funext a
    change Iris.ORA.op (f'.rxStage a) (none : Option _) = none
    rw [haef.2.2.2.2.2.2.1, opt_op_none_id]
  have hexcl_pad : f_pad.exclBound = {} := by
    change f'.exclBound • ({} : ExclBound) = {}
    rw [haef.2.2.1]; rfl
  have hva_pad : f_pad.vaSlots = f'.vaSlots := by
    change f'.vaSlots • ({} : VaAccount) = f'.vaSlots
    exact vaAccount_unit_right_id f'.vaSlots
  have hP_pad : P 0 ⟨(◯V f_pad, ((Iris.UORA.unit : StopTraceURCore State DivW), g)),
      ⟨hvf_pad, Iris.UORA.unit_valid.validN, hvg⟩⟩ := by
    obtain ⟨gr, hgr⟩ := hg_le
    refine Iris.UPred.mono P hP'
      (Iris.IncOrd.incN_ordN ⟨(◯V (groundPhysFragCore p_pad), (Iris.UORA.unit, gr)),
        Iris.OFE.Dist.of_eq ?_⟩) (Nat.le_refl 0)
    refine Prod.ext rfl (Prod.ext Iris.UORA.unit_left_id.symm hgr)
  have hsub_h' : (extractGroundHeapCore (V.stateMem s) f' g').Sub h := by
    rw [hh]
    exact extractGroundHeapCore_sub_of_allocEnvVm_inc V hrel hvg hf_le hg_le haef.toVm
  obtain ⟨fr, hfr⟩ := hf_le
  rcases hrel_pad with ⟨_, htp_p, _, _, han_p, hbrk_p, _, hfds_p, hfdc_p, hsi_p, hso_p, hse_p,
    hfs_p, _, hsa_p, hsas_p, _, hsm_p, hsp_p, hoom_p, _⟩
  refine ⟨f_pad, g, hvf_pad, hvg, hregs_pad, hmon_pad, hhw_pad, hcode_pad, hrx_pad, hexcl_pad,
    hva_pad ▸ haef.2.2.2.1, hva_pad ▸ haef.2.2.2.2.1 rfl,
    htp_p, ?_, ?_, hbrk_p, hfds_p, hfdc_p, hsi_p, hso_p, hse_p, hfs_p,
    hsa_p, hsas_p, hsm_p, hsp_p, hoom_p, hmp_pad,
    congrArg GroundHeap.auth hh, congrArg GroundHeap.frag hh, hP_pad⟩
  · intro a
    have hdm : f_pad.dataMem a = f'.dataMem a • (p_pad a).map groundCellToDataCell := rfl
    rw [hdm]
    cases hf'a : f'.dataMem a with
    | none =>
      rw [opt_none_op_id]
      dsimp only [p_pad]
      rw [hf'a]
      cases hpa : h.phys a with
      | none => trivial
      | some gc =>
        cases gc with
        | rw b => exact ⟨rfl, rfl⟩
        | ro b => exact rfl
        | protNone => trivial
        | lazy => trivial
    | some c =>
      have hp0 : p_pad a = none := by simp [p_pad, hf'a]
      rw [hp0, Option.map_none, opt_op_none_id]
      have hcell := hrel'.2.2.1 a c hf'a
      have hcomb_a : ∀ c2, fr.dataMem a = some c2 → DataCellRel (V.stateMem s) a (c • c2) := by
        intro c2 hc2
        exact hrel.2.2.1 a (c • c2) (by
          rw [hfr]; change f'.dataMem a • fr.dataMem a = _; rw [hf'a, hc2]; rfl)
      have hha : h.phys a = physOfDataMem (V.stateMem s) f.dataMem a := by
        rw [hh]; rfl
      rw [hha, hfr]
      have hfdm : (f' • fr).dataMem a = f'.dataMem a • fr.dataMem a := rfl
      dsimp only [physOfDataMem]
      rw [hfdm, hf'a]
      cases c with
      | inl e =>
        cases e with
        | excl t =>
          rcases t with ⟨tag⟩
          cases hfr_a : fr.dataMem a with
          | none =>
            rw [opt_op_none_id]
            cases tag with
            | protNoneZero => exact False.elim (haef.2.2.2.2.2.2.2.2.2.2 a hf'a)
            | uninit | protNone | lazyFree => trivial
          | some c2 =>
            have hinv := hcomb_a c2 hfr_a
            rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨_, _⟩ | _ <;> exact False.elim hinv
        | invalid => exact False.elim hcell
      | inr p =>
        rcases p with ⟨dq, ag⟩
        rcases haef.2.2.2.2.2.1 a dq ag hf'a with rfl | rfl
        · cases hfr_a : fr.dataMem a with
          | none =>
            rw [opt_op_none_id]
            obtain ⟨_, b, hag, _, hr8, _⟩ := hcell
            exact ⟨rfl, hr8.symm ▸ hag⟩
          | some c2 =>
            have hinv := hcomb_a c2 hfr_a
            rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨dq2, _⟩ | _
            · exact False.elim hinv
            · exact False.elim hinv
            · exact False.elim (dfrac_not_valid_op_own_one dq2
                (Iris.ORA.comm (x := Iris.DFrac.own 1) (y := dq2) ▸ hinv.1))
            · exact False.elim hinv
        · obtain ⟨_, b, hag, _, hr8, _⟩ := hcell
          cases hfr_a : fr.dataMem a with
          | none =>
            rw [opt_op_none_id]
            exact hr8.symm ▸ hag
          | some c2 =>
            have hinv := hcomb_a c2 hfr_a
            rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨dq2, _⟩ | _
            · exact False.elim hinv
            · exact False.elim hinv
            · cases dq2 <;> exact hr8.symm ▸ hag
            · exact False.elim hinv
      | invalid => exact False.elim hcell
  · intro a ag hag
    obtain ⟨hag_eq, han, hns⟩ := han_p a ag hag
    exact ⟨hag_eq, (memory_metaAnon_iff (V.stateMem s) a).mp han, hns⟩

private theorem opt_op_eq_none {α : Type} [Iris.CMRA α] {a b : Option α}
    (h : a • b = none) : a = none ∧ b = none := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

private theorem trackSlot_op_eq_none {α : Type} {a b : TrackSlot α}
    (h : a • b = .none) : a = .none ∧ b = .none := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

private theorem memCredit_op_eq_zero {a b : MemCredit}
    (h : a • b = .finite 0) : a = .finite 0 ∧ b = .finite 0 := by
  cases a with
  | finite m =>
    cases b with
    | finite n =>
      injection h with hmn
      exact ⟨congrArg MemCredit.finite (by omega), congrArg MemCredit.finite (by omega)⟩
    | unbounded => cases h
  | unbounded => cases b <;> cases h

private theorem natAdd_op_eq_zero {a b : NatAdd}
    (h : a • b = ⟨0⟩) : a = ⟨0⟩ ∧ b = ⟨0⟩ := by
  rcases a with ⟨m⟩; rcases b with ⟨n⟩
  change (⟨m + n⟩ : NatAdd) = ⟨0⟩ at h
  injection h with hmn
  exact ⟨congrArg NatAdd.mk (by omega), congrArg NatAdd.mk (by omega)⟩

private theorem effFragCore_op_eq_unit {DivW : Type} {a b : EffFragCore DivW}
    (h : a • b = {}) : a = {} ∧ b = {} := by
  have heff := trackSlot_op_eq_none (congrArg EffFragCore.eff h)
  have hct := trackSlot_op_eq_none (congrArg EffFragCore.ct h)
  have hsysc := trackSlot_op_eq_none (congrArg EffFragCore.sysc h)
  have hdit := opt_op_eq_none (congrArg EffFragCore.dit h)
  have hcap := opt_op_eq_none (congrArg EffFragCore.memCap h)
  have hcred := memCredit_op_eq_zero (congrArg EffFragCore.memCred h)
  have hsp := natAdd_op_eq_zero (congrArg EffFragCore.memSpent h)
  have hlock : a.erasedLock = false ∧ b.erasedLock = false := by
    have hl : (a.erasedLock || b.erasedLock) = false := congrArg EffFragCore.erasedLock h
    cases ha : a.erasedLock <;> cases hb : b.erasedLock <;> simp [ha, hb] at hl
    exact ⟨rfl, rfl⟩
  have hsync := opt_op_eq_none (congrArg EffFragCore.synced h)
  exact ⟨EffFragCore.ext heff.1 hct.1 hsysc.1 hdit.1 hcap.1 hcred.1 hsp.1 hlock.1 hsync.1,
         EffFragCore.ext heff.2 hct.2 hsysc.2 hdit.2 hcap.2 hcred.2 hsp.2 hlock.2 hsync.2⟩

private theorem stopTraceURCore_op_eq_unit {State DivW : Type} {a b : StopTraceURCore State DivW}
    (h : a • b = Iris.UORA.unit) : a = Iris.UORA.unit ∧ b = Iris.UORA.unit := by
  rcases a with ⟨sa, ⟨⟨⟨sp1, sh1⟩, str1⟩, se1⟩⟩
  rcases b with ⟨sb, ⟨⟨⟨sp2, sh2⟩, str2⟩, se2⟩⟩
  have hsa := opt_op_eq_none (congrArg Iris.View.auth h)
  have hfrag := congrArg Iris.View.frag h
  have hsp := opt_op_eq_none (congrArg (fun x => x.1.1.1) hfrag)
  have hsh := opt_op_eq_none (congrArg (fun x => x.1.1.2) hfrag)
  have hstr : str1 = (fun _ => none) ∧ str2 = (fun _ => none) := by
    have hf := congrArg (fun x => x.1.2) hfrag
    refine ⟨funext fun k => (opt_op_eq_none (congrFun hf k)).1,
            funext fun k => (opt_op_eq_none (congrFun hf k)).2⟩
  have hse := effFragCore_op_eq_unit (congrArg Prod.snd hfrag)
  rcases hsa with ⟨rfl, rfl⟩; rcases hsp with ⟨rfl, rfl⟩; rcases hsh with ⟨rfl, rfl⟩
  rcases hstr with ⟨rfl, rfl⟩; rcases hse with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

namespace SepAllocEnvCore

theorem of_entails_iff {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {gib64Only : Bool} {P Q : Iris.UPred (WorldURCore V DivW)} (hPQ : P ⊢ Q) (hQP : Q ⊢ P)
    [hq : SepAllocEnvCore V DivW gib64Only Q] : SepAllocEnvCore V DivW gib64Only P where
  refine_frag s f g hva hsig hinv hmon hhw hrel hvg hP := by
    obtain ⟨f', g', hf_le, hg_le, haef, hQ'⟩ := hq.refine_frag s f g hva hsig hinv hmon hhw hrel hvg (hPQ 0 _ hP)
    exact ⟨f', g', hf_le, hg_le, haef, hQP 0 _ hQ'⟩

theorem of_true {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {P : Iris.UPred (WorldURCore V DivW)}
    [h : SepAllocEnvCore V DivW true P] : SepAllocEnvCore V DivW false P where
  refine_frag s f g hva hsig hinv hmon hhw hrel hvg hP := by
    obtain ⟨f', g', hf_le, hg_le, haef, hP'⟩ := h.refine_frag s f g hva hsig hinv hmon hhw hrel hvg hP
    exact ⟨f', g', hf_le, hg_le,
      ⟨haef.1, haef.2.1, haef.2.2.1, haef.2.2.2.1, (fun hc => (Bool.false_ne_true hc).elim), haef.2.2.2.2.2.1, haef.2.2.2.2.2.2.1, haef.2.2.2.2.2.2.2.1, haef.2.2.2.2.2.2.2.2⟩, hP'⟩

/-- Upgrade any `SepAllocEnvCore V DivW false P` (which may contain dynamic `vaSlotsAt g` terms,
    such as `mallocng`'s `metaAreaSep`) to `SepAllocEnvCore V DivW true P` whenever `P` owns at
    least one `.gib64` VA slot (`P ⊢ ownFragCore (fragVaSlotsCore 1)`). -/
theorem of_vaSlots1 {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {P : Iris.UPred (WorldURCore V DivW)}
    [h : SepAllocEnvCore V DivW false P]
    (hva1 : P ⊢ ownFragCore V DivW (fragVaSlotsCore 1)) :
    SepAllocEnvCore V DivW true P where
  refine_frag s f g hva hsig hinv hmon hhw hrel hvg hP := by
    obtain ⟨f', g', hf_le, hg_le, haef, hP'⟩ := h.refine_frag s f g hva hsig hinv hmon hhw hrel hvg hP
    have hrel' : MachineRelPropOomCore V true s f' := machineRelPropOomCore_mono V hrel hf_le
    have hown := hva1 0 _ hP'
    obtain ⟨r1, hr1⟩ := Iris.OrdIncN.ordN_incN hown
    have heq1 := Iris.OFE.Discrete.discrete_0 hr1
    dsimp only at heq1
    have hf_inc : (fragVaSlotsCore (Regs := Regs) 1) ≼ f' := by
      have hfr' := congrArg (fun x : WorldURCore V DivW => x.1.frag) heq1
      exact ⟨r1.1.frag, hfr'⟩
    obtain ⟨fr, hfr⟩ := hf_inc
    have hgib_pos : 1 ≤ (f'.vaSlots.pool .gib64).val := by
      have hp := congrArg (fun x : MachineFragCore Regs LinuxUR => (x.vaSlots.pool .gib64).val) hfr
      change (f'.vaSlots.pool .gib64).val = 1 + (fr.vaSlots.pool .gib64).val at hp
      omega
    have hgib_only : ∀ g' : VaGranularity, g' ≠ .gib64 → VaPool.Empty (f'.vaSlots.pool g') := by
      have hva_rel := hrel'.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      unfold VaSlotsRelOomCore at hva_rel
      rw [haef.2.2.2.1] at hva_rel
      obtain ⟨g0, hother, _⟩ := hva_rel
      by_cases hg0 : g0 = .gib64
      · subst hg0; exact hother
      · exfalso
        have hemp := (hother .gib64 (Ne.symm hg0)).1
        omega
    exact ⟨f', g', hf_le, hg_le,
      ⟨haef.1, haef.2.1, haef.2.2.1, haef.2.2.2.1, fun _ => hgib_only, haef.2.2.2.2.2.1, haef.2.2.2.2.2.2.1, haef.2.2.2.2.2.2.2.1, haef.2.2.2.2.2.2.2.2⟩, hP'⟩

instance instEmp {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (gib64Only : Bool) :
    SepAllocEnvCore V DivW gib64Only (iprop(emp) : Iris.UPred (WorldURCore V DivW)) where
  refine_frag _ f g _ _ _ _ _ _ _ _ :=
    ⟨{}, Iris.UORA.unit, ⟨f, Iris.UORA.unit_left_id.symm⟩, ⟨g, Iris.UORA.unit_left_id.symm⟩,
     allocEnvFragCore_unit,
     Iris.IncOrd.incN_ordN ⟨Iris.UORA.unit, Iris.OFE.Dist.of_eq Iris.UORA.unit_left_id.symm⟩⟩

instance instPure {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (gib64Only : Bool) (φ : Prop) :
    SepAllocEnvCore V DivW gib64Only (iprop(⌜φ⌝) : Iris.UPred (WorldURCore V DivW)) where
  refine_frag _ f g _ _ _ _ _ _ _ hφ :=
    ⟨{}, Iris.UORA.unit, ⟨f, Iris.UORA.unit_left_id.symm⟩, ⟨g, Iris.UORA.unit_left_id.symm⟩,
     allocEnvFragCore_unit, hφ⟩

theorem of_ownFrag {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {gib64Only : Bool} {f0 : MachineFragCore Regs LinuxUR} (haef : AllocEnvFragCore gib64Only f0) :
    SepAllocEnvCore V DivW gib64Only (ownFragCore V DivW f0) where
  refine_frag _ f g _ _ _ _ _ _ _ hown := by
    obtain ⟨r, hr⟩ := Iris.OrdIncN.ordN_incN hown
    have h1 := Iris.OFE.Discrete.discrete_0 hr
    dsimp only at h1
    have hm : (◯V f : MachineURCore V) = (◯V f0 : MachineURCore V) • r.1 := congrArg Prod.fst h1
    rcases hr1 : r.1 with ⟨ma, f2⟩
    rw [hr1] at hm
    have hma : ma = none := by
      have := congrArg Iris.View.auth hm
      cases ma with | none => rfl | some _ => exact nomatch this
    subst hma
    have hf_le : f0 ≼ f := ⟨f2, congrArg Iris.View.frag hm⟩
    exact ⟨f0, Iris.UORA.unit, hf_le, ⟨g, Iris.UORA.unit_left_id.symm⟩, haef, Iris.ORA.ordN_refl _⟩

theorem of_ownGhost {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {gib64Only : Bool} (g0 : GhostUR) :
    SepAllocEnvCore V DivW gib64Only (UPred.ownM (ghostWorldCore V DivW g0)) where
  refine_frag _ f g _ _ _ _ _ _ _ hown := by
    obtain ⟨r, hr⟩ := Iris.OrdIncN.ordN_incN hown
    have h1 := Iris.OFE.Discrete.discrete_0 hr
    dsimp only at h1
    have hg_le : g0 ≼ g := ⟨r.2.2, congrArg (fun p => p.2.2) h1⟩
    exact ⟨{}, g0, ⟨f, Iris.UORA.unit_left_id.symm⟩, hg_le, allocEnvFragCore_unit, Iris.ORA.ordN_refl _⟩

instance instSep {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {gib64Only : Bool} {P1 P2 : Iris.UPred (WorldURCore V DivW)}
    [h1 : SepAllocEnvCore V DivW gib64Only P1] [h2 : SepAllocEnvCore V DivW gib64Only P2] :
    SepAllocEnvCore V DivW gib64Only iprop(P1 ∗ P2) where
  refine_frag s f g hva hsig hinv hmon hhw hrel hvg hsep := by
    rcases hsep with ⟨w1, w2, hord, hp1, hp2⟩
    obtain ⟨r, hr⟩ := Iris.OrdIncN.ordN_incN hord
    have heq := Iris.OFE.Discrete.discrete_0 hr
    dsimp only at heq
    rcases w1 with ⟨⟨ma1, f1⟩, st1, g1⟩
    rcases w2 with ⟨⟨ma2, f2⟩, st2, g2⟩
    rcases r with ⟨⟨mar, fr⟩, str, gr⟩
    have hm_eq := congrArg Prod.fst heq
    have hst_eq := congrArg (fun p => p.2.1) heq
    have hg_eq : g = (g1 • g2) • gr := congrArg (fun p => p.2.2) heq
    have hma_all : (ma1 • ma2) • mar = none := (congrArg Iris.View.auth hm_eq).symm
    have ⟨hma1, hma2⟩ := opt_op_eq_none (opt_op_eq_none hma_all).1
    subst hma1; subst hma2
    have hst_all : (st1 • st2) • str = (Iris.UORA.unit : StopTraceURCore State DivW) := hst_eq.symm
    have ⟨hst1, hst2⟩ := stopTraceURCore_op_eq_unit (stopTraceURCore_op_eq_unit hst_all).1
    subst hst1; subst hst2
    have hf_eq : f = (f1 • f2) • fr := congrArg Iris.View.frag hm_eq
    have hmon_all : (f1.exclMon • f2.exclMon) • fr.exclMon = none :=
      (congrArg MachineFragCore.exclMon hf_eq).symm.trans hmon
    have ⟨hmon1, hmon2⟩ := opt_op_eq_none (opt_op_eq_none hmon_all).1
    have hhw12 : HwMonRel V s (f1.hwMon • f2.hwMon) :=
      hwMonRel_mono_left V (congrArg MachineFragCore.hwMon hf_eq ▸ hhw)
    have hhw1 : HwMonRel V s f1.hwMon := hwMonRel_mono_left V hhw12
    have hhw2 : HwMonRel V s f2.hwMon :=
      hwMonRel_mono_left V (Iris.ORA.comm (x := f1.hwMon) (y := f2.hwMon) ▸ hhw12)
    have hf1_le : f1 ≼ f := ⟨f2 • fr, by rw [hf_eq]; ac_rfl⟩
    have hf2_le : f2 ≼ f := ⟨f1 • fr, by rw [hf_eq]; ac_rfl⟩
    have hg1_le : g1 ≼ g := ⟨g2 • gr, by rw [hg_eq]; ac_rfl⟩
    have hg2_le : g2 ≼ g := ⟨g1 • gr, by rw [hg_eq]; ac_rfl⟩
    have hrel1 : MachineRelPropOomCore V true s f1 := machineRelPropOomCore_mono V hrel hf1_le
    have hrel2 : MachineRelPropOomCore V true s f2 := machineRelPropOomCore_mono V hrel hf2_le
    have hvg1 : ✓{0} g1 := Iris.ORA.validN_of_inc hg1_le hvg
    have hvg2 : ✓{0} g2 := Iris.ORA.validN_of_inc hg2_le hvg
    obtain ⟨f1', g1', hf1', hg1', haef1, hp1'⟩ := h1.refine_frag s f1 g1 hva hsig hinv hmon1 hhw1 hrel1 hvg1 hp1
    obtain ⟨f2', g2', hf2', hg2', haef2, hp2'⟩ := h2.refine_frag s f2 g2 hva hsig hinv hmon2 hhw2 hrel2 hvg2 hp2
    obtain ⟨rf1, hrf1⟩ := hf1'
    obtain ⟨rf2, hrf2⟩ := hf2'
    obtain ⟨rg1, hrg1⟩ := hg1'
    obtain ⟨rg2, hrg2⟩ := hg2'
    have hf12_le : (f1' • f2') ≼ f := ⟨(rf1 • rf2) • fr, by rw [hf_eq, hrf1, hrf2]; ac_rfl⟩
    have hg12_le : (g1' • g2') ≼ g := ⟨(rg1 • rg2) • gr, by rw [hg_eq, hrg1, hrg2]; ac_rfl⟩
    have hrel12 : MachineRelPropOomCore V true s (f1' • f2') := machineRelPropOomCore_mono V hrel hf12_le
    refine ⟨f1' • f2', g1' • g2', hf12_le, hg12_le,
      allocEnvFragCore_op_of_rel haef1 haef2 hrel12, ?_⟩
    refine ⟨(◯V f1', (Iris.UORA.unit, g1')), (◯V f2', (Iris.UORA.unit, g2')), ?_, hp1', hp2'⟩
    exact Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq (Prod.ext rfl (Prod.ext Iris.UORA.unit_left_id rfl)))

instance instExists {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {gib64Only : Bool} {α : Sort _} {Φ : α → Iris.UPred (WorldURCore V DivW)}
    [hΦ : ∀ x, SepAllocEnvCore V DivW gib64Only (Φ x)] :
    SepAllocEnvCore V DivW gib64Only iprop(∃ x, Φ x) where
  refine_frag s f g hva hsig hinv hmon hhw hrel hvg hEx := by
    rcases hEx with ⟨Q, ⟨x, rfl⟩, hPx⟩
    obtain ⟨f', g', hf_le, hg_le, haef, hPx'⟩ := (hΦ x).refine_frag s f g hva hsig hinv hmon hhw hrel hvg hPx
    exact ⟨f', g', hf_le, hg_le, haef, ⟨Φ x, ⟨x, rfl⟩, hPx'⟩⟩

instance instOr {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {gib64Only : Bool} {P1 P2 : Iris.UPred (WorldURCore V DivW)}
    [h1 : SepAllocEnvCore V DivW gib64Only P1] [h2 : SepAllocEnvCore V DivW gib64Only P2] :
    SepAllocEnvCore V DivW gib64Only iprop(P1 ∨ P2) where
  refine_frag s f g hva hsig hinv hmon hhw hrel hvg hOr := by
    rcases hOr with hp1 | hp2
    · obtain ⟨f', g', hf_le, hg_le, haef, hp1'⟩ := h1.refine_frag s f g hva hsig hinv hmon hhw hrel hvg hp1
      exact ⟨f', g', hf_le, hg_le, haef, Or.inl hp1'⟩
    · obtain ⟨f', g', hf_le, hg_le, haef, hp2'⟩ := h2.refine_frag s f g hva hsig hinv hmon hhw hrel hvg hp2
      exact ⟨f', g', hf_le, hg_le, haef, Or.inr hp2'⟩

instance instCond {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {gib64Only : Bool} (b : Bool) {P1 P2 : Iris.UPred (WorldURCore V DivW)}
    [h1 : SepAllocEnvCore V DivW gib64Only P1] [h2 : SepAllocEnvCore V DivW gib64Only P2] :
    SepAllocEnvCore V DivW gib64Only (if b then P1 else P2) := by
  cases b <;> assumption

instance instIte {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {gib64Only : Bool} (p : Prop) [Decidable p] {P1 P2 : Iris.UPred (WorldURCore V DivW)}
    [h1 : SepAllocEnvCore V DivW gib64Only P1] [h2 : SepAllocEnvCore V DivW gib64Only P2] :
    SepAllocEnvCore V DivW gib64Only (if p then P1 else P2) := by
  by_cases hp : p <;> simp [hp] <;> assumption

theorem of_pure_sep {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {gib64Only : Bool} {φ : Prop} {P : Iris.UPred (WorldURCore V DivW)}
    (hP : φ → SepAllocEnvCore V DivW gib64Only P) :
    SepAllocEnvCore V DivW gib64Only iprop(⌜φ⌝ ∗ P) where
  refine_frag s f g hva hsig hinv hmon hhw hrel hvg hsep := by
    rcases hsep with ⟨w1, w2, hord, hφ, hp2⟩
    obtain ⟨r, hr⟩ := Iris.OrdIncN.ordN_incN hord
    have hp : P 0 ⟨(◯V f, ((Iris.UORA.unit : StopTraceURCore State DivW), g)),
        worldURCore_validN_of_oom_rel_ghost V DivW hva hsig hrel hvg hinv (by rw [hmon]; trivial) hhw⟩ :=
      Iris.UPred.mono _ hp2
        (Iris.IncOrd.incN_ordN ⟨w1 • r, Iris.OFE.Dist.of_eq (by
          have heq := Iris.OFE.Discrete.discrete_0 hr; dsimp only at heq ⊢; rw [heq]; ac_rfl)⟩)
        (Nat.le_refl 0)
    obtain ⟨f', g', hf_le, hg_le, haef, hp'⟩ := (hP hφ).refine_frag s f g hva hsig hinv hmon hhw hrel hvg hp
    exact ⟨f', g', hf_le, hg_le, haef,
      ⟨Iris.UORA.unit, (◯V f', (Iris.UORA.unit, g')),
        Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq Iris.UORA.unit_left_id), hφ, hp'⟩⟩

end SepAllocEnvCore

/-! ## VM-Aware Environment-Indexed OOM Ground Bridge (`GroundHoldsAtOomEnvVmCore`, `SepAllocEnvVmCore`) -/

/-- VM-aware environment-indexed OOM-mode ground holding predicate parameterized solely by
    `(os : LinuxOsState)`, `(tp : BitVec 64)`, `(anonOk mappedOk : BitVec 64 → Bool)`, and
    `(h : GroundHeap)`, matching `Specs.Dsl.AllocIfaceFor.heapEnvVm` with zero dependence on
    registers, data byte contents, or `physMemAvail`, while faithfully tracking Slot-2
    `mappedPages` (`mappedPageTok` / `mappedPageRange`) ownership via `mappedOk`. -/
@[expose] def GroundHoldsAtOomEnvVmCore {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type)
    (os : LinuxOsState) (tp : BitVec 64)
    (anonOk mappedOk : BitVec 64 → Bool)
    (h : GroundHeap) (P : Iris.UPred (WorldURCore V DivW)) : Prop :=
  ∃ (f : MachineFragCore Regs LinuxUR) (g : GhostUR)
    (hvf : ✓{0} (◯V f : MachineURCore V)) (hvg : ✓{0} g),
    f.regs = none ∧
    f.exclMon = none ∧
    f.hwMon = {} ∧
    f.codeMem = (fun _ => none) ∧
    f.rxStage = (fun _ => none) ∧
    f.exclBound = {} ∧
    f.vaSlots.brkWin = none ∧
    (∀ g' : VaGranularity, g' ≠ .gib64 → VaPool.Empty (f.vaSlots.pool g')) ∧
    DfracAgreeOptRel tp f.tpidr ∧
    (∀ a, match f.dataMem a, h.phys a with
      | none, none => True
      | some c, some gc => DataCellMatchesGroundCell c gc
      | _, _ => False) ∧
    (∀ a ag, f.anonMem a = some ag →
      ag = Iris.toAgree ⟨true⟩ ∧ anonOk a = true ∧ os.isStackByte a = false) ∧
    ExclOptRel (fun p => os.brkStart = p.1 ∧ os.brk = p.2) f.brk ∧
    FdsRel os.fs f.os ∧
    f.fdCredit.val ≤ freeDynamicFds os.fs ∧
    ExclOptRel (StdinViewRel os f.stdout) f.stdin ∧
    ExclOptRel (StdoutViewRel os f.stderr) f.stdout ∧
    ExclOptRel (StderrViewRel os) f.stderr ∧
    DfracAgreePredOptRel (FsViewRel os) f.fsEntries ∧
    ExclOptRel (fun acts => os.sigActions = acts) f.sigActions ∧
    ExclOptRel (fun sas => os.sigAltStack = sas) f.sigAltStack ∧
    ExclOptRel (fun mask => os.sigMask = mask) f.sigMask ∧
    ExclOptRel (fun pend => os.sigPending = pend) f.sigPending ∧
    (∀ ag, f.oomMode = some ag → ag = Iris.toAgree (DiscreteVal.mk true)) ∧
    (∀ p : Nat, MappedPageOptRelPred mappedOk p (f.mappedPages p)) ∧
    h.auth = authOfGhost g ∧
    h.frag = fragOfGhost g ∧
    P 0 ⟨(◯V f, ((Iris.UORA.unit : StopTraceURCore State DivW), g)),
      ⟨hvf, Iris.UORA.unit_valid.validN, hvg⟩⟩

/-- Any legacy `GroundHoldsAtOomEnvCore` witness lifts directly to `GroundHoldsAtOomEnvVmCore`
    for arbitrary `mappedOk`. -/
theorem GroundHoldsAtOomEnvCore.toVm {State Regs : Type}
    {V : LinuxCpuView State Regs} {DivW : Type}
    {os : LinuxOsState} {tp : BitVec 64} {anonOk mappedOk : BitVec 64 → Bool}
    {h : GroundHeap} {P : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtOomEnvCore V DivW os tp anonOk h P) :
    GroundHoldsAtOomEnvVmCore V DivW os tp anonOk mappedOk h P := by
  obtain ⟨f, g, hvf, hvg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, hmp, h25, h26, hP⟩ := hp
  exact ⟨f, g, hvf, hvg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, (fun p => by rw [hmp]; trivial), h25, h26, hP⟩

theorem GroundHoldsAtOomEnvVmCore.entails {State Regs : Type}
    {V : LinuxCpuView State Regs} {DivW : Type}
    {os : LinuxOsState} {tp : BitVec 64} {anonOk mappedOk : BitVec 64 → Bool}
    {h : GroundHeap} {P Q : Iris.UPred (WorldURCore V DivW)}
    (hent : P ⊢ Q) (hp : GroundHoldsAtOomEnvVmCore V DivW os tp anonOk mappedOk h P) :
    GroundHoldsAtOomEnvVmCore V DivW os tp anonOk mappedOk h Q := by
  obtain ⟨f, g, hvf, hvg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, hP⟩ := hp
  exact ⟨f, g, hvf, hvg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, hent 0 _ hP⟩

/-- `GroundHoldsAtOomEnvVmCore` is completely invariant under changing `os.physMemAvail`. -/
theorem GroundHoldsAtOomEnvVmCore.with_physMemAvail {State Regs : Type}
    {V : LinuxCpuView State Regs} {DivW : Type}
    {os : LinuxOsState} {tp : BitVec 64} {anonOk mappedOk : BitVec 64 → Bool}
    {h : GroundHeap} {P : Iris.UPred (WorldURCore V DivW)} (p : Nat)
    (hp : GroundHoldsAtOomEnvVmCore V DivW os tp anonOk mappedOk h P) :
    GroundHoldsAtOomEnvVmCore V DivW { os with physMemAvail := p } tp anonOk mappedOk h P := by
  obtain ⟨f, g, hvf, hvg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, hP⟩ := hp
  exact ⟨f, g, hvf, hvg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, hP⟩

/-- Lift any `GroundHoldsAtOomEnvVmCore` witness into `GroundHoldsAtOomRawCore` at a concrete
    machine state `s` matching `(os, tp, anonOk, mappedOk, h)`. -/
theorem GroundHoldsAtOomEnvVmCore.to_holdsAtOom {State Regs : Type}
    {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {os : LinuxOsState} {tp : BitVec 64} {anonOk mappedOk : BitVec 64 → Bool}
    {h : GroundHeap} {P : Iris.UPred (WorldURCore V DivW)}
    (hos : V.stateOs s = os)
    (htp : V.stateTpidr s = tp)
    (hanon : ∀ a, anonOk a = true → ((V.stateMem s).perm a).mapped = true → (V.stateMem s).isAnon a = true)
    (hmapped : ∀ a, mappedOk a = true → ((V.stateMem s).perm a).mapped = true)
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s))
    (hsig : SigStateInvCore (V.stateOs s))
    (hm : h.Matches (V.stateMem s))
    (hp : GroundHoldsAtOomEnvVmCore V DivW os tp anonOk mappedOk h P)
    (hinv : V.stateInv s := by trivial) :
    GroundHoldsAtOomRawCore V DivW s h P := by
  obtain ⟨f, g, hvf, hvg, hregs, hmon, hhw, hcode, hrx, hexcl, hbw, hpool, htpidr, hdata, hanon_f, hbrk,
    hfds, hfdc, hstdin, hstdout, hstderr, hfs, hsa, hsas, hsm, hsp, hoom, hmp, hauth, hfrag, hP⟩ := hp
  subst hos; subst htp
  have hrel : MachineRelPropOomCore V true s f := by
    refine ⟨?_, htpidr, ?_, ?_, ?_, hbrk, trivial, hfds, hfdc, hstdin, hstdout, hstderr, hfs, ?_,
      hsa, hsas, ?_, hsm, hsp, hoom, ?_, ?_⟩
    · rw [hregs]; trivial
    · intro a c hc
      have ha := hdata a
      rw [hc] at ha
      cases hpa : h.phys a with
      | none => rw [hpa] at ha; exact False.elim ha
      | some gc =>
        rw [hpa] at ha
        exact dataCellRel_of_matches_groundCell (hm.1 a gc hpa) ha
    · intro a ag hag
      rw [hcode] at hag; cases hag
    · intro a ag hag
      obtain ⟨hag_eq, hok, hns⟩ := hanon_f a ag hag
      exact ⟨hag_eq, hanon a hok, hns⟩
    · unfold VaSlotsRelOomCore
      rw [hbw]
      exact ⟨.gib64, hpool, trivial⟩
    · intro k hk
      rw [hexcl] at hk; cases hk
    · exact ⟨(fun a ag hag => by rw [hcode] at hag; cases hag),
        (fun a r hr => by rw [hrx] at hr; cases hr)⟩
    · intro p; exact mappedPageOptRel_of_pred hmapped (hmp p)
  have hh : h = extractGroundHeapCore (V.stateMem s) f g := by
    apply GroundHeap.ext
    · funext a
      exact (physOfDataMem_of_matches_groundCell hm.1 hdata).symm
    · exact hauth
    · exact hfrag
  exact ⟨f, g, hvg, hva, hsig, hinv, hregs, hmon, (by rw [hhw]), hhw.symm ▸ hwMonRel_unit V s, hrel, hh, hP⟩

/-- Typeclass asserting that `P` can be refined inside any OOM-valid `(f, g)` to a sub-fragment
    `(f', g')` satisfying `AllocEnvVmFragCore gib64Only f'` (admitting Slot-2 `mappedPages`
    tokens in addition to all `SepAllocEnvCore` resources). -/
class SepAllocEnvVmCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (gib64Only : Bool) (P : Iris.UPred (WorldURCore V DivW)) : Prop where
  refine_frag : ∀ (s : State) (f : MachineFragCore Regs LinuxUR) (g : GhostUR)
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s))
    (hsig : SigStateInvCore (V.stateOs s))
    (hinv : V.stateInv s)
    (hmon : f.exclMon = none)
    (hhw : HwMonRel V s f.hwMon)
    (hrel : MachineRelPropOomCore V true s f) (hvg : ✓{0} g),
    P 0 ⟨(◯V f, ((Iris.UORA.unit : StopTraceURCore State DivW), g)),
      worldURCore_validN_of_oom_rel_ghost V DivW hva hsig hrel hvg hinv (by rw [hmon]; trivial) hhw⟩ →
    ∃ (f' : MachineFragCore Regs LinuxUR) (g' : GhostUR)
      (hf_le : f' ≼ f) (hg_le : g' ≼ g)
      (haef : AllocEnvVmFragCore gib64Only f'),
      P 0 ⟨(◯V f', ((Iris.UORA.unit : StopTraceURCore State DivW), g')),
        worldURCore_validN_of_oom_rel_ghost V DivW hva hsig
          (machineRelPropOomCore_mono V hrel hf_le)
          (Iris.ORA.validN_of_inc hg_le hvg) hinv
          (by rw [haef.2.2.2.2.2.2.2.1]; trivial)
          (haef.2.2.2.2.2.2.2.2.1.symm ▸ hwMonRel_unit V s)⟩

/-- Convert any `GroundHoldsAtOomRawCore` satisfying `[SepAllocEnvVmCore V DivW true P]` into a
    VM-aware `GroundHoldsAtOomEnvVmCore` witness on a sub-heap `h'.Sub h`. -/
theorem GroundHoldsAtOomRawCore.to_oomEnvVm {State Regs : Type}
    {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {P : Iris.UPred (WorldURCore V DivW)}
    [henv : SepAllocEnvVmCore V DivW true P]
    (hp : GroundHoldsAtOomRawCore V DivW s h P) :
    ∃ h' : GroundHeap, h'.Sub h ∧
      GroundHoldsAtOomEnvVmCore V DivW (V.stateOs s) (V.stateTpidr s)
        (fun a => (V.stateMem s).metaAnon a) (fun a => ((V.stateMem s).perm a).mapped) h' P := by
  obtain ⟨f, g, hvg, hva, hsig, hinv, _, hmon, _, hhw, hrel, hh, hP⟩ := hp
  obtain ⟨f', g', hf_le, hg_le, haef, hP'⟩ := henv.refine_frag s f g hva hsig hinv hmon hhw hrel hvg hP
  have hrel' : MachineRelPropOomCore V true s f' := machineRelPropOomCore_mono V hrel hf_le
  have hvg' : ✓{0} g' := Iris.ORA.validN_of_inc hg_le hvg
  have hvf' : ✓{0} (◯V f' : MachineURCore V) :=
    ⟨⟨(s, true, false)⟩, hva, hsig, hinv, hrel', (by rw [haef.2.2.2.2.2.2.2.1]; trivial),
      haef.2.2.2.2.2.2.2.2.1.symm ▸ hwMonRel_unit V s⟩
  let h' : GroundHeap := extractGroundHeapCore (V.stateMem s) f' g'
  have hsub : h'.Sub h := by
    rw [hh]
    exact extractGroundHeapCore_sub_of_allocEnvVm_inc V hrel hvg hf_le hg_le haef
  rcases hrel' with ⟨_, htp', hdata', _, han', hbrk', _, hfds', hfdc', hsi', hso', hse', hfs',
    _, hsa', hsas', _, hsm', hsp', hoom', _, hmp'⟩
  refine ⟨h', hsub, f', g', hvf', hvg', haef.1, haef.2.2.2.2.2.2.2.1, haef.2.2.2.2.2.2.2.2.1,
    haef.2.1, haef.2.2.2.2.2.2.1, haef.2.2.1, haef.2.2.2.1,
    haef.2.2.2.2.1 rfl,
    htp', ?_, ?_, hbrk', hfds', hfdc', hsi', hso', hse', hfs',
    hsa', hsas', hsm', hsp', hoom', hmp',
    rfl, rfl, hP'⟩
  · intro a
    dsimp only [h', extractGroundHeapCore, physOfDataMem]
    cases hc : f'.dataMem a with
    | none => trivial
    | some c =>
      have hcell := hdata' a c hc
      cases c with
      | inl e =>
        cases e with
        | excl t =>
          rcases t with ⟨tag⟩
          cases tag with
          | protNoneZero => exact False.elim (haef.2.2.2.2.2.2.2.2.2 a hc)
          | uninit | protNone | lazyFree => trivial
        | invalid => exact False.elim hcell
      | inr p =>
        rcases p with ⟨dq, ag⟩
        rcases haef.2.2.2.2.2.1 a dq ag hc with rfl | rfl
        · obtain ⟨_, b, hag, _, hr8, _⟩ := hcell
          change DataCellMatchesGroundCell (.inr (.own 1, ag))
            (GroundCell.rw ((V.stateMem s).read8 a))
          exact ⟨rfl, hr8.symm ▸ hag⟩
        · obtain ⟨_, b, hag, _, hr8, _⟩ := hcell
          change ag = Iris.toAgree ⟨(V.stateMem s).read8 a⟩
          exact hr8.symm ▸ hag
      | invalid => exact False.elim hcell
  · intro a ag hag
    obtain ⟨hag_eq, han, hns⟩ := han' a ag hag
    exact ⟨hag_eq, (memory_metaAnon_iff (V.stateMem s) a).mp han, hns⟩

/-- Exact-heap variant of `to_oomEnvVm`: projects `GroundHoldsAtOomRawCore` into
    `GroundHoldsAtOomEnvVmCore` on the **exact** ground heap `h` (padding `f'` with
    `groundPhysFragCore p_pad`, which leaves `f'.mappedPages` unchanged). -/
theorem GroundHoldsAtOomRawCore.to_oomEnvVm_exact {State Regs : Type}
    {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {P : Iris.UPred (WorldURCore V DivW)}
    [henv : SepAllocEnvVmCore V DivW true P]
    (hp : GroundHoldsAtOomRawCore V DivW s h P) :
    GroundHoldsAtOomEnvVmCore V DivW (V.stateOs s) (V.stateTpidr s)
      (fun a => (V.stateMem s).metaAnon a) (fun a => ((V.stateMem s).perm a).mapped) h P := by
  obtain ⟨f, g, hvg, hva, hsig, hinv_s, _, hmon, _, hhw, hrel, hh, hP⟩ := hp
  obtain ⟨f', g', hf_le, hg_le, haef, hP'⟩ := henv.refine_frag s f g hva hsig hinv_s hmon hhw hrel hvg hP
  have hrel' : MachineRelPropOomCore V true s f' := machineRelPropOomCore_mono V hrel hf_le
  have hm_h : h.Matches (V.stateMem s) := hh ▸ extractGroundHeapCore_matches_oom V hrel hvg
  let p_pad : BitVec 64 → Option GroundCell := fun a =>
    match f'.dataMem a with
    | none => h.phys a
    | some _ => none
  let f_pad : MachineFragCore Regs LinuxUR := f' • groundPhysFragCore p_pad
  have hm_pad : GroundHeap.PhysMatches p_pad (V.stateMem s) := fun a gc hpa => by
    dsimp only [p_pad] at hpa
    cases hf'a : f'.dataMem a with
    | none => rw [hf'a] at hpa; exact hm_h.1 a gc hpa
    | some _ => rw [hf'a] at hpa; cases hpa
  have hdisj_pad : ∀ a, physOfDataMem (V.stateMem s) f'.dataMem a = none ∨ p_pad a = none ∨
      ∃ b, physOfDataMem (V.stateMem s) f'.dataMem a = some (.ro b) ∧ p_pad a = some (.ro b) := by
    intro a
    cases hf'a : f'.dataMem a with
    | none => left; simp [physOfDataMem, hf'a]
    | some _ => right; left; simp [p_pad, hf'a]
  have hrel_pad : MachineRelPropOomCore V true s f_pad :=
    machineRelPropOomCore_op_groundPhys V hrel' hm_pad hdisj_pad
  have hmon_pad : f_pad.exclMon = none := by
    change Iris.ORA.op f'.exclMon (none : Option (Iris.Excl (DiscreteVal (Option Bool)))) = none
    rw [haef.2.2.2.2.2.2.2.1, opt_op_none_id]
  have hhw_pad : f_pad.hwMon = {} := by
    change f'.hwMon • ({} : HwMonFrag) = {}
    rw [haef.2.2.2.2.2.2.2.2.1]; rfl
  have hvf_pad : ✓{0} (◯V f_pad : MachineURCore V) :=
    ⟨⟨(s, true, false)⟩, hva, hsig, hinv_s, hrel_pad, (by rw [hmon_pad]; trivial),
      hhw_pad.symm ▸ hwMonRel_unit V s⟩
  have hregs_pad : f_pad.regs = none := by
    change Iris.ORA.op f'.regs (none : Option (Iris.Excl (DiscreteVal Regs))) = none
    rw [haef.1, opt_op_none_id]
  have hcode_pad : f_pad.codeMem = fun _ => none := by
    funext a
    change Iris.ORA.op (f'.codeMem a) (none : Option CodeCellUR) = none
    rw [haef.2.1, opt_op_none_id]
  have hrx_pad : f_pad.rxStage = fun _ => none := by
    funext a
    change Iris.ORA.op (f'.rxStage a) (none : Option _) = none
    rw [haef.2.2.2.2.2.2.1, opt_op_none_id]
  have hexcl_pad : f_pad.exclBound = {} := by
    change f'.exclBound • ({} : ExclBound) = {}
    rw [haef.2.2.1]; rfl
  have hva_pad : f_pad.vaSlots = f'.vaSlots := by
    change f'.vaSlots • ({} : VaAccount) = f'.vaSlots
    exact vaAccount_unit_right_id f'.vaSlots
  have hP_pad : P 0 ⟨(◯V f_pad, ((Iris.UORA.unit : StopTraceURCore State DivW), g)),
      ⟨hvf_pad, Iris.UORA.unit_valid.validN, hvg⟩⟩ := by
    obtain ⟨gr, hgr⟩ := hg_le
    refine Iris.UPred.mono P hP'
      (Iris.IncOrd.incN_ordN ⟨(◯V (groundPhysFragCore p_pad), (Iris.UORA.unit, gr)),
        Iris.OFE.Dist.of_eq ?_⟩) (Nat.le_refl 0)
    refine Prod.ext rfl (Prod.ext Iris.UORA.unit_left_id.symm hgr)
  obtain ⟨fr, hfr⟩ := hf_le
  rcases hrel_pad with ⟨_, htp_p, _, _, han_p, hbrk_p, _, hfds_p, hfdc_p, hsi_p, hso_p, hse_p,
    hfs_p, _, hsa_p, hsas_p, _, hsm_p, hsp_p, hoom_p, _, hmp_p⟩
  refine ⟨f_pad, g, hvf_pad, hvg, hregs_pad, hmon_pad, hhw_pad, hcode_pad, hrx_pad, hexcl_pad,
    hva_pad ▸ haef.2.2.2.1, hva_pad ▸ haef.2.2.2.2.1 rfl,
    htp_p, ?_, ?_, hbrk_p, hfds_p, hfdc_p, hsi_p, hso_p, hse_p, hfs_p,
    hsa_p, hsas_p, hsm_p, hsp_p, hoom_p, hmp_p,
    congrArg GroundHeap.auth hh, congrArg GroundHeap.frag hh, hP_pad⟩
  · intro a
    have hdm : f_pad.dataMem a = f'.dataMem a • (p_pad a).map groundCellToDataCell := rfl
    rw [hdm]
    cases hf'a : f'.dataMem a with
    | none =>
      rw [opt_none_op_id]
      dsimp only [p_pad]
      rw [hf'a]
      cases hpa : h.phys a with
      | none => trivial
      | some gc =>
        cases gc with
        | rw b => exact ⟨rfl, rfl⟩
        | ro b => exact rfl
        | protNone => trivial
        | lazy => trivial
    | some c =>
      have hp0 : p_pad a = none := by simp [p_pad, hf'a]
      rw [hp0, Option.map_none, opt_op_none_id]
      have hcell := hrel'.2.2.1 a c hf'a
      have hcomb_a : ∀ c2, fr.dataMem a = some c2 → DataCellRel (V.stateMem s) a (c • c2) := by
        intro c2 hc2
        exact hrel.2.2.1 a (c • c2) (by
          rw [hfr]; change f'.dataMem a • fr.dataMem a = _; rw [hf'a, hc2]; rfl)
      have hha : h.phys a = physOfDataMem (V.stateMem s) f.dataMem a := by
        rw [hh]; rfl
      rw [hha, hfr]
      have hfdm : (f' • fr).dataMem a = f'.dataMem a • fr.dataMem a := rfl
      dsimp only [physOfDataMem]
      rw [hfdm, hf'a]
      cases c with
      | inl e =>
        cases e with
        | excl t =>
          rcases t with ⟨tag⟩
          cases hfr_a : fr.dataMem a with
          | none =>
            rw [opt_op_none_id]
            cases tag with
            | protNoneZero => exact False.elim (haef.2.2.2.2.2.2.2.2.2 a hf'a)
            | uninit | protNone | lazyFree => trivial
          | some c2 =>
            have hinv := hcomb_a c2 hfr_a
            rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨_, _⟩ | _ <;> exact False.elim hinv
        | invalid => exact False.elim hcell
      | inr p =>
        rcases p with ⟨dq, ag⟩
        rcases haef.2.2.2.2.2.1 a dq ag hf'a with rfl | rfl
        · cases hfr_a : fr.dataMem a with
          | none =>
            rw [opt_op_none_id]
            obtain ⟨_, b, hag, _, hr8, _⟩ := hcell
            exact ⟨rfl, hr8.symm ▸ hag⟩
          | some c2 =>
            have hinv := hcomb_a c2 hfr_a
            rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨dq2, _⟩ | _
            · exact False.elim hinv
            · exact False.elim hinv
            · exact False.elim (dfrac_not_valid_op_own_one dq2
                (Iris.ORA.comm (x := Iris.DFrac.own 1) (y := dq2) ▸ hinv.1))
            · exact False.elim hinv
        · obtain ⟨_, b, hag, _, hr8, _⟩ := hcell
          cases hfr_a : fr.dataMem a with
          | none =>
            rw [opt_op_none_id]
            exact hr8.symm ▸ hag
          | some c2 =>
            have hinv := hcomb_a c2 hfr_a
            rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨dq2, _⟩ | _
            · exact False.elim hinv
            · exact False.elim hinv
            · cases dq2 <;> exact hr8.symm ▸ hag
            · exact False.elim hinv
      | invalid => exact False.elim hcell
  · intro a ag hag
    obtain ⟨hag_eq, han, hns⟩ := han_p a ag hag
    exact ⟨hag_eq, (memory_metaAnon_iff (V.stateMem s) a).mp han, hns⟩

namespace SepAllocEnvVmCore

theorem of_allocEnvCore {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {gib64Only : Bool} {P : Iris.UPred (WorldURCore V DivW)}
    [h : SepAllocEnvCore V DivW gib64Only P] : SepAllocEnvVmCore V DivW gib64Only P where
  refine_frag s f g hva hsig hinv hmon hhw hrel hvg hP := by
    obtain ⟨f', g', hf_le, hg_le, haef, hP'⟩ := h.refine_frag s f g hva hsig hinv hmon hhw hrel hvg hP
    exact ⟨f', g', hf_le, hg_le, haef.toVm, hP'⟩

theorem of_entails_iff {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {gib64Only : Bool} {P Q : Iris.UPred (WorldURCore V DivW)} (hPQ : P ⊢ Q) (hQP : Q ⊢ P)
    [hq : SepAllocEnvVmCore V DivW gib64Only Q] : SepAllocEnvVmCore V DivW gib64Only P where
  refine_frag s f g hva hsig hinv hmon hhw hrel hvg hP := by
    obtain ⟨f', g', hf_le, hg_le, haef, hQ'⟩ := hq.refine_frag s f g hva hsig hinv hmon hhw hrel hvg (hPQ 0 _ hP)
    exact ⟨f', g', hf_le, hg_le, haef, hQP 0 _ hQ'⟩

theorem of_true {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {P : Iris.UPred (WorldURCore V DivW)}
    [h : SepAllocEnvVmCore V DivW true P] : SepAllocEnvVmCore V DivW false P where
  refine_frag s f g hva hsig hinv hmon hhw hrel hvg hP := by
    obtain ⟨f', g', hf_le, hg_le, haef, hP'⟩ := h.refine_frag s f g hva hsig hinv hmon hhw hrel hvg hP
    exact ⟨f', g', hf_le, hg_le,
      ⟨haef.1, haef.2.1, haef.2.2.1, haef.2.2.2.1, (fun hc => (Bool.false_ne_true hc).elim),
       haef.2.2.2.2.2.1, haef.2.2.2.2.2.2.1, haef.2.2.2.2.2.2.2.1, haef.2.2.2.2.2.2.2.2.1,
       haef.2.2.2.2.2.2.2.2.2⟩, hP'⟩

/-- Upgrade any `SepAllocEnvVmCore V DivW false P` (which may contain dynamic `vaSlotsAt g` terms,
    such as `mallocng`'s `metaAreaSep`) to `SepAllocEnvVmCore V DivW true P` whenever `P` owns at
    least one `.gib64` VA slot (`P ⊢ ownFragCore (fragVaSlotsCore 1)`). -/
theorem of_vaSlots1 {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {P : Iris.UPred (WorldURCore V DivW)}
    [h : SepAllocEnvVmCore V DivW false P]
    (hva1 : P ⊢ ownFragCore V DivW (fragVaSlotsCore 1)) :
    SepAllocEnvVmCore V DivW true P where
  refine_frag s f g hva hsig hinv hmon hhw hrel hvg hP := by
    obtain ⟨f', g', hf_le, hg_le, haef, hP'⟩ := h.refine_frag s f g hva hsig hinv hmon hhw hrel hvg hP
    have hrel' : MachineRelPropOomCore V true s f' := machineRelPropOomCore_mono V hrel hf_le
    have hown := hva1 0 _ hP'
    obtain ⟨r1, hr1⟩ := Iris.OrdIncN.ordN_incN hown
    have heq1 := Iris.OFE.Discrete.discrete_0 hr1
    dsimp only at heq1
    have hf_inc : (fragVaSlotsCore (Regs := Regs) 1) ≼ f' := by
      have hfr' := congrArg (fun x : WorldURCore V DivW => x.1.frag) heq1
      exact ⟨r1.1.frag, hfr'⟩
    obtain ⟨fr, hfr⟩ := hf_inc
    have hgib_pos : 1 ≤ (f'.vaSlots.pool .gib64).val := by
      have hp := congrArg (fun x : MachineFragCore Regs LinuxUR => (x.vaSlots.pool .gib64).val) hfr
      change (f'.vaSlots.pool .gib64).val = 1 + (fr.vaSlots.pool .gib64).val at hp
      omega
    have hgib_only : ∀ g' : VaGranularity, g' ≠ .gib64 → VaPool.Empty (f'.vaSlots.pool g') := by
      have hva_rel := hrel'.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      unfold VaSlotsRelOomCore at hva_rel
      rw [haef.2.2.2.1] at hva_rel
      obtain ⟨g0, hother, _⟩ := hva_rel
      by_cases hg0 : g0 = .gib64
      · subst hg0; exact hother
      · exfalso
        have hemp := (hother .gib64 (Ne.symm hg0)).1
        omega
    exact ⟨f', g', hf_le, hg_le,
      ⟨haef.1, haef.2.1, haef.2.2.1, haef.2.2.2.1, fun _ => hgib_only,
       haef.2.2.2.2.2.1, haef.2.2.2.2.2.2.1, haef.2.2.2.2.2.2.2.1, haef.2.2.2.2.2.2.2.2.1,
       haef.2.2.2.2.2.2.2.2.2⟩, hP'⟩

instance instEmp {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (gib64Only : Bool) :
    SepAllocEnvVmCore V DivW gib64Only (iprop(emp) : Iris.UPred (WorldURCore V DivW)) :=
  of_allocEnvCore (h := SepAllocEnvCore.instEmp V DivW gib64Only)

instance instPure {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (gib64Only : Bool) (φ : Prop) :
    SepAllocEnvVmCore V DivW gib64Only (iprop(⌜φ⌝) : Iris.UPred (WorldURCore V DivW)) :=
  of_allocEnvCore (h := SepAllocEnvCore.instPure V DivW gib64Only φ)

theorem of_ownFrag {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {gib64Only : Bool} {f0 : MachineFragCore Regs LinuxUR} (haef : AllocEnvVmFragCore gib64Only f0) :
    SepAllocEnvVmCore V DivW gib64Only (ownFragCore V DivW f0) where
  refine_frag _ f g _ _ _ _ _ _ _ hown := by
    obtain ⟨r, hr⟩ := Iris.OrdIncN.ordN_incN hown
    have h1 := Iris.OFE.Discrete.discrete_0 hr
    dsimp only at h1
    have hm : (◯V f : MachineURCore V) = (◯V f0 : MachineURCore V) • r.1 := congrArg Prod.fst h1
    rcases hr1 : r.1 with ⟨ma, f2⟩
    rw [hr1] at hm
    have hma : ma = none := by
      have := congrArg Iris.View.auth hm
      cases ma with | none => rfl | some _ => exact nomatch this
    subst hma
    have hf_le : f0 ≼ f := ⟨f2, congrArg Iris.View.frag hm⟩
    exact ⟨f0, Iris.UORA.unit, hf_le, ⟨g, Iris.UORA.unit_left_id.symm⟩, haef, Iris.ORA.ordN_refl _⟩

theorem of_ownGhost {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {gib64Only : Bool} (g0 : GhostUR) :
    SepAllocEnvVmCore V DivW gib64Only (UPred.ownM (ghostWorldCore V DivW g0)) :=
  of_allocEnvCore (h := SepAllocEnvCore.of_ownGhost g0)

instance instSep {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {gib64Only : Bool} {P1 P2 : Iris.UPred (WorldURCore V DivW)}
    [h1 : SepAllocEnvVmCore V DivW gib64Only P1] [h2 : SepAllocEnvVmCore V DivW gib64Only P2] :
    SepAllocEnvVmCore V DivW gib64Only iprop(P1 ∗ P2) where
  refine_frag s f g hva hsig hinv hmon hhw hrel hvg hsep := by
    rcases hsep with ⟨w1, w2, hord, hp1, hp2⟩
    obtain ⟨r, hr⟩ := Iris.OrdIncN.ordN_incN hord
    have heq := Iris.OFE.Discrete.discrete_0 hr
    dsimp only at heq
    rcases w1 with ⟨⟨ma1, f1⟩, st1, g1⟩
    rcases w2 with ⟨⟨ma2, f2⟩, st2, g2⟩
    rcases r with ⟨⟨mar, fr⟩, str, gr⟩
    have hm_eq := congrArg Prod.fst heq
    have hst_eq := congrArg (fun p => p.2.1) heq
    have hg_eq : g = (g1 • g2) • gr := congrArg (fun p => p.2.2) heq
    have hma_all : (ma1 • ma2) • mar = none := (congrArg Iris.View.auth hm_eq).symm
    have ⟨hma1, hma2⟩ := opt_op_eq_none (opt_op_eq_none hma_all).1
    subst hma1; subst hma2
    have hst_all : (st1 • st2) • str = (Iris.UORA.unit : StopTraceURCore State DivW) := hst_eq.symm
    have ⟨hst1, hst2⟩ := stopTraceURCore_op_eq_unit (stopTraceURCore_op_eq_unit hst_all).1
    subst hst1; subst hst2
    have hf_eq : f = (f1 • f2) • fr := congrArg Iris.View.frag hm_eq
    have hmon_all : (f1.exclMon • f2.exclMon) • fr.exclMon = none :=
      (congrArg MachineFragCore.exclMon hf_eq).symm.trans hmon
    have ⟨hmon1, hmon2⟩ := opt_op_eq_none (opt_op_eq_none hmon_all).1
    have hhw12 : HwMonRel V s (f1.hwMon • f2.hwMon) :=
      hwMonRel_mono_left V (congrArg MachineFragCore.hwMon hf_eq ▸ hhw)
    have hhw1 : HwMonRel V s f1.hwMon := hwMonRel_mono_left V hhw12
    have hhw2 : HwMonRel V s f2.hwMon :=
      hwMonRel_mono_left V (Iris.ORA.comm (x := f1.hwMon) (y := f2.hwMon) ▸ hhw12)
    have hf1_le : f1 ≼ f := ⟨f2 • fr, by rw [hf_eq]; ac_rfl⟩
    have hf2_le : f2 ≼ f := ⟨f1 • fr, by rw [hf_eq]; ac_rfl⟩
    have hg1_le : g1 ≼ g := ⟨g2 • gr, by rw [hg_eq]; ac_rfl⟩
    have hg2_le : g2 ≼ g := ⟨g1 • gr, by rw [hg_eq]; ac_rfl⟩
    have hrel1 : MachineRelPropOomCore V true s f1 := machineRelPropOomCore_mono V hrel hf1_le
    have hrel2 : MachineRelPropOomCore V true s f2 := machineRelPropOomCore_mono V hrel hf2_le
    have hvg1 : ✓{0} g1 := Iris.ORA.validN_of_inc hg1_le hvg
    have hvg2 : ✓{0} g2 := Iris.ORA.validN_of_inc hg2_le hvg
    obtain ⟨f1', g1', hf1', hg1', haef1, hp1'⟩ := h1.refine_frag s f1 g1 hva hsig hinv hmon1 hhw1 hrel1 hvg1 hp1
    obtain ⟨f2', g2', hf2', hg2', haef2, hp2'⟩ := h2.refine_frag s f2 g2 hva hsig hinv hmon2 hhw2 hrel2 hvg2 hp2
    obtain ⟨rf1, hrf1⟩ := hf1'
    obtain ⟨rf2, hrf2⟩ := hf2'
    obtain ⟨rg1, hrg1⟩ := hg1'
    obtain ⟨rg2, hrg2⟩ := hg2'
    have hf12_le : (f1' • f2') ≼ f := ⟨(rf1 • rf2) • fr, by rw [hf_eq, hrf1, hrf2]; ac_rfl⟩
    have hg12_le : (g1' • g2') ≼ g := ⟨(rg1 • rg2) • gr, by rw [hg_eq, hrg1, hrg2]; ac_rfl⟩
    have hrel12 : MachineRelPropOomCore V true s (f1' • f2') := machineRelPropOomCore_mono V hrel hf12_le
    refine ⟨f1' • f2', g1' • g2', hf12_le, hg12_le,
      allocEnvVmFragCore_op_of_rel haef1 haef2 hrel12, ?_⟩
    refine ⟨(◯V f1', (Iris.UORA.unit, g1')), (◯V f2', (Iris.UORA.unit, g2')), ?_, hp1', hp2'⟩
    exact Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq (Prod.ext rfl (Prod.ext Iris.UORA.unit_left_id rfl)))

instance instExists {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {gib64Only : Bool} {α : Sort _} {Φ : α → Iris.UPred (WorldURCore V DivW)}
    [hΦ : ∀ x, SepAllocEnvVmCore V DivW gib64Only (Φ x)] :
    SepAllocEnvVmCore V DivW gib64Only iprop(∃ x, Φ x) where
  refine_frag s f g hva hsig hinv hmon hhw hrel hvg hEx := by
    rcases hEx with ⟨Q, ⟨x, rfl⟩, hPx⟩
    obtain ⟨f', g', hf_le, hg_le, haef, hPx'⟩ := (hΦ x).refine_frag s f g hva hsig hinv hmon hhw hrel hvg hPx
    exact ⟨f', g', hf_le, hg_le, haef, ⟨Φ x, ⟨x, rfl⟩, hPx'⟩⟩

instance instOr {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {gib64Only : Bool} {P1 P2 : Iris.UPred (WorldURCore V DivW)}
    [h1 : SepAllocEnvVmCore V DivW gib64Only P1] [h2 : SepAllocEnvVmCore V DivW gib64Only P2] :
    SepAllocEnvVmCore V DivW gib64Only iprop(P1 ∨ P2) where
  refine_frag s f g hva hsig hinv hmon hhw hrel hvg hOr := by
    rcases hOr with hp1 | hp2
    · obtain ⟨f', g', hf_le, hg_le, haef, hp1'⟩ := h1.refine_frag s f g hva hsig hinv hmon hhw hrel hvg hp1
      exact ⟨f', g', hf_le, hg_le, haef, Or.inl hp1'⟩
    · obtain ⟨f', g', hf_le, hg_le, haef, hp2'⟩ := h2.refine_frag s f g hva hsig hinv hmon hhw hrel hvg hp2
      exact ⟨f', g', hf_le, hg_le, haef, Or.inr hp2'⟩

instance instCond {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {gib64Only : Bool} (b : Bool) {P1 P2 : Iris.UPred (WorldURCore V DivW)}
    [h1 : SepAllocEnvVmCore V DivW gib64Only P1] [h2 : SepAllocEnvVmCore V DivW gib64Only P2] :
    SepAllocEnvVmCore V DivW gib64Only (if b then P1 else P2) := by
  cases b <;> assumption

instance instIte {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {gib64Only : Bool} (p : Prop) [Decidable p] {P1 P2 : Iris.UPred (WorldURCore V DivW)}
    [h1 : SepAllocEnvVmCore V DivW gib64Only P1] [h2 : SepAllocEnvVmCore V DivW gib64Only P2] :
    SepAllocEnvVmCore V DivW gib64Only (if p then P1 else P2) := by
  by_cases hp : p <;> simp [hp] <;> assumption

theorem of_pure_sep {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {gib64Only : Bool} {φ : Prop} {P : Iris.UPred (WorldURCore V DivW)}
    (hP : φ → SepAllocEnvVmCore V DivW gib64Only P) :
    SepAllocEnvVmCore V DivW gib64Only iprop(⌜φ⌝ ∗ P) where
  refine_frag s f g hva hsig hinv hmon hhw hrel hvg hsep := by
    rcases hsep with ⟨w1, w2, hord, hφ, hp2⟩
    obtain ⟨r, hr⟩ := Iris.OrdIncN.ordN_incN hord
    have hp : P 0 ⟨(◯V f, ((Iris.UORA.unit : StopTraceURCore State DivW), g)),
        worldURCore_validN_of_oom_rel_ghost V DivW hva hsig hrel hvg hinv (by rw [hmon]; trivial) hhw⟩ :=
      Iris.UPred.mono _ hp2
        (Iris.IncOrd.incN_ordN ⟨w1 • r, Iris.OFE.Dist.of_eq (by
          have heq := Iris.OFE.Discrete.discrete_0 hr; dsimp only at heq ⊢; rw [heq]; ac_rfl)⟩)
        (Nat.le_refl 0)
    obtain ⟨f', g', hf_le, hg_le, haef, hp'⟩ := (hP hφ).refine_frag s f g hva hsig hinv hmon hhw hrel hvg hp
    exact ⟨f', g', hf_le, hg_le, haef,
      ⟨Iris.UORA.unit, (◯V f', (Iris.UORA.unit, g')),
        Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq Iris.UORA.unit_left_id), hφ, hp'⟩⟩

end SepAllocEnvVmCore

/-! ## World-Level Helpers for OOM Ground Adequacy (`ground_continuation_extract_oom_core`) -/

/-- Own the persistent OOM preserved-data-memory token `fragOomDmCore dm`. -/
@[expose] def ownOomDmCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (dm : BitVec 64 → Option DataCellUR) : Iris.UPred (WorldURCore V DivW) :=
  UPred.ownM (stopTraceWorldCore V DivW (fragOomDmCore dm))

/-- Step-0 world extraction for an OOM-mode ground continuation: reassembles the caller's
    `groundWorldCore h_frame` from `ownFragCore (fragDataMemCore dmBox.val)` (pinned in the
    OOM execution wand) and `ghostWorldCore (groundGhostUR h_frame)` (carried in the continuation),
    and extracts `V.stateStatus sf = .Running ∧ oomBox.val sf`. -/
theorem ground_continuation_extract_oom_core {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (statePc : State → BitVec 64)
    {h_frame : GroundHeap} {hm_frame_ghost : h_frame.GhostValid}
    {P_reg : BitVec 64 → Regs → Prop}
    {R_post : BitVec 64 → Regs → Iris.UPred (WorldURCore V DivW)}
    (hns : ∀ pc' rb', NoStopUPredCore V DivW (R_post pc' rb'))
    {pc' : BitVec 64} {oomBox : DiscreteVal (State → Prop)}
    {dmBox : DiscreteVal (BitVec 64 → Option DataCellUR)} {sf : State} :
    let dmFrame : BitVec 64 → Option DataCellUR := (groundPhysFragCore (Regs := Regs) h_frame.phys).dataMem
    let onStop : State → Prop := fun st =>
      ∃ h_post : GroundHeap,
        P_reg (statePc st) (V.stateRegs st) ∧
        h_post.Disjoint h_frame ∧
        (h_post.union h_frame).Matches (V.stateMem st) ∧
        GroundHoldsAtOomRawCore V DivW st h_post (R_post (statePc st) (V.stateRegs st))
    iprop((((((ownOomStopCore V DivW onStop ∗ ownOomDmCore V DivW dmFrame ∗
            UPred.ownM (ghostWorldCore V DivW (groundGhostUR h_frame hm_frame_ghost))) ∗
          (∃ rb', ⌜P_reg pc' rb'⌝ ∗ ownFragCore V DivW (fragRegsCore rb') ∗ R_post pc' rb')) ∗
          ⌜V.stateStatus sf = .Running ∧ statePc sf = pc'⌝) ∗
          StateInterpOomCore V DivW true sf) ∗
          (StopTraceInterpOomCore V DivW oomBox.val dmBox.val ∗
            ownFragCore V DivW (fragDataMemCore dmBox.val)))) ⊢
      (⌜V.stateStatus sf = .Running ∧ oomBox.val sf⌝ : Iris.UPred (WorldURCore V DivW)) := by
  intro dmFrame onStop n ⟨w, hw⟩ hsat
  have hw0_valid : ✓{0} w := Iris.ORA.validN_of_le (Nat.zero_le n) hw
  have hsat0 :
      iprop((((((ownOomStopCore V DivW onStop ∗ ownOomDmCore V DivW dmFrame ∗
              UPred.ownM (ghostWorldCore V DivW (groundGhostUR h_frame hm_frame_ghost))) ∗
            (∃ rb', ⌜P_reg pc' rb'⌝ ∗ ownFragCore V DivW (fragRegsCore rb') ∗ R_post pc' rb')) ∗
            ⌜V.stateStatus sf = .Running ∧ statePc sf = pc'⌝) ∗
            StateInterpOomCore V DivW true sf) ∗
            (StopTraceInterpOomCore V DivW oomBox.val dmBox.val ∗
              ownFragCore V DivW (fragDataMemCore dmBox.val)))) 0 ⟨w, hw0_valid⟩ :=
    Iris.UPred.mono _ hsat (Iris.ORA.ordN_refl w) (Nat.zero_le n)
  rcases hsat0 with ⟨wL, wSTDm, hdw_ord, hL, hSTDm⟩
  rcases hL with ⟨wA, wState, hdwL_ord, hA, hincState_ord⟩
  rcases hA with ⟨wB, wPure, hdwA_ord, hB, hsf_run, hsf_pc⟩
  rcases hB with ⟨wCF, wPost, hdwB_ord, hCF, Qpost, ⟨rb', hQpost⟩, hPost⟩
  subst hQpost
  rcases hCF with ⟨wStop, wDmGh, hdwCF_ord, hincStop_ord, hDmGh⟩
  rcases hDmGh with ⟨wOomDm, wGh, hdwDG_ord, hincOomDm_ord, hincGh_ord⟩
  rcases hPost with ⟨wPReg, wRegPost, hdwPost_ord, hPreg, hRegPost⟩
  rcases hRegPost with ⟨wRegs, wRPost, hdwRP_ord, hincRegs_ord, hRPost⟩
  rcases hSTDm with ⟨wTrace, wDm, hdwSTDm_ord, hincTrace_ord, hincDm_ord⟩
  obtain ⟨r0, hdw⟩ := Iris.OrdIncN.ordN_incN hdw_ord
  obtain ⟨r1, hdwL⟩ := Iris.OrdIncN.ordN_incN hdwL_ord
  obtain ⟨r2, hdwA⟩ := Iris.OrdIncN.ordN_incN hdwA_ord
  obtain ⟨r3, hdwB⟩ := Iris.OrdIncN.ordN_incN hdwB_ord
  obtain ⟨r4, hdwCF⟩ := Iris.OrdIncN.ordN_incN hdwCF_ord
  obtain ⟨r5, hdwDG⟩ := Iris.OrdIncN.ordN_incN hdwDG_ord
  obtain ⟨r6, hdwPost⟩ := Iris.OrdIncN.ordN_incN hdwPost_ord
  obtain ⟨r7, hdwRP⟩ := Iris.OrdIncN.ordN_incN hdwRP_ord
  obtain ⟨r8, hdwSTDm⟩ := Iris.OrdIncN.ordN_incN hdwSTDm_ord
  obtain ⟨rState, hincState⟩ := Iris.OrdIncN.ordN_incN hincState_ord
  obtain ⟨rTrace, hincTrace⟩ := Iris.OrdIncN.ordN_incN hincTrace_ord
  obtain ⟨rDm, hincDm⟩ := Iris.OrdIncN.ordN_incN hincDm_ord
  obtain ⟨rStop, hincStop⟩ := Iris.OrdIncN.ordN_incN hincStop_ord
  obtain ⟨rOomDm, hincOomDm⟩ := Iris.OrdIncN.ordN_incN hincOomDm_ord
  obtain ⟨rGh, hincGh⟩ := Iris.OrdIncN.ordN_incN hincGh_ord
  obtain ⟨rRegs, hincRegs⟩ := Iris.OrdIncN.ordN_incN hincRegs_ord
  let rRest : WorldURCore V DivW :=
    Iris.ORA.op r0 (Iris.ORA.op r1 (Iris.ORA.op r2 (Iris.ORA.op r3 (Iris.ORA.op r4
      (Iris.ORA.op r5 (Iris.ORA.op r6 (Iris.ORA.op r7 (Iris.ORA.op r8
        (Iris.ORA.op rState (Iris.ORA.op rTrace (Iris.ORA.op rDm (Iris.ORA.op rStop
          (Iris.ORA.op rOomDm (Iris.ORA.op rGh (Iris.ORA.op rRegs (Iris.ORA.op wPure wPReg))))))))))))))))
  have hw_eq : w =
      Iris.ORA.op (authStateOomCore V true sf, (authStopTraceOomCore oomBox.val dmBox.val, (Iris.UORA.unit : GhostUR)))
        (Iris.ORA.op (stopTraceWorldCore V DivW (fragOomStopCore onStop))
          (Iris.ORA.op (stopTraceWorldCore V DivW (fragOomDmCore dmFrame))
            (Iris.ORA.op (machineFragWorldCore V DivW (fragDataMemCore dmBox.val))
              (Iris.ORA.op (ghostWorldCore V DivW (groundGhostUR h_frame hm_frame_ghost))
                (Iris.ORA.op (machineFragWorldCore V DivW (fragRegsCore rb'))
                  (Iris.ORA.op wRPost rRest)))))) := by
    have e0 := Iris.OFE.Discrete.discrete_0 hdw
    have e1 := Iris.OFE.Discrete.discrete_0 hdwL
    have e2 := Iris.OFE.Discrete.discrete_0 hdwA
    have e3 := Iris.OFE.Discrete.discrete_0 hdwB
    have e4 := Iris.OFE.Discrete.discrete_0 hdwCF
    have e5 := Iris.OFE.Discrete.discrete_0 hdwDG
    have e6 := Iris.OFE.Discrete.discrete_0 hdwPost
    have e7 := Iris.OFE.Discrete.discrete_0 hdwRP
    have e8 := Iris.OFE.Discrete.discrete_0 hdwSTDm
    have e9 := Iris.OFE.Discrete.discrete_0 hincState
    have e10 := Iris.OFE.Discrete.discrete_0 hincTrace
    have e11 := Iris.OFE.Discrete.discrete_0 hincDm
    have e12 := Iris.OFE.Discrete.discrete_0 hincStop
    have e13 := Iris.OFE.Discrete.discrete_0 hincOomDm
    have e14 := Iris.OFE.Discrete.discrete_0 hincGh
    have e15 := Iris.OFE.Discrete.discrete_0 hincRegs
    dsimp only at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
    have hsi_eq :
        (authStateOomCore V true sf, (authStopTraceOomCore oomBox.val dmBox.val, (Iris.UORA.unit : GhostUR))) =
        Iris.ORA.op
          (authStateOomCore V true sf, ((Iris.UORA.unit : StopTraceURCore State DivW), (Iris.UORA.unit : GhostUR)))
          ((Iris.UORA.unit : MachineURCore V), (authStopTraceOomCore oomBox.val dmBox.val, (Iris.UORA.unit : GhostUR))) :=
      Prod.ext ucmra_unit_right_id.symm
        (Prod.ext Iris.UORA.unit_left_id.symm Iris.UORA.unit_left_id.symm)
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, hsi_eq]
    dsimp only [rRest, StateInterpOomCore, StopTraceInterpOomCore, StopTraceEffInterpOomCore,
      ownOomStopCore, ownOomDmCore, ownFragCore, stopTraceWorldCore, machineFragWorldCore, ghostWorldCore]
    ac_rfl
  have hw0 : ✓{0} w := hw0_valid
  rw [hw_eq] at hw0
  have hst_valid : ✓{0} (Iris.ORA.op (authStopTraceOomCore (DivW := DivW) oomBox.val dmBox.val)
      (Iris.ORA.op (fragOomStopCore onStop) (fragOomDmCore dmFrame))) := by
    have hv_st : ✓{0} (Iris.ORA.op (authStopTraceOomCore (DivW := DivW) oomBox.val dmBox.val)
          (Iris.ORA.op (fragOomStopCore onStop)
            (Iris.ORA.op (fragOomDmCore dmFrame)
              (Iris.ORA.op (Iris.UORA.unit : StopTraceURCore State DivW)
                (Iris.ORA.op Iris.UORA.unit
                  (Iris.ORA.op Iris.UORA.unit (Iris.ORA.op wRPost.2.1 rRest.2.1))))))) := hw0.2.1
    have hperm :
        Iris.ORA.op (authStopTraceOomCore (DivW := DivW) oomBox.val dmBox.val)
          (Iris.ORA.op (fragOomStopCore onStop)
            (Iris.ORA.op (fragOomDmCore dmFrame)
              (Iris.ORA.op (Iris.UORA.unit : StopTraceURCore State DivW)
                (Iris.ORA.op Iris.UORA.unit
                  (Iris.ORA.op Iris.UORA.unit (Iris.ORA.op wRPost.2.1 rRest.2.1)))))) =
        Iris.ORA.op
          (Iris.ORA.op (authStopTraceOomCore (DivW := DivW) oomBox.val dmBox.val)
            (Iris.ORA.op (fragOomStopCore onStop) (fragOomDmCore dmFrame)))
          (Iris.ORA.op wRPost.2.1 rRest.2.1) := by
      rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id]; ac_rfl
    exact Iris.ORA.validN_op_left (hperm ▸ hv_st)
  have hrel_st : StopTraceViewRelCore State DivW 0
      ⟨(((Sum.inr (fun _ => oomBox.val), some (Sum.inr dmBox.val)), []), (false, {}))⟩
      (((some (Iris.toAgree ⟨Sum.inr (fun _ => onStop)⟩), some (Iris.toAgree ⟨Sum.inr dmFrame⟩)), fun _ => none), {}) := by
    have h := (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State DivW) (n := 0)).mp hst_valid
    exact h
  have hbox_eq : oomBox.val = onStop := by
    have hag := hrel_st.1 (Iris.toAgree ⟨Sum.inr (fun _ => onStop)⟩) rfl
    have heq : (Sum.inr (fun _ => oomBox.val) : Sum (StopPredMonCore State) (Bool → State → Prop)) = Sum.inr (fun _ => onStop) :=
      congrArg DiscreteVal.val (Iris.toAgree.inj hag.symm)
    injection heq with hf
    exact congrFun hf false
  have hdm_eq : dmBox.val = dmFrame := by
    obtain ⟨v, hv_eq, hag⟩ := hrel_st.2.1 (Iris.toAgree ⟨Sum.inr dmFrame⟩) rfl
    injection hv_eq with hveq; subst hveq
    have heq : (Sum.inr dmFrame : Sum Nat (BitVec 64 → Option DataCellUR)) = Sum.inr dmBox.val :=
      congrArg DiscreteVal.val (Iris.OFE.Discrete.discrete_0 (Iris.toAgree.inj hag))
    exact (Sum.inr.inj heq).symm
  have hfrag_dm_eq : fragDataMemCore (Regs := Regs) dmBox.val = groundPhysFragCore h_frame.phys := by
    rw [hdm_eq]
    exact MachineFragCore.extLinux rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rcases wRPost with ⟨mPost, stPost, gPost⟩
  have hm_tot : ✓{0} (Iris.ORA.op (authStateOomCore V true sf)
      (Iris.ORA.op (◯V (groundPhysFragCore h_frame.phys) : MachineURCore V)
        (Iris.ORA.op (◯V (fragRegsCore rb') : MachineURCore V) mPost))) := by
    have hv_m : ✓{0} (Iris.ORA.op (authStateOomCore V true sf)
        (Iris.ORA.op (Iris.UORA.unit : MachineURCore V)
          (Iris.ORA.op Iris.UORA.unit
            (Iris.ORA.op (◯V (fragDataMemCore dmBox.val) : MachineURCore V)
              (Iris.ORA.op Iris.UORA.unit
                (Iris.ORA.op (◯V (fragRegsCore rb') : MachineURCore V)
                  (Iris.ORA.op mPost rRest.1))))))) := hw0.1
    rw [hfrag_dm_eq, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id] at hv_m
    have hperm :
        Iris.ORA.op (authStateOomCore V true sf)
          (Iris.ORA.op (◯V (groundPhysFragCore h_frame.phys) : MachineURCore V)
            (Iris.ORA.op (◯V (fragRegsCore rb') : MachineURCore V) (Iris.ORA.op mPost rRest.1))) =
        Iris.ORA.op
          (Iris.ORA.op (authStateOomCore V true sf)
            (Iris.ORA.op (◯V (groundPhysFragCore h_frame.phys) : MachineURCore V)
              (Iris.ORA.op (◯V (fragRegsCore rb') : MachineURCore V) mPost)))
          rRest.1 := by ac_rfl
    exact Iris.ORA.validN_op_left (hperm ▸ hv_m)
  rcases mPost with ⟨maPost, fPost⟩
  have hmaPost_none : maPost = none := by
    cases maPost with
    | none => rfl
    | some pa =>
      rcases pa with ⟨dq, _⟩
      dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op, authStateOomCore, authStateOomMonCore, Iris.optionOp] at hm_tot
      exact False.elim (dfrac_not_validN_own_one_op dq hm_tot.1)
  subst hmaPost_none
  have hmach : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem sf) ∧
      SigStateInvCore (V.stateOs sf) ∧
      V.stateInv sf ∧
      MachineRelPropOomCore V true sf
        (Iris.ORA.op (groundPhysFragCore h_frame.phys) (Iris.ORA.op (fragRegsCore rb') fPost)) ∧
      ExclMonOptRel false
        (Iris.ORA.op (groundPhysFragCore h_frame.phys) (Iris.ORA.op (fragRegsCore rb') fPost)).exclMon ∧
      HwMonRel V sf
        (Iris.ORA.op (groundPhysFragCore h_frame.phys) (Iris.ORA.op (fragRegsCore rb') fPost)).hwMon :=
    (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore V) (n := 0)).mp hm_tot
  obtain ⟨hsf_va, hsf_sig, hsf_inv, hrel_all, hmon_all, hhw_all⟩ := hmach
  have hmon_post : fPost.exclMon = none := by
    change ExclMonOptRel false
      (Iris.ORA.op (none : Option (Iris.Excl (DiscreteVal (Option Bool))))
        (Iris.ORA.op (some (Iris.Excl.excl ⟨none⟩)) fPost.exclMon)) at hmon_all
    rw [opt_none_op_id] at hmon_all
    exact (exclMonOptRel_op_some_frame_none hmon_all).1
  have hhw_regs_post : HwMonRel V sf ((fragRegsCore rb').hwMon • fPost.hwMon) :=
    Iris.UORA.unit_left_id (x := (fragRegsCore rb').hwMon • fPost.hwMon) ▸ hhw_all
  have hhw_mon_post : fPost.hwMon.exclMonAddr = none :=
    (exclMonAddrRel_op_some_frame_none hhw_regs_post.1).1
  have hhw_post : HwMonRel V sf fPost.hwMon :=
    hwMonRel_mono_left V (Iris.ORA.comm (x := (fragRegsCore rb').hwMon) (y := fPost.hwMon) ▸ hhw_regs_post)
  have hrel_regs_post : MachineRelPropOomCore V true sf (Iris.ORA.op (fragRegsCore rb') fPost) :=
    machineRelPropOomCore_mono V hrel_all ⟨groundPhysFragCore h_frame.phys, Iris.ORA.comm⟩
  have hregs_post : fPost.regs = none := by
    cases hrf : fPost.regs with
    | none => rfl
    | some e =>
      have h1 := hrel_regs_post.1
      change ExclOptRel _ (Iris.ORA.op (some (Iris.Excl.excl ⟨rb'⟩)) fPost.regs) at h1
      rw [hrf] at h1; exact False.elim h1
  have hrb'_eq : rb' = V.stateRegs sf := by
    have h1 := hrel_regs_post.1
    change ExclOptRel _ (Iris.ORA.op (some (Iris.Excl.excl ⟨rb'⟩)) fPost.regs) at h1
    rw [hregs_post, opt_op_none_id] at h1; exact h1.symm
  have hrel_post_fr : MachineRelPropOomCore V true sf (Iris.ORA.op fPost (groundPhysFragCore h_frame.phys)) :=
    machineRelPropOomCore_mono V hrel_all ⟨fragRegsCore rb', by ac_rfl⟩
  have hrel_post : MachineRelPropOomCore V true sf fPost :=
    machineRelPropOomCore_mono V hrel_post_fr ⟨groundPhysFragCore h_frame.phys, rfl⟩
  have hg_post_fr : ✓{0} (gPost • groundGhostUR h_frame hm_frame_ghost) := by
    have hv_g : ✓{0} (Iris.ORA.op (Iris.UORA.unit : GhostUR)
        (Iris.ORA.op Iris.UORA.unit
          (Iris.ORA.op Iris.UORA.unit
            (Iris.ORA.op Iris.UORA.unit
              (Iris.ORA.op (groundGhostUR h_frame hm_frame_ghost)
                (Iris.ORA.op Iris.UORA.unit
                  (Iris.ORA.op gPost rRest.2.2))))))) := hw0.2.2
    rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id,
        Iris.UORA.unit_left_id, Iris.UORA.unit_left_id] at hv_g
    have heq_g :
        Iris.ORA.op (groundGhostUR h_frame hm_frame_ghost) (Iris.ORA.op gPost rRest.2.2) =
        Iris.ORA.op (Iris.ORA.op gPost (groundGhostUR h_frame hm_frame_ghost)) rRest.2.2 := by ac_rfl
    exact Iris.ORA.validN_op_left (heq_g ▸ hv_g)
  have hg_post : ✓{0} gPost := Iris.ORA.validN_op_left hg_post_fr
  have hwRPost_v : ✓{0} ((◯V fPost : MachineURCore V), (stPost, gPost)) := by
    have hperm :
        Iris.ORA.op (authStateOomCore V true sf, (authStopTraceOomCore oomBox.val dmBox.val, (Iris.UORA.unit : GhostUR)))
          (Iris.ORA.op (stopTraceWorldCore V DivW (fragOomStopCore onStop))
            (Iris.ORA.op (stopTraceWorldCore V DivW (fragOomDmCore dmFrame))
              (Iris.ORA.op (machineFragWorldCore V DivW (fragDataMemCore dmBox.val))
                (Iris.ORA.op (ghostWorldCore V DivW (groundGhostUR h_frame hm_frame_ghost))
                  (Iris.ORA.op (machineFragWorldCore V DivW (fragRegsCore rb'))
                    (Iris.ORA.op ((◯V fPost : MachineURCore V), (stPost, gPost)) rRest)))))) =
        Iris.ORA.op ((◯V fPost : MachineURCore V), (stPost, gPost))
          (Iris.ORA.op (authStateOomCore V true sf, (authStopTraceOomCore oomBox.val dmBox.val, (Iris.UORA.unit : GhostUR)))
            (Iris.ORA.op (stopTraceWorldCore V DivW (fragOomStopCore onStop))
              (Iris.ORA.op (stopTraceWorldCore V DivW (fragOomDmCore dmFrame))
                (Iris.ORA.op (machineFragWorldCore V DivW (fragDataMemCore dmBox.val))
                  (Iris.ORA.op (ghostWorldCore V DivW (groundGhostUR h_frame hm_frame_ghost))
                    (Iris.ORA.op (machineFragWorldCore V DivW (fragRegsCore rb')) rRest)))))) := by ac_rfl
    exact Iris.ORA.validN_op_left (hperm ▸ hw0)
  have hRPost_clean : R_post pc' rb' 0
      ⟨(◯V fPost, ((Iris.UORA.unit : StopTraceURCore State DivW), gPost)),
       worldURCore_validN_of_oom_rel_ghost V DivW hsf_va hsf_sig hrel_post hg_post hsf_inv (by rw [hmon_post]; trivial) hhw_post⟩ :=
    hns pc' rb' 0 _ hwRPost_v hRPost
  let h_post : GroundHeap := extractGroundHeapCore (V.stateMem sf) fPost gPost
  have hd_post : h_post.Disjoint h_frame :=
    extractGroundHeapCore_disjoint_groundWorld_oom V hrel_post_fr hg_post_fr
  have hm_post : h_post.Matches (V.stateMem sf) :=
    extractGroundHeapCore_matches_oom V hrel_post hg_post
  have hm_frame_sf : h_frame.Matches (V.stateMem sf) := by
    have hrel_fr : MachineRelPropOomCore V true sf (groundPhysFragCore h_frame.phys) :=
      machineRelPropOomCore_mono V hrel_post_fr ⟨fPost, Iris.ORA.comm⟩
    exact dataMemRel_groundPhysFrag_matches hrel_fr.2.2.1 hm_frame_ghost
  have hm_union_sf : (h_post.union h_frame).Matches (V.stateMem sf) :=
    GroundHeap.union_matches hd_post hm_post hm_frame_sf
  refine ⟨hsf_run, ?_⟩
  rw [hbox_eq]
  refine ⟨h_post, ?_, hd_post, hm_union_sf, ?_⟩
  · rw [hsf_pc, ← hrb'_eq]; exact hPreg
  · rw [hsf_pc, ← hrb'_eq]
    exact ⟨fPost, gPost, hg_post, hsf_va, hsf_sig, hsf_inv, hregs_post, hmon_post, hhw_mon_post, hhw_post, hrel_post, rfl, hRPost_clean⟩

/-- Construct an initial step-0 valid `WorldURCore V DivW` for OOM ground adequacy: puts
    `fragDataMemCore dmFrame` alongside `StopTraceInterpOomCore onStop dmFrame` (for OOM frame
    preservation) and puts `fragOomAllowedCore`, `ownOomStopCore onStop`, `ownOomDmCore dmFrame`,
    and `ghostWorldCore (groundGhostUR h_frame)` in the continuation. -/
theorem ground_initial_sat_oom_core {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) {s0 : State}
    {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    {P_pre : Iris.UPred (WorldURCore V DivW)} {onStop : State → Prop}
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s0))
    (hsig : SigStateInvCore (V.stateOs s0))
    (hd : h_pre.Disjoint h_frame)
    (hm : (h_pre.union h_frame).Matches (V.stateMem s0))
    (hfrozen : ∀ a, frozenDom a = true →
      ((V.stateMem s0).perm a = some Perm.rx ∨ (V.stateMem s0).perm a = some Perm.ro) ∧
      (V.stateMem s0).isLazyFree a = false)
    (hpre : GroundHoldsAtOomRawCore V DivW s0 h_pre P_pre)
    (hicache : ∀ a, frozenDom a = true → (V.stateMem s0).perm a = some Perm.rx →
      5 ≤ V.stateIcacheRank s0 a := by intro _ _ _; exact Nat.le_refl 5) :
    let dmFrame : BitVec 64 → Option DataCellUR := (groundPhysFragCore (Regs := Regs) h_frame.phys).dataMem
    ∃ (x0 : WorldURCore V DivW) (hv0 : ✓{0} x0),
      iprop((StateInterpOomCore V DivW true s0 ∗
          (StopTraceInterpOomCore V DivW onStop dmFrame ∗
            ownFragCore V DivW (fragDataMemCore dmFrame))) ∗
        ((ownFragCore V DivW (frozenPoolFragCore (V.stateMem s0) frozenDom) ∗
          ownFragCore V DivW (fragRegsCore (V.stateRegs s0)) ∗ P_pre) ∗
         (ownFragCore V DivW fragOomAllowedCore ∗
          ownOomStopCore V DivW onStop ∗
          ownOomDmCore V DivW dmFrame ∗
          UPred.ownM (ghostWorldCore V DivW (groundGhostUR h_frame (GroundHeap.matches_union_right hd hm).2)))))
        0 ⟨x0, hv0⟩ := by
  intro dmFrame
  have hm_frame : h_frame.Matches (V.stateMem s0) := GroundHeap.matches_union_right hd hm
  obtain ⟨f_pre, g_pre, hvg_pre, _, _, hinv, hregs_pre, hmon_pre, hhw_mon_pre, hhw_pre, hrel_pre, hh_pre, hP_pre⟩ := hpre
  let f_pre_fr : MachineFragCore Regs LinuxUR := f_pre • groundPhysFragCore h_frame.phys
  have hrel_pre_fr : MachineRelPropOomCore V true s0 f_pre_fr := by
    refine machineRelPropOomCore_op_groundPhys V hrel_pre hm_frame.1 (fun a => ?_)
    simpa [hh_pre, extractGroundHeapCore] using hd.1 a
  have hregs_pre_fr : f_pre_fr.regs = none := by
    change f_pre.regs • none = none; rw [hregs_pre]; rfl
  let f_regs_pre_fr : MachineFragCore Regs LinuxUR := fragRegsCore (V.stateRegs s0) • f_pre_fr
  have hrel_regs_pre_fr : MachineRelPropOomCore V true s0 f_regs_pre_fr :=
    machineRelPropOomCore_op_regs V hregs_pre_fr hrel_pre_fr
  let f_pool : MachineFragCore Regs LinuxUR :=
    frozenPoolFragCore (V.stateMem s0) frozenDom • f_regs_pre_fr
  have hrel_pool : MachineRelPropOomCore V true s0 f_pool :=
    machineRelPropOomCore_op_frozenPool V hrel_regs_pre_fr hfrozen hicache
  let f0 : MachineFragCore Regs LinuxUR := fragOomAllowedCore • f_pool
  have hrel0 : MachineRelPropOomCore V true s0 f0 :=
    machineRelPropOomCore_op_oomAllowed V hrel_pool
  let g0 : GhostUR := g_pre • groundGhostUR h_frame hm_frame.2
  have hg0 : ✓{0} g0 :=
    ghostUR_validN_op_groundGhost hvg_pre hm_frame.2
      (fun γ => by simpa [hh_pre, extractGroundHeapCore] using hd.2.1 γ)
      (fun γ k => by simpa [hh_pre, extractGroundHeapCore] using hd.2.2.1 γ k)
      (fun γ mp k bs h => hd.2.2.2 γ mp k bs (by simpa [hh_pre, extractGroundHeapCore] using h))
  let wS : WorldURCore V DivW :=
    (authStateOomCore V true s0, ((Iris.UORA.unit : StopTraceURCore State DivW), (Iris.UORA.unit : GhostUR)))
  let wST : WorldURCore V DivW := stopTraceWorldCore V DivW (authStopTraceOomCore onStop dmFrame)
  let wDm : WorldURCore V DivW := machineFragWorldCore V DivW (fragDataMemCore dmFrame)
  let wPool : WorldURCore V DivW := machineFragWorldCore V DivW (frozenPoolFragCore (V.stateMem s0) frozenDom)
  let wRegs : WorldURCore V DivW := machineFragWorldCore V DivW (fragRegsCore (V.stateRegs s0))
  let wPre : WorldURCore V DivW := (◯V f_pre, ((Iris.UORA.unit : StopTraceURCore State DivW), g_pre))
  let wOom : WorldURCore V DivW := machineFragWorldCore V DivW fragOomAllowedCore
  let wStop : WorldURCore V DivW := stopTraceWorldCore V DivW (fragOomStopCore onStop)
  let wOomDm : WorldURCore V DivW := stopTraceWorldCore V DivW (fragOomDmCore dmFrame)
  let wGh : WorldURCore V DivW := ghostWorldCore V DivW (groundGhostUR h_frame hm_frame.2)
  let stFrag0 : StopTraceURCore State DivW := Iris.ORA.op (fragOomStopCore onStop) (fragOomDmCore dmFrame)
  let x0 : WorldURCore V DivW :=
    (Iris.ORA.op (authStateOomCore V true s0) (◯V f0),
      (Iris.ORA.op (authStopTraceOomCore onStop dmFrame) stFrag0, g0))
  have hv0 : ✓{0} x0 := by
    refine ⟨?_, ⟨?_, hg0⟩⟩
    · refine (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore V) (n := 0)).mpr ⟨hva, hsig, hinv, hrel0, ?_, ?_⟩
      · change ExclMonOptRel false (none • (none • (some (.excl ⟨none⟩) • (f_pre.exclMon • none))))
        rw [hmon_pre]; trivial
      · have hfr_hw : f_pre_fr.hwMon = f_pre.hwMon := ucmra_unit_right_id
        have hregs_hw : HwMonRel V s0 f_regs_pre_fr.hwMon :=
          hwMonRel_op_fragRegsCore V (hfr_hw ▸ hhw_mon_pre) (hfr_hw ▸ hhw_pre)
        have hpool_hw : HwMonRel V s0 f_pool.hwMon :=
          Iris.UORA.unit_left_id (x := f_regs_pre_fr.hwMon).symm ▸ hregs_hw
        exact Iris.UORA.unit_left_id (x := f_pool.hwMon).symm ▸ hpool_hw
    · refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State DivW) (n := 0)).mpr
        ⟨?_, ?_, ?_, EffFragCore.isErasedOnly_unit⟩
      · intro ag hag; injection hag with heq; subst heq; exact .rfl
      · intro ag hag; injection hag with heq; subst heq; exact ⟨Sum.inr dmFrame, rfl, .rfl⟩
      · intro _ _ h; exact nomatch h
  have hfrag_dm_eq : fragDataMemCore (Regs := Regs) dmFrame = groundPhysFragCore h_frame.phys :=
    MachineFragCore.extLinux rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hx0_eq : x0 =
      (wS • (wST • wDm)) • ((wPool • (wRegs • wPre)) • (wOom • (wStop • (wOomDm • wGh)))) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change Iris.ORA.op (authStateOomCore V true s0) (◯V f0) =
        Iris.ORA.op
          (Iris.ORA.op (authStateOomCore V true s0)
            (Iris.ORA.op (Iris.UORA.unit : MachineURCore V) (◯V (fragDataMemCore dmFrame))))
          (Iris.ORA.op
            (Iris.ORA.op (◯V (frozenPoolFragCore (V.stateMem s0) frozenDom))
              (Iris.ORA.op (◯V (fragRegsCore (V.stateRegs s0))) (◯V f_pre)))
            (Iris.ORA.op (◯V fragOomAllowedCore)
              (Iris.ORA.op Iris.UORA.unit (Iris.ORA.op Iris.UORA.unit Iris.UORA.unit))))
      rw [hfrag_dm_eq, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id,
          ucmra_unit_right_id]
      have hrearr :
          Iris.ORA.op
            (Iris.ORA.op (authStateOomCore V true s0) (◯V (groundPhysFragCore h_frame.phys)))
            (Iris.ORA.op
              (Iris.ORA.op (◯V (frozenPoolFragCore (V.stateMem s0) frozenDom))
                (Iris.ORA.op (◯V (fragRegsCore (V.stateRegs s0))) (◯V f_pre)))
              (◯V fragOomAllowedCore)) =
          Iris.ORA.op (authStateOomCore V true s0)
            (Iris.ORA.op (◯V fragOomAllowedCore)
              (Iris.ORA.op (◯V (frozenPoolFragCore (V.stateMem s0) frozenDom))
                (Iris.ORA.op (◯V (fragRegsCore (V.stateRegs s0)))
                  (Iris.ORA.op (◯V f_pre) (◯V (groundPhysFragCore h_frame.phys)))))) := by ac_rfl
      rw [hrearr]; rfl
    · change Iris.ORA.op (authStopTraceOomCore (DivW := DivW) onStop dmFrame) stFrag0 =
        Iris.ORA.op
          (Iris.ORA.op (Iris.UORA.unit : StopTraceURCore State DivW)
            (Iris.ORA.op (authStopTraceOomCore onStop dmFrame) Iris.UORA.unit))
          (Iris.ORA.op
            (Iris.ORA.op Iris.UORA.unit (Iris.ORA.op Iris.UORA.unit Iris.UORA.unit))
            (Iris.ORA.op Iris.UORA.unit
              (Iris.ORA.op (fragOomStopCore onStop) (Iris.ORA.op (fragOomDmCore dmFrame) Iris.UORA.unit))))
      rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id,
          Iris.UORA.unit_left_id, Iris.UORA.unit_left_id,
          ucmra_unit_right_id, ucmra_unit_right_id]
    · change Iris.ORA.op g_pre (groundGhostUR h_frame hm_frame.2) =
        Iris.ORA.op
          (Iris.ORA.op (Iris.UORA.unit : GhostUR) (Iris.ORA.op Iris.UORA.unit Iris.UORA.unit))
          (Iris.ORA.op
            (Iris.ORA.op Iris.UORA.unit (Iris.ORA.op Iris.UORA.unit g_pre))
            (Iris.ORA.op Iris.UORA.unit
              (Iris.ORA.op Iris.UORA.unit (Iris.ORA.op Iris.UORA.unit (groundGhostUR h_frame hm_frame.2)))))
      rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id,
          Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id,
          Iris.UORA.unit_left_id, Iris.UORA.unit_left_id]
  have hown_self : ∀ w' : WorldURCore V DivW, ∀ hw' : ✓{0} w', (UPred.ownM w') 0 ⟨w', hw'⟩ :=
    fun _ _ => Iris.ORA.ordN_refl _
  refine ⟨x0, hv0, wS • (wST • wDm), (wPool • (wRegs • wPre)) • (wOom • (wStop • (wOomDm • wGh))),
    Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq hx0_eq.symm), ?_, ?_⟩
  · refine ⟨wS, wST • wDm, Iris.ORA.ordN_refl _, hown_self wS _, ?_⟩
    exact ⟨wST, wDm, Iris.ORA.ordN_refl _, hown_self wST _, hown_self wDm _⟩
  · refine ⟨wPool • (wRegs • wPre), wOom • (wStop • (wOomDm • wGh)), Iris.ORA.ordN_refl _, ?_, ?_⟩
    · refine ⟨wPool, wRegs • wPre, Iris.ORA.ordN_refl _, hown_self wPool _, ?_⟩
      exact ⟨wRegs, wPre, Iris.ORA.ordN_refl _, hown_self wRegs _, hP_pre⟩
    · refine ⟨wOom, wStop • (wOomDm • wGh), Iris.ORA.ordN_refl _, hown_self wOom _, ?_⟩
      refine ⟨wStop, wOomDm • wGh, Iris.ORA.ordN_refl _, hown_self wStop _, ?_⟩
      exact ⟨wOomDm, wGh, Iris.ORA.ordN_refl _, hown_self wOomDm _, hown_self wGh _⟩

end AtomSep
