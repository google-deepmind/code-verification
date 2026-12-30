/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.MtWorld
public import ProofLib.Arm64.Core.MtInvariants
public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.SpinLock
public import ProofLib.Arm64.Concurrent.Lib.RwLock
import ProofLib.Arm64.Concurrent.Lib.Ghost

/-!
# Verified AArch64 Atomic Reference Counter (`Arc`)

Implements and verifies a wait-free AArch64 atomic reference counter (`Arc`, modeling
Rust `std::sync::Arc` / RustBelt `Arc<T>` control-block synchronization) using
`STLR` and LSE `LDADDAL` over arbitrary (possibly non-timeless) fractional Iris
resources `R : Iris.Qp → MtIPropFor Extra`:

- **Memory layout**: a single 4-byte-aligned 32-bit counter word at `cntAddr`
  holding the live reference count `n` (`1 ≤ n ≤ 2^32 - 1`), dropping to `0` when
  the final owner releases its reference.
- **Ghost algebra (`ArcGhostUR`)**: a single discrete `Iris.View` camera combining
  counted fractional ownership (`RwFracFrag`, tracking the exact live reference
  count `n` and summing all live shares plus the invariant's collected share to `1`)
  with reusable clone permits (`arcPermit γ k`, bounded by `arcMaxClones = 2^32 - 2`)
  so 32-bit `LDADDAL` increments never overflow.
- **Wait-free operations**:
  - `arc_alloc` / `arc_new` (`MOVZ W1, #1; STLR W1, [X0]; RET`): initializes the
    counter to `1` and mints `isArc N γ cntAddr R`, `arcRef γ 1`, and
    `arcPermit γ arcMaxClones` in arbitrary `WpMode` (`.tot` or `.div`).
  - `arc_clone` (`MOVZ W1, #1; LDADDAL W1, W0, [X0]; RET`): consumes `arcPermit γ 1`,
    splits `arcRef γ q ∗ R q` into two halves `(arcRef γ q.half ∗ R q.half)`, and
    increments the counter in arbitrary `WpMode` without touching the invariant's
    collected `R` share.
  - `arc_drop_later` / `arc_drop_timeless` / `arc_drop_lc` / `arc_drop`
    (`MOVN W1, #0; LDADDAL W1, W0, [X0]; RET`): decrements the counter, refunds
    `arcPermit γ 1`, and when `W0 = 1` (last live owner) transitions the invariant to
    its permanent dead state and returns full exclusive ownership of
    `R 1 ∗ ptsTo32 cntAddr (.own 1) 0#32`.
-/

open Iris Iris.BI
open AtomSep AtomSep.MtIris
open Arm64 Arm64.Process

namespace ProofLib.Arm64.Concurrent.Lib

/-! ## Local AC Reordering for `MtIPropFor` -/

private theorem mtSep_assoc {Extra : Nat → Iris.GFunctor} (P Q R : MtIPropFor Extra) :
    iprop((P ∗ Q) ∗ R) = iprop(P ∗ Q ∗ R) :=
  Iris.BI.equiv_iff.2 (Iris.BI.sep_assoc (P := P) (Q := Q) (R := R))

private theorem mtSep_comm {Extra : Nat → Iris.GFunctor} (P Q : MtIPropFor Extra) :
    iprop(P ∗ Q) = iprop(Q ∗ P) :=
  Iris.BI.equiv_iff.2 (Iris.BI.sep_comm (P := P) (Q := Q))

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) :=
  ⟨mtSep_assoc⟩

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) :=
  ⟨mtSep_comm⟩

/-! ## Section 1: Counted-Fraction + Clone-Permit Ghost Camera (`ArcGhostUR`) -/

/-- Maximum representable 32-bit unsigned reference count (`2^32 - 1`). -/
@[expose] public def arcMaxRefCount : Nat := 2 ^ 32 - 1

/-- Maximum number of concurrent live clones beyond the initial reference (`2^32 - 2`),
    ensuring `count + permits ≤ 2^32 - 1` so 32-bit `LDADDAL` never overflows. -/
@[expose] public def arcMaxClones : Nat := 2 ^ 32 - 2

/-- Addition on optional positive fractions (`none` represents `0`, `some q` represents `q > 0`). -/
@[expose] public def optQpAdd : Option Iris.Qp → Option Iris.Qp → Option Iris.Qp
  | none, y => y
  | x, none => x
  | some a, some b => some (a + b)

/-- Strict upper bound `< 1` on an optional positive fraction (`none = 0 < 1`). -/
@[expose] public def optQpLtOne : Option Iris.Qp → Prop
  | none => True
  | some q => q.val < 1

private theorem optQpAdd_none_right (x : Option Iris.Qp) : optQpAdd x none = x := by
  cases x <;> rfl

private theorem qp_add_assoc (a b c : Iris.Qp) : (a + b) + c = a + (b + c) := by
  rw [Iris.Qp.ext_iff]; simp only [Iris.Qp.val_add]; exact Rat.add_assoc a.val b.val c.val

private theorem qp_add_comm (a b : Iris.Qp) : a + b = b + a := by
  rw [Iris.Qp.ext_iff]; simp only [Iris.Qp.val_add]; exact Rat.add_comm a.val b.val

private theorem optQpAdd_assoc (a b c : Option Iris.Qp) :
    optQpAdd (optQpAdd a b) c = optQpAdd a (optQpAdd b c) := by
  cases a <;> cases b <;> cases c <;> simp [optQpAdd, qp_add_assoc]

private theorem optQpLtOne_of_add_some {x : Option Iris.Qp} {q : Iris.Qp}
    (h : optQpAdd x (some q) = some 1 ∨ optQpLtOne (optQpAdd x (some q))) :
    optQpLtOne x := by
  cases x with
  | none => trivial
  | some a =>
    simp only [optQpAdd, optQpLtOne] at h ⊢
    have hpos : (0 : Rat) < q.val := q.property
    rcases h with heq | hlt
    · have hval : a.val + q.val = 1 := by
        have := congrArg (fun o => match o with | some z => z.val | none => 0) heq
        simpa [Iris.Qp.val_add, Iris.Qp.val_one] using this
      grind
    · rw [Iris.Qp.val_add] at hlt; grind

/-- Number of live reference tokens carried by an `RwFracFrag`. -/
@[expose] public def rwFracCount : RwFracFrag → Nat
  | .zero => 0
  | .pos k _ => k + 1

/-- Summed positive fraction carried by an `RwFracFrag` (`none` for `.zero`). -/
@[expose] public def rwFracSum : RwFracFrag → Option Iris.Qp
  | .zero => none
  | .pos _ q => some q

private theorem rwFracCount_op (a b : RwFracFrag) :
    rwFracCount (RwFracFrag.opVal a b) = rwFracCount a + rwFracCount b := by
  cases a <;> cases b <;> simp [RwFracFrag.opVal, rwFracCount] <;> omega

private theorem rwFracSum_op (a b : RwFracFrag) :
    rwFracSum (RwFracFrag.opVal a b) = optQpAdd (rwFracSum a) (rwFracSum b) := by
  cases a <;> cases b <;> simp [RwFracFrag.opVal, rwFracSum, optQpAdd]

private theorem rwFrac_opVal_assoc (a b c : RwFracFrag) :
    RwFracFrag.opVal a (RwFracFrag.opVal b c) = RwFracFrag.opVal (RwFracFrag.opVal a b) c := by
  cases a <;> cases b <;> cases c <;> simp [RwFracFrag.opVal, qp_add_assoc] <;> omega

private theorem rwFrac_opVal_comm (a b : RwFracFrag) :
    RwFracFrag.opVal a b = RwFracFrag.opVal b a := by
  cases a <;> cases b <;> simp [RwFracFrag.opVal, qp_add_comm] <;> omega

/-- Fragment element of `ArcGhostUR`: counted fractional reference tokens (`refs`)
    paired with additive reusable clone permits (`permits`). -/
@[ext] public structure ArcFrag : Type where
  refs : RwFracFrag
  permits : Nat

@[expose] public def ArcFrag.opVal (x y : ArcFrag) : ArcFrag :=
  ⟨RwFracFrag.opVal x.refs y.refs, x.permits + y.permits⟩

@[expose] public def ArcFrag.unitVal : ArcFrag :=
  ⟨.zero, 0⟩

@[expose] public def ArcFrag.coreVal (_ : ArcFrag) : ArcFrag :=
  ArcFrag.unitVal

@[expose] public def ArcFrag.ValidProp (_ : ArcFrag) : Prop :=
  True

public instance : Iris.COFE (SI := Nat) ArcFrag := Iris.COFE.ofDiscrete ArcFrag
public instance : Iris.OFE.Discrete (SI := Nat) ArcFrag := ⟨fun h => h⟩
public instance (x : ArcFrag) : Iris.OFE.DiscreteE (SI := Nat) x := ⟨fun h => h⟩

public instance : Iris.CMRA (SI := Nat) ArcFrag :=
  Iris.CMRA.ofDiscreteTotal ArcFrag.coreVal ArcFrag.opVal ArcFrag.ValidProp
    (fun x y z => by
      ext
      · exact rwFrac_opVal_assoc x.refs y.refs z.refs
      · exact (Nat.add_assoc x.permits y.permits z.permits).symm)
    (fun x y => by
      ext
      · exact rwFrac_opVal_comm x.refs y.refs
      · exact Nat.add_comm x.permits y.permits)
    (fun ⟨r, p⟩ => by
      ext
      · cases r <;> rfl
      · exact Nat.zero_add p)
    (fun _ => rfl)
    (fun _ _ _ => trivial)
    (fun _ _ => ⟨ArcFrag.unitVal, rfl⟩)

public instance : Iris.ORA.Discrete (SI := Nat) ArcFrag where
  discrete_valid h := h

public instance : Iris.UCMRA (SI := Nat) ArcFrag :=
  { toCMRA := inferInstance
    ord_refl := fun ⟨r, p⟩ => ⟨ArcFrag.unitVal, by
      ext
      · cases r <;> rfl
      · exact (Nat.add_zero p).symm⟩
    unit := ArcFrag.unitVal
    unit_valid := trivial
    unit_left_id := fun {x} => by
      rcases x with ⟨r, p⟩
      ext
      · cases r <;> rfl
      · exact Nat.zero_add p
    pcore_unit := rfl }

/-- Authoritative control-block state tracked by `ArcGhostUR`:
    live reference count `count` and remaining collected fraction `rem` held inside the invariant. -/
@[ext] public structure ArcAuthState : Type where
  count : Nat
  rem : Option Iris.Qp

/-- View relation for `ArcGhostUR`:
    1. `count + permits ≤ arcMaxRefCount` (32-bit overflow freedom);
    2. Either `count` equals the number of live reference tokens in `f` and `rem + sum(f) = 1`,
       or strictly more references exist outside `f` and `rem + sum(f) < 1`. -/
@[expose] public def ArcViewRel : Iris.ViewRel (AtomSep.DiscreteVal ArcAuthState) ArcFrag :=
  fun _ a f =>
    a.val.count + f.permits ≤ arcMaxRefCount ∧
    ((a.val.count = rwFracCount f.refs ∧ optQpAdd a.val.rem (rwFracSum f.refs) = some 1) ∨
     (rwFracCount f.refs < a.val.count ∧ optQpLtOne (optQpAdd a.val.rem (rwFracSum f.refs))))

public instance instIsViewRelArc : Iris.IsViewRel ArcViewRel :=
  Iris.IsViewRel.ofMonoInc
    (by
      intro n1 a1 b1 n2 a2 b2 hrel hdist hinc _
      have ha : a1 = a2 := hdist
      subst ha
      rcases hinc with ⟨c, hc⟩
      have hb : b1 = ArcFrag.opVal b2 c := hc
      subst hb
      rcases hrel with ⟨hperm, hfrac⟩
      refine ⟨?_, ?_⟩
      · simp only [ArcFrag.opVal] at hperm
        omega
      · simp only [ArcFrag.opVal, rwFracCount_op, rwFracSum_op] at hfrac
        cases hc_refs : c.refs with
        | zero =>
          simp only [hc_refs, rwFracCount, rwFracSum, Nat.add_zero, optQpAdd_none_right] at hfrac
          exact hfrac
        | pos k q_c =>
          simp only [hc_refs] at hfrac
          have hcnt : rwFracCount (RwFracFrag.pos k q_c) = k + 1 := rfl
          have hsum : rwFracSum (RwFracFrag.pos k q_c) = some q_c := rfl
          rw [hcnt, hsum] at hfrac
          right
          refine ⟨?_, ?_⟩
          · rcases hfrac with ⟨heq, _⟩ | ⟨hlt, _⟩ <;> omega
          · rw [← optQpAdd_assoc] at hfrac
            apply optQpLtOne_of_add_some (q := q_c)
            rcases hfrac with ⟨_, heq⟩ | ⟨_, hlt⟩
            · exact Or.inl heq
            · exact Or.inr hlt)
    (fun _ _ _ _ => trivial)
    (fun _ => ⟨⟨⟨0, some 1⟩⟩, by
      refine ⟨by simp [arcMaxRefCount, Iris.HasUnit.unit, ArcFrag.unitVal], Or.inl ⟨rfl, rfl⟩⟩⟩)

public instance instIsViewRelDiscreteArc : Iris.IsViewRelDiscrete ArcViewRel where
  discrete _ _ _ h := h

/-- Combined Iris ghost camera for `Arc`: counted fractional shares + bounded clone permits. -/
public abbrev ArcGhostUR : Type := Iris.View ArcViewRel

/-- Handle identifying the ghost state of an `Arc` instance. -/
public structure ArcHandle : Type where
  ghost : Iris.GName

section GhostOps

variable {Extra : Nat → Iris.GFunctor} [InConstG Extra ArcGhostUR]

private def arcAuth (γ : ArcHandle) (n : Nat) (rem : Option Iris.Qp) : MtIPropFor Extra :=
  ownInG (Extra := Extra) γ.ghost
    (●V{DFrac.own 1} (⟨⟨n, rem⟩⟩ : DiscreteVal ArcAuthState) : ArcGhostUR)

/-- Exclusive live reference token granting fractional share `q` of the shared payload `R`. -/
public def arcRef (γ : ArcHandle) (q : Iris.Qp) : MtIPropFor Extra :=
  ownInG (Extra := Extra) γ.ghost (◯V (⟨.pos 0 q, 0⟩ : ArcFrag) : ArcGhostUR)

/-- Reusable clone permit bundle authorizing up to `k` concurrent `arc_clone` increments
    without overflowing the 32-bit reference counter. -/
public def arcPermit (γ : ArcHandle) (k : Nat) : MtIPropFor Extra :=
  ownInG (Extra := Extra) γ.ghost (◯V (⟨.zero, k⟩ : ArcFrag) : ArcGhostUR)

private instance instTimelessArcAuth (γ : ArcHandle) (n : Nat) (rem : Option Iris.Qp) :
    Timeless (arcAuth (Extra := Extra) γ n rem) := by
  unfold arcAuth; infer_instance

public instance instTimelessArcRef (γ : ArcHandle) (q : Iris.Qp) :
    Timeless (arcRef (Extra := Extra) γ q) := by
  unfold arcRef; infer_instance

public instance instTimelessArcPermit (γ : ArcHandle) (k : Nat) :
    Timeless (arcPermit (Extra := Extra) γ k) := by
  unfold arcPermit; infer_instance

public theorem arcPermit_zero (γ : ArcHandle) :
    arcPermit (Extra := Extra) γ 0 ⊣⊢ iprop(emp) := by
  unfold arcPermit
  have hunit : (◯V (⟨.zero, 0⟩ : ArcFrag) : ArcGhostUR) = Iris.HasUnit.unit := rfl
  rw [hunit, ownInG_unit (Extra := Extra) (A := ArcGhostUR) γ.ghost]
  exact .rfl

public theorem arcPermit_op (γ : ArcHandle) (a b : Nat) :
    arcPermit (Extra := Extra) γ (a + b) ⊣⊢
      iprop(arcPermit (Extra := Extra) γ a ∗ arcPermit (Extra := Extra) γ b) := by
  unfold arcPermit
  have hop :
      (◯V (⟨.zero, a + b⟩ : ArcFrag) : ArcGhostUR) =
      (◯V (⟨.zero, a⟩ : ArcFrag) : ArcGhostUR) • (◯V (⟨.zero, b⟩ : ArcFrag) : ArcGhostUR) := rfl
  rw [hop]
  exact ⟨ownInG_split γ.ghost _ _, ownInG_combine γ.ghost _ _⟩

public theorem arcPermit_split (γ : ArcHandle) (a b : Nat) :
    arcPermit (Extra := Extra) γ (a + b) ⊢
      iprop(arcPermit (Extra := Extra) γ a ∗ arcPermit (Extra := Extra) γ b) :=
  (arcPermit_op γ a b).1

public theorem arcPermit_combine (γ : ArcHandle) (a b : Nat) :
    iprop(arcPermit (Extra := Extra) γ a ∗ arcPermit (Extra := Extra) γ b) ⊢
      arcPermit (Extra := Extra) γ (a + b) :=
  (arcPermit_op γ a b).2

private theorem arcGhost_alloc :
    (iprop(emp) : MtIPropFor Extra) ⊢
      |==> iprop(∃ γ : ArcHandle,
        arcAuth (Extra := Extra) γ 1 none ∗
        arcRef (Extra := Extra) γ 1 ∗
        arcPermit (Extra := Extra) γ arcMaxClones) := by
  let initA : DiscreteVal ArcAuthState := ⟨⟨1, none⟩⟩
  let initF : ArcFrag := ⟨.pos 0 1, arcMaxClones⟩
  have hperm : 1 + arcMaxClones ≤ arcMaxRefCount := by
    unfold arcMaxClones arcMaxRefCount; omega
  have hval : ✓ (((●V{DFrac.own 1} initA : ArcGhostUR) • ◯V initF) : ArcGhostUR) := by
    rw [Iris.View.auth_one_op_frag_valid_iff]
    intro _
    exact ⟨hperm, Or.inl ⟨rfl, rfl⟩⟩
  refine (ownInG_alloc (Extra := Extra) (A := ArcGhostUR) hval).trans ?_
  refine BIUpdate.mono (Iris.BI.exists_elim fun g => ?_)
  have hfrag : initF = (⟨.pos 0 1, 0⟩ : ArcFrag) • (⟨.zero, arcMaxClones⟩ : ArcFrag) := by
    ext
    · rfl
    · exact (Nat.zero_add arcMaxClones).symm
  have hfrag_view :
      (◯V initF : ArcGhostUR) =
      (◯V (⟨.pos 0 1, 0⟩ : ArcFrag) : ArcGhostUR) •
        (◯V (⟨.zero, arcMaxClones⟩ : ArcFrag) : ArcGhostUR) := by
    rw [hfrag]; rfl
  refine (ownInG_split g (●V{DFrac.own 1} initA : ArcGhostUR) (◯V initF : ArcGhostUR)).trans ?_
  rw [hfrag_view]
  refine (Iris.BI.sep_mono .rfl (ownInG_split g _ _)).trans ?_
  dsimp only [initA]
  exact Iris.BI.exists_intro (PROP := MtIPropFor Extra)
    (Ψ := fun γ : ArcHandle =>
      iprop(arcAuth (Extra := Extra) γ 1 none ∗
        arcRef (Extra := Extra) γ 1 ∗
        arcPermit (Extra := Extra) γ arcMaxClones)) ⟨g⟩

private theorem arcAuth_zero_rem_eq_one (γ : ArcHandle) (rem : Option Iris.Qp) :
    arcAuth (Extra := Extra) γ 0 rem ⊢ ⌜rem = some 1⌝ := by
  unfold arcAuth
  refine (ownInG_valid (Extra := Extra) γ.ghost _).trans ?_
  refine Iris.BI.pure_elim' fun hv => ?_
  rw [Iris.View.auth_one_valid_iff] at hv
  have h0 := hv 0
  rcases h0 with ⟨_, hfrac⟩
  simp only [Iris.HasUnit.unit, ArcFrag.unitVal, rwFracCount, rwFracSum, optQpAdd_none_right] at hfrac
  rcases hfrac with ⟨_, heq⟩ | ⟨hlt, _⟩
  · exact Iris.BI.pure_intro heq
  · omega

private theorem arcAuth_ref_pos (γ : ArcHandle) (n : Nat) (rem : Option Iris.Qp) (q : Iris.Qp) :
    iprop(arcAuth (Extra := Extra) γ n rem ∗ arcRef (Extra := Extra) γ q) ⊢
      ⌜1 ≤ n ∧ n ≤ arcMaxRefCount⌝ := by
  unfold arcAuth arcRef
  refine (ownInG_valid_2 (Extra := Extra) γ.ghost _ _).trans ?_
  refine Iris.BI.pure_elim' fun hv => ?_
  rw [Iris.View.auth_one_op_frag_valid_iff] at hv
  rcases hv 0 with ⟨hperm, hfrac⟩
  simp only [rwFracCount] at hfrac
  refine Iris.BI.pure_intro ⟨?_, by omega⟩
  rcases hfrac with ⟨heq, _⟩ | ⟨hlt, _⟩ <;> omega

private theorem arcAuth_ref_permit_lt (γ : ArcHandle) (n : Nat) (rem : Option Iris.Qp)
    (q : Iris.Qp) :
    iprop(arcAuth (Extra := Extra) γ n rem ∗ arcRef (Extra := Extra) γ q ∗
      arcPermit (Extra := Extra) γ 1) ⊢
      ⌜1 ≤ n ∧ n + 1 ≤ arcMaxRefCount⌝ := by
  unfold arcAuth arcRef arcPermit
  have hcomb :
      iprop(ownInG (Extra := Extra) γ.ghost
          (●V{DFrac.own 1} (⟨⟨n, rem⟩⟩ : DiscreteVal ArcAuthState) : ArcGhostUR) ∗
        ownInG (Extra := Extra) γ.ghost (◯V (⟨.pos 0 q, 0⟩ : ArcFrag) : ArcGhostUR) ∗
        ownInG (Extra := Extra) γ.ghost (◯V (⟨.zero, 1⟩ : ArcFrag) : ArcGhostUR)) ⊢
      iprop(ownInG (Extra := Extra) γ.ghost
          (●V{DFrac.own 1} (⟨⟨n, rem⟩⟩ : DiscreteVal ArcAuthState) : ArcGhostUR) ∗
        ownInG (Extra := Extra) γ.ghost (◯V (⟨.pos 0 q, 1⟩ : ArcFrag) : ArcGhostUR)) := by
    refine Iris.BI.sep_mono .rfl ?_
    have hop :
        (◯V (⟨.pos 0 q, 0⟩ : ArcFrag) : ArcGhostUR) • (◯V (⟨.zero, 1⟩ : ArcFrag) : ArcGhostUR) =
        (◯V (⟨.pos 0 q, 1⟩ : ArcFrag) : ArcGhostUR) := rfl
    rw [← hop]
    exact ownInG_combine γ.ghost _ _
  refine hcomb.trans ((ownInG_valid_2 (Extra := Extra) γ.ghost _ _).trans ?_)
  refine Iris.BI.pure_elim' fun hv => ?_
  rw [Iris.View.auth_one_op_frag_valid_iff] at hv
  rcases hv 0 with ⟨hperm, hfrac⟩
  simp only [rwFracCount] at hfrac
  refine Iris.BI.pure_intro ⟨?_, hperm⟩
  rcases hfrac with ⟨heq, _⟩ | ⟨hlt, _⟩ <;> omega

private theorem arcAuth_clone (γ : ArcHandle) (n : Nat) (rem : Option Iris.Qp) (q : Iris.Qp) :
    iprop(arcAuth (Extra := Extra) γ n rem ∗ arcRef (Extra := Extra) γ q ∗
      arcPermit (Extra := Extra) γ 1) ⊢
      |==> iprop(arcAuth (Extra := Extra) γ (n + 1) rem ∗
        arcRef (Extra := Extra) γ q.half ∗ arcRef (Extra := Extra) γ q.half) := by
  unfold arcAuth arcRef arcPermit
  let fOld : ArcFrag := ⟨.pos 0 q, 1⟩
  let fNew : ArcFrag := ⟨.pos 1 q, 0⟩
  have hupd :
      ((●V{DFrac.own 1} (⟨⟨n, rem⟩⟩ : DiscreteVal ArcAuthState) : ArcGhostUR) • ◯V fOld) ~~>
      ((●V{DFrac.own 1} (⟨⟨n + 1, rem⟩⟩ : DiscreteVal ArcAuthState) : ArcGhostUR) • ◯V fNew) := by
    refine Iris.View.auth_one_op_frag_update fun _ bf hrel => ?_
    rcases hrel with ⟨hperm, hfrac⟩
    have hp1 : (fOld • bf).permits = 1 + bf.permits := rfl
    have hp2 : (fNew • bf).permits = bf.permits := Nat.zero_add bf.permits
    have hc1 : rwFracCount (fOld • bf).refs = 1 + rwFracCount bf.refs := by
      change rwFracCount (RwFracFrag.opVal (.pos 0 q) bf.refs) = _
      rw [rwFracCount_op]; rfl
    have hc2 : rwFracCount (fNew • bf).refs = 2 + rwFracCount bf.refs := by
      change rwFracCount (RwFracFrag.opVal (.pos 1 q) bf.refs) = _
      rw [rwFracCount_op]; rfl
    have hs1 : rwFracSum (fOld • bf).refs = optQpAdd (some q) (rwFracSum bf.refs) := by
      change rwFracSum (RwFracFrag.opVal (.pos 0 q) bf.refs) = _
      rw [rwFracSum_op]; rfl
    have hs2 : rwFracSum (fNew • bf).refs = optQpAdd (some q) (rwFracSum bf.refs) := by
      change rwFracSum (RwFracFrag.opVal (.pos 1 q) bf.refs) = _
      rw [rwFracSum_op]; rfl
    change (n + 1) + (fNew • bf).permits ≤ arcMaxRefCount ∧ _
    change n + (fOld • bf).permits ≤ arcMaxRefCount at hperm
    rw [hp1] at hperm; rw [hp2]
    refine ⟨by omega, ?_⟩
    change (n + 1 = rwFracCount (fNew • bf).refs ∧ optQpAdd rem (rwFracSum (fNew • bf).refs) = some 1) ∨
      (rwFracCount (fNew • bf).refs < n + 1 ∧ optQpLtOne (optQpAdd rem (rwFracSum (fNew • bf).refs)))
    change (n = rwFracCount (fOld • bf).refs ∧ optQpAdd rem (rwFracSum (fOld • bf).refs) = some 1) ∨
      (rwFracCount (fOld • bf).refs < n ∧ optQpLtOne (optQpAdd rem (rwFracSum (fOld • bf).refs))) at hfrac
    rw [hc1, hs1] at hfrac
    rw [hc2, hs2]
    rcases hfrac with ⟨heq, hsum⟩ | ⟨hlt, hltq⟩
    · exact Or.inl ⟨by omega, hsum⟩
    · exact Or.inr ⟨by omega, hltq⟩
  have hcombIn :
      iprop(ownInG (Extra := Extra) γ.ghost
          (●V{DFrac.own 1} (⟨⟨n, rem⟩⟩ : DiscreteVal ArcAuthState) : ArcGhostUR) ∗
        ownInG (Extra := Extra) γ.ghost (◯V (⟨.pos 0 q, 0⟩ : ArcFrag) : ArcGhostUR) ∗
        ownInG (Extra := Extra) γ.ghost (◯V (⟨.zero, 1⟩ : ArcFrag) : ArcGhostUR)) ⊢
      iprop(ownInG (Extra := Extra) γ.ghost
          (●V{DFrac.own 1} (⟨⟨n, rem⟩⟩ : DiscreteVal ArcAuthState) : ArcGhostUR) ∗
        ownInG (Extra := Extra) γ.ghost (◯V fOld : ArcGhostUR)) := by
    refine Iris.BI.sep_mono .rfl ?_
    exact ownInG_combine γ.ghost _ _
  have hsplitOut :
      ownInG (Extra := Extra) γ.ghost (◯V fNew : ArcGhostUR) ⊢
      iprop(ownInG (Extra := Extra) γ.ghost (◯V (⟨.pos 0 q.half, 0⟩ : ArcFrag) : ArcGhostUR) ∗
        ownInG (Extra := Extra) γ.ghost (◯V (⟨.pos 0 q.half, 0⟩ : ArcFrag) : ArcGhostUR)) := by
    have hop :
        (◯V fNew : ArcGhostUR) =
        (◯V (⟨.pos 0 q.half, 0⟩ : ArcFrag) : ArcGhostUR) •
        (◯V (⟨.pos 0 q.half, 0⟩ : ArcFrag) : ArcGhostUR) := by
      have hf : fNew = (⟨.pos 0 q.half, 0⟩ : ArcFrag) • (⟨.pos 0 q.half, 0⟩ : ArcFrag) := by
        ext
        · change RwFracFrag.pos 1 q = RwFracFrag.pos (0 + 0 + 1) (q.half + q.half)
          rw [Iris.Qp.half_add_half]
        · rfl
      rw [hf]; rfl
    rw [hop]
    exact ownInG_split γ.ghost _ _
  refine hcombIn.trans ((ownInG_update_2_split γ.ghost hupd).trans ?_)
  exact BIUpdate.mono (Iris.BI.sep_mono .rfl hsplitOut)

private theorem arcAuth_drop (γ : ArcHandle) (n : Nat) (rem : Option Iris.Qp) (q : Iris.Qp) :
    iprop(arcAuth (Extra := Extra) γ n rem ∗ arcRef (Extra := Extra) γ q) ⊢
      |==> iprop(arcAuth (Extra := Extra) γ (n - 1) (optQpAdd rem (some q)) ∗
        arcPermit (Extra := Extra) γ 1) := by
  unfold arcAuth arcRef arcPermit
  have hupd :
      ((●V{DFrac.own 1} (⟨⟨n, rem⟩⟩ : DiscreteVal ArcAuthState) : ArcGhostUR) •
        ◯V (⟨.pos 0 q, 0⟩ : ArcFrag)) ~~>
      ((●V{DFrac.own 1} (⟨⟨n - 1, optQpAdd rem (some q)⟩⟩ : DiscreteVal ArcAuthState) : ArcGhostUR) •
        ◯V (⟨.zero, 1⟩ : ArcFrag)) := by
    refine Iris.View.auth_one_op_frag_update fun _ bf hrel => ?_
    rcases hrel with ⟨hperm, hfrac⟩
    have hp1 : ((⟨.pos 0 q, 0⟩ : ArcFrag) • bf).permits = bf.permits := Nat.zero_add bf.permits
    have hp2 : ((⟨.zero, 1⟩ : ArcFrag) • bf).permits = 1 + bf.permits := rfl
    have hc1 : rwFracCount ((⟨.pos 0 q, 0⟩ : ArcFrag) • bf).refs = 1 + rwFracCount bf.refs := by
      change rwFracCount (RwFracFrag.opVal (.pos 0 q) bf.refs) = _
      rw [rwFracCount_op]; rfl
    have hc2 : rwFracCount ((⟨.zero, 1⟩ : ArcFrag) • bf).refs = rwFracCount bf.refs := by
      change rwFracCount (RwFracFrag.opVal .zero bf.refs) = _
      rw [rwFracCount_op]; simp [rwFracCount]
    have hs1 : rwFracSum ((⟨.pos 0 q, 0⟩ : ArcFrag) • bf).refs = optQpAdd (some q) (rwFracSum bf.refs) := by
      change rwFracSum (RwFracFrag.opVal (.pos 0 q) bf.refs) = _
      rw [rwFracSum_op]; rfl
    have hs2 : rwFracSum ((⟨.zero, 1⟩ : ArcFrag) • bf).refs = rwFracSum bf.refs := by
      change rwFracSum (RwFracFrag.opVal .zero bf.refs) = _
      rw [rwFracSum_op]; rfl
    change n + ((⟨.pos 0 q, 0⟩ : ArcFrag) • bf).permits ≤ arcMaxRefCount at hperm
    change (n = rwFracCount ((⟨.pos 0 q, 0⟩ : ArcFrag) • bf).refs ∧
        optQpAdd rem (rwFracSum ((⟨.pos 0 q, 0⟩ : ArcFrag) • bf).refs) = some 1) ∨
      (rwFracCount ((⟨.pos 0 q, 0⟩ : ArcFrag) • bf).refs < n ∧
        optQpLtOne (optQpAdd rem (rwFracSum ((⟨.pos 0 q, 0⟩ : ArcFrag) • bf).refs))) at hfrac
    rw [hp1] at hperm
    rw [hc1, hs1] at hfrac
    have hge1 : 1 ≤ n := by
      rcases hfrac with ⟨heq, _⟩ | ⟨hlt, _⟩ <;> omega
    change (n - 1) + ((⟨.zero, 1⟩ : ArcFrag) • bf).permits ≤ arcMaxRefCount ∧
      ((n - 1 = rwFracCount ((⟨.zero, 1⟩ : ArcFrag) • bf).refs ∧
          optQpAdd (optQpAdd rem (some q)) (rwFracSum ((⟨.zero, 1⟩ : ArcFrag) • bf).refs) = some 1) ∨
       (rwFracCount ((⟨.zero, 1⟩ : ArcFrag) • bf).refs < n - 1 ∧
          optQpLtOne (optQpAdd (optQpAdd rem (some q)) (rwFracSum ((⟨.zero, 1⟩ : ArcFrag) • bf).refs))))
    rw [hp2, hc2, hs2, optQpAdd_assoc]
    refine ⟨by omega, ?_⟩
    rcases hfrac with ⟨heq, hsum⟩ | ⟨hlt, hltq⟩
    · exact Or.inl ⟨by omega, hsum⟩
    · exact Or.inr ⟨by omega, hltq⟩
  exact ownInG_update_2_split γ.ghost hupd

end GhostOps

/-! ## Section 2: AArch64 Machine Code & Pure-Step Helpers -/

/-- AArch64 machine code for `arc_new(cntAddr : x0)`:
    ```asm
    movz w1, #1        // 0x52800021
    stlr w1, [x0]      // 0x889ffc01
    ret                // 0xd65f03c0
    ```
    Clobbers only `W1`, preserving `X0` and all callee-saved registers. -/
@[expose] public def arcNewWords : List (BitVec 32) :=
  [0x52800021#32, 0x889ffc01#32, 0xd65f03c0#32]

/-- AArch64 machine code for `arc_clone(cntAddr : x0) -> old_count : w0`:
    ```asm
    movz    w1, #1          // 0x52800021
    ldaddal w1, w0, [x0]    // 0xb8e10000
    ret                     // 0xd65f03c0
    ```
    Atomically increments `[x0]` by `1` and returns the previous count in `W0`.
    Preserves all callee-saved registers. -/
@[expose] public def arcCloneWords : List (BitVec 32) :=
  [0x52800021#32, 0xb8e10000#32, 0xd65f03c0#32]

/-- AArch64 machine code for `arc_drop(cntAddr : x0) -> old_count : w0`:
    ```asm
    movn    w1, #0          // 0x12800001  (w1 := -1 = 0xffffffff)
    ldaddal w1, w0, [x0]    // 0xb8e10000
    ret                     // 0xd65f03c0
    ```
    Atomically decrements `[x0]` by `1` and returns the previous count in `W0`
    (`W0 = 1` iff the caller dropped the final live reference).
    Preserves all callee-saved registers. -/
@[expose] public def arcDropWords : List (BitVec 32) :=
  [0x12800001#32, 0xb8e10000#32, 0xd65f03c0#32]

private theorem evalPureWord_movz_w1_1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52800021#32 rb =
      some (pc + 4#64, rb.writeReg .W32 (.gpr 1#5) 1#64) := by
  have hdec : Arm64.decode 0x52800021#32 = some (.moveWide .W32 .MOVZ (.gpr 1#5) 1#16 0) := by
    decide
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?]
  rfl

private theorem evalPureWord_movn_w1_0 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x12800001#32 rb =
      some (pc + 4#64, rb.writeReg .W32 (.gpr 1#5) 0xffffffff#64) := by
  have hdec : Arm64.decode 0x12800001#32 = some (.moveWide .W32 .MOVN (.gpr 1#5) 0#16 0) := by
    decide
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalMoveWidePure]
  congr 2

private theorem evalPureWord_ret (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd65f03c0#32 rb = some (rb.x30, rb) := by
  have hdec : Arm64.decode 0xd65f03c0#32 = some (.ret (.gpr 30#5)) := by decide
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?]
  rfl

private theorem preservesCalleeRegs_writeReg_w1 (rb : MachineRegs) (v : BitVec 64) :
    PreservesCalleeRegs rb (rb.writeReg .W32 (.gpr 1#5) v) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem preservesCalleeRegs_writeReg_w0 (rb : MachineRegs) (v : BitVec 64) :
    PreservesCalleeRegs rb (rb.writeReg .W32 (.gpr 0#5) v) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem readReg64_writeReg_w1_x0 (rb : MachineRegs) (v : BitVec 64) :
    (rb.writeReg .W32 (.gpr 1#5) v).readReg64 (.gpr 0#5) = rb.x0 := rfl

private theorem x0_writeReg_w1 (rb : MachineRegs) (v : BitVec 64) :
    (rb.writeReg .W32 (.gpr 1#5) v).x0 = rb.x0 := rfl

private theorem readReg64_writeReg_w1_x1 (rb : MachineRegs) (v : BitVec 64) :
    (rb.writeReg .W32 (.gpr 1#5) v).readReg64 (.gpr 1#5) = (v.truncate 32).zeroExtend 64 := rfl

private theorem x0_writeReg_w0 (rb : MachineRegs) (v : BitVec 32) :
    (rb.writeReg .W32 (.gpr 0#5) (v.zeroExtend 64)).x0 = v.zeroExtend 64 := by
  simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem bv32_add_one {n : Nat} :
    BitVec.ofNat 32 n + 1#32 = BitVec.ofNat 32 (n + 1) := by
  bv_omega

private theorem bv32_add_neg_one {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ arcMaxRefCount) :
    BitVec.ofNat 32 n + 0xffffffff#32 = BitVec.ofNat 32 (n - 1) := by
  unfold arcMaxRefCount at h2
  bv_omega

private theorem bv32_ne_one_of_ge_two {n : Nat} (h1 : 2 ≤ n) (h2 : n ≤ arcMaxRefCount) :
    BitVec.ofNat 32 n ≠ 1#32 := by
  unfold arcMaxRefCount at h2
  bv_omega

private theorem zeroExtend32_64_truncate (v : BitVec 32) :
    (v.zeroExtend 64).truncate 32 = v := by
  bv_omega

private theorem zeroExtend32_64_toNat (n : Nat) (h : n ≤ arcMaxRefCount) :
    ((BitVec.ofNat 32 n).zeroExtend 64).toNat = n := by
  unfold arcMaxRefCount at h
  bv_omega

private theorem codeWords3_split {Extra : Nat → Iris.GFunctor}
    (pc : BitVec 64) (w0 w1 w2 : BitVec 32) :
    codeWords (Extra := Extra) pc [w0, w1, w2] ⊢
      iprop(codeWord pc w0 ∗ codeWord (pc + 4#64) w1 ∗ codeWord (pc + 8#64) w2) := by
  simp only [codeWords_cons, codeWords_nil]
  have h8 : pc + 4#64 + 4#64 = pc + 8#64 := by bv_omega
  rw [h8]
  exact Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.1)

/-! ## Section 3: BI Combinators, Invariant, and Public Predicates -/

section ArcLogic

variable {Extra : Nat → Iris.GFunctor}

private theorem entails_ac {P Q : MtIPropFor Extra} (h : P = Q) : P ⊢ Q := h ▸ .rfl

private theorem entails_of_pure_extract {P Q : MtIPropFor Extra} {φ : Prop}
    (hp : P ⊢ ⌜φ⌝) (hcont : φ → P ⊢ Q) : P ⊢ Q :=
  (Iris.BI.and_intro hp .rfl).trans (Iris.BI.pure_elim_left hcont)

private theorem pure_sep_elim {φ : Prop} {P Q : MtIPropFor Extra}
    (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  (Iris.BI.and_intro Iris.BI.sep_elim_left Iris.BI.sep_elim_right).trans
    (Iris.BI.pure_elim_left h)

private theorem entails_pure_sep {φ : Prop} {P Q : MtIPropFor Extra}
    (hφ : φ) (h : P ⊢ Q) : P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  (Iris.BI.emp_sep.2).trans (Iris.BI.sep_mono (Iris.BI.pure_intro hφ) h)

private theorem wand_app4 {P1 P2 P3 P4 Q : MtIPropFor Extra} :
    iprop((P1 -∗ P2 -∗ P3 -∗ P4 -∗ Q) ∗ P1 ∗ P2 ∗ P3 ∗ P4) ⊢ Q := by
  refine (Iris.BI.sep_assoc.2).trans ((Iris.BI.sep_mono Iris.BI.wand_elim_left .rfl).trans ?_)
  refine (Iris.BI.sep_assoc.2).trans ((Iris.BI.sep_mono Iris.BI.wand_elim_left .rfl).trans ?_)
  refine (Iris.BI.sep_assoc.2).trans ((Iris.BI.sep_mono Iris.BI.wand_elim_left .rfl).trans ?_)
  exact Iris.BI.wand_elim_left

private theorem wand_app5 {P1 P2 P3 P4 P5 Q : MtIPropFor Extra} :
    iprop((P1 -∗ P2 -∗ P3 -∗ P4 -∗ P5 -∗ Q) ∗ P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5) ⊢ Q :=
  (Iris.BI.sep_assoc.2).trans ((Iris.BI.sep_mono Iris.BI.wand_elim_left .rfl).trans wand_app4)

private theorem wand_app6 {P1 P2 P3 P4 P5 P6 Q : MtIPropFor Extra} :
    iprop((P1 -∗ P2 -∗ P3 -∗ P4 -∗ P5 -∗ P6 -∗ Q) ∗ P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5 ∗ P6) ⊢ Q :=
  (Iris.BI.sep_assoc.2).trans ((Iris.BI.sep_mono Iris.BI.wand_elim_left .rfl).trans wand_app5)

private theorem wand_app_pure {φ : Prop} {Q : MtIPropFor Extra} (hφ : φ) :
    iprop((⌜φ⌝ -∗ Q)) ⊢ Q :=
  (Iris.BI.sep_emp.2).trans
    ((Iris.BI.sep_mono .rfl (Iris.BI.pure_intro hφ)).trans Iris.BI.wand_elim_left)

private theorem wand_intro_r {P Q R : MtIPropFor Extra} (h : iprop(P ∗ Q) ⊢ R) :
    P ⊢ iprop(Q -∗ R) :=
  Iris.BI.wand_intro_left (Iris.BI.sep_symm.trans h)

private theorem step_dup_trace {P Q : MtIPropFor Extra}
    (h1 : P = iprop(erasedTrace ∗ Q)) :
    P ⊢ iprop(erasedTrace ∗ erasedTrace ∗ Q) := by
  rw [h1]
  have hdup : (erasedTrace : MtIPropFor Extra) ⊢ iprop(erasedTrace ∗ erasedTrace) :=
    Iris.BI.persistent_sep_dup.1
  exact (Iris.BI.sep_mono hdup .rfl).trans Iris.BI.sep_assoc.1

private theorem sep_exists_elim_l {α : Sort _} {Φ : α → MtIPropFor Extra} {P Q : MtIPropFor Extra}
    (h : ∀ a, iprop(Φ a ∗ P) ⊢ Q) :
    iprop((∃ a, Φ a) ∗ P) ⊢ Q :=
  (Iris.BI.sep_exists_right (PROP := MtIPropFor Extra)).1.trans (Iris.BI.exists_elim h)

private theorem sep_or_elim_l {P1 P2 R Q : MtIPropFor Extra}
    (h1 : iprop(P1 ∗ R) ⊢ Q) (h2 : iprop(P2 ∗ R) ⊢ Q) :
    iprop((P1 ∨ P2) ∗ R) ⊢ Q :=
  (Iris.BI.sep_or_right (PROP := MtIPropFor Extra)).1.trans (Iris.BI.or_elim h1 h2)

private def optRes (R : Iris.Qp → MtIPropFor Extra) : Option Iris.Qp → MtIPropFor Extra
  | none => iprop(emp)
  | some q => R q

private theorem later_optRes_combine {R : Iris.Qp → MtIPropFor Extra}
    (hcomb : ∀ q1 q2, iprop(R q1 ∗ R q2) ⊢ R (q1 + q2))
    (rem : Option Iris.Qp) (q : Iris.Qp) :
    iprop(▷ optRes R rem ∗ R q) ⊢ iprop(▷ optRes R (optQpAdd rem (some q))) := by
  cases rem with
  | none =>
    simp only [optRes, optQpAdd]
    exact Iris.BI.sep_elim_right.trans Iris.BI.later_intro
  | some q_rem =>
    simp only [optRes, optQpAdd]
    refine (Iris.BI.sep_mono .rfl Iris.BI.later_intro).trans ?_
    exact Iris.BI.later_sep.2.trans (Iris.BI.later_mono (hcomb q_rem q))

variable [InConstG Extra ArcGhostUR]

/-- Core Iris invariant for an `Arc` control block at 4-byte-aligned `cntAddr`:
    - **Live**: `1 ≤ n ≤ 2^32 - 1`, `[cntAddr] = n`, `arcAuth γ n rem`, and the
      collected payload share `optRes R rem` returned by previously dropped clones.
    - **Dead**: `arcAuth γ 0 (some 1)` (permanent terminal state after the final
      owner has reclaimed `R 1 ∗ ptsTo32 cntAddr (.own 1) 0#32`). -/
public def arcInv (γ : ArcHandle) (cntAddr : BitVec 64)
    (R : Iris.Qp → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(⌜cntAddr.toNat % 4 = 0⌝ ∗
    ((∃ (n : Nat) (rem : Option Iris.Qp),
        ⌜1 ≤ n ∧ n ≤ arcMaxRefCount⌝ ∗
        ptsTo32 cntAddr (.own 1) (BitVec.ofNat 32 n) ∗
        arcAuth γ n rem ∗
        optRes R rem) ∨
      arcAuth γ 0 (some 1)))

/-- Persistent Iris invariant handle asserting that `cntAddr` is a valid `Arc`
    in namespace `N` managing fractional resource `R` (bundling `mtCpuLse` for `LDADDAL`). -/
public def isArc (N : AtomSep.MtIris.Namespace) (γ : ArcHandle) (cntAddr : BitVec 64)
    (R : Iris.Qp → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(mtCpuLse ∗ inv N.mask (arcInv γ cntAddr R))

public instance instPersistentIsArc (N : AtomSep.MtIris.Namespace) (γ : ArcHandle) (cntAddr : BitVec 64)
    (R : Iris.Qp → MtIPropFor Extra) :
    Persistent (isArc (Extra := Extra) N γ cntAddr R) := by
  unfold isArc; infer_instance

private theorem unpack_later_arcInv (γ : ArcHandle) (cntAddr : BitVec 64)
    (R : Iris.Qp → MtIPropFor Extra) :
    iprop(▷ arcInv (Extra := Extra) γ cntAddr R) ⊢
    iprop(▷ ⌜cntAddr.toNat % 4 = 0⌝ ∗
      ((∃ (n : Nat) (rem : Option Iris.Qp),
          ▷ (⌜1 ≤ n ∧ n ≤ arcMaxRefCount⌝ ∗
             ptsTo32 cntAddr (.own 1) (BitVec.ofNat 32 n) ∗
             arcAuth γ n rem) ∗
          ▷ optRes R rem) ∨
        ▷ arcAuth γ 0 (some 1))) := by
  unfold arcInv
  refine Iris.BI.later_sep.1.trans (Iris.BI.sep_mono .rfl ?_)
  refine Iris.BI.later_or.1.trans (Iris.BI.or_elim ?_ Iris.BI.or_intro_r)
  refine Iris.BI.or_intro_left_trans ?_
  refine Iris.BI.later_exists.2.trans (Iris.BI.exists_elim fun n => ?_)
  refine Iris.BI.exists_intro_trans (PROP := MtIPropFor Extra) n ?_
  refine Iris.BI.later_exists.2.trans (Iris.BI.exists_elim fun rem => ?_)
  refine Iris.BI.exists_intro_trans (PROP := MtIPropFor Extra) rem ?_
  have hreord :
      iprop(⌜1 ≤ n ∧ n ≤ arcMaxRefCount⌝ ∗ ptsTo32 (Extra := Extra) cntAddr (.own 1) (BitVec.ofNat 32 n) ∗
        arcAuth γ n rem ∗ optRes R rem) ⊢
      iprop((⌜1 ≤ n ∧ n ≤ arcMaxRefCount⌝ ∗ ptsTo32 cntAddr (.own 1) (BitVec.ofNat 32 n) ∗
        arcAuth γ n rem) ∗ optRes R rem) := entails_ac (by ac_rfl)
  exact (Iris.BI.later_mono hreord).trans Iris.BI.later_sep.1

private theorem reclose_live_arcInv {γ : ArcHandle} {cntAddr : BitVec 64}
    {R : Iris.Qp → MtIPropFor Extra} {n : Nat} {rem : Option Iris.Qp}
    (hcnt : cntAddr.toNat % 4 = 0) (hn1 : 1 ≤ n) (hn_max : n ≤ arcMaxRefCount) :
    iprop(ptsTo32 (Extra := Extra) cntAddr (.own 1) (BitVec.ofNat 32 n) ∗
      arcAuth γ n rem ∗ ▷ optRes R rem) ⊢
    iprop(▷ arcInv γ cntAddr R) := by
  unfold arcInv
  have hbounds : 1 ≤ n ∧ n ≤ arcMaxRefCount := ⟨hn1, hn_max⟩
  have hbody :
      iprop(ptsTo32 (Extra := Extra) cntAddr (.own 1) (BitVec.ofNat 32 n) ∗
        arcAuth γ n rem ∗ ▷ optRes R rem) ⊢
      iprop(▷ (⌜1 ≤ n ∧ n ≤ arcMaxRefCount⌝ ∗
        ptsTo32 cntAddr (.own 1) (BitVec.ofNat 32 n) ∗ arcAuth γ n rem ∗ optRes R rem)) := by
    refine (Iris.BI.sep_mono
      (Iris.BI.later_intro.trans (Iris.BI.later_mono (entails_pure_sep hbounds .rfl)))
      (Iris.BI.sep_mono Iris.BI.later_intro .rfl)).trans ?_
    refine (Iris.BI.sep_mono .rfl Iris.BI.later_sep.2).trans ?_
    exact Iris.BI.later_sep.2.trans (Iris.BI.later_mono (entails_ac (by ac_rfl)))
  refine (Iris.BI.emp_sep.2.trans (Iris.BI.sep_mono
    (Iris.BI.later_intro.trans (Iris.BI.later_mono (Iris.BI.pure_intro hcnt))) hbody)).trans ?_
  refine Iris.BI.later_sep.2.trans (Iris.BI.later_mono (Iris.BI.sep_mono .rfl ?_))
  exact Iris.BI.or_intro_left_trans
    (Iris.BI.exists_intro_trans (PROP := MtIPropFor Extra) n
      (Iris.BI.exists_intro_trans (PROP := MtIPropFor Extra) rem .rfl))

private theorem dead_arc_wpOneStep {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {Post : ThreadNextU → MtIPropFor Extra}
    {γ : ArcHandle} {q : Iris.Qp} {F : MtIPropFor Extra} :
    iprop(▷ arcAuth (Extra := Extra) γ 0 (some 1) ∗ arcRef γ q ∗ F) ⊢
      wpOneStepModeStop m prog stop W tid E pc Post := by
  refine wpOneStepModeStop_timeless_step (A := arcAuth γ 0 (some 1)) (R := iprop(arcRef γ q ∗ F))
    .rfl ?_
  refine entails_of_pure_extract
    ((entails_ac (Q := iprop((arcAuth γ 0 (some 1) ∗ arcRef γ q) ∗ F)) (by ac_rfl)).trans
      (Iris.BI.sep_elim_left.trans (arcAuth_ref_pos γ 0 (some 1) q))) ?_
  intro ⟨h0, _⟩
  omega

/-! ## Section 4: Allocation and Initialization (`arc_alloc`, `arc_new`) -/

/-- Allocate an `Arc` Iris invariant from an exclusive 4-byte-aligned counter word
    initialized to `1`. The creator retains full ownership of `R 1` alongside the
    initial `arcRef γ 1` token and `arcPermit γ arcMaxClones` clone permits.
    Works for arbitrary (possibly non-timeless) `R` with no splitting hypothesis. -/
public theorem arc_alloc (N : AtomSep.MtIris.Namespace) (E : CoPset) {cntAddr : BitVec 64}
    (R : Iris.Qp → MtIPropFor Extra) (hcnt : cntAddr.toNat % 4 = 0) :
    iprop(mtCpuLse (Extra := Extra) ∗ ptsTo32 cntAddr (.own 1) 1#32) ⊢
      |={E, E}=> iprop(∃ γ : ArcHandle,
        isArc N γ cntAddr R ∗ arcRef γ 1 ∗ arcPermit γ arcMaxClones) := by
  refine fupd_bupd_step (arcGhost_alloc (Extra := Extra))
    (R := iprop(mtCpuLse (Extra := Extra) ∗ ptsTo32 cntAddr (.own 1) 1#32))
    (Iris.BI.emp_sep.2) ?_
  refine sep_exists_elim_l fun γ => ?_
  have hinv_intro :
      iprop(ptsTo32 (Extra := Extra) cntAddr (.own 1) 1#32 ∗ arcAuth γ 1 none) ⊢
        iprop(▷ arcInv γ cntAddr R) := by
    have h1 : 1 ≤ arcMaxRefCount := by unfold arcMaxRefCount; omega
    refine (Iris.BI.sep_emp.2).trans ?_
    refine (Iris.BI.sep_mono .rfl (Iris.BI.later_intro (P := optRes R none))).trans ?_
    exact (entails_ac (by ac_rfl)).trans (reclose_live_arcInv hcnt (Nat.le_refl 1) h1)
  refine fupd_step (inv_alloc_ns N E (arcInv γ cntAddr R))
    (R := iprop(mtCpuLse ∗ arcRef γ 1 ∗ arcPermit γ arcMaxClones))
    (hsplit := (entails_ac (by ac_rfl)).trans (Iris.BI.sep_mono hinv_intro .rfl)) ?_
  unfold isArc
  exact ((entails_ac (by ac_rfl)).trans
    (Iris.BI.exists_intro (PROP := MtIPropFor Extra)
      (Ψ := fun γ' : ArcHandle =>
        iprop((mtCpuLse ∗ inv N.mask (arcInv γ' cntAddr R)) ∗ arcRef γ' 1 ∗ arcPermit γ' arcMaxClones)) γ)).trans
    MtIris.fupd_intro

/-- Wait-free `arc_new` specification (`MOVZ W1, #1; STLR W1, [X0]; RET`) in arbitrary
    `m : WpMode` (both `.tot` and `.div`) for arbitrary (possibly non-timeless) `R`.
    Initializes `[cntAddr] := 1`, allocates `isArc N γ cntAddr R`, `arcRef γ 1`, and
    `arcPermit γ arcMaxClones`, preserves `PreservesCalleeRegs` and `X0 = cntAddr`,
    and returns to `rb.x30`. -/
public theorem arc_new {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {cntAddr newPc : BitVec 64} {old : BitVec 32}
    {R : Iris.Qp → MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (halign : newPc.toNat % 4 = 0) (hcnt : cntAddr.toNat % 4 = 0) (hx0 : rb.x0 = cntAddr) :
    iprop(mtCpuLse ∗ codeWords newPc arcNewWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
      ptsTo32 cntAddr (.own 1) old ∗
      (∀ (γ : ArcHandle) (rb' : MachineRegs),
        ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = cntAddr⌝ -∗
        isArc N γ cntAddr R -∗ arcRef γ 1 -∗ arcPermit γ arcMaxClones -∗
        regsOwnAt tid rb' -∗ exclMonAt tid none -∗
        wpModeStop m prog stop tid E rb.x30)) ⊢
    wpModeStop m prog stop tid E newPc := by
  generalize hK_eq :
    (iprop(∀ (γ : ArcHandle) (rb' : MachineRegs),
      ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = cntAddr⌝ -∗
      isArc N γ cntAddr R -∗ arcRef γ 1 -∗ arcPermit γ arcMaxClones -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗
      wpModeStop m prog stop tid E rb.x30) : MtIPropFor Extra) = K
  -- Step 1: `movz w1, #1`
  refine wpModeStop_step_run
    (R := iprop(mtCpuLse ∗ codeWord (newPc + 4#64) 0x889ffc01#32 ∗ codeWord (newPc + 8#64) 0xd65f03c0#32 ∗
      erasedTrace ∗ exclMonAt tid r ∗ ptsTo32 cntAddr (.own 1) old ∗ K))
    (wpOneStep_evalPureWord halign (evalPureWord_movz_w1_1 newPc rb))
    (hsplit := (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono (codeWords3_split newPc _ _ _)
      (Iris.BI.sep_mono Iris.BI.persistent_sep_dup.1 .rfl))).trans (entails_ac (by ac_rfl))) ?_
  generalize hrb1 : rb.writeReg .W32 (.gpr 1#5) 1#64 = rb1
  -- Step 2: `stlr w1, [x0]`
  have halign4 : (newPc + 4#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hdec_stlr : Arm64.decode 0x889ffc01#32 =
      some (.ldarStlr .W32 false (.gpr 0#5) (.gpr 1#5)) := by decide
  have hea : rb1.readReg64 (.gpr 0#5) = cntAddr := by
    rw [← hrb1, readReg64_writeReg_w1_x0]; exact hx0
  have hval_w1 : (rb1.readReg64 (.gpr 1#5)).truncate 32 = 1#32 := by
    rw [← hrb1, readReg64_writeReg_w1_x1]; rfl
  refine wpModeStop_step_run
    (R := iprop(mtCpuLse ∗ codeWord (newPc + 8#64) 0xd65f03c0#32 ∗ erasedTrace ∗ K))
    (wpOneStep_stlr32 halign4 hdec_stlr (by decide) hea hcnt)
    (hsplit := (step_dup_trace
      (Q := iprop(mtCpuLse ∗ regsOwnAt tid rb1 ∗ codeWord (newPc + 4#64) 0x889ffc01#32 ∗
        codeWord (newPc + 8#64) 0xd65f03c0#32 ∗ exclMonAt tid r ∗
        ptsTo32 cntAddr (.own 1) old ∗ K)) (by ac_rfl)).trans (entails_ac (by ac_rfl))) ?_
  rw [hval_w1]
  -- Ghost allocation: `arc_alloc`
  refine wpModeStop_fupd_step
    (R := iprop(codeWord (newPc + 8#64) 0xd65f03c0#32 ∗ erasedTrace ∗
      regsOwnAt tid rb1 ∗ exclMonAt tid none ∗ K))
    (arc_alloc (Extra := Extra) N E R hcnt)
    (hsplit := entails_ac (by ac_rfl)) ?_
  refine sep_exists_elim_l fun γ => ?_
  -- Step 3: `ret`
  have halign8 : (newPc + 8#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hpc8 : newPc + 4#64 + 4#64 = newPc + 8#64 := by bv_omega
  refine wpModeStop_congr_pc hpc8 ?_
  refine wpModeStop_step_run
    (R := iprop(isArc N γ cntAddr R ∗ arcRef γ 1 ∗ arcPermit γ arcMaxClones ∗
      exclMonAt tid none ∗ K))
    (wpOneStep_evalPureWord halign8 (evalPureWord_ret (newPc + 8#64) rb1))
    (hsplit := entails_ac (by ac_rfl)) ?_
  have hx30 : rb1.x30 = rb.x30 := by rw [← hrb1]; rfl
  rw [hx30]
  have hcal : PreservesCalleeRegs rb rb1 ∧ rb1.x0 = cntAddr := by
    rw [← hrb1, x0_writeReg_w1]
    exact ⟨preservesCalleeRegs_writeReg_w1 rb 1#64, hx0⟩
  have hK :
      K ⊢ iprop(isArc N γ cntAddr R -∗ arcRef γ 1 -∗ arcPermit γ arcMaxClones -∗
        regsOwnAt tid rb1 -∗ exclMonAt tid none -∗ wpModeStop m prog stop tid E rb.x30) := by
    rw [← hK_eq]
    exact (Iris.BI.forall_elim γ).trans ((Iris.BI.forall_elim rb1).trans (wand_app_pure hcal))
  refine (entails_ac (Q := iprop(K ∗ isArc N γ cntAddr R ∗ arcRef γ 1 ∗
    arcPermit γ arcMaxClones ∗ regsOwnAt tid rb1 ∗ exclMonAt tid none)) (by ac_rfl)).trans ?_
  exact (Iris.BI.sep_mono hK .rfl).trans wand_app5

/-! ## Section 5: Wait-Free Clone (`arc_clone`) -/

/-- Wait-free `arc_clone` specification (`MOVZ W1, #1; LDADDAL W1, W0, [X0]; RET`)
    in arbitrary `m : WpMode` (both `.tot` and `.div`) for arbitrary (possibly
    non-timeless) fractional `R`. Consumes `arcPermit γ 1`, splits `arcRef γ q ∗ R q`
    into two half-share handles `(arcRef γ q.half ∗ R q.half)`, increments `[cntAddr]`
    atomically without overflow, preserves `PreservesCalleeRegs`, and returns to `rb.x30`. -/
public theorem arc_clone {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : ArcHandle} {cntAddr clonePc : BitVec 64}
    {R : Iris.Qp → MtIPropFor Extra} {q : Iris.Qp} {rb : MachineRegs} {r : ExclRes}
    (hsplit : ∀ q1 q2, R (q1 + q2) ⊢ iprop(R q1 ∗ R q2))
    (halign : clonePc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = cntAddr) :
    iprop(codeWords clonePc arcCloneWords ∗ isArc N γ cntAddr R ∗ erasedTrace ∗
      regsOwnAt tid rb ∗ exclMonAt tid r ∗ arcPermit γ 1 ∗ arcRef γ q ∗ R q ∗
      (∀ rb' : MachineRegs,
        ⌜PreservesCalleeRegs rb rb' ∧ 1 ≤ rb'.x0.toNat ∧ rb'.x0.toNat < arcMaxRefCount⌝ -∗
        regsOwnAt tid rb' -∗ exclMonAt tid none -∗
        arcRef γ q.half -∗ R q.half -∗
        arcRef γ q.half -∗ R q.half -∗
        wpModeStop m prog stop tid E rb.x30)) ⊢
    wpModeStop m prog stop tid E clonePc := by
  generalize hK_eq :
    (iprop(∀ rb' : MachineRegs,
      ⌜PreservesCalleeRegs rb rb' ∧ 1 ≤ rb'.x0.toNat ∧ rb'.x0.toNat < arcMaxRefCount⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗
      arcRef γ q.half -∗ R q.half -∗
      arcRef γ q.half -∗ R q.half -∗
      wpModeStop m prog stop tid E rb.x30) : MtIPropFor Extra) = K
  have hR_split : R q ⊢ iprop(R q.half ∗ R q.half) := by
    simpa [Iris.Qp.half_add_half] using hsplit q.half q.half
  -- Step 1: `movz w1, #1`
  refine wpModeStop_step_run
    (R := iprop(codeWord (clonePc + 4#64) 0xb8e10000#32 ∗ codeWord (clonePc + 8#64) 0xd65f03c0#32 ∗
      isArc N γ cntAddr R ∗ erasedTrace ∗ exclMonAt tid r ∗ arcPermit γ 1 ∗ arcRef γ q ∗
      R q.half ∗ R q.half ∗ K))
    (wpOneStep_evalPureWord halign (evalPureWord_movz_w1_1 clonePc rb))
    (hsplit := (Iris.BI.sep_mono (codeWords3_split clonePc _ _ _)
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono Iris.BI.persistent_sep_dup.1 (Iris.BI.sep_mono .rfl
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
          (Iris.BI.sep_mono hR_split .rfl)))))))).trans (entails_ac (by ac_rfl))) ?_
  generalize hrb1 : rb.writeReg .W32 (.gpr 1#5) 1#64 = rb1
  -- Step 2: `ldaddal w1, w0, [x0]` opening `isArc`
  refine wpModeStop_step_inv hsub
    (I := arcInv γ cntAddr R)
    (R := iprop(mtCpuLse ∗ codeWord (clonePc + 4#64) 0xb8e10000#32 ∗ codeWord (clonePc + 8#64) 0xd65f03c0#32 ∗
      erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ arcPermit γ 1 ∗ arcRef γ q ∗
      R q.half ∗ R q.half ∗ K))
    (hsplit := by unfold isArc; exact entails_ac (by ac_rfl)) ?_
  refine (Iris.BI.sep_mono (unpack_later_arcInv γ cntAddr R) .rfl).trans ?_
  refine wpOneStepModeStop_timeless_step
    (A := iprop(⌜cntAddr.toNat % 4 = 0⌝))
    (R := iprop(((∃ (n : Nat) (rem : Option Iris.Qp),
            ▷ (⌜1 ≤ n ∧ n ≤ arcMaxRefCount⌝ ∗
               ptsTo32 cntAddr (.own 1) (BitVec.ofNat 32 n) ∗
               arcAuth γ n rem) ∗
            ▷ optRes R rem) ∨
          ▷ arcAuth γ 0 (some 1)) ∗
      mtCpuLse ∗ codeWord (clonePc + 4#64) 0xb8e10000#32 ∗ codeWord (clonePc + 8#64) 0xd65f03c0#32 ∗
      erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ arcPermit γ 1 ∗ arcRef γ q ∗
      R q.half ∗ R q.half ∗ K))
    (hsplit := entails_ac (by ac_rfl)) ?_
  refine pure_sep_elim fun hcnt => ?_
  refine sep_or_elim_l ?_ ?_
  · -- Live branch
    refine sep_exists_elim_l fun n => ?_
    refine sep_exists_elim_l fun rem => ?_
    refine wpOneStepModeStop_timeless_step
      (A := iprop(⌜1 ≤ n ∧ n ≤ arcMaxRefCount⌝ ∗
        ptsTo32 cntAddr (.own 1) (BitVec.ofNat 32 n) ∗ arcAuth γ n rem))
      (R := iprop(▷ optRes R rem ∗
        mtCpuLse ∗ codeWord (clonePc + 4#64) 0xb8e10000#32 ∗ codeWord (clonePc + 8#64) 0xd65f03c0#32 ∗
        erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ arcPermit γ 1 ∗ arcRef γ q ∗
        R q.half ∗ R q.half ∗ K))
      (hsplit := entails_ac (by ac_rfl)) ?_
    refine (entails_ac (Q := iprop(⌜1 ≤ n ∧ n ≤ arcMaxRefCount⌝ ∗
      ptsTo32 cntAddr (.own 1) (BitVec.ofNat 32 n) ∗ arcAuth γ n rem ∗ ▷ optRes R rem ∗
      mtCpuLse ∗ codeWord (clonePc + 4#64) 0xb8e10000#32 ∗ codeWord (clonePc + 8#64) 0xd65f03c0#32 ∗
      erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ arcPermit γ 1 ∗ arcRef γ q ∗
      R q.half ∗ R q.half ∗ K)) (by ac_rfl)).trans (pure_sep_elim fun _ => ?_)
    refine entails_of_pure_extract
      ((entails_ac (Q := iprop((arcAuth γ n rem ∗ arcRef γ q ∗ arcPermit γ 1) ∗
          ptsTo32 cntAddr (.own 1) (BitVec.ofNat 32 n) ∗ ▷ optRes R rem ∗
          mtCpuLse ∗ codeWord (clonePc + 4#64) 0xb8e10000#32 ∗ codeWord (clonePc + 8#64) 0xd65f03c0#32 ∗
          erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ R q.half ∗ R q.half ∗ K))
          (by ac_rfl)).trans
        (Iris.BI.sep_elim_left.trans (arcAuth_ref_permit_lt γ n rem q))) ?_
    intro ⟨hn1, hn_lt⟩
    -- Step `ldaddal w1, w0, [x0]`
    have halign4 : (clonePc + 4#64).toNat % 4 = 0 := mod4_add halign (by decide)
    have hdec_ldadd : Arm64.decode 0xb8e10000#32 =
        some (.atomicRmw .ADD .W32 true true (.gpr 1#5) (.gpr 0#5) (.gpr 0#5)) := by decide
    have hea : rb1.readReg64 (.gpr 0#5) = cntAddr := by
      rw [← hrb1, readReg64_writeReg_w1_x0]; exact hx0
    have hr1 : rb1.readReg64 (.gpr 1#5) = 1#64 := by
      rw [← hrb1, readReg64_writeReg_w1_x1]; rfl
    refine wpOneStepModeStop_mode_run_of_tot
      (R := iprop(arcAuth γ n rem ∗ ▷ optRes R rem ∗ codeWord (clonePc + 8#64) 0xd65f03c0#32 ∗
        erasedTrace ∗ arcPermit γ 1 ∗ arcRef γ q ∗ R q.half ∗ R q.half ∗ K))
      (wpOneStep_atomicRmw32 halign4 hdec_ldadd (by decide) hea hcnt)
      (hsplit := (step_dup_trace
        (Q := iprop(mtCpuLse ∗ ptsTo32 cntAddr (.own 1) (BitVec.ofNat 32 n) ∗ arcAuth γ n rem ∗
          ▷ optRes R rem ∗ codeWord (clonePc + 4#64) 0xb8e10000#32 ∗
          codeWord (clonePc + 8#64) 0xd65f03c0#32 ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗
          arcPermit γ 1 ∗ arcRef γ q ∗ R q.half ∗ R q.half ∗ K)) (by ac_rfl)).trans
        (entails_ac (by ac_rfl))) ?_
    rw [hr1, evalAtomicOp_add32]
    have hnew : BitVec.ofNat 32 n + (1#64).truncate 32 = BitVec.ofNat 32 (n + 1) := bv32_add_one
    rw [hnew]
    generalize hrb2 : rb1.writeReg .W32 (.gpr 0#5) ((BitVec.ofNat 32 n).zeroExtend 64) = rb2
    refine fupd_bupd_step (arcAuth_clone γ n rem q)
      (R := iprop(regsOwnAt tid rb2 ∗ ptsTo32 cntAddr (.own 1) (BitVec.ofNat 32 (n + 1)) ∗
        exclMonAt tid none ∗ ▷ optRes R rem ∗ codeWord (clonePc + 8#64) 0xd65f03c0#32 ∗
        erasedTrace ∗ R q.half ∗ R q.half ∗ K))
      (hsplit := entails_ac (by ac_rfl)) ?_
    rw [threadContOf_runnable]
    refine ((entails_ac
      (Q := iprop((ptsTo32 cntAddr (.own 1) (BitVec.ofNat 32 (n + 1)) ∗
          arcAuth γ (n + 1) rem ∗ ▷ optRes R rem) ∗
        (codeWord (clonePc + 8#64) 0xd65f03c0#32 ∗ regsOwnAt tid rb2 ∗ erasedTrace ∗
          exclMonAt tid none ∗ arcRef γ q.half ∗ arcRef γ q.half ∗
          R q.half ∗ R q.half ∗ K))) (by ac_rfl)).trans
      (Iris.BI.sep_mono (reclose_live_arcInv hcnt (by omega) hn_lt) ?_)).trans MtIris.fupd_intro
    -- Step 3: `ret` at `clonePc + 8#64`
    have hpc8 : clonePc + 4#64 + 4#64 = clonePc + 8#64 := by bv_omega
    have halign8 : (clonePc + 8#64).toNat % 4 = 0 := mod4_add halign (by decide)
    refine wpModeStop_congr_pc hpc8 ?_
    refine wpModeStop_step_run
      (R := iprop(exclMonAt tid none ∗ arcRef γ q.half ∗ arcRef γ q.half ∗
        R q.half ∗ R q.half ∗ K))
      (wpOneStep_evalPureWord halign8 (evalPureWord_ret (clonePc + 8#64) rb2))
      (hsplit := entails_ac (by ac_rfl)) ?_
    have hx30 : rb2.x30 = rb.x30 := by rw [← hrb2, ← hrb1]; rfl
    rw [hx30]
    have hrb2_x0 : rb2.x0.toNat = n := by
      have hx : rb2.x0 = (BitVec.ofNat 32 n).zeroExtend 64 := by
        rw [← hrb2]; exact x0_writeReg_w0 rb1 _
      rw [hx]; exact zeroExtend32_64_toNat n (by omega)
    have hpost_pure :
        PreservesCalleeRegs rb rb2 ∧ 1 ≤ rb2.x0.toNat ∧ rb2.x0.toNat < arcMaxRefCount := by
      refine ⟨?_, by omega, by omega⟩
      rw [← hrb2, ← hrb1]
      exact (preservesCalleeRegs_writeReg_w1 rb 1#64).trans (preservesCalleeRegs_writeReg_w0 _ _)
    have hK :
        K ⊢ iprop(regsOwnAt tid rb2 -∗ exclMonAt tid none -∗
          arcRef γ q.half -∗ R q.half -∗ arcRef γ q.half -∗ R q.half -∗
          wpModeStop m prog stop tid E rb.x30) := by
      rw [← hK_eq]; exact (Iris.BI.forall_elim rb2).trans (wand_app_pure hpost_pure)
    refine (entails_ac (Q := iprop(K ∗ regsOwnAt tid rb2 ∗ exclMonAt tid none ∗
      arcRef γ q.half ∗ R q.half ∗ arcRef γ q.half ∗ R q.half)) (by ac_rfl)).trans ?_
    exact (Iris.BI.sep_mono hK .rfl).trans wand_app6
  · -- Dead branch
    exact (entails_ac (Q := iprop(▷ arcAuth γ 0 (some 1) ∗ arcRef γ q ∗
      (mtCpuLse ∗ codeWord (clonePc + 4#64) 0xb8e10000#32 ∗ codeWord (clonePc + 8#64) 0xd65f03c0#32 ∗
        erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ arcPermit γ 1 ∗
        R q.half ∗ R q.half ∗ K))) (by ac_rfl)).trans dead_arc_wpOneStep

/-! ## Section 6: Wait-Free Drop (`arc_drop_later`, `arc_drop_timeless`, `arc_drop_lc`, `arc_drop`) -/

/-- Shared core for `arc_drop` starting after `MOVN W1, #0` (at `dropPc + 4#64`):
    executes `LDADDAL W1, W0, [X0]; RET`, returning `▷ R 1 ∗ ptsTo32 cntAddr (.own 1) 0#32`
    when the caller drops the final live reference (`old = 1`). -/
private theorem arc_drop_after_movn_later {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : ArcHandle} {cntAddr dropPc : BitVec 64}
    {R : Iris.Qp → MtIPropFor Extra} {q : Iris.Qp} {rb rb1 : MachineRegs} {r : ExclRes}
    (hcomb : ∀ q1 q2, iprop(R q1 ∗ R q2) ⊢ R (q1 + q2))
    (halign : dropPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hcal1 : PreservesCalleeRegs rb rb1) (hx30 : rb1.x30 = rb.x30)
    (hx0 : rb1.readReg64 (.gpr 0#5) = cntAddr)
    (hx1 : rb1.readReg64 (.gpr 1#5) = 0xffffffff#64) :
    iprop(codeWord (dropPc + 4#64) 0xb8e10000#32 ∗ codeWord (dropPc + 8#64) 0xd65f03c0#32 ∗
      isArc N γ cntAddr R ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗
      arcRef γ q ∗ R q ∗
      (∀ rb' : MachineRegs,
        ⌜PreservesCalleeRegs rb rb'⌝ -∗
        regsOwnAt tid rb' -∗ exclMonAt tid none -∗ arcPermit γ 1 -∗
        ((⌜rb'.x0.truncate 32 = 1#32 ∧ rb'.x0 = 1#64⌝ ∗ ▷ R 1 ∗
            ptsTo32 cntAddr (.own 1) 0#32) ∨
          ⌜rb'.x0.truncate 32 ≠ 1#32 ∧ rb'.x0 ≠ 1#64⌝) -∗
        wpModeStop m prog stop tid E rb.x30)) ⊢
    wpModeStop m prog stop tid E (dropPc + 4#64) := by
  generalize hK_eq :
    (iprop(∀ rb' : MachineRegs,
      ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗ arcPermit γ 1 -∗
      ((⌜rb'.x0.truncate 32 = 1#32 ∧ rb'.x0 = 1#64⌝ ∗ ▷ R 1 ∗
          ptsTo32 cntAddr (.own 1) 0#32) ∨
        ⌜rb'.x0.truncate 32 ≠ 1#32 ∧ rb'.x0 ≠ 1#64⌝) -∗
      wpModeStop m prog stop tid E rb.x30) : MtIPropFor Extra) = K
  refine wpModeStop_step_inv hsub
    (I := arcInv γ cntAddr R)
    (R := iprop(mtCpuLse ∗ codeWord (dropPc + 4#64) 0xb8e10000#32 ∗ codeWord (dropPc + 8#64) 0xd65f03c0#32 ∗
      erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ arcRef γ q ∗ R q ∗ K))
    (hsplit := by unfold isArc; exact entails_ac (by ac_rfl)) ?_
  refine (Iris.BI.sep_mono (unpack_later_arcInv γ cntAddr R) .rfl).trans ?_
  refine wpOneStepModeStop_timeless_step
    (A := iprop(⌜cntAddr.toNat % 4 = 0⌝))
    (R := iprop(((∃ (n : Nat) (rem : Option Iris.Qp),
            ▷ (⌜1 ≤ n ∧ n ≤ arcMaxRefCount⌝ ∗
               ptsTo32 cntAddr (.own 1) (BitVec.ofNat 32 n) ∗
               arcAuth γ n rem) ∗
            ▷ optRes R rem) ∨
          ▷ arcAuth γ 0 (some 1)) ∗
      mtCpuLse ∗ codeWord (dropPc + 4#64) 0xb8e10000#32 ∗ codeWord (dropPc + 8#64) 0xd65f03c0#32 ∗
      erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ arcRef γ q ∗ R q ∗ K))
    (hsplit := entails_ac (by ac_rfl)) ?_
  refine pure_sep_elim fun hcnt => ?_
  refine sep_or_elim_l ?_ ?_
  · -- Live branch
    refine sep_exists_elim_l fun n => ?_
    refine sep_exists_elim_l fun rem => ?_
    refine wpOneStepModeStop_timeless_step
      (A := iprop(⌜1 ≤ n ∧ n ≤ arcMaxRefCount⌝ ∗
        ptsTo32 cntAddr (.own 1) (BitVec.ofNat 32 n) ∗ arcAuth γ n rem))
      (R := iprop(▷ optRes R rem ∗
        mtCpuLse ∗ codeWord (dropPc + 4#64) 0xb8e10000#32 ∗ codeWord (dropPc + 8#64) 0xd65f03c0#32 ∗
        erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ arcRef γ q ∗ R q ∗ K))
      (hsplit := entails_ac (by ac_rfl)) ?_
    refine (entails_ac (Q := iprop(⌜1 ≤ n ∧ n ≤ arcMaxRefCount⌝ ∗
      ptsTo32 cntAddr (.own 1) (BitVec.ofNat 32 n) ∗ arcAuth γ n rem ∗ ▷ optRes R rem ∗
      mtCpuLse ∗ codeWord (dropPc + 4#64) 0xb8e10000#32 ∗ codeWord (dropPc + 8#64) 0xd65f03c0#32 ∗
      erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ arcRef γ q ∗ R q ∗ K))
      (by ac_rfl)).trans (pure_sep_elim fun ⟨hn1, hn_max⟩ => ?_)
    have halign4 : (dropPc + 4#64).toNat % 4 = 0 := mod4_add halign (by decide)
    have hdec_ldadd : Arm64.decode 0xb8e10000#32 =
        some (.atomicRmw .ADD .W32 true true (.gpr 1#5) (.gpr 0#5) (.gpr 0#5)) := by decide
    refine wpOneStepModeStop_mode_run_of_tot
      (R := iprop(arcAuth γ n rem ∗ ▷ optRes R rem ∗ codeWord (dropPc + 8#64) 0xd65f03c0#32 ∗
        erasedTrace ∗ arcRef γ q ∗ R q ∗ K))
      (wpOneStep_atomicRmw32 halign4 hdec_ldadd (by decide) hx0 hcnt)
      (hsplit := (step_dup_trace
        (Q := iprop(mtCpuLse ∗ ptsTo32 cntAddr (.own 1) (BitVec.ofNat 32 n) ∗ arcAuth γ n rem ∗
          ▷ optRes R rem ∗ codeWord (dropPc + 4#64) 0xb8e10000#32 ∗
          codeWord (dropPc + 8#64) 0xd65f03c0#32 ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗
          arcRef γ q ∗ R q ∗ K)) (by ac_rfl)).trans (entails_ac (by ac_rfl))) ?_
    rw [hx1, evalAtomicOp_add32]
    have hnew : BitVec.ofNat 32 n + (0xffffffff#64).truncate 32 = BitVec.ofNat 32 (n - 1) :=
      bv32_add_neg_one hn1 hn_max
    rw [hnew]
    generalize hrb2 : rb1.writeReg .W32 (.gpr 0#5) ((BitVec.ofNat 32 n).zeroExtend 64) = rb2
    refine fupd_bupd_step (arcAuth_drop γ n rem q)
      (R := iprop(regsOwnAt tid rb2 ∗ ptsTo32 cntAddr (.own 1) (BitVec.ofNat 32 (n - 1)) ∗
        exclMonAt tid none ∗ ▷ optRes R rem ∗ codeWord (dropPc + 8#64) 0xd65f03c0#32 ∗
        erasedTrace ∗ R q ∗ K))
      (hsplit := entails_ac (by ac_rfl)) ?_
    have hpc8 : dropPc + 4#64 + 4#64 = dropPc + 8#64 := by bv_omega
    have halign8 : (dropPc + 8#64).toNat % 4 = 0 := mod4_add halign (by decide)
    have hx30_2 : rb2.x30 = rb.x30 := by rw [← hrb2]; exact hx30
    have hcal2 : PreservesCalleeRegs rb rb2 := by
      rw [← hrb2]; exact hcal1.trans (preservesCalleeRegs_writeReg_w0 rb1 _)
    have hK :
        K ⊢ iprop(regsOwnAt tid rb2 -∗ exclMonAt tid none -∗ arcPermit γ 1 -∗
          ((⌜rb2.x0.truncate 32 = 1#32 ∧ rb2.x0 = 1#64⌝ ∗ ▷ R 1 ∗
              ptsTo32 cntAddr (.own 1) 0#32) ∨
            ⌜rb2.x0.truncate 32 ≠ 1#32 ∧ rb2.x0 ≠ 1#64⌝) -∗
          wpModeStop m prog stop tid E rb.x30) := by
      rw [← hK_eq]; exact (Iris.BI.forall_elim rb2).trans (wand_app_pure hcal2)
    rw [threadContOf_runnable]
    by_cases hlast : n = 1
    · -- Final drop (`n = 1 -> 0`): recover `▷ R 1 ∗ ptsTo32 cntAddr (.own 1) 0#32`
      subst hlast
      simp only [Nat.sub_self]
      refine entails_of_pure_extract
        ((entails_ac (Q := iprop(arcAuth γ 0 (optQpAdd rem (some q)) ∗
            arcPermit γ 1 ∗ regsOwnAt tid rb2 ∗
            ptsTo32 cntAddr (.own 1) (BitVec.ofNat 32 0) ∗ exclMonAt tid none ∗
            ▷ optRes R rem ∗ codeWord (dropPc + 8#64) 0xd65f03c0#32 ∗
            erasedTrace ∗ R q ∗ K)) (by ac_rfl)).trans
          (Iris.BI.sep_elim_left.trans (arcAuth_zero_rem_eq_one γ (optQpAdd rem (some q))))) ?_
      intro hrem1
      have hcombR : iprop(▷ optRes R rem ∗ R q) ⊢ iprop(▷ R 1) := by
        refine (later_optRes_combine hcomb rem q).trans ?_
        rw [hrem1]; exact .rfl
      have hreclose_dead :
          arcAuth (Extra := Extra) γ 0 (optQpAdd rem (some q)) ⊢ iprop(▷ arcInv γ cntAddr R) := by
        rw [hrem1]; unfold arcInv
        exact Iris.BI.later_intro.trans (Iris.BI.later_mono (entails_pure_sep hcnt Iris.BI.or_intro_r))
      refine ((entails_ac (Q := iprop(arcAuth γ 0 (optQpAdd rem (some q)) ∗
          (▷ optRes R rem ∗ R q) ∗
          (codeWord (dropPc + 8#64) 0xd65f03c0#32 ∗ regsOwnAt tid rb2 ∗ erasedTrace ∗
            arcPermit γ 1 ∗ ptsTo32 cntAddr (.own 1) (BitVec.ofNat 32 0) ∗
            exclMonAt tid none ∗ K))) (by ac_rfl)).trans
        (Iris.BI.sep_mono hreclose_dead
          ((Iris.BI.sep_mono hcombR .rfl).trans ?_))).trans MtIris.fupd_intro
      refine wpModeStop_congr_pc hpc8 ?_
      refine wpModeStop_step_run
        (R := iprop(▷ R 1 ∗ arcPermit γ 1 ∗ ptsTo32 cntAddr (.own 1) (BitVec.ofNat 32 0) ∗
          exclMonAt tid none ∗ K))
        (wpOneStep_evalPureWord halign8 (evalPureWord_ret (dropPc + 8#64) rb2))
        (hsplit := entails_ac (by ac_rfl)) ?_
      rw [hx30_2]
      have hx0_1 : rb2.x0.truncate 32 = 1#32 ∧ rb2.x0 = 1#64 := by
        have hx : rb2.x0 = 1#64 := by rw [← hrb2]; exact x0_writeReg_w0 rb1 1#32
        exact ⟨by rw [hx]; rfl, hx⟩
      have hpost :
          iprop(▷ R 1 ∗ ptsTo32 (Extra := Extra) cntAddr (.own 1) (BitVec.ofNat 32 0)) ⊢
          iprop((⌜rb2.x0.truncate 32 = 1#32 ∧ rb2.x0 = 1#64⌝ ∗ ▷ R 1 ∗
              ptsTo32 cntAddr (.own 1) 0#32) ∨
            ⌜rb2.x0.truncate 32 ≠ 1#32 ∧ rb2.x0 ≠ 1#64⌝) :=
        Iris.BI.or_intro_left_trans (entails_pure_sep hx0_1 .rfl)
      refine (entails_ac (Q := iprop(K ∗ regsOwnAt tid rb2 ∗ exclMonAt tid none ∗ arcPermit γ 1 ∗
        (▷ R 1 ∗ ptsTo32 cntAddr (.own 1) (BitVec.ofNat 32 0)))) (by ac_rfl)).trans ?_
      exact (Iris.BI.sep_mono hK
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hpost)))).trans wand_app4
    · -- Non-final drop (`2 ≤ n`): deposit `R q` into invariant and return `arcPermit γ 1`
      have hge2 : 2 ≤ n := by omega
      have hreclose_live :
          iprop(ptsTo32 (Extra := Extra) cntAddr (.own 1) (BitVec.ofNat 32 (n - 1)) ∗
            arcAuth γ (n - 1) (optQpAdd rem (some q)) ∗ (▷ optRes R rem ∗ R q)) ⊢
          iprop(▷ arcInv γ cntAddr R) :=
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (later_optRes_combine hcomb rem q))).trans
          (reclose_live_arcInv hcnt (by omega) (by omega))
      refine ((entails_ac (Q := iprop((ptsTo32 cntAddr (.own 1) (BitVec.ofNat 32 (n - 1)) ∗
          arcAuth γ (n - 1) (optQpAdd rem (some q)) ∗ (▷ optRes R rem ∗ R q)) ∗
          (codeWord (dropPc + 8#64) 0xd65f03c0#32 ∗ regsOwnAt tid rb2 ∗ erasedTrace ∗
            arcPermit γ 1 ∗ exclMonAt tid none ∗ K))) (by ac_rfl)).trans
        (Iris.BI.sep_mono hreclose_live ?_)).trans MtIris.fupd_intro
      refine wpModeStop_congr_pc hpc8 ?_
      refine wpModeStop_step_run
        (R := iprop(arcPermit γ 1 ∗ exclMonAt tid none ∗ K))
        (wpOneStep_evalPureWord halign8 (evalPureWord_ret (dropPc + 8#64) rb2))
        (hsplit := entails_ac (by ac_rfl)) ?_
      rw [hx30_2]
      have hne32 : rb2.x0.truncate 32 ≠ 1#32 := by
        have hx : rb2.x0 = (BitVec.ofNat 32 n).zeroExtend 64 := by
          rw [← hrb2]; exact x0_writeReg_w0 rb1 _
        rw [hx, zeroExtend32_64_truncate]
        exact bv32_ne_one_of_ge_two hge2 hn_max
      have hne64 : rb2.x0 ≠ 1#64 := fun h => hne32 (by rw [h]; rfl)
      have hpost :
          (iprop(emp) : MtIPropFor Extra) ⊢
          iprop((⌜rb2.x0.truncate 32 = 1#32 ∧ rb2.x0 = 1#64⌝ ∗ ▷ R 1 ∗
              ptsTo32 cntAddr (.own 1) 0#32) ∨
            ⌜rb2.x0.truncate 32 ≠ 1#32 ∧ rb2.x0 ≠ 1#64⌝) :=
        Iris.BI.or_intro_right_trans (Iris.BI.pure_intro ⟨hne32, hne64⟩)
      refine (Iris.BI.sep_emp.2).trans ?_
      refine (entails_ac (Q := iprop(K ∗ regsOwnAt tid rb2 ∗ exclMonAt tid none ∗
        arcPermit γ 1 ∗ emp)) (by ac_rfl)).trans ?_
      exact (Iris.BI.sep_mono hK
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hpost)))).trans wand_app4
  · -- Dead branch
    exact (entails_ac (Q := iprop(▷ arcAuth γ 0 (some 1) ∗ arcRef γ q ∗
      (mtCpuLse ∗ codeWord (dropPc + 4#64) 0xb8e10000#32 ∗ codeWord (dropPc + 8#64) 0xd65f03c0#32 ∗
        erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ R q ∗ K))) (by ac_rfl)).trans
      dead_arc_wpOneStep

/-- Shared continuation transformer stripping `▷` from `R 1` on the final-drop branch
    using any fancy-update witness `C ∗ ▷ R 1 ⊢ |={E, E}=> R 1` (either `emp` + `Timeless`
    or `£ 1` + `lc_fupd_elim_later`). -/
private theorem strip_drop_later_cont {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {γ : ArcHandle} {cntAddr : BitVec 64}
    {R : Iris.Qp → MtIPropFor Extra} {rb : MachineRegs} {C : MtIPropFor Extra}
    (hstrip : iprop(C ∗ ▷ R 1) ⊢ |={E, E}=> R 1) :
    iprop(C ∗
      (∀ rb' : MachineRegs,
        ⌜PreservesCalleeRegs rb rb'⌝ -∗
        regsOwnAt tid rb' -∗ exclMonAt tid none -∗ arcPermit γ 1 -∗
        ((⌜rb'.x0.truncate 32 = 1#32 ∧ rb'.x0 = 1#64⌝ ∗ R 1 ∗
            ptsTo32 cntAddr (.own 1) 0#32) ∨
          ⌜rb'.x0.truncate 32 ≠ 1#32 ∧ rb'.x0 ≠ 1#64⌝) -∗
        wpModeStop m prog stop tid E rb.x30)) ⊢
    iprop(∀ rb' : MachineRegs,
      ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗ arcPermit γ 1 -∗
      ((⌜rb'.x0.truncate 32 = 1#32 ∧ rb'.x0 = 1#64⌝ ∗ ▷ R 1 ∗
          ptsTo32 cntAddr (.own 1) 0#32) ∨
        ⌜rb'.x0.truncate 32 ≠ 1#32 ∧ rb'.x0 ≠ 1#64⌝) -∗
      wpModeStop m prog stop tid E rb.x30) := by
  refine Iris.BI.forall_intro fun rb' => ?_
  refine (Iris.BI.sep_mono .rfl (Iris.BI.forall_elim rb')).trans ?_
  generalize hK' :
    (iprop(⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗ arcPermit γ 1 -∗
      ((⌜rb'.x0.truncate 32 = 1#32 ∧ rb'.x0 = 1#64⌝ ∗ R 1 ∗
          ptsTo32 cntAddr (.own 1) 0#32) ∨
        ⌜rb'.x0.truncate 32 ≠ 1#32 ∧ rb'.x0 ≠ 1#64⌝) -∗
      wpModeStop m prog stop tid E rb.x30) : MtIPropFor Extra) = K'
  refine wand_intro_r (wand_intro_r (wand_intro_r (wand_intro_r (wand_intro_r ?_))))
  refine (entails_ac
    (Q := iprop(((⌜rb'.x0.truncate 32 = 1#32 ∧ rb'.x0 = 1#64⌝ ∗ ▷ R 1 ∗
          ptsTo32 cntAddr (.own 1) 0#32) ∨
        ⌜rb'.x0.truncate 32 ≠ 1#32 ∧ rb'.x0 ≠ 1#64⌝) ∗
      (C ∗ K' ∗ ⌜PreservesCalleeRegs rb rb'⌝ ∗
        regsOwnAt tid rb' ∗ exclMonAt tid none ∗ arcPermit γ 1))) (by ac_rfl)).trans
    (sep_or_elim_l ?_ ?_)
  · refine wpModeStop_fupd_step
      (R := iprop(⌜rb'.x0.truncate 32 = 1#32 ∧ rb'.x0 = 1#64⌝ ∗
        ptsTo32 cntAddr (.own 1) 0#32 ∗ ⌜PreservesCalleeRegs rb rb'⌝ ∗
        regsOwnAt tid rb' ∗ exclMonAt tid none ∗ arcPermit γ 1 ∗ K'))
      hstrip
      (hsplit := entails_ac (by ac_rfl)) ?_
    refine (entails_ac (Q := iprop(K' ∗ ⌜PreservesCalleeRegs rb rb'⌝ ∗ regsOwnAt tid rb' ∗
      exclMonAt tid none ∗ arcPermit γ 1 ∗
      (⌜rb'.x0.truncate 32 = 1#32 ∧ rb'.x0 = 1#64⌝ ∗ R 1 ∗
        ptsTo32 cntAddr (.own 1) 0#32))) (by ac_rfl)).trans ?_
    rw [← hK']
    exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.or_intro_l))))).trans wand_app5
  · refine (entails_ac (Q := iprop(C ∗
      (K' ∗ ⌜PreservesCalleeRegs rb rb'⌝ ∗ regsOwnAt tid rb' ∗
        exclMonAt tid none ∗ arcPermit γ 1 ∗
        ⌜rb'.x0.truncate 32 ≠ 1#32 ∧ rb'.x0 ≠ 1#64⌝))) (by ac_rfl)).trans
      (Iris.BI.sep_elim_right.trans ?_)
    rw [← hK']
    exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.or_intro_r))))).trans wand_app5

omit [InConstG Extra ArcGhostUR] in
private theorem lc_fupd_elim_later_sep {E : CoPset} (P : MtIPropFor Extra) :
    iprop((£ 1 : MtIPropFor Extra) ∗ ▷ P) ⊢ |={E, E}=> P :=
  (Iris.BI.emp_sep.2).trans
    ((Iris.BI.sep_mono (Iris.lc_fupd_elim_later (PROP := MtIPropFor Extra) (E := E) (P := P)) .rfl).trans
      ((Iris.BI.sep_assoc.2).trans
        ((Iris.BI.sep_mono Iris.BI.wand_elim_left .rfl).trans Iris.BI.wand_elim_left)))

/-- Wait-free `arc_drop_later` specification (`MOVN W1, #0; LDADDAL W1, W0, [X0]; RET`)
    in arbitrary `m : WpMode` (both `.tot` and `.div`) for arbitrary (possibly
    non-timeless) fractional `R`. Returns `arcPermit γ 1`, preserves `PreservesCalleeRegs`,
    and on the final drop (`rb'.x0.truncate 32 = 1#32`) delivers
    `▷ R 1 ∗ ptsTo32 cntAddr (.own 1) 0#32`. -/
public theorem arc_drop_later {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : ArcHandle} {cntAddr dropPc : BitVec 64}
    {R : Iris.Qp → MtIPropFor Extra} {q : Iris.Qp} {rb : MachineRegs} {r : ExclRes}
    (hcomb : ∀ q1 q2, iprop(R q1 ∗ R q2) ⊢ R (q1 + q2))
    (halign : dropPc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = cntAddr) :
    iprop(codeWords dropPc arcDropWords ∗ isArc N γ cntAddr R ∗ erasedTrace ∗
      regsOwnAt tid rb ∗ exclMonAt tid r ∗ arcRef γ q ∗ R q ∗
      (∀ rb' : MachineRegs,
        ⌜PreservesCalleeRegs rb rb'⌝ -∗
        regsOwnAt tid rb' -∗ exclMonAt tid none -∗ arcPermit γ 1 -∗
        ((⌜rb'.x0.truncate 32 = 1#32 ∧ rb'.x0 = 1#64⌝ ∗ ▷ R 1 ∗
            ptsTo32 cntAddr (.own 1) 0#32) ∨
          ⌜rb'.x0.truncate 32 ≠ 1#32 ∧ rb'.x0 ≠ 1#64⌝) -∗
        wpModeStop m prog stop tid E rb.x30)) ⊢
    wpModeStop m prog stop tid E dropPc := by
  generalize hK_eq :
    (iprop(∀ rb' : MachineRegs,
      ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗ arcPermit γ 1 -∗
      ((⌜rb'.x0.truncate 32 = 1#32 ∧ rb'.x0 = 1#64⌝ ∗ ▷ R 1 ∗
          ptsTo32 cntAddr (.own 1) 0#32) ∨
        ⌜rb'.x0.truncate 32 ≠ 1#32 ∧ rb'.x0 ≠ 1#64⌝) -∗
      wpModeStop m prog stop tid E rb.x30) : MtIPropFor Extra) = K
  refine wpModeStop_step_run
    (R := iprop(codeWord (dropPc + 4#64) 0xb8e10000#32 ∗ codeWord (dropPc + 8#64) 0xd65f03c0#32 ∗
      isArc N γ cntAddr R ∗ erasedTrace ∗ exclMonAt tid r ∗ arcRef γ q ∗ R q ∗ K))
    (wpOneStep_evalPureWord halign (evalPureWord_movn_w1_0 dropPc rb))
    (hsplit := (Iris.BI.sep_mono (codeWords3_split dropPc _ _ _) (Iris.BI.sep_mono .rfl
      (Iris.BI.sep_mono Iris.BI.persistent_sep_dup.1 .rfl))).trans (entails_ac (by ac_rfl))) ?_
  generalize hrb1 : rb.writeReg .W32 (.gpr 1#5) 0xffffffff#64 = rb1
  have hx0_1 : rb1.readReg64 (.gpr 0#5) = cntAddr := by
    rw [← hrb1, readReg64_writeReg_w1_x0]; exact hx0
  have hx1_1 : rb1.readReg64 (.gpr 1#5) = 0xffffffff#64 := by
    rw [← hrb1, readReg64_writeReg_w1_x1]; rfl
  have hcal1 : PreservesCalleeRegs rb rb1 := by
    rw [← hrb1]; exact preservesCalleeRegs_writeReg_w1 rb 0xffffffff#64
  have hx30_1 : rb1.x30 = rb.x30 := by rw [← hrb1]; rfl
  rw [← hK_eq]
  exact (entails_ac (by ac_rfl)).trans
    (arc_drop_after_movn_later hcomb halign hsub hcal1 hx30_1 hx0_1 hx1_1)

/-- Wait-free `arc_drop_timeless` specification in arbitrary `m : WpMode` when
    `Timeless (R 1)`: strips `▷` from `R 1` automatically on the final drop. -/
public theorem arc_drop_timeless {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : ArcHandle} {cntAddr dropPc : BitVec 64}
    {R : Iris.Qp → MtIPropFor Extra} [Timeless (R 1)] {q : Iris.Qp}
    {rb : MachineRegs} {r : ExclRes}
    (hcomb : ∀ q1 q2, iprop(R q1 ∗ R q2) ⊢ R (q1 + q2))
    (halign : dropPc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = cntAddr) :
    iprop(codeWords dropPc arcDropWords ∗ isArc N γ cntAddr R ∗ erasedTrace ∗
      regsOwnAt tid rb ∗ exclMonAt tid r ∗ arcRef γ q ∗ R q ∗
      (∀ rb' : MachineRegs,
        ⌜PreservesCalleeRegs rb rb'⌝ -∗
        regsOwnAt tid rb' -∗ exclMonAt tid none -∗ arcPermit γ 1 -∗
        ((⌜rb'.x0.truncate 32 = 1#32 ∧ rb'.x0 = 1#64⌝ ∗ R 1 ∗
            ptsTo32 cntAddr (.own 1) 0#32) ∨
          ⌜rb'.x0.truncate 32 ≠ 1#32 ∧ rb'.x0 ≠ 1#64⌝) -∗
        wpModeStop m prog stop tid E rb.x30)) ⊢
    wpModeStop m prog stop tid E dropPc := by
  have hstrip : iprop((emp : MtIPropFor Extra) ∗ ▷ R 1) ⊢ |={E, E}=> R 1 :=
    Iris.BI.emp_sep.1.trans (fupd_timeless (Extra := Extra) (E := E) (P := R 1))
  refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
    (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
      (Iris.BI.sep_mono .rfl (Iris.BI.emp_sep.2.trans
        (strip_drop_later_cont (C := iprop(emp)) hstrip))))))))).trans ?_
  exact arc_drop_later hcomb halign hsub hx0

/-- Wait-free `arc_drop_lc` specification in arbitrary `m : WpMode` (both `.tot` and `.div`)
    for arbitrary (possibly non-timeless) `R`: consumes a caller-supplied later credit
    `£ 1` to strip `▷` from `R 1` on the final drop. -/
public theorem arc_drop_lc {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : ArcHandle} {cntAddr dropPc : BitVec 64}
    {R : Iris.Qp → MtIPropFor Extra} {q : Iris.Qp} {rb : MachineRegs} {r : ExclRes}
    (hcomb : ∀ q1 q2, iprop(R q1 ∗ R q2) ⊢ R (q1 + q2))
    (halign : dropPc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = cntAddr) :
    iprop(codeWords dropPc arcDropWords ∗ isArc N γ cntAddr R ∗ erasedTrace ∗
      regsOwnAt tid rb ∗ exclMonAt tid r ∗ arcRef γ q ∗ R q ∗ (£ 1 : MtIPropFor Extra) ∗
      (∀ rb' : MachineRegs,
        ⌜PreservesCalleeRegs rb rb'⌝ -∗
        regsOwnAt tid rb' -∗ exclMonAt tid none -∗ arcPermit γ 1 -∗
        ((⌜rb'.x0.truncate 32 = 1#32 ∧ rb'.x0 = 1#64⌝ ∗ R 1 ∗
            ptsTo32 cntAddr (.own 1) 0#32) ∨
          ⌜rb'.x0.truncate 32 ≠ 1#32 ∧ rb'.x0 ≠ 1#64⌝) -∗
        wpModeStop m prog stop tid E rb.x30)) ⊢
    wpModeStop m prog stop tid E dropPc := by
  refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
    (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
      (Iris.BI.sep_mono .rfl
        (strip_drop_later_cont (lc_fupd_elim_later_sep (R 1)))))))))).trans ?_
  exact arc_drop_later hcomb halign hsub hx0

/-- Wait-free `arc_drop` specification in partial-correctness mode (`wpStop`, `.div`)
    for arbitrary (possibly non-timeless) fractional `R` with ZERO extra preconditions:
    mints `£ 1` on the initial `MOVN W1, #0` step and strips `▷` from `R 1` automatically
    when the final owner drops the last reference (`rb'.x0.truncate 32 = 1#32`). -/
public theorem arc_drop {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : ArcHandle} {cntAddr dropPc : BitVec 64}
    {R : Iris.Qp → MtIPropFor Extra} {q : Iris.Qp} {rb : MachineRegs} {r : ExclRes}
    (hcomb : ∀ q1 q2, iprop(R q1 ∗ R q2) ⊢ R (q1 + q2))
    (halign : dropPc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = cntAddr) :
    iprop(codeWords dropPc arcDropWords ∗ isArc N γ cntAddr R ∗ erasedTrace ∗
      regsOwnAt tid rb ∗ exclMonAt tid r ∗ arcRef γ q ∗ R q ∗
      (∀ rb' : MachineRegs,
        ⌜PreservesCalleeRegs rb rb'⌝ -∗
        regsOwnAt tid rb' -∗ exclMonAt tid none -∗ arcPermit γ 1 -∗
        ((⌜rb'.x0.truncate 32 = 1#32 ∧ rb'.x0 = 1#64⌝ ∗ R 1 ∗
            ptsTo32 cntAddr (.own 1) 0#32) ∨
          ⌜rb'.x0.truncate 32 ≠ 1#32 ∧ rb'.x0 ≠ 1#64⌝) -∗
        wpStop prog stop tid E rb.x30)) ⊢
    wpStop prog stop tid E dropPc := by
  generalize hK_eq :
    (iprop(∀ rb' : MachineRegs,
      ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗ arcPermit γ 1 -∗
      ((⌜rb'.x0.truncate 32 = 1#32 ∧ rb'.x0 = 1#64⌝ ∗ R 1 ∗
          ptsTo32 cntAddr (.own 1) 0#32) ∨
        ⌜rb'.x0.truncate 32 ≠ 1#32 ∧ rb'.x0 ≠ 1#64⌝) -∗
      wpStop prog stop tid E rb.x30) : MtIPropFor Extra) = K
  -- Step 1 (`MOVN W1, #0`) in `.div` mode mints `£ 1`!
  refine wpStop_step_run_lc
    (R := iprop(codeWord (dropPc + 4#64) 0xb8e10000#32 ∗ codeWord (dropPc + 8#64) 0xd65f03c0#32 ∗
      isArc N γ cntAddr R ∗ erasedTrace ∗ exclMonAt tid r ∗ arcRef γ q ∗ R q ∗ K))
    (wpOneStep_evalPureWord halign (evalPureWord_movn_w1_0 dropPc rb))
    (hsplit := (Iris.BI.sep_mono (codeWords3_split dropPc _ _ _) (Iris.BI.sep_mono .rfl
      (Iris.BI.sep_mono Iris.BI.persistent_sep_dup.1 .rfl))).trans (entails_ac (by ac_rfl))) ?_
  generalize hrb1 : rb.writeReg .W32 (.gpr 1#5) 0xffffffff#64 = rb1
  have hx0_1 : rb1.readReg64 (.gpr 0#5) = cntAddr := by
    rw [← hrb1, readReg64_writeReg_w1_x0]; exact hx0
  have hx1_1 : rb1.readReg64 (.gpr 1#5) = 0xffffffff#64 := by
    rw [← hrb1, readReg64_writeReg_w1_x1]; rfl
  have hcal1 : PreservesCalleeRegs rb rb1 := by
    rw [← hrb1]; exact preservesCalleeRegs_writeReg_w1 rb 0xffffffff#64
  have hx30_1 : rb1.x30 = rb.x30 := by rw [← hrb1]; rfl
  have hlc_K :
      iprop((£ 1 : MtIPropFor Extra) ∗ K) ⊢
      iprop(∀ rb' : MachineRegs,
        ⌜PreservesCalleeRegs rb rb'⌝ -∗
        regsOwnAt tid rb' -∗ exclMonAt tid none -∗ arcPermit γ 1 -∗
        ((⌜rb'.x0.truncate 32 = 1#32 ∧ rb'.x0 = 1#64⌝ ∗ ▷ R 1 ∗
            ptsTo32 cntAddr (.own 1) 0#32) ∨
          ⌜rb'.x0.truncate 32 ≠ 1#32 ∧ rb'.x0 ≠ 1#64⌝) -∗
        wpModeStop .div prog stop tid E rb.x30) := by
    rw [← hK_eq, ← wpModeStop_div]
    exact strip_drop_later_cont (lc_fupd_elim_later_sep (R 1))
  rw [← wpModeStop_div]
  refine (entails_ac (Q := iprop(((£ 1 : MtIPropFor Extra) ∗ K) ∗
    (codeWord (dropPc + 4#64) 0xb8e10000#32 ∗ codeWord (dropPc + 8#64) 0xd65f03c0#32 ∗
      isArc N γ cntAddr R ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗
      arcRef γ q ∗ R q))) (by ac_rfl)).trans
    ((Iris.BI.sep_mono hlc_K .rfl).trans ?_)
  exact (entails_ac (by ac_rfl)).trans
    (arc_drop_after_movn_later (m := .div) hcomb halign hsub hcal1 hx30_1 hx0_1 hx1_1)

end ArcLogic

end ProofLib.Arm64.Concurrent.Lib
