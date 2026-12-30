/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Iris.Algebra.View
public import Iris.Algebra.StepIndexFinite
public import ProofLib.Arm64.Core.MtWorld
public import ProofLib.Arm64.Core.MtInvariants
public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.SpinLock

import ProofLib.Arm64.Concurrent.Lib.Ghost

/-!
# Optimistic Multi-Word AArch64 SeqLock (`ProofLib.Arm64.Concurrent.Lib.SeqLock`)

Zero-TCB (`Role::Proof`) Iris verification of a classic Linux/systems optimistic two-word
AArch64 SeqLock (`[addr + 0]` = 32-bit sequence counter, `[addr + 4]` = `v0`, `[addr + 8]` = `v1`)
built on `ProofLib.Arm64.Concurrent.Lib.{Ghost,Steps,SpinLock}` and
`ProofLib.Core.{MtWorld,MtInvariants,MtWpUnified}`.
-/

namespace ProofLib.Arm64.Concurrent.Lib

open Iris.BI Iris.OFE Iris.ORA Iris.UORA Iris.CMRA
open AtomSep AtomSep.MtIris
open _root_.Arm64.Process

private theorem mtProp_eq_of_bientails {Extra : Nat → Iris.GFunctor}
    {P Q : MtIPropFor Extra} (h : P ⊣⊢ Q) : P = Q := by
  cases P; cases Q
  congr 1
  funext n x
  exact propext ⟨fun hp => h.1 n x hp, fun hq => h.2 n x hq⟩

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) where
  assoc _ _ _ := mtProp_eq_of_bientails sep_assoc

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) where
  comm _ _ := mtProp_eq_of_bientails sep_comm

private theorem entails_of_ac {Extra : Nat → Iris.GFunctor}
    {P Q : MtIPropFor Extra} (h : P = Q) : P ⊢ Q :=
  h ▸ BIBase.Entails.refl _

private theorem wand_apply {Extra : Nat → Iris.GFunctor}
    {A B : MtIPropFor Extra} : iprop((A -∗ B) ∗ A) ⊢ B :=
  wand_elim (BIBase.Entails.refl _)

private theorem sep_drop_r {Extra : Nat → Iris.GFunctor}
    {A B : MtIPropFor Extra} : iprop(A ∗ B) ⊢ A :=
  Entails.trans (sep_mono (BIBase.Entails.refl A) affine) sep_emp.mp

private theorem pure_sep_elim_l {Extra : Nat → Iris.GFunctor}
    {φ : Prop} {P Q : MtIPropFor Extra} (h : φ → (P ⊢ Q)) :
    iprop(⌜φ⌝ ∗ P) ⊢ Q := by
  refine wand_elim (pure_elim' fun hp => wand_intro ?_)
  exact Entails.trans (Entails.trans sep_comm.mp sep_drop_r) (h hp)

private theorem entails_pure_sep_self {Extra : Nat → Iris.GFunctor}
    {P : MtIPropFor Extra} {φ : Prop} (h : P ⊢ iprop(⌜φ⌝)) :
    P ⊢ iprop(⌜φ⌝ ∗ P) := by
  have himp : iprop(⌜φ⌝ : MtIPropFor Extra) ⊢ iprop(P → (⌜φ⌝ ∗ P)) :=
    pure_elim' fun hp => imp_intro <|
      Entails.trans and_elim_r <|
      Entails.trans sep_emp.mpr <|
      Entails.trans sep_comm.mp <|
      sep_mono (pure_intro hp) (BIBase.Entails.refl P)
  exact Entails.trans (and_intro (Entails.trans h himp) (BIBase.Entails.refl P)) (imp_elim (BIBase.Entails.refl _))

/-! ## Section 1: SeqLock Ghost Camera (`SeqLockGhostUR`) -/

/-- Exclusive writer capability token inside `SeqLockFrag`.
- `.none`: no writer ownership (duplicable/persistent fragments).
- `.idle ver`: exclusive writer at quiescent even version `2 * ver`.
- `.writing ver v0 v1`: exclusive writer mid-write at odd phase `2 * ver + 1` with tracked
  in-memory words `(v0, v1)`. -/
public inductive SeqLockWriterTok : Type where
  | none
  | idle (ver : Nat)
  | writing (ver : Nat) (v0 v1 : BitVec 32)
  | invalid
  deriving DecidableEq

namespace SeqLockWriterTok

@[expose] public def opVal : SeqLockWriterTok → SeqLockWriterTok → SeqLockWriterTok
  | .none, y => y
  | x, .none => x
  | _, _ => .invalid

@[expose] public def coreVal : SeqLockWriterTok → SeqLockWriterTok
  | .invalid => .invalid
  | _ => .none

@[expose] public def ValidProp : SeqLockWriterTok → Prop
  | .invalid => False
  | _ => True

end SeqLockWriterTok

/-- Fragment carrier for `SeqLockGhostUR`: optional exclusive writer token, monotone phase lower
bound, and persistent set of observed quiescent `(version, v0, v1)` snapshots. -/
@[ext] public structure SeqLockFrag : Type where
  writer : SeqLockWriterTok
  lb : Nat
  snaps : (Nat × BitVec 32 × BitVec 32) → Prop

namespace SeqLockFrag

@[expose] public def opVal (x y : SeqLockFrag) : SeqLockFrag :=
  ⟨x.writer.opVal y.writer, max x.lb y.lb, fun p => x.snaps p ∨ y.snaps p⟩

@[expose] public def coreVal (x : SeqLockFrag) : SeqLockFrag :=
  ⟨x.writer.coreVal, x.lb, x.snaps⟩

@[expose] public def unitVal : SeqLockFrag :=
  ⟨.none, 0, fun _ => False⟩

@[expose] public def ValidProp (x : SeqLockFrag) : Prop :=
  x.writer.ValidProp

public instance : Iris.COFE (SI := Nat) SeqLockFrag := Iris.COFE.ofDiscrete SeqLockFrag
public instance : Iris.OFE.Discrete (SI := Nat) SeqLockFrag := ⟨fun h => h⟩
public instance (x : SeqLockFrag) : Iris.OFE.DiscreteE (SI := Nat) x := ⟨fun h => h⟩

public instance : Iris.CMRA (SI := Nat) SeqLockFrag :=
  Iris.CMRA.ofDiscreteTotal (SI := Nat)
    coreVal opVal ValidProp
    (fun x y z => by
      ext
      · simp only [opVal]; cases x.writer <;> cases y.writer <;> cases z.writer <;> rfl
      · exact (Nat.max_assoc x.lb y.lb z.lb).symm
      · simp [opVal, _root_.or_assoc])
    (fun x y => by
      ext
      · simp only [opVal]; cases x.writer <;> cases y.writer <;> rfl
      · exact Nat.max_comm x.lb y.lb
      · simp [opVal, _root_.or_comm])
    (fun x => by
      ext
      · simp only [opVal, coreVal]; cases x.writer <;> rfl
      · exact Nat.max_self x.lb
      · simp [opVal, coreVal])
    (fun x => by
      ext
      · simp only [coreVal]; cases x.writer <;> rfl
      · rfl
      · rfl)
    (fun x y h => by
      cases hx : x.writer <;> cases hy : y.writer <;>
        simp [opVal, ValidProp, SeqLockWriterTok.opVal, SeqLockWriterTok.ValidProp, hx, hy] at h ⊢)
    (fun x y => by
      refine ⟨⟨(x.writer.opVal y.writer).coreVal, y.lb, y.snaps⟩, ?_⟩
      ext
      · cases hx : x.writer <;> cases hy : y.writer <;>
          simp [opVal, coreVal, SeqLockWriterTok.opVal, SeqLockWriterTok.coreVal, hx, hy]
      · simp [opVal, coreVal]
      · simp [opVal, coreVal])

public instance : Iris.ORA.Discrete (SI := Nat) SeqLockFrag where
  discrete_valid h := h

public instance : Iris.UCMRA (SI := Nat) SeqLockFrag where
  unit := unitVal
  unit_valid := trivial
  unit_left_id {x} := by
    change opVal unitVal x = x
    ext
    · rfl
    · exact Nat.zero_max x.lb
    · simp [opVal, unitVal]
  pcore_unit := rfl
  ord_refl := fun x => ⟨unitVal, by
    change x = opVal x unitVal
    ext
    · simp only [opVal, unitVal]; cases x.writer <;> rfl
    · exact (Nat.max_zero x.lb).symm
    · simp [opVal, unitVal]⟩

public instance instCoreIdNone (lb : Nat) (snaps : (Nat × BitVec 32 × BitVec 32) → Prop) :
    CoreId (⟨.none, lb, snaps⟩ : SeqLockFrag) where
  core_id := rfl

end SeqLockFrag

/-- Authoritative SeqLock ghost state stored inside `seqLockInv`. -/
@[ext] public structure SeqLockAuthState : Type where
  phase : Nat
  curV0 : BitVec 32
  curV1 : BitVec 32
  hist : List (BitVec 32 × BitVec 32)
  deriving Inhabited

/-- View relation linking authoritative `(phase, curV0, curV1, hist)` to writer tokens,
monotone phase lower bounds, and persistent quiescent snapshot observations. -/
@[expose] public def SeqLockViewRel :
    Iris.ViewRel (DiscreteVal SeqLockAuthState) SeqLockFrag :=
  fun _ a b =>
    b.lb ≤ a.val.phase ∧
    (∀ k v0 v1, b.snaps (k, v0, v1) → a.val.hist[k]? = some (v0, v1)) ∧
    match b.writer with
    | .none => True
    | .idle v => a.val.phase = 2 * v
    | .writing v w0 w1 => a.val.phase = 2 * v + 1 ∧ a.val.curV0 = w0 ∧ a.val.curV1 = w1
    | .invalid => False

public instance instIsViewRelSeqLock : Iris.IsViewRel SeqLockViewRel :=
  Iris.IsViewRel.ofMonoInc
    (fun {n1 a1 b1 n2 a2 b2} hrel ha hb _ => by
      have ha' : a1 = a2 := ha
      subst ha'
      rcases hb with ⟨c, hbc⟩
      have heq : b1 = SeqLockFrag.opVal b2 c := hbc
      rcases hrel with ⟨hlb, hsnaps, hwt⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [heq] at hlb
        exact Nat.le_trans (Nat.le_max_left _ _) hlb
      · intro k v0 v1 hmem
        apply hsnaps k v0 v1
        rw [heq]
        exact Or.inl hmem
      · rw [heq] at hwt
        cases hw2 : b2.writer <;> cases hwc : c.writer <;>
          simp [SeqLockFrag.opVal, SeqLockWriterTok.opVal, hw2, hwc] at hwt ⊢
        · exact hwt
        · exact hwt)
    (fun _ _ b hrel => by
      rcases hrel with ⟨_, _, hwt⟩
      change b.writer.ValidProp
      cases hw : b.writer <;> simp [SeqLockWriterTok.ValidProp, hw] at hwt ⊢)
    (fun _ =>
      ⟨⟨⟨0, 0#32, 0#32, []⟩⟩, ⟨Nat.le_refl 0, fun _ _ _ h => False.elim h, trivial⟩⟩)

public instance instIsViewRelDiscreteSeqLock : Iris.IsViewRelDiscrete SeqLockViewRel where
  discrete _ _ _ h := h

/-- Single user-extensible ghost camera for `SeqLock` (`Iris.View SeqLockViewRel`). -/
public abbrev SeqLockGhostUR : Type := Iris.View SeqLockViewRel

/-- Ghost handle identifying a `SeqLock` instance. -/
public structure SeqLockHandle : Type where
  ghost : Iris.GName
  deriving DecidableEq

/-! ## Section 2: Ghost Resource Predicates & Camera Lemmas -/

section GhostResources

variable {Extra : Nat → Iris.GFunctor} [InConstG Extra SeqLockGhostUR]

private def seqLockAuthElem (st : SeqLockAuthState) : SeqLockGhostUR :=
  (●V{Iris.DFrac.own 1} ⟨st⟩ : SeqLockGhostUR)

private def seqLockFragElem (f : SeqLockFrag) : SeqLockGhostUR :=
  (◯V f : SeqLockGhostUR)

private def seqLockAuth (γ : Iris.GName) (st : SeqLockAuthState) : MtIPropFor Extra :=
  ownInG (Extra := Extra) γ (seqLockAuthElem st)

/-- Exclusive SeqLock writer capability at quiescent version `ver` (sequence counter `2 * ver`). -/
public def seqLockWriter (γ : SeqLockHandle) (ver : Nat) : MtIPropFor Extra :=
  ownInG (Extra := Extra) γ.ghost (seqLockFragElem ⟨.idle ver, 0, fun _ => False⟩)

private def seqLockWriting (γ : SeqLockHandle) (ver : Nat) (v0 v1 : BitVec 32) :
    MtIPropFor Extra :=
  ownInG (Extra := Extra) γ.ghost (seqLockFragElem ⟨.writing ver v0 v1, 0, fun _ => False⟩)

private def seqLockPhaseLb (γ : SeqLockHandle) (lb : Nat) : MtIPropFor Extra :=
  ownInG (Extra := Extra) γ.ghost (seqLockFragElem ⟨.none, lb, fun _ => False⟩)

private def seqLockSnap (γ : SeqLockHandle) (ver : Nat) (v0 v1 : BitVec 32) :
    MtIPropFor Extra :=
  ownInG (Extra := Extra) γ.ghost (seqLockFragElem ⟨.none, 0, fun p => p = (ver, v0, v1)⟩)

private instance instTimelessSeqLockAuth (γ : Iris.GName) (st : SeqLockAuthState) :
    Timeless (seqLockAuth (Extra := Extra) γ st) := by
  unfold seqLockAuth; infer_instance

public instance instTimelessSeqLockWriter (γ : SeqLockHandle) (ver : Nat) :
    Timeless (seqLockWriter (Extra := Extra) γ ver) := by
  unfold seqLockWriter; infer_instance

private instance instTimelessSeqLockWriting (γ : SeqLockHandle) (ver : Nat) (v0 v1 : BitVec 32) :
    Timeless (seqLockWriting (Extra := Extra) γ ver v0 v1) := by
  unfold seqLockWriting; infer_instance

private instance instTimelessSeqLockPhaseLb (γ : SeqLockHandle) (lb : Nat) :
    Timeless (seqLockPhaseLb (Extra := Extra) γ lb) := by
  unfold seqLockPhaseLb; infer_instance

private instance instPersistentSeqLockPhaseLb (γ : SeqLockHandle) (lb : Nat) :
    Persistent (seqLockPhaseLb (Extra := Extra) γ lb) := by
  unfold seqLockPhaseLb seqLockFragElem
  haveI : CoreId ((◯V (⟨.none, lb, fun _ => False⟩ : SeqLockFrag) : SeqLockGhostUR)) :=
    Iris.View.instCoreIdFrag
  infer_instance

private instance instTimelessSeqLockSnap (γ : SeqLockHandle) (ver : Nat) (v0 v1 : BitVec 32) :
    Timeless (seqLockSnap (Extra := Extra) γ ver v0 v1) := by
  unfold seqLockSnap; infer_instance

private instance instPersistentSeqLockSnap (γ : SeqLockHandle) (ver : Nat) (v0 v1 : BitVec 32) :
    Persistent (seqLockSnap (Extra := Extra) γ ver v0 v1) := by
  unfold seqLockSnap seqLockFragElem
  haveI : CoreId ((◯V (⟨.none, 0, fun p => p = (ver, v0, v1)⟩ : SeqLockFrag) : SeqLockGhostUR)) :=
    Iris.View.instCoreIdFrag
  infer_instance

/-- Two `seqLockWriter` tokens for the same `SeqLock` are mutually exclusive. -/
public theorem seqLockWriter_exclusive (γ : SeqLockHandle) (v1 v2 : Nat) :
    iprop(seqLockWriter (Extra := Extra) γ v1 ∗ seqLockWriter (Extra := Extra) γ v2) ⊢
      iprop(⌜False⌝) := by
  refine Entails.trans (ownInG_valid_2 γ.ghost _ _) ?_
  refine pure_elim' fun hv => pure_intro ?_
  have hv' : ✓ (◯V (SeqLockFrag.opVal ⟨.idle v1, 0, fun _ => False⟩
      ⟨.idle v2, 0, fun _ => False⟩) : SeqLockGhostUR) := hv
  rw [Iris.View.frag_valid_iff] at hv'
  rcases hv' 0 with ⟨a, _, _, hwt⟩
  exact hwt

private theorem seqLockGhost_alloc_fupd (E : CoPset) (v0 v1 : BitVec 32) :
    (iprop(emp) : MtIPropFor Extra) ⊢
      |={E, E}=> iprop(∃ γ : SeqLockHandle,
        seqLockAuth (Extra := Extra) γ.ghost ⟨0, v0, v1, [(v0, v1)]⟩ ∗
        seqLockWriter (Extra := Extra) γ 0) := by
  have hva : ✓ (seqLockAuthElem ⟨0, v0, v1, [(v0, v1)]⟩ •
      seqLockFragElem ⟨.idle 0, 0, fun _ => False⟩) := by
    rw [seqLockAuthElem, seqLockFragElem, Iris.View.auth_one_op_frag_valid_iff]
    intro _
    exact ⟨Nat.le_refl 0, fun _ _ _ h => False.elim h, rfl⟩
  refine Entails.trans (ownInG_alloc_fupd (Extra := Extra) E hva) ?_
  refine fupd_mono (exists_elim fun g => ?_)
  refine Entails.trans (ownInG_split g _ _) ?_
  exact exists_intro (Ψ := fun γ : SeqLockHandle =>
    iprop(seqLockAuth (Extra := Extra) γ.ghost ⟨0, v0, v1, [(v0, v1)]⟩ ∗
          seqLockWriter (Extra := Extra) γ 0)) ⟨g⟩

private theorem seqLockAuth_writer_eq (γ : SeqLockHandle) (st : SeqLockAuthState) (ver : Nat) :
    iprop(seqLockAuth (Extra := Extra) γ.ghost st ∗ seqLockWriter (Extra := Extra) γ ver) ⊢
      iprop(⌜st.phase = 2 * ver⌝ ∗
        seqLockAuth (Extra := Extra) γ.ghost st ∗ seqLockWriter (Extra := Extra) γ ver) := by
  refine entails_pure_sep_self ?_
  refine Entails.trans (ownInG_valid_2 γ.ghost _ _) ?_
  refine pure_elim' fun hv => pure_intro ?_
  rw [seqLockAuthElem, seqLockFragElem, Iris.View.auth_one_op_frag_valid_iff] at hv
  exact (hv 0).2.2

private theorem seqLockAuth_writing_eq (γ : SeqLockHandle) (st : SeqLockAuthState)
    (ver : Nat) (w0 w1 : BitVec 32) :
    iprop(seqLockAuth (Extra := Extra) γ.ghost st ∗
          seqLockWriting (Extra := Extra) γ ver w0 w1) ⊢
      iprop(⌜st.phase = 2 * ver + 1 ∧ st.curV0 = w0 ∧ st.curV1 = w1⌝ ∗
        seqLockAuth (Extra := Extra) γ.ghost st ∗
        seqLockWriting (Extra := Extra) γ ver w0 w1) := by
  refine entails_pure_sep_self ?_
  refine Entails.trans (ownInG_valid_2 γ.ghost _ _) ?_
  refine pure_elim' fun hv => pure_intro ?_
  rw [seqLockAuthElem, seqLockFragElem, Iris.View.auth_one_op_frag_valid_iff] at hv
  exact (hv 0).2.2

private theorem seqLockAuth_phaseLb_le (γ : SeqLockHandle) (st : SeqLockAuthState) (lb : Nat) :
    iprop(seqLockAuth (Extra := Extra) γ.ghost st ∗ seqLockPhaseLb (Extra := Extra) γ lb) ⊢
      iprop(⌜lb ≤ st.phase⌝) := by
  refine Entails.trans (ownInG_valid_2 γ.ghost _ _) ?_
  refine pure_elim' fun hv => pure_intro ?_
  rw [seqLockAuthElem, seqLockFragElem, Iris.View.auth_one_op_frag_valid_iff] at hv
  exact (hv 0).1

private theorem seqLockAuth_snap_lookup (γ : SeqLockHandle) (st : SeqLockAuthState)
    (ver : Nat) (v0 v1 : BitVec 32) :
    iprop(seqLockAuth (Extra := Extra) γ.ghost st ∗ seqLockSnap (Extra := Extra) γ ver v0 v1) ⊢
      iprop(⌜st.hist[ver]? = some (v0, v1)⌝) := by
  refine Entails.trans (ownInG_valid_2 γ.ghost _ _) ?_
  refine pure_elim' fun hv => pure_intro ?_
  rw [seqLockAuthElem, seqLockFragElem, Iris.View.auth_one_op_frag_valid_iff] at hv
  exact (hv 0).2.1 ver v0 v1 rfl

private theorem seqLockAuthElem_op_unit (st : SeqLockAuthState) :
    seqLockAuthElem st = seqLockAuthElem st • seqLockFragElem SeqLockFrag.unitVal := by
  have h1 : (seqLockFragElem SeqLockFrag.unitVal : SeqLockGhostUR) = Iris.UORA.unit := rfl
  rw [h1]
  have h2 := (Iris.ORA.comm (x := seqLockAuthElem st) (y := Iris.UORA.unit)).trans
    (Iris.UORA.unit_left_id (x := seqLockAuthElem st))
  exact h2.symm

private theorem seqLockAuth_get_phaseLb (γ : SeqLockHandle) (st : SeqLockAuthState)
    {lb : Nat} (hle : lb ≤ st.phase) :
    seqLockAuth (Extra := Extra) γ.ghost st ⊢
      |==> iprop(seqLockAuth (Extra := Extra) γ.ghost st ∗
                 seqLockPhaseLb (Extra := Extra) γ lb) := by
  have hupd : seqLockAuthElem st ~~>
      seqLockAuthElem st • seqLockFragElem ⟨.none, lb, fun _ => False⟩ := by
    have hstep :
        seqLockAuthElem st • seqLockFragElem SeqLockFrag.unitVal ~~>
        seqLockAuthElem st • seqLockFragElem ⟨.none, lb, fun _ => False⟩ := by
      unfold seqLockAuthElem seqLockFragElem
      apply Iris.View.auth_one_op_frag_update (R := SeqLockViewRel)
      intro _ bf hrel
      have hbf : SeqLockFrag.unitVal • bf = bf := Iris.UORA.unit_left_id
      rw [hbf] at hrel
      rcases hrel with ⟨hlb, hsnaps, hwt⟩
      refine ⟨?_, ?_, ?_⟩
      · exact Nat.max_le.mpr ⟨hle, hlb⟩
      · intro k v0 v1 hmem
        cases hmem with
        | inl hf => exact False.elim hf
        | inr hb => exact hsnaps k v0 v1 hb
      · exact hwt
    rwa [← seqLockAuthElem_op_unit st] at hstep
  refine Entails.trans (ownInG_update γ.ghost hupd) ?_
  exact Iris.bupd_mono (ownInG_split γ.ghost _ _)

private theorem seqLockAuth_get_snap (γ : SeqLockHandle) (st : SeqLockAuthState)
    {ver : Nat} {v0 v1 : BitVec 32} (hget : st.hist[ver]? = some (v0, v1)) :
    seqLockAuth (Extra := Extra) γ.ghost st ⊢
      |==> iprop(seqLockAuth (Extra := Extra) γ.ghost st ∗
                 seqLockSnap (Extra := Extra) γ ver v0 v1) := by
  have hupd : seqLockAuthElem st ~~>
      seqLockAuthElem st • seqLockFragElem ⟨.none, 0, fun p => p = (ver, v0, v1)⟩ := by
    have hstep :
        seqLockAuthElem st • seqLockFragElem SeqLockFrag.unitVal ~~>
        seqLockAuthElem st • seqLockFragElem ⟨.none, 0, fun p => p = (ver, v0, v1)⟩ := by
      unfold seqLockAuthElem seqLockFragElem
      apply Iris.View.auth_one_op_frag_update (R := SeqLockViewRel)
      intro _ bf hrel
      have hbf : SeqLockFrag.unitVal • bf = bf := Iris.UORA.unit_left_id
      rw [hbf] at hrel
      rcases hrel with ⟨hlb, hsnaps, hwt⟩
      refine ⟨?_, ?_, ?_⟩
      · exact Nat.max_le.mpr ⟨Nat.zero_le _, hlb⟩
      · intro k a b hmem
        cases hmem with
        | inl heq =>
          cases heq
          exact hget
        | inr hb => exact hsnaps k a b hb
      · exact hwt
    rwa [← seqLockAuthElem_op_unit st] at hstep
  refine Entails.trans (ownInG_update γ.ghost hupd) ?_
  exact Iris.bupd_mono (ownInG_split γ.ghost _ _)

private def seqLockTokPred (st : SeqLockAuthState) : SeqLockWriterTok → Prop
  | .none => True
  | .idle v => st.phase = 2 * v
  | .writing v a b => st.phase = 2 * v + 1 ∧ st.curV0 = a ∧ st.curV1 = b
  | .invalid => False

private theorem seqLockAuth_writer_update (γ : SeqLockHandle) (st st' : SeqLockAuthState)
    (wt wt' : SeqLockWriterTok)
    (hwt_ne : wt ≠ .none)
    (hphase : st.phase ≤ st'.phase)
    (hhist : ∀ (k : Nat) v0 v1, st.hist[k]? = some (v0, v1) → st'.hist[k]? = some (v0, v1))
    (htok : seqLockTokPred st wt → seqLockTokPred st' wt') :
    iprop(seqLockAuth (Extra := Extra) γ.ghost st ∗
          ownInG (Extra := Extra) (A := SeqLockGhostUR) γ.ghost
            (seqLockFragElem ⟨wt, 0, fun _ => False⟩)) ⊢
      |==> iprop(seqLockAuth (Extra := Extra) γ.ghost st' ∗
                 ownInG (Extra := Extra) (A := SeqLockGhostUR) γ.ghost
                   (seqLockFragElem ⟨wt', 0, fun _ => False⟩)) := by
  have hupd : seqLockAuthElem st • seqLockFragElem ⟨wt, 0, fun _ => False⟩ ~~>
      seqLockAuthElem st' • seqLockFragElem ⟨wt', 0, fun _ => False⟩ := by
    unfold seqLockAuthElem seqLockFragElem
    apply Iris.View.auth_one_op_frag_update (R := SeqLockViewRel)
    intro _ bf hrel
    rcases hrel with ⟨hlb, hsnaps, hwt⟩
    have hbf : bf.writer = .none := by
      change seqLockTokPred st (SeqLockWriterTok.opVal wt bf.writer) at hwt
      cases hw : wt <;> cases hbw : bf.writer <;>
        simp [hw, hbw, SeqLockWriterTok.opVal, seqLockTokPred] at hwt hwt_ne ⊢
    have hop_in : SeqLockWriterTok.opVal wt bf.writer = wt := by
      rw [hbf]; cases wt <;> rfl
    have hop_out : SeqLockWriterTok.opVal wt' bf.writer = wt' := by
      rw [hbf]; cases wt' <;> rfl
    change max 0 bf.lb ≤ st.phase at hlb
    refine ⟨Nat.le_trans hlb hphase, ?_, ?_⟩
    · intro k v0 v1 hmem
      exact hhist k v0 v1 (hsnaps k v0 v1 hmem)
    · change seqLockTokPred st (SeqLockWriterTok.opVal wt bf.writer) at hwt
      rw [hop_in] at hwt
      change seqLockTokPred st' (SeqLockWriterTok.opVal wt' bf.writer)
      rw [hop_out]
      exact htok hwt
  exact ownInG_update_2_split γ.ghost hupd

private theorem seqLockAuth_start_write (γ : SeqLockHandle) (st : SeqLockAuthState) (ver : Nat) :
    iprop(seqLockAuth (Extra := Extra) γ.ghost st ∗ seqLockWriter (Extra := Extra) γ ver) ⊢
      |==> iprop(seqLockAuth (Extra := Extra) γ.ghost { st with phase := 2 * ver + 1 } ∗
                 seqLockWriting (Extra := Extra) γ ver st.curV0 st.curV1) := by
  refine Entails.trans (seqLockAuth_writer_eq γ st ver) (pure_sep_elim_l fun hph => ?_)
  exact seqLockAuth_writer_update γ st { st with phase := 2 * ver + 1 }
    (.idle ver) (.writing ver st.curV0 st.curV1) (fun h => by cases h) (by dsimp only; omega)
    (fun _ _ _ h => h) (fun _ => ⟨rfl, rfl, rfl⟩)

private theorem seqLockAuth_write_words (γ : SeqLockHandle) (st : SeqLockAuthState)
    (ver : Nat) (w0 w1 w0' w1' : BitVec 32) :
    iprop(seqLockAuth (Extra := Extra) γ.ghost st ∗
          seqLockWriting (Extra := Extra) γ ver w0 w1) ⊢
      |==> iprop(seqLockAuth (Extra := Extra) γ.ghost { st with curV0 := w0', curV1 := w1' } ∗
                 seqLockWriting (Extra := Extra) γ ver w0' w1') :=
  seqLockAuth_writer_update γ st { st with curV0 := w0', curV1 := w1' }
    (.writing ver w0 w1) (.writing ver w0' w1') (fun h => by cases h) (Nat.le_refl _)
    (fun _ _ _ h => h) (fun h => ⟨h.1, rfl, rfl⟩)

private theorem seqLockAuth_finish_write (γ : SeqLockHandle) (st : SeqLockAuthState)
    (ver : Nat) (w0 w1 : BitVec 32) :
    iprop(seqLockAuth (Extra := Extra) γ.ghost st ∗
          seqLockWriting (Extra := Extra) γ ver w0 w1) ⊢
      |==> iprop(seqLockAuth (Extra := Extra) γ.ghost
                   ⟨2 * (ver + 1), w0, w1, st.hist ++ [(w0, w1)]⟩ ∗
                 seqLockWriter (Extra := Extra) γ (ver + 1)) := by
  refine Entails.trans (seqLockAuth_writing_eq γ st ver w0 w1) (pure_sep_elim_l fun ⟨hph, _, _⟩ => ?_)
  exact seqLockAuth_writer_update γ st ⟨2 * (ver + 1), w0, w1, st.hist ++ [(w0, w1)]⟩
    (.writing ver w0 w1) (.idle (ver + 1)) (fun h => by cases h) (by dsimp only; omega)
    (fun k v0 v1 hget => by
      match Nat.lt_or_ge k st.hist.length with
      | .inl hlt => rw [List.getElem?_append_left hlt]; exact hget
      | .inr hge => rw [List.getElem?_eq_none hge] at hget; cases hget)
    (fun _ => rfl)

end GhostResources

/-! ## Section 3: SeqLock Invariant, Handle Predicate, and Allocation -/

section Invariant

variable {Extra : Nat → Iris.GFunctor} [InConstG Extra SeqLockGhostUR]

private def seqLockInvCore (γ : SeqLockHandle) (addr : BitVec 64) (st : SeqLockAuthState) :
    MtIPropFor Extra :=
  iprop(⌜addr.toNat % 4 = 0 ∧
         st.phase < 2 ^ 32 ∧
         st.hist.length = st.phase / 2 + 1 ∧
         (st.phase % 2 = 0 → st.hist[st.phase / 2]? = some (st.curV0, st.curV1))⌝ ∗
        ptsTo32 (Extra := Extra) addr (.own 1) (BitVec.ofNat 32 st.phase) ∗
        ptsTo32 (Extra := Extra) (addr + 4#64) (.own 1) st.curV0 ∗
        ptsTo32 (Extra := Extra) (addr + 8#64) (.own 1) st.curV1 ∗
        seqLockAuth (Extra := Extra) γ.ghost st)

private instance instTimelessSeqLockInvCore (γ : SeqLockHandle) (addr : BitVec 64)
    (st : SeqLockAuthState) :
    Timeless (seqLockInvCore (Extra := Extra) γ addr st) := by
  unfold seqLockInvCore; infer_instance

/-- SeqLock invariant tying the 12-byte memory region (`[addr]`, `[addr+4]`, `[addr+8]`),
authoritative ghost history `seqLockAuth`, and the persistent payload invariant `P` when quiescent
(`phase % 2 = 0`). Supports arbitrary (possibly non-timeless) `P`. -/
public def seqLockInv (γ : SeqLockHandle) (addr : BitVec 64)
    (P : BitVec 32 → BitVec 32 → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(∃ st : SeqLockAuthState,
    seqLockInvCore (Extra := Extra) γ addr st ∗
    (if st.phase % 2 = 0 then P st.curV0 st.curV1 else emp))

/-- Persistent handle witnessing a SeqLock at `addr` in namespace `N` protecting `P`. -/
public def isSeqLock (N : AtomSep.MtIris.Namespace) (γ : SeqLockHandle) (addr : BitVec 64)
    (P : BitVec 32 → BitVec 32 → MtIPropFor Extra) : MtIPropFor Extra :=
  inv N.mask (seqLockInv (Extra := Extra) γ addr P)

public instance instPersistentIsSeqLock (N : AtomSep.MtIris.Namespace) (γ : SeqLockHandle) (addr : BitVec 64)
    (P : BitVec 32 → BitVec 32 → MtIPropFor Extra) :
    Persistent (isSeqLock (Extra := Extra) N γ addr P) := by
  unfold isSeqLock; infer_instance

/-- Pure view-shift allocation of a `SeqLock` from an initialized 12-byte region (`[addr] = 0`,
`[addr + 4] = v0`, `[addr + 8] = v1`) and `P v0 v1`. Supports arbitrary (possibly non-timeless) `P`. -/
public theorem seqLock_alloc (N : AtomSep.MtIris.Namespace) (E : CoPset) {addr : BitVec 64}
    (P : BitVec 32 → BitVec 32 → MtIPropFor Extra) {v0 v1 : BitVec 32}
    (haddr : addr.toNat % 4 = 0) :
    iprop(ptsTo32 (Extra := Extra) addr (.own 1) 0#32 ∗
          ptsTo32 (Extra := Extra) (addr + 4#64) (.own 1) v0 ∗
          ptsTo32 (Extra := Extra) (addr + 8#64) (.own 1) v1 ∗
          P v0 v1) ⊢
      |={E, E}=> iprop(∃ γ : SeqLockHandle,
        isSeqLock (Extra := Extra) N γ addr P ∗ seqLockWriter (Extra := Extra) γ 0) := by
  refine fupd_step (seqLockGhost_alloc_fupd (Extra := Extra) E v0 v1)
    (hsplit := Entails.trans sep_emp.mpr sep_comm.mp) ?_
  refine Entails.trans sep_exists_right.mp ?_
  refine exists_elim fun γ => ?_
  have hinv : iprop(seqLockInv (Extra := Extra) γ addr P) ⊢
      |={E, E}=> isSeqLock (Extra := Extra) N γ addr P :=
    Entails.trans later_intro (inv_alloc_ns N E _)
  refine fupd_step hinv (hsplit := ?_)
    (hcont := Entails.trans (exists_intro (Ψ := fun γ : SeqLockHandle =>
      iprop(isSeqLock (Extra := Extra) N γ addr P ∗ seqLockWriter (Extra := Extra) γ 0)) γ)
      fupd_intro)
  refine Entails.trans ?_ (sep_mono (exists_intro (Ψ := fun st : SeqLockAuthState =>
    iprop(seqLockInvCore (Extra := Extra) γ addr st ∗
          (if st.phase % 2 = 0 then P st.curV0 st.curV1 else emp)))
    ⟨0, v0, v1, [(v0, v1)]⟩) (BIBase.Entails.refl _))
  unfold seqLockInvCore
  simp only [Nat.zero_mod, ↓reduceIte]
  have hpure : addr.toNat % 4 = 0 ∧ (0 : Nat) < 2 ^ 32 ∧
      ([(v0, v1)] : List (BitVec 32 × BitVec 32)).length = 0 / 2 + 1 ∧
      (True → ([(v0, v1)] : List (BitVec 32 × BitVec 32))[0 / 2]? = some (v0, v1)) :=
    ⟨haddr, by decide, rfl, fun _ => rfl⟩
  refine Entails.trans ?_
    (sep_mono (sep_mono (Entails.trans sep_emp.mpr
      (Entails.trans sep_comm.mp (sep_mono (pure_intro hpure) (BIBase.Entails.refl _))))
      (BIBase.Entails.refl _)) (BIBase.Entails.refl _))
  exact entails_of_ac (by ac_rfl)

private theorem seqLockInv_open_later (E : CoPset) (γ : SeqLockHandle) (addr : BitVec 64)
    (P : BitVec 32 → BitVec 32 → MtIPropFor Extra) :
    iprop(▷ seqLockInv (Extra := Extra) γ addr P) ⊢
      |={E, E}=> iprop(∃ st : SeqLockAuthState,
        seqLockInvCore (Extra := Extra) γ addr st ∗
        ▷ (if st.phase % 2 = 0 then P st.curV0 st.curV1 else emp)) := by
  refine Entails.trans later_exists_except0 ?_
  refine Entails.trans (except0_mono (exists_elim fun st => ?_)) except0_fupd_elim
  refine Entails.trans later_sep.mp ?_
  refine Entails.trans (sep_mono (fupd_timeless (E := E)) (BIBase.Entails.refl _)) ?_
  refine Entails.trans fupd_frame_r ?_
  exact fupd_mono (exists_intro (Ψ := fun st : SeqLockAuthState =>
    iprop(seqLockInvCore (Extra := Extra) γ addr st ∗
          ▷ (if st.phase % 2 = 0 then P st.curV0 st.curV1 else emp))) st)

private theorem seqLockInv_close_later (γ : SeqLockHandle) (addr : BitVec 64)
    (P : BitVec 32 → BitVec 32 → MtIPropFor Extra) (st : SeqLockAuthState) :
    iprop(seqLockInvCore (Extra := Extra) γ addr st ∗
          ▷ (if st.phase % 2 = 0 then P st.curV0 st.curV1 else emp)) ⊢
      iprop(▷ seqLockInv (Extra := Extra) γ addr P) := by
  refine Entails.trans (sep_mono later_intro (BIBase.Entails.refl _)) ?_
  refine Entails.trans later_sep.mpr ?_
  exact later_mono (exists_intro (Ψ := fun st : SeqLockAuthState =>
    iprop(seqLockInvCore (Extra := Extra) γ addr st ∗
          (if st.phase % 2 = 0 then P st.curV0 st.curV1 else emp))) st)

private theorem seqLockInv_close_later_raw (γ : SeqLockHandle) (addr : BitVec 64)
    (P : BitVec 32 → BitVec 32 → MtIPropFor Extra) (st : SeqLockAuthState)
    (haddr : addr.toNat % 4 = 0) (hphase : st.phase < 2 ^ 32)
    (hlen : st.hist.length = st.phase / 2 + 1)
    (hhist : st.phase % 2 = 0 → st.hist[st.phase / 2]? = some (st.curV0, st.curV1)) :
    iprop(ptsTo32 (Extra := Extra) addr (.own 1) (BitVec.ofNat 32 st.phase) ∗
          ptsTo32 (Extra := Extra) (addr + 4#64) (.own 1) st.curV0 ∗
          ptsTo32 (Extra := Extra) (addr + 8#64) (.own 1) st.curV1 ∗
          seqLockAuth (Extra := Extra) γ.ghost st ∗
          ▷ (if st.phase % 2 = 0 then P st.curV0 st.curV1 else emp)) ⊢
      iprop(▷ seqLockInv (Extra := Extra) γ addr P) := by
  refine Entails.trans ?_ (seqLockInv_close_later γ addr P st)
  unfold seqLockInvCore
  refine Entails.trans (entails_of_ac (Q := iprop(
      (ptsTo32 addr (.own 1) (BitVec.ofNat 32 st.phase) ∗
       ptsTo32 (addr + 4#64) (.own 1) st.curV0 ∗
       ptsTo32 (addr + 8#64) (.own 1) st.curV1 ∗
       seqLockAuth γ.ghost st) ∗
      ▷ (if st.phase % 2 = 0 then P st.curV0 st.curV1 else emp))) (by ac_rfl)) ?_
  refine sep_mono ?_ (BIBase.Entails.refl _)
  exact Entails.trans sep_emp.mpr
    (Entails.trans sep_comm.mp
      (sep_mono (pure_intro ⟨haddr, hphase, hlen, hhist⟩) (BIBase.Entails.refl _)))

private theorem seqLockInv_close_raw (γ : SeqLockHandle) (addr : BitVec 64)
    (P : BitVec 32 → BitVec 32 → MtIPropFor Extra) (st : SeqLockAuthState)
    (haddr : addr.toNat % 4 = 0) (hphase : st.phase < 2 ^ 32)
    (hlen : st.hist.length = st.phase / 2 + 1)
    (hhist : st.phase % 2 = 0 → st.hist[st.phase / 2]? = some (st.curV0, st.curV1)) :
    iprop(ptsTo32 (Extra := Extra) addr (.own 1) (BitVec.ofNat 32 st.phase) ∗
          ptsTo32 (Extra := Extra) (addr + 4#64) (.own 1) st.curV0 ∗
          ptsTo32 (Extra := Extra) (addr + 8#64) (.own 1) st.curV1 ∗
          seqLockAuth (Extra := Extra) γ.ghost st ∗
          (if st.phase % 2 = 0 then P st.curV0 st.curV1 else emp)) ⊢
      seqLockInv (Extra := Extra) γ addr P := by
  refine Entails.trans ?_ (exists_intro (Ψ := fun st : SeqLockAuthState =>
    iprop(seqLockInvCore (Extra := Extra) γ addr st ∗
          (if st.phase % 2 = 0 then P st.curV0 st.curV1 else emp))) st)
  unfold seqLockInvCore
  refine Entails.trans (entails_of_ac (Q := iprop(
      (ptsTo32 addr (.own 1) (BitVec.ofNat 32 st.phase) ∗
       ptsTo32 (addr + 4#64) (.own 1) st.curV0 ∗
       ptsTo32 (addr + 8#64) (.own 1) st.curV1 ∗
       seqLockAuth γ.ghost st) ∗
      (if st.phase % 2 = 0 then P st.curV0 st.curV1 else emp))) (by ac_rfl)) ?_
  refine sep_mono ?_ (BIBase.Entails.refl _)
  exact Entails.trans sep_emp.mpr
    (Entails.trans sep_comm.mp
      (sep_mono (pure_intro ⟨haddr, hphase, hlen, hhist⟩) (BIBase.Entails.refl _)))

private theorem wpModeStop_step_seqLockInv
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {pc : BitVec 64}
    (γ : SeqLockHandle) (addr : BitVec 64)
    (P : BitVec 32 → BitVec 32 → MtIPropFor Extra)
    {P0 R : MtIPropFor Extra}
    (hsub : N.mask ⊆ E)
    (hsplit : P0 ⊢ iprop(isSeqLock (Extra := Extra) N γ addr P ∗ R))
    (hbody : ∀ st : SeqLockAuthState,
      addr.toNat % 4 = 0 → st.phase < 2 ^ 32 → st.hist.length = st.phase / 2 + 1 →
      (st.phase % 2 = 0 → st.hist[st.phase / 2]? = some (st.curV0, st.curV1)) →
      iprop(ptsTo32 (Extra := Extra) addr (.own 1) (BitVec.ofNat 32 st.phase) ∗
            ptsTo32 (Extra := Extra) (addr + 4#64) (.own 1) st.curV0 ∗
            ptsTo32 (Extra := Extra) (addr + 8#64) (.own 1) st.curV1 ∗
            seqLockAuth (Extra := Extra) γ.ghost st ∗
            ▷ (if st.phase % 2 = 0 then P st.curV0 st.curV1 else emp) ∗ R) ⊢
        wpOneStepModeStop m prog stop (wpModeStop m prog stop) tid (E \ N.mask) pc
          (fun tn => iprop(|={E \ N.mask, E \ N.mask}=>
            (▷ seqLockInv (Extra := Extra) γ addr P ∗
             threadContOf m (wpModeStop m prog stop) tid E tn)))) :
    P0 ⊢ wpModeStop m prog stop tid E pc := by
  refine wpModeStop_step_inv hsub hsplit ?_
  refine Entails.trans (sep_mono (seqLockInv_open_later (E \ N.mask) γ addr P) (BIBase.Entails.refl R)) ?_
  refine Entails.trans fupd_frame_r ?_
  refine Entails.trans ?_ fupd_wpOneStepModeStop
  refine fupd_mono ?_
  refine Entails.trans sep_exists_right.mp ?_
  refine exists_elim fun st => ?_
  unfold seqLockInvCore
  refine Entails.trans (entails_of_ac (Q := iprop(
      ⌜addr.toNat % 4 = 0 ∧ st.phase < 2 ^ 32 ∧ st.hist.length = st.phase / 2 + 1 ∧
       (st.phase % 2 = 0 → st.hist[st.phase / 2]? = some (st.curV0, st.curV1))⌝ ∗
      (ptsTo32 addr (.own 1) (BitVec.ofNat 32 st.phase) ∗
       ptsTo32 (addr + 4#64) (.own 1) st.curV0 ∗
       ptsTo32 (addr + 8#64) (.own 1) st.curV1 ∗
       seqLockAuth γ.ghost st ∗
       ▷ (if st.phase % 2 = 0 then P st.curV0 st.curV1 else emp) ∗ R))) (by ac_rfl)) ?_
  exact pure_sep_elim_l fun ⟨haddr, hphase, hlen, hhist⟩ => hbody st haddr hphase hlen hhist

private theorem wpStop_step_seqLockInv_lc
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {pc : BitVec 64}
    (γ : SeqLockHandle) (addr : BitVec 64)
    (P : BitVec 32 → BitVec 32 → MtIPropFor Extra)
    {P0 R : MtIPropFor Extra}
    (hsub : N.mask ⊆ E)
    (hsplit : P0 ⊢ iprop(isSeqLock (Extra := Extra) N γ addr P ∗ (£ 1 : MtIPropFor Extra) ∗ R))
    (hbody : ∀ st : SeqLockAuthState,
      addr.toNat % 4 = 0 → st.phase < 2 ^ 32 → st.hist.length = st.phase / 2 + 1 →
      (st.phase % 2 = 0 → st.hist[st.phase / 2]? = some (st.curV0, st.curV1)) →
      iprop(ptsTo32 (Extra := Extra) addr (.own 1) (BitVec.ofNat 32 st.phase) ∗
            ptsTo32 (Extra := Extra) (addr + 4#64) (.own 1) st.curV0 ∗
            ptsTo32 (Extra := Extra) (addr + 8#64) (.own 1) st.curV1 ∗
            seqLockAuth (Extra := Extra) γ.ghost st ∗
            (if st.phase % 2 = 0 then P st.curV0 st.curV1 else emp) ∗ R) ⊢
        wpOneStepModeStop .div prog stop (wpStop prog stop) tid (E \ N.mask) pc
          (fun tn => iprop(|={E \ N.mask, E \ N.mask}=>
            (seqLockInv (Extra := Extra) γ addr P ∗
             threadContOf .div (wpStop prog stop) tid E tn)))) :
    P0 ⊢ wpStop prog stop tid E pc := by
  refine wpStop_step_inv_lc hsub hsplit ?_
  unfold seqLockInv
  refine Entails.trans sep_exists_right.mp ?_
  refine exists_elim fun st => ?_
  unfold seqLockInvCore
  refine Entails.trans (entails_of_ac (Q := iprop(
      ⌜addr.toNat % 4 = 0 ∧ st.phase < 2 ^ 32 ∧ st.hist.length = st.phase / 2 + 1 ∧
       (st.phase % 2 = 0 → st.hist[st.phase / 2]? = some (st.curV0, st.curV1))⌝ ∗
      (ptsTo32 addr (.own 1) (BitVec.ofNat 32 st.phase) ∗
       ptsTo32 (addr + 4#64) (.own 1) st.curV0 ∗
       ptsTo32 (addr + 8#64) (.own 1) st.curV1 ∗
       seqLockAuth γ.ghost st ∗
       (if st.phase % 2 = 0 then P st.curV0 st.curV1 else emp) ∗ R))) (by ac_rfl)) ?_
  exact pure_sep_elim_l fun ⟨haddr, hphase, hlen, hhist⟩ => hbody st haddr hphase hlen hhist

end Invariant

/-! ## Section 2: AArch64 Machine-Code Sequences -/

/-- AArch64 SeqLock initializer (`X0 = addr`, `W1 = v0`, `W2 = v1`):
```asm
str  w1, [x0, #4]
str  w2, [x0, #8]
stlr wzr, [x0]
ret
```
Preserves all registers identically and returns to `X30`. -/
@[expose] public def seqLockNewWords : List (BitVec 32) :=
  [ 0xB9000401#32  -- +0x00: str  w1, [x0, #4]
  , 0xB9000802#32  -- +0x04: str  w2, [x0, #8]
  , 0x889FFC1F#32  -- +0x08: stlr wzr, [x0]
  , 0xD65F03C0#32  -- +0x0c: ret
  ]

/-- AArch64 SeqLock exclusive writer (`X0 = addr`, `W1 = v0'`, `W2 = v1'`):
```asm
ldr  w3, [x0, #0]
add  w3, w3, #1
stlr w3, [x0]
str  w1, [x0, #4]
str  w2, [x0, #8]
add  w3, w3, #1
stlr w3, [x0]
ret
```
Clobbers only `W3`, preserving `X0`, `X1`, `X2`, and all callee-saved registers. -/
@[expose] public def seqLockWriteWords : List (BitVec 32) :=
  [ 0xB9400003#32  -- +0x00: ldr  w3, [x0, #0]
  , 0x11000463#32  -- +0x04: add  w3, w3, #1
  , 0x889FFC03#32  -- +0x08: stlr w3, [x0]
  , 0xB9000401#32  -- +0x0c: str  w1, [x0, #4]
  , 0xB9000802#32  -- +0x10: str  w2, [x0, #8]
  , 0x11000463#32  -- +0x14: add  w3, w3, #1
  , 0x889FFC03#32  -- +0x18: stlr w3, [x0]
  , 0xD65F03C0#32  -- +0x1c: ret
  ]

/-- AArch64 SeqLock lock-free optimistic reader (`X0 = addr`; returns `(v0, v1)` in `(W0, W1)`):
```asm
loop:
  ldar w1, [x0]
  tbnz w1, #0, loop
  ldr  w2, [x0, #4]
  ldr  w3, [x0, #8]
  ldar w4, [x0]
  sub  w4, w1, w4
  cbnz w4, loop
  mov  w0, w2
  mov  w1, w3
  ret
```
Preserves all callee-saved registers (`PreservesCalleeRegs`). -/
@[expose] public def seqLockReadWords : List (BitVec 32) :=
  [ 0x88DFFC01#32  -- +0x00: ldar w1, [x0]
  , 0x3707FFE1#32  -- +0x04: tbnz w1, #0, #-4
  , 0xB9400402#32  -- +0x08: ldr  w2, [x0, #4]
  , 0xB9400803#32  -- +0x0c: ldr  w3, [x0, #8]
  , 0x88DFFC04#32  -- +0x10: ldar w4, [x0]
  , 0x4B040024#32  -- +0x14: sub  w4, w1, w4
  , 0x35FFFF44#32  -- +0x18: cbnz w4, #-24
  , 0x2A0203E0#32  -- +0x1c: mov  w0, w2
  , 0x2A0303E1#32  -- +0x20: mov  w1, w3
  , 0xD65F03C0#32  -- +0x24: ret
  ]

section DecodeChecks

end DecodeChecks

/-! ## Section 5: Pure-Instruction Evaluation & Register Helpers -/

section PureEvalHelpers

private theorem eval_ret (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xD65F03C0#32 rb = some (rb.x30, rb) := by
  have hdec : Arm64.decode 0xD65F03C0#32 = some (.ret .x30) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?,
    MachineRegs.readReg64, MachineRegs.readGpr]

private theorem eval_add_w3_1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x11000463#32 rb =
      some (pc + 4#64, rb.writeReg .W32 .x3 ((rb.x3.truncate 32 + 1#32).zeroExtend 64)) := by
  have hdec : Arm64.decode 0x11000463#32 = some (.addSubImm .W32 .ADD .x3 .x3 1#12 false) := by
    decide
  simp only [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?,
    AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
    MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64, MachineRegs.readGpr,
    MachineRegs.writeReg, MachineRegs.writeReg64, Bool.false_eq_true, ↓reduceIte]
  congr 3
  bv_omega

private theorem eval_tbnz_w1_0_neg4 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x3707FFE1#32 rb =
      some (if (rb.x1.truncate 32).getLsbD 0 then pc + (-4#64) else pc + 4#64, rb) := by
  have hdec : Arm64.decode 0x3707FFE1#32 = some (.tbz .W32 true .x1 0 (-4#64)) := by decide
  simp only [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?, ↓reduceIte]
  have hbit : (rb.readReg64 .x1).getLsbD 0 = (rb.x1.truncate 32).getLsbD 0 := by
    simp [MachineRegs.readReg64, MachineRegs.readGpr]
  rw [hbit]
  cases (rb.x1.truncate 32).getLsbD 0 <;> rfl

private theorem eval_sub_w4_w1_w4 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x4B040024#32 rb =
      some (pc + 4#64,
        rb.writeReg .W32 .x4 ((rb.x1.truncate 32 - rb.x4.truncate 32).zeroExtend 64)) := by
  have hdec : Arm64.decode 0x4B040024#32 =
      some (.addSubShift .W32 .SUB .x4 .x1 .x4 .LSL 0) := by decide
  simp only [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?,
    AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
    Arm64.shiftVal, Arm64.shift32, MachineRegs.readReg, MachineRegs.readReg32,
    MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64,
    ↓reduceIte]
  congr 3
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  bv_omega

private theorem eval_cbnz_w4_neg24 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x35FFFF44#32 rb =
      some (if rb.x4.truncate 32 ≠ 0#32 then pc + (-24#64) else pc + 4#64, rb) := by
  have hdec : Arm64.decode 0x35FFFF44#32 = some (.cbz .W32 true .x4 (-24#64)) := by decide
  simp only [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?,
    MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64, MachineRegs.readGpr,
    ↓reduceIte]
  have hiff : (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x4) == 0#64) = true ↔
      rb.x4.truncate 32 = 0#32 := by
    rw [beq_iff_eq]
    constructor <;> intro h <;> bv_omega
  by_cases h : rb.x4.truncate 32 = 0#32
  · simp [h]
  · have hb : (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x4) == 0#64) = false := by
      cases hval : (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x4) == 0#64)
      · rfl
      · exact False.elim (h (hiff.mp hval))
    simp [h, hb]

private theorem eval_mov_w0_w2 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x2A0203E0#32 rb =
      some (pc + 4#64, rb.writeReg .W32 .x0 ((rb.x2.truncate 32).zeroExtend 64)) := by
  have hdec : Arm64.decode 0x2A0203E0#32 =
      some (.logicalShift .W32 .ORR .x0 .xzr .x2 .LSL 0) := by decide
  simp only [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?,
    AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure, AtomSep.applyOptPState,
    Arm64.shiftVal, Arm64.shift32, MachineRegs.readReg, MachineRegs.readReg32,
    MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64,
    Bool.false_eq_true, ↓reduceIte]
  congr 3
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, BitVec.shiftLeft_zero]
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or]
  bv_omega

private theorem eval_mov_w1_w3 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x2A0303E1#32 rb =
      some (pc + 4#64, rb.writeReg .W32 .x1 ((rb.x3.truncate 32).zeroExtend 64)) := by
  have hdec : Arm64.decode 0x2A0303E1#32 =
      some (.logicalShift .W32 .ORR .x1 .xzr .x3 .LSL 0) := by decide
  simp only [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?,
    AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure, AtomSep.applyOptPState,
    Arm64.shiftVal, Arm64.shift32, MachineRegs.readReg, MachineRegs.readReg32,
    MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64,
    Bool.false_eq_true, ↓reduceIte]
  congr 3
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, BitVec.shiftLeft_zero]
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or]
  bv_omega

private theorem preservesCalleeRegs_writeReg_x0 (rb : MachineRegs) (v : BitVec 64) :
    PreservesCalleeRegs rb (rb.writeReg .W32 .x0 v) := by
  simp [PreservesCalleeRegs, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem preservesCalleeRegs_writeReg_x1 (rb : MachineRegs) (v : BitVec 64) :
    PreservesCalleeRegs rb (rb.writeReg .W32 .x1 v) := by
  simp [PreservesCalleeRegs, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem preservesCalleeRegs_writeReg_x2 (rb : MachineRegs) (v : BitVec 64) :
    PreservesCalleeRegs rb (rb.writeReg .W32 .x2 v) := by
  simp [PreservesCalleeRegs, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem preservesCalleeRegs_writeReg_x3 (rb : MachineRegs) (v : BitVec 64) :
    PreservesCalleeRegs rb (rb.writeReg .W32 .x3 v) := by
  simp [PreservesCalleeRegs, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem preservesCalleeRegs_writeReg_x4 (rb : MachineRegs) (v : BitVec 64) :
    PreservesCalleeRegs rb (rb.writeReg .W32 .x4 v) := by
  simp [PreservesCalleeRegs, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem pers_dup {Extra : Nat → Iris.GFunctor} (Q : MtIPropFor Extra) [Persistent Q] :
    Q ⊢ iprop(Q ∗ Q) :=
  persistent_sep_dup.mp

private theorem codeWords_extract {Extra : Nat → Iris.GFunctor}
    {pc addr : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32}
    (i : Nat) (hget : ws[i]? = some w) (haddr : addr = pc + BitVec.ofNat 64 (4 * i)) :
    codeWords (Extra := Extra) pc ws ⊢ iprop(codeWord (Extra := Extra) addr w ∗ codeWords pc ws) :=
  Entails.trans (pers_dup (codeWords pc ws))
    (sep_mono (codeWords_lookup i hget haddr) (BIBase.Entails.refl _))

end PureEvalHelpers

/-! ## Section 6: SeqLock Initialization (`seqLock_new`) -/

section NewSpec

variable {Extra : Nat → Iris.GFunctor} [InConstG Extra SeqLockGhostUR]

/-- Mode-polymorphic (`m : WpMode`, both `.tot` and `.div`) specification of `seqLockNewWords`:
initializes `[addr + 4] := w1`, `[addr + 8] := w2`, `[addr] := 0`, allocates
`isSeqLock N γ addr P ∗ seqLockWriter γ 0`, and returns to `rb.x30` with `rb` preserved
identically. Supports arbitrary (possibly non-timeless) `P`. -/
public theorem seqLock_new
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {addr newPc : BitVec 64} {oldSeq old0 old1 v0 v1 : BitVec 32}
    {P : BitVec 32 → BitVec 32 → MtIPropFor Extra}
    {rb : MachineRegs} {r : ExclRes}
    (halign : newPc.toNat % 4 = 0)
    (haddr : addr.toNat % 4 = 0)
    (hx0 : rb.x0 = addr)
    (hw1 : rb.x1.truncate 32 = v0)
    (hw2 : rb.x2.truncate 32 = v1) :
    iprop(codeWords (Extra := Extra) newPc seqLockNewWords ∗
          erasedTrace ∗
          regsOwnAt tid rb ∗
          exclMonAt tid r ∗
          ptsTo32 addr (.own 1) oldSeq ∗
          ptsTo32 (addr + 4#64) (.own 1) old0 ∗
          ptsTo32 (addr + 8#64) (.own 1) old1 ∗
          P v0 v1 ∗
          (∀ γ : SeqLockHandle,
            isSeqLock N γ addr P -∗
            seqLockWriter γ 0 -∗
            regsOwnAt tid rb -∗
            exclMonAt tid none -∗
            wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E newPc := by
  let K : MtIPropFor Extra := iprop(∀ γ : SeqLockHandle,
    isSeqLock N γ addr P -∗ seqLockWriter γ 0 -∗
    regsOwnAt tid rb -∗ exclMonAt tid none -∗ wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWords (Extra := Extra) newPc seqLockNewWords ∗ erasedTrace ∗
    regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo32 addr (.own 1) oldSeq ∗
    ptsTo32 (addr + 4#64) (.own 1) old0 ∗ ptsTo32 (addr + 8#64) (.own 1) old1 ∗
    P v0 v1 ∗ K) ⊢ _
  have hpc4 : (newPc + 4#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hpc8 : (newPc + 8#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hpc12 : (newPc + 12#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hcw0 : codeWords (Extra := Extra) newPc seqLockNewWords ⊢
      iprop(codeWord newPc 0xB9000401#32 ∗ codeWords newPc seqLockNewWords) :=
    codeWords_extract 0 rfl (by bv_omega)
  have hcw1 : codeWords (Extra := Extra) newPc seqLockNewWords ⊢
      iprop(codeWord (newPc + 4#64) 0xB9000802#32 ∗ codeWords newPc seqLockNewWords) :=
    codeWords_extract 1 rfl (by bv_omega)
  have hcw2 : codeWords (Extra := Extra) newPc seqLockNewWords ⊢
      iprop(codeWord (newPc + 8#64) 0x889FFC1F#32 ∗ codeWords newPc seqLockNewWords) :=
    codeWords_extract 2 rfl (by bv_omega)
  have hcw3 : codeWords (Extra := Extra) newPc seqLockNewWords ⊢
      iprop(codeWord (newPc + 12#64) 0xD65F03C0#32 ∗ codeWords newPc seqLockNewWords) :=
    codeWords_extract 3 rfl (by bv_omega)
  have hread0 : rb.readReg64 .x0 = addr := by
    simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx0
  have hrw1 : (rb.readReg64 .x1).truncate 32 = v0 := by
    simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hw1
  have hrw2 : (rb.readReg64 .x2).truncate 32 = v1 := by
    simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hw2
  -- Step 0 (+0x00): STR W1, [X0, #4]
  refine wpModeStop_step_run
    (wpOneStep_str32 (old := old0) (r := r) halign (by decide : Arm64.decode 0xB9000401#32 = some (.str .W32 .x1 (.Offset .x0 4#64))) (by decide) (by rw [hread0]))
    (R := iprop(codeWords (Extra := Extra) newPc seqLockNewWords ∗ erasedTrace ∗
      ptsTo32 addr (.own 1) oldSeq ∗ ptsTo32 (addr + 8#64) (.own 1) old1 ∗ P v0 v1 ∗ K))
    (hsplit := by
      refine Entails.trans (sep_mono hcw0 (sep_mono (pers_dup erasedTrace) (BIBase.Entails.refl _))) ?_
      exact entails_of_ac (by ac_rfl))
    (hcont := ?_)
  rw [hrw1]
  -- Step 1 (+0x04): STR W2, [X0, #8]
  refine wpModeStop_step_run
    (wpOneStep_str32 (old := old1) (r := none) hpc4 (by decide : Arm64.decode 0xB9000802#32 = some (.str .W32 .x2 (.Offset .x0 8#64))) (by decide) (by rw [hread0]))
    (R := iprop(codeWords (Extra := Extra) newPc seqLockNewWords ∗ erasedTrace ∗
      ptsTo32 addr (.own 1) oldSeq ∗ ptsTo32 (addr + 4#64) (.own 1) v0 ∗ P v0 v1 ∗ K))
    (hsplit := by
      refine Entails.trans (entails_of_ac (Q := iprop(codeWords newPc seqLockNewWords ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ ptsTo32 (addr + 4#64) (.own 1) v0 ∗ exclMonAt tid none ∗
        ptsTo32 addr (.own 1) oldSeq ∗ ptsTo32 (addr + 8#64) (.own 1) old1 ∗ P v0 v1 ∗ K)) (by ac_rfl)) ?_
      refine Entails.trans (sep_mono hcw1 (sep_mono (pers_dup erasedTrace) (BIBase.Entails.refl _))) ?_
      exact entails_of_ac (by ac_rfl))
    (hcont := ?_)
  rw [hrw2]
  refine wpModeStop_congr_pc (show newPc + 4#64 + 4#64 = newPc + 8#64 by bv_omega) ?_
  -- Step 2 (+0x08): STLR WZR, [X0]
  refine wpModeStop_step_run
    (wpOneStep_stlr32 (old := oldSeq) (r := none) hpc8 (by decide : Arm64.decode 0x889FFC1F#32 = some (.ldarStlr .W32 false .x0 .xzr)) (by decide) hread0 haddr)
    (R := iprop(codeWords (Extra := Extra) newPc seqLockNewWords ∗ erasedTrace ∗
      ptsTo32 (addr + 4#64) (.own 1) v0 ∗ ptsTo32 (addr + 8#64) (.own 1) v1 ∗ P v0 v1 ∗ K))
    (hsplit := by
      refine Entails.trans (entails_of_ac (Q := iprop(codeWords newPc seqLockNewWords ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ ptsTo32 (addr + 8#64) (.own 1) v1 ∗ exclMonAt tid none ∗
        ptsTo32 addr (.own 1) oldSeq ∗ ptsTo32 (addr + 4#64) (.own 1) v0 ∗ P v0 v1 ∗ K)) (by ac_rfl)) ?_
      refine Entails.trans (sep_mono hcw2 (sep_mono (pers_dup erasedTrace) (BIBase.Entails.refl _))) ?_
      exact entails_of_ac (by ac_rfl))
    (hcont := ?_)
  have hrwzr : (rb.readReg64 .xzr).truncate 32 = 0#32 := by simp [MachineRegs.readReg64]
  rw [hrwzr]
  refine wpModeStop_congr_pc (show newPc + 8#64 + 4#64 = newPc + 12#64 by bv_omega) ?_
  -- Ghost allocation: seqLock_alloc
  refine wpModeStop_fupd_step (seqLock_alloc (Extra := Extra) N E P haddr)
    (R := iprop(codeWords (Extra := Extra) newPc seqLockNewWords ∗ erasedTrace ∗
      regsOwnAt tid rb ∗ exclMonAt tid none ∗ K))
    (hsplit := entails_of_ac (by ac_rfl))
    (hcont := ?_)
  refine Entails.trans sep_exists_right.mp ?_
  refine exists_elim fun γ => ?_
  -- Step 3 (+0x0c): RET
  refine wpModeStop_step_run
    (wpOneStep_evalPureWord hpc12 (eval_ret (newPc + 12#64) rb))
    (R := iprop(codeWords (Extra := Extra) newPc seqLockNewWords ∗
      isSeqLock N γ addr P ∗ seqLockWriter γ 0 ∗ exclMonAt tid none ∗ K))
    (hsplit := by
      refine Entails.trans (entails_of_ac (Q := iprop(codeWords newPc seqLockNewWords ∗
        erasedTrace ∗ regsOwnAt tid rb ∗
        isSeqLock N γ addr P ∗ seqLockWriter γ 0 ∗ exclMonAt tid none ∗ K)) (by ac_rfl)) ?_
      refine Entails.trans (sep_mono hcw3 (BIBase.Entails.refl _)) ?_
      exact entails_of_ac (by ac_rfl))
    (hcont := ?_)
  refine Entails.trans (entails_of_ac (Q := iprop(
      K ∗ isSeqLock N γ addr P ∗ seqLockWriter γ 0 ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
      codeWords newPc seqLockNewWords)) (by ac_rfl)) ?_
  refine Entails.trans (sep_mono (forall_elim γ) (BIBase.Entails.refl _)) ?_
  refine Entails.trans (Entails.trans sep_assoc.mpr (sep_mono wand_apply (BIBase.Entails.refl _))) ?_
  refine Entails.trans (Entails.trans sep_assoc.mpr (sep_mono wand_apply (BIBase.Entails.refl _))) ?_
  refine Entails.trans (Entails.trans sep_assoc.mpr (sep_mono wand_apply (BIBase.Entails.refl _))) ?_
  refine Entails.trans (Entails.trans sep_assoc.mpr (sep_mono wand_apply (BIBase.Entails.refl _))) ?_
  exact sep_drop_r

end NewSpec

/-! ## Section 7: Exclusive SeqLock Writer (`seqLock_write`) -/

section WriteSpec

variable {Extra : Nat → Iris.GFunctor} [InConstG Extra SeqLockGhostUR]

/-- Helper for the second half of `seqLockWriteWords` (`+0x0c`..`+0x1c`): writes `v0'` and `v1'`,
increments `w3` to `2 * (ver + 1)`, publishes `P v0' v1'` via `STLR`, and returns via `RET`. -/
private theorem seqLock_write_body_and_commit
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : SeqLockHandle} {addr writePc : BitVec 64} {ver : Nat} {w0 w1 v0' v1' : BitVec 32}
    {P : BitVec 32 → BitVec 32 → MtIPropFor Extra}
    {rb rb2 : MachineRegs}
    (halign : writePc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hbound : ver + 1 < 2 ^ 31)
    (hrb2_x0_eq : rb2.x0 = rb.x0)
    (hrb2_x0 : rb2.readReg64 .x0 = addr)
    (hrb2_w1 : (rb2.readReg64 .x1).truncate 32 = v0')
    (hrb2_w2 : (rb2.readReg64 .x2).truncate 32 = v1')
    (hrb2_w3 : (rb2.readReg64 .x3).truncate 32 = BitVec.ofNat 32 (2 * ver + 1))
    (hpres2 : PreservesCalleeRegs rb rb2) :
    iprop(codeWords (Extra := Extra) writePc seqLockWriteWords ∗
          isSeqLock N γ addr P ∗
          erasedTrace ∗
          regsOwnAt tid rb2 ∗
          exclMonAt tid none ∗
          seqLockWriting γ ver w0 w1 ∗
          P v0' v1' ∗
          (∀ rb' : MachineRegs,
            ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = rb.x0⌝ -∗
            seqLockWriter γ (ver + 1) -∗
            regsOwnAt tid rb' -∗
            exclMonAt tid none -∗
            wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E (writePc + 12#64) := by
  let K : MtIPropFor Extra := iprop(∀ rb' : MachineRegs,
    ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = rb.x0⌝ -∗
    seqLockWriter γ (ver + 1) -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗
    wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWords (Extra := Extra) writePc seqLockWriteWords ∗ isSeqLock N γ addr P ∗
    erasedTrace ∗ regsOwnAt tid rb2 ∗ exclMonAt tid none ∗
    seqLockWriting γ ver w0 w1 ∗ P v0' v1' ∗ K) ⊢ _
  have hpc12 : (writePc + 12#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hpc16 : (writePc + 16#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hpc20 : (writePc + 20#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hpc24 : (writePc + 24#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hpc28 : (writePc + 28#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hcw3 : codeWords (Extra := Extra) writePc seqLockWriteWords ⊢
      iprop(codeWord (writePc + 12#64) 0xB9000401#32 ∗ codeWords writePc seqLockWriteWords) :=
    codeWords_extract 3 rfl (by bv_omega)
  have hcw4 : codeWords (Extra := Extra) writePc seqLockWriteWords ⊢
      iprop(codeWord (writePc + 16#64) 0xB9000802#32 ∗ codeWords writePc seqLockWriteWords) :=
    codeWords_extract 4 rfl (by bv_omega)
  have hcw5 : codeWords (Extra := Extra) writePc seqLockWriteWords ⊢
      iprop(codeWord (writePc + 20#64) 0x11000463#32 ∗ codeWords writePc seqLockWriteWords) :=
    codeWords_extract 5 rfl (by bv_omega)
  have hcw6 : codeWords (Extra := Extra) writePc seqLockWriteWords ⊢
      iprop(codeWord (writePc + 24#64) 0x889FFC03#32 ∗ codeWords writePc seqLockWriteWords) :=
    codeWords_extract 6 rfl (by bv_omega)
  have hcw7 : codeWords (Extra := Extra) writePc seqLockWriteWords ⊢
      iprop(codeWord (writePc + 28#64) 0xD65F03C0#32 ∗ codeWords writePc seqLockWriteWords) :=
    codeWords_extract 7 rfl (by bv_omega)
  -- Step 3 (+0x0c): STR W1, [X0, #4]
  refine wpModeStop_step_seqLockInv γ addr P hsub
    (R := iprop(codeWords (Extra := Extra) writePc seqLockWriteWords ∗ isSeqLock N γ addr P ∗
      erasedTrace ∗ regsOwnAt tid rb2 ∗ exclMonAt tid none ∗
      seqLockWriting γ ver w0 w1 ∗ P v0' v1' ∗ K))
    (hsplit := by
      refine Entails.trans (entails_of_ac (Q := iprop(isSeqLock N γ addr P ∗
        codeWords writePc seqLockWriteWords ∗ erasedTrace ∗ regsOwnAt tid rb2 ∗
        exclMonAt tid none ∗ seqLockWriting γ ver w0 w1 ∗ P v0' v1' ∗ K)) (by ac_rfl)) ?_
      refine Entails.trans (sep_mono (pers_dup (isSeqLock N γ addr P)) (BIBase.Entails.refl _)) ?_
      exact entails_of_ac (by ac_rfl))
    (fun st2 haddr2 hphase2 hlen2 _ => ?_)
  refine Entails.trans (entails_of_ac (Q := iprop(
      (seqLockAuth γ.ghost st2 ∗ seqLockWriting γ ver w0 w1) ∗
      ptsTo32 addr (.own 1) (BitVec.ofNat 32 st2.phase) ∗
      ptsTo32 (addr + 4#64) (.own 1) st2.curV0 ∗
      ptsTo32 (addr + 8#64) (.own 1) st2.curV1 ∗
      ▷ (if st2.phase % 2 = 0 then P st2.curV0 st2.curV1 else emp) ∗
      codeWords writePc seqLockWriteWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗
      regsOwnAt tid rb2 ∗ exclMonAt tid none ∗ P v0' v1' ∗ K)) (by ac_rfl)) ?_
  refine Entails.trans (sep_mono (seqLockAuth_writing_eq γ st2 ver w0 w1) (BIBase.Entails.refl _)) ?_
  refine Entails.trans sep_assoc.mp (pure_sep_elim_l fun ⟨hph2, _, hw1_eq⟩ => ?_)
  refine wpOneStepModeStop_mode_run_of_tot
    (wpOneStep_str32 (old := st2.curV0) (r := none)
      hpc12 (by decide : Arm64.decode 0xB9000401#32 = some (.str .W32 .x1 (.Offset .x0 4#64))) (by decide) (by rw [hrb2_x0]))
    (R := iprop(ptsTo32 addr (.own 1) (BitVec.ofNat 32 st2.phase) ∗
      ptsTo32 (addr + 8#64) (.own 1) st2.curV1 ∗
      seqLockAuth γ.ghost st2 ∗ seqLockWriting γ ver w0 w1 ∗
      ▷ (if st2.phase % 2 = 0 then P st2.curV0 st2.curV1 else emp) ∗
      codeWords writePc seqLockWriteWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗ P v0' v1' ∗ K))
    (hsplit := by
      refine Entails.trans (entails_of_ac (Q := iprop(
        codeWords writePc seqLockWriteWords ∗ erasedTrace ∗
        ptsTo32 (addr + 4#64) (.own 1) st2.curV0 ∗ regsOwnAt tid rb2 ∗ exclMonAt tid none ∗
        ptsTo32 addr (.own 1) (BitVec.ofNat 32 st2.phase) ∗
        ptsTo32 (addr + 8#64) (.own 1) st2.curV1 ∗
        seqLockAuth γ.ghost st2 ∗ seqLockWriting γ ver w0 w1 ∗
        ▷ (if st2.phase % 2 = 0 then P st2.curV0 st2.curV1 else emp) ∗
        isSeqLock N γ addr P ∗ P v0' v1' ∗ K)) (by ac_rfl)) ?_
      refine Entails.trans (sep_mono hcw3 (sep_mono (pers_dup erasedTrace) (BIBase.Entails.refl _))) ?_
      exact entails_of_ac (by ac_rfl))
    (hcont := ?_)
  rw [threadContOf_runnable, hrb2_w1]
  let st2' : SeqLockAuthState := { st2 with curV0 := v0', curV1 := w1 }
  refine fupd_bupd_step (seqLockAuth_write_words γ st2 ver w0 w1 v0' w1)
    (R := iprop(ptsTo32 addr (.own 1) (BitVec.ofNat 32 st2.phase) ∗
      ptsTo32 (addr + 4#64) (.own 1) v0' ∗
      ptsTo32 (addr + 8#64) (.own 1) st2.curV1 ∗
      ▷ (if st2.phase % 2 = 0 then P st2.curV0 st2.curV1 else emp) ∗
      regsOwnAt tid rb2 ∗ exclMonAt tid none ∗
      codeWords writePc seqLockWriteWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗ P v0' v1' ∗ K))
    (hsplit := entails_of_ac (by ac_rfl))
    (hcont := ?_)
  refine Entails.trans ?_ fupd_intro
  rw [hw1_eq]
  have hst2'_odd : ¬ (st2'.phase % 2 = 0) := by simp [st2', hph2]
  refine Entails.trans (entails_of_ac (Q := iprop(
      (ptsTo32 addr (.own 1) (BitVec.ofNat 32 st2'.phase) ∗
       ptsTo32 (addr + 4#64) (.own 1) st2'.curV0 ∗
       ptsTo32 (addr + 8#64) (.own 1) st2'.curV1 ∗
       seqLockAuth γ.ghost st2' ∗
       ▷ (if st2.phase % 2 = 0 then P st2.curV0 w1 else emp)) ∗
      (regsOwnAt tid rb2 ∗ exclMonAt tid none ∗ seqLockWriting γ ver v0' w1 ∗
       codeWords writePc seqLockWriteWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗ P v0' v1' ∗ K)))
      (by ac_rfl)) ?_
  refine sep_mono ?_ ?_
  · refine Entails.trans (sep_mono (BIBase.Entails.refl _) (sep_mono (BIBase.Entails.refl _)
        (sep_mono (BIBase.Entails.refl _) (sep_mono (BIBase.Entails.refl _)
          (Entails.trans affine later_intro))))) ?_
    have hclose := seqLockInv_close_later_raw γ addr P st2' haddr2
      (by simp [st2']; exact hphase2) (by simp [st2']; exact hlen2)
      (fun h => False.elim (hst2'_odd h))
    simpa [hst2'_odd] using hclose
  refine wpModeStop_congr_pc (show writePc + 12#64 + 4#64 = writePc + 16#64 by bv_omega) ?_
  -- Step 4 (+0x10): STR W2, [X0, #8]
  refine wpModeStop_step_seqLockInv γ addr P hsub
    (R := iprop(codeWords (Extra := Extra) writePc seqLockWriteWords ∗ isSeqLock N γ addr P ∗
      erasedTrace ∗ regsOwnAt tid rb2 ∗ exclMonAt tid none ∗
      seqLockWriting γ ver v0' w1 ∗ P v0' v1' ∗ K))
    (hsplit := by
      refine Entails.trans (entails_of_ac (Q := iprop(isSeqLock N γ addr P ∗
        codeWords writePc seqLockWriteWords ∗ erasedTrace ∗ regsOwnAt tid rb2 ∗
        exclMonAt tid none ∗ seqLockWriting γ ver v0' w1 ∗ P v0' v1' ∗ K)) (by ac_rfl)) ?_
      refine Entails.trans (sep_mono (pers_dup (isSeqLock N γ addr P)) (BIBase.Entails.refl _)) ?_
      exact entails_of_ac (by ac_rfl))
    (fun st3 haddr3 hphase3 hlen3 _ => ?_)
  refine Entails.trans (entails_of_ac (Q := iprop(
      (seqLockAuth γ.ghost st3 ∗ seqLockWriting γ ver v0' w1) ∗
      ptsTo32 addr (.own 1) (BitVec.ofNat 32 st3.phase) ∗
      ptsTo32 (addr + 4#64) (.own 1) st3.curV0 ∗
      ptsTo32 (addr + 8#64) (.own 1) st3.curV1 ∗
      ▷ (if st3.phase % 2 = 0 then P st3.curV0 st3.curV1 else emp) ∗
      codeWords writePc seqLockWriteWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗
      regsOwnAt tid rb2 ∗ exclMonAt tid none ∗ P v0' v1' ∗ K)) (by ac_rfl)) ?_
  refine Entails.trans (sep_mono (seqLockAuth_writing_eq γ st3 ver v0' w1) (BIBase.Entails.refl _)) ?_
  refine Entails.trans sep_assoc.mp (pure_sep_elim_l fun ⟨hph3, hv0'_eq, _⟩ => ?_)
  refine wpOneStepModeStop_mode_run_of_tot
    (wpOneStep_str32 (old := st3.curV1) (r := none)
      hpc16 (by decide : Arm64.decode 0xB9000802#32 = some (.str .W32 .x2 (.Offset .x0 8#64))) (by decide) (by rw [hrb2_x0]))
    (R := iprop(ptsTo32 addr (.own 1) (BitVec.ofNat 32 st3.phase) ∗
      ptsTo32 (addr + 4#64) (.own 1) st3.curV0 ∗
      seqLockAuth γ.ghost st3 ∗ seqLockWriting γ ver v0' w1 ∗
      ▷ (if st3.phase % 2 = 0 then P st3.curV0 st3.curV1 else emp) ∗
      codeWords writePc seqLockWriteWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗ P v0' v1' ∗ K))
    (hsplit := by
      refine Entails.trans (entails_of_ac (Q := iprop(
        codeWords writePc seqLockWriteWords ∗ erasedTrace ∗
        ptsTo32 (addr + 8#64) (.own 1) st3.curV1 ∗ regsOwnAt tid rb2 ∗ exclMonAt tid none ∗
        ptsTo32 addr (.own 1) (BitVec.ofNat 32 st3.phase) ∗
        ptsTo32 (addr + 4#64) (.own 1) st3.curV0 ∗
        seqLockAuth γ.ghost st3 ∗ seqLockWriting γ ver v0' w1 ∗
        ▷ (if st3.phase % 2 = 0 then P st3.curV0 st3.curV1 else emp) ∗
        isSeqLock N γ addr P ∗ P v0' v1' ∗ K)) (by ac_rfl)) ?_
      refine Entails.trans (sep_mono hcw4 (sep_mono (pers_dup erasedTrace) (BIBase.Entails.refl _))) ?_
      exact entails_of_ac (by ac_rfl))
    (hcont := ?_)
  rw [threadContOf_runnable, hrb2_w2]
  let st3' : SeqLockAuthState := { st3 with curV0 := v0', curV1 := v1' }
  refine fupd_bupd_step (seqLockAuth_write_words γ st3 ver v0' w1 v0' v1')
    (R := iprop(ptsTo32 addr (.own 1) (BitVec.ofNat 32 st3.phase) ∗
      ptsTo32 (addr + 4#64) (.own 1) st3.curV0 ∗
      ptsTo32 (addr + 8#64) (.own 1) v1' ∗
      ▷ (if st3.phase % 2 = 0 then P st3.curV0 st3.curV1 else emp) ∗
      regsOwnAt tid rb2 ∗ exclMonAt tid none ∗
      codeWords writePc seqLockWriteWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗ P v0' v1' ∗ K))
    (hsplit := entails_of_ac (by ac_rfl))
    (hcont := ?_)
  refine Entails.trans ?_ fupd_intro
  rw [hv0'_eq]
  have hst3'_odd : ¬ (st3'.phase % 2 = 0) := by simp [st3', hph3]
  refine Entails.trans (entails_of_ac (Q := iprop(
      (ptsTo32 addr (.own 1) (BitVec.ofNat 32 st3'.phase) ∗
       ptsTo32 (addr + 4#64) (.own 1) st3'.curV0 ∗
       ptsTo32 (addr + 8#64) (.own 1) st3'.curV1 ∗
       seqLockAuth γ.ghost st3' ∗
       ▷ (if st3.phase % 2 = 0 then P v0' st3.curV1 else emp)) ∗
      (regsOwnAt tid rb2 ∗ exclMonAt tid none ∗ seqLockWriting γ ver v0' v1' ∗
       codeWords writePc seqLockWriteWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗ P v0' v1' ∗ K)))
      (by ac_rfl)) ?_
  refine sep_mono ?_ ?_
  · refine Entails.trans (sep_mono (BIBase.Entails.refl _) (sep_mono (BIBase.Entails.refl _)
        (sep_mono (BIBase.Entails.refl _) (sep_mono (BIBase.Entails.refl _)
          (Entails.trans affine later_intro))))) ?_
    have hclose := seqLockInv_close_later_raw γ addr P st3' haddr3
      (by simp [st3']; exact hphase3) (by simp [st3']; exact hlen3)
      (fun h => False.elim (hst3'_odd h))
    simpa [hst3'_odd] using hclose
  refine wpModeStop_congr_pc (show writePc + 16#64 + 4#64 = writePc + 20#64 by bv_omega) ?_
  -- Step 5 (+0x14): ADD W3, W3, #1
  let rb3 := rb2.writeReg .W32 .x3 ((rb2.x3.truncate 32 + 1#32).zeroExtend 64)
  have hrb3_x0_eq : rb3.x0 = rb.x0 := by
    simp [rb3, hrb2_x0_eq, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  have hrb3_read0 : rb3.readReg64 .x0 = addr := by
    simpa [rb3, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr] using hrb2_x0
  have hrb3_w3 : (rb3.readReg64 .x3).truncate 32 = BitVec.ofNat 32 (2 * (ver + 1)) := by
    have hrb2_x3 : rb2.x3.truncate 32 = BitVec.ofNat 32 (2 * ver + 1) := by
      simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hrb2_w3
    simp only [rb3, hrb2_x3, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
    bv_omega
  have hpres : PreservesCalleeRegs rb rb3 :=
    hpres2.trans (preservesCalleeRegs_writeReg_x3 rb2 _)
  refine wpModeStop_step_run
    (wpOneStep_evalPureWord hpc20 (eval_add_w3_1 (writePc + 20#64) rb2))
    (R := iprop(codeWords (Extra := Extra) writePc seqLockWriteWords ∗ isSeqLock N γ addr P ∗
      erasedTrace ∗ exclMonAt tid none ∗ seqLockWriting γ ver v0' v1' ∗ P v0' v1' ∗ K))
    (hsplit := by
      refine Entails.trans (entails_of_ac (Q := iprop(
        codeWords writePc seqLockWriteWords ∗ erasedTrace ∗ regsOwnAt tid rb2 ∗
        isSeqLock N γ addr P ∗ exclMonAt tid none ∗ seqLockWriting γ ver v0' v1' ∗
        P v0' v1' ∗ K)) (by ac_rfl)) ?_
      refine Entails.trans (sep_mono hcw5 (sep_mono (pers_dup erasedTrace) (BIBase.Entails.refl _))) ?_
      exact entails_of_ac (by ac_rfl))
    (hcont := ?_)
  change iprop(regsOwnAt tid rb3 ∗ _) ⊢ _
  refine wpModeStop_congr_pc (show writePc + 20#64 + 4#64 = writePc + 24#64 by bv_omega) ?_
  -- Step 6 (+0x18): STLR W3, [X0]
  refine wpModeStop_step_seqLockInv γ addr P hsub
    (R := iprop(codeWords (Extra := Extra) writePc seqLockWriteWords ∗ erasedTrace ∗
      regsOwnAt tid rb3 ∗ exclMonAt tid none ∗ seqLockWriting γ ver v0' v1' ∗ P v0' v1' ∗ K))
    (hsplit := entails_of_ac (by ac_rfl))
    (fun st4 haddr4 _ hlen4 _ => ?_)
  refine Entails.trans (entails_of_ac (Q := iprop(
      (seqLockAuth γ.ghost st4 ∗ seqLockWriting γ ver v0' v1') ∗
      ptsTo32 addr (.own 1) (BitVec.ofNat 32 st4.phase) ∗
      ptsTo32 (addr + 4#64) (.own 1) st4.curV0 ∗
      ptsTo32 (addr + 8#64) (.own 1) st4.curV1 ∗
      ▷ (if st4.phase % 2 = 0 then P st4.curV0 st4.curV1 else emp) ∗
      codeWords writePc seqLockWriteWords ∗ erasedTrace ∗
      regsOwnAt tid rb3 ∗ exclMonAt tid none ∗ P v0' v1' ∗ K)) (by ac_rfl)) ?_
  refine Entails.trans (sep_mono (seqLockAuth_writing_eq γ st4 ver v0' v1') (BIBase.Entails.refl _)) ?_
  refine Entails.trans sep_assoc.mp (pure_sep_elim_l fun ⟨hph4, hv0_4, hv1_4⟩ => ?_)
  refine wpOneStepModeStop_mode_run_of_tot
    (wpOneStep_stlr32 (old := BitVec.ofNat 32 st4.phase) (r := none)
      hpc24 (by decide : Arm64.decode 0x889FFC03#32 = some (.ldarStlr .W32 false .x0 .x3)) (by decide) hrb3_read0 haddr4)
    (R := iprop(ptsTo32 (addr + 4#64) (.own 1) st4.curV0 ∗
      ptsTo32 (addr + 8#64) (.own 1) st4.curV1 ∗
      seqLockAuth γ.ghost st4 ∗ seqLockWriting γ ver v0' v1' ∗
      ▷ (if st4.phase % 2 = 0 then P st4.curV0 st4.curV1 else emp) ∗
      codeWords writePc seqLockWriteWords ∗ erasedTrace ∗ P v0' v1' ∗ K))
    (hsplit := by
      refine Entails.trans (entails_of_ac (Q := iprop(
        codeWords writePc seqLockWriteWords ∗ erasedTrace ∗
        ptsTo32 addr (.own 1) (BitVec.ofNat 32 st4.phase) ∗ regsOwnAt tid rb3 ∗ exclMonAt tid none ∗
        ptsTo32 (addr + 4#64) (.own 1) st4.curV0 ∗ ptsTo32 (addr + 8#64) (.own 1) st4.curV1 ∗
        seqLockAuth γ.ghost st4 ∗ seqLockWriting γ ver v0' v1' ∗
        ▷ (if st4.phase % 2 = 0 then P st4.curV0 st4.curV1 else emp) ∗
        P v0' v1' ∗ K)) (by ac_rfl)) ?_
      refine Entails.trans (sep_mono hcw6 (sep_mono (pers_dup erasedTrace) (BIBase.Entails.refl _))) ?_
      exact entails_of_ac (by ac_rfl))
    (hcont := ?_)
  rw [threadContOf_runnable, hrb3_w3, hv0_4, hv1_4]
  let st4' : SeqLockAuthState := ⟨2 * (ver + 1), v0', v1', st4.hist ++ [(v0', v1')]⟩
  refine fupd_bupd_step (seqLockAuth_finish_write γ st4 ver v0' v1')
    (R := iprop(ptsTo32 addr (.own 1) (BitVec.ofNat 32 (2 * (ver + 1))) ∗
      ptsTo32 (addr + 4#64) (.own 1) v0' ∗
      ptsTo32 (addr + 8#64) (.own 1) v1' ∗
      ▷ (if st4.phase % 2 = 0 then P v0' v1' else emp) ∗
      regsOwnAt tid rb3 ∗ exclMonAt tid none ∗
      codeWords writePc seqLockWriteWords ∗ erasedTrace ∗ P v0' v1' ∗ K))
    (hsplit := entails_of_ac (by ac_rfl))
    (hcont := ?_)
  refine Entails.trans ?_ fupd_intro
  refine Entails.trans (entails_of_ac (Q := iprop(
      (ptsTo32 addr (.own 1) (BitVec.ofNat 32 st4'.phase) ∗
       ptsTo32 (addr + 4#64) (.own 1) st4'.curV0 ∗
       ptsTo32 (addr + 8#64) (.own 1) st4'.curV1 ∗
       seqLockAuth γ.ghost st4' ∗
       P v0' v1') ∗
      (regsOwnAt tid rb3 ∗ exclMonAt tid none ∗ seqLockWriter γ (ver + 1) ∗
       codeWords writePc seqLockWriteWords ∗ erasedTrace ∗ K ∗
       ▷ (if st4.phase % 2 = 0 then P v0' v1' else emp)))) (by ac_rfl)) ?_
  refine sep_mono ?_ ?_
  · have hst4'_even : st4'.phase % 2 = 0 := by simp [st4']
    have hst4'_len : st4'.hist.length = st4'.phase / 2 + 1 := by
      simp [st4', List.length_append]
      omega
    have hst4'_hist : st4'.phase % 2 = 0 →
        st4'.hist[st4'.phase / 2]? = some (st4'.curV0, st4'.curV1) := by
      intro _
      have hidx : st4'.phase / 2 = st4.hist.length := by simp [st4']; omega
      simp only [st4'] at hidx ⊢
      rw [hidx, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    refine Entails.trans (sep_mono (BIBase.Entails.refl _) (sep_mono (BIBase.Entails.refl _)
      (sep_mono (BIBase.Entails.refl _) (sep_mono (BIBase.Entails.refl _) later_intro)))) ?_
    have hclose := seqLockInv_close_later_raw γ addr P st4' haddr4
      (by simp [st4']; omega) hst4'_len hst4'_hist
    simpa [hst4'_even] using hclose
  refine wpModeStop_congr_pc (show writePc + 24#64 + 4#64 = writePc + 28#64 by bv_omega) ?_
  -- Step 7 (+0x1c): RET
  refine wpModeStop_step_run
    (wpOneStep_evalPureWord hpc28 (eval_ret (writePc + 28#64) rb3))
    (R := iprop(codeWords (Extra := Extra) writePc seqLockWriteWords ∗
      exclMonAt tid none ∗ seqLockWriter γ (ver + 1) ∗ K ∗
      ▷ (if st4.phase % 2 = 0 then P v0' v1' else emp)))
    (hsplit := by
      refine Entails.trans (entails_of_ac (Q := iprop(
        codeWords writePc seqLockWriteWords ∗ erasedTrace ∗ regsOwnAt tid rb3 ∗
        exclMonAt tid none ∗ seqLockWriter γ (ver + 1) ∗ K ∗
        ▷ (if st4.phase % 2 = 0 then P v0' v1' else emp))) (by ac_rfl)) ?_
      refine Entails.trans (sep_mono hcw7 (BIBase.Entails.refl _)) ?_
      exact entails_of_ac (by ac_rfl))
    (hcont := ?_)
  rw [hpres.x30_eq]
  refine Entails.trans (entails_of_ac (Q := iprop(
      K ∗ seqLockWriter γ (ver + 1) ∗ regsOwnAt tid rb3 ∗ exclMonAt tid none ∗
      (codeWords writePc seqLockWriteWords ∗ ▷ (if st4.phase % 2 = 0 then P v0' v1' else emp))))
      (by ac_rfl)) ?_
  refine Entails.trans (sep_mono (forall_elim rb3) (BIBase.Entails.refl _)) ?_
  refine Entails.trans (sep_mono (Entails.trans sep_emp.mpr
    (Entails.trans (sep_mono (BIBase.Entails.refl _) (pure_intro ⟨hpres, hrb3_x0_eq⟩))
      wand_apply)) (BIBase.Entails.refl _)) ?_
  refine Entails.trans (Entails.trans sep_assoc.mpr (sep_mono wand_apply (BIBase.Entails.refl _))) ?_
  refine Entails.trans (Entails.trans sep_assoc.mpr (sep_mono wand_apply (BIBase.Entails.refl _))) ?_
  refine Entails.trans (Entails.trans sep_assoc.mpr (sep_mono wand_apply (BIBase.Entails.refl _))) ?_
  exact sep_drop_r

/-- Mode-polymorphic (`m : WpMode`, both `.tot` and `.div`) specification of `seqLockWriteWords`:
atomically transitions `seq` from `2 * ver` to `2 * ver + 1` via `STLR`, writes `v0'` and `v1'`,
and publishes `2 * (ver + 1)` via `STLR` together with `P v0' v1'`, returning `seqLockWriter γ (ver + 1)`
to `rb.x30` while preserving `PreservesCalleeRegs` and `rb'.x0 = rb.x0`. Supports arbitrary
(possibly non-timeless) `P`. -/
public theorem seqLock_write
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : SeqLockHandle} {addr writePc : BitVec 64} {ver : Nat} {v0' v1' : BitVec 32}
    {P : BitVec 32 → BitVec 32 → MtIPropFor Extra}
    {rb : MachineRegs} {r : ExclRes}
    (halign : writePc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hbound : ver + 1 < 2 ^ 31)
    (hx0 : rb.x0 = addr)
    (hw1 : rb.x1.truncate 32 = v0')
    (hw2 : rb.x2.truncate 32 = v1') :
    iprop(codeWords (Extra := Extra) writePc seqLockWriteWords ∗
          isSeqLock N γ addr P ∗
          erasedTrace ∗
          regsOwnAt tid rb ∗
          exclMonAt tid r ∗
          seqLockWriter γ ver ∗
          P v0' v1' ∗
          (∀ rb' : MachineRegs,
            ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = rb.x0⌝ -∗
            seqLockWriter γ (ver + 1) -∗
            regsOwnAt tid rb' -∗
            exclMonAt tid none -∗
            wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E writePc := by
  let K : MtIPropFor Extra := iprop(∀ rb' : MachineRegs,
    ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = rb.x0⌝ -∗
    seqLockWriter γ (ver + 1) -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗
    wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWords (Extra := Extra) writePc seqLockWriteWords ∗ isSeqLock N γ addr P ∗
    erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
    seqLockWriter γ ver ∗ P v0' v1' ∗ K) ⊢ _
  have hpc4 : (writePc + 4#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hpc8 : (writePc + 8#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hcw0 : codeWords (Extra := Extra) writePc seqLockWriteWords ⊢
      iprop(codeWord writePc 0xB9400003#32 ∗ codeWords writePc seqLockWriteWords) :=
    codeWords_extract 0 rfl (by bv_omega)
  have hcw1 : codeWords (Extra := Extra) writePc seqLockWriteWords ⊢
      iprop(codeWord (writePc + 4#64) 0x11000463#32 ∗ codeWords writePc seqLockWriteWords) :=
    codeWords_extract 1 rfl (by bv_omega)
  have hcw2 : codeWords (Extra := Extra) writePc seqLockWriteWords ⊢
      iprop(codeWord (writePc + 8#64) 0x889FFC03#32 ∗ codeWords writePc seqLockWriteWords) :=
    codeWords_extract 2 rfl (by bv_omega)
  have hread0 : rb.readReg64 .x0 = addr := by
    simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx0
  let rb1 := rb.writeReg .W32 .x3 (BitVec.zeroExtend 64 (BitVec.ofNat 32 (2 * ver)))
  have hrb1_w3 : rb1.x3.truncate 32 = BitVec.ofNat 32 (2 * ver) := by
    simp [rb1, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  -- Step 0 (+0x00): LDR W3, [X0, #0]
  refine wpModeStop_step_seqLockInv γ addr P hsub
    (R := iprop(codeWords (Extra := Extra) writePc seqLockWriteWords ∗ isSeqLock N γ addr P ∗
      erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
      seqLockWriter γ ver ∗ P v0' v1' ∗ K))
    (hsplit := by
      refine Entails.trans (entails_of_ac (Q := iprop(isSeqLock N γ addr P ∗
        codeWords writePc seqLockWriteWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        exclMonAt tid r ∗ seqLockWriter γ ver ∗ P v0' v1' ∗ K)) (by ac_rfl)) ?_
      refine Entails.trans (sep_mono (pers_dup (isSeqLock N γ addr P)) (BIBase.Entails.refl _)) ?_
      exact entails_of_ac (by ac_rfl))
    (fun st0 haddr hphase0 hlen0 hhist0 => ?_)
  refine Entails.trans (entails_of_ac (Q := iprop(
      (seqLockAuth γ.ghost st0 ∗ seqLockWriter γ ver) ∗
      ptsTo32 addr (.own 1) (BitVec.ofNat 32 st0.phase) ∗
      ptsTo32 (addr + 4#64) (.own 1) st0.curV0 ∗
      ptsTo32 (addr + 8#64) (.own 1) st0.curV1 ∗
      ▷ (if st0.phase % 2 = 0 then P st0.curV0 st0.curV1 else emp) ∗
      codeWords writePc seqLockWriteWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗
      regsOwnAt tid rb ∗ exclMonAt tid r ∗ P v0' v1' ∗ K)) (by ac_rfl)) ?_
  refine Entails.trans (sep_mono (seqLockAuth_writer_eq γ st0 ver) (BIBase.Entails.refl _)) ?_
  refine Entails.trans sep_assoc.mp (pure_sep_elim_l fun hph0 => ?_)
  refine wpOneStepModeStop_mode_run_of_tot
    (wpOneStep_ldr32 (ea := addr) (v := BitVec.ofNat 32 st0.phase) (dq := .own 1)
      halign (by decide : Arm64.decode 0xB9400003#32 = some (.ldr .W32 .W32 false .x3 (.Offset .x0 0#64))) (by decide) (by rw [hread0]; bv_omega))
    (R := iprop(ptsTo32 (addr + 4#64) (.own 1) st0.curV0 ∗
      ptsTo32 (addr + 8#64) (.own 1) st0.curV1 ∗
      seqLockAuth γ.ghost st0 ∗
      ▷ (if st0.phase % 2 = 0 then P st0.curV0 st0.curV1 else emp) ∗
      codeWords writePc seqLockWriteWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗
      exclMonAt tid r ∗ seqLockWriter γ ver ∗ P v0' v1' ∗ K))
    (hsplit := by
      refine Entails.trans (entails_of_ac (Q := iprop(
        codeWords writePc seqLockWriteWords ∗ erasedTrace ∗
        ptsTo32 addr (.own 1) (BitVec.ofNat 32 st0.phase) ∗ regsOwnAt tid rb ∗
        ptsTo32 (addr + 4#64) (.own 1) st0.curV0 ∗ ptsTo32 (addr + 8#64) (.own 1) st0.curV1 ∗
        seqLockAuth γ.ghost st0 ∗ ▷ (if st0.phase % 2 = 0 then P st0.curV0 st0.curV1 else emp) ∗
        isSeqLock N γ addr P ∗ exclMonAt tid r ∗ seqLockWriter γ ver ∗ P v0' v1' ∗ K)) (by ac_rfl)) ?_
      refine Entails.trans (sep_mono hcw0 (sep_mono (pers_dup erasedTrace) (BIBase.Entails.refl _))) ?_
      exact entails_of_ac (by ac_rfl))
    (hcont := ?_)
  rw [threadContOf_runnable]
  refine Entails.trans ?_ fupd_intro
  refine Entails.trans (entails_of_ac (Q := iprop(
      (ptsTo32 addr (.own 1) (BitVec.ofNat 32 st0.phase) ∗
       ptsTo32 (addr + 4#64) (.own 1) st0.curV0 ∗
       ptsTo32 (addr + 8#64) (.own 1) st0.curV1 ∗
       seqLockAuth γ.ghost st0 ∗
       ▷ (if st0.phase % 2 = 0 then P st0.curV0 st0.curV1 else emp)) ∗
      (regsOwnAt tid (rb.writeReg .W32 .x3 (BitVec.zeroExtend 64 (BitVec.ofNat 32 st0.phase))) ∗
       codeWords writePc seqLockWriteWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗
       exclMonAt tid r ∗ seqLockWriter γ ver ∗ P v0' v1' ∗ K))) (by ac_rfl)) ?_
  refine sep_mono (seqLockInv_close_later_raw γ addr P st0 haddr hphase0 hlen0 hhist0) ?_
  rw [hph0]
  change iprop(regsOwnAt tid rb1 ∗ _) ⊢ _
  -- Step 1 (+0x04): ADD W3, W3, #1
  let rb2 := rb1.writeReg .W32 .x3 ((rb1.x3.truncate 32 + 1#32).zeroExtend 64)
  have hrb2_x0_eq : rb2.x0 = rb.x0 := by
    simp [rb2, rb1, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  have hrb2_x0 : rb2.readReg64 .x0 = addr := by
    simpa [MachineRegs.readReg64, MachineRegs.readGpr, hrb2_x0_eq] using hx0
  have hrb2_w1 : (rb2.readReg64 .x1).truncate 32 = v0' := by
    simpa [rb2, rb1, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr] using hw1
  have hrb2_w2 : (rb2.readReg64 .x2).truncate 32 = v1' := by
    simpa [rb2, rb1, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr] using hw2
  have hrb2_w3 : (rb2.readReg64 .x3).truncate 32 = BitVec.ofNat 32 (2 * ver + 1) := by
    simp only [rb2, hrb1_w3, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
    bv_omega
  have hpres2 : PreservesCalleeRegs rb rb2 :=
    (preservesCalleeRegs_writeReg_x3 rb _).trans (preservesCalleeRegs_writeReg_x3 rb1 _)
  refine wpModeStop_step_run
    (wpOneStep_evalPureWord hpc4 (eval_add_w3_1 (writePc + 4#64) rb1))
    (R := iprop(codeWords (Extra := Extra) writePc seqLockWriteWords ∗ isSeqLock N γ addr P ∗
      erasedTrace ∗ exclMonAt tid r ∗ seqLockWriter γ ver ∗ P v0' v1' ∗ K))
    (hsplit := by
      refine Entails.trans (entails_of_ac (Q := iprop(
        codeWords writePc seqLockWriteWords ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗
        isSeqLock N γ addr P ∗ exclMonAt tid r ∗ seqLockWriter γ ver ∗ P v0' v1' ∗ K)) (by ac_rfl)) ?_
      refine Entails.trans (sep_mono hcw1 (sep_mono (pers_dup erasedTrace) (BIBase.Entails.refl _))) ?_
      exact entails_of_ac (by ac_rfl))
    (hcont := ?_)
  change iprop(regsOwnAt tid rb2 ∗ _) ⊢ _
  refine wpModeStop_congr_pc (show writePc + 4#64 + 4#64 = writePc + 8#64 by bv_omega) ?_
  -- Step 2 (+0x08): STLR W3, [X0]
  refine wpModeStop_step_seqLockInv γ addr P hsub
    (R := iprop(codeWords (Extra := Extra) writePc seqLockWriteWords ∗ isSeqLock N γ addr P ∗
      erasedTrace ∗ regsOwnAt tid rb2 ∗ exclMonAt tid r ∗
      seqLockWriter γ ver ∗ P v0' v1' ∗ K))
    (hsplit := by
      refine Entails.trans (entails_of_ac (Q := iprop(isSeqLock N γ addr P ∗
        codeWords writePc seqLockWriteWords ∗ erasedTrace ∗ regsOwnAt tid rb2 ∗
        exclMonAt tid r ∗ seqLockWriter γ ver ∗ P v0' v1' ∗ K)) (by ac_rfl)) ?_
      refine Entails.trans (sep_mono (pers_dup (isSeqLock N γ addr P)) (BIBase.Entails.refl _)) ?_
      exact entails_of_ac (by ac_rfl))
    (fun st1 haddr1 _ hlen1 _ => ?_)
  refine Entails.trans (entails_of_ac (Q := iprop(
      (seqLockAuth γ.ghost st1 ∗ seqLockWriter γ ver) ∗
      ptsTo32 addr (.own 1) (BitVec.ofNat 32 st1.phase) ∗
      ptsTo32 (addr + 4#64) (.own 1) st1.curV0 ∗
      ptsTo32 (addr + 8#64) (.own 1) st1.curV1 ∗
      ▷ (if st1.phase % 2 = 0 then P st1.curV0 st1.curV1 else emp) ∗
      codeWords writePc seqLockWriteWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗
      regsOwnAt tid rb2 ∗ exclMonAt tid r ∗ P v0' v1' ∗ K)) (by ac_rfl)) ?_
  refine Entails.trans (sep_mono (seqLockAuth_writer_eq γ st1 ver) (BIBase.Entails.refl _)) ?_
  refine Entails.trans sep_assoc.mp (pure_sep_elim_l fun hph1 => ?_)
  refine wpOneStepModeStop_mode_run_of_tot
    (wpOneStep_stlr32 (old := BitVec.ofNat 32 st1.phase) (r := r)
      hpc8 (by decide : Arm64.decode 0x889FFC03#32 = some (.ldarStlr .W32 false .x0 .x3)) (by decide) hrb2_x0 haddr1)
    (R := iprop(ptsTo32 (addr + 4#64) (.own 1) st1.curV0 ∗
      ptsTo32 (addr + 8#64) (.own 1) st1.curV1 ∗
      seqLockAuth γ.ghost st1 ∗ seqLockWriter γ ver ∗
      ▷ (if st1.phase % 2 = 0 then P st1.curV0 st1.curV1 else emp) ∗
      codeWords writePc seqLockWriteWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗ P v0' v1' ∗ K))
    (hsplit := by
      refine Entails.trans (entails_of_ac (Q := iprop(
        codeWords writePc seqLockWriteWords ∗ erasedTrace ∗
        ptsTo32 addr (.own 1) (BitVec.ofNat 32 st1.phase) ∗ regsOwnAt tid rb2 ∗ exclMonAt tid r ∗
        ptsTo32 (addr + 4#64) (.own 1) st1.curV0 ∗ ptsTo32 (addr + 8#64) (.own 1) st1.curV1 ∗
        seqLockAuth γ.ghost st1 ∗ seqLockWriter γ ver ∗
        ▷ (if st1.phase % 2 = 0 then P st1.curV0 st1.curV1 else emp) ∗
        isSeqLock N γ addr P ∗ P v0' v1' ∗ K)) (by ac_rfl)) ?_
      refine Entails.trans (sep_mono hcw2 (sep_mono (pers_dup erasedTrace) (BIBase.Entails.refl _))) ?_
      exact entails_of_ac (by ac_rfl))
    (hcont := ?_)
  rw [threadContOf_runnable, hrb2_w3]
  let st1' : SeqLockAuthState := { st1 with phase := 2 * ver + 1 }
  refine fupd_bupd_step (seqLockAuth_start_write γ st1 ver)
    (R := iprop(ptsTo32 addr (.own 1) (BitVec.ofNat 32 (2 * ver + 1)) ∗
      ptsTo32 (addr + 4#64) (.own 1) st1.curV0 ∗
      ptsTo32 (addr + 8#64) (.own 1) st1.curV1 ∗
      ▷ (if st1.phase % 2 = 0 then P st1.curV0 st1.curV1 else emp) ∗
      regsOwnAt tid rb2 ∗ exclMonAt tid none ∗
      codeWords writePc seqLockWriteWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗ P v0' v1' ∗ K))
    (hsplit := entails_of_ac (by ac_rfl))
    (hcont := ?_)
  refine Entails.trans ?_ fupd_intro
  refine Entails.trans (entails_of_ac (Q := iprop(
      (ptsTo32 addr (.own 1) (BitVec.ofNat 32 st1'.phase) ∗
       ptsTo32 (addr + 4#64) (.own 1) st1'.curV0 ∗
       ptsTo32 (addr + 8#64) (.own 1) st1'.curV1 ∗
       seqLockAuth γ.ghost st1' ∗
       ▷ (if st1.phase % 2 = 0 then P st1.curV0 st1.curV1 else emp)) ∗
      (codeWords writePc seqLockWriteWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗
       regsOwnAt tid rb2 ∗ exclMonAt tid none ∗
       seqLockWriting γ ver st1.curV0 st1.curV1 ∗ P v0' v1' ∗ K))) (by dsimp only [st1']; ac_rfl)) ?_
  have hst1'_odd : ¬ (st1'.phase % 2 = 0) := by simp [st1']
  refine sep_mono ?_ ?_
  · refine Entails.trans (sep_mono (BIBase.Entails.refl _) (sep_mono (BIBase.Entails.refl _)
        (sep_mono (BIBase.Entails.refl _) (sep_mono (BIBase.Entails.refl _)
          (Entails.trans affine later_intro))))) ?_
    have hclose := seqLockInv_close_later_raw γ addr P st1' haddr1
      (by simp [st1']; omega) (by simp [st1']; omega) (fun h => False.elim (hst1'_odd h))
    simpa [hst1'_odd] using hclose
  refine wpModeStop_congr_pc (show writePc + 8#64 + 4#64 = writePc + 12#64 by bv_omega) ?_
  exact seqLock_write_body_and_commit halign hsub hbound hrb2_x0_eq hrb2_x0 hrb2_w1 hrb2_w2 hrb2_w3 hpres2

end WriteSpec

/-! ## Section 6: `seqLock_read` (`.div`, Lock-Free Optimistic Reader via Löb Induction) -/

section ReadSpec

variable {Extra : Nat → Iris.GFunctor} [InConstG Extra SeqLockGhostUR]

private theorem bv32_ofNat_getLsbD_zero (n : Nat) :
    (BitVec.ofNat 32 n).getLsbD 0 = decide (n % 2 = 1) := by
  have h1 : (BitVec.ofNat 32 n).getLsbD 0 = ((n % 2 ^ 32).testBit 0) := by
    simp [BitVec.getLsbD, BitVec.toNat_ofNat]
  rw [h1, Nat.testBit_zero]
  have hmod : (n % 2 ^ 32) % 2 = n % 2 := by omega
  rw [hmod]

private theorem bv32_ofNat_sub_eq_zero_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = 0#32 ↔ a = b := by
  constructor
  · intro h
    have heq : BitVec.ofNat 32 a = BitVec.ofNat 32 b := by bv_omega
    have hnat := congrArg BitVec.toNat heq
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hnat
    exact hnat
  · intro h; subst h; bv_omega

omit [InConstG Extra SeqLockGhostUR] in
private theorem wpModeStop_step_pure_word
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc pc' : BitVec 64} {word : BitVec 32}
    {rb rb' : MachineRegs} {R : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc word rb = some (pc', rb'))
    (hcont : iprop(regsOwnAt (Extra := Extra) tid rb' ∗ erasedTrace ∗ R) ⊢
      wpModeStop m prog stop tid E pc') :
    iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗ erasedTrace ∗ R) ⊢
      wpModeStop m prog stop tid E pc := by
  refine wpModeStop_step_run (wpOneStep_evalPureWord halign heval)
    (R := iprop(erasedTrace ∗ R))
    (hsplit := by
      refine Entails.trans (entails_of_ac (Q := iprop(erasedTrace ∗
        codeWord pc word ∗ regsOwnAt tid rb ∗ R)) (by ac_rfl)) ?_
      refine Entails.trans (sep_mono (pers_dup erasedTrace) (BIBase.Entails.refl _)) ?_
      exact entails_of_ac (by ac_rfl))
    (hcont := hcont)

/-- Helper for Steps 5–9 of `seqLock_read`: `SUB W4, W1, W4`, `CBNZ W4, #-24`,
`MOV W0, W2`, `MOV W1, W3`, `RET`. -/
private theorem seqLock_read_after_check
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : SeqLockHandle} {addr readPc : BitVec 64}
    {P : BitVec 32 → BitVec 32 → MtIPropFor Extra}
    {rb_orig rb4 : MachineRegs}
    {k st4_phase : Nat} {v0 v1 w0_2 w1_3 : BitVec 32}
    {IH K : MtIPropFor Extra}
    (halign : readPc.toNat % 4 = 0)
    (hk : 2 * k < 2 ^ 32)
    (hphase4 : st4_phase < 2 ^ 32)
    (hconsistent : st4_phase = 2 * k → w0_2 = v0 ∧ w1_3 = v1)
    (hrb4_pres : PreservesCalleeRegs rb_orig rb4)
    (hrb4_x0 : rb4.x0 = addr)
    (hrb4_w1 : rb4.x1.truncate 32 = BitVec.ofNat 32 (2 * k))
    (hrb4_w2 : rb4.x2.truncate 32 = w0_2)
    (hrb4_w3 : rb4.x3.truncate 32 = w1_3)
    (hrb4_w4 : rb4.x4.truncate 32 = BitVec.ofNat 32 st4_phase)
    (hih : ∀ rb_next : MachineRegs,
      PreservesCalleeRegs rb_orig rb_next → rb_next.x0 = addr →
      iprop(IH ∗ codeWords (Extra := Extra) readPc seqLockReadWords ∗
            isSeqLock N γ addr P ∗ erasedTrace ∗ regsOwnAt tid rb_next ∗ K) ⊢
        wpStop prog stop tid E readPc)
    (hK : ∀ rb' : MachineRegs,
      PreservesCalleeRegs rb_orig rb' →
      rb'.x0 = v0.zeroExtend 64 → rb'.x1 = v1.zeroExtend 64 →
      iprop(P v0 v1 ∗ regsOwnAt tid rb' ∗ K) ⊢
        wpStop prog stop tid E rb_orig.x30) :
    iprop(codeWords (Extra := Extra) readPc seqLockReadWords ∗
          isSeqLock N γ addr P ∗
          erasedTrace ∗
          regsOwnAt tid rb4 ∗
          P v0 v1 ∗
          IH ∗ K) ⊢
      wpStop prog stop tid E (readPc + 20#64) := by
  have hpc20 : (readPc + 20#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hpc24 : (readPc + 24#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hpc28 : (readPc + 28#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hpc32 : (readPc + 32#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hpc36 : (readPc + 36#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hcw5 : codeWords (Extra := Extra) readPc seqLockReadWords ⊢
      iprop(codeWord (readPc + 20#64) 0x4B040024#32 ∗ codeWords readPc seqLockReadWords) :=
    codeWords_extract 5 rfl (by bv_omega)
  have hcw6 : codeWords (Extra := Extra) readPc seqLockReadWords ⊢
      iprop(codeWord (readPc + 24#64) 0x35FFFF44#32 ∗ codeWords readPc seqLockReadWords) :=
    codeWords_extract 6 rfl (by bv_omega)
  have hcw7 : codeWords (Extra := Extra) readPc seqLockReadWords ⊢
      iprop(codeWord (readPc + 28#64) 0x2A0203E0#32 ∗ codeWords readPc seqLockReadWords) :=
    codeWords_extract 7 rfl (by bv_omega)
  have hcw8 : codeWords (Extra := Extra) readPc seqLockReadWords ⊢
      iprop(codeWord (readPc + 32#64) 0x2A0303E1#32 ∗ codeWords readPc seqLockReadWords) :=
    codeWords_extract 8 rfl (by bv_omega)
  have hcw9 : codeWords (Extra := Extra) readPc seqLockReadWords ⊢
      iprop(codeWord (readPc + 36#64) 0xD65F03C0#32 ∗ codeWords readPc seqLockReadWords) :=
    codeWords_extract 9 rfl (by bv_omega)
  let rb5 := rb4.writeReg .W32 .x4 ((rb4.x1.truncate 32 - rb4.x4.truncate 32).zeroExtend 64)
  have hrb5_pres : PreservesCalleeRegs rb_orig rb5 :=
    hrb4_pres.trans (preservesCalleeRegs_writeReg_x4 _ _)
  have hrb5_x0 : rb5.x0 = addr := by
    simpa [rb5, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr] using hrb4_x0
  have hrb5_w2 : rb5.x2.truncate 32 = w0_2 := by
    simpa [rb5, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr] using hrb4_w2
  have hrb5_w3 : rb5.x3.truncate 32 = w1_3 := by
    simpa [rb5, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr] using hrb4_w3
  have hrb5_w4 : rb5.x4.truncate 32 = BitVec.ofNat 32 (2 * k) - BitVec.ofNat 32 st4_phase := by
    simp [rb5, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
      hrb4_w1, hrb4_w4]
  -- Step 5 (+0x14): SUB W4, W1, W4
  rw [← wpModeStop_div]
  refine Entails.trans (sep_mono hcw5 (BIBase.Entails.refl _)) ?_
  refine Entails.trans (entails_of_ac (Q := iprop(
      codeWord (readPc + 20#64) 0x4B040024#32 ∗ regsOwnAt tid rb4 ∗ erasedTrace ∗
      (codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗ P v0 v1 ∗ IH ∗ K))) (by ac_rfl)) ?_
  refine wpModeStop_step_pure_word hpc20 (eval_sub_w4_w1_w4 (readPc + 20#64) rb4) ?_
  change iprop(regsOwnAt tid rb5 ∗ erasedTrace ∗
    (codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗ P v0 v1 ∗ IH ∗ K)) ⊢ _
  refine wpModeStop_congr_pc (show readPc + 20#64 + 4#64 = readPc + 24#64 by bv_omega) ?_
  -- Step 6 (+0x18): CBNZ W4, #-24
  by_cases hmatch : st4_phase = 2 * k
  · -- Sequence counter matched: consistent snapshot!
    have hdiff_zero : rb5.x4.truncate 32 = 0#32 := by
      rw [hrb5_w4]
      exact (bv32_ofNat_sub_eq_zero_iff hk hphase4).mpr hmatch.symm
    have hcbnz : evalPureWord? (readPc + 24#64) 0x35FFFF44#32 rb5 =
        some (readPc + 24#64 + 4#64, rb5) := by
      have h := eval_cbnz_w4_neg24 (readPc + 24#64) rb5
      simpa [hdiff_zero] using h
    have ⟨hw0_eq, hw1_eq⟩ := hconsistent hmatch
    refine Entails.trans (entails_of_ac (Q := iprop(
        codeWords readPc seqLockReadWords ∗
        (regsOwnAt tid rb5 ∗ erasedTrace ∗ isSeqLock N γ addr P ∗ P v0 v1 ∗ IH ∗ K))) (by ac_rfl)) ?_
    refine Entails.trans (sep_mono hcw6 (BIBase.Entails.refl _)) ?_
    refine Entails.trans (entails_of_ac (Q := iprop(
        codeWord (readPc + 24#64) 0x35FFFF44#32 ∗ regsOwnAt tid rb5 ∗ erasedTrace ∗
        (codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗ P v0 v1 ∗ IH ∗ K))) (by ac_rfl)) ?_
    refine wpModeStop_step_pure_word hpc24 hcbnz ?_
    refine wpModeStop_congr_pc (show readPc + 24#64 + 4#64 = readPc + 28#64 by bv_omega) ?_
    -- Step 7 (+0x1c): MOV W0, W2
    let rb6 := rb5.writeReg .W32 .x0 ((rb5.x2.truncate 32).zeroExtend 64)
    have hrb6_pres : PreservesCalleeRegs rb_orig rb6 :=
      hrb5_pres.trans (preservesCalleeRegs_writeReg_x0 _ _)
    have hrb6_x0 : rb6.x0 = v0.zeroExtend 64 := by
      simp [rb6, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
        hrb5_w2, hw0_eq]
    have hrb6_w3 : rb6.x3.truncate 32 = v1 := by
      simp [rb6, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
        hrb5_w3, hw1_eq]
    refine Entails.trans (entails_of_ac (Q := iprop(
        codeWords readPc seqLockReadWords ∗
        (regsOwnAt tid rb5 ∗ erasedTrace ∗ isSeqLock N γ addr P ∗ P v0 v1 ∗ IH ∗ K))) (by ac_rfl)) ?_
    refine Entails.trans (sep_mono hcw7 (BIBase.Entails.refl _)) ?_
    refine Entails.trans (entails_of_ac (Q := iprop(
        codeWord (readPc + 28#64) 0x2A0203E0#32 ∗ regsOwnAt tid rb5 ∗ erasedTrace ∗
        (codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗ P v0 v1 ∗ IH ∗ K))) (by ac_rfl)) ?_
    refine wpModeStop_step_pure_word hpc28 (eval_mov_w0_w2 (readPc + 28#64) rb5) ?_
    change iprop(regsOwnAt tid rb6 ∗ erasedTrace ∗
      (codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗ P v0 v1 ∗ IH ∗ K)) ⊢ _
    refine wpModeStop_congr_pc (show readPc + 28#64 + 4#64 = readPc + 32#64 by bv_omega) ?_
    -- Step 8 (+0x20): MOV W1, W3
    let rb7 := rb6.writeReg .W32 .x1 ((rb6.x3.truncate 32).zeroExtend 64)
    have hrb7_pres : PreservesCalleeRegs rb_orig rb7 :=
      hrb6_pres.trans (preservesCalleeRegs_writeReg_x1 _ _)
    have hrb7_x0 : rb7.x0 = v0.zeroExtend 64 := by
      simpa [rb7, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr] using hrb6_x0
    have hrb7_x1 : rb7.x1 = v1.zeroExtend 64 := by
      simp [rb7, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, hrb6_w3]
    have hrb7_x30 : rb7.x30 = rb_orig.x30 := hrb7_pres.x30_eq
    refine Entails.trans (entails_of_ac (Q := iprop(
        codeWords readPc seqLockReadWords ∗
        (regsOwnAt tid rb6 ∗ erasedTrace ∗ isSeqLock N γ addr P ∗ P v0 v1 ∗ IH ∗ K))) (by ac_rfl)) ?_
    refine Entails.trans (sep_mono hcw8 (BIBase.Entails.refl _)) ?_
    refine Entails.trans (entails_of_ac (Q := iprop(
        codeWord (readPc + 32#64) 0x2A0303E1#32 ∗ regsOwnAt tid rb6 ∗ erasedTrace ∗
        (codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗ P v0 v1 ∗ IH ∗ K))) (by ac_rfl)) ?_
    refine wpModeStop_step_pure_word hpc32 (eval_mov_w1_w3 (readPc + 32#64) rb6) ?_
    change iprop(regsOwnAt tid rb7 ∗ erasedTrace ∗
      (codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗ P v0 v1 ∗ IH ∗ K)) ⊢ _
    refine wpModeStop_congr_pc (show readPc + 32#64 + 4#64 = readPc + 36#64 by bv_omega) ?_
    -- Step 9 (+0x24): RET
    refine Entails.trans (entails_of_ac (Q := iprop(
        codeWords readPc seqLockReadWords ∗
        (regsOwnAt tid rb7 ∗ erasedTrace ∗ isSeqLock N γ addr P ∗ P v0 v1 ∗ IH ∗ K))) (by ac_rfl)) ?_
    refine Entails.trans (sep_mono hcw9 (BIBase.Entails.refl _)) ?_
    refine Entails.trans (entails_of_ac (Q := iprop(
        codeWord (readPc + 36#64) 0xD65F03C0#32 ∗ regsOwnAt tid rb7 ∗ erasedTrace ∗
        (codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗ P v0 v1 ∗ IH ∗ K))) (by ac_rfl)) ?_
    refine wpModeStop_step_pure_word hpc36 (eval_ret (readPc + 36#64) rb7) ?_
    refine wpModeStop_congr_pc hrb7_x30 ?_
    refine Entails.trans (entails_of_ac (Q := iprop(
        (P v0 v1 ∗ regsOwnAt tid rb7 ∗ K) ∗
        (erasedTrace ∗ codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗ IH))) (by ac_rfl)) ?_
    refine Entails.trans sep_drop_r ?_
    rw [wpModeStop_div]
    exact hK rb7 hrb7_pres hrb7_x0 hrb7_x1
  · -- Sequence counter changed: jump back to loop header (`readPc`) and apply `IH`.
    have hdiff_ne : rb5.x4.truncate 32 ≠ 0#32 := by
      rw [hrb5_w4]
      intro hzero
      exact hmatch ((bv32_ofNat_sub_eq_zero_iff hk hphase4).mp hzero).symm
    have hcbnz : evalPureWord? (readPc + 24#64) 0x35FFFF44#32 rb5 =
        some (readPc + 24#64 + (-24#64), rb5) := by
      have h := eval_cbnz_w4_neg24 (readPc + 24#64) rb5
      simpa [hdiff_ne] using h
    refine Entails.trans (entails_of_ac (Q := iprop(
        codeWords readPc seqLockReadWords ∗
        (regsOwnAt tid rb5 ∗ erasedTrace ∗ isSeqLock N γ addr P ∗ P v0 v1 ∗ IH ∗ K))) (by ac_rfl)) ?_
    refine Entails.trans (sep_mono hcw6 (BIBase.Entails.refl _)) ?_
    refine Entails.trans (entails_of_ac (Q := iprop(
        codeWord (readPc + 24#64) 0x35FFFF44#32 ∗ regsOwnAt tid rb5 ∗ erasedTrace ∗
        (codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗ P v0 v1 ∗ IH ∗ K))) (by ac_rfl)) ?_
    refine wpModeStop_step_pure_word hpc24 hcbnz ?_
    refine wpModeStop_congr_pc (show readPc + 24#64 + (-24#64) = readPc by bv_omega) ?_
    refine Entails.trans (entails_of_ac (Q := iprop(
        (IH ∗ codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗
         erasedTrace ∗ regsOwnAt tid rb5 ∗ K) ∗ P v0 v1)) (by ac_rfl)) ?_
    refine Entails.trans sep_drop_r ?_
    rw [wpModeStop_div]
    exact hih rb5 hrb5_pres hrb5_x0

/-- Helper for Step 4 of `seqLock_read`: `LDAR W4, [X0]` at `+0x10`. -/
private theorem seqLock_read_step4
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : SeqLockHandle} {addr readPc : BitVec 64}
    {P : BitVec 32 → BitVec 32 → MtIPropFor Extra}
    {rb_orig rb3 : MachineRegs}
    {k : Nat} {v0 v1 w0_2 w1_3 : BitVec 32}
    {obs IH K : MtIPropFor Extra}
    (halign : readPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hk : 2 * k < 2 ^ 32)
    (hrb3_pres : PreservesCalleeRegs rb_orig rb3)
    (hrb3_x0 : rb3.x0 = addr)
    (hrb3_w1 : rb3.x1.truncate 32 = BitVec.ofNat 32 (2 * k))
    (hrb3_w2 : rb3.x2.truncate 32 = w0_2)
    (hrb3_w3 : rb3.x3.truncate 32 = w1_3)
    (hobs : ∀ st : SeqLockAuthState,
      iprop(seqLockAuth (Extra := Extra) γ.ghost st ∗ obs) ⊢
        iprop(⌜st.phase = 2 * k → w0_2 = v0 ∧ w1_3 = v1⌝))
    (hih : ∀ rb_next : MachineRegs,
      PreservesCalleeRegs rb_orig rb_next → rb_next.x0 = addr →
      iprop(IH ∗ codeWords (Extra := Extra) readPc seqLockReadWords ∗
            isSeqLock N γ addr P ∗ erasedTrace ∗ regsOwnAt tid rb_next ∗ K) ⊢
        wpStop prog stop tid E readPc)
    (hK : ∀ rb' : MachineRegs,
      PreservesCalleeRegs rb_orig rb' →
      rb'.x0 = v0.zeroExtend 64 → rb'.x1 = v1.zeroExtend 64 →
      iprop(P v0 v1 ∗ regsOwnAt tid rb' ∗ K) ⊢
        wpStop prog stop tid E rb_orig.x30) :
    iprop(codeWords (Extra := Extra) readPc seqLockReadWords ∗
          isSeqLock N γ addr P ∗
          erasedTrace ∗
          regsOwnAt tid rb3 ∗
          (£ 1 : MtIPropFor Extra) ∗
          P v0 v1 ∗
          obs ∗
          IH ∗ K) ⊢
      wpStop prog stop tid E (readPc + 16#64) := by
  have hpc16 : (readPc + 16#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hcw4 : codeWords (Extra := Extra) readPc seqLockReadWords ⊢
      iprop(codeWord (readPc + 16#64) 0x88DFFC04#32 ∗ codeWords readPc seqLockReadWords) :=
    codeWords_extract 4 rfl (by bv_omega)
  have hread3 : rb3.readReg64 .x0 = addr := by
    simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hrb3_x0
  refine wpStop_step_seqLockInv_lc γ addr P hsub
    (R := iprop(codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗
      erasedTrace ∗ regsOwnAt tid rb3 ∗ P v0 v1 ∗ obs ∗ IH ∗ K))
    (hsplit := by
      refine Entails.trans (entails_of_ac (Q := iprop(isSeqLock N γ addr P ∗
        (£ 1 : MtIPropFor Extra) ∗
        codeWords readPc seqLockReadWords ∗ erasedTrace ∗ regsOwnAt tid rb3 ∗
        P v0 v1 ∗ obs ∗ IH ∗ K)) (by ac_rfl)) ?_
      refine Entails.trans (sep_mono (pers_dup (isSeqLock N γ addr P)) (BIBase.Entails.refl _)) ?_
      exact entails_of_ac (by ac_rfl))
    (fun st4 haddr4 hphase4 hlen4 hhist4 => ?_)
  refine Entails.trans (entails_of_ac (Q := iprop(
      (seqLockAuth γ.ghost st4 ∗ obs) ∗
      ptsTo32 addr (.own 1) (BitVec.ofNat 32 st4.phase) ∗
      ptsTo32 (addr + 4#64) (.own 1) st4.curV0 ∗
      ptsTo32 (addr + 8#64) (.own 1) st4.curV1 ∗
      (if st4.phase % 2 = 0 then P st4.curV0 st4.curV1 else emp) ∗
      codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗
      erasedTrace ∗ regsOwnAt tid rb3 ∗ P v0 v1 ∗ IH ∗ K)) (by ac_rfl)) ?_
  refine Entails.trans (sep_mono (entails_pure_sep_self (hobs st4)) (BIBase.Entails.refl _)) ?_
  refine Entails.trans sep_assoc.mp ?_
  refine pure_sep_elim_l fun hconsistent => ?_
  -- Step 4 (+0x10): LDAR W4, [X0]
  let rb4 := rb3.writeReg .W32 .x4 ((BitVec.ofNat 32 st4.phase).zeroExtend 64)
  have hrb4_pres : PreservesCalleeRegs rb_orig rb4 :=
    hrb3_pres.trans (preservesCalleeRegs_writeReg_x4 _ _)
  have hrb4_x0 : rb4.x0 = addr := by
    simpa [rb4, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr] using hrb3_x0
  have hrb4_w1 : rb4.x1.truncate 32 = BitVec.ofNat 32 (2 * k) := by
    simpa [rb4, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr] using hrb3_w1
  have hrb4_w2 : rb4.x2.truncate 32 = w0_2 := by
    simpa [rb4, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr] using hrb3_w2
  have hrb4_w3 : rb4.x3.truncate 32 = w1_3 := by
    simpa [rb4, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr] using hrb3_w3
  have hrb4_w4 : rb4.x4.truncate 32 = BitVec.ofNat 32 st4.phase := by
    simp [rb4, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  refine Entails.trans (entails_of_ac (Q := iprop(
      codeWords readPc seqLockReadWords ∗
      (seqLockAuth γ.ghost st4 ∗ obs ∗
       ptsTo32 addr (.own 1) (BitVec.ofNat 32 st4.phase) ∗
       ptsTo32 (addr + 4#64) (.own 1) st4.curV0 ∗
       ptsTo32 (addr + 8#64) (.own 1) st4.curV1 ∗
       (if st4.phase % 2 = 0 then P st4.curV0 st4.curV1 else emp) ∗
       isSeqLock N γ addr P ∗ erasedTrace ∗ regsOwnAt tid rb3 ∗
       P v0 v1 ∗ IH ∗ K))) (by ac_rfl)) ?_
  refine Entails.trans (sep_mono hcw4 (BIBase.Entails.refl _)) ?_
  refine wpOneStepModeStop_div_run_of_tot
    (wpOneStep_ldar32 (v := BitVec.ofNat 32 st4.phase) hpc16 (by decide : Arm64.decode 0x88DFFC04#32 = some (.ldarStlr .W32 true .x0 .x4))
      (by decide) hread3 haddr4)
    (R := iprop(codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗
      ptsTo32 (addr + 4#64) (.own 1) st4.curV0 ∗ ptsTo32 (addr + 8#64) (.own 1) st4.curV1 ∗
      seqLockAuth γ.ghost st4 ∗
      (if st4.phase % 2 = 0 then P st4.curV0 st4.curV1 else emp) ∗
      P v0 v1 ∗ obs ∗ IH ∗ K))
    (hsplit := by
      refine Entails.trans (entails_of_ac (Q := iprop(erasedTrace ∗
        codeWord (readPc + 16#64) 0x88DFFC04#32 ∗ regsOwnAt tid rb3 ∗
        ptsTo32 addr (.own 1) (BitVec.ofNat 32 st4.phase) ∗
        codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗
        ptsTo32 (addr + 4#64) (.own 1) st4.curV0 ∗ ptsTo32 (addr + 8#64) (.own 1) st4.curV1 ∗
        seqLockAuth γ.ghost st4 ∗
        (if st4.phase % 2 = 0 then P st4.curV0 st4.curV1 else emp) ∗
        P v0 v1 ∗ obs ∗ IH ∗ K)) (by ac_rfl)) ?_
      refine Entails.trans (sep_mono (pers_dup erasedTrace) (BIBase.Entails.refl _)) ?_
      exact entails_of_ac (by ac_rfl))
    (hcont := ?_)
  refine Entails.trans ?_ fupd_intro
  refine Entails.trans (entails_of_ac (Q := iprop(
      (ptsTo32 addr (.own 1) (BitVec.ofNat 32 st4.phase) ∗
       ptsTo32 (addr + 4#64) (.own 1) st4.curV0 ∗
       ptsTo32 (addr + 8#64) (.own 1) st4.curV1 ∗
       seqLockAuth γ.ghost st4 ∗
       (if st4.phase % 2 = 0 then P st4.curV0 st4.curV1 else emp)) ∗
      ((codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗
        regsOwnAt tid rb4 ∗ P v0 v1 ∗ IH ∗ K) ∗
       ((£ 1 : MtIPropFor Extra) ∗ obs)))) (by dsimp only [rb4]; ac_rfl)) ?_
  refine sep_mono (seqLockInv_close_raw γ addr P st4 haddr4 hphase4 hlen4 hhist4) ?_
  rw [threadContOf_runnable]
  refine Entails.trans sep_drop_r ?_
  refine wpStop_congr_pc (show readPc + 16#64 + 4#64 = readPc + 20#64 by bv_omega) ?_
  exact seqLock_read_after_check halign hk hphase4 hconsistent
    hrb4_pres hrb4_x0 hrb4_w1 hrb4_w2 hrb4_w3 hrb4_w4 hih hK

/-- Helper for Step 3 of `seqLock_read`: `LDR W3, [X0, #8]` at `+0x0c`. -/
private theorem seqLock_read_step3
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : SeqLockHandle} {addr readPc : BitVec 64}
    {P : BitVec 32 → BitVec 32 → MtIPropFor Extra}
    {rb_orig rb2 : MachineRegs}
    {k : Nat} {v0 v1 w0_2 : BitVec 32}
    {obs2 IH K : MtIPropFor Extra}
    (halign : readPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hk : 2 * k < 2 ^ 32)
    (hrb2_pres : PreservesCalleeRegs rb_orig rb2)
    (hrb2_x0 : rb2.x0 = addr)
    (hrb2_w1 : rb2.x1.truncate 32 = BitVec.ofNat 32 (2 * k))
    (hrb2_w2 : rb2.x2.truncate 32 = w0_2)
    (hobs2 : ∀ st : SeqLockAuthState,
      iprop(seqLockAuth (Extra := Extra) γ.ghost st ∗ obs2) ⊢
        iprop(⌜st.phase = 2 * k → w0_2 = v0⌝))
    (hih : ∀ rb_next : MachineRegs,
      PreservesCalleeRegs rb_orig rb_next → rb_next.x0 = addr →
      iprop(IH ∗ codeWords (Extra := Extra) readPc seqLockReadWords ∗
            isSeqLock N γ addr P ∗ erasedTrace ∗ regsOwnAt tid rb_next ∗ K) ⊢
        wpStop prog stop tid E readPc)
    (hK : ∀ rb' : MachineRegs,
      PreservesCalleeRegs rb_orig rb' →
      rb'.x0 = v0.zeroExtend 64 → rb'.x1 = v1.zeroExtend 64 →
      iprop(P v0 v1 ∗ regsOwnAt tid rb' ∗ K) ⊢
        wpStop prog stop tid E rb_orig.x30) :
    iprop(codeWords (Extra := Extra) readPc seqLockReadWords ∗
          isSeqLock N γ addr P ∗
          erasedTrace ∗
          regsOwnAt tid rb2 ∗
          (£ 1 : MtIPropFor Extra) ∗
          seqLockPhaseLb γ (2 * k) ∗
          seqLockSnap γ k v0 v1 ∗
          P v0 v1 ∗
          obs2 ∗
          IH ∗ K) ⊢
      wpStop prog stop tid E (readPc + 12#64) := by
  have hpc12 : (readPc + 12#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hcw3 : codeWords (Extra := Extra) readPc seqLockReadWords ⊢
      iprop(codeWord (readPc + 12#64) 0xB9400803#32 ∗ codeWords readPc seqLockReadWords) :=
    codeWords_extract 3 rfl (by bv_omega)
  have hread2_8 : rb2.readReg64 .x0 + 8#64 = addr + 8#64 := by
    have hx : rb2.readReg64 .x0 = addr := by
      simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hrb2_x0
    rw [hx]
  refine wpStop_step_seqLockInv_lc γ addr P hsub
    (R := iprop(codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗
      erasedTrace ∗ regsOwnAt tid rb2 ∗ seqLockPhaseLb γ (2 * k) ∗
      seqLockSnap γ k v0 v1 ∗ P v0 v1 ∗ obs2 ∗ IH ∗ K))
    (hsplit := by
      refine Entails.trans (entails_of_ac (Q := iprop(isSeqLock N γ addr P ∗
        (£ 1 : MtIPropFor Extra) ∗
        codeWords readPc seqLockReadWords ∗ erasedTrace ∗ regsOwnAt tid rb2 ∗
        seqLockPhaseLb γ (2 * k) ∗ seqLockSnap γ k v0 v1 ∗ P v0 v1 ∗ obs2 ∗ IH ∗ K)) (by ac_rfl)) ?_
      refine Entails.trans (sep_mono (pers_dup (isSeqLock N γ addr P)) (BIBase.Entails.refl _)) ?_
      exact entails_of_ac (by ac_rfl))
    (fun st3 haddr3 hphase3 hlen3 hhist3 => ?_)
  -- Extract `2 * k ≤ st3.phase` and `st3.hist[k]? = some (v0, v1)`.
  refine Entails.trans (entails_of_ac (Q := iprop(
      (seqLockAuth γ.ghost st3 ∗ seqLockPhaseLb γ (2 * k)) ∗
      seqLockSnap γ k v0 v1 ∗
      ptsTo32 addr (.own 1) (BitVec.ofNat 32 st3.phase) ∗
      ptsTo32 (addr + 4#64) (.own 1) st3.curV0 ∗
      ptsTo32 (addr + 8#64) (.own 1) st3.curV1 ∗
      (if st3.phase % 2 = 0 then P st3.curV0 st3.curV1 else emp) ∗
      codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗
      erasedTrace ∗ regsOwnAt tid rb2 ∗ P v0 v1 ∗ obs2 ∗ IH ∗ K)) (by ac_rfl)) ?_
  refine Entails.trans (sep_mono (entails_pure_sep_self (seqLockAuth_phaseLb_le γ st3 (2 * k)))
    (BIBase.Entails.refl _)) ?_
  refine Entails.trans sep_assoc.mp ?_
  refine pure_sep_elim_l fun hle3 => ?_
  refine Entails.trans (entails_of_ac (Q := iprop(
      (seqLockAuth γ.ghost st3 ∗ seqLockSnap γ k v0 v1) ∗
      seqLockPhaseLb γ (2 * k) ∗
      ptsTo32 addr (.own 1) (BitVec.ofNat 32 st3.phase) ∗
      ptsTo32 (addr + 4#64) (.own 1) st3.curV0 ∗
      ptsTo32 (addr + 8#64) (.own 1) st3.curV1 ∗
      (if st3.phase % 2 = 0 then P st3.curV0 st3.curV1 else emp) ∗
      codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗
      erasedTrace ∗ regsOwnAt tid rb2 ∗ P v0 v1 ∗ obs2 ∗ IH ∗ K)) (by ac_rfl)) ?_
  refine Entails.trans (sep_mono (entails_pure_sep_self (seqLockAuth_snap_lookup γ st3 k v0 v1))
    (BIBase.Entails.refl _)) ?_
  refine Entails.trans sep_assoc.mp ?_
  refine pure_sep_elim_l fun hsnap3 => ?_
  let rb3 := rb2.writeReg .W32 .x3 (st3.curV1.zeroExtend 64)
  have hrb3_pres : PreservesCalleeRegs rb_orig rb3 :=
    hrb2_pres.trans (preservesCalleeRegs_writeReg_x3 _ _)
  have hrb3_x0 : rb3.x0 = addr := by
    simpa [rb3, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr] using hrb2_x0
  have hrb3_w1 : rb3.x1.truncate 32 = BitVec.ofNat 32 (2 * k) := by
    simpa [rb3, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr] using hrb2_w1
  have hrb3_w2 : rb3.x2.truncate 32 = w0_2 := by
    simpa [rb3, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr] using hrb2_w2
  have hrb3_w3 : rb3.x3.truncate 32 = st3.curV1 := by
    simp [rb3, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  by_cases heq3 : st3.phase = 2 * k
  · -- Same quiescent phase: `st3.curV1 = v1`!
    have hst3_v1 : st3.curV1 = v1 := by
      have heven3 : st3.phase % 2 = 0 := by omega
      have hdiv3 : st3.phase / 2 = k := by omega
      have hcur := hhist3 heven3
      rw [hdiv3, hsnap3] at hcur
      exact (Prod.mk.inj (Option.some.inj hcur)).2.symm
    refine Entails.trans (entails_of_ac (Q := iprop(
        codeWords readPc seqLockReadWords ∗
        (seqLockAuth γ.ghost st3 ∗ seqLockSnap γ k v0 v1 ∗ seqLockPhaseLb γ (2 * k) ∗
         ptsTo32 addr (.own 1) (BitVec.ofNat 32 st3.phase) ∗
         ptsTo32 (addr + 4#64) (.own 1) st3.curV0 ∗
         ptsTo32 (addr + 8#64) (.own 1) st3.curV1 ∗
         (if st3.phase % 2 = 0 then P st3.curV0 st3.curV1 else emp) ∗
         isSeqLock N γ addr P ∗ erasedTrace ∗ regsOwnAt tid rb2 ∗
         P v0 v1 ∗ obs2 ∗ IH ∗ K))) (by ac_rfl)) ?_
    refine Entails.trans (sep_mono hcw3 (BIBase.Entails.refl _)) ?_
    refine wpOneStepModeStop_div_run_of_tot
      (wpOneStep_ldr32 (v := st3.curV1) hpc12 (by decide : Arm64.decode 0xB9400803#32 = some (.ldr .W32 .W32 false .x3 (.Offset .x0 8#64))) (by decide) hread2_8)
      (R := iprop(codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗
        ptsTo32 addr (.own 1) (BitVec.ofNat 32 st3.phase) ∗
        ptsTo32 (addr + 4#64) (.own 1) st3.curV0 ∗
        seqLockAuth γ.ghost st3 ∗
        (if st3.phase % 2 = 0 then P st3.curV0 st3.curV1 else emp) ∗
        seqLockPhaseLb γ (2 * k) ∗ seqLockSnap γ k v0 v1 ∗ P v0 v1 ∗ obs2 ∗ IH ∗ K))
      (hsplit := by
        refine Entails.trans (entails_of_ac (Q := iprop(erasedTrace ∗
          codeWord (readPc + 12#64) 0xB9400803#32 ∗ regsOwnAt tid rb2 ∗
          ptsTo32 (addr + 8#64) (.own 1) st3.curV1 ∗
          codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗
          ptsTo32 addr (.own 1) (BitVec.ofNat 32 st3.phase) ∗
          ptsTo32 (addr + 4#64) (.own 1) st3.curV0 ∗
          seqLockAuth γ.ghost st3 ∗
          (if st3.phase % 2 = 0 then P st3.curV0 st3.curV1 else emp) ∗
          seqLockPhaseLb γ (2 * k) ∗ seqLockSnap γ k v0 v1 ∗ P v0 v1 ∗ obs2 ∗ IH ∗ K)) (by ac_rfl)) ?_
        refine Entails.trans (sep_mono (pers_dup erasedTrace) (BIBase.Entails.refl _)) ?_
        exact entails_of_ac (by ac_rfl))
      (hcont := ?_)
    refine Entails.trans ?_ fupd_intro
    refine Entails.trans (entails_of_ac (Q := iprop(
        (ptsTo32 addr (.own 1) (BitVec.ofNat 32 st3.phase) ∗
         ptsTo32 (addr + 4#64) (.own 1) st3.curV0 ∗
         ptsTo32 (addr + 8#64) (.own 1) st3.curV1 ∗
         seqLockAuth γ.ghost st3 ∗
         (if st3.phase % 2 = 0 then P st3.curV0 st3.curV1 else emp)) ∗
        ((codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗
          regsOwnAt tid rb3 ∗ (£ 1 : MtIPropFor Extra) ∗ P v0 v1 ∗ obs2 ∗ IH ∗ K) ∗
         (seqLockPhaseLb γ (2 * k) ∗ seqLockSnap γ k v0 v1)))) (by dsimp only [rb3]; ac_rfl)) ?_
    refine sep_mono (seqLockInv_close_raw γ addr P st3 haddr3 hphase3 hlen3 hhist3) ?_
    rw [threadContOf_runnable]
    refine Entails.trans sep_drop_r ?_
    refine wpStop_congr_pc (show readPc + 12#64 + 4#64 = readPc + 16#64 by bv_omega) ?_
    exact seqLock_read_step4 halign hsub hk hrb3_pres hrb3_x0 hrb3_w1 hrb3_w2 hrb3_w3
      (fun st => Entails.trans (hobs2 st) (pure_elim' fun hw0 => pure_intro fun hp => ⟨hw0 hp, hst3_v1⟩))
      hih hK
  · -- Writer has advanced past `2 * k`: mint `seqLockPhaseLb γ (2 * k + 1)`!
    refine Entails.trans (entails_of_ac (Q := iprop(
        seqLockAuth γ.ghost st3 ∗
        (seqLockSnap γ k v0 v1 ∗ seqLockPhaseLb γ (2 * k) ∗
         ptsTo32 addr (.own 1) (BitVec.ofNat 32 st3.phase) ∗
         ptsTo32 (addr + 4#64) (.own 1) st3.curV0 ∗
         ptsTo32 (addr + 8#64) (.own 1) st3.curV1 ∗
         (if st3.phase % 2 = 0 then P st3.curV0 st3.curV1 else emp) ∗
         codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗
         erasedTrace ∗ regsOwnAt tid rb2 ∗ P v0 v1 ∗ obs2 ∗ IH ∗ K))) (by ac_rfl)) ?_
    refine Entails.trans (sep_mono (seqLockAuth_get_phaseLb γ st3 (lb := 2 * k + 1) (by omega))
      (BIBase.Entails.refl _)) ?_
    refine Entails.trans Iris.bupd_frame_right ?_
    refine Entails.trans (bupd_fupd (E := E \ N.mask)) ?_
    refine Entails.trans ?_ fupd_wpOneStepModeStop
    refine fupd_mono ?_
    refine Entails.trans (entails_of_ac (Q := iprop(
        codeWords readPc seqLockReadWords ∗
        (seqLockAuth γ.ghost st3 ∗ seqLockPhaseLb γ (2 * k + 1) ∗
         seqLockSnap γ k v0 v1 ∗ seqLockPhaseLb γ (2 * k) ∗
         ptsTo32 addr (.own 1) (BitVec.ofNat 32 st3.phase) ∗
         ptsTo32 (addr + 4#64) (.own 1) st3.curV0 ∗
         ptsTo32 (addr + 8#64) (.own 1) st3.curV1 ∗
         (if st3.phase % 2 = 0 then P st3.curV0 st3.curV1 else emp) ∗
         isSeqLock N γ addr P ∗ erasedTrace ∗ regsOwnAt tid rb2 ∗
         P v0 v1 ∗ obs2 ∗ IH ∗ K))) (by ac_rfl)) ?_
    refine Entails.trans (sep_mono hcw3 (BIBase.Entails.refl _)) ?_
    refine wpOneStepModeStop_div_run_of_tot
      (wpOneStep_ldr32 (v := st3.curV1) hpc12 (by decide : Arm64.decode 0xB9400803#32 = some (.ldr .W32 .W32 false .x3 (.Offset .x0 8#64))) (by decide) hread2_8)
      (R := iprop(codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗
        ptsTo32 addr (.own 1) (BitVec.ofNat 32 st3.phase) ∗
        ptsTo32 (addr + 4#64) (.own 1) st3.curV0 ∗
        seqLockAuth γ.ghost st3 ∗
        (if st3.phase % 2 = 0 then P st3.curV0 st3.curV1 else emp) ∗
        seqLockPhaseLb γ (2 * k + 1) ∗ seqLockPhaseLb γ (2 * k) ∗ seqLockSnap γ k v0 v1 ∗
        P v0 v1 ∗ obs2 ∗ IH ∗ K))
      (hsplit := by
        refine Entails.trans (entails_of_ac (Q := iprop(erasedTrace ∗
          codeWord (readPc + 12#64) 0xB9400803#32 ∗ regsOwnAt tid rb2 ∗
          ptsTo32 (addr + 8#64) (.own 1) st3.curV1 ∗
          codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗
          ptsTo32 addr (.own 1) (BitVec.ofNat 32 st3.phase) ∗
          ptsTo32 (addr + 4#64) (.own 1) st3.curV0 ∗
          seqLockAuth γ.ghost st3 ∗
          (if st3.phase % 2 = 0 then P st3.curV0 st3.curV1 else emp) ∗
          seqLockPhaseLb γ (2 * k + 1) ∗ seqLockPhaseLb γ (2 * k) ∗ seqLockSnap γ k v0 v1 ∗
          P v0 v1 ∗ obs2 ∗ IH ∗ K)) (by ac_rfl)) ?_
        refine Entails.trans (sep_mono (pers_dup erasedTrace) (BIBase.Entails.refl _)) ?_
        exact entails_of_ac (by ac_rfl))
      (hcont := ?_)
    refine Entails.trans ?_ fupd_intro
    refine Entails.trans (entails_of_ac (Q := iprop(
        (ptsTo32 addr (.own 1) (BitVec.ofNat 32 st3.phase) ∗
         ptsTo32 (addr + 4#64) (.own 1) st3.curV0 ∗
         ptsTo32 (addr + 8#64) (.own 1) st3.curV1 ∗
         seqLockAuth γ.ghost st3 ∗
         (if st3.phase % 2 = 0 then P st3.curV0 st3.curV1 else emp)) ∗
        ((codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗
          regsOwnAt tid rb3 ∗ (£ 1 : MtIPropFor Extra) ∗ P v0 v1 ∗
          seqLockPhaseLb γ (2 * k + 1) ∗ IH ∗ K) ∗
         (seqLockPhaseLb γ (2 * k) ∗ seqLockSnap γ k v0 v1 ∗ obs2)))) (by dsimp only [rb3]; ac_rfl)) ?_
    refine sep_mono (seqLockInv_close_raw γ addr P st3 haddr3 hphase3 hlen3 hhist3) ?_
    rw [threadContOf_runnable]
    refine Entails.trans sep_drop_r ?_
    refine wpStop_congr_pc (show readPc + 12#64 + 4#64 = readPc + 16#64 by bv_omega) ?_
    exact seqLock_read_step4 halign hsub hk hrb3_pres hrb3_x0 hrb3_w1 hrb3_w2 hrb3_w3
      (fun st => Entails.trans (seqLockAuth_phaseLb_le γ st (2 * k + 1))
        (pure_elim' fun hle => pure_intro fun hp => by omega))
      hih hK

/-- Helper for Step 2 of `seqLock_read`: `LDR W2, [X0, #4]` at `+0x08`. -/
private theorem seqLock_read_step2
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : SeqLockHandle} {addr readPc : BitVec 64}
    {P : BitVec 32 → BitVec 32 → MtIPropFor Extra}
    {rb_orig rb1 : MachineRegs}
    {k : Nat} {v0 v1 : BitVec 32}
    {IH K : MtIPropFor Extra}
    (halign : readPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hk : 2 * k < 2 ^ 32)
    (hrb1_pres : PreservesCalleeRegs rb_orig rb1)
    (hrb1_x0 : rb1.x0 = addr)
    (hrb1_w1 : rb1.x1.truncate 32 = BitVec.ofNat 32 (2 * k))
    (hih : ∀ rb_next : MachineRegs,
      PreservesCalleeRegs rb_orig rb_next → rb_next.x0 = addr →
      iprop(IH ∗ codeWords (Extra := Extra) readPc seqLockReadWords ∗
            isSeqLock N γ addr P ∗ erasedTrace ∗ regsOwnAt tid rb_next ∗ K) ⊢
        wpStop prog stop tid E readPc)
    (hK : ∀ rb' : MachineRegs,
      PreservesCalleeRegs rb_orig rb' →
      rb'.x0 = v0.zeroExtend 64 → rb'.x1 = v1.zeroExtend 64 →
      iprop(P v0 v1 ∗ regsOwnAt tid rb' ∗ K) ⊢
        wpStop prog stop tid E rb_orig.x30) :
    iprop(codeWords (Extra := Extra) readPc seqLockReadWords ∗
          isSeqLock N γ addr P ∗
          erasedTrace ∗
          regsOwnAt tid rb1 ∗
          (£ 1 : MtIPropFor Extra) ∗
          seqLockPhaseLb γ (2 * k) ∗
          seqLockSnap γ k v0 v1 ∗
          P v0 v1 ∗
          IH ∗ K) ⊢
      wpStop prog stop tid E (readPc + 8#64) := by
  have hpc8 : (readPc + 8#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hcw2 : codeWords (Extra := Extra) readPc seqLockReadWords ⊢
      iprop(codeWord (readPc + 8#64) 0xB9400402#32 ∗ codeWords readPc seqLockReadWords) :=
    codeWords_extract 2 rfl (by bv_omega)
  have hread1_4 : rb1.readReg64 .x0 + 4#64 = addr + 4#64 := by
    have hx : rb1.readReg64 .x0 = addr := by
      simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hrb1_x0
    rw [hx]
  refine wpStop_step_seqLockInv_lc γ addr P hsub
    (R := iprop(codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗
      erasedTrace ∗ regsOwnAt tid rb1 ∗ seqLockPhaseLb γ (2 * k) ∗
      seqLockSnap γ k v0 v1 ∗ P v0 v1 ∗ IH ∗ K))
    (hsplit := by
      refine Entails.trans (entails_of_ac (Q := iprop(isSeqLock N γ addr P ∗
        (£ 1 : MtIPropFor Extra) ∗
        codeWords readPc seqLockReadWords ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗
        seqLockPhaseLb γ (2 * k) ∗ seqLockSnap γ k v0 v1 ∗ P v0 v1 ∗ IH ∗ K)) (by ac_rfl)) ?_
      refine Entails.trans (sep_mono (pers_dup (isSeqLock N γ addr P)) (BIBase.Entails.refl _)) ?_
      exact entails_of_ac (by ac_rfl))
    (fun st2 haddr2 hphase2 hlen2 hhist2 => ?_)
  refine Entails.trans (entails_of_ac (Q := iprop(
      (seqLockAuth γ.ghost st2 ∗ seqLockPhaseLb γ (2 * k)) ∗
      seqLockSnap γ k v0 v1 ∗
      ptsTo32 addr (.own 1) (BitVec.ofNat 32 st2.phase) ∗
      ptsTo32 (addr + 4#64) (.own 1) st2.curV0 ∗
      ptsTo32 (addr + 8#64) (.own 1) st2.curV1 ∗
      (if st2.phase % 2 = 0 then P st2.curV0 st2.curV1 else emp) ∗
      codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗
      erasedTrace ∗ regsOwnAt tid rb1 ∗ P v0 v1 ∗ IH ∗ K)) (by ac_rfl)) ?_
  refine Entails.trans (sep_mono (entails_pure_sep_self (seqLockAuth_phaseLb_le γ st2 (2 * k)))
    (BIBase.Entails.refl _)) ?_
  refine Entails.trans sep_assoc.mp ?_
  refine pure_sep_elim_l fun hle2 => ?_
  refine Entails.trans (entails_of_ac (Q := iprop(
      (seqLockAuth γ.ghost st2 ∗ seqLockSnap γ k v0 v1) ∗
      seqLockPhaseLb γ (2 * k) ∗
      ptsTo32 addr (.own 1) (BitVec.ofNat 32 st2.phase) ∗
      ptsTo32 (addr + 4#64) (.own 1) st2.curV0 ∗
      ptsTo32 (addr + 8#64) (.own 1) st2.curV1 ∗
      (if st2.phase % 2 = 0 then P st2.curV0 st2.curV1 else emp) ∗
      codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗
      erasedTrace ∗ regsOwnAt tid rb1 ∗ P v0 v1 ∗ IH ∗ K)) (by ac_rfl)) ?_
  refine Entails.trans (sep_mono (entails_pure_sep_self (seqLockAuth_snap_lookup γ st2 k v0 v1))
    (BIBase.Entails.refl _)) ?_
  refine Entails.trans sep_assoc.mp ?_
  refine pure_sep_elim_l fun hsnap2 => ?_
  let rb2 := rb1.writeReg .W32 .x2 (st2.curV0.zeroExtend 64)
  have hrb2_pres : PreservesCalleeRegs rb_orig rb2 :=
    hrb1_pres.trans (preservesCalleeRegs_writeReg_x2 _ _)
  have hrb2_x0 : rb2.x0 = addr := by
    simpa [rb2, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr] using hrb1_x0
  have hrb2_w1 : rb2.x1.truncate 32 = BitVec.ofNat 32 (2 * k) := by
    simpa [rb2, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr] using hrb1_w1
  have hrb2_w2 : rb2.x2.truncate 32 = st2.curV0 := by
    simp [rb2, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  by_cases heq2 : st2.phase = 2 * k
  · -- Same quiescent phase: `st2.curV0 = v0`!
    have hst2_v0 : st2.curV0 = v0 := by
      have heven2 : st2.phase % 2 = 0 := by omega
      have hdiv2 : st2.phase / 2 = k := by omega
      have hcur := hhist2 heven2
      rw [hdiv2, hsnap2] at hcur
      exact (Prod.mk.inj (Option.some.inj hcur)).1.symm
    refine Entails.trans (entails_of_ac (Q := iprop(
        codeWords readPc seqLockReadWords ∗
        (seqLockAuth γ.ghost st2 ∗ seqLockSnap γ k v0 v1 ∗ seqLockPhaseLb γ (2 * k) ∗
         ptsTo32 addr (.own 1) (BitVec.ofNat 32 st2.phase) ∗
         ptsTo32 (addr + 4#64) (.own 1) st2.curV0 ∗
         ptsTo32 (addr + 8#64) (.own 1) st2.curV1 ∗
         (if st2.phase % 2 = 0 then P st2.curV0 st2.curV1 else emp) ∗
         isSeqLock N γ addr P ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗
         P v0 v1 ∗ IH ∗ K))) (by ac_rfl)) ?_
    refine Entails.trans (sep_mono hcw2 (BIBase.Entails.refl _)) ?_
    refine wpOneStepModeStop_div_run_of_tot
      (wpOneStep_ldr32 (v := st2.curV0) hpc8 (by decide : Arm64.decode 0xB9400402#32 = some (.ldr .W32 .W32 false .x2 (.Offset .x0 4#64))) (by decide) hread1_4)
      (R := iprop(codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗
        ptsTo32 addr (.own 1) (BitVec.ofNat 32 st2.phase) ∗
        ptsTo32 (addr + 8#64) (.own 1) st2.curV1 ∗
        seqLockAuth γ.ghost st2 ∗
        (if st2.phase % 2 = 0 then P st2.curV0 st2.curV1 else emp) ∗
        seqLockPhaseLb γ (2 * k) ∗ seqLockSnap γ k v0 v1 ∗ P v0 v1 ∗ IH ∗ K))
      (hsplit := by
        refine Entails.trans (entails_of_ac (Q := iprop(erasedTrace ∗
          codeWord (readPc + 8#64) 0xB9400402#32 ∗ regsOwnAt tid rb1 ∗
          ptsTo32 (addr + 4#64) (.own 1) st2.curV0 ∗
          codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗
          ptsTo32 addr (.own 1) (BitVec.ofNat 32 st2.phase) ∗
          ptsTo32 (addr + 8#64) (.own 1) st2.curV1 ∗
          seqLockAuth γ.ghost st2 ∗
          (if st2.phase % 2 = 0 then P st2.curV0 st2.curV1 else emp) ∗
          seqLockPhaseLb γ (2 * k) ∗ seqLockSnap γ k v0 v1 ∗ P v0 v1 ∗ IH ∗ K)) (by ac_rfl)) ?_
        refine Entails.trans (sep_mono (pers_dup erasedTrace) (BIBase.Entails.refl _)) ?_
        exact entails_of_ac (by ac_rfl))
      (hcont := ?_)
    refine Entails.trans ?_ fupd_intro
    refine Entails.trans (entails_of_ac (Q := iprop(
        (ptsTo32 addr (.own 1) (BitVec.ofNat 32 st2.phase) ∗
         ptsTo32 (addr + 4#64) (.own 1) st2.curV0 ∗
         ptsTo32 (addr + 8#64) (.own 1) st2.curV1 ∗
         seqLockAuth γ.ghost st2 ∗
         (if st2.phase % 2 = 0 then P st2.curV0 st2.curV1 else emp)) ∗
        (codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗
         regsOwnAt tid rb2 ∗ (£ 1 : MtIPropFor Extra) ∗ seqLockPhaseLb γ (2 * k) ∗
         seqLockSnap γ k v0 v1 ∗ P v0 v1 ∗ IH ∗ K))) (by dsimp only [rb2]; ac_rfl)) ?_
    refine sep_mono (seqLockInv_close_raw γ addr P st2 haddr2 hphase2 hlen2 hhist2) ?_
    rw [threadContOf_runnable]
    refine Entails.trans sep_emp.mpr ?_
    refine Entails.trans (entails_of_ac (Q := iprop(
        codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗
        regsOwnAt tid rb2 ∗ (£ 1 : MtIPropFor Extra) ∗ seqLockPhaseLb γ (2 * k) ∗
        seqLockSnap γ k v0 v1 ∗ P v0 v1 ∗ (emp : MtIPropFor Extra) ∗ IH ∗ K)) (by ac_rfl)) ?_
    refine wpStop_congr_pc (show readPc + 8#64 + 4#64 = readPc + 12#64 by bv_omega) ?_
    exact seqLock_read_step3 (obs2 := iprop(emp)) halign hsub hk
      hrb2_pres hrb2_x0 hrb2_w1 hrb2_w2
      (fun _ => pure_intro fun _ => hst2_v0) hih hK
  · -- Writer has advanced past `2 * k`: mint `seqLockPhaseLb γ (2 * k + 1)`!
    refine Entails.trans (entails_of_ac (Q := iprop(
        seqLockAuth γ.ghost st2 ∗
        (seqLockSnap γ k v0 v1 ∗ seqLockPhaseLb γ (2 * k) ∗
         ptsTo32 addr (.own 1) (BitVec.ofNat 32 st2.phase) ∗
         ptsTo32 (addr + 4#64) (.own 1) st2.curV0 ∗
         ptsTo32 (addr + 8#64) (.own 1) st2.curV1 ∗
         (if st2.phase % 2 = 0 then P st2.curV0 st2.curV1 else emp) ∗
         codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗
         erasedTrace ∗ regsOwnAt tid rb1 ∗ P v0 v1 ∗ IH ∗ K))) (by ac_rfl)) ?_
    refine Entails.trans (sep_mono (seqLockAuth_get_phaseLb γ st2 (lb := 2 * k + 1) (by omega))
      (BIBase.Entails.refl _)) ?_
    refine Entails.trans Iris.bupd_frame_right ?_
    refine Entails.trans (bupd_fupd (E := E \ N.mask)) ?_
    refine Entails.trans ?_ fupd_wpOneStepModeStop
    refine fupd_mono ?_
    refine Entails.trans (entails_of_ac (Q := iprop(
        codeWords readPc seqLockReadWords ∗
        (seqLockAuth γ.ghost st2 ∗ seqLockPhaseLb γ (2 * k + 1) ∗
         seqLockSnap γ k v0 v1 ∗ seqLockPhaseLb γ (2 * k) ∗
         ptsTo32 addr (.own 1) (BitVec.ofNat 32 st2.phase) ∗
         ptsTo32 (addr + 4#64) (.own 1) st2.curV0 ∗
         ptsTo32 (addr + 8#64) (.own 1) st2.curV1 ∗
         (if st2.phase % 2 = 0 then P st2.curV0 st2.curV1 else emp) ∗
         isSeqLock N γ addr P ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗
         P v0 v1 ∗ IH ∗ K))) (by ac_rfl)) ?_
    refine Entails.trans (sep_mono hcw2 (BIBase.Entails.refl _)) ?_
    refine wpOneStepModeStop_div_run_of_tot
      (wpOneStep_ldr32 (v := st2.curV0) hpc8 (by decide : Arm64.decode 0xB9400402#32 = some (.ldr .W32 .W32 false .x2 (.Offset .x0 4#64))) (by decide) hread1_4)
      (R := iprop(codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗
        ptsTo32 addr (.own 1) (BitVec.ofNat 32 st2.phase) ∗
        ptsTo32 (addr + 8#64) (.own 1) st2.curV1 ∗
        seqLockAuth γ.ghost st2 ∗
        (if st2.phase % 2 = 0 then P st2.curV0 st2.curV1 else emp) ∗
        seqLockPhaseLb γ (2 * k + 1) ∗ seqLockPhaseLb γ (2 * k) ∗ seqLockSnap γ k v0 v1 ∗
        P v0 v1 ∗ IH ∗ K))
      (hsplit := by
        refine Entails.trans (entails_of_ac (Q := iprop(erasedTrace ∗
          codeWord (readPc + 8#64) 0xB9400402#32 ∗ regsOwnAt tid rb1 ∗
          ptsTo32 (addr + 4#64) (.own 1) st2.curV0 ∗
          codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗
          ptsTo32 addr (.own 1) (BitVec.ofNat 32 st2.phase) ∗
          ptsTo32 (addr + 8#64) (.own 1) st2.curV1 ∗
          seqLockAuth γ.ghost st2 ∗
          (if st2.phase % 2 = 0 then P st2.curV0 st2.curV1 else emp) ∗
          seqLockPhaseLb γ (2 * k + 1) ∗ seqLockPhaseLb γ (2 * k) ∗ seqLockSnap γ k v0 v1 ∗
          P v0 v1 ∗ IH ∗ K)) (by ac_rfl)) ?_
        refine Entails.trans (sep_mono (pers_dup erasedTrace) (BIBase.Entails.refl _)) ?_
        exact entails_of_ac (by ac_rfl))
      (hcont := ?_)
    refine Entails.trans ?_ fupd_intro
    refine Entails.trans (entails_of_ac (Q := iprop(
        (ptsTo32 addr (.own 1) (BitVec.ofNat 32 st2.phase) ∗
         ptsTo32 (addr + 4#64) (.own 1) st2.curV0 ∗
         ptsTo32 (addr + 8#64) (.own 1) st2.curV1 ∗
         seqLockAuth γ.ghost st2 ∗
         (if st2.phase % 2 = 0 then P st2.curV0 st2.curV1 else emp)) ∗
        (codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗
         regsOwnAt tid rb2 ∗ (£ 1 : MtIPropFor Extra) ∗ seqLockPhaseLb γ (2 * k) ∗
         seqLockSnap γ k v0 v1 ∗ P v0 v1 ∗ seqLockPhaseLb γ (2 * k + 1) ∗ IH ∗ K)))
      (by dsimp only [rb2]; ac_rfl)) ?_
    refine sep_mono (seqLockInv_close_raw γ addr P st2 haddr2 hphase2 hlen2 hhist2) ?_
    rw [threadContOf_runnable]
    refine wpStop_congr_pc (show readPc + 8#64 + 4#64 = readPc + 12#64 by bv_omega) ?_
    exact seqLock_read_step3 (obs2 := seqLockPhaseLb γ (2 * k + 1)) halign hsub hk
      hrb2_pres hrb2_x0 hrb2_w1 hrb2_w2
      (fun st => Entails.trans (seqLockAuth_phaseLb_le γ st (2 * k + 1))
        (pure_elim' fun hle => pure_intro fun hp => by omega))
      hih hK

/-- Lock-free optimistic SeqLock reader (`WpMode.div`, via Löb induction).
Reads the 32-bit sequence counter with `LDAR`, spins while odd, reads the two payload words
`[addr + 4]` and `[addr + 8]`, re-reads the sequence counter with `LDAR`, and retries on
mismatch. Returns a consistent snapshot `(v0, v1)` in `(W0, W1)` satisfying `P v0 v1` for any
persistent (possibly non-timeless) predicate `P`, preserving all callee-saved registers. -/
public theorem seqLock_read
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : SeqLockHandle} {addr readPc : BitVec 64}
    {P : BitVec 32 → BitVec 32 → MtIPropFor Extra}
    [∀ a b, Persistent (P a b)]
    {rb : MachineRegs}
    (halign : readPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = addr) :
    iprop(codeWords (Extra := Extra) readPc seqLockReadWords ∗
          isSeqLock N γ addr P ∗
          erasedTrace ∗
          regsOwnAt tid rb ∗
          (∀ (rb' : MachineRegs) (v0 v1 : BitVec 32),
            ⌜PreservesCalleeRegs rb rb' ∧
             rb'.x0 = v0.zeroExtend 64 ∧
             rb'.x1 = v1.zeroExtend 64⌝ -∗
            P v0 v1 -∗
            regsOwnAt tid rb' -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E readPc := by
  let K : MtIPropFor Extra := iprop(∀ (rb' : MachineRegs) (v0 v1 : BitVec 32),
    ⌜PreservesCalleeRegs rb rb' ∧
     rb'.x0 = v0.zeroExtend 64 ∧
     rb'.x1 = v1.zeroExtend 64⌝ -∗
    P v0 v1 -∗ regsOwnAt tid rb' -∗ wpStop prog stop tid E rb.x30)
  have hK : ∀ (v0 v1 : BitVec 32) (rb' : MachineRegs),
      PreservesCalleeRegs rb rb' →
      rb'.x0 = v0.zeroExtend 64 → rb'.x1 = v1.zeroExtend 64 →
      iprop(P v0 v1 ∗ regsOwnAt tid rb' ∗ K) ⊢ wpStop prog stop tid E rb.x30 := by
    intro v0 v1 rb' hpres hx0' hx1'
    refine Entails.trans (entails_of_ac (Q := iprop(K ∗ P v0 v1 ∗ regsOwnAt tid rb')) (by ac_rfl)) ?_
    refine Entails.trans (sep_mono (forall_elim rb') (BIBase.Entails.refl _)) ?_
    refine Entails.trans (sep_mono (forall_elim v0) (BIBase.Entails.refl _)) ?_
    refine Entails.trans (sep_mono (forall_elim v1) (BIBase.Entails.refl _)) ?_
    refine Entails.trans sep_emp.mpr ?_
    refine Entails.trans (entails_of_ac (Q := iprop(
        (⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = v0.zeroExtend 64 ∧ rb'.x1 = v1.zeroExtend 64⌝ -∗
          P v0 v1 -∗ regsOwnAt tid rb' -∗ wpStop prog stop tid E rb.x30) ∗
        (emp : MtIPropFor Extra) ∗ P v0 v1 ∗ regsOwnAt tid rb')) (by ac_rfl)) ?_
    refine Entails.trans (sep_mono (BIBase.Entails.refl _)
      (sep_mono (pure_intro (φ := PreservesCalleeRegs rb rb' ∧
        rb'.x0 = v0.zeroExtend 64 ∧ rb'.x1 = v1.zeroExtend 64) ⟨hpres, hx0', hx1'⟩)
        (BIBase.Entails.refl _))) ?_
    refine Entails.trans sep_assoc.mpr ?_
    refine Entails.trans (sep_mono wand_apply (BIBase.Entails.refl _)) ?_
    refine Entails.trans sep_assoc.mpr ?_
    refine Entails.trans (sep_mono wand_apply (BIBase.Entails.refl _)) ?_
    exact wand_apply
  let LoopInv (pc : BitVec 64) : MtIPropFor Extra :=
    iprop(⌜pc = readPc⌝ ∗
      ∃ rb_cur : MachineRegs,
        ⌜PreservesCalleeRegs rb rb_cur ∧ rb_cur.x0 = addr⌝ ∗
        codeWords (Extra := Extra) readPc seqLockReadWords ∗
        isSeqLock N γ addr P ∗
        erasedTrace ∗
        regsOwnAt tid rb_cur ∗
        K)
  have hloeb : ∀ pc, LoopInv pc ⊢ wpModeStop .div prog stop tid E pc := by
    refine wpModeStop_loeb (P := LoopInv) ?_
    let IH : MtIPropFor Extra := iprop(∀ pc, LoopInv pc -∗ wpModeStop .div prog stop tid E pc)
    have hih : ∀ rb_next : MachineRegs,
        PreservesCalleeRegs rb rb_next → rb_next.x0 = addr →
        iprop(IH ∗ codeWords (Extra := Extra) readPc seqLockReadWords ∗
              isSeqLock N γ addr P ∗ erasedTrace ∗ regsOwnAt tid rb_next ∗ K) ⊢
          wpStop prog stop tid E readPc := by
      intro rb_next hpres_next hx0_next
      refine Entails.trans (sep_mono (forall_elim readPc) (BIBase.Entails.refl _)) ?_
      refine Entails.trans (sep_mono (BIBase.Entails.refl _)
        (show iprop(codeWords (Extra := Extra) readPc seqLockReadWords ∗
            isSeqLock N γ addr P ∗ erasedTrace ∗ regsOwnAt tid rb_next ∗ K) ⊢ LoopInv readPc from by
          dsimp only [LoopInv]
          refine Entails.trans sep_emp.mpr ?_
          refine Entails.trans sep_comm.mp ?_
          refine sep_mono (pure_intro rfl) ?_
          refine Entails.trans ?_ (exists_intro (Ψ := fun rb_cur =>
            iprop(⌜PreservesCalleeRegs rb rb_cur ∧ rb_cur.x0 = addr⌝ ∗
              codeWords (Extra := Extra) readPc seqLockReadWords ∗
              isSeqLock N γ addr P ∗ erasedTrace ∗ regsOwnAt tid rb_cur ∗ K)) rb_next)
          refine Entails.trans sep_emp.mpr ?_
          refine Entails.trans sep_comm.mp ?_
          exact sep_mono (pure_intro ⟨hpres_next, hx0_next⟩) (BIBase.Entails.refl _))) ?_
      rw [← wpModeStop_div]
      exact wand_apply
    change iprop(▷ IH) ⊢ iprop(∀ pc, LoopInv pc -∗ wpModeStop .div prog stop tid E pc)
    refine forall_intro fun pc => ?_
    refine wand_intro ?_
    dsimp only [LoopInv]
    refine Entails.trans (entails_of_ac (Q := iprop(
        ⌜pc = readPc⌝ ∗
        (∃ rb_cur : MachineRegs,
          ⌜PreservesCalleeRegs rb rb_cur ∧ rb_cur.x0 = addr⌝ ∗
          codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗
          erasedTrace ∗ regsOwnAt tid rb_cur ∗ K) ∗ ▷ IH)) (by ac_rfl)) ?_
    refine pure_sep_elim_l fun hpc => ?_
    subst pc
    refine Entails.trans sep_exists_right.mp ?_
    refine exists_elim fun rb_cur => ?_
    refine Entails.trans (entails_of_ac (Q := iprop(
        ⌜PreservesCalleeRegs rb rb_cur ∧ rb_cur.x0 = addr⌝ ∗
        (codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗
         erasedTrace ∗ regsOwnAt tid rb_cur ∗ ▷ IH ∗ K))) (by ac_rfl)) ?_
    refine pure_sep_elim_l fun ⟨hpres_cur, hx0_cur⟩ => ?_
    have hpc4 : (readPc + 4#64).toNat % 4 = 0 := mod4_add halign (by decide)
    have hcw0 : codeWords (Extra := Extra) readPc seqLockReadWords ⊢
        iprop(codeWord readPc 0x88DFFC01#32 ∗ codeWords readPc seqLockReadWords) :=
      codeWords_extract 0 rfl (by bv_omega)
    have hcw1 : codeWords (Extra := Extra) readPc seqLockReadWords ⊢
        iprop(codeWord (readPc + 4#64) 0x3707FFE1#32 ∗ codeWords readPc seqLockReadWords) :=
      codeWords_extract 1 rfl (by bv_omega)
    have hread_cur : rb_cur.readReg64 .x0 = addr := by
      simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx0_cur
    -- Step 0 (+0x00): LDAR W1, [X0]
    refine wpModeStop_step_seqLockInv (m := .div) γ addr P hsub
      (R := iprop(codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗
        erasedTrace ∗ regsOwnAt tid rb_cur ∗ ▷ IH ∗ K))
      (hsplit := by
        refine Entails.trans (entails_of_ac (Q := iprop(isSeqLock N γ addr P ∗
          codeWords readPc seqLockReadWords ∗ erasedTrace ∗ regsOwnAt tid rb_cur ∗
          ▷ IH ∗ K)) (by ac_rfl)) ?_
        refine Entails.trans (sep_mono (pers_dup (isSeqLock N γ addr P)) (BIBase.Entails.refl _)) ?_
        exact entails_of_ac (by ac_rfl))
      (fun st0 haddr0 hphase0 hlen0 hhist0 => ?_)
    let rb1 := rb_cur.writeReg .W32 .x1 ((BitVec.ofNat 32 st0.phase).zeroExtend 64)
    have hrb1_pres : PreservesCalleeRegs rb rb1 :=
      hpres_cur.trans (preservesCalleeRegs_writeReg_x1 _ _)
    have hrb1_x0 : rb1.x0 = addr := by
      simpa [rb1, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr] using hx0_cur
    have hrb1_w1 : rb1.x1.truncate 32 = BitVec.ofNat 32 st0.phase := by
      simp [rb1, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
    by_cases heven : st0.phase % 2 = 0
    · -- Even phase (`2 * k`): record lower bound `2 * k` and snapshot `(k, curV0, curV1)`,
      -- strip `▷` from both `P curV0 curV1` and `IH`, duplicate persistent `P`, fall through `TBNZ`.
      let k := st0.phase / 2
      have hphase_eq : st0.phase = 2 * k := by omega
      have hk : 2 * k < 2 ^ 32 := by omega
      have hrb1_w1_2k : rb1.x1.truncate 32 = BitVec.ofNat 32 (2 * k) := by
        simpa [hphase_eq] using hrb1_w1
      -- Mint `seqLockPhaseLb γ (2 * k)` and `seqLockSnap γ k st0.curV0 st0.curV1`.
      refine Entails.trans (entails_of_ac (Q := iprop(
          seqLockAuth γ.ghost st0 ∗
          (ptsTo32 addr (.own 1) (BitVec.ofNat 32 st0.phase) ∗
           ptsTo32 (addr + 4#64) (.own 1) st0.curV0 ∗
           ptsTo32 (addr + 8#64) (.own 1) st0.curV1 ∗
           ▷ (if st0.phase % 2 = 0 then P st0.curV0 st0.curV1 else emp) ∗
           codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗
           erasedTrace ∗ regsOwnAt tid rb_cur ∗ ▷ IH ∗ K))) (by ac_rfl)) ?_
      refine Entails.trans (sep_mono (seqLockAuth_get_phaseLb γ st0 (lb := 2 * k) (by omega))
        (BIBase.Entails.refl _)) ?_
      refine Entails.trans Iris.bupd_frame_right ?_
      refine Entails.trans (bupd_fupd (E := E \ N.mask)) ?_
      refine Entails.trans ?_ fupd_wpOneStepModeStop
      refine fupd_mono ?_
      refine Entails.trans (entails_of_ac (Q := iprop(
          seqLockAuth γ.ghost st0 ∗
          (seqLockPhaseLb γ (2 * k) ∗
           ptsTo32 addr (.own 1) (BitVec.ofNat 32 st0.phase) ∗
           ptsTo32 (addr + 4#64) (.own 1) st0.curV0 ∗
           ptsTo32 (addr + 8#64) (.own 1) st0.curV1 ∗
           ▷ (if st0.phase % 2 = 0 then P st0.curV0 st0.curV1 else emp) ∗
           codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗
           erasedTrace ∗ regsOwnAt tid rb_cur ∗ ▷ IH ∗ K))) (by ac_rfl)) ?_
      refine Entails.trans (sep_mono (seqLockAuth_get_snap γ st0 (ver := k) (hhist0 heven))
        (BIBase.Entails.refl _)) ?_
      refine Entails.trans Iris.bupd_frame_right ?_
      refine Entails.trans (bupd_fupd (E := E \ N.mask)) ?_
      refine Entails.trans ?_ fupd_wpOneStepModeStop
      refine fupd_mono ?_
      refine Entails.trans (entails_of_ac (Q := iprop(
          codeWords readPc seqLockReadWords ∗
          (seqLockAuth γ.ghost st0 ∗ seqLockSnap γ k st0.curV0 st0.curV1 ∗
           seqLockPhaseLb γ (2 * k) ∗
           ptsTo32 addr (.own 1) (BitVec.ofNat 32 st0.phase) ∗
           ptsTo32 (addr + 4#64) (.own 1) st0.curV0 ∗
           ptsTo32 (addr + 8#64) (.own 1) st0.curV1 ∗
           ▷ (if st0.phase % 2 = 0 then P st0.curV0 st0.curV1 else emp) ∗
           isSeqLock N γ addr P ∗ erasedTrace ∗ regsOwnAt tid rb_cur ∗
           ▷ IH ∗ K))) (by ac_rfl)) ?_
      refine Entails.trans (sep_mono hcw0 (BIBase.Entails.refl _)) ?_
      refine wpOneStepModeStop_div_run_later_of_tot
        (wpOneStep_ldar32 (v := BitVec.ofNat 32 st0.phase) halign (by decide : Arm64.decode 0x88DFFC01#32 = some (.ldarStlr .W32 true .x0 .x1))
          (by decide) hread_cur haddr0)
        (L := iprop((if st0.phase % 2 = 0 then P st0.curV0 st0.curV1 else emp) ∗ IH))
        (R := iprop(codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗
          ptsTo32 (addr + 4#64) (.own 1) st0.curV0 ∗ ptsTo32 (addr + 8#64) (.own 1) st0.curV1 ∗
          seqLockAuth γ.ghost st0 ∗ seqLockPhaseLb γ (2 * k) ∗
          seqLockSnap γ k st0.curV0 st0.curV1 ∗ K))
        (hsplit := by
          refine Entails.trans (entails_of_ac (Q := iprop(
              erasedTrace ∗
              (▷ (if st0.phase % 2 = 0 then P st0.curV0 st0.curV1 else emp) ∗ ▷ IH) ∗
              codeWord readPc 0x88DFFC01#32 ∗ regsOwnAt tid rb_cur ∗
              ptsTo32 addr (.own 1) (BitVec.ofNat 32 st0.phase) ∗
              codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗
              ptsTo32 (addr + 4#64) (.own 1) st0.curV0 ∗ ptsTo32 (addr + 8#64) (.own 1) st0.curV1 ∗
              seqLockAuth γ.ghost st0 ∗ seqLockPhaseLb γ (2 * k) ∗
              seqLockSnap γ k st0.curV0 st0.curV1 ∗ K)) (by ac_rfl)) ?_
          refine Entails.trans (sep_mono (pers_dup erasedTrace)
            (sep_mono later_sep.mpr (BIBase.Entails.refl _))) ?_
          exact entails_of_ac (by ac_rfl))
        (hcont := ?_)
      refine Entails.trans ?_ fupd_intro
      have hP_dup : (if st0.phase % 2 = 0 then P st0.curV0 st0.curV1 else emp) ⊢
          iprop(▷ (if st0.phase % 2 = 0 then P st0.curV0 st0.curV1 else emp) ∗
                P st0.curV0 st0.curV1) := by
        simp only [heven, ↓reduceIte]
        exact Entails.trans (pers_dup (P st0.curV0 st0.curV1))
          (sep_mono later_intro (BIBase.Entails.refl _))
      refine Entails.trans (entails_of_ac (Q := iprop(
          (if st0.phase % 2 = 0 then P st0.curV0 st0.curV1 else emp) ∗
          ptsTo32 addr (.own 1) (BitVec.ofNat 32 st0.phase) ∗
          ptsTo32 (addr + 4#64) (.own 1) st0.curV0 ∗
          ptsTo32 (addr + 8#64) (.own 1) st0.curV1 ∗
          seqLockAuth γ.ghost st0 ∗
          codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗
          regsOwnAt tid rb1 ∗ (£ 1 : MtIPropFor Extra) ∗ seqLockPhaseLb γ (2 * k) ∗
          seqLockSnap γ k st0.curV0 st0.curV1 ∗ IH ∗ K)) (by dsimp only [rb1]; ac_rfl)) ?_
      refine Entails.trans (sep_mono hP_dup (BIBase.Entails.refl _)) ?_
      refine Entails.trans (entails_of_ac (Q := iprop(
          (ptsTo32 addr (.own 1) (BitVec.ofNat 32 st0.phase) ∗
           ptsTo32 (addr + 4#64) (.own 1) st0.curV0 ∗
           ptsTo32 (addr + 8#64) (.own 1) st0.curV1 ∗
           seqLockAuth γ.ghost st0 ∗
           ▷ (if st0.phase % 2 = 0 then P st0.curV0 st0.curV1 else emp)) ∗
          (codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗
           regsOwnAt tid rb1 ∗ (£ 1 : MtIPropFor Extra) ∗ seqLockPhaseLb γ (2 * k) ∗
           seqLockSnap γ k st0.curV0 st0.curV1 ∗ P st0.curV0 st0.curV1 ∗ IH ∗ K))) (by ac_rfl)) ?_
      refine sep_mono (seqLockInv_close_later_raw γ addr P st0 haddr0 hphase0 hlen0 hhist0) ?_
      rw [threadContOf_runnable]
      -- Step 1 (+0x04): TBNZ W1, #0, #-4 (not taken since bit 0 is 0)
      have hbit0 : (rb1.x1.truncate 32).getLsbD 0 = false := by
        rw [hrb1_w1, bv32_ofNat_getLsbD_zero]
        have : st0.phase % 2 ≠ 1 := by omega
        simp [this]
      have htbnz : evalPureWord? (readPc + 4#64) 0x3707FFE1#32 rb1 =
          some (readPc + 4#64 + 4#64, rb1) := by
        have h := eval_tbnz_w1_0_neg4 (readPc + 4#64) rb1
        rw [hbit0] at h
        simpa using h
      refine Entails.trans (sep_mono hcw1 (BIBase.Entails.refl _)) ?_
      refine Entails.trans (entails_of_ac (Q := iprop(
          codeWord (readPc + 4#64) 0x3707FFE1#32 ∗ regsOwnAt tid rb1 ∗ erasedTrace ∗
          (codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗
           (£ 1 : MtIPropFor Extra) ∗ seqLockPhaseLb γ (2 * k) ∗
           seqLockSnap γ k st0.curV0 st0.curV1 ∗ P st0.curV0 st0.curV1 ∗ IH ∗ K))) (by ac_rfl)) ?_
      refine wpModeStop_step_pure_word hpc4 htbnz ?_
      refine wpModeStop_congr_pc (show readPc + 4#64 + 4#64 = readPc + 8#64 by bv_omega) ?_
      refine Entails.trans (entails_of_ac (Q := iprop(
          codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗
          regsOwnAt tid rb1 ∗ (£ 1 : MtIPropFor Extra) ∗ seqLockPhaseLb γ (2 * k) ∗
          seqLockSnap γ k st0.curV0 st0.curV1 ∗ P st0.curV0 st0.curV1 ∗ IH ∗ K)) (by ac_rfl)) ?_
      rw [wpModeStop_div]
      exact seqLock_read_step2 halign hsub hk hrb1_pres hrb1_x0 hrb1_w1_2k hih
        (hK st0.curV0 st0.curV1)
    · -- Odd phase (writer active): strip `▷` from `IH`, branch back on `TBNZ`, apply `IH`.
      refine Entails.trans (entails_of_ac (Q := iprop(
          codeWords readPc seqLockReadWords ∗
          (ptsTo32 addr (.own 1) (BitVec.ofNat 32 st0.phase) ∗
           ptsTo32 (addr + 4#64) (.own 1) st0.curV0 ∗
           ptsTo32 (addr + 8#64) (.own 1) st0.curV1 ∗
           seqLockAuth γ.ghost st0 ∗
           ▷ (if st0.phase % 2 = 0 then P st0.curV0 st0.curV1 else emp) ∗
           isSeqLock N γ addr P ∗ erasedTrace ∗ regsOwnAt tid rb_cur ∗
           ▷ IH ∗ K))) (by ac_rfl)) ?_
      refine Entails.trans (sep_mono hcw0 (BIBase.Entails.refl _)) ?_
      refine wpOneStepModeStop_div_run_later_of_tot
        (wpOneStep_ldar32 (v := BitVec.ofNat 32 st0.phase) halign (by decide : Arm64.decode 0x88DFFC01#32 = some (.ldarStlr .W32 true .x0 .x1))
          (by decide) hread_cur haddr0)
        (L := IH)
        (R := iprop(codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗
          ptsTo32 (addr + 4#64) (.own 1) st0.curV0 ∗ ptsTo32 (addr + 8#64) (.own 1) st0.curV1 ∗
          seqLockAuth γ.ghost st0 ∗
          ▷ (if st0.phase % 2 = 0 then P st0.curV0 st0.curV1 else emp) ∗ K))
        (hsplit := by
          refine Entails.trans (entails_of_ac (Q := iprop(erasedTrace ∗
            codeWord readPc 0x88DFFC01#32 ∗ regsOwnAt tid rb_cur ∗
            ptsTo32 addr (.own 1) (BitVec.ofNat 32 st0.phase) ∗
            ▷ IH ∗
            codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗
            ptsTo32 (addr + 4#64) (.own 1) st0.curV0 ∗ ptsTo32 (addr + 8#64) (.own 1) st0.curV1 ∗
            seqLockAuth γ.ghost st0 ∗
            ▷ (if st0.phase % 2 = 0 then P st0.curV0 st0.curV1 else emp) ∗ K)) (by ac_rfl)) ?_
          refine Entails.trans (sep_mono (pers_dup erasedTrace) (BIBase.Entails.refl _)) ?_
          exact entails_of_ac (by ac_rfl))
        (hcont := ?_)
      refine Entails.trans ?_ fupd_intro
      refine Entails.trans (entails_of_ac (Q := iprop(
          (ptsTo32 addr (.own 1) (BitVec.ofNat 32 st0.phase) ∗
           ptsTo32 (addr + 4#64) (.own 1) st0.curV0 ∗
           ptsTo32 (addr + 8#64) (.own 1) st0.curV1 ∗
           seqLockAuth γ.ghost st0 ∗
           ▷ (if st0.phase % 2 = 0 then P st0.curV0 st0.curV1 else emp)) ∗
          ((codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗ erasedTrace ∗
            regsOwnAt tid rb1 ∗ IH ∗ K) ∗ (£ 1 : MtIPropFor Extra)))) (by dsimp only [rb1]; ac_rfl)) ?_
      refine sep_mono (seqLockInv_close_later_raw γ addr P st0 haddr0 hphase0 hlen0 hhist0) ?_
      rw [threadContOf_runnable]
      refine Entails.trans sep_drop_r ?_
      -- Step 1 (+0x04): TBNZ W1, #0, #-4 (taken since bit 0 is 1)
      have hbit0 : (rb1.x1.truncate 32).getLsbD 0 = true := by
        rw [hrb1_w1, bv32_ofNat_getLsbD_zero]
        have : st0.phase % 2 = 1 := by omega
        simp [this]
      have htbnz : evalPureWord? (readPc + 4#64) 0x3707FFE1#32 rb1 =
          some (readPc + 4#64 + (-4#64), rb1) := by
        have h := eval_tbnz_w1_0_neg4 (readPc + 4#64) rb1
        rw [hbit0] at h
        simpa using h
      refine Entails.trans (sep_mono hcw1 (BIBase.Entails.refl _)) ?_
      refine Entails.trans (entails_of_ac (Q := iprop(
          codeWord (readPc + 4#64) 0x3707FFE1#32 ∗ regsOwnAt tid rb1 ∗ erasedTrace ∗
          (codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗ IH ∗ K))) (by ac_rfl)) ?_
      refine wpModeStop_step_pure_word hpc4 htbnz ?_
      refine wpModeStop_congr_pc (show readPc + 4#64 + (-4#64) = readPc by bv_omega) ?_
      refine Entails.trans (entails_of_ac (Q := iprop(
          IH ∗ codeWords readPc seqLockReadWords ∗ isSeqLock N γ addr P ∗
          erasedTrace ∗ regsOwnAt tid rb1 ∗ K)) (by ac_rfl)) ?_
      rw [wpModeStop_div]
      exact hih rb1 hrb1_pres hrb1_x0
  -- Instantiate `hloeb` at `readPc` with initial `rb_cur := rb`.
  change iprop(codeWords (Extra := Extra) readPc seqLockReadWords ∗
    isSeqLock N γ addr P ∗ erasedTrace ∗ regsOwnAt tid rb ∗ K) ⊢ _
  rw [← wpModeStop_div]
  refine Entails.trans ?_ (hloeb readPc)
  dsimp only [LoopInv]
  refine Entails.trans sep_emp.mpr ?_
  refine Entails.trans sep_comm.mp ?_
  refine sep_mono (pure_intro rfl) ?_
  refine Entails.trans ?_ (exists_intro (Ψ := fun rb_cur =>
    iprop(⌜PreservesCalleeRegs rb rb_cur ∧ rb_cur.x0 = addr⌝ ∗
      codeWords (Extra := Extra) readPc seqLockReadWords ∗
      isSeqLock N γ addr P ∗ erasedTrace ∗ regsOwnAt tid rb_cur ∗ K)) rb)
  refine Entails.trans sep_emp.mpr ?_
  refine Entails.trans sep_comm.mp ?_
  exact sep_mono (pure_intro ⟨PreservesCalleeRegs.refl rb, hx0⟩) (BIBase.Entails.refl _)

end ReadSpec

end ProofLib.Arm64.Concurrent.Lib
