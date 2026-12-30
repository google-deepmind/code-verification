/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.Ghost
public import ProofLib.Arm64.Concurrent.Lib.SpinLock
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater

/-!
# Verified AArch64 LSE Readers-Writer Lock (`ProofLib.Arm64.Concurrent.Lib.RwLock`)

- **Layer / Role**: Untrusted AArch64 concurrency library (`Role::Proof`, 0 TCB).
- **Purpose**:
  1. **Counted-fraction ghost camera (`RwFracUR`)**: a discrete `Iris.View` camera pairing the
     authoritative `(readerCount : Nat, remainingFrac : Iris.Qp)` with per-reader fractional
     tokens, guaranteeing `readerCount = 0 → remainingFrac = 1` so the last releasing reader
     reconstitutes full ownership `R a 1` for subsequent writers.
  2. **Real AArch64 LSE machine code**: `rwLockReadAcquireWords`, `rwLockReadReleaseWords`,
     `rwLockWriteAcquireWords`, and `rwLockWriteReleaseWords` over a single 4-byte-aligned 32-bit
     state word (`0` = unlocked, `1 .. 2^32 - 2` = active readers, `0xffffffff` = writer-held),
     with explicit reader-count overflow protection (`CMN w1, #2; B.HS retry`).
  3. **Stateful fractional Iris specification**: parameterized by `{α : Type}` and an arbitrary
     (possibly non-timeless) fractional predicate `R : α → Iris.Qp → MtIPropFor Extra` with
     `R a (q1 + q2) ⊣⊢ R a q1 ∗ R a q2`. Exports `rwLock_alloc`, `rwLock_newLock`,
     `rwLock_write_acquire`, `rwLock_write_release`, `rwLock_read_acquire`, `rwLock_read_release`,
     guard agreement/exclusivity lemmas, and `ptsTo32_frac_split`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace ProofLib.Arm64.Concurrent.Lib

open _root_.Arm64 _root_.Arm64.Process AsmCore AsmCore.Process
open AtomSep.MtIris
open AtomSep (MachineRegs)
open Iris Iris.BI

/-! ## 0. Private BI, Löb, and Pure-Step Helpers -/

private theorem mtIProp_eq_of_equiv {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P ⊣⊢ Q) : P = Q := by
  cases P with | mk hP mP =>
  cases Q with | mk hQ mQ =>
  congr 1; funext n x; exact propext ⟨h.mp n x, h.mpr n x⟩

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) where
  assoc _ _ _ := mtIProp_eq_of_equiv sep_assoc

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) where
  comm _ _ := mtIProp_eq_of_equiv sep_comm

private theorem entails_of_eq {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P = Q) : P ⊢ Q := by rw [h]

private theorem pure_elim_2nd {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {A B C Q : MtIPropFor Extra} (h : φ → iprop(A ∗ B ∗ C) ⊢ Q) :
    iprop(A ∗ (⌜φ⌝ ∗ B) ∗ C) ⊢ Q :=
  (entails_of_eq (by ac_rfl : iprop(A ∗ (⌜φ⌝ ∗ B) ∗ C) = iprop(⌜φ⌝ ∗ (A ∗ B ∗ C)))).trans
    (mtU_sep_pure_elim_l h)

private theorem sep_swap_12 {Extra : Nat → Iris.GFunctor} {A B C : MtIPropFor Extra} :
    iprop(A ∗ B ∗ C) ⊢ iprop(B ∗ A ∗ C) :=
  entails_of_eq (by ac_rfl)

private theorem sep_drop_r {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra} :
    iprop(P ∗ Q) ⊢ P :=
  (sep_mono .rfl affine).trans sep_emp.mp

private theorem sep_exists_elim_l {Extra : Nat → Iris.GFunctor} {β : Type}
    {Ψ : β → MtIPropFor Extra} {R Q : MtIPropFor Extra}
    (h : ∀ x, iprop(Ψ x ∗ R) ⊢ Q) :
    iprop((∃ x, Ψ x) ∗ R) ⊢ Q :=
  sep_exists_right.mp.trans (exists_elim h)

private theorem sep_or_elim_l {Extra : Nat → Iris.GFunctor}
    {A B R Q : MtIPropFor Extra}
    (hA : iprop(A ∗ R) ⊢ Q) (hB : iprop(B ∗ R) ⊢ Q) :
    iprop((A ∨ B) ∗ R) ⊢ Q :=
  sep_or_right.mp.trans (or_elim hA hB)

private theorem wand_app1 {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra} :
    iprop((P -∗ Q) ∗ P) ⊢ Q :=
  wand_elim .rfl

private theorem wand_app2 {Extra : Nat → Iris.GFunctor} {A B Q : MtIPropFor Extra} :
    iprop((A -∗ B -∗ Q) ∗ A ∗ B) ⊢ Q :=
  (entails_of_eq (by ac_rfl : iprop((A -∗ B -∗ Q) ∗ A ∗ B) = iprop(((A -∗ B -∗ Q) ∗ A) ∗ B))).trans
    ((sep_mono (wand_elim .rfl) .rfl).trans (wand_elim .rfl))

private theorem wand_app3 {Extra : Nat → Iris.GFunctor} {A B C Q : MtIPropFor Extra} :
    iprop((A -∗ B -∗ C -∗ Q) ∗ A ∗ B ∗ C) ⊢ Q :=
  (entails_of_eq (by ac_rfl :
      iprop((A -∗ B -∗ C -∗ Q) ∗ A ∗ B ∗ C) = iprop(((A -∗ B -∗ C -∗ Q) ∗ A) ∗ B ∗ C))).trans
    ((sep_mono (wand_elim .rfl) .rfl).trans wand_app2)

private theorem wand_app4 {Extra : Nat → Iris.GFunctor} {A B C D Q : MtIPropFor Extra} :
    iprop((A -∗ B -∗ C -∗ D -∗ Q) ∗ A ∗ B ∗ C ∗ D) ⊢ Q :=
  (entails_of_eq (by ac_rfl :
      iprop((A -∗ B -∗ C -∗ D -∗ Q) ∗ A ∗ B ∗ C ∗ D) =
      iprop(((A -∗ B -∗ C -∗ D -∗ Q) ∗ A) ∗ B ∗ C ∗ D))).trans
    ((sep_mono (wand_elim .rfl) .rfl).trans wand_app3)

private theorem wand_app5 {Extra : Nat → Iris.GFunctor} {A B C D E Q : MtIPropFor Extra} :
    iprop((A -∗ B -∗ C -∗ D -∗ E -∗ Q) ∗ A ∗ B ∗ C ∗ D ∗ E) ⊢ Q :=
  (entails_of_eq (by ac_rfl :
      iprop((A -∗ B -∗ C -∗ D -∗ E -∗ Q) ∗ A ∗ B ∗ C ∗ D ∗ E) =
      iprop(((A -∗ B -∗ C -∗ D -∗ E -∗ Q) ∗ A) ∗ B ∗ C ∗ D ∗ E))).trans
    ((sep_mono (wand_elim .rfl) .rfl).trans wand_app4)

private theorem dup_code_lookup {Extra : Nat → Iris.GFunctor} {pc addr : BitVec 64}
    {ws : List (BitVec 32)} {w : BitVec 32} (i : Nat)
    (hget : ws[i]? = some w) (haddr : addr = pc + BitVec.ofNat 64 (4 * i)) :
    codeWords (Extra := Extra) pc ws ⊢ iprop(codeWord addr w ∗ codeWords pc ws) :=
  persistent_sep_dup.mp.trans (sep_mono (codeWords_lookup i hget haddr) .rfl)

private theorem dup_pers {Extra : Nat → Iris.GFunctor} (P : MtIPropFor Extra) [Persistent P] :
    P ⊢ iprop(P ∗ P) :=
  persistent_sep_dup.mp

private theorem wpStop_loeb_at {Extra : Nat → Iris.GFunctor} {β : Type}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {P : β → MtIPropFor Extra}
    (h : ∀ x : β, iprop(▷ (∀ y : β, P y -∗ wpStop prog stop tid E pc) ∗ P x) ⊢
      wpStop prog stop tid E pc) :
    ∀ x : β, P x ⊢ wpStop prog stop tid E pc := by
  have hall : (iprop(emp) : MtIPropFor Extra) ⊢
      iprop(∀ x : β, P x -∗ wpStop prog stop tid E pc) := by
    apply mtU_loeb; apply forall_intro; intro x; exact wand_intro (h x)
  intro x
  exact emp_sep.mpr.trans ((sep_mono hall .rfl).trans
    ((sep_mono (forall_elim x) .rfl).trans wand_app1))

private theorem wpStop_step_inv {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N E : CoPset} {pc : BitVec 64} {P I R : MtIPropFor Extra}
    (hsub : N ⊆ E) (hsplit : P ⊢ iprop(inv N I ∗ R))
    (hbody : iprop(▷ I ∗ R) ⊢
      wpOneStepModeStop .div prog stop (wpStop prog stop) tid (E \ N) pc
        (fun tn => iprop(|={E \ N, E \ N}=>
          (▷ I ∗ threadContOf .div (wpStop prog stop) tid E tn)))) :
    P ⊢ wpStop prog stop tid E pc := by
  refine Entails.trans ?_ wpStop_fold
  refine Entails.trans ?_ (wpOneStepModeStop_inv (I := I) hsub)
  refine hsplit.trans (sep_mono .rfl (wand_intro ?_))
  refine (sep_comm.mp.trans hbody).trans ?_
  exact AtomSep.MtIris.fupd_intro.trans (wpOneStepModeStop_fupd_open (E1 := E \ N) (E2 := E \ N))

private theorem step_pure_mode {Extra : Nat → Iris.GFunctor} {m : WpMode}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {base pc pc' pcNext : BitVec 64}
    {ws : List (BitVec 32)} {w : BitVec 32} (i : Nat)
    {rb rb' : MachineRegs} {F : MtIPropFor Extra}
    (hget : ws[i]? = some w) (halign : pc.toNat % 4 = 0)
    (haddr : pc = base + BitVec.ofNat 64 (4 * i))
    (heval : evalPureWord? pc w rb = some (pc', rb')) (hpc : pc' = pcNext)
    (hcont : iprop(codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb' ∗ F) ⊢
      wpModeStop m prog stop tid E pcNext) :
    iprop(codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ F) ⊢
      wpModeStop m prog stop tid E pc := by
  refine wpModeStop_step_run
    (wpOneStep_evalPureWord (Extra := Extra) (prog := prog) (stop := stop)
      (W := wpModeStop m prog stop) (tid := tid) (E := E) halign heval)
    (R := iprop(codeWords base ws ∗ erasedTrace ∗ F))
    ((sep_mono (dup_code_lookup i hget haddr) (sep_mono (dup_pers erasedTrace) .rfl)).trans
      (entails_of_eq (by ac_rfl))) ?_
  rw [hpc]
  exact (entails_of_eq (by ac_rfl)).trans hcont

private theorem step_pure_lc {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {base pc pc' pcNext : BitVec 64}
    {ws : List (BitVec 32)} {w : BitVec 32} (i : Nat)
    {rb rb' : MachineRegs} {F : MtIPropFor Extra}
    (hget : ws[i]? = some w) (halign : pc.toNat % 4 = 0)
    (haddr : pc = base + BitVec.ofNat 64 (4 * i))
    (heval : evalPureWord? pc w rb = some (pc', rb')) (hpc : pc' = pcNext)
    (hcont : iprop((£ 1 : MtIPropFor Extra) ∗
      codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb' ∗ F) ⊢
      wpStop prog stop tid E pcNext) :
    iprop(codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ F) ⊢
      wpStop prog stop tid E pc := by
  refine wpStop_step_run_lc
    (wpOneStep_evalPureWord (Extra := Extra) (prog := prog) (stop := stop)
      (W := wpStop prog stop) (tid := tid) (E := E) halign heval)
    (R := iprop(codeWords base ws ∗ erasedTrace ∗ F))
    ((sep_mono (dup_code_lookup i hget haddr) (sep_mono (dup_pers erasedTrace) .rfl)).trans
      (entails_of_eq (by ac_rfl))) ?_
  rw [hpc]
  exact (entails_of_eq (by ac_rfl)).trans hcont

private theorem step_pure_later {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {base pc pc' pcNext : BitVec 64}
    {ws : List (BitVec 32)} {w : BitVec 32} (i : Nat)
    {rb rb' : MachineRegs} {L F : MtIPropFor Extra}
    (hget : ws[i]? = some w) (halign : pc.toNat % 4 = 0)
    (haddr : pc = base + BitVec.ofNat 64 (4 * i))
    (heval : evalPureWord? pc w rb = some (pc', rb')) (hpc : pc' = pcNext)
    (hcont : iprop((£ 1 : MtIPropFor Extra) ∗ L ∗
      codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb' ∗ F) ⊢
      wpStop prog stop tid E pcNext) :
    iprop(▷ L ∗ codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ F) ⊢
      wpStop prog stop tid E pc := by
  refine wpStop_step_run_later
    (wpOneStep_evalPureWord (Extra := Extra) (prog := prog) (stop := stop)
      (W := wpStop prog stop) (tid := tid) (E := E) halign heval)
    (L := L) (R := iprop(codeWords base ws ∗ erasedTrace ∗ F))
    ((sep_mono .rfl (sep_mono (dup_code_lookup i hget haddr)
      (sep_mono (dup_pers erasedTrace) .rfl))).trans (entails_of_eq (by ac_rfl))) ?_
  rw [hpc]
  exact (entails_of_eq (by ac_rfl)).trans hcont

/-! ## 1. Counted-Fraction Ghost Camera (`RwFracUR`) -/

/-- Fragment monoid tracking a positive multiset of active readers `(n + 1)` and their summed
    fraction `q : Iris.Qp`, plus the empty unit `.zero`. -/
inductive RwFracFrag : Type where
  | zero
  | pos (n : Nat) (q : Iris.Qp)
  deriving DecidableEq

namespace RwFracFrag

@[expose] def opVal : RwFracFrag → RwFracFrag → RwFracFrag
  | .zero, y => y
  | x, .zero => x
  | .pos n1 q1, .pos n2 q2 => .pos (n1 + n2 + 1) (q1 + q2)

private theorem qp_add_comm (a b : Iris.Qp) : a + b = b + a := by
  rw [Iris.Qp.ext_iff, Iris.Qp.val_add, Iris.Qp.val_add, Rat.add_comm]

private theorem qp_add_assoc (a b c : Iris.Qp) : (a + b) + c = a + (b + c) := by
  rw [Iris.Qp.ext_iff, Iris.Qp.val_add, Iris.Qp.val_add, Iris.Qp.val_add, Iris.Qp.val_add,
    Rat.add_assoc]

instance : Iris.COFE RwFracFrag := Iris.COFE.ofDiscrete RwFracFrag
instance : Iris.OFE.Discrete RwFracFrag := ⟨fun h => h⟩
instance (x : RwFracFrag) : Iris.OFE.DiscreteE x := ⟨fun h => h⟩

instance : Iris.CMRA RwFracFrag :=
  Iris.CMRA.ofDiscreteTotal (fun _ => .zero) opVal (fun _ => True)
    (by
      intro x y z; cases x <;> cases y <;> cases z <;> simp only [opVal]
      congr 1
      · omega
      · exact (qp_add_assoc _ _ _).symm)
    (by
      intro x y; cases x <;> cases y <;> simp only [opVal]
      congr 1
      · omega
      · exact qp_add_comm _ _)
    (by intro x; cases x <;> rfl)
    (by intro _; rfl)
    (by intro _ _ _; trivial)
    (by intro _ _; exact ⟨.zero, rfl⟩)

instance : Iris.ORA.Discrete RwFracFrag where discrete_valid h := h

instance : Iris.UCMRA RwFracFrag := Iris.UORA.ofUCMRAData {
  unit := .zero
  unit_valid := trivial
  unit_left_id := by intro x; cases x <;> rfl
  pcore_unit := rfl
}

end RwFracFrag

/-- View relation linking authoritative `(readerCount, q_rem)` to a reader fragment:
    `q_rem` plus the summed fractions of all active readers is always identically `1`. -/
@[expose] def RwFracViewRel : Iris.ViewRel (AtomSep.DiscreteVal (Nat × Iris.Qp)) RwFracFrag :=
  fun _ a f =>
    let (n, q_rem) := a.val
    match f with
    | .zero => (n = 0 ∧ q_rem = 1) ∨ (0 < n ∧ q_rem.val < 1)
    | .pos k q_f => (n = k + 1 ∧ q_rem + q_f = 1) ∨ (k + 1 < n ∧ (q_rem + q_f).val < 1)

private theorem rat_add_lt_of_pos {x y z : Rat} (hy : 0 < y) (h : x + y ≤ z) : x < z := by
  have h1 : x < x + y := by
    have h0 := (Rat.add_lt_add_left (c := x)).mpr hy
    simpa [Rat.add_zero] using h0
  exact Std.lt_of_lt_of_le h1 h

instance instIsViewRelRwFrac : Iris.IsViewRel RwFracViewRel :=
  Iris.IsViewRel.ofMonoInc
    (mono := fun {_ a1 b1 _ a2 b2} hrel ha hb _ => by
      have ha_eq : a1 = a2 := ha; subst ha_eq
      rcases hb with ⟨c, hc⟩
      have hc_eq : b1 = b2 • c := Iris.OFE.Discrete.discrete_0 (hc.le (Nat.zero_le _))
      subst hc_eq; rcases a1 with ⟨⟨n, q_rem⟩⟩
      cases c with
      | zero => cases b2 <;> exact hrel
      | pos k2 q2 =>
        cases b2 with
        | zero =>
          simp only [RwFracViewRel, Iris.ORA.op, RwFracFrag.opVal] at hrel ⊢
          right
          rcases hrel with ⟨hn, hsum⟩ | ⟨hn, hsum⟩
          · refine ⟨by omega, rat_add_lt_of_pos q2.2 ?_⟩
            rw [← Iris.Qp.val_add, hsum, Iris.Qp.val_one]; exact Rat.le_refl
          · rw [Iris.Qp.val_add] at hsum
            exact ⟨by omega, rat_add_lt_of_pos q2.2 (Rat.le_of_lt hsum)⟩
        | pos k1 q1 =>
          simp only [RwFracViewRel, Iris.ORA.op, RwFracFrag.opVal] at hrel ⊢
          right
          rcases hrel with ⟨hn, hsum⟩ | ⟨hn, hsum⟩
          · refine ⟨by omega, rat_add_lt_of_pos q2.2 ?_⟩
            rw [← Iris.Qp.val_add, RwFracFrag.qp_add_assoc, hsum, Iris.Qp.val_one]
            exact Rat.le_refl
          · rw [← RwFracFrag.qp_add_assoc, Iris.Qp.val_add] at hsum
            exact ⟨by omega, rat_add_lt_of_pos q2.2 (Rat.le_of_lt hsum)⟩)
    (rel_validN := fun _ _ _ _ => trivial)
    (rel_unit := fun _ => ⟨⟨(0, 1)⟩, Or.inl ⟨rfl, rfl⟩⟩)

instance instIsViewRelDiscreteRwFrac : Iris.IsViewRelDiscrete RwFracViewRel where
  discrete _ _ _ h := h

/-- Unital discrete resource algebra for counted fractional reader ownership. -/
abbrev RwFracUR : Type := Iris.View RwFracViewRel

/-- Authoritative counted-fraction token: currently `n` readers are active and `q_rem` remains. -/
def rwFracAuth {Extra : Nat → Iris.GFunctor} [InConstG Extra RwFracUR]
    (γ : GName) (n : Nat) (q_rem : Iris.Qp) : MtIPropFor Extra :=
  ownInG (Extra := Extra) (A := RwFracUR) γ
    (Iris.View.Auth (DFrac.own 1) (AtomSep.DiscreteVal.mk (n, q_rem)))

/-- Single-reader counted-fraction fragment holding fraction `q`. -/
def rwFracFrag {Extra : Nat → Iris.GFunctor} [InConstG Extra RwFracUR]
    (γ : GName) (q : Iris.Qp) : MtIPropFor Extra :=
  ownInG (Extra := Extra) (A := RwFracUR) γ (Iris.View.Frag (RwFracFrag.pos 0 q))

section RwFracLaws

variable {Extra : Nat → Iris.GFunctor} [InConstG Extra RwFracUR]

instance instTimelessRwFracAuth (γ : GName) (n : Nat) (q_rem : Iris.Qp) :
    Timeless (rwFracAuth (Extra := Extra) γ n q_rem) := by unfold rwFracAuth; infer_instance

instance instTimelessRwFracFrag (γ : GName) (q : Iris.Qp) :
    Timeless (rwFracFrag (Extra := Extra) γ q) := by unfold rwFracFrag; infer_instance

theorem rwFracAuth_alloc :
    (iprop(emp) : MtIPropFor Extra) ⊢ |==> iprop(∃ γ : GName, rwFracAuth (Extra := Extra) γ 0 1) := by
  unfold rwFracAuth
  refine ownInG_alloc (Extra := Extra) (A := RwFracUR)
    (a := (Iris.View.Auth (DFrac.own 1) (AtomSep.DiscreteVal.mk (0, 1)) : RwFracUR)) ?_
  rw [Iris.View.auth_one_valid_iff]; intro _; exact Or.inl ⟨rfl, rfl⟩

theorem rwFracAuth_alloc_fupd (E : CoPset) :
    (iprop(emp) : MtIPropFor Extra) ⊢
      |={E, E}=> iprop(∃ γ : GName, rwFracAuth (Extra := Extra) γ 0 1) :=
  rwFracAuth_alloc.trans AtomSep.MtIris.bupd_fupd

theorem rwFracAuth_zero_eq_one (γ : GName) (q_rem : Iris.Qp) :
    rwFracAuth (Extra := Extra) γ 0 q_rem ⊢ ⌜q_rem = 1⌝ := by
  unfold rwFracAuth
  refine (ownInG_valid (Extra := Extra) (A := RwFracUR) γ _).trans (pure_mono fun hv => ?_)
  rw [Iris.View.auth_one_valid_iff] at hv
  rcases hv 0 with ⟨_, hq⟩ | ⟨h0, _⟩
  · exact hq
  · omega

theorem rwFracAuth_frag_pos (γ : GName) (n : Nat) (q_rem q : Iris.Qp) :
    iprop(rwFracAuth (Extra := Extra) γ n q_rem ∗ rwFracFrag γ q) ⊢ ⌜1 ≤ n⌝ := by
  unfold rwFracAuth rwFracFrag
  refine (ownInG_valid_2 (Extra := Extra) (A := RwFracUR) γ _ _).trans (pure_mono fun hv => ?_)
  rw [Iris.View.auth_one_op_frag_valid_iff] at hv
  rcases hv 0 with ⟨hn, _⟩ | ⟨hn, _⟩ <;> omega

theorem rwFracAuth_acquire (γ : GName) (n : Nat) (q_rem : Iris.Qp) :
    rwFracAuth (Extra := Extra) γ n q_rem ⊢
      |==> iprop(rwFracAuth γ (n + 1) (Iris.Qp.half q_rem) ∗
                 rwFracFrag γ (Iris.Qp.half q_rem)) := by
  let q' := Iris.Qp.half q_rem
  have hhalf : q' + q' = q_rem := Iris.Qp.half_add_half q_rem
  have hupd : (Iris.View.Auth (DFrac.own 1) (AtomSep.DiscreteVal.mk (n, q_rem)) : RwFracUR) ~~>
      (Iris.View.Auth (DFrac.own 1) (AtomSep.DiscreteVal.mk (n + 1, q')) : RwFracUR) •
      (Iris.View.Frag (RwFracFrag.pos 0 q') : RwFracUR) := by
    have h1 : (Iris.View.Auth (DFrac.own 1) (AtomSep.DiscreteVal.mk (n, q_rem)) : RwFracUR) =
        (Iris.View.Auth (DFrac.own 1) (AtomSep.DiscreteVal.mk (n, q_rem)) : RwFracUR) •
        (Iris.View.Frag RwFracFrag.zero : RwFracUR) :=
      (ORA.comm.trans (UORA.unit_left_id (α := RwFracUR))).symm
    rw [h1]
    apply Iris.View.auth_one_op_frag_update (R := RwFracViewRel)
    intro _ f hrel
    cases f with
    | zero =>
      simp only [RwFracViewRel, Iris.ORA.op, RwFracFrag.opVal] at hrel ⊢
      rcases hrel with ⟨hn, hq⟩ | ⟨hn, hq⟩
      · exact Or.inl ⟨by omega, by rw [hhalf, hq]⟩
      · exact Or.inr ⟨by omega, by rw [hhalf]; exact hq⟩
    | pos k q_f =>
      simp only [RwFracViewRel, Iris.ORA.op, RwFracFrag.opVal] at hrel ⊢
      have hre : q' + (q' + q_f) = q_rem + q_f := by rw [← RwFracFrag.qp_add_assoc, hhalf]
      rcases hrel with ⟨hn, hq⟩ | ⟨hn, hq⟩
      · exact Or.inl ⟨by omega, by rw [hre, hq]⟩
      · exact Or.inr ⟨by omega, by rw [hre]; exact hq⟩
  unfold rwFracAuth rwFracFrag
  exact (ownInG_update (Extra := Extra) γ hupd).trans (bupd_mono (ownInG_split γ _ _))

theorem rwFracAuth_release (γ : GName) (n : Nat) (q_rem q : Iris.Qp) :
    iprop(rwFracAuth (Extra := Extra) γ n q_rem ∗ rwFracFrag γ q) ⊢
      |==> rwFracAuth γ (n - 1) (q_rem + q) := by
  have hupd : (Iris.View.Auth (DFrac.own 1) (AtomSep.DiscreteVal.mk (n, q_rem)) : RwFracUR) •
      (Iris.View.Frag (RwFracFrag.pos 0 q) : RwFracUR) ~~>
      (Iris.View.Auth (DFrac.own 1) (AtomSep.DiscreteVal.mk (n - 1, q_rem + q)) : RwFracUR) •
      (Iris.View.Frag RwFracFrag.zero : RwFracUR) := by
    apply Iris.View.auth_one_op_frag_update (R := RwFracViewRel)
    intro _ f hrel
    cases f with
    | zero =>
      simp only [RwFracViewRel, Iris.ORA.op, RwFracFrag.opVal] at hrel ⊢
      rcases hrel with ⟨hn, hq⟩ | ⟨hn, hq⟩
      · exact Or.inl ⟨by omega, hq⟩
      · exact Or.inr ⟨by omega, hq⟩
    | pos k q_f =>
      simp only [RwFracViewRel, Iris.ORA.op, RwFracFrag.opVal] at hrel ⊢
      have hre : (q_rem + q) + q_f = q_rem + (q + q_f) := RwFracFrag.qp_add_assoc _ _ _
      rcases hrel with ⟨hn, hq⟩ | ⟨hn, hq⟩
      · exact Or.inl ⟨by omega, by rw [hre, hq]⟩
      · exact Or.inr ⟨by omega, by rw [hre]; exact hq⟩
  have hunit : (Iris.View.Auth (DFrac.own 1) (AtomSep.DiscreteVal.mk (n - 1, q_rem + q)) : RwFracUR) •
      (Iris.View.Frag RwFracFrag.zero : RwFracUR) =
      (Iris.View.Auth (DFrac.own 1) (AtomSep.DiscreteVal.mk (n - 1, q_rem + q)) : RwFracUR) :=
    ORA.comm.trans (UORA.unit_left_id (α := RwFracUR))
  rw [hunit] at hupd
  unfold rwFracAuth rwFracFrag
  exact ownInG_update_2 (Extra := Extra) γ hupd

end RwFracLaws

/-! ## 2. AArch64 LSE Machine Code -/

/-- AArch64 LSE reader-acquire subroutine (`x0 = lockAddr`, returns to `x30`):
    `retry: ldar w1, [x0]; cmn w1, #2; b.hs retry; add w2, w1, #1; mov w3, w1;
     casal w3, w2, [x0]; cmp w3, w1; b.ne retry; ret`. -/
@[expose] def rwLockReadAcquireWords : List (BitVec 32) :=
  [ 0x88dffc01#32, 0x3100083f#32, 0x54ffffc2#32, 0x11000422#32, 0x2a0103e3#32,
    0x88e3fc02#32, 0x6b01007f#32, 0x54ffff21#32, 0xd65f03c0#32 ]

/-- AArch64 LSE reader-release subroutine (`x0 = lockAddr`, returns to `x30`):
    `movn w1, #0; ldaddal w1, w2, [x0]; ret`. -/
@[expose] def rwLockReadReleaseWords : List (BitVec 32) :=
  [ 0x12800001#32, 0xb8e10002#32, 0xd65f03c0#32 ]

/-- AArch64 LSE writer-acquire subroutine (`x0 = lockAddr`, returns to `x30`):
    `retry: movz w1, #0; movn w2, #0; casal w1, w2, [x0]; cbnz w1, retry; ret`. -/
@[expose] def rwLockWriteAcquireWords : List (BitVec 32) :=
  [ 0x52800001#32, 0x12800002#32, 0x88e1fc02#32, 0x35ffffa1#32, 0xd65f03c0#32 ]

/-- AArch64 LSE writer-release / initializer subroutine (`x0 = lockAddr`, returns to `x30`):
    `stlr wzr, [x0]; ret`. -/
@[expose] def rwLockWriteReleaseWords : List (BitVec 32) :=
  [ 0x889ffc1f#32, 0xd65f03c0#32 ]

/-! ### Private Pure-Instruction Evaluation & Register Preservation Helpers -/

private theorem evalPureWord_ret (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd65f03c0#32 rb = some (rb.x30, rb) := rfl

private theorem evalPureWord_movz_w1_0 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52800001#32 rb = some (pc + 4#64, { rb with x1 := 0#64 }) := rfl

private theorem evalPureWord_movn_w1_0 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x12800001#32 rb = some (pc + 4#64, { rb with x1 := 0xffffffff#64 }) := by
  change some (AtomSep.evalMoveWidePure pc .W32 .MOVN .x1 0#16 0 rb) = _
  cases rb
  simp only [AtomSep.evalMoveWidePure, MachineRegs.writeReg, MachineRegs.writeReg64]
  congr 2

private theorem evalPureWord_movn_w2_0 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x12800002#32 rb = some (pc + 4#64, { rb with x2 := 0xffffffff#64 }) := by
  change some (AtomSep.evalMoveWidePure pc .W32 .MOVN .x2 0#16 0 rb) = _
  cases rb
  simp only [AtomSep.evalMoveWidePure, MachineRegs.writeReg, MachineRegs.writeReg64]
  congr 2

private theorem zeroExtend_truncate_eq (v : BitVec 32) :
    (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  have hv := v.isLt
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hv (by decide)), Nat.mod_eq_of_lt hv]

private theorem evalPureWord_cbnz_w1_m12_zero (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x35ffffa1#32 { rb with x1 := 0#64 } =
      some (pc + 4#64, { rb with x1 := 0#64 }) := rfl

private theorem evalPureWord_cbnz_w1_m12_ne (pc : BitVec 64) (rb : MachineRegs) (v : BitVec 32)
    (hne : v ≠ 0#32) :
    evalPureWord? pc 0x35ffffa1#32 { rb with x1 := v.zeroExtend 64 } =
      some (pc + (-12#64), { rb with x1 := v.zeroExtend 64 }) := by
  change some (if (((v.zeroExtend 64).truncate 32).zeroExtend 64 == 0#64) != true
    then pc + (-12#64) else pc + 4#64, { rb with x1 := v.zeroExtend 64 }) = _
  rw [zeroExtend_truncate_eq]
  have hv : ((v.zeroExtend 64 == 0#64) != true) = true := by
    simp only [bne_iff_ne, ne_eq, beq_iff_eq]
    intro h0; apply hne
    have h := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_setWidth, BitVec.toNat_zero] at h
    apply BitVec.eq_of_toNat_eq
    rw [Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))] at h
    exact h
  rw [hv]; rfl

private theorem evalPureWord_add_w2_w1_1 (pc : BitVec 64) (rb : MachineRegs) (v : BitVec 32)
    (hx1 : rb.x1 = v.zeroExtend 64) :
    evalPureWord? pc 0x11000422#32 rb =
      some (pc + 4#64, { rb with x2 := (v + 1#32).zeroExtend 64 }) := by
  change some (pc + 4#64,
    { rb with x2 := (((((rb.x1.truncate 32).zeroExtend 64).truncate 32 + 1#32).zeroExtend 64).truncate 32).zeroExtend 64 }) = _
  rw [hx1, zeroExtend_truncate_eq, zeroExtend_truncate_eq, zeroExtend_truncate_eq]

private theorem evalPureWord_mov_w3_w1 (pc : BitVec 64) (rb : MachineRegs) (v : BitVec 32)
    (hx1 : rb.x1 = v.zeroExtend 64) :
    evalPureWord? pc 0x2a0103e3#32 rb =
      some (pc + 4#64, { rb with x3 := v.zeroExtend 64 }) := by
  change some (pc + 4#64,
    { rb with x3 := ((((0#64 ||| (((rb.x1.truncate 32).zeroExtend 64).truncate 32 <<< 0).zeroExtend 64).truncate 32).zeroExtend 64).truncate 32).zeroExtend 64 }) = _
  rw [hx1, zeroExtend_truncate_eq, zeroExtend_truncate_eq, BitVec.shiftLeft_zero, BitVec.zero_or,
    zeroExtend_truncate_eq, zeroExtend_truncate_eq]

private theorem evalPureWord_cmn_w1_2 (pc : BitVec 64) (rb : MachineRegs) (v : BitVec 32)
    (hx1 : rb.x1 = v.zeroExtend 64) :
    ∃ ps' : Arm64.PState,
      evalPureWord? pc 0x3100083f#32 rb = some (pc + 4#64, { rb with pstate := ps' }) ∧
      ps'.c = decide (2 ^ 32 ≤ v.toNat + 2) := by
  refine ⟨AtomSep.addPState v 2#32, ?_, ?_⟩
  · change some (pc + 4#64,
      { rb with pstate := AtomSep.addPState (((rb.x1.truncate 32).zeroExtend 64).truncate 32) 2#32 }) = _
    rw [hx1, zeroExtend_truncate_eq, zeroExtend_truncate_eq]
  · exact AtomSep.addPState_c v 2#32

private theorem evalPureWord_bhs_m8 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x54ffffc2#32 rb =
      some (if rb.pstate.c then pc + (-8#64) else pc + 4#64, rb) := rfl

private theorem evalPureWord_cmp_w3_w1 (pc : BitVec 64) (rb : MachineRegs) (v3 v1 : BitVec 32)
    (hx3 : rb.x3 = v3.zeroExtend 64) (hx1 : rb.x1 = v1.zeroExtend 64) :
    ∃ ps' : Arm64.PState,
      evalPureWord? pc 0x6b01007f#32 rb = some (pc + 4#64, { rb with pstate := ps' }) ∧
      ps'.z = decide (v3 = v1) := by
  refine ⟨AtomSep.subPState v3 v1, ?_, ?_⟩
  · let p := AtomSep.subPState (((rb.x3.truncate 32).zeroExtend 64).truncate 32)
      (((((rb.x1.truncate 32).zeroExtend 64).truncate 32 <<< 0).zeroExtend 64).truncate 32)
    change some (pc + 4#64, { rb with pstate := p }) = _
    have hp : p = AtomSep.subPState v3 v1 := by
      simp only [p, hx3, hx1, zeroExtend_truncate_eq, BitVec.shiftLeft_zero]
    rw [hp]
  · have h := AtomSep.conditionHolds_EQ_subPState v3 v1
    change (AtomSep.subPState v3 v1).z = (v3 == v1) at h
    rw [h]
    by_cases heq : v3 = v1 <;> simp [heq]

private theorem evalPureWord_bne_m28 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x54ffff21#32 rb =
      some (if !rb.pstate.z then pc + (-28#64) else pc + 4#64, rb) := rfl

private theorem writeReg_w32_x1_eq (rb : MachineRegs) (v : BitVec 32) :
    rb.writeReg .W32 .x1 (v.zeroExtend 64) = { rb with x1 := v.zeroExtend 64 } := by
  change { rb with x1 := ((v.zeroExtend 64).truncate 32).zeroExtend 64 } = _
  rw [zeroExtend_truncate_eq]

private theorem writeReg_w32_x2_eq (rb : MachineRegs) (v : BitVec 32) :
    rb.writeReg .W32 .x2 (v.zeroExtend 64) = { rb with x2 := v.zeroExtend 64 } := by
  change { rb with x2 := ((v.zeroExtend 64).truncate 32).zeroExtend 64 } = _
  rw [zeroExtend_truncate_eq]

private theorem writeReg_w32_x3_eq (rb : MachineRegs) (v : BitVec 32) :
    rb.writeReg .W32 .x3 (v.zeroExtend 64) = { rb with x3 := v.zeroExtend 64 } := by
  change { rb with x3 := ((v.zeroExtend 64).truncate 32).zeroExtend 64 } = _
  rw [zeroExtend_truncate_eq]

/-! ## 3. RwLock Handle, Invariant, Guards, and Guard Laws -/

/-- Pair of ghost names identifying an allocated readers-writer lock instance. -/
structure RwHandle where
  frac : GName
  val  : GName
  deriving DecidableEq

/-- Internal invariant of the LSE readers-writer lock:
    - `st = 0xffffffff`: writer-held (`rwFracAuth γ.frac 0 1`, writer holds `ghostVar` + `R a 1`).
    - `st = 0`: unlocked (`rwFracAuth γ.frac 0 1 ∗ ghostVar γ.val (.own 1) a ∗ R a 1`).
    - `1 ≤ n < 2^32 - 1`, `st = BitVec.ofNat 32 n`: `n` active readers, remaining fraction `q_rem`. -/
def rwLockInv {Extra : Nat → Iris.GFunctor} {α : Type}
    [InConstG Extra RwFracUR] [InConstG Extra (GhostVarUR α)]
    (γ : RwHandle) (l : BitVec 64) (R : α → Iris.Qp → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(∃ st : BitVec 32,
    ptsTo32 l (.own 1) st ∗
    ( (⌜st = 0xffffffff#32⌝ ∗ rwFracAuth γ.frac 0 1)
    ∨ (∃ a : α, ⌜st = 0#32⌝ ∗ rwFracAuth γ.frac 0 1 ∗ ghostVar γ.val (.own 1) a ∗ R a 1)
    ∨ (∃ n : Nat, ∃ q_rem : Iris.Qp, ∃ a : α,
        ⌜1 ≤ n ∧ n < 2 ^ 32 - 1 ∧ st = BitVec.ofNat 32 n⌝ ∗
        rwFracAuth γ.frac n q_rem ∗ ghostVar γ.val (.own q_rem) a ∗ R a q_rem)))

/-- Persistent predicate asserting `l` is a 4-byte-aligned LSE readers-writer lock under namespace
    `N` protecting stateful fractional resource `R` (bundling `mtCpuLse` for `CASAL`/`LDADDAL`). -/
def isRwLock {Extra : Nat → Iris.GFunctor} {α : Type}
    [InConstG Extra RwFracUR] [InConstG Extra (GhostVarUR α)]
    (N : AtomSep.MtIris.Namespace) (γ : RwHandle) (l : BitVec 64)
    (R : α → Iris.Qp → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(⌜l.toNat % 4 = 0⌝ ∗ mtCpuLse ∗ inv N.mask (rwLockInv γ l R))

/-- Exclusive writer-held guard token (owns full `ghostVar γ.val (.own 1) _`). -/
def rwWriteGuard {Extra : Nat → Iris.GFunctor} {α : Type}
    [InConstG Extra (GhostVarUR α)] (γ : RwHandle) : MtIPropFor Extra :=
  iprop(∃ a0 : α, ghostVar γ.val (.own 1) a0)

/-- Shared reader-held guard token witnessing value `a` and fractional share `q`. -/
def rwReadGuard {Extra : Nat → Iris.GFunctor} {α : Type}
    [InConstG Extra RwFracUR] [InConstG Extra (GhostVarUR α)]
    (γ : RwHandle) (a : α) (q : Iris.Qp) : MtIPropFor Extra :=
  iprop(rwFracFrag γ.frac q ∗ ghostVar γ.val (.own q) a)

section RwLockProofs

variable {Extra : Nat → Iris.GFunctor} {α : Type}
variable [InConstG Extra RwFracUR] [InConstG Extra (GhostVarUR α)]

instance instPersistentIsRwLock (N : AtomSep.MtIris.Namespace) (γ : RwHandle) (l : BitVec 64)
    (R : α → Iris.Qp → MtIPropFor Extra) : Persistent (isRwLock N γ l R) := by
  unfold isRwLock; infer_instance

instance instTimelessRwWriteGuard (γ : RwHandle) :
    Timeless (rwWriteGuard (Extra := Extra) (α := α) γ) := by
  unfold rwWriteGuard; infer_instance

instance instTimelessRwReadGuard (γ : RwHandle) (a : α) (q : Iris.Qp) :
    Timeless (rwReadGuard (Extra := Extra) γ a q) := by
  unfold rwReadGuard; infer_instance

/-- Two concurrent reader guards always agree on the protected state `a`. -/
theorem rwReadGuard_agree (γ : RwHandle) (a1 a2 : α) (q1 q2 : Iris.Qp) :
    iprop(rwReadGuard (Extra := Extra) γ a1 q1 ∗ rwReadGuard γ a2 q2) ⊢ ⌜a1 = a2⌝ := by
  unfold rwReadGuard
  refine (entails_of_eq (by ac_rfl :
      iprop((rwFracFrag γ.frac q1 ∗ ghostVar γ.val (.own q1) a1) ∗
            (rwFracFrag γ.frac q2 ∗ ghostVar γ.val (.own q2) a2)) =
      iprop((ghostVar γ.val (.own q1) a1 ∗ ghostVar γ.val (.own q2) a2) ∗
            (rwFracFrag γ.frac q1 ∗ rwFracFrag γ.frac q2)))).trans ?_
  exact sep_drop_r.trans (ghostVar_agree γ.val (.own q1) (.own q2) a1 a2)

omit [InConstG Extra RwFracUR] in
/-- Two writer guards cannot coexist simultaneously. -/
theorem rwWriteGuard_exclusive (γ : RwHandle) :
    iprop(rwWriteGuard (Extra := Extra) (α := α) γ ∗ rwWriteGuard (α := α) γ) ⊢ ⌜False⌝ := by
  unfold rwWriteGuard
  refine sep_exists_elim_l fun a1 => ?_
  refine sep_comm.mp.trans (sep_exists_elim_l fun a2 => ?_)
  exact ghostVar_full_exclusive γ.val (.own 1) a2 a1

/-- A writer guard and a reader guard cannot coexist simultaneously. -/
theorem rwWriteGuard_readGuard_false (γ : RwHandle) (a : α) (q : Iris.Qp) :
    iprop(rwWriteGuard (Extra := Extra) (α := α) γ ∗ rwReadGuard γ a q) ⊢ ⌜False⌝ := by
  unfold rwWriteGuard rwReadGuard
  refine sep_exists_elim_l fun a0 => ?_
  refine (entails_of_eq (by ac_rfl :
      iprop(ghostVar γ.val (.own 1) a0 ∗ (rwFracFrag γ.frac q ∗ ghostVar γ.val (.own q) a)) =
      iprop((ghostVar γ.val (.own 1) a0 ∗ ghostVar γ.val (.own q) a) ∗
            rwFracFrag γ.frac q))).trans ?_
  exact sep_drop_r.trans (ghostVar_full_exclusive γ.val (.own q) a0 a)

private theorem rwLockInv_pack (γ : RwHandle) (l : BitVec 64)
    (R : α → Iris.Qp → MtIPropFor Extra) (st : BitVec 32) :
    iprop(ptsTo32 (Extra := Extra) l (.own 1) st ∗
      ((⌜st = 0xffffffff#32⌝ ∗ rwFracAuth γ.frac 0 1)
        ∨ (∃ a : α, ⌜st = 0#32⌝ ∗ rwFracAuth γ.frac 0 1 ∗ ghostVar γ.val (.own 1) a ∗ R a 1)
        ∨ (∃ n : Nat, ∃ q_rem : Iris.Qp, ∃ a : α,
            ⌜1 ≤ n ∧ n < 2 ^ 32 - 1 ∧ st = BitVec.ofNat 32 n⌝ ∗
            rwFracAuth γ.frac n q_rem ∗ ghostVar γ.val (.own q_rem) a ∗ R a q_rem))) ⊢
      rwLockInv γ l R := by
  unfold rwLockInv
  exact exists_intro (Ψ := fun st : BitVec 32 => iprop(ptsTo32 l (.own 1) st ∗
    ((⌜st = 0xffffffff#32⌝ ∗ rwFracAuth γ.frac 0 1)
      ∨ (∃ a : α, ⌜st = 0#32⌝ ∗ rwFracAuth γ.frac 0 1 ∗ ghostVar γ.val (.own 1) a ∗ R a 1)
      ∨ (∃ n : Nat, ∃ q_rem : Iris.Qp, ∃ a : α,
          ⌜1 ≤ n ∧ n < 2 ^ 32 - 1 ∧ st = BitVec.ofNat 32 n⌝ ∗
          rwFracAuth γ.frac n q_rem ∗ ghostVar γ.val (.own q_rem) a ∗ R a q_rem)))) st

private theorem rwLockInv_writer (γ : RwHandle) (l : BitVec 64)
    (R : α → Iris.Qp → MtIPropFor Extra) :
    iprop(ptsTo32 (Extra := Extra) l (.own 1) 0xffffffff#32 ∗ rwFracAuth γ.frac 0 1) ⊢
      rwLockInv γ l R := by
  unfold rwLockInv
  refine Entails.trans ?_ (exists_intro 0xffffffff#32)
  exact sep_mono .rfl ((mtU_sep_pure_intro_l rfl .rfl).trans or_intro_l)

private theorem rwLockInv_unlocked (γ : RwHandle) (l : BitVec 64)
    (R : α → Iris.Qp → MtIPropFor Extra) (a : α) :
    iprop(ptsTo32 (Extra := Extra) l (.own 1) 0#32 ∗
          rwFracAuth γ.frac 0 1 ∗ ghostVar γ.val (.own 1) a ∗ R a 1) ⊢
      rwLockInv γ l R := by
  unfold rwLockInv
  refine Entails.trans ?_ (exists_intro 0#32)
  refine sep_mono .rfl (Entails.trans ?_ or_intro_r)
  refine Entails.trans ?_ or_intro_l
  refine Entails.trans ?_ (exists_intro a)
  exact mtU_sep_pure_intro_l rfl .rfl

private theorem rwLockInv_readers (γ : RwHandle) (l : BitVec 64)
    (R : α → Iris.Qp → MtIPropFor Extra)
    (n : Nat) (q_rem : Iris.Qp) (a : α) (hn1 : 1 ≤ n) (hn2 : n < 2 ^ 32 - 1) :
    iprop(ptsTo32 (Extra := Extra) l (.own 1) (BitVec.ofNat 32 n) ∗
          rwFracAuth γ.frac n q_rem ∗ ghostVar γ.val (.own q_rem) a ∗ R a q_rem) ⊢
      rwLockInv γ l R := by
  unfold rwLockInv
  refine Entails.trans ?_ (exists_intro (BitVec.ofNat 32 n))
  refine sep_mono .rfl (Entails.trans ?_ or_intro_r)
  refine Entails.trans ?_ or_intro_r
  refine Entails.trans ?_ (exists_intro n)
  refine Entails.trans ?_ (exists_intro q_rem)
  refine Entails.trans ?_ (exists_intro a)
  exact mtU_sep_pure_intro_l ⟨hn1, hn2, rfl⟩ .rfl

/-! ## 4. Allocation, Write Acquire/Release, and Read Acquire/Release -/

/-- Ghost allocation of an unlocked LSE readers-writer lock invariant from `mtCpuLse`, an
    already-zeroed 4-byte-aligned word, and full initial resource `R a0 1`. -/
theorem rwLock_alloc (N : AtomSep.MtIris.Namespace) (E : CoPset) {l : BitVec 64}
    (R : α → Iris.Qp → MtIPropFor Extra) (a0 : α) (hl : l.toNat % 4 = 0) :
    iprop(mtCpuLse (Extra := Extra) ∗ ptsTo32 l (.own 1) 0#32 ∗ R a0 1) ⊢
      |={E, E}=> iprop(∃ γ : RwHandle, isRwLock N γ l R) := by
  refine fupd_step (rwFracAuth_alloc_fupd (Extra := Extra) E) emp_sep.mpr ?_
  refine sep_exists_elim_l fun γf => ?_
  refine fupd_step (ghostVar_alloc_fupd (Extra := Extra) E a0) emp_sep.mpr ?_
  refine sep_exists_elim_l fun γv => ?_
  let γ : RwHandle := ⟨γf, γv⟩
  refine fupd_step (later_intro.trans (inv_alloc_ns (Extra := Extra) N E (rwLockInv γ l R)))
    (R := iprop(mtCpuLse (Extra := Extra)))
    ((entails_of_eq (by ac_rfl : _ =
      iprop((ptsTo32 l (.own 1) 0#32 ∗ rwFracAuth γ.frac 0 1 ∗
             ghostVar γ.val (.own 1) a0 ∗ R a0 1) ∗ mtCpuLse))).trans
      (sep_mono (rwLockInv_unlocked γ l R a0) .rfl)) ?_
  refine Entails.trans ?_ AtomSep.MtIris.fupd_intro
  refine Entails.trans ?_ (exists_intro (Ψ := fun γ => isRwLock N γ l R) γ)
  unfold isRwLock
  exact (entails_of_eq (by ac_rfl)).trans (mtU_sep_pure_intro_l hl .rfl)

/-- Mode-polymorphic (`WpMode.tot` or `WpMode.div`) initializer specification for
    `rwLockWriteReleaseWords` (`STLR WZR, [X0]; RET`): writes `0` to `l`, allocates
    `isRwLock N γ l R`, and returns to `rb.x30`. -/
theorem rwLock_newLock {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {l newPc : BitVec 64} {old : BitVec 32}
    {R : α → Iris.Qp → MtIPropFor Extra} {a0 : α} {rb : MachineRegs} {r : ExclRes}
    (halign : newPc.toNat % 4 = 0) (hl : l.toNat % 4 = 0) (hx0 : rb.x0 = l) :
    iprop(mtCpuLse ∗ codeWords newPc rwLockWriteReleaseWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo32 l (.own 1) old ∗ R a0 1 ∗
          (∀ γ : RwHandle, isRwLock N γ l R -∗ regsOwnAt tid rb -∗ exclMonAt tid none -∗
            wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E newPc := by
  let K : MtIPropFor Extra :=
    iprop(∀ γ : RwHandle, isRwLock N γ l R -∗ regsOwnAt tid rb -∗ exclMonAt tid none -∗
      wpModeStop m prog stop tid E rb.x30)
  change iprop(mtCpuLse ∗ codeWords newPc rwLockWriteReleaseWords ∗ erasedTrace ∗
    regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo32 l (.own 1) old ∗ R a0 1 ∗ K) ⊢ _
  have hdec_stlr : Arm64.decode 0x889ffc1f#32 = some (.ldarStlr .W32 false .x0 .xzr) := rfl
  refine wpModeStop_step_run
    (wpOneStep_stlr32 (Extra := Extra) (prog := prog) (stop := stop)
      (W := wpModeStop m prog stop) (tid := tid) (E := E) (pc := newPc) (ea := l)
      (word := 0x889ffc1f#32) (old := old) (rn := .x0) (rt := .xzr) (rb := rb) (r := r)
      halign hdec_stlr (by decide) hx0 hl)
    (R := iprop(mtCpuLse ∗ codeWords newPc rwLockWriteReleaseWords ∗ erasedTrace ∗ R a0 1 ∗ K))
    ((entails_of_eq (by ac_rfl : _ =
      iprop(codeWords newPc rwLockWriteReleaseWords ∗ erasedTrace ∗ mtCpuLse ∗
            regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo32 l (.own 1) old ∗ R a0 1 ∗ K))).trans
      ((sep_mono (dup_code_lookup (pc := newPc) (ws := rwLockWriteReleaseWords) 0 rfl
          (by bv_omega : newPc = newPc + BitVec.ofNat 64 (4 * 0)))
        (sep_mono (dup_pers erasedTrace) .rfl)).trans (entails_of_eq (by ac_rfl)))) ?_
  have hzero : (rb.readReg64 .xzr).truncate 32 = 0#32 := rfl
  simp only [hzero]
  refine wpModeStop_fupd_step (rwLock_alloc N E R a0 hl)
    (R := iprop(codeWords newPc rwLockWriteReleaseWords ∗ erasedTrace ∗
                regsOwnAt tid rb ∗ exclMonAt tid none ∗ K))
    (entails_of_eq (by ac_rfl)) ?_
  refine sep_exists_elim_l fun γ => ?_
  refine (entails_of_eq (by ac_rfl :
      _ = iprop(codeWords newPc rwLockWriteReleaseWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗
                (isRwLock N γ l R ∗ exclMonAt tid none ∗ K)))).trans ?_
  refine step_pure_mode 1 rfl (mod4_add halign (by decide))
    (by bv_omega : newPc + 4#64 = newPc + BitVec.ofNat 64 (4 * 1))
    (evalPureWord_ret (newPc + 4#64) rb) rfl ?_
  exact (entails_of_eq (by ac_rfl :
      _ = iprop((K ∗ isRwLock N γ l R ∗ regsOwnAt tid rb ∗ exclMonAt tid none) ∗
                (codeWords newPc rwLockWriteReleaseWords ∗ erasedTrace)))).trans
    (sep_drop_r.trans ((sep_mono (forall_elim γ) .rfl).trans wand_app3))

/-- Mode-polymorphic (`WpMode.tot` or `WpMode.div`) specification of `rwLockWriteReleaseWords`
    (`STLR WZR, [X0]; RET`): accepts full `R a' 1` for ANY new state `a' : α` and arbitrary
    (possibly non-timeless) `R`, releases the lock, and returns to `rb.x30`. -/
theorem rwLock_write_release {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : RwHandle}
    {l relPc : BitVec 64} {R : α → Iris.Qp → MtIPropFor Extra} {a' : α}
    {rb : MachineRegs} {r : ExclRes}
    (halign : relPc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = l) :
    iprop(codeWords relPc rwLockWriteReleaseWords ∗ isRwLock N γ l R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ rwWriteGuard (α := α) γ ∗ R a' 1 ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗ wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E relPc := by
  letI : Inhabited α := ⟨a'⟩
  letI : Inhabited Iris.Qp := ⟨1⟩
  let K : MtIPropFor Extra :=
    iprop(regsOwnAt tid rb -∗ exclMonAt tid none -∗ wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWords relPc rwLockWriteReleaseWords ∗ isRwLock N γ l R ∗ erasedTrace ∗
    regsOwnAt tid rb ∗ exclMonAt tid r ∗ rwWriteGuard (α := α) γ ∗ R a' 1 ∗ K) ⊢ _
  unfold isRwLock rwWriteGuard
  refine (entails_of_eq (by ac_rfl :
      _ = iprop(codeWords relPc rwLockWriteReleaseWords ∗
        (⌜l.toNat % 4 = 0⌝ ∗ inv N.mask (rwLockInv γ l R)) ∗
        mtCpuLse ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
        (∃ a0 : α, ghostVar γ.val (.own 1) a0) ∗ R a' 1 ∗ K))).trans ?_
  refine pure_elim_2nd fun hl => ?_
  refine (entails_of_eq (by ac_rfl :
      _ = iprop(((∃ a0 : α, ghostVar γ.val (.own 1) a0) ∗
        (codeWords relPc rwLockWriteReleaseWords ∗ inv N.mask (rwLockInv γ l R) ∗
         erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ R a' 1 ∗ K)) ∗ mtCpuLse))).trans
    (sep_drop_r.trans (sep_exists_elim_l fun a0 => ?_))
  refine wpModeStop_step_inv hsub
    (R := iprop(codeWord relPc 0x889ffc1f#32 ∗ codeWords relPc rwLockWriteReleaseWords ∗
                erasedTrace ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
                ghostVar γ.val (.own 1) a0 ∗ R a' 1 ∗ K))
    ((sep_mono .rfl (sep_mono (dup_code_lookup (pc := relPc) (ws := rwLockWriteReleaseWords) 0 rfl
        (by bv_omega : relPc = relPc + BitVec.ofNat 64 (4 * 0)))
      (sep_mono .rfl (sep_mono (dup_pers erasedTrace) .rfl)))).trans (entails_of_eq (by ac_rfl))) ?_
  unfold rwLockInv
  refine (sep_mono later_exists.mpr .rfl).trans (sep_exists_elim_l fun st => ?_)
  refine (sep_mono later_sep.mp .rfl).trans ?_
  refine wpOneStepModeStop_timeless_step (A := ptsTo32 l (.own 1) st)
    (R := iprop(▷ ((⌜st = 0xffffffff#32⌝ ∗ rwFracAuth γ.frac 0 1)
      ∨ (∃ a : α, ⌜st = 0#32⌝ ∗ rwFracAuth γ.frac 0 1 ∗ ghostVar γ.val (.own 1) a ∗ R a 1)
      ∨ (∃ n : Nat, ∃ q_rem : Iris.Qp, ∃ a : α,
          ⌜1 ≤ n ∧ n < 2 ^ 32 - 1 ∧ st = BitVec.ofNat 32 n⌝ ∗
          rwFracAuth γ.frac n q_rem ∗ ghostVar γ.val (.own q_rem) a ∗ R a q_rem)) ∗
      codeWord relPc 0x889ffc1f#32 ∗ codeWords relPc rwLockWriteReleaseWords ∗
      erasedTrace ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
      ghostVar γ.val (.own 1) a0 ∗ R a' 1 ∗ K))
    (entails_of_eq (by ac_rfl)) ?_
  refine sep_swap_12.trans ((sep_mono later_or.mp .rfl).trans (sep_or_elim_l ?_ ?_))
  · -- Writer-held branch: `st = 0xffffffff`, `rwFracAuth γ.frac 0 1`
    refine wpOneStepModeStop_timeless_step
      (A := iprop(⌜st = 0xffffffff#32⌝ ∗ rwFracAuth γ.frac 0 1))
      (R := iprop(ptsTo32 l (.own 1) st ∗ codeWord relPc 0x889ffc1f#32 ∗
                  codeWords relPc rwLockWriteReleaseWords ∗ erasedTrace ∗ erasedTrace ∗
                  regsOwnAt tid rb ∗ exclMonAt tid r ∗ ghostVar γ.val (.own 1) a0 ∗ R a' 1 ∗ K))
      (entails_of_eq (by ac_rfl)) ?_
    refine sep_assoc.mp.trans (mtU_sep_pure_elim_l fun _ => ?_)
    have hdec_stlr : Arm64.decode 0x889ffc1f#32 = some (.ldarStlr .W32 false .x0 .xzr) := rfl
    refine wpOneStepModeStop_mode_run_of_tot
      (wpOneStep_stlr32 (Extra := Extra) (prog := prog) (stop := stop)
        (W := wpModeStop m prog stop) (tid := tid) (E := E \ N.mask) (pc := relPc) (ea := l)
        (word := 0x889ffc1f#32) (old := st) (rn := .x0) (rt := .xzr) (rb := rb) (r := r)
        halign hdec_stlr (by decide) hx0 hl)
      (R := iprop(rwFracAuth γ.frac 0 1 ∗ codeWords relPc rwLockWriteReleaseWords ∗
                  erasedTrace ∗ ghostVar γ.val (.own 1) a0 ∗ R a' 1 ∗ K))
      (entails_of_eq (by ac_rfl)) ?_
    have hzero : (rb.readReg64 .xzr).truncate 32 = 0#32 := rfl
    simp only [hzero]
    refine fupd_bupd_step (ghostVar_update (Extra := Extra) γ.val a0 a')
      (R := iprop(ptsTo32 l (.own 1) 0#32 ∗ rwFracAuth γ.frac 0 1 ∗ R a' 1 ∗
                  codeWords relPc rwLockWriteReleaseWords ∗ erasedTrace ∗
                  regsOwnAt tid rb ∗ exclMonAt tid none ∗ K))
      (entails_of_eq (by ac_rfl)) ?_
    refine Entails.trans ?_ AtomSep.MtIris.fupd_intro
    have hinv : iprop(ptsTo32 (Extra := Extra) l (.own 1) 0#32 ∗
        rwFracAuth γ.frac 0 1 ∗ ghostVar γ.val (.own 1) a' ∗ R a' 1) ⊢ ▷ rwLockInv γ l R :=
      (rwLockInv_unlocked γ l R a').trans later_intro
    refine (entails_of_eq (by ac_rfl :
        _ = iprop((ptsTo32 l (.own 1) 0#32 ∗ rwFracAuth γ.frac 0 1 ∗
                   ghostVar γ.val (.own 1) a' ∗ R a' 1) ∗
                  (codeWords relPc rwLockWriteReleaseWords ∗ erasedTrace ∗
                   regsOwnAt tid rb ∗ (exclMonAt tid none ∗ K))))).trans
      (sep_mono hinv ?_)
    rw [threadContOf_runnable]
    refine step_pure_mode 1 rfl (mod4_add halign (by decide))
      (by bv_omega : relPc + 4#64 = relPc + BitVec.ofNat 64 (4 * 1))
      (evalPureWord_ret (relPc + 4#64) rb) rfl ?_
    exact (entails_of_eq (by ac_rfl :
        _ = iprop((K ∗ regsOwnAt tid rb ∗ exclMonAt tid none) ∗
                  (codeWords relPc rwLockWriteReleaseWords ∗ erasedTrace)))).trans
      (sep_drop_r.trans wand_app2)
  · -- Unlocked or Readers branch: contradicts writer's `ghostVar γ.val (.own 1) a0`
    refine (sep_mono later_or.mp .rfl).trans (sep_or_elim_l ?_ ?_)
    · refine (sep_mono later_exists.mpr .rfl).trans (sep_exists_elim_l fun a_inv => ?_)
      refine (sep_mono (later_sep.mp.trans (sep_mono .rfl (later_sep.mp.trans
        (sep_mono .rfl later_sep.mp)))) .rfl).trans ?_
      refine wpOneStepModeStop_timeless_step (A := ghostVar γ.val (.own 1) a_inv)
        (R := iprop(ghostVar γ.val (.own 1) a0 ∗
          (▷ ⌜st = 0#32⌝ ∗ ▷ rwFracAuth γ.frac 0 1 ∗ ▷ R a_inv 1 ∗ ptsTo32 l (.own 1) st ∗
           codeWord relPc 0x889ffc1f#32 ∗ codeWords relPc rwLockWriteReleaseWords ∗
           erasedTrace ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ R a' 1 ∗ K)))
        (entails_of_eq (by ac_rfl)) ?_
      refine sep_assoc.mpr.trans ?_
      exact (sep_mono (sep_comm.mp.trans (ghostVar_full_exclusive γ.val (.own 1) a0 a_inv)) .rfl).trans
        (mtU_sep_pure_elim_l False.elim)
    · refine (sep_mono later_exists.mpr .rfl).trans (sep_exists_elim_l fun n => ?_)
      refine (sep_mono later_exists.mpr .rfl).trans (sep_exists_elim_l fun q_rem => ?_)
      refine (sep_mono later_exists.mpr .rfl).trans (sep_exists_elim_l fun a_inv => ?_)
      refine (sep_mono (later_sep.mp.trans (sep_mono .rfl (later_sep.mp.trans
        (sep_mono .rfl later_sep.mp)))) .rfl).trans ?_
      refine wpOneStepModeStop_timeless_step (A := ghostVar γ.val (.own q_rem) a_inv)
        (R := iprop(ghostVar γ.val (.own 1) a0 ∗
          (▷ ⌜1 ≤ n ∧ n < 2 ^ 32 - 1 ∧ st = BitVec.ofNat 32 n⌝ ∗
           ▷ rwFracAuth γ.frac n q_rem ∗ ▷ R a_inv q_rem ∗ ptsTo32 l (.own 1) st ∗
           codeWord relPc 0x889ffc1f#32 ∗ codeWords relPc rwLockWriteReleaseWords ∗
           erasedTrace ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ R a' 1 ∗ K)))
        (entails_of_eq (by ac_rfl)) ?_
      refine sep_assoc.mpr.trans ?_
      exact (sep_mono (sep_comm.mp.trans (ghostVar_full_exclusive γ.val (.own q_rem) a0 a_inv)) .rfl).trans
        (mtU_sep_pure_elim_l False.elim)

/-- Specification of `rwLockWriteAcquireWords` (`WpMode.div`) for arbitrary (possibly non-timeless)
    `R`: spins via `CASAL 0 -> 0xffffffff` until the lock is unlocked, yielding `∃ a, R a 1 ∗
    rwWriteGuard γ` while preserving `PreservesCalleeRegs rb rb'` and `rb'.x0 = rb.x0`. -/
theorem rwLock_write_acquire {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : RwHandle}
    {l acqPc : BitVec 64} {R : α → Iris.Qp → MtIPropFor Extra}
    {rb : MachineRegs} {r : ExclRes}
    (halign : acqPc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = l) :
    iprop(codeWords acqPc rwLockWriteAcquireWords ∗ isRwLock N γ l R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          (∀ (a : α) (rb' : MachineRegs),
            ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = rb.x0⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗ rwWriteGuard (α := α) γ -∗ R a 1 -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E acqPc := by
  let K : MtIPropFor Extra :=
    iprop(∀ (a : α) (rb' : MachineRegs),
      ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = rb.x0⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗ rwWriteGuard (α := α) γ -∗ R a 1 -∗
      wpStop prog stop tid E rb.x30)
  change iprop(codeWords acqPc rwLockWriteAcquireWords ∗ isRwLock N γ l R ∗ erasedTrace ∗
    regsOwnAt tid rb ∗ exclMonAt tid r ∗ K) ⊢ _
  unfold isRwLock
  refine pure_elim_2nd fun hl => ?_
  let LoopState : Type := { p : MachineRegs × ExclRes // PreservesCalleeRegs rb p.1 ∧ p.1.x0 = l }
  let P : LoopState → MtIPropFor Extra := fun st =>
    iprop(codeWords acqPc rwLockWriteAcquireWords ∗ erasedTrace ∗ regsOwnAt tid st.val.1 ∗
          (mtCpuLse ∗ inv N.mask (rwLockInv γ l R) ∗ exclMonAt tid st.val.2 ∗ K))
  have hloop : ∀ st : LoopState, P st ⊢ wpStop prog stop tid E acqPc := by
    refine wpStop_loeb_at (P := P) fun st => ?_
    rcases st with ⟨⟨rc, rcMon⟩, hcal, hrc0⟩
    dsimp only [P]
    let IH : MtIPropFor Extra := iprop(∀ y : LoopState, P y -∗ wpStop prog stop tid E acqPc)
    change iprop(▷ IH ∗ codeWords acqPc rwLockWriteAcquireWords ∗ erasedTrace ∗
      regsOwnAt tid rc ∗ (mtCpuLse ∗ inv N.mask (rwLockInv γ l R) ∗ exclMonAt tid rcMon ∗ K)) ⊢ _
    -- [0] MOVZ w1, #0 (strips ▷ from IH)
    let r1 := { rc with x1 := 0#64 }
    refine step_pure_later 0 rfl halign (by bv_omega) (evalPureWord_movz_w1_0 acqPc rc) rfl ?_
    -- [1] MOVN w2, #0 (produces fresh £ 1 for CASAL invariant opening)
    let r2 := { r1 with x2 := 0xffffffff#64 }
    refine (entails_of_eq (by ac_rfl :
        _ = iprop(codeWords acqPc rwLockWriteAcquireWords ∗ erasedTrace ∗ regsOwnAt tid r1 ∗
                  ((£ 1 : MtIPropFor Extra) ∗ IH ∗ mtCpuLse ∗ inv N.mask (rwLockInv γ l R) ∗
                   exclMonAt tid rcMon ∗ K)))).trans ?_
    refine step_pure_lc 1 rfl (mod4_add halign (by decide)) (by bv_omega)
      (evalPureWord_movn_w2_0 (acqPc + 4#64) r1) (by bv_omega : (acqPc + 4#64) + 4#64 = acqPc + 8#64) ?_
    -- [2] CASAL w1, w2, [x0] opening invariant without ▷ via £ 1
    refine wpStop_step_inv_lc hsub
      (I := rwLockInv γ l R)
      (R := iprop(mtCpuLse ∗ mtCpuLse ∗ codeWord (acqPc + 8#64) 0x88e1fc02#32 ∗ codeWords acqPc rwLockWriteAcquireWords ∗
                  inv N.mask (rwLockInv γ l R) ∗ erasedTrace ∗ erasedTrace ∗
                  regsOwnAt tid r2 ∗ exclMonAt tid rcMon ∗ K ∗ IH ∗ (£ 1 : MtIPropFor Extra)))
      ((sep_mono .rfl (sep_mono (dup_code_lookup (pc := acqPc) (ws := rwLockWriteAcquireWords) 2 rfl
          (by bv_omega : acqPc + 8#64 = acqPc + BitVec.ofNat 64 (4 * 2)))
        (sep_mono (dup_pers erasedTrace) (sep_mono .rfl
          (sep_mono .rfl (sep_mono .rfl (sep_mono (dup_pers (mtCpuLse (Extra := Extra)))
            (sep_mono (dup_pers (inv N.mask (rwLockInv γ l R))) .rfl)))))))).trans
        (entails_of_eq (by dsimp only [r2]; ac_rfl))) ?_
    refine (sep_mono (by unfold rwLockInv; exact .rfl) .rfl).trans (sep_exists_elim_l fun st => ?_)
    have hdec_cas : Arm64.decode 0x88e1fc02#32 = some (.cas .W32 true true .x1 .x0 .x2) := rfl
    refine wpOneStepModeStop_div_run_of_tot
      (wpOneStep_cas32 (Extra := Extra) (prog := prog) (stop := stop)
        (W := wpStop prog stop) (tid := tid) (E := E \ N.mask) (pc := acqPc + 8#64) (ea := l)
        (word := 0x88e1fc02#32) (old := st) (acq := true) (rel := true)
        (rs := .x1) (rn := .x0) (rt := .x2) (rb := r2) (r := rcMon)
        (mod4_add halign (by decide)) hdec_cas (by decide) hrc0 hl)
      (R := iprop(((⌜st = 0xffffffff#32⌝ ∗ rwFracAuth γ.frac 0 1)
        ∨ (∃ a : α, ⌜st = 0#32⌝ ∗ rwFracAuth γ.frac 0 1 ∗ ghostVar γ.val (.own 1) a ∗ R a 1)
        ∨ (∃ n : Nat, ∃ q_rem : Iris.Qp, ∃ a : α,
            ⌜1 ≤ n ∧ n < 2 ^ 32 - 1 ∧ st = BitVec.ofNat 32 n⌝ ∗
            rwFracAuth γ.frac n q_rem ∗ ghostVar γ.val (.own q_rem) a ∗ R a q_rem)) ∗
        mtCpuLse ∗ codeWords acqPc rwLockWriteAcquireWords ∗ inv N.mask (rwLockInv γ l R) ∗
        erasedTrace ∗ K ∗ IH ∗ (£ 1 : MtIPropFor Extra)))
      (entails_of_eq (by ac_rfl)) ?_
    rw [writeReg_w32_x1_eq]
    have hr2_x1 : (r2.readReg64 .x1).truncate 32 = 0#32 := rfl
    have hr2_x2 : (r2.readReg64 .x2).truncate 32 = 0xffffffff#32 := rfl
    simp only [hr2_x1, hr2_x2]
    let r3 := { r2 with x1 := st.zeroExtend 64 }
    have hcal3 : PreservesCalleeRegs rb r3 := hcal
    have hr30 : r3.x0 = l := hrc0
    -- Retry tail when CAS fails (`st ≠ 0#32`): CBNZ back to acqPc, invoke IH
    have hretry_tail : st ≠ 0#32 →
        iprop(codeWords acqPc rwLockWriteAcquireWords ∗ erasedTrace ∗ regsOwnAt tid r3 ∗
              (mtCpuLse ∗ inv N.mask (rwLockInv γ l R) ∗ exclMonAt tid none ∗ K ∗ IH)) ⊢
          wpStop prog stop tid E ((acqPc + 8#64) + 4#64) := by
      intro hne
      refine wpStop_congr_pc (by bv_omega : (acqPc + 8#64) + 4#64 = acqPc + 12#64) ?_
      refine step_pure_lc 3 rfl (mod4_add halign (by decide)) (by bv_omega)
        (evalPureWord_cbnz_w1_m12_ne (acqPc + 12#64) r2 st hne)
        (by bv_omega : (acqPc + 12#64) + (-12#64) = acqPc) ?_
      let st' : LoopState := ⟨⟨r3, none⟩, hcal3, hr30⟩
      exact (entails_of_eq (by dsimp only [P, st']; ac_rfl :
          _ = iprop((IH ∗ P st') ∗ (£ 1 : MtIPropFor Extra)))).trans
        (sep_drop_r.trans ((sep_mono (forall_elim st') .rfl).trans wand_app1))
    -- Case split on the 3 invariant branches
    refine (entails_of_eq (by ac_rfl :
        _ = iprop(((⌜st = 0xffffffff#32⌝ ∗ rwFracAuth γ.frac 0 1)
          ∨ (∃ a : α, ⌜st = 0#32⌝ ∗ rwFracAuth γ.frac 0 1 ∗ ghostVar γ.val (.own 1) a ∗ R a 1)
          ∨ (∃ n : Nat, ∃ q_rem : Iris.Qp, ∃ a : α,
              ⌜1 ≤ n ∧ n < 2 ^ 32 - 1 ∧ st = BitVec.ofNat 32 n⌝ ∗
              rwFracAuth γ.frac n q_rem ∗ ghostVar γ.val (.own q_rem) a ∗ R a q_rem)) ∗
          ((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid r3 ∗
           ptsTo32 l (.own 1) (if st == 0#32 then 0xffffffff#32 else st) ∗
           exclMonAt tid none ∗ mtCpuLse ∗ codeWords acqPc rwLockWriteAcquireWords ∗
           inv N.mask (rwLockInv γ l R) ∗ erasedTrace ∗ K ∗ IH ∗ (£ 1 : MtIPropFor Extra))))).trans
      (sep_or_elim_l ?_ ?_)
    · -- Branch 1: writer-held (`st = 0xffffffff ≠ 0`), CAS failed
      refine sep_assoc.mp.trans (mtU_sep_pure_elim_l fun hst => ?_)
      have hne : st ≠ 0#32 := by rw [hst]; decide
      have hbe : (st == 0#32) = false := beq_eq_false_iff_ne.mpr hne
      simp only [hbe, Bool.false_eq_true, ↓reduceIte]; subst hst
      rw [threadContOf_runnable]
      refine Entails.trans ?_ AtomSep.MtIris.fupd_intro
      refine (entails_of_eq (by ac_rfl :
          _ = iprop((ptsTo32 l (.own 1) 0xffffffff#32 ∗ rwFracAuth γ.frac 0 1) ∗
                    (codeWords acqPc rwLockWriteAcquireWords ∗ erasedTrace ∗ regsOwnAt tid r3 ∗
                     (mtCpuLse ∗ inv N.mask (rwLockInv γ l R) ∗ exclMonAt tid none ∗ K ∗ IH)) ∗
                    ((£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra))))).trans
        (sep_mono (rwLockInv_writer γ l R) (sep_drop_r.trans (hretry_tail hne)))
    · refine sep_or_elim_l ?_ ?_
      · -- Branch 2: unlocked (`st = 0`), CAS SUCCEEDED!
        refine sep_exists_elim_l fun a => ?_
        refine sep_assoc.mp.trans (mtU_sep_pure_elim_l fun hst => ?_)
        subst hst; simp only [beq_self_eq_true, ↓reduceIte]
        rw [threadContOf_runnable]
        refine Entails.trans ?_ AtomSep.MtIris.fupd_intro
        refine (entails_of_eq (by ac_rfl :
            _ = iprop((ptsTo32 l (.own 1) 0xffffffff#32 ∗ rwFracAuth γ.frac 0 1) ∗
                      (codeWords acqPc rwLockWriteAcquireWords ∗ erasedTrace ∗ regsOwnAt tid r3 ∗
                       (exclMonAt tid none ∗ ghostVar γ.val (.own 1) a ∗ R a 1 ∗ K)) ∗
                      (mtCpuLse ∗ inv N.mask (rwLockInv γ l R) ∗ IH ∗ (£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra))))).trans
          (sep_mono (rwLockInv_writer γ l R) (sep_drop_r.trans ?_))
        refine wpStop_congr_pc (by bv_omega : (acqPc + 8#64) + 4#64 = acqPc + 12#64) ?_
        -- [3] CBNZ w1, -12 (falls through since w1 = 0)
        refine step_pure_lc 3 rfl (mod4_add halign (by decide)) (by bv_omega)
          (evalPureWord_cbnz_w1_m12_zero (acqPc + 12#64) r2)
          (by bv_omega : (acqPc + 12#64) + 4#64 = acqPc + 16#64) ?_
        -- [4] RET
        refine (entails_of_eq (by ac_rfl :
            _ = iprop(codeWords acqPc rwLockWriteAcquireWords ∗ erasedTrace ∗ regsOwnAt tid r3 ∗
                      ((£ 1 : MtIPropFor Extra) ∗ exclMonAt tid none ∗
                       ghostVar γ.val (.own 1) a ∗ R a 1 ∗ K)))).trans ?_
        refine step_pure_lc 4 rfl (mod4_add halign (by decide)) (by bv_omega)
          (evalPureWord_ret (acqPc + 16#64) r3) hcal3.x30_eq ?_
        have hguard : ghostVar (Extra := Extra) γ.val (.own 1) a ⊢ rwWriteGuard (α := α) γ := by
          unfold rwWriteGuard; exact exists_intro a
        have hpost : PreservesCalleeRegs rb r3 ∧ r3.x0 = rb.x0 := ⟨hcal3, hr30.trans hx0.symm⟩
        refine (entails_of_eq (by ac_rfl :
            _ = iprop((K ∗ regsOwnAt tid r3 ∗ exclMonAt tid none ∗
                       ghostVar γ.val (.own 1) a ∗ R a 1) ∗
                      (codeWords acqPc rwLockWriteAcquireWords ∗ erasedTrace ∗
                       (£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra))))).trans
          (sep_drop_r.trans ?_)
        refine (sep_mono ((forall_elim a).trans (forall_elim r3))
          (sep_mono .rfl (sep_mono .rfl (sep_mono hguard .rfl)))).trans ?_
        exact (mtU_sep_pure_intro_l hpost .rfl).trans
          ((entails_of_eq (by ac_rfl :
              iprop(⌜PreservesCalleeRegs rb r3 ∧ r3.x0 = rb.x0⌝ ∗
                ((⌜PreservesCalleeRegs rb r3 ∧ r3.x0 = rb.x0⌝ -∗
                  regsOwnAt tid r3 -∗ exclMonAt tid none -∗ rwWriteGuard (α := α) γ -∗ R a 1 -∗
                  wpStop prog stop tid E rb.x30) ∗
                 regsOwnAt tid r3 ∗ exclMonAt tid none ∗ rwWriteGuard (α := α) γ ∗ R a 1)) =
              iprop((⌜PreservesCalleeRegs rb r3 ∧ r3.x0 = rb.x0⌝ -∗
                  regsOwnAt tid r3 -∗ exclMonAt tid none -∗ rwWriteGuard (α := α) γ -∗ R a 1 -∗
                  wpStop prog stop tid E rb.x30) ∗
                ⌜PreservesCalleeRegs rb r3 ∧ r3.x0 = rb.x0⌝ ∗
                regsOwnAt tid r3 ∗ exclMonAt tid none ∗ rwWriteGuard (α := α) γ ∗ R a 1))).trans
            wand_app5)
      · -- Branch 3: active readers (`1 ≤ n < 2^32 - 1`), `st ≠ 0`, CAS failed
        refine sep_exists_elim_l fun n => sep_exists_elim_l fun q_rem => sep_exists_elim_l fun a => ?_
        refine sep_assoc.mp.trans (mtU_sep_pure_elim_l fun ⟨hn1, hn2, hst⟩ => ?_)
        have hne : st ≠ 0#32 := by
          rw [hst]; intro h0; have := congrArg BitVec.toNat h0
          simp only [BitVec.toNat_ofNat] at this; omega
        have hbe : (st == 0#32) = false := beq_eq_false_iff_ne.mpr hne
        simp only [hbe, Bool.false_eq_true, ↓reduceIte]; subst hst
        rw [threadContOf_runnable]
        refine Entails.trans ?_ AtomSep.MtIris.fupd_intro
        refine (entails_of_eq (by ac_rfl :
            _ = iprop((ptsTo32 l (.own 1) (BitVec.ofNat 32 n) ∗ rwFracAuth γ.frac n q_rem ∗
                       ghostVar γ.val (.own q_rem) a ∗ R a q_rem) ∗
                      (codeWords acqPc rwLockWriteAcquireWords ∗ erasedTrace ∗ regsOwnAt tid r3 ∗
                       (mtCpuLse ∗ inv N.mask (rwLockInv γ l R) ∗ exclMonAt tid none ∗ K ∗ IH)) ∗
                      ((£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra))))).trans
          (sep_mono (rwLockInv_readers γ l R n q_rem a hn1 hn2)
            (sep_drop_r.trans (hretry_tail hne)))
  exact (entails_of_eq (by dsimp only [P]; ac_rfl :
      _ = P ⟨⟨rb, r⟩, PreservesCalleeRegs.refl rb, hx0⟩)).trans
    (hloop ⟨⟨rb, r⟩, PreservesCalleeRegs.refl rb, hx0⟩)

/-- Specification of `rwLockReadAcquireWords` (`WpMode.div`) for arbitrary (possibly non-timeless)
    fractional `R`: spins via `LDAR` + overflow/writer guard (`CMN #2; B.HS`) + `CASAL` until it
    increments the reader count, yielding `∃ a q, R a q ∗ rwReadGuard γ a q` while preserving
    `PreservesCalleeRegs rb rb'` and `rb'.x0 = rb.x0`. -/
theorem rwLock_read_acquire {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : RwHandle}
    {l acqPc : BitVec 64} {R : α → Iris.Qp → MtIPropFor Extra}
    {rb : MachineRegs} {r : ExclRes}
    (hsplit : ∀ a q1 q2, R a (q1 + q2) ⊣⊢ iprop(R a q1 ∗ R a q2))
    (halign : acqPc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = l) :
    iprop(codeWords acqPc rwLockReadAcquireWords ∗ isRwLock N γ l R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          (∀ (a : α) (q : Iris.Qp) (rb' : MachineRegs),
            ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = rb.x0⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗ rwReadGuard γ a q -∗ R a q -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E acqPc := by
  let K : MtIPropFor Extra :=
    iprop(∀ (a : α) (q : Iris.Qp) (rb' : MachineRegs),
      ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = rb.x0⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗ rwReadGuard γ a q -∗ R a q -∗
      wpStop prog stop tid E rb.x30)
  change iprop(codeWords acqPc rwLockReadAcquireWords ∗ isRwLock N γ l R ∗ erasedTrace ∗
    regsOwnAt tid rb ∗ exclMonAt tid r ∗ K) ⊢ _
  unfold isRwLock
  refine pure_elim_2nd fun hl => ?_
  let LoopState : Type := { p : MachineRegs × ExclRes // PreservesCalleeRegs rb p.1 ∧ p.1.x0 = l }
  let P : LoopState → MtIPropFor Extra := fun st =>
    iprop(codeWords acqPc rwLockReadAcquireWords ∗ erasedTrace ∗ regsOwnAt tid st.val.1 ∗
          (mtCpuLse ∗ inv N.mask (rwLockInv γ l R) ∗ exclMonAt tid st.val.2 ∗ K))
  have hloop : ∀ st : LoopState, P st ⊢ wpStop prog stop tid E acqPc := by
    refine wpStop_loeb_at (P := P) fun st => ?_
    rcases st with ⟨⟨rc, rcMon⟩, hcal, hrc0⟩
    dsimp only [P]
    let IH : MtIPropFor Extra := iprop(∀ y : LoopState, P y -∗ wpStop prog stop tid E acqPc)
    let Floop : MtIPropFor Extra :=
      iprop(mtCpuLse ∗ codeWords acqPc rwLockReadAcquireWords ∗ inv N.mask (rwLockInv γ l R) ∗
            erasedTrace ∗ K)
    change iprop(▷ IH ∗ codeWords acqPc rwLockReadAcquireWords ∗ erasedTrace ∗
      regsOwnAt tid rc ∗ (mtCpuLse ∗ inv N.mask (rwLockInv γ l R) ∗ exclMonAt tid rcMon ∗ K)) ⊢
      wpStop prog stop tid E acqPc
    -- [0] LDAR w1, [x0]: read lock word under ▷ invariant (no need to unpack R!), strip ▷ from IH
    refine wpStop_step_inv hsub
      (P := iprop(▷ IH ∗ codeWords acqPc rwLockReadAcquireWords ∗ erasedTrace ∗
        regsOwnAt tid rc ∗ (mtCpuLse ∗ inv N.mask (rwLockInv γ l R) ∗ exclMonAt tid rcMon ∗ K)))
      (I := rwLockInv γ l R)
      (R := iprop(▷ IH ∗ codeWord acqPc 0x88dffc01#32 ∗ erasedTrace ∗
                  regsOwnAt tid rc ∗ exclMonAt tid rcMon ∗ Floop))
      ((sep_mono .rfl (sep_mono (dup_code_lookup (pc := acqPc) (ws := rwLockReadAcquireWords) 0 rfl
          (by bv_omega : acqPc = acqPc + BitVec.ofNat 64 (4 * 0)))
        (sep_mono (dup_pers erasedTrace) (sep_mono .rfl
          (sep_mono .rfl (sep_mono (dup_pers (inv N.mask (rwLockInv γ l R))) .rfl)))))).trans
        (entails_of_eq (by dsimp only [Floop]; ac_rfl))) ?_
    refine (sep_mono (later_mono (by unfold rwLockInv; exact .rfl)) .rfl).trans ?_
    refine (sep_mono later_exists.mpr .rfl).trans (sep_exists_elim_l fun obs => ?_)
    refine (sep_mono later_sep.mp .rfl).trans ?_
    let Bobs : MtIPropFor Extra :=
      iprop(▷ ((⌜obs = 0xffffffff#32⌝ ∗ rwFracAuth γ.frac 0 1)
        ∨ (∃ a : α, ⌜obs = 0#32⌝ ∗ rwFracAuth γ.frac 0 1 ∗ ghostVar γ.val (.own 1) a ∗ R a 1)
        ∨ (∃ n : Nat, ∃ q_rem : Iris.Qp, ∃ a : α,
            ⌜1 ≤ n ∧ n < 2 ^ 32 - 1 ∧ obs = BitVec.ofNat 32 n⌝ ∗
            rwFracAuth γ.frac n q_rem ∗ ghostVar γ.val (.own q_rem) a ∗ R a q_rem)))
    change iprop((▷ ptsTo32 l (.own 1) obs ∗ Bobs) ∗
      (▷ IH ∗ codeWord acqPc 0x88dffc01#32 ∗ erasedTrace ∗
       regsOwnAt tid rc ∗ exclMonAt tid rcMon ∗ Floop)) ⊢ _
    refine wpOneStepModeStop_timeless_step (A := ptsTo32 l (.own 1) obs)
      (R := iprop(Bobs ∗ ▷ IH ∗ codeWord acqPc 0x88dffc01#32 ∗ erasedTrace ∗
                  regsOwnAt tid rc ∗ exclMonAt tid rcMon ∗ Floop))
      (entails_of_eq (by ac_rfl)) ?_
    have hdec_ldar : Arm64.decode 0x88dffc01#32 = some (.ldarStlr .W32 true .x0 .x1) := rfl
    refine wpOneStepModeStop_div_run_later_of_tot
      (wpOneStep_ldar32 (Extra := Extra) (prog := prog) (stop := stop)
        (W := wpStop prog stop) (tid := tid) (E := E \ N.mask) (pc := acqPc) (ea := l)
        (word := 0x88dffc01#32) (v := obs) (rn := .x0) (rt := .x1) (dq := .own 1) (rb := rc)
        halign hdec_ldar (by decide) hrc0 hl)
      (L := IH)
      (R := iprop(Bobs ∗ exclMonAt tid rcMon ∗ Floop))
      (entails_of_eq (by ac_rfl)) ?_
    rw [writeReg_w32_x1_eq]
    refine Entails.trans ?_ AtomSep.MtIris.fupd_intro
    have hrepack : iprop(ptsTo32 (Extra := Extra) l (.own 1) obs ∗ Bobs) ⊢ ▷ rwLockInv γ l R :=
      (sep_mono later_intro .rfl).trans (later_sep.mpr.trans (later_mono (rwLockInv_pack γ l R obs)))
    let r1 := { rc with x1 := obs.zeroExtend 64 }
    rw [threadContOf_runnable]
    refine (entails_of_eq (by dsimp only [r1, Floop]; ac_rfl :
        _ = iprop((ptsTo32 l (.own 1) obs ∗ Bobs) ∗
                  (codeWords acqPc rwLockReadAcquireWords ∗ erasedTrace ∗ regsOwnAt tid r1 ∗
                   (mtCpuLse ∗ inv N.mask (rwLockInv γ l R) ∗ exclMonAt tid rcMon ∗ K ∗ IH)) ∗
                  (£ 1 : MtIPropFor Extra)))).trans
      (sep_mono hrepack (sep_drop_r.trans ?_))
    -- [1] CMN w1, #2
    rcases evalPureWord_cmn_w1_2 (acqPc + 4#64) r1 obs rfl with ⟨ps1, hcmn, hps1c⟩
    let r2 := { r1 with pstate := ps1 }
    refine step_pure_lc 1 rfl (mod4_add halign (by decide)) (by bv_omega)
      hcmn (by bv_omega : (acqPc + 4#64) + 4#64 = acqPc + 8#64) ?_
    -- [2] B.HS retry (offset -8)
    refine (entails_of_eq (by dsimp only [r2]; ac_rfl :
        _ = iprop(codeWords acqPc rwLockReadAcquireWords ∗ erasedTrace ∗ regsOwnAt tid r2 ∗
                  ((£ 1 : MtIPropFor Extra) ∗ mtCpuLse ∗ inv N.mask (rwLockInv γ l R) ∗
                   exclMonAt tid rcMon ∗ K ∗ IH)))).trans ?_
    by_cases hfull : 2 ^ 32 ≤ obs.toNat + 2
    · -- Writer-held or max readers: branch back to acqPc and invoke Löb IH
      refine step_pure_lc 2 rfl (mod4_add halign (by decide)) (by bv_omega)
        (evalPureWord_bhs_m8 (acqPc + 8#64) r2)
        (by change (if ps1.c then _ else _) = _; rw [hps1c]; simp [hfull]; bv_omega :
          (if r2.pstate.c then (acqPc + 8#64) + (-8#64) else (acqPc + 8#64) + 4#64) = acqPc) ?_
      let st' : LoopState := ⟨⟨r2, rcMon⟩, hcal, hrc0⟩
      have hre : iprop((£ 1 : MtIPropFor Extra) ∗ codeWords acqPc rwLockReadAcquireWords ∗
          erasedTrace ∗ regsOwnAt tid r2 ∗
          ((£ 1 : MtIPropFor Extra) ∗ mtCpuLse ∗ inv N.mask (rwLockInv γ l R) ∗
           exclMonAt tid rcMon ∗ K ∗ IH)) ⊢ iprop(IH ∗ P st') := by
        refine (entails_of_eq (by dsimp only [P, st']; ac_rfl :
            _ = iprop((IH ∗ P st') ∗ ((£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra))))).trans
          sep_drop_r
      exact hre.trans ((sep_mono (forall_elim st') .rfl).trans wand_app1)
    · -- Safe reader count (`obs.toNat + 2 < 2^32`): fall through to [3] ADD, [4] MOV, [5] CASAL
      have hobs_lt : obs.toNat + 2 < 2 ^ 32 := by omega
      refine step_pure_lc 2 rfl (mod4_add halign (by decide)) (by bv_omega)
        (evalPureWord_bhs_m8 (acqPc + 8#64) r2)
        (by change (if ps1.c then _ else _) = _; rw [hps1c]; simp [hfull]; bv_omega :
          (if r2.pstate.c then (acqPc + 8#64) + (-8#64) else (acqPc + 8#64) + 4#64) = acqPc + 12#64) ?_
      -- [3] ADD w2, w1, #1
      let r3 := { r2 with x2 := (obs + 1#32).zeroExtend 64 }
      refine (entails_of_eq (by ac_rfl :
          _ = iprop((codeWords acqPc rwLockReadAcquireWords ∗ erasedTrace ∗ regsOwnAt tid r2 ∗
                    (mtCpuLse ∗ inv N.mask (rwLockInv γ l R) ∗ exclMonAt tid rcMon ∗ K ∗ IH)) ∗
              ((£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra))))).trans (sep_drop_r.trans ?_)
      refine step_pure_lc 3 rfl (mod4_add halign (by decide)) (by bv_omega)
        (evalPureWord_add_w2_w1_1 (acqPc + 12#64) r2 obs rfl)
        (by bv_omega : (acqPc + 12#64) + 4#64 = acqPc + 16#64) ?_
      -- [4] MOV w3, w1 (produces fresh £ 1 for CASAL invariant opening)
      let r4 := { r3 with x3 := obs.zeroExtend 64 }
      refine (entails_of_eq (by dsimp only [r3]; ac_rfl :
          _ = iprop((codeWords acqPc rwLockReadAcquireWords ∗ erasedTrace ∗ regsOwnAt tid r3 ∗
                    (mtCpuLse ∗ inv N.mask (rwLockInv γ l R) ∗ exclMonAt tid rcMon ∗ K ∗ IH)) ∗
              (£ 1 : MtIPropFor Extra)))).trans (sep_drop_r.trans ?_)
      refine step_pure_lc 4 rfl (mod4_add halign (by decide)) (by bv_omega)
        (evalPureWord_mov_w3_w1 (acqPc + 16#64) r3 obs rfl)
        (by bv_omega : (acqPc + 16#64) + 4#64 = acqPc + 20#64) ?_
      -- [5] CASAL w3, w2, [x0] opening invariant without ▷ via £ 1
      refine wpStop_step_inv_lc hsub
        (I := rwLockInv γ l R)
        (R := iprop(mtCpuLse ∗ mtCpuLse ∗ codeWord (acqPc + 20#64) 0x88e3fc02#32 ∗ codeWords acqPc rwLockReadAcquireWords ∗
                    inv N.mask (rwLockInv γ l R) ∗ erasedTrace ∗ erasedTrace ∗
                    regsOwnAt tid r4 ∗ exclMonAt tid rcMon ∗ K ∗ IH))
        ((sep_mono .rfl (sep_mono (dup_code_lookup (pc := acqPc) (ws := rwLockReadAcquireWords) 5 rfl
            (by bv_omega : acqPc + 20#64 = acqPc + BitVec.ofNat 64 (4 * 5)))
          (sep_mono (dup_pers erasedTrace) (sep_mono .rfl
            (sep_mono (dup_pers (mtCpuLse (Extra := Extra)))
              (sep_mono (dup_pers (inv N.mask (rwLockInv γ l R))) .rfl)))))).trans
          (entails_of_eq (by dsimp only [r4]; ac_rfl))) ?_
      refine (sep_mono (by unfold rwLockInv; exact .rfl) .rfl).trans (sep_exists_elim_l fun cur => ?_)
      have hdec_cas : Arm64.decode 0x88e3fc02#32 = some (.cas .W32 true true .x3 .x0 .x2) := rfl
      refine wpOneStepModeStop_div_run_of_tot
        (wpOneStep_cas32 (Extra := Extra) (prog := prog) (stop := stop)
          (W := wpStop prog stop) (tid := tid) (E := E \ N.mask) (pc := acqPc + 20#64) (ea := l)
          (word := 0x88e3fc02#32) (old := cur) (acq := true) (rel := true)
          (rs := .x3) (rn := .x0) (rt := .x2) (rb := r4) (r := rcMon)
          (mod4_add halign (by decide)) hdec_cas (by decide) hrc0 hl)
        (R := iprop(((⌜cur = 0xffffffff#32⌝ ∗ rwFracAuth γ.frac 0 1)
          ∨ (∃ a : α, ⌜cur = 0#32⌝ ∗ rwFracAuth γ.frac 0 1 ∗ ghostVar γ.val (.own 1) a ∗ R a 1)
          ∨ (∃ n : Nat, ∃ q_rem : Iris.Qp, ∃ a : α,
              ⌜1 ≤ n ∧ n < 2 ^ 32 - 1 ∧ cur = BitVec.ofNat 32 n⌝ ∗
              rwFracAuth γ.frac n q_rem ∗ ghostVar γ.val (.own q_rem) a ∗ R a q_rem)) ∗
          mtCpuLse ∗ codeWords acqPc rwLockReadAcquireWords ∗ inv N.mask (rwLockInv γ l R) ∗
          erasedTrace ∗ K ∗ IH))
        (entails_of_eq (by ac_rfl)) ?_
      rw [writeReg_w32_x3_eq]
      have hr4_x3 : (r4.readReg64 .x3).truncate 32 = obs := by
        change (obs.zeroExtend 64).truncate 32 = obs; exact zeroExtend_truncate_eq obs
      have hr4_x2 : (r4.readReg64 .x2).truncate 32 = obs + 1#32 := by
        change ((obs + 1#32).zeroExtend 64).truncate 32 = obs + 1#32
        exact zeroExtend_truncate_eq (obs + 1#32)
      simp only [hr4_x3, hr4_x2]
      let r5 := { r4 with x3 := cur.zeroExtend 64 }
      by_cases hmatch : cur = obs
      · -- CAS SUCCEEDED (`cur = obs`): update ghost state, split R, then CMP/B.NE/RET
        subst hmatch; simp only [beq_self_eq_true, ↓reduceIte]
        have hsucc_tail : ∀ (a : α) (q : Iris.Qp),
            iprop(codeWords acqPc rwLockReadAcquireWords ∗ erasedTrace ∗ regsOwnAt tid r5 ∗
                  (exclMonAt tid none ∗ rwReadGuard γ a q ∗ R a q ∗ K)) ⊢
              wpStop prog stop tid E ((acqPc + 20#64) + 4#64) := by
          intro a q
          refine wpStop_congr_pc (by bv_omega : (acqPc + 20#64) + 4#64 = acqPc + 24#64) ?_
          rcases evalPureWord_cmp_w3_w1 (acqPc + 24#64) r5 cur cur rfl rfl with ⟨ps2, hcmp, hps2z⟩
          let r6 := { r5 with pstate := ps2 }
          refine step_pure_lc 6 rfl (mod4_add halign (by decide)) (by bv_omega)
            hcmp (by bv_omega : (acqPc + 24#64) + 4#64 = acqPc + 28#64) ?_
          refine (entails_of_eq (by dsimp only [r6]; ac_rfl :
              _ = iprop((codeWords acqPc rwLockReadAcquireWords ∗ erasedTrace ∗ regsOwnAt tid r6 ∗
                        (exclMonAt tid none ∗ rwReadGuard γ a q ∗ R a q ∗ K)) ∗
                  (£ 1 : MtIPropFor Extra)))).trans (sep_drop_r.trans ?_)
          refine step_pure_lc 7 rfl (mod4_add halign (by decide)) (by bv_omega)
            (evalPureWord_bne_m28 (acqPc + 28#64) r6)
            (by change (if !ps2.z then _ else _) = _; simp [hps2z]; bv_omega :
              (if !r6.pstate.z then (acqPc + 28#64) + (-28#64) else (acqPc + 28#64) + 4#64) = acqPc + 32#64) ?_
          refine (entails_of_eq (by ac_rfl :
              _ = iprop((codeWords acqPc rwLockReadAcquireWords ∗ erasedTrace ∗ regsOwnAt tid r6 ∗
                        (exclMonAt tid none ∗ rwReadGuard γ a q ∗ R a q ∗ K)) ∗
                  (£ 1 : MtIPropFor Extra)))).trans (sep_drop_r.trans ?_)
          refine step_pure_lc 8 rfl (mod4_add halign (by decide)) (by bv_omega)
            (evalPureWord_ret (acqPc + 32#64) r6) hcal.x30_eq ?_
          have hpost : PreservesCalleeRegs rb r6 ∧ r6.x0 = rb.x0 := ⟨hcal, hrc0.trans hx0.symm⟩
          refine (entails_of_eq (by ac_rfl :
              _ = iprop((K ∗ regsOwnAt tid r6 ∗ exclMonAt tid none ∗
                         rwReadGuard γ a q ∗ R a q) ∗
                        (codeWords acqPc rwLockReadAcquireWords ∗ erasedTrace ∗
                         (£ 1 : MtIPropFor Extra))))).trans (sep_drop_r.trans ?_)
          refine (sep_mono (((forall_elim a).trans (forall_elim q)).trans (forall_elim r6)) .rfl).trans ?_
          exact (mtU_sep_pure_intro_l hpost .rfl).trans
            ((entails_of_eq (by ac_rfl :
                iprop(⌜PreservesCalleeRegs rb r6 ∧ r6.x0 = rb.x0⌝ ∗
                  ((⌜PreservesCalleeRegs rb r6 ∧ r6.x0 = rb.x0⌝ -∗
                    regsOwnAt tid r6 -∗ exclMonAt tid none -∗ rwReadGuard γ a q -∗ R a q -∗
                    wpStop prog stop tid E rb.x30) ∗
                   regsOwnAt tid r6 ∗ exclMonAt tid none ∗ rwReadGuard γ a q ∗ R a q)) =
                iprop((⌜PreservesCalleeRegs rb r6 ∧ r6.x0 = rb.x0⌝ -∗
                    regsOwnAt tid r6 -∗ exclMonAt tid none -∗ rwReadGuard γ a q -∗ R a q -∗
                    wpStop prog stop tid E rb.x30) ∗
                  ⌜PreservesCalleeRegs rb r6 ∧ r6.x0 = rb.x0⌝ ∗
                  regsOwnAt tid r6 ∗ exclMonAt tid none ∗ rwReadGuard γ a q ∗ R a q))).trans
              wand_app5)
        -- Split the 3 invariant branches on CAS success
        refine (entails_of_eq (by ac_rfl :
            _ = iprop(((⌜cur = 0xffffffff#32⌝ ∗ rwFracAuth γ.frac 0 1)
              ∨ (∃ a : α, ⌜cur = 0#32⌝ ∗ rwFracAuth γ.frac 0 1 ∗ ghostVar γ.val (.own 1) a ∗ R a 1)
              ∨ (∃ n : Nat, ∃ q_rem : Iris.Qp, ∃ a : α,
                  ⌜1 ≤ n ∧ n < 2 ^ 32 - 1 ∧ cur = BitVec.ofNat 32 n⌝ ∗
                  rwFracAuth γ.frac n q_rem ∗ ghostVar γ.val (.own q_rem) a ∗ R a q_rem)) ∗
              ((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid r5 ∗ ptsTo32 l (.own 1) (cur + 1#32) ∗
               exclMonAt tid none ∗ mtCpuLse ∗ codeWords acqPc rwLockReadAcquireWords ∗
               inv N.mask (rwLockInv γ l R) ∗ erasedTrace ∗ K ∗ IH)))).trans
          (sep_or_elim_l ?_ ?_)
        · -- Writer-held: impossible because `cur.toNat + 2 < 2^32`
          refine sep_assoc.mp.trans (mtU_sep_pure_elim_l fun hcur => ?_)
          subst hcur
          exact False.elim (by simp only [BitVec.toNat_ofNat] at hobs_lt; omega)
        · refine sep_or_elim_l ?_ ?_
          · -- Unlocked (`cur = 0`) -> 1 active reader with `q = Qp.half 1`
            refine sep_exists_elim_l fun a => ?_
            refine sep_assoc.mp.trans (mtU_sep_pure_elim_l fun hcur => ?_)
            subst hcur
            let q := Iris.Qp.half 1
            have h1_eq : q + q = 1 := Iris.Qp.half_add_half 1
            have hR_split : R a 1 ⊢ iprop(R a q ∗ R a q) := by
              rw [← h1_eq]; exact (hsplit a q q).mp
            have hgv_split : ghostVar (Extra := Extra) γ.val (.own 1) a ⊢
                iprop(ghostVar γ.val (.own q) a ∗ ghostVar γ.val (.own q) a) := by
              have hd : DFrac.own q • DFrac.own q = DFrac.own 1 := by rw [Iris.DFrac.op_own, h1_eq]
              rw [← hd]; exact ghostVar_split γ.val (.own q) (.own q) a
            refine fupd_bupd_step (rwFracAuth_acquire (Extra := Extra) γ.frac 0 1)
              (R := iprop(R a 1 ∗ ghostVar γ.val (.own 1) a ∗ ptsTo32 l (.own 1) (0#32 + 1#32) ∗
                          mtCpuLse ∗ codeWords acqPc rwLockReadAcquireWords ∗ inv N.mask (rwLockInv γ l R) ∗
                          erasedTrace ∗ regsOwnAt tid r5 ∗ exclMonAt tid none ∗ K ∗ IH ∗
                          (£ 1 : MtIPropFor Extra)))
              (entails_of_eq (by ac_rfl)) ?_
            rw [threadContOf_runnable]
            refine Entails.trans ?_ AtomSep.MtIris.fupd_intro
            refine (entails_of_eq (by dsimp only [q]; ac_rfl :
                _ = iprop(R a 1 ∗ ghostVar γ.val (.own 1) a ∗
                  (ptsTo32 l (.own 1) (0#32 + 1#32) ∗ rwFracAuth γ.frac 1 q ∗
                   rwFracFrag γ.frac q ∗ mtCpuLse ∗ codeWords acqPc rwLockReadAcquireWords ∗
                   inv N.mask (rwLockInv γ l R) ∗ erasedTrace ∗ regsOwnAt tid r5 ∗
                   exclMonAt tid none ∗ K ∗ IH ∗ (£ 1 : MtIPropFor Extra))))).trans ?_
            refine (sep_mono hR_split (sep_mono hgv_split .rfl)).trans ?_
            have hzero1 : (0#32 + 1#32 : BitVec 32) = BitVec.ofNat 32 1 := rfl
            rw [hzero1]
            have hrg : iprop(rwFracFrag (Extra := Extra) γ.frac q ∗ ghostVar γ.val (.own q) a) ⊢
                rwReadGuard γ a q := by unfold rwReadGuard; exact .rfl
            refine (entails_of_eq (by ac_rfl :
                _ = iprop((ptsTo32 l (.own 1) (BitVec.ofNat 32 1) ∗ rwFracAuth γ.frac 1 q ∗
                           ghostVar γ.val (.own q) a ∗ R a q) ∗
                          ((rwFracFrag γ.frac q ∗ ghostVar γ.val (.own q) a) ∗
                           codeWords acqPc rwLockReadAcquireWords ∗ erasedTrace ∗
                           regsOwnAt tid r5 ∗ exclMonAt tid none ∗ R a q ∗ K) ∗
                          (mtCpuLse ∗ inv N.mask (rwLockInv γ l R) ∗ IH ∗ (£ 1 : MtIPropFor Extra))))).trans
              (sep_mono (rwLockInv_readers γ l R 1 q a (by omega) (by decide))
                (sep_drop_r.trans ((sep_mono hrg .rfl).trans
                  ((entails_of_eq (by ac_rfl)).trans (hsucc_tail a q)))))
          · -- Readers (`1 ≤ n < 2^32 - 1`) -> `n + 1` active readers with `q = Qp.half q_rem`
            refine sep_exists_elim_l fun n => sep_exists_elim_l fun q_rem => sep_exists_elim_l fun a => ?_
            refine sep_assoc.mp.trans (mtU_sep_pure_elim_l fun ⟨hn1, hn2, hcur⟩ => ?_)
            have hcur_nat : cur.toNat = n := by
              rw [hcur, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            have hn_next_lt : n + 1 < 2 ^ 32 - 1 := by omega
            have hnext_bv : cur + 1#32 = BitVec.ofNat 32 (n + 1) := by
              rw [hcur]; apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            let q := Iris.Qp.half q_rem
            have hq_eq : q + q = q_rem := Iris.Qp.half_add_half q_rem
            have hR_split : R a q_rem ⊢ iprop(R a q ∗ R a q) := by
              rw [← hq_eq]; exact (hsplit a q q).mp
            have hgv_split : ghostVar (Extra := Extra) γ.val (.own q_rem) a ⊢
                iprop(ghostVar γ.val (.own q) a ∗ ghostVar γ.val (.own q) a) := by
              have hd : DFrac.own q • DFrac.own q = DFrac.own q_rem := by rw [Iris.DFrac.op_own, hq_eq]
              rw [← hd]; exact ghostVar_split γ.val (.own q) (.own q) a
            refine fupd_bupd_step (rwFracAuth_acquire (Extra := Extra) γ.frac n q_rem)
              (R := iprop(R a q_rem ∗ ghostVar γ.val (.own q_rem) a ∗
                          ptsTo32 l (.own 1) (cur + 1#32) ∗
                          mtCpuLse ∗ codeWords acqPc rwLockReadAcquireWords ∗ inv N.mask (rwLockInv γ l R) ∗
                          erasedTrace ∗ regsOwnAt tid r5 ∗ exclMonAt tid none ∗ K ∗ IH ∗
                          (£ 1 : MtIPropFor Extra)))
              (entails_of_eq (by ac_rfl)) ?_
            rw [threadContOf_runnable]
            refine Entails.trans ?_ AtomSep.MtIris.fupd_intro
            refine (entails_of_eq (by dsimp only [q]; ac_rfl :
                _ = iprop(R a q_rem ∗ ghostVar γ.val (.own q_rem) a ∗
                  (ptsTo32 l (.own 1) (cur + 1#32) ∗ rwFracAuth γ.frac (n + 1) q ∗
                   rwFracFrag γ.frac q ∗ mtCpuLse ∗ codeWords acqPc rwLockReadAcquireWords ∗
                   inv N.mask (rwLockInv γ l R) ∗ erasedTrace ∗ regsOwnAt tid r5 ∗
                   exclMonAt tid none ∗ K ∗ IH ∗ (£ 1 : MtIPropFor Extra))))).trans ?_
            refine (sep_mono hR_split (sep_mono hgv_split .rfl)).trans ?_
            rw [hnext_bv]
            have hrg : iprop(rwFracFrag (Extra := Extra) γ.frac q ∗ ghostVar γ.val (.own q) a) ⊢
                rwReadGuard γ a q := by unfold rwReadGuard; exact .rfl
            refine (entails_of_eq (by ac_rfl :
                _ = iprop((ptsTo32 l (.own 1) (BitVec.ofNat 32 (n + 1)) ∗
                           rwFracAuth γ.frac (n + 1) q ∗ ghostVar γ.val (.own q) a ∗ R a q) ∗
                          ((rwFracFrag γ.frac q ∗ ghostVar γ.val (.own q) a) ∗
                           codeWords acqPc rwLockReadAcquireWords ∗ erasedTrace ∗
                           regsOwnAt tid r5 ∗ exclMonAt tid none ∗ R a q ∗ K) ∗
                          (mtCpuLse ∗ inv N.mask (rwLockInv γ l R) ∗ IH ∗ (£ 1 : MtIPropFor Extra))))).trans
              (sep_mono (rwLockInv_readers γ l R (n + 1) q a (by omega) hn_next_lt)
                (sep_drop_r.trans ((sep_mono hrg .rfl).trans
                  ((entails_of_eq (by ac_rfl)).trans (hsucc_tail a q)))))
      · -- CAS FAILED (`cur ≠ obs`): re-pack invariant unchanged, CMP/B.NE back to acqPc, invoke IH
        have hbe : (cur == obs) = false := beq_eq_false_iff_ne.mpr hmatch
        simp only [hbe, Bool.false_eq_true, ↓reduceIte]
        rw [threadContOf_runnable]
        refine Entails.trans ?_ AtomSep.MtIris.fupd_intro
        refine (entails_of_eq (by ac_rfl :
            _ = iprop((ptsTo32 l (.own 1) cur ∗
                       ((⌜cur = 0xffffffff#32⌝ ∗ rwFracAuth γ.frac 0 1)
                         ∨ (∃ a : α, ⌜cur = 0#32⌝ ∗ rwFracAuth γ.frac 0 1 ∗ ghostVar γ.val (.own 1) a ∗ R a 1)
                         ∨ (∃ n : Nat, ∃ q_rem : Iris.Qp, ∃ a : α,
                             ⌜1 ≤ n ∧ n < 2 ^ 32 - 1 ∧ cur = BitVec.ofNat 32 n⌝ ∗
                             rwFracAuth γ.frac n q_rem ∗ ghostVar γ.val (.own q_rem) a ∗ R a q_rem))) ∗
                      (codeWords acqPc rwLockReadAcquireWords ∗ erasedTrace ∗ regsOwnAt tid r5 ∗
                       (mtCpuLse ∗ inv N.mask (rwLockInv γ l R) ∗ exclMonAt tid none ∗ K ∗ IH)) ∗
                      (£ 1 : MtIPropFor Extra)))).trans
          (sep_mono (rwLockInv_pack γ l R cur) (sep_drop_r.trans ?_))
        refine wpStop_congr_pc (by bv_omega : (acqPc + 20#64) + 4#64 = acqPc + 24#64) ?_
        rcases evalPureWord_cmp_w3_w1 (acqPc + 24#64) r5 cur obs rfl rfl with ⟨ps2, hcmp, hps2z⟩
        let r6 := { r5 with pstate := ps2 }
        refine step_pure_lc 6 rfl (mod4_add halign (by decide)) (by bv_omega)
          hcmp (by bv_omega : (acqPc + 24#64) + 4#64 = acqPc + 28#64) ?_
        refine (entails_of_eq (by dsimp only [r6]; ac_rfl :
            _ = iprop((codeWords acqPc rwLockReadAcquireWords ∗ erasedTrace ∗ regsOwnAt tid r6 ∗
                      (mtCpuLse ∗ inv N.mask (rwLockInv γ l R) ∗ exclMonAt tid none ∗ K ∗ IH)) ∗
                (£ 1 : MtIPropFor Extra)))).trans (sep_drop_r.trans ?_)
        refine step_pure_lc 7 rfl (mod4_add halign (by decide)) (by bv_omega)
          (evalPureWord_bne_m28 (acqPc + 28#64) r6)
          (by change (if !ps2.z then _ else _) = _; simp [hps2z, hmatch]; bv_omega :
            (if !r6.pstate.z then (acqPc + 28#64) + (-28#64) else (acqPc + 28#64) + 4#64) = acqPc) ?_
        let st' : LoopState := ⟨⟨r6, none⟩, hcal, hrc0⟩
        have hre : iprop((£ 1 : MtIPropFor Extra) ∗ codeWords acqPc rwLockReadAcquireWords ∗
            erasedTrace ∗ regsOwnAt tid r6 ∗
            (mtCpuLse ∗ inv N.mask (rwLockInv γ l R) ∗ exclMonAt tid none ∗ K ∗ IH)) ⊢ iprop(IH ∗ P st') :=
          (entails_of_eq (by dsimp only [P, st']; ac_rfl :
              _ = iprop((IH ∗ P st') ∗ (£ 1 : MtIPropFor Extra)))).trans sep_drop_r
        exact hre.trans ((sep_mono (forall_elim st') .rfl).trans wand_app1)
  exact (entails_of_eq (by dsimp only [P]; ac_rfl :
      _ = P ⟨⟨rb, r⟩, PreservesCalleeRegs.refl rb, hx0⟩)).trans
    (hloop ⟨⟨rb, r⟩, PreservesCalleeRegs.refl rb, hx0⟩)

omit [InConstG Extra RwFracUR] [InConstG Extra (GhostVarUR α)] in
private theorem wpOneStep_ldaddal_w1_w2_x0 {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc ea : BitVec 64} {old : BitVec 32}
    {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hea : rb.readReg64 .x0 = ea) (hea_align : ea.toNat % 4 = 0) :
    iprop(mtCpuLse (Extra := Extra) ∗ codeWord pc 0xb8e10002#32 ∗ regsOwnAt tid rb ∗
          ptsTo32 ea (.own 1) old ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid (rb.writeReg .W32 .x2 (old.zeroExtend 64)) ∗
          ptsTo32 ea (.own 1) (old + (rb.readReg64 .x1).truncate 32) ∗
          exclMonAt tid none)) := by
  have h := wpOneStep_atomicRmw32 (Extra := Extra) (prog := prog) (stop := stop) (W := W)
    (tid := tid) (E := E) (pc := pc) (ea := ea) (word := 0xb8e10002#32) (old := old)
    (op := .ADD) (acq := true) (rel := true) (rs := .x1) (rn := .x0) (rt := .x2)
    (rb := rb) (r := r) halign (by decide) (by decide) hea hea_align
  rw [evalAtomicOp_add32] at h
  exact h

omit [InConstG Extra RwFracUR] [InConstG Extra (GhostVarUR α)] in
private theorem rwLock_read_release_ret_tail {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {relPc : BitVec 64} {rb : MachineRegs} {st : BitVec 32}
    (halign : relPc.toNat % 4 = 0) :
    let r2 := { { rb with x1 := 0xffffffff#64 } with x2 := st.zeroExtend 64 }
    let K : MtIPropFor Extra :=
      iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = rb.x0⌝ -∗
        regsOwnAt tid rb' -∗ exclMonAt tid none -∗ wpModeStop m prog stop tid E rb.x30)
    iprop(regsOwnAt tid r2 ∗ exclMonAt tid none ∗
          (codeWords relPc rwLockReadReleaseWords ∗ erasedTrace ∗ K)) ⊢
      threadContOf m (wpModeStop m prog stop) tid E (.runnable ((relPc + 4#64) + 4#64)) := by
  intro r2 K
  rw [threadContOf_runnable]
  refine wpModeStop_congr_pc (by bv_omega : (relPc + 4#64) + 4#64 = relPc + 8#64) ?_
  refine (entails_of_eq (by ac_rfl :
      _ = iprop(codeWords relPc rwLockReadReleaseWords ∗ erasedTrace ∗ regsOwnAt tid r2 ∗
                (exclMonAt tid none ∗ K)))).trans ?_
  refine step_pure_mode 2 rfl (mod4_add halign (by decide)) (by bv_omega)
    (evalPureWord_ret (relPc + 8#64) r2) rfl ?_
  have hpost : PreservesCalleeRegs rb r2 ∧ r2.x0 = rb.x0 :=
    ⟨PreservesCalleeRegs.refl rb, rfl⟩
  refine (entails_of_eq (by ac_rfl :
      _ = iprop((K ∗ regsOwnAt tid r2 ∗ exclMonAt tid none) ∗
                (codeWords relPc rwLockReadReleaseWords ∗ erasedTrace)))).trans
    (sep_drop_r.trans ((sep_mono (forall_elim r2) .rfl).trans ?_))
  exact (mtU_sep_pure_intro_l hpost .rfl).trans
    ((entails_of_eq (by ac_rfl :
        iprop(⌜PreservesCalleeRegs rb r2 ∧ r2.x0 = rb.x0⌝ ∗
          ((⌜PreservesCalleeRegs rb r2 ∧ r2.x0 = rb.x0⌝ -∗
            regsOwnAt tid r2 -∗ exclMonAt tid none -∗ wpModeStop m prog stop tid E rb.x30) ∗
           regsOwnAt tid r2 ∗ exclMonAt tid none)) =
        iprop((⌜PreservesCalleeRegs rb r2 ∧ r2.x0 = rb.x0⌝ -∗
            regsOwnAt tid r2 -∗ exclMonAt tid none -∗ wpModeStop m prog stop tid E rb.x30) ∗
          ⌜PreservesCalleeRegs rb r2 ∧ r2.x0 = rb.x0⌝ ∗
          regsOwnAt tid r2 ∗ exclMonAt tid none))).trans
      wand_app3)

private theorem rwLock_read_release_close_inv {E : CoPset} {γ : RwHandle}
    {l : BitVec 64} {R : α → Iris.Qp → MtIPropFor Extra}
    {a_inv : α} {q q_rem : Iris.Qp} {n : Nat}
    (hn1 : 1 ≤ n) (hn2 : n < 2 ^ 32 - 1) :
    iprop(rwFracAuth γ.frac n q_rem ∗ rwFracFrag γ.frac q ∗
          ptsTo32 l (.own 1) (BitVec.ofNat 32 (n - 1)) ∗
          ghostVar γ.val (.own (q_rem + q)) a_inv ∗ ▷ (R a_inv (q_rem + q))) ⊢
      |={E, E}=> ▷ rwLockInv γ l R := by
  refine fupd_bupd_step (rwFracAuth_release (Extra := Extra) γ.frac n q_rem q)
    (R := iprop(ptsTo32 l (.own 1) (BitVec.ofNat 32 (n - 1)) ∗
                ghostVar γ.val (.own (q_rem + q)) a_inv ∗ ▷ (R a_inv (q_rem + q))))
    (entails_of_eq (by ac_rfl)) ?_
  by_cases hn_last : n = 1
  · subst hn_last; simp only [Nat.sub_self]
    have hq1 : rwFracAuth (Extra := Extra) γ.frac 0 (q_rem + q) ⊢
        iprop(⌜q_rem + q = 1⌝ ∗ rwFracAuth γ.frac 0 (q_rem + q)) :=
      (and_intro (rwFracAuth_zero_eq_one γ.frac (q_rem + q)) .rfl).trans persistent_and_sep_mp
    refine (sep_mono hq1 .rfl).trans (sep_assoc.mp.trans (mtU_sep_pure_elim_l fun hq_eq => ?_))
    rw [hq_eq]
    have h0_bv : BitVec.ofNat 32 0 = 0#32 := rfl
    rw [h0_bv]
    refine Entails.trans ?_ AtomSep.MtIris.fupd_intro
    refine (entails_of_eq (by ac_rfl :
        _ = iprop(ptsTo32 l (.own 1) 0#32 ∗ rwFracAuth γ.frac 0 1 ∗
                  ghostVar γ.val (.own 1) a_inv ∗ ▷ (R a_inv 1)))).trans ?_
    exact (sep_mono later_intro (sep_mono later_intro (sep_mono later_intro .rfl))).trans
      ((sep_mono .rfl (sep_mono .rfl later_sep.mpr)).trans
        ((sep_mono .rfl later_sep.mpr).trans
          (later_sep.mpr.trans (later_mono (rwLockInv_unlocked γ l R a_inv)))))
  · refine Entails.trans ?_ AtomSep.MtIris.fupd_intro
    refine (entails_of_eq (by ac_rfl :
        _ = iprop(ptsTo32 l (.own 1) (BitVec.ofNat 32 (n - 1)) ∗
                  rwFracAuth γ.frac (n - 1) (q_rem + q) ∗
                  ghostVar γ.val (.own (q_rem + q)) a_inv ∗ ▷ (R a_inv (q_rem + q))))).trans ?_
    exact (sep_mono later_intro (sep_mono later_intro (sep_mono later_intro .rfl))).trans
      ((sep_mono .rfl (sep_mono .rfl later_sep.mpr)).trans
        ((sep_mono .rfl later_sep.mpr).trans
          (later_sep.mpr.trans (later_mono (rwLockInv_readers γ l R (n - 1) (q_rem + q) a_inv
            (by omega) (by omega))))))

private theorem bv32_add_neg1 {n : Nat} (hn : 1 ≤ n) :
    BitVec.ofNat 32 n + 0xffffffff#32 = BitVec.ofNat 32 (n - 1) := by
  have h1 : BitVec.ofNat 32 n = BitVec.ofNat 32 (n - 1) + 1#32 := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [h1, BitVec.add_assoc]
  have h0 : (1#32 + 0xffffffff#32 : BitVec 32) = 0#32 := rfl
  rw [h0, BitVec.add_zero]

private theorem ghostVar_agree_combine {Extra : Nat → Iris.GFunctor} {α : Type}
    [InConstG Extra (GhostVarUR α)] (γ : GName) (q1 q2 : Iris.Qp) (a1 a2 : α) :
    iprop(ghostVar (Extra := Extra) γ (.own q1) a1 ∗ ghostVar γ (.own q2) a2) ⊢
      iprop(⌜a1 = a2⌝ ∗ ghostVar γ (.own (q1 + q2)) a2) := by
  refine (and_intro (ghostVar_agree γ (.own q1) (.own q2) a1 a2) .rfl).trans
    (persistent_and_sep_mp.trans (mtU_sep_pure_elim_l fun heq => ?_))
  subst heq; refine mtU_sep_pure_intro_l rfl ?_
  have hd : DFrac.own q1 • DFrac.own q2 = DFrac.own (q1 + q2) := Iris.DFrac.op_own
  rw [← hd]; exact ghostVar_combine γ (.own q1) (.own q2) a1

/-- Helper for the active-readers branch of `rwLock_read_release` (isolated to keep kernel terms
    compact). Executes `LDADDAL w1, w2, [x0]` (`w1 = -1`), combines `▷ (R a q_rem)` with `R a q`
    under `▷`, updates `rwFracAuth`, closes `▷ rwLockInv`, and steps `RET`. -/
private theorem rwLock_read_release_readers_step {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : RwHandle}
    {l relPc : BitVec 64} {R : α → Iris.Qp → MtIPropFor Extra}
    {a a_inv : α} {q q_rem : Iris.Qp} {n : Nat} {st : BitVec 32}
    {rb : MachineRegs} {r : ExclRes}
    (hsplit : ∀ a q1 q2, R a (q1 + q2) ⊣⊢ iprop(R a q1 ∗ R a q2))
    (halign : relPc.toNat % 4 = 0) (hl : l.toNat % 4 = 0) (hx0 : rb.x0 = l)
    (hn1 : 1 ≤ n) (hn2 : n < 2 ^ 32 - 1) (hst : st = BitVec.ofNat 32 n) :
    iprop(rwFracAuth γ.frac n q_rem ∗ ghostVar γ.val (.own q_rem) a_inv ∗
          ▷ (R a_inv q_rem) ∗ ptsTo32 l (.own 1) st ∗
          mtCpuLse ∗ codeWord (relPc + 4#64) 0xb8e10002#32 ∗ regsOwnAt tid { rb with x1 := 0xffffffff#64 } ∗
          exclMonAt tid r ∗ erasedTrace ∗
          (codeWords relPc rwLockReadReleaseWords ∗ erasedTrace ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = rb.x0⌝ -∗
              regsOwnAt tid rb' -∗ exclMonAt tid none -∗ wpModeStop m prog stop tid E rb.x30)) ∗
          rwFracFrag γ.frac q ∗ ghostVar γ.val (.own q) a ∗ R a q) ⊢
      wpOneStepModeStop m prog stop (wpModeStop m prog stop) tid (E \ N.mask) (relPc + 4#64)
        (fun tn => iprop(|={E \ N.mask, E \ N.mask}=>
          (▷ rwLockInv γ l R ∗ threadContOf m (wpModeStop m prog stop) tid E tn))) := by
  let r1 := { rb with x1 := 0xffffffff#64 }
  let K : MtIPropFor Extra :=
    iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = rb.x0⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗ wpModeStop m prog stop tid E rb.x30)
  let F : MtIPropFor Extra := iprop(codeWords relPc rwLockReadReleaseWords ∗ erasedTrace ∗ K)
  let M : MtIPropFor Extra :=
    iprop(mtCpuLse ∗ codeWord (relPc + 4#64) 0xb8e10002#32 ∗ regsOwnAt tid r1 ∗ exclMonAt tid r ∗ erasedTrace)
  change iprop(rwFracAuth γ.frac n q_rem ∗ ghostVar γ.val (.own q_rem) a_inv ∗
    ▷ (R a_inv q_rem) ∗ ptsTo32 l (.own 1) st ∗
    mtCpuLse ∗ codeWord (relPc + 4#64) 0xb8e10002#32 ∗ regsOwnAt tid r1 ∗ exclMonAt tid r ∗
    erasedTrace ∗ F ∗ rwFracFrag γ.frac q ∗ ghostVar γ.val (.own q) a ∗ R a q) ⊢ _
  refine (entails_of_eq (by dsimp only [M]; ac_rfl :
      _ = iprop((ghostVar γ.val (.own q_rem) a_inv ∗ ghostVar γ.val (.own q) a) ∗
                (rwFracAuth γ.frac n q_rem ∗ ▷ (R a_inv q_rem) ∗ ptsTo32 l (.own 1) st ∗
                 M ∗ F ∗ rwFracFrag γ.frac q ∗ R a q)))).trans
    ((sep_mono (ghostVar_agree_combine γ.val q_rem q a_inv a) .rfl).trans
      (sep_assoc.mp.trans (mtU_sep_pure_elim_l fun heq => ?_)))
  subst heq
  have hR_comb : iprop(▷ (R a_inv q_rem) ∗ R a_inv q) ⊢ ▷ (R a_inv (q_rem + q)) :=
    (sep_mono .rfl later_intro).trans
      (later_sep.mpr.trans (later_mono (hsplit a_inv q_rem q).mpr))
  refine (entails_of_eq (by ac_rfl :
      _ = iprop((▷ (R a_inv q_rem) ∗ R a_inv q) ∗
                (ghostVar γ.val (.own (q_rem + q)) a_inv ∗ rwFracAuth γ.frac n q_rem ∗
                 ptsTo32 l (.own 1) st ∗ M ∗ F ∗ rwFracFrag γ.frac q)))).trans
    ((sep_mono hR_comb .rfl).trans ?_)
  refine wpOneStepModeStop_mode_run_of_tot
    (wpOneStep_ldaddal_w1_w2_x0 (Extra := Extra) (prog := prog) (stop := stop)
      (W := wpModeStop m prog stop) (tid := tid) (E := E \ N.mask) (pc := relPc + 4#64) (ea := l)
      (old := st) (rb := r1) (r := r) (mod4_add halign (by decide)) hx0 hl)
    (R := iprop(rwFracAuth γ.frac n q_rem ∗ rwFracFrag γ.frac q ∗
                ghostVar γ.val (.own (q_rem + q)) a_inv ∗ ▷ (R a_inv (q_rem + q)) ∗ F))
    (entails_of_eq (by dsimp only [M]; ac_rfl)) ?_
  rw [writeReg_w32_x2_eq]
  have hr1_x1 : (r1.readReg64 .x1).truncate 32 = 0xffffffff#32 := rfl
  rw [hr1_x1, hst, bv32_add_neg1 hn1]
  let r2 := { r1 with x2 := (BitVec.ofNat 32 n).zeroExtend 64 }
  refine fupd_step (rwLock_read_release_close_inv (E := E \ N.mask) (γ := γ) (l := l) (R := R)
      (a_inv := a_inv) (q := q) (q_rem := q_rem) (n := n) hn1 hn2)
    (R := iprop(regsOwnAt tid r2 ∗ exclMonAt tid none ∗ F))
    (entails_of_eq (by ac_rfl)) ?_
  refine Entails.trans ?_ AtomSep.MtIris.fupd_intro
  exact sep_mono .rfl (rwLock_read_release_ret_tail halign)

/-- Mode-polymorphic (`WpMode.tot` or `WpMode.div`) specification of `rwLockReadReleaseWords`
    (`MOVN w1, #0; LDADDAL w1, w2, [x0]; RET`) for arbitrary (possibly non-timeless) fractional
    `R`: returns the reader's share `R a q` and guard `rwReadGuard γ a q` to the lock invariant,
    reconstituting full `R a 1` when the last reader exits. -/
theorem rwLock_read_release {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : RwHandle}
    {l relPc : BitVec 64} {R : α → Iris.Qp → MtIPropFor Extra} {a : α} {q : Iris.Qp}
    {rb : MachineRegs} {r : ExclRes}
    (hsplit : ∀ a q1 q2, R a (q1 + q2) ⊣⊢ iprop(R a q1 ∗ R a q2))
    (halign : relPc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = l) :
    iprop(codeWords relPc rwLockReadReleaseWords ∗ isRwLock N γ l R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ rwReadGuard γ a q ∗ R a q ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = rb.x0⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗ wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E relPc := by
  letI : Inhabited α := ⟨a⟩
  letI : Inhabited Iris.Qp := ⟨1⟩
  let K : MtIPropFor Extra :=
    iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = rb.x0⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗ wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWords relPc rwLockReadReleaseWords ∗ isRwLock N γ l R ∗ erasedTrace ∗
    regsOwnAt tid rb ∗ exclMonAt tid r ∗ rwReadGuard γ a q ∗ R a q ∗ K) ⊢ _
  unfold isRwLock rwReadGuard
  refine pure_elim_2nd fun hl => ?_
  -- [0] MOVN w1, #0
  let r1 := { rb with x1 := 0xffffffff#64 }
  refine (entails_of_eq (by ac_rfl :
      _ = iprop(codeWords relPc rwLockReadReleaseWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗
                (mtCpuLse ∗ inv N.mask (rwLockInv γ l R) ∗ exclMonAt tid r ∗
                 rwFracFrag γ.frac q ∗ ghostVar γ.val (.own q) a ∗ R a q ∗ K)))).trans ?_
  refine step_pure_mode 0 rfl halign (by bv_omega) (evalPureWord_movn_w1_0 relPc rb) rfl ?_
  -- [1] LDADDAL w1, w2, [x0] opening invariant under ▷ (valid in both .tot and .div!)
  let F : MtIPropFor Extra :=
    iprop(codeWords relPc rwLockReadReleaseWords ∗ erasedTrace ∗ K)
  let M : MtIPropFor Extra :=
    iprop(mtCpuLse ∗ codeWord (relPc + 4#64) 0xb8e10002#32 ∗ regsOwnAt tid r1 ∗ exclMonAt tid r ∗ erasedTrace)
  refine wpModeStop_step_inv hsub
    (I := rwLockInv γ l R)
    (R := iprop(M ∗ F ∗ rwFracFrag γ.frac q ∗ ghostVar γ.val (.own q) a ∗ R a q))
    ((sep_mono (dup_code_lookup (pc := relPc) (ws := rwLockReadReleaseWords) 1 rfl
        (by bv_omega : relPc + 4#64 = relPc + BitVec.ofNat 64 (4 * 1)))
      (sep_mono (dup_pers erasedTrace) .rfl)).trans (entails_of_eq (by dsimp only [M, F]; ac_rfl))) ?_
  unfold rwLockInv
  refine (sep_mono later_exists.mpr .rfl).trans (sep_exists_elim_l fun st => ?_)
  refine (sep_mono later_sep.mp .rfl).trans ?_
  let Bst : MtIPropFor Extra :=
    iprop(▷ ((⌜st = 0xffffffff#32⌝ ∗ rwFracAuth γ.frac 0 1)
      ∨ (∃ a_inv : α, ⌜st = 0#32⌝ ∗ rwFracAuth γ.frac 0 1 ∗ ghostVar γ.val (.own 1) a_inv ∗ R a_inv 1)
      ∨ (∃ n : Nat, ∃ q_rem : Iris.Qp, ∃ a_inv : α,
          ⌜1 ≤ n ∧ n < 2 ^ 32 - 1 ∧ st = BitVec.ofNat 32 n⌝ ∗
          rwFracAuth γ.frac n q_rem ∗ ghostVar γ.val (.own q_rem) a_inv ∗ R a_inv q_rem)))
  change iprop((▷ ptsTo32 l (.own 1) st ∗ Bst) ∗
    (M ∗ F ∗ rwFracFrag γ.frac q ∗ ghostVar γ.val (.own q) a ∗ R a q)) ⊢ _
  refine wpOneStepModeStop_timeless_step (A := ptsTo32 l (.own 1) st)
    (R := iprop(Bst ∗ M ∗ F ∗ rwFracFrag γ.frac q ∗ ghostVar γ.val (.own q) a ∗ R a q))
    (entails_of_eq (by ac_rfl)) ?_
  refine sep_swap_12.trans ((sep_mono (by dsimp only [Bst]; exact later_or.mp) .rfl).trans (sep_or_elim_l ?_ ?_))
  · refine wpOneStepModeStop_timeless_step
      (A := iprop(⌜st = 0xffffffff#32⌝ ∗ rwFracAuth γ.frac 0 1))
      (R := iprop(ptsTo32 l (.own 1) st ∗ M ∗ F ∗ rwFracFrag γ.frac q ∗
                  ghostVar γ.val (.own q) a ∗ R a q))
      (entails_of_eq (by ac_rfl)) ?_
    refine (entails_of_eq (by ac_rfl :
        _ = iprop((rwFracAuth γ.frac 0 1 ∗ rwFracFrag γ.frac q) ∗
                  (⌜st = 0xffffffff#32⌝ ∗ ptsTo32 l (.own 1) st ∗ M ∗ F ∗
                   ghostVar γ.val (.own q) a ∗ R a q)))).trans ?_
    exact (sep_mono (rwFracAuth_frag_pos γ.frac 0 1 q) .rfl).trans
      (mtU_sep_pure_elim_l fun h => False.elim (by omega))
  · refine (sep_mono later_or.mp .rfl).trans (sep_or_elim_l ?_ ?_)
    · refine (sep_mono later_exists.mpr .rfl).trans (sep_exists_elim_l fun a_inv => ?_)
      refine (sep_mono (later_sep.mp.trans (sep_mono .rfl later_sep.mp)) .rfl).trans ?_
      refine wpOneStepModeStop_timeless_step (A := rwFracAuth γ.frac 0 1)
        (R := iprop(rwFracFrag γ.frac q ∗
          (▷ ⌜st = 0#32⌝ ∗ ▷ (ghostVar γ.val (.own 1) a_inv ∗ R a_inv 1) ∗
           ptsTo32 l (.own 1) st ∗ M ∗ F ∗ ghostVar γ.val (.own q) a ∗ R a q)))
        (entails_of_eq (by ac_rfl)) ?_
      refine sep_assoc.mpr.trans ?_
      exact (sep_mono (rwFracAuth_frag_pos γ.frac 0 1 q) .rfl).trans
        (mtU_sep_pure_elim_l fun h => False.elim (by omega))
    · refine (sep_mono later_exists.mpr .rfl).trans (sep_exists_elim_l fun n => ?_)
      refine (sep_mono later_exists.mpr .rfl).trans (sep_exists_elim_l fun q_rem => ?_)
      refine (sep_mono later_exists.mpr .rfl).trans (sep_exists_elim_l fun a_inv => ?_)
      refine (sep_mono (later_sep.mp.trans (sep_mono .rfl (later_sep.mp.trans
        (sep_mono .rfl later_sep.mp)))) .rfl).trans ?_
      refine wpOneStepModeStop_timeless_step
        (A := iprop(⌜1 ≤ n ∧ n < 2 ^ 32 - 1 ∧ st = BitVec.ofNat 32 n⌝ ∗
                    rwFracAuth γ.frac n q_rem ∗ ghostVar γ.val (.own q_rem) a_inv))
        (R := iprop(▷ (R a_inv q_rem) ∗ ptsTo32 l (.own 1) st ∗ M ∗ F ∗
                    rwFracFrag γ.frac q ∗ ghostVar γ.val (.own q) a ∗ R a q))
        ((entails_of_eq (by ac_rfl :
            _ = iprop((▷ ⌜1 ≤ n ∧ n < 2 ^ 32 - 1 ∧ st = BitVec.ofNat 32 n⌝ ∗
                       ▷ rwFracAuth γ.frac n q_rem ∗ ▷ ghostVar γ.val (.own q_rem) a_inv) ∗
                      (▷ (R a_inv q_rem) ∗ ptsTo32 l (.own 1) st ∗ M ∗ F ∗
                       rwFracFrag γ.frac q ∗ ghostVar γ.val (.own q) a ∗ R a q)))).trans
          (sep_mono ((sep_mono .rfl later_sep.mpr).trans later_sep.mpr) .rfl)) ?_
      refine sep_assoc.mp.trans (mtU_sep_pure_elim_l fun ⟨hn1, hn2, hst⟩ => ?_)
      exact (entails_of_eq (by dsimp only [M, F, r1, K]; ac_rfl)).trans
        (rwLock_read_release_readers_step hsplit halign hl hx0 hn1 hn2 hst)

end RwLockProofs

/-! ## 5. Concrete `ptsTo32` Fractional Instantiation Helper -/

/-- A 32-bit shared memory word `fun v q => ptsTo32 dataAddr (.own q) v` satisfies the fractional
    splitting/combining law required by `rwLock_read_acquire` and `rwLock_read_release`. -/
theorem ptsTo32_frac_split {Extra : Nat → Iris.GFunctor} (dataAddr : BitVec 64) :
    ∀ (v : BitVec 32) (q1 q2 : Iris.Qp),
      ptsTo32 (Extra := Extra) dataAddr (.own (q1 + q2)) v ⊣⊢
        iprop(ptsTo32 dataAddr (.own q1) v ∗ ptsTo32 dataAddr (.own q2) v) := by
  intro v q1 q2
  rw [← Iris.DFrac.op_own, ptsTo32_op]
  exact .rfl

end ProofLib.Arm64.Concurrent.Lib
