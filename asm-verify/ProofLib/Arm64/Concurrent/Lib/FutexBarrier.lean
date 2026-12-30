/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Lib.SpinLock
public import ProofLib.Arm64.Concurrent.Lib.SyscallSteps
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater

/-!
# Verified N-Thread Blocking Futex Barrier (`ProofLib.Arm64.Concurrent.Lib.FutexBarrier`)

- **Layer / Role**: Untrusted AArch64 concurrency library (`Role::Proof`, 0 TCB).
- **Purpose**: Verifies a reusable, count-parameterized AArch64 blocking `N`-thread futex barrier
  (`LDADDAL` arrival counter + `STLR`/`LDAR` + `FUTEX_WAIT_PRIVATE`/`FUTEX_WAKE_PRIVATE` release
  word) over bare `MtWpUnified` (`wpStop` / `wpModeStop`), supporting:
  1. **Finite iterated separating conjunction `bigSepFin`**: over `Fin N` with extraction,
     monotonicity, and separating-conjunction distribution lemmas.
  2. **Count-independent machine code `futexBarrierWaitWords`**: takes `x0 = barrierAddr`
     (`barrierAddr + 0`: 32-bit `arrived`, `barrierAddr + 4`: 32-bit `done`) and `x1 = N`
     (`1 ≤ N < 2^32`), preserves `PreservesCalleeRegs` (`x19`–`x30`, `sp`), and returns via `RET`.
  3. **Collective Iris resource-exchange specification**: arbitrary (possibly non-timeless)
     per-thread pre-resources `P : Fin N → MtIPropFor Extra` and post-resources
     `Q : Fin N → MtIPropFor Extra` linked by a one-shot view-shift
     `bigSepFin N P ⊢ |={E \ ns.mask, E \ ns.mask}=> bigSepFin N Q`, backed by two
     `AuthSetUR (Fin N)` ghost sets (`inSet` / `outSet`) and `OneShotUR Unit` (`shot`).
  4. **Public API**: `BarrierHandle`, `bigSepFin`, `barrierTicket`, `barrierTicket_exclusive`,
     `futexBarrierInv`, `isFutexBarrier`, `futexBarrier_alloc`, `futexBarrier_alloc_wpMode`,
     `futexBarrier_wait`, `futexBarrier_wait_bupd`, and `futexBarrier_wait_frame`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace ProofLib.Arm64.Concurrent.Lib

open _root_.Arm64 _root_.Arm64.Process AsmCore AsmCore.Process
open AtomSep.MtIris
open AtomSep (MachineRegs)
open Iris Iris.BI

/-! ## 0. Local BI Framing, Löb, & Pure-Step Helpers -/

private theorem uPred_eq_of_bientails {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P ⊣⊢ Q) : P = Q := by
  cases P; cases Q
  congr
  funext n x
  exact propext ⟨h.1 n x, h.2 n x⟩

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (α := MtIPropFor Extra) (BIBase.sep (PROP := MtIPropFor Extra)) :=
  ⟨fun _ _ _ => uPred_eq_of_bientails sep_assoc⟩

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (α := MtIPropFor Extra) (BIBase.sep (PROP := MtIPropFor Extra)) :=
  ⟨fun _ _ => uPred_eq_of_bientails sep_comm⟩

private theorem entails_of_eq {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra} (h : P = Q) :
    P ⊢ Q :=
  BIBase.Entails.of_eq h

private theorem sep_swap12 {Extra : Nat → Iris.GFunctor} {A B C : MtIPropFor Extra} :
    iprop(A ∗ B ∗ C) ⊢ iprop(B ∗ A ∗ C) :=
  entails_of_eq (by ac_rfl)

private theorem sep_dup_l {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra} [Persistent P]
    (h : P ⊢ Q) : P ⊢ iprop(Q ∗ P) :=
  (persistent_sep_dup (P := P)).mp.trans (sep_mono h .rfl)

private theorem codeWords_dup_lookup {Extra : Nat → Iris.GFunctor}
    {base addr : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32}
    (i : Nat) (hget : ws[i]? = some w) (haddr : addr = base + BitVec.ofNat 64 (4 * i)) :
    codeWords (Extra := Extra) base ws ⊢ iprop(codeWord addr w ∗ codeWords base ws) :=
  sep_dup_l (codeWords_lookup i hget haddr)

private theorem pure_elim_sep_l {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q : MtIPropFor Extra} (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  wand_elim (pure_elim' fun hφ => wand_intro (sep_elim_right.trans (h hφ)))

private theorem pure_intro_sep_l {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P : MtIPropFor Extra} (h : φ) : P ⊢ iprop(⌜φ⌝ ∗ P) :=
  emp_sep.mpr.trans (sep_mono (pure_intro h) .rfl)

private theorem pure_peek_step {Extra : Nat → Iris.GFunctor} {P A R Q : MtIPropFor Extra} {φ : Prop}
    (h : A ⊢ ⌜φ⌝) (hsplit : P ⊢ iprop(A ∗ R)) (hcont : φ → iprop(A ∗ R) ⊢ Q) : P ⊢ Q := by
  have h1 : A ⊢ iprop(⌜φ⌝ ∗ A) := (and_intro h .rfl).trans persistent_and_sep.mp
  exact hsplit.trans ((sep_mono h1 .rfl).trans (sep_assoc.mp.trans (pure_elim_sep_l hcont)))

private theorem exists_elim_sep_l {Extra : Nat → Iris.GFunctor} {α : Type}
    {Φ : α → MtIPropFor Extra} {P Q : MtIPropFor Extra}
    (h : ∀ x : α, iprop(Φ x ∗ P) ⊢ Q) : iprop((∃ x, Φ x) ∗ P) ⊢ Q :=
  wand_elim (exists_elim fun x => wand_intro (h x))

private theorem exists_elim_step {Extra : Nat → Iris.GFunctor} {α : Type}
    {Φ : α → MtIPropFor Extra} {P R Q : MtIPropFor Extra}
    (hsplit : P ⊢ iprop((∃ x, Φ x) ∗ R))
    (h : ∀ x : α, iprop(Φ x ∗ R) ⊢ Q) : P ⊢ Q :=
  hsplit.trans (exists_elim_sep_l h)

private theorem or_elim_sep_l {Extra : Nat → Iris.GFunctor} {A B P Q : MtIPropFor Extra}
    (h1 : iprop(A ∗ P) ⊢ Q) (h2 : iprop(B ∗ P) ⊢ Q) : iprop((A ∨ B) ∗ P) ⊢ Q :=
  wand_elim (or_elim (wand_intro h1) (wand_intro h2))

private theorem wand_app1 {Extra : Nat → Iris.GFunctor} {A B : MtIPropFor Extra} :
    iprop((A -∗ B) ∗ A) ⊢ B :=
  wand_elim .rfl

private theorem wand_intro_left {Extra : Nat → Iris.GFunctor} {A B C : MtIPropFor Extra}
    (h : iprop(A ∗ B) ⊢ C) : B ⊢ iprop(A -∗ C) :=
  wand_intro (sep_comm.mp.trans h)

private theorem bupd_elim_step {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P ⊢ |==> Q) : iprop(|==> P) ⊢ |==> Q :=
  (bupd_mono h).trans Iris.bupd_trans

private theorem wpStop_loeb_at {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {α : Type} {P : α → MtIPropFor Extra}
    (h : ∀ x, iprop(▷ (∀ y, P y -∗ wpStop prog stop tid E pc) ∗ P x) ⊢
      wpStop prog stop tid E pc) :
    ∀ x, P x ⊢ wpStop prog stop tid E pc := by
  let Q : BitVec 64 → MtIPropFor Extra := fun pc' => iprop(∃ x : α, ⌜pc' = pc⌝ ∗ P x)
  have hQ : ∀ pc', Q pc' ⊢ wpStop prog stop tid E pc' := by
    refine wpStop_loeb (P := Q) ?_
    refine forall_intro fun pc' => wand_intro_left ?_
    dsimp only [Q]
    refine exists_elim_sep_l fun x => ?_
    refine sep_assoc.mp.trans (pure_elim_sep_l fun hpc => ?_)
    subst hpc
    refine sep_comm.mp.trans ((sep_mono (later_mono ?_) .rfl).trans (h x))
    refine forall_intro fun y => wand_intro_left ?_
    refine (sep_mono .rfl (forall_elim pc')).trans ?_
    refine sep_comm.mp.trans ((sep_mono .rfl ?_).trans wand_app1)
    exact (pure_intro_sep_l rfl).trans
      (exists_intro (Ψ := fun y => iprop(⌜pc' = pc'⌝ ∗ P y)) y)
  intro x
  exact ((pure_intro_sep_l rfl).trans
    (exists_intro (Ψ := fun y => iprop(⌜pc = pc⌝ ∗ P y)) x)).trans (hQ pc)

private theorem wpStop_step_pure {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {base pc pc' pcNext : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32}
    {rb rb' : MachineRegs} {R : MtIPropFor Extra}
    (i : Nat) (hget : ws[i]? = some w) (haddr : pc = base + BitVec.ofNat 64 (4 * i))
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc w rb = some (pc', rb'))
    (hpc : pc' = pcNext)
    (hcont : iprop(codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb' ∗ R) ⊢
      wpStop prog stop tid E pcNext) :
    iprop(codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop prog stop tid E pc := by
  refine wpStop_step_run_lc (R := iprop(codeWords base ws ∗ erasedTrace ∗ R))
    (wpOneStep_evalPureWord halign heval) ?_ ?_
  · refine (sep_mono (codeWords_dup_lookup i hget haddr) (sep_mono (sep_dup_l .rfl) .rfl)).trans ?_
    exact entails_of_eq (by ac_rfl)
  · refine wpStop_congr_pc hpc ?_
    exact sep_elim_right.trans ((entails_of_eq (by ac_rfl)).trans hcont)

private theorem wpStop_step_pure_lc {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {base pc pc' pcNext : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32}
    {rb rb' : MachineRegs} {R : MtIPropFor Extra}
    (i : Nat) (hget : ws[i]? = some w) (haddr : pc = base + BitVec.ofNat 64 (4 * i))
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc w rb = some (pc', rb'))
    (hpc : pc' = pcNext)
    (hcont : iprop(codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb' ∗
                   (£ 1 : MtIPropFor Extra) ∗ R) ⊢ wpStop prog stop tid E pcNext) :
    iprop(codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop prog stop tid E pc := by
  refine wpStop_step_run_lc (R := iprop(codeWords base ws ∗ erasedTrace ∗ R))
    (wpOneStep_evalPureWord halign heval) ?_ ?_
  · refine (sep_mono (codeWords_dup_lookup i hget haddr) (sep_mono (sep_dup_l .rfl) .rfl)).trans ?_
    exact entails_of_eq (by ac_rfl)
  · refine wpStop_congr_pc hpc ?_
    exact (entails_of_eq (by ac_rfl)).trans hcont

private theorem wpStop_step_pure_later {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {base pc pc' pcNext : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32}
    {rb rb' : MachineRegs} {L R : MtIPropFor Extra}
    (i : Nat) (hget : ws[i]? = some w) (haddr : pc = base + BitVec.ofNat 64 (4 * i))
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc w rb = some (pc', rb'))
    (hpc : pc' = pcNext)
    (hcont : iprop(codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb' ∗
                   (£ 1 : MtIPropFor Extra) ∗ L ∗ R) ⊢ wpStop prog stop tid E pcNext) :
    iprop(codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ▷ L ∗ R) ⊢
      wpStop prog stop tid E pc := by
  refine wpStop_step_run_later (L := L) (R := iprop(codeWords base ws ∗ erasedTrace ∗ R))
    (wpOneStep_evalPureWord halign heval) ?_ ?_
  · refine (sep_mono (codeWords_dup_lookup i hget haddr) (sep_mono (sep_dup_l .rfl) .rfl)).trans ?_
    exact entails_of_eq (by ac_rfl)
  · refine wpStop_congr_pc hpc ?_
    exact (entails_of_eq (by ac_rfl)).trans hcont

/-! ## 1. Finite Iterated Separating Conjunction (`bigSepFin`) & Subset Ghost Allocation -/

/-- Finite iterated separating conjunction over `Fin n`: `P 0 ∗ P 1 ∗ ... ∗ P (n - 1)`. -/
def bigSepFin {Extra : Nat → Iris.GFunctor} :
    (n : Nat) → (Fin n → MtIPropFor Extra) → MtIPropFor Extra
  | 0, _ => iprop(emp)
  | n + 1, P => iprop(P 0 ∗ bigSepFin n (fun i => P i.succ))

/-- Subset-filtered iterated separating conjunction over `Fin n` for a boolean mask `S`. -/
def bigSepSub {Extra : Nat → Iris.GFunctor} :
    (n : Nat) → (Fin n → Bool) → (Fin n → MtIPropFor Extra) → MtIPropFor Extra
  | 0, _, _ => iprop(emp)
  | n + 1, S, P =>
    iprop((if S 0 then P 0 else emp) ∗
          bigSepSub n (fun i => S i.succ) (fun i => P i.succ))

/-- Cardinality of a boolean subset `S : Fin n → Bool`. -/
def boolCard : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, S => (if S 0 then 1 else 0) + boolCard n (fun i => S i.succ)

@[simp] theorem bigSepFin_zero {Extra : Nat → Iris.GFunctor} (P : Fin 0 → MtIPropFor Extra) :
    bigSepFin 0 P = iprop(emp) := by rfl

@[simp] theorem bigSepFin_succ {Extra : Nat → Iris.GFunctor} {n : Nat}
    (P : Fin (n + 1) → MtIPropFor Extra) :
    bigSepFin (n + 1) P = iprop(P 0 ∗ bigSepFin n (fun i => P i.succ)) := by rfl

theorem bigSepFin_mono {Extra : Nat → Iris.GFunctor} {n : Nat}
    {P Q : Fin n → MtIPropFor Extra} (h : ∀ i, P i ⊢ Q i) :
    bigSepFin n P ⊢ bigSepFin n Q := by
  induction n with
  | zero => exact .rfl
  | succ n ih => exact sep_mono (h 0) (ih fun i => h i.succ)

theorem bigSepFin_congr {Extra : Nat → Iris.GFunctor} {n : Nat}
    {P Q : Fin n → MtIPropFor Extra} (h : ∀ i, P i ⊣⊢ Q i) :
    bigSepFin n P ⊣⊢ bigSepFin n Q :=
  ⟨bigSepFin_mono fun i => (h i).mp, bigSepFin_mono fun i => (h i).mpr⟩

theorem bigSepFin_sep {Extra : Nat → Iris.GFunctor} {n : Nat}
    (P Q : Fin n → MtIPropFor Extra) :
    bigSepFin n (fun i => iprop(P i ∗ Q i)) ⊣⊢ iprop(bigSepFin n P ∗ bigSepFin n Q) := by
  induction n with
  | zero => simp only [bigSepFin_zero]; exact sep_emp.symm
  | succ n ih =>
    simp only [bigSepFin_succ]
    have hih := ih (fun i => P i.succ) (fun i => Q i.succ)
    exact ⟨(sep_mono .rfl hih.mp).trans (entails_of_eq (by ac_rfl)),
           (entails_of_eq (by ac_rfl)).trans (sep_mono .rfl hih.mpr)⟩

private theorem boolCard_false (n : Nat) : boolCard n (fun _ => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [boolCard] using ih

private theorem boolCard_le (n : Nat) (S : Fin n → Bool) : boolCard n S ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have h := ih (fun i => S i.succ)
    simp only [boolCard]
    cases S 0 <;> simp <;> omega

private theorem boolCard_eq_iff_all_true (n : Nat) (S : Fin n → Bool) :
    boolCard n S = n ↔ ∀ i : Fin n, S i = true := by
  induction n with
  | zero => exact ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | succ n ih =>
    constructor
    · intro h i
      have hle := boolCard_le n (fun j => S j.succ)
      simp only [boolCard] at h
      cases h0 : S 0 with
      | false => rw [h0] at h; simp at h; omega
      | true =>
        rw [h0] at h; simp at h
        have htail : ∀ j : Fin n, S j.succ = true := (ih _).mp (by omega)
        cases i using Fin.cases with
        | zero => exact h0
        | succ j => exact htail j
    · intro hall
      simp only [boolCard, hall 0, ↓reduceIte]
      have htail := (ih (fun j => S j.succ)).mpr (fun j => hall j.succ)
      omega

private theorem boolCard_set_true (n : Nat) (S : Fin n → Bool) (i : Fin n) (hfalse : S i = false) :
    boolCard n (fun j => if j = i then true else S j) = boolCard n S + 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [boolCard, ↓reduceIte, hfalse, Bool.false_eq_true]
      have hsub : (fun j : Fin n => if j.succ = 0 then true else S j.succ) =
          (fun j : Fin n => S j.succ) := by
        funext j; simp [Fin.succ_ne_zero]
      rw [hsub]; omega
    | succ i' =>
      have hne : (0 : Fin (n + 1)) ≠ i'.succ := (Fin.succ_ne_zero i').symm
      simp only [boolCard, hne, ↓reduceIte]
      have hsub : (fun j : Fin n => if j.succ = i'.succ then true else S j.succ) =
          (fun j : Fin n => if j = i' then true else S j.succ) := by
        funext j; simp [Fin.succ_inj]
      rw [hsub, ih (fun j => S j.succ) i' hfalse]; omega

theorem bigSepSub_congr {Extra : Nat → Iris.GFunctor} {n : Nat} {S1 S2 : Fin n → Bool}
    (P : Fin n → MtIPropFor Extra) (h : ∀ i, S1 i = S2 i) :
    bigSepSub n S1 P = bigSepSub n S2 P := by
  have heq : S1 = S2 := funext h
  rw [heq]

theorem bigSepSub_false {Extra : Nat → Iris.GFunctor} (n : Nat) (P : Fin n → MtIPropFor Extra) :
    bigSepSub n (fun _ => false) P ⊣⊢ iprop(emp) := by
  induction n with
  | zero => exact .rfl
  | succ n ih =>
    simp only [bigSepSub, Bool.false_eq_true, ↓reduceIte]
    exact emp_sep.trans (ih (fun i => P i.succ))

theorem bigSepSub_true {Extra : Nat → Iris.GFunctor} (n : Nat) (P : Fin n → MtIPropFor Extra) :
    bigSepSub n (fun _ => true) P ⊣⊢ bigSepFin n P := by
  induction n with
  | zero => exact .rfl
  | succ n ih =>
    simp only [bigSepSub, ↓reduceIte, bigSepFin]
    exact sep_congr .rfl (ih (fun i => P i.succ))

theorem bigSepSub_insert {Extra : Nat → Iris.GFunctor} {n : Nat} {S : Fin n → Bool}
    (P : Fin n → MtIPropFor Extra) (i : Fin n) (hfalse : S i = false) :
    iprop(P i ∗ bigSepSub n S P) ⊣⊢ bigSepSub n (fun j => if j = i then true else S j) P := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [bigSepSub, ↓reduceIte, hfalse, Bool.false_eq_true]
      have hsub : (fun j : Fin n => if j.succ = 0 then true else S j.succ) =
          (fun j : Fin n => S j.succ) := by
        funext j; simp [Fin.succ_ne_zero]
      rw [hsub]
      exact ⟨sep_mono .rfl emp_sep.mp, sep_mono .rfl emp_sep.mpr⟩
    | succ i' =>
      have hne : (0 : Fin (n + 1)) ≠ i'.succ := (Fin.succ_ne_zero i').symm
      simp only [bigSepSub, hne, ↓reduceIte]
      have hsub : (fun j : Fin n => if j.succ = i'.succ then true else S j.succ) =
          (fun j : Fin n => if j = i' then true else S j.succ) := by
        funext j; simp [Fin.succ_inj]
      rw [hsub]
      have hih := ih (S := fun j => S j.succ) (fun j => P j.succ) i' hfalse
      exact ⟨(entails_of_eq (by ac_rfl)).trans (sep_mono .rfl hih.mp),
             (sep_mono .rfl hih.mpr).trans (entails_of_eq (by ac_rfl))⟩

theorem bigSepSub_remove {Extra : Nat → Iris.GFunctor} {n : Nat} {S : Fin n → Bool}
    (P : Fin n → MtIPropFor Extra) (i : Fin n) (htrue : S i = true) :
    bigSepSub n S P ⊣⊢ iprop(P i ∗ bigSepSub n (fun j => if j = i then false else S j) P) := by
  let S' : Fin n → Bool := fun j => if j = i then false else S j
  have hback : ∀ j, (if j = i then true else S' j) = S j := by
    intro j; by_cases hji : j = i
    · subst hji; simp [htrue]
    · simp [S', hji]
  have hins := bigSepSub_insert (S := S') P i (by simp [S'])
  rw [bigSepSub_congr P hback] at hins
  exact hins.symm

theorem bigSepFin_extract {Extra : Nat → Iris.GFunctor} {n : Nat}
    (P : Fin n → MtIPropFor Extra) (i : Fin n) :
    bigSepFin n P ⊣⊢ iprop(P i ∗ bigSepSub n (fun j => decide (j ≠ i)) P) := by
  have h2 := bigSepSub_remove (S := fun _ => true) P i rfl
  have h3 : bigSepSub n (fun j : Fin n => if j = i then false else true) P =
      bigSepSub n (fun j => decide (j ≠ i)) P :=
    bigSepSub_congr P fun j => by by_cases hji : j = i <;> simp [hji]
  rw [h3] at h2
  exact (bigSepSub_true n P).symm.trans h2

private theorem setAuth_alloc_fin {Extra : Nat → Iris.GFunctor} (N : Nat)
    [InConstG Extra (AuthSetUR (Fin N))] :
    (iprop(emp) : MtIPropFor Extra) ⊢
      |==> iprop(∃ γ : GName, setAuth (Extra := Extra) γ (fun _ : Fin N => True) ∗
        bigSepFin N (fun i => setElem (Extra := Extra) γ i)) := by
  refine (setAuth_alloc (Extra := Extra) (α := Fin N) (fun _ => False)).trans ?_
  refine bupd_elim_step (exists_elim fun γ => ?_)
  have hloop : ∀ k (hk : k ≤ N),
      setAuth (Extra := Extra) γ (fun _ : Fin N => False) ⊢
        |==> iprop(setAuth (Extra := Extra) γ (fun x : Fin N => x.val < k) ∗
          bigSepSub N (fun x : Fin N => decide (x.val < k)) (fun x => setElem γ x)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine Entails.trans ?_ Iris.bupd_intro
      rw [setAuth_congr γ (S2 := fun x : Fin N => x.val < 0) (fun x => by simp),
          bigSepSub_congr (S2 := fun _ => false) _ (fun x => by simp)]
      exact sep_emp.mpr.trans (sep_mono .rfl (bigSepSub_false N _).mpr)
    | succ k ih =>
      intro hk
      refine (ih (Nat.le_of_lt hk)).trans (bupd_elim_step ?_)
      let idx : Fin N := ⟨k, hk⟩
      refine bupd_step (setAuth_insert (Extra := Extra) γ (k := idx) (Nat.lt_irrefl k)) .rfl ?_
      refine Entails.trans ?_ Iris.bupd_intro
      have hset : setAuth (Extra := Extra) γ (fun x : Fin N => x.val < k ∨ x = idx) =
          setAuth γ (fun x : Fin N => x.val < k + 1) := by
        refine setAuth_congr γ fun x => ⟨?_, ?_⟩
        · rintro (hlt | rfl); exact Nat.lt_succ_of_lt hlt; exact Nat.lt_succ_self k
        · intro hlt
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
          · exact Or.inl h
          · exact Or.inr (Fin.ext h)
      have hins := (bigSepSub_insert (S := fun x : Fin N => decide (x.val < k))
        (fun x => setElem (Extra := Extra) γ x) idx (by simp [idx])).mp
      have hsub : bigSepSub N (fun x : Fin N => if x = idx then true else decide (x.val < k))
            (fun x => setElem (Extra := Extra) γ x) =
          bigSepSub N (fun x : Fin N => decide (x.val < k + 1)) (fun x => setElem γ x) := by
        refine bigSepSub_congr _ fun x => ?_
        by_cases hxi : x = idx
        · subst hxi; simp [idx]
        · have hne : x.val ≠ k := fun hv => hxi (Fin.ext hv)
          simp only [hxi, ↓reduceIte]
          by_cases hlt : x.val < k
          · have : x.val < k + 1 := Nat.lt_succ_of_lt hlt; simp [hlt, this]
          · have : ¬ (x.val < k + 1) := by omega
            simp [hlt, this]
      rw [hset]
      refine (entails_of_eq (by ac_rfl)).trans (sep_mono .rfl (hins.trans ?_))
      rw [hsub]
  refine (hloop N (Nat.le_refl N)).trans (bupd_mono ?_)
  rw [setAuth_congr γ (S2 := fun _ : Fin N => True) (fun x => ⟨fun _ => trivial, fun _ => x.isLt⟩),
      bigSepSub_congr (S2 := fun _ => true) _ (fun x => by simp [x.isLt])]
  exact (sep_mono .rfl (bigSepSub_true N _).mp).trans
    (exists_intro (Ψ := fun γ => iprop(setAuth γ (fun _ : Fin N => True) ∗
      bigSepFin N (fun i => setElem γ i))) γ)

/-! ## 2. Machine Code & Decode / Evaluation Lemmas -/

/-- Count-independent AArch64 blocking `N`-thread futex barrier `wait` (25 instructions, 100 bytes).
    Calling convention: `x0 = barrierAddr` (`+0`: `arrived`, `+4`: `done`), `x1 = N` (`1 ≤ N < 2^32`).
    Preserves `PreservesCalleeRegs` (`x19`–`x30`, `sp`) and returns via `RET` (`x30`). -/
@[expose] def futexBarrierWaitWords : List (BitVec 32) :=
  [ 0x9100100b#32   -- +0:  add     x11, x0, #4
  , 0x52800022#32   -- +4:  movz    w2, #1
  , 0xb8e20003#32   -- +8:  ldaddal w2, w3, [x0]
  , 0x11000463#32   -- +12: add     w3, w3, #1
  , 0x6b01007f#32   -- +16: subs    wzr, w3, w1     (cmp w3, w1)
  , 0x54000141#32   -- +20: b.ne    #40             (-> +60 wait_loop)
  -- Last-thread path (+24..+56):
  , 0x52800022#32   -- +24: movz    w2, #1
  , 0x889ffd62#32   -- +28: stlr    w2, [x11]       (done := 1)
  , 0x91000160#32   -- +32: add     x0, x11, #0
  , 0x52801021#32   -- +36: movz    w1, #129        (FUTEX_WAKE_PRIVATE)
  , 0x529fffe2#32   -- +40: movz    w2, #0xffff
  , 0x72afffe2#32   -- +44: movk    w2, #0x7fff, lsl #16 (w2 = 0x7fffffff)
  , 0xd2800c48#32   -- +48: movz    x8, #98         (SYS_FUTEX)
  , 0xd4000001#32   -- +52: svc     #0
  , 0xd65f03c0#32   -- +56: ret
  -- Wait-loop path (+60..+96):
  , 0x88dffd62#32   -- +60: ldar    w2, [x11]       (wait_loop)
  , 0x35000102#32   -- +64: cbnz    w2, #32         (-> +96 done_ret)
  , 0x91000160#32   -- +68: add     x0, x11, #0
  , 0x52801001#32   -- +72: movz    w1, #128        (FUTEX_WAIT_PRIVATE)
  , 0x52800002#32   -- +76: movz    w2, #0
  , 0xd2800003#32   -- +80: movz    x3, #0
  , 0xd2800c48#32   -- +84: movz    x8, #98         (SYS_FUTEX)
  , 0xd4000001#32   -- +88: svc     #0
  , 0x17fffff8#32   -- +92: b       #-32            (-> +60 wait_loop)
  , 0xd65f03c0#32 ] -- +96: ret                     (done_ret)

private theorem trunc_zext_32 (v : BitVec 32) : (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  have hv := v.isLt; omega

private theorem ofNat32_add_one (n : Nat) :
    BitVec.ofNat 32 n + 1#32 = BitVec.ofNat 32 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem writeReg_w32_x3 (rb : MachineRegs) (v : BitVec 32) :
    rb.writeReg .W32 (.gpr 3#5) (v.zeroExtend 64) = { rb with x3 := v.zeroExtend 64 } := by
  change { rb with x3 := ((v.zeroExtend 64).truncate 32).zeroExtend 64 } = _
  rw [trunc_zext_32]

private theorem writeReg_w32_x2 (rb : MachineRegs) (v : BitVec 32) :
    rb.writeReg .W32 (.gpr 2#5) (v.zeroExtend 64) = { rb with x2 := v.zeroExtend 64 } := by
  change { rb with x2 := ((v.zeroExtend 64).truncate 32).zeroExtend 64 } = _
  rw [trunc_zext_32]

private theorem eval_add_x11_x0_4 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x9100100b#32 rb = some (pc + 4#64, { rb with x11 := rb.x0 + 4#64 }) := rfl

private theorem eval_movz_w2_1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52800022#32 rb = some (pc + 4#64, { rb with x2 := 1#64 }) := rfl

private theorem eval_add_w3_w3_1 (pc : BitVec 64) (rb : MachineRegs) (v : BitVec 32)
    (hx3 : rb.x3 = v.zeroExtend 64) :
    evalPureWord? pc 0x11000463#32 rb =
      some (pc + 4#64, { rb with x3 := (v + 1#32).zeroExtend 64 }) := by
  change some (pc + 4#64, rb.writeReg .W32 (.gpr 3#5)
    ((((rb.x3.truncate 32).zeroExtend 64).truncate 32 +
      ((1#12 : BitVec 12).zeroExtend 64).truncate 32).zeroExtend 64)) = _
  rw [hx3, trunc_zext_32, trunc_zext_32, writeReg_w32_x3]; rfl

private theorem eval_cmp_w3_w1 (pc : BitVec 64) (rb : MachineRegs) (a b : BitVec 32)
    (hx3 : rb.x3 = a.zeroExtend 64) (hx1 : rb.x1.truncate 32 = b) :
    ∃ ps : AsmCore.PState,
      ps.z = (a - b == 0#32) ∧
      evalPureWord? pc 0x6b01007f#32 rb = some (pc + 4#64, { rb with pstate := ps }) := by
  have hsh : Arm64.shiftVal .W32 (b.zeroExtend 64) .LSL 0 = b.zeroExtend 64 := by
    change ((b.zeroExtend 64).truncate 32 <<< (0 : Nat)).zeroExtend 64 = b.zeroExtend 64
    rw [trunc_zext_32, BitVec.shiftLeft_zero]
  refine ⟨(AddWithCarry32 a (~~~b) true).2, ?_, ?_⟩
  · have hsub : (AddWithCarry32 a (~~~b) true).1 = a - b := by
      simp only [AddWithCarry32, ↓reduceIte]; bv_omega
    change ((AddWithCarry32 a (~~~b) true).1 == 0#32) = _
    rw [hsub]
  · change some (pc + 4#64, { rb with pstate :=
      (AddWithCarry32 (((rb.x3.truncate 32).zeroExtend 64).truncate 32)
        (~~~((Arm64.shiftVal .W32 ((rb.x1.truncate 32).zeroExtend 64) .LSL 0).truncate 32))
        true).2 }) = _
    rw [hx3, hx1, trunc_zext_32, trunc_zext_32, hsh, trunc_zext_32]

private theorem eval_bne_40_taken (pc : BitVec 64) (rb : MachineRegs) (hz : rb.pstate.z = false) :
    evalPureWord? pc 0x54000141#32 rb = some (pc + 40#64, rb) := by
  change some (if !rb.pstate.z then pc + 40#64 else pc + 4#64, rb) = _; simp [hz]

private theorem eval_bne_40_not_taken (pc : BitVec 64) (rb : MachineRegs) (hz : rb.pstate.z = true) :
    evalPureWord? pc 0x54000141#32 rb = some (pc + 4#64, rb) := by
  change some (if !rb.pstate.z then pc + 40#64 else pc + 4#64, rb) = _; simp [hz]

private theorem eval_add_x0_x11_0 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x91000160#32 rb = some (pc + 4#64, { rb with x0 := rb.x11 }) := by
  change some (pc + 4#64, { rb with x0 := rb.x11 + 0#64 }) = _; rw [BitVec.add_zero]

private theorem eval_movz_w1_129 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52801021#32 rb = some (pc + 4#64, { rb with x1 := 129#64 }) := rfl

private theorem eval_movz_w1_128 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52801001#32 rb = some (pc + 4#64, { rb with x1 := 128#64 }) := rfl

private theorem eval_movz_w2_ffff (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x529fffe2#32 rb = some (pc + 4#64, { rb with x2 := 0x0000ffff#64 }) := rfl

private theorem eval_movk_w2_7fff_lsl16 (pc : BitVec 64) (rb : MachineRegs)
    (hx2 : rb.x2 = 0x0000ffff#64) :
    evalPureWord? pc 0x72afffe2#32 rb = some (pc + 4#64, { rb with x2 := 0x7fffffff#64 }) := by
  let v : BitVec 64 :=
    BitVec.zeroExtend 64
      ((((rb.x2.truncate 32).zeroExtend 64 &&& ~~~(65535#64 <<< 16)) |||
        (0x7fff#64 <<< 16)).truncate 32)
  change some (pc + 4#64, { rb with x2 := v }) = _
  simp only [v, hx2]; rfl

private theorem eval_movz_w2_0 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52800002#32 rb = some (pc + 4#64, { rb with x2 := 0#64 }) := rfl

private theorem eval_movz_x3_0 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd2800003#32 rb = some (pc + 4#64, { rb with x3 := 0#64 }) := rfl

private theorem eval_movz_x8_98 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd2800c48#32 rb = some (pc + 4#64, { rb with x8 := 98#64 }) := rfl

private theorem eval_cbnz_w2_32_zero (pc : BitVec 64) (rb : MachineRegs) (hx2 : rb.x2 = 0#64) :
    evalPureWord? pc 0x35000102#32 rb = some (pc + 4#64, rb) := by
  change some (if rb.x2.truncate 32 != 0#32 then pc + 32#64 else pc + 4#64, rb) = _
  rw [hx2]; rfl

private theorem eval_cbnz_w2_32_one (pc : BitVec 64) (rb : MachineRegs) (hx2 : rb.x2 = 1#64) :
    evalPureWord? pc 0x35000102#32 rb = some (pc + 32#64, rb) := by
  change some (if rb.x2.truncate 32 != 0#32 then pc + 32#64 else pc + 4#64, rb) = _
  rw [hx2]; rfl

private theorem eval_b_neg32 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x17fffff8#32 rb = some (pc + (-32#64), rb) := rfl

private theorem eval_ret (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd65f03c0#32 rb = some (rb.x30, rb) := rfl

private theorem barrierAddr4_ok {addr : BitVec 64}
    (hal : addr.toNat % 4 = 0) (hva : addr.toNat + 8 ≤ USER_VA_LIMIT) :
    (addr + 4#64).toNat % 4 = 0 ∧ (addr + 4#64).toNat + 4 ≤ USER_VA_LIMIT := by
  have hlim : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hto : (addr + 4#64).toNat = addr.toNat + 4 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  omega

private theorem wpStop_ret_done {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {waitPc retPc : BitVec 64} {rb rbEnd : MachineRegs} {Q Junk : MtIPropFor Extra}
    (idx : Nat) (hget : futexBarrierWaitWords[idx]? = some 0xd65f03c0#32)
    (haddr : retPc = waitPc + BitVec.ofNat 64 (4 * idx))
    (halign : retPc.toNat % 4 = 0) (hpres : PreservesCalleeRegs rb rbEnd) :
    iprop(codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗ regsOwnAt tid rbEnd ∗
          exclMonAt tid none ∗ Q ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗ Q -∗
            wpStop prog stop tid E rb.x30) ∗ Junk) ⊢
      wpStop prog stop tid E retPc := by
  refine wpStop_step_pure idx hget haddr halign (eval_ret retPc rbEnd) hpres.x30_eq ?_
  refine (entails_of_eq (Q := iprop(
      ((∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
        regsOwnAt tid rb' -∗ exclMonAt tid none -∗ Q -∗ wpStop prog stop tid E rb.x30) ∗
       regsOwnAt tid rbEnd ∗ exclMonAt tid none ∗ Q) ∗
      (codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗ Junk))) (by ac_rfl)).trans ?_
  refine sep_elim_left.trans ?_
  refine (sep_mono (forall_elim rbEnd) (pure_intro_sep_l hpres)).trans ?_
  refine (entails_of_eq (Q := iprop(
      ((⌜PreservesCalleeRegs rb rbEnd⌝ -∗ regsOwnAt tid rbEnd -∗ exclMonAt tid none -∗ Q -∗
        wpStop prog stop tid E rb.x30) ∗ ⌜PreservesCalleeRegs rb rbEnd⌝) ∗
      (regsOwnAt tid rbEnd ∗ exclMonAt tid none ∗ Q))) (by ac_rfl)).trans ?_
  refine (sep_mono wand_app1 .rfl).trans ?_
  refine (sep_assoc.mpr.trans (sep_mono wand_app1 .rfl)).trans ?_
  exact (sep_assoc.mpr.trans (sep_mono wand_app1 .rfl)).trans wand_app1

/-! ## 3. FutexBarrier Ghost State, Invariant, Allocation, & Verification -/

/-- Ghost handles for an `N`-thread blocking futex barrier:
    - `inSet`: authoritative set of threads not yet arrived (`AuthSetUR (Fin N)`).
    - `outSet`: authoritative set of threads not yet having claimed `Q i` (`AuthSetUR (Fin N)`).
    - `shot`: one-shot token transitioning from `.pending` to `.shot ()` on the `N`-th arrival. -/
structure BarrierHandle where
  inSet  : GName
  outSet : GName
  shot   : GName
  deriving DecidableEq

/-- Exclusive per-thread barrier ticket authorizing thread `i : Fin N` to arrive once and claim
    its post-resource `Q i` once after all `N` threads have arrived. -/
def barrierTicket {Extra : Nat → Iris.GFunctor} {N : Nat}
    [InConstG Extra (AuthSetUR (Fin N))]
    (γ : BarrierHandle) (i : Fin N) : MtIPropFor Extra :=
  iprop(setElem (Extra := Extra) γ.inSet i ∗ setElem (Extra := Extra) γ.outSet i)

/-- Invariant of an `N`-thread blocking futex barrier at `barrierAddr`:
    - **Gathering** (`arrived < N`, `done = 0`): holds `pending γ.shot`, `done = 0`, full
      `setAuth γ.outSet`, `arrived = boolCard N S_in`, `setAuth γ.inSet` of unarrived threads,
      and arrived pre-resources `bigSepSub N S_in P`.
    - **Released** (`arrived = N`, `done ∈ {0, 1}`): holds `shot γ.shot ()`, `arrived = N`,
      empty `setAuth γ.inSet`, `done ∈ {0, 1}`, and remaining unclaimed post-resources
      `bigSepSub N S_out Q` tracked by `setAuth γ.outSet`. -/
def futexBarrierInv {Extra : Nat → Iris.GFunctor}
    (barrierAddr : BitVec 64) (N : Nat)
    [InConstG Extra (AuthSetUR (Fin N))] [InConstG Extra (OneShotUR Unit)]
    (γ : BarrierHandle) (P Q : Fin N → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(
    (pending (Extra := Extra) (α := Unit) γ.shot ∗
     ptsTo32 (barrierAddr + 4#64) (.own 1) 0#32 ∗
     setAuth γ.outSet (fun _ : Fin N => True) ∗
     (∃ S_in : Fin N → Bool,
       ⌜boolCard N S_in < N⌝ ∗
       ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 (boolCard N S_in)) ∗
       setAuth γ.inSet (fun j => S_in j = false) ∗
       bigSepSub N S_in P))
    ∨
    (shot (Extra := Extra) γ.shot () ∗
     ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 N) ∗
     setAuth γ.inSet (fun _ : Fin N => False) ∗
     (∃ d : BitVec 32, ⌜d = 0#32 ∨ d = 1#32⌝ ∗
       ptsTo32 (barrierAddr + 4#64) (.own 1) d) ∗
     (∃ S_out : Fin N → Bool,
       setAuth γ.outSet (fun j => S_out j = true) ∗
       bigSepSub N S_out Q)))

/-- Persistent `N`-thread blocking futex barrier predicate (bundling `mtCpuLse` for `LDADDAL`). -/
def isFutexBarrier {Extra : Nat → Iris.GFunctor}
    (ns : AtomSep.MtIris.Namespace) (barrierAddr : BitVec 64) (N : Nat)
    [InConstG Extra (AuthSetUR (Fin N))] [InConstG Extra (OneShotUR Unit)]
    (γ : BarrierHandle) (P Q : Fin N → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(⌜barrierAddr.toNat % 4 = 0 ∧ barrierAddr.toNat + 8 ≤ USER_VA_LIMIT ∧
         1 ≤ N ∧ N < 2 ^ 32⌝ ∗
        mtCpuLse ∗
        inv ns.mask (futexBarrierInv barrierAddr N γ P Q))

section FutexBarrierProofs

variable {Extra : Nat → Iris.GFunctor} {N : Nat}
variable [InConstG Extra (AuthSetUR (Fin N))] [InConstG Extra (OneShotUR Unit)]

omit [InConstG Extra (OneShotUR Unit)] in
instance instTimelessBarrierTicket (γ : BarrierHandle) (i : Fin N) :
    Timeless (barrierTicket (Extra := Extra) γ i) := by
  unfold barrierTicket; infer_instance

instance instPersistentIsFutexBarrier (ns : AtomSep.MtIris.Namespace) (barrierAddr : BitVec 64)
    (γ : BarrierHandle) (P Q : Fin N → MtIPropFor Extra) :
    Persistent (isFutexBarrier (Extra := Extra) ns barrierAddr N γ P Q) := by
  unfold isFutexBarrier; infer_instance

omit [InConstG Extra (OneShotUR Unit)] in
/-- Each thread's barrier ticket `barrierTicket γ i` is exclusive. -/
theorem barrierTicket_exclusive (γ : BarrierHandle) (i : Fin N) :
    iprop(barrierTicket (Extra := Extra) γ i ∗ barrierTicket γ i) ⊢ ⌜False⌝ := by
  unfold barrierTicket
  refine (entails_of_eq (Q := iprop((setElem γ.inSet i ∗ setElem γ.inSet i) ∗
      (setElem γ.outSet i ∗ setElem γ.outSet i))) (by ac_rfl)).trans ?_
  exact sep_elim_left.trans (setElem_exclusive γ.inSet i)

private theorem isFutexBarrier_elim {ns : AtomSep.MtIris.Namespace} {barrierAddr : BitVec 64}
    {γ : BarrierHandle} {P Q : Fin N → MtIPropFor Extra} {R Res : MtIPropFor Extra}
    (h : barrierAddr.toNat % 4 = 0 → barrierAddr.toNat + 8 ≤ USER_VA_LIMIT →
      1 ≤ N → N < 2 ^ 32 →
      iprop(mtCpuLse ∗ inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗ R) ⊢ Res) :
    iprop(isFutexBarrier ns barrierAddr N γ P Q ∗ R) ⊢ Res := by
  unfold isFutexBarrier
  exact (entails_of_eq (by ac_rfl : _ =
    iprop(⌜barrierAddr.toNat % 4 = 0 ∧ barrierAddr.toNat + 8 ≤ USER_VA_LIMIT ∧
           1 ≤ N ∧ N < 2 ^ 32⌝ ∗
      (mtCpuLse ∗ inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗ R)))).trans
    (pure_elim_sep_l fun ⟨hal, hva, h1, hlt⟩ => h hal hva h1 hlt)

private theorem barrierInv_gathering {barrierAddr : BitVec 64} {γ : BarrierHandle}
    {P Q : Fin N → MtIPropFor Extra} (S_in : Fin N → Bool) (hlt : boolCard N S_in < N) :
    iprop(pending (Extra := Extra) (α := Unit) γ.shot ∗
          ptsTo32 (barrierAddr + 4#64) (.own 1) 0#32 ∗
          setAuth γ.outSet (fun _ : Fin N => True) ∗
          ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 (boolCard N S_in)) ∗
          setAuth γ.inSet (fun j => S_in j = false) ∗
          bigSepSub N S_in P) ⊢
      futexBarrierInv barrierAddr N γ P Q := by
  unfold futexBarrierInv
  refine (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl ?_))).trans or_intro_l
  exact (pure_intro_sep_l hlt).trans
    (exists_intro (Ψ := fun S' : Fin N → Bool =>
      iprop(⌜boolCard N S' < N⌝ ∗
            ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 (boolCard N S')) ∗
            setAuth γ.inSet (fun j => S' j = false) ∗
            bigSepSub N S' P)) S_in)

private theorem barrierInv_released_ex {barrierAddr : BitVec 64} {γ : BarrierHandle}
    {P Q : Fin N → MtIPropFor Extra} (d : BitVec 32) (hd : d = 0#32 ∨ d = 1#32) :
    iprop(shot (Extra := Extra) γ.shot () ∗
          ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 N) ∗
          setAuth γ.inSet (fun _ : Fin N => False) ∗
          ptsTo32 (barrierAddr + 4#64) (.own 1) d ∗
          (∃ S_out : Fin N → Bool,
            setAuth γ.outSet (fun j => S_out j = true) ∗ bigSepSub N S_out Q)) ⊢
      futexBarrierInv barrierAddr N γ P Q := by
  unfold futexBarrierInv
  refine (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono ?_ .rfl)))).trans or_intro_r
  exact (pure_intro_sep_l hd).trans
    (exists_intro (Ψ := fun d' : BitVec 32 =>
      iprop(⌜d' = 0#32 ∨ d' = 1#32⌝ ∗ ptsTo32 (barrierAddr + 4#64) (.own 1) d')) d)

private theorem barrierInv_released {barrierAddr : BitVec 64} {γ : BarrierHandle}
    {P Q : Fin N → MtIPropFor Extra} (d : BitVec 32) (hd : d = 0#32 ∨ d = 1#32)
    (S_out : Fin N → Bool) :
    iprop(shot (Extra := Extra) γ.shot () ∗
          ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 N) ∗
          setAuth γ.inSet (fun _ : Fin N => False) ∗
          ptsTo32 (barrierAddr + 4#64) (.own 1) d ∗
          setAuth γ.outSet (fun j => S_out j = true) ∗
          bigSepSub N S_out Q) ⊢
      futexBarrierInv barrierAddr N γ P Q :=
  (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl
    (exists_intro (Ψ := fun S' : Fin N → Bool =>
      iprop(setAuth γ.outSet (fun j => S' j = true) ∗ bigSepSub N S' Q)) S_out))))).trans
    (barrierInv_released_ex d hd)

private theorem futexBarrierInv_open_done (barrierAddr : BitVec 64)
    (γ : BarrierHandle) (P Q : Fin N → MtIPropFor Extra) :
    futexBarrierInv (Extra := Extra) barrierAddr N γ P Q ⊢
      iprop(∃ v : BitVec 32,
        ptsTo32 (barrierAddr + 4#64) (.own 1) v ∗
        (ptsTo32 (barrierAddr + 4#64) (.own 1) v -∗ futexBarrierInv barrierAddr N γ P Q)) := by
  unfold futexBarrierInv
  refine or_elim ?_ ?_
  · refine (entails_of_eq (Q := iprop(ptsTo32 (barrierAddr + 4#64) (.own 1) 0#32 ∗
        (pending (α := Unit) γ.shot ∗ setAuth γ.outSet (fun _ : Fin N => True) ∗
         (∃ S_in : Fin N → Bool,
           ⌜boolCard N S_in < N⌝ ∗
           ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 (boolCard N S_in)) ∗
           setAuth γ.inSet (fun j => S_in j = false) ∗
           bigSepSub N S_in P)))) (by ac_rfl)).trans ?_
    refine (sep_mono .rfl (wand_intro ?_)).trans
      (exists_intro (Ψ := fun v : BitVec 32 =>
        iprop(ptsTo32 (barrierAddr + 4#64) (.own 1) v ∗
          (ptsTo32 (barrierAddr + 4#64) (.own 1) v -∗ _))) 0#32)
    exact (entails_of_eq (by ac_rfl)).trans or_intro_l
  · refine exists_elim_step
      (R := iprop(shot γ.shot () ∗ ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 N) ∗
        setAuth γ.inSet (fun _ : Fin N => False) ∗
        (∃ S_out : Fin N → Bool, setAuth γ.outSet (fun j => S_out j = true) ∗ bigSepSub N S_out Q)))
      (entails_of_eq (by ac_rfl)) fun d => ?_
    refine sep_assoc.mp.trans (pure_elim_sep_l fun hd => ?_)
    refine (sep_mono .rfl (wand_intro ?_)).trans
      (exists_intro (Ψ := fun v : BitVec 32 =>
        iprop(ptsTo32 (barrierAddr + 4#64) (.own 1) v ∗
          (ptsTo32 (barrierAddr + 4#64) (.own 1) v -∗ _))) d)
    exact (entails_of_eq (by ac_rfl)).trans (barrierInv_released_ex d hd)

/-- Ghost allocation of an `N`-thread blocking futex barrier from `mtCpuLse` and two zeroed
    consecutive 32-bit words (`barrierAddr + 0` = `arrived`, `barrierAddr + 4` = `done`). Usable
    in any `WpMode`. -/
theorem futexBarrier_alloc (ns : AtomSep.MtIris.Namespace) (E : CoPset) {barrierAddr : BitVec 64}
    (P Q : Fin N → MtIPropFor Extra)
    (halign : barrierAddr.toNat % 4 = 0)
    (hva : barrierAddr.toNat + 8 ≤ USER_VA_LIMIT)
    (hN1 : 1 ≤ N) (hNlt : N < 2 ^ 32) :
    iprop(mtCpuLse (Extra := Extra) ∗ ptsTo32 barrierAddr (.own 1) 0#32 ∗
          ptsTo32 (barrierAddr + 4#64) (.own 1) 0#32) ⊢
      |={E, E}=> iprop(∃ γ : BarrierHandle,
        isFutexBarrier ns barrierAddr N γ P Q ∗
        bigSepFin N (fun i => barrierTicket γ i)) := by
  refine fupd_bupd_step (setAuth_alloc_fin (Extra := Extra) N) emp_sep.mpr ?_
  refine exists_elim_sep_l fun γIn => ?_
  refine fupd_bupd_step (setAuth_alloc_fin (Extra := Extra) N) emp_sep.mpr ?_
  refine exists_elim_sep_l fun γOut => ?_
  refine fupd_step (pending_alloc_fupd (Extra := Extra) (α := Unit) E) emp_sep.mpr ?_
  refine exists_elim_sep_l fun γShot => ?_
  let γ : BarrierHandle := ⟨γIn, γOut, γShot⟩
  have hinv :
      iprop(pending (Extra := Extra) (α := Unit) γShot ∗
            ptsTo32 barrierAddr (.own 1) 0#32 ∗
            ptsTo32 (barrierAddr + 4#64) (.own 1) 0#32 ∗
            setAuth γIn (fun _ : Fin N => True) ∗
            setAuth γOut (fun _ : Fin N => True)) ⊢
        futexBarrierInv barrierAddr N γ P Q := by
    have hcard0 : boolCard N (fun _ => false) = 0 := boolCard_false N
    have h0eq : ptsTo32 (Extra := Extra) barrierAddr (.own 1) 0#32 =
        ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 (boolCard N (fun _ => false))) := by
      rw [hcard0]
    have hcongrIn : setAuth (Extra := Extra) γIn (fun _ : Fin N => True) =
        setAuth γIn (fun j : Fin N => (fun _ => false) j = false) :=
      setAuth_congr γIn fun _ => by simp
    rw [h0eq, hcongrIn]
    refine (sep_emp.mpr.trans (sep_mono .rfl (bigSepSub_false N P).mpr)).trans ?_
    exact (entails_of_eq (by ac_rfl)).trans (barrierInv_gathering (fun _ => false) (by omega))
  refine fupd_step (later_intro.trans (inv_alloc_ns (Extra := Extra) ns E
      (futexBarrierInv barrierAddr N γ P Q)))
    (R := iprop(mtCpuLse ∗ bigSepFin N (fun i => setElem γIn i) ∗
                bigSepFin N (fun i => setElem γOut i)))
    ((entails_of_eq (by ac_rfl)).trans (sep_mono hinv .rfl)) ?_
  refine Entails.trans ?_ Iris.fupd_intro
  have hok : barrierAddr.toNat % 4 = 0 ∧ barrierAddr.toNat + 8 ≤ USER_VA_LIMIT ∧
      1 ≤ N ∧ N < 2 ^ 32 := ⟨halign, hva, hN1, hNlt⟩
  refine (pure_intro_sep_l hok).trans ?_
  refine (entails_of_eq (Q := iprop(
      (⌜barrierAddr.toNat % 4 = 0 ∧ barrierAddr.toNat + 8 ≤ USER_VA_LIMIT ∧ 1 ≤ N ∧ N < 2 ^ 32⌝ ∗
       mtCpuLse ∗ inv ns.mask (futexBarrierInv barrierAddr N γ P Q)) ∗
      (bigSepFin N (fun i => setElem γIn i) ∗ bigSepFin N (fun i => setElem γOut i))))
    (by ac_rfl)).trans ?_
  refine (sep_mono .rfl (bigSepFin_sep _ _).mpr).trans ?_
  exact exists_intro (Ψ := fun γ' : BarrierHandle =>
    iprop(isFutexBarrier ns barrierAddr N γ' P Q ∗
          bigSepFin N (fun i => barrierTicket γ' i))) γ

/-- Mode-polymorphic (`WpMode.tot` and `WpMode.div`) wrapper around `futexBarrier_alloc`. -/
theorem futexBarrier_alloc_wpMode {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {ns : AtomSep.MtIris.Namespace} {E : CoPset} {pc barrierAddr : BitVec 64}
    {P Q : Fin N → MtIPropFor Extra} {R : MtIPropFor Extra}
    (halign : barrierAddr.toNat % 4 = 0)
    (hva : barrierAddr.toNat + 8 ≤ USER_VA_LIMIT)
    (hN1 : 1 ≤ N) (hNlt : N < 2 ^ 32)
    (hcont : ∀ γ : BarrierHandle,
      iprop(isFutexBarrier ns barrierAddr N γ P Q ∗
            bigSepFin N (fun i => barrierTicket γ i) ∗ R) ⊢
        wpModeStop m prog stop tid E pc) :
    iprop(mtCpuLse (Extra := Extra) ∗ ptsTo32 barrierAddr (.own 1) 0#32 ∗
          ptsTo32 (barrierAddr + 4#64) (.own 1) 0#32 ∗ R) ⊢
      wpModeStop m prog stop tid E pc := by
  refine wpModeStop_fupd_step (futexBarrier_alloc ns E P Q halign hva hN1 hNlt)
    (entails_of_eq (by ac_rfl)) ?_
  exact exists_elim_sep_l fun γ => (entails_of_eq (by ac_rfl)).trans (hcont γ)

/-- Main specification of `futexBarrierWaitWords` (`.div`, arbitrary possibly non-timeless `P`, `Q`):
    each thread `i : Fin N` arriving with `barrierTicket γ i ∗ P i` atomically increments `arrived`
    via `LDADDAL`, participates in the one-shot collective exchange `hShift`, wakes or waits via
    `FUTEX_WAKE_PRIVATE` / `FUTEX_WAIT_PRIVATE`, preserves `PreservesCalleeRegs`, and receives `Q i`. -/
theorem futexBarrier_wait {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {ns : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : BarrierHandle} {barrierAddr waitPc : BitVec 64}
    {P Q : Fin N → MtIPropFor Extra} {i : Fin N}
    {rb : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread)
    (halign : waitPc.toNat % 4 = 0)
    (hsub : ns.mask ⊆ E)
    (hx0 : rb.x0 = barrierAddr)
    (hx1 : rb.x1 = BitVec.ofNat 64 N)
    (hShift : bigSepFin N P ⊢ |={E \ ns.mask, E \ ns.mask}=> bigSepFin N Q) :
    iprop(codeWords waitPc futexBarrierWaitWords ∗
          isFutexBarrier ns barrierAddr N γ P Q ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          barrierTicket γ i ∗ P i ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗ Q i -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E waitPc := by
  let K : MtIPropFor Extra :=
    iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗ Q i -∗
      wpStop prog stop tid E rb.x30)
  change iprop(codeWords waitPc futexBarrierWaitWords ∗
               isFutexBarrier ns barrierAddr N γ P Q ∗
               erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
               barrierTicket γ i ∗ P i ∗ K) ⊢ _
  unfold barrierTicket
  refine sep_swap12.trans (isFutexBarrier_elim fun hbal hbva hN1 hNlt => ?_)
  obtain ⟨hbal4, hbva4⟩ := barrierAddr4_ok hbal hbva
  -- Shared wait-loop helper at `waitPc + 60#64` for non-last threads holding `setElem γ.outSet i`.
  let loopP : MachineRegs → MtIPropFor Extra := fun rb' =>
    iprop(⌜rb'.x11 = barrierAddr + 4#64 ∧ PreservesCalleeRegs rb rb'⌝ ∗
          codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb' ∗
          inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
          (£ 1 : MtIPropFor Extra) ∗ exclMonAt tid none ∗ setElem γ.outSet i ∗ K)
  let IH : MtIPropFor Extra :=
    iprop(∀ y : MachineRegs, loopP y -∗ wpStop prog stop tid E (waitPc + 60#64))
  have hwait_loop : ∀ rb', loopP rb' ⊢ wpStop prog stop tid E (waitPc + 60#64) := by
    refine wpStop_loeb_at (P := loopP) fun rb' => ?_
    change iprop(▷ IH ∗
      (⌜rb'.x11 = barrierAddr + 4#64 ∧ PreservesCalleeRegs rb rb'⌝ ∗
       codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb' ∗
       inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
       (£ 1 : MtIPropFor Extra) ∗ exclMonAt tid none ∗ setElem γ.outSet i ∗ K)) ⊢ _
    refine sep_swap12.trans (pure_elim_sep_l fun ⟨hx11, hpres⟩ => ?_)
    -- Shared continuation when `ldar w2, [x11]` observed `done = 0`:
    -- +64 cbnz (not taken), +68..+84 futex_wait args, +88 svc #0, +92 b -> +60.
    let rbZero : MachineRegs := { rb' with x2 := 0#64 }
    have hwait_zero :
        iprop(codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗ regsOwnAt tid rbZero ∗
              ▷ IH ∗ inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
              (£ 1 : MtIPropFor Extra) ∗ exclMonAt tid none ∗ setElem γ.outSet i ∗ K) ⊢
          wpStop prog stop tid E (waitPc + 64#64) := by
      refine wpStop_step_pure (pcNext := waitPc + 68#64) 16 rfl (by bv_omega) (mod4_add halign (by decide))
        (eval_cbnz_w2_32_zero (waitPc + 64#64) rbZero rfl) (by bv_omega) ?_
      refine wpStop_step_pure (pcNext := waitPc + 72#64) 17 rfl (by bv_omega) (mod4_add halign (by decide))
        (eval_add_x0_x11_0 (waitPc + 68#64) rbZero) (by bv_omega) ?_
      refine wpStop_step_pure (pcNext := waitPc + 76#64) 18 rfl (by bv_omega) (mod4_add halign (by decide))
        (eval_movz_w1_128 (waitPc + 72#64) _) (by bv_omega) ?_
      refine wpStop_step_pure (pcNext := waitPc + 80#64) 19 rfl (by bv_omega) (mod4_add halign (by decide))
        (eval_movz_w2_0 (waitPc + 76#64) _) (by bv_omega) ?_
      refine wpStop_step_pure (pcNext := waitPc + 84#64) 20 rfl (by bv_omega) (mod4_add halign (by decide))
        (eval_movz_x3_0 (waitPc + 80#64) _) (by bv_omega) ?_
      refine wpStop_step_pure (pcNext := waitPc + 88#64) 21 rfl (by bv_omega) (mod4_add halign (by decide))
        (eval_movz_x8_98 (waitPc + 84#64) _) (by bv_omega) ?_
      -- +88: svc #0 (FUTEX_WAIT_PRIVATE(barrierAddr + 4, 0, 0))
      let rbWait : MachineRegs :=
        { rb' with x2 := 0#64, x0 := rb'.x11, x1 := 128#64, x3 := 0#64, x8 := 98#64 }
      refine wpStop_futex_wait_inv_lc
        (N := ns.mask) (uaddr := barrierAddr + 4#64) (dq := .own 1) (rb := rbWait)
        (I := futexBarrierInv barrierAddr N γ P Q)
        (R := iprop(codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗ ▷ IH ∗
                    inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
                    exclMonAt tid none ∗ setElem γ.outSet i ∗ K))
        hthreads (mod4_add halign (by decide))
        (by decide : (98#64 : BitVec 64) = SYS_FUTEX)
        (by decide : ((128#64 : BitVec 64).truncate 32 &&& 0xffffff7f#32) = FUTEX_WAIT)
        rfl hx11 hbal4 hbva4 hsub ?_ (futexBarrierInv_open_done barrierAddr γ P Q)
        fun ret _ => ?_
      · refine (entails_of_eq (Q := iprop(codeWords waitPc futexBarrierWaitWords ∗
            inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗ erasedTrace ∗
            (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid _ ∗ ▷ IH ∗
            exclMonAt tid none ∗ setElem γ.outSet i ∗ K)) (by ac_rfl)).trans ?_
        refine (sep_mono (codeWords_dup_lookup (addr := waitPc + 88#64) 22 rfl (by bv_omega))
          (sep_mono (sep_dup_l .rfl) (sep_mono (sep_dup_l .rfl) .rfl))).trans ?_
        exact entails_of_eq (by ac_rfl)
      · refine wpStop_congr_pc (by bv_omega : (waitPc + 88#64) + 4#64 = waitPc + 92#64) ?_
        -- +92: b #-32 (-> +60), stripping `▷ IH` and minting fresh `£ 1`
        refine (entails_of_eq (Q := iprop(codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗
            regsOwnAt tid _ ∗ ▷ IH ∗
            (inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
             (£ 1 : MtIPropFor Extra) ∗ exclMonAt tid none ∗ setElem γ.outSet i ∗ K)))
          (by ac_rfl)).trans ?_
        refine wpStop_step_pure_later (pcNext := waitPc + 60#64) 23 rfl (by bv_omega) (mod4_add halign (by decide))
          (eval_b_neg32 (waitPc + 92#64) _) (by bv_omega) ?_
        let rbNext : MachineRegs :=
          { rb' with x2 := 0#64, x0 := ret, x1 := 128#64, x3 := 0#64, x8 := 98#64 }
        have hokNext : rbNext.x11 = barrierAddr + 4#64 ∧ PreservesCalleeRegs rb rbNext :=
          ⟨hx11, hpres⟩
        refine (entails_of_eq (Q := iprop((IH ∗
            (codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗ regsOwnAt tid rbNext ∗
             inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
             (£ 1 : MtIPropFor Extra) ∗ exclMonAt tid none ∗ setElem γ.outSet i ∗ K)) ∗
            (£ 1 : MtIPropFor Extra))) (by ac_rfl)).trans ?_
        exact sep_elim_left.trans ((sep_mono (forall_elim rbNext) (pure_intro_sep_l hokNext)).trans wand_app1)
    -- +60: ldar w2, [x11] opening barrier invariant with `£ 1`
    refine wpStop_step_inv_lc (N := ns.mask) (I := futexBarrierInv barrierAddr N γ P Q)
      (R := iprop(▷ IH ∗ codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb' ∗
                  inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
                  exclMonAt tid none ∗ setElem γ.outSet i ∗ K))
      hsub ?_ ?_
    · refine (entails_of_eq (Q := iprop(inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
          (▷ IH ∗ codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb' ∗
           (£ 1 : MtIPropFor Extra) ∗ exclMonAt tid none ∗ setElem γ.outSet i ∗ K))) (by ac_rfl)).trans ?_
      exact (sep_mono (sep_dup_l .rfl) .rfl).trans (entails_of_eq (by ac_rfl))
    · refine or_elim_sep_l ?_ ?_
      · -- Gathering (`done = 0#32`): read 0, re-close unchanged, run `hwait_zero`
        refine wpOneStepModeStop_div_run_of_tot
          (wpOneStep_ldar32 (word := 0x88dffd62#32) (rn := .gpr 11#5) (rt := .gpr 2#5)
            (ea := barrierAddr + 4#64) (v := 0#32) (dq := .own 1) (rb := rb')
            (mod4_add halign (by decide)) (by decide) (by decide) hx11 hbal4)
          (R := iprop(pending (α := Unit) γ.shot ∗ setAuth γ.outSet (fun _ : Fin N => True) ∗
                      (∃ S_in : Fin N → Bool,
                        ⌜boolCard N S_in < N⌝ ∗
                        ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 (boolCard N S_in)) ∗
                        setAuth γ.inSet (fun j => S_in j = false) ∗ bigSepSub N S_in P) ∗
                      ▷ IH ∗ codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗
                      inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
                      exclMonAt tid none ∗ setElem γ.outSet i ∗ K)) ?_ ?_
        · refine (entails_of_eq (Q := iprop(codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗
              ptsTo32 (barrierAddr + 4#64) (.own 1) 0#32 ∗ regsOwnAt tid rb' ∗
              pending (α := Unit) γ.shot ∗ setAuth γ.outSet (fun _ : Fin N => True) ∗
              (∃ S_in : Fin N → Bool,
                ⌜boolCard N S_in < N⌝ ∗
                ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 (boolCard N S_in)) ∗
                setAuth γ.inSet (fun j => S_in j = false) ∗ bigSepSub N S_in P) ∗
              ▷ IH ∗ inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
              exclMonAt tid none ∗ setElem γ.outSet i ∗ K)) (by ac_rfl)).trans ?_
          exact (sep_mono (codeWords_dup_lookup (addr := waitPc + 60#64) 15 rfl (by bv_omega))
            (sep_mono (sep_dup_l .rfl) .rfl)).trans (entails_of_eq (by ac_rfl))
        · rw [threadContOf_runnable, writeReg_w32_x2]
          refine Entails.trans ?_ Iris.fupd_intro
          refine (entails_of_eq (Q := iprop(
              (pending (α := Unit) γ.shot ∗ ptsTo32 (barrierAddr + 4#64) (.own 1) 0#32 ∗
               setAuth γ.outSet (fun _ : Fin N => True) ∗
               (∃ S_in : Fin N → Bool,
                 ⌜boolCard N S_in < N⌝ ∗
                 ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 (boolCard N S_in)) ∗
                 setAuth γ.inSet (fun j => S_in j = false) ∗ bigSepSub N S_in P)) ∗
              (codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗ regsOwnAt tid rbZero ∗
               ▷ IH ∗ inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
               (£ 1 : MtIPropFor Extra) ∗ exclMonAt tid none ∗ setElem γ.outSet i ∗ K)))
            (by ac_rfl)).trans (sep_mono or_intro_l ?_)
          exact wpStop_congr_pc (by bv_omega : (waitPc + 60#64) + 4#64 = waitPc + 64#64) hwait_zero
      · -- Released (`done = d`, `d = 0 ∨ d = 1`)
        refine exists_elim_step
          (R := iprop(shot γ.shot () ∗ ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 N) ∗
            setAuth γ.inSet (fun _ : Fin N => False) ∗
            (∃ S_out : Fin N → Bool, setAuth γ.outSet (fun j => S_out j = true) ∗ bigSepSub N S_out Q) ∗
            ▷ IH ∗ codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb' ∗
            inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
            exclMonAt tid none ∗ setElem γ.outSet i ∗ K))
          (entails_of_eq (by ac_rfl)) fun d => ?_
        refine sep_assoc.mp.trans (pure_elim_sep_l fun hd => ?_)
        rcases hd with rfl | rfl
        · -- `d = 0#32`: read 0, re-close unchanged, run `hwait_zero`
          refine wpOneStepModeStop_div_run_of_tot
            (wpOneStep_ldar32 (word := 0x88dffd62#32) (rn := .gpr 11#5) (rt := .gpr 2#5)
              (ea := barrierAddr + 4#64) (v := 0#32) (dq := .own 1) (rb := rb')
              (mod4_add halign (by decide)) (by decide) (by decide) hx11 hbal4)
            (R := iprop(shot γ.shot () ∗ ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 N) ∗
              setAuth γ.inSet (fun _ : Fin N => False) ∗
              (∃ S_out : Fin N → Bool, setAuth γ.outSet (fun j => S_out j = true) ∗ bigSepSub N S_out Q) ∗
              ▷ IH ∗ codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗
              inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
              exclMonAt tid none ∗ setElem γ.outSet i ∗ K)) ?_ ?_
          · refine (entails_of_eq (Q := iprop(codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗
                ptsTo32 (barrierAddr + 4#64) (.own 1) 0#32 ∗ regsOwnAt tid rb' ∗
                shot γ.shot () ∗ ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 N) ∗
                setAuth γ.inSet (fun _ : Fin N => False) ∗
                (∃ S_out : Fin N → Bool, setAuth γ.outSet (fun j => S_out j = true) ∗ bigSepSub N S_out Q) ∗
                ▷ IH ∗ inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
                exclMonAt tid none ∗ setElem γ.outSet i ∗ K)) (by ac_rfl)).trans ?_
            exact (sep_mono (codeWords_dup_lookup (addr := waitPc + 60#64) 15 rfl (by bv_omega))
              (sep_mono (sep_dup_l .rfl) .rfl)).trans (entails_of_eq (by ac_rfl))
          · rw [threadContOf_runnable, writeReg_w32_x2]
            refine Entails.trans ?_ Iris.fupd_intro
            refine (entails_of_eq (Q := iprop(
                (shot γ.shot () ∗ ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 N) ∗
                 setAuth γ.inSet (fun _ : Fin N => False) ∗
                 ptsTo32 (barrierAddr + 4#64) (.own 1) 0#32 ∗
                 (∃ S_out : Fin N → Bool, setAuth γ.outSet (fun j => S_out j = true) ∗ bigSepSub N S_out Q)) ∗
                (codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗ regsOwnAt tid rbZero ∗
                 ▷ IH ∗ inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
                 (£ 1 : MtIPropFor Extra) ∗ exclMonAt tid none ∗ setElem γ.outSet i ∗ K)))
              (by ac_rfl)).trans (sep_mono (barrierInv_released_ex 0#32 (Or.inl rfl)) ?_)
            exact wpStop_congr_pc (by bv_omega : (waitPc + 60#64) + 4#64 = waitPc + 64#64) hwait_zero
        · -- `d = 1#32`: read 1, claim `Q i` via `setElem γ.outSet i`, branch to `done_ret` & `RET`
          refine exists_elim_step
            (R := iprop(ptsTo32 (barrierAddr + 4#64) (.own 1) 1#32 ∗
              shot γ.shot () ∗ ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 N) ∗
              setAuth γ.inSet (fun _ : Fin N => False) ∗
              ▷ IH ∗ codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb' ∗
              inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
              exclMonAt tid none ∗ setElem γ.outSet i ∗ K))
            (entails_of_eq (by ac_rfl)) fun S_out => ?_
          refine pure_peek_step (setAuth_elem_mem γ.outSet (fun j => S_out j = true) i)
            (R := iprop(bigSepSub N S_out Q ∗ ptsTo32 (barrierAddr + 4#64) (.own 1) 1#32 ∗
              shot γ.shot () ∗ ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 N) ∗
              setAuth γ.inSet (fun _ : Fin N => False) ∗
              ▷ IH ∗ codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb' ∗
              inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗ exclMonAt tid none ∗ K))
            (entails_of_eq (by ac_rfl)) fun hSi => ?_
          refine wpOneStepModeStop_div_run_of_tot
            (wpOneStep_ldar32 (word := 0x88dffd62#32) (rn := .gpr 11#5) (rt := .gpr 2#5)
              (ea := barrierAddr + 4#64) (v := 1#32) (dq := .own 1) (rb := rb')
              (mod4_add halign (by decide)) (by decide) (by decide) hx11 hbal4)
            (R := iprop(shot γ.shot () ∗ ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 N) ∗
              setAuth γ.inSet (fun _ : Fin N => False) ∗
              setAuth γ.outSet (fun j => S_out j = true) ∗ bigSepSub N S_out Q ∗
              ▷ IH ∗ codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗
              inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
              exclMonAt tid none ∗ setElem γ.outSet i ∗ K)) ?_ ?_
          · refine (entails_of_eq (Q := iprop(codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗
                ptsTo32 (barrierAddr + 4#64) (.own 1) 1#32 ∗ regsOwnAt tid rb' ∗
                shot γ.shot () ∗ ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 N) ∗
                setAuth γ.inSet (fun _ : Fin N => False) ∗
                setAuth γ.outSet (fun j => S_out j = true) ∗ bigSepSub N S_out Q ∗
                ▷ IH ∗ inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
                exclMonAt tid none ∗ setElem γ.outSet i ∗ K)) (by ac_rfl)).trans ?_
            exact (sep_mono (codeWords_dup_lookup (addr := waitPc + 60#64) 15 rfl (by bv_omega))
              (sep_mono (sep_dup_l .rfl) .rfl)).trans (entails_of_eq (by ac_rfl))
          · rw [threadContOf_runnable, writeReg_w32_x2]
            let rbOne : MachineRegs := { rb' with x2 := 1#64 }
            refine fupd_bupd_step (setAuth_delete γ.outSet (fun j => S_out j = true) i)
              (R := iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rbOne ∗
                ptsTo32 (barrierAddr + 4#64) (.own 1) 1#32 ∗
                shot γ.shot () ∗ ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 N) ∗
                setAuth γ.inSet (fun _ : Fin N => False) ∗ bigSepSub N S_out Q ∗
                ▷ IH ∗ codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗
                inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗ exclMonAt tid none ∗ K))
              (entails_of_eq (by ac_rfl)) ?_
            let S_out' : Fin N → Bool := fun j => if j = i then false else S_out j
            rw [setAuth_congr γ.outSet (S2 := fun j => S_out' j = true)
              (fun j => by by_cases hji : j = i <;> simp [S_out', hji])]
            refine Entails.trans ?_ Iris.fupd_intro
            refine (entails_of_eq (Q := iprop(bigSepSub N S_out Q ∗
                (setAuth γ.outSet (fun j => S_out' j = true) ∗
                 ptsTo32 (barrierAddr + 4#64) (.own 1) 1#32 ∗
                 shot γ.shot () ∗ ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 N) ∗
                 setAuth γ.inSet (fun _ : Fin N => False) ∗
                 (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rbOne ∗ ▷ IH ∗
                 codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗
                 inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
                 exclMonAt tid none ∗ K))) (by ac_rfl)).trans
              ((sep_mono (bigSepSub_remove Q i hSi).mp .rfl).trans ?_)
            refine (entails_of_eq (Q := iprop(
                (shot γ.shot () ∗ ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 N) ∗
                 setAuth γ.inSet (fun _ : Fin N => False) ∗
                 ptsTo32 (barrierAddr + 4#64) (.own 1) 1#32 ∗
                 setAuth γ.outSet (fun j => S_out' j = true) ∗ bigSepSub N S_out' Q) ∗
                (codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗ regsOwnAt tid rbOne ∗
                 exclMonAt tid none ∗ Q i ∗ K ∗
                 (▷ IH ∗ inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗ (£ 1 : MtIPropFor Extra)))))
              (by ac_rfl)).trans (sep_mono (barrierInv_released 1#32 (Or.inr rfl) S_out') ?_)
            refine wpStop_congr_pc (by bv_omega : (waitPc + 60#64) + 4#64 = waitPc + 64#64) ?_
            -- +64: cbnz w2, #32 (taken -> +96 done_ret)
            refine wpStop_step_pure (pcNext := waitPc + 96#64) 16 rfl (by bv_omega) (mod4_add halign (by decide))
              (eval_cbnz_w2_32_one (waitPc + 64#64) rbOne rfl) (by bv_omega) ?_
            -- +96: ret (-> rb.x30)
            exact wpStop_ret_done 24 rfl (by bv_omega) (mod4_add halign (by decide)) hpres
  -- Main entry at `waitPc`:
  refine (entails_of_eq (Q := iprop(codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗
      regsOwnAt tid rb ∗ mtCpuLse ∗ inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
      exclMonAt tid r ∗ setElem γ.inSet i ∗ setElem γ.outSet i ∗ P i ∗ K)) (by ac_rfl)).trans ?_
  -- +0: add x11, x0, #4
  let rb1 : MachineRegs := { rb with x11 := rb.x0 + 4#64 }
  refine wpStop_step_pure (pcNext := waitPc + 4#64) 0 rfl (by bv_omega) halign (eval_add_x11_x0_4 waitPc rb) rfl ?_
  -- +4: movz w2, #1 (mints `£ 1` for `LDADDAL` invariant opening)
  let rb2 : MachineRegs := { rb1 with x2 := 1#64 }
  refine wpStop_step_pure_lc (pcNext := waitPc + 8#64) 1 rfl (by bv_omega) (mod4_add halign (by decide))
    (eval_movz_w2_1 (waitPc + 4#64) rb1) (by bv_omega) ?_
  -- +8: ldaddal w2, w3, [x0] opening barrier invariant with `£ 1`
  refine wpStop_step_inv_lc (N := ns.mask) (I := futexBarrierInv barrierAddr N γ P Q)
    (R := iprop(mtCpuLse ∗ codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb2 ∗
                inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
                exclMonAt tid r ∗ setElem γ.inSet i ∗ setElem γ.outSet i ∗ P i ∗ K))
    hsub ?_ ?_
  · refine (entails_of_eq (Q := iprop(inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
        (£ 1 : MtIPropFor Extra) ∗ mtCpuLse ∗ codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗
        regsOwnAt tid rb2 ∗ exclMonAt tid r ∗ setElem γ.inSet i ∗ setElem γ.outSet i ∗ P i ∗ K))
      (by ac_rfl)).trans ?_
    exact (sep_mono (sep_dup_l .rfl) .rfl).trans (entails_of_eq (by ac_rfl))
  · refine or_elim_sep_l ?_ ?_
    · -- Gathering state: arrive with `setElem γ.inSet i ∗ P i`
      refine exists_elim_step
        (R := iprop(pending (α := Unit) γ.shot ∗ ptsTo32 (barrierAddr + 4#64) (.own 1) 0#32 ∗
          setAuth γ.outSet (fun _ : Fin N => True) ∗
          mtCpuLse ∗ codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb2 ∗
          inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
          exclMonAt tid r ∗ setElem γ.inSet i ∗ setElem γ.outSet i ∗ P i ∗ K))
        (entails_of_eq (by ac_rfl)) fun S_in => ?_
      refine sep_assoc.mp.trans (pure_elim_sep_l fun hcardLt => ?_)
      refine pure_peek_step (setAuth_elem_mem γ.inSet (fun j => S_in j = false) i)
        (R := iprop(ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 (boolCard N S_in)) ∗
          bigSepSub N S_in P ∗ pending (α := Unit) γ.shot ∗
          ptsTo32 (barrierAddr + 4#64) (.own 1) 0#32 ∗
          setAuth γ.outSet (fun _ : Fin N => True) ∗
          mtCpuLse ∗ codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb2 ∗
          inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
          exclMonAt tid r ∗ setElem γ.outSet i ∗ P i ∗ K))
        (entails_of_eq (by ac_rfl)) fun hSi => ?_
      refine wpOneStepModeStop_div_run_of_tot
        (wpOneStep_atomicRmw32 (word := 0xb8e20003#32) (op := .ADD) (acq := true) (rel := true)
          (rs := .gpr 2#5) (rn := .gpr 0#5) (rt := .gpr 3#5)
          (ea := barrierAddr) (old := BitVec.ofNat 32 (boolCard N S_in)) (rb := rb2) (r := r)
          (mod4_add halign (by decide)) (by decide) (by decide) hx0 hbal)
        (R := iprop(pending (α := Unit) γ.shot ∗ ptsTo32 (barrierAddr + 4#64) (.own 1) 0#32 ∗
                    setAuth γ.outSet (fun _ : Fin N => True) ∗
                    setAuth γ.inSet (fun j => S_in j = false) ∗ bigSepSub N S_in P ∗
                    codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗
                    inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
                    setElem γ.inSet i ∗ setElem γ.outSet i ∗ P i ∗ K)) ?_ ?_
      · refine (entails_of_eq (Q := iprop(codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗
            mtCpuLse ∗ ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 (boolCard N S_in)) ∗
            regsOwnAt tid rb2 ∗ exclMonAt tid r ∗
            pending (α := Unit) γ.shot ∗ ptsTo32 (barrierAddr + 4#64) (.own 1) 0#32 ∗
            setAuth γ.outSet (fun _ : Fin N => True) ∗
            setAuth γ.inSet (fun j => S_in j = false) ∗ bigSepSub N S_in P ∗
            inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
            setElem γ.inSet i ∗ setElem γ.outSet i ∗ P i ∗ K)) (by ac_rfl)).trans ?_
        exact (sep_mono (codeWords_dup_lookup (addr := waitPc + 8#64) 2 rfl (by bv_omega))
          (sep_mono (sep_dup_l .rfl) .rfl)).trans (entails_of_eq (by ac_rfl))
      · rw [threadContOf_runnable, writeReg_w32_x3]
        have haddVal : (evalAtomicOp .ADD .W32
              ((BitVec.ofNat 32 (boolCard N S_in)).zeroExtend 64)
              (rb2.readReg64 (.gpr 2#5))).truncate 32 =
            BitVec.ofNat 32 (boolCard N S_in + 1) := by
          rw [evalAtomicOp_add32]; exact ofNat32_add_one (boolCard N S_in)
        rw [haddVal]
        let rb3 : MachineRegs := { rb2 with x3 := (BitVec.ofNat 32 (boolCard N S_in)).zeroExtend 64 }
        let S_in' : Fin N → Bool := fun j => if j = i then true else S_in j
        have hcard' : boolCard N S_in' = boolCard N S_in + 1 := boolCard_set_true N S_in i hSi
        have hx1_N : rb.x1.truncate 32 = BitVec.ofNat 32 N := by
          rw [hx1]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
        refine fupd_bupd_step (setAuth_delete γ.inSet (fun j => S_in j = false) i)
          (R := iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb3 ∗
            ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 (boolCard N S_in + 1)) ∗
            exclMonAt tid none ∗ pending (α := Unit) γ.shot ∗
            ptsTo32 (barrierAddr + 4#64) (.own 1) 0#32 ∗
            setAuth γ.outSet (fun _ : Fin N => True) ∗ bigSepSub N S_in P ∗
            codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗
            inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
            setElem γ.outSet i ∗ P i ∗ K))
          (entails_of_eq (by ac_rfl)) ?_
        rw [setAuth_congr γ.inSet (S2 := fun j => S_in' j = false)
          (fun j => by by_cases hji : j = i <;> simp [S_in', hji])]
        refine (entails_of_eq (Q := iprop((P i ∗ bigSepSub N S_in P) ∗
            (setAuth γ.inSet (fun j => S_in' j = false) ∗
             (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb3 ∗
             ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 (boolCard N S_in + 1)) ∗
             exclMonAt tid none ∗ pending (α := Unit) γ.shot ∗
             ptsTo32 (barrierAddr + 4#64) (.own 1) 0#32 ∗
             setAuth γ.outSet (fun _ : Fin N => True) ∗
             codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗
             inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
             setElem γ.outSet i ∗ K))) (by ac_rfl)).trans
          ((sep_mono (bigSepSub_insert P i hSi).mp .rfl).trans ?_)
        rcases Nat.lt_or_eq_of_le (show boolCard N S_in' ≤ N by omega) with hlt' | heq'
        · -- Case 1: Non-last thread (`boolCard N S_in' < N`)
          refine Entails.trans ?_ Iris.fupd_intro
          rw [← hcard']
          refine (entails_of_eq (Q := iprop(
              (pending (α := Unit) γ.shot ∗ ptsTo32 (barrierAddr + 4#64) (.own 1) 0#32 ∗
               setAuth γ.outSet (fun _ : Fin N => True) ∗
               ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 (boolCard N S_in')) ∗
               setAuth γ.inSet (fun j => S_in' j = false) ∗ bigSepSub N S_in' P) ∗
              (codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb3 ∗
               inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
               exclMonAt tid none ∗ setElem γ.outSet i ∗ K ∗ (£ 1 : MtIPropFor Extra))))
            (by ac_rfl)).trans (sep_mono (barrierInv_gathering S_in' hlt') ?_)
          refine wpStop_congr_pc (by bv_omega : (waitPc + 8#64) + 4#64 = waitPc + 12#64) ?_
          -- +12: add w3, w3, #1
          let rb4 : MachineRegs := { rb3 with x3 := (BitVec.ofNat 32 (boolCard N S_in) + 1#32).zeroExtend 64 }
          refine wpStop_step_pure (pcNext := waitPc + 16#64) 3 rfl (by bv_omega) (mod4_add halign (by decide))
            (eval_add_w3_w3_1 (waitPc + 12#64) rb3 (BitVec.ofNat 32 (boolCard N S_in)) rfl)
            (by bv_omega) ?_
          -- +16: subs wzr, w3, w1 (cmp w3, w1 -> Z = false)
          obtain ⟨ps, hpsZ, hcmp⟩ := eval_cmp_w3_w1 (waitPc + 16#64) rb4
            (BitVec.ofNat 32 (boolCard N S_in) + 1#32) (BitVec.ofNat 32 N) rfl hx1_N
          have hpsFalse : ps.z = false := by
            rw [hpsZ, ofNat32_add_one]
            apply beq_eq_false_iff_ne.mpr
            intro hsub0
            have heq32 : BitVec.ofNat 32 (boolCard N S_in + 1) = BitVec.ofNat 32 N := by bv_omega
            have htn := congrArg BitVec.toNat heq32
            simp only [BitVec.toNat_ofNat] at htn; omega
          let rb5 : MachineRegs := { rb4 with pstate := ps }
          refine wpStop_step_pure (pcNext := waitPc + 20#64) 4 rfl (by bv_omega) (mod4_add halign (by decide)) hcmp (by bv_omega) ?_
          -- +20: b.ne #40 (taken -> +60 wait_loop, minting fresh `£ 1`)
          refine wpStop_step_pure_lc (pcNext := waitPc + 60#64) 5 rfl (by bv_omega) (mod4_add halign (by decide))
            (eval_bne_40_taken (waitPc + 20#64) rb5 hpsFalse) (by bv_omega) ?_
          have hok5 : rb5.x11 = barrierAddr + 4#64 ∧ PreservesCalleeRegs rb rb5 := by
            refine ⟨?_, PreservesCalleeRegs.refl rb⟩
            change rb.x0 + 4#64 = barrierAddr + 4#64; rw [hx0]
          refine (entails_of_eq (Q := iprop(
              (codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb5 ∗
               inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
               (£ 1 : MtIPropFor Extra) ∗ exclMonAt tid none ∗ setElem γ.outSet i ∗ K) ∗
              (£ 1 : MtIPropFor Extra))) (by ac_rfl)).trans ?_
          exact sep_elim_left.trans ((pure_intro_sep_l hok5).trans (hwait_loop rb5))
        · -- Case 2: Last thread (`boolCard N S_in' = N`) — fire `hShift`, shoot `γ.shot`, take `Q i`
          have hall : ∀ j : Fin N, S_in' j = true := (boolCard_eq_iff_all_true N S_in').mp heq'
          rw [setAuth_congr γ.inSet (S2 := fun _ : Fin N => False) (fun j => by simp [hall j]),
              bigSepSub_congr P hall, ← hcard', heq']
          refine (sep_mono (bigSepSub_true N P).mp .rfl).trans ?_
          refine fupd_step hShift .rfl ?_
          refine fupd_step (pending_shoot_fupd (Extra := Extra) (E \ ns.mask) γ.shot ())
            (R := iprop(bigSepFin N Q ∗ setAuth γ.inSet (fun _ : Fin N => False) ∗
              (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb3 ∗
              ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 N) ∗
              exclMonAt tid none ∗ ptsTo32 (barrierAddr + 4#64) (.own 1) 0#32 ∗
              setAuth γ.outSet (fun _ : Fin N => True) ∗
              codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗
              inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
              setElem γ.outSet i ∗ K))
            (entails_of_eq (by ac_rfl)) ?_
          refine fupd_bupd_step (setAuth_delete γ.outSet (fun _ : Fin N => True) i)
            (R := iprop(shot γ.shot () ∗ bigSepFin N Q ∗ setAuth γ.inSet (fun _ : Fin N => False) ∗
              (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb3 ∗
              ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 N) ∗
              exclMonAt tid none ∗ ptsTo32 (barrierAddr + 4#64) (.own 1) 0#32 ∗
              codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗
              inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗ K))
            (entails_of_eq (by ac_rfl)) ?_
          let S_out : Fin N → Bool := fun j => decide (j ≠ i)
          rw [setAuth_congr γ.outSet (S2 := fun j => S_out j = true) (fun j => by simp [S_out])]
          refine Entails.trans ?_ Iris.fupd_intro
          refine (entails_of_eq (Q := iprop(bigSepFin N Q ∗ shot γ.shot () ∗
              (setAuth γ.outSet (fun j => S_out j = true) ∗
               setAuth γ.inSet (fun _ : Fin N => False) ∗
               (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb3 ∗
               ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 N) ∗
               exclMonAt tid none ∗ ptsTo32 (barrierAddr + 4#64) (.own 1) 0#32 ∗
               codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗
               inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗ K))) (by ac_rfl)).trans ?_
          refine (sep_mono (bigSepFin_extract Q i).mp
            (sep_mono (sep_dup_l (P := shot γ.shot ()) .rfl) .rfl)).trans ?_
          refine (entails_of_eq (Q := iprop(
              (shot γ.shot () ∗ ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 N) ∗
               setAuth γ.inSet (fun _ : Fin N => False) ∗
               ptsTo32 (barrierAddr + 4#64) (.own 1) 0#32 ∗
               setAuth γ.outSet (fun j => S_out j = true) ∗ bigSepSub N S_out Q) ∗
              (codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb3 ∗
               inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
               exclMonAt tid none ∗ shot γ.shot () ∗ Q i ∗ K ∗ (£ 1 : MtIPropFor Extra))))
            (by ac_rfl)).trans (sep_mono (barrierInv_released 0#32 (Or.inl rfl) S_out) ?_)
          refine wpStop_congr_pc (by bv_omega : (waitPc + 8#64) + 4#64 = waitPc + 12#64) ?_
          -- +12: add w3, w3, #1
          let rb4 : MachineRegs := { rb3 with x3 := (BitVec.ofNat 32 (boolCard N S_in) + 1#32).zeroExtend 64 }
          refine wpStop_step_pure (pcNext := waitPc + 16#64) 3 rfl (by bv_omega) (mod4_add halign (by decide))
            (eval_add_w3_w3_1 (waitPc + 12#64) rb3 (BitVec.ofNat 32 (boolCard N S_in)) rfl)
            (by bv_omega) ?_
          -- +16: subs wzr, w3, w1 (equal -> Z = true)
          obtain ⟨ps, hpsZ, hcmp⟩ := eval_cmp_w3_w1 (waitPc + 16#64) rb4
            (BitVec.ofNat 32 (boolCard N S_in) + 1#32) (BitVec.ofNat 32 N) rfl hx1_N
          have hpsTrue : ps.z = true := by
            rw [hpsZ, ofNat32_add_one, ← hcard', heq']; simp
          let rb5 : MachineRegs := { rb4 with pstate := ps }
          refine wpStop_step_pure (pcNext := waitPc + 20#64) 4 rfl (by bv_omega) (mod4_add halign (by decide)) hcmp (by bv_omega) ?_
          -- +20: b.ne #40 (not taken -> +24)
          refine wpStop_step_pure (pcNext := waitPc + 24#64) 5 rfl (by bv_omega) (mod4_add halign (by decide))
            (eval_bne_40_not_taken (waitPc + 20#64) rb5 hpsTrue) (by bv_omega) ?_
          -- +24: movz w2, #1 (mints `£ 1` for `STLR` invariant opening)
          let rb6 : MachineRegs := { rb5 with x2 := 1#64 }
          refine wpStop_step_pure_lc (pcNext := waitPc + 28#64) 6 rfl (by bv_omega) (mod4_add halign (by decide))
            (eval_movz_w2_1 (waitPc + 24#64) rb5) (by bv_omega) ?_
          -- +28: stlr w2, [x11] opening barrier invariant with `£ 1`
          refine wpStop_step_inv_lc (N := ns.mask) (I := futexBarrierInv barrierAddr N γ P Q)
            (R := iprop(shot γ.shot () ∗ codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗
                        regsOwnAt tid rb6 ∗ exclMonAt tid none ∗ Q i ∗ K ∗ (£ 1 : MtIPropFor Extra)))
            hsub (entails_of_eq (by ac_rfl)) ?_
          refine or_elim_sep_l ?_ ?_
          · -- Gathering impossible: we hold `shot γ.shot ()` and Gathering has `pending γ.shot`
            refine (entails_of_eq (Q := iprop(
                (pending (α := Unit) γ.shot ∗ shot γ.shot ()) ∗
                (ptsTo32 (barrierAddr + 4#64) (.own 1) 0#32 ∗
                 setAuth γ.outSet (fun _ : Fin N => True) ∗
                 (∃ S_in' : Fin N → Bool,
                   ⌜boolCard N S_in' < N⌝ ∗
                   ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 (boolCard N S_in')) ∗
                   setAuth γ.inSet (fun j => S_in' j = false) ∗ bigSepSub N S_in' P) ∗
                 codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗
                 regsOwnAt tid rb6 ∗ exclMonAt tid none ∗ Q i ∗ K ∗ (£ 1 : MtIPropFor Extra))))
              (by ac_rfl)).trans ?_
            exact sep_elim_left.trans ((pending_shot_false γ.shot ()).trans (pure_elim' False.elim))
          · -- Released state: overwrite `done := 1#32`
            refine exists_elim_step
              (R := iprop(shot γ.shot () ∗ ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 N) ∗
                setAuth γ.inSet (fun _ : Fin N => False) ∗
                (∃ S_out' : Fin N → Bool, setAuth γ.outSet (fun j => S_out' j = true) ∗ bigSepSub N S_out' Q) ∗
                shot γ.shot () ∗ codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗
                regsOwnAt tid rb6 ∗ exclMonAt tid none ∗ Q i ∗ K ∗ (£ 1 : MtIPropFor Extra)))
              (entails_of_eq (by ac_rfl)) fun d => ?_
            refine sep_assoc.mp.trans (pure_elim_sep_l fun _ => ?_)
            have hx11_6 : rb6.readReg64 (.gpr 11#5) = barrierAddr + 4#64 := by
              change rb.x0 + 4#64 = barrierAddr + 4#64; rw [hx0]
            refine wpOneStepModeStop_div_run_of_tot
              (wpOneStep_stlr32 (word := 0x889ffd62#32) (rn := .gpr 11#5) (rt := .gpr 2#5)
                (ea := barrierAddr + 4#64) (old := d) (rb := rb6) (r := none)
                (mod4_add halign (by decide)) (by decide) (by decide) hx11_6 hbal4)
              (R := iprop(shot γ.shot () ∗ ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 N) ∗
                          setAuth γ.inSet (fun _ : Fin N => False) ∗
                          (∃ S_out' : Fin N → Bool, setAuth γ.outSet (fun j => S_out' j = true) ∗ bigSepSub N S_out' Q) ∗
                          shot γ.shot () ∗ codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗
                          Q i ∗ K ∗ (£ 1 : MtIPropFor Extra))) ?_ ?_
            · refine (entails_of_eq (Q := iprop(codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗
                  ptsTo32 (barrierAddr + 4#64) (.own 1) d ∗ regsOwnAt tid rb6 ∗ exclMonAt tid none ∗
                  shot γ.shot () ∗ ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 N) ∗
                  setAuth γ.inSet (fun _ : Fin N => False) ∗
                  (∃ S_out' : Fin N → Bool, setAuth γ.outSet (fun j => S_out' j = true) ∗ bigSepSub N S_out' Q) ∗
                  shot γ.shot () ∗ Q i ∗ K ∗ (£ 1 : MtIPropFor Extra))) (by ac_rfl)).trans ?_
              exact (sep_mono (codeWords_dup_lookup (addr := waitPc + 28#64) 7 rfl (by bv_omega))
                (sep_mono (sep_dup_l .rfl) .rfl)).trans (entails_of_eq (by ac_rfl))
            · rw [threadContOf_runnable]
              refine Entails.trans ?_ Iris.fupd_intro
              refine (entails_of_eq (Q := iprop(
                  (shot γ.shot () ∗ ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 N) ∗
                   setAuth γ.inSet (fun _ : Fin N => False) ∗
                   ptsTo32 (barrierAddr + 4#64) (.own 1) 1#32 ∗
                   (∃ S_out' : Fin N → Bool, setAuth γ.outSet (fun j => S_out' j = true) ∗ bigSepSub N S_out' Q)) ∗
                  (codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb6 ∗
                   exclMonAt tid none ∗ Q i ∗ K ∗
                   (shot γ.shot () ∗ (£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra)))))
                (by ac_rfl)).trans (sep_mono (barrierInv_released_ex 1#32 (Or.inr rfl)) ?_)
              refine wpStop_congr_pc (by bv_omega : (waitPc + 28#64) + 4#64 = waitPc + 32#64) ?_
              -- +32..+48: set up FUTEX_WAKE_PRIVATE(barrierAddr + 4, 0x7fffffff)
              refine wpStop_step_pure (pcNext := waitPc + 36#64) 8 rfl (by bv_omega) (mod4_add halign (by decide))
                (eval_add_x0_x11_0 (waitPc + 32#64) rb6) (by bv_omega) ?_
              refine wpStop_step_pure (pcNext := waitPc + 40#64) 9 rfl (by bv_omega) (mod4_add halign (by decide))
                (eval_movz_w1_129 (waitPc + 36#64) _) (by bv_omega) ?_
              refine wpStop_step_pure (pcNext := waitPc + 44#64) 10 rfl (by bv_omega) (mod4_add halign (by decide))
                (eval_movz_w2_ffff (waitPc + 40#64) _) (by bv_omega) ?_
              refine wpStop_step_pure (pcNext := waitPc + 48#64) 11 rfl (by bv_omega) (mod4_add halign (by decide))
                (eval_movk_w2_7fff_lsl16 (waitPc + 44#64) _ rfl) (by bv_omega) ?_
              refine wpStop_step_pure (pcNext := waitPc + 52#64) 12 rfl (by bv_omega) (mod4_add halign (by decide))
                (eval_movz_x8_98 (waitPc + 48#64) _) (by bv_omega) ?_
              -- +52: svc #0 (FUTEX_WAKE_PRIVATE)
              let rbWake : MachineRegs :=
                { rb6 with x0 := rb6.x11, x1 := 129#64, x2 := 0x7fffffff#64, x8 := 98#64 }
              have hx0_wake : rbWake.x0 = barrierAddr + 4#64 := by
                change rb.x0 + 4#64 = barrierAddr + 4#64; rw [hx0]
              refine wpStop_step_run_lc
                (R := iprop(codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗
                            exclMonAt tid none ∗ Q i ∗ K ∗
                            (shot γ.shot () ∗ (£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra))))
                (wpOneStep_futex_wake_private (uaddr := barrierAddr + 4#64) (rb := rbWake)
                  hthreads (mod4_add halign (by decide))
                  (by decide : (98#64 : BitVec 64) = SYS_FUTEX)
                  (by decide : (129#64 : BitVec 64).truncate 32 = FUTEX_WAKE_PRIVATE)
                  hx0_wake hbal4 hbva4) ?_ ?_
              · exact (sep_mono (codeWords_dup_lookup (addr := waitPc + 52#64) 13 rfl (by bv_omega))
                  (sep_mono (sep_dup_l .rfl) .rfl)).trans (entails_of_eq (by ac_rfl))
              · refine wpStop_congr_pc (by bv_omega : (waitPc + 52#64) + 4#64 = waitPc + 56#64) ?_
                refine sep_elim_right.trans (exists_elim_sep_l fun nWake => ?_)
                refine sep_assoc.mp.trans (pure_elim_sep_l fun _ => ?_)
                let rbEnd : MachineRegs :=
                  { rb6 with x0 := BitVec.ofNat 64 nWake, x1 := 129#64,
                             x2 := 0x7fffffff#64, x8 := 98#64 }
                -- +56: ret (-> rb.x30)
                refine (entails_of_eq (Q := iprop(codeWords waitPc futexBarrierWaitWords ∗
                    erasedTrace ∗ regsOwnAt tid rbEnd ∗ exclMonAt tid none ∗ Q i ∗ K ∗
                    (shot γ.shot () ∗ (£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra))))
                  (by ac_rfl)).trans ?_
                exact wpStop_ret_done 14 rfl (by bv_omega) (mod4_add halign (by decide))
                  (PreservesCalleeRegs.refl rb)
    · -- Released state impossible at `LDADDAL`: thread `i` still holds `setElem γ.inSet i`
      refine (entails_of_eq (Q := iprop(
          (setAuth γ.inSet (fun _ : Fin N => False) ∗ setElem γ.inSet i) ∗
          (shot γ.shot () ∗ ptsTo32 barrierAddr (.own 1) (BitVec.ofNat 32 N) ∗
           (∃ d : BitVec 32, ⌜d = 0#32 ∨ d = 1#32⌝ ∗ ptsTo32 (barrierAddr + 4#64) (.own 1) d) ∗
           (∃ S_out : Fin N → Bool, setAuth γ.outSet (fun j => S_out j = true) ∗ bigSepSub N S_out Q) ∗
           mtCpuLse ∗ codeWords waitPc futexBarrierWaitWords ∗ erasedTrace ∗ regsOwnAt tid rb2 ∗
           inv ns.mask (futexBarrierInv barrierAddr N γ P Q) ∗
           exclMonAt tid r ∗ setElem γ.outSet i ∗ P i ∗ K))) (by ac_rfl)).trans ?_
      exact sep_elim_left.trans ((setAuth_elem_mem γ.inSet (fun _ : Fin N => False) i).trans
        (pure_elim' False.elim))

/-- Convenience corollary of `futexBarrier_wait` for basic update (`|==>`) exchanges. -/
theorem futexBarrier_wait_bupd {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {ns : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : BarrierHandle} {barrierAddr waitPc : BitVec 64}
    {P Q : Fin N → MtIPropFor Extra} {i : Fin N}
    {rb : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread)
    (halign : waitPc.toNat % 4 = 0)
    (hsub : ns.mask ⊆ E)
    (hx0 : rb.x0 = barrierAddr)
    (hx1 : rb.x1 = BitVec.ofNat 64 N)
    (hShift : bigSepFin N P ⊢ |==> bigSepFin N Q) :
    iprop(codeWords waitPc futexBarrierWaitWords ∗
          isFutexBarrier ns barrierAddr N γ P Q ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          barrierTicket γ i ∗ P i ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗ Q i -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E waitPc :=
  futexBarrier_wait hthreads halign hsub hx0 hx1 (hShift.trans bupd_fupd)

/-- Framed convenience wrapper around `futexBarrier_wait`. -/
theorem futexBarrier_wait_frame {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {ns : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : BarrierHandle} {barrierAddr waitPc : BitVec 64}
    {P Q : Fin N → MtIPropFor Extra} {Pre F : MtIPropFor Extra} {i : Fin N}
    {rb : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread)
    (halign : waitPc.toNat % 4 = 0)
    (hsub : ns.mask ⊆ E)
    (hx0 : rb.x0 = barrierAddr)
    (hx1 : rb.x1 = BitVec.ofNat 64 N)
    (hShift : bigSepFin N P ⊢ |={E \ ns.mask, E \ ns.mask}=> bigSepFin N Q)
    (hsplit : Pre ⊢ iprop(codeWords waitPc futexBarrierWaitWords ∗
                          isFutexBarrier ns barrierAddr N γ P Q ∗
                          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
                          barrierTicket γ i ∗ P i ∗ F))
    (hcont : ∀ rb' : MachineRegs, PreservesCalleeRegs rb rb' →
      iprop(regsOwnAt tid rb' ∗ exclMonAt tid none ∗ Q i ∗ F) ⊢
        wpStop prog stop tid E rb.x30) :
    Pre ⊢ wpStop prog stop tid E waitPc := by
  refine hsplit.trans (Entails.trans ?_
    (futexBarrier_wait (γ := γ) (i := i) (r := r) hthreads halign hsub hx0 hx1 hShift))
  refine sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl
    (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl ?_))))))
  refine forall_intro fun rb' => wand_intro_left (pure_elim_sep_l fun hp =>
    wand_intro (wand_intro (wand_intro ?_)))
  exact (entails_of_eq (by ac_rfl)).trans (hcont rb' hp)

end FutexBarrierProofs

end ProofLib.Arm64.Concurrent.Lib
