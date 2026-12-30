/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.Ghost
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater

/-!
# Abstract Lock Interface & Verified AArch64 SpinLocks (`ProofLib.Arm64.Concurrent.Lib.SpinLock`)

- **Layer / Role**: Untrusted AArch64 concurrency library (`Role::Proof`, 0 TCB).
- **Purpose**:
  1. **`PreservesCalleeRegs` & `IsLock`**: abstract, reusable Iris lock interface over native
     `MtWpUnified` (`wpStop` / `wpModeStop`) and native Slot-13 `exclMonAt`, parameterized by a
     handle type `Handle : Type`, supporting **arbitrary (possibly non-timeless)** protected
     resources `R : MtIPropFor Extra` via later credits (`£ 1`), optional per-acquisition `permit`
     tokens (`emp` for spinlocks and futex mutexes, bounded wraparound permits for 32-bit ticket
     locks), mode-polymorphic `release_spec` (both `.tot` and `.div`), explicit framing helpers,
     and direct `wpGen`/`wp`/`twpGen`/`wpMode` corollaries.
  2. **Shared spinlock invariant & `newLock`/`release`**: `spinLockInv`, `isSpinLock`,
     `spinLocked`, `spinLock_alloc`, `spinLock_newLock` (`STLR WZR, [X0]; RET`), and
     `spinLock_release` (`STLR WZR, [X0]; RET`, valid in both `.tot` and `.div` for arbitrary
     non-timeless `R`).
  3. **LL/SC SpinLock (`llscSpinLock`)**: `LDAXR`/`STLXR` + `STLR` spinlock verified using
     native Slot-13 `ExclMonUR` (`exclMonAt`) to rule out stale `STLXR` commits, including full
     handling of cross-thread invalidation and spurious `STLXR` failures.
  4. **LSE SpinLock (`lseSpinLock`)**: `CASAL` + `STLR` spinlock verified with the exact same
     `IsLock (Extra := Extra) GName` signature as `llscSpinLock`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace ProofLib.Arm64.Concurrent.Lib

open _root_.Arm64 _root_.Arm64.Process AsmCore AsmCore.Process
open AtomSep.MtIris
open AtomSep (MachineRegs)
open Iris Iris.BI

/-! ## 0. Private BI & Löb Helpers -/

private theorem mtIProp_eq_of_equiv {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P ⊣⊢ Q) : P = Q := by
  cases P with | mk hP mP =>
  cases Q with | mk hQ mQ =>
  congr 1
  funext n x
  exact propext ⟨h.mp n x, h.mpr n x⟩

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) where
  assoc _ _ _ := mtIProp_eq_of_equiv sep_assoc

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) where
  comm _ _ := mtIProp_eq_of_equiv sep_comm

private theorem entails_of_eq {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P = Q) : P ⊢ Q := by
  rw [h]

private theorem pure_elim_2nd {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {A B C Q : MtIPropFor Extra} (h : φ → iprop(A ∗ B ∗ C) ⊢ Q) :
    iprop(A ∗ (⌜φ⌝ ∗ B) ∗ C) ⊢ Q :=
  (entails_of_eq (by ac_rfl : iprop(A ∗ (⌜φ⌝ ∗ B) ∗ C) = iprop(⌜φ⌝ ∗ (A ∗ B ∗ C)))).trans
    (mtU_sep_pure_elim_l h)

private theorem pure_elim_r {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {A B Q : MtIPropFor Extra} (h : φ → iprop(A ∗ B) ⊢ Q) :
    iprop(A ∗ ⌜φ⌝ ∗ B) ⊢ Q :=
  (entails_of_eq (by ac_rfl : iprop(A ∗ ⌜φ⌝ ∗ B) = iprop(⌜φ⌝ ∗ A ∗ B))).trans
    (mtU_sep_pure_elim_l h)

private theorem sep_drop_r {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra} :
    iprop(P ∗ Q) ⊢ P :=
  (sep_mono .rfl affine).trans sep_emp.mp

private theorem sep_exists_elim_l {Extra : Nat → Iris.GFunctor} {α : Type}
    {Φ : α → MtIPropFor Extra} {R Q : MtIPropFor Extra}
    (h : ∀ a, iprop(Φ a ∗ R) ⊢ Q) :
    iprop((∃ a, Φ a) ∗ R) ⊢ Q :=
  sep_exists_right.mp.trans (exists_elim h)

private theorem sep_or_elim_l {Extra : Nat → Iris.GFunctor} {A B R Q : MtIPropFor Extra}
    (h1 : iprop(A ∗ R) ⊢ Q) (h2 : iprop(B ∗ R) ⊢ Q) :
    iprop((A ∨ B) ∗ R) ⊢ Q :=
  sep_or_right.mp.trans (or_elim h1 h2)

private theorem wand_intro_r {Extra : Nat → Iris.GFunctor} {P Q R : MtIPropFor Extra}
    (h : iprop(P ∗ Q) ⊢ R) : P ⊢ iprop(Q -∗ R) :=
  wand_intro h

private theorem wand_intro_l {Extra : Nat → Iris.GFunctor} {P Q R : MtIPropFor Extra}
    (h : iprop(Q ∗ P) ⊢ R) : P ⊢ iprop(Q -∗ R) :=
  wand_intro (sep_comm.mp.trans h)

private theorem wand_app1 {Extra : Nat → Iris.GFunctor} {A B : MtIPropFor Extra} :
    iprop((A -∗ B) ∗ A) ⊢ B :=
  wand_elim_left

private theorem wand_app2 {Extra : Nat → Iris.GFunctor} {A B C : MtIPropFor Extra} :
    iprop((A -∗ B -∗ C) ∗ A ∗ B) ⊢ C :=
  sep_assoc.mpr.trans ((sep_mono wand_elim_left .rfl).trans wand_elim_left)

private theorem wand_app3 {Extra : Nat → Iris.GFunctor} {A B C D : MtIPropFor Extra} :
    iprop((A -∗ B -∗ C -∗ D) ∗ A ∗ B ∗ C) ⊢ D :=
  sep_assoc.mpr.trans ((sep_mono wand_elim_left .rfl).trans wand_app2)

private theorem wand_app4 {Extra : Nat → Iris.GFunctor} {A B C D E : MtIPropFor Extra} :
    iprop((A -∗ B -∗ C -∗ D -∗ E) ∗ A ∗ B ∗ C ∗ D) ⊢ E :=
  sep_assoc.mpr.trans ((sep_mono wand_elim_left .rfl).trans wand_app3)

private theorem wand_app5 {Extra : Nat → Iris.GFunctor} {A B C D E F : MtIPropFor Extra} :
    iprop((A -∗ B -∗ C -∗ D -∗ E -∗ F) ∗ A ∗ B ∗ C ∗ D ∗ E) ⊢ F :=
  sep_assoc.mpr.trans ((sep_mono wand_elim_left .rfl).trans wand_app4)

private theorem codeWords_dup_lookup {Extra : Nat → Iris.GFunctor}
    {pc : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32}
    (i : Nat) (hget : ws[i]? = some w) (addr : BitVec 64)
    (haddr : addr = pc + BitVec.ofNat 64 (4 * i)) :
    codeWords (Extra := Extra) pc ws ⊢ iprop(codeWord addr w ∗ codeWords pc ws) :=
  persistent_sep_dup.mp.trans (sep_mono (codeWords_lookup i hget haddr) .rfl)

private theorem dup_pers {Extra : Nat → Iris.GFunctor} (P : MtIPropFor Extra) [Persistent P] :
    P ⊢ iprop(P ∗ P) :=
  persistent_sep_dup.mp

private theorem wpStop_loeb_at {Extra : Nat → Iris.GFunctor} {α : Type}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {P : α → MtIPropFor Extra}
    (h : ∀ x : α, iprop(▷ (∀ y : α, P y -∗ wpStop prog stop tid E pc) ∗ P x) ⊢
      wpStop prog stop tid E pc) :
    ∀ x : α, P x ⊢ wpStop prog stop tid E pc := by
  have hall : (iprop(emp) : MtIPropFor Extra) ⊢
      iprop(∀ x : α, P x -∗ wpStop prog stop tid E pc) := by
    apply mtU_loeb
    apply forall_intro; intro x
    apply wand_intro_r
    exact h x
  intro x
  exact emp_sep.mpr.trans ((sep_mono hall .rfl).trans
    ((sep_mono (forall_elim x) .rfl).trans wand_app1))

/-! ## 1. Callee-Saved Register Preservation & Alignment Helper -/

/-- AAPCS64 callee-saved GPRs (`x19`–`x30`, including link register `x30`) and `sp` are preserved
    between `rb` and `rb'`. -/
@[expose] def PreservesCalleeRegs (rb rb' : MachineRegs) : Prop :=
  rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧
  rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧
  rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧
  rb'.sp = rb.sp

theorem PreservesCalleeRegs.refl (rb : MachineRegs) : PreservesCalleeRegs rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem PreservesCalleeRegs.trans {a b c : MachineRegs}
    (h1 : PreservesCalleeRegs a b) (h2 : PreservesCalleeRegs b c) :
    PreservesCalleeRegs a c := by
  rcases h1 with ⟨a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, asp⟩
  rcases h2 with ⟨b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, bsp⟩
  exact ⟨b19.trans a19, b20.trans a20, b21.trans a21, b22.trans a22, b23.trans a23,
    b24.trans a24, b25.trans a25, b26.trans a26, b27.trans a27, b28.trans a28,
    b29.trans a29, b30.trans a30, bsp.trans asp⟩

theorem PreservesCalleeRegs.x30_eq {a b : MachineRegs} (h : PreservesCalleeRegs a b) :
    b.x30 = a.x30 :=
  h.2.2.2.2.2.2.2.2.2.2.2.1

theorem PreservesCalleeRegs.sp_eq {a b : MachineRegs} (h : PreservesCalleeRegs a b) :
    b.sp = a.sp :=
  h.2.2.2.2.2.2.2.2.2.2.2.2

theorem PreservesCalleeRegs.x19_eq {a b : MachineRegs} (h : PreservesCalleeRegs a b) :
    b.x19 = a.x19 := h.1

theorem PreservesCalleeRegs.x20_eq {a b : MachineRegs} (h : PreservesCalleeRegs a b) :
    b.x20 = a.x20 := h.2.1

theorem PreservesCalleeRegs.x21_eq {a b : MachineRegs} (h : PreservesCalleeRegs a b) :
    b.x21 = a.x21 := h.2.2.1

theorem PreservesCalleeRegs.x22_eq {a b : MachineRegs} (h : PreservesCalleeRegs a b) :
    b.x22 = a.x22 := h.2.2.2.1

/-- Adding a 4-byte-aligned offset preserves 4-byte alignment modulo `2^64`. -/
theorem mod4_add {pc off : BitVec 64} (h1 : pc.toNat % 4 = 0) (h2 : off.toNat % 4 = 0) :
    (pc + off).toNat % 4 = 0 := by
  rw [BitVec.toNat_add]
  have hd : 4 ∣ 2 ^ 64 := by decide
  rw [Nat.mod_mod_of_dvd _ hd]
  omega

/-! ## 2. Abstract Reusable Lock Interface (`IsLock`) -/

/-- Abstract Iris specification of a position-independent AArch64 mutual-exclusion lock.
    - `acquireWords` and `releaseWords` are leaf subroutines taking the lock address `l` in `X0`
      and returning to `X30` via `RET`, preserving `PreservesCalleeRegs`.
    - `R` is an arbitrary `MtIPropFor Extra` (no `Timeless R` constraint).
    - `permit γ` is consumed by `acquire` and returned by `release` (`emp` for unbounded locks,
      or a reusable concurrency-bound token such as `ticketPermit γ 1` for 32-bit ticket locks).
    - `release_spec` holds for **both** `WpMode.tot` and `WpMode.div`. -/
structure IsLock {Extra : Nat → Iris.GFunctor} (Handle : Type) where
  isLock : AtomSep.MtIris.Namespace → Handle → BitVec 64 → MtIPropFor Extra → MtIPropFor Extra
  locked : Handle → MtIPropFor Extra
  permit : Handle → MtIPropFor Extra
  isLock_persistent : ∀ N γ l R, Persistent (isLock N γ l R)
  locked_timeless : ∀ γ, Timeless (locked γ)
  locked_exclusive : ∀ γ, iprop(locked γ ∗ locked γ) ⊢ (⌜False⌝ : MtIPropFor Extra)
  acquireWords : List (BitVec 32)
  releaseWords : List (BitVec 32)
  acquire_spec :
    ∀ {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
      {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : Handle}
      {l acqPc : BitVec 64} {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes},
      prog.threading = .multiThread →
      acqPc.toNat % 4 = 0 →
      N.mask ⊆ E →
      rb.x0 = l →
      iprop(codeWords acqPc acquireWords ∗ isLock N γ l R ∗ erasedTrace ∗
            regsOwnAt tid rb ∗ exclMonAt tid r ∗ permit γ ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
              regsOwnAt tid rb' -∗ exclMonAt tid none -∗ locked γ -∗ R -∗
              wpStop prog stop tid E rb.x30)) ⊢
        wpStop prog stop tid E acqPc
  release_spec :
    ∀ {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
      {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : Handle}
      {l relPc : BitVec 64} {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes},
      prog.threading = .multiThread →
      relPc.toNat % 4 = 0 →
      N.mask ⊆ E →
      rb.x0 = l →
      iprop(codeWords relPc releaseWords ∗ isLock N γ l R ∗ erasedTrace ∗
            regsOwnAt tid rb ∗ exclMonAt tid r ∗ locked γ ∗ R ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
              regsOwnAt tid rb' -∗ exclMonAt tid none -∗ permit γ -∗
              wpModeStop m prog stop tid E rb.x30)) ⊢
        wpModeStop m prog stop tid E relPc

instance instPersistentIsLock {Extra : Nat → Iris.GFunctor} {Handle : Type}
    (L : IsLock (Extra := Extra) Handle) (N : AtomSep.MtIris.Namespace) (γ : Handle) (l : BitVec 64)
    (R : MtIPropFor Extra) : Persistent (L.isLock N γ l R) :=
  L.isLock_persistent N γ l R

instance instTimelessIsLockLocked {Extra : Nat → Iris.GFunctor} {Handle : Type}
    (L : IsLock (Extra := Extra) Handle) (γ : Handle) : Timeless (L.locked γ) :=
  L.locked_timeless γ

namespace IsLock

section Derived

variable {Extra : Nat → Iris.GFunctor} {Handle : Type}

/-- Explicit-frame CPS helper for `IsLock.acquire_spec`. -/
theorem acquire_frame (L : IsLock (Extra := Extra) Handle)
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : Handle}
    {l acqPc : BitVec 64} {R P F : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread)
    (halign : acqPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = l)
    (hsplit : P ⊢ iprop(codeWords acqPc L.acquireWords ∗ L.isLock N γ l R ∗ erasedTrace ∗
                        regsOwnAt tid rb ∗ exclMonAt tid r ∗ L.permit γ ∗ F))
    (hcont : ∀ rb' : MachineRegs, PreservesCalleeRegs rb rb' →
      iprop(regsOwnAt tid rb' ∗ exclMonAt tid none ∗ L.locked γ ∗ R ∗ F) ⊢
        wpStop prog stop tid E rb.x30) :
    P ⊢ wpStop prog stop tid E acqPc := by
  refine hsplit.trans (Entails.trans ?_
    (L.acquire_spec (γ := γ) (R := R) (r := r) hthreads halign hsub hx0))
  refine sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl ?_)))))
  apply forall_intro; intro rb'
  apply wand_intro_l; apply mtU_sep_pure_elim_l; intro hpres
  apply wand_intro_r; apply wand_intro_r; apply wand_intro_r; apply wand_intro_r
  exact (entails_of_eq (by ac_rfl)).trans (hcont rb' hpres)

/-- Explicit-frame CPS helper for `IsLock.release_spec` (both `.tot` and `.div`). -/
theorem release_frame (L : IsLock (Extra := Extra) Handle)
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : Handle}
    {l relPc : BitVec 64} {R P F : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread)
    (halign : relPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = l)
    (hsplit : P ⊢ iprop(codeWords relPc L.releaseWords ∗ L.isLock N γ l R ∗ erasedTrace ∗
                        regsOwnAt tid rb ∗ exclMonAt tid r ∗ L.locked γ ∗ R ∗ F))
    (hcont : ∀ rb' : MachineRegs, PreservesCalleeRegs rb rb' →
      iprop(regsOwnAt tid rb' ∗ exclMonAt tid none ∗ L.permit γ ∗ F) ⊢
        wpModeStop m prog stop tid E rb.x30) :
    P ⊢ wpModeStop m prog stop tid E relPc := by
  refine hsplit.trans (Entails.trans ?_
    (L.release_spec (γ := γ) (R := R) (r := r) hthreads halign hsub hx0))
  refine sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl ?_))))))
  apply forall_intro; intro rb'
  apply wand_intro_l; apply mtU_sep_pure_elim_l; intro hpres
  apply wand_intro_r; apply wand_intro_r; apply wand_intro_r
  exact (entails_of_eq (by ac_rfl)).trans (hcont rb' hpres)

/-- Explicit-frame `.div` (`wpStop`) specialization of `IsLock.release_frame`. -/
theorem release_frame_div (L : IsLock (Extra := Extra) Handle)
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : Handle}
    {l relPc : BitVec 64} {R P F : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread)
    (halign : relPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = l)
    (hsplit : P ⊢ iprop(codeWords relPc L.releaseWords ∗ L.isLock N γ l R ∗ erasedTrace ∗
                        regsOwnAt tid rb ∗ exclMonAt tid r ∗ L.locked γ ∗ R ∗ F))
    (hcont : ∀ rb' : MachineRegs, PreservesCalleeRegs rb rb' →
      iprop(regsOwnAt tid rb' ∗ exclMonAt tid none ∗ L.permit γ ∗ F) ⊢
        wpStop prog stop tid E rb.x30) :
    P ⊢ wpStop prog stop tid E relPc := by
  have h := L.release_frame (m := .div) hthreads halign hsub hx0 hsplit (fun rb' hp => by
    rw [wpModeStop_div]; exact hcont rb' hp)
  rwa [wpModeStop_div] at h

end Derived

section Bare

variable {Extra : Nat → Iris.GFunctor} {Handle : Type}

/-- Direct bare `MtWpUnified.wpGen` acquire specification (works for any `IsLock`, including
    `llscSpinLock` and `lseSpinLock`). -/
theorem acquire_wpGen (L : IsLock (Extra := Extra) Handle)
    {prog : Arm64.Program} {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : Handle}
    {l acqPc : BitVec 64} {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread) (halign : acqPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E) (hx0 : rb.x0 = l) :
    iprop(codeWords acqPc L.acquireWords ∗ L.isLock N γ l R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ L.permit γ ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗ L.locked γ -∗ R -∗
            wpGen prog Φ_exit tid E rb.x30)) ⊢
      wpGen prog Φ_exit tid E acqPc := by
  rw [wpGen_eq]
  exact L.acquire_spec (stop := termStop Φ_exit) hthreads halign hsub hx0

/-- Direct bare `MtWpUnified.wp` acquire specification. -/
theorem acquire_wp (L : IsLock (Extra := Extra) Handle)
    {prog : Arm64.Program} {Φ : TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : Handle}
    {l acqPc : BitVec 64} {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread) (halign : acqPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E) (hx0 : rb.x0 = l) :
    iprop(codeWords acqPc L.acquireWords ∗ L.isLock N γ l R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ L.permit γ ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗ L.locked γ -∗ R -∗
            wp prog Φ tid E rb.x30)) ⊢
      wp prog Φ tid E acqPc := by
  simpa only [wp_eq] using L.acquire_wpGen (Φ_exit := fun _ t tr => Φ t tr)
    hthreads halign hsub hx0

/-- Direct bare `MtWpUnified.wpMode` release specification (both `.tot` and `.div`). -/
theorem release_wpMode (L : IsLock (Extra := Extra) Handle)
    {m : WpMode} {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : Handle}
    {l relPc : BitVec 64} {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread) (halign : relPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E) (hx0 : rb.x0 = l) :
    iprop(codeWords relPc L.releaseWords ∗ L.isLock N γ l R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ L.locked γ ∗ R ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗ L.permit γ -∗
            wpMode m prog Φ_exit tid E rb.x30)) ⊢
      wpMode m prog Φ_exit tid E relPc := by
  cases m with
  | tot =>
    simp only [wpMode_tot, twpGen_eq, ← wpModeStop_tot]
    exact L.release_spec (m := .tot) (stop := termStop Φ_exit) hthreads halign hsub hx0
  | div =>
    simp only [wpMode_div, wpGen_eq, ← wpModeStop_div]
    exact L.release_spec (m := .div) (stop := termStop Φ_exit) hthreads halign hsub hx0

/-- Direct bare `MtWpUnified.twpGen` (total-correctness) release specification. -/
theorem release_twpGen (L : IsLock (Extra := Extra) Handle)
    {prog : Arm64.Program} {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : Handle}
    {l relPc : BitVec 64} {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread) (halign : relPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E) (hx0 : rb.x0 = l) :
    iprop(codeWords relPc L.releaseWords ∗ L.isLock N γ l R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ L.locked γ ∗ R ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗ L.permit γ -∗
            twpGen prog Φ_exit tid E rb.x30)) ⊢
      twpGen prog Φ_exit tid E relPc := by
  simpa only [wpMode_tot] using L.release_wpMode (m := .tot) hthreads halign hsub hx0

/-- Direct bare `MtWpUnified.wp` release specification. -/
theorem release_wp (L : IsLock (Extra := Extra) Handle)
    {prog : Arm64.Program} {Φ : TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : Handle}
    {l relPc : BitVec 64} {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread) (halign : relPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E) (hx0 : rb.x0 = l) :
    iprop(codeWords relPc L.releaseWords ∗ L.isLock N γ l R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ L.locked γ ∗ R ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗ L.permit γ -∗
            wp prog Φ tid E rb.x30)) ⊢
      wp prog Φ tid E relPc := by
  simpa only [wpMode_div, wp_eq] using
    L.release_wpMode (m := .div) (Φ_exit := fun _ t tr => Φ t tr) hthreads halign hsub hx0

end Bare

end IsLock

/-! ## 3. Shared SpinLock Machine Code, Invariant, `newLock`, & `release` -/

/-- `STLR WZR, [X0]; RET` (shared by `spinLock_newLock` and `spinLock_release`). -/
@[expose] def spinLockReleaseWords : List (BitVec 32) :=
  [ 0x889ffc1f#32   -- +0: stlr wzr, [x0]
  , 0xd65f03c0#32 ] -- +4: ret

/-- `STLR WZR, [X0]; RET` lock initializer. -/
@[expose] def spinLockNewWords : List (BitVec 32) := spinLockReleaseWords

/-- LL/SC spinlock `acquire` (6 instructions, 24 bytes):
    `movz w2, #1; loop: ldaxr w1, [x0]; cbnz w1, loop; stlxr w3, w2, [x0]; cbnz w3, loop; ret`. -/
@[expose] def llscSpinLockAcquireWords : List (BitVec 32) :=
  [ 0x52800022#32   -- +0:  movz  w2, #1
  , 0x885ffc01#32   -- +4:  ldaxr w1, [x0]
  , 0x35ffffe1#32   -- +8:  cbnz  w1, #-4   (-> +4)
  , 0x8803fc02#32   -- +12: stlxr w3, w2, [x0]
  , 0x35ffffa3#32   -- +16: cbnz  w3, #-12  (-> +4)
  , 0xd65f03c0#32 ] -- +20: ret

/-- LSE spinlock `acquire` (5 instructions, 20 bytes):
    `movz w2, #1; loop: movz w1, #0; casal w1, w2, [x0]; cbnz w1, loop; ret`. -/
@[expose] def lseSpinLockAcquireWords : List (BitVec 32) :=
  [ 0x52800022#32   -- +0:  movz  w2, #1
  , 0x52800001#32   -- +4:  movz  w1, #0
  , 0x88e1fc02#32   -- +8:  casal w1, w2, [x0]
  , 0x35ffffc1#32   -- +12: cbnz  w1, #-8   (-> +4)
  , 0xd65f03c0#32 ] -- +16: ret

/-- Shared 2-state Iris spinlock invariant (`0` = unlocked, holding `R ∗ exclTok γ`;
    `1` = locked, holder owns `exclTok γ`). -/
def spinLockInv {Extra : Nat → Iris.GFunctor} [InConstG Extra ExclTokUR]
    (γ : GName) (l : BitVec 64) (R : MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(∃ b : Bool,
    ptsTo32 l (.own 1) (if b then 1#32 else 0#32) ∗
    (if b then (iprop(emp) : MtIPropFor Extra) else iprop(R ∗ exclTok γ)))

/-- Persistent spinlock predicate for both `llscSpinLock` and `lseSpinLock`. -/
def isSpinLock {Extra : Nat → Iris.GFunctor} [InConstG Extra ExclTokUR]
    (N : AtomSep.MtIris.Namespace) (γ : GName) (l : BitVec 64) (R : MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(⌜l.toNat % 4 = 0⌝ ∗ inv N.mask (spinLockInv γ l R))

/-- Exclusive lock-holder token for both `llscSpinLock` and `lseSpinLock`. -/
def spinLocked {Extra : Nat → Iris.GFunctor} [InConstG Extra ExclTokUR]
    (γ : GName) : MtIPropFor Extra :=
  exclTok γ

section SpinLockProofs

variable {Extra : Nat → Iris.GFunctor} [InConstG Extra ExclTokUR]

instance instPersistentIsSpinLock (N : AtomSep.MtIris.Namespace) (γ : GName) (l : BitVec 64)
    (R : MtIPropFor Extra) : Persistent (isSpinLock N γ l R) := by
  unfold isSpinLock; infer_instance

instance instTimelessSpinLocked (γ : GName) : Timeless (spinLocked (Extra := Extra) γ) := by
  unfold spinLocked; infer_instance

theorem spinLocked_exclusive (γ : GName) :
    iprop(spinLocked (Extra := Extra) γ ∗ spinLocked γ) ⊢ ⌜False⌝ :=
  exclTok_exclusive γ

private theorem spinLockInv_locked (γ : GName) (l : BitVec 64) (R : MtIPropFor Extra) :
    ptsTo32 (Extra := Extra) l (.own 1) 1#32 ⊢ spinLockInv γ l R := by
  unfold spinLockInv
  exact (sep_emp.mpr).trans (exists_intro (Ψ := fun b : Bool =>
    iprop(ptsTo32 l (.own 1) (if b then 1#32 else 0#32) ∗
      (if b then (iprop(emp) : MtIPropFor Extra) else iprop(R ∗ exclTok γ)))) true)

private theorem spinLockInv_unlocked (γ : GName) (l : BitVec 64) (R : MtIPropFor Extra) :
    iprop(ptsTo32 (Extra := Extra) l (.own 1) 0#32 ∗ R ∗ exclTok γ) ⊢ spinLockInv γ l R := by
  unfold spinLockInv
  exact exists_intro (Ψ := fun b : Bool =>
    iprop(ptsTo32 l (.own 1) (if b then 1#32 else 0#32) ∗
      (if b then (iprop(emp) : MtIPropFor Extra) else iprop(R ∗ exclTok γ)))) false

/-- Ghost allocation of a spinlock invariant from an already-zeroed 4-byte-aligned word. -/
theorem spinLock_alloc (N : AtomSep.MtIris.Namespace) (E : CoPset) {l : BitVec 64} (R : MtIPropFor Extra)
    (hl : l.toNat % 4 = 0) :
    iprop(ptsTo32 (Extra := Extra) l (.own 1) 0#32 ∗ R) ⊢
      |={E, E}=> iprop(∃ γ : GName, isSpinLock N γ l R) := by
  refine fupd_step (exclTok_alloc_fupd (Extra := Extra) E) emp_sep.mpr ?_
  refine sep_exists_elim_l fun γ => ?_
  refine fupd_step (later_intro.trans (inv_alloc_ns (Extra := Extra) N E (spinLockInv γ l R)))
    (R := iprop(emp))
    ((entails_of_eq (by ac_rfl)).trans ((spinLockInv_unlocked γ l R).trans sep_emp.mpr)) ?_
  refine Entails.trans ?_ AtomSep.MtIris.fupd_intro
  refine sep_drop_r.trans ?_
  refine Entails.trans ?_ (exists_intro (Ψ := fun γ : GName => isSpinLock N γ l R) γ)
  unfold isSpinLock
  exact mtU_sep_pure_intro_l hl .rfl

/-- Specification of `spinLockNewWords` (`STLR WZR, [X0]; RET`): initializes `l` to `0`, allocates
    `isSpinLock N γ l R`, and returns to `rb.x30` in either `WpMode` (`.tot` or `.div`). -/
theorem spinLock_newLock {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {l newPc : BitVec 64} {old : BitVec 32}
    {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (halign : newPc.toNat % 4 = 0)
    (hl : l.toNat % 4 = 0)
    (hx0 : rb.x0 = l) :
    iprop(codeWords newPc spinLockNewWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo32 l (.own 1) old ∗ R ∗
          (∀ γ : GName, isSpinLock N γ l R -∗ regsOwnAt tid rb -∗ exclMonAt tid none -∗
            wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E newPc := by
  let K : MtIPropFor Extra :=
    iprop(∀ γ : GName, isSpinLock N γ l R -∗ regsOwnAt tid rb -∗ exclMonAt tid none -∗
      wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWords newPc spinLockNewWords ∗ erasedTrace ∗
    regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo32 l (.own 1) old ∗ R ∗ K) ⊢ _
  refine wpModeStop_step_run
    (R := iprop(codeWords newPc spinLockNewWords ∗ erasedTrace ∗ R ∗ K))
    (wpOneStep_stlr32 (word := 0x889ffc1f#32) (old := old)
      (rn := .gpr 0#5) (rt := .xzr) (r := r)
      halign (by decide) (by decide) hx0 hl)
    ((sep_mono (codeWords_dup_lookup 0 rfl newPc (by bv_omega))
      (sep_mono (dup_pers (erasedTrace (Extra := Extra))) .rfl)).trans
      (entails_of_eq (by ac_rfl))) ?_
  have hz : (rb.readReg64 .xzr).truncate 32 = 0#32 := rfl
  rw [hz]
  refine wpModeStop_fupd_step (spinLock_alloc (Extra := Extra) N E R hl)
    (R := iprop(codeWords newPc spinLockNewWords ∗ erasedTrace ∗
      regsOwnAt tid rb ∗ exclMonAt tid none ∗ K))
    (entails_of_eq (by ac_rfl)) ?_
  refine sep_exists_elim_l fun γ => ?_
  refine wpModeStop_step_run
    (R := iprop(isSpinLock N γ l R ∗ exclMonAt tid none ∗ K))
    (wpOneStep_evalPureWord (rb := rb) (pc' := rb.x30) (rb' := rb)
      (mod4_add halign (by decide)) rfl)
    ((sep_mono .rfl (sep_mono (codeWords_lookup (pc := newPc) (ws := spinLockNewWords) 1 rfl
      (by bv_omega : newPc + 4#64 = newPc + BitVec.ofNat 64 (4 * 1))) .rfl)).trans
      (entails_of_eq (by ac_rfl))) ?_
  exact ((entails_of_eq (by ac_rfl : _ = iprop(K ∗ isSpinLock N γ l R ∗ regsOwnAt tid rb ∗ exclMonAt tid none))).trans
    ((sep_mono (forall_elim γ) .rfl).trans wand_app3))

/-- Specification of `spinLockReleaseWords` (`STLR WZR, [X0]; RET`) for any `m : WpMode`
    (`.tot` or `.div`) and any (possibly non-timeless) `R`. -/
theorem spinLock_release {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {l relPc : BitVec 64} {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (halign : relPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = l) :
    iprop(codeWords relPc spinLockReleaseWords ∗ isSpinLock N γ l R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ spinLocked γ ∗ R ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗ wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E relPc := by
  let K : MtIPropFor Extra :=
    iprop(regsOwnAt tid rb -∗ exclMonAt tid none -∗ wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWords relPc spinLockReleaseWords ∗ isSpinLock N γ l R ∗ erasedTrace ∗
    regsOwnAt tid rb ∗ exclMonAt tid r ∗ spinLocked γ ∗ R ∗ K) ⊢ _
  unfold isSpinLock spinLocked
  refine pure_elim_2nd fun hl => ?_
  refine wpModeStop_step_inv hsub
    (R := iprop(codeWords relPc spinLockReleaseWords ∗ erasedTrace ∗
      regsOwnAt tid rb ∗ exclMonAt tid r ∗ exclTok γ ∗ R ∗ K))
    (entails_of_eq (by ac_rfl)) ?_
  unfold spinLockInv
  refine (sep_mono later_exists.mpr .rfl).trans (sep_exists_elim_l fun b => ?_)
  refine (sep_mono later_sep_alias.mp .rfl).trans ?_
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine (sep_mono (sep_mono .rfl later_sep_alias.mp) .rfl).trans ?_
    refine wpOneStepModeStop_timeless_step (A := exclTok (Extra := Extra) γ)
      (R := iprop(▷ ptsTo32 l (.own 1) 0#32 ∗ ▷ R ∗
        codeWords relPc spinLockReleaseWords ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗ exclTok γ ∗ R ∗ K))
      (entails_of_eq (by ac_rfl)) ?_
    refine (entails_of_eq (by ac_rfl : _ = iprop((exclTok γ ∗ exclTok γ) ∗
      (▷ ptsTo32 l (.own 1) 0#32 ∗ ▷ R ∗
        codeWords relPc spinLockReleaseWords ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗ R ∗ K)))).trans ?_
    exact (sep_mono (exclTok_exclusive (Extra := Extra) γ) .rfl).trans
      (mtU_sep_pure_elim_l False.elim)
  | true =>
    simp only [↓reduceIte]
    refine wpOneStepModeStop_timeless_step (A := ptsTo32 (Extra := Extra) l (.own 1) 1#32)
      (R := iprop(▷ (emp : MtIPropFor Extra) ∗
        codeWords relPc spinLockReleaseWords ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗ exclTok γ ∗ R ∗ K))
      (entails_of_eq (by ac_rfl)) ?_
    refine wpOneStepModeStop_mode_run_of_tot
      (R := iprop(▷ (emp : MtIPropFor Extra) ∗ codeWords relPc spinLockReleaseWords ∗
        erasedTrace ∗ exclTok γ ∗ R ∗ K))
      (wpOneStep_stlr32 (word := 0x889ffc1f#32) (old := 1#32)
        (rn := .gpr 0#5) (rt := .xzr) (r := r)
        halign (by decide) (by decide) hx0 hl)
      ((entails_of_eq (by ac_rfl : _ = iprop(codeWords relPc spinLockReleaseWords ∗ erasedTrace ∗
        ptsTo32 l (.own 1) 1#32 ∗ ▷ (emp : MtIPropFor Extra) ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗ exclTok γ ∗ R ∗ K))).trans
        ((sep_mono (codeWords_dup_lookup 0 rfl relPc (by bv_omega))
          (sep_mono (dup_pers (erasedTrace (Extra := Extra))) .rfl)).trans
          (entails_of_eq (by ac_rfl)))) ?_
    have hz : (rb.readReg64 .xzr).truncate 32 = 0#32 := rfl
    rw [hz, threadContOf_runnable]
    refine Entails.trans ?_ AtomSep.MtIris.fupd_intro
    have hclose : iprop(ptsTo32 (Extra := Extra) l (.own 1) 0#32 ∗ R ∗ exclTok γ) ⊢
        iprop(▷ (∃ b : Bool, ptsTo32 l (.own 1) (if b then 1#32 else 0#32) ∗
          (if b then (iprop(emp) : MtIPropFor Extra) else iprop(R ∗ exclTok γ)))) :=
      (spinLockInv_unlocked γ l R).trans later_intro
    refine (entails_of_eq (by ac_rfl : _ =
      iprop((ptsTo32 l (.own 1) 0#32 ∗ R ∗ exclTok γ) ∗
        (codeWords relPc spinLockReleaseWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid none ∗ K ∗ ▷ (emp : MtIPropFor Extra))))).trans
      (sep_mono hclose ?_)
    refine wpModeStop_step_run
      (R := iprop(exclMonAt tid none ∗ K ∗ ▷ (emp : MtIPropFor Extra)))
      (wpOneStep_evalPureWord (rb := rb) (pc' := rb.x30) (rb' := rb)
        (mod4_add halign (by decide)) rfl)
      ((sep_mono (codeWords_lookup (pc := relPc) (ws := spinLockReleaseWords) 1 rfl
        (by bv_omega : relPc + 4#64 = relPc + BitVec.ofNat 64 (4 * 1))) .rfl).trans
        (entails_of_eq (by ac_rfl))) ?_
    exact (entails_of_eq (by ac_rfl : _ =
      iprop((K ∗ regsOwnAt tid rb ∗ exclMonAt tid none) ∗ ▷ (emp : MtIPropFor Extra)))).trans
      (sep_drop_r.trans wand_app2)

/-! ## 4. LL/SC (`LDAXR`/`STLXR` + `STLR`) SpinLock -/

private theorem eval_movz_w2_1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52800022#32 rb =
      some (pc + 4#64, { rb with x2 := 1#64 }) := rfl

private theorem eval_movz_w1_0 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52800001#32 rb =
      some (pc + 4#64, { rb with x1 := 0#64 }) := rfl

private theorem writeReg_w32_x1_0 (rb : MachineRegs) :
    rb.writeReg .W32 (.gpr 1#5) ((0#32).zeroExtend 64) = { rb with x1 := 0#64 } := rfl

private theorem writeReg_w32_x1_1 (rb : MachineRegs) :
    rb.writeReg .W32 (.gpr 1#5) ((1#32).zeroExtend 64) = { rb with x1 := 1#64 } := rfl

private theorem writeReg_w32_x3_0 (rb : MachineRegs) :
    rb.writeReg .W32 (.gpr 3#5) 0#64 = { rb with x3 := 0#64 } := rfl

private theorem writeReg_w32_x3_1 (rb : MachineRegs) :
    rb.writeReg .W32 (.gpr 3#5) 1#64 = { rb with x3 := 1#64 } := rfl

private theorem preserves_x1 {rb rb' : MachineRegs} (h : PreservesCalleeRegs rb rb')
    (v : BitVec 64) : PreservesCalleeRegs rb { rb' with x1 := v } := h

private theorem preserves_x2 {rb rb' : MachineRegs} (h : PreservesCalleeRegs rb rb')
    (v : BitVec 64) : PreservesCalleeRegs rb { rb' with x2 := v } := h

private theorem preserves_x3 {rb rb' : MachineRegs} (h : PreservesCalleeRegs rb rb')
    (v : BitVec 64) : PreservesCalleeRegs rb { rb' with x3 := v } := h

/-- Specification of the LL/SC (`LDAXR`/`STLXR`) spinlock `acquire` subroutine over native
    Slot-13 `exclMonAt`, supporting arbitrary (possibly non-timeless) `R`. -/
theorem llscSpinLock_acquire
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {l acqPc : BitVec 64} {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (halign : acqPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = l) :
    iprop(codeWords acqPc llscSpinLockAcquireWords ∗ isSpinLock N γ l R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗ spinLocked γ -∗ R -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E acqPc := by
  let CW : MtIPropFor Extra := codeWords acqPc llscSpinLockAcquireWords
  let IV : MtIPropFor Extra := inv N.mask (spinLockInv γ l R)
  let K : MtIPropFor Extra :=
    iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗ spinLocked γ -∗ R -∗
      wpStop prog stop tid E rb.x30)
  unfold isSpinLock
  change iprop(CW ∗ (⌜l.toNat % 4 = 0⌝ ∗ IV) ∗ erasedTrace ∗
    regsOwnAt tid rb ∗ exclMonAt tid r ∗ K) ⊢ _
  refine pure_elim_2nd fun hl => ?_
  -- +0: movz w2, #1 (also mints initial £ 1 for the loop)
  refine wpStop_step_run_lc
    (R := iprop(CW ∗ IV ∗ erasedTrace ∗ exclMonAt tid r ∗ K))
    (wpOneStep_evalPureWord halign (eval_movz_w2_1 acqPc rb))
    ((sep_mono (codeWords_dup_lookup 0 rfl acqPc (by bv_omega))
      (sep_mono .rfl (sep_mono (dup_pers (erasedTrace (Extra := Extra))) .rfl))).trans
      (entails_of_eq (by dsimp only [CW]; ac_rfl))) ?_
  -- Löb induction at loop header `acqPc + 4`
  let loopP : MachineRegs × ExclRes → MtIPropFor Extra := fun st =>
    iprop(⌜st.1.x0 = l ∧ st.1.x2 = 1#64 ∧ PreservesCalleeRegs rb st.1⌝ ∗
          CW ∗ IV ∗ erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗
          regsOwnAt tid st.1 ∗ exclMonAt tid st.2 ∗ K)
  let IH : MtIPropFor Extra :=
    iprop(∀ y : MachineRegs × ExclRes, loopP y -∗ wpStop prog stop tid E (acqPc + 4#64))
  have hloop : ∀ st, loopP st ⊢ wpStop prog stop tid E (acqPc + 4#64) := by
    refine wpStop_loeb_at (P := loopP) fun ⟨rb', r'⟩ => ?_
    change iprop(▷ IH ∗ (⌜rb'.x0 = l ∧ rb'.x2 = 1#64 ∧ PreservesCalleeRegs rb rb'⌝ ∗
      CW ∗ IV ∗ erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗
      regsOwnAt tid rb' ∗ exclMonAt tid r' ∗ K)) ⊢ _
    refine pure_elim_r fun ⟨hx0', hx2', hpres⟩ => ?_
    -- +4: ldaxr w1, [x0] (opens invariant with £ 1, strips ▷ from IH, mints fresh £ 1)
    refine wpStop_step_inv_lc (I := spinLockInv γ l R) hsub
      (R := iprop(▷ IH ∗ CW ∗ IV ∗ erasedTrace ∗ regsOwnAt tid rb' ∗ exclMonAt tid r' ∗ K))
      ((entails_of_eq (by ac_rfl : _ =
        iprop(IV ∗ ▷ IH ∗ CW ∗ erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗
          regsOwnAt tid rb' ∗ exclMonAt tid r' ∗ K))).trans
        ((sep_mono (dup_pers IV) .rfl).trans (entails_of_eq (by dsimp only [IV]; ac_rfl)))) ?_
    unfold spinLockInv
    refine sep_exists_elim_l fun b => ?_
    refine wpOneStepModeStop_div_run_later_of_tot
      (L := IH)
      (R := iprop((if b then (iprop(emp) : MtIPropFor Extra) else iprop(R ∗ exclTok γ)) ∗
        CW ∗ IV ∗ erasedTrace ∗ K))
      (wpOneStep_ldxr32 (Extra := Extra) (word := 0x885ffc01#32)
        (v := if b then 1#32 else 0#32)
        (acq := true) (rn := .gpr 0#5) (rt := .gpr 1#5) (dq := .own 1)
        (r := r') (mod4_add halign (by decide)) (by decide) (by decide) hx0' hl)
      ((entails_of_eq (by ac_rfl : _ =
        iprop(CW ∗ erasedTrace ∗ ptsTo32 l (.own 1) (if b then 1#32 else 0#32) ∗
          (if b then (iprop(emp) : MtIPropFor Extra) else iprop(R ∗ exclTok γ)) ∗
          ▷ IH ∗ IV ∗ regsOwnAt tid rb' ∗ exclMonAt tid r' ∗ K))).trans
        ((sep_mono (codeWords_dup_lookup 1 rfl (acqPc + 4#64) (by bv_omega))
          (sep_mono (dup_pers (erasedTrace (Extra := Extra))) .rfl)).trans
          (entails_of_eq (by dsimp only [CW]; ac_rfl)))) ?_
    rw [threadContOf_runnable]
    refine Entails.trans ?_ AtomSep.MtIris.fupd_intro
    cases b with
    | true =>
      simp only [↓reduceIte, writeReg_w32_x1_1]
      refine (entails_of_eq (by ac_rfl : _ =
        iprop(ptsTo32 l (.own 1) 1#32 ∗
          ((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb' with x1 := 1#64 } ∗
            exclMonAt tid (some (l, leBytes32 1#32)) ∗ IH ∗ emp ∗ CW ∗ IV ∗ erasedTrace ∗ K)))).trans
        (sep_mono (spinLockInv_locked (Extra := Extra) γ l R) ?_)
      -- +8: cbnz w1, #-4 (taken -> +4)
      refine wpStop_congr_pc (by bv_omega : acqPc + 4#64 + 4#64 = acqPc + 8#64) ?_
      refine wpStop_step_run_lc
        (R := iprop((£ 1 : MtIPropFor Extra) ∗ exclMonAt tid (some (l, leBytes32 1#32)) ∗
          IH ∗ emp ∗ CW ∗ IV ∗ erasedTrace ∗ K))
        (wpOneStep_evalPureWord (rb := { rb' with x1 := 1#64 })
          (pc' := acqPc + 8#64 + (-4#64)) (rb' := { rb' with x1 := 1#64 })
          (mod4_add halign (by decide)) rfl)
        ((entails_of_eq (by ac_rfl : _ =
          iprop(CW ∗ erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗
            regsOwnAt tid { rb' with x1 := 1#64 } ∗
            exclMonAt tid (some (l, leBytes32 1#32)) ∗ IH ∗ emp ∗ IV ∗ K))).trans
          ((sep_mono (codeWords_dup_lookup 2 rfl (acqPc + 8#64) (by bv_omega))
            (sep_mono (dup_pers (erasedTrace (Extra := Extra))) .rfl)).trans
            (entails_of_eq (by dsimp only [CW]; ac_rfl)))) ?_
      refine wpStop_congr_pc (by bv_omega : acqPc + 8#64 + (-4#64) = acqPc + 4#64) ?_
      have hst' : ({ rb' with x1 := 1#64 } : MachineRegs).x0 = l ∧
          ({ rb' with x1 := 1#64 } : MachineRegs).x2 = 1#64 ∧
          PreservesCalleeRegs rb { rb' with x1 := 1#64 } := ⟨hx0', hx2', preserves_x1 hpres _⟩
      refine (entails_of_eq (by ac_rfl : _ =
        iprop(IH ∗ (CW ∗ IV ∗ erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗
          regsOwnAt tid { rb' with x1 := 1#64 } ∗
          exclMonAt tid (some (l, leBytes32 1#32)) ∗ K) ∗
          ((£ 1 : MtIPropFor Extra) ∗ emp)))).trans ?_
      refine (sep_mono (forall_elim ({ rb' with x1 := 1#64 }, some (l, leBytes32 1#32)))
        (sep_drop_r.trans (mtU_sep_pure_intro_l hst' .rfl))).trans wand_app1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, writeReg_w32_x1_0]
      refine (entails_of_eq (by ac_rfl : _ =
        iprop((ptsTo32 l (.own 1) 0#32 ∗ R ∗ exclTok γ) ∗
          ((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb' with x1 := 0#64 } ∗
            exclMonAt tid (some (l, leBytes32 0#32)) ∗ IH ∗ CW ∗ IV ∗ erasedTrace ∗ K)))).trans
        (sep_mono (spinLockInv_unlocked (Extra := Extra) γ l R) ?_)
      -- +8: cbnz w1, #-4 (not taken -> +12)
      refine wpStop_congr_pc (by bv_omega : acqPc + 4#64 + 4#64 = acqPc + 8#64) ?_
      refine wpStop_step_run_lc
        (R := iprop((£ 1 : MtIPropFor Extra) ∗ exclMonAt tid (some (l, leBytes32 0#32)) ∗
          IH ∗ CW ∗ IV ∗ erasedTrace ∗ K))
        (wpOneStep_evalPureWord (rb := { rb' with x1 := 0#64 })
          (pc' := acqPc + 8#64 + 4#64) (rb' := { rb' with x1 := 0#64 })
          (mod4_add halign (by decide)) rfl)
        ((entails_of_eq (by ac_rfl : _ =
          iprop(CW ∗ erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗
            regsOwnAt tid { rb' with x1 := 0#64 } ∗
            exclMonAt tid (some (l, leBytes32 0#32)) ∗ IH ∗ IV ∗ K))).trans
          ((sep_mono (codeWords_dup_lookup 2 rfl (acqPc + 8#64) (by bv_omega))
            (sep_mono (dup_pers (erasedTrace (Extra := Extra))) .rfl)).trans
            (entails_of_eq (by dsimp only [CW]; ac_rfl)))) ?_
      refine wpStop_congr_pc (by bv_omega : acqPc + 8#64 + 4#64 = acqPc + 12#64) ?_
      -- +12: stlxr w3, w2, [x0] (opens invariant with £ 1)
      let rb1 : MachineRegs := { rb' with x1 := 0#64 }
      refine wpStop_step_inv_lc (I := spinLockInv γ l R) hsub
        (R := iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb1 ∗
          exclMonAt tid (some (l, leBytes32 0#32)) ∗ IH ∗ CW ∗ IV ∗ erasedTrace ∗ K))
        ((entails_of_eq (by ac_rfl : _ =
          iprop(IV ∗ (£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra) ∗
            regsOwnAt tid rb1 ∗ exclMonAt tid (some (l, leBytes32 0#32)) ∗
            IH ∗ CW ∗ erasedTrace ∗ K))).trans
          ((sep_mono (dup_pers IV) .rfl).trans (entails_of_eq (by dsimp only [IV]; ac_rfl)))) ?_
      refine sep_exists_elim_l fun b' => ?_
      refine wpOneStepModeStop_div_run_of_tot
        (R := iprop((if b' then (iprop(emp) : MtIPropFor Extra) else iprop(R ∗ exclTok γ)) ∗
          (£ 1 : MtIPropFor Extra) ∗ IH ∗ CW ∗ IV ∗ erasedTrace ∗ K))
        (wpOneStep_stxr32 (Extra := Extra) (word := 0x8803fc02#32) (expected := 0#32)
          (cur := if b' then 1#32 else 0#32) (rel := true)
          (rs := .gpr 3#5) (rn := .gpr 0#5) (rt := .gpr 2#5) (rb := rb1)
          (mod4_add halign (by decide)) (by decide) (by decide) hx0' hl)
        ((entails_of_eq (by ac_rfl : _ =
          iprop(CW ∗ erasedTrace ∗ ptsTo32 l (.own 1) (if b' then 1#32 else 0#32) ∗
            (if b' then (iprop(emp) : MtIPropFor Extra) else iprop(R ∗ exclTok γ)) ∗
            (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb1 ∗
            exclMonAt tid (some (l, leBytes32 0#32)) ∗ IH ∗ IV ∗ K))).trans
          ((sep_mono (codeWords_dup_lookup 3 rfl (acqPc + 12#64) (by bv_omega))
            (sep_mono (dup_pers (erasedTrace (Extra := Extra))) .rfl)).trans
            (entails_of_eq (by dsimp only [CW]; ac_rfl)))) ?_
      rw [threadContOf_runnable]
      have hw2 : (rb1.readReg64 (.gpr 2#5)).truncate 32 = 1#32 := by
        change rb'.x2.truncate 32 = 1#32; rw [hx2']; rfl
      rw [hw2, writeReg_w32_x3_0, writeReg_w32_x3_1]
      refine Entails.trans ?_ AtomSep.MtIris.fupd_intro
      let FrameStxr : MtIPropFor Extra :=
        iprop((£ 1 : MtIPropFor Extra) ∗ exclMonAt tid none ∗
          (if b' then (iprop(emp) : MtIPropFor Extra) else iprop(R ∗ exclTok γ)) ∗
          (£ 1 : MtIPropFor Extra) ∗ IH ∗ CW ∗ IV ∗ erasedTrace ∗ K)
      refine (entails_of_eq (by dsimp only [FrameStxr]; ac_rfl : _ =
        iprop(((⌜(if b' then 1#32 else 0#32) = 0#32⌝ ∗ regsOwnAt tid { rb1 with x3 := 0#64 } ∗
                ptsTo32 l (.own 1) 1#32) ∨
              (regsOwnAt tid { rb1 with x3 := 1#64 } ∗
                ptsTo32 l (.own 1) (if b' then 1#32 else 0#32))) ∗ FrameStxr))).trans
        (sep_or_elim_l ?_ ?_)
      · -- STLXR committed: `cur = 0#32` forces `b' = false`!
        refine (entails_of_eq (by ac_rfl : _ =
          iprop(⌜(if b' then 1#32 else 0#32) = 0#32⌝ ∗
            (regsOwnAt tid { rb1 with x3 := 0#64 } ∗ ptsTo32 l (.own 1) 1#32 ∗ FrameStxr)))).trans
          (mtU_sep_pure_elim_l fun hcur => ?_)
        cases b' with
        | true => simp at hcur
        | false =>
          dsimp only [FrameStxr]
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine (entails_of_eq (by ac_rfl : _ =
            iprop(ptsTo32 l (.own 1) 1#32 ∗
              (regsOwnAt tid { rb1 with x3 := 0#64 } ∗ exclMonAt tid none ∗
                R ∗ exclTok γ ∗ CW ∗ erasedTrace ∗ K ∗
                ((£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra) ∗ IH ∗ IV))))).trans
            (sep_mono (spinLockInv_locked (Extra := Extra) γ l R) ?_)
          -- +16: cbnz w3, #-12 (not taken -> +20)
          refine wpStop_congr_pc (by bv_omega : acqPc + 12#64 + 4#64 = acqPc + 16#64) ?_
          refine wpStop_step_run_lc
            (R := iprop(exclMonAt tid none ∗ R ∗ exclTok γ ∗ CW ∗ erasedTrace ∗ K ∗
              ((£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra) ∗ IH ∗ IV)))
            (wpOneStep_evalPureWord (rb := { rb1 with x3 := 0#64 })
              (pc' := acqPc + 16#64 + 4#64) (rb' := { rb1 with x3 := 0#64 })
              (mod4_add halign (by decide)) rfl)
            ((entails_of_eq (by ac_rfl : _ =
              iprop(CW ∗ erasedTrace ∗ regsOwnAt tid { rb1 with x3 := 0#64 } ∗
                exclMonAt tid none ∗ R ∗ exclTok γ ∗ K ∗
                ((£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra) ∗ IH ∗ IV)))).trans
              ((sep_mono (codeWords_dup_lookup 4 rfl (acqPc + 16#64) (by bv_omega))
                (sep_mono (dup_pers (erasedTrace (Extra := Extra))) .rfl)).trans
                (entails_of_eq (by dsimp only [CW]; ac_rfl)))) ?_
          refine wpStop_congr_pc (by bv_omega : acqPc + 16#64 + 4#64 = acqPc + 20#64) ?_
          -- +20: ret
          have hpres_f : PreservesCalleeRegs rb { rb1 with x3 := 0#64 } :=
            preserves_x3 (preserves_x1 hpres _) _
          refine wpStop_step_run_lc
            (R := iprop((£ 1 : MtIPropFor Extra) ∗ exclMonAt tid none ∗ R ∗ exclTok γ ∗ K ∗
              ((£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra) ∗ IH ∗ IV)))
            (wpOneStep_evalPureWord (word := 0xd65f03c0#32)
              (rb := { rb1 with x3 := 0#64 })
              (pc' := rb.x30) (rb' := { rb1 with x3 := 0#64 })
              (mod4_add halign (by decide))
              (by change some (rb'.x30, _) = some (rb.x30, _); rw [hpres.x30_eq]))
            ((entails_of_eq (by ac_rfl : _ =
              iprop(CW ∗ erasedTrace ∗ regsOwnAt tid { rb1 with x3 := 0#64 } ∗
                (£ 1 : MtIPropFor Extra) ∗ exclMonAt tid none ∗ R ∗ exclTok γ ∗ K ∗
                ((£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra) ∗ IH ∗ IV)))).trans
              ((sep_mono (codeWords_lookup (pc := acqPc) (ws := llscSpinLockAcquireWords) 5 rfl
                (by bv_omega : acqPc + 20#64 = acqPc + BitVec.ofNat 64 (4 * 5))) .rfl).trans
                (entails_of_eq (by ac_rfl)))) ?_
          dsimp only [K]
          unfold spinLocked
          refine (entails_of_eq (by ac_rfl : _ =
            iprop((∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
                regsOwnAt tid rb' -∗ exclMonAt tid none -∗ exclTok γ -∗ R -∗
                wpStop prog stop tid E rb.x30) ∗
              (regsOwnAt tid { rb1 with x3 := 0#64 } ∗ exclMonAt tid none ∗ exclTok γ ∗ R) ∗
              ((£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra) ∗
                ((£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra) ∗ IH ∗ IV))))).trans ?_
          refine (sep_mono (forall_elim { rb1 with x3 := 0#64 })
            (sep_drop_r.trans (mtU_sep_pure_intro_l hpres_f .rfl))).trans wand_app5
      · -- STLXR failed (invalidated or spurious): close invariant unchanged and retry
        dsimp only [FrameStxr]
        have hclose : iprop(ptsTo32 (Extra := Extra) l (.own 1) (if b' then 1#32 else 0#32) ∗
            (if b' then (iprop(emp) : MtIPropFor Extra) else iprop(R ∗ exclTok γ))) ⊢
            spinLockInv γ l R := by
          unfold spinLockInv
          exact exists_intro (Ψ := fun b : Bool =>
            iprop(ptsTo32 l (.own 1) (if b then 1#32 else 0#32) ∗
              (if b then (iprop(emp) : MtIPropFor Extra) else iprop(R ∗ exclTok γ)))) b'
        refine (entails_of_eq (by ac_rfl : _ =
          iprop((ptsTo32 l (.own 1) (if b' then 1#32 else 0#32) ∗
              (if b' then (iprop(emp) : MtIPropFor Extra) else iprop(R ∗ exclTok γ))) ∗
            (regsOwnAt tid { rb1 with x3 := 1#64 } ∗ (£ 1 : MtIPropFor Extra) ∗
              exclMonAt tid none ∗ (£ 1 : MtIPropFor Extra) ∗ IH ∗ CW ∗ IV ∗ erasedTrace ∗ K)))).trans
          (sep_mono hclose ?_)
        -- +16: cbnz w3, #-12 (taken -> +4)
        refine wpStop_congr_pc (by bv_omega : acqPc + 12#64 + 4#64 = acqPc + 16#64) ?_
        refine wpStop_step_run_lc
          (R := iprop((£ 1 : MtIPropFor Extra) ∗ exclMonAt tid none ∗
            (£ 1 : MtIPropFor Extra) ∗ IH ∗ CW ∗ IV ∗ erasedTrace ∗ K))
          (wpOneStep_evalPureWord (rb := { rb1 with x3 := 1#64 })
            (pc' := acqPc + 16#64 + (-12#64)) (rb' := { rb1 with x3 := 1#64 })
            (mod4_add halign (by decide)) rfl)
          ((entails_of_eq (by ac_rfl : _ =
            iprop(CW ∗ erasedTrace ∗ regsOwnAt tid { rb1 with x3 := 1#64 } ∗
              (£ 1 : MtIPropFor Extra) ∗ exclMonAt tid none ∗
              (£ 1 : MtIPropFor Extra) ∗ IH ∗ IV ∗ K))).trans
            ((sep_mono (codeWords_dup_lookup 4 rfl (acqPc + 16#64) (by bv_omega))
              (sep_mono (dup_pers (erasedTrace (Extra := Extra))) .rfl)).trans
              (entails_of_eq (by dsimp only [CW]; ac_rfl)))) ?_
        refine wpStop_congr_pc (by bv_omega : acqPc + 16#64 + (-12#64) = acqPc + 4#64) ?_
        have hst' : ({ rb1 with x3 := 1#64 } : MachineRegs).x0 = l ∧
            ({ rb1 with x3 := 1#64 } : MachineRegs).x2 = 1#64 ∧
            PreservesCalleeRegs rb { rb1 with x3 := 1#64 } :=
          ⟨hx0', hx2', preserves_x3 (preserves_x1 hpres _) _⟩
        refine (entails_of_eq (by ac_rfl : _ =
          iprop(IH ∗ (CW ∗ IV ∗ erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗
            regsOwnAt tid { rb1 with x3 := 1#64 } ∗ exclMonAt tid none ∗ K) ∗
            ((£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra))))).trans ?_
        refine (sep_mono (forall_elim ({ rb1 with x3 := 1#64 }, (none : ExclRes)))
          (sep_drop_r.trans (mtU_sep_pure_intro_l hst' .rfl))).trans wand_app1
  refine Entails.trans ?_ (hloop ({ rb with x2 := 1#64 }, r))
  dsimp only [loopP]
  have hst0 : ({ rb with x2 := 1#64 } : MachineRegs).x0 = l ∧
      ({ rb with x2 := 1#64 } : MachineRegs).x2 = 1#64 ∧
      PreservesCalleeRegs rb { rb with x2 := 1#64 } :=
    ⟨hx0, rfl, preserves_x2 (PreservesCalleeRegs.refl rb) _⟩
  exact mtU_sep_pure_intro_l hst0 (entails_of_eq (by ac_rfl))

/-- Verified `IsLock` instance for the AArch64 LL/SC (`LDAXR`/`STLXR` + `STLR`) spinlock over
    native Slot-13 `ExclMonUR` (no extra ghost RA parameter required). -/
def llscSpinLock : IsLock (Extra := Extra) GName where
  isLock := isSpinLock
  locked := spinLocked
  permit := fun _ => iprop(emp)
  isLock_persistent := inferInstance
  locked_timeless := inferInstance
  locked_exclusive := spinLocked_exclusive
  acquireWords := llscSpinLockAcquireWords
  releaseWords := spinLockReleaseWords
  acquire_spec := fun {prog stop tid N E γ l acqPc R rb r} _ halign hsub hx0 => by
    refine Entails.trans ?_ (llscSpinLock_acquire (γ := γ) (R := R) (r := r) halign hsub hx0)
    refine (entails_of_eq (by ac_rfl : _ = iprop((emp ∗ codeWords acqPc llscSpinLockAcquireWords) ∗
      isSpinLock N γ l R ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
      (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
        regsOwnAt tid rb' -∗ exclMonAt tid none -∗ spinLocked γ -∗ R -∗
        wpStop prog stop tid E rb.x30)))).trans ?_
    exact sep_mono emp_sep.mp .rfl
  release_spec := fun {m prog stop tid N E γ l relPc R rb r} _ halign hsub hx0 => by
    refine Entails.trans ?_ (spinLock_release (m := m) (γ := γ) (R := R) (r := r) halign hsub hx0)
    refine sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl ?_))))))
    apply wand_intro_r; apply wand_intro_r
    refine (entails_of_eq (by ac_rfl : _ =
      iprop((∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗ emp -∗ wpModeStop m prog stop tid E rb.x30) ∗
        (regsOwnAt tid rb ∗ exclMonAt tid none)))).trans ?_
    refine (sep_mono (forall_elim rb)
      ((mtU_sep_pure_intro_l (PreservesCalleeRegs.refl rb)
        (sep_emp.mpr.trans (entails_of_eq (by ac_rfl :
          iprop((regsOwnAt tid rb ∗ exclMonAt tid none) ∗ emp) =
          iprop(regsOwnAt tid rb ∗ exclMonAt tid none ∗ emp))))) )).trans wand_app4

@[simp] theorem llscSpinLock_isLock :
    (llscSpinLock (Extra := Extra)).isLock = isSpinLock := by rfl
@[simp] theorem llscSpinLock_locked :
    (llscSpinLock (Extra := Extra)).locked = spinLocked := by rfl
@[simp] theorem llscSpinLock_permit (γ : GName) :
    (llscSpinLock (Extra := Extra)).permit γ = iprop(emp) := by rfl
@[simp] theorem llscSpinLock_acquireWords :
    (llscSpinLock (Extra := Extra)).acquireWords = llscSpinLockAcquireWords := by rfl
@[simp] theorem llscSpinLock_releaseWords :
    (llscSpinLock (Extra := Extra)).releaseWords = spinLockReleaseWords := by rfl

/-! ## 5. LSE (`CASAL` + `STLR`) SpinLock -/

/-- Persistent lock predicate for the LSE (`CASAL`) spinlock, bundling `mtCpuLse` (`FEAT_LSE`). -/
def isSpinLockLse (N : AtomSep.MtIris.Namespace) (γ : GName) (l : BitVec 64) (R : MtIPropFor Extra) :
    MtIPropFor Extra :=
  iprop(mtCpuLse ∗ isSpinLock N γ l R)

instance instPersistentIsSpinLockLse (N : AtomSep.MtIris.Namespace) (γ : GName) (l : BitVec 64)
    (R : MtIPropFor Extra) : Persistent (isSpinLockLse (Extra := Extra) N γ l R) := by
  unfold isSpinLockLse; infer_instance

/-- Specification of the LSE (`CASAL`) spinlock `acquire` subroutine, supporting arbitrary
    (possibly non-timeless) `R`. Requires `mtCpuLse` (`FEAT_LSE`). -/
theorem lseSpinLock_acquire
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {l acqPc : BitVec 64} {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (halign : acqPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = l) :
    iprop(mtCpuLse ∗ codeWords acqPc lseSpinLockAcquireWords ∗ isSpinLock N γ l R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗ spinLocked γ -∗ R -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E acqPc := by
  let CW : MtIPropFor Extra := codeWords acqPc lseSpinLockAcquireWords
  let IV : MtIPropFor Extra := inv N.mask (spinLockInv γ l R)
  let K : MtIPropFor Extra :=
    iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗ spinLocked γ -∗ R -∗
      wpStop prog stop tid E rb.x30)
  unfold isSpinLock
  change iprop(mtCpuLse ∗ CW ∗ (⌜l.toNat % 4 = 0⌝ ∗ IV) ∗ erasedTrace ∗
    regsOwnAt tid rb ∗ exclMonAt tid r ∗ K) ⊢ _
  refine (entails_of_eq (by ac_rfl : _ =
    iprop(CW ∗ (⌜l.toNat % 4 = 0⌝ ∗ IV) ∗ mtCpuLse ∗ erasedTrace ∗
      regsOwnAt tid rb ∗ exclMonAt tid r ∗ K))).trans ?_
  refine pure_elim_2nd fun hl => ?_
  -- +0: movz w2, #1
  refine wpStop_step_run_lc
    (R := iprop(mtCpuLse ∗ CW ∗ IV ∗ erasedTrace ∗ exclMonAt tid r ∗ K))
    (wpOneStep_evalPureWord halign (eval_movz_w2_1 acqPc rb))
    ((sep_mono (codeWords_dup_lookup 0 rfl acqPc (by bv_omega))
      (sep_mono .rfl (sep_mono .rfl (sep_mono (dup_pers (erasedTrace (Extra := Extra))) .rfl)))).trans
      (entails_of_eq (by dsimp only [CW]; ac_rfl))) ?_
  -- Löb induction at loop header `acqPc + 4`
  let loopP : MachineRegs × ExclRes → MtIPropFor Extra := fun st =>
    iprop(⌜st.1.x0 = l ∧ st.1.x2 = 1#64 ∧ PreservesCalleeRegs rb st.1⌝ ∗
          mtCpuLse ∗ CW ∗ IV ∗ erasedTrace ∗ regsOwnAt tid st.1 ∗ exclMonAt tid st.2 ∗ K)
  let IH : MtIPropFor Extra :=
    iprop(∀ y : MachineRegs × ExclRes, loopP y -∗ wpStop prog stop tid E (acqPc + 4#64))
  have hloop : ∀ st, loopP st ⊢ wpStop prog stop tid E (acqPc + 4#64) := by
    refine wpStop_loeb_at (P := loopP) fun ⟨rb', r'⟩ => ?_
    change iprop(▷ IH ∗ (⌜rb'.x0 = l ∧ rb'.x2 = 1#64 ∧ PreservesCalleeRegs rb rb'⌝ ∗
      mtCpuLse ∗ CW ∗ IV ∗ erasedTrace ∗ regsOwnAt tid rb' ∗ exclMonAt tid r' ∗ K)) ⊢ _
    refine pure_elim_r fun ⟨hx0', hx2', hpres⟩ => ?_
    -- +4: movz w1, #0 (strips ▷ from IH and mints £ 1)
    refine wpStop_step_run_later
      (L := IH)
      (R := iprop(mtCpuLse ∗ CW ∗ IV ∗ erasedTrace ∗ exclMonAt tid r' ∗ K))
      (wpOneStep_evalPureWord (mod4_add halign (by decide))
        (eval_movz_w1_0 (acqPc + 4#64) rb'))
      ((entails_of_eq (by ac_rfl : _ =
        iprop(CW ∗ erasedTrace ∗ ▷ IH ∗ mtCpuLse ∗ IV ∗ regsOwnAt tid rb' ∗ exclMonAt tid r' ∗ K))).trans
        ((sep_mono (codeWords_dup_lookup 1 rfl (acqPc + 4#64) (by bv_omega))
          (sep_mono (dup_pers (erasedTrace (Extra := Extra))) .rfl)).trans
          (entails_of_eq (by dsimp only [CW]; ac_rfl)))) ?_
    refine wpStop_congr_pc (by bv_omega : acqPc + 4#64 + 4#64 = acqPc + 8#64) ?_
    -- +8: casal w1, w2, [x0]
    let rb1 : MachineRegs := { rb' with x1 := 0#64 }
    refine wpStop_step_inv_lc (I := spinLockInv γ l R) hsub
      (R := iprop(regsOwnAt tid rb1 ∗ IH ∗ mtCpuLse ∗ CW ∗ IV ∗ erasedTrace ∗ exclMonAt tid r' ∗ K))
      ((entails_of_eq (by ac_rfl : _ =
        iprop(IV ∗ (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb1 ∗ IH ∗
          mtCpuLse ∗ CW ∗ erasedTrace ∗ exclMonAt tid r' ∗ K))).trans
        ((sep_mono (dup_pers IV) .rfl).trans (entails_of_eq (by dsimp only [IV]; ac_rfl)))) ?_
    unfold spinLockInv
    refine sep_exists_elim_l fun b => ?_
    refine wpOneStepModeStop_div_run_of_tot
      (R := iprop((if b then (iprop(emp) : MtIPropFor Extra) else iprop(R ∗ exclTok γ)) ∗
        IH ∗ mtCpuLse ∗ CW ∗ IV ∗ erasedTrace ∗ K))
      (wpOneStep_cas32 (word := 0x88e1fc02#32) (old := if b then 1#32 else 0#32)
        (acq := true) (rel := true) (rs := .gpr 1#5) (rn := .gpr 0#5) (rt := .gpr 2#5)
        (rb := rb1) (r := r')
        (mod4_add halign (by decide)) (by decide) (by decide) hx0' hl)
      ((entails_of_eq (by ac_rfl : _ =
        iprop(mtCpuLse ∗ CW ∗ erasedTrace ∗ ptsTo32 l (.own 1) (if b then 1#32 else 0#32) ∗
          (if b then (iprop(emp) : MtIPropFor Extra) else iprop(R ∗ exclTok γ)) ∗
          regsOwnAt tid rb1 ∗ IH ∗ IV ∗ exclMonAt tid r' ∗ K))).trans
        ((sep_mono (dup_pers (mtCpuLse (Extra := Extra)))
          (sep_mono (codeWords_dup_lookup 2 rfl (acqPc + 8#64) (by bv_omega))
            (sep_mono (dup_pers (erasedTrace (Extra := Extra))) .rfl))).trans
          (entails_of_eq (by dsimp only [CW]; ac_rfl)))) ?_
    rw [threadContOf_runnable]
    have hw1 : (rb1.readReg64 (.gpr 1#5)).truncate 32 = 0#32 := rfl
    have hw2 : (rb1.readReg64 (.gpr 2#5)).truncate 32 = 1#32 := by
      change rb'.x2.truncate 32 = 1#32; rw [hx2']; rfl
    rw [hw1, hw2]
    refine Entails.trans ?_ AtomSep.MtIris.fupd_intro
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, BEq.rfl, writeReg_w32_x1_0]
      refine (entails_of_eq (by ac_rfl : _ =
        iprop(ptsTo32 l (.own 1) 1#32 ∗
          (regsOwnAt tid { rb1 with x1 := 0#64 } ∗ exclMonAt tid none ∗
            R ∗ exclTok γ ∗ CW ∗ erasedTrace ∗ K ∗
            ((£ 1 : MtIPropFor Extra) ∗ IH ∗ mtCpuLse ∗ IV))))).trans
        (sep_mono (spinLockInv_locked (Extra := Extra) γ l R) ?_)
      -- +12: cbnz w1, #-8 (not taken -> +16)
      refine wpStop_congr_pc (by bv_omega : acqPc + 8#64 + 4#64 = acqPc + 12#64) ?_
      refine wpStop_step_run_lc
        (R := iprop(exclMonAt tid none ∗ R ∗ exclTok γ ∗ CW ∗ erasedTrace ∗ K ∗
          ((£ 1 : MtIPropFor Extra) ∗ IH ∗ mtCpuLse ∗ IV)))
        (wpOneStep_evalPureWord (rb := { rb1 with x1 := 0#64 })
          (pc' := acqPc + 12#64 + 4#64) (rb' := { rb1 with x1 := 0#64 })
          (mod4_add halign (by decide)) rfl)
        ((entails_of_eq (by ac_rfl : _ =
          iprop(CW ∗ erasedTrace ∗ regsOwnAt tid { rb1 with x1 := 0#64 } ∗
            exclMonAt tid none ∗ R ∗ exclTok γ ∗ K ∗
            ((£ 1 : MtIPropFor Extra) ∗ IH ∗ mtCpuLse ∗ IV)))).trans
          ((sep_mono (codeWords_dup_lookup 3 rfl (acqPc + 12#64) (by bv_omega))
            (sep_mono (dup_pers (erasedTrace (Extra := Extra))) .rfl)).trans
            (entails_of_eq (by dsimp only [CW]; ac_rfl)))) ?_
      refine wpStop_congr_pc (by bv_omega : acqPc + 12#64 + 4#64 = acqPc + 16#64) ?_
      -- +16: ret
      have hpres_f : PreservesCalleeRegs rb { rb1 with x1 := 0#64 } :=
        preserves_x1 (preserves_x1 hpres _) _
      refine wpStop_step_run_lc
        (R := iprop((£ 1 : MtIPropFor Extra) ∗ exclMonAt tid none ∗ R ∗ exclTok γ ∗ K ∗
          ((£ 1 : MtIPropFor Extra) ∗ IH ∗ mtCpuLse ∗ IV)))
        (wpOneStep_evalPureWord (word := 0xd65f03c0#32)
          (rb := { rb1 with x1 := 0#64 })
          (pc' := rb.x30) (rb' := { rb1 with x1 := 0#64 })
          (mod4_add halign (by decide))
          (by change some (rb'.x30, _) = some (rb.x30, _); rw [hpres.x30_eq]))
        ((entails_of_eq (by ac_rfl : _ =
          iprop(CW ∗ erasedTrace ∗ regsOwnAt tid { rb1 with x1 := 0#64 } ∗
            (£ 1 : MtIPropFor Extra) ∗ exclMonAt tid none ∗ R ∗ exclTok γ ∗ K ∗
            ((£ 1 : MtIPropFor Extra) ∗ IH ∗ mtCpuLse ∗ IV)))).trans
          ((sep_mono (codeWords_lookup (pc := acqPc) (ws := lseSpinLockAcquireWords) 4 rfl
            (by bv_omega : acqPc + 16#64 = acqPc + BitVec.ofNat 64 (4 * 4))) .rfl).trans
            (entails_of_eq (by ac_rfl)))) ?_
      dsimp only [K]
      unfold spinLocked
      refine (entails_of_eq (by ac_rfl : _ =
        iprop((∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗ exclTok γ -∗ R -∗
            wpStop prog stop tid E rb.x30) ∗
          (regsOwnAt tid { rb1 with x1 := 0#64 } ∗ exclMonAt tid none ∗ exclTok γ ∗ R) ∗
          ((£ 1 : MtIPropFor Extra) ∗ (£ 1 : MtIPropFor Extra) ∗
            ((£ 1 : MtIPropFor Extra) ∗ IH ∗ mtCpuLse ∗ IV))))).trans ?_
      refine (sep_mono (forall_elim { rb1 with x1 := 0#64 })
        (sep_drop_r.trans (mtU_sep_pure_intro_l hpres_f .rfl))).trans wand_app5
    | true =>
      have h10 : (1#32 == 0#32) = false := by decide
      simp only [↓reduceIte, h10, Bool.false_eq_true, writeReg_w32_x1_1]
      refine (entails_of_eq (by ac_rfl : _ =
        iprop(ptsTo32 l (.own 1) 1#32 ∗
          (regsOwnAt tid { rb1 with x1 := 1#64 } ∗ exclMonAt tid none ∗
            IH ∗ mtCpuLse ∗ CW ∗ IV ∗ erasedTrace ∗ K ∗ ((£ 1 : MtIPropFor Extra) ∗ emp))))).trans
        (sep_mono (spinLockInv_locked (Extra := Extra) γ l R) ?_)
      -- +12: cbnz w1, #-8 (taken -> +4)
      refine wpStop_congr_pc (by bv_omega : acqPc + 8#64 + 4#64 = acqPc + 12#64) ?_
      refine wpStop_step_run_lc
        (R := iprop(exclMonAt tid none ∗ IH ∗ mtCpuLse ∗ CW ∗ IV ∗ erasedTrace ∗ K ∗
          ((£ 1 : MtIPropFor Extra) ∗ emp)))
        (wpOneStep_evalPureWord (rb := { rb1 with x1 := 1#64 })
          (pc' := acqPc + 12#64 + (-8#64)) (rb' := { rb1 with x1 := 1#64 })
          (mod4_add halign (by decide)) rfl)
        ((entails_of_eq (by ac_rfl : _ =
          iprop(CW ∗ erasedTrace ∗ regsOwnAt tid { rb1 with x1 := 1#64 } ∗
            exclMonAt tid none ∗ IH ∗ mtCpuLse ∗ IV ∗ K ∗ ((£ 1 : MtIPropFor Extra) ∗ emp)))).trans
          ((sep_mono (codeWords_dup_lookup 3 rfl (acqPc + 12#64) (by bv_omega))
            (sep_mono (dup_pers (erasedTrace (Extra := Extra))) .rfl)).trans
            (entails_of_eq (by dsimp only [CW]; ac_rfl)))) ?_
      refine wpStop_congr_pc (by bv_omega : acqPc + 12#64 + (-8#64) = acqPc + 4#64) ?_
      have hst' : ({ rb1 with x1 := 1#64 } : MachineRegs).x0 = l ∧
          ({ rb1 with x1 := 1#64 } : MachineRegs).x2 = 1#64 ∧
          PreservesCalleeRegs rb { rb1 with x1 := 1#64 } :=
        ⟨hx0', hx2', preserves_x1 (preserves_x1 hpres _) _⟩
      refine (entails_of_eq (by ac_rfl : _ =
        iprop(IH ∗ (mtCpuLse ∗ CW ∗ IV ∗ erasedTrace ∗ regsOwnAt tid { rb1 with x1 := 1#64 } ∗
          exclMonAt tid none ∗ K) ∗
          ((£ 1 : MtIPropFor Extra) ∗ ((£ 1 : MtIPropFor Extra) ∗ emp))))).trans ?_
      refine (sep_mono (forall_elim ({ rb1 with x1 := 1#64 }, (none : ExclRes)))
        (sep_drop_r.trans (mtU_sep_pure_intro_l hst' .rfl))).trans wand_app1
  refine Entails.trans ?_ (hloop ({ rb with x2 := 1#64 }, r))
  dsimp only [loopP]
  have hst0 : ({ rb with x2 := 1#64 } : MachineRegs).x0 = l ∧
      ({ rb with x2 := 1#64 } : MachineRegs).x2 = 1#64 ∧
      PreservesCalleeRegs rb { rb with x2 := 1#64 } :=
    ⟨hx0, rfl, preserves_x2 (PreservesCalleeRegs.refl rb) _⟩
  exact (entails_of_eq (by ac_rfl : _ =
    iprop((mtCpuLse ∗ CW ∗ IV ∗ erasedTrace ∗ regsOwnAt tid { rb with x2 := 1#64 } ∗
      exclMonAt tid r ∗ K) ∗ (£ 1 : MtIPropFor Extra)))).trans
    (sep_drop_r.trans (mtU_sep_pure_intro_l hst0 .rfl))

/-- Verified `IsLock` instance for the AArch64 LSE (`CASAL` + `STLR`) spinlock. -/
def lseSpinLock : IsLock (Extra := Extra) GName where
  isLock := isSpinLockLse
  locked := spinLocked
  permit := fun _ => iprop(emp)
  isLock_persistent := inferInstance
  locked_timeless := inferInstance
  locked_exclusive := spinLocked_exclusive
  acquireWords := lseSpinLockAcquireWords
  releaseWords := spinLockReleaseWords
  acquire_spec := fun {prog stop tid N E γ l acqPc R rb r} _ halign hsub hx0 => by
    unfold isSpinLockLse
    refine Entails.trans ?_ (lseSpinLock_acquire (γ := γ) (R := R) (r := r) halign hsub hx0)
    refine (entails_of_eq (by ac_rfl : _ = iprop((emp ∗ mtCpuLse) ∗ codeWords acqPc lseSpinLockAcquireWords ∗
      isSpinLock N γ l R ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
      (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
        regsOwnAt tid rb' -∗ exclMonAt tid none -∗ spinLocked γ -∗ R -∗
        wpStop prog stop tid E rb.x30)))).trans ?_
    exact sep_mono emp_sep.mp .rfl
  release_spec := fun {m prog stop tid N E γ l relPc R rb r} _ halign hsub hx0 => by
    unfold isSpinLockLse
    refine (entails_of_eq (by ac_rfl : _ =
      iprop(mtCpuLse ∗ (codeWords relPc spinLockReleaseWords ∗ isSpinLock N γ l R ∗
        erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ spinLocked γ ∗ R ∗
        (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗ emp -∗ wpModeStop m prog stop tid E rb.x30))))).trans ?_
    refine sep_elim_right.trans ?_
    refine Entails.trans ?_ (spinLock_release (m := m) (γ := γ) (R := R) (r := r) halign hsub hx0)
    refine sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl ?_))))))
    apply wand_intro_r; apply wand_intro_r
    refine (entails_of_eq (by ac_rfl : _ =
      iprop((∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗ emp -∗ wpModeStop m prog stop tid E rb.x30) ∗
        (regsOwnAt tid rb ∗ exclMonAt tid none)))).trans ?_
    refine (sep_mono (forall_elim rb)
      (mtU_sep_pure_intro_l (PreservesCalleeRegs.refl rb)
        (sep_emp.mpr.trans (entails_of_eq (by ac_rfl :
          iprop((regsOwnAt tid rb ∗ exclMonAt tid none) ∗ emp) =
          iprop(regsOwnAt tid rb ∗ exclMonAt tid none ∗ emp)))))).trans wand_app4

@[simp] theorem lseSpinLock_isLock :
    (lseSpinLock (Extra := Extra)).isLock = isSpinLockLse := by rfl
@[simp] theorem lseSpinLock_locked :
    (lseSpinLock (Extra := Extra)).locked = spinLocked := by rfl
@[simp] theorem lseSpinLock_permit (γ : GName) :
    (lseSpinLock (Extra := Extra)).permit γ = iprop(emp) := by rfl
@[simp] theorem lseSpinLock_acquireWords :
    (lseSpinLock (Extra := Extra)).acquireWords = lseSpinLockAcquireWords := by rfl
@[simp] theorem lseSpinLock_releaseWords :
    (lseSpinLock (Extra := Extra)).releaseWords = spinLockReleaseWords := by rfl

end SpinLockProofs

end ProofLib.Arm64.Concurrent.Lib
