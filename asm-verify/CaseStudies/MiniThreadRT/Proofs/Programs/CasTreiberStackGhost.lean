/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Concurrent.Lib.Ghost
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import ProofLib.Arm64.Concurrent.Lib.ElfBridge
public import ProofLib.Arm64.Concurrent.Lib.FutexBarrier
public import ProofLib.Arm64.Concurrent.Lib.Ipm
public import CaseStudies.MiniThreadRT.Proofs.Pure.Models
public import CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStackSteps

/-!
# Two-Phase Lock-Free Treiber Stack Ghost Protocol (`CasTreiberStackGhost`)

Parametric over `{Extra : Nat → Iris.GFunctor}` with `GhostVarUR Nat`, `AuthSetUR Nat`,
`OneShotUR (List (BitVec 32))`, and `OneShotUR Unit` (zero concrete camera or runtime coupling).
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStack

open Arm64 Arm64.Process
open AtomSep AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open Iris Iris.BI
open CaseStudies.MiniThreadRT.Proofs.Pure

/-! ## 1. Node Addresses, Ghost Bundle & Invariants -/

@[expose] public def nodeValAddr (gNodes : BitVec 64) (i : Nat) : BitVec 64 :=
  gNodes + BitVec.ofNat 64 (16 * i)

@[expose] public def nodeNextAddr (gNodes : BitVec 64) (i : Nat) : BitVec 64 :=
  gNodes + BitVec.ofNat 64 (16 * i + 8)

public structure CasGhost where
  gNodes : BitVec 64
  n : Nat
  workers : Nat
  γPushed : Iris.GName
  γPopped : Iris.GName
  γFrozen : Iris.GName
  γEmpty : Iris.GName
  γWcnt : Fin workers → Iris.GName

public def stackNodesPtsTo {Extra : Nat → Iris.GFunctor}
    (gNodes : BitVec 64) : List Nat → MtIPropFor Extra
  | [] => iprop(emp)
  | k :: rest =>
      iprop(ptsTo32 (nodeNextAddr gNodes k) (.own 1) (listHeadIdx rest) ∗
            stackNodesPtsTo gNodes rest)

public def stackNodesFrozen {Extra : Nat → Iris.GFunctor}
    (gNodes : BitVec 64) (nexts : List (BitVec 32)) : List Nat → MtIPropFor Extra
  | [] => iprop(emp)
  | k :: rest =>
      iprop(ptsTo32 (nodeNextAddr gNodes k) .discard (nexts.getD k 0#32) ∗
            stackNodesFrozen gNodes nexts rest)

public def nodesNextFrozen {Extra : Nat → Iris.GFunctor}
    (gNodes : BitVec 64) (n : Nat) (nexts : List (BitVec 32)) : MtIPropFor Extra :=
  bigSepFin n (fun i => ptsTo32 (nodeNextAddr gNodes i.val) .discard (nexts.getD i.val 0#32))

public def nodesValFrozen {Extra : Nat → Iris.GFunctor}
    (gNodes : BitVec 64) (n : Nat) (vals : List (BitVec 64)) : MtIPropFor Extra :=
  bigSepFin n (fun i => ptsTo64 (nodeValAddr gNodes i.val) .discard (vals.getD i.val 0#64))

public def bigSepRange {Extra : Nat → Iris.GFunctor}
    (lo hi : Nat) (P : Nat → MtIPropFor Extra) : MtIPropFor Extra :=
  bigSepFin (hi - lo) (fun i => P (lo + i.val))

public instance instTimelessStackNodesPtsTo {Extra : Nat → Iris.GFunctor}
    (gNodes : BitVec 64) (xs : List Nat) : Timeless (stackNodesPtsTo (Extra := Extra) gNodes xs) := by
  induction xs with
  | nil => unfold stackNodesPtsTo; infer_instance
  | cons k rest ih => unfold stackNodesPtsTo; infer_instance

public instance instTimelessStackNodesFrozen {Extra : Nat → Iris.GFunctor}
    (gNodes : BitVec 64) (nexts : List (BitVec 32)) (xs : List Nat) :
    Timeless (stackNodesFrozen (Extra := Extra) gNodes nexts xs) := by
  induction xs with
  | nil => unfold stackNodesFrozen; infer_instance
  | cons k rest ih => unfold stackNodesFrozen; infer_instance

public instance instPersistentStackNodesFrozen {Extra : Nat → Iris.GFunctor}
    (gNodes : BitVec 64) (nexts : List (BitVec 32)) (xs : List Nat) :
    Persistent (stackNodesFrozen (Extra := Extra) gNodes nexts xs) := by
  induction xs with
  | nil => unfold stackNodesFrozen; infer_instance
  | cons k rest ih => unfold stackNodesFrozen; infer_instance

public instance instTimelessBigSepFin {Extra : Nat → Iris.GFunctor}
    (n : Nat) (P : Fin n → MtIPropFor Extra) [∀ i, Timeless (P i)] :
    Timeless (bigSepFin n P) := by
  induction n with
  | zero => rw [bigSepFin_zero]; infer_instance
  | succ k ih =>
    rw [bigSepFin_succ]
    haveI : Timeless (bigSepFin k (fun i => P i.succ)) := ih (fun i => P i.succ)
    infer_instance

public instance instPersistentBigSepFin {Extra : Nat → Iris.GFunctor}
    (n : Nat) (P : Fin n → MtIPropFor Extra) [∀ i, Persistent (P i)] :
    Persistent (bigSepFin n P) := by
  induction n with
  | zero => rw [bigSepFin_zero]; infer_instance
  | succ k ih =>
    rw [bigSepFin_succ]
    haveI : Persistent (bigSepFin k (fun i => P i.succ)) := ih (fun i => P i.succ)
    infer_instance

public instance instTimelessNodesNextFrozen {Extra : Nat → Iris.GFunctor}
    (gNodes : BitVec 64) (n : Nat) (nexts : List (BitVec 32)) :
    Timeless (nodesNextFrozen (Extra := Extra) gNodes n nexts) := by
  unfold nodesNextFrozen; infer_instance

public instance instPersistentNodesNextFrozen {Extra : Nat → Iris.GFunctor}
    (gNodes : BitVec 64) (n : Nat) (nexts : List (BitVec 32)) :
    Persistent (nodesNextFrozen (Extra := Extra) gNodes n nexts) := by
  unfold nodesNextFrozen; infer_instance

public instance instTimelessNodesValFrozen {Extra : Nat → Iris.GFunctor}
    (gNodes : BitVec 64) (n : Nat) (vals : List (BitVec 64)) :
    Timeless (nodesValFrozen (Extra := Extra) gNodes n vals) := by
  unfold nodesValFrozen; infer_instance

public instance instPersistentNodesValFrozen {Extra : Nat → Iris.GFunctor}
    (gNodes : BitVec 64) (n : Nat) (vals : List (BitVec 64)) :
    Persistent (nodesValFrozen (Extra := Extra) gNodes n vals) := by
  unfold nodesValFrozen; infer_instance

private theorem stackNodesPtsTo_cons {Extra : Nat → Iris.GFunctor}
    (gNodes : BitVec 64) (k : Nat) (rest : List Nat) :
    stackNodesPtsTo (Extra := Extra) gNodes (k :: rest) =
      iprop(ptsTo32 (nodeNextAddr gNodes k) (.own 1) (listHeadIdx rest) ∗
            stackNodesPtsTo gNodes rest) := rfl

section BaseHelpers
variable {Extra : Nat → Iris.GFunctor}

private theorem elim_pure_false {P Q : MtIPropFor Extra} (h : P ⊢ ⌜False⌝) : P ⊢ Q :=
  h.trans (BI.pure_elim' False.elim)

private theorem or_l {P Q : MtIPropFor Extra} : P ⊢ iprop(P ∨ Q) :=
  BI.or_intro_left_trans .rfl

private theorem or_r {P Q : MtIPropFor Extra} : Q ⊢ iprop(P ∨ Q) :=
  BI.or_intro_right_trans .rfl

private theorem bupd_sep_combine {P1 P2 Q1 Q2 : MtIPropFor Extra}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) : iprop(P1 ∗ P2) ⊢ |==> iprop(Q1 ∗ Q2) :=
  (BI.sep_mono h1 h2).trans
    (Iris.bupd_frame_right.trans ((BIUpdate.mono Iris.bupd_frame_left).trans Iris.bupd_trans))

private theorem fupd_step {E1 E2 E3 : CoPset} {P A B R Q : MtIPropFor Extra}
    (h : A ⊢ |={E1, E2}=> B) (hsplit : P ⊢ iprop(A ∗ R))
    (hcont : iprop(B ∗ R) ⊢ |={E2, E3}=> Q) : P ⊢ |={E1, E3}=> Q :=
  hsplit.trans ((BI.sep_mono_left h).trans
    (Iris.fupd_frame_right.trans ((Iris.fupd_mono hcont).trans Iris.fupd_trans)))

private theorem fupd_bupd_step' {E1 E2 : CoPset} {P A B R Q : MtIPropFor Extra}
    (h : A ⊢ |==> B) (hsplit : P ⊢ iprop(A ∗ R))
    (hcont : iprop(B ∗ R) ⊢ |={E1, E2}=> Q) : P ⊢ |={E1, E2}=> Q :=
  fupd_step (h.trans (bupd_fupd (E := E1))) hsplit hcont

section Protocol
variable [InConstG Extra (GhostVarUR Nat)]
  [InConstG Extra (AuthSetUR Nat)]
  [InConstG Extra (OneShotUR (List (BitVec 32)))]
  [InConstG Extra (OneShotUR Unit)]

public def headInvPhase1 (g : CasGhost) (v : BitVec 64) : MtIPropFor Extra :=
  iprop(∃ xs : List Nat,
    ⌜xs.Nodup ∧ (∀ k ∈ xs, k < g.n) ∧ listHeadIdx xs = tsIdx v⌝ ∗
    pending (α := List (BitVec 32)) g.γFrozen ∗
    setAuth (α := Nat) g.γPushed (fun k => k ∈ xs) ∗
    stackNodesPtsTo g.gNodes xs)

public def headInvPhase2 (g : CasGhost) (v : BitVec 64) : MtIPropFor Extra :=
  iprop(∃ (nexts : List (BitVec 32)) (xs : List Nat) (wcnt : Fin g.workers → Nat),
    ⌜nexts.length = g.n ∧ xs.Nodup ∧ (∀ k ∈ xs, k < g.n) ∧ listHeadIdx xs = tsIdx v ∧
     ChainOk nexts xs ∧ xs.length + sumFin g.workers wcnt = g.n⌝ ∗
    shot g.γFrozen nexts ∗
    nodesNextFrozen g.gNodes g.n nexts ∗
    setAuth (α := Nat) g.γPopped (fun k => k < g.n ∧ k ∉ xs) ∗
    bigSepFin g.workers (fun w => ghostHalf (g.γWcnt w) (wcnt w)) ∗
    ((⌜xs ≠ []⌝ ∗ pending (α := Unit) g.γEmpty) ∨ (⌜xs = []⌝ ∗ shot g.γEmpty ())))

public def headInv (g : CasGhost) (v : BitVec 64) : MtIPropFor Extra :=
  iprop(headInvPhase1 g v ∨ headInvPhase2 g v)

public def handoffInv (g : CasGhost) : MtIPropFor Extra :=
  iprop((bigSepFin g.n (fun i => setElem g.γPushed i.val) ∗
         setAuth (α := Nat) g.γPopped (fun _ => False) ∗
         pending (α := Unit) g.γEmpty ∗
         bigSepFin g.workers (fun w => ghostHalf (g.γWcnt w) 0))
        ∨
        (∃ nexts : List (BitVec 32), ⌜nexts.length = g.n⌝ ∗
          shot g.γFrozen nexts ∗ nodesNextFrozen g.gNodes g.n nexts))

public instance instTimelessHeadInvPhase1 (g : CasGhost) (v : BitVec 64) :
    Timeless (headInvPhase1 (Extra := Extra) g v) := by
  unfold headInvPhase1; infer_instance

public instance instTimelessHeadInvPhase2 (g : CasGhost) (v : BitVec 64) :
    Timeless (headInvPhase2 (Extra := Extra) g v) := by
  unfold headInvPhase2; infer_instance

public instance instTimelessHeadInv (g : CasGhost) (v : BitVec 64) :
    Timeless (headInv (Extra := Extra) g v) := by
  unfold headInv; infer_instance

public instance instTimelessHandoffInv (g : CasGhost) :
    Timeless (handoffInv (Extra := Extra) g) := by
  unfold handoffInv; infer_instance

end Protocol

/-! ## 2. `bigSepFin`, `bigSepRange`, Modal & Node-Freezing Helpers -/

public theorem bigSepFin_extract_wand {m : Nat} (P : Fin m → MtIPropFor Extra) (i : Fin m) :
    bigSepFin m P ⊢ iprop(P i ∗ (P i -∗ bigSepFin m P)) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      rw [bigSepFin_succ]
      mt_start as ⟨h0, hrest⟩
      mt_splitl [h0]; · mt_exact h0
      mt_intro h0'; mt_frame
    | succ i' =>
      rw [bigSepFin_succ]
      have hsub := ih (fun j => P j.succ) i'
      refine (BI.sep_mono_right hsub).trans ?_
      mt_start as ⟨h0, ⟨hi, hK⟩⟩
      mt_splitl [hi]; · mt_exact hi
      mt_intro hi'
      mt_splitl [h0]; · mt_exact h0
      mt_apply hK; mt_exact hi'

public theorem bigSepFin_project_pers {m : Nat} (P : Fin m → MtIPropFor Extra)
    [∀ i, Persistent (P i)] (i : Fin m) :
    bigSepFin m P ⊢ P i :=
  (bigSepFin_extract_wand P i).trans BI.sep_elim_left

public theorem bigSepFin_bupd {m : Nat} (P Q : Fin m → MtIPropFor Extra)
    (h : ∀ i, P i ⊢ |==> Q i) : bigSepFin m P ⊢ |==> bigSepFin m Q := by
  induction m with
  | zero => rw [bigSepFin_zero, bigSepFin_zero]; exact BIUpdate.intro
  | succ k ih =>
    rw [bigSepFin_succ, bigSepFin_succ]
    exact bupd_sep_combine (h 0) (ih (fun i => P i.succ) (fun i => Q i.succ) (fun i => h i.succ))

public theorem bigSepRange_empty {lo hi : Nat} (P : Nat → MtIPropFor Extra) (h : hi ≤ lo) :
    bigSepRange lo hi P = iprop(emp) := by
  unfold bigSepRange
  have hz : hi - lo = 0 := Nat.sub_eq_zero_of_le h
  rw [hz, bigSepFin_zero]

public theorem bigSepRange_cons_mp {lo hi : Nat} (P : Nat → MtIPropFor Extra) (h : lo < hi) :
    bigSepRange lo hi P ⊢ iprop(P lo ∗ bigSepRange (lo + 1) hi P) := by
  unfold bigSepRange
  generalize hk : hi - (lo + 1) = k
  have h1 : hi - lo = k + 1 := by omega
  have hcast : ∀ (m : Nat) (hm : m = k + 1),
      bigSepFin m (fun i => P (lo + i.val)) =
      iprop(P lo ∗ bigSepFin k (fun i => P (lo + 1 + i.val))) := by
    intro m hm; subst hm
    rw [bigSepFin_succ]
    have h0 : P (lo + (0 : Fin (k + 1)).val) = P lo := by simp
    have hr : (fun i : Fin k => P (lo + i.succ.val)) = (fun i : Fin k => P (lo + 1 + i.val)) := by
      funext i; congr 1; simp; omega
    rw [h0, hr]
  rw [hcast (hi - lo) h1]

public theorem bigSepRange_cons_mpr {lo hi : Nat} (P : Nat → MtIPropFor Extra) (h : lo < hi) :
    iprop(P lo ∗ bigSepRange (lo + 1) hi P) ⊢ bigSepRange lo hi P := by
  unfold bigSepRange
  generalize hk : hi - (lo + 1) = k
  have h1' : hi - lo = k + 1 := by omega
  have hcast : ∀ (m : Nat) (hm : m = k + 1),
      bigSepFin m (fun i => P (lo + i.val)) =
      iprop(P lo ∗ bigSepFin k (fun i => P (lo + 1 + i.val))) := by
    intro m hm; subst hm
    rw [bigSepFin_succ]
    have h0 : P (lo + (0 : Fin (k + 1)).val) = P lo := by simp
    have hr : (fun i : Fin k => P (lo + i.succ.val)) = (fun i : Fin k => P (lo + 1 + i.val)) := by
      funext i; congr 1; simp; omega
    rw [h0, hr]
  rw [hcast (hi - lo) h1']

public theorem bigSepRange_split {a b c : Nat} (P : Nat → MtIPropFor Extra)
    (h1 : a ≤ b) (h2 : b ≤ c) :
    bigSepRange a c P ⊢ iprop(bigSepRange a b P ∗ bigSepRange b c P) := by
  induction hb : b - a generalizing a b with
  | zero =>
    have hab : a = b := by omega
    subst hab
    rw [bigSepRange_empty P (Nat.le_refl a)]
    exact BI.emp_sep.mpr
  | succ k ih =>
    have hlt1 : a < c := by omega
    have hlt2 : a < b := by omega
    refine (bigSepRange_cons_mp P hlt1).trans ?_
    refine (BI.sep_mono_right (ih (by omega) h2 (by omega))).trans ?_
    refine BI.sep_assoc.mpr.trans ?_
    exact BI.sep_mono_left (bigSepRange_cons_mpr P hlt2)

public theorem bigSepRange_join {a b c : Nat} (P : Nat → MtIPropFor Extra)
    (h1 : a ≤ b) (h2 : b ≤ c) :
    iprop(bigSepRange a b P ∗ bigSepRange b c P) ⊢ bigSepRange a c P := by
  induction hb : b - a generalizing a b with
  | zero =>
    have hab : a = b := by omega
    subst hab
    rw [bigSepRange_empty P (Nat.le_refl a)]
    exact BI.emp_sep.mp
  | succ k ih =>
    have hlt1 : a < c := by omega
    have hlt2 : a < b := by omega
    refine (BI.sep_mono_left (bigSepRange_cons_mp P hlt2)).trans ?_
    refine BI.sep_assoc.mp.trans ?_
    refine (BI.sep_mono_right (ih (by omega) h2 (by omega))).trans ?_
    exact bigSepRange_cons_mpr P hlt1

public theorem bigSepRange_zero_eq {n : Nat} (P : Nat → MtIPropFor Extra) :
    bigSepRange 0 n P = bigSepFin n (fun i => P i.val) := by
  unfold bigSepRange
  have hsub : n - 0 = n := Nat.sub_zero n
  have hcast : ∀ (m : Nat) (hm : m = n),
      bigSepFin m (fun i => P (0 + i.val)) = bigSepFin n (fun i => P i.val) := by
    intro m hm; subst hm; congr 1; funext i; simp
  exact hcast (n - 0) hsub

private theorem mono_chain_le (f : Nat → Nat) (base m : Nat)
    (h : ∀ j < m, f (base + j) ≤ f (base + j + 1)) : f base ≤ f (base + m) := by
  induction m with
  | zero => simp
  | succ m' ih =>
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h m' (by omega)
    exact Nat.le_trans h1 (by simpa [Nat.add_assoc] using h2)

public theorem bigSepRange_partition_mp {W n : Nat} (f : Nat → Nat) (P : Nat → MtIPropFor Extra)
    (hf0 : f 0 = 0) (hfW : f W = n) (hmono : ∀ w < W, f w ≤ f (w + 1)) :
    bigSepFin n (fun i => P i.val) ⊢
      bigSepFin W (fun w => bigSepRange (f w.val) (f (w.val + 1)) P) := by
  rw [← bigSepRange_zero_eq, ← hf0, ← hfW]
  suffices h : ∀ (k base : Nat),
      (∀ j < k, f (base + j) ≤ f (base + j + 1)) →
      bigSepRange (f base) (f (base + k)) P ⊢
        bigSepFin k (fun w => bigSepRange (f (base + w.val)) (f (base + w.val + 1)) P) by
    simpa using h W 0 (fun j hj => by simpa using hmono j hj)
  intro k
  induction k with
  | zero =>
    intro base _
    rw [Nat.add_zero, bigSepRange_empty P (Nat.le_refl _), bigSepFin_zero]
  | succ k' ih =>
    intro base hm
    have hle1 : f base ≤ f (base + 1) := by simpa using hm 0 (by omega)
    have hm' : ∀ j < k', f (base + 1 + j) ≤ f (base + 1 + j + 1) := by
      intro j hj
      have := hm (j + 1) (by omega)
      rwa [show base + (j + 1) = base + 1 + j by omega] at this
    have hle2 : f (base + 1) ≤ f (base + (k' + 1)) := by
      have := mono_chain_le f (base + 1) k' hm'
      rwa [show base + 1 + k' = base + (k' + 1) by omega] at this
    refine (bigSepRange_split P hle1 hle2).trans ?_
    rw [bigSepFin_succ]
    have h0 : bigSepRange (f (base + (0 : Fin (k' + 1)).val))
        (f (base + (0 : Fin (k' + 1)).val + 1)) P = bigSepRange (f base) (f (base + 1)) P := by simp
    have heq_f : (fun w : Fin k' => bigSepRange (f (base + w.succ.val)) (f (base + w.succ.val + 1)) P) =
        (fun w : Fin k' => bigSepRange (f (base + 1 + w.val)) (f (base + 1 + w.val + 1)) P) := by
      funext w
      have ha : base + w.succ.val = base + 1 + w.val := by simp; omega
      rw [ha]
    rw [h0, heq_f, show base + (k' + 1) = base + 1 + k' by omega]
    exact BI.sep_mono .rfl (ih (base + 1) hm')

public theorem bigSepRange_partition_mpr {W n : Nat} (f : Nat → Nat) (P : Nat → MtIPropFor Extra)
    (hf0 : f 0 = 0) (hfW : f W = n) (hmono : ∀ w < W, f w ≤ f (w + 1)) :
    bigSepFin W (fun w => bigSepRange (f w.val) (f (w.val + 1)) P) ⊢
      bigSepFin n (fun i => P i.val) := by
  rw [← bigSepRange_zero_eq, ← hf0, ← hfW]
  suffices h : ∀ (k base : Nat),
      (∀ j < k, f (base + j) ≤ f (base + j + 1)) →
      bigSepFin k (fun w => bigSepRange (f (base + w.val)) (f (base + w.val + 1)) P) ⊢
        bigSepRange (f base) (f (base + k)) P by
    simpa using h W 0 (fun j hj => by simpa using hmono j hj)
  intro k
  induction k with
  | zero =>
    intro base _
    rw [Nat.add_zero, bigSepRange_empty P (Nat.le_refl _), bigSepFin_zero]
  | succ k' ih =>
    intro base hm
    have hle1 : f base ≤ f (base + 1) := by simpa using hm 0 (by omega)
    have hm' : ∀ j < k', f (base + 1 + j) ≤ f (base + 1 + j + 1) := by
      intro j hj
      have := hm (j + 1) (by omega)
      rwa [show base + (j + 1) = base + 1 + j by omega] at this
    have hle2 : f (base + 1) ≤ f (base + (k' + 1)) := by
      have := mono_chain_le f (base + 1) k' hm'
      rwa [show base + 1 + k' = base + (k' + 1) by omega] at this
    rw [bigSepFin_succ]
    have h0 : bigSepRange (f (base + (0 : Fin (k' + 1)).val))
        (f (base + (0 : Fin (k' + 1)).val + 1)) P = bigSepRange (f base) (f (base + 1)) P := by simp
    have heq_f : (fun w : Fin k' => bigSepRange (f (base + w.succ.val)) (f (base + w.succ.val + 1)) P) =
        (fun w : Fin k' => bigSepRange (f (base + 1 + w.val)) (f (base + 1 + w.val + 1)) P) := by
      funext w
      have ha : base + w.succ.val = base + 1 + w.val := by simp; omega
      rw [ha]
    rw [h0, heq_f, show base + (k' + 1) = base + 1 + k' by omega]
    exact (BI.sep_mono .rfl (ih (base + 1) hm')).trans
      (bigSepRange_join P hle1 (by rwa [show base + 1 + k' = base + (k' + 1) by omega]))

public theorem nodesNextFrozen_lookup {gNodes : BitVec 64} {n : Nat} {nexts : List (BitVec 32)}
    (i : Nat) (hi : i < n) :
    nodesNextFrozen (Extra := Extra) gNodes n nexts ⊢
      ptsTo32 (nodeNextAddr gNodes i) .discard (nexts.getD i 0#32) := by
  unfold nodesNextFrozen
  exact bigSepFin_project_pers _ ⟨i, hi⟩

public theorem nodesValFrozen_lookup {gNodes : BitVec 64} {n : Nat} {vals : List (BitVec 64)}
    (i : Nat) (hi : i < n) :
    nodesValFrozen (Extra := Extra) gNodes n vals ⊢
      ptsTo64 (nodeValAddr gNodes i) .discard (vals.getD i 0#64) := by
  unfold nodesValFrozen
  exact bigSepFin_project_pers _ ⟨i, hi⟩

private theorem stackNodesPtsTo_mem_not_own {gNodes : BitVec 64} {xs : List Nat} {idx : Nat}
    {v : BitVec 32} (hmem : idx ∈ xs) :
    iprop(stackNodesPtsTo (Extra := Extra) gNodes xs ∗ ptsTo32 (nodeNextAddr gNodes idx) (.own 1) v) ⊢
      ⌜False⌝ := by
  induction xs with
  | nil => simp at hmem
  | cons a rest ih =>
    simp only [List.mem_cons] at hmem
    unfold stackNodesPtsTo
    rcases hmem with rfl | hrest
    · refine (show _ ⊢ iprop((ptsTo32 (nodeNextAddr gNodes idx) (.own 1) (listHeadIdx rest) ∗
          ptsTo32 (nodeNextAddr gNodes idx) (.own 1) v) ∗ stackNodesPtsTo gNodes rest) by
        mt_start as ⟨⟨h1, h2⟩, h3⟩; mt_frame).trans
        (BI.sep_elim_left.trans (ptsTo32_exclusive _ _ _ _))
    · refine (show _ ⊢ iprop(ptsTo32 (nodeNextAddr gNodes a) (.own 1) (listHeadIdx rest) ∗
          (stackNodesPtsTo gNodes rest ∗ ptsTo32 (nodeNextAddr gNodes idx) (.own 1) v)) by
        mt_start as ⟨⟨h1, h2⟩, h3⟩; mt_frame).trans
        (BI.sep_elim_right.trans (ih hrest))

private def nextInChain : List Nat → Nat → BitVec 32
  | [], _ => 0#32
  | a :: rest, k => if a = k then listHeadIdx rest else nextInChain rest k

private theorem chainOk_nextInChain {xs : List Nat} {n : Nat}
    (hnd : xs.Nodup) (hlt : ∀ k ∈ xs, k < n) :
    ChainOk ((List.range n).map (nextInChain xs)) xs := by
  have hget : ∀ k, k < n → ((List.range n).map (nextInChain xs)).getD k 0#32 = nextInChain xs k := by
    intro k hk
    simp [List.getD, List.getElem?_map, List.getElem?_range hk]
  suffices h : ∀ ys : List Nat, ys.Nodup → (∀ k ∈ ys, k < n) →
      (∀ k ∈ ys, nextInChain xs k = nextInChain ys k) →
      ChainOk ((List.range n).map (nextInChain xs)) ys from
    h xs hnd hlt (fun _ _ => rfl)
  intro ys
  induction ys with
  | nil => intros; trivial
  | cons a rest ih =>
    intro hnd_y hlt_y heq
    obtain ⟨hna, hnd_r⟩ := List.nodup_cons.mp hnd_y
    refine ⟨?_, ?_⟩
    · rw [hget a (hlt_y a (by simp)), heq a (by simp)]
      simp [nextInChain]
    · refine ih hnd_r (fun k hk => hlt_y k (by simp [hk])) (fun k hk => ?_)
      have hne : a ≠ k := fun h => hna (h ▸ hk)
      rw [heq k (by simp [hk])]
      simp [nextInChain, hne]

private theorem stackNodesPtsTo_persist_to_frozen {gNodes : BitVec 64} {xs : List Nat} {n : Nat}
    (hnd : xs.Nodup) (hlt : ∀ k ∈ xs, k < n) :
    stackNodesPtsTo (Extra := Extra) gNodes xs ⊢
      |==> stackNodesFrozen gNodes ((List.range n).map (nextInChain xs)) xs := by
  let nexts := (List.range n).map (nextInChain xs)
  have hchain : ChainOk nexts xs := chainOk_nextInChain hnd hlt
  suffices h : ∀ ys : List Nat, ChainOk nexts ys →
      stackNodesPtsTo (Extra := Extra) gNodes ys ⊢ |==> stackNodesFrozen gNodes nexts ys from
    h xs hchain
  intro ys
  induction ys with
  | nil => intro _; exact BIUpdate.intro
  | cons a rest ih =>
    intro ⟨ha, hrest⟩
    unfold stackNodesPtsTo stackNodesFrozen
    rw [← ha]
    exact bupd_sep_combine (ptsTo32_persist _ _ _) (ih hrest)

private theorem stackNodesFrozen_lookup {gNodes : BitVec 64} {nexts : List (BitVec 32)}
    {xs : List Nat} {k : Nat} (hk : k ∈ xs) :
    stackNodesFrozen (Extra := Extra) gNodes nexts xs ⊢
      ptsTo32 (nodeNextAddr gNodes k) .discard (nexts.getD k 0#32) := by
  induction xs with
  | nil => simp at hk
  | cons a rest ih =>
    simp only [List.mem_cons] at hk
    unfold stackNodesFrozen
    rcases hk with rfl | hrest
    · exact BI.sep_elim_left
    · exact BI.sep_elim_right.trans (ih hrest)

private theorem bigSepFin_of_pers_all {m : Nat} {P : MtIPropFor Extra} [Persistent P]
    {Q : Fin m → MtIPropFor Extra} (h : ∀ i : Fin m, P ⊢ Q i) :
    P ⊢ bigSepFin m Q := by
  induction m with
  | zero => rw [bigSepFin_zero]; mt_start as _; mt_frame
  | succ k ih =>
    rw [bigSepFin_succ]
    exact persistent_sep_dup.mp.trans (BI.sep_mono (h 0) (ih (fun i => h i.succ)))

private theorem setAuth_bigSepFin_mem_all [InConstG Extra (AuthSetUR Nat)]
    {γ : Iris.GName} {S : Nat → Prop} {m : Nat} :
    iprop(setAuth (Extra := Extra) γ S ∗ bigSepFin m (fun i => setElem γ i.val)) ⊢
      ⌜∀ i < m, S i⌝ := by
  have hshift : ∀ (base k : Nat),
      iprop(setAuth (Extra := Extra) γ S ∗ bigSepFin k (fun i => setElem γ (base + i.val))) ⊢
        ⌜∀ j < k, S (base + j)⌝ := by
    intro base k
    induction k generalizing base with
    | zero => exact BI.pure_intro (fun _ hj => by omega)
    | succ k' ih =>
      rw [bigSepFin_succ]
      have heq_f : (fun i : Fin k' => setElem (Extra := Extra) γ (base + i.succ.val)) =
          (fun i : Fin k' => setElem γ ((base + 1) + i.val)) := by
        funext i; congr 1; simp; omega
      rw [heq_f, Fin.val_zero, Nat.add_zero]
      have hSb : iprop(setAuth (Extra := Extra) γ S ∗
          (setElem γ base ∗ bigSepFin k' (fun i => setElem γ ((base + 1) + i.val)))) ⊢ ⌜S base⌝ :=
        BI.sep_assoc.mpr.trans (BI.sep_elim_left.trans (setAuth_elem_mem γ S base))
      have hRest : iprop(setAuth (Extra := Extra) γ S ∗
          (setElem γ base ∗ bigSepFin k' (fun i => setElem γ ((base + 1) + i.val)))) ⊢
          ⌜∀ j < k', S ((base + 1) + j)⌝ :=
        ((BI.sep_mono_right BI.sep_comm.mp).trans
          (BI.sep_assoc.mpr.trans BI.sep_elim_left)).trans (ih (base + 1))
      refine (BI.and_intro hSb hRest).trans (BI.pure_and.mp.trans (BI.pure_mono fun ⟨h1, h2⟩ j hj => ?_))
      cases j with
      | zero => simpa using h1
      | succ j' =>
        have := h2 j' (by omega)
        rwa [show base + 1 + j' = base + (j' + 1) by omega] at this
  have := hshift 0 m
  simpa using this

public theorem sepBigMt_setElem_nodup [InConstG Extra (AuthSetUR Nat)]
    {γ : Iris.GName} (L : List Nat) :
    sepBigMt (Extra := Extra) (L.map (setElem γ)) ⊢ ⌜L.Nodup⌝ := by
  induction L with
  | nil => exact BI.pure_intro List.nodup_nil
  | cons a rest ih =>
    simp only [List.map_cons, sepBigMt_cons]
    have hna : iprop(setElem (Extra := Extra) γ a ∗ sepBigMt (rest.map (setElem γ))) ⊢ ⌜a ∉ rest⌝ := by
      have hmem_false : ∀ (ys : List Nat), a ∈ ys →
          iprop(setElem (Extra := Extra) γ a ∗ sepBigMt (ys.map (setElem γ))) ⊢ ⌜False⌝ := by
        intro ys
        induction ys with
        | nil => intro hm; simp at hm
        | cons b bs ihb =>
          intro hm; simp only [List.mem_cons] at hm
          simp only [List.map_cons, sepBigMt_cons]
          rcases hm with rfl | htl
          · exact BI.sep_assoc.mpr.trans (BI.sep_elim_left.trans (setElem_exclusive γ a))
          · exact ((BI.sep_mono_right BI.sep_comm.mp).trans
              (BI.sep_assoc.mpr.trans BI.sep_elim_left)).trans (ihb htl)
      by_cases h : a ∈ rest
      · exact (hmem_false rest h).trans (BI.pure_mono False.elim)
      · exact BI.pure_intro h
    exact (BI.and_intro hna (BI.sep_elim_right.trans ih)).trans
      (BI.pure_and.mp.trans (BI.pure_mono fun ⟨h1, h2⟩ => List.nodup_cons.mpr ⟨h1, h2⟩))

public theorem bigSepFin_ghostHalf_agree_all [InConstG Extra (GhostVarUR Nat)]
    {m : Nat} (γ : Fin m → Iris.GName) (f g : Fin m → Nat) :
    iprop(bigSepFin (Extra := Extra) m (fun w => ghostHalf (γ w) (f w)) ∗
          bigSepFin m (fun w => ghostHalf (γ w) (g w))) ⊢
      ⌜∀ w, f w = g w⌝ := by
  induction m with
  | zero => exact BI.pure_intro (fun w => Fin.elim0 w)
  | succ k ih =>
    rw [bigSepFin_succ, bigSepFin_succ]
    have h0 : iprop((ghostHalf (Extra := Extra) (γ 0) (f 0) ∗ bigSepFin k (fun i => ghostHalf (γ i.succ) (f i.succ))) ∗
        (ghostHalf (γ 0) (g 0) ∗ bigSepFin k (fun i => ghostHalf (γ i.succ) (g i.succ)))) ⊢
        iprop((ghostHalf (γ 0) (f 0) ∗ ghostHalf (γ 0) (g 0)) ∗
              (bigSepFin k (fun i => ghostHalf (γ i.succ) (f i.succ)) ∗
               bigSepFin k (fun i => ghostHalf (γ i.succ) (g i.succ)))) := by
      mt_start as ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; mt_frame
    refine h0.trans ?_
    refine (BI.and_intro
      (BI.sep_elim_left.trans (ghostHalf_agree (γ 0) (f 0) (g 0)))
      (BI.sep_elim_right.trans (ih (fun i => γ i.succ) (fun i => f i.succ) (fun i => g i.succ)))).trans ?_
    refine BI.pure_and.mp.trans (BI.pure_mono fun ⟨heq0, heqrest⟩ w => ?_)
    cases w using Fin.cases with
    | zero => exact heq0
    | succ i => exact heqrest i

private theorem sumFin_update_add1 {m : Nat} (f : Fin m → Nat) (w : Fin m) :
    sumFin m (fun i => if i = w then f w + 1 else f i) = sumFin m f + 1 := by
  induction m with
  | zero => exact Fin.elim0 w
  | succ k ih =>
    cases w using Fin.cases with
    | zero =>
      simp only [sumFin, ↓reduceIte]
      have hrest : (fun i : Fin k => if i.succ = (0 : Fin (k + 1)) then f 0 + 1 else f i.succ) =
          (fun i : Fin k => f i.succ) := by
        funext i; simp [Fin.succ_ne_zero]
      rw [hrest]; omega
    | succ w' =>
      have hne0 : (0 : Fin (k + 1)) ≠ w'.succ := Ne.symm (Fin.succ_ne_zero w')
      simp only [sumFin, hne0, ↓reduceIte]
      have hrest : (fun i : Fin k => if i.succ = w'.succ then f w'.succ + 1 else f i.succ) =
          (fun i : Fin k => if i = w' then f w'.succ + 1 else f i.succ) := by
        funext i; simp [Fin.succ_inj]
      rw [hrest, ih (fun i => f i.succ) w']; omega

private theorem bigSepFin_ghostHalf_update [InConstG Extra (GhostVarUR Nat)]
    {m : Nat} (E : CoPset) (γ : Fin m → Iris.GName)
    (wcnt : Fin m → Nat) (w : Fin m) (k : Nat) :
    iprop(bigSepFin (Extra := Extra) m (fun i => ghostHalf (γ i) (wcnt i)) ∗
          ghostHalf (γ w) k) ⊢
      |={E, E}=> iprop(⌜wcnt w = k⌝ ∗
        bigSepFin m (fun i => ghostHalf (γ i) (if i = w then k + 1 else wcnt i)) ∗
        ghostHalf (γ w) (k + 1)) := by
  induction m with
  | zero => exact Fin.elim0 w
  | succ n ih =>
    cases w using Fin.cases with
    | zero =>
      rw [bigSepFin_succ, bigSepFin_succ]
      have heq_f : (fun i : Fin n => ghostHalf (Extra := Extra) (γ i.succ)
          (if i.succ = (0 : Fin (n + 1)) then k + 1 else wcnt i.succ)) =
          (fun i : Fin n => ghostHalf (γ i.succ) (wcnt i.succ)) := by
        funext i; simp [Fin.succ_ne_zero]
      simp only [↓reduceIte]
      rw [heq_f]
      refine (BI.and_intro
        ((show _ ⊢ iprop((ghostHalf (Extra := Extra) (γ 0) (wcnt 0) ∗ ghostHalf (γ 0) k) ∗
            bigSepFin n (fun i => ghostHalf (γ i.succ) (wcnt i.succ))) by
          mt_start as ⟨⟨h0, hr⟩, hk⟩; mt_frame).trans
          (BI.sep_elim_left.trans (ghostHalf_agree (γ 0) (wcnt 0) k)))
        .rfl).trans (BI.pure_elim_left fun heq => ?_)
      refine fupd_step (ghostHalf_update_fupd E (γ 0) (wcnt 0) k (k + 1))
        (show _ ⊢ iprop((ghostHalf (Extra := Extra) (γ 0) (wcnt 0) ∗ ghostHalf (γ 0) k) ∗
            bigSepFin n (fun i => ghostHalf (γ i.succ) (wcnt i.succ))) by
          mt_start as ⟨⟨h0, hr⟩, hk⟩; mt_frame) ?_
      mt_start as ⟨⟨h0', hk'⟩, hr⟩
      mt_modintro
      mt_splitl []; · mt_pure; exact heq
      mt_frame
    | succ w' =>
      rw [bigSepFin_succ, bigSepFin_succ]
      have hne0 : (0 : Fin (n + 1)) ≠ w'.succ := Ne.symm (Fin.succ_ne_zero w')
      simp only [hne0, ↓reduceIte]
      have heq_f : (fun i : Fin n => ghostHalf (Extra := Extra) (γ i.succ)
          (if i.succ = w'.succ then k + 1 else wcnt i.succ)) =
          (fun i : Fin n => ghostHalf (γ i.succ) (if i = w' then k + 1 else wcnt i.succ)) := by
        funext i; simp [Fin.succ_inj]
      rw [heq_f]
      refine fupd_step (ih (fun i => γ i.succ) (fun i => wcnt i.succ) w')
        (show _ ⊢ iprop((bigSepFin (Extra := Extra) n (fun i => ghostHalf (γ i.succ) (wcnt i.succ)) ∗
            ghostHalf (γ w'.succ) k) ∗ ghostHalf (γ 0) (wcnt 0)) by
          mt_start as ⟨⟨h0, hr⟩, hk⟩; mt_frame) ?_
      mt_start as ⟨⟨%heq, ⟨hr', hk'⟩⟩, h0⟩
      mt_modintro
      mt_splitl []; · mt_pure; exact heq
      mt_frame

/-! ## 3. Ghost Initialization & The Four Atomic Protocol Transitions -/

section Transitions
variable [InConstG Extra (GhostVarUR Nat)]
  [InConstG Extra (AuthSetUR Nat)]
  [InConstG Extra (OneShotUR (List (BitVec 32)))]
  [InConstG Extra (OneShotUR Unit)]

/-- Allocates the full ghost state bundle for `cas_treiber_stack` and establishes
    `headInv g (tsEmpty.zeroExtend 64)` at the empty stack `[]`. -/
public theorem ghost_init_alloc (gNodes : BitVec 64) (n workers : Nat) :
    (iprop(emp) : MtIPropFor Extra) ⊢
      |==> iprop(∃ g : CasGhost,
        ⌜g.gNodes = gNodes ∧ g.n = n ∧ g.workers = workers⌝ ∗
        headInv g (tsEmpty.zeroExtend 64) ∗
        setAuth (α := Nat) g.γPopped (fun _ => False) ∗
        pending (α := Unit) g.γEmpty ∗
        bigSepFin g.workers (fun w => ghostHalf (g.γWcnt w) 0) ∗
        bigSepFin g.workers (fun w => ghostHalf (g.γWcnt w) 0)) := by
  have halloc_wcnt : ∀ m : Nat,
      (iprop(emp) : MtIPropFor Extra) ⊢
        |==> iprop(∃ γ : Fin m → Iris.GName,
          bigSepFin m (fun w => ghostHalf (γ w) 0) ∗
          bigSepFin m (fun w => ghostHalf (γ w) 0)) := by
    intro m
    induction m with
    | zero =>
      refine Entails.trans ?_ BIUpdate.intro
      mt_start
      mt_exists (fun i : Fin 0 => Fin.elim0 i)
      rw [bigSepFin_zero]
      mt_splitl []; · mt_frame
      mt_frame
    | succ k ih =>
      refine (BI.emp_sep.mpr.trans (bupd_sep_combine (ghostHalf_alloc (α := Nat) 0) ih)).trans
        (BIUpdate.mono ?_)
      mt_start as ⟨⟨%γ0, ⟨h0a, h0b⟩⟩, ⟨%γr, ⟨hra, hrb⟩⟩⟩
      mt_exists (Fin.cases γ0 γr)
      rw [bigSepFin_succ]
      dsimp only
      simp only [Fin.cases_zero, Fin.cases_succ]
      mt_frame
  refine bupd_step (setAuth_alloc (α := Nat) (fun _ => False)) BI.emp_sep.mpr ?_
  refine (BI.sep_elim_left.trans (BI.exists_elim fun γPushed => ?_))
  refine bupd_step (setAuth_alloc (α := Nat) (fun _ => False)) BI.emp_sep.mpr ?_
  refine BI.sep_exists_right.mp.trans (BI.exists_elim fun γPopped => ?_)
  refine bupd_step (pending_alloc (α := List (BitVec 32))) BI.emp_sep.mpr ?_
  refine BI.sep_exists_right.mp.trans (BI.exists_elim fun γFrozen => ?_)
  refine bupd_step (pending_alloc (α := Unit)) BI.emp_sep.mpr ?_
  refine BI.sep_exists_right.mp.trans (BI.exists_elim fun γEmpty => ?_)
  refine bupd_step (halloc_wcnt workers) BI.emp_sep.mpr ?_
  refine BI.sep_exists_right.mp.trans (BI.exists_elim fun γWcnt => ?_)
  mt_start as ⟨⟨hw1, hw2⟩, ⟨hEmpty, ⟨hFrozen, ⟨hPopped, hPushed⟩⟩⟩⟩
  mt_modintro
  mt_exists ({ gNodes := gNodes, n := n, workers := workers,
               γPushed := γPushed, γPopped := γPopped, γFrozen := γFrozen,
               γEmpty := γEmpty, γWcnt := γWcnt } : CasGhost)
  mt_splitl []; · mt_pure; exact ⟨rfl, rfl, rfl⟩
  mt_splitl [hFrozen, hPushed]
  · unfold headInv; mt_apply or_l; unfold headInvPhase1
    mt_exists ([] : List Nat)
    mt_splitl []
    · mt_pure
      refine ⟨List.nodup_nil, fun _ h => by simp at h, ?_⟩
      unfold listHeadIdx tsIdx
      ext i hi; simp [BitVec.truncate]
    mt_splitl [hFrozen]; · mt_exact hFrozen
    mt_splitl [hPushed]
    · rw [setAuth_congr γPushed (S1 := fun k => k ∈ ([] : List Nat)) (S2 := fun _ => False) (fun k => by simp)]
      mt_exact hPushed
    unfold stackNodesPtsTo; mt_frame
  mt_frame

/-- **Transition 1 (Push CAS success):**
    Transfers exclusive `ptsTo32 (nodeNextAddr idx) (.own 1) (tsIdx old)` into `headInv g`,
    transitions `old → tsPack (tsTag old + 1) (ofNat 32 idx)`, and mints `setElem g.γPushed idx`. -/
public theorem ghost_push_cas_ok {g : CasGhost} {E : CoPset} {old : BitVec 64} {idx : Nat}
    (hidx : idx < g.n) :
    iprop(headInv (Extra := Extra) g old ∗
          ptsTo32 (nodeNextAddr g.gNodes idx) (.own 1) (tsIdx old)) ⊢
      |={E, E}=> iprop(headInv g (tsPack (tsTag old + 1#32) (BitVec.ofNat 32 idx)) ∗
                      setElem g.γPushed idx) := by
  unfold headInv
  mt_start as ⟨hinv, hpts⟩
  mt_cases hinv as (h1 | h2)
  · unfold headInvPhase1
    mt_cases h1 as ⟨%xs, ⟨%hmeta, ⟨hpend, ⟨hauth, hnodes⟩⟩⟩⟩
    obtain ⟨hnd, hlt, hhead⟩ := hmeta
    by_cases hm : idx ∈ xs
    · mt_apply elim_pure_false (stackNodesPtsTo_mem_not_own (gNodes := g.gNodes) (v := tsIdx old) hm)
      mt_frame
    · have hins : setAuth (Extra := Extra) g.γPushed (fun k => k ∈ xs) ⊢
          |==> iprop(setAuth g.γPushed (fun k => k ∈ idx :: xs) ∗ setElem g.γPushed idx) := by
        refine (setAuth_insert g.γPushed (k := idx) hm).trans (BIUpdate.mono (BI.sep_mono_left ?_))
        exact entails_of_ac (setAuth_congr g.γPushed (fun k => by simp [List.mem_cons, or_comm]))
      have hstep : iprop(setAuth (Extra := Extra) g.γPushed (fun k => k ∈ xs) ∗
          pending (α := List (BitVec 32)) g.γFrozen ∗ stackNodesPtsTo g.gNodes xs ∗
          ptsTo32 (nodeNextAddr g.gNodes idx) (.own 1) (tsIdx old)) ⊢
          |={E, E}=> iprop((headInvPhase1 g (tsPack (tsTag old + 1#32) (BitVec.ofNat 32 idx)) ∨
            headInvPhase2 g (tsPack (tsTag old + 1#32) (BitVec.ofNat 32 idx))) ∗
            setElem g.γPushed idx) := by
        refine fupd_bupd_step' hins .rfl ?_
        mt_start as ⟨⟨hauth', helem⟩, ⟨hpend, ⟨hnodes, hpts⟩⟩⟩
        mt_modintro
        mt_splitl [hpend, hauth', hnodes, hpts]
        · mt_apply or_l; unfold headInvPhase1
          mt_exists (idx :: xs)
          mt_splitl []
          · mt_pure
            refine ⟨List.nodup_cons.mpr ⟨hm, hnd⟩, ?_, ?_⟩
            · intro k hk; simp only [List.mem_cons] at hk
              rcases hk with rfl | htl
              · exact hidx
              · exact hlt k htl
            · unfold listHeadIdx; rw [tsIdx_tsPack]
          mt_splitl [hpend]; · mt_exact hpend
          mt_splitl [hauth']; · mt_exact hauth'
          rw [stackNodesPtsTo_cons, hhead]
          mt_frame
        · mt_exact helem
      mt_apply hstep; mt_frame
  · unfold headInvPhase2
    mt_cases h2 as ⟨%nexts, ⟨%xs, ⟨%wcnt, ⟨_, ⟨#hshot, ⟨#hfrz, _⟩⟩⟩⟩⟩⟩
    have hdis := nodesNextFrozen_lookup (Extra := Extra) (gNodes := g.gNodes) (n := g.n) (nexts := nexts) idx hidx
    mt_apply elim_pure_false ((BI.sep_mono_left hdis).trans
      (BI.sep_comm.mp.trans (ptsTo32_exclusive (nodeNextAddr g.gNodes idx) .discard (tsIdx old) (nexts.getD idx 0#32))))
    mt_frame

/-- **Transition 2 (Popper load — lazy Phase 1 → Phase 2 handoff):**
    Opens `inv N_handoff (handoffInv g)` inside the popper's `mt_atomic_u64_load` atomic update. -/
public theorem ghost_pop_load_step {g : CasGhost} {N_handoff E : CoPset} {v : BitVec 64}
    (hsub : N_handoff ⊆ E) (hn_pos : 0 < g.n) :
    iprop(inv (Extra := Extra) N_handoff (handoffInv g) ∗ headInv g v) ⊢
      |={E, E}=> iprop(headInv g v ∗
        ∃ nexts : List (BitVec 32), ⌜nexts.length = g.n⌝ ∗
          shot g.γFrozen nexts ∗ nodesNextFrozen g.gNodes g.n nexts ∗
          ((⌜tsIdx v = tsEmpty⌝ ∗ shot g.γEmpty ()) ∨
           ⌜∃ idx < g.n, tsIdx v = BitVec.ofNat 32 idx⌝)) := by
  refine fupd_step (inv_acc_timeless N_handoff E hsub (handoffInv g)) .rfl ?_
  mt_start as ⟨⟨hho, hclose⟩, hhead⟩
  unfold headInv handoffInv
  mt_cases hhead as (h1 | h2)
  · unfold headInvPhase1
    mt_cases h1 as ⟨%xs, ⟨%hmeta, ⟨hpend, ⟨hauth, hnodes⟩⟩⟩⟩
    obtain ⟨hnd, hlt, hhead_eq⟩ := hmeta
    mt_cases hho as (hhoL | hhoR)
    · mt_cases hhoL as ⟨helems, ⟨hpopAuth, ⟨hpendE, hwcnts⟩⟩⟩
      have htrans : iprop(pending (Extra := Extra) (α := List (BitVec 32)) g.γFrozen ∗
          setAuth g.γPushed (fun k => k ∈ xs) ∗ stackNodesPtsTo g.gNodes xs ∗
          bigSepFin g.n (fun i => setElem g.γPushed i.val) ∗
          setAuth (α := Nat) g.γPopped (fun _ => False) ∗ pending (α := Unit) g.γEmpty ∗
          bigSepFin g.workers (fun w => ghostHalf (g.γWcnt w) 0) ∗
          (handoffInv g -∗ |={E \ N_handoff, E}=> emp)) ⊢
          |={E \ N_handoff, E}=> iprop((headInvPhase1 g v ∨ headInvPhase2 g v) ∗
            ∃ nexts : List (BitVec 32), ⌜nexts.length = g.n⌝ ∗
              shot g.γFrozen nexts ∗ nodesNextFrozen g.gNodes g.n nexts ∗
              ((⌜tsIdx v = tsEmpty⌝ ∗ shot g.γEmpty ()) ∨
               ⌜∃ idx < g.n, tsIdx v = BitVec.ofNat 32 idx⌝)) := by
        refine (BI.and_intro
          ((show _ ⊢ iprop((setAuth (Extra := Extra) g.γPushed (fun k => k ∈ xs) ∗
              bigSepFin g.n (fun i => setElem g.γPushed i.val)) ∗
              (pending (α := List (BitVec 32)) g.γFrozen ∗ stackNodesPtsTo g.gNodes xs ∗
               setAuth (α := Nat) g.γPopped (fun _ => False) ∗ pending (α := Unit) g.γEmpty ∗
               bigSepFin g.workers (fun w => ghostHalf (g.γWcnt w) 0) ∗
               (handoffInv g -∗ |={E \ N_handoff, E}=> emp))) by
            mt_start as ⟨hp, ⟨ha, ⟨hn, ⟨he, ⟨hpa, ⟨hpe, ⟨hw, hc⟩⟩⟩⟩⟩⟩⟩; mt_frame).trans
            (BI.sep_elim_left.trans setAuth_bigSepFin_mem_all))
          .rfl).trans (BI.pure_elim_left fun hmem_all => ?_)
        have hperm : xs.Perm (List.range g.n) := by
          have hlen_ge : g.n ≤ xs.length := by
            have h1 : ∀ (l1 l2 : List Nat), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
              intro l1
              induction l1 with
              | nil => intros; simp
              | cons a r ihr =>
                intro l2 hnd1 hsub1
                obtain ⟨l2a, l2b, rfl⟩ := List.append_of_mem (hsub1 a (by simp))
                obtain ⟨hna, hndr⟩ := List.nodup_cons.mp hnd1
                have hsubr : ∀ x ∈ r, x ∈ l2a ++ l2b := by
                  intro x hx
                  have hne : x ≠ a := fun h => hna (h ▸ hx)
                  have := hsub1 x (by simp [hx])
                  simp only [List.mem_append, List.mem_cons] at this ⊢
                  rcases this with hL | rfl | hR
                  · exact Or.inl hL
                  · exact absurd rfl hne
                  · exact Or.inr hR
                have := ihr (l2a ++ l2b) hndr hsubr
                simp only [List.length_cons, List.length_append] at this ⊢; omega
            have := h1 (List.range g.n) xs List.nodup_range (fun x hx => hmem_all x (List.mem_range.mp hx))
            simpa using this
          have hlen_le : xs.length ≤ g.n := nodup_length_le_of_lt hnd hlt
          exact perm_range_of_nodup_lt_length hnd hlt (by omega)
        have hxs_len : xs.length = g.n := by simpa using hperm.length_eq
        have hxs_ne : xs ≠ [] := by intro h; rw [h] at hxs_len; simp at hxs_len; omega
        let nexts : List (BitVec 32) := (List.range g.n).map (nextInChain xs)
        have hnexts_len : nexts.length = g.n := by simp [nexts]
        have hchain : ChainOk nexts xs := chainOk_nextInChain hnd hlt
        have hidx_ex : ∃ idx < g.n, tsIdx v = BitVec.ofNat 32 idx := by
          cases hxs : xs with
          | nil => exact absurd hxs hxs_ne
          | cons k rest =>
            refine ⟨k, hlt k (by simp [hxs]), ?_⟩
            rw [← hhead_eq, hxs]; rfl
        have hfrz_all : stackNodesFrozen (Extra := Extra) g.gNodes nexts xs ⊢
            nodesNextFrozen g.gNodes g.n nexts := by
          unfold nodesNextFrozen
          exact bigSepFin_of_pers_all fun i => stackNodesFrozen_lookup (hmem_all i.val i.isLt)
        refine fupd_bupd_step' (stackNodesPtsTo_persist_to_frozen hnd hlt)
          (show _ ⊢ iprop(stackNodesPtsTo (Extra := Extra) g.gNodes xs ∗
              (pending (α := List (BitVec 32)) g.γFrozen ∗
               setAuth (α := Nat) g.γPopped (fun _ => False) ∗ pending (α := Unit) g.γEmpty ∗
               bigSepFin g.workers (fun w => ghostHalf (g.γWcnt w) 0) ∗
               (handoffInv g -∗ |={E \ N_handoff, E}=> emp))) by
            mt_start as ⟨hp, ⟨_, ⟨hn, ⟨_, ⟨hpa, ⟨hpe, ⟨hw, hc⟩⟩⟩⟩⟩⟩⟩; mt_frame) ?_
        refine fupd_step (pending_shoot_fupd (E \ N_handoff) g.γFrozen nexts)
          (show _ ⊢ iprop(pending (Extra := Extra) (α := List (BitVec 32)) g.γFrozen ∗
              (stackNodesFrozen g.gNodes nexts xs ∗
               setAuth (α := Nat) g.γPopped (fun _ => False) ∗ pending (α := Unit) g.γEmpty ∗
               bigSepFin g.workers (fun w => ghostHalf (g.γWcnt w) 0) ∗
               (handoffInv g -∗ |={E \ N_handoff, E}=> emp))) by
            mt_start as ⟨#hfrz, ⟨hp, ⟨hpa, ⟨hpe, ⟨hw, hc⟩⟩⟩⟩⟩; mt_frame) ?_
        have hclose_fupd : iprop(shot (Extra := Extra) g.γFrozen nexts ∗
            stackNodesFrozen g.gNodes nexts xs ∗
            (handoffInv g -∗ |={E \ N_handoff, E}=> emp)) ⊢ |={E \ N_handoff, E}=> emp := by
          mt_start as ⟨#hs, ⟨#hf, hc⟩⟩
          mt_apply hc; unfold handoffInv; mt_apply or_r
          mt_exists nexts
          mt_splitl []; · mt_pure; exact hnexts_len
          mt_splitl []; · mt_exact hs
          mt_apply hfrz_all; mt_exact hf
        refine fupd_step hclose_fupd
          (show _ ⊢ iprop((shot (Extra := Extra) g.γFrozen nexts ∗
              stackNodesFrozen g.gNodes nexts xs ∗ (handoffInv g -∗ |={E \ N_handoff, E}=> emp)) ∗
              (shot g.γFrozen nexts ∗ stackNodesFrozen g.gNodes nexts xs ∗
               setAuth (α := Nat) g.γPopped (fun _ => False) ∗ pending (α := Unit) g.γEmpty ∗
               bigSepFin g.workers (fun w => ghostHalf (g.γWcnt w) 0))) by
            mt_start as ⟨#hs, ⟨#hf, ⟨hpa, ⟨hpe, ⟨hw, hc⟩⟩⟩⟩⟩; mt_frame) ?_
        mt_start as ⟨_, ⟨#hshot, ⟨#hfrz_xs, ⟨hpopAuth, ⟨hpendE, hwcnts⟩⟩⟩⟩⟩
        mt_modintro
        mt_splitl [hpopAuth, hpendE, hwcnts]
        · mt_apply or_r; unfold headInvPhase2
          mt_exists nexts; mt_exists xs; mt_exists (fun _ : Fin g.workers => 0)
          mt_splitl []
          · mt_pure
            exact ⟨hnexts_len, hnd, hlt, hhead_eq, hchain, by rw [hxs_len, sumFin_zero, Nat.add_zero]⟩
          mt_splitl []; · mt_exact hshot
          mt_splitl []; · mt_apply hfrz_all; mt_exact hfrz_xs
          mt_splitl [hpopAuth]
          · rw [setAuth_congr g.γPopped (S1 := fun k => k < g.n ∧ k ∉ xs) (S2 := fun _ => False) (fun k => by
              constructor
              · intro ⟨hk, hnot⟩; exact hnot (hmem_all k hk)
              · intro hf; exact False.elim hf)]
            mt_exact hpopAuth
          mt_splitl [hwcnts]; · mt_exact hwcnts
          mt_apply or_l
          mt_splitl []; · mt_pure; exact hxs_ne
          mt_exact hpendE
        · mt_exists nexts
          mt_splitl []; · mt_pure; exact hnexts_len
          mt_splitl []; · mt_exact hshot
          mt_splitl []; · mt_apply hfrz_all; mt_exact hfrz_xs
          mt_apply or_r; mt_pure; exact hidx_ex
      mt_apply htrans; mt_frame
    · mt_cases hhoR as ⟨%nexts, ⟨_, ⟨#hshot, _⟩⟩⟩
      mt_apply elim_pure_false (pending_shot_false g.γFrozen nexts); mt_frame
  · unfold headInvPhase2
    mt_cases h2 as ⟨%nexts, ⟨%xs, ⟨%wcnt, ⟨%hmeta, ⟨#hshot, ⟨#hfrz, ⟨hpopAuth, ⟨hwcnts, hempty⟩⟩⟩⟩⟩⟩⟩⟩
    obtain ⟨hnexts_len, hnd, hlt, hhead_eq, hchain, hsum⟩ := hmeta
    mt_cases hho as (hhoL | hhoR)
    · mt_cases hhoL as ⟨_, ⟨_, ⟨hpendE2, _⟩⟩⟩
      mt_cases hempty as (hne_p | heq_s)
      · mt_cases hne_p as ⟨_, hpendE1⟩
        mt_apply elim_pure_false (pending_exclusive (α := Unit) g.γEmpty); mt_frame
      · mt_cases heq_s as ⟨_, #hshotE⟩
        mt_apply elim_pure_false (pending_shot_false g.γEmpty ()); mt_frame
    · mt_cases hhoR as ⟨%nexts', ⟨%hlen', ⟨#hshot', #hfrz'⟩⟩⟩
      have hclose_fupd : iprop(shot (Extra := Extra) g.γFrozen nexts' ∗
          nodesNextFrozen g.gNodes g.n nexts' ∗
          (handoffInv g -∗ |={E \ N_handoff, E}=> emp)) ⊢ |={E \ N_handoff, E}=> emp := by
        mt_start as ⟨#hs', ⟨#hf', hc⟩⟩
        mt_apply hc; unfold handoffInv; mt_apply or_r
        mt_exists nexts'
        mt_splitl []; · mt_pure; exact hlen'
        mt_frame
      have hfin : iprop((shot (Extra := Extra) g.γFrozen nexts' ∗ nodesNextFrozen g.gNodes g.n nexts' ∗
          (handoffInv g -∗ |={E \ N_handoff, E}=> emp)) ∗
          (shot g.γFrozen nexts ∗ nodesNextFrozen g.gNodes g.n nexts ∗
           setAuth (α := Nat) g.γPopped (fun k => k < g.n ∧ k ∉ xs) ∗
           bigSepFin g.workers (fun w => ghostHalf (g.γWcnt w) (wcnt w)) ∗
           ((⌜xs ≠ []⌝ ∗ pending (α := Unit) g.γEmpty) ∨ (⌜xs = []⌝ ∗ shot g.γEmpty ())))) ⊢
          |={E \ N_handoff, E}=> iprop((headInvPhase1 g v ∨ headInvPhase2 g v) ∗
            ∃ nexts0 : List (BitVec 32), ⌜nexts0.length = g.n⌝ ∗
              shot g.γFrozen nexts0 ∗ nodesNextFrozen g.gNodes g.n nexts0 ∗
              ((⌜tsIdx v = tsEmpty⌝ ∗ shot g.γEmpty ()) ∨
               ⌜∃ idx < g.n, tsIdx v = BitVec.ofNat 32 idx⌝)) := by
        refine fupd_step hclose_fupd .rfl ?_
        mt_start as ⟨_, ⟨#hshot, ⟨#hfrz, ⟨hpopAuth, ⟨hwcnts, hempty⟩⟩⟩⟩⟩
        mt_modintro
        mt_cases hempty as (hne_p | heq_s)
        · mt_cases hne_p as ⟨%hxs_ne, hpendE⟩
          have hidx_ex : ∃ idx < g.n, tsIdx v = BitVec.ofNat 32 idx := by
            cases hxs : xs with
            | nil => exact absurd hxs hxs_ne
            | cons k rest =>
              refine ⟨k, hlt k (by simp [hxs]), ?_⟩
              rw [← hhead_eq, hxs]; rfl
          mt_splitl [hpopAuth, hwcnts, hpendE]
          · mt_apply or_r; unfold headInvPhase2
            mt_exists nexts; mt_exists xs; mt_exists wcnt
            mt_splitl []; · mt_pure; exact ⟨hnexts_len, hnd, hlt, hhead_eq, hchain, hsum⟩
            mt_splitl []; · mt_exact hshot
            mt_splitl []; · mt_exact hfrz
            mt_splitl [hpopAuth]; · mt_exact hpopAuth
            mt_splitl [hwcnts]; · mt_exact hwcnts
            mt_apply or_l
            mt_splitl []; · mt_pure; exact hxs_ne
            mt_exact hpendE
          · mt_exists nexts
            mt_splitl []; · mt_pure; exact hnexts_len
            mt_splitl []; · mt_exact hshot
            mt_splitl []; · mt_exact hfrz
            mt_apply or_r; mt_pure; exact hidx_ex
        · mt_cases heq_s as ⟨%hxs_nil, #hshotE⟩
          have hts_emp : tsIdx v = tsEmpty := by rw [← hhead_eq, hxs_nil]; rfl
          mt_splitl [hpopAuth, hwcnts]
          · mt_apply or_r; unfold headInvPhase2
            mt_exists nexts; mt_exists xs; mt_exists wcnt
            mt_splitl []; · mt_pure; exact ⟨hnexts_len, hnd, hlt, hhead_eq, hchain, hsum⟩
            mt_splitl []; · mt_exact hshot
            mt_splitl []; · mt_exact hfrz
            mt_splitl [hpopAuth]; · mt_exact hpopAuth
            mt_splitl [hwcnts]; · mt_exact hwcnts
            mt_apply or_r
            mt_splitl []; · mt_pure; exact hxs_nil
            mt_exact hshotE
          · mt_exists nexts
            mt_splitl []; · mt_pure; exact hnexts_len
            mt_splitl []; · mt_exact hshot
            mt_splitl []; · mt_exact hfrz
            mt_apply or_l
            mt_splitl []; · mt_pure; exact hts_emp
            mt_exact hshotE
      mt_apply hfin; mt_frame

/-- **Transition 3 (Pop CAS success):**
    Pops `idx` off the stack, updates `γWcnt w` from `k` to `k + 1`, mints `setElem g.γPopped idx`,
    and shoots `γEmpty` if the remaining stack is empty. -/
public theorem ghost_pop_cas_ok {g : CasGhost} {E : CoPset} {old : BitVec 64}
    {nexts : List (BitVec 32)} {idx : Nat} {w : Fin g.workers} {k : Nat}
    (hidx : idx < g.n) (hn_bound : g.n < 2 ^ 32 - 1)
    (hhead_old : tsIdx old = BitVec.ofNat 32 idx) :
    iprop(headInv (Extra := Extra) g old ∗ shot g.γFrozen nexts ∗ ghostHalf (g.γWcnt w) k) ⊢
      |={E, E}=> iprop(headInv g (tsPack (tsTag old + 1#32) (nexts.getD idx 0#32)) ∗
                      ghostHalf (g.γWcnt w) (k + 1) ∗ setElem g.γPopped idx) := by
  unfold headInv
  mt_start as ⟨hinv, ⟨#hshot, hwk⟩⟩
  mt_cases hinv as (h1 | h2)
  · unfold headInvPhase1
    mt_cases h1 as ⟨%xs, ⟨_, ⟨hpend, _⟩⟩⟩
    mt_apply elim_pure_false (pending_shot_false g.γFrozen nexts); mt_frame
  · unfold headInvPhase2
    mt_cases h2 as ⟨%nexts0, ⟨%xs, ⟨%wcnt, ⟨%hmeta, ⟨#hshot0, ⟨#hfrz, ⟨hpopAuth, ⟨hwcnts, hempty⟩⟩⟩⟩⟩⟩⟩⟩
    obtain ⟨hnexts0_len, hnd, hlt, hhead_eq, hchain, hsum⟩ := hmeta
    have htrans : iprop(shot (Extra := Extra) g.γFrozen nexts ∗ shot g.γFrozen nexts0 ∗
        nodesNextFrozen g.gNodes g.n nexts0 ∗
        setAuth (α := Nat) g.γPopped (fun j => j < g.n ∧ j ∉ xs) ∗
        bigSepFin g.workers (fun i => ghostHalf (g.γWcnt i) (wcnt i)) ∗
        ((⌜xs ≠ []⌝ ∗ pending (α := Unit) g.γEmpty) ∨ (⌜xs = []⌝ ∗ shot g.γEmpty ())) ∗
        ghostHalf (g.γWcnt w) k) ⊢
        |={E, E}=> iprop((headInvPhase1 g (tsPack (tsTag old + 1#32) (nexts.getD idx 0#32)) ∨
          headInvPhase2 g (tsPack (tsTag old + 1#32) (nexts.getD idx 0#32))) ∗
          ghostHalf (g.γWcnt w) (k + 1) ∗ setElem g.γPopped idx) := by
      refine (BI.and_intro
        (BI.sep_assoc.mpr.trans (BI.sep_elim_left.trans (shot_agree g.γFrozen nexts nexts0)))
        .rfl).trans (BI.pure_elim_left fun hnexts_eq => ?_)
      subst hnexts_eq
      cases hxs : xs with
      | nil =>
        exfalso
        rw [hxs, hhead_old] at hhead_eq
        exact listHeadIdx_ne_tsEmpty_of_lt (rest := []) (by omega : idx < 2 ^ 32 - 1) hhead_eq.symm
      | cons a rest =>
        rw [hxs] at hnd hlt hhead_eq hchain hsum
        have ha_lt : a < g.n := hlt a (by simp)
        have ha_eq : a = idx := by
          have hv : BitVec.ofNat 32 a = BitVec.ofNat 32 idx := by
            rw [← hhead_old, ← hhead_eq]; rfl
          have htn := congrArg BitVec.toNat hv
          simp only [BitVec.toNat_ofNat] at htn
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn
          exact htn
        subst ha_eq
        obtain ⟨hnot_in_rest, hnd_rest⟩ := List.nodup_cons.mp hnd
        obtain ⟨hnext_a, hchain_rest⟩ := hchain
        have hfresh : ¬ (a < g.n ∧ a ∉ (a :: rest)) := by simp
        have hins : setAuth (Extra := Extra) g.γPopped (fun j => j < g.n ∧ j ∉ (a :: rest)) ⊢
            |==> iprop(setAuth g.γPopped (fun j => j < g.n ∧ j ∉ rest) ∗ setElem g.γPopped a) := by
          refine (setAuth_insert g.γPopped (k := a) hfresh).trans (BIUpdate.mono (BI.sep_mono_left ?_))
          refine entails_of_ac (setAuth_congr g.γPopped fun j => ?_)
          simp only [List.mem_cons, not_or]
          constructor
          · rintro (⟨hj, _, hnr⟩ | rfl)
            · exact ⟨hj, hnr⟩
            · exact ⟨hidx, hnot_in_rest⟩
          · intro ⟨hj, hnr⟩
            by_cases hja : j = a
            · exact Or.inr hja
            · exact Or.inl ⟨hj, hja, hnr⟩
        refine fupd_step (bigSepFin_ghostHalf_update E g.γWcnt wcnt w k)
          (show _ ⊢ iprop((bigSepFin (Extra := Extra) g.workers (fun i => ghostHalf (g.γWcnt i) (wcnt i)) ∗
              ghostHalf (g.γWcnt w) k) ∗
              (shot g.γFrozen nexts ∗ nodesNextFrozen g.gNodes g.n nexts ∗
               setAuth (α := Nat) g.γPopped (fun j => j < g.n ∧ j ∉ (a :: rest)) ∗
               ((⌜(a :: rest) ≠ []⌝ ∗ pending (α := Unit) g.γEmpty) ∨
                (⌜(a :: rest) = []⌝ ∗ shot g.γEmpty ())))) by
            mt_start as ⟨#hs, ⟨#hs0, ⟨#hf, ⟨hpa, ⟨hwc, ⟨hem, hwk⟩⟩⟩⟩⟩⟩; mt_frame) ?_
        refine fupd_bupd_step' hins
          (show _ ⊢ iprop(setAuth (Extra := Extra) g.γPopped (fun j => j < g.n ∧ j ∉ (a :: rest)) ∗
              ((⌜wcnt w = k⌝ ∗
                bigSepFin g.workers (fun i => ghostHalf (g.γWcnt i) (if i = w then k + 1 else wcnt i)) ∗
                ghostHalf (g.γWcnt w) (k + 1)) ∗
               shot g.γFrozen nexts ∗ nodesNextFrozen g.gNodes g.n nexts ∗
               ((⌜(a :: rest) ≠ []⌝ ∗ pending (α := Unit) g.γEmpty) ∨
                (⌜(a :: rest) = []⌝ ∗ shot g.γEmpty ())))) by
            mt_start as ⟨hwres, ⟨#hs, ⟨#hf, ⟨hpa, hem⟩⟩⟩⟩; mt_frame) ?_
        mt_start as ⟨⟨hpopAuth', helem⟩, ⟨⟨%hwk_eq, ⟨hwcnts', hwk'⟩⟩, ⟨#hshot, ⟨#hfrz, hempty⟩⟩⟩⟩
        let wcnt' : Fin g.workers → Nat := fun i => if i = w then k + 1 else wcnt i
        have hsum' : rest.length + sumFin g.workers wcnt' = g.n := by
          have hup : wcnt' = fun i => if i = w then wcnt w + 1 else wcnt i := by
            funext i; simp [wcnt', hwk_eq]
          rw [hup, sumFin_update_add1]
          simp only [List.length_cons] at hsum; omega
        have hhead_rest : listHeadIdx rest = tsIdx (tsPack (tsTag old + 1#32) (nexts.getD a 0#32)) := by
          rw [tsIdx_tsPack, hnext_a]
        have hlt_rest : ∀ j ∈ rest, j < g.n := fun j hj => hlt j (by simp [hj])
        mt_cases hempty as (hne_p | heq_s)
        · mt_cases hne_p as ⟨_, hpendE⟩
          cases hrest : rest with
          | nil =>
            have hshoot : iprop(pending (Extra := Extra) (α := Unit) g.γEmpty ∗
                setAuth (α := Nat) g.γPopped (fun j => j < g.n ∧ j ∉ ([] : List Nat)) ∗
                bigSepFin g.workers (fun i => ghostHalf (g.γWcnt i) (wcnt' i)) ∗
                shot g.γFrozen nexts ∗ nodesNextFrozen g.gNodes g.n nexts ∗
                ghostHalf (g.γWcnt w) (k + 1) ∗ setElem g.γPopped a) ⊢
                |={E, E}=> iprop((headInvPhase1 g (tsPack (tsTag old + 1#32) (nexts.getD a 0#32)) ∨
                  headInvPhase2 g (tsPack (tsTag old + 1#32) (nexts.getD a 0#32))) ∗
                  ghostHalf (g.γWcnt w) (k + 1) ∗ setElem g.γPopped a) := by
              refine fupd_step (pending_shoot_fupd E g.γEmpty ()) .rfl ?_
              mt_start as ⟨#hshotE, ⟨hpa, ⟨hwc, ⟨#hs, ⟨#hf, ⟨hwk1, hel⟩⟩⟩⟩⟩⟩
              mt_modintro
              mt_splitl [hpa, hwc]
              · mt_apply or_r; unfold headInvPhase2
                mt_exists nexts; mt_exists ([] : List Nat); mt_exists wcnt'
                mt_splitl []
                · mt_pure
                  exact ⟨hnexts0_len, List.nodup_nil, fun _ h => by simp at h,
                    by simpa [hrest] using hhead_rest, trivial, by simpa [hrest] using hsum'⟩
                mt_splitl []; · mt_exact hs
                mt_splitl []; · mt_exact hf
                mt_splitl [hpa]; · mt_exact hpa
                mt_splitl [hwc]; · mt_exact hwc
                mt_apply or_r
                mt_splitl []; · mt_pure; rfl
                mt_exact hshotE
              · mt_frame
            subst hrest
            mt_apply hshoot; mt_frame
          | cons b rest' =>
            mt_modintro
            mt_splitl [hpopAuth', hwcnts', hpendE]
            · mt_apply or_r; unfold headInvPhase2
              mt_exists nexts; mt_exists (b :: rest'); mt_exists wcnt'
              mt_splitl []
              · mt_pure
                exact ⟨hnexts0_len, by simpa [hrest] using hnd_rest,
                  by simpa [hrest] using hlt_rest, by simpa [hrest] using hhead_rest,
                  by simpa [hrest] using hchain_rest, by simpa [hrest] using hsum'⟩
              mt_splitl []; · mt_exact hshot
              mt_splitl []; · mt_exact hfrz
              mt_splitl [hpopAuth']
              · subst hrest; mt_exact hpopAuth'
              mt_splitl [hwcnts']; · mt_exact hwcnts'
              mt_apply or_l
              mt_splitl []; · mt_pure; simp
              mt_exact hpendE
            · mt_frame
        · mt_cases heq_s as ⟨%habs, _⟩
          simp at habs
    mt_apply htrans; mt_frame

/-- **Transition 4 (Final check in `c_main`):**
    Combines `shot γFrozen nexts`, `shot γEmpty ()`, and all `workers` pop-worker `γWcnt` halves
    against `headInv g v` to prove `tsIdx v = tsEmpty ∧ sumFin g.workers f = g.n`. -/
public theorem ghost_final_load_check {g : CasGhost} {E : CoPset} {v : BitVec 64}
    {nexts : List (BitVec 32)} {f : Fin g.workers → Nat} :
    iprop(headInv (Extra := Extra) g v ∗ shot g.γFrozen nexts ∗ shot g.γEmpty () ∗
          bigSepFin g.workers (fun w => ghostHalf (g.γWcnt w) (f w))) ⊢
      |={E, E}=> iprop(headInv g v ∗ ⌜tsIdx v = tsEmpty ∧ sumFin g.workers f = g.n⌝) := by
  unfold headInv
  mt_start as ⟨hinv, ⟨#hshotF, ⟨#hshotE, hfs⟩⟩⟩
  mt_cases hinv as (h1 | h2)
  · unfold headInvPhase1
    mt_cases h1 as ⟨%xs, ⟨_, ⟨hpend, _⟩⟩⟩
    mt_apply elim_pure_false (pending_shot_false g.γFrozen nexts); mt_frame
  · unfold headInvPhase2
    mt_cases h2 as ⟨%nexts0, ⟨%xs, ⟨%wcnt, ⟨%hmeta, ⟨#hshot0, ⟨#hfrz, ⟨hpopAuth, ⟨hwcnts, hempty⟩⟩⟩⟩⟩⟩⟩⟩
    obtain ⟨hnexts0_len, hnd, hlt, hhead_eq, hchain, hsum⟩ := hmeta
    mt_cases hempty as (hne_p | heq_s)
    · mt_cases hne_p as ⟨_, hpendE⟩
      mt_apply elim_pure_false (pending_shot_false g.γEmpty ()); mt_frame
    · mt_cases heq_s as ⟨%hxs_nil, #hshotE0⟩
      have hfin : iprop(bigSepFin (Extra := Extra) g.workers (fun w => ghostHalf (g.γWcnt w) (wcnt w)) ∗
          bigSepFin g.workers (fun w => ghostHalf (g.γWcnt w) (f w)) ∗
          shot g.γFrozen nexts0 ∗ nodesNextFrozen g.gNodes g.n nexts0 ∗
          setAuth (α := Nat) g.γPopped (fun k => k < g.n ∧ k ∉ xs) ∗ shot g.γEmpty ()) ⊢
          |={E, E}=> iprop((headInvPhase1 g v ∨ headInvPhase2 g v) ∗
            ⌜tsIdx v = tsEmpty ∧ sumFin g.workers f = g.n⌝) := by
        refine (BI.and_intro (BI.sep_assoc.mpr.trans (BI.sep_elim_left.trans
            (bigSepFin_ghostHalf_agree_all g.γWcnt wcnt f))) .rfl).trans
          (BI.pure_elim_left fun hwf => ?_)
        have hts_emp : tsIdx v = tsEmpty := by rw [← hhead_eq, hxs_nil]; rfl
        have hsum_f : sumFin g.workers f = g.n := by
          rw [← sumFin_congr hwf]
          simpa [hxs_nil] using hsum
        mt_start as ⟨hwcnts, ⟨_, ⟨#hshot0, ⟨#hfrz, ⟨hpopAuth, #hshotE0⟩⟩⟩⟩⟩
        mt_modintro
        mt_splitl [hwcnts, hpopAuth]
        · mt_apply or_r; unfold headInvPhase2
          mt_exists nexts0; mt_exists xs; mt_exists wcnt
          mt_splitl []; · mt_pure; exact ⟨hnexts0_len, hnd, hlt, hhead_eq, hchain, hsum⟩
          mt_splitl []; · mt_exact hshot0
          mt_splitl []; · mt_exact hfrz
          mt_splitl [hpopAuth]; · mt_exact hpopAuth
          mt_splitl [hwcnts]; · mt_exact hwcnts
          mt_apply or_r
          mt_splitl []; · mt_pure; exact hxs_nil
          mt_exact hshotE0
        · mt_pure; exact ⟨hts_emp, hsum_f⟩
      mt_apply hfin; mt_frame

/-- Introduces `handoffInv g` in its initial phase-1 handoff state (all `n` nodes pushed). -/
public theorem handoffInv_intro_phase1 (g : CasGhost) :
    iprop(bigSepFin (Extra := Extra) g.n (fun i => setElem g.γPushed i.val) ∗
          setAuth (α := Nat) g.γPopped (fun _ => False) ∗
          pending (α := Unit) g.γEmpty ∗
          bigSepFin g.workers (fun w => ghostHalf (g.γWcnt w) 0)) ⊢
      handoffInv g := by
  unfold handoffInv
  exact BI.or_intro_l

end Transitions

/-- Freezes all `n` node `.val` slots into persistent `nodesValFrozen`. -/
public theorem nodesValFrozen_of_ptsTo64 (gNodes : BitVec 64) (n : Nat) (vals : List (BitVec 64)) :
    bigSepFin (Extra := Extra) n (fun i => ptsTo64 (nodeValAddr gNodes i.val) (.own 1) (vals.getD i.val 0#64)) ⊢
      |==> nodesValFrozen gNodes n vals := by
  unfold nodesValFrozen
  exact bigSepFin_bupd _ _ (fun i => ptsTo64_persist (nodeValAddr gNodes i.val) (.own 1) (vals.getD i.val 0#64))
end BaseHelpers

end CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStack
