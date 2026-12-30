/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64

/-!
# Shared AtomSep Separation-Logic & AArch64 ABI Combinators (`LibsignalBinary.Proofs.Common.AtomSepHoareBase`)

Consolidates the most frequently copy-pasted AtomSep Hoare-logic plumbing across
`LibsignalBinary/Proofs/{Spqr,Protocol,Cli,Crypto}/`:
1. `Reaches` pure/existential/frame/bupd combinators (`reaches_pure_4th`, `reaches_pull_pure_4`,
   `reaches_contradict_false`, `reaches_perm_from_2nd`, `mono_rest`, `bupd_rest`, `entails_bupd`,
   `keep_pure`, `stackBelow_dup_bound`);
2. Contiguous uninitialized-memory and 64-bit word-pair helpers (`ptsToU64_pair_eq`,
   `add_ofNat_bound`, `bv_add_ofNat_add`, `UninitSegments`, `ptsToUninit_eq_segments`,
   `reaches_forget_ptsTo`, `reaches_merge_uninit`, `reaches_split_uninit`, `reaches_mat_uninit`);
3. Callee-saved SIMD preservation (`SimdCalleeSaved`) and `ldp` readSlice pair helpers.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Common.AtomSepHoareBase

open Arm64 (leBytes64 word64OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Entails MachineRegs CalleeSavedPreserved StackBelow Reaches
  emp ptsTo ptsToU64 ptsToUninit regsOwn
  sepConj_assoc emp_sepConj sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right
  sepAnd_intro pers_and_eq_sepConj sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  false_elim bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_sepConj
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
)
open AtomSep.Pure (readSlice)

/-! ## 1. `Reaches`, `Entails`, & Update-Modality Combinators -/

/-- Lift a plain entailment into a view-shift entailment. -/
theorem entails_bupd {P Q : SepProp} (h : P ⊢ Q) : P ⊢ |==> Q :=
  Entails.trans h (bupd_intro Q)

/-- Duplicate a pure fact entailed by `P` without consuming `P`. -/
theorem keep_pure {P : SepProp} {φ : Prop} (h : P ⊢ ⌜φ⌝) : P ⊢ ⌜φ⌝ ∗ P := by
  rw [← pers_and_eq_sepConj]
  exact sepAnd_intro h Entails.rfl

/-- Extract the `cap ≤ sp.toNat` bound from `StackBelow sp cap` while preserving it. -/
theorem stackBelow_dup_bound (sp : BitVec 64) (cap : Nat) :
    StackBelow sp cap ⊢ ⌜cap ≤ sp.toNat⌝ ∗ StackBelow sp cap := by
  unfold StackBelow
  apply pure_sepConj_elim_left; intro h
  exact pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)

/-- Close any `Reaches` goal whose precondition entails `⌜False⌝`. -/
theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hf : R ⊢ ⌜False⌝) :
    Reaches onExit pc R post :=
  Reaches.mono_pre (Entails.trans hf (false_elim (⌜False⌝ ∗ emp))) (Reaches.pure_left False.elim)

/-- Extract a pure proposition sitting in the 4th conjunct of a `Reaches` precondition. -/
theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post := by
  have h : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) = (⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest)) := by sep_perm
  rw [h]
  exact Reaches.pure_left hk

/-- Extract a pure proposition sitting in the 4th conjunct while keeping the 3-part prefix. -/
theorem reaches_pull_pure_4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  reaches_pure_4th hk

/-- Permute the tail behind the `(ctx ∗ regsOwn rb)` prefix of a `Reaches` goal. -/
theorem reaches_perm_from_2nd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C R P_rest Q_rest : SepProp} {post : BitVec 64 → SepProp}
    (hreach : Reaches onExit pc (C ∗ R ∗ Q_rest) post)
    (hperm : P_rest ⊢ Q_rest) :
    Reaches onExit pc (C ∗ R ∗ P_rest) post :=
  Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hperm)) hreach

/-- Monotonicity on the tail behind `(ctx ∗ regsOwn rb)`. -/
theorem mono_rest {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb_cur : MachineRegs} {P_rest Q_rest : SepProp}
    {post : BitVec 64 → SepProp}
    (hreach : Reaches onExit pc (ctx ∗ regsOwn rb_cur ∗ Q_rest) post)
    (hmono : P_rest ⊢ Q_rest) :
    Reaches onExit pc (ctx ∗ regsOwn rb_cur ∗ P_rest) post :=
  reaches_perm_from_2nd hreach hmono

/-- View-shift the tail behind `(A ∗ B)` using `Reaches.bupd_pre`. -/
theorem reaches_bupd_rest {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B P_rest Q_rest : SepProp} {post : BitVec 64 → SepProp}
    (hupd : P_rest ⊢ |==> Q_rest)
    (hreach : Reaches onExit pc (A ∗ B ∗ Q_rest) post) :
    Reaches onExit pc (A ∗ B ∗ P_rest) post := by
  refine Reaches.bupd_left ?_ hreach
  exact Entails.trans (sepConj_mono_right A (Entails.trans (sepConj_mono_right B hupd)
    (bupd_frame_l B Q_rest))) (bupd_frame_l A (B ∗ Q_rest))

/-- Apply a view shift (`⊢ |==>`) to the tail behind `(ctx ∗ regsOwn rb)`. -/
theorem bupd_rest {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb_cur : MachineRegs} {P_rest Q_rest : SepProp}
    {post : BitVec 64 → SepProp}
    (hupd : P_rest ⊢ |==> Q_rest)
    (hreach : Reaches onExit pc (ctx ∗ regsOwn rb_cur ∗ Q_rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb_cur ∗ P_rest) post :=
  reaches_bupd_rest hupd hreach

/-- Combine two view shifts across a separating conjunction. -/
theorem bupd_sepConj_mono {A A' B B' : SepProp}
    (hA : A ⊢ |==> A') (hB : B ⊢ |==> B') :
    (A ∗ B) ⊢ |==> (A' ∗ B') :=
  Entails.trans (sepConj_mono hA hB) (bupd_sepConj A' B')

/-! ## 2. Address Arithmetic, Word-Pair, & `ptsToUninit` Segment Combinators -/

/-- Pointer-addition non-wrap propagation (`ptr + n1 + n2 ≤ 2^64`). -/
theorem add_ofNat_bound {ptr : BitVec 64} {n1 n2 : Nat}
    (hbnd : ptr.toNat + (n1 + n2) ≤ 2 ^ 64) :
    (ptr + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
  by_cases hn2 : n2 = 0
  · subst hn2
    have := (ptr + BitVec.ofNat 64 n1).isLt
    omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ptr.toNat + n1 < 2 ^ 64)]
    omega

/-- Fuse two `BitVec.ofNat 64` additions onto a base pointer. -/
theorem bv_add_ofNat_add (ptr : BitVec 64) (a b : Nat) :
    ptr + BitVec.ofNat 64 a + BitVec.ofNat 64 b = ptr + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- Combine two adjacent `ptsToU64` words into one 16-byte `ptsTo` slice. -/
theorem ptsToU64_pair_eq (addr a b : BitVec 64) :
    (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) =
      ptsTo addr .full (leBytes64 a ++ leBytes64 b) := by
  have hlen1 : (leBytes64 a).length = 8 := by simp [leBytes64]
  have hlen2 : (leBytes64 b).length = 8 := by simp [leBytes64]
  have happ := ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b)
    (by rw [hlen1, hlen2]; decide)
  rw [hlen1] at happ
  exact happ.symm

/-- Recursive contiguous sequence of `ptsToUninit` segments starting at `base`. -/
@[expose] def UninitSegments (base : BitVec 64) : List Nat → SepProp
  | [] => emp
  | [n] => ptsToUninit base n
  | n :: ns => ptsToUninit base n ∗ UninitSegments (base + BitVec.ofNat 64 n) ns

/-- Sum of segment lengths. -/
@[expose] def listNatSum : List Nat → Nat
  | [] => 0
  | n :: ns => n + listNatSum ns

/-- Split or merge a contiguous `ptsToUninit` region into arbitrary segment sizes in one rewrite. -/
theorem ptsToUninit_eq_segments :
    ∀ (ns : List Nat) (base : BitVec 64), listNatSum ns ≤ 2 ^ 64 →
      ptsToUninit base (listNatSum ns) = UninitSegments base ns
  | [], base, _ => by
    change ptsToUninit base 0 = emp
    exact ptsToUninit_zero base
  | [n], base, _ => by
    change ptsToUninit base (n + 0) = ptsToUninit base n
    rw [Nat.add_zero]
  | n :: m :: rest, base, hsum => by
    have hsum' : n + (m + listNatSum rest) ≤ 2 ^ 64 := hsum
    change ptsToUninit base (n + (m + listNatSum rest)) =
      ptsToUninit base n ∗ UninitSegments (base + BitVec.ofNat 64 n) (m :: rest)
    rw [ptsToUninit_add (addr := base) (m := n) (n := m + listNatSum rest) hsum']
    rw [← ptsToUninit_eq_segments (m :: rest) (base + BitVec.ofNat 64 n) (by
      change m + listNatSum rest ≤ 2 ^ 64; omega)]
    rfl

/-- Forget a full `ptsTo` byte slice into `ptsToUninit` inside a `Reaches` precondition. -/
theorem reaches_forget_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    {post : BitVec 64 → SepProp}
    (hlen : bs.length = n)
    (hP : P ⊢ ptsTo addr .full bs ∗ R)
    (hk : Reaches onExit pc (ptsToUninit addr n ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.bupd_left (Entails.trans hP ?_) hk
  refine Entails.trans (sepConj_mono_left R ?_) (bupd_frame_r _ _)
  rw [← hlen]
  exact ptsTo_uninit_of_full addr bs

/-- Materialize arbitrary bytes of exact length `n` out of `ptsToUninit addr n`. -/
theorem reaches_mat_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (n : Nat) {post : BitVec 64 → SepProp}
    (hP : P ⊢ ptsToUninit addr n ∗ R)
    (hk : ∀ bs : List (BitVec 8), bs.length = n →
      Reaches onExit pc (ptsTo addr .full bs ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hP (Reaches.materialize_uninit addr n hk)

/-- Split `ptsToUninit addr (m + n)` inside a `Reaches` precondition. -/
theorem reaches_split_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (m n : Nat) (hmn : m + n ≤ 2 ^ 64)
    {post : BitVec 64 → SepProp}
    (hP : P ⊢ ptsToUninit addr (m + n) ∗ R)
    (hk : Reaches onExit pc
      (ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hP ?_) hk
  rw [ptsToUninit_add (addr := addr) (m := m) (n := n) hmn, sepConj_assoc]
  exact Entails.rfl

/-- Merge two adjacent `ptsToUninit` regions inside a `Reaches` precondition. -/
theorem reaches_merge_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (m n : Nat) (hmn : m + n ≤ 2 ^ 64)
    {post : BitVec 64 → SepProp}
    (hP : P ⊢ ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n ∗ R)
    (hk : Reaches onExit pc (ptsToUninit addr (m + n) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hP ?_) hk
  rw [← sepConj_assoc, ← ptsToUninit_add (addr := addr) (m := m) (n := n) hmn]
  exact Entails.rfl

/-! ## 3. Callee-Saved SIMD Register Preservation & `ldp` Pair Helpers -/

/-- Preservation of AAPCS64 callee-saved SIMD low halves `d8..d15` between register banks. -/
@[expose] def SimdCalleeSaved (rb0 rb1 : MachineRegs) : Prop :=
  rb1.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 ∧
  rb1.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
  rb1.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧
  rb1.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
  rb1.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧
  rb1.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
  rb1.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧
  rb1.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

theorem simdCalleeSaved_rfl (rb : MachineRegs) : SimdCalleeSaved rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem simdCalleeSaved_trans {a b c : MachineRegs}
    (h1 : SimdCalleeSaved a b) (h2 : SimdCalleeSaved b c) :
    SimdCalleeSaved a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2⟩

theorem simdCalleeSaved_of_cs {a b : MachineRegs} (h : CalleeSavedPreserved a b) :
    SimdCalleeSaved a b :=
  ⟨h.d8_eq, h.d9_eq, h.d10_eq, h.d11_eq, h.d12_eq, h.d13_eq, h.d14_eq, h.d15_eq⟩

theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold readSlice leBytes64
  rfl

theorem ldp_pair_fst (a b : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  rw [readSlice_leBytes64_pair]; simp

theorem ldp_pair_snd (a b : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  rw [readSlice_leBytes64_pair]; simp

end LibsignalBinary.Proofs.Common.AtomSepHoareBase
