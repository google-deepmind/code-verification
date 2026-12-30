/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import SpecsX86.Linux
public import ProofLib.X86.Effects.SubroutineCt
public import ProofLib.X86.ABI.Contract
import ProofLib.X86.Sep.Tactics
import ProofLib.X86.Logic.SepProp

/-!
# Functional Adequacy Bridge into `SpecsX86.subroutine_ok_with` (`ProofLib.X86.Effects.SubroutineOk`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib.X86:Proof`, zero `Iris` and
  zero `Arm64` imports).
- **Purpose**: Bridges sealed `X86.Reaches` and `ProofLib.X86.ABI.FnSpecAt` subroutine proofs into
  the trusted ground functional correctness judgment `SpecsX86.subroutine_ok_with .sysv` (including
  specialization to `X86.Program.pureMem`, `SpecsX86.ElfCodeLoaded img`, and
  `fun s => SpecsX86.WellFormedEntry s ∧ s.cpu.Valid`).
- **Contents**:
  1. Additional `SpecsX86.SepProp` ↔ `X86.SepProp` bridge lemmas (`groundHoldsExact_{sepExists,
     pointsTo64RO,memRegion,memRegion_bupd,stackFrame,stackFrame_bupd}`, `groundHoldsAt_{to_emp,
     peel_pure,to_sepExists,peel_sepExists,peel_ptsToU64,peel_stackBytes,to_pointsToBytesRO,
     to_pointsTo64,to_memRegion,to_stackFrame}`), extending `ProofLib.X86.Effects.SubroutineCt`.
  2. `ElfCodeLoaded img m` helpers (`elfFrozenDom`, `elfCodeLoaded_frozenDom`,
     `memPool_carve_rx_to_codeAt`, `memPool_carve_ro_to_ptsToRO`, `memPool_carve_rx_to_ptsToRO`,
     `elfCodeLoaded_memPool_to_codeAt`, `elfCodeLoaded_memPool_to_ptsToRO`).
  3. Adequacy bridges (`RegsCallingConventionNoMxcsr`, `callingConventionPreserved_of_regs_fs_gs`,
     `callingConventionPreserved_of_regs_noMxcsr`, `subroutine_ok_with_of_reaches`,
     `subroutine_ok_with_elf_of_reaches`, `subroutine_ok_with_of_fnSpecAt_dep`,
     `subroutine_ok_with_elf_of_fnSpecAt_dep`, `subroutine_ok_with_of_fnSpecAt`,
     `subroutine_ok_with_elf_of_fnSpecAt`).
-/

set_option autoImplicit false

public section

namespace X86.Effects

open AsmCore (Perm)
open AsmCore.Process (ElfImage)
open X86
open ProofLib.X86.ABI
open ProofLib.X86.V4
open scoped SpecsX86

/-! ## 1. Additional `SpecsX86.SepProp` → `X86.SepProp` (`GroundHoldsExact`) Lemmas -/

theorem groundHoldsExact_sepExists {α : Sort _} {P : α → SpecsX86.SepProp} {Q : α → X86.SepProp}
    {h : SpecsX86.Heap}
    (hQ : ∀ a hx, (P a).holds hx → X86.GroundHoldsExact (toGroundHeap hx) (Q a))
    (hh : (∃∗ a, P a).holds h) :
    X86.GroundHoldsExact (toGroundHeap h) (X86.sepExists Q) := by
  rcases hh with ⟨a, ha⟩
  exact (hQ a h ha).exists_intro a

theorem groundHoldsExact_pointsTo64RO {a v : BitVec 64} {h : SpecsX86.Heap}
    (hh : (a ↦₆₄ᵣ v).holds h) :
    X86.GroundHoldsExact (toGroundHeap h) (X86.ptsToU64 a .discarded v) := by
  have h8 : (a ↦ᵣ AsmCore.leBytes64 v).holds h := by
    unfold SpecsX86.pointsTo64RO at hh
    rcases hh with ⟨h0, r0, hd0, rfl, hh0, r1⟩
    rcases r1 with ⟨h1, r2, hd1, rfl, hh1, r3⟩
    rcases r3 with ⟨h2, r4, hd2, rfl, hh2, r5⟩
    rcases r5 with ⟨h3, r6, hd3, rfl, hh3, r7⟩
    rcases r7 with ⟨h4, r8, hd4, rfl, hh4, r9⟩
    rcases r9 with ⟨h5, r10, hd5, rfl, hh5, r11⟩
    rcases r11 with ⟨h6, h7, hd6, rfl, hh6, hh7⟩
    have hadd : ∀ (k : Nat), a + BitVec.ofNat 64 k + 1#64 = a + BitVec.ofNat 64 (k + 1) := by
      intro k; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
    have h0' : a + 0#64 = a := by simp
    rw [h0'] at hh0
    refine ⟨h0, _, hd0, rfl, hh0, ?_⟩
    rw [show a + 1#64 = a + BitVec.ofNat 64 1 from rfl]
    refine ⟨h1, _, hd1, rfl, hh1, ?_⟩
    rw [hadd 1]
    refine ⟨h2, _, hd2, rfl, hh2, ?_⟩
    rw [hadd 2]
    refine ⟨h3, _, hd3, rfl, hh3, ?_⟩
    rw [hadd 3]
    refine ⟨h4, _, hd4, rfl, hh4, ?_⟩
    rw [hadd 4]
    refine ⟨h5, _, hd5, rfl, hh5, ?_⟩
    rw [hadd 5]
    refine ⟨h6, _, hd6, rfl, hh6, ?_⟩
    rw [hadd 6]
    refine ⟨h7, SpecsX86.Heap.empty, ?_, ?_, hh7, rfl⟩
    · exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr rfl, fun _ _ => Or.inr rfl,
        fun _ _ _ _ hc => by rcases hc with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h⟩
    · rcases h7 with ⟨p, au, fr⟩
      simp only [SpecsX86.Heap.union, SpecsX86.Heap.empty]
      congr 1
      · funext x; cases p x <;> rfl
      · funext x; cases au x <;> rfl
      · funext x y; cases fr x y <;> rfl
  exact groundHoldsExact_pointsToBytesRO (by simp [AsmCore.leBytes64]) h8

/-- Lift a ground `SpecsX86.memRegion base len` heap into `∃ₛ bs, ⌜bs.length = len⌝ ∗ ptsTo base .full bs`. -/
theorem groundHoldsExact_memRegion {base : BitVec 64} {len : Nat} {h : SpecsX86.Heap}
    (hlen : len ≤ 2 ^ 64) (hh : (SpecsX86.memRegion base len).holds h) :
    X86.GroundHoldsExact (toGroundHeap h)
      (X86.sepExists fun bs : List (BitVec 8) =>
        X86.sepConj (X86.pure (bs.length = len)) (X86.ptsTo base .full bs)) := by
  rcases hh with ⟨m, rfl⟩
  let bs : List (BitVec 8) := List.ofFn (fun i : Fin len => m.read8 (base + BitVec.ofNat 64 i.val))
  have hbsLen : bs.length = len := List.length_ofFn
  have hpts : X86.GroundHoldsExact (toGroundHeap (SpecsX86.regionHeap base len m))
      (X86.ptsTo base .full bs) := by
    have heq : toGroundHeap (SpecsX86.regionHeap base len m) =
        { phys := fun a =>
            if hlt : (a - base).toNat < bs.length then some (.rw (bs[(a - base).toNat]'hlt))
            else none } := by
      simp only [toGroundHeap, SpecsX86.regionHeap, SpecsX86.InRegion]
      congr 1
      funext a
      by_cases hlt : (a - base).toNat < len
      · have hlt' : (a - base).toNat < bs.length := hbsLen ▸ hlt
        simp only [hlt, hlt', ↓reduceIte, ↓reduceDIte, Option.map, toGroundCell, bs,
          List.getElem_ofFn]
        congr 2
        have hba : base + BitVec.ofNat 64 (a - base).toNat = a := by
          have : BitVec.ofNat 64 (a - base).toNat = a - base := by
            apply BitVec.eq_of_toNat_eq; simp
          rw [this]; bv_omega
        rw [hba]
      · have hlt' : ¬ (a - base).toNat < bs.length := hbsLen ▸ hlt
        simp only [hlt, hlt', ↓reduceIte, ↓reduceDIte, Option.map]
    rw [heq]
    exact X86.GroundHoldsExact.ptsTo_full base bs (hbsLen ▸ hlen)
  have hent : X86.Entails (X86.ptsTo base .full bs)
      (X86.sepConj (X86.pure (bs.length = len)) (X86.ptsTo base .full bs)) :=
    X86.pure_sepConj_intro_left hbsLen X86.Entails.rfl
  exact (hpts.entails hent).exists_intro bs

/-- Lift a ground `SpecsX86.memRegion base len` heap into `|==> ptsToUninit base len`. -/
theorem groundHoldsExact_memRegion_bupd {base : BitVec 64} {len : Nat} {h : SpecsX86.Heap}
    (hlen : len ≤ 2 ^ 64) (hh : (SpecsX86.memRegion base len).holds h) :
    X86.GroundHoldsExact (toGroundHeap h) (X86.bupd (X86.ptsToUninit base len)) := by
  refine (groundHoldsExact_memRegion hlen hh).entails ?_
  refine X86.sepExists_elim fun bs => X86.pure_sepConj_elim_left fun hbsLen => ?_
  rw [← hbsLen]
  exact X86.ptsTo_to_uninit base bs

/-- Lift a ground `SpecsX86.stackFrame s0 cap` heap into `∃ₛ bs, ⌜bs.length = cap⌝ ∗ ptsTo (rsp - cap) .full bs`. -/
theorem groundHoldsExact_stackFrame {s0 : X86.State} {cap : Nat} {h : SpecsX86.Heap}
    (hlen : cap ≤ 2 ^ 64) (hh : (SpecsX86.stackFrame s0 cap).holds h) :
    X86.GroundHoldsExact (toGroundHeap h)
      (X86.sepExists fun bs : List (BitVec 8) =>
        X86.sepConj (X86.pure (bs.length = cap))
          (X86.ptsTo (s0.readReg64 .rsp - BitVec.ofNat 64 cap) .full bs)) :=
  groundHoldsExact_memRegion hlen hh

/-- Lift a ground `SpecsX86.stackFrame s0 cap` heap into `|==> stackBytes (s0.readReg64 .rsp) cap`. -/
theorem groundHoldsExact_stackFrame_bupd {s0 : X86.State} {cap : Nat} {h : SpecsX86.Heap}
    (hlen : cap ≤ 2 ^ 64) (hh : (SpecsX86.stackFrame s0 cap).holds h) :
    X86.GroundHoldsExact (toGroundHeap h) (X86.bupd (X86.stackBytes (s0.readReg64 .rsp) cap)) :=
  groundHoldsExact_memRegion_bupd hlen hh

/-! ## 2. Additional `X86.SepProp` → `SpecsX86.SepProp` (`GroundHoldsAt`) Lemmas -/

theorem groundHoldsAt_to_emp {sf : X86.State} {h : AtomSep.GroundHeap} {P : X86.SepProp}
    (_hp : X86.GroundHoldsAt sf h P) :
    ∃ h1 : AtomSep.GroundHeap, h1.Sub h ∧ SpecsX86.emp.holds (ofGroundHeap h1) := by
  refine ⟨AtomSep.GroundHeap.empty, ?_, by simp [SpecsX86.emp]⟩
  exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc), (fun _ _ _ hc => nomatch hc)⟩

theorem groundHoldsAt_peel_pure {sf : X86.State} {h : AtomSep.GroundHeap} {φ : Prop}
    {P2 : X86.SepProp} (hp : X86.GroundHoldsAt sf h (X86.sepConj (X86.pure φ) P2)) :
    φ ∧ X86.GroundHoldsAt sf h P2 :=
  hp.pure_sep_elim

theorem groundHoldsAt_to_sepExists {α : Sort _} {sf : X86.State} {h : AtomSep.GroundHeap}
    {Φ : α → X86.SepProp} (hp : X86.GroundHoldsAt sf h (X86.sepExists Φ)) :
    ∃ x : α, X86.GroundHoldsAt sf h (Φ x) :=
  hp.exists_elim

theorem groundHoldsAt_peel_sepExists {α : Sort _} {sf : X86.State} {h : AtomSep.GroundHeap}
    {Φ : α → X86.SepProp} {P2 : X86.SepProp}
    (hp : X86.GroundHoldsAt sf h (X86.sepConj (X86.sepExists Φ) P2)) :
    ∃ x : α, X86.GroundHoldsAt sf h (X86.sepConj (Φ x) P2) := by
  have h1 : X86.GroundHoldsAt sf h (X86.sepExists fun x => X86.sepConj (Φ x) P2) :=
    hp.entails (X86.Entails.of_eq (X86.sepExists_sepConj_left Φ P2))
  exact h1.exists_elim

theorem groundHoldsAt_peel_ptsToU64 {sf : X86.State} {h : AtomSep.GroundHeap}
    {a v : BitVec 64} {P2 : X86.SepProp}
    (hp : X86.GroundHoldsAt sf h (X86.sepConj (X86.ptsToU64 a .full v) P2)) :
    ∃ h1 h2 : AtomSep.GroundHeap,
      h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧
      (a ↦₆₄ v).holds (ofGroundHeap h1) ∧ X86.GroundHoldsAt sf h2 P2 :=
  groundHoldsAt_peel_retSlot hp

theorem groundHoldsAt_peel_stackBytes {sf : X86.State} {h : AtomSep.GroundHeap}
    {s0 : X86.State} {cap : Nat} {P2 : X86.SepProp}
    (hlen : cap ≤ 2 ^ 64)
    (hp : X86.GroundHoldsAt sf h (X86.sepConj (X86.stackBytes (s0.readReg64 .rsp) cap) P2)) :
    ∃ h1 h2 : AtomSep.GroundHeap,
      h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧
      (SpecsX86.stackFrame s0 cap).holds (ofGroundHeap h1) ∧ X86.GroundHoldsAt sf h2 P2 :=
  groundHoldsAt_peel_ptsToUninit hlen hp

theorem groundHoldsAt_to_pointsToBytesRO {sf : X86.State} {h : AtomSep.GroundHeap}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (hlen : bs.length ≤ 2 ^ 64)
    (hp : X86.GroundHoldsAt sf h (X86.ptsTo addr .discarded bs)) :
    ∃ h1 : AtomSep.GroundHeap, h1.Sub h ∧ (addr ↦ᵣ bs).holds (ofGroundHeap h1) := by
  have hp' : X86.GroundHoldsAt sf h (X86.sepConj (X86.ptsTo addr .discarded bs) X86.emp) :=
    hp.entails (X86.Entails.of_eq (X86.sepConj_emp _).symm)
  obtain ⟨h1, h2, _, hsub, hro, _⟩ := groundHoldsAt_peel_ptsToBytesRO hlen hp'
  refine ⟨h1, ?_, hro⟩
  exact ⟨fun a c hc => hsub.1 a c (by simp [AtomSep.GroundHeap.union, hc]),
    fun γ m hm => hsub.2.1 γ m (by simp [AtomSep.GroundHeap.union, hm]),
    fun γ k v hv => hsub.2.2 γ k v (by simp [AtomSep.GroundHeap.union, hv])⟩

theorem groundHoldsAt_to_pointsTo64 {sf : X86.State} {h : AtomSep.GroundHeap}
    {a v : BitVec 64} (hp : X86.GroundHoldsAt sf h (X86.ptsToU64 a .full v)) :
    ∃ h1 : AtomSep.GroundHeap, h1.Sub h ∧ (a ↦₆₄ v).holds (ofGroundHeap h1) := by
  have hp' : X86.GroundHoldsAt sf h (X86.sepConj (X86.retSlot a v) X86.emp) :=
    hp.entails (X86.Entails.of_eq (X86.sepConj_emp _).symm)
  obtain ⟨h1, h2, _, hsub, h64, _⟩ := groundHoldsAt_peel_retSlot hp'
  refine ⟨h1, ?_, h64⟩
  exact ⟨fun x c hc => hsub.1 x c (by simp [AtomSep.GroundHeap.union, hc]),
    fun γ m hm => hsub.2.1 γ m (by simp [AtomSep.GroundHeap.union, hm]),
    fun γ k w hw => hsub.2.2 γ k w (by simp [AtomSep.GroundHeap.union, hw])⟩

theorem groundHoldsAt_to_memRegion {sf : X86.State} {h : AtomSep.GroundHeap}
    {addr : BitVec 64} {len : Nat} (hlen : len ≤ 2 ^ 64)
    (hp : X86.GroundHoldsAt sf h (X86.ptsToUninit addr len)) :
    ∃ h1 : AtomSep.GroundHeap, h1.Sub h ∧ (SpecsX86.memRegion addr len).holds (ofGroundHeap h1) := by
  have hp' : X86.GroundHoldsAt sf h (X86.sepConj (X86.ptsToUninit addr len) X86.emp) :=
    hp.entails (X86.Entails.of_eq (X86.sepConj_emp _).symm)
  obtain ⟨h1, h2, _, hsub, hreg, _⟩ := groundHoldsAt_peel_ptsToUninit hlen hp'
  refine ⟨h1, ?_, hreg⟩
  exact ⟨fun x c hc => hsub.1 x c (by simp [AtomSep.GroundHeap.union, hc]),
    fun γ m hm => hsub.2.1 γ m (by simp [AtomSep.GroundHeap.union, hm]),
    fun γ k w hw => hsub.2.2 γ k w (by simp [AtomSep.GroundHeap.union, hw])⟩

theorem groundHoldsAt_to_stackFrame {sf : X86.State} {h : AtomSep.GroundHeap}
    {s0 : X86.State} {cap : Nat} (hlen : cap ≤ 2 ^ 64)
    (hp : X86.GroundHoldsAt sf h (X86.stackBytes (s0.readReg64 .rsp) cap)) :
    ∃ h1 : AtomSep.GroundHeap, h1.Sub h ∧ (SpecsX86.stackFrame s0 cap).holds (ofGroundHeap h1) :=
  groundHoldsAt_to_memRegion hlen hp

theorem groundHeap_sub_trans {h1 h2 h3 : AtomSep.GroundHeap}
    (h12 : h1.Sub h2) (h23 : h2.Sub h3) : h1.Sub h3 := by
  refine ⟨fun a c hc => ?_, fun γ m hm => h23.2.1 γ m (h12.2.1 γ m hm),
    fun γ k v hv => h23.2.2 γ k v (h12.2.2 γ k v hv)⟩
  rcases h12.1 a c hc with hEq | ⟨b, rfl, hRw⟩
  · exact h23.1 a c hEq
  · rcases h23.1 a (.rw b) hRw with hEq' | ⟨b', hContra, _⟩
    · exact Or.inr ⟨b, rfl, hEq'⟩
    · cases hContra

theorem groundHeap_disjoint_of_sub_right {h1 h2 h2' : AtomSep.GroundHeap}
    (hd : h1.Disjoint h2) (hsub : h2'.Sub h2) : h1.Disjoint h2' := by
  refine ⟨fun a => ?_, fun γ => ?_, fun γ k => ?_, fun γ m k v h => ?_⟩
  · rcases hd.1 a with h1n | h2n | ⟨b, h1b, h2b⟩
    · exact Or.inl h1n
    · cases hc : h2'.phys a with
      | none => exact Or.inr (Or.inl rfl)
      | some c =>
        rcases hsub.1 a c hc with hEq | ⟨_, _, hRw⟩
        · exact absurd hEq (by rw [h2n]; simp)
        · exact absurd hRw (by rw [h2n]; simp)
    · cases hc : h2'.phys a with
      | none => exact Or.inr (Or.inl rfl)
      | some c =>
        rcases hsub.1 a c hc with hEq | ⟨_, _, hRw⟩
        · rw [h2b] at hEq; injection hEq with hcEq; subst hcEq
          exact Or.inr (Or.inr ⟨b, h1b, rfl⟩)
        · rw [h2b] at hRw; cases hRw
  · rcases hd.2.1 γ with h1n | h2n
    · exact Or.inl h1n
    · cases hm : h2'.auth γ with
      | none => exact Or.inr rfl
      | some m => exact absurd (hsub.2.1 γ m hm) (by rw [h2n]; simp)
  · rcases hd.2.2.1 γ k with h1n | h2n
    · exact Or.inl h1n
    · cases hv : h2'.frag γ k with
      | none => exact Or.inr rfl
      | some v => exact absurd (hsub.2.2 γ k v hv) (by rw [h2n]; simp)
  · rcases h with ⟨h1a, h2'f⟩ | ⟨h2'a, h1f⟩
    · exact hd.2.2.2 γ m k v (Or.inl ⟨h1a, hsub.2.2 γ k v h2'f⟩)
    · exact hd.2.2.2 γ m k v (Or.inr ⟨hsub.2.1 γ m h2'a, h1f⟩)

theorem groundHeap_union_sub_of_sub {h1 h2 h2' h : AtomSep.GroundHeap}
    (hsub12 : (h1.union h2).Sub h) (hsub2 : h2'.Sub h2) :
    (h1.union h2').Sub h := by
  refine ⟨fun a c hc => ?_, fun γ m hm => ?_, fun γ k v hv => ?_⟩
  · dsimp only [AtomSep.GroundHeap.union] at hc
    cases h1a : h1.phys a with
    | some c1 =>
      rw [h1a] at hc; injection hc with heq; subst heq
      exact hsub12.1 a c1 (by simp [AtomSep.GroundHeap.union, h1a])
    | none =>
      rw [h1a] at hc
      rcases hsub2.1 a c hc with hEq | ⟨b, rfl, hRw⟩
      · exact hsub12.1 a c (by simp [AtomSep.GroundHeap.union, h1a, hEq])
      · rcases hsub12.1 a (.rw b) (by simp [AtomSep.GroundHeap.union, h1a, hRw]) with hEq' | ⟨_, hContra, _⟩
        · exact Or.inr ⟨b, rfl, hEq'⟩
        · cases hContra
  · dsimp only [AtomSep.GroundHeap.union] at hm
    cases h1a : h1.auth γ with
    | some m1 =>
      rw [h1a] at hm; injection hm with heq; subst heq
      exact hsub12.2.1 γ m1 (by simp [AtomSep.GroundHeap.union, h1a])
    | none =>
      rw [h1a] at hm
      exact hsub12.2.1 γ m (by simp [AtomSep.GroundHeap.union, h1a, hsub2.2.1 γ m hm])
  · dsimp only [AtomSep.GroundHeap.union] at hv
    cases h1f : h1.frag γ k with
    | some v1 =>
      rw [h1f] at hv; injection hv with heq; subst heq
      exact hsub12.2.2 γ k v1 (by simp [AtomSep.GroundHeap.union, h1f])
    | none =>
      rw [h1f] at hv
      exact hsub12.2.2 γ k v (by simp [AtomSep.GroundHeap.union, h1f, hsub2.2.2 γ k v hv])

theorem groundHeap_sub_matches {h1 h2 : AtomSep.GroundHeap} {m : X86.Memory}
    (hsub : h1.Sub h2) (hm : h2.Matches m) : h1.Matches m := by
  refine ⟨fun a c hc => ?_, ?_, ?_, ?_⟩
  · rcases hsub.1 a c hc with hEq | ⟨b, rfl, hRw⟩
    · exact hm.1 a c hEq
    · have h2m := hm.1 a (.rw b) hRw
      exact ⟨h2m.1, by rw [h2m.2.1]; rfl, h2m.2.2⟩
  · obtain ⟨B, hB⟩ := hm.2.1
    refine ⟨B, fun γ hge => ⟨?_, fun k => ?_⟩⟩
    · cases ha : h1.auth γ with
      | none => rfl
      | some mm => exact absurd (hsub.2.1 γ mm ha) (by rw [(hB γ hge).1]; simp)
    · cases hf : h1.frag γ k with
      | none => rfl
      | some v => exact absurd (hsub.2.2 γ k v hf) (by rw [(hB γ hge).2 k]; simp)
  · intro γ
    obtain ⟨B, hB⟩ := hm.2.2.1 γ
    refine ⟨B, fun k hge => ?_⟩
    cases hf : h1.frag γ k with
    | none => rfl
    | some v => exact absurd (hsub.2.2 γ k v hf) (by rw [hB k hge]; simp)
  · intro γ mm k v ha hf
    exact hm.2.2.2 γ mm k v (hsub.2.1 γ mm ha) (hsub.2.2 γ k v hf)

theorem groundHoldsAt_to_specs_sepConj {P1 P2 : SpecsX86.SepProp}
    {h1 h2 : AtomSep.GroundHeap}
    (hd : h1.Disjoint h2)
    (hP1 : P1.holds (ofGroundHeap h1)) (hP2 : P2.holds (ofGroundHeap h2)) :
    (P1 ∗ P2).holds (ofGroundHeap (h1.union h2)) :=
  ⟨ofGroundHeap h1, ofGroundHeap h2, ofGroundHeap_disjoint hd, ofGroundHeap_union h1 h2, hP1, hP2⟩

/-! ## 3. `ElfCodeLoaded` → `codeAt` & `ptsTo .discarded` Carving Helpers -/

/-- Boolean domain covering every byte of every read-execute (`Perm.rx`) and read-only (`Perm.ro`)
    `PT_LOAD` segment of `img`. -/
@[expose] def elfFrozenDom (img : ElfImage) (a : BitVec 64) : Bool :=
  img.segments.any fun reg =>
    (reg.perm == Perm.rx || reg.perm == Perm.ro) &&
    decide ((a - reg.start).toNat < reg.bytes.length)

/-- Every address in `elfFrozenDom img` is mapped `.rx` or `.ro` and non-lazy-free whenever
    `SpecsX86.ElfCodeLoaded img m` holds. -/
theorem elfCodeLoaded_frozenDom {img : ElfImage} {m : X86.Memory}
    (hcode : SpecsX86.ElfCodeLoaded img m) :
    ∀ a, elfFrozenDom img a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false := by
  intro a ha
  unfold elfFrozenDom at ha
  rw [List.any_eq_true] at ha
  obtain ⟨reg, hmem, hcond⟩ := ha
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
  obtain ⟨hperm, hlt⟩ := hcond
  have hba : reg.start + BitVec.ofNat 64 (a - reg.start).toNat = a := by
    have : BitVec.ofNat 64 (a - reg.start).toNat = a - reg.start := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [this]; bv_omega
  have hbyte := hcode reg hmem hperm (a - reg.start).toNat hlt
  dsimp only at hbyte
  rw [hba] at hbyte
  rcases hperm with hr | hr
  · rw [hr] at hbyte; exact ⟨Or.inl hbyte.1, hbyte.2.1⟩
  · rw [hr] at hbyte; exact ⟨Or.inr hbyte.1, hbyte.2.1⟩

/-- Carve a read-execute slice `(addr, bs)` out of `memPool m dom` as `codeAt addr bs`, retaining
    the disjoint remainder `memPool m (fun a => dom a && !decide ((a - addr).toNat < bs.length))`. -/
theorem memPool_carve_rx_to_codeAt {m : X86.Memory} {dom : BitVec 64 → Bool}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (hlen : bs.length ≤ 2 ^ 64)
    (hsub : ∀ a, decide ((a - addr).toNat < bs.length) = true → dom a = true)
    (hrx : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rx ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    X86.Entails (X86.memPool m dom)
      (X86.sepConj (X86.codeAt addr bs)
        (X86.memPool m (fun a => dom a && !decide ((a - addr).toNat < bs.length)))) := by
  rw [X86.memPool_carve m hsub, X86.memPool_range_rx m addr bs hlen hrx]
  exact X86.sepConj_mono_left _ (X86.sepConj_elim_left _ _)

/-- Carve a read-only slice `(addr, bs)` out of `memPool m dom` as `ptsTo addr .discarded bs`,
    retaining the disjoint remainder `memPool m (fun a => dom a && !decide ((a - addr).toNat < bs.length))`. -/
theorem memPool_carve_ro_to_ptsToRO {m : X86.Memory} {dom : BitVec 64 → Bool}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (hlen : bs.length ≤ 2 ^ 64)
    (hsub : ∀ a, decide ((a - addr).toNat < bs.length) = true → dom a = true)
    (hro : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.ro ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    X86.Entails (X86.memPool m dom)
      (X86.sepConj (X86.ptsTo addr .discarded bs)
        (X86.memPool m (fun a => dom a && !decide ((a - addr).toNat < bs.length)))) := by
  rw [X86.memPool_carve m hsub, X86.memPool_range_ro m addr bs hlen hro]
  exact X86.Entails.rfl

/-- Carve a read-execute slice `(addr, bs)` out of `memPool m dom` as `ptsTo addr .discarded bs`
    (for constants embedded inside `.text`), retaining the disjoint remainder pool. -/
theorem memPool_carve_rx_to_ptsToRO {m : X86.Memory} {dom : BitVec 64 → Bool}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (hlen : bs.length ≤ 2 ^ 64)
    (hsub : ∀ a, decide ((a - addr).toNat < bs.length) = true → dom a = true)
    (hrx : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rx ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    X86.Entails (X86.memPool m dom)
      (X86.sepConj (X86.ptsTo addr .discarded bs)
        (X86.memPool m (fun a => dom a && !decide ((a - addr).toNat < bs.length)))) := by
  rw [X86.memPool_carve m hsub, X86.memPool_range_rx m addr bs hlen hrx]
  exact X86.sepConj_mono_left _ (X86.sepConj_elim_right _ _)

/-- Extract `|==> codeAt addr bs` from `memPool m (elfFrozenDom img)` for any byte slice `bs` lying
    within a read-execute (`Perm.rx`) segment `reg ∈ img.segments`. -/
theorem elfCodeLoaded_memPool_to_codeAt {img : ElfImage} {m : X86.Memory}
    {reg : AsmCore.Snapshot.Region} {off : Nat} {bs : List (BitVec 8)}
    (hcode : SpecsX86.ElfCodeLoaded img m)
    (hmem : reg ∈ img.segments) (hrx : reg.perm = Perm.rx)
    (hfit : off + bs.length ≤ reg.bytes.length)
    (hreg_len : reg.bytes.length ≤ 2 ^ 64)
    (hbytes : ∀ i (hi : i < bs.length), bs[i]'hi = reg.bytes[off + i]'(by omega)) :
    X86.Entails (X86.memPool m (elfFrozenDom img))
      (X86.bupd (X86.codeAt (reg.start + BitVec.ofNat 64 off) bs)) := by
  let addr := reg.start + BitVec.ofNat 64 off
  have hsub : ∀ a, decide ((a - addr).toNat < bs.length) = true → elfFrozenDom img a = true := by
    intro a ha
    rw [decide_eq_true_eq] at ha
    unfold elfFrozenDom
    rw [List.any_eq_true]
    refine ⟨reg, hmem, ?_⟩
    simp only [hrx, beq_self_eq_true, Bool.true_or, Bool.true_and, decide_eq_true_eq]
    have hdiff : a - reg.start = BitVec.ofNat 64 off + (a - addr) := by
      dsimp only [addr]; bv_omega
    rw [hdiff, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hoff_lt : off < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hoff_lt, Nat.mod_eq_of_lt (by omega)]
    omega
  have hslice : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rx ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi := by
    intro i hi
    have haddr_eq : addr + BitVec.ofNat 64 i = reg.start + BitVec.ofNat 64 (off + i) := by
      dsimp only [addr]; rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hbyte := hcode reg hmem (Or.inl hrx) (off + i) (by omega)
    dsimp only at hbyte
    rw [hrx] at hbyte
    rw [haddr_eq, hbytes i hi]
    exact hbyte
  exact X86.Entails.trans
    (X86.Entails.trans (memPool_carve_rx_to_codeAt (by omega) hsub hslice)
      (X86.sepConj_elim_left _ _))
    (X86.bupd_intro _)

/-- Extract `|==> ptsTo addr .discarded bs` from `memPool m (elfFrozenDom img)` for any byte slice
    `bs` lying within a read-only (`Perm.ro`) or read-execute (`Perm.rx`) segment `reg ∈ img.segments`. -/
theorem elfCodeLoaded_memPool_to_ptsToRO {img : ElfImage} {m : X86.Memory}
    {reg : AsmCore.Snapshot.Region} {off : Nat} {bs : List (BitVec 8)}
    (hcode : SpecsX86.ElfCodeLoaded img m)
    (hmem : reg ∈ img.segments) (hperm : reg.perm = Perm.ro ∨ reg.perm = Perm.rx)
    (hfit : off + bs.length ≤ reg.bytes.length)
    (hreg_len : reg.bytes.length ≤ 2 ^ 64)
    (hbytes : ∀ i (hi : i < bs.length), bs[i]'hi = reg.bytes[off + i]'(by omega)) :
    X86.Entails (X86.memPool m (elfFrozenDom img))
      (X86.bupd (X86.ptsTo (reg.start + BitVec.ofNat 64 off) .discarded bs)) := by
  let addr := reg.start + BitVec.ofNat 64 off
  have hsub : ∀ a, decide ((a - addr).toNat < bs.length) = true → elfFrozenDom img a = true := by
    intro a ha
    rw [decide_eq_true_eq] at ha
    unfold elfFrozenDom
    rw [List.any_eq_true]
    refine ⟨reg, hmem, ?_⟩
    have hpB : (reg.perm == Perm.rx || reg.perm == Perm.ro) = true := by
      rcases hperm with h | h <;> simp [h]
    simp only [hpB, Bool.true_and, decide_eq_true_eq]
    have hdiff : a - reg.start = BitVec.ofNat 64 off + (a - addr) := by
      dsimp only [addr]; bv_omega
    rw [hdiff, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hoff_lt : off < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hoff_lt, Nat.mod_eq_of_lt (by omega)]
    omega
  have haddr_eq : ∀ i, addr + BitVec.ofNat 64 i = reg.start + BitVec.ofNat 64 (off + i) := by
    intro i; dsimp only [addr]; rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  rcases hperm with hro | hrx
  · have hslice : ∀ i (hi : i < bs.length),
        m.perm (addr + BitVec.ofNat 64 i) = some Perm.ro ∧
        m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
        m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi := by
      intro i hi
      have hbyte := hcode reg hmem (Or.inr hro) (off + i) (by omega)
      dsimp only at hbyte; rw [hro] at hbyte; rw [haddr_eq i, hbytes i hi]; exact hbyte
    exact X86.Entails.trans
      (X86.Entails.trans (memPool_carve_ro_to_ptsToRO (by omega) hsub hslice)
        (X86.sepConj_elim_left _ _))
      (X86.bupd_intro _)
  · have hslice : ∀ i (hi : i < bs.length),
        m.perm (addr + BitVec.ofNat 64 i) = some Perm.rx ∧
        m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
        m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi := by
      intro i hi
      have hbyte := hcode reg hmem (Or.inl hrx) (off + i) (by omega)
      dsimp only at hbyte; rw [hrx] at hbyte; rw [haddr_eq i, hbytes i hi]; exact hbyte
    exact X86.Entails.trans
      (X86.Entails.trans (memPool_carve_rx_to_ptsToRO (by omega) hsub hslice)
        (X86.sepConj_elim_left _ _))
      (X86.bupd_intro _)

/-! ## 4. Main Functional Adequacy Bridges into `SpecsX86.subroutine_ok_with` -/

private theorem groundHeap_sub_union_left (h1 h2 : AtomSep.GroundHeap) :
    h1.Sub (h1.union h2) :=
  ⟨fun _ _ hc => Or.inl (by dsimp only [AtomSep.GroundHeap.union]; rw [hc]),
   fun _ _ hm => by dsimp only [AtomSep.GroundHeap.union]; rw [hm],
   fun _ _ _ hv => by dsimp only [AtomSep.GroundHeap.union]; rw [hv]⟩

private theorem groundHeap_union_empty_right (h : AtomSep.GroundHeap) :
    h.union AtomSep.GroundHeap.empty = h := by
  cases h with
  | mk phys auth frag =>
    dsimp only [AtomSep.GroundHeap.union, AtomSep.GroundHeap.empty]
    congr 1
    · funext a; cases phys a <;> rfl
    · funext γ; cases auth γ <;> rfl
    · funext γ k; cases frag γ k <;> rfl

private theorem groundHeap_disjoint_empty_right (h : AtomSep.GroundHeap) :
    h.Disjoint AtomSep.GroundHeap.empty :=
  ⟨fun _ => Or.inr (Or.inl rfl),
   fun _ => Or.inr rfl,
   fun _ _ => Or.inr rfl,
   fun _ _ _ _ h1 => by
     rcases h1 with ⟨_, hf⟩ | ⟨ha, _⟩
     · cases hf
     · cases ha⟩

private theorem stepReaches_mono {prog : X86.Program} {P Q : X86.State → Prop} {s : X86.State}
    (himp : ∀ sf, P sf → Q sf) (h : X86.StepReaches prog P s) :
    X86.StepReaches prog Q s := by
  induction h with
  | here hd => exact .here (himp _ hd)
  | step hrun hprog hnext ih => exact .step hrun hprog fun s' hs' => ih s' hs'

private theorem groundHeap_union_sub_left {h1 h2 hR : AtomSep.GroundHeap}
    (hsub : h1.Sub h2) (hd2 : h2.Disjoint hR) :
    (h1.union hR).Sub (h2.union hR) := by
  refine ⟨fun a c hc => ?_, fun γ m hm => ?_, fun γ k v hv => ?_⟩
  · dsimp only [AtomSep.GroundHeap.union] at hc ⊢
    cases h1p : h1.phys a with
    | some c1 =>
      rw [h1p] at hc; injection hc with heq; subst heq
      rcases hsub.1 a c1 h1p with hEq | ⟨b, rfl, hRw⟩
      · exact Or.inl (by rw [hEq])
      · exact Or.inr ⟨b, rfl, by rw [hRw]⟩
    | none =>
      rw [h1p] at hc
      cases h2p : h2.phys a with
      | none => exact Or.inl hc
      | some c2 =>
        rcases hd2.1 a with h2n | hRn | ⟨b, h2b, hRb⟩
        · rw [h2p] at h2n; cases h2n
        · rw [hRn] at hc; cases hc
        · rw [hRb] at hc; rw [h2p] at h2b; injection hc with heq; subst heq; exact Or.inl h2b
  · dsimp only [AtomSep.GroundHeap.union] at hm ⊢
    cases h1a : h1.auth γ with
    | some m1 =>
      rw [h1a] at hm; injection hm with heq; subst heq
      rw [hsub.2.1 γ m1 h1a]
    | none =>
      rw [h1a] at hm
      cases h2a : h2.auth γ with
      | none => exact hm
      | some _ =>
        rcases hd2.2.1 γ with h2n | hRn
        · rw [h2a] at h2n; cases h2n
        · rw [hRn] at hm; cases hm
  · dsimp only [AtomSep.GroundHeap.union] at hv ⊢
    cases h1f : h1.frag γ k with
    | some v1 =>
      rw [h1f] at hv; injection hv with heq; subst heq
      rw [hsub.2.2 γ k v1 h1f]
    | none =>
      rw [h1f] at hv
      cases h2f : h2.frag γ k with
      | none => exact hv
      | some _ =>
        rcases hd2.2.2.1 γ k with h2n | hRn
        · rw [h2f] at h2n; cases h2n
        · rw [hRn] at hv; cases hv

private theorem groundHeap_disjoint_symm {h1 h2 : AtomSep.GroundHeap}
    (hd : h1.Disjoint h2) : h2.Disjoint h1 :=
  ⟨fun a => by
     rcases hd.1 a with h1n | h2n | ⟨b, h1b, h2b⟩
     · exact Or.inr (Or.inl h1n)
     · exact Or.inl h2n
     · exact Or.inr (Or.inr ⟨b, h2b, h1b⟩),
   fun γ => (hd.2.1 γ).symm,
   fun γ k => (hd.2.2.1 γ k).symm,
   fun γ m k v h => hd.2.2.2 γ m k v h.symm⟩

/-- Register-bank portion of `SpecsX86.CallingConventionPreserved` omitting `MXCSR`, which
    `subroutine_ok_with_of_reaches` discharges automatically by framing `X86.mxcsrCtrlOwn`. -/
@[expose] def RegsCallingConventionNoMxcsr (s0 : X86.State) (rb' : X86Regs) : Prop :=
  rb'.readReg64 .rsp = s0.readReg64 .rsp + 8#64 ∧
  rb'.readReg64 .rbx = s0.readReg64 .rbx ∧
  rb'.readReg64 .rbp = s0.readReg64 .rbp ∧
  rb'.readReg64 .r12 = s0.readReg64 .r12 ∧
  rb'.readReg64 .r13 = s0.readReg64 .r13 ∧
  rb'.readReg64 .r14 = s0.readReg64 .r14 ∧
  rb'.readReg64 .r15 = s0.readReg64 .r15 ∧
  rb'.rflags.df = false

private theorem mxcsrCtrl_of_mxcsrCtrlAll {s0 sf : X86.State}
    (hmx : (sf.mxcsr &&& 0xFFFFFFC0#32) = (s0.mxcsr &&& 0xFFFFFFC0#32)) :
    (sf.mxcsr &&& SpecsX86.mxcsrCtrlMask) = (s0.mxcsr &&& SpecsX86.mxcsrCtrlMask) := by
  have hmask : SpecsX86.mxcsrCtrlMask = 0xFFFFFFC0#32 &&& SpecsX86.mxcsrCtrlMask := by decide
  rw [hmask, ← BitVec.and_assoc, ← BitVec.and_assoc, hmx]

private theorem mxcsrReserved_of_mxcsrCtrlAll {s0 sf : X86.State}
    (hmx : (sf.mxcsr &&& 0xFFFFFFC0#32) = (s0.mxcsr &&& 0xFFFFFFC0#32))
    (hres0 : (s0.mxcsr &&& SpecsX86.mxcsrReservedMask) = 0#32) :
    (sf.mxcsr &&& SpecsX86.mxcsrReservedMask) = 0#32 := by
  have hmask : SpecsX86.mxcsrReservedMask = 0xFFFFFFC0#32 &&& SpecsX86.mxcsrReservedMask := by decide
  rw [hmask, ← BitVec.and_assoc, hmx, BitVec.and_assoc, ← hmask, hres0]

/-- Assemble `SpecsX86.CallingConventionPreservedWith .sysv s0 sf` from register-bank preservation
    (`RegsCallingConventionPreserved s0 (X86Regs.ofState sf)`) and TLS base preservation. -/
theorem callingConventionPreserved_of_regs_fs_gs {s0 sf : X86.State}
    (hcc : RegsCallingConventionPreserved s0 (X86Regs.ofState sf))
    (hfs : sf.fsBase = s0.fsBase) (hgs : sf.gsBase = s0.gsBase) :
    SpecsX86.CallingConventionPreservedWith .sysv s0 sf := by
  refine ⟨⟨hcc.1, ⟨hcc.2.1, hcc.2.2.1, hcc.2.2.2.1, hcc.2.2.2.2.1, hcc.2.2.2.2.2.1,
    hcc.2.2.2.2.2.2.1⟩, hfs, hgs, hcc.2.2.2.2.2.2.2.1, hcc.2.2.2.2.2.2.2.2.1,
    hcc.2.2.2.2.2.2.2.2.2⟩, trivial⟩

/-- Assemble `SpecsX86.CallingConventionPreservedWith .sysv s0 sf` from GPR/`DF` preservation,
    TLS base preservation, and framed `MXCSR[31:6]` preservation. -/
theorem callingConventionPreserved_of_regs_noMxcsr {s0 sf : X86.State}
    (hcc : RegsCallingConventionNoMxcsr s0 (X86Regs.ofState sf))
    (hfs : sf.fsBase = s0.fsBase) (hgs : sf.gsBase = s0.gsBase)
    (hmx : (sf.mxcsr &&& 0xFFFFFFC0#32) = (s0.mxcsr &&& 0xFFFFFFC0#32))
    (hres0 : (s0.mxcsr &&& SpecsX86.mxcsrReservedMask) = 0#32) :
    SpecsX86.CallingConventionPreservedWith .sysv s0 sf :=
  ⟨⟨hcc.1, ⟨hcc.2.1, hcc.2.2.1, hcc.2.2.2.1, hcc.2.2.2.2.1, hcc.2.2.2.2.2.1,
    hcc.2.2.2.2.2.2.1⟩, hfs, hgs, hcc.2.2.2.2.2.2.2,
    mxcsrCtrl_of_mxcsrCtrlAll hmx, mxcsrReserved_of_mxcsrCtrlAll hmx hres0⟩, trivial⟩

/-- General functional adequacy bridge from sealed `X86.Reaches` into `SpecsX86.subroutine_ok_with .sysv`.
    Automatically frames the caller return-address slot `retSlot (s0.readReg64 .rsp) retAddr`,
    TLS bases `fsBaseOwn s0.fsBase ∗ gsBaseOwn s0.gsBase`, `mxcsrCtrlOwn (s0.mxcsr &&& 0xFFFFFFC0#32)`,
    and arbitrary caller heap frame `R`, providing persistent `cpuOwn s0.cpu` on entry and
    discharging `MXCSR` control/reserved preservation automatically. -/
theorem subroutine_ok_with_of_reaches {α : Type}
    (prog : X86.Program) (codeLoaded : X86.Memory → Prop) (entry_rip : BitVec 64)
    (spec : SpecsX86.Spec α)
    {frozenDom : BitVec 64 → Bool} {ctx : X86.SepProp} {entryInv : X86.State → Prop}
    (hinv_wf : ∀ s0, entryInv s0 → SpecsX86.WellFormedEntry s0)
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hctx : ∀ m, codeLoaded m → X86.Entails (X86.memPool m frozenDom) (X86.bupd ctx))
    (hbridge :
      ∀ (retAddr : BitVec 64) (x : α) (s0 : X86.State),
        SpecsX86.SysvEntry s0 entry_rip →
        entryInv s0 →
        codeLoaded s0.mem →
        ∃ (P_pre : X86.SepProp) (P_reg : X86Regs → Prop) (Q_post : X86Regs → X86.SepProp),
          (∀ rb', X86.SepNoStop (Q_post rb')) ∧
          (∀ h : SpecsX86.Heap, (spec.pre x s0).holds h →
            X86.GroundHoldsExact (toGroundHeap h) P_pre) ∧
          (∀ sf h_post,
            sf.status = .Running → sf.rip = retAddr →
            P_reg (X86Regs.ofState sf) →
            X86.GroundHoldsAt sf h_post (Q_post (X86Regs.ofState sf)) →
            RegsCallingConventionNoMxcsr s0 (X86Regs.ofState sf) ∧
            ∃ h_spec : AtomSep.GroundHeap,
              h_spec.Sub h_post ∧ (spec.post x s0 sf).holds (ofGroundHeap h_spec)) ∧
          X86.Reaches { prog := prog, onExit := fun _ => False, oom := fun _ => False } entry_rip
            (X86.sepConj ctx
              (X86.sepConj (X86.regsOwn (X86Regs.ofState s0))
                (X86.sepConj (X86.cpuOwn s0.cpu)
                  (X86.sepConj (X86.retSlot (s0.readReg64 .rsp) retAddr) P_pre))))
            (fun pc' => X86.sepConj (X86.pure (pc' = retAddr))
              (X86.sepExists fun rb' : X86Regs =>
                X86.sepConj (X86.pure (P_reg rb'))
                  (X86.sepConj (X86.regsOwn rb')
                    (X86.sepConj (X86.retSlot (s0.readReg64 .rsp) retAddr) (Q_post rb')))))) :
    SpecsX86.subroutine_ok_with .sysv prog codeLoaded entry_rip spec entryInv := by
  intro retAddr x R s0 hsysv hinv hcode hsat
  have hwf : SpecsX86.WellFormedEntry s0 := hinv_wf s0 hinv
  obtain ⟨hTotal, hTotalHolds, hTotalMatch⟩ := hsat
  rcases hTotalHolds with ⟨hRet, hPreR, hdRetPreR, rfl, hRetHolds, hPreRHolds⟩
  rcases hPreRHolds with ⟨hPre, hR, hdPreR, rfl, hPreHolds, hRHolds⟩
  obtain ⟨P_pre, P_reg, Q_post, hnsQ, hPreExact, hPostExtract, hReach0⟩ :=
    hbridge retAddr x s0 hsysv hinv hcode
  let gRet : AtomSep.GroundHeap := toGroundHeap hRet
  let gPre : AtomSep.GroundHeap := toGroundHeap hPre
  let gR : AtomSep.GroundHeap := toGroundHeap hR
  have hdRetPre : gRet.Disjoint gPre := by
    have hd := toGroundHeap_disjoint hdRetPreR
    rw [toGroundHeap_union] at hd
    exact groundHeap_disjoint_of_sub_right hd (groundHeap_sub_union_left gPre gR)
  have hdRetR : gRet.Disjoint gR := by
    have hd := toGroundHeap_disjoint hdRetPreR
    rw [toGroundHeap_union] at hd
    have hsubR : gR.Sub (gPre.union gR) := by
      refine ⟨fun a c hc => Or.inl ?_, fun γ m hm => ?_, fun γ k v hv => ?_⟩
      · have hdPR := toGroundHeap_disjoint hdPreR
        rcases hdPR.1 a with h1n | h2n | ⟨b, h1b, h2b⟩
        · dsimp only [AtomSep.GroundHeap.union]; rw [h1n, hc]
        · rw [h2n] at hc; cases hc
        · rw [h2b] at hc; injection hc with heq; subst heq
          dsimp only [AtomSep.GroundHeap.union]; rw [h1b]
      · have hdPR := toGroundHeap_disjoint hdPreR
        rcases hdPR.2.1 γ with h1n | h2n
        · dsimp only [AtomSep.GroundHeap.union]; rw [h1n, hm]
        · rw [h2n] at hm; cases hm
      · have hdPR := toGroundHeap_disjoint hdPreR
        rcases hdPR.2.2.1 γ k with h1n | h2n
        · dsimp only [AtomSep.GroundHeap.union]; rw [h1n, hv]
        · rw [h2n] at hv; cases hv
    exact groundHeap_disjoint_of_sub_right hd hsubR
  have hdPreR_g : gPre.Disjoint gR := toGroundHeap_disjoint hdPreR
  have hdAll : (gRet.union gPre).Disjoint gR := by
    refine ⟨fun a => ?_, fun γ => ?_, fun γ k => ?_, fun γ m k v h => ?_⟩
    · dsimp only [AtomSep.GroundHeap.union]
      cases h1 : gRet.phys a with
      | none => exact hdPreR_g.1 a
      | some c1 =>
        rcases hdRetR.1 a with h1n | h2n | ⟨b, h1b, h2b⟩
        · rw [h1] at h1n; cases h1n
        · exact Or.inr (Or.inl h2n)
        · rw [h1] at h1b; injection h1b with heq; subst heq
          exact Or.inr (Or.inr ⟨b, rfl, h2b⟩)
    · dsimp only [AtomSep.GroundHeap.union]
      cases h1 : gRet.auth γ with
      | none => exact hdPreR_g.2.1 γ
      | some _ =>
        rcases hdRetR.2.1 γ with h1n | h2n
        · rw [h1] at h1n; cases h1n
        · exact Or.inr h2n
    · dsimp only [AtomSep.GroundHeap.union]
      cases h1 : gRet.frag γ k with
      | none => exact hdPreR_g.2.2.1 γ k
      | some _ =>
        rcases hdRetR.2.2.1 γ k with h1n | h2n
        · rw [h1] at h1n; cases h1n
        · exact Or.inr h2n
    · dsimp only [AtomSep.GroundHeap.union] at h
      rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      · cases h1 : gRet.auth γ with
        | some m1 =>
          rw [h1] at ha; injection ha with heq; subst heq
          exact hdRetR.2.2.2 γ m1 k v (Or.inl ⟨h1, hf⟩)
        | none =>
          rw [h1] at ha
          exact hdPreR_g.2.2.2 γ m k v (Or.inl ⟨ha, hf⟩)
      · cases h1 : gRet.frag γ k with
        | some v1 =>
          rw [h1] at hf; injection hf with heq; subst heq
          exact hdRetR.2.2.2 γ m k v1 (Or.inr ⟨ha, h1⟩)
        | none =>
          rw [h1] at hf
          exact hdPreR_g.2.2.2 γ m k v (Or.inr ⟨ha, hf⟩)
  have hmAll : ((gRet.union gPre).union gR).Matches s0.mem := by
    rw [groundHeap_union_assoc, ← toGroundHeap_union, ← toGroundHeap_union]
    exact toGroundHeap_matches hTotalMatch
  have hRetExact : X86.GroundHoldsExact gRet (X86.retSlot (s0.readReg64 .rsp) retAddr) :=
    groundHoldsExact_retSlot hRetHolds
  have hPreExact' : X86.GroundHoldsExact gPre P_pre := hPreExact hPre hPreHolds
  have hRetPreExact : X86.GroundHoldsExact (gRet.union gPre)
      (X86.sepConj (X86.retSlot (s0.readReg64 .rsp) retAddr) P_pre) :=
    hRetExact.sep hdRetPre hPreExact'
  have hmRetPre : (gRet.union gPre).Matches s0.mem :=
    groundHeap_sub_matches (groundHeap_sub_union_left (gRet.union gPre) gR) hmAll
  have hhsig := wellFormedEntry_hsig hwf
  have hPreAt : X86.GroundHoldsAt s0 (gRet.union gPre)
      (X86.sepConj (X86.fsBaseOwn s0.fsBase)
        (X86.sepConj (X86.gsBaseOwn s0.gsBase)
          (X86.sepConj (X86.retSlot (s0.readReg64 .rsp) retAddr) P_pre))) := by
    have h1 := hRetPreExact.sep_holdsAt
      (groundHeap_disjoint_empty_right (gRet.union gPre)) hmRetPre
      (X86.GroundHoldsAt.fsBase_gsBase_full_holdsAt hwf.1 hhsig)
    rw [groundHeap_union_empty_right] at h1
    exact h1.entails (by sep_perm)
  have hReachFramed :
      X86.Reaches { prog := prog, onExit := fun _ => False, oom := fun _ => False } entry_rip
        (X86.sepConj ctx
          (X86.sepConj (X86.regsOwn (X86Regs.ofState s0))
            (X86.sepConj (X86.cpuOwn s0.cpu)
              (X86.sepConj (X86.mxcsrCtrlOwn (s0.mxcsr &&& 0xFFFFFFC0#32))
                (X86.sepConj (X86.fsBaseOwn s0.fsBase)
                  (X86.sepConj (X86.gsBaseOwn s0.gsBase)
                    (X86.sepConj (X86.retSlot (s0.readReg64 .rsp) retAddr) P_pre)))))))
        (fun pc' =>
          X86.sepExists fun rb' : X86Regs =>
            X86.sepConj (X86.pure (pc' = retAddr ∧ P_reg rb'))
              (X86.sepConj (X86.regsOwn rb')
                (X86.sepConj (X86.mxcsrCtrlOwn (s0.mxcsr &&& 0xFFFFFFC0#32))
                  (X86.sepConj (X86.fsBaseOwn s0.fsBase)
                    (X86.sepConj (X86.gsBaseOwn s0.gsBase)
                      (X86.sepConj (X86.retSlot (s0.readReg64 .rsp) retAddr) (Q_post rb'))))))) := by
    have hF := X86.Reaches.frame
      (X86.sepConj (X86.mxcsrCtrlOwn (s0.mxcsr &&& 0xFFFFFFC0#32))
        (X86.sepConj (X86.fsBaseOwn s0.fsBase) (X86.gsBaseOwn s0.gsBase))) hReach0
    refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) hF
    refine X86.Entails.trans (by sep_perm :
      X86.Entails _ (X86.sepConj (X86.pure (pc' = retAddr))
        (X86.sepConj (X86.sepExists fun rb' => X86.sepConj (X86.pure (P_reg rb'))
          (X86.sepConj (X86.regsOwn rb')
            (X86.sepConj (X86.retSlot (s0.readReg64 .rsp) retAddr) (Q_post rb'))))
          (X86.sepConj (X86.mxcsrCtrlOwn (s0.mxcsr &&& 0xFFFFFFC0#32))
            (X86.sepConj (X86.fsBaseOwn s0.fsBase) (X86.gsBaseOwn s0.gsBase)))))) ?_
    refine X86.pure_sepConj_elim_left fun hpc => ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_elim fun rb' => ?_
    refine X86.Entails.trans (by sep_perm :
      X86.Entails _ (X86.sepConj (X86.pure (P_reg rb'))
        (X86.sepConj (X86.regsOwn rb')
          (X86.sepConj (X86.mxcsrCtrlOwn (s0.mxcsr &&& 0xFFFFFFC0#32))
            (X86.sepConj (X86.fsBaseOwn s0.fsBase)
              (X86.sepConj (X86.gsBaseOwn s0.gsBase)
                (X86.sepConj (X86.retSlot (s0.readReg64 .rsp) retAddr) (Q_post rb')))))))) ?_
    refine X86.pure_sepConj_elim_left fun hreg => ?_
    exact X86.Entails.trans (X86.pure_sepConj_intro_left (⟨hpc, hreg⟩ : pc' = retAddr ∧ P_reg rb') X86.Entails.rfl)
      (X86.sepExists_intro
        (Φ := fun rb' : X86Regs =>
          X86.sepConj (X86.pure (pc' = retAddr ∧ P_reg rb'))
            (X86.sepConj (X86.regsOwn rb')
              (X86.sepConj (X86.mxcsrCtrlOwn (s0.mxcsr &&& 0xFFFFFFC0#32))
                (X86.sepConj (X86.fsBaseOwn s0.fsBase)
                  (X86.sepConj (X86.gsBaseOwn s0.gsBase)
                    (X86.sepConj (X86.retSlot (s0.readReg64 .rsp) retAddr) (Q_post rb'))))))) rb')
  haveI : ∀ (_pc' : BitVec 64) (rb' : X86Regs),
      X86.SepNoStop (X86.sepConj (X86.mxcsrCtrlOwn (s0.mxcsr &&& 0xFFFFFFC0#32))
        (X86.sepConj (X86.fsBaseOwn s0.fsBase)
          (X86.sepConj (X86.gsBaseOwn s0.gsBase)
            (X86.sepConj (X86.retSlot (s0.readReg64 .rsp) retAddr) (Q_post rb'))))) := by
    intro _ rb'
    haveI := hnsQ rb'
    infer_instance
  have hStep := X86.Reaches.ground_adequacy_stepReaches_cpu_mxcsr
    (hrun := hsysv.2.1) (hpc := hsysv.1) (hva := hwf.1) (hsig := hhsig)
    (hd := hdAll) (hm := hmAll)
    (hfrozen := hfrozen s0.mem hcode) (hctx := hctx s0.mem hcode)
    (hpre := hPreAt) hReachFramed
  refine stepReaches_mono (fun sf hdone => ?_) hStep
  obtain ⟨hPost, hrunF, ⟨hripF, hregF⟩, hdPostR, hmPostR, hAtPost⟩ := hdone
  obtain ⟨hmxF, hAt0⟩ := hAtPost.peel_mxcsrCtrlOwn
  obtain ⟨hfsF, hAt1⟩ := hAt0.peel_fsBase
  obtain ⟨hgsF, hAt2⟩ := hAt1.peel_gsBase
  obtain ⟨hRetF, hQrem, hdRetQ, hsubRetQ, hRetFHolds, hAtQ⟩ := groundHoldsAt_peel_retSlot hAt2
  obtain ⟨hccF, hSpecF, hsubSpecQ, hSpecHolds⟩ := hPostExtract sf hQrem hrunF hripF hregF hAtQ
  have hretF : SpecsX86.Returned retAddr s0 sf := ⟨hripF, hccF.1, hrunF⟩
  have hccW : SpecsX86.CallingConventionPreservedWith .sysv s0 sf :=
    callingConventionPreserved_of_regs_noMxcsr hccF hfsF hgsF hmxF hsysv.2.2.2.2
  have hdRetSpec : hRetF.Disjoint hSpecF := groundHeap_disjoint_of_sub_right hdRetQ hsubSpecQ
  have hsubRetSpec : (hRetF.union hSpecF).Sub hPost := groundHeap_union_sub_of_sub hsubRetQ hsubSpecQ
  have hdRetSpecR : (hRetF.union hSpecF).Disjoint gR :=
    groundHeap_disjoint_symm (groundHeap_disjoint_of_sub_right (groundHeap_disjoint_symm hdPostR) hsubRetSpec)
  have hmFinal : ((hRetF.union hSpecF).union gR).Matches sf.mem :=
    groundHeap_sub_matches (groundHeap_union_sub_left hsubRetSpec hdPostR) hmPostR
  refine Or.inl ⟨hretF, hccW, ofGroundHeap ((hRetF.union hSpecF).union gR), ?_,
    ofGroundHeap_matches hmFinal⟩
  rw [groundHeap_union_assoc]
  have hdSpecR : hSpecF.Disjoint gR := groundHeap_disjoint_union_right_snd hdRetSpec hdRetSpecR
  have hdRet_SpecR : hRetF.Disjoint (hSpecF.union gR) :=
    groundHeap_disjoint_union_left hdRetSpec hdRetSpecR
  refine ⟨ofGroundHeap hRetF, ofGroundHeap (hSpecF.union gR),
    ofGroundHeap_disjoint hdRet_SpecR, ofGroundHeap_union _ _, hRetFHolds, ?_⟩
  refine ⟨ofGroundHeap hSpecF, hR, ?_, ?_, hSpecHolds, hRHolds⟩
  · have h := ofGroundHeap_disjoint hdSpecR
    rwa [ofGroundHeap_toGroundHeap] at h
  · rw [ofGroundHeap_union, ofGroundHeap_toGroundHeap]

/-- Specialization of `subroutine_ok_with_of_reaches` to `X86.Program.pureMem`,
    `SpecsX86.ElfCodeLoaded img`, `elfFrozenDom img`, and
    `entryInv := fun s => SpecsX86.WellFormedEntry s ∧ s.cpu.Valid`. -/
theorem subroutine_ok_with_elf_of_reaches {α : Type}
    (img : ElfImage) (entry_rip : BitVec 64) (spec : SpecsX86.Spec α)
    {ctx : X86.SepProp}
    (hctx : ∀ m, SpecsX86.ElfCodeLoaded img m →
      X86.Entails (X86.memPool m (elfFrozenDom img)) (X86.bupd ctx))
    (hbridge :
      ∀ (retAddr : BitVec 64) (x : α) (s0 : X86.State),
        SpecsX86.SysvEntry s0 entry_rip →
        SpecsX86.WellFormedEntry s0 →
        s0.cpu.Valid →
        SpecsX86.ElfCodeLoaded img s0.mem →
        ∃ (P_pre : X86.SepProp) (P_reg : X86Regs → Prop) (Q_post : X86Regs → X86.SepProp),
          (∀ rb', X86.SepNoStop (Q_post rb')) ∧
          (∀ h : SpecsX86.Heap, (spec.pre x s0).holds h →
            X86.GroundHoldsExact (toGroundHeap h) P_pre) ∧
          (∀ sf h_post,
            sf.status = .Running → sf.rip = retAddr →
            P_reg (X86Regs.ofState sf) →
            X86.GroundHoldsAt sf h_post (Q_post (X86Regs.ofState sf)) →
            RegsCallingConventionNoMxcsr s0 (X86Regs.ofState sf) ∧
            ∃ h_spec : AtomSep.GroundHeap,
              h_spec.Sub h_post ∧ (spec.post x s0 sf).holds (ofGroundHeap h_spec)) ∧
          X86.Reaches { prog := X86.Program.pureMem, onExit := fun _ => False, oom := fun _ => False }
            entry_rip
            (X86.sepConj ctx
              (X86.sepConj (X86.regsOwn (X86Regs.ofState s0))
                (X86.sepConj (X86.cpuOwn s0.cpu)
                  (X86.sepConj (X86.retSlot (s0.readReg64 .rsp) retAddr) P_pre))))
            (fun pc' => X86.sepConj (X86.pure (pc' = retAddr))
              (X86.sepExists fun rb' : X86Regs =>
                X86.sepConj (X86.pure (P_reg rb'))
                  (X86.sepConj (X86.regsOwn rb')
                    (X86.sepConj (X86.retSlot (s0.readReg64 .rsp) retAddr) (Q_post rb')))))) :
    SpecsX86.subroutine_ok_with .sysv X86.Program.pureMem (SpecsX86.ElfCodeLoaded img) entry_rip
      spec (fun s => SpecsX86.WellFormedEntry s ∧ s.cpu.Valid) :=
  subroutine_ok_with_of_reaches X86.Program.pureMem (SpecsX86.ElfCodeLoaded img) entry_rip spec
    (fun _ h => h.1) (fun _ hcode => elfCodeLoaded_frozenDom hcode) hctx
    (fun retAddr x s0 hsysv hinv hcode => hbridge retAddr x s0 hsysv hinv.1 hinv.2 hcode)

/-- Dependent bridge from `ProofLib.X86.ABI.FnSpecAt` (where `fnSpec : α → CpuProfile → FnSpec`
    may depend on both the logical witness `x` and entry CPU profile `s0.cpu`, under `cpuInv`)
    directly into `SpecsX86.subroutine_ok_with .sysv`. Discharges `MXCSR` control/reserved
    preservation automatically via framed `X86.mxcsrCtrlOwn`. -/
theorem subroutine_ok_with_of_fnSpecAt_dep {α : Type}
    (prog : X86.Program) (codeLoaded : X86.Memory → Prop) (entry_rip : BitVec 64)
    (spec : SpecsX86.Spec α)
    {frozenDom : BitVec 64 → Bool} {ctx : X86.SepProp}
    {entryInv : X86.State → Prop} {cpuInv : CpuProfile → Prop}
    {ccId : ProofLib.V4.CallConvId} {fnSpec : α → CpuProfile → FnSpec}
    (hinv_wf : ∀ s0, entryInv s0 → SpecsX86.WellFormedEntry s0)
    (hinv_cpu : ∀ s0, entryInv s0 → cpuInv s0.cpu)
    (hccLookup : ∀ (x : α) (c : CpuProfile), cpuInv c →
      x86CallConvTable.lookup ccId = some (fnSpec x c).cc)
    (hlm : ∀ (x : α) (c : CpuProfile), cpuInv c → (fnSpec x c).lm = .erased)
    (htls : ∀ (x : α) (c : CpuProfile), cpuInv c → (fnSpec x c).tls = none)
    (hfn : ∀ (x : α) (c : CpuProfile), cpuInv c →
      FnSpecAt { prog := prog, onExit := fun _ => False, oom := fun _ => False }
        entry_rip (X86.sepConj ctx (X86.cpuOwn c)) (fnSpec x c))
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hctx : ∀ m, codeLoaded m → X86.Entails (X86.memPool m frozenDom) (X86.bupd ctx))
    (hcap : ∀ (x : α) (s0 : X86.State),
      SpecsX86.SysvEntry s0 entry_rip → entryInv s0 → codeLoaded s0.mem →
      ∃ cap : Nat, (fnSpec x s0.cpu).stackNeed ≤ cap ∧
        (∀ h : SpecsX86.Heap, (spec.pre x s0).holds h →
          X86.GroundHoldsExact (toGroundHeap h)
            (X86.bupd (X86.sepConj (X86.stackBytes (s0.readReg64 .rsp) cap)
              ((fnSpec x s0.cpu).spec.pre
                (readCallConvArgs (fnSpec x s0.cpu).cc (X86Regs.ofState s0)))))) ∧
        (∀ rb',
          X86.SepNoStop (X86.sepConj (X86.stackBytes (s0.readReg64 .rsp) cap)
            ((fnSpec x s0.cpu).spec.post
              (readCallConvArgs (fnSpec x s0.cpu).cc (X86Regs.ofState s0))
              (readCallConvRets (fnSpec x s0.cpu).cc rb')))) ∧
        (∀ (retAddr : BitVec 64) (sf : X86.State) (h_post : AtomSep.GroundHeap),
          sf.status = .Running → sf.rip = retAddr →
          SysvPreserved (fnSpec x s0.cpu).cc (X86Regs.ofState s0) (X86Regs.ofState sf) →
          X86.GroundHoldsAt sf h_post
            (X86.sepConj (X86.stackBytes (s0.readReg64 .rsp) cap)
              ((fnSpec x s0.cpu).spec.post
                (readCallConvArgs (fnSpec x s0.cpu).cc (X86Regs.ofState s0))
                (readCallConvRets (fnSpec x s0.cpu).cc (X86Regs.ofState sf)))) →
          ∃ h_spec : AtomSep.GroundHeap,
            h_spec.Sub h_post ∧ (spec.post x s0 sf).holds (ofGroundHeap h_spec))) :
    SpecsX86.subroutine_ok_with .sysv prog codeLoaded entry_rip spec entryInv := by
  refine subroutine_ok_with_of_reaches prog codeLoaded entry_rip spec hinv_wf hfrozen hctx ?_
  intro retAddr x s0 hsysv hinv hcode
  have hcInv : cpuInv s0.cpu := hinv_cpu s0 hinv
  obtain ⟨cap, hcapLe, hPreExact, hnsPost, hPostExtract⟩ := hcap x s0 hsysv hinv hcode
  have hAlign : X86.rspAlignedEntry ((X86Regs.ofState s0).readReg64 .rsp) := by
    have h := hsysv.2.2.1
    change (s0.readReg64 .rsp &&& 0xF#64) = 8#64 at h
    unfold X86.rspAlignedEntry
    change (s0.readReg64 .rsp).toNat % 16 = 8
    have hmod : (s0.readReg64 .rsp &&& 0xF#64).toNat = (s0.readReg64 .rsp).toNat % 16 := by
      rw [BitVec.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod (s0.readReg64 .rsp).toNat 4
    rw [← hmod, h]; rfl
  have hReachFn := hfn x s0.cpu hcInv (X86Regs.ofState s0) retAddr cap hAlign hsysv.2.2.2.1 hcapLe
  rw [htls x s0.cpu hcInv, hlm x s0.cpu hcInv, tlsRes_none] at hReachFn
  dsimp only [ProofLib.X86.V4.x86V4Arch, ProofLib.X86.V4.x86V4ArchWith] at hReachFn
  have hRspEq : (X86Regs.ofState s0).readReg64 .rsp = s0.readReg64 .rsp := rfl
  simp only [hRspEq, X86.emp_sepConj] at hReachFn
  refine ⟨X86.bupd (X86.sepConj (X86.stackBytes (s0.readReg64 .rsp) cap)
      ((fnSpec x s0.cpu).spec.pre (readCallConvArgs (fnSpec x s0.cpu).cc (X86Regs.ofState s0)))),
    fun rb' => SysvPreserved (fnSpec x s0.cpu).cc (X86Regs.ofState s0) rb',
    fun rb' => X86.sepConj (X86.stackBytes (s0.readReg64 .rsp) cap)
      ((fnSpec x s0.cpu).spec.post (readCallConvArgs (fnSpec x s0.cpu).cc (X86Regs.ofState s0))
        (readCallConvRets (fnSpec x s0.cpu).cc rb')),
    hnsPost, hPreExact, ?_, ?_⟩
  · intro sf h_post hrunF hripF hPres hAt
    have hSpec := hPostExtract retAddr sf h_post hrunF hripF hPres hAt
    have hGprs := SysvPreserved.sysv_gprs (hccLookup x s0.cpu hcInv) hPres
    have hRsp := SysvPreserved.rsp_eq hPres
    have hDf := (SysvPreserved.df_eq hPres).trans hsysv.2.2.2.1
    exact ⟨⟨hRsp, hGprs.1, hGprs.2.1, hGprs.2.2.1, hGprs.2.2.2.1, hGprs.2.2.2.2.1,
      hGprs.2.2.2.2.2, hDf⟩, hSpec⟩
  · refine X86.Reaches.bupd_left ?_ hReachFn
    refine X86.Entails.trans (by sep_perm :
      X86.Entails _ (X86.sepConj (X86.bupd (X86.sepConj (X86.stackBytes (s0.readReg64 .rsp) cap)
          ((fnSpec x s0.cpu).spec.pre (readCallConvArgs (fnSpec x s0.cpu).cc (X86Regs.ofState s0)))))
        (X86.sepConj ctx (X86.sepConj (X86.regsOwn (X86Regs.ofState s0))
          (X86.sepConj (X86.cpuOwn s0.cpu) (X86.retSlot (s0.readReg64 .rsp) retAddr)))))) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
    exact X86.bupd_mono (by sep_perm)

/-- Specialization of `subroutine_ok_with_of_fnSpecAt_dep` to `X86.Program.pureMem`,
    `SpecsX86.ElfCodeLoaded img`, `elfFrozenDom img`, and
    `entryInv := fun s => SpecsX86.WellFormedEntry s ∧ s.cpu.Valid`. -/
theorem subroutine_ok_with_elf_of_fnSpecAt_dep {α : Type}
    (img : ElfImage) (entry_rip : BitVec 64) (spec : SpecsX86.Spec α)
    {ctx : X86.SepProp} {ccId : ProofLib.V4.CallConvId}
    {fnSpec : α → CpuProfile → FnSpec}
    (hccLookup : ∀ (x : α) (c : CpuProfile), c.Valid →
      x86CallConvTable.lookup ccId = some (fnSpec x c).cc)
    (hlm : ∀ (x : α) (c : CpuProfile), c.Valid → (fnSpec x c).lm = .erased)
    (htls : ∀ (x : α) (c : CpuProfile), c.Valid → (fnSpec x c).tls = none)
    (hfn : ∀ (x : α) (c : CpuProfile), c.Valid →
      FnSpecAt { prog := X86.Program.pureMem, onExit := fun _ => False, oom := fun _ => False }
        entry_rip (X86.sepConj ctx (X86.cpuOwn c)) (fnSpec x c))
    (hctx : ∀ m, SpecsX86.ElfCodeLoaded img m →
      X86.Entails (X86.memPool m (elfFrozenDom img)) (X86.bupd ctx))
    (hcap : ∀ (x : α) (s0 : X86.State),
      SpecsX86.SysvEntry s0 entry_rip → SpecsX86.WellFormedEntry s0 → s0.cpu.Valid →
      SpecsX86.ElfCodeLoaded img s0.mem →
      ∃ cap : Nat, (fnSpec x s0.cpu).stackNeed ≤ cap ∧
        (∀ h : SpecsX86.Heap, (spec.pre x s0).holds h →
          X86.GroundHoldsExact (toGroundHeap h)
            (X86.bupd (X86.sepConj (X86.stackBytes (s0.readReg64 .rsp) cap)
              ((fnSpec x s0.cpu).spec.pre
                (readCallConvArgs (fnSpec x s0.cpu).cc (X86Regs.ofState s0)))))) ∧
        (∀ rb',
          X86.SepNoStop (X86.sepConj (X86.stackBytes (s0.readReg64 .rsp) cap)
            ((fnSpec x s0.cpu).spec.post
              (readCallConvArgs (fnSpec x s0.cpu).cc (X86Regs.ofState s0))
              (readCallConvRets (fnSpec x s0.cpu).cc rb')))) ∧
        (∀ (retAddr : BitVec 64) (sf : X86.State) (h_post : AtomSep.GroundHeap),
          sf.status = .Running → sf.rip = retAddr →
          SysvPreserved (fnSpec x s0.cpu).cc (X86Regs.ofState s0) (X86Regs.ofState sf) →
          X86.GroundHoldsAt sf h_post
            (X86.sepConj (X86.stackBytes (s0.readReg64 .rsp) cap)
              ((fnSpec x s0.cpu).spec.post
                (readCallConvArgs (fnSpec x s0.cpu).cc (X86Regs.ofState s0))
                (readCallConvRets (fnSpec x s0.cpu).cc (X86Regs.ofState sf)))) →
          ∃ h_spec : AtomSep.GroundHeap,
            h_spec.Sub h_post ∧ (spec.post x s0 sf).holds (ofGroundHeap h_spec))) :
    SpecsX86.subroutine_ok_with .sysv X86.Program.pureMem (SpecsX86.ElfCodeLoaded img) entry_rip
      spec (fun s => SpecsX86.WellFormedEntry s ∧ s.cpu.Valid) :=
  subroutine_ok_with_of_fnSpecAt_dep X86.Program.pureMem (SpecsX86.ElfCodeLoaded img) entry_rip spec
    (fun _ h => h.1) (fun _ h => h.2) hccLookup hlm htls hfn
    (fun _ hcode => elfCodeLoaded_frozenDom hcode) hctx
    (fun x s0 hsysv hinv hcode => hcap x s0 hsysv hinv.1 hinv.2 hcode)

/-- Bridge a `ProofLib.X86.ABI.FnSpecAt` proof (with `lm = .erased`, `tls = none`, and `ctx` paired
    with `cpuOwn c`) directly into `SpecsX86.subroutine_ok_with .sysv`, discharging `MXCSR`
    control/reserved preservation automatically via framed `X86.mxcsrCtrlOwn`. Allows `|==>` in
    `hPreExact` so `groundHoldsExact_stackFrame_bupd` composes directly with `fnSpec.spec.pre`. -/
theorem subroutine_ok_with_of_fnSpecAt {α : Type}
    (prog : X86.Program) (codeLoaded : X86.Memory → Prop) (entry_rip : BitVec 64)
    (spec : SpecsX86.Spec α)
    {frozenDom : BitVec 64 → Bool} {ctx : X86.SepProp} {entryInv : X86.State → Prop}
    {ccId : ProofLib.V4.CallConvId} {fnSpec : FnSpec}
    (hccLookup : x86CallConvTable.lookup ccId = some fnSpec.cc)
    (hlm : fnSpec.lm = .erased)
    (htls : fnSpec.tls = none)
    (hfn : ∀ c : CpuProfile,
      FnSpecAt { prog := prog, onExit := fun _ => False, oom := fun _ => False }
        entry_rip (X86.sepConj ctx (X86.cpuOwn c)) fnSpec)
    (hinv_wf : ∀ s0, entryInv s0 → SpecsX86.WellFormedEntry s0)
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hctx : ∀ m, codeLoaded m → X86.Entails (X86.memPool m frozenDom) (X86.bupd ctx))
    (hcap : ∀ (x : α) (s0 : X86.State),
      SpecsX86.SysvEntry s0 entry_rip → entryInv s0 → codeLoaded s0.mem →
      ∃ cap : Nat, fnSpec.stackNeed ≤ cap ∧
        (∀ h : SpecsX86.Heap, (spec.pre x s0).holds h →
          X86.GroundHoldsExact (toGroundHeap h)
            (X86.bupd (X86.sepConj (X86.stackBytes (s0.readReg64 .rsp) cap)
              (fnSpec.spec.pre (readCallConvArgs fnSpec.cc (X86Regs.ofState s0)))))) ∧
        (∀ rb',
          X86.SepNoStop (X86.sepConj (X86.stackBytes (s0.readReg64 .rsp) cap)
            (fnSpec.spec.post (readCallConvArgs fnSpec.cc (X86Regs.ofState s0))
              (readCallConvRets fnSpec.cc rb')))) ∧
        (∀ (retAddr : BitVec 64) (sf : X86.State) (h_post : AtomSep.GroundHeap),
          sf.status = .Running → sf.rip = retAddr →
          SysvPreserved fnSpec.cc (X86Regs.ofState s0) (X86Regs.ofState sf) →
          X86.GroundHoldsAt sf h_post
            (X86.sepConj (X86.stackBytes (s0.readReg64 .rsp) cap)
              (fnSpec.spec.post (readCallConvArgs fnSpec.cc (X86Regs.ofState s0))
                (readCallConvRets fnSpec.cc (X86Regs.ofState sf)))) →
          ∃ h_spec : AtomSep.GroundHeap,
            h_spec.Sub h_post ∧ (spec.post x s0 sf).holds (ofGroundHeap h_spec))) :
    SpecsX86.subroutine_ok_with .sysv prog codeLoaded entry_rip spec entryInv :=
  subroutine_ok_with_of_fnSpecAt_dep (cpuInv := fun _ => True) (fnSpec := fun _ _ => fnSpec)
    prog codeLoaded entry_rip spec hinv_wf (fun _ _ => trivial)
    (fun _ _ _ => hccLookup) (fun _ _ _ => hlm) (fun _ _ _ => htls) (fun _ c _ => hfn c)
    hfrozen hctx hcap

/-- Specialization of `subroutine_ok_with_of_fnSpecAt` to `X86.Program.pureMem`,
    `SpecsX86.ElfCodeLoaded img`, `elfFrozenDom img`, and
    `entryInv := fun s => SpecsX86.WellFormedEntry s ∧ s.cpu.Valid`. -/
theorem subroutine_ok_with_elf_of_fnSpecAt {α : Type}
    (img : ElfImage) (entry_rip : BitVec 64) (spec : SpecsX86.Spec α)
    {ctx : X86.SepProp} {ccId : ProofLib.V4.CallConvId} {fnSpec : FnSpec}
    (hccLookup : x86CallConvTable.lookup ccId = some fnSpec.cc)
    (hlm : fnSpec.lm = .erased)
    (htls : fnSpec.tls = none)
    (hfn : ∀ c : CpuProfile,
      FnSpecAt { prog := X86.Program.pureMem, onExit := fun _ => False, oom := fun _ => False }
        entry_rip (X86.sepConj ctx (X86.cpuOwn c)) fnSpec)
    (hctx : ∀ m, SpecsX86.ElfCodeLoaded img m →
      X86.Entails (X86.memPool m (elfFrozenDom img)) (X86.bupd ctx))
    (hcap : ∀ (x : α) (s0 : X86.State),
      SpecsX86.SysvEntry s0 entry_rip → SpecsX86.WellFormedEntry s0 → s0.cpu.Valid →
      SpecsX86.ElfCodeLoaded img s0.mem →
      ∃ cap : Nat, fnSpec.stackNeed ≤ cap ∧
        (∀ h : SpecsX86.Heap, (spec.pre x s0).holds h →
          X86.GroundHoldsExact (toGroundHeap h)
            (X86.bupd (X86.sepConj (X86.stackBytes (s0.readReg64 .rsp) cap)
              (fnSpec.spec.pre (readCallConvArgs fnSpec.cc (X86Regs.ofState s0)))))) ∧
        (∀ rb',
          X86.SepNoStop (X86.sepConj (X86.stackBytes (s0.readReg64 .rsp) cap)
            (fnSpec.spec.post (readCallConvArgs fnSpec.cc (X86Regs.ofState s0))
              (readCallConvRets fnSpec.cc rb')))) ∧
        (∀ (retAddr : BitVec 64) (sf : X86.State) (h_post : AtomSep.GroundHeap),
          sf.status = .Running → sf.rip = retAddr →
          SysvPreserved fnSpec.cc (X86Regs.ofState s0) (X86Regs.ofState sf) →
          X86.GroundHoldsAt sf h_post
            (X86.sepConj (X86.stackBytes (s0.readReg64 .rsp) cap)
              (fnSpec.spec.post (readCallConvArgs fnSpec.cc (X86Regs.ofState s0))
                (readCallConvRets fnSpec.cc (X86Regs.ofState sf)))) →
          ∃ h_spec : AtomSep.GroundHeap,
            h_spec.Sub h_post ∧ (spec.post x s0 sf).holds (ofGroundHeap h_spec))) :
    SpecsX86.subroutine_ok_with .sysv X86.Program.pureMem (SpecsX86.ElfCodeLoaded img) entry_rip
      spec (fun s => SpecsX86.WellFormedEntry s ∧ s.cpu.Valid) :=
  subroutine_ok_with_of_fnSpecAt X86.Program.pureMem (SpecsX86.ElfCodeLoaded img) entry_rip spec
    hccLookup hlm htls hfn (fun _ h => h.1) (fun _ hcode => elfCodeLoaded_frozenDom hcode) hctx
    (fun x s0 hsysv hinv hcode => hcap x s0 hsysv hinv.1 hinv.2 hcode)

end X86.Effects
