/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import SpecsX86.Ct
public import ProofLib.X86.Logic.Core
public import ProofLib.X86.Logic.StackFrame
public import ProofLib.X86.Logic.Hoare

/-!
# x86-64 Strict Constant-Time Subroutine Adequacy Bridge (`ProofLib.X86.Effects.SubroutineCt`)

- **Layer / Role**: Opt-in untrusted verification infrastructure (`ProofLib:X86`, `Role::Proof`).
- **Purpose**: Bridges `ProofLib.X86.Logic.Core` (`X86.ReachesEff`, `X86.GroundHoldsExact`,
  `X86.GroundHoldsAt`) directly into `SpecsX86.Ct` (`subroutine_ct_with`, `ComputesCT`,
  `FnEncoding.TotalOnSecrets`) under `SpecsX86.LeakageModel.classicCt` and
  `SpecsX86.EnvModel.ofProgram prog` (including `SpecsX86.EnvModel.noSyscalls`), with **zero**
  external `hTrace` assumptions:
  1. **Ground heap isomorphism**: lossless bijection `toGroundHeap` / `ofGroundHeap` between
     `SpecsX86.Heap` and `AtomSep.GroundHeap`, preserving `Disjoint`, `union`, `GhostValid`, and
     `Matches`.
  2. **Points-to & return-slot lifts**: lifts `(cenv.rsp ↦₆₄ cenv.retAddr)` directly into
     `X86.retSlot cenv.rsp cenv.retAddr` (`ptsToU64 cenv.rsp .full cenv.retAddr`), plus lifts and
     peels for `↦₈`, `↦ₛ`, `↦₆₄`, `↦ᵣ`, and `memRegion`.
  3. **Traced reachability & adequacy**: `stepReachesTrace_to_modelStepReaches_ofProgram`,
     `subroutine_ct_with_of_reachesEff_classicCt`, and `computesCt_of_reachesEff_classicCt`,
     automatically framing `fsBaseOwn s0.fsBase ∗ gsBaseOwn s0.gsBase` and `retSlot cenv.rsp cenv.retAddr`.
  4. **Non-vacuity automation**: metadata-preserving `patchRwBytesOnly` / `patchRwBytesOnlyList`
     and `totalOnSecrets_of_patchRw` for `SpecsX86.FnEncoding.TotalOnSecrets`.
-/

set_option autoImplicit false

namespace X86.Effects

open AsmCore X86 SpecsX86
open scoped SpecsX86

public section

/-! ## 1. `SpecsX86.Heap` ↔ `AtomSep.GroundHeap` Isomorphism -/

/-- Map a `SpecsX86.HeapCell` into the ISA-agnostic `AtomSep.GroundCell`. -/
@[expose] def toGroundCell : SpecsX86.HeapCell → AtomSep.GroundCell
  | .rw b => .rw b
  | .ro b => .ro b
  | .protNone => .protNone
  | .lazy => .lazy

/-- Map an `AtomSep.GroundCell` back into `SpecsX86.HeapCell`. -/
@[expose] def ofGroundCell : AtomSep.GroundCell → SpecsX86.HeapCell
  | .rw b => .rw b
  | .ro b => .ro b
  | .protNone => .protNone
  | .lazy => .lazy

@[simp] theorem ofGroundCell_toGroundCell (c : SpecsX86.HeapCell) :
    ofGroundCell (toGroundCell c) = c := by cases c <;> rfl

@[simp] theorem toGroundCell_ofGroundCell (c : AtomSep.GroundCell) :
    toGroundCell (ofGroundCell c) = c := by cases c <;> rfl

/-- Map a `SpecsX86.Heap` into `AtomSep.GroundHeap`. -/
@[expose] def toGroundHeap (h : SpecsX86.Heap) : AtomSep.GroundHeap where
  phys a := (h.phys a).map toGroundCell
  auth := h.auth
  frag := h.frag

/-- Map an `AtomSep.GroundHeap` back into `SpecsX86.Heap`. -/
@[expose] def ofGroundHeap (h : AtomSep.GroundHeap) : SpecsX86.Heap where
  phys a := (h.phys a).map ofGroundCell
  auth := h.auth
  frag := h.frag

theorem ofGroundHeap_toGroundHeap (h : SpecsX86.Heap) :
    ofGroundHeap (toGroundHeap h) = h := by
  cases h with
  | mk p a f =>
    simp only [ofGroundHeap, toGroundHeap]
    congr 1
    funext x
    cases p x <;> simp

theorem toGroundHeap_ofGroundHeap (h : AtomSep.GroundHeap) :
    toGroundHeap (ofGroundHeap h) = h := by
  cases h with
  | mk p a f =>
    simp only [toGroundHeap, ofGroundHeap]
    congr 1
    funext x
    cases p x <;> simp

@[simp] theorem toGroundHeap_empty :
    toGroundHeap SpecsX86.Heap.empty = AtomSep.GroundHeap.empty := rfl

@[simp] theorem ofGroundHeap_empty :
    ofGroundHeap AtomSep.GroundHeap.empty = SpecsX86.Heap.empty := rfl

theorem toGroundHeap_disjoint {h1 h2 : SpecsX86.Heap} (hd : h1.Disjoint h2) :
    (toGroundHeap h1).Disjoint (toGroundHeap h2) := by
  refine ⟨fun a => ?_, hd.2.1, hd.2.2.1, hd.2.2.2⟩
  rcases hd.1 a with h | h | ⟨b, h1b, h2b⟩
  · left; simp [toGroundHeap, h]
  · right; left; simp [toGroundHeap, h]
  · right; right; exact ⟨b, by simp [toGroundHeap, h1b, toGroundCell], by simp [toGroundHeap, h2b, toGroundCell]⟩

theorem ofGroundHeap_disjoint {h1 h2 : AtomSep.GroundHeap} (hd : h1.Disjoint h2) :
    (ofGroundHeap h1).Disjoint (ofGroundHeap h2) := by
  refine ⟨fun a => ?_, hd.2.1, hd.2.2.1, hd.2.2.2⟩
  rcases hd.1 a with h | h | ⟨b, h1b, h2b⟩
  · left; simp [ofGroundHeap, h]
  · right; left; simp [ofGroundHeap, h]
  · right; right; exact ⟨b, by simp [ofGroundHeap, h1b, ofGroundCell], by simp [ofGroundHeap, h2b, ofGroundCell]⟩

theorem toGroundHeap_union (h1 h2 : SpecsX86.Heap) :
    toGroundHeap (h1.union h2) = (toGroundHeap h1).union (toGroundHeap h2) := by
  cases h1 with
  | mk p1 a1 f1 =>
    cases h2 with
    | mk p2 a2 f2 =>
      refine AtomSep.GroundHeap.ext ?_ rfl rfl
      funext a
      simp only [toGroundHeap, SpecsX86.Heap.union, AtomSep.GroundHeap.union]
      cases p1 a <;> rfl

theorem ofGroundHeap_union (h1 h2 : AtomSep.GroundHeap) :
    ofGroundHeap (h1.union h2) = (ofGroundHeap h1).union (ofGroundHeap h2) := by
  cases h1 with
  | mk p1 a1 f1 =>
    cases h2 with
    | mk p2 a2 f2 =>
      simp only [ofGroundHeap, SpecsX86.Heap.union, AtomSep.GroundHeap.union]
      congr 1
      funext a
      cases p1 a <;> rfl

private theorem metaReadable_eq_not_isLazyFree (m : X86.Memory) (a : BitVec 64) :
    m.metaReadable a = !m.isLazyFree a := by
  simp only [AsmCore.Mem.metaReadable, AsmCore.Mem.isLazyFree]
  cases hc : m.cells a with
  | none => rfl
  | some p =>
    cases p with
    | mk om b =>
      cases om with
      | none => rfl
      | some q =>
        cases q with
        | mk pm v =>
          cases v; rfl

theorem toGroundHeap_matches {h : SpecsX86.Heap} {m : X86.Memory} (hm : h.Matches m) :
    (toGroundHeap h).Matches m := by
  refine ⟨fun a c hc => ?_, hm.2⟩
  simp only [toGroundHeap, Option.map_eq_some_iff] at hc
  obtain ⟨c0, hc0, rfl⟩ := hc
  have h0 := hm.1 a c0 hc0
  have hmr := metaReadable_eq_not_isLazyFree m a
  cases c0 with
  | rw b =>
    rcases h0 with ⟨hr, hp, hr0⟩
    rw [hmr, Bool.not_eq_true'] at hr0
    exact ⟨hr, hp, hr0⟩
  | ro b =>
    rcases h0 with ⟨hr, hp, hr0⟩
    rw [hmr, Bool.not_eq_true'] at hr0
    exact ⟨hr, hp, hr0⟩
  | protNone =>
    rcases h0 with ⟨hp, hr0⟩
    rw [hmr, Bool.not_eq_true'] at hr0
    exact ⟨hp, hr0⟩
  | lazy => exact h0

theorem ofGroundHeap_matches {h : AtomSep.GroundHeap} {m : X86.Memory} (hm : h.Matches m) :
    (ofGroundHeap h).Matches m := by
  refine ⟨fun a c hc => ?_, hm.2⟩
  simp only [ofGroundHeap, Option.map_eq_some_iff] at hc
  obtain ⟨c0, hc0, rfl⟩ := hc
  have h0 := hm.1 a c0 hc0
  have hmr := metaReadable_eq_not_isLazyFree m a
  cases c0 with
  | rw b =>
    rcases h0 with ⟨hr, hp, hlf⟩
    exact ⟨hr, hp, by rw [hmr, hlf]; rfl⟩
  | ro b =>
    rcases h0 with ⟨hr, hp, hlf⟩
    exact ⟨hr, hp, by rw [hmr, hlf]; rfl⟩
  | protNone =>
    rcases h0 with ⟨hp, hlf⟩
    exact ⟨hp, by rw [hmr, hlf]; rfl⟩
  | lazy => exact h0

theorem groundHeap_union_assoc (h1 h2 h3 : AtomSep.GroundHeap) :
    (h1.union h2).union h3 = h1.union (h2.union h3) := by
  cases h1 with
  | mk p1 a1 f1 =>
    cases h2 with
    | mk p2 a2 f2 =>
      cases h3 with
      | mk p3 a3 f3 =>
        refine AtomSep.GroundHeap.ext ?_ ?_ ?_
        · funext a; simp only [AtomSep.GroundHeap.union]; cases p1 a <;> rfl
        · funext γ; simp only [AtomSep.GroundHeap.union]; cases a1 γ <;> rfl
        · funext γ k; simp only [AtomSep.GroundHeap.union]; cases f1 γ k <;> rfl

theorem groundHeap_disjoint_union_left {h1 h2 h3 : AtomSep.GroundHeap}
    (hd12 : h1.Disjoint h2) (hd : (h1.union h2).Disjoint h3) :
    h1.Disjoint (h2.union h3) := by
  refine ⟨fun a => ?_, fun γ => ?_, fun γ k => ?_, fun γ m k v h => ?_⟩
  · rcases hd12.1 a with h1n | h2n | ⟨b, h1b, h2b⟩
    · exact Or.inl h1n
    · simp only [AtomSep.GroundHeap.union, h2n]
      rcases hd.1 a with hu | h3n | ⟨b, hub, h3b⟩
      · simp only [AtomSep.GroundHeap.union] at hu
        cases h1a : h1.phys a with
        | none => exact Or.inl rfl
        | some _ => rw [h1a] at hu; cases hu
      · exact Or.inr (Or.inl h3n)
      · simp only [AtomSep.GroundHeap.union] at hub
        cases h1a : h1.phys a with
        | none => exact Or.inl rfl
        | some _ => rw [h1a] at hub; cases hub; exact Or.inr (Or.inr ⟨b, rfl, h3b⟩)
    · simp only [AtomSep.GroundHeap.union, h2b]
      exact Or.inr (Or.inr ⟨b, h1b, rfl⟩)
  · rcases hd12.2.1 γ with h1n | h2n
    · exact Or.inl h1n
    · simp only [AtomSep.GroundHeap.union, h2n]
      rcases hd.2.1 γ with hu | h3n
      · simp only [AtomSep.GroundHeap.union] at hu
        cases h1g : h1.auth γ with
        | none => exact Or.inl rfl
        | some _ => rw [h1g] at hu; cases hu
      · exact Or.inr h3n
  · rcases hd12.2.2.1 γ k with h1n | h2n
    · exact Or.inl h1n
    · simp only [AtomSep.GroundHeap.union, h2n]
      rcases hd.2.2.1 γ k with hu | h3n
      · simp only [AtomSep.GroundHeap.union] at hu
        cases h1f : h1.frag γ k with
        | none => exact Or.inl rfl
        | some _ => rw [h1f] at hu; cases hu
      · exact Or.inr h3n
  · rcases h with ⟨h1a, h23f⟩ | ⟨h23a, h1f⟩
    · simp only [AtomSep.GroundHeap.union] at h23f
      cases h2f : h2.frag γ k with
      | some _ => rw [h2f] at h23f; cases h23f; exact hd12.2.2.2 γ m k v (Or.inl ⟨h1a, h2f⟩)
      | none =>
        rw [h2f] at h23f
        exact hd.2.2.2 γ m k v (Or.inl ⟨by simp [AtomSep.GroundHeap.union, h1a], h23f⟩)
    · simp only [AtomSep.GroundHeap.union] at h23a
      cases h2a : h2.auth γ with
      | some _ => rw [h2a] at h23a; cases h23a; exact hd12.2.2.2 γ m k v (Or.inr ⟨h2a, h1f⟩)
      | none =>
        rw [h2a] at h23a
        exact hd.2.2.2 γ m k v (Or.inr ⟨h23a, by simp [AtomSep.GroundHeap.union, h1f]⟩)

theorem groundHeap_disjoint_union_right_fst {h1 h2 h3 : AtomSep.GroundHeap}
    (hd : (h1.union h2).Disjoint h3) : h1.Disjoint h3 := by
  refine ⟨fun a => ?_, fun γ => ?_, fun γ k => ?_, fun γ m k v h => ?_⟩
  · rcases hd.1 a with hu | h3n | ⟨b, hub, h3b⟩
    · simp only [AtomSep.GroundHeap.union] at hu
      cases h1a : h1.phys a with
      | none => exact Or.inl rfl
      | some _ => rw [h1a] at hu; cases hu
    · exact Or.inr (Or.inl h3n)
    · simp only [AtomSep.GroundHeap.union] at hub
      cases h1a : h1.phys a with
      | none => exact Or.inl rfl
      | some _ => rw [h1a] at hub; cases hub; exact Or.inr (Or.inr ⟨b, rfl, h3b⟩)
  · rcases hd.2.1 γ with hu | h3n
    · simp only [AtomSep.GroundHeap.union] at hu
      cases h1g : h1.auth γ with
      | none => exact Or.inl rfl
      | some _ => rw [h1g] at hu; cases hu
    · exact Or.inr h3n
  · rcases hd.2.2.1 γ k with hu | h3n
    · simp only [AtomSep.GroundHeap.union] at hu
      cases h1f : h1.frag γ k with
      | none => exact Or.inl rfl
      | some _ => rw [h1f] at hu; cases hu
    · exact Or.inr h3n
  · rcases h with ⟨h1a, h3f⟩ | ⟨h3a, h1f⟩
    · exact hd.2.2.2 γ m k v (Or.inl ⟨by simp [AtomSep.GroundHeap.union, h1a], h3f⟩)
    · exact hd.2.2.2 γ m k v (Or.inr ⟨h3a, by simp [AtomSep.GroundHeap.union, h1f]⟩)

theorem groundHeap_disjoint_union_right_snd {h1 h2 h3 : AtomSep.GroundHeap}
    (hd12 : h1.Disjoint h2) (hd : (h1.union h2).Disjoint h3) : h2.Disjoint h3 := by
  refine ⟨fun a => ?_, fun γ => ?_, fun γ k => ?_, fun γ m k v h => ?_⟩
  · rcases hd.1 a with hu | h3n | ⟨b, hub, h3b⟩
    · simp only [AtomSep.GroundHeap.union] at hu
      cases h1a : h1.phys a with
      | none => rw [h1a] at hu; exact Or.inl hu
      | some _ => rw [h1a] at hu; cases hu
    · exact Or.inr (Or.inl h3n)
    · simp only [AtomSep.GroundHeap.union] at hub
      cases h1a : h1.phys a with
      | none => rw [h1a] at hub; exact Or.inr (Or.inr ⟨b, hub, h3b⟩)
      | some _ =>
        rw [h1a] at hub; cases hub
        rcases hd12.1 a with h | h | ⟨_, h1b', h2b'⟩
        · rw [h] at h1a; cases h1a
        · exact Or.inl h
        · rw [h1b'] at h1a; cases h1a; exact Or.inr (Or.inr ⟨b, h2b', h3b⟩)
  · rcases hd.2.1 γ with hu | h3n
    · simp only [AtomSep.GroundHeap.union] at hu
      cases h1g : h1.auth γ with
      | none => rw [h1g] at hu; exact Or.inl hu
      | some _ => rw [h1g] at hu; cases hu
    · exact Or.inr h3n
  · rcases hd.2.2.1 γ k with hu | h3n
    · simp only [AtomSep.GroundHeap.union] at hu
      cases h1f : h1.frag γ k with
      | none => rw [h1f] at hu; exact Or.inl hu
      | some _ => rw [h1f] at hu; cases hu
    · exact Or.inr h3n
  · rcases h with ⟨h2a, h3f⟩ | ⟨h3a, h2f⟩
    · have h1n : h1.auth γ = none := by
        rcases hd12.2.1 γ with h | h
        · exact h
        · rw [h] at h2a; cases h2a
      exact hd.2.2.2 γ m k v (Or.inl ⟨by simp [AtomSep.GroundHeap.union, h1n, h2a], h3f⟩)
    · have h1n : h1.frag γ k = none := by
        rcases hd12.2.2.1 γ k with h | h
        · exact h
        · rw [h] at h2f; cases h2f
      exact hd.2.2.2 γ m k v (Or.inr ⟨h3a, by simp [AtomSep.GroundHeap.union, h1n, h2f]⟩)

/-! ## 2. `SepNoStop` Instances & Points-To / Return-Slot Ground Lifts -/

instance sepNoStop_ptsToU8 (a : BitVec 64) (q : AtomSep.Dfrac) (v : BitVec 8) :
    X86.SepNoStop (X86.ptsToU8 a q v) := inferInstanceAs (X86.SepNoStop (X86.ptsTo a q [v]))

instance sepNoStop_ptsToU16 (a : BitVec 64) (q : AtomSep.Dfrac) (v : BitVec 16) :
    X86.SepNoStop (X86.ptsToU16 a q v) :=
  inferInstanceAs (X86.SepNoStop (X86.ptsTo a q (AsmCore.leBytes16 v)))

instance sepNoStop_ptsToU32 (a : BitVec 64) (q : AtomSep.Dfrac) (v : BitVec 32) :
    X86.SepNoStop (X86.ptsToU32 a q v) :=
  inferInstanceAs (X86.SepNoStop (X86.ptsTo a q (AsmCore.leBytes32 v)))

instance sepNoStop_ptsToU64 (a : BitVec 64) (q : AtomSep.Dfrac) (v : BitVec 64) :
    X86.SepNoStop (X86.ptsToU64 a q v) :=
  inferInstanceAs (X86.SepNoStop (X86.ptsTo a q (AsmCore.leBytes64 v)))

instance sepNoStop_ptsToU128 (a : BitVec 64) (q : AtomSep.Dfrac) (v : BitVec 128) :
    X86.SepNoStop (X86.ptsToU128 a q v) :=
  inferInstanceAs (X86.SepNoStop (X86.ptsTo a q (AsmCore.leBytes128 v)))

instance sepNoStop_retSlot (rsp retAddr : BitVec 64) :
    X86.SepNoStop (X86.retSlot rsp retAddr) :=
  inferInstanceAs (X86.SepNoStop (X86.ptsToU64 rsp .full retAddr))

instance sepNoStop_stackBytes (rsp : BitVec 64) (cap : Nat) :
    X86.SepNoStop (X86.stackBytes rsp cap) :=
  inferInstanceAs (X86.SepNoStop (X86.ptsToUninit (rsp - BitVec.ofNat 64 cap) cap))

private theorem bv64_eq_of_sub_toNat_zero {x a : BitVec 64} (hz : (x - a).toNat = 0) : x = a := by
  have h0 : x - a = 0#64 := BitVec.eq_of_toNat_eq hz
  calc x = (x - a) + a := (BitVec.sub_add_cancel x a).symm
    _ = 0#64 + a := by rw [h0]
    _ = a := BitVec.zero_add a

theorem groundHoldsExact_emp {h : SpecsX86.Heap} (hh : SpecsX86.emp.holds h) :
    X86.GroundHoldsExact (toGroundHeap h) X86.emp := by
  subst hh; exact X86.GroundHoldsExact.emp

theorem groundHoldsExact_pure {φ : Prop} {h : SpecsX86.Heap} (hh : (⌜φ⌝ : SpecsX86.SepProp).holds h) :
    X86.GroundHoldsExact (toGroundHeap h) (X86.pure φ) := by
  rcases hh with ⟨rfl, hφ⟩
  exact X86.GroundHoldsExact.pure hφ

theorem groundHoldsExact_sepConj {P1 P2 : SpecsX86.SepProp} {Q1 Q2 : X86.SepProp} {h : SpecsX86.Heap}
    (h1 : ∀ hx, P1.holds hx → X86.GroundHoldsExact (toGroundHeap hx) Q1)
    (h2 : ∀ hx, P2.holds hx → X86.GroundHoldsExact (toGroundHeap hx) Q2)
    (hh : (P1 ∗ P2).holds h) :
    X86.GroundHoldsExact (toGroundHeap h) (X86.sepConj Q1 Q2) := by
  rcases hh with ⟨hx1, hx2, hd, rfl, hp1, hp2⟩
  rw [toGroundHeap_union]
  exact X86.GroundHoldsExact.sep (toGroundHeap_disjoint hd) (h1 hx1 hp1) (h2 hx2 hp2)

theorem groundHoldsExact_pointsTo8 {a : BitVec 64} {v : BitVec 8} {h : SpecsX86.Heap}
    (hh : (a ↦₈ v).holds h) :
    X86.GroundHoldsExact (toGroundHeap h) (X86.ptsTo a .full [v]) := by
  subst hh
  have h1 := X86.GroundHoldsExact.ptsTo_full a [v] (by simp)
  have heq :
      ({ phys := fun x =>
          if hlt : (x - a).toNat < ([v] : List (BitVec 8)).length then
            some (.rw (([v] : List (BitVec 8))[(x - a).toNat]'hlt))
          else none } : AtomSep.GroundHeap) =
      toGroundHeap (SpecsX86.Heap.singleton a v) := by
    refine AtomSep.GroundHeap.ext ?_ rfl rfl
    funext x
    simp only [toGroundHeap, SpecsX86.Heap.singleton, List.length_singleton]
    by_cases hx : x = a
    · subst hx
      have hsub : (x - x).toNat < 1 := by simp
      simp only [hsub, ↓reduceDIte, beq_self_eq_true, ↓reduceIte, Option.map_some, toGroundCell]
      have hz : (x - x).toNat = 0 := by simp
      simp only [hz, List.getElem_cons_zero]
    · have hsub : ¬ (x - a).toNat < 1 := fun hlt => hx (bv64_eq_of_sub_toNat_zero (by omega))
      have hbeq : (x == a) = false := beq_false_of_ne hx
      simp only [hsub, ↓reduceDIte, hbeq, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  rwa [heq] at h1

theorem groundHoldsExact_pointsTo8RO {a : BitVec 64} {v : BitVec 8} {h : SpecsX86.Heap}
    (hh : (a ↦₈ᵣ v).holds h) :
    X86.GroundHoldsExact (toGroundHeap h) (X86.ptsTo a .discarded [v]) := by
  subst hh
  have h1 := X86.GroundHoldsExact.ptsTo_discarded a [v] (by simp)
  have heq :
      ({ phys := fun x =>
          if hlt : (x - a).toNat < ([v] : List (BitVec 8)).length then
            some (.ro (([v] : List (BitVec 8))[(x - a).toNat]'hlt))
          else none } : AtomSep.GroundHeap) =
      toGroundHeap (SpecsX86.Heap.singletonRO a v) := by
    refine AtomSep.GroundHeap.ext ?_ rfl rfl
    funext x
    simp only [toGroundHeap, SpecsX86.Heap.singletonRO, List.length_singleton]
    by_cases hx : x = a
    · subst hx
      have hsub : (x - x).toNat < 1 := by simp
      simp only [hsub, ↓reduceDIte, beq_self_eq_true, ↓reduceIte, Option.map_some, toGroundCell]
      have hz : (x - x).toNat = 0 := by simp
      simp only [hz, List.getElem_cons_zero]
    · have hsub : ¬ (x - a).toNat < 1 := fun hlt => hx (bv64_eq_of_sub_toNat_zero (by omega))
      have hbeq : (x == a) = false := beq_false_of_ne hx
      simp only [hsub, ↓reduceDIte, hbeq, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  rwa [heq] at h1

theorem groundHoldsExact_pointsToBytes {a : BitVec 64} {bs : List (BitVec 8)} {h : SpecsX86.Heap}
    (hlen : bs.length ≤ 2 ^ 64) (hh : (a ↦ₛ bs).holds h) :
    X86.GroundHoldsExact (toGroundHeap h) (X86.ptsTo a .full bs) := by
  induction bs generalizing a h with
  | nil =>
    rw [X86.ptsTo_nil]
    exact groundHoldsExact_emp hh
  | cons b rest ih =>
    have hlen' : rest.length ≤ 2 ^ 64 := by simp at hlen; omega
    have hcons : X86.ptsTo a .full (b :: rest) =
        X86.sepConj (X86.ptsTo a .full [b]) (X86.ptsTo (a + 1#64) .full rest) := by
      have happ := X86.ptsTo_append (addr := a) (q := .full) (bs1 := [b]) (bs2 := rest)
        (by simp at hlen ⊢; omega)
      simpa using happ
    rw [hcons]
    exact groundHoldsExact_sepConj
      (fun _ hx => groundHoldsExact_pointsTo8 hx)
      (fun _ hx => ih hlen' hx)
      hh

theorem groundHoldsExact_pointsToBytesRO {a : BitVec 64} {bs : List (BitVec 8)} {h : SpecsX86.Heap}
    (hlen : bs.length ≤ 2 ^ 64) (hh : (a ↦ᵣ bs).holds h) :
    X86.GroundHoldsExact (toGroundHeap h) (X86.ptsTo a .discarded bs) := by
  induction bs generalizing a h with
  | nil =>
    rw [X86.ptsTo_nil]
    exact groundHoldsExact_emp hh
  | cons b rest ih =>
    have hlen' : rest.length ≤ 2 ^ 64 := by simp at hlen; omega
    have hcons : X86.ptsTo a .discarded (b :: rest) =
        X86.sepConj (X86.ptsTo a .discarded [b]) (X86.ptsTo (a + 1#64) .discarded rest) := by
      have happ := X86.ptsTo_append (addr := a) (q := .discarded) (bs1 := [b]) (bs2 := rest)
        (by simp at hlen ⊢; omega)
      simpa using happ
    rw [hcons]
    exact groundHoldsExact_sepConj
      (fun _ hx => groundHoldsExact_pointsTo8RO hx)
      (fun _ hx => ih hlen' hx)
      hh

private theorem ptsToBytes_eq_pointsTo64 (a v : BitVec 64) :
    (a ↦₆₄ v) = (a ↦ₛ AsmCore.leBytes64 v) := by
  have h0 : a + 0#64 = a := BitVec.add_zero a
  have h2 : a + 1#64 + 1#64 = a + 2#64 := by rw [BitVec.add_assoc]; rfl
  have h3 : a + 2#64 + 1#64 = a + 3#64 := by rw [BitVec.add_assoc]; rfl
  have h4 : a + 3#64 + 1#64 = a + 4#64 := by rw [BitVec.add_assoc]; rfl
  have h5 : a + 4#64 + 1#64 = a + 5#64 := by rw [BitVec.add_assoc]; rfl
  have h6 : a + 5#64 + 1#64 = a + 6#64 := by rw [BitVec.add_assoc]; rfl
  have h7 : a + 6#64 + 1#64 = a + 7#64 := by rw [BitVec.add_assoc]; rfl
  have hemp : ∀ P : SpecsX86.SepProp, (P ∗ SpecsX86.emp) = P := by
    intro P
    apply SpecsX86.SepProp.ext
    funext hx
    apply propext
    constructor
    · rintro ⟨h1, h2, _, rfl, hp, rfl⟩
      have hu : h1.union SpecsX86.Heap.empty = h1 := by
        cases h1 with
        | mk p1 a1 f1 =>
          simp only [SpecsX86.Heap.union, SpecsX86.Heap.empty]
          congr 1
          · funext x; cases p1 x <;> rfl
          · funext γ; cases a1 γ <;> rfl
          · funext γ k; cases f1 γ k <;> rfl
      rw [hu]; exact hp
    · intro hp
      refine ⟨hx, SpecsX86.Heap.empty, ?_, ?_, hp, rfl⟩
      · exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr rfl, fun _ _ => Or.inr rfl,
          fun _ _ _ _ h => by rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h⟩
      · cases hx with
        | mk p1 a1 f1 =>
          simp only [SpecsX86.Heap.union, SpecsX86.Heap.empty]
          congr 1
          · funext x; cases p1 x <;> rfl
          · funext γ; cases a1 γ <;> rfl
          · funext γ k; cases f1 γ k <;> rfl
  simp only [SpecsX86.pointsTo64, SpecsX86.pointsToBytes, AsmCore.leBytes64,
    h0, h2, h3, h4, h5, h6, h7, hemp]

/-- Lift `SpecsX86.pointsTo64` (`a ↦₆₄ v`) directly into `X86.ptsToU64 a .full v`. -/
theorem groundHoldsExact_pointsTo64 {a v : BitVec 64} {h : SpecsX86.Heap}
    (hh : (a ↦₆₄ v).holds h) :
    X86.GroundHoldsExact (toGroundHeap h) (X86.ptsToU64 a .full v) := by
  rw [ptsToBytes_eq_pointsTo64] at hh
  exact groundHoldsExact_pointsToBytes (by simp [AsmCore.leBytes64]) hh

/-- Lift the exclusive caller return-address slot `(rsp ↦₆₄ retAddr)` directly into
    `X86.retSlot rsp retAddr`. -/
theorem groundHoldsExact_retSlot {rsp retAddr : BitVec 64} {h : SpecsX86.Heap}
    (hh : (rsp ↦₆₄ retAddr).holds h) :
    X86.GroundHoldsExact (toGroundHeap h) (X86.retSlot rsp retAddr) :=
  groundHoldsExact_pointsTo64 hh

/-- Construct the exact `SpecsX86.Heap` for `(addr ↦ₛ bs)` when `bs.length ≤ 2 ^ 64`. -/
theorem pointsToBytes_holds_of_rw_map (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64) :
    (addr ↦ₛ bs).holds
      (ofGroundHeap
        { phys := fun a =>
            if hlt : (a - addr).toNat < bs.length then some (.rw (bs[(a - addr).toNat]'hlt)) else none }) := by
  induction bs generalizing addr with
  | nil =>
    change ofGroundHeap _ = SpecsX86.Heap.empty
    simp only [ofGroundHeap, SpecsX86.Heap.empty, List.length_nil, Nat.not_lt_zero, ↓reduceDIte,
      Option.map_none]
  | cons b rest ih =>
    have hlen' : rest.length ≤ 2 ^ 64 := by simp at hlen; omega
    let hRest : AtomSep.GroundHeap :=
      { phys := fun a =>
          if hlt : (a - (addr + 1#64)).toNat < rest.length then
            some (.rw (rest[(a - (addr + 1#64)).toNat]'hlt))
          else none }
    refine ⟨SpecsX86.Heap.singleton addr b, ofGroundHeap hRest, ?_, ?_, rfl, ih (addr + 1#64) hlen'⟩
    · refine ⟨fun a => ?_, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
        fun _ _ _ _ h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h⟩
      by_cases ha : a = addr
      · subst ha
        right; left
        simp only [ofGroundHeap, hRest, Option.map_eq_none_iff]
        have hsub : ¬ (a - (a + 1#64)).toNat < rest.length := by
          have heq : a - (a + 1#64) = BitVec.ofNat 64 (2 ^ 64 - 1) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
          rw [heq]; simp at hlen ⊢; omega
        simp only [hsub, ↓reduceDIte]
      · left
        simp only [SpecsX86.Heap.singleton, beq_false_of_ne ha, Bool.false_eq_true, ↓reduceIte]
    · simp only [SpecsX86.Heap.union, SpecsX86.Heap.singleton, ofGroundHeap, hRest]
      congr 1
      funext a
      by_cases ha : a = addr
      · subst ha
        have hlt0 : (a - a).toNat < (b :: rest).length := by simp
        have hz : (a - a).toNat = 0 := by simp
        simp only [beq_self_eq_true, ↓reduceIte, hlt0, ↓reduceDIte, Option.map_some, ofGroundCell]
        simp only [hz, List.getElem_cons_zero]
      · have hbeq : (a == addr) = false := beq_false_of_ne ha
        have hnz : (a - addr).toNat ≠ 0 := fun hz => ha (bv64_eq_of_sub_toNat_zero hz)
        have hstep : (a - (addr + 1#64)).toNat = (a - addr).toNat - 1 := by
          have hsub : a - (addr + 1#64) = (a - addr) - 1#64 := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
          rw [hsub, BitVec.toNat_sub]
          have hpos : 0 < (a - addr).toNat := Nat.pos_of_ne_zero hnz
          have hlt2 := (a - addr).isLt
          have : (1#64 : BitVec 64).toNat = 1 := rfl
          omega
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        by_cases hlt : (a - (addr + 1#64)).toNat < rest.length
        · have hlt' : (a - addr).toNat < rest.length + 1 := by omega
          simp only [hlt, hlt', ↓reduceDIte, Option.map_some, ofGroundCell]
          have hget : (b :: rest)[(a - addr).toNat]'hlt' =
              rest[(a - (addr + 1#64)).toNat]'hlt := by
            have hidx : (a - addr).toNat = (a - (addr + 1#64)).toNat + 1 := by omega
            simp only [hidx, List.getElem_cons_succ]
          rw [hget]
        · have hlt' : ¬ (a - addr).toNat < rest.length + 1 := by omega
          simp only [hlt, hlt', ↓reduceDIte, Option.map_none]

/-- Construct the exact `SpecsX86.Heap` for `(addr ↦ᵣ bs)` when `bs.length ≤ 2 ^ 64`. -/
theorem pointsToBytesRO_holds_of_ro_map (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64) :
    (addr ↦ᵣ bs).holds
      (ofGroundHeap
        { phys := fun a =>
            if hlt : (a - addr).toNat < bs.length then some (.ro (bs[(a - addr).toNat]'hlt)) else none }) := by
  induction bs generalizing addr with
  | nil =>
    change ofGroundHeap _ = SpecsX86.Heap.empty
    simp only [ofGroundHeap, SpecsX86.Heap.empty, List.length_nil, Nat.not_lt_zero, ↓reduceDIte,
      Option.map_none]
  | cons b rest ih =>
    have hlen' : rest.length ≤ 2 ^ 64 := by simp at hlen; omega
    let hRest : AtomSep.GroundHeap :=
      { phys := fun a =>
          if hlt : (a - (addr + 1#64)).toNat < rest.length then
            some (.ro (rest[(a - (addr + 1#64)).toNat]'hlt))
          else none }
    refine ⟨SpecsX86.Heap.singletonRO addr b, ofGroundHeap hRest, ?_, ?_, rfl, ih (addr + 1#64) hlen'⟩
    · refine ⟨fun a => ?_, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
        fun _ _ _ _ h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h⟩
      by_cases ha : a = addr
      · subst ha
        right; left
        simp only [ofGroundHeap, hRest, Option.map_eq_none_iff]
        have hsub : ¬ (a - (a + 1#64)).toNat < rest.length := by
          have heq : a - (a + 1#64) = BitVec.ofNat 64 (2 ^ 64 - 1) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
          rw [heq]; simp at hlen ⊢; omega
        simp only [hsub, ↓reduceDIte]
      · left
        simp only [SpecsX86.Heap.singletonRO, beq_false_of_ne ha, Bool.false_eq_true, ↓reduceIte]
    · simp only [SpecsX86.Heap.union, SpecsX86.Heap.singletonRO, ofGroundHeap, hRest]
      congr 1
      funext a
      by_cases ha : a = addr
      · subst ha
        have hlt0 : (a - a).toNat < (b :: rest).length := by simp
        have hz : (a - a).toNat = 0 := by simp
        simp only [beq_self_eq_true, ↓reduceIte, hlt0, ↓reduceDIte, Option.map_some, ofGroundCell]
        simp only [hz, List.getElem_cons_zero]
      · have hbeq : (a == addr) = false := beq_false_of_ne ha
        have hnz : (a - addr).toNat ≠ 0 := fun hz => ha (bv64_eq_of_sub_toNat_zero hz)
        have hstep : (a - (addr + 1#64)).toNat = (a - addr).toNat - 1 := by
          have hsub : a - (addr + 1#64) = (a - addr) - 1#64 := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
          rw [hsub, BitVec.toNat_sub]
          have hpos : 0 < (a - addr).toNat := Nat.pos_of_ne_zero hnz
          have hlt2 := (a - addr).isLt
          have : (1#64 : BitVec 64).toNat = 1 := rfl
          omega
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        by_cases hlt : (a - (addr + 1#64)).toNat < rest.length
        · have hlt' : (a - addr).toNat < rest.length + 1 := by omega
          simp only [hlt, hlt', ↓reduceDIte, Option.map_some, ofGroundCell]
          have hget : (b :: rest)[(a - addr).toNat]'hlt' =
              rest[(a - (addr + 1#64)).toNat]'hlt := by
            have hidx : (a - addr).toNat = (a - (addr + 1#64)).toNat + 1 := by omega
            simp only [hidx, List.getElem_cons_succ]
          rw [hget]
        · have hlt' : ¬ (a - addr).toNat < rest.length + 1 := by omega
          simp only [hlt, hlt', ↓reduceDIte, Option.map_none]

/-- Peel `X86.ptsTo addr .full bs` from `GroundHoldsAt sf h (ptsTo addr .full bs ∗ P2)` into a
    ground sub-heap satisfying `(addr ↦ₛ bs)` and a disjoint remainder satisfying `P2`. -/
theorem groundHoldsAt_peel_ptsToBytes {sf : X86.State} {h : AtomSep.GroundHeap}
    {addr : BitVec 64} {bs : List (BitVec 8)} {P2 : X86.SepProp}
    (hlen : bs.length ≤ 2 ^ 64)
    (hp : X86.GroundHoldsAt sf h (X86.sepConj (X86.ptsTo addr .full bs) P2)) :
    ∃ h1 h2 : AtomSep.GroundHeap,
      h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧
      (addr ↦ₛ bs).holds (ofGroundHeap h1) ∧
      X86.GroundHoldsAt sf h2 P2 := by
  obtain ⟨h2, hd, hsub, hp2⟩ := X86.GroundHoldsAt.peel_ptsTo_full hlen hp
  exact ⟨_, h2, hd, hsub, pointsToBytes_holds_of_rw_map addr bs hlen, hp2⟩

/-- Peel `X86.retSlot rsp retAddr` from `GroundHoldsAt sf h (retSlot rsp retAddr ∗ P2)` into a
    ground sub-heap satisfying `(rsp ↦₆₄ retAddr)` and a disjoint remainder satisfying `P2`. -/
theorem groundHoldsAt_peel_retSlot {sf : X86.State} {h : AtomSep.GroundHeap}
    {rsp retAddr : BitVec 64} {P2 : X86.SepProp}
    (hp : X86.GroundHoldsAt sf h (X86.sepConj (X86.retSlot rsp retAddr) P2)) :
    ∃ h1 h2 : AtomSep.GroundHeap,
      h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧
      (rsp ↦₆₄ retAddr).holds (ofGroundHeap h1) ∧
      X86.GroundHoldsAt sf h2 P2 := by
  obtain ⟨h1, h2, hd, hsub, h1s, hp2⟩ :=
    groundHoldsAt_peel_ptsToBytes (by simp [AsmCore.leBytes64]) hp
  rw [← ptsToBytes_eq_pointsTo64] at h1s
  exact ⟨h1, h2, hd, hsub, h1s, hp2⟩

/-- Extract `(addr ↦ₛ bs)` directly from `GroundHoldsAt sf h (ptsTo addr .full bs)`. -/
theorem groundHoldsAt_to_pointsToBytes {sf : X86.State} {h : AtomSep.GroundHeap}
    {addr : BitVec 64} {bs : List (BitVec 8)} (hlen : bs.length ≤ 2 ^ 64)
    (hp : X86.GroundHoldsAt sf h (X86.ptsTo addr .full bs)) :
    ∃ h1 : AtomSep.GroundHeap, h1.Sub h ∧ (addr ↦ₛ bs).holds (ofGroundHeap h1) := by
  have hp' : X86.GroundHoldsAt sf h (X86.sepConj (X86.ptsTo addr .full bs) X86.emp) :=
    X86.GroundHoldsAt.entails (by rw [X86.sepConj_emp]; exact X86.Entails.rfl) hp
  obtain ⟨h1, _, _, hsub, h1s, _⟩ := groundHoldsAt_peel_ptsToBytes hlen hp'
  refine ⟨h1, ?_, h1s⟩
  exact AtomSep.GroundHeap.sub_trans
    ⟨fun a c hc => Or.inl (by simp [AtomSep.GroundHeap.union, hc]),
     fun γ m hm => by simp [AtomSep.GroundHeap.union, hm],
     fun γ k v hv => by simp [AtomSep.GroundHeap.union, hv]⟩
    hsub

/-- Peel `X86.ptsTo addr .discarded bs` from `GroundHoldsAt sf h (ptsTo addr .discarded bs ∗ P2)`
    into a ground sub-heap satisfying `(addr ↦ᵣ bs)` and a disjoint remainder satisfying `P2`. -/
theorem groundHoldsAt_peel_ptsToBytesRO {sf : X86.State} {h : AtomSep.GroundHeap}
    {addr : BitVec 64} {bs : List (BitVec 8)} {P2 : X86.SepProp}
    (hlen : bs.length ≤ 2 ^ 64)
    (hp : X86.GroundHoldsAt sf h (X86.sepConj (X86.ptsTo addr .discarded bs) P2)) :
    ∃ h1 h2 : AtomSep.GroundHeap,
      h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧
      (addr ↦ᵣ bs).holds (ofGroundHeap h1) ∧
      X86.GroundHoldsAt sf h2 P2 := by
  obtain ⟨h2, hd, hsub, hp2⟩ := X86.GroundHoldsAt.peel_ptsTo_discarded hlen hp
  exact ⟨_, h2, hd, hsub, pointsToBytesRO_holds_of_ro_map addr bs hlen, hp2⟩

/-- Peel `X86.ptsToUninit addr len` from `GroundHoldsAt sf h (ptsToUninit addr len ∗ P2)` into
    a ground sub-heap satisfying `SpecsX86.memRegion addr len` and a disjoint remainder. -/
theorem groundHoldsAt_peel_ptsToUninit {sf : X86.State} {h : AtomSep.GroundHeap}
    {addr : BitVec 64} {len : Nat} {P2 : X86.SepProp}
    (hlen : len ≤ 2 ^ 64)
    (hp : X86.GroundHoldsAt sf h (X86.sepConj (X86.ptsToUninit addr len) P2)) :
    ∃ h1 h2 : AtomSep.GroundHeap,
      h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧
      (SpecsX86.memRegion addr len).holds (ofGroundHeap h1) ∧
      X86.GroundHoldsAt sf h2 P2 := by
  obtain ⟨h2, hd, hsub, hp2⟩ := X86.GroundHoldsAt.peel_ptsToUninit hlen hp
  refine ⟨_, h2, hd, hsub, ?_, hp2⟩
  let mU : AsmCore.Mem Unit := AsmCore.Mem.ofFn sf.mem.read8 sf.mem.perm
  refine ⟨mU, ?_⟩
  change ofGroundHeap _ = SpecsX86.regionHeap addr len mU
  simp only [ofGroundHeap, SpecsX86.regionHeap, SpecsX86.InRegion, mU, AsmCore.Mem.ofFn, AsmCore.Mem.read8]
  congr 1
  funext a
  by_cases hlt : (a - addr).toNat < len
  · simp only [hlt, ↓reduceIte, Option.map_some, ofGroundCell]
  · simp only [hlt, ↓reduceIte, Option.map_none]

/-! ## 3. Frozen Code-Loading, `WellFormedEntry`, & `StepReachesTrace` → `ModelStepReaches` -/

/-- `SpecsX86.CodeBytesLoaded base code m` justifies freezing the indicator domain
    `fun a => decide ((a - base).toNat < code.length)` as read-execute, non-lazy-free bytes. -/
theorem codeBytesLoaded_frozenDom {base : BitVec 64} {code : List (BitVec 8)} {m : X86.Memory}
    (hcode : SpecsX86.CodeBytesLoaded base code m) :
    ∀ a, decide ((a - base).toNat < code.length) = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false := by
  intro a ha
  rw [decide_eq_true_eq] at ha
  have h1 := hcode (a - base).toNat ha
  have hadd : base + BitVec.ofNat 64 (a - base).toNat = a := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [hadd] at h1
  exact ⟨Or.inl h1.1, h1.2.1⟩

/-- Convert `memPool m` on the frozen code domain of `SpecsX86.CodeBytesLoaded base code m` into
    `X86.codeAt base code`. -/
theorem codeBytesLoaded_memPool_to_codeAt {base : BitVec 64} {code : List (BitVec 8)}
    {m : X86.Memory} (hlen : code.length ≤ 2 ^ 64)
    (hcode : SpecsX86.CodeBytesLoaded base code m) :
    X86.Entails
      (X86.memPool m (fun a => decide ((a - base).toNat < code.length)))
      (X86.bupd (X86.codeAt base code)) := by
  rw [X86.memPool_range_rx m base code hlen hcode]
  exact X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.bupd_intro _)

/-- Extract the signal and `rlimits = {}` invariants required by `ReachesEff.ground_adequacy_stepReachesTrace`
    from `SpecsX86.WellFormedEntry s0`. -/
theorem wellFormedEntry_hsig {s0 : X86.State} (hwf : SpecsX86.WellFormedEntry s0) :
    (s0.os.sigPending &&& ~~~s0.os.sigMask) = 0#64 ∧
    (s0.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧
    s0.os.rlimits = {} := by
  refine ⟨hwf.2.1.1, hwf.2.1.2, ?_⟩
  cases hrl : s0.os.rlimits with
  | mk rAs rData rFsize =>
    have hvalid := hwf.2.2
    rw [hrl] at hvalid
    rcases hvalid with ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    subst h1; subst h2; subst h3
    rfl

/-- Direct lift of `X86.StepReachesTrace prog` into
    `SpecsX86.ModelStepReaches .classicCt (SpecsX86.EnvModel.ofProgram prog) ()`. -/
theorem stepReachesTrace_to_modelStepReaches_ofProgram {prog : X86.Program}
    {done : X86.State → List X86.Effect → Prop} {s0 : X86.State} {tr : List X86.Effect}
    (h : X86.StepReachesTrace prog done s0 tr) :
    SpecsX86.ModelStepReaches .classicCt (SpecsX86.EnvModel.ofProgram prog) () done s0 tr := by
  induction h with
  | here hdone => exact .here hdone
  | step hrun hprog _ ih => exact .step hrun hprog ih

/-- Direct lift of `X86.StepReachesTrace Program.noSyscalls` into
    `SpecsX86.ModelStepReaches .classicCt SpecsX86.EnvModel.noSyscalls ()`. -/
theorem stepReachesTrace_to_modelStepReaches_noSyscalls
    {done : X86.State → List X86.Effect → Prop} {s0 : X86.State} {tr : List X86.Effect}
    (h : X86.StepReachesTrace X86.Program.noSyscalls done s0 tr) :
    SpecsX86.ModelStepReaches .classicCt SpecsX86.EnvModel.noSyscalls () done s0 tr :=
  stepReachesTrace_to_modelStepReaches_ofProgram h

/-! ## 4. Strict Constant-Time Subroutine Adequacy (`subroutine_ct_with`, `ComputesCT`) -/

/-- Register-level portion of `SpecsX86.CallingConventionPreserved s0 sf` (everything stored in
    `X86Regs`: `rsp = s0.rsp + 8`, callee-saved GPRs `rbx/rbp/r12..r15`, `rflags.df = false`,
    `MXCSR[15:6]` preserved, and `MXCSR[31:16] = 0`). The remaining `fsBase` and `gsBase`
    equalities are discharged automatically by framing `fsBaseOwn s0.fsBase ∗ gsBaseOwn s0.gsBase`. -/
@[expose] def RegsCallingConventionPreserved (s0 : X86.State) (rb' : X86Regs) : Prop :=
  rb'.readReg64 .rsp = s0.readReg64 .rsp + 8#64 ∧
  rb'.readReg64 .rbx = s0.readReg64 .rbx ∧
  rb'.readReg64 .rbp = s0.readReg64 .rbp ∧
  rb'.readReg64 .r12 = s0.readReg64 .r12 ∧
  rb'.readReg64 .r13 = s0.readReg64 .r13 ∧
  rb'.readReg64 .r14 = s0.readReg64 .r14 ∧
  rb'.readReg64 .r15 = s0.readReg64 .r15 ∧
  rb'.rflags.df = false ∧
  (rb'.mxcsr &&& SpecsX86.mxcsrCtrlMask) = (s0.mxcsr &&& SpecsX86.mxcsrCtrlMask) ∧
  (rb'.mxcsr &&& SpecsX86.mxcsrReservedMask) = 0#32

/-- Proof-side contract supplying an `X86.ReachesEff` proof for a strict constant-time x86-64
    subroutine under `SpecsX86.LeakageModel.classicCt` and `EnvModel.ofProgram prog`.
    The bridge automatically frames both the caller return-address slot `retSlot cenv.rsp cenv.retAddr`
    and TLS bases `fsBaseOwn s0.fsBase ∗ gsBaseOwn s0.gsBase`, with **zero** external `hTrace`
    hypotheses. -/
@[expose] def CtReachesBridgeClassicCt {Layout Pub : Type} {Sec : Pub → Type}
    (prog : X86.Program)
    (codeLoaded : X86.Memory → Prop) (entry_rip : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : SpecsX86.Spec (Layout × Sigma Sec))
    (ctx : X86.SepProp) (entryInv : X86.State → Prop) : Prop :=
  ∀ (cenv : SpecsX86.CallEnv) (loc : Layout) (p : Pub),
    validLayout cenv.rsp loc p →
    ∃ (trace : List X86.Effect),
      ∀ (s : Sec p) (s0 : X86.State) (h_pre : SpecsX86.Heap),
        SpecsX86.CtEntryOk .classicCt codeLoaded entry_rip entryInv cenv s0 →
        (spec.pre (loc, ⟨p, s⟩) s0).holds h_pre →
        ∃ (P_pre : X86.SepProp)
          (P_reg : BitVec 64 → X86Regs → Prop)
          (R_post : BitVec 64 → X86Regs → X86.SepProp),
          (∀ pc' rb', X86.SepNoStop (R_post pc' rb')) ∧
          X86.GroundHoldsExact (toGroundHeap h_pre) P_pre ∧
          X86.ReachesEff prog (fun _ _ => False) entry_rip
            (X86.sepConj ctx
              (X86.sepConj (X86.regsOwn (X86Regs.ofState s0))
                (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr)
                  (X86.sepConj P_pre
                    (X86.sepConj X86.ctUnboundedCtx (X86.ctTraceOwn []))))))
            (fun pc' =>
              X86.sepExists fun rb' =>
                X86.sepConj (X86.pure (P_reg pc' rb'))
                  (X86.sepConj (X86.regsOwn rb')
                    (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr)
                      (X86.sepConj (R_post pc' rb') (X86.ctTraceOwn trace))))) ∧
          (∀ (sf : X86.State) (h_post : AtomSep.GroundHeap),
            sf.status = .Running →
            P_reg sf.rip (X86Regs.ofState sf) →
            sf.fsBase = s0.fsBase →
            sf.gsBase = s0.gsBase →
            X86.GroundHoldsAt sf h_post (R_post sf.rip (X86Regs.ofState sf)) →
            sf.rip = cenv.retAddr ∧
            RegsCallingConventionPreserved s0 (X86Regs.ofState sf) ∧
            ∃ h_spec : AtomSep.GroundHeap,
              h_spec.Sub h_post ∧ (spec.post (loc, ⟨p, s⟩) s0 sf).holds (ofGroundHeap h_spec))

/-- Strict constant-time adequacy bridge from `X86.ReachesEff` directly into
    `SpecsX86.subroutine_ct_with .classicCt (EnvModel.ofProgram prog) .sysv`, framing the
    exclusive caller return-address slot `(cenv.rsp ↦₆₄ cenv.retAddr)` and TLS bases
    `fsBase` / `gsBase` automatically, with zero external `hTrace` hypotheses. -/
theorem subroutine_ct_with_of_reachesEff_classicCt
    {Layout Pub : Type} {Sec : Pub → Type}
    (prog : X86.Program)
    (codeLoaded : X86.Memory → Prop) (entry_rip : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : SpecsX86.Spec (Layout × Sigma Sec))
    {frozenDom : BitVec 64 → Bool} {ctx : X86.SepProp}
    {entryInv : X86.State → Prop}
    (hinv_wf : ∀ s0, entryInv s0 → SpecsX86.WellFormedEntry s0)
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hctx : ∀ m, codeLoaded m → X86.Entails (X86.memPool m frozenDom) (X86.bupd ctx))
    (hbridge : CtReachesBridgeClassicCt prog codeLoaded entry_rip validLayout spec ctx entryInv) :
    SpecsX86.subroutine_ct_with .classicCt (SpecsX86.EnvModel.ofProgram prog) .sysv
      codeLoaded entry_rip validLayout spec entryInv := by
  intro _ _ cenv _ loc p hvl
  obtain ⟨trace, hsec⟩ := hbridge cenv loc p hvl
  refine ⟨trace, ⟨cenv.fsBase, cenv.gsBase, false, cenv.mxcsrCtrl⟩, .Running, ?_⟩
  intro s R s0 hentry _ hsat
  rcases hsat with ⟨h_all, h_holds, h_matches⟩
  rcases h_holds with ⟨h_ret, h_rest, hd_ret_rest, rfl, h_ret_holds, h_pre_R⟩
  rcases h_pre_R with ⟨h_pre, h_R, hd_pre_R, rfl, h_pre_holds, h_R_holds⟩
  obtain ⟨hsysv, hcenv, _, hinv, hcode⟩ := hentry
  have hwf := hinv_wf s0 hinv
  have hva : ∀ a : BitVec 64, (s0.mem.perm a).mapped = true → a.toNat < X86_USER_VA_LIMIT.toNat :=
    hwf.1
  have hsig := wellFormedEntry_hsig hwf
  obtain ⟨P_pre, P_reg, R_post, hns_Rpost, hPpre_ex, hreach_core, hpost_ex⟩ :=
    hsec s s0 h_pre ⟨hsysv, hcenv, trivial, hinv, hcode⟩ h_pre_holds
  let g_ret := toGroundHeap h_ret
  let g_pre := toGroundHeap h_pre
  let g_R := toGroundHeap h_R
  have hd_ret_preR : g_ret.Disjoint (g_pre.union g_R) := by
    rw [← toGroundHeap_union]; exact toGroundHeap_disjoint hd_ret_rest
  have hd_pre_R' : g_pre.Disjoint g_R := toGroundHeap_disjoint hd_pre_R
  have hd_ret_pre : g_ret.Disjoint g_pre :=
    AtomSep.GroundHeap.disjoint_symm
      (groundHeap_disjoint_union_right_fst (AtomSep.GroundHeap.disjoint_symm hd_ret_preR))
  have hd_ret_R : g_ret.Disjoint g_R :=
    AtomSep.GroundHeap.disjoint_symm
      (groundHeap_disjoint_union_right_snd hd_pre_R' (AtomSep.GroundHeap.disjoint_symm hd_ret_preR))
  have hd_pre_frame : (g_ret.union g_pre).Disjoint g_R := by
    refine ⟨fun a => ?_, fun γ => ?_, fun γ k => ?_, fun γ m k v h => ?_⟩
    · simp only [AtomSep.GroundHeap.union]
      cases hr : g_ret.phys a with
      | none => exact hd_pre_R'.1 a
      | some _ =>
        rcases hd_ret_R.1 a with h | h | ⟨b, hrb, hRb⟩
        · rw [h] at hr; cases hr
        · exact Or.inr (Or.inl h)
        · rw [hrb] at hr; cases hr; exact Or.inr (Or.inr ⟨b, rfl, hRb⟩)
    · simp only [AtomSep.GroundHeap.union]
      cases hr : g_ret.auth γ with
      | none => exact hd_pre_R'.2.1 γ
      | some _ =>
        rcases hd_ret_R.2.1 γ with h | h
        · rw [h] at hr; cases hr
        · exact Or.inr h
    · simp only [AtomSep.GroundHeap.union]
      cases hr : g_ret.frag γ k with
      | none => exact hd_pre_R'.2.2.1 γ k
      | some _ =>
        rcases hd_ret_R.2.2.1 γ k with h | h
        · rw [h] at hr; cases hr
        · exact Or.inr h
    · rcases h with ⟨hua, hRf⟩ | ⟨hRa, huf⟩
      · simp only [AtomSep.GroundHeap.union] at hua
        cases hr : g_ret.auth γ with
        | some _ => rw [hr] at hua; cases hua; exact hd_ret_R.2.2.2 γ m k v (Or.inl ⟨hr, hRf⟩)
        | none => rw [hr] at hua; exact hd_pre_R'.2.2.2 γ m k v (Or.inl ⟨hua, hRf⟩)
      · simp only [AtomSep.GroundHeap.union] at huf
        cases hr : g_ret.frag γ k with
        | some _ => rw [hr] at huf; cases huf; exact hd_ret_R.2.2.2 γ m k v (Or.inr ⟨hRa, hr⟩)
        | none => rw [hr] at huf; exact hd_pre_R'.2.2.2 γ m k v (Or.inr ⟨hRa, huf⟩)
  have hm_all : ((g_ret.union g_pre).union g_R).Matches s0.mem := by
    rw [groundHeap_union_assoc]
    have hm0 := toGroundHeap_matches h_matches
    rw [toGroundHeap_union, toGroundHeap_union] at hm0
    exact hm0
  have hret_ex : X86.GroundHoldsExact g_ret (X86.retSlot cenv.rsp cenv.retAddr) :=
    groundHoldsExact_retSlot h_ret_holds
  have hret_pre_ex :
      X86.GroundHoldsExact (g_ret.union g_pre)
        (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr) P_pre) :=
    X86.GroundHoldsExact.sep hd_ret_pre hret_ex hPpre_ex
  have hm_ret_pre : (g_ret.union g_pre).Matches s0.mem :=
    AtomSep.GroundHeap.matches_union_left hd_pre_frame hm_all
  have hfs_gs :
      X86.GroundHoldsAt s0 AtomSep.GroundHeap.empty
        (X86.sepConj (X86.fsBaseOwn s0.fsBase) (X86.gsBaseOwn s0.gsBase)) :=
    X86.GroundHoldsAt.fsBase_gsBase_full_holdsAt hva hsig
  have hpre_at :
      X86.GroundHoldsAt s0 (g_ret.union g_pre)
        (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr)
          (X86.sepConj P_pre (X86.sepConj (X86.fsBaseOwn s0.fsBase) (X86.gsBaseOwn s0.gsBase)))) := by
    have hdisj_emp : (g_ret.union g_pre).Disjoint AtomSep.GroundHeap.empty :=
      ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr rfl, fun _ _ => Or.inr rfl,
       fun _ _ _ _ h => by rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h⟩
    have hunion_emp : (g_ret.union g_pre).union AtomSep.GroundHeap.empty = g_ret.union g_pre := by
      cases hgp : g_ret.union g_pre with
      | mk p1 a1 f1 =>
        refine AtomSep.GroundHeap.ext ?_ ?_ ?_
        · funext a; simp only [AtomSep.GroundHeap.union, AtomSep.GroundHeap.empty]; cases p1 a <;> rfl
        · funext γ; simp only [AtomSep.GroundHeap.union, AtomSep.GroundHeap.empty]; cases a1 γ <;> rfl
        · funext γ k; simp only [AtomSep.GroundHeap.union, AtomSep.GroundHeap.empty]; cases f1 γ k <;> rfl
    have hcomb := X86.GroundHoldsExact.sep_holdsAt hdisj_emp hm_ret_pre hret_pre_ex hfs_gs
    rw [hunion_emp] at hcomb
    exact X86.GroundHoldsAt.entails (by rw [X86.sepConj_assoc]; exact X86.Entails.rfl) hcomb
  let F_tls : X86.SepProp := X86.sepConj (X86.fsBaseOwn s0.fsBase) (X86.gsBaseOwn s0.gsBase)
  have hreach_framed :
      X86.ReachesEff prog (fun _ _ => False) entry_rip
        (X86.sepConj ctx
          (X86.sepConj (X86.regsOwn (X86Regs.ofState s0))
            (X86.sepConj
              (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr) (X86.sepConj P_pre F_tls))
              (X86.sepConj X86.ctUnboundedCtx (X86.ctTraceOwn [])))))
        (fun pc' =>
          X86.sepExists fun rb' =>
            X86.sepConj (X86.pure (P_reg pc' rb'))
              (X86.sepConj (X86.regsOwn rb')
                (X86.sepConj
                  (X86.sepConj (X86.fsBaseOwn s0.fsBase)
                    (X86.sepConj (X86.gsBaseOwn s0.gsBase)
                      (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr) (R_post pc' rb'))))
                  (X86.ctTraceOwn trace)))) := by
    have hf := X86.ReachesEff.frame (F := F_tls) hreach_core
    refine X86.ReachesEff.conseq ?_ hf ?_
    · have hswap :
          X86.sepConj
            (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr) (X86.sepConj P_pre F_tls))
            (X86.sepConj X86.ctUnboundedCtx (X86.ctTraceOwn [])) =
          X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr)
            (X86.sepConj P_pre
              (X86.sepConj (X86.sepConj X86.ctUnboundedCtx (X86.ctTraceOwn [])) F_tls)) := by
        rw [X86.sepConj_assoc, X86.sepConj_assoc, X86.sepConj_comm F_tls]
      rw [hswap]
      simp only [X86.sepConj_assoc]
      exact X86.Entails.rfl
    · intro pc'
      rw [X86.sepConj_comm _ F_tls, X86.sepExists_sepConj_right]
      refine X86.sepExists_elim fun rb' => X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
      have hpost_eq :
          X86.sepConj F_tls
            (X86.sepConj (X86.pure (P_reg pc' rb'))
              (X86.sepConj (X86.regsOwn rb')
                (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr)
                  (X86.sepConj (R_post pc' rb') (X86.ctTraceOwn trace))))) =
          X86.sepConj (X86.pure (P_reg pc' rb'))
            (X86.sepConj (X86.regsOwn rb')
              (X86.sepConj
                (X86.sepConj (X86.fsBaseOwn s0.fsBase)
                  (X86.sepConj (X86.gsBaseOwn s0.gsBase)
                    (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr) (R_post pc' rb'))))
                (X86.ctTraceOwn trace))) := by
        rw [X86.sepConj_left_comm F_tls (X86.pure (P_reg pc' rb')),
            X86.sepConj_left_comm F_tls (X86.regsOwn rb')]
        dsimp only [F_tls]
        simp only [X86.sepConj_assoc]
      rw [hpost_eq]
      exact X86.Entails.rfl
  haveI : ∀ pc' rb', X86.SepNoStop
      (X86.sepConj (X86.fsBaseOwn s0.fsBase)
        (X86.sepConj (X86.gsBaseOwn s0.gsBase)
          (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr) (R_post pc' rb')))) :=
    fun pc' rb' => by
      haveI := hns_Rpost pc' rb'
      infer_instance
  have hsteps := X86.ReachesEff.ground_adequacy_stepReachesTrace
    (prog := prog) (s0 := s0) (entryPc := entry_rip)
    (h_pre := g_ret.union g_pre) (h_frame := g_R)
    (frozenDom := frozenDom) (ctx := ctx)
    (P_pre := X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr) (X86.sepConj P_pre F_tls))
    (P_reg := P_reg)
    (R_post := fun pc' rb' =>
      X86.sepConj (X86.fsBaseOwn s0.fsBase)
        (X86.sepConj (X86.gsBaseOwn s0.gsBase)
          (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr) (R_post pc' rb'))))
    (ctPost := fun _ _ => trace)
    hsysv.2.1 hsysv.1 hva hsig hd_pre_frame hm_all
    (hfrozen s0.mem hcode) (hctx s0.mem hcode) hpre_at hreach_framed
  refine stepReachesTrace_to_modelStepReaches_ofProgram ?_
  have hmono : ∀ {done1 done2 : X86.State → List X86.Effect → Prop} {s : X86.State} {tr : List X86.Effect},
      (∀ sf eff, done1 sf eff → done2 sf eff) →
      X86.StepReachesTrace prog done1 s tr →
      X86.StepReachesTrace prog done2 s tr := by
    intro d1 d2 st tr himp hr
    induction hr with
    | here hd => exact .here (himp _ _ hd)
    | step hrun hprog _ ih => exact .step hrun hprog ih
  refine hmono ?_ hsteps
  intro sf eff ⟨h_post, hsf_run, hPreg_sf, hd_post_R, hm_post_R, hRpost_at, hct_eff⟩
  obtain ⟨hfs_eq, hrest1⟩ := X86.GroundHoldsAt.peel_fsBase hRpost_at
  obtain ⟨hgs_eq, hrest2⟩ := X86.GroundHoldsAt.peel_gsBase hrest1
  obtain ⟨h_ret', h_after_ret, hd_ret'_after, hsub_ret_after, hret'_holds, hRpost_only⟩ :=
    groundHoldsAt_peel_retSlot hrest2
  obtain ⟨hrip_sf, hcc_regs, h_spec, hsub_spec, hspec_holds⟩ :=
    hpost_ex sf h_after_ret hsf_run hPreg_sf hfs_eq hgs_eq hRpost_only
  have hrsp_eq : s0.readReg64 .rsp = cenv.rsp := congrArg SpecsX86.CallEnv.rsp hcenv
  have hfs0_eq : s0.fsBase = cenv.fsBase := congrArg SpecsX86.CallEnv.fsBase hcenv
  have hgs0_eq : s0.gsBase = cenv.gsBase := congrArg SpecsX86.CallEnv.gsBase hcenv
  have hmx0_eq : (s0.mxcsr &&& SpecsX86.mxcsrCtrlMask) = cenv.mxcsrCtrl :=
    congrArg SpecsX86.CallEnv.mxcsrCtrl hcenv
  have hret_ok : SpecsX86.Returned cenv.retAddr s0 sf :=
    ⟨hrip_sf, hcc_regs.1, hsf_run⟩
  have hdf_sf : sf.rflags.df = false := hcc_regs.2.2.2.2.2.2.2.1
  have hmx_sf : (sf.mxcsr &&& SpecsX86.mxcsrCtrlMask) = (s0.mxcsr &&& SpecsX86.mxcsrCtrlMask) :=
    hcc_regs.2.2.2.2.2.2.2.2.1
  have hmx_res_sf : (sf.mxcsr &&& SpecsX86.mxcsrReservedMask) = 0#32 :=
    hcc_regs.2.2.2.2.2.2.2.2.2
  have hcc_ok : SpecsX86.CallingConventionPreservedWith .sysv s0 sf :=
    ⟨⟨hcc_regs.1,
      ⟨hcc_regs.2.1, hcc_regs.2.2.1, hcc_regs.2.2.2.1, hcc_regs.2.2.2.2.1,
       hcc_regs.2.2.2.2.2.1, hcc_regs.2.2.2.2.2.2.1⟩,
      hfs_eq, hgs_eq, hdf_sf, hmx_sf, hmx_res_sf⟩, trivial⟩
  have hd_ret'_spec : h_ret'.Disjoint h_spec :=
    AtomSep.GroundHeap.disjoint_symm
      (AtomSep.GroundHeap.sub_disjoint_left hsub_spec (AtomSep.GroundHeap.disjoint_symm hd_ret'_after))
  have hsub_ret_spec : (h_ret'.union h_spec).Sub h_post :=
    AtomSep.GroundHeap.sub_trans
      (AtomSep.GroundHeap.sub_union (AtomSep.GroundHeap.sub_refl h_ret') hsub_spec hd_ret'_after)
      hsub_ret_after
  have hd_rs_R : (h_ret'.union h_spec).Disjoint g_R :=
    AtomSep.GroundHeap.sub_disjoint_left hsub_ret_spec hd_post_R
  have hm_rs_R : ((h_ret'.union h_spec).union g_R).Matches sf.mem :=
    AtomSep.GroundHeap.sub_union_matches_left hsub_ret_spec hd_post_R hm_post_R
  have hd_spec_R : h_spec.Disjoint g_R :=
    groundHeap_disjoint_union_right_snd hd_ret'_spec hd_rs_R
  have hd_ret'_specR : h_ret'.Disjoint (h_spec.union g_R) :=
    groundHeap_disjoint_union_left hd_ret'_spec hd_rs_R
  have hsat_post :
      sf.mem ⊨ (s0.readReg64 .rsp ↦₆₄ cenv.retAddr) ∗ spec.post (loc, ⟨p, s⟩) s0 sf ∗ R := by
    refine ⟨ofGroundHeap (h_ret'.union (h_spec.union g_R)), ?_, ?_⟩
    · rw [ofGroundHeap_union, ofGroundHeap_union]
      refine ⟨ofGroundHeap h_ret', (ofGroundHeap h_spec).union (ofGroundHeap g_R),
        by rw [← ofGroundHeap_union]; exact ofGroundHeap_disjoint hd_ret'_specR, rfl, ?_, ?_⟩
      · rwa [hrsp_eq]
      · refine ⟨ofGroundHeap h_spec, ofGroundHeap g_R, ofGroundHeap_disjoint hd_spec_R, rfl,
          hspec_holds, ?_⟩
        dsimp only [g_R]; rwa [ofGroundHeap_toGroundHeap]
    · rw [← groundHeap_union_assoc]
      exact ofGroundHeap_matches hm_rs_R
  refine ⟨Or.inl ⟨hret_ok, hcc_ok, hsat_post⟩, hsf_run, ?_, hct_eff⟩
  intro _
  refine ⟨trivial, ?_⟩
  simp only [SpecsX86.ExitEnv.ofState, hfs_eq, hgs_eq, hfs0_eq, hgs0_eq, hdf_sf, hmx_sf, hmx0_eq]

/-- Direct `SpecsX86.ComputesCT .classicCt (EnvModel.ofProgram prog)` bridge from `X86.ReachesEff`. -/
theorem computesCt_of_reachesEff_classicCt
    {Layout Pub : Type} {Sec Out : Pub → Type}
    (prog : X86.Program)
    (codeLoaded : X86.Memory → Prop) (entry_rip : BitVec 64)
    (f : (p : Pub) → Sec p → Out p) (enc : SpecsX86.FnEncoding Layout Pub Sec Out)
    {frozenDom : BitVec 64 → Bool} {ctx : X86.SepProp}
    {entryInv : X86.State → Prop}
    (htotal : enc.TotalOnSecrets .classicCt (SpecsX86.EnvModel.ofProgram prog) codeLoaded entry_rip entryInv)
    (hinv_wf : ∀ s0, entryInv s0 → SpecsX86.WellFormedEntry s0)
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hctx : ∀ m, codeLoaded m → X86.Entails (X86.memPool m frozenDom) (X86.bupd ctx))
    (hbridge : CtReachesBridgeClassicCt prog codeLoaded entry_rip enc.validLayout (enc.toSpec f) ctx entryInv) :
    SpecsX86.ComputesCT .classicCt (SpecsX86.EnvModel.ofProgram prog) codeLoaded entry_rip f enc .sysv entryInv :=
  ⟨htotal, subroutine_ct_with_of_reachesEff_classicCt prog codeLoaded entry_rip
    enc.validLayout (enc.toSpec f) hinv_wf hfrozen hctx hbridge⟩

/-- Specialized `SpecsX86.ComputesCT .classicCt SpecsX86.EnvModel.noSyscalls` bridge from `X86.ReachesEff`. -/
theorem computesCt_noSyscalls_of_reachesEff_classicCt
    {Layout Pub : Type} {Sec Out : Pub → Type}
    (codeLoaded : X86.Memory → Prop) (entry_rip : BitVec 64)
    (f : (p : Pub) → Sec p → Out p) (enc : SpecsX86.FnEncoding Layout Pub Sec Out)
    {frozenDom : BitVec 64 → Bool} {ctx : X86.SepProp}
    {entryInv : X86.State → Prop}
    (htotal : enc.TotalOnSecrets .classicCt SpecsX86.EnvModel.noSyscalls codeLoaded entry_rip entryInv)
    (hinv_wf : ∀ s0, entryInv s0 → SpecsX86.WellFormedEntry s0)
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hctx : ∀ m, codeLoaded m → X86.Entails (X86.memPool m frozenDom) (X86.bupd ctx))
    (hbridge : CtReachesBridgeClassicCt X86.Program.noSyscalls codeLoaded entry_rip enc.validLayout
      (enc.toSpec f) ctx entryInv) :
    SpecsX86.ComputesCT .classicCt SpecsX86.EnvModel.noSyscalls codeLoaded entry_rip f enc .sysv entryInv :=
  computesCt_of_reachesEff_classicCt X86.Program.noSyscalls codeLoaded entry_rip f enc
    htotal hinv_wf hfrozen hctx hbridge

/-! ## 5. Metadata-Preserving `patchRwBytesOnly` & `TotalOnSecrets` Automation -/

/-- Overwrite only the byte values (never `perm`, `isAnon`, or `isLazyFree`) on already-`Perm.rw`
    non-lazy-free addresses in `[addr, addr + bs.length)`. -/
@[expose] def patchRwBytesOnly (m : X86.Memory) (addr : BitVec 64) (bs : List (BitVec 8)) :
    X86.Memory :=
  ⟨fun a =>
    if h : (a - addr).toNat < bs.length then
      match m.cells a with
      | some (some (pm, v), _) =>
        if pm == Perm.rw && v.lazyFree == false then
          some (some (pm, v), bs[(a - addr).toNat]'h)
        else m.cells a
      | c => c
    else m.cells a⟩

/-- Fold `patchRwBytesOnly` across a list of `(addr, bs)` patches. -/
@[expose] def patchRwBytesOnlyList (m : X86.Memory)
    (patches : List (BitVec 64 × List (BitVec 8))) : X86.Memory :=
  patches.foldl (fun acc p => patchRwBytesOnly acc p.1 p.2) m

theorem patchRwBytesOnly_perm (m : X86.Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (a : BitVec 64) : (patchRwBytesOnly m addr bs).perm a = m.perm a := by
  simp only [patchRwBytesOnly, AsmCore.Mem.perm]
  by_cases h : (a - addr).toNat < bs.length
  · simp only [h, ↓reduceDIte]
    cases hc : m.cells a with
    | none => rfl
    | some p =>
      cases p with
      | mk om b =>
        cases om with
        | none => rfl
        | some pv =>
          cases pv with
          | mk pm v =>
            by_cases hcond : (pm == Perm.rw && v.lazyFree == false) = true
            · simp only [hcond, ↓reduceIte]
            · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  · simp only [h, ↓reduceDIte]

theorem patchRwBytesOnly_isAnon (m : X86.Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (a : BitVec 64) : (patchRwBytesOnly m addr bs).isAnon a = m.isAnon a := by
  simp only [patchRwBytesOnly, AsmCore.Mem.isAnon]
  by_cases h : (a - addr).toNat < bs.length
  · simp only [h, ↓reduceDIte]
    cases hc : m.cells a with
    | none => rfl
    | some p =>
      cases p with
      | mk om b =>
        cases om with
        | none => rfl
        | some pv =>
          cases pv with
          | mk pm v =>
            by_cases hcond : (pm == Perm.rw && v.lazyFree == false) = true
            · simp only [hcond, ↓reduceIte]
            · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  · simp only [h, ↓reduceDIte]

theorem patchRwBytesOnly_isLazyFree (m : X86.Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (a : BitVec 64) : (patchRwBytesOnly m addr bs).isLazyFree a = m.isLazyFree a := by
  simp only [patchRwBytesOnly, AsmCore.Mem.isLazyFree]
  by_cases h : (a - addr).toNat < bs.length
  · simp only [h, ↓reduceDIte]
    cases hc : m.cells a with
    | none => rfl
    | some p =>
      cases p with
      | mk om b =>
        cases om with
        | none => rfl
        | some pv =>
          cases pv with
          | mk pm v =>
            by_cases hcond : (pm == Perm.rw && v.lazyFree == false) = true
            · simp only [hcond, ↓reduceIte]
            · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  · simp only [h, ↓reduceDIte]

theorem patchRwBytesOnly_metaReadable (m : X86.Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (a : BitVec 64) : (patchRwBytesOnly m addr bs).metaReadable a = m.metaReadable a := by
  rw [metaReadable_eq_not_isLazyFree, metaReadable_eq_not_isLazyFree, patchRwBytesOnly_isLazyFree]

theorem patchRwBytesOnly_other {m : X86.Memory} {addr a : BitVec 64} {bs : List (BitVec 8)}
    (hout : ¬ (a - addr).toNat < bs.length) :
    (patchRwBytesOnly m addr bs).cells a = m.cells a := by
  simp only [patchRwBytesOnly, hout, ↓reduceDIte]

theorem patchRwBytesOnly_nonRw {m : X86.Memory} {addr a : BitVec 64} {bs : List (BitVec 8)}
    (hnrw : m.perm a ≠ some Perm.rw) :
    (patchRwBytesOnly m addr bs).cells a = m.cells a := by
  simp only [patchRwBytesOnly]
  by_cases h : (a - addr).toNat < bs.length
  · simp only [h, ↓reduceDIte]
    cases hc : m.cells a with
    | none => rfl
    | some p =>
      cases p with
      | mk om b =>
        cases om with
        | none => rfl
        | some pv =>
          cases pv with
          | mk pm v =>
            have hne : (pm == Perm.rw) = false := by
              cases heq : (pm == Perm.rw) with
              | false => rfl
              | true =>
                have hpm : pm = Perm.rw := beq_iff_eq.mp heq
                exfalso; apply hnrw; simp [AsmCore.Mem.perm, hc, hpm]
            simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · simp only [h, ↓reduceDIte]

theorem patchRwBytesOnly_read8_self {m : X86.Memory} {addr a : BitVec 64} {bs : List (BitVec 8)}
    (hlt : (a - addr).toNat < bs.length)
    (hp : m.perm a = some Perm.rw) (hlf : m.isLazyFree a = false) :
    (patchRwBytesOnly m addr bs).read8 a = bs[(a - addr).toNat]'hlt := by
  simp only [patchRwBytesOnly, AsmCore.Mem.read8, hlt, ↓reduceDIte]
  cases hc : m.cells a with
  | none => simp [AsmCore.Mem.perm, hc] at hp
  | some p =>
    cases p with
    | mk om b =>
      cases om with
      | none => simp [AsmCore.Mem.perm, hc] at hp
      | some pv =>
        cases pv with
        | mk pm v =>
          simp only [AsmCore.Mem.perm, hc, Option.some.injEq] at hp
          subst hp
          simp only [AsmCore.Mem.isLazyFree, hc] at hlf
          simp [hlf]

theorem patchRwBytesOnly_codeBytesLoaded {base : BitVec 64} {code : List (BitVec 8)}
    {m : X86.Memory} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hcode : SpecsX86.CodeBytesLoaded base code m) :
    SpecsX86.CodeBytesLoaded base code (patchRwBytesOnly m addr bs) := by
  intro i hi
  obtain ⟨hp, hlf, hr⟩ := hcode i hi
  have hcell : (patchRwBytesOnly m addr bs).cells (base + BitVec.ofNat 64 i) =
      m.cells (base + BitVec.ofNat 64 i) :=
    patchRwBytesOnly_nonRw (by rw [hp]; decide)
  exact ⟨by rw [patchRwBytesOnly_perm, hp], by rw [patchRwBytesOnly_isLazyFree, hlf],
    by simp only [AsmCore.Mem.read8, hcell]; exact hr⟩

theorem patchRwBytesOnlyList_perm (m : X86.Memory) (patches : List (BitVec 64 × List (BitVec 8)))
    (a : BitVec 64) : (patchRwBytesOnlyList m patches).perm a = m.perm a := by
  induction patches generalizing m with
  | nil => rfl
  | cons p ps ih =>
    have hfold : patchRwBytesOnlyList m (p :: ps) =
        patchRwBytesOnlyList (patchRwBytesOnly m p.1 p.2) ps := rfl
    rw [hfold, ih, patchRwBytesOnly_perm]

theorem patchRwBytesOnlyList_isAnon (m : X86.Memory) (patches : List (BitVec 64 × List (BitVec 8)))
    (a : BitVec 64) : (patchRwBytesOnlyList m patches).isAnon a = m.isAnon a := by
  induction patches generalizing m with
  | nil => rfl
  | cons p ps ih =>
    have hfold : patchRwBytesOnlyList m (p :: ps) =
        patchRwBytesOnlyList (patchRwBytesOnly m p.1 p.2) ps := rfl
    rw [hfold, ih, patchRwBytesOnly_isAnon]

theorem patchRwBytesOnlyList_isLazyFree (m : X86.Memory)
    (patches : List (BitVec 64 × List (BitVec 8))) (a : BitVec 64) :
    (patchRwBytesOnlyList m patches).isLazyFree a = m.isLazyFree a := by
  induction patches generalizing m with
  | nil => rfl
  | cons p ps ih =>
    have hfold : patchRwBytesOnlyList m (p :: ps) =
        patchRwBytesOnlyList (patchRwBytesOnly m p.1 p.2) ps := rfl
    rw [hfold, ih, patchRwBytesOnly_isLazyFree]

theorem patchRwBytesOnlyList_userVaMapped {m : X86.Memory}
    {patches : List (BitVec 64 × List (BitVec 8))}
    (hva : SpecsX86.UserVaMapped m) :
    SpecsX86.UserVaMapped (patchRwBytesOnlyList m patches) := by
  intro a ha
  rw [patchRwBytesOnlyList_perm] at ha
  exact hva a ha

theorem patchRwBytesOnlyList_codeBytesLoaded {base : BitVec 64} {code : List (BitVec 8)}
    {m : X86.Memory} {patches : List (BitVec 64 × List (BitVec 8))}
    (hcode : SpecsX86.CodeBytesLoaded base code m) :
    SpecsX86.CodeBytesLoaded base code (patchRwBytesOnlyList m patches) := by
  induction patches generalizing m with
  | nil => exact hcode
  | cons p ps ih =>
    simp only [patchRwBytesOnlyList, List.foldl_cons]
    exact ih (patchRwBytesOnly_codeBytesLoaded hcode)

theorem patchRwBytesOnly_matches_of_disjoint {m : X86.Memory} {h : SpecsX86.Heap}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (hm : h.Matches m)
    (hdisj : ∀ a, (a - addr).toNat < bs.length → h.phys a = none) :
    h.Matches (patchRwBytesOnly m addr bs) := by
  refine ⟨fun a c hc => ?_, hm.2⟩
  have hout : ¬ (a - addr).toNat < bs.length := fun hlt => by
    have := hdisj a hlt; rw [this] at hc; cases hc
  have hcell := patchRwBytesOnly_other (m := m) (bs := bs) hout
  have h0 := hm.1 a c hc
  cases c with
  | rw b =>
    rcases h0 with ⟨hr, hp, hmr⟩
    exact ⟨by simp only [AsmCore.Mem.read8, hcell]; exact hr,
           by rw [patchRwBytesOnly_perm]; exact hp,
           by rw [patchRwBytesOnly_metaReadable]; exact hmr⟩
  | ro b =>
    rcases h0 with ⟨hr, hp, hmr⟩
    exact ⟨by simp only [AsmCore.Mem.read8, hcell]; exact hr,
           by rw [patchRwBytesOnly_perm]; exact hp,
           by rw [patchRwBytesOnly_metaReadable]; exact hmr⟩
  | protNone =>
    rcases h0 with ⟨hp, hmr⟩
    exact ⟨by rw [patchRwBytesOnly_perm]; exact hp,
           by rw [patchRwBytesOnly_metaReadable]; exact hmr⟩
  | lazy =>
    rw [patchRwBytesOnly_perm]; exact h0

theorem patchRwBytesOnly_read64_self {m : X86.Memory} {addr v : BitVec 64}
    (hrw : ∀ i, i < 8 →
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false) :
    (patchRwBytesOnly m addr (AsmCore.leBytes64 v)).read64 addr = v := by
  have hbyte : ∀ i (hi : i < 8),
      (patchRwBytesOnly m addr (AsmCore.leBytes64 v)).read8 (addr + BitVec.ofNat 64 i) =
        (AsmCore.leBytes64 v)[i]'(by simpa [AsmCore.leBytes64] using hi) := by
    intro i hi
    have hsub : ((addr + BitVec.ofNat 64 i) - addr).toNat = i := by
      have heq : (addr + BitVec.ofNat 64 i) - addr = BitVec.ofNat 64 i := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]
      rw [heq, BitVec.toNat_ofNat]; omega
    have hlt : ((addr + BitVec.ofNat 64 i) - addr).toNat < (AsmCore.leBytes64 v).length := by
      simp [AsmCore.leBytes64, hsub, hi]
    have hr := patchRwBytesOnly_read8_self hlt (hrw i hi).1 (hrw i hi).2
    simpa [hsub] using hr
  have h0 := hbyte 0 (by omega)
  have h1 := hbyte 1 (by omega)
  have h2 := hbyte 2 (by omega)
  have h3 := hbyte 3 (by omega)
  have h4 := hbyte 4 (by omega)
  have h5 := hbyte 5 (by omega)
  have h6 := hbyte 6 (by omega)
  have h7 := hbyte 7 (by omega)
  simp only [AsmCore.Mem.read64]
  change (patchRwBytesOnly m addr (AsmCore.leBytes64 v)).read8 (addr + BitVec.ofNat 64 7) ++
    (patchRwBytesOnly m addr (AsmCore.leBytes64 v)).read8 (addr + BitVec.ofNat 64 6) ++
    (patchRwBytesOnly m addr (AsmCore.leBytes64 v)).read8 (addr + BitVec.ofNat 64 5) ++
    (patchRwBytesOnly m addr (AsmCore.leBytes64 v)).read8 (addr + BitVec.ofNat 64 4) ++
    (patchRwBytesOnly m addr (AsmCore.leBytes64 v)).read8 (addr + BitVec.ofNat 64 3) ++
    (patchRwBytesOnly m addr (AsmCore.leBytes64 v)).read8 (addr + BitVec.ofNat 64 2) ++
    (patchRwBytesOnly m addr (AsmCore.leBytes64 v)).read8 (addr + BitVec.ofNat 64 1) ++
    (patchRwBytesOnly m addr (AsmCore.leBytes64 v)).read8 (addr + BitVec.ofNat 64 0) = v
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [AsmCore.leBytes64, List.getElem_cons_zero, List.getElem_cons_succ]
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  rw [← BitVec.getLsbD_eq_getElem]
  repeat (first | (congr 1; omega) | split)

private theorem allPerm_of_perm_eq_x86 {m₁ m₂ : X86.Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (f : Option Perm → Bool) (addr : BitVec 64) :
    ∀ n, m₁.allPerm f addr n = m₂.allPerm f addr n
  | 0 => rfl
  | n + 1 => by simp only [AsmCore.Mem.allPerm, hp addr, allPerm_of_perm_eq_x86 hp f (addr + 1#64) n]

private theorem countPerm_of_perm_eq_x86 {m₁ m₂ : X86.Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (f : Option Perm → Bool) (addr : BitVec 64) :
    ∀ n, m₁.countPerm f addr n = m₂.countPerm f addr n
  | 0 => rfl
  | n + 1 => by simp only [AsmCore.Mem.countPerm, hp addr, countPerm_of_perm_eq_x86 hp f (addr + 1#64) n]

private theorem countDataRw_of_perm_eq_x86 {m₁ m₂ : X86.Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (isStack : BitVec 64 → Bool) (addr : BitVec 64) :
    ∀ n, m₁.countDataRw isStack addr n = m₂.countDataRw isStack addr n
  | 0 => rfl
  | n + 1 => by
      simp only [AsmCore.Mem.countDataRw, hp addr, countDataRw_of_perm_eq_x86 hp isStack (addr + 1#64) n]

private theorem validMmapAddr_of_perm_eq_x86 {m₁ m₂ : X86.Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (vaLim : Nat) (base : BitVec 64) (size : Nat) :
    AsmCore.ValidMmapAddr vaLim m₁ base size ↔ AsmCore.ValidMmapAddr vaLim m₂ base size := by
  simp only [AsmCore.ValidMmapAddr, AsmCore.Mem.canMap, allPerm_of_perm_eq_x86 hp]

private def queryMemX86 (q : SpecsX86.AllocQuery) : X86.Memory :=
  ⟨fun a => (q.perm a).map fun p => (some (p, { anon := q.isAnon a, lazyFree := false }), 0#8)⟩

private def queryOsX86 (q : SpecsX86.AllocQuery) : LinuxOsState :=
  { physMemAvail := q.physMemAvail
    rlimits      := q.rlimits
    totalVm      := q.totalVm
    dataVm       := q.dataVm
    isStackByte  := q.isStackByte }

private theorem queryMemX86_perm (q : SpecsX86.AllocQuery) (a : BitVec 64) :
    (queryMemX86 q).perm a = q.perm a := by
  simp only [queryMemX86, AsmCore.Mem.perm]
  cases q.perm a <;> rfl

private def wrapSvcPostX86 (sPre sRaw : X86.State) : X86.State :=
  ((X86.wrapSvcState sPre sRaw).writeReg64 .rcx 0#64).writeReg64 .r11 0#64

private theorem matches_wrap_apply_ret_x86 {sPre : X86.State} (m : X86.Memory) (os : LinuxOsState)
    (v : BitVec 64) :
    (SpecsX86.AllocOutcome.ret v).Matches
      (wrapSvcPostX86 sPre (X86.applySyscallResult sPre (.retVal m os v))) := by
  simp [SpecsX86.AllocOutcome.Matches, wrapSvcPostX86, X86.wrapSvcState, X86.applySyscallResult,
    AsmCore.SyscallResult.retVal, CpuState.readReg64, CpuState.writeReg64, CpuState.setRip,
    RegFile.get, RegFile.set]

private theorem matches_wrap_apply_oom_x86 (sPre : X86.State) (m : X86.Memory) (os : LinuxOsState) :
    SpecsX86.AllocOutcome.oom.Matches
      (wrapSvcPostX86 sPre (X86.applySyscallResult sPre (.oom m os))) := by
  simp [SpecsX86.AllocOutcome.Matches, wrapSvcPostX86, X86.wrapSvcState, X86.applySyscallResult,
    AsmCore.SyscallResult.oom, CpuState.writeReg64]

private theorem matches_wrap_apply_trap_x86 (sPre : X86.State) (m : X86.Memory) (os : LinuxOsState)
    (msg : String) :
    SpecsX86.AllocOutcome.trap.Matches
      (wrapSvcPostX86 sPre (X86.applySyscallResult sPre (.trap m os msg))) := by
  exact ⟨msg, by
    simp [wrapSvcPostX86, X86.wrapSvcState, X86.applySyscallResult, AsmCore.SyscallResult.trap,
      CpuState.writeReg64]⟩

private def pickMmapAtOutcomeX86 (os : LinuxOsState) (base : BitVec 64) (size : Nat)
    (prot : BitVec 64) (reclaimed : Nat := 0) (oldMapped : Nat := 0) (_oldData : Nat := 0) :
    SpecsX86.AllocOutcome :=
  if prot == AsmCore.MMAP_PROT_NONE then
    if decide (oldMapped < size) && os.rlimitAsExceeded (size - oldMapped) then .ret (-AsmCore.ENOMEM)
    else .ret base
  else if prot == AsmCore.MMAP_PROT_READ then
    if decide (oldMapped < size) && os.rlimitAsExceeded (size - oldMapped) then .ret (-AsmCore.ENOMEM)
    else .ret base
  else if (decide (oldMapped < size) && os.rlimitAsExceeded (size - oldMapped)) ||
      os.rlimitDataExceeded (size - oldMapped) then .ret (-AsmCore.ENOMEM)
  else if !decide (size ≤ os.physMemAvail + reclaimed) then .oom
  else .ret base

private theorem matches_execMmapAt_x86 (sPre : X86.State) (mem : X86.Memory) (os : LinuxOsState)
    (base : BitVec 64) (size : Nat) (prot : BitVec 64)
    (baseMem : X86.Memory) (reclaimed oldMapped oldData : Nat) :
    (pickMmapAtOutcomeX86 os base size prot reclaimed oldMapped oldData).Matches
      (wrapSvcPostX86 sPre (X86.applySyscallResult sPre
        (AsmCore.execMmapAt mem os base size prot baseMem reclaimed oldMapped oldData))) := by
  dsimp only [pickMmapAtOutcomeX86, AsmCore.execMmapAt]
  split
  · split <;> exact matches_wrap_apply_ret_x86 ..
  · split
    · split <;> exact matches_wrap_apply_ret_x86 ..
    · split
      · exact matches_wrap_apply_ret_x86 ..
      · split
        · exact matches_wrap_apply_oom_x86 ..
        · exact matches_wrap_apply_ret_x86 ..

private theorem matches_pickMmapNonFixed_x86 (sPre : X86.State) (mem : X86.Memory)
    (os osQ : LinuxOsState)
    (hos : ∀ base size prot, pickMmapAtOutcomeX86 osQ base size prot = pickMmapAtOutcomeX86 os base size prot)
    (m : X86.Memory) (hm : ∀ a, m.perm a = mem.perm a) (vaLim : Nat) (size : Nat) (prot : BitVec 64) :
    ∃ r,
      ((∃ base, AsmCore.ValidMmapAddr vaLim mem base size ∧
          X86.applySyscallResult sPre r =
            X86.applySyscallResult sPre (AsmCore.execMmapAt mem os base size prot)) ∨
       (¬ ∃ base, AsmCore.ValidMmapAddr vaLim mem base size) ∧
          X86.applySyscallResult sPre r =
            X86.applySyscallResult sPre (.oom mem os)) ∧
      (@dite _ (∃ base, AsmCore.ValidMmapAddr vaLim m base size) (Classical.propDecidable _)
        (fun h => pickMmapAtOutcomeX86 osQ (Classical.choose h) size prot)
        (fun _ => .oom)).Matches (wrapSvcPostX86 sPre (X86.applySyscallResult sPre r)) := by
  split
  · rename_i hex
    rw [hos]
    exact ⟨_, .inl ⟨Classical.choose hex,
      (validMmapAddr_of_perm_eq_x86 hm _ _ _).mp (Classical.choose_spec hex), rfl⟩,
      matches_execMmapAt_x86 sPre mem os _ _ _ mem 0 0 0⟩
  · rename_i hex
    exact ⟨_, .inr ⟨fun ⟨b, hb⟩ => hex ⟨b, (validMmapAddr_of_perm_eq_x86 hm _ _ _).mpr hb⟩, rfl⟩,
      matches_wrap_apply_oom_x86 ..⟩

private theorem syscallPreState_args_x86 (len : Nat) (s : X86.State) :
    X86.x86Args (X86.syscallPreState len s) = X86.x86Args s := by
  simp [X86.x86Args, X86.syscallPreState, CpuState.readReg64, CpuState.writeReg64, RegFile.get, RegFile.set]

private theorem syscallPreState_rax_x86 (len : Nat) (s : X86.State) :
    (X86.syscallPreState len s).readReg64 .rax = s.readReg64 .rax := by
  simp [X86.syscallPreState, CpuState.readReg64, CpuState.writeReg64, RegFile.get, RegFile.set]

/-- `SpecsX86.AllocOracle.Valid` is inhabited on Linux x86-64 (so `EnvModel.linuxAlloc` and
    `EnvModel.linuxAllocRand` oracle quantification is never vacuous). -/
theorem linuxAlloc_valid_nonempty :
    ∃ oracle : SpecsX86.AllocOracle, SpecsX86.AllocOracle.Valid oracle := by
  let pick : SpecsX86.AllocOracle := fun q =>
    if q.nr == __NR_mmap then
      let m := queryMemX86 q
      let len := q.a1.toNat
      let prot := q.a2
      let flags := q.a3
      let vaLim := X86.x86Abi.userVaLimit.toNat
      if (prot != AsmCore.MMAP_PROT_RW && prot != AsmCore.MMAP_PROT_NONE &&
            prot != AsmCore.MMAP_PROT_READ) ||
          !AsmCore.mmapFlagsSupported flags ||
          q.a5 != 0#64 then .trap
      else if len == 0 then .ret (-AsmCore.EINVAL)
      else if !decide (len ≤ 2 ^ 64 - AsmCore.PAGE_SIZE) then .ret (-AsmCore.ENOMEM)
      else if (flags &&& AsmCore.MAP_FIXED_NOREPLACE) != 0#64 then
        let addr := q.a0
        let size := AsmCore.pageAlignUp len
        if !decide (addr.toNat + size ≤ vaLim) then .ret (-AsmCore.ENOMEM)
        else if addr.toNat % AsmCore.PAGE_SIZE != 0 then .ret (-AsmCore.EINVAL)
        else if addr.toNat < AsmCore.MMAP_MIN_ADDR then
          if !m.canMap addr size then .ret (-AsmCore.EPERM)
          else .trap
        else if !m.canMap addr size then .ret (-AsmCore.EEXIST)
        else pickMmapAtOutcomeX86 (queryOsX86 q) addr size prot
      else if (flags &&& AsmCore.MAP_FIXED) != 0#64 then
        let addr := q.a0
        let size := AsmCore.pageAlignUp len
        if addr.toNat % AsmCore.PAGE_SIZE != 0 || addr.toNat < AsmCore.MMAP_MIN_ADDR ||
            !decide (addr.toNat + size ≤ vaLim) then .trap
        else if !m.allPerm (fun p => !p.frozen) addr size then .trap
        else
          let oldMapped := m.countPerm (·.mapped) addr size
          let oldData := m.countDataRw q.isStackByte addr size
          let reclaimed := m.countRw addr size
          pickMmapAtOutcomeX86 (queryOsX86 q) addr size prot reclaimed oldMapped oldData
      else
        let size := AsmCore.pageAlignUp len
        @dite _ (∃ base, AsmCore.ValidMmapAddr vaLim m base size) (Classical.propDecidable _)
          (fun h =>
            let base := Classical.choose h
            pickMmapAtOutcomeX86 (queryOsX86 q) base size prot)
          (fun _ => .oom)
    else
      let oldAddr := X86.x86Abi.untagAddr q.a0
      let oldLen := q.a1.toNat
      let newLen := q.a2.toNat
      let flags := q.a3
      let vaLim := X86.x86Abi.userVaLimit.toNat
      if flags != 0#64 && flags != AsmCore.MREMAP_MAYMOVE then .trap
      else if oldAddr.toNat % AsmCore.PAGE_SIZE != 0 || newLen == 0 ||
          !decide (newLen ≤ vaLim) then .ret (-AsmCore.EINVAL)
      else if oldLen == 0 || !decide (oldLen ≤ 2 ^ 64 - AsmCore.PAGE_SIZE) then .trap
      else .ret (-AsmCore.ENOMEM)
  refine ⟨pick, fun tr s hrun halloc => ?_⟩
  unfold SpecsX86.isAllocSvc at halloc
  cases hf : X86.Program.alloc.fetchMem s.mem s.rip with
  | none => rw [hf] at halloc; cases halloc
  | some p =>
    rcases p with ⟨inst, len⟩
    rw [hf] at halloc
    cases inst with
    | syscall =>
      simp only [Bool.or_eq_true, beq_iff_eq] at halloc
      let sPre := X86.syscallPreState len s
      have hPreMem : sPre.mem = s.mem := rfl
      have hPreOs : sPre.os = s.os := rfl
      have hPreArgs : X86.x86Args sPre = X86.x86Args s := syscallPreState_args_x86 len s
      have hPreRax : sPre.readReg64 .rax = s.readReg64 .rax := syscallPreState_rax_x86 len s
      rcases halloc with hnr | hnr
      · have hdisp : X86.Syscall.alloc sPre = X86.execMmapRel sPre := by
          funext s'
          simp only [X86.Syscall.alloc, X86.Syscall.dispatch, hPreRax, hnr]
          rfl
        suffices ∃ r, AsmCore.execMmapRel X86.x86Abi (X86.x86Args s) s.mem s.os
              (fun x => X86.applySyscallResult sPre r = X86.applySyscallResult sPre x) ∧
            (pick (SpecsX86.AllocQuery.ofState tr s)).Matches
              (wrapSvcPostX86 sPre (X86.applySyscallResult sPre r)) by
          rcases this with ⟨r, hr, hm⟩
          refine ⟨wrapSvcPostX86 sPre (X86.applySyscallResult sPre r),
            .exec_svc hrun hf ⟨X86.applySyscallResult sPre r, 0#64, 0#64, ?_, rfl⟩, hm⟩
          change X86.Syscall.alloc sPre _
          rw [hdisp]
          simpa only [X86.execMmapRel, X86.liftRel, hPreArgs, hPreMem, hPreOs] using hr
        generalize hq : SpecsX86.AllocQuery.ofState tr s = q
        have hq_nr : q.nr = __NR_mmap := by rw [← hq]; exact hnr
        have hq_a0 : q.a0 = s.readReg64 .rdi := by rw [← hq]; rfl
        have hq_a1 : q.a1 = s.readReg64 .rsi := by rw [← hq]; rfl
        have hq_a2 : q.a2 = s.readReg64 .rdx := by rw [← hq]; rfl
        have hq_a3 : q.a3 = s.readReg64 .r10 := by rw [← hq]; rfl
        have hq_a5 : q.a5 = s.readReg64 .r9 := by
          rw [← hq]; simp only [SpecsX86.AllocQuery.ofState, hnr, beq_self_eq_true, ↓reduceIte]
        have hq_stack : q.isStackByte = s.os.isStackByte := by rw [← hq]; rfl
        have hperm' : ∀ a, (queryMemX86 q).perm a = s.mem.perm a := fun a => by
          rw [← hq]; exact queryMemX86_perm _ a
        have hpick_os : ∀ base size prot rec om od,
            pickMmapAtOutcomeX86 (queryOsX86 q) base size prot rec om od =
            pickMmapAtOutcomeX86 s.os base size prot rec om od := fun _ _ _ _ _ _ => by
          rw [← hq]; rfl
        dsimp only [pick, AsmCore.execMmapRel, X86.x86Args, X86.x86Abi, id]
        rw [ite_eq_left (by simp [hq_nr]), ← hq_a0, ← hq_a1, ← hq_a2, ← hq_a3, ← hq_a5,
            ← hq_stack]
        by_cases h1 : ((q.a2 != AsmCore.MMAP_PROT_RW &&
            q.a2 != AsmCore.MMAP_PROT_NONE &&
            q.a2 != AsmCore.MMAP_PROT_READ) ||
            !AsmCore.mmapFlagsSupported q.a3 ||
            q.a5 != 0#64) = true
        · simp only [h1, ↓reduceIte]
          exact ⟨_, rfl, matches_wrap_apply_trap_x86 ..⟩
        · have h1f := Bool.eq_false_iff.mpr h1
          simp only [h1f, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : (q.a1.toNat == 0) = true
          · simp only [h2, ↓reduceIte]
            exact ⟨_, rfl, matches_wrap_apply_ret_x86 ..⟩
          · have h2f := Bool.eq_false_iff.mpr h2
            simp only [h2f, Bool.false_eq_true, ↓reduceIte]
            by_cases h2b : (!decide (q.a1.toNat ≤ 2 ^ 64 - AsmCore.PAGE_SIZE)) = true
            · simp only [h2b, ↓reduceIte]
              exact ⟨_, rfl, matches_wrap_apply_ret_x86 ..⟩
            · have h2bf := Bool.eq_false_iff.mpr h2b
              simp only [h2bf, Bool.false_eq_true, ↓reduceIte]
              by_cases h3n : ((q.a3 &&& AsmCore.MAP_FIXED_NOREPLACE) != 0#64) = true
              · simp only [h3n, ↓reduceIte]
                by_cases hn2 : (!decide (q.a0.toNat + AsmCore.pageAlignUp q.a1.toNat ≤
                    X86_USER_VA_LIMIT.toNat)) = true
                · simp only [hn2, ↓reduceIte]
                  exact ⟨_, rfl, matches_wrap_apply_ret_x86 ..⟩
                · have hn2f := Bool.eq_false_iff.mpr hn2
                  simp only [hn2f, Bool.false_eq_true, ↓reduceIte]
                  by_cases hn1 : (q.a0.toNat % AsmCore.PAGE_SIZE != 0) = true
                  · simp only [hn1, ↓reduceIte]
                    exact ⟨_, rfl, matches_wrap_apply_ret_x86 ..⟩
                  · have hn1f := Bool.eq_false_iff.mpr hn1
                    simp only [hn1f, Bool.false_eq_true, ↓reduceIte]
                    have hcm : (queryMemX86 q).canMap q.a0 (AsmCore.pageAlignUp q.a1.toNat) =
                        s.mem.canMap q.a0 (AsmCore.pageAlignUp q.a1.toNat) := by
                      simp only [Mem.canMap, allPerm_of_perm_eq_x86 hperm']
                    rw [hcm]
                    by_cases hn3 : q.a0.toNat < AsmCore.MMAP_MIN_ADDR
                    · simp only [hn3, ↓reduceIte]
                      by_cases hn3b : (!s.mem.canMap q.a0 (AsmCore.pageAlignUp q.a1.toNat)) = true
                      · simp only [hn3b, ↓reduceIte]
                        exact ⟨_, Or.inl rfl, matches_wrap_apply_ret_x86 ..⟩
                      · have hn3bf := Bool.eq_false_iff.mpr hn3b
                        simp only [hn3bf, Bool.false_eq_true, ↓reduceIte]
                        exact ⟨_, rfl, matches_wrap_apply_trap_x86 ..⟩
                    · simp only [hn3, ↓reduceIte]
                      by_cases hn4 : (!s.mem.canMap q.a0 (AsmCore.pageAlignUp q.a1.toNat)) = true
                      · simp only [hn4, ↓reduceIte]
                        exact ⟨_, rfl, matches_wrap_apply_ret_x86 ..⟩
                      · have hn4f := Bool.eq_false_iff.mpr hn4
                        simp only [hn4f, Bool.false_eq_true, ↓reduceIte, hpick_os]
                        exact ⟨_, rfl, matches_execMmapAt_x86 sPre s.mem s.os ..⟩
              · have h3nf := Bool.eq_false_iff.mpr h3n
                simp only [h3nf, Bool.false_eq_true, ↓reduceIte]
                by_cases h3 : ((q.a3 &&& AsmCore.MAP_FIXED) != 0#64) = true
                · simp only [h3, ↓reduceIte]
                  by_cases h4 : (q.a0.toNat % AsmCore.PAGE_SIZE != 0 ||
                      decide (q.a0.toNat < AsmCore.MMAP_MIN_ADDR) ||
                      !decide (q.a0.toNat + AsmCore.pageAlignUp q.a1.toNat ≤
                        X86_USER_VA_LIMIT.toNat)) = true
                  · simp only [h4, ↓reduceIte]
                    exact ⟨_, rfl, matches_wrap_apply_trap_x86 ..⟩
                  · have h4f := Bool.eq_false_iff.mpr h4
                    simp only [h4f, Bool.false_eq_true, ↓reduceIte]
                    have hcntEq : (queryMemX86 q).countRw q.a0 (AsmCore.pageAlignUp q.a1.toNat) =
                        s.mem.countRw q.a0 (AsmCore.pageAlignUp q.a1.toNat) :=
                      countPerm_of_perm_eq_x86 hperm' _ _ _
                    rw [allPerm_of_perm_eq_x86 hperm', hcntEq, countPerm_of_perm_eq_x86 hperm',
                        countDataRw_of_perm_eq_x86 hperm']
                    by_cases h5 : (!s.mem.allPerm (fun p => !p.frozen) q.a0
                        (AsmCore.pageAlignUp q.a1.toNat)) = true
                    · simp only [h5, ↓reduceIte]
                      exact ⟨_, rfl, matches_wrap_apply_trap_x86 ..⟩
                    · have h5f := Bool.eq_false_iff.mpr h5
                      simp only [h5f, Bool.false_eq_true, ↓reduceIte, hpick_os]
                      exact ⟨_, rfl, matches_execMmapAt_x86 sPre s.mem s.os ..⟩
                · have h3f := Bool.eq_false_iff.mpr h3
                  simp only [h3f, Bool.false_eq_true, ↓reduceIte]
                  exact matches_pickMmapNonFixed_x86 sPre s.mem s.os (queryOsX86 q)
                    (fun b sz p => hpick_os b sz p 0 0 0) (queryMemX86 q) hperm' _ _ _
      · have hdisp : X86.Syscall.alloc sPre = X86.execMremapRel sPre := by
          funext s'
          simp only [X86.Syscall.alloc, X86.Syscall.dispatch, hPreRax, hnr]
          rfl
        suffices ∃ r, AsmCore.execMremapRel X86.x86Abi (X86.x86Args s) s.mem s.os
              (fun x => X86.applySyscallResult sPre r = X86.applySyscallResult sPre x) ∧
            (pick (SpecsX86.AllocQuery.ofState tr s)).Matches
              (wrapSvcPostX86 sPre (X86.applySyscallResult sPre r)) by
          rcases this with ⟨r, hr, hm⟩
          refine ⟨wrapSvcPostX86 sPre (X86.applySyscallResult sPre r),
            .exec_svc hrun hf ⟨X86.applySyscallResult sPre r, 0#64, 0#64, ?_, rfl⟩, hm⟩
          change X86.Syscall.alloc sPre _
          rw [hdisp]
          simpa only [X86.execMremapRel, X86.liftRel, hPreArgs, hPreMem, hPreOs] using hr
        dsimp only [pick, AsmCore.execMremapRel, X86.x86Args, SpecsX86.AllocQuery.ofState]
        simp only [hnr]
        have hne : (__NR_mremap == __NR_mmap) = false := by decide
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : (s.readReg64 .r10 != 0#64 && s.readReg64 .r10 != AsmCore.MREMAP_MAYMOVE) = true
        · simp only [h1, ↓reduceIte]
          exact ⟨_, rfl, matches_wrap_apply_trap_x86 ..⟩
        · have h1f := Bool.eq_false_iff.mpr h1
          simp only [h1f, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : ((X86.x86Abi.untagAddr (s.readReg64 .rdi)).toNat % AsmCore.PAGE_SIZE != 0 ||
              (s.readReg64 .rdx).toNat == 0 ||
              !decide ((s.readReg64 .rdx).toNat ≤ X86.x86Abi.userVaLimit.toNat)) = true
          · simp only [h2, ↓reduceIte]
            exact ⟨_, rfl, matches_wrap_apply_ret_x86 ..⟩
          · have h2f := Bool.eq_false_iff.mpr h2
            simp only [h2f, Bool.false_eq_true, ↓reduceIte]
            by_cases h3 : ((s.readReg64 .rsi).toNat == 0 ||
                !decide ((s.readReg64 .rsi).toNat ≤ 2 ^ 64 - AsmCore.PAGE_SIZE)) = true
            · simp only [h3, ↓reduceIte]
              exact ⟨_, rfl, matches_wrap_apply_trap_x86 ..⟩
            · have h3f := Bool.eq_false_iff.mpr h3
              simp only [h3f, Bool.false_eq_true, ↓reduceIte]
              exact ⟨_, Or.inl rfl, matches_wrap_apply_ret_x86 ..⟩
    | _ => cases halloc

/-- Typeclass witnessing that `envM.Valid` is inhabited by at least one oracle. -/
class EnvModelValidNonempty (envM : SpecsX86.EnvModel) : Prop where
  exists_valid : ∃ oracle : envM.Oracle, envM.Valid oracle

instance instEnvModelValidNonempty_ofProgram (prog : X86.Program) :
    EnvModelValidNonempty (SpecsX86.EnvModel.ofProgram prog) :=
  ⟨⟨(), trivial⟩⟩

instance instEnvModelValidNonempty_noSyscalls :
    EnvModelValidNonempty SpecsX86.EnvModel.noSyscalls :=
  ⟨⟨(), trivial⟩⟩

instance instEnvModelValidNonempty_linuxAlloc :
    EnvModelValidNonempty SpecsX86.EnvModel.linuxAlloc :=
  ⟨linuxAlloc_valid_nonempty⟩

instance instEnvModelValidNonempty_linuxAllocRand :
    EnvModelValidNonempty SpecsX86.EnvModel.linuxAllocRand :=
  ⟨linuxAlloc_valid_nonempty⟩

instance instEnvModelValidNonempty_withRandTape (envM : SpecsX86.EnvModel) (tape : List (BitVec 8))
    [h : EnvModelValidNonempty envM] :
    EnvModelValidNonempty (envM.withRandTape tape) :=
  ⟨h.exists_valid⟩

/-- Reusable `SpecsX86.FnEncoding.TotalOnSecrets` automation for `EnvModel.ofProgram prog`
    (including `EnvModel.noSyscalls`), discharging domain/oracle non-emptiness, layout existence,
    realizability, and fiber uniformity cleanly via metadata-preserving `patchRwBytesOnlyList`
    with automatic SysV return-slot patching at `[rsp, rsp + 8)`. -/
theorem totalOnSecrets_of_patchRw
    {Layout Pub : Type} {Sec Out : Pub → Type}
    {prog : X86.Program}
    {codeLoaded : X86.Memory → Prop} {entry_rip : BitVec 64}
    {enc : SpecsX86.FnEncoding Layout Pub Sec Out}
    (hcode_patch : ∀ m patches, codeLoaded m → codeLoaded (patchRwBytesOnlyList m patches))
    (mkLayout : Pub → BitVec 64 × Layout)
    (hlayout_ok : ∀ p : Pub,
      ((mkLayout p).1 &&& 0xF#64) = 8#64 ∧ enc.validLayout (mkLayout p).1 (mkLayout p).2 p)
    (baseMem : BitVec 64 → Layout → Pub → X86.Memory)
    (baseOs : BitVec 64 → Layout → Pub → AsmCore.LinuxOsState)
    (baseFs baseGs : BitVec 64 → Layout → Pub → BitVec 64)
    (mkRegs : SpecsX86.CallEnv → Layout → (p : Pub) → Sec p → X86.RegFile)
    (mkXmms : SpecsX86.CallEnv → Layout → (p : Pub) → Sec p → X86.XmmRegFile)
    (mkPatches : Layout → (p : Pub) → Sec p → List (BitVec 64 × List (BitVec 8)))
    (hbase_wf : ∀ rsp loc p, (rsp &&& 0xF#64) = 8#64 → enc.validLayout rsp loc p →
      SpecsX86.UserVaMapped (baseMem rsp loc p) ∧
      ((baseOs rsp loc p).sigPending &&& ~~~(baseOs rsp loc p).sigMask) = 0#64 ∧
      ((baseOs rsp loc p).sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧
      (baseOs rsp loc p).rlimits.rlimAs = none ∧
      (baseOs rsp loc p).rlimits.rlimData = none ∧
      (baseOs rsp loc p).rlimits.rlimFsize = none ∧
      codeLoaded (baseMem rsp loc p) ∧
      (∀ i, i < 8 →
        (baseMem rsp loc p).perm (rsp + BitVec.ofNat 64 i) = some Perm.rw ∧
        (baseMem rsp loc p).isLazyFree (rsp + BitVec.ofNat 64 i) = false))
    (hmkRegs_rsp : ∀ cenv loc p s, (mkRegs cenv loc p s).get .rsp = cenv.rsp)
    (hpatches_disj_ret : ∀ rsp loc p s a bs,
      enc.validLayout rsp loc p →
      (a, bs) ∈ mkPatches loc p s →
      ∀ i, i < 8 → ¬ ((rsp + BitVec.ofNat 64 i) - a).toNat < bs.length)
    (hbase_pre : ∀ rsp loc p retAddr mxcsrCtrl (s : Sec p),
      (rsp &&& 0xF#64) = 8#64 → enc.validLayout rsp loc p →
      (mxcsrCtrl &&& SpecsX86.mxcsrCtrlMask) = mxcsrCtrl →
      let cenv : SpecsX86.CallEnv :=
        ⟨rsp, retAddr, baseFs rsp loc p, baseGs rsp loc p, mxcsrCtrl, .baseline⟩
      let s0 : X86.State :=
        { regs := mkRegs cenv loc p s
          xmms := mkXmms cenv loc p s
          rip := entry_rip
          rflags := RFlags.zero
          mxcsr := mxcsrCtrl
          fsBase := baseFs rsp loc p
          gsBase := baseGs rsp loc p
          mem := patchRwBytesOnlyList (baseMem rsp loc p)
                   ((rsp, AsmCore.leBytes64 retAddr) :: mkPatches loc p s)
          os := baseOs rsp loc p }
      ∃ R : SpecsX86.SepProp, s0.mem ⊨ (rsp ↦₆₄ retAddr) ∗ enc.pre loc p s s0 ∗ R)
    (hfiber : ∀ cenv loc p (s₁ : Sec p) (R₁ : SpecsX86.SepProp) (s0₁ : X86.State) (s₂ : Sec p),
      enc.validLayout cenv.rsp loc p →
      SpecsX86.CtEntryOk .classicCt codeLoaded entry_rip SpecsX86.WellFormedEntry cenv s0₁ →
      (s0₁.mem ⊨ (cenv.rsp ↦₆₄ cenv.retAddr) ∗ enc.pre loc p s₁ s0₁ ∗ R₁) →
      let s0₂ : X86.State :=
        { s0₁ with
          regs := mkRegs cenv loc p s₂
          xmms := mkXmms cenv loc p s₂
          mem := patchRwBytesOnlyList s0₁.mem (mkPatches loc p s₂) }
      ∃ R₂ : SpecsX86.SepProp, s0₂.mem ⊨ (cenv.rsp ↦₆₄ cenv.retAddr) ∗ enc.pre loc p s₂ s0₂ ∗ R₂)
    (hpubNe : Nonempty Pub := by infer_instance)
    (hsecNe : ∀ p : Pub, Nonempty (Sec p) := by intro _; infer_instance) :
    enc.TotalOnSecrets .classicCt (SpecsX86.EnvModel.ofProgram prog) codeLoaded entry_rip
      SpecsX86.WellFormedEntry := by
  have hread64_patches_untouched : ∀ (m : X86.Memory) (rsp : BitVec 64)
      (ps : List (BitVec 64 × List (BitVec 8))),
      (∀ a bs, (a, bs) ∈ ps → ∀ i, i < 8 → ¬ ((rsp + BitVec.ofNat 64 i) - a).toNat < bs.length) →
      (patchRwBytesOnlyList m ps).read64 rsp = m.read64 rsp := by
    intro m rsp ps hdisj
    induction ps generalizing m with
    | nil => rfl
    | cons p rest ih =>
      have hfold : patchRwBytesOnlyList m (p :: rest) =
          patchRwBytesOnlyList (patchRwBytesOnly m p.1 p.2) rest := rfl
      rw [hfold, ih (patchRwBytesOnly m p.1 p.2) (fun a bs hm => hdisj a bs (List.mem_cons_of_mem p hm))]
      have hp : ∀ i, i < 8 →
          (patchRwBytesOnly m p.1 p.2).read8 (rsp + BitVec.ofNat 64 i) =
            m.read8 (rsp + BitVec.ofNat 64 i) := fun i hi => by
        have hc := patchRwBytesOnly_other (m := m) (hdisj p.1 p.2 List.mem_cons_self i hi)
        simp only [AsmCore.Mem.read8, hc]
      simp only [AsmCore.Mem.read64]
      have h0 := hp 0 (by omega)
      have h1 := hp 1 (by omega)
      have h2 := hp 2 (by omega)
      have h3 := hp 3 (by omega)
      have h4 := hp 4 (by omega)
      have h5 := hp 5 (by omega)
      have h6 := hp 6 (by omega)
      have h7 := hp 7 (by omega)
      change (patchRwBytesOnly m p.1 p.2).read8 (rsp + BitVec.ofNat 64 7) ++
        (patchRwBytesOnly m p.1 p.2).read8 (rsp + BitVec.ofNat 64 6) ++
        (patchRwBytesOnly m p.1 p.2).read8 (rsp + BitVec.ofNat 64 5) ++
        (patchRwBytesOnly m p.1 p.2).read8 (rsp + BitVec.ofNat 64 4) ++
        (patchRwBytesOnly m p.1 p.2).read8 (rsp + BitVec.ofNat 64 3) ++
        (patchRwBytesOnly m p.1 p.2).read8 (rsp + BitVec.ofNat 64 2) ++
        (patchRwBytesOnly m p.1 p.2).read8 (rsp + BitVec.ofNat 64 1) ++
        (patchRwBytesOnly m p.1 p.2).read8 (rsp + BitVec.ofNat 64 0) =
        m.read8 (rsp + BitVec.ofNat 64 7) ++ m.read8 (rsp + BitVec.ofNat 64 6) ++
        m.read8 (rsp + BitVec.ofNat 64 5) ++ m.read8 (rsp + BitVec.ofNat 64 4) ++
        m.read8 (rsp + BitVec.ofNat 64 3) ++ m.read8 (rsp + BitVec.ofNat 64 2) ++
        m.read8 (rsp + BitVec.ofNat 64 1) ++ m.read8 (rsp + BitVec.ofNat 64 0)
      rw [h0, h1, h2, h3, h4, h5, h6, h7]
  refine ⟨hpubNe, hsecNe, ⟨(), trivial⟩, fun p => ⟨(mkLayout p).1, (mkLayout p).2, hlayout_ok p⟩, ?_, ?_⟩
  · intro rsp loc p hrsp hvl
    obtain ⟨hva0, hact0, halt0, has0, hdata0, hfsize0, hcode0, hrwRet⟩ := hbase_wf rsp loc p hrsp hvl
    refine ⟨baseFs rsp loc p, baseGs rsp loc p, .baseline, (), by decide,
      fun retAddr mxcsrCtrl hmx s => ?_⟩
    let cenv : SpecsX86.CallEnv :=
      ⟨rsp, retAddr, baseFs rsp loc p, baseGs rsp loc p, mxcsrCtrl, .baseline⟩
    let s0 : X86.State :=
      { regs := mkRegs cenv loc p s
        xmms := mkXmms cenv loc p s
        rip := entry_rip
        rflags := RFlags.zero
        mxcsr := mxcsrCtrl
        fsBase := baseFs rsp loc p
        gsBase := baseGs rsp loc p
        mem := patchRwBytesOnlyList (baseMem rsp loc p)
                 ((rsp, AsmCore.leBytes64 retAddr) :: mkPatches loc p s)
        os := baseOs rsp loc p }
    obtain ⟨R, hsat⟩ := hbase_pre rsp loc p retAddr mxcsrCtrl s hrsp hvl hmx
    have hmx_res : (mxcsrCtrl &&& SpecsX86.mxcsrReservedMask) = 0#32 := by
      have hmask : (mxcsrCtrl &&& 0x0000FFC0#32) &&& 0xFFFF0000#32 = 0#32 := by
        rw [BitVec.and_assoc]
        change mxcsrCtrl &&& 0#32 = 0#32
        exact BitVec.and_zero
      have h1 : mxcsrCtrl &&& 0x0000FFC0#32 = mxcsrCtrl := hmx
      change mxcsrCtrl &&& 0xFFFF0000#32 = 0#32
      rw [← h1]; exact hmask
    have hsysv : SpecsX86.SysvEntry s0 entry_rip := by
      refine ⟨rfl, rfl, ?_, rfl, hmx_res⟩
      simp [CpuState.readReg64, s0, hmkRegs_rsp, cenv, hrsp]
    have hret_read : s0.mem.read64 rsp = retAddr := by
      have hfold : s0.mem = patchRwBytesOnlyList
          (patchRwBytesOnly (baseMem rsp loc p) rsp (AsmCore.leBytes64 retAddr))
          (mkPatches loc p s) := rfl
      rw [hfold, hread64_patches_untouched _ rsp (mkPatches loc p s)
            (fun a bs hm => hpatches_disj_ret rsp loc p s a bs hvl hm)]
      exact patchRwBytesOnly_read64_self hrwRet
    have hcenv : SpecsX86.CallEnv.ofState s0 = cenv := by
      simp only [SpecsX86.CallEnv.ofState, CpuState.readReg64, s0, hmkRegs_rsp, cenv]
      rw [hret_read, hmx]
    have hwf : SpecsX86.WellFormedEntry s0 :=
      ⟨patchRwBytesOnlyList_userVaMapped hva0, ⟨hact0, halt0⟩, ⟨has0, hdata0, hfsize0⟩⟩
    exact ⟨s0, R, ⟨hsysv, hcenv, trivial, hwf, hcode_patch _ _ hcode0⟩, rfl, hsat⟩
  · intro cenv envPub loc p s₁ R₁ s0₁ hvl hentry₁ _ hsat₁ s₂
    obtain ⟨hsysv₁, hcenv₁, _, hwf₁, hcode₁⟩ := hentry₁
    let s0₂ : X86.State :=
      { s0₁ with
        regs := mkRegs cenv loc p s₂
        xmms := mkXmms cenv loc p s₂
        mem := patchRwBytesOnlyList s0₁.mem (mkPatches loc p s₂) }
    obtain ⟨R₂, hsat₂⟩ := hfiber cenv loc p s₁ R₁ s0₁ s₂ hvl
      ⟨hsysv₁, hcenv₁, trivial, hwf₁, hcode₁⟩ hsat₁
    have hrsp₁ : s0₁.readReg64 .rsp = cenv.rsp := congrArg SpecsX86.CallEnv.rsp hcenv₁
    have hret₁ : s0₁.mem.read64 cenv.rsp = cenv.retAddr := by
      have h := congrArg SpecsX86.CallEnv.retAddr hcenv₁
      simpa [SpecsX86.CallEnv.ofState, hrsp₁] using h
    have hsysv₂ : SpecsX86.SysvEntry s0₂ entry_rip := by
      refine ⟨hsysv₁.1, hsysv₁.2.1, ?_, hsysv₁.2.2.2.1, hsysv₁.2.2.2.2⟩
      simp only [CpuState.readReg64, s0₂, hmkRegs_rsp]
      simpa [hrsp₁] using hsysv₁.2.2.1
    have hcenv₂ : SpecsX86.CallEnv.ofState s0₂ = cenv := by
      have hfs₁ : s0₁.fsBase = cenv.fsBase := congrArg SpecsX86.CallEnv.fsBase hcenv₁
      have hgs₁ : s0₁.gsBase = cenv.gsBase := congrArg SpecsX86.CallEnv.gsBase hcenv₁
      have hmx₁ : (s0₁.mxcsr &&& SpecsX86.mxcsrCtrlMask) = cenv.mxcsrCtrl :=
        congrArg SpecsX86.CallEnv.mxcsrCtrl hcenv₁
      have hcpu₁ : s0₁.cpu = cenv.cpu := congrArg SpecsX86.CallEnv.cpu hcenv₁
      simp only [SpecsX86.CallEnv.ofState, CpuState.readReg64, s0₂, hmkRegs_rsp]
      rw [hread64_patches_untouched s0₁.mem cenv.rsp (mkPatches loc p s₂)
            (fun a bs hm => hpatches_disj_ret cenv.rsp loc p s₂ a bs hvl hm),
          hret₁, hfs₁, hgs₁, hmx₁, hcpu₁]
    have hwf₂ : SpecsX86.WellFormedEntry s0₂ :=
      ⟨patchRwBytesOnlyList_userVaMapped hwf₁.1, hwf₁.2.1, hwf₁.2.2⟩
    exact ⟨s0₂, R₂, ⟨hsysv₂, hcenv₂, trivial, hwf₂, hcode_patch _ _ hcode₁⟩, rfl, hsat₂⟩

end

end X86.Effects
