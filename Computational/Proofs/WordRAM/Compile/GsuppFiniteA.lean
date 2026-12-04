/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.GsuppFits  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.DslWordCodecProofs  -- proof-setup: allow-public-import
public import Mathlib.Data.Set.Finite.List

/-!
# Finite guarded supports and the word-length answer guard (`GsuppFiniteA`)

Untrusted. Ported from `bf4b7760759`'s `Compile/GsuppFiniteA.lean` (generic part and the
word-length finiteness), retargeted to `ReductionDsl.Ty.wordEnc`, plus the answer-size bound used
by `GsuppFits.Comp.fits_gsupp`.

* `GsuppFiniteAll I A`: every guarded support is finite (consumed by `CompXBExact.compXB_exactX`).
* `gsupp_finite_of_ansFinite`: finitely many accepted answers per query suffice.
* `fsWordA w B_A I`: the word-length answer guard, i.e. the `Ty.wordCodec w` encoding of the
  answer has at most `B_A` bits (`bf4`'s `FsQueryCodes.fsWordA`, verbatim).
* `wfin` / `wfin_finite` / `fsWordA_ansFinite` / `gsuppFiniteAll_fsWordA`: on table-free codomains
  whose list elements have nonempty encodings, with lawful sort codecs, `fsWordA` has finitely many
  answers, so `GsuppFiniteAll I (fsWordA w B_A I)`.
* `wfit` / `fits_of_wordEnc` / `fsWordA_fits`: if additionally every base leaf satisfies
  `S.sz b x ≤ |encode x|`, an accepted answer fits `B_A`:
  `fsWordA w B_A I g x y → (I.cod g).Fits B_A y`. This is the `hA` premise of
  `GsuppFits.Comp.fits_gsupp` with answer bound `aB := B_A`.
* `atomic_pbytes_szLeEnc`: the leaf condition for `pbytes k` sorts of `atomicSig`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.GsuppFiniteA

open _root_.ReductionDsl (Sig Iface)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec AnsPred gsupp ansGuard)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_pure_subset gsupp_bind_subset
  gsupp_query_inr_subset)
open OracleComp OracleSpec

section Generic

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Finiteness of every guarded support. -/
@[expose] def GsuppFiniteAll (I : Iface S T) (A : AnsPred I) : Prop :=
  ∀ {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α), (gsupp I A oa).Finite

/-- **Finitely many guarded answers ⇒ every guarded support is finite.** -/
theorem gsupp_finite_of_ansFinite (A : AnsPred I) (hA : ∀ g x, {y | A g x y}.Finite) :
    GsuppFiniteAll I A := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a => exact (Set.finite_singleton a).subset (gsupp_pure_subset A a)
  | query_bind t oa ih =>
    refine Set.Finite.subset ?_ (gsupp_bind_subset A _ _)
    refine Set.Finite.biUnion ?_ fun u _ => ih u
    rcases t with n | ⟨g, x⟩
    · exact (Set.finite_univ (α := Fin (n + 1))).subset (Set.subset_univ _)
    · exact (hA g x).subset (gsupp_query_inr_subset A g x)

end Generic

/-! ## Word-length guards -/

section WordFinite

open _root_.ReductionDsl (Ty SigCodec)
open _root_.MainSecurity (BitCodec LawfulBitCodec natToBits bitsToNat packBits wordBits wordsFor)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length le_wordsFor_mul
  flatMap_wordBits_length)
open Computational.Proofs.MainSecurity.BitCodecProofs (bitsToNat_natToBits bitsToNat_lt_two_pow)

variable {S : Sig}

/-- **Word-length answer predicate** (`bf4` `FsQueryCodes.fsWordA`): the `Ty.wordCodec w`
encoding of the answer has at most `B_A` bits. -/
@[expose] def fsWordA [SigCodec S] {ι : Type} {T : OracleSpec ι} (w B_A : Nat) (I : Iface S T) : AnsPred I :=
  fun g _ y => (@BitCodec.encode _ ((I.cod g).wordCodec w) y).length ≤ B_A

/-- Types whose word encoding is never empty. -/
@[expose] def wne : Ty S → Prop
  | .base _ => True
  | .unit => False
  | .bool => True
  | .nat => True
  | .opt _ => True
  | .prod t u => wne t ∨ wne u
  | .sum _ _ => True
  | .list _ => True
  | .tbl _ => False

/-- Types with finitely many values of bounded word-encoding length (no tables; list elements
have nonempty encodings). -/
@[expose] def wfin : Ty S → Prop
  | .base _ => True
  | .unit => True
  | .bool => True
  | .nat => True
  | .opt t => wfin t
  | .prod t u => wfin t ∧ wfin u
  | .sum t u => wfin t ∧ wfin u
  | .list t => wne t ∧ wfin t
  | .tbl _ => False

private theorem length_le_flatMap {α β : Type} (f : α → List β) (hf : ∀ a, 0 < (f a).length) :
    ∀ l : List α, l.length ≤ (l.flatMap f).length
  | [] => by simp
  | a :: l => by
    have := length_le_flatMap f hf l
    have := hf a
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

private theorem mem_length_le_flatMap {α β : Type} (f : α → List β) :
    ∀ (l : List α) (a : α), a ∈ l → (f a).length ≤ (l.flatMap f).length
  | [], _, h => by simp at h
  | b :: l, a, h => by
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := mem_length_le_flatMap f l a h
      omega

variable [SigCodec S]

theorem wne_pos (W : Nat) : ∀ (t : Ty S), wne t → ∀ v : t.denote, 0 < (Ty.wordEnc W t v).length
  | .base _, _, _ => by simp [Ty.wordEnc]
  | .unit, h, _ => h.elim
  | .bool, _, _ => by simp [Ty.wordEnc]
  | .nat, _, _ => by simp [Ty.wordEnc]
  | .opt _, _, v => by cases v <;> simp [Ty.wordEnc]
  | .prod t u, h, v => by
    simp only [Ty.wordEnc, List.length_append]
    rcases h with h | h
    · have := wne_pos W t h v.1; omega
    · have := wne_pos W u h v.2; omega
  | .sum _ _, _, v => by cases v <;> simp [Ty.wordEnc]
  | .list _, _, _ => by simp [Ty.wordEnc]
  | .tbl _, h, _ => h.elim

/-- **Bounded word encodings are finitely many** on `wfin` types with lawful sort codecs. -/
theorem wfin_finite (hS : Computational.Proofs.WordRAM.DslBitCodecProofs.SigCodec.Lawful S)
    {W : Nat} (hW : 0 < W) :
    ∀ (t : Ty S), wfin t → ∀ N : Nat, {v : t.denote | (Ty.wordEnc W t v).length ≤ N}.Finite
  | .base b, _, N => by
    have hinj : Function.Injective (@BitCodec.encode _ (SigCodec.codec b)) := by
      intro x y hxy
      have hx := hS b x []
      have hy := hS b y []
      rw [hxy, hy] at hx
      exact (Prod.mk.inj (Option.some.inj hx)).1.symm
    refine ((List.finite_length_le Bool (N * W)).preimage hinj.injOn).subset ?_
    intro v hv
    simp only [Set.mem_ofPred_eq, Ty.wordEnc, List.length_cons, packBits_length hW] at hv
    have h1 := le_wordsFor_mul hW (@BitCodec.encode _ (SigCodec.codec b) v).length
    show (@BitCodec.encode _ (SigCodec.codec b) v).length ≤ N * W
    have h2 := Nat.mul_le_mul_right W
      (show wordsFor W (@BitCodec.encode _ (SigCodec.codec b) v).length ≤ N by omega)
    omega
  | .unit, _, _ => Set.toFinite _
  | .bool, _, _ => Set.toFinite _
  | .nat, _, N => by
    refine (Set.finite_Iio (2 ^ (N * W))).subset ?_
    intro n hn
    simp only [Set.mem_ofPred_eq, Ty.wordEnc, List.length_cons, packBits_length hW] at hn
    have h1 := le_wordsFor_mul hW (natToBits n).length
    have h2 := Nat.mul_le_mul_right W (show wordsFor W (natToBits n).length ≤ N by omega)
    have h3 := bitsToNat_lt_two_pow (natToBits n)
    rw [bitsToNat_natToBits] at h3
    exact lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by norm_num) (by omega))
  | .opt t, ht, N => by
    refine ((Set.finite_singleton none).union
      ((wfin_finite hS hW t ht N).image some)).subset ?_
    rintro (_ | a) ha
    · exact Or.inl rfl
    · refine Or.inr ⟨a, ?_, rfl⟩
      simp only [Set.mem_ofPred_eq, Ty.wordEnc, List.length_cons] at ha ⊢
      omega
  | .prod t u, ht, N => by
    refine ((wfin_finite hS hW t ht.1 N).prod (wfin_finite hS hW u ht.2 N)).subset ?_
    rintro ⟨a, b⟩ hab
    simp only [Set.mem_ofPred_eq, Ty.wordEnc, List.length_append] at hab
    exact ⟨by simp only [Set.mem_ofPred_eq]; omega, by simp only [Set.mem_ofPred_eq]; omega⟩
  | .sum t u, ht, N => by
    refine (((wfin_finite hS hW t ht.1 N).image Sum.inl).union
      ((wfin_finite hS hW u ht.2 N).image Sum.inr)).subset ?_
    rintro (a | b) h
    · refine Or.inl ⟨a, ?_, rfl⟩
      simp only [Set.mem_ofPred_eq, Ty.wordEnc, List.length_cons] at h ⊢
      omega
    · refine Or.inr ⟨b, ?_, rfl⟩
      simp only [Set.mem_ofPred_eq, Ty.wordEnc, List.length_cons] at h ⊢
      omega
  | .list t, ht, N => by
    have hE := wfin_finite hS hW t ht.2 N
    set E := {v : t.denote | (Ty.wordEnc W t v).length ≤ N} with hEdef
    have : Finite E := hE.to_subtype
    refine ((List.finite_length_le E N).image (List.map Subtype.val)).subset ?_
    intro l hl
    simp only [Set.mem_ofPred_eq, Ty.wordEnc, List.length_cons] at hl
    have hlen := length_le_flatMap (Ty.wordEnc W t) (wne_pos W t ht.1) l
    have hall : ∀ a ∈ l, a ∈ E := fun a ha => by
      have := mem_length_le_flatMap (Ty.wordEnc W t) l a ha
      show (Ty.wordEnc W t a).length ≤ N
      omega
    refine ⟨l.pmap Subtype.mk hall, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, List.length_pmap]; omega
    · simp [List.map_pmap]
  | .tbl _, ht, _ => ht.elim

/-- **`fsWordA` has finitely many answers** whenever every codomain is `wfin` and the sort codecs
are lawful. -/
theorem fsWordA_ansFinite (hS : Computational.Proofs.WordRAM.DslBitCodecProofs.SigCodec.Lawful S)
    {ι : Type} {T : OracleSpec ι} (w B_A : Nat) (I : Iface S T) (hI : ∀ g, wfin (I.cod g))
    (g : I.Tag) (x : (I.dom g).denote) : {y | fsWordA w B_A I g x y}.Finite := by
  refine (wfin_finite hS (W := max w 1) (by omega) (I.cod g) (hI g) B_A).subset ?_
  intro y hy
  change (((I.cod g).wordEnc (max w 1) y).flatMap (wordBits (max w 1))).length ≤ B_A at hy
  rw [flatMap_wordBits_length] at hy
  show ((I.cod g).wordEnc (max w 1) y).length ≤ B_A
  have : ((I.cod g).wordEnc (max w 1) y).length ≤ ((I.cod g).wordEnc (max w 1) y).length *
      max w 1 := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- `fsWordA` guards have finite guarded supports. -/
theorem gsuppFiniteAll_fsWordA
    (hS : Computational.Proofs.WordRAM.DslBitCodecProofs.SigCodec.Lawful S)
    {ι : Type} {T : OracleSpec ι} (w B_A : Nat) (I : Iface S T) (hI : ∀ g, wfin (I.cod g)) :
    GsuppFiniteAll I (fsWordA w B_A I) :=
  gsupp_finite_of_ansFinite _ (fsWordA_ansFinite hS w B_A I hI)

/-! ## Accepted answers fit `B_A` -/

/-- `wfin` plus the leaf condition `S.sz b x ≤ |encode x|` at every base sort of the type. -/
@[expose] def wfit : Ty S → Prop
  | .base b => ∀ x : S.den b, S.sz b x ≤ (@BitCodec.encode _ (SigCodec.codec b) x).length
  | .unit => True
  | .bool => True
  | .nat => True
  | .opt t => wfit t
  | .prod t u => wfit t ∧ wfit u
  | .sum t u => wfit t ∧ wfit u
  | .list t => wne t ∧ wfit t
  | .tbl _ => False

theorem wfin_of_wfit : ∀ (t : Ty S), wfit t → wfin t
  | .base _, _ => trivial
  | .unit, _ => trivial
  | .bool, _ => trivial
  | .nat, _ => trivial
  | .opt t, h => wfin_of_wfit t h
  | .prod t u, h => ⟨wfin_of_wfit t h.1, wfin_of_wfit u h.2⟩
  | .sum t u, h => ⟨wfin_of_wfit t h.1, wfin_of_wfit u h.2⟩
  | .list t, h => ⟨h.1, wfin_of_wfit t h.2⟩
  | .tbl _, h => h.elim

private theorem bits_le_natToBits_succ (n : Nat) :
    ReductionDsl.bits n ≤ (natToBits n).length + 1 := by
  unfold ReductionDsl.bits
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h3 := bitsToNat_lt_two_pow (natToBits n)
    rw [bitsToNat_natToBits] at h3
    have := Nat.log_lt_of_lt_pow (b := 2) (by omega) h3
    omega

/-- **Word length bounds `Ty.Fits`.** A `wfit` value fits its word-encoding length times `W`. -/
theorem fits_of_wordEnc {W : Nat} (hW : 0 < W) :
    ∀ (t : Ty S), wfit t → ∀ v : t.denote, t.Fits ((Ty.wordEnc W t v).length * W) v
  | .base b, h, v => by
    simp only [Ty.Fits, Ty.wordEnc, List.length_cons, packBits_length hW]
    have h1 := le_wordsFor_mul hW (@BitCodec.encode _ (SigCodec.codec b) v).length
    have h2 := h v
    rw [Nat.succ_mul]
    omega
  | .unit, _, _ => trivial
  | .bool, _, _ => trivial
  | .nat, _, n => by
    simp only [Ty.Fits, Ty.wordEnc, List.length_cons, packBits_length hW]
    have h1 := le_wordsFor_mul hW (natToBits n).length
    have h2 := bits_le_natToBits_succ n
    rw [Nat.succ_mul]
    omega
  | .opt t, h, v => by
    cases v with
    | none => trivial
    | some a =>
      simp only [Ty.Fits, Ty.wordEnc, List.length_cons]
      exact Ty.fits_mono (Nat.mul_le_mul_right W (Nat.le_succ _)) t a (fits_of_wordEnc hW t h a)
  | .prod t u, h, v => by
    simp only [Ty.Fits, Ty.wordEnc, List.length_append]
    exact ⟨Ty.fits_mono (Nat.mul_le_mul_right W (Nat.le_add_right _ _)) t _
        (fits_of_wordEnc hW t h.1 v.1),
      Ty.fits_mono (Nat.mul_le_mul_right W (Nat.le_add_left _ _)) u _
        (fits_of_wordEnc hW u h.2 v.2)⟩
  | .sum t u, h, v => by
    cases v with
    | inl a =>
      simp only [Ty.Fits, Ty.wordEnc, List.length_cons]
      exact Ty.fits_mono (Nat.mul_le_mul_right W (Nat.le_succ _)) t a
        (fits_of_wordEnc hW t h.1 a)
    | inr b =>
      simp only [Ty.Fits, Ty.wordEnc, List.length_cons]
      exact Ty.fits_mono (Nat.mul_le_mul_right W (Nat.le_succ _)) u b
        (fits_of_wordEnc hW u h.2 b)
  | .list t, h, l => by
    simp only [Ty.Fits, Ty.wordEnc, List.length_cons]
    have hlen := length_le_flatMap (Ty.wordEnc W t) (wne_pos W t h.1) l
    have hW' : (l.flatMap (Ty.wordEnc W t)).length + 1 ≤
        ((l.flatMap (Ty.wordEnc W t)).length + 1) * W := Nat.le_mul_of_pos_right _ hW
    refine ⟨by omega, fun a ha => ?_⟩
    have hm := mem_length_le_flatMap (Ty.wordEnc W t) l a ha
    exact Ty.fits_mono (Nat.mul_le_mul_right W (by omega)) t a (fits_of_wordEnc hW t h.2 a)
  | .tbl _, h, _ => h.elim

/-- **Accepted answers fit `B_A`.** On `wfit` codomains, `fsWordA w B_A I g x y` gives
`(I.cod g).Fits B_A y`: the answer premise `hA` of `GsuppFits.Comp.fits_gsupp` at `aB := B_A`. -/
theorem fsWordA_fits {ι : Type} {T : OracleSpec ι} (w B_A : Nat) (I : Iface S T)
    (hI : ∀ g, wfit (I.cod g)) (g : I.Tag) (x : (I.dom g).denote) (y : (I.cod g).denote)
    (hy : fsWordA w B_A I g x y) : (I.cod g).Fits B_A y := by
  change (((I.cod g).wordEnc (max w 1) y).flatMap (wordBits (max w 1))).length ≤ B_A at hy
  rw [flatMap_wordBits_length] at hy
  exact Ty.fits_mono hy _ _ (fits_of_wordEnc (by omega) (I.cod g) (hI g) y)

end WordFinite

/-! ## Leaf condition for `pbytes` -/

section Atomic

open _root_.MainSecurity (BitCodec)

end Atomic

end Computational.Proofs.WordRAM.Compile.GsuppFiniteA
