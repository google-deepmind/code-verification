/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import

/-!
# Relocatable Struct Ownership & 128-Bit Chunk Splitting (`LibsignalBinary.Proofs.Spqr.RelocOwn`)

Provides compositional separation-logic relocation combinators (`Relocatable sz P`) and 16-byte /
8-byte `ptsTo` splitting lemmas for Rust by-value moves (`memcpy` and NEON `ldp q, q` / `stp q, q`)
across SPQR v1.6.0 chunked state transitions in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.RelocOwn

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Entails Dfrac Reaches ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit emp
  ptsTo_append ptsTo_nil sepConj_mono sepExists_intro sepExists_elim
  pure_sepConj_elim_left pure_sepConj_intro_left)
open AtomSep.Pure (leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE)
open CryptoVerification.LibsignalSpqrV1 (
  GF16 Pt Poly Point SortedSetPt PolyEncoder PolyDecoder Authenticator
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrFlatVecOwn SpqrByteVecOwn AuthenticatorOwn
  PolyOwn PointOwn PolySliceOwn PointSliceOwn
  SortedSetPtOwn SortedSetSliceOwn PolyEncoderOwn PolyDecoderOwn
)

private theorem pure_intro_left {φ : Prop} {P : SepProp} (hφ : φ) : P ⊢ ⌜φ⌝ ∗ P :=
  pure_sepConj_intro_left hφ Entails.rfl

/-! ## 1. `Relocatable` Combinator & Structural Closure Laws -/

/-- `Relocatable sz P` witnesses that at any valid `ptr` (`ptr.toNat + sz ≤ 2 ^ 64`), `P ptr`
decomposes into a flat `sz`-byte struct header `ptsTo ptr .full bs` plus pointer-independent
heap ownership `H` that reconstructs `P dst` at any `dst` (`dst.toNat + sz ≤ 2 ^ 64`). -/
@[expose] def Relocatable (sz : Nat) (P : BitVec 64 → SepProp) : Prop :=
  ∀ ptr : BitVec 64, ptr.toNat + sz ≤ 2 ^ 64 →
    P ptr ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = sz ∧
          (∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ P dst)⌝ ∗
        ptsTo ptr .full bs ∗ H

theorem add_ofNat_bound {ptr : BitVec 64} {n1 n2 : Nat}
    (hbnd : ptr.toNat + (n1 + n2) ≤ 2 ^ 64) :
    (ptr + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
  by_cases hn2 : n2 = 0
  · subst hn2
    have hlt := (ptr + BitVec.ofNat 64 n1).isLt
    omega
  · have hn1_lt : n1 < 2 ^ 64 := by omega
    have hsum_lt : ptr.toNat + n1 < 2 ^ 64 := by omega
    have hmod1 : (BitVec.ofNat 64 n1).toNat = n1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn1_lt]
    have hadd : (ptr + BitVec.ofNat 64 n1).toNat = ptr.toNat + n1 := by
      rw [BitVec.toNat_add, hmod1, Nat.mod_eq_of_lt hsum_lt]
    omega

theorem relocatable_emp : Relocatable 0 (fun _ => emp) := by
  intro ptr _
  apply Entails.trans _ (sepExists_intro _ [])
  apply Entails.trans _ (sepExists_intro _ emp)
  have hrec : ∀ dst : BitVec 64, dst.toNat + 0 ≤ 2 ^ 64 → (ptsTo dst .full [] ∗ emp) ⊢ emp := by
    intro dst _
    rw [ptsTo_nil]
    sep_cancel
  refine Entails.trans ?_ (pure_intro_left ⟨rfl, hrec⟩)
  rw [ptsTo_nil]
  sep_cancel

theorem relocatable_ptsTo {sz : Nat} (bs : List (BitVec 8)) (hlen : bs.length = sz) :
    Relocatable sz (fun p => ptsTo p .full bs) := by
  intro ptr _
  apply Entails.trans _ (sepExists_intro _ bs)
  apply Entails.trans _ (sepExists_intro _ emp)
  have hrec : ∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 →
      (ptsTo dst .full bs ∗ emp) ⊢ ptsTo dst .full bs := by
    intro _ _
    sep_cancel
  refine Entails.trans ?_ (pure_intro_left ⟨hlen, hrec⟩)
  sep_cancel

theorem relocatable_ptsToU8 (v : BitVec 8) :
    Relocatable 1 (fun p => ptsToU8 p .full v) :=
  relocatable_ptsTo [v] rfl

theorem relocatable_ptsToU16 (v : BitVec 16) :
    Relocatable 2 (fun p => ptsToU16 p .full v) :=
  relocatable_ptsTo (leBytes16 v) rfl

theorem relocatable_ptsToU32 (v : BitVec 32) :
    Relocatable 4 (fun p => ptsToU32 p .full v) :=
  relocatable_ptsTo (leBytes32 v) rfl

theorem relocatable_ptsToU64 (v : BitVec 64) :
    Relocatable 8 (fun p => ptsToU64 p .full v) :=
  relocatable_ptsTo (leBytes64 v) rfl

theorem Relocatable.congr {sz : Nat} {P Q : BitVec 64 → SepProp}
    (hPQ : ∀ p, p.toNat + sz ≤ 2 ^ 64 → (P p ⊢ Q p) ∧ (Q p ⊢ P p))
    (hP : Relocatable sz P) :
    Relocatable sz Q := by
  intro ptr hptr
  refine Entails.trans (hPQ ptr hptr).2 (Entails.trans (hP ptr hptr) ?_)
  apply sepExists_elim; intro bs
  apply sepExists_elim; intro H
  apply pure_sepConj_elim_left; rintro ⟨hlen, hrec⟩
  apply Entails.trans _ (sepExists_intro _ bs)
  apply Entails.trans _ (sepExists_intro _ H)
  exact pure_intro_left ⟨hlen, fun dst hdst => Entails.trans (hrec dst hdst) (hPQ dst hdst).1⟩

theorem Relocatable.frame_const {sz : Nat} {P : BitVec 64 → SepProp} (R : SepProp)
    (hP : Relocatable sz P) :
    Relocatable sz (fun p => P p ∗ R) := by
  intro ptr hptr
  refine Entails.trans (sepConj_mono (hP ptr hptr) Entails.rfl) ?_
  rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro bs
  rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro H
  let φ := bs.length = sz ∧
    ∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ P dst
  refine Entails.trans (by sep_perm :
    ((⌜φ⌝ ∗ ptsTo ptr .full bs ∗ H) ∗ R) ⊢ ⌜φ⌝ ∗ (ptsTo ptr .full bs ∗ (H ∗ R))) ?_
  apply pure_sepConj_elim_left; rintro ⟨hlen, hrec⟩
  apply Entails.trans _ (sepExists_intro _ bs)
  apply Entails.trans _ (sepExists_intro _ (H ∗ R))
  refine pure_intro_left ⟨hlen, fun dst hdst => ?_⟩
  refine Entails.trans (by sep_perm : (ptsTo dst .full bs ∗ (H ∗ R)) ⊢ (ptsTo dst .full bs ∗ H) ∗ R) ?_
  exact sepConj_mono (hrec dst hdst) Entails.rfl

theorem Relocatable.pure_left {sz : Nat} {P : BitVec 64 → SepProp} (φ : Prop)
    (hP : φ → Relocatable sz P) :
    Relocatable sz (fun p => ⌜φ⌝ ∗ P p) := by
  intro ptr hptr
  apply pure_sepConj_elim_left; intro hφ
  refine Entails.trans (hP hφ ptr hptr) ?_
  apply sepExists_elim; intro bs
  apply sepExists_elim; intro H
  apply pure_sepConj_elim_left; rintro ⟨hlen, hrec⟩
  apply Entails.trans _ (sepExists_intro _ bs)
  apply Entails.trans _ (sepExists_intro _ H)
  exact pure_intro_left ⟨hlen, fun dst hdst =>
    Entails.trans (hrec dst hdst) (pure_intro_left hφ)⟩

theorem Relocatable.bound_left {sz : Nat} {P : BitVec 64 → SepProp}
    (hP : Relocatable sz P) :
    Relocatable sz (fun p => ⌜p.toNat + sz ≤ 2 ^ 64⌝ ∗ P p) := by
  intro ptr hptr
  apply pure_sepConj_elim_left; intro _
  refine Entails.trans (hP ptr hptr) ?_
  apply sepExists_elim; intro bs
  apply sepExists_elim; intro H
  apply pure_sepConj_elim_left; rintro ⟨hlen, hrec⟩
  apply Entails.trans _ (sepExists_intro _ bs)
  apply Entails.trans _ (sepExists_intro _ H)
  exact pure_intro_left ⟨hlen, fun dst hdst =>
    Entails.trans (hrec dst hdst) (pure_intro_left hdst)⟩

theorem Relocatable.sepExists {α : Type} {sz : Nat} {P : α → BitVec 64 → SepProp}
    (hP : ∀ x, Relocatable sz (P x)) :
    Relocatable sz (fun p => ∃ₛ x : α, P x p) := by
  intro ptr hptr
  apply sepExists_elim; intro x
  refine Entails.trans (hP x ptr hptr) ?_
  apply sepExists_elim; intro bs
  apply sepExists_elim; intro H
  apply pure_sepConj_elim_left; rintro ⟨hlen, hrec⟩
  apply Entails.trans _ (sepExists_intro _ bs)
  apply Entails.trans _ (sepExists_intro _ H)
  exact pure_intro_left ⟨hlen, fun dst hdst =>
    Entails.trans (hrec dst hdst) (sepExists_intro (fun y => P y dst) x)⟩

theorem Relocatable.seq {n1 n2 : Nat} {P1 P2 : BitVec 64 → SepProp}
    (h1 : Relocatable n1 P1) (h2 : Relocatable n2 P2) :
    Relocatable (n1 + n2) (fun p => P1 p ∗ P2 (p + BitVec.ofNat 64 n1)) := by
  intro ptr hptr
  have hp1 : ptr.toNat + n1 ≤ 2 ^ 64 := by omega
  have hp2 : (ptr + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := add_ofNat_bound hptr
  refine Entails.trans (sepConj_mono (h1 ptr hp1) (h2 (ptr + BitVec.ofNat 64 n1) hp2)) ?_
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bs1
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro H1
  rw [AtomSep.sepConj_comm]
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bs2
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro H2
  let φ1 := bs1.length = n1 ∧
    ∀ dst : BitVec 64, dst.toNat + n1 ≤ 2 ^ 64 → (ptsTo dst .full bs1 ∗ H1) ⊢ P1 dst
  let φ2 := bs2.length = n2 ∧
    ∀ dst : BitVec 64, dst.toNat + n2 ≤ 2 ^ 64 → (ptsTo dst .full bs2 ∗ H2) ⊢ P2 dst
  refine Entails.trans (by sep_perm :
    ((⌜φ2⌝ ∗ ptsTo (ptr + BitVec.ofNat 64 n1) .full bs2 ∗ H2) ∗
      (⌜φ1⌝ ∗ ptsTo ptr .full bs1 ∗ H1)) ⊢
    ⌜φ1⌝ ∗ ⌜φ2⌝ ∗
      ((ptsTo ptr .full bs1 ∗ ptsTo (ptr + BitVec.ofNat 64 n1) .full bs2) ∗ (H1 ∗ H2))) ?_
  apply pure_sepConj_elim_left; rintro ⟨hlen1, hrec1⟩
  apply pure_sepConj_elim_left; rintro ⟨hlen2, hrec2⟩
  have htot : bs1.length + bs2.length ≤ 2 ^ 64 := by omega
  have happ_ptr :
      (ptsTo ptr .full bs1 ∗ ptsTo (ptr + BitVec.ofNat 64 n1) .full bs2) =
        ptsTo ptr .full (bs1 ++ bs2) := by
    rw [ptsTo_append htot, hlen1]
  rw [happ_ptr]
  apply Entails.trans _ (sepExists_intro _ (bs1 ++ bs2))
  apply Entails.trans _ (sepExists_intro _ (H1 ∗ H2))
  refine pure_intro_left ⟨by simp [hlen1, hlen2], fun dst hdst => ?_⟩
  have happ_dst :
      ptsTo dst .full (bs1 ++ bs2) =
        (ptsTo dst .full bs1 ∗ ptsTo (dst + BitVec.ofNat 64 n1) .full bs2) := by
    rw [ptsTo_append htot, hlen1]
  rw [happ_dst]
  refine Entails.trans
    (by sep_perm : _ ⊢ (ptsTo dst .full bs1 ∗ H1) ∗ (ptsTo (dst + BitVec.ofNat 64 n1) .full bs2 ∗ H2))
    (sepConj_mono (hrec1 dst (by omega)) (hrec2 (dst + BitVec.ofNat 64 n1) (add_ofNat_bound hdst)))

/-! ## 2. SPQR Representation `Relocatable` Instances -/

theorem relocatable_pad (n : Nat) :
    Relocatable n (fun p => ∃ₛ pad : List (BitVec 8), ⌜pad.length = n⌝ ∗ ptsTo p .full pad) :=
  Relocatable.sepExists fun pad => Relocatable.pure_left _ fun hlen => relocatable_ptsTo pad hlen

theorem relocatable_vecHdr24 (w0 w1 w2 : BitVec 64) :
    Relocatable 24 (fun p =>
      ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) := by
  have h16 := Relocatable.seq (relocatable_ptsToU64 w0) (relocatable_ptsToU64 w1)
  have h24 := Relocatable.seq h16 (relocatable_ptsToU64 w2)
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h24
  · change ((ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1) ∗ ptsToU64 (p + 16#64) .full w2) ⊢ _
    sep_perm
  · change _ ⊢ ((ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1) ∗ ptsToU64 (p + 16#64) .full w2)
    sep_perm

theorem relocatable_spqrFlatVecOwn (block : BitVec 64 → Nat → SepProp)
    (elemSize elemAlign : Nat) (elemBytes : List (BitVec 8)) :
    Relocatable 24 (fun p => SpqrFlatVecOwn block elemSize elemAlign p .full elemBytes) := by
  unfold SpqrFlatVecOwn
  apply Relocatable.sepExists; intro cap
  apply Relocatable.sepExists; intro bufPtr
  let len := elemBytes.length / elemSize
  let R : SepProp :=
    if cap = 0 then emp
    else ptsTo bufPtr .full elemBytes ∗
      (if Dfrac.full = .full then
         ptsToUninit (bufPtr + BitVec.ofNat 64 (len * elemSize)) ((cap - len) * elemSize) ∗
         block bufPtr (cap * elemSize)
       else emp)
  let φ : Prop :=
    elemBytes.length = len * elemSize ∧
    len ≤ cap ∧ cap < 2 ^ 63 ∧ cap * elemSize < 2 ^ 63 ∧
    bufPtr ≠ 0#64 ∧ bufPtr.toNat % elemAlign = 0 ∧
    bufPtr.toNat + cap * elemSize ≤ 2 ^ 64
  have hcore : Relocatable 24 (fun p => ⌜p.toNat + 24 ≤ 2 ^ 64⌝ ∗ ⌜φ⌝ ∗
      ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (p + 8#64) .full bufPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 len)) ∗ R)) :=
    Relocatable.bound_left (Relocatable.pure_left φ fun _ =>
      Relocatable.frame_const R (relocatable_vecHdr24 (BitVec.ofNat 64 cap) bufPtr
        (BitVec.ofNat 64 len)))
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) hcore
  · apply pure_sepConj_elim_left; intro hp'
    apply pure_sepConj_elim_left; intro hrest
    refine Entails.trans ?_ (pure_intro_left ⟨hp', hrest⟩)
    dsimp only [R, len]
    sep_perm
  · dsimp only [R, len]
    apply pure_sepConj_elim_left; rintro ⟨hp', hrest⟩
    refine Entails.trans ?_ (pure_intro_left hp')
    refine Entails.trans ?_ (pure_intro_left hrest)
    sep_perm

theorem relocatable_spqrByteVecOwn (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) :
    Relocatable 24 (fun p => SpqrByteVecOwn block p .full bs) := by
  unfold SpqrByteVecOwn
  apply Relocatable.sepExists; intro cap
  apply Relocatable.sepExists; intro bufPtr
  let R : SepProp :=
    if cap = 0 then emp
    else ptsTo bufPtr .full bs ∗
      (if Dfrac.full = .full then
         ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
         block bufPtr cap
       else emp)
  let φ : Prop :=
    bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
    bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64
  have hcore : Relocatable 24 (fun p => ⌜p.toNat + 24 ≤ 2 ^ 64⌝ ∗ ⌜φ⌝ ∗
      ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (p + 8#64) .full bufPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length)) ∗ R)) :=
    Relocatable.bound_left (Relocatable.pure_left φ fun _ =>
      Relocatable.frame_const R (relocatable_vecHdr24 (BitVec.ofNat 64 cap) bufPtr
        (BitVec.ofNat 64 bs.length)))
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) hcore
  · apply pure_sepConj_elim_left; intro hp'
    apply pure_sepConj_elim_left; intro hrest
    refine Entails.trans ?_ (pure_intro_left ⟨hp', hrest⟩)
    dsimp only [R]
    sep_perm
  · dsimp only [R]
    apply pure_sepConj_elim_left; rintro ⟨hp', hrest⟩
    refine Entails.trans ?_ (pure_intro_left hp')
    refine Entails.trans ?_ (pure_intro_left hrest)
    sep_perm

theorem relocatable_authenticatorOwn (block : BitVec 64 → Nat → SepProp) (auth : Authenticator) :
    Relocatable 48 (fun p => AuthenticatorOwn block p .full auth) := by
  unfold AuthenticatorOwn
  exact Relocatable.bound_left
    (Relocatable.seq (relocatable_spqrByteVecOwn block auth.rootKey)
      (relocatable_spqrByteVecOwn block auth.macKey))

theorem relocatable_polySliceOwn (block : BitVec 64 → Nat → SepProp) :
    ∀ ps : List Poly, Relocatable (24 * ps.length) (fun p => PolySliceOwn block p .full ps)
  | [] => relocatable_emp
  | p0 :: ps => by
    have hseq := Relocatable.seq
      (relocatable_spqrFlatVecOwn block 2 2 (Defs.gf16ListLeBytes p0.coefficients))
      (relocatable_polySliceOwn block ps)
    have hlen : 24 + 24 * ps.length = 24 * (p0 :: ps).length := by simp [Nat.mul_succ, Nat.add_comm]
    rw [hlen] at hseq
    exact hseq

theorem relocatable_pointSliceOwn (block : BitVec 64 → Nat → SepProp) :
    ∀ ps : List Point, Relocatable (24 * ps.length) (fun p => PointSliceOwn block p .full ps)
  | [] => relocatable_emp
  | p0 :: ps => by
    have hseq := Relocatable.seq
      (relocatable_spqrFlatVecOwn block 2 2 (Defs.gf16ListLeBytes p0.value))
      (relocatable_pointSliceOwn block ps)
    have hlen : 24 + 24 * ps.length = 24 * (p0 :: ps).length := by simp [Nat.mul_succ, Nat.add_comm]
    rw [hlen] at hseq
    exact hseq

theorem relocatable_sortedSetSliceOwn (block : BitVec 64 → Nat → SepProp) :
    ∀ ss : List SortedSetPt,
      Relocatable (24 * ss.length) (fun p => SortedSetSliceOwn block p .full ss)
  | [] => relocatable_emp
  | s0 :: ss => by
    have hseq := Relocatable.seq
      (relocatable_spqrFlatVecOwn block 4 2 (Defs.ptListLeBytes s0.vec))
      (relocatable_sortedSetSliceOwn block ss)
    have hlen : 24 + 24 * ss.length = 24 * (s0 :: ss).length := by simp [Nat.mul_succ, Nat.add_comm]
    rw [hlen] at hseq
    exact hseq

theorem relocatable_polyEncoderOwn (block : BitVec 64 → Nat → SepProp) (enc : PolyEncoder) :
    Relocatable 0x190 (fun p => PolyEncoderOwn block p .full enc) := by
  cases hs : enc.s with
  | points pts =>
    have hbody : ∀ pad0 pad1 : List (BitVec 8), pad0.length = 4 → pad1.length = 4 → pts.length = 16 →
        Relocatable 0x190 (fun p =>
          ptsToU32 p .full 0#32 ∗
          ptsTo (p + 4#64) .full pad0 ∗
          PointSliceOwn block (p + 8#64) .full pts ∗
          ptsToU32 (p + 0x188#64) .full enc.idx ∗
          ptsTo (p + 0x18c#64) .full pad1) := by
      intro pad0 pad1 hp0 hp1 hpts
      have h8 := Relocatable.seq (relocatable_ptsToU32 0#32) (relocatable_ptsTo pad0 hp0)
      have hslice := relocatable_pointSliceOwn block pts
      rw [hpts] at hslice
      have h392 := Relocatable.seq h8 hslice
      have h396 := Relocatable.seq h392 (relocatable_ptsToU32 enc.idx)
      have h400 := Relocatable.seq h396 (relocatable_ptsTo pad1 hp1)
      refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h400
      · change ((((ptsToU32 p .full 0#32 ∗ ptsTo (p + 4#64) .full pad0) ∗
          PointSliceOwn block (p + 8#64) .full pts) ∗
          ptsToU32 (p + 0x188#64) .full enc.idx) ∗
          ptsTo (p + 0x18c#64) .full pad1) ⊢ _
        sep_perm
      · change _ ⊢ ((((ptsToU32 p .full 0#32 ∗ ptsTo (p + 4#64) .full pad0) ∗
          PointSliceOwn block (p + 8#64) .full pts) ∗
          ptsToU32 (p + 0x188#64) .full enc.idx) ∗
          ptsTo (p + 0x18c#64) .full pad1)
        sep_perm
    refine Relocatable.congr (fun p _ => ?_)
      (Relocatable.sepExists fun pad0 => Relocatable.sepExists fun pad1 =>
        Relocatable.bound_left (Relocatable.pure_left (pad0.length = 4 ∧ pad1.length = 4 ∧ pts.length = 16)
          fun ⟨hp0, hp1, hpts⟩ => hbody pad0 pad1 hp0 hp1 hpts))
    constructor
    · apply sepExists_elim; intro pad0
      apply sepExists_elim; intro pad1
      apply pure_sepConj_elim_left; intro hbnd
      apply pure_sepConj_elim_left; rintro ⟨hp0, hp1, hpts⟩
      unfold PolyEncoderOwn
      simp only [hs]
      apply Entails.trans _ (sepExists_intro _ pad0)
      apply Entails.trans _ (sepExists_intro _ pad1)
      refine Entails.trans ?_ (pure_intro_left ⟨hbnd, hp0, hp1⟩)
      refine Entails.trans (by sep_perm : _ ⊢
        ptsTo (p + 4#64) .full pad0 ∗ ptsToU32 (p + 0x188#64) .full enc.idx ∗
        ptsTo (p + 0x18c#64) .full pad1 ∗
        (ptsToU32 p .full 0#32 ∗ PointSliceOwn block (p + 8#64) .full pts)) ?_
      exact sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (pure_intro_left hpts)))
    · unfold PolyEncoderOwn
      simp only [hs]
      apply sepExists_elim; intro pad0
      apply sepExists_elim; intro pad1
      apply pure_sepConj_elim_left; rintro ⟨hbnd, hp0, hp1⟩
      refine Entails.trans (by sep_perm : _ ⊢ ⌜pts.length = 16⌝ ∗
        (ptsToU32 p .full 0#32 ∗ ptsTo (p + 4#64) .full pad0 ∗
          PointSliceOwn block (p + 8#64) .full pts ∗
          ptsToU32 (p + 0x188#64) .full enc.idx ∗ ptsTo (p + 0x18c#64) .full pad1)) ?_
      apply pure_sepConj_elim_left; intro hpts
      apply Entails.trans _ (sepExists_intro _ pad0)
      apply Entails.trans _ (sepExists_intro _ pad1)
      exact Entails.trans (pure_intro_left ⟨hp0, hp1, hpts⟩) (pure_intro_left hbnd)
  | polys polys =>
    have hbody : ∀ pad0 pad1 : List (BitVec 8), pad0.length = 4 → pad1.length = 4 → polys.length = 16 →
        Relocatable 0x190 (fun p =>
          ptsToU32 p .full 1#32 ∗
          ptsTo (p + 4#64) .full pad0 ∗
          PolySliceOwn block (p + 8#64) .full polys ∗
          ptsToU32 (p + 0x188#64) .full enc.idx ∗
          ptsTo (p + 0x18c#64) .full pad1) := by
      intro pad0 pad1 hp0 hp1 hpolys
      have h8 := Relocatable.seq (relocatable_ptsToU32 1#32) (relocatable_ptsTo pad0 hp0)
      have hslice := relocatable_polySliceOwn block polys
      rw [hpolys] at hslice
      have h392 := Relocatable.seq h8 hslice
      have h396 := Relocatable.seq h392 (relocatable_ptsToU32 enc.idx)
      have h400 := Relocatable.seq h396 (relocatable_ptsTo pad1 hp1)
      refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h400
      · change ((((ptsToU32 p .full 1#32 ∗ ptsTo (p + 4#64) .full pad0) ∗
          PolySliceOwn block (p + 8#64) .full polys) ∗
          ptsToU32 (p + 0x188#64) .full enc.idx) ∗
          ptsTo (p + 0x18c#64) .full pad1) ⊢ _
        sep_perm
      · change _ ⊢ ((((ptsToU32 p .full 1#32 ∗ ptsTo (p + 4#64) .full pad0) ∗
          PolySliceOwn block (p + 8#64) .full polys) ∗
          ptsToU32 (p + 0x188#64) .full enc.idx) ∗
          ptsTo (p + 0x18c#64) .full pad1)
        sep_perm
    refine Relocatable.congr (fun p _ => ?_)
      (Relocatable.sepExists fun pad0 => Relocatable.sepExists fun pad1 =>
        Relocatable.bound_left (Relocatable.pure_left (pad0.length = 4 ∧ pad1.length = 4 ∧ polys.length = 16)
          fun ⟨hp0, hp1, hpolys⟩ => hbody pad0 pad1 hp0 hp1 hpolys))
    constructor
    · apply sepExists_elim; intro pad0
      apply sepExists_elim; intro pad1
      apply pure_sepConj_elim_left; intro hbnd
      apply pure_sepConj_elim_left; rintro ⟨hp0, hp1, hpolys⟩
      unfold PolyEncoderOwn
      simp only [hs]
      apply Entails.trans _ (sepExists_intro _ pad0)
      apply Entails.trans _ (sepExists_intro _ pad1)
      refine Entails.trans ?_ (pure_intro_left ⟨hbnd, hp0, hp1⟩)
      refine Entails.trans (by sep_perm : _ ⊢
        ptsTo (p + 4#64) .full pad0 ∗ ptsToU32 (p + 0x188#64) .full enc.idx ∗
        ptsTo (p + 0x18c#64) .full pad1 ∗
        (ptsToU32 p .full 1#32 ∗ PolySliceOwn block (p + 8#64) .full polys)) ?_
      exact sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (pure_intro_left hpolys)))
    · unfold PolyEncoderOwn
      simp only [hs]
      apply sepExists_elim; intro pad0
      apply sepExists_elim; intro pad1
      apply pure_sepConj_elim_left; rintro ⟨hbnd, hp0, hp1⟩
      refine Entails.trans (by sep_perm : _ ⊢ ⌜polys.length = 16⌝ ∗
        (ptsToU32 p .full 1#32 ∗ ptsTo (p + 4#64) .full pad0 ∗
          PolySliceOwn block (p + 8#64) .full polys ∗
          ptsToU32 (p + 0x188#64) .full enc.idx ∗ ptsTo (p + 0x18c#64) .full pad1)) ?_
      apply pure_sepConj_elim_left; intro hpolys
      apply Entails.trans _ (sepExists_intro _ pad0)
      apply Entails.trans _ (sepExists_intro _ pad1)
      exact Entails.trans (pure_intro_left ⟨hp0, hp1, hpolys⟩) (pure_intro_left hbnd)

theorem relocatable_polyDecoderOwn (block : BitVec 64 → Nat → SepProp) (dec : PolyDecoder) :
    Relocatable 0x190 (fun p => PolyDecoderOwn block p .full dec) := by
  have hbody : ∀ pad : List (BitVec 8), dec.pts.length = 16 → dec.ptsNeeded < 2 ^ 64 → pad.length = 7 →
      Relocatable 0x190 (fun p =>
        SortedSetSliceOwn block p .full dec.pts ∗
        ptsToU64 (p + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
        ptsToU8 (p + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗
        ptsTo (p + 0x189#64) .full pad) := by
    intro pad hpts _ hpad
    have hslice := relocatable_sortedSetSliceOwn block dec.pts
    rw [hpts] at hslice
    have h392 := Relocatable.seq hslice (relocatable_ptsToU64 (BitVec.ofNat 64 dec.ptsNeeded))
    have h393 := Relocatable.seq h392 (relocatable_ptsToU8 (if dec.isComplete then 1#8 else 0#8))
    have h400 := Relocatable.seq h393 (relocatable_ptsTo pad hpad)
    refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h400
    · change (((SortedSetSliceOwn block p .full dec.pts ∗
        ptsToU64 (p + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded)) ∗
        ptsToU8 (p + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8)) ∗
        ptsTo (p + 0x189#64) .full pad) ⊢ _
      sep_perm
    · change _ ⊢ (((SortedSetSliceOwn block p .full dec.pts ∗
        ptsToU64 (p + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded)) ∗
        ptsToU8 (p + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8)) ∗
        ptsTo (p + 0x189#64) .full pad)
      sep_perm
  unfold PolyDecoderOwn
  refine Relocatable.congr (fun p _ => ?_)
    (Relocatable.sepExists fun pad =>
      Relocatable.bound_left (Relocatable.pure_left
        (dec.pts.length = 16 ∧ dec.ptsNeeded < 2 ^ 64 ∧ pad.length = 7)
        fun ⟨hpts, hneed, hpad⟩ => hbody pad hpts hneed hpad))
  constructor
  · apply sepExists_elim; intro pad
    apply pure_sepConj_elim_left; intro hbnd
    apply pure_sepConj_elim_left; rintro ⟨hpts, hneed, hpad⟩
    apply Entails.trans _ (sepExists_intro _ pad)
    exact pure_intro_left ⟨hbnd, hpts, hneed, hpad⟩
  · apply sepExists_elim; intro pad
    apply pure_sepConj_elim_left; rintro ⟨hbnd, hpts, hneed, hpad⟩
    apply Entails.trans _ (sepExists_intro _ pad)
    exact Entails.trans (pure_intro_left ⟨hpts, hneed, hpad⟩) (pure_intro_left hbnd)

/-! ## 3. 16-Byte NEON & 8-Byte Word Byte-Slice Splitting Helpers -/

theorem bytes_split_16 {bs : List (BitVec 8)} (h16 : 16 ≤ bs.length) :
    bs = leBytes128 (word128OfBytesLE bs 0) ++ bs.drop 16 := by
  rw [leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_append_drop]

theorem bytes_eq_leBytes64 {bs : List (BitVec 8)} (h8 : bs.length = 8) :
    bs = leBytes64 (word64OfBytesLE bs 0) := by
  have htake : bs.take 8 = bs := List.take_of_length_le (by omega)
  rw [leBytes64_word64OfBytesLE (by omega), List.drop_zero, htake]

theorem ptsTo_split_16 (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (h16 : 16 ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo addr dq bs =
      (ptsTo addr dq (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (addr + 16#64) dq (bs.drop 16)) := by
  conv_lhs => rw [bytes_split_16 h16]
  have hlen : (leBytes128 (word128OfBytesLE bs 0)).length + (bs.drop 16).length ≤ 2 ^ 64 := by
    simp only [AtomSep.Pure.leBytes128_length, List.length_drop]
    omega
  rw [ptsTo_append hlen]
  rfl

theorem ptsToUninit_split2 (base : BitVec 64) (n1 n2 : Nat) (h64 : n1 + n2 ≤ 2 ^ 64) :
    ptsToUninit base (n1 + n2) =
      (ptsToUninit base n1 ∗ ptsToUninit (base + BitVec.ofNat 64 n1) n2) := by
  have h3 := AtomSep.ptsToUninit_split_three (base := base) (totalLen := n1 + n2)
    (off := 0) (width := n1) (by omega) h64
  simpa using h3

theorem probe_zero_to_uninit (spBase : BitVec 64) :
    (ptsTo spBase .full (leBytes64 0#64) ∗ ptsToUninit (spBase + 8#64) 0x188) ⊢
      |==> ptsToUninit spBase 0x190 := by
  have h1 : ptsTo spBase .full (leBytes64 0#64) ⊢ |==> ptsToUninit spBase 8 :=
    AtomSep.ptsTo_uninit_of_full spBase (leBytes64 0#64)
  have h2 : (ptsTo spBase .full (leBytes64 0#64) ∗ ptsToUninit (spBase + 8#64) 0x188) ⊢
      |==> (ptsToUninit spBase 8 ∗ ptsToUninit (spBase + 8#64) 0x188) :=
    Entails.trans (sepConj_mono h1 Entails.rfl) (AtomSep.bupd_frame_r _ _)
  rw [← ptsToUninit_split2 spBase 8 0x188 (by decide)] at h2
  exact h2

theorem reaches_exists_elim_left {α : Type} {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {Φ : α → SepProp} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x : α, Reaches onExit pc (Φ x ∗ rest) post) :
    Reaches onExit pc ((∃ₛ x : α, Φ x) ∗ rest) post := by
  rw [AtomSep.sepExists_sepConj_left]
  exact Reaches.exists_left hk

theorem reaches_reloc_5th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {sz : Nat} {P : BitVec 64 → SepProp} {ptr : BitVec 64}
    {A B C D rest : SepProp} {post : BitVec 64 → SepProp}
    (hrel : Relocatable sz P) (hbnd : ptr.toNat + sz ≤ 2 ^ 64)
    (hk : ∀ (bs : List (BitVec 8)) (H : SepProp),
      bs.length = sz →
      (∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ P dst) →
      Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ ptsTo ptr .full bs ∗ H ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ P ptr ∗ rest) post := by
  have hstep : (A ∗ B ∗ C ∗ D ∗ P ptr ∗ rest) ⊢
      ((∃ₛ (bs : List (BitVec 8)) (H : SepProp),
          ⌜bs.length = sz ∧
            (∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ P dst)⌝ ∗
          ptsTo ptr .full bs ∗ H) ∗
        (A ∗ B ∗ C ∗ D ∗ rest)) := by
    refine Entails.trans (by sep_perm : (A ∗ B ∗ C ∗ D ∗ P ptr ∗ rest) ⊢ P ptr ∗ (A ∗ B ∗ C ∗ D ∗ rest)) ?_
    exact sepConj_mono (hrel ptr hbnd) Entails.rfl
  refine Reaches.mono_pre hstep ?_
  apply reaches_exists_elim_left; intro bs
  apply reaches_exists_elim_left; intro H
  let φ := bs.length = sz ∧
    ∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ P dst
  refine Reaches.mono_pre
    (by sep_perm : ((⌜φ⌝ ∗ ptsTo ptr .full bs ∗ H) ∗ (A ∗ B ∗ C ∗ D ∗ rest)) ⊢
      ⌜φ⌝ ∗ (A ∗ B ∗ C ∗ D ∗ ptsTo ptr .full bs ∗ H ∗ rest)) ?_
  exact Reaches.pure_left fun ⟨hlen, hrec⟩ => hk bs H hlen hrec

theorem bytes_56_eq {bs : List (BitVec 8)} (h : bs.length = 56) :
    bs = leBytes128 (word128OfBytesLE bs 0) ++
         (leBytes128 (word128OfBytesLE bs 16) ++
          (leBytes128 (word128OfBytesLE bs 32) ++
           leBytes64 (word64OfBytesLE bs 48))) := by
  rw [leBytes128_word128OfBytesLE (by omega), leBytes128_word128OfBytesLE (by omega),
      leBytes128_word128OfBytesLE (by omega), leBytes64_word64OfBytesLE (by omega)]
  have h3 : (bs.drop 32).take 16 ++ (bs.drop 48).take 8 = (bs.drop 32).take 24 := by
    rw [show bs.drop 48 = (bs.drop 32).drop 16 by rw [List.drop_drop], ← List.take_add]
  have h2 : (bs.drop 16).take 16 ++ (bs.drop 32).take 24 = (bs.drop 16).take 40 := by
    rw [show bs.drop 32 = (bs.drop 16).drop 16 by rw [List.drop_drop], ← List.take_add]
  have h1 : (bs.drop 0).take 16 ++ (bs.drop 16).take 40 = bs.take 56 := by
    rw [List.drop_zero, ← List.take_add]
  rw [h3, h2, h1, List.take_of_length_le (by omega)]

theorem bytes_80_eq {bs : List (BitVec 8)} (h : bs.length = 80) :
    bs = leBytes128 (word128OfBytesLE bs 0) ++
         (leBytes128 (word128OfBytesLE bs 16) ++
          (leBytes128 (word128OfBytesLE bs 32) ++
           (leBytes128 (word128OfBytesLE bs 48) ++
            leBytes128 (word128OfBytesLE bs 64)))) := by
  rw [leBytes128_word128OfBytesLE (by omega), leBytes128_word128OfBytesLE (by omega),
      leBytes128_word128OfBytesLE (by omega), leBytes128_word128OfBytesLE (by omega),
      leBytes128_word128OfBytesLE (by omega)]
  have h4 : (bs.drop 48).take 16 ++ (bs.drop 64).take 16 = (bs.drop 48).take 32 := by
    rw [show bs.drop 64 = (bs.drop 48).drop 16 by rw [List.drop_drop], ← List.take_add]
  have h3 : (bs.drop 32).take 16 ++ (bs.drop 48).take 32 = (bs.drop 32).take 48 := by
    rw [show bs.drop 48 = (bs.drop 32).drop 16 by rw [List.drop_drop], ← List.take_add]
  have h2 : (bs.drop 16).take 16 ++ (bs.drop 32).take 48 = (bs.drop 16).take 64 := by
    rw [show bs.drop 32 = (bs.drop 16).drop 16 by rw [List.drop_drop], ← List.take_add]
  have h1 : (bs.drop 0).take 16 ++ (bs.drop 16).take 64 = bs.take 80 := by
    rw [List.drop_zero, ← List.take_add]
  rw [h4, h3, h2, h1, List.take_of_length_le (by omega)]

theorem bytes_104_eq {bs : List (BitVec 8)} (h : bs.length = 104) :
    bs = leBytes128 (word128OfBytesLE bs 0) ++
         (leBytes128 (word128OfBytesLE bs 16) ++
          (leBytes128 (word128OfBytesLE bs 32) ++
           (leBytes128 (word128OfBytesLE bs 48) ++
            (leBytes128 (word128OfBytesLE bs 64) ++
             (leBytes128 (word128OfBytesLE bs 80) ++
              leBytes64 (word64OfBytesLE bs 96)))))) := by
  rw [leBytes128_word128OfBytesLE (by omega), leBytes128_word128OfBytesLE (by omega),
      leBytes128_word128OfBytesLE (by omega), leBytes128_word128OfBytesLE (by omega),
      leBytes128_word128OfBytesLE (by omega), leBytes128_word128OfBytesLE (by omega),
      leBytes64_word64OfBytesLE (by omega)]
  have h6 : (bs.drop 80).take 16 ++ (bs.drop 96).take 8 = (bs.drop 80).take 24 := by
    rw [show bs.drop 96 = (bs.drop 80).drop 16 by rw [List.drop_drop], ← List.take_add]
  have h5 : (bs.drop 64).take 16 ++ (bs.drop 80).take 24 = (bs.drop 64).take 40 := by
    rw [show bs.drop 80 = (bs.drop 64).drop 16 by rw [List.drop_drop], ← List.take_add]
  have h4 : (bs.drop 48).take 16 ++ (bs.drop 64).take 40 = (bs.drop 48).take 56 := by
    rw [show bs.drop 64 = (bs.drop 48).drop 16 by rw [List.drop_drop], ← List.take_add]
  have h3 : (bs.drop 32).take 16 ++ (bs.drop 48).take 56 = (bs.drop 32).take 72 := by
    rw [show bs.drop 48 = (bs.drop 32).drop 16 by rw [List.drop_drop], ← List.take_add]
  have h2 : (bs.drop 16).take 16 ++ (bs.drop 32).take 72 = (bs.drop 16).take 88 := by
    rw [show bs.drop 32 = (bs.drop 16).drop 16 by rw [List.drop_drop], ← List.take_add]
  have h1 : (bs.drop 0).take 16 ++ (bs.drop 16).take 88 = bs.take 104 := by
    rw [List.drop_zero, ← List.take_add]
  rw [h6, h5, h4, h3, h2, h1, List.take_of_length_le (by omega)]

theorem bytes_128_eq {bs : List (BitVec 8)} (h : bs.length = 128) :
    bs = leBytes128 (word128OfBytesLE bs 0) ++
         (leBytes128 (word128OfBytesLE bs 16) ++
          (leBytes128 (word128OfBytesLE bs 32) ++
           (leBytes128 (word128OfBytesLE bs 48) ++
            (leBytes128 (word128OfBytesLE bs 64) ++
             (leBytes128 (word128OfBytesLE bs 80) ++
              (leBytes128 (word128OfBytesLE bs 96) ++
               leBytes128 (word128OfBytesLE bs 112))))))) := by
  rw [leBytes128_word128OfBytesLE (by omega), leBytes128_word128OfBytesLE (by omega),
      leBytes128_word128OfBytesLE (by omega), leBytes128_word128OfBytesLE (by omega),
      leBytes128_word128OfBytesLE (by omega), leBytes128_word128OfBytesLE (by omega),
      leBytes128_word128OfBytesLE (by omega), leBytes128_word128OfBytesLE (by omega)]
  have h7 : (bs.drop 96).take 16 ++ (bs.drop 112).take 16 = (bs.drop 96).take 32 := by
    rw [show bs.drop 112 = (bs.drop 96).drop 16 by rw [List.drop_drop], ← List.take_add]
  have h6 : (bs.drop 80).take 16 ++ (bs.drop 96).take 32 = (bs.drop 80).take 48 := by
    rw [show bs.drop 96 = (bs.drop 80).drop 16 by rw [List.drop_drop], ← List.take_add]
  have h5 : (bs.drop 64).take 16 ++ (bs.drop 80).take 48 = (bs.drop 64).take 64 := by
    rw [show bs.drop 80 = (bs.drop 64).drop 16 by rw [List.drop_drop], ← List.take_add]
  have h4 : (bs.drop 48).take 16 ++ (bs.drop 64).take 64 = (bs.drop 48).take 80 := by
    rw [show bs.drop 64 = (bs.drop 48).drop 16 by rw [List.drop_drop], ← List.take_add]
  have h3 : (bs.drop 32).take 16 ++ (bs.drop 48).take 80 = (bs.drop 32).take 96 := by
    rw [show bs.drop 48 = (bs.drop 32).drop 16 by rw [List.drop_drop], ← List.take_add]
  have h2 : (bs.drop 16).take 16 ++ (bs.drop 32).take 96 = (bs.drop 16).take 112 := by
    rw [show bs.drop 32 = (bs.drop 16).drop 16 by rw [List.drop_drop], ← List.take_add]
  have h1 : (bs.drop 0).take 16 ++ (bs.drop 16).take 112 = bs.take 128 := by
    rw [List.drop_zero, ← List.take_add]
  rw [h7, h6, h5, h4, h3, h2, h1, List.take_of_length_le (by omega)]

theorem ptsTo_56_split (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 56) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (p + 48#64) .full (leBytes64 (word64OfBytesLE bs 48))) := by
  conv_lhs => rw [bytes_56_eq h]
  rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [AtomSep.Pure.leBytes128_length, BitVec.add_assoc]
  rfl

theorem ptsTo_80_split (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 80) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE bs 64))) := by
  conv_lhs => rw [bytes_80_eq h]
  rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [AtomSep.Pure.leBytes128_length, BitVec.add_assoc]
  rfl

theorem ptsTo_104_split (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 104) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE bs 64)) ∗
       ptsTo (p + 80#64) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
       ptsTo (p + 96#64) .full (leBytes64 (word64OfBytesLE bs 96))) := by
  conv_lhs => rw [bytes_104_eq h]
  rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp),
      ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [AtomSep.Pure.leBytes128_length, BitVec.add_assoc]
  rfl

theorem ptsTo_128_split (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 128) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE bs 64)) ∗
       ptsTo (p + 80#64) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
       ptsTo (p + 96#64) .full (leBytes128 (word128OfBytesLE bs 96)) ∗
       ptsTo (p + 112#64) .full (leBytes128 (word128OfBytesLE bs 112))) := by
  conv_lhs => rw [bytes_128_eq h]
  rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp),
      ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp),
      ptsTo_append (by simp)]
  simp only [AtomSep.Pure.leBytes128_length, BitVec.add_assoc]
  rfl

theorem reaches_reloc_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {sz : Nat} {P : BitVec 64 → SepProp} {ptr : BitVec 64}
    {A B C rest : SepProp} {post : BitVec 64 → SepProp}
    (hrel : Relocatable sz P) (hbnd : ptr.toNat + sz ≤ 2 ^ 64)
    (hk : ∀ (bs : List (BitVec 8)) (H : SepProp),
      bs.length = sz →
      (∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ P dst) →
      Reaches onExit pc (A ∗ B ∗ C ∗ ptsTo ptr .full bs ∗ H ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ P ptr ∗ rest) post := by
  have hstep : (A ∗ B ∗ C ∗ P ptr ∗ rest) ⊢ (emp ∗ A ∗ B ∗ C ∗ P ptr ∗ rest) := by sep_cancel
  refine Reaches.mono_pre hstep ?_
  refine reaches_reloc_5th hrel hbnd fun bs H hlen hrec => ?_
  have hdrop : (emp ∗ A ∗ B ∗ C ∗ ptsTo ptr .full bs ∗ H ∗ rest) ⊢
      (A ∗ B ∗ C ∗ ptsTo ptr .full bs ∗ H ∗ rest) := by sep_cancel
  exact Reaches.mono_pre hdrop (hk bs H hlen hrec)

theorem ptsTo_56_split_add (b o : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 56) :
    ptsTo (b + o) .full bs =
      (ptsTo (b + o) .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (b + (o + 16#64)) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (b + (o + 32#64)) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (b + (o + 48#64)) .full (leBytes64 (word64OfBytesLE bs 48))) := by
  rw [ptsTo_56_split (b + o) h]; simp only [BitVec.add_assoc]

theorem ptsTo_80_split_add (b o : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 80) :
    ptsTo (b + o) .full bs =
      (ptsTo (b + o) .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (b + (o + 16#64)) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (b + (o + 32#64)) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (b + (o + 48#64)) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (b + (o + 64#64)) .full (leBytes128 (word128OfBytesLE bs 64))) := by
  rw [ptsTo_80_split (b + o) h]; simp only [BitVec.add_assoc]

theorem ptsTo_104_split_add (b o : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 104) :
    ptsTo (b + o) .full bs =
      (ptsTo (b + o) .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (b + (o + 16#64)) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (b + (o + 32#64)) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (b + (o + 48#64)) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (b + (o + 64#64)) .full (leBytes128 (word128OfBytesLE bs 64)) ∗
       ptsTo (b + (o + 80#64)) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
       ptsTo (b + (o + 96#64)) .full (leBytes64 (word64OfBytesLE bs 96))) := by
  rw [ptsTo_104_split (b + o) h]; simp only [BitVec.add_assoc]

theorem ptsTo_128_split_add (b o : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 128) :
    ptsTo (b + o) .full bs =
      (ptsTo (b + o) .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (b + (o + 16#64)) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (b + (o + 32#64)) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (b + (o + 48#64)) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (b + (o + 64#64)) .full (leBytes128 (word128OfBytesLE bs 64)) ∗
       ptsTo (b + (o + 80#64)) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
       ptsTo (b + (o + 96#64)) .full (leBytes128 (word128OfBytesLE bs 96)) ∗
       ptsTo (b + (o + 112#64)) .full (leBytes128 (word128OfBytesLE bs 112))) := by
  rw [ptsTo_128_split (b + o) h]; simp only [BitVec.add_assoc]

end LibsignalBinary.Proofs.Spqr.RelocOwn
