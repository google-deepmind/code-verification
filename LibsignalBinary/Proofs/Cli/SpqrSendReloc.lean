/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import

/-!
# Relocatable Struct Ownership & NEON Splitters (`LibsignalBinary.Proofs.Cli.SpqrSendReloc`)

Compositional separation-logic relocation combinators (`Relocatable sz P`), `StatesBodyOwn` tag/body
splitting, and 16-byte / 8-byte `ptsTo` splitting lemmas for Rust by-value stack moves (`memcpy` and
NEON `ldp q, q` / `stp q, q`) inside `spqr::send::<Coins>` ([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendReloc

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Entails Dfrac Reaches ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit emp
  ptsTo_append ptsTo_nil sepConj_mono sepExists_intro sepExists_elim
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open Carbon.Pure (leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE)
open CryptoVerification.LibsignalSpqrV1 (
  GF16 Pt Poly Point SortedSetPt PolyEncoder PolyDecoder Authenticator
  Chunk ChainParamsPB ChainPB VersionNegotiationPB Chain EpochSecret
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own OptVecU8Own
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrFlatVecOwn SpqrByteVecOwn SpqrOptByteVecOwn AuthenticatorOwn
  gf16ListLeBytes ptListLeBytes PolySliceOwn PointSliceOwn SortedSetSliceOwn
  PolyEncoderOwn PolyDecoderOwn ChunkOwn VecDequeChainEpochOwn
  OptChainParamsPBOwn ChainOwn ChainPBOwn OptChainPBOwn
  VersionNegotiationPBOwn OptVersionNegotiationPBOwn EpochSecretOwn
)

private theorem pure_intro_left {φ : Prop} {P : SepProp} (hφ : φ) : P ⊢ ⌜φ⌝ ∗ P :=
  pure_sepConj_intro_left hφ Entails.rfl
/-! ## 1. `Relocatable` Combinator & Structural Closure Laws -/
/-- `Relocatable sz P` witnesses that at any valid `ptr` (`ptr.toNat + sz ≤ 2 ^ 64`), `P ptr`
decomposes into a flat `sz`-byte stack slice `ptsTo ptr .full bs` plus pointer-independent heap
ownership `H` that reconstructs `P dst` at any `dst` (`dst.toNat + sz ≤ 2 ^ 64`). -/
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
    intro _ _; rw [ptsTo_nil]; sep_cancel
  refine Entails.trans ?_ (pure_intro_left ⟨rfl, hrec⟩)
  rw [ptsTo_nil]; sep_cancel
theorem relocatable_ptsTo {sz : Nat} (bs : List (BitVec 8)) (hlen : bs.length = sz) :
    Relocatable sz (fun p => ptsTo p .full bs) := by
  intro ptr _
  apply Entails.trans _ (sepExists_intro _ bs)
  apply Entails.trans _ (sepExists_intro _ emp)
  have hrec : ∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 →
      (ptsTo dst .full bs ∗ emp) ⊢ ptsTo dst .full bs := by
    intro _ _; sep_cancel
  refine Entails.trans ?_ (pure_intro_left ⟨hlen, hrec⟩)
  sep_cancel
theorem relocatable_ptsToU8 (v : BitVec 8) : Relocatable 1 (fun p => ptsToU8 p .full v) :=
  relocatable_ptsTo [v] rfl
theorem relocatable_ptsToU16 (v : BitVec 16) : Relocatable 2 (fun p => ptsToU16 p .full v) :=
  relocatable_ptsTo (leBytes16 v) rfl
theorem relocatable_ptsToU32 (v : BitVec 32) : Relocatable 4 (fun p => ptsToU32 p .full v) :=
  relocatable_ptsTo (leBytes32 v) rfl
theorem relocatable_ptsToU64 (v : BitVec 64) : Relocatable 8 (fun p => ptsToU64 p .full v) :=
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
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro bs
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro H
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
  exact pure_intro_left ⟨hlen, fun dst hdst => Entails.trans (hrec dst hdst) (pure_intro_left hφ)⟩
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
  exact pure_intro_left ⟨hlen, fun dst hdst => Entails.trans (hrec dst hdst) (pure_intro_left hdst)⟩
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
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro bs1
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro H1
  rw [Carbon.sepConj_comm]
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro bs2
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro H2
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
/-! ## 2. Core SPQR Representation `Relocatable` Instances -/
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
    dsimp only [R, len]; sep_perm
  · dsimp only [R, len]
    apply pure_sepConj_elim_left; rintro ⟨hp', hrest⟩
    refine Entails.trans ?_ (pure_intro_left hp')
    refine Entails.trans ?_ (pure_intro_left hrest)
    sep_perm
theorem relocatable_spqrByteVecOwn (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) :
    Relocatable 24 (fun p => SpqrByteVecOwn block p .full bs) := by
  unfold SpqrByteVecOwn RustVecU8Own
  apply Relocatable.sepExists; intro cap
  apply Relocatable.sepExists; intro bufPtr
  let R : SepProp :=
    if cap = 0 then emp
    else ptsTo bufPtr .full bs ∗
      (if Dfrac.full = .full then
         ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
         block bufPtr cap
       else emp)
  let φ : Prop := bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64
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
    dsimp only [R]; sep_perm
  · dsimp only [R]
    apply pure_sepConj_elim_left; rintro ⟨hp', hrest⟩
    refine Entails.trans ?_ (pure_intro_left hp')
    refine Entails.trans ?_ (pure_intro_left hrest)
    sep_perm
theorem relocatable_spqrOptByteVecOwn (block : BitVec 64 → Nat → SepProp)
    (opt : Option (List (BitVec 8))) :
    Relocatable 24 (fun p => SpqrOptByteVecOwn block p .full opt) := by
  cases opt with
  | some bs => exact relocatable_spqrByteVecOwn block bs
  | none =>
    unfold SpqrOptByteVecOwn OptVecU8Own
    refine Relocatable.congr (fun p _ => ?_)
      (Relocatable.sepExists fun tail => Relocatable.bound_left
        (Relocatable.pure_left (tail.length = 16) fun ht =>
          Relocatable.seq (relocatable_ptsToU64 vecNoneNicheWord) (relocatable_ptsTo tail ht)))
    constructor
    · apply sepExists_elim; intro tail
      apply pure_sepConj_elim_left; intro hb
      apply pure_sepConj_elim_left; intro ht
      apply Entails.trans _ (sepExists_intro _ tail)
      exact pure_intro_left ⟨hb, ht⟩
    · apply sepExists_elim; intro tail
      apply pure_sepConj_elim_left; rintro ⟨hb, ht⟩
      apply Entails.trans _ (sepExists_intro _ tail)
      exact Entails.trans (pure_intro_left ht) (pure_intro_left hb)
theorem relocatable_authenticatorOwn (block : BitVec 64 → Nat → SepProp) (auth : Authenticator) :
    Relocatable 48 (fun p => AuthenticatorOwn block p .full auth) := by
  unfold AuthenticatorOwn
  exact Relocatable.bound_left
    (Relocatable.seq (relocatable_spqrByteVecOwn block auth.rootKey)
      (relocatable_spqrByteVecOwn block auth.macKey))
theorem relocatable_chunkOwn (c : Chunk) :
    Relocatable 34 (fun p => ChunkOwn p .full c) := by
  unfold ChunkOwn
  have hlen : c.data.toList.length = 32 := c.data.toList_length
  exact Relocatable.bound_left
    (Relocatable.seq (relocatable_ptsTo c.data.toList hlen) (relocatable_ptsToU16 c.index))
theorem relocatable_epochSecretOwn (block : BitVec 64 → Nat → SepProp) (es : EpochSecret) :
    Relocatable 32 (fun p => EpochSecretOwn block p .full es) := by
  unfold EpochSecretOwn
  exact Relocatable.bound_left
    (Relocatable.seq (relocatable_spqrByteVecOwn block es.secret) (relocatable_ptsToU64 es.epoch))
theorem relocatable_polySliceOwn (block : BitVec 64 → Nat → SepProp) :
    ∀ ps : List Poly, Relocatable (24 * ps.length) (fun p => PolySliceOwn block p .full ps)
  | [] => relocatable_emp
  | p0 :: ps => by
    have hseq := Relocatable.seq
      (relocatable_spqrFlatVecOwn block 2 2 (gf16ListLeBytes p0.coefficients))
      (relocatable_polySliceOwn block ps)
    have hlen : 24 + 24 * ps.length = 24 * (p0 :: ps).length := by simp [Nat.mul_succ, Nat.add_comm]
    rw [hlen] at hseq; exact hseq
theorem relocatable_pointSliceOwn (block : BitVec 64 → Nat → SepProp) :
    ∀ ps : List Point, Relocatable (24 * ps.length) (fun p => PointSliceOwn block p .full ps)
  | [] => relocatable_emp
  | p0 :: ps => by
    have hseq := Relocatable.seq
      (relocatable_spqrFlatVecOwn block 2 2 (gf16ListLeBytes p0.value))
      (relocatable_pointSliceOwn block ps)
    have hlen : 24 + 24 * ps.length = 24 * (p0 :: ps).length := by simp [Nat.mul_succ, Nat.add_comm]
    rw [hlen] at hseq; exact hseq

theorem relocatable_sortedSetSliceOwn (block : BitVec 64 → Nat → SepProp) :
    ∀ ss : List SortedSetPt,
      Relocatable (24 * ss.length) (fun p => SortedSetSliceOwn block p .full ss)
  | [] => relocatable_emp
  | s0 :: ss => by
    have hseq := Relocatable.seq
      (relocatable_spqrFlatVecOwn block 4 2 (ptListLeBytes s0.vec))
      (relocatable_sortedSetSliceOwn block ss)
    have hlen : 24 + 24 * ss.length = 24 * (s0 :: ss).length := by simp [Nat.mul_succ, Nat.add_comm]
    rw [hlen] at hseq; exact hseq

theorem relocatable_polyEncoderOwn (block : BitVec 64 → Nat → SepProp) (enc : PolyEncoder) :
    Relocatable 0x190 (fun p => PolyEncoderOwn block p .full enc) := by
  cases hs : enc.s with
  | points pts =>
    have hbody : ∀ pad0 pad1 : List (BitVec 8), pad0.length = 4 → pad1.length = 4 → pts.length = 16 →
        Relocatable 0x190 (fun p =>
          ptsToU32 p .full 0#32 ∗ ptsTo (p + 4#64) .full pad0 ∗
          PointSliceOwn block (p + 8#64) .full pts ∗
          ptsToU32 (p + 0x188#64) .full enc.idx ∗ ptsTo (p + 0x18c#64) .full pad1) := by
      intro pad0 pad1 hp0 hp1 hpts
      have h8 := Relocatable.seq (relocatable_ptsToU32 0#32) (relocatable_ptsTo pad0 hp0)
      have hslice := relocatable_pointSliceOwn block pts; rw [hpts] at hslice
      have h400 := Relocatable.seq (Relocatable.seq (Relocatable.seq h8 hslice)
        (relocatable_ptsToU32 enc.idx)) (relocatable_ptsTo pad1 hp1)
      refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h400
      · change ((((ptsToU32 p .full 0#32 ∗ ptsTo (p + 4#64) .full pad0) ∗
          PointSliceOwn block (p + 8#64) .full pts) ∗ ptsToU32 (p + 0x188#64) .full enc.idx) ∗
          ptsTo (p + 0x18c#64) .full pad1) ⊢ _; sep_perm
      · change _ ⊢ ((((ptsToU32 p .full 0#32 ∗ ptsTo (p + 4#64) .full pad0) ∗
          PointSliceOwn block (p + 8#64) .full pts) ∗ ptsToU32 (p + 0x188#64) .full enc.idx) ∗
          ptsTo (p + 0x18c#64) .full pad1); sep_perm
    refine Relocatable.congr (fun p _ => ?_)
      (Relocatable.sepExists fun pad0 => Relocatable.sepExists fun pad1 =>
        Relocatable.bound_left (Relocatable.pure_left (pad0.length = 4 ∧ pad1.length = 4 ∧ pts.length = 16)
          fun ⟨hp0, hp1, hpts⟩ => hbody pad0 pad1 hp0 hp1 hpts))
    constructor
    · apply sepExists_elim; intro pad0; apply sepExists_elim; intro pad1
      apply pure_sepConj_elim_left; intro hbnd; apply pure_sepConj_elim_left; rintro ⟨hp0, hp1, hpts⟩
      unfold PolyEncoderOwn; simp only [hs]
      apply Entails.trans _ (sepExists_intro _ pad0); apply Entails.trans _ (sepExists_intro _ pad1)
      refine Entails.trans ?_ (pure_intro_left ⟨hbnd, hp0, hp1⟩)
      refine Entails.trans (by sep_perm : _ ⊢
        ptsTo (p + 4#64) .full pad0 ∗ ptsToU32 (p + 0x188#64) .full enc.idx ∗
        ptsTo (p + 0x18c#64) .full pad1 ∗
        (ptsToU32 p .full 0#32 ∗ PointSliceOwn block (p + 8#64) .full pts)) ?_
      exact sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (pure_intro_left hpts)))
    · unfold PolyEncoderOwn; simp only [hs]
      apply sepExists_elim; intro pad0; apply sepExists_elim; intro pad1
      apply pure_sepConj_elim_left; rintro ⟨hbnd, hp0, hp1⟩
      refine Entails.trans (by sep_perm : _ ⊢ ⌜pts.length = 16⌝ ∗
        (ptsToU32 p .full 0#32 ∗ ptsTo (p + 4#64) .full pad0 ∗
          PointSliceOwn block (p + 8#64) .full pts ∗
          ptsToU32 (p + 0x188#64) .full enc.idx ∗ ptsTo (p + 0x18c#64) .full pad1)) ?_
      apply pure_sepConj_elim_left; intro hpts
      apply Entails.trans _ (sepExists_intro _ pad0); apply Entails.trans _ (sepExists_intro _ pad1)
      exact Entails.trans (pure_intro_left ⟨hp0, hp1, hpts⟩) (pure_intro_left hbnd)
  | polys polys =>
    have hbody : ∀ pad0 pad1 : List (BitVec 8), pad0.length = 4 → pad1.length = 4 → polys.length = 16 →
        Relocatable 0x190 (fun p =>
          ptsToU32 p .full 1#32 ∗ ptsTo (p + 4#64) .full pad0 ∗
          PolySliceOwn block (p + 8#64) .full polys ∗
          ptsToU32 (p + 0x188#64) .full enc.idx ∗ ptsTo (p + 0x18c#64) .full pad1) := by
      intro pad0 pad1 hp0 hp1 hpolys
      have h8 := Relocatable.seq (relocatable_ptsToU32 1#32) (relocatable_ptsTo pad0 hp0)
      have hslice := relocatable_polySliceOwn block polys; rw [hpolys] at hslice
      have h400 := Relocatable.seq (Relocatable.seq (Relocatable.seq h8 hslice)
        (relocatable_ptsToU32 enc.idx)) (relocatable_ptsTo pad1 hp1)
      refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h400
      · change ((((ptsToU32 p .full 1#32 ∗ ptsTo (p + 4#64) .full pad0) ∗
          PolySliceOwn block (p + 8#64) .full polys) ∗ ptsToU32 (p + 0x188#64) .full enc.idx) ∗
          ptsTo (p + 0x18c#64) .full pad1) ⊢ _; sep_perm
      · change _ ⊢ ((((ptsToU32 p .full 1#32 ∗ ptsTo (p + 4#64) .full pad0) ∗
          PolySliceOwn block (p + 8#64) .full polys) ∗ ptsToU32 (p + 0x188#64) .full enc.idx) ∗
          ptsTo (p + 0x18c#64) .full pad1); sep_perm
    refine Relocatable.congr (fun p _ => ?_)
      (Relocatable.sepExists fun pad0 => Relocatable.sepExists fun pad1 =>
        Relocatable.bound_left (Relocatable.pure_left (pad0.length = 4 ∧ pad1.length = 4 ∧ polys.length = 16)
          fun ⟨hp0, hp1, hpolys⟩ => hbody pad0 pad1 hp0 hp1 hpolys))
    constructor
    · apply sepExists_elim; intro pad0; apply sepExists_elim; intro pad1
      apply pure_sepConj_elim_left; intro hbnd; apply pure_sepConj_elim_left; rintro ⟨hp0, hp1, hpolys⟩
      unfold PolyEncoderOwn; simp only [hs]
      apply Entails.trans _ (sepExists_intro _ pad0); apply Entails.trans _ (sepExists_intro _ pad1)
      refine Entails.trans ?_ (pure_intro_left ⟨hbnd, hp0, hp1⟩)
      refine Entails.trans (by sep_perm : _ ⊢
        ptsTo (p + 4#64) .full pad0 ∗ ptsToU32 (p + 0x188#64) .full enc.idx ∗
        ptsTo (p + 0x18c#64) .full pad1 ∗
        (ptsToU32 p .full 1#32 ∗ PolySliceOwn block (p + 8#64) .full polys)) ?_
      exact sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (pure_intro_left hpolys)))
    · unfold PolyEncoderOwn; simp only [hs]
      apply sepExists_elim; intro pad0; apply sepExists_elim; intro pad1
      apply pure_sepConj_elim_left; rintro ⟨hbnd, hp0, hp1⟩
      refine Entails.trans (by sep_perm : _ ⊢ ⌜polys.length = 16⌝ ∗
        (ptsToU32 p .full 1#32 ∗ ptsTo (p + 4#64) .full pad0 ∗
          PolySliceOwn block (p + 8#64) .full polys ∗
          ptsToU32 (p + 0x188#64) .full enc.idx ∗ ptsTo (p + 0x18c#64) .full pad1)) ?_
      apply pure_sepConj_elim_left; intro hpolys
      apply Entails.trans _ (sepExists_intro _ pad0); apply Entails.trans _ (sepExists_intro _ pad1)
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
    have hslice := relocatable_sortedSetSliceOwn block dec.pts; rw [hpts] at hslice
    have h400 := Relocatable.seq (Relocatable.seq (Relocatable.seq hslice
      (relocatable_ptsToU64 (BitVec.ofNat 64 dec.ptsNeeded)))
      (relocatable_ptsToU8 (if dec.isComplete then 1#8 else 0#8)))
      (relocatable_ptsTo pad hpad)
    refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h400
    · change (((SortedSetSliceOwn block p .full dec.pts ∗
        ptsToU64 (p + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded)) ∗
        ptsToU8 (p + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8)) ∗
        ptsTo (p + 0x189#64) .full pad) ⊢ _; sep_perm
    · change _ ⊢ (((SortedSetSliceOwn block p .full dec.pts ∗
        ptsToU64 (p + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded)) ∗
        ptsToU8 (p + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8)) ∗
        ptsTo (p + 0x189#64) .full pad); sep_perm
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

/-! ## 3. `OptVersionNegotiationPBOwn`, `OptChainPBOwn`, & `ChainOwn` Relocation -/

theorem relocatable_optChainParamsPBOwn (opt : Option ChainParamsPB) :
    Relocatable 12 (fun p => OptChainParamsPBOwn p .full opt) := by
  cases opt with
  | none =>
    unfold OptChainParamsPBOwn
    refine Relocatable.congr (fun p _ => ?_)
      (Relocatable.sepExists fun tail => Relocatable.bound_left
        (Relocatable.pure_left (tail.length = 8) fun ht =>
          Relocatable.seq (relocatable_ptsToU32 0#32) (relocatable_ptsTo tail ht)))
    constructor
    · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hb
      apply pure_sepConj_elim_left; intro ht
      apply Entails.trans _ (sepExists_intro _ tail)
      exact pure_intro_left ⟨hb, ht⟩
    · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; rintro ⟨hb, ht⟩
      apply Entails.trans _ (sepExists_intro _ tail)
      exact Entails.trans (pure_intro_left ht) (pure_intro_left hb)
  | some cp =>
    unfold OptChainParamsPBOwn
    have h12 := Relocatable.seq
      (Relocatable.seq (relocatable_ptsToU32 1#32) (relocatable_ptsToU32 cp.maxJump))
      (relocatable_ptsToU32 cp.maxOooKeys)
    refine Relocatable.bound_left (Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h12)
    · change ((ptsToU32 p .full 1#32 ∗ ptsToU32 (p + 4#64) .full cp.maxJump) ∗
        ptsToU32 (p + 8#64) .full cp.maxOooKeys) ⊢ _; sep_perm
    · change _ ⊢ ((ptsToU32 p .full 1#32 ∗ ptsToU32 (p + 4#64) .full cp.maxJump) ∗
        ptsToU32 (p + 8#64) .full cp.maxOooKeys); sep_perm

theorem relocatable_optVersionNegotiationPBOwn (block : BitVec 64 → Nat → SepProp)
    (opt : Option VersionNegotiationPB) :
    Relocatable 0x30 (fun p => OptVersionNegotiationPBOwn block p .full opt) := by
  cases opt with
  | none =>
    unfold OptVersionNegotiationPBOwn
    refine Relocatable.congr (fun p _ => ?_)
      (Relocatable.sepExists fun tail => Relocatable.bound_left
        (Relocatable.pure_left (tail.length = 40) fun ht =>
          Relocatable.seq (relocatable_ptsToU64 vecNoneNicheWord) (relocatable_ptsTo tail ht)))
    constructor
    · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hb
      apply pure_sepConj_elim_left; intro ht
      apply Entails.trans _ (sepExists_intro _ tail)
      exact pure_intro_left ⟨hb, ht⟩
    · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; rintro ⟨hb, ht⟩
      apply Entails.trans _ (sepExists_intro _ tail)
      exact Entails.trans (pure_intro_left ht) (pure_intro_left hb)
  | some vn =>
    unfold OptVersionNegotiationPBOwn VersionNegotiationPBOwn
    have hbody : ∀ pad : List (BitVec 8), pad.length = 4 →
        Relocatable 0x30 (fun p =>
          SpqrByteVecOwn block p .full vn.authKey ∗
          OptChainParamsPBOwn (p + 0x18#64) .full vn.chainParams ∗
          ptsToU32 (p + 0x24#64) .full vn.direction ∗
          ptsToU32 (p + 0x28#64) .full vn.minVersion ∗
          ptsTo (p + 0x2c#64) .full pad) := by
      intro pad hpad
      have h48 := Relocatable.seq (Relocatable.seq (Relocatable.seq (Relocatable.seq
        (relocatable_spqrByteVecOwn block vn.authKey)
        (relocatable_optChainParamsPBOwn vn.chainParams))
        (relocatable_ptsToU32 vn.direction))
        (relocatable_ptsToU32 vn.minVersion))
        (relocatable_ptsTo pad hpad)
      refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h48
      · change ((((SpqrByteVecOwn block p .full vn.authKey ∗
          OptChainParamsPBOwn (p + 0x18#64) .full vn.chainParams) ∗
          ptsToU32 (p + 0x24#64) .full vn.direction) ∗
          ptsToU32 (p + 0x28#64) .full vn.minVersion) ∗
          ptsTo (p + 0x2c#64) .full pad) ⊢ _; sep_perm
      · change _ ⊢ ((((SpqrByteVecOwn block p .full vn.authKey ∗
          OptChainParamsPBOwn (p + 0x18#64) .full vn.chainParams) ∗
          ptsToU32 (p + 0x24#64) .full vn.direction) ∗
          ptsToU32 (p + 0x28#64) .full vn.minVersion) ∗
          ptsTo (p + 0x2c#64) .full pad); sep_perm
    refine Relocatable.congr (fun p _ => ?_)
      (Relocatable.sepExists fun pad => Relocatable.bound_left
        (Relocatable.pure_left (pad.length = 4) fun hp => hbody pad hp))
    constructor
    · apply sepExists_elim; intro pad; apply pure_sepConj_elim_left; intro hb
      apply pure_sepConj_elim_left; intro hp
      apply Entails.trans _ (sepExists_intro _ pad)
      exact pure_intro_left ⟨hb, hp⟩
    · apply sepExists_elim; intro pad; apply pure_sepConj_elim_left; rintro ⟨hb, hp⟩
      apply Entails.trans _ (sepExists_intro _ pad)
      exact Entails.trans (pure_intro_left hp) (pure_intro_left hb)

theorem relocatable_optChainPBOwn (block : BitVec 64 → Nat → SepProp) (opt : Option ChainPB) :
    Relocatable 0x50 (fun p => OptChainPBOwn block p .full opt) := by
  cases opt with
  | none =>
    unfold OptChainPBOwn
    refine Relocatable.congr (fun p _ => ?_)
      (Relocatable.sepExists fun tail => Relocatable.bound_left
        (Relocatable.pure_left (tail.length = 72) fun ht =>
          Relocatable.seq (relocatable_ptsToU64 vecNoneNicheWord) (relocatable_ptsTo tail ht)))
    constructor
    · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hb
      apply pure_sepConj_elim_left; intro ht
      apply Entails.trans _ (sepExists_intro _ tail)
      exact pure_intro_left ⟨hb, ht⟩
    · apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; rintro ⟨hb, ht⟩
      apply Entails.trans _ (sepExists_intro _ tail)
      exact Entails.trans (pure_intro_left ht) (pure_intro_left hb)
  | some pb =>
    unfold OptChainPBOwn ChainPBOwn
    apply Relocatable.sepExists; intro cap
    apply Relocatable.sepExists; intro bufPtr
    let R :=
      if cap = 0 then emp
      else LibsignalBinary.Proofs.Cli.SpqrSendDefs.ChainEpochPBSliceOwn block bufPtr .full pb.links ∗
        (if Dfrac.full = .full then
           ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112))
             ((cap - pb.links.length) * 112) ∗
           block bufPtr (cap * 112)
         else emp)
    let φ := pb.links.length ≤ cap ∧ cap * 112 < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 112 ≤ 2 ^ 64
    have h80 := Relocatable.seq (Relocatable.seq (Relocatable.seq (Relocatable.seq (Relocatable.seq
      (relocatable_vecHdr24 (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 pb.links.length))
      (relocatable_spqrByteVecOwn block pb.nextRoot))
      (relocatable_ptsToU64 pb.currentEpoch))
      (relocatable_ptsToU64 pb.sendEpoch))
      (relocatable_optChainParamsPBOwn pb.params))
      (relocatable_ptsToU32 pb.direction)
    have hcore := Relocatable.bound_left (Relocatable.pure_left φ fun _ => Relocatable.frame_const R h80)
    refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) hcore
    · apply pure_sepConj_elim_left; intro hb
      apply pure_sepConj_elim_left; intro hφ
      refine Entails.trans ?_ (pure_intro_left ⟨hb, hφ⟩)
      dsimp only [R]
      change (((((((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (p + 8#64) .full bufPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 pb.links.length)) ∗
        SpqrByteVecOwn block (p + 24#64) .full pb.nextRoot) ∗
        ptsToU64 (p + 48#64) .full pb.currentEpoch) ∗
        ptsToU64 (p + 56#64) .full pb.sendEpoch) ∗
        OptChainParamsPBOwn (p + 64#64) .full pb.params) ∗
        ptsToU32 (p + 76#64) .full pb.direction) ∗ _) ⊢ _
      sep_perm
    · dsimp only [R]
      apply pure_sepConj_elim_left; rintro ⟨hb, hφ⟩
      refine Entails.trans ?_ (pure_intro_left hb)
      refine Entails.trans ?_ (pure_intro_left hφ)
      change _ ⊢ (((((((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (p + 8#64) .full bufPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 pb.links.length)) ∗
        SpqrByteVecOwn block (p + 24#64) .full pb.nextRoot) ∗
        ptsToU64 (p + 48#64) .full pb.currentEpoch) ∗
        ptsToU64 (p + 56#64) .full pb.sendEpoch) ∗
        OptChainParamsPBOwn (p + 64#64) .full pb.params) ∗
        ptsToU32 (p + 76#64) .full pb.direction) ∗ _)
      sep_perm

theorem relocatable_vecDequeChainEpochOwn (block : BitVec 64 → Nat → SepProp)
    (links : List CryptoVerification.LibsignalSpqrV1.ChainEpoch) :
    Relocatable 0x20 (fun p => VecDequeChainEpochOwn block p .full links) := by
  unfold VecDequeChainEpochOwn
  apply Relocatable.sepExists; intro cap
  apply Relocatable.sepExists; intro head
  apply Relocatable.sepExists; intro bufPtr
  let R :=
    if cap = 0 then emp
    else if head + links.length ≤ cap then
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.ChainEpochSliceOwn block
        (bufPtr + BitVec.ofNat 64 (head * 112)) .full links ∗
      (if Dfrac.full = .full then
         ptsToUninit bufPtr (head * 112) ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 ((head + links.length) * 112))
           ((cap - (head + links.length)) * 112) ∗
         block bufPtr (cap * 112)
       else emp)
    else
      let firstLen := cap - head
      let wrapLen := links.length - firstLen
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.ChainEpochSliceOwn block
        (bufPtr + BitVec.ofNat 64 (head * 112)) .full (links.take firstLen) ∗
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.ChainEpochSliceOwn block
        bufPtr .full (links.drop firstLen) ∗
      (if Dfrac.full = .full then
         ptsToUninit (bufPtr + BitVec.ofNat 64 (wrapLen * 112)) ((head - wrapLen) * 112) ∗
         block bufPtr (cap * 112)
       else emp)
  let φ := links.length ≤ cap ∧ cap * 112 < 2 ^ 63 ∧
    (cap = 0 → head = 0) ∧ (0 < cap → head < cap) ∧
    bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 112 ≤ 2 ^ 64
  have h32 := Relocatable.seq
    (relocatable_vecHdr24 (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 head))
    (relocatable_ptsToU64 (BitVec.ofNat 64 links.length))
  have hcore := Relocatable.bound_left (Relocatable.pure_left φ fun _ => Relocatable.frame_const R h32)
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) hcore
  · apply pure_sepConj_elim_left; intro hb
    apply pure_sepConj_elim_left; intro hφ
    refine Entails.trans ?_ (pure_intro_left ⟨hb, hφ⟩)
    dsimp only [R]; sep_perm
  · dsimp only [R]
    apply pure_sepConj_elim_left; rintro ⟨hb, hφ⟩
    refine Entails.trans ?_ (pure_intro_left hb)
    refine Entails.trans ?_ (pure_intro_left hφ)
    sep_perm

theorem relocatable_chainOwn (block : BitVec 64 → Nat → SepProp) (ch : Chain) :
    Relocatable 0x58 (fun p => ChainOwn block p .full ch) := by
  unfold ChainOwn
  have hbody : ∀ pad : List (BitVec 8), pad.length = 4 →
      Relocatable 0x58 (fun p =>
        VecDequeChainEpochOwn block p .full ch.links ∗
        SpqrByteVecOwn block (p + 0x20#64) .full ch.nextRoot ∗
        ptsToU64 (p + 0x38#64) .full ch.currentEpoch ∗
        ptsToU64 (p + 0x40#64) .full ch.sendEpoch ∗
        ptsToU32 (p + 0x48#64) .full ch.params.maxJump ∗
        ptsToU32 (p + 0x4c#64) .full ch.params.maxOooKeys ∗
        ptsToU32 (p + 0x50#64) .full ch.dir.toI32 ∗
        ptsTo (p + 0x54#64) .full pad) := by
    intro pad hpad
    have h88 := Relocatable.seq (Relocatable.seq (Relocatable.seq (Relocatable.seq
      (Relocatable.seq (Relocatable.seq (Relocatable.seq
        (relocatable_vecDequeChainEpochOwn block ch.links)
        (relocatable_spqrByteVecOwn block ch.nextRoot))
        (relocatable_ptsToU64 ch.currentEpoch))
        (relocatable_ptsToU64 ch.sendEpoch))
        (relocatable_ptsToU32 ch.params.maxJump))
        (relocatable_ptsToU32 ch.params.maxOooKeys))
        (relocatable_ptsToU32 ch.dir.toI32))
        (relocatable_ptsTo pad hpad)
    refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h88
    · change (((((((VecDequeChainEpochOwn block p .full ch.links ∗
        SpqrByteVecOwn block (p + 0x20#64) .full ch.nextRoot) ∗
        ptsToU64 (p + 0x38#64) .full ch.currentEpoch) ∗
        ptsToU64 (p + 0x40#64) .full ch.sendEpoch) ∗
        ptsToU32 (p + 0x48#64) .full ch.params.maxJump) ∗
        ptsToU32 (p + 0x4c#64) .full ch.params.maxOooKeys) ∗
        ptsToU32 (p + 0x50#64) .full ch.dir.toI32) ∗
        ptsTo (p + 0x54#64) .full pad) ⊢ _; sep_perm
    · change _ ⊢ (((((((VecDequeChainEpochOwn block p .full ch.links ∗
        SpqrByteVecOwn block (p + 0x20#64) .full ch.nextRoot) ∗
        ptsToU64 (p + 0x38#64) .full ch.currentEpoch) ∗
        ptsToU64 (p + 0x40#64) .full ch.sendEpoch) ∗
        ptsToU32 (p + 0x48#64) .full ch.params.maxJump) ∗
        ptsToU32 (p + 0x4c#64) .full ch.params.maxOooKeys) ∗
        ptsToU32 (p + 0x50#64) .full ch.dir.toI32) ∗
        ptsTo (p + 0x54#64) .full pad); sep_perm
  refine Relocatable.congr (fun p _ => ?_)
    (Relocatable.sepExists fun pad => Relocatable.bound_left
      (Relocatable.pure_left (pad.length = 4) fun hp => hbody pad hp))
  constructor
  · apply sepExists_elim; intro pad; apply pure_sepConj_elim_left; intro hb
    apply pure_sepConj_elim_left; intro hp
    apply Entails.trans _ (sepExists_intro _ pad)
    exact pure_intro_left ⟨hb, hp⟩
  · apply sepExists_elim; intro pad; apply pure_sepConj_elim_left; rintro ⟨hb, hp⟩
    apply Entails.trans _ (sepExists_intro _ pad)
    exact Entails.trans (pure_intro_left hp) (pure_intro_left hb)

/-! ## 4. 16-Byte NEON & 8-Byte Word Splitting Helpers -/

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
    simp only [Carbon.Pure.leBytes128_length, List.length_drop]; omega
  rw [ptsTo_append hlen]; rfl

theorem ptsTo_split_8 (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (h8 : 8 ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo addr dq bs =
      (ptsTo addr dq (leBytes64 (word64OfBytesLE bs 0)) ∗
        ptsTo (addr + 8#64) dq (bs.drop 8)) := by
  have hsplit : bs = leBytes64 (word64OfBytesLE bs 0) ++ bs.drop 8 := by
    rw [leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_append_drop]
  conv_lhs => rw [hsplit]
  have hlen : (leBytes64 (word64OfBytesLE bs 0)).length + (bs.drop 8).length ≤ 2 ^ 64 := by
    simp only [Carbon.Pure.leBytes64_length, List.length_drop]; omega
  rw [ptsTo_append hlen]; rfl

theorem ptsToUninit_split2 (base : BitVec 64) (n1 n2 : Nat) (h64 : n1 + n2 ≤ 2 ^ 64) :
    ptsToUninit base (n1 + n2) =
      (ptsToUninit base n1 ∗ ptsToUninit (base + BitVec.ofNat 64 n1) n2) := by
  simpa using Carbon.ptsToUninit_split_three (base := base) (totalLen := n1 + n2)
    (off := 0) (width := n1) (by omega) h64

end LibsignalBinary.Proofs.Cli.SpqrSendReloc
