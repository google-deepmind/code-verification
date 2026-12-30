/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Common.AtomSepHoareBase
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import

/-!
# CLI Struct-Move, NEON-Copy, Prolog/Epilog, & Separation-Logic Engine (`LibsignalBinary.Proofs.Cli.AutoCliEngine`)

Leaf combinator and tactic engine for `LibsignalBinary/Proofs/Cli/`:
1. Pure, separation, and arithmetic helpers;
2. Bulk 16-byte NEON (`ptsToU128`), 8-byte word (`ptsToU64`), and 4-byte word (`ptsToU32`) splitting,
   joining, and exact round-trip lemmas;
3. Generic `Relocatable sz P` struct-relocation combinators (`relocatable_ptsTo`, `relocatable_vecHdr24`,
   `relocatable_rustVecU8Own`, `relocatable_optVecU8Own`, `Relocatable.seq` /
   `RelocFields` / `relocatable_fields`, and `reaches_reloc_unpack`);
4. One-line `Reaches` memory-plumbing combinators (`reaches_mat`, `reaches_forget`, `reaches_forget_u8`,
   `reaches_forget_u32`, `reaches_forget_u64`, `reaches_forget_u128`, `reaches_merge`, `reaches_absorb`,
   `reaches_split_uninit_segs`, `reaches_of_abiCallOk_frame`, `reaches_bind_framed`);
5. Callee-saved SIMD preservation (`simdCalleeSaved_upd`) and concise proof macros (`cli_reg_eq`,
   `abi_frame_trivial`);
6. Unified `CliAllocIface` (`MallocngIface` & `DeserHeap0` pool unification);
7. Shared word-pair, byte-scatter, uniform-uninit, and scalar-clamp helpers.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.AutoCliEngine

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow Reaches ReachesAt
  emp regsOwn ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  emp_sepConj sepConj_emp sepConj_assoc sepConj_comm
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
  bupd_frame_r
)
open AtomSep.Pure (
  leBytes32_word32OfBytesLE leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE
  word32OfBytesLE_leBytes32 word64OfBytesLE_leBytes64 word128OfBytesLE_leBytes128
  leBytes32_length leBytes64_length leBytes128_length
)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (
  add_ofNat_bound bv_add_ofNat_add ptsToU64_pair_eq
  UninitSegments listNatSum ptsToUninit_eq_segments
  SimdCalleeSaved simdCalleeSaved_rfl simdCalleeSaved_trans simdCalleeSaved_of_cs
  reaches_pure_4th reaches_contradict_false reaches_perm_from_2nd
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own OptVecU8Own
)

/-! ## 1. Pure, Separation, & Arithmetic Helpers -/

theorem pure_intro_left {φ : Prop} {P : SepProp} (hφ : φ) : P ⊢ ⌜φ⌝ ∗ P :=
  pure_sepConj_intro_left hφ Entails.rfl

theorem pure_eq_emp {φ : Prop} (h : φ) : (⌜φ⌝ : SepProp) = emp :=
  AtomSep.Entails.antisymm
    (pure_sepConj_elim_left (fun _ => Entails.rfl) |> fun h' =>
      Entails.trans (Entails.of_eq (sepConj_emp ⌜φ⌝).symm) h')
    (Entails.trans (pure_sepConj_intro_left h Entails.rfl) (Entails.of_eq (sepConj_emp ⌜φ⌝)))

theorem leBytes32_word32_exact {bs : List (BitVec 8)} (h : bs.length = 4) :
    leBytes32 (word32OfBytesLE bs 0) = bs := by
  have ht : bs.take 4 = bs := List.take_of_length_le (by omega)
  rw [leBytes32_word32OfBytesLE (by omega), List.drop_zero, ht]

theorem leBytes64_word64_exact {bs : List (BitVec 8)} (h : bs.length = 8) :
    leBytes64 (word64OfBytesLE bs 0) = bs := by
  have ht : bs.take 8 = bs := List.take_of_length_le (by omega)
  rw [leBytes64_word64OfBytesLE (by omega), List.drop_zero, ht]

theorem leBytes128_word128_exact {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  have ht : bs.take 16 = bs := List.take_of_length_le (by omega)
  rw [leBytes128_word128OfBytesLE (by omega), List.drop_zero, ht]

theorem ofNat64_eq_zero_iff {n : Nat} (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = true ↔ n = 0 := by
  simp only [beq_iff_eq]
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
    exact ht
  · intro h; subst h; rfl

theorem ofNat64_add_one_ne_zero {n : Nat} (hlt : n + 1 < 2 ^ 64) :
    (BitVec.ofNat 64 (n + 1) == 0#64) = false := by
  rw [Bool.eq_false_iff]
  intro h
  have := (ofNat64_eq_zero_iff hlt).mp h
  omega

/-! ## 2. Bulk NEON 16-Byte / 8-Byte / 4-Byte Splitting & Joining -/

theorem bytes_split_16 {bs : List (BitVec 8)} (h16 : 16 ≤ bs.length) :
    bs = leBytes128 (word128OfBytesLE bs 0) ++ bs.drop 16 := by
  rw [leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_append_drop]

theorem bytes_split_8 {bs : List (BitVec 8)} (h8 : 8 ≤ bs.length) :
    bs = leBytes64 (word64OfBytesLE bs 0) ++ bs.drop 8 := by
  rw [leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_append_drop]

theorem ptsTo_split2 (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (n0 n1 : Nat)
    (hlen : bs.length = n0 + n1) (hbnd : n0 + n1 ≤ 2 ^ 64) :
    ptsTo p dq bs =
      (ptsTo p dq (bs.take n0) ∗ ptsTo (p + BitVec.ofNat 64 n0) dq (bs.drop n0)) := by
  conv_lhs => rw [← List.take_append_drop n0 bs]
  have h := ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take n0) (bs2 := bs.drop n0)
    (by simp [hlen]; omega)
  rwa [show (bs.take n0).length = n0 by simp [hlen]] at h

theorem ptsTo_join2 (p : BitVec 64) (dq : Dfrac) (b0 b1 : List (BitVec 8)) (n0 n1 : Nat)
    (h0 : b0.length = n0) (h1 : b1.length = n1) (hbnd : n0 + n1 ≤ 2 ^ 64) :
    (ptsTo p dq b0 ∗ ptsTo (p + BitVec.ofNat 64 n0) dq b1) = ptsTo p dq (b0 ++ b1) := by
  have h := ptsTo_append (addr := p) (dq := dq) (bs1 := b0) (bs2 := b1) (by rw [h0, h1]; omega)
  rw [h0] at h
  exact h.symm

theorem ptsTo_split_16 (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (h16 : 16 ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo addr dq bs =
      (ptsToU128 addr dq (word128OfBytesLE bs 0) ∗
        ptsTo (addr + 16#64) dq (bs.drop 16)) := by
  conv_lhs => rw [bytes_split_16 h16]
  have hlen : (leBytes128 (word128OfBytesLE bs 0)).length + (bs.drop 16).length ≤ 2 ^ 64 := by
    simp only [leBytes128_length, List.length_drop]; omega
  rw [ptsTo_append hlen]; rfl

theorem ptsTo_split_8 (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (h8 : 8 ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo addr dq bs =
      (ptsToU64 addr dq (word64OfBytesLE bs 0) ∗
        ptsTo (addr + 8#64) dq (bs.drop 8)) := by
  conv_lhs => rw [bytes_split_8 h8]
  have hlen : (leBytes64 (word64OfBytesLE bs 0)).length + (bs.drop 8).length ≤ 2 ^ 64 := by
    simp only [leBytes64_length, List.length_drop]; omega
  rw [ptsTo_append hlen]; rfl

theorem ptsTo_32_split_u128 (addr : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)}
    (h32 : bs.length = 32) :
    ptsTo addr dq bs =
      (ptsToU128 addr dq (word128OfBytesLE bs 0) ∗
        ptsToU128 (addr + 16#64) dq (word128OfBytesLE bs 16)) := by
  rw [ptsTo_split_16 addr dq bs (by omega) (by omega)]
  have hd16 : (bs.drop 16).length = 16 := by simp [h32]
  have h16eq : bs.drop 16 = leBytes128 (word128OfBytesLE bs 16) := by
    have h := leBytes128_word128OfBytesLE (xs := bs) (off := 16) (by omega)
    rw [h, List.take_of_length_le (by omega)]
  rw [h16eq]; rfl

theorem ptsToU32_pair_eq (addr : BitVec 64) (dq : Dfrac) (a b : BitVec 32) :
    (ptsToU32 addr dq a ∗ ptsToU32 (addr + 4#64) dq b) =
      ptsTo addr dq (leBytes32 a ++ leBytes32 b) := by
  have h := ptsTo_append (addr := addr) (dq := dq) (bs1 := leBytes32 a) (bs2 := leBytes32 b)
    (by simp)
  exact h.symm

/-! ## 3. Generic `Relocatable` Struct-Move Combinators -/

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

theorem relocatable_ptsToU128 (v : BitVec 128) : Relocatable 16 (fun p => ptsToU128 p .full v) :=
  relocatable_ptsTo (leBytes128 v) rfl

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
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bs
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro H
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
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bs1
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro H1
  rw [sepConj_comm]
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bs2
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro H2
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

/-- Right-associated struct-field sequence: given a list of `(size, fieldOwn)` pairs, produces a
contiguous right-associated separating conjunction starting at `base`. -/
@[expose] def RelocFields (base : BitVec 64) : List (Nat × (BitVec 64 → SepProp)) → SepProp
  | [] => emp
  | [(_, P)] => P base
  | (sz, P) :: rest => P base ∗ RelocFields (base + BitVec.ofNat 64 sz) rest

/-- Total byte size of a `RelocFields` list. -/
@[expose] def relocFieldsSize : List (Nat × (BitVec 64 → SepProp)) → Nat
  | [] => 0
  | (sz, _) :: rest => sz + relocFieldsSize rest

/-- Generic `Relocatable` constructor for any right-associated list of relocatable fields. -/
theorem relocatable_fields :
    ∀ (fs : List (Nat × (BitVec 64 → SepProp))),
      (∀ f ∈ fs, Relocatable f.1 f.2) →
      Relocatable (relocFieldsSize fs) (fun p => RelocFields p fs)
  | [], _ => relocatable_emp
  | [(sz, P)], hall => by
    have hP := hall (sz, P) (List.Mem.head _)
    have hsz : relocFieldsSize [(sz, P)] = sz := Nat.add_zero sz
    rw [hsz]; exact hP
  | (sz1, P1) :: f2 :: rest, hall => by
    have h1 : Relocatable sz1 P1 := hall (sz1, P1) (List.Mem.head _)
    have hrest : Relocatable (relocFieldsSize (f2 :: rest))
        (fun p => RelocFields p (f2 :: rest)) :=
      relocatable_fields (f2 :: rest) (fun f hf => hall f (List.Mem.tail _ hf))
    exact Relocatable.seq h1 hrest

theorem relocatable_pad (n : Nat) :
    Relocatable n (fun p => ∃ₛ pad : List (BitVec 8), ⌜pad.length = n⌝ ∗ ptsTo p .full pad) :=
  Relocatable.sepExists fun pad => Relocatable.pure_left _ fun hlen => relocatable_ptsTo pad hlen

theorem relocatable_vecHdr24 (w0 w1 w2 : BitVec 64) :
    Relocatable 24 (fun p =>
      ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) := by
  have h := relocatable_fields
    [(8, fun p => ptsToU64 p .full w0),
     (8, fun p => ptsToU64 p .full w1),
     (8, fun p => ptsToU64 p .full w2)]
    (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact relocatable_ptsToU64 w0
      · exact relocatable_ptsToU64 w1
      · exact relocatable_ptsToU64 w2)
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h
  · dsimp only [RelocFields]; rw [bv_add_ofNat_add]; exact Entails.rfl
  · dsimp only [RelocFields]; rw [bv_add_ofNat_add]; exact Entails.rfl

theorem relocatable_rustVecU8Own (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) :
    Relocatable 24 (fun p => RustVecU8Own block p .full bs) := by
  unfold RustVecU8Own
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

theorem relocatable_optVecU8Own (block : BitVec 64 → Nat → SepProp)
    (opt : Option (List (BitVec 8))) :
    Relocatable 24 (fun p => OptVecU8Own block p .full opt) := by
  cases opt with
  | some bs => exact relocatable_rustVecU8Own block bs
  | none =>
    unfold OptVecU8Own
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

/-- Unpack any `Relocatable sz P` resource directly inside a `Reaches` precondition in one step. -/
theorem reaches_reloc_unpack {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {sz : Nat} {P : BitVec 64 → SepProp} {pre frame : SepProp} {post : BitVec 64 → SepProp}
    (src : BitVec 64) (hrel : Relocatable sz P) (hsrc : src.toNat + sz ≤ 2 ^ 64)
    (hpull : pre ⊢ P src ∗ frame := by sep_frame; exact Entails.rfl)
    (hk : ∀ (bs : List (BitVec 8)) (H : SepProp),
      bs.length = sz →
      (∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ P dst) →
      Reaches onExit pc (ptsTo src .full bs ∗ H ∗ frame) post) :
    Reaches onExit pc pre post := by
  refine Reaches.mono_pre (Entails.trans hpull (sepConj_mono_left frame (hrel src hsrc))) ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro bs
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro H
  refine Reaches.mono_pre (by sep_perm) ?_
  apply Reaches.pure_left; rintro ⟨hlen, hrec⟩
  exact Reaches.mono_pre (by sep_perm) (hk bs H hlen hrec)

/-! ## 4. One-Line `Reaches` Uninit, Forget, Merge, & Call-Framing Combinators -/

theorem reaches_mat {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pre frame : SepProp} {post : BitVec 64 → SepProp} (addr : BitVec 64) (len : Nat)
    (hpull : pre ⊢ ptsToUninit addr len ∗ frame := by sep_frame; exact Entails.rfl)
    (hk : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (ptsTo addr .full bs ∗ frame) post) :
    Reaches onExit pc pre post :=
  Reaches.mono_pre hpull (Reaches.materialize_uninit addr len hk)

theorem reaches_forget {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {bs : List (BitVec 8)} (p : BitVec 64) (n : Nat) (hlen : bs.length = n)
    {post : BitVec 64 → SepProp} (hk : Reaches onExit pc (ptsToUninit p n ∗ R) post)
    (hperm : P ⊢ ptsTo p .full bs ∗ R := by sep_frame; exact Entails.rfl) :
    Reaches onExit pc P post :=
  Reaches.bupd_left
    (Entails.trans hperm (Entails.trans (sepConj_mono_left R (hlen ▸ ptsTo_uninit_of_full p bs))
      (bupd_frame_r _ R))) hk

theorem reaches_forget_u8 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {v : BitVec 8} (p : BitVec 64) {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ptsToUninit p 1 ∗ R) post)
    (hperm : P ⊢ ptsToU8 p .full v ∗ R := by sep_frame; exact Entails.rfl) :
    Reaches onExit pc P post :=
  reaches_forget (bs := [v]) p 1 rfl hk hperm

theorem reaches_forget_u32 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {v : BitVec 32} (p : BitVec 64) {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ptsToUninit p 4 ∗ R) post)
    (hperm : P ⊢ ptsToU32 p .full v ∗ R := by sep_frame; exact Entails.rfl) :
    Reaches onExit pc P post :=
  reaches_forget (bs := leBytes32 v) p 4 rfl hk hperm

theorem reaches_forget_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {v : BitVec 64} (p : BitVec 64) {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ptsToUninit p 8 ∗ R) post)
    (hperm : P ⊢ ptsToU64 p .full v ∗ R := by sep_frame; exact Entails.rfl) :
    Reaches onExit pc P post :=
  reaches_forget (bs := leBytes64 v) p 8 rfl hk hperm

theorem reaches_forget_u128 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {v : BitVec 128} (p : BitVec 64) {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ptsToUninit p 16 ∗ R) post)
    (hperm : P ⊢ ptsToU128 p .full v ∗ R := by sep_frame; exact Entails.rfl) :
    Reaches onExit pc P post :=
  reaches_forget (bs := leBytes128 v) p 16 rfl hk hperm

theorem reaches_merge {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (base p : BitVec 64) (m n : Nat)
    {post : BitVec 64 → SepProp} (hk : Reaches onExit pc (ptsToUninit base (m + n) ∗ R) post)
    (hp : base + BitVec.ofNat 64 m = p := by bv_omega)
    (h : m + n ≤ 2 ^ 64 := by decide)
    (hperm : P ⊢ (ptsToUninit base m ∗ ptsToUninit p n) ∗ R := by sep_frame; exact Entails.rfl) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (by subst hp; rw [← ptsToUninit_add h]; exact Entails.rfl)) hk

theorem reaches_absorb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {bs : List (BitVec 8)} (base p : BitVec 64) (m n : Nat) (hlen : bs.length = n)
    {post : BitVec 64 → SepProp} (hk : Reaches onExit pc (ptsToUninit base (m + n) ∗ R) post)
    (hp : base + BitVec.ofNat 64 m = p := by bv_omega)
    (h : m + n ≤ 2 ^ 64 := by decide)
    (hperm : P ⊢ (ptsToUninit base m ∗ ptsTo p .full bs) ∗ R := by sep_frame; exact Entails.rfl) :
    Reaches onExit pc P post :=
  reaches_forget (R := ptsToUninit base m ∗ R) p n hlen
    (reaches_merge base p m n hk hp h (by sep_perm))
    (Entails.trans hperm (by sep_perm))

/-- Split a contiguous `ptsToUninit base tot` into arbitrary segment sizes `ns` in one step. -/
theorem reaches_split_uninit_segs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (base : BitVec 64) (tot : Nat) (ns : List Nat)
    {post : BitVec 64 → SepProp}
    (htot : listNatSum ns = tot := by decide)
    (hbnd : listNatSum ns ≤ 2 ^ 64 := by decide)
    (hperm : P ⊢ ptsToUninit base tot ∗ R := by sep_frame; exact Entails.rfl)
    (hk : Reaches onExit pc (UninitSegments base ns ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hperm ?_) hk
  rw [← htot, ptsToUninit_eq_segments ns base hbnd]
  exact Entails.rfl

/-- Discharge a procedure-return `Reaches` goal at `entry` from an `AbiCallOk` contract `hok`
with framed invariant `F` and pre-call callee-saved preservation `hcs0`. -/
theorem reaches_of_abiCallOk_frame {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx F P : SepProp} {spec : AbiSpec} {rb0 rb : MachineRegs} {cap : Nat}
    {Q : MachineRegs → SepProp}
    (hok : AbiCallOk onExit entry ctx spec)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_eq : rb.sp = rb0.sp) (hx30_eq : rb.x30 = rb0.x30)
    (hcs0 : CalleeSavedPreserved rb0 rb)
    (hneed : spec.stackNeed ≤ cap)
    (hpre : P ⊢ spec.pre rb ∗ F)
    (hpost : ∀ rb', CalleeSavedPreserved rb rb' → spec.post rb rb' ∗ F ⊢ Q rb') :
    Reaches onExit entry (ctx ∗ regsOwn rb ∗ StackBelow rb0.sp cap ∗ P)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗ Q rb') := by
  have hf := (AbiCallOk.frame F hok) rb cap hsp hneed
  dsimp only [AbiSpec.frame] at hf
  rw [hsp_eq, hx30_eq] at hf
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hpre))) ?_
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' => ?_)) hf
  refine pure_sepConj_elim_left fun hcs =>
    pure_sepConj_intro_left (CalleeSavedPreserved.trans hcs0 hcs) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (hpost rb' hcs))

/-- Framed sequential composition for `ReachesAt`: compose `P -> Q` at `pc1 -> pc2` with `Q ∗ F -> post`. -/
theorem reaches_bind_framed {onExit : ProcessOutcome → Prop} {pc1 pc2 : BitVec 64}
    {P Q F : SepProp} {post : BitVec 64 → SepProp}
    (h1 : ReachesAt onExit pc1 pc2 P Q)
    (h2 : Reaches onExit pc2 (Q ∗ F) post) :
    Reaches onExit pc1 (P ∗ F) post := by
  refine Reaches.bind (Reaches.frame F h1) fun pc' => ?_
  rw [sepConj_assoc]
  exact Reaches.pure_left fun hpc => hpc ▸ h2

/-! ## 5. Callee-Saved SIMD Preservation & Proof Macros -/

/-- Lift `SimdCalleeSaved rb0 rb1` across a register-bank update preserving `v8..v15`. -/
theorem simdCalleeSaved_upd {rb0 rb1 rb2 : MachineRegs} (h : SimdCalleeSaved rb0 rb1)
    (h8 : rb2.simd.v8 = rb1.simd.v8 := by rfl)
    (h9 : rb2.simd.v9 = rb1.simd.v9 := by rfl)
    (h10 : rb2.simd.v10 = rb1.simd.v10 := by rfl)
    (h11 : rb2.simd.v11 = rb1.simd.v11 := by rfl)
    (h12 : rb2.simd.v12 = rb1.simd.v12 := by rfl)
    (h13 : rb2.simd.v13 = rb1.simd.v13 := by rfl)
    (h14 : rb2.simd.v14 = rb1.simd.v14 := by rfl)
    (h15 : rb2.simd.v15 = rb1.simd.v15 := by rfl) :
    SimdCalleeSaved rb0 rb2 := by
  unfold SimdCalleeSaved at h ⊢
  rw [h8, h9, h10, h11, h12, h13, h14, h15]
  exact h

/-- Compose `SimdCalleeSaved rb0 rb1` with `CalleeSavedPreserved rb1 rb2` after a call. -/
theorem simdCalleeSaved_call {rb0 rb1 rb2 : MachineRegs}
    (h : SimdCalleeSaved rb0 rb1) (hcs : CalleeSavedPreserved rb1 rb2) :
    SimdCalleeSaved rb0 rb2 :=
  simdCalleeSaved_trans h (simdCalleeSaved_of_cs hcs)

/-- One-line closer for trivial `AbiSpec.FrameX16` / `AbiSpec.FrameX30` proofs. -/
macro "abi_frame_trivial" : tactic =>
  `(tactic| exact ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩)

/-- Canonicalize a `MachineRegs` variable `r` into `{ r with ... }` using local register equalities. -/
macro "cli_reg_eq " r:term : tactic =>
  `(tactic| (cases $r:term; simp_all only))

/-! ## 6. Unified `CliAllocIface` (`MallocngIface` & `DeserHeap0` Pool Unification) -/

open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (
  rustAllocSym rustReallocSym rustDeallocSym rdlAllocSpec rdlReallocGrowSpec
)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  unifiedRdlAllocSpec unifiedRdlReallocSpec unifiedRdlDeallocNoRefundSpec
)

/-- Parametric `rust_realloc` spec recording `rb.x1.toNat = oldReq` so both `rdlReallocGrowSpec`
(`MallocngIface`) and `rdlReallocDeserReqSpec` (`DeserHeap0`) instantiate it cleanly. -/
@[expose] def cliRdlReallocSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let align := rb.x2.toNat
    let newReq := rb.x3.toNat
    ⌜rb.x0 = ptr ∧ rb.x1.toNat = oldReq ∧ ptr ≠ 0#64 ∧
      align ≤ 16 ∧ align ≤ newReq ∧ bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧
      1 ≤ newReq ∧ newReq ≤ maxReq ∧
      reallocPhys newReq ≤ physAvail ∧ reallocSlots newReq ≤ slotsAvail⌝ ∗
    ptsTo ptr .full bs ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block ptr oldReq ∗ heap physAvail slotsAvail
  post := (unifiedRdlReallocSpec heap block maxReq reallocPhys reallocSlots freeRefund
    ptr bs oldReq physAvail slotsAvail stackNeed).post

#derive_abi_frames cliRdlReallocSpec

theorem abiCallOk_of_pointwise {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec}
    (h : ∀ rb : MachineRegs, ∃ spec' : AbiSpec,
      spec'.stackNeed ≤ spec.stackNeed ∧
      (spec.pre rb ⊢ spec'.pre rb) ∧
      (∀ rb', spec'.post rb rb' ⊢ spec.post rb rb') ∧
      AbiCallOk onExit entry ctx spec') :
    AbiCallOk onExit entry ctx spec := by
  intro rb cap hsp hcap
  obtain ⟨spec', hst, hpre, hpost, hok⟩ := h rb
  refine Reaches.mono_pre
    (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ hpre))) ?_
  refine Reaches.mono_post (fun _ => AtomSep.sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' =>
    AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (hpost rb'))))) ?_
  exact hok rb cap hsp (Nat.le_trans hst hcap)

/-- Refund-free variant of `cliRdlReallocSpec`. -/
@[expose] def cliRdlReallocNoRefundSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (reallocPhys reallocSlots : Nat → Nat)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := (cliRdlReallocSpec heap block maxReq reallocPhys reallocSlots (fun _ => 0)
    ptr bs oldReq physAvail slotsAvail stackNeed).pre
  post := fun rb rb' =>
    let newReq := rb.x3.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsTo newPtr .full bs ∗
    ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    block newPtr newReq ∗
    heap (physAvail - reallocPhys newReq) (slotsAvail - reallocSlots newReq)

#derive_abi_frames cliRdlReallocNoRefundSpec

/-- Unified CLI allocator Hoare interface covering both worst-case `MallocngIface` and amortized
`.gib2` `DeserHeap0` pool heaps. -/
structure CliAllocIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) where
  Heap : Nat → Nat → SepProp
  Block : BitVec 64 → Nat → SepProp
  maxReq : Nat
  maxReq_le : maxReq ≤ MAX_MALLOC_REQ
  allocPhys : Nat → Nat
  allocSlots : Nat → Nat
  reallocPhys : Nat → Nat
  reallocSlots : Nat → Nat
  freeRefund : Nat → Nat := fun _ => 0
  allocStackNeed : Nat
  reallocStackNeed : Nat
  freeStackNeed : Nat
  Heap_mono : ∀ {pa pa' sa sa' : Nat}, pa' ≤ pa → sa' ≤ sa → Heap pa sa ⊢ Heap pa' sa'
  alloc_ok : ∀ physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec Heap Block maxReq allocPhys allocSlots
        physAvail slotsAvail allocStackNeed)
  realloc_ok : ∀ (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat),
    AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (cliRdlReallocSpec Heap Block maxReq reallocPhys reallocSlots freeRefund
        ptr bs oldReq physAvail slotsAvail reallocStackNeed)
  dealloc_ok : ∀ (ptr : BitVec 64) (req physAvail slotsAvail : Nat),
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (unifiedRdlDeallocNoRefundSpec Heap Block ptr req physAvail slotsAvail freeStackNeed)

theorem CliAllocIface.realloc_noRefund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (cliRdlReallocNoRefundSpec A.Heap A.Block A.maxReq A.reallocPhys A.reallocSlots
        ptr bs oldReq physAvail slotsAvail A.reallocStackNeed) := by
  refine AbiCallOk.conseq
    (spec := cliRdlReallocSpec A.Heap A.Block A.maxReq A.reallocPhys A.reallocSlots A.freeRefund
      ptr bs oldReq physAvail slotsAvail A.reallocStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (A.realloc_ok ptr bs oldReq physAvail slotsAvail)
  dsimp only [cliRdlReallocSpec, unifiedRdlReallocSpec, cliRdlReallocNoRefundSpec]
  refine pure_sepConj_elim_left fun h => pure_sepConj_intro_left h ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (A.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _))))

/-- Canonical `CliAllocIface` instance for any standard `MallocngIface`. -/
@[expose] def CliAllocIface.ofMallocng {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl)
    (allocSN reallocSN freeSN : Nat)
    (halloc : ∀ physAvail slotsAvail : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocSN))
    (hrealloc : ∀ (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat),
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec m.Heap m.Block ptr bs oldReq physAvail slotsAvail reallocSN))
    (hdealloc : ∀ (ptr : BitVec 64) (req physAvail slotsAvail : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req physAvail slotsAvail freeSN)) :
    CliAllocIface onExit pl ctx where
  Heap := m.Heap
  Block := m.Block
  maxReq := MAX_MALLOC_REQ
  maxReq_le := Nat.le_refl _
  allocPhys := mallocPhysCost
  allocSlots := mallocSlotsCost
  reallocPhys := reallocPhysCost
  reallocSlots := reallocSlotsCost
  freeRefund := freePhysRefund
  allocStackNeed := allocSN
  reallocStackNeed := reallocSN
  freeStackNeed := freeSN
  Heap_mono := m.Heap_mono
  alloc_ok := halloc
  realloc_ok ptr bs oldReq pa sa :=
    AbiCallOk.conseq (spec := rdlReallocGrowSpec m.Heap m.Block ptr bs oldReq pa sa reallocSN)
      (Nat.le_refl _) (fun rb => by
        dsimp only [cliRdlReallocSpec, rdlReallocGrowSpec]
        exact pure_sepConj_elim_left fun ⟨h0, _, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
          pure_sepConj_intro_left ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ Entails.rfl)
      (fun _ _ => Entails.rfl) (hrealloc ptr bs oldReq pa sa)
  dealloc_ok ptr req pa sa :=
    AbiCallOk.conseq (spec := freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeSN)
      (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _))
      (hdealloc ptr req pa sa)

@[expose] def CliAllocIface.optAllocPhys {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx) (n : Nat) : Nat :=
  if n = 0 then 0 else A.allocPhys n

@[expose] def CliAllocIface.optAllocSlots {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx) (n : Nat) : Nat :=
  if n = 0 then 0 else A.allocSlots n

theorem umulh_eq_zero_of_lt_pow63 {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 63) :
    (((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  have ha : (a.zeroExtend 128).toNat = a.toNat := by have := a.isLt; simp; omega
  have hb : (b.zeroExtend 128).toNat = b.toNat := by have := b.isLt; simp; omega
  have hprod : (a.zeroExtend 128 * b.zeroExtend 128).toNat = a.toNat * b.toNat := by
    rw [BitVec.toNat_mul, ha, hb, Nat.mod_eq_of_lt (by omega)]
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hprod]; omega

theorem mul_toNat_of_lt_pow63 {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 63) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]

theorem not_isize_max_sub_align_lt {sz align : BitVec 64}
    (hsz : sz.toNat ≤ MAX_MALLOC_REQ) (ha : align.toNat ≤ 16) :
    ¬ (0x8000000000000000#64 - align < sz) := by
  rw [BitVec.lt_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change align.toNat ≤ 2 ^ 63; omega)]
  have hmax : MAX_MALLOC_REQ ≤ 2 ^ 63 - 16 := by decide
  change ¬ (2 ^ 63 - align.toNat < sz.toNat); omega

/-! ## 7. Shared Word-Pair, Byte-Scatter, Uniform-Uninit, & Scalar-Clamp Helpers -/

theorem readSlice8_leBytes32_pair (x y : BitVec 32) :
    AtomSep.Pure.readSlice (leBytes32 x ++ leBytes32 y) 0 8 = leBytes32 x ++ leBytes32 y := by
  unfold AtomSep.Pure.readSlice leBytes32; rfl

theorem word32_leBytes32_pair_0 (x y : BitVec 32) :
    word32OfBytesLE (leBytes32 x ++ leBytes32 y) 0 = x := by
  have h : leBytes32 (word32OfBytesLE (leBytes32 x ++ leBytes32 y) 0) = leBytes32 x := by
    rw [leBytes32_word32OfBytesLE (by simp), List.drop_zero,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  simpa only [word32OfBytesLE_leBytes32] using congrArg (fun bs => word32OfBytesLE bs 0) h

theorem word32_leBytes32_pair_4 (x y : BitVec 32) :
    word32OfBytesLE (leBytes32 x ++ leBytes32 y) 4 = y := by
  have h : leBytes32 (word32OfBytesLE (leBytes32 x ++ leBytes32 y) 4) = leBytes32 y := by
    rw [leBytes32_word32OfBytesLE (by simp), List.drop_append_of_le_length (by simp)]
    change (List.drop 0 (leBytes32 y)).take 4 = leBytes32 y
    rw [List.drop_zero, List.take_of_length_le (by simp)]
  simpa only [word32OfBytesLE_leBytes32] using congrArg (fun bs => word32OfBytesLE bs 0) h

theorem zeroExtend64_truncate8 (w : BitVec 32) :
    (w.zeroExtend 64).truncate 8 = w.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

theorem zeroExtend64_truncate32 (w : BitVec 32) :
    (w.zeroExtend 64).truncate 32 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

theorem ptsTo_cons (addr : BitVec 64) (dq : Dfrac) (b : BitVec 8) (bs : List (BitVec 8))
    (h : 1 + bs.length ≤ 2 ^ 64) :
    (ptsToU8 addr dq b ∗ ptsTo (addr + 1#64) dq bs) = ptsTo addr dq (b :: bs) := by
  dsimp only [ptsToU8]
  exact (ptsTo_append (addr := addr) (dq := dq) (bs1 := [b]) (bs2 := bs) h).symm

@[expose] def uninitRepeat (step : Nat) (base : BitVec 64) : Nat → SepProp
  | 0 => emp
  | 1 => ptsToUninit base step
  | n + 2 => ptsToUninit base step ∗ uninitRepeat step (base + BitVec.ofNat 64 step) (n + 1)

theorem ptsToUninit_eq_repeat (step : Nat) (base : BitVec 64) :
    ∀ n : Nat, n * step ≤ 2 ^ 64 → ptsToUninit base (n * step) = uninitRepeat step base n
  | 0, _ => by simp only [Nat.zero_mul, uninitRepeat]; exact ptsToUninit_zero base
  | 1, _ => by simp only [Nat.one_mul, uninitRepeat]
  | n + 2, h => by
    dsimp only [uninitRepeat]
    have hmul : (n + 2) * step = step + (n + 1) * step := by
      rw [Nat.add_mul, Nat.add_mul]; omega
    rw [hmul, ptsToUninit_add (by omega),
      ptsToUninit_eq_repeat step (base + BitVec.ofNat 64 step) (n + 1) (by omega)]

abbrev uninitBytes (base : BitVec 64) (n : Nat) : SepProp := uninitRepeat 1 base n

theorem ptsToUninit_eq_uninitBytes (base : BitVec 64) (n : Nat) (h : n ≤ 2 ^ 64) :
    ptsToUninit base n = uninitBytes base n := by
  have h1 := ptsToUninit_eq_repeat 1 base n (by omega)
  rwa [Nat.mul_one] at h1

@[expose] def ptsToU8List (base : BitVec 64) : List (BitVec 8) → SepProp
  | [] => emp
  | [b] => ptsToU8 base .full b
  | b :: c :: rest => ptsToU8 base .full b ∗ ptsToU8List (base + 1#64) (c :: rest)

theorem ptsToU8List_eq_ptsTo (base : BitVec 64) :
    ∀ (bs : List (BitVec 8)), bs.length ≤ 2 ^ 64 →
      ptsToU8List base bs = ptsTo base .full bs
  | [], _ => by unfold ptsToU8List; exact (ptsTo_nil base .full).symm
  | [b], _ => by unfold ptsToU8List ptsToU8; rfl
  | b :: c :: rest, h => by
    dsimp only [ptsToU8List]
    rw [ptsToU8List_eq_ptsTo (base + 1#64) (c :: rest) (by simp at h ⊢; omega)]
    exact ptsTo_cons base .full b (c :: rest) (by simp at h ⊢; omega)

theorem reaches_forget_u32_pair {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (v0 v1 : BitVec 32)
    (hperm : P ⊢ ptsTo addr .full (leBytes32 v0 ++ leBytes32 v1) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit addr 8 ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_forget addr 8 (by simp) hk hperm

theorem leBytes128_pair_of_len32 {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  rw [leBytes128_word128OfBytesLE (by omega), leBytes128_word128OfBytesLE (by omega)]
  simp only [List.drop_zero]
  have hd : (bs.drop 16).length ≤ 16 := by simp [hlen]
  rw [List.take_of_length_le hd, List.take_append_drop]

theorem ptsTo_split_1_30_1 (p : BitVec 64) (b0 : BitVec 8) (mid30 : List (BitVec 8))
    (b31 : BitVec 8) (h30 : mid30.length = 30) :
    ptsTo p .full ([b0] ++ mid30 ++ [b31]) =
      (ptsToU8 p .full b0 ∗ ptsTo (p + 1#64) .full mid30 ∗ ptsToU8 (p + 31#64) .full b31) := by
  have s1 := ptsTo_append (addr := p) (dq := .full) (bs1 := [b0]) (bs2 := mid30 ++ [b31]) (by simp [h30])
  have s2 := ptsTo_append (addr := p + 1#64) (dq := .full) (bs1 := mid30) (bs2 := [b31]) (by simp [h30])
  rw [show ([b0] : List (BitVec 8)).length = 1 from rfl] at s1
  rw [h30, show (p + 1#64) + 30#64 = p + 31#64 by bv_omega] at s2
  rw [List.append_assoc, s1, s2]; rfl

theorem clamp_bfxil_u8 (b : BitVec 8) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) |||
            BitVec.zeroExtend 64 b &&& BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1)))) =
      (b &&& 0x7f#8) ||| 0x40#8 := by
  ext i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_or, BitVec.getElem_and]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp

theorem clamp_and_f8_u8 (b : BitVec 8) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b &&& 1065151889656#64))) =
      b &&& 0xf8#8 := by
  ext i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_and]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp

end LibsignalBinary.Proofs.Cli.AutoCliEngine
