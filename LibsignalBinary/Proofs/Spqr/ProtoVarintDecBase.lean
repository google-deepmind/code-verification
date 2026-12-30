/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase

/-!
# Shared Cursor, Framing, & Error Helpers for SPQR `prost` Varint/Skip/Merge Proofs (`ProtoVarintDecBase`)

Provides shared cursor-advance, `ptsToU64` pair, `Reaches` framing, `Saved22`, `ErrFromHyp`, and
`decodeVarintAux` suffix helpers used by `ProtoVarintDec`, `ProtoVarintSkip*`, and
`ProtoVarintBytesMerge*` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoVarintDecBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit regsOwn Reaches sepConj_mono_left sepConj_mono_right
  sepConj_assoc bupd_frame_l bupd_frame_r ptsTo_uninit_of_full ptsTo_append)
open AtomSep.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1.Proto (decodeVarintAux)
open LibsignalBinary.Proofs.Spqr.Defs (extProstDecodeErrorFromSym)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstKindNonOwning ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (prostDecodeErrOwn_of_inner_zero)
open LibsignalBinary.Proofs.Wire.Prost (ProstDecodeErrorInnerOwn prostDecodeErrorFromSpec)

/-! ## 1. Cursor, BitVector, & `decodeVarintAux` Helpers -/

theorem bv64_ofNat_sub {n k : Nat} (hle : k ≤ n) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 k = BitVec.ofNat 64 (n - k) := by
  have hk : k < 2 ^ 64 := Nat.lt_of_le_of_lt hle hn
  have hsub : n - k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le n k) hn
  apply BitVec.eq_of_toNat_eq
  have hle_bv : BitVec.ofNat 64 k ≤ BitVec.ofNat 64 n := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hn]; exact hle
  rw [BitVec.toNat_sub_of_le hle_bv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hsub]

theorem cursor_advance_bound {dataPtr : BitVec 64} {len k : Nat}
    (hbnd : dataPtr.toNat + len ≤ 2 ^ 64) (hle : k ≤ len) :
    (dataPtr + BitVec.ofNat 64 k).toNat + (len - k) ≤ 2 ^ 64 := by
  by_cases hk : k < 2 ^ 64
  · have hto : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
    by_cases hsum : dataPtr.toNat + k < 2 ^ 64
    · rw [BitVec.toNat_add, hto, Nat.mod_eq_of_lt hsum]; omega
    · have heq : dataPtr.toNat + k = 2 ^ 64 := by omega
      have hkl : k = len := by omega
      rw [BitVec.toNat_add, hto, heq, Nat.mod_self, hkl, Nat.sub_self]; exact Nat.zero_le _
  · have hkl : k = len := by omega
    rw [hkl, Nat.sub_self, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)

theorem prostKindNonOwning_of_word {w : BitVec 64} {k : Nat} (padBs : List (BitVec 8))
    (hk : k < 11) (hw : w = 0x8000000000000000#64 + BitVec.ofNat 64 k) :
    ProstKindNonOwning (leBytes64 w ++ padBs) := by
  refine ⟨k, hk, ?_⟩; have hl8 : (leBytes64 w).length = 8 := by simp [leBytes64]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), hw]

theorem ptsToU64_pair_eq (p a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := by
  have hl8 : (leBytes64 a).length = 8 := by simp [leBytes64]
  rw [ptsTo_append (by simp [leBytes64]), hl8]; rfl

theorem trunc32_and64 (x m : BitVec 64) : (x &&& m).truncate 32 = x.truncate 32 &&& m.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi]

theorem trunc32_ze64 (w : BitVec 32) : (w.zeroExtend 64).truncate 32 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]

theorem decodeVarintAux_ok_drop :
    ∀ (fuel idx : Nat) (acc : BitVec 64) (bs : List (BitVec 8))
      {val : BitVec 64} {rest : List (BitVec 8)},
      decodeVarintAux fuel idx acc bs = .ok (val, rest) →
      ∃ k : Nat, 1 ≤ k ∧ k ≤ bs.length ∧ rest = bs.drop k
  | 0, _, _, _, _, _, h => by simp [decodeVarintAux] at h
  | _ + 1, _, _, [], _, _, h => by simp [decodeVarintAux] at h
  | fuel + 1, idx, acc, b :: rest0, _, _, h => by
    simp only [decodeVarintAux] at h
    by_cases h9 : (idx == 9) = true
    · simp only [h9, ↓reduceIte] at h
      by_cases hb2 : b ≥ 0x02#8 <;> simp only [hb2, ↓reduceIte] at h
      · cases h
      · cases h; exact ⟨1, by omega, by simp, rfl⟩
    · simp only [h9] at h
      by_cases hlt : b < 0x80#8 <;> simp only [hlt, ↓reduceIte] at h
      · cases h; exact ⟨1, by omega, by simp, rfl⟩
      · obtain ⟨k', hk1, hkle, hrfl⟩ := decodeVarintAux_ok_drop fuel (idx + 1) _ rest0 h
        exact ⟨k' + 1, by omega, by simp; omega, hrfl⟩

/-! ## 2. `Reaches` Framing, `Saved22`, & `ErrFromHyp` -/

theorem reaches_pull_pure_4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜P⌝ ∗ rest)) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

theorem reaches_perm_from_2nd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest Q_rest : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ Q_rest) post) (hperm : rest ⊢ Q_rest) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hperm)) h

theorem reaches_materialize_uninit_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {addr : BitVec 64} {len : Nat} {post : BitVec 64 → SepProp}
    (hk : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (A ∗ B ∗ C ∗ ptsTo addr .full bs ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ptsToUninit addr len ∗ rest) post :=
  Reaches.mono_pre (by sep_perm : (A ∗ B ∗ C ∗ ptsToUninit addr len ∗ rest) ⊢
      (ptsToUninit addr len ∗ (A ∗ B ∗ C ∗ rest)))
    (Reaches.materialize_uninit addr len fun bs hlen => Reaches.mono_pre (by sep_perm) (hk bs hlen))

theorem reaches_forget_ptsTo_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} (addr : BitVec 64) {bs : List (BitVec 8)} (len : Nat)
    {post : BitVec 64 → SepProp} (hlen : bs.length = len)
    (hk : Reaches onExit pc (A ∗ B ∗ C ∗ ptsToUninit addr len ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ptsTo addr .full bs ∗ rest) post := by
  subst hlen; refine Reaches.bupd_left (Q := A ∗ B ∗ C ∗ ptsToUninit addr bs.length ∗ rest) ?_ hk
  exact Entails.trans
    (sepConj_mono_right A (sepConj_mono_right B (sepConj_mono_right C
      (Entails.trans (sepConj_mono_left rest (ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ rest)))))
    (Entails.trans (sepConj_mono_right A (sepConj_mono_right B (bupd_frame_l C _)))
      (Entails.trans (sepConj_mono_right A (bupd_frame_l B _)) (bupd_frame_l A _)))

theorem reaches_forget_slice_at_7th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D E F rest : SepProp} (slicePtr d l : BitVec 64) {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ ptsToUninit slicePtr 16 ∗ rest) post) :
    Reaches onExit pc
      (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ ptsToU64 slicePtr .full d ∗ ptsToU64 (slicePtr + 8#64) .full l ∗ rest)
      post := by
  rw [← sepConj_assoc (ptsToU64 slicePtr .full d), ← ptsToU64_pair_eq slicePtr d l]
  exact Reaches.mono_pre
    (by sep_perm : (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ ptsTo slicePtr .full (leBytes64 d ++ leBytes64 l) ∗ rest) ⊢
      (A ∗ B ∗ (C ∗ D ∗ E ∗ F) ∗ ptsTo slicePtr .full (leBytes64 d ++ leBytes64 l) ∗ rest))
    (reaches_forget_ptsTo_4th slicePtr 16 (by simp [leBytes64]) (Reaches.mono_pre (by sep_perm) hk))

theorem reaches_wrap_err_5th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D rest : SepProp} {block : BitVec 64 → Nat → SepProp}
    {errPtr : BitVec 64} {kindBytes : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hkind : ProstKindNonOwning kindBytes)
    (hk : Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ ProstDecodeErrOwn block errPtr 0 ∗ rest) post) :
    Reaches onExit pc
      (A ∗ B ∗ C ∗ D ∗ ProstDecodeErrorInnerOwn block errPtr kindBytes 0 [] ∗ rest) post :=
  Reaches.mono_pre (sepConj_mono_right A (sepConj_mono_right B (sepConj_mono_right C
    (sepConj_mono_right D
      (sepConj_mono_left rest (prostDecodeErrOwn_of_inner_zero block errPtr kindBytes hkind)))))) hk

/-- Preservation of `x22..x28` and `d8..d15` across unspilled frames. -/
@[expose] def Saved22 (rb r : MachineRegs) : Prop :=
  r.x22 = rb.x22 ∧ r.x23 = rb.x23 ∧ r.x24 = rb.x24 ∧ r.x25 = rb.x25 ∧
    r.x26 = rb.x26 ∧ r.x27 = rb.x27 ∧ r.x28 = rb.x28 ∧
    r.simd.v8.truncate 64 = rb.simd.v8.truncate 64 ∧
    r.simd.v9.truncate 64 = rb.simd.v9.truncate 64 ∧
    r.simd.v10.truncate 64 = rb.simd.v10.truncate 64 ∧
    r.simd.v11.truncate 64 = rb.simd.v11.truncate 64 ∧
    r.simd.v12.truncate 64 = rb.simd.v12.truncate 64 ∧
    r.simd.v13.truncate 64 = rb.simd.v13.truncate 64 ∧
    r.simd.v14.truncate 64 = rb.simd.v14.truncate 64 ∧
    r.simd.v15.truncate 64 = rb.simd.v15.truncate 64

theorem Saved22.refl (rb : MachineRegs) : Saved22 rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Saved22.ofCall {rb r1 r2 : MachineRegs} (h1 : Saved22 rb r1)
    (h2 : CalleeSavedPreserved r1 r2) : Saved22 rb r2 := by
  rcases h1 with ⟨e22, e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  exact ⟨h2.x22_eq.trans e22, h2.x23_eq.trans e23, h2.x24_eq.trans e24, h2.x25_eq.trans e25,
    h2.x26_eq.trans e26, h2.x27_eq.trans e27, h2.x28_eq.trans e28, h2.d8_eq.trans d8,
    h2.d9_eq.trans d9, h2.d10_eq.trans d10, h2.d11_eq.trans d11, h2.d12_eq.trans d12,
    h2.d13_eq.trans d13, h2.d14_eq.trans d14, h2.d15_eq.trans d15⟩

theorem Saved22.toCalleeSaved {rb r : MachineRegs} (h : Saved22 rb r) :
    CalleeSavedPreserved
      { rb with x19 := r.x19, x20 := r.x20, x21 := r.x21, x29 := r.x29, sp := r.sp } r := by
  rcases h with ⟨e22, e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  exact CalleeSavedPreserved.mk rfl rfl rfl e22 e23 e24 e25 e26 e27 e28 rfl rfl
    d8 d9 d10 d11 d12 d13 d14 d15

abbrev ErrFromHyp (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (sn : Nat) : Prop :=
  ∀ (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx
      (prostDecodeErrorFromSpec heap block kindPtr .full kindBytes pa sa sn)

end LibsignalBinary.Proofs.Spqr.ProtoVarintDecBase
