/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.TripleRatchet.LibsignalTripleRatchetProst -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import

/-!
# Shared Varint Decoding Helpers & `decode_varint_slice` Base (`Protocol.CodecsProst2`)

Proves the `decodeVarint` ↔ `varintSlow` equivalence, fast-cascade `BitVec` lemmas, framing helpers,
and the `+0x240` error epilogue of `decodeVarintSliceAtom` (`P044`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsProst2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepExists sepExists_intro
  sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left
  sepConj_mono_left sepConj_mono_right
  sepConj_assoc bupd_frame_l bupd_frame_r ptsTo_uninit_of_full ptsTo_append ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (decodeVarint decodeVarintAux)
open CryptoVerification.LibsignalTripleRatchet (varintSlow varintSlowAux)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord ProstKindNonOwning ProstDecodeErrorInnerOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  decodeVarintSliceAtom ProstDecodeErr0Own decodeVarintSliceSpec
)

attribute [local simp]
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30

/-! ## 1. Framing, Cursor, Callee-Saved, & `ProstDecodeErr0Own` Helpers -/

theorem prostDecodeErr0Own_of_inner (block : BitVec 64 → Nat → SepProp)
    (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) (hk : ProstKindNonOwning kindBytes) :
    ProstDecodeErrorInnerOwn block boxPtr kindBytes 0 [] ⊢
      ProstDecodeErr0Own block boxPtr :=
  Entails.trans (pure_sepConj_intro_left hk Entails.rfl)
    (sepExists_intro (fun kb => ⌜ProstKindNonOwning kb⌝ ∗
      ProstDecodeErrorInnerOwn block boxPtr kb 0 []) kindBytes)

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

theorem bv64_ofNat_ne_zero {n : Nat} (hpos : 0 < n) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro heq; have h := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at h; exact Nat.ne_of_gt hpos h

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
    (hpad : padBs.length = 40) (hk : k < 11)
    (hw : w = speTagBaseWord + BitVec.ofNat 64 k) :
    ProstKindNonOwning (leBytes64 w ++ padBs) := by
  have hl8 : (leBytes64 w).length = 8 := by simp [leBytes64]
  refine ⟨by rw [List.length_append, hl8, hpad], k, hk, ?_⟩
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), hw]

theorem ptsToU64_pair_eq (p a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := by
  have hl8 : (leBytes64 a).length = 8 := by simp [leBytes64]
  rw [ptsTo_append (by simp [leBytes64]), hl8]; rfl

theorem slice16_to_uninit (slicePtr a b : BitVec 64) :
    (ptsToU64 slicePtr .full a ∗ ptsToU64 (slicePtr + 8#64) .full b) ⊢
      AtomSep.bupd (ptsToUninit slicePtr 16) := by
  rw [← ptsToU64_pair_eq]
  have hl16 : (leBytes64 a ++ leBytes64 b).length = 16 := by simp [leBytes64]
  rw [← hl16]
  exact ptsTo_uninit_of_full slicePtr _

theorem reaches_pull_pure_4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜P⌝ ∗ rest)) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

theorem reaches_pull_exists_4 {α : Sort _} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x, Reaches onExit pc (A ∗ B ∗ C ∗ (Φ x ∗ rest)) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ((∃ₛ x, Φ x) ∗ rest)) post := by
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right,
      sepExists_sepConj_right]
  exact Reaches.exists_left hk

theorem reaches_perm_from_2nd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest Q_rest : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ Q_rest) post) (hperm : rest ⊢ Q_rest) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hperm)) h

theorem reaches_to_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest : SepProp} {post : BitVec 64 → SepProp}
    (k : ∃ Q_rest, Reaches onExit pc (ctx ∗ regsOwn r ∗ Q_rest) post ∧ (rest ⊢ Q_rest)) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  let ⟨_, hh, hp⟩ := k; reaches_perm_from_2nd hh hp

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

theorem reaches_forget_ptsTo_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    {post : BitVec 64 → SepProp} (hlen : bs.length = n) (hextract : P ⊢ ptsTo addr .full bs ∗ F)
    (hk : Reaches onExit pc (ptsToUninit addr n ∗ F) post) : Reaches onExit pc P post := by
  rw [← hlen] at hk
  exact Reaches.mono_pre hextract (Reaches.bupd_left
    (Entails.trans (sepConj_mono_left F (ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ F)) hk)

theorem reaches_materialize_uninit_from_2nd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp}
    (addr : BitVec 64) (n : Nat) {post : BitVec 64 → SepProp}
    (hextract : rest ⊢ ptsToUninit addr n ∗ F)
    (hk : ∀ bs : List (BitVec 8), bs.length = n →
      Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsTo addr .full bs ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (P' := ptsToUninit addr n ∗ (ctx ∗ regsOwn r ∗ F))
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hextract)) (by sep_perm))
    (Reaches.materialize_uninit addr n fun bs hlen => Reaches.mono_pre (by sep_perm) (hk bs hlen))

theorem reaches_replace_from_2nd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest P Q F : SepProp} {post : BitVec 64 → SepProp}
    (himp : P ⊢ Q) (hextract : rest ⊢ P ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (Q ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  reaches_perm_from_2nd hk (Entails.trans hextract (sepConj_mono_left F himp))

theorem reaches_forget_ptsTo_from_2nd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp}
    (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat) {post : BitVec 64 → SepProp}
    (hlen : bs.length = n) (hextract : rest ⊢ ptsTo addr .full bs ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsToUninit addr n ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  rw [← hlen] at hk
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hextract)) ?_
  refine Reaches.bupd_left ?_ hk
  exact Entails.trans
    (sepConj_mono_right ctx (sepConj_mono_right (regsOwn r)
      (Entails.trans (sepConj_mono_left F (ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ F))))
    (Entails.trans (sepConj_mono_right ctx (bupd_frame_l (regsOwn r) _)) (bupd_frame_l ctx _))

theorem reaches_bupd_from_2nd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest P Q F : SepProp} {post : BitVec 64 → SepProp}
    (hbupd : P ⊢ AtomSep.bupd Q) (hextract : rest ⊢ P ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (Q ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hextract)) ?_
  refine Reaches.bupd_left ?_ hk
  exact Entails.trans
    (sepConj_mono_right ctx (sepConj_mono_right (regsOwn r)
      (Entails.trans (sepConj_mono_left F hbupd) (bupd_frame_r _ F))))
    (Entails.trans (sepConj_mono_right ctx (bupd_frame_l (regsOwn r) _)) (bupd_frame_l ctx _))

theorem reaches_wrap_err_5th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D rest : SepProp} {block : BitVec 64 → Nat → SepProp}
    {errPtr : BitVec 64} {kindBytes : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hkind : ProstKindNonOwning kindBytes)
    (hk : Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ ProstDecodeErr0Own block errPtr ∗ rest) post) :
    Reaches onExit pc
      (A ∗ B ∗ C ∗ D ∗ ProstDecodeErrorInnerOwn block errPtr kindBytes 0 [] ∗ rest) post :=
  Reaches.mono_pre (sepConj_mono_right A (sepConj_mono_right B (sepConj_mono_right C
    (sepConj_mono_right D
      (sepConj_mono_left rest (prostDecodeErr0Own_of_inner block errPtr kindBytes hkind)))))) hk

@[expose] def Saved23 (rb r : MachineRegs) : Prop :=
  r.x23 = rb.x23 ∧ r.x24 = rb.x24 ∧ r.x25 = rb.x25 ∧
    r.x26 = rb.x26 ∧ r.x27 = rb.x27 ∧ r.x28 = rb.x28 ∧
    r.simd.v8.truncate 64 = rb.simd.v8.truncate 64 ∧
    r.simd.v9.truncate 64 = rb.simd.v9.truncate 64 ∧
    r.simd.v10.truncate 64 = rb.simd.v10.truncate 64 ∧
    r.simd.v11.truncate 64 = rb.simd.v11.truncate 64 ∧
    r.simd.v12.truncate 64 = rb.simd.v12.truncate 64 ∧
    r.simd.v13.truncate 64 = rb.simd.v13.truncate 64 ∧
    r.simd.v14.truncate 64 = rb.simd.v14.truncate 64 ∧
    r.simd.v15.truncate 64 = rb.simd.v15.truncate 64

@[expose] def Saved22 (rb r : MachineRegs) : Prop :=
  r.x22 = rb.x22 ∧ Saved23 rb r

@[expose] def Saved21 (rb r : MachineRegs) : Prop :=
  r.x21 = rb.x21 ∧ Saved22 rb r

@[expose] def Saved19 (rb r : MachineRegs) : Prop :=
  r.x19 = rb.x19 ∧ r.x20 = rb.x20 ∧ Saved21 rb r

theorem Saved23.refl (rb : MachineRegs) : Saved23 rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Saved22.refl (rb : MachineRegs) : Saved22 rb rb := ⟨rfl, Saved23.refl rb⟩
theorem Saved21.refl (rb : MachineRegs) : Saved21 rb rb := ⟨rfl, Saved22.refl rb⟩
theorem Saved19.refl (rb : MachineRegs) : Saved19 rb rb := ⟨rfl, rfl, Saved21.refl rb⟩

theorem Saved23.toCalleeSaved {rb r : MachineRegs} (h : Saved23 rb r) :
    CalleeSavedPreserved
      { rb with x19 := r.x19, x20 := r.x20, x21 := r.x21, x22 := r.x22, x29 := r.x29, sp := r.sp } r := by
  rcases h with ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  exact CalleeSavedPreserved.mk rfl rfl rfl rfl e23 e24 e25 e26 e27 e28 rfl rfl
    d8 d9 d10 d11 d12 d13 d14 d15

theorem Saved21.toCalleeSaved {rb r : MachineRegs} (h : Saved21 rb r) :
    CalleeSavedPreserved
      { rb with x19 := r.x19, x20 := r.x20, x29 := r.x29, sp := r.sp } r := by
  rcases h with ⟨e21, e22, e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  exact CalleeSavedPreserved.mk rfl rfl e21 e22 e23 e24 e25 e26 e27 e28 rfl rfl
    d8 d9 d10 d11 d12 d13 d14 d15

theorem Saved19.toCalleeSaved {rb r : MachineRegs} (h : Saved19 rb r) :
    CalleeSavedPreserved { rb with x29 := r.x29, sp := r.sp } r := by
  rcases h with ⟨e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  exact CalleeSavedPreserved.mk e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 rfl rfl
    d8 d9 d10 d11 d12 d13 d14 d15

/-! ## 2. Pure `decodeVarint` ↔ `varintSlow` & Fast-Cascade Lemmas -/

theorem decodeVarintAux_suffix :
    ∀ (l : List (BitVec 8)) (i : Nat) (acc v : BitVec 64) (r : List (BitVec 8)),
      decodeVarintAux i acc l = some (v, r) → ∃ k, 1 ≤ k ∧ k ≤ l.length ∧ r = l.drop k
  | [], _, _, _, _, h => by simp [decodeVarintAux] at h
  | b :: rest, i, acc, v, r, h => by
    simp only [decodeVarintAux] at h
    by_cases hb : b.toNat ≤ 0x7F
    · simp only [hb, ite_true] at h
      by_cases hi : i = 9 ∧ 0x02 ≤ b.toNat
      · simp [hi] at h
      · simp only [hi, ite_false, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨1, Nat.le_refl _, by simp, by simp [h.2]⟩
    · simp only [hb, ite_false] at h
      by_cases hi : i = 9
      · simp [hi] at h
      · simp only [hi, ite_false] at h
        obtain ⟨k, hk1, hkl, hr⟩ := decodeVarintAux_suffix rest (i + 1) _ v r h
        exact ⟨k + 1, by omega, by simp; omega, by simp [hr]⟩

private theorem mask7f_eq : (0x7f#8 : BitVec 8) = 0x7F := rfl

private theorem varintSlowAux_eq :
    ∀ (l : List (BitVec 8)) (i : Nat) (acc : BitVec 64), i ≤ 9 →
      varintSlowAux i acc (l.take (10 - i)) =
        (decodeVarintAux i acc l).map (fun p => (p.1, i + (l.length - p.2.length)))
  | [], i, acc, _ => by simp [varintSlowAux, decodeVarintAux]
  | b :: rest, i, acc, _ => by
    have h10 : 10 - i = (9 - i) + 1 := by omega
    rw [h10, List.take_succ_cons]
    simp only [varintSlowAux, decodeVarintAux, mask7f_eq]
    by_cases hb : b.toNat ≤ 0x7F
    · simp only [hb, ite_true]
      by_cases hi : i = 9 ∧ 0x02 ≤ b.toNat
      · simp [hi]
      · simp only [hi, ite_false, Option.map_some, List.length_cons]; congr 2; omega
    · simp only [hb, ite_false]
      by_cases hi : i = 9
      · subst hi; simp [varintSlowAux]
      · simp only [hi, ite_false]
        have hrec := varintSlowAux_eq rest (i + 1) (acc ||| ((b &&& 0x7F).zeroExtend 64 <<< (7 * i)))
          (by omega)
        have h9 : 9 - i = 10 - (i + 1) := by omega
        rw [h9, hrec]
        cases hd : decodeVarintAux (i + 1) (acc ||| ((b &&& 0x7F).zeroExtend 64 <<< (7 * i))) rest with
        | none => rfl
        | some p =>
          obtain ⟨k, hk1, hkl, hr⟩ := decodeVarintAux_suffix rest (i + 1) _ p.1 p.2 hd
          simp only [Option.map_some, List.length_cons, hr, List.length_drop]; congr 2; omega

theorem varintSlow_some_iff (l : List (BitVec 8)) (v : BitVec 64) (k : Nat) :
    varintSlow l = some (v, k) ↔ 1 ≤ k ∧ k ≤ l.length ∧ decodeVarint l = some (v, l.drop k) := by
  have heq : varintSlow l = (decodeVarint l).map (fun p => (p.1, l.length - p.2.length)) := by
    unfold varintSlow decodeVarint
    have h := varintSlowAux_eq l 0 0#64 (by omega)
    simp only [Nat.sub_zero, Nat.zero_add] at h
    exact h
  rw [heq]
  constructor
  · intro h
    cases hd : decodeVarint l with
    | none => simp [hd] at h
    | some p =>
      simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨j, hj1, hjl, hr⟩ := decodeVarintAux_suffix l 0 0 p.1 p.2 hd
      have hk : k = j := by rw [← h.2, hr, List.length_drop]; omega
      subst hk; exact ⟨hj1, hjl, by rw [← h.1, ← hr]⟩
  · rintro ⟨_, hkl, hd⟩
    simp only [hd, Option.map_some, List.length_drop]; congr 2; omega

theorem decodeVarint_none_of_varintSlow_none {bs : List (BitVec 8)}
    (hnone : varintSlow bs = none) : decodeVarint bs = none := by
  cases hd : decodeVarint bs with
  | none => rfl
  | some p =>
    obtain ⟨val, rest⟩ := p
    obtain ⟨k, hk1, hkle, rfl⟩ := decodeVarintAux_suffix bs 0 0 val rest hd
    have hsome := (varintSlow_some_iff bs val k).mpr ⟨hk1, hkle, hd⟩
    rw [hnone] at hsome; cases hsome

@[expose] def bytePayload (b : BitVec 8) : Nat := (b &&& 0x7f#8).toNat

theorem bytePayload_eq_mod (b : BitVec 8) : bytePayload b = b.toNat % 128 := by
  dsimp [bytePayload]; exact Nat.and_two_pow_sub_one_eq_mod b.toNat 7

theorem bytePayload_lt (b : BitVec 8) : bytePayload b < 128 := by rw [bytePayload_eq_mod]; omega

theorem byte_toNat_of_bit7_false {b : BitVec 8} (hf : b.getLsbD 7 = false) :
    b.toNat = bytePayload b ∧ b.toNat ≤ 0x7F := by
  have hlt256 := b.isLt; have htb : b.toNat.testBit 7 = false := hf
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at htb; rw [bytePayload_eq_mod]
  exact ⟨by omega, by omega⟩

theorem byte_toNat_of_bit7_true {b : BitVec 8} (ht : b.getLsbD 7 = true) :
    b.toNat = bytePayload b + 128 ∧ ¬ (b.toNat ≤ 0x7F) := by
  have hlt256 := b.isLt; have htb : b.toNat.testBit 7 = true := ht
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at htb; rw [bytePayload_eq_mod]
  exact ⟨by omega, by omega⟩

theorem bv64_or_shift_eq_ofNat {acc s : Nat} (b : BitVec 8) (hacc : acc < 2 ^ s) :
    BitVec.ofNat 64 acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< s) =
      BitVec.ofNat 64 (acc + bytePayload b * 2 ^ s) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hze : ((b &&& 0x7f#8).zeroExtend 64).toNat = bytePayload b := BitVec.toNat_setWidth_of_le (by omega)
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases his : i < s
  · simp only [his, decide_true, Bool.not_true, Bool.false_and, Bool.or_false,
      BitVec.getLsbD_ofNat, hi, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ s = 2 ^ i * 2 ^ (s - i) := by rw [← Nat.pow_add]; congr 1; omega
    have hrew : acc + bytePayload b * 2 ^ s = acc + (bytePayload b * 2 ^ (s - i)) * 2 ^ i := by rw [hpow]; ring
    obtain ⟨d, hd⟩ : ∃ d, s - i = d + 1 := ⟨s - i - 1, by omega⟩
    have hmul2 : bytePayload b * 2 ^ (s - i) = 2 * (bytePayload b * 2 ^ d) := by rw [hd, Nat.pow_succ]; ring
    rw [hrew, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), hmul2, Nat.add_mul_mod_self_left]
  · simp only [his, decide_false, Bool.not_false, Bool.true_and]
    have hacc_bit : (BitVec.ofNat 64 acc).getLsbD i = false := by
      simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
      have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : s ≤ i)
      rw [Nat.div_eq_of_lt (by omega)]; simp
    rw [hacc_bit, Bool.false_or,
      show ((b &&& 0x7f#8).zeroExtend 64).getLsbD (i - s) = (bytePayload b).testBit (i - s) by rw [← hze]; rfl]
    simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 2 ^ s * 2 ^ (i - s) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos s),
      Nat.div_eq_of_lt hacc, Nat.zero_add]

theorem signExtend64_bit63 (b : BitVec 8) : (b.signExtend 64).getLsbD 63 = b.getLsbD 7 := by
  rw [BitVec.getLsbD_signExtend]; simp [BitVec.msb_eq_getLsbD_last]

theorem signExtend32_ze64_bit31 (b : BitVec 8) :
    ((b.signExtend 32).zeroExtend 64).getLsbD 31 = b.getLsbD 7 := by
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [BitVec.msb_eq_getLsbD_last]

theorem trunc32_and64 (x m : BitVec 64) : (x &&& m).truncate 32 = x.truncate 32 &&& m.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi]

theorem trunc32_ze64 (w : BitVec 32) : (w.zeroExtend 64).truncate 32 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]

theorem signExtend32_and_ff (b : BitVec 8) : (b.signExtend 32 &&& 0xff#32) = b.zeroExtend 32 := by
  have htr : (b.signExtend 32).setWidth 8 = b := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]; simp [hi, show i < 32 by omega]
  have h8 := BitVec.toNat_setWidth 8 (b.signExtend 32)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xff#32).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by omega)),
    ← h8, htr]

theorem wmask_ff_eq (b : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (b.signExtend 32) &&& 1095216660735#64) = b.zeroExtend 32 := by
  rw [trunc32_and64, trunc32_ze64]; exact signExtend32_and_ff b

theorem ubfm_lsl7_eq (w : BitVec 32) :
    BitVec.truncate 32 (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 w <<< 7)) else
      BitVec.zeroExtend 64 (BitVec.truncate 32 ((BitVec.zeroExtend 64 w &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 25 - 1)) <<< 7))) = w <<< 7 := by
  change BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 w <<< 7))) = w <<< 7
  rw [trunc32_ze64]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
  by_cases h7 : i < 7 <;> simp [hi, h7, show i < 64 by omega, show i - 7 < 64 by omega]

theorem signExtend64_trunc8 (b : BitVec 8) : (b.signExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]; simp [hi, show i < 64 by omega]

theorem wmask_7f_eq (b : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (b.signExtend 64 &&& 545460846719#64)) =
      BitVec.ofNat 64 (bytePayload b) := by
  rw [trunc32_and64]
  have htr : ((b.signExtend 64).truncate 32).setWidth 8 = b := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_setWidth, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
    simp [hi, show i < 32 by omega, show i < 64 by omega]
  have h8 := BitVec.toNat_setWidth 8 ((b.signExtend 64).truncate 32)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_and,
    show (BitVec.truncate 32 545460846719#64).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hm : ((b.signExtend 64).truncate 32).toNat % 128 =
      (((b.signExtend 64).truncate 32).toNat % 2 ^ 8) % 128 := by omega
  rw [hm, ← h8, htr, ← bytePayload_eq_mod, BitVec.toNat_ofNat]

theorem wmask_7f_se32_eq (b : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (b.signExtend 32) &&& 545460846719#64)) =
      BitVec.ofNat 64 (bytePayload b) := by
  have hse : (b.signExtend 64).truncate 32 = b.signExtend 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, BitVec.getLsbD_signExtend]
    simp [hi, show i < 64 by omega]
  rw [← wmask_7f_eq b, trunc32_and64, trunc32_ze64, trunc32_and64, hse]

theorem signExtend64_of_bit7_false {b : BitVec 8} (hf : b.getLsbD 7 = false) :
    b.signExtend 64 = BitVec.ofNat 64 (bytePayload b) := by
  have hmsb : b.msb = false := by rw [BitVec.msb_eq_getLsbD_last, hf]
  have hse : b.signExtend 64 = b.zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_signExtend, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
    by_cases hi8 : i < 8
    · simp [hi, hi8]
    · rw [BitVec.getLsbD_of_ge b i (by omega)]; simp [hmsb, hi, hi8]
  rw [hse]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, (byte_toNat_of_bit7_false hf).1, BitVec.toNat_ofNat]

theorem ze64_of_toNat32 {w : BitVec 32} {n : Nat} (hw : w.toNat = n) :
    w.zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hw]

theorem bv64_add_shiftLeft {lo hi s : Nat} (hfit : lo + hi * 2 ^ s < 2 ^ 64) :
    BitVec.ofNat 64 lo + (BitVec.ofNat 64 hi <<< s) = BitVec.ofNat 64 (lo + hi * 2 ^ s) := by
  have hhi_sh : hi * 2 ^ s < 2 ^ 64 := by omega
  have hhi := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right hi (Nat.two_pow_pos s)) hhi_sh
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : lo < 2 ^ 64), Nat.mod_eq_of_lt hhi,
    Nat.mod_eq_of_lt hhi_sh, Nat.mod_eq_of_lt hfit]

abbrev decAux (k acc : Nat) (rem : List (BitVec 8)) : Option (BitVec 64 × List (BitVec 8)) :=
  decodeVarintAux k (BitVec.ofNat 64 acc) rem

theorem decAux_true {k acc : Nat} {b : BitVec 8} {rem : List (BitVec 8)}
    (hk : k < 9) (hacc : acc < 2 ^ (7 * k)) (ht : b.getLsbD 7 = true) :
    decAux k acc (b :: rem) = decAux (k + 1) (acc + bytePayload b * 2 ^ (7 * k)) rem := by
  dsimp only [decAux, decodeVarintAux]
  have hk9 : k ≠ 9 := by omega
  simp only [(byte_toNat_of_bit7_true ht).2, ↓reduceIte, hk9, ← mask7f_eq,
    bv64_or_shift_eq_ofNat b hacc]

theorem decAux_false {k acc : Nat} {b : BitVec 8} {rem : List (BitVec 8)}
    (hk : k < 9) (hacc : acc < 2 ^ (7 * k)) (hf : b.getLsbD 7 = false) :
    decAux k acc (b :: rem) = some (BitVec.ofNat 64 (acc + bytePayload b * 2 ^ (7 * k)), rem) := by
  dsimp only [decAux, decodeVarintAux]
  have hn9 : ¬ (k = 9 ∧ 0x02 ≤ b.toNat) := fun ⟨h9, _⟩ => by omega
  simp only [(byte_toNat_of_bit7_false hf).2, ↓reduceIte, hn9, ← mask7f_eq,
    bv64_or_shift_eq_ofNat b hacc]

theorem decAux_9_err {acc : Nat} {b : BitVec 8} {rem : List (BitVec 8)}
    (hge2 : 2 ≤ b.toNat) : decAux 9 acc (b :: rem) = none := by
  dsimp only [decAux, decodeVarintAux]
  by_cases hb : b.toNat ≤ 0x7F <;> simp [hb, show 0x02 ≤ b.toNat from hge2]

theorem decAux_9_ok {acc : Nat} {b : BitVec 8} {rem : List (BitVec 8)}
    (hacc : acc < 2 ^ 63) (hle1 : b.toNat ≤ 1) :
    decAux 9 acc (b :: rem) = some (BitVec.ofNat 64 (acc + b.toNat * 2 ^ 63), rem) ∧
      (BitVec.ofNat 64 acc ||| (b.zeroExtend 64 <<< 63)) = BitVec.ofNat 64 (acc + b.toNat * 2 ^ 63) := by
  have hb7f : b.toNat ≤ 0x7F := by omega
  have hn2 : ¬ (0x02 ≤ b.toNat) := by omega
  have hbp : bytePayload b = b.toNat := by rw [bytePayload_eq_mod]; omega
  have hmask : (b &&& 0x7f#8) = b := BitVec.eq_of_toNat_eq hbp
  refine ⟨?_, ?_⟩
  · dsimp only [decAux, decodeVarintAux]
    simp only [hb7f, ↓reduceIte, true_and, hn2, ← mask7f_eq, show 7 * 9 = 63 from rfl]
    rw [bv64_or_shift_eq_ofNat b hacc, hbp]
  · conv => lhs; arg 2; arg 1; rw [← hmask]
    rw [bv64_or_shift_eq_ofNat b hacc, hbp]

theorem ptsTo_peel_at (dataPtr : BitVec 64) (dq : Dfrac) (off : Nat)
    (b : BitVec 8) (rest : List (BitVec 8)) (hoff1 : off + 1 < 2 ^ 64) (hsum : 1 + rest.length ≤ 2 ^ 64) :
    ptsTo (dataPtr + BitVec.ofNat 64 off) dq (b :: rest) =
      (ptsTo (dataPtr + BitVec.ofNat 64 off) dq [b] ∗ ptsTo (dataPtr + BitVec.ofNat 64 (off + 1)) dq rest) := by
  have h := ptsTo_append (addr := dataPtr + BitVec.ofNat 64 off) (dq := dq) (bs1 := [b]) (bs2 := rest) hsum
  have hadd : dataPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 ([b] : List (BitVec 8)).length =
      dataPtr + BitVec.ofNat 64 (off + 1) := by
    simp only [List.length_singleton]; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64)]
  simpa [hadd] using h

theorem ptsTo_split_last_at_m1 (dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hne : bs ≠ []) (hbs_lt : bs.length < 2 ^ 64) :
    ∃ pLast : BitVec 64, dataPtr + BitVec.ofNat 64 bs.length = pLast + 1#64 ∧
      ptsTo dataPtr dq bs = (ptsTo dataPtr dq bs.dropLast ∗ ptsTo pLast dq [bs.getLast hne]) := by
  have hpos : 0 < bs.length := List.length_pos_iff.mpr hne
  refine ⟨dataPtr + BitVec.ofNat 64 (bs.length - 1), ?_, ?_⟩
  · rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hbs_lt, Nat.mod_eq_of_lt (by omega : bs.length - 1 < 2 ^ 64)]
    change bs.length = (bs.length - 1 + 1) % 2 ^ 64
    rw [show bs.length - 1 + 1 = bs.length by omega, Nat.mod_eq_of_lt hbs_lt]
  · have hbs_eq := (List.dropLast_concat_getLast hne).symm
    have h := ptsTo_append (addr := dataPtr) (dq := dq) (bs1 := bs.dropLast) (bs2 := [bs.getLast hne])
      (by simp; omega)
    rw [← hbs_eq, List.length_dropLast] at h; exact h

/-! ## 3. `decode_varint_slice` Frame, Post Rewrites, & `+0x240` Error Epilogue -/

@[expose] def SliceFrame (heap : Nat → Nat → SepProp) (sretPtr : BitVec 64)
    (pa sa sn : Nat) (rb : MachineRegs) (mem : SepProp) : SepProp :=
  StackBelow (rb.sp - 80#64) (80 + 32 + sn - 80) ∗
    ptsToUninit (rb.sp - 80#64) 64 ∗
    ptsTo (rb.sp - 80#64 + 64#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
    ptsToUninit sretPtr 24 ∗ mem ∗ heap pa sa

@[expose] def SlicePost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (pa sa sn : Nat) (rb : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' => ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb.sp (80 + 32 + sn) ∗
    (decodeVarintSliceSpec heap block sretPtr dataPtr dq bs pa sa sn).post rb rb'

theorem slicePost_some (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs bs' : List (BitVec 8))
    (val : BitVec 64) (k pa sa sn : Nat) (rb : MachineRegs)
    (hdec : decodeVarint bs = some (val, bs')) (hk : bs.length - bs'.length = k) :
    SlicePost heap block sretPtr dataPtr dq bs pa sa sn rb =
      fun pc' => ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' => ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp (80 + 32 + sn) ∗
        (ptsToU64 sretPtr .full 0#64 ∗
          ptsToU64 (sretPtr + 8#64) .full val ∗
          ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 k) ∗
          ptsTo dataPtr dq bs ∗ heap pa sa) := by
  ext pc'; dsimp only [SlicePost, decodeVarintSliceSpec]; rw [hdec]; dsimp only; rw [hk]

theorem slicePost_none (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (pa sa sn : Nat) (rb : MachineRegs) (hdec : decodeVarint bs = none) :
    SlicePost heap block sretPtr dataPtr dq bs pa sa sn rb =
      fun pc' => ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' => ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp (80 + 32 + sn) ∗
        (sepExists fun boxPtr => sepExists fun pad8 =>
          ⌜pad8.length = 8⌝ ∗
          ptsToU64 sretPtr .full 1#64 ∗
          ptsToU64 (sretPtr + 8#64) .full boxPtr ∗
          ptsTo (sretPtr + 16#64) .full pad8 ∗
          ProstDecodeErr0Own block boxPtr ∗
          ptsTo dataPtr dq bs ∗
          heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)) := by
  ext pc'; dsimp only [SlicePost, decodeVarintSliceSpec]; rw [hdec]

theorem sret24_split_8_16 {sretPtr : BitVec 64} (_hb : sretPtr.toNat + 24 ≤ 2 ^ 64) :
    ptsToUninit sretPtr 24 = (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 16) :=
  ptsToUninit_add (addr := sretPtr) (m := 8) (n := 16) (by decide)

theorem sret24_split_16_8 {sretPtr : BitVec 64} (_hb : sretPtr.toNat + 24 ≤ 2 ^ 64) :
    ptsToUninit sretPtr 24 = (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8) :=
  ptsToUninit_add (addr := sretPtr) (m := 16) (n := 8) (by decide)

theorem sret_ok_pair (sretPtr val kWord : BitVec 64) :
    ptsTo (sretPtr + 8#64) .full (leBytes64 val ++ leBytes64 kWord) =
      (ptsToU64 (sretPtr + 8#64) .full val ∗ ptsToU64 (sretPtr + 16#64) .full kWord) := by
  rw [ptsToU64_pair_eq (sretPtr + 8#64) val kWord,
    show (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 by rw [BitVec.add_assoc]; rfl]

theorem sp64_split (sp0 : BitVec 64) :
    ptsToUninit sp0 64 =
      (ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 8#64) 8 ∗ ptsToUninit (sp0 + 16#64) 48) := by
  have h1 := ptsToUninit_add (addr := sp0) (m := 8) (n := 56) (by decide)
  have h2 := ptsToUninit_add (addr := sp0 + 8#64) (m := 8) (n := 48) (by decide)
  rw [show (sp0 + 8#64) + 8#64 = sp0 + 16#64 by rw [BitVec.add_assoc]; rfl] at h2
  rw [h1, h2]

theorem slice_err_at_240 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {sretPtr dataPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {pa sa : Nat} {rb rbCur : MachineRegs} {mem : SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 80 ≤ rb.sp.toNat)
    (hsret24 : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa) (hdec : decodeVarint bs = none)
    (hcs : Saved19 rb rbCur) (hcode : ctx ⊢ CodeAtomLoaded decodeVarintSliceAtom pl)
    (hven : pl.veneerAt decodeVarintSliceAtom.id 0x24c = none)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hspCur : rbCur.sp = rb.sp - 80#64) (hmem : mem ⊢ ptsTo dataPtr dq bs) :
    Reaches onExit (pl.atomAddr decodeVarintSliceAtom.id + 0x240#64)
      (ctx ∗ regsOwn rbCur ∗
        (StackBelow (rb.sp - 80#64) (80 + 32 + m.mallocStackNeed - 80) ∗
          ptsToUninit (rb.sp - 80#64) 8 ∗
          ptsTo (rb.sp - 80#64 + 8#64) .full (leBytes64 sretPtr) ∗
          ptsToUninit (rb.sp - 80#64 + 16#64) 48 ∗
          ptsTo (rb.sp - 80#64 + 64#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
          ptsToUninit sretPtr 24 ∗ mem ∗ m.Heap pa sa))
      (SlicePost m.Heap m.Block sretPtr dataPtr dq bs pa sa m.mallocStackNeed rb) := by
  have _hcs := hcs.toCalleeSaved; cases rbCur; dsimp only at hspCur _hcs; rw [hspCur] at _hcs ⊢
  refine reaches_perm_from_2nd ?_
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hmem)))))))
  rw [slicePost_none m.Heap m.Block sretPtr dataPtr dq bs pa sa m.mallocStackNeed rb hdec,
    sret24_split_16_8 hsret24]
  have hu48 : ptsToUninit (rb.sp - 80#64 + 16#64) 48 =
      (ptsToUninit (rb.sp - 80#64 + 16#64) 8 ∗ ptsToUninit (rb.sp - 80#64 + 24#64) 40) := by
    have h := ptsToUninit_add (addr := rb.sp - 80#64 + 16#64) (m := 8) (n := 40) (by decide)
    rw [show (rb.sp - 80#64 + 16#64) + 8#64 = rb.sp - 80#64 + 24#64 by rw [BitVec.add_assoc]; rfl] at h
    exact h
  rw [hu48]; sym_steps
  refine reaches_materialize_uninit_from_2nd (rb.sp - 80#64 + 24#64) 40
    (by sep_frame; exact Entails.rfl) fun pad40 hpad40 => ?_
  have hmerge48 : (ptsTo (rb.sp - 80#64 + 16#64) .full (leBytes64 0x8000000000000001#64) ∗
      ptsTo (rb.sp - 80#64 + 24#64) .full pad40) =
      ptsTo (rb.sp - 80#64 + 16#64) .full (leBytes64 0x8000000000000001#64 ++ pad40) := by
    have hl8 : (leBytes64 0x8000000000000001#64).length = 8 := by simp [leBytes64]
    have h := ptsTo_append (addr := rb.sp - 80#64 + 16#64) (dq := .full)
      (bs1 := leBytes64 0x8000000000000001#64) (bs2 := pad40) (by rw [hl8, hpad40]; decide)
    rw [hl8, show (rb.sp - 80#64 + 16#64) + 8#64 = rb.sp - 80#64 + 24#64 by rw [BitVec.add_assoc]; rfl] at h
    exact h.symm
  refine reaches_replace_from_2nd (Entails.of_eq hmerge48) (by sep_frame; exact Entails.rfl) ?_
  have hpure_call : (rb.sp - 80#64 + 16#64).toNat + 48 ≤ 2 ^ 64 ∧
      (leBytes64 0x8000000000000001#64 ++ pad40).length = 48 ∧
      mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa := by
    have hsp_lt := rb.sp.isLt
    have hsub := BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (80#64).toNat ≤ rb.sp.toNat from hsp_bound))
    have hadd16 : (rb.sp - 80#64 + 16#64).toNat = rb.sp.toNat - 80 + 16 := by
      rw [BitVec.toNat_add, hsub]
      simp only [BitVec.toNat_ofNat]
      omega
    exact ⟨by rw [hadd16]; omega, by rw [List.length_append, hpad40]; rfl, hbudget.1, hbudget.2⟩
  sym_call (hwire.prost_err_from_ok (rb.sp - 80#64 + 16#64) .full
    (leBytes64 0x8000000000000001#64 ++ pad40) pa sa)
  refine reaches_forget_ptsTo_from_2nd (rb.sp - 80#64 + 16#64)
    (leBytes64 0x8000000000000001#64 ++ pad40) 48
    (by rw [List.length_append, hpad40]; rfl) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_replace_from_2nd
    (prostDecodeErr0Own_of_inner m.Block _ _
      (prostKindNonOwning_of_word pad40 hpad40 (k := 1) (by omega) rfl))
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps
  refine reaches_materialize_uninit_from_2nd (sretPtr + 16#64) 8
    (by sep_frame; exact Entails.rfl) fun pad8 hpad8 => ?_
  sym_stack_free
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl,
    ptsToU64_pair_eq sretPtr 1#64]
  sym_ret
  have _ := hpad8
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  refine Entails.trans ?_ (sepExists_intro _ rb_ret.x0)
  refine Entails.trans ?_ (sepExists_intro _ pad8)
  sep_frame

end LibsignalBinary.Proofs.Protocol.CodecsProst2
