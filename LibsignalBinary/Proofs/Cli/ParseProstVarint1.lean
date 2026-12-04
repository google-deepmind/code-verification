/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.TripleRatchet.LibsignalTripleRatchetProst -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import

/-!
# `libsignal_cli` `prost::encoding::varint::decode_varint` Base & Clone Transfer (`Cli.ParseProstVarint1`)

Defines `CliProstBufCursorOwn`, `CliProstDecodeErr0Own`, and `cliProstDecodeVarintSpec` directly
over `CryptoVerification.LibsignalProtoCodec.decodeVarint`, proves shared pure `BitVec`/framing
lemmas, and provides the generic `LinkPlacement` clone-transfer lemma `codeAtomLoaded_rebindAtoms`
used across `ParseProstVarint`, `ParseProstSkip`, and `ParseProstBytes`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseProstVarint1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec SepProp Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepExists sepExists_intro sepExists_elim sepExists_mono
  pure_sepConj_intro_left pure_sepConj_elim_left sepConj_mono_left sepConj_mono_right ptsTo_append
)
open Carbon.ObjLink (
  AtomId TargetRef RelocSite CodeAtom LinkPlacement CodeAtomLoaded
  relocSiteAt relaxableAdrpAddAt relaxableGotPairAt relaxableTlsIePairAt
  singleRelocRealizesWord codeAtomRealizesWords codeAtomRealizesSlice
  relocSiteAt_some
)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (decodeVarint decodeVarintAux)
open CryptoVerification.LibsignalTripleRatchet (varintSlow varintSlowAux)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord ProstStackEntry ProstKindNonOwning ProstDecodeErrorInnerOwn
)
open LibsignalBinary.Generated.Cli (
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs1I412x8Eqqt_13libsignal_cliAtom
)

abbrev cliDecodeVarintAtom :=
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs1I412x8Eqqt_13libsignal_cliAtom

/-! ## 1. Cursor & `DecodeError` Envelopes + `cliProstDecodeVarintSpec` -/

/-- Two-level `&mut &[u8]` cursor (`bufPtrPtr ↦ slicePtr`, `slicePtr ↦ (dataPtr, bs.length)`). -/
@[expose] def CliProstBufCursorOwn (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (bs : List (BitVec 8)) : SepProp :=
  ⌜bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
    dataPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
  ptsToU64 bufPtrPtr .full slicePtr ∗
  ptsToU64 slicePtr .full dataPtr ∗
  ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length)

/-- Fresh `Box<prost::error::Inner>` with non-owning `DecodeErrorKind`, `cap = 0`, and `es = []`. -/
@[expose] def CliProstDecodeErr0Own (block : BitVec 64 → Nat → SepProp)
    (boxPtr : BitVec 64) : SepProp :=
  ∃ₛ kindBytes : List (BitVec 8),
    ⌜ProstKindNonOwning kindBytes⌝ ∗
    ProstDecodeErrorInnerOwn block boxPtr kindBytes 0 []

theorem cliProstDecodeErr0Own_of_inner (block : BitVec 64 → Nat → SepProp)
    (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) (hk : ProstKindNonOwning kindBytes) :
    ProstDecodeErrorInnerOwn block boxPtr kindBytes 0 [] ⊢
      CliProstDecodeErr0Own block boxPtr :=
  Entails.trans (pure_sepConj_intro_left hk Entails.rfl)
    (sepExists_intro (fun kb => ⌜ProstKindNonOwning kb⌝ ∗
      ProstDecodeErrorInnerOwn block boxPtr kb 0 []) kindBytes)

private theorem prostDecodeErrorInnerOwn_peek_nz (block : BitVec 64 → Nat → SepProp)
    (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) :
    ProstDecodeErrorInnerOwn block boxPtr kindBytes 0 [] ⊢
      ⌜boxPtr ≠ 0#64⌝ ∗ ProstDecodeErrorInnerOwn block boxPtr kindBytes 0 [] := by
  unfold ProstDecodeErrorInnerOwn
  refine sepExists_elim fun sp => pure_sepConj_elim_left fun hbnd => ?_
  refine pure_sepConj_intro_left hbnd.1 ?_
  let body : BitVec 64 → SepProp := fun stackPtr =>
    ⌜boxPtr ≠ 0#64 ∧ boxPtr.toNat % 16 = 0 ∧ boxPtr.toNat + 72 ≤ USER_VA_LIMIT ∧
      boxPtr.toNat + 72 ≤ 2 ^ 64 ∧ kindBytes.length = 48⌝ ∗
    ptsToU64 boxPtr .full (BitVec.ofNat 64 0) ∗
    ptsToU64 (boxPtr + 8#64) .full stackPtr ∗
    ptsToU64 (boxPtr + 16#64) .full (BitVec.ofNat 64 ([] : List ProstStackEntry).length) ∗
    ptsTo (boxPtr + 24#64) .full kindBytes ∗
    block boxPtr 72 ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.ProstStackBufOwn block 0 stackPtr []
  exact Entails.trans (pure_sepConj_intro_left hbnd Entails.rfl) (sepExists_intro body sp)

theorem cliProstDecodeErr0Own_peek_nz (block : BitVec 64 → Nat → SepProp) (boxPtr : BitVec 64) :
    CliProstDecodeErr0Own block boxPtr ⊢
      ⌜boxPtr ≠ 0#64⌝ ∗ CliProstDecodeErr0Own block boxPtr := by
  unfold CliProstDecodeErr0Own
  refine sepExists_elim fun kb => pure_sepConj_elim_left fun hkind => ?_
  refine Entails.trans (prostDecodeErrorInnerOwn_peek_nz block boxPtr kb) ?_
  refine pure_sepConj_elim_left fun hnz => pure_sepConj_intro_left hnz ?_
  exact Entails.trans (pure_sepConj_intro_left hkind Entails.rfl)
    (sepExists_intro (fun kb' => ⌜ProstKindNonOwning kb'⌝ ∗
      ProstDecodeErrorInnerOwn block boxPtr kb' 0 []) kb)

/-- `AbiSpec` for `prost::encoding::varint::decode_varint` (`libsignal_cli` instance), stated
directly over `CryptoVerification.LibsignalProtoCodec.decodeVarint`. -/
@[expose] def cliProstDecodeVarintSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail mallocStackNeed : Nat) : AbiSpec where
  stackNeed := 160 + mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = bufPtrPtr ∧ mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
    CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗
    heap physAvail slotsAvail
  post := fun _ rb' =>
    match decodeVarint bs with
    | some (val, bs') =>
      ⌜rb'.x0 = 0#64 ∧ rb'.x1 = val⌝ ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
      ptsTo dataPtr dq bs ∗
      heap physAvail slotsAvail
    | none =>
      ⌜rb'.x0 = 1#64⌝ ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToUninit slicePtr 16 ∗
      ptsTo dataPtr dq bs ∗
      CliProstDecodeErr0Own block rb'.x1 ∗
      heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)

theorem cliProstDecodeVarintSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (pa sa sn : Nat) :
    (cliProstDecodeVarintSpec heap block bufPtrPtr slicePtr dataPtr dq bs pa sa sn).FrameX16 := by
  refine ⟨fun _ _ => rfl, fun _ _ _ => ?_⟩
  cases decodeVarint bs <;> rfl

theorem cliProstDecodeVarintSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (pa sa sn : Nat) :
    (cliProstDecodeVarintSpec heap block bufPtrPtr slicePtr dataPtr dq bs pa sa sn).FrameX30 := by
  refine ⟨fun _ _ => rfl, fun _ _ _ => ?_⟩
  cases decodeVarint bs <;> rfl

/-! ## 2. Framing, Cursor, Callee-Saved, & Non-Owning Kind Helpers -/

theorem bv64_ofNat_sub {n k : Nat} (hle : k ≤ n) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 k = BitVec.ofNat 64 (n - k) := by
  have hk : k < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  have hle_bv : BitVec.ofNat 64 k ≤ BitVec.ofNat 64 n := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hn]; exact hle
  rw [BitVec.toNat_sub_of_le hle_bv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega)]

theorem bv64_ofNat_ne_zero {n : Nat} (hpos : 0 < n) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 := fun heq => by
  have h := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at h
  simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h; omega

theorem cursor_advance_bound {dataPtr : BitVec 64} {len k : Nat}
    (hbnd : dataPtr.toNat + len ≤ 2 ^ 64) (hle : k ≤ len) :
    (dataPtr + BitVec.ofNat 64 k).toNat + (len - k) ≤ 2 ^ 64 := by
  by_cases hk : k < 2 ^ 64
  · have hto : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
    by_cases hsum : dataPtr.toNat + k < 2 ^ 64
    · rw [BitVec.toNat_add, hto, Nat.mod_eq_of_lt hsum]; omega
    · have hkl : k = len := by omega
      rw [BitVec.toNat_add, hto, show dataPtr.toNat + k = 2 ^ 64 by omega, Nat.mod_self, hkl, Nat.sub_self]; omega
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

/-- Preservation of `x22..x28` and `d8..d15` across unspilled frames. -/
@[expose] def Saved22 (rb r : MachineRegs) : Prop :=
  r.x22 = rb.x22 ∧ r.x23 = rb.x23 ∧ r.x24 = rb.x24 ∧ r.x25 = rb.x25 ∧
    r.x26 = rb.x26 ∧ r.x27 = rb.x27 ∧ r.x28 = rb.x28 ∧
    r.simd.v8.truncate 64 = rb.simd.v8.truncate 64 ∧ r.simd.v9.truncate 64 = rb.simd.v9.truncate 64 ∧
    r.simd.v10.truncate 64 = rb.simd.v10.truncate 64 ∧ r.simd.v11.truncate 64 = rb.simd.v11.truncate 64 ∧
    r.simd.v12.truncate 64 = rb.simd.v12.truncate 64 ∧ r.simd.v13.truncate 64 = rb.simd.v13.truncate 64 ∧
    r.simd.v14.truncate 64 = rb.simd.v14.truncate 64 ∧ r.simd.v15.truncate 64 = rb.simd.v15.truncate 64

/-- Preservation of `x19..x28` and `d8..d15` across `decode_varint`. -/
@[expose] def Saved19 (rb r : MachineRegs) : Prop :=
  r.x19 = rb.x19 ∧ r.x20 = rb.x20 ∧ r.x21 = rb.x21 ∧ Saved22 rb r

theorem Saved22.refl (rb : MachineRegs) : Saved22 rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Saved19.refl (rb : MachineRegs) : Saved19 rb rb :=
  ⟨rfl, rfl, rfl, Saved22.refl rb⟩

theorem Saved22.toCalleeSaved {rb r : MachineRegs} (h : Saved22 rb r) :
    CalleeSavedPreserved
      { rb with x19 := r.x19, x20 := r.x20, x21 := r.x21, x29 := r.x29, sp := r.sp } r := by
  rcases h with ⟨e22, e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  exact CalleeSavedPreserved.mk rfl rfl rfl e22 e23 e24 e25 e26 e27 e28 rfl rfl d8 d9 d10 d11 d12 d13 d14 d15

theorem Saved19.toCalleeSaved {rb r : MachineRegs} (h : Saved19 rb r) :
    CalleeSavedPreserved { rb with x29 := r.x29, sp := r.sp } r := by
  rcases h with ⟨e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  exact CalleeSavedPreserved.mk e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 rfl rfl d8 d9 d10 d11 d12 d13 d14 d15

/-! ## 3. Pure `LibsignalProtoCodec.decodeVarint` ↔ `varintSlow` & Fast-Cascade Lemmas -/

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
  | b :: rest, i, acc, hi9 => by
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
  · rintro ⟨hk1, hkl, hd⟩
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

private theorem bytePayload_eq_mod (b : BitVec 8) : bytePayload b = b.toNat % 128 :=
  Nat.and_two_pow_sub_one_eq_mod b.toNat 7

theorem bytePayload_lt (b : BitVec 8) : bytePayload b < 128 := by rw [bytePayload_eq_mod]; omega

theorem byte_toNat_of_bit7_false {b : BitVec 8} (hf : b.getLsbD 7 = false) :
    b.toNat = bytePayload b ∧ b.toNat ≤ 0x7F := by
  have hlt256 := b.isLt; have htb : b.toNat.testBit 7 = false := hf
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at htb; rw [bytePayload_eq_mod]; omega

theorem byte_toNat_of_bit7_true {b : BitVec 8} (ht : b.getLsbD 7 = true) :
    b.toNat = bytePayload b + 128 ∧ ¬ (b.toNat ≤ 0x7F) := by
  have hlt256 := b.isLt; have htb : b.toNat.testBit 7 = true := ht
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at htb; rw [bytePayload_eq_mod]; omega

private theorem bv64_or_shift_eq_ofNat {acc s : Nat} (b : BitVec 8) (hacc : acc < 2 ^ s) :
    BitVec.ofNat 64 acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< s) =
      BitVec.ofNat 64 (acc + bytePayload b * 2 ^ s) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hze : ((b &&& 0x7f#8).zeroExtend 64).toNat = bytePayload b := BitVec.toNat_setWidth_of_le (by omega)
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases his : i < s
  · simp only [his, decide_true, Bool.not_true, Bool.false_and, Bool.or_false,
      BitVec.getLsbD_ofNat, hi, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ s = 2 ^ i * 2 ^ (s - i) := by rw [← Nat.pow_add]; congr 1; omega
    obtain ⟨d, hd⟩ : ∃ d, s - i = d + 1 := ⟨s - i - 1, by omega⟩
    have hrew : acc + bytePayload b * 2 ^ s = acc + (2 * (bytePayload b * 2 ^ d)) * 2 ^ i := by
      rw [hpow, hd, Nat.pow_succ]; ring
    rw [hrew, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.add_mul_mod_self_left]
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
  revert b; decide

theorem signExtend32_ze64_bit31 (b : BitVec 8) :
    ((b.signExtend 32).zeroExtend 64).getLsbD 31 = b.getLsbD 7 := by
  revert b; decide

theorem trunc32_and64 (x m : BitVec 64) : (x &&& m).truncate 32 = x.truncate 32 &&& m.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi]

theorem trunc32_ze64 (w : BitVec 32) : (w.zeroExtend 64).truncate 32 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]

theorem wmask_ff_eq (b : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (b.signExtend 32) &&& 1095216660735#64) = b.zeroExtend 32 := by
  revert b; decide

theorem ubfm_lsl7_eq (w : BitVec 32) :
    BitVec.truncate 32 (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 w <<< 7)) else
      BitVec.zeroExtend 64 (BitVec.truncate 32 ((BitVec.zeroExtend 64 w &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 25 - 1)) <<< 7))) = w <<< 7 := by
  change BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 w <<< 7))) = w <<< 7
  rw [trunc32_ze64]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
  by_cases h7 : i < 7 <;> simp [hi, h7, show i < 64 by omega, show i - 7 < 64 by omega]

theorem signExtend64_trunc8 (b : BitVec 8) : (b.signExtend 64).truncate 8 = b := by
  revert b; decide

theorem wmask_7f_eq (b : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (b.signExtend 64 &&& 545460846719#64)) =
      BitVec.ofNat 64 (bytePayload b) := by
  revert b; decide

theorem signExtend64_of_bit7_false {b : BitVec 8} (hf : b.getLsbD 7 = false) :
    b.signExtend 64 = BitVec.ofNat 64 (bytePayload b) := by
  revert b; decide

theorem ze64_of_toNat32 {w : BitVec 32} {n : Nat} (hw : w.toNat = n) :
    w.zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hw]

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
  dsimp only [decAux, decodeVarintAux]; have hk9 : k ≠ 9 := by omega
  simp only [(byte_toNat_of_bit7_true ht).2, ↓reduceIte, hk9, ← mask7f_eq, bv64_or_shift_eq_ofNat b hacc]

theorem decAux_false {k acc : Nat} {b : BitVec 8} {rem : List (BitVec 8)}
    (hk : k < 9) (hacc : acc < 2 ^ (7 * k)) (hf : b.getLsbD 7 = false) :
    decAux k acc (b :: rem) = some (BitVec.ofNat 64 (acc + bytePayload b * 2 ^ (7 * k)), rem) := by
  dsimp only [decAux, decodeVarintAux]; have hn9 : ¬ (k = 9 ∧ 0x02 ≤ b.toNat) := fun ⟨h9, _⟩ => by omega
  simp only [(byte_toNat_of_bit7_false hf).2, ↓reduceIte, hn9, ← mask7f_eq, bv64_or_shift_eq_ofNat b hacc]

theorem decAux_9_err {acc : Nat} {b : BitVec 8} {rem : List (BitVec 8)}
    (hge2 : 2 ≤ b.toNat) : decAux 9 acc (b :: rem) = none := by
  dsimp only [decAux, decodeVarintAux]; by_cases hb : b.toNat ≤ 0x7F <;> simp [hb, show 0x02 ≤ b.toNat from hge2]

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

abbrev DecFrame (heap : Nat → Nat → SepProp) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (bs : List (BitVec 8)) (pa sa sn : Nat) (rb : MachineRegs) (mem : SepProp) : SepProp :=
  StackBelow (rb.sp - 64#64) (160 + sn - 64) ∗ ptsToUninit (rb.sp - 64#64) 48 ∗
    ptsTo (rb.sp - 64#64 + 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
    ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full dataPtr ∗
    ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗ mem ∗ heap pa sa

theorem decFrame_mono {heap : Nat → Nat → SepProp} {bufPtrPtr slicePtr dataPtr : BitVec 64}
    {bs : List (BitVec 8)} {pa sa sn : Nat} {rb : MachineRegs} {m1 m2 : SepProp} (hm : m1 ⊢ m2) :
    DecFrame heap bufPtrPtr slicePtr dataPtr bs pa sa sn rb m1 ⊢
      DecFrame heap bufPtrPtr slicePtr dataPtr bs pa sa sn rb m2 :=
  sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hm))))))

/-! ## 4. Generic `LinkPlacement` Clone-Transfer Infrastructure (`codeAtomLoaded_rebindAtoms`) -/

@[expose] def remapAtomId (pairs : List (AtomId × AtomId)) (id : AtomId) : AtomId :=
  match pairs.find? (fun p => p.1 == id) with
  | some p => p.2
  | none => id

@[expose] def remapTarget (pairs : List (AtomId × AtomId)) : TargetRef → TargetRef
  | .atom id off => .atom (remapAtomId pairs id) off
  | .sym s w => .sym s w

@[expose] def remapReloc (pairs : List (AtomId × AtomId)) (r : RelocSite) : RelocSite :=
  { r with target := remapTarget pairs r.target }

@[expose] def rebindPlAtoms (pl : LinkPlacement) (pairs : List (AtomId × AtomId)) : LinkPlacement where
  atomAddr id := pl.atomAddr (remapAtomId pairs id)
  symAddr := pl.symAddr
  undefWeak := pl.undefWeak
  gotSlot t := pl.gotSlot (remapTarget pairs t)
  veneerAt id off := pl.veneerAt (remapAtomId pairs id) off

@[expose] def remapTargetInj (pairs : List (AtomId × AtomId)) (rs : List RelocSite) : Bool :=
  rs.all fun r1 => rs.all fun r2 =>
    !(remapTarget pairs r1.target == remapTarget pairs r2.target) || (r1.target == r2.target)

private theorem rebindPlAtoms_atomAddr (pl : LinkPlacement) (pairs : List (AtomId × AtomId)) (id : AtomId) :
    (rebindPlAtoms pl pairs).atomAddr id = pl.atomAddr (remapAtomId pairs id) := rfl

private theorem rebindPlAtoms_gotSlot (pl : LinkPlacement) (pairs : List (AtomId × AtomId)) (t : TargetRef) :
    (rebindPlAtoms pl pairs).gotSlot t = pl.gotSlot (remapTarget pairs t) := rfl

private theorem rebindPlAtoms_veneerAt (pl : LinkPlacement) (pairs : List (AtomId × AtomId))
    (id : AtomId) (off : Nat) :
    (rebindPlAtoms pl pairs).veneerAt id off = pl.veneerAt (remapAtomId pairs id) off := rfl

private theorem rebindPlAtoms_targetBase (pl : LinkPlacement) (pairs : List (AtomId × AtomId))
    (t : TargetRef) :
    (rebindPlAtoms pl pairs).targetBase t = pl.targetBase (remapTarget pairs t) := by
  cases t <;> rfl

private theorem rebindPlAtoms_resolveTarget (pl : LinkPlacement) (pairs : List (AtomId × AtomId))
    (t : TargetRef) (a : Int) :
    (rebindPlAtoms pl pairs).resolveTarget t a = pl.resolveTarget (remapTarget pairs t) a := by
  cases t <;> rfl

private theorem rebindPlAtoms_isUndefWeakTarget (pl : LinkPlacement) (pairs : List (AtomId × AtomId))
    (t : TargetRef) :
    (rebindPlAtoms pl pairs).isUndefWeakTarget t = pl.isUndefWeakTarget (remapTarget pairs t) := by
  cases t with
  | atom _ _ => rfl
  | sym _ w => cases w <;> rfl

private theorem relocSiteAt_map_remap (pairs : List (AtomId × AtomId)) (rs : List RelocSite) (off : Nat) :
    relocSiteAt (rs.map (remapReloc pairs)) off = (relocSiteAt rs off).map (remapReloc pairs) := by
  unfold relocSiteAt
  induction rs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.find?]
    cases h : (hd.offset == off) <;> simp [h, ih, remapReloc]

private theorem remapTarget_beq_eq {pairs : List (AtomId × AtomId)} {rs : List RelocSite}
    (hinj : remapTargetInj pairs rs = true) {r1 r2 : RelocSite} (h1 : r1 ∈ rs) (h2 : r2 ∈ rs) :
    (remapTarget pairs r1.target == remapTarget pairs r2.target) = (r1.target == r2.target) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp hinj r1 h1) r2 h2
  cases heq : (r1.target == r2.target)
  · simp only [heq, Bool.or_false, Bool.not_eq_true'] at h; exact h
  · rw [beq_iff_eq.mp heq, beq_self_eq_true]

private theorem relaxableAdrpAddAt_remap {a1 a2 : CodeAtom} {pairs : List (AtomId × AtomId)} {off : Nat}
    (hbytes : a1.bytes = a2.bytes) (hrelocs : a1.relocs = a2.relocs.map (remapReloc pairs))
    (hinj : remapTargetInj pairs a2.relocs = true) :
    relaxableAdrpAddAt a1 off = (relaxableAdrpAddAt a2 off).map (fun p => (p.1, remapReloc pairs p.2)) := by
  unfold relaxableAdrpAddAt
  rw [hbytes, hrelocs, relocSiteAt_map_remap, relocSiteAt_map_remap]
  cases hr1 : relocSiteAt a2.relocs off with
  | none => rfl
  | some r1 =>
    dsimp only [Option.map_some, remapReloc]; split
    · rfl
    · cases hr2 : relocSiteAt a2.relocs (off + 4) with
      | none => rfl
      | some r2 =>
        dsimp only [Option.map_some, remapReloc]
        rw [remapTarget_beq_eq hinj (relocSiteAt_some hr1).1 (relocSiteAt_some hr2).1]
        split <;> rfl

private theorem relaxableGotPairAt_remap {a1 a2 : CodeAtom} {pairs : List (AtomId × AtomId)} {off : Nat}
    (hbytes : a1.bytes = a2.bytes) (hrelocs : a1.relocs = a2.relocs.map (remapReloc pairs))
    (hinj : remapTargetInj pairs a2.relocs = true) :
    relaxableGotPairAt a1 off = (relaxableGotPairAt a2 off).map (fun p => (p.1, remapReloc pairs p.2)) := by
  unfold relaxableGotPairAt
  rw [hbytes, hrelocs, relocSiteAt_map_remap, relocSiteAt_map_remap]
  cases hr1 : relocSiteAt a2.relocs off with
  | none => rfl
  | some r1 =>
    dsimp only [Option.map_some, remapReloc]; split
    · rfl
    · cases hr2 : relocSiteAt a2.relocs (off + 4) with
      | none => rfl
      | some r2 =>
        dsimp only [Option.map_some, remapReloc]
        rw [remapTarget_beq_eq hinj (relocSiteAt_some hr1).1 (relocSiteAt_some hr2).1]
        split <;> rfl

private theorem relaxableTlsIePairAt_remap {a1 a2 : CodeAtom} {pairs : List (AtomId × AtomId)} {off : Nat}
    (hbytes : a1.bytes = a2.bytes) (hrelocs : a1.relocs = a2.relocs.map (remapReloc pairs))
    (hinj : remapTargetInj pairs a2.relocs = true) :
    relaxableTlsIePairAt a1 off = (relaxableTlsIePairAt a2 off).map (fun p => (p.1, remapReloc pairs p.2)) := by
  unfold relaxableTlsIePairAt
  rw [hbytes, hrelocs, relocSiteAt_map_remap, relocSiteAt_map_remap]
  cases hr1 : relocSiteAt a2.relocs off with
  | none => rfl
  | some r1 =>
    dsimp only [Option.map_some, remapReloc]; split
    · rfl
    · cases hr2 : relocSiteAt a2.relocs (off + 4) with
      | none => rfl
      | some r2 =>
        dsimp only [Option.map_some, remapReloc]
        rw [remapTarget_beq_eq hinj (relocSiteAt_some hr1).1 (relocSiteAt_some hr2).1]
        split <;> rfl

private theorem singleRelocRealizesWord_rebindAtoms {id1 id2 : AtomId} {pl : LinkPlacement}
    {pairs : List (AtomId × AtomId)} {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32}
    {r : RelocSite} (hself : remapAtomId pairs id2 = id1) :
    singleRelocRealizesWord id2 (rebindPlAtoms pl pairs) pc off w0 wElf r =
      singleRelocRealizesWord id1 pl pc off w0 wElf (remapReloc pairs r) := by
  unfold singleRelocRealizesWord
  simp only [remapReloc, rebindPlAtoms_resolveTarget, rebindPlAtoms_isUndefWeakTarget,
    rebindPlAtoms_gotSlot, rebindPlAtoms_veneerAt, hself]
  cases r.kind <;> rfl

private theorem codeAtomRealizesWords_rebindAtoms (a1 a2 : CodeAtom) (pl : LinkPlacement)
    (pairs : List (AtomId × AtomId)) (base : BitVec 64)
    (hself : remapAtomId pairs a2.id = a1.id)
    (hbytes : a1.bytes = a2.bytes) (hrelocs : a1.relocs = a2.relocs.map (remapReloc pairs))
    (hinj : remapTargetInj pairs a2.relocs = true) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords a2 (rebindPlAtoms pl pairs) base n off atomRest sliceRest =
        codeAtomRealizesWords a1 pl base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords, hrelocs, relocSiteAt_map_remap]
    cases relocSiteAt a2.relocs off with
    | none => rfl
    | some r => exact singleRelocRealizesWord_rebindAtoms hself
  | k' + 2, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords,
      relaxableAdrpAddAt_remap hbytes hrelocs hinj,
      relaxableGotPairAt_remap hbytes hrelocs hinj,
      relaxableTlsIePairAt_remap hbytes hrelocs hinj,
      hrelocs, relocSiteAt_map_remap]
    cases hadrp : relaxableAdrpAddAt a2 off with
    | some p =>
      rcases p with ⟨rd, r1⟩
      simp only [Option.map_some, remapReloc, rebindPlAtoms_resolveTarget,
        codeAtomRealizesWords_rebindAtoms a1 a2 pl pairs base hself hbytes hrelocs hinj k' (off + 8)]
    | none =>
      cases hgot : relaxableGotPairAt a2 off with
      | some p =>
        rcases p with ⟨rd, r1⟩
        simp only [Option.map_none, Option.map_some, remapReloc, rebindPlAtoms_targetBase,
          rebindPlAtoms_gotSlot,
          codeAtomRealizesWords_rebindAtoms a1 a2 pl pairs base hself hbytes hrelocs hinj k' (off + 8)]
      | none =>
        cases htls : relaxableTlsIePairAt a2 off with
        | some p =>
          rcases p with ⟨rd, r1⟩
          simp only [Option.map_none, Option.map_some, remapReloc, rebindPlAtoms_targetBase,
            rebindPlAtoms_gotSlot,
            codeAtomRealizesWords_rebindAtoms a1 a2 pl pairs base hself hbytes hrelocs hinj k' (off + 8)]
        | none =>
          simp only [Option.map_none]
          have htail := codeAtomRealizesWords_rebindAtoms a1 a2 pl pairs base hself hbytes hrelocs hinj
            (k' + 1) (off + 4) (atomRest.drop 4) (sliceRest.drop 4)
          cases relocSiteAt a2.relocs off with
          | none => simp only [Option.map_none, htail]
          | some r => simp only [Option.map_some, singleRelocRealizesWord_rebindAtoms hself, htail]
termination_by structural n => n

/-- Transfer `CodeAtomLoaded a1 pl` to a byte-identical clone `a2` under `rebindPlAtoms pl pairs`,
remapping `.atom` relocation targets via `pairs`. -/
theorem codeAtomLoaded_rebindAtoms (a1 a2 : CodeAtom) (pl : LinkPlacement)
    (pairs : List (AtomId × AtomId))
    (hself : remapAtomId pairs a2.id = a1.id)
    (hbytes : a1.bytes = a2.bytes)
    (hrelocs : a1.relocs = a2.relocs.map (remapReloc pairs))
    (halign : Nat.max a1.align 4 % Nat.max a2.align 4 = 0)
    (hinj : remapTargetInj pairs a2.relocs = true) :
    CodeAtomLoaded a1 pl ⊢ CodeAtomLoaded a2 (rebindPlAtoms pl pairs) := by
  unfold CodeAtomLoaded
  refine sepExists_mono fun slice => ?_
  refine pure_sepConj_elim_left fun hreal => ?_
  have hreal2 : codeAtomRealizesSlice a2 (rebindPlAtoms pl pairs) slice = true := by
    unfold codeAtomRealizesSlice at hreal ⊢
    simp only [rebindPlAtoms_atomAddr, hself, Bool.and_eq_true, and_assoc, beq_iff_eq,
      decide_eq_true_eq, List.all_eq_true] at hreal ⊢
    rcases hreal with ⟨hmod4, hslen, halign_1, hbnd, hrel_ok, hwords⟩
    have halign_2 : (pl.atomAddr a1.id).toNat % Nat.max a2.align 4 = 0 :=
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero halign)
        (Nat.dvd_of_mod_eq_zero halign_1))
    refine ⟨by rwa [← hbytes], by rwa [← hbytes], halign_2, by rwa [← hbytes], ?_, ?_⟩
    · intro r hr
      have hm : remapReloc pairs r ∈ a1.relocs := by rw [hrelocs]; exact List.mem_map_of_mem hr
      have h1 := hrel_ok (remapReloc pairs r) hm
      simpa only [remapReloc, hbytes] using h1
    · rw [codeAtomRealizesWords_rebindAtoms a1 a2 pl pairs (pl.atomAddr a1.id) hself hbytes hrelocs hinj,
        ← hbytes]
      exact hwords
  refine pure_sepConj_intro_left hreal2 ?_
  show Carbon.codeAt (pl.atomAddr a1.id) slice ⊢ Carbon.codeAt ((rebindPlAtoms pl pairs).atomAddr a2.id) slice
  simp only [rebindPlAtoms_atomAddr, hself]
  exact Entails.rfl

end LibsignalBinary.Proofs.Cli.ParseProstVarint1
