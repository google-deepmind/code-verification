/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import

/-!
# Byte-Relocation (`Detached`) Helpers for `SPE` & `Stores` (`Cli.MainRunReloc`)

Representation-polymorphic byte-detaching and reattaching lemmas used across `libsignal_cli::run`
stack-slot moves and `memcpy` return assembly in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunReloc

open Arm64
open AtomSep (
  SepProp Dfrac Entails
  emp ptsTo ptsToU64 ptsToUninit ptsTo_nil ptsTo_append
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left sepConj_assoc
)
open AtomSep.ObjLink (LinkPlacement)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word speTagBaseWord
  isSpeCopyTag isSpeStringTag SpeRuntimeVal
  SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn RustVecU8Own
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  DirEntrySliceOwn DirOwn StoresState StoresOwn
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  VecU8Tail rustVecU8Own_open_slice rustVecU8Own_close_slice
)
open LibsignalBinary.Generated.Cli (
  cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_003f00a79e91920624d59726495b7b90_53Atom
)

/-! ## 1. Pure-Extraction & Byte-Append Combinators -/

private theorem pull_pure_2r {A rest : SepProp} {P : Prop} {Q : SepProp}
    (hk : P → (A ∗ rest) ⊢ Q) : (A ∗ ⌜P⌝ ∗ rest) ⊢ Q :=
  Entails.trans (by sep_perm : (A ∗ ⌜P⌝ ∗ rest) ⊢ ⌜P⌝ ∗ A ∗ rest) (pure_sepConj_elim_left hk)

private theorem pull_pure_3r {A B rest : SepProp} {P : Prop} {Q : SepProp}
    (hk : P → (A ∗ B ∗ rest) ⊢ Q) : (A ∗ B ∗ ⌜P⌝ ∗ rest) ⊢ Q :=
  Entails.trans (by sep_perm : (A ∗ B ∗ ⌜P⌝ ∗ rest) ⊢ ⌜P⌝ ∗ A ∗ B ∗ rest)
    (pure_sepConj_elim_left hk)

private theorem ptsToU64_5_eq (p w0 w1 w2 w3 w4 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      ptsToU64 (p + 24#64) .full w3 ∗ ptsToU64 (p + 32#64) .full w4) =
      ptsTo p .full (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3 ++ leBytes64 w4) := by
  have hl (w : BitVec 64) : (leBytes64 w).length = 8 := by simp [leBytes64]
  dsimp only [ptsToU64]; symm
  rw [ptsTo_append (addr := p) (by simp [hl])]
  rw [ptsTo_append (addr := p) (by simp [hl])]
  rw [ptsTo_append (addr := p) (by simp [hl])]
  rw [ptsTo_append (addr := p) (by simp [hl])]
  simp only [List.length_append, hl, sepConj_assoc]

/-! ## 2. `SignalProtocolErrorAnyOwn` (`48` B) Detach & Reattach -/

/-- Detached heap ownership for a 48-byte `SignalProtocolErrorAnyOwn` split as `(w0, bs40)`. -/
@[expose] def SpeDetached (block : BitVec 64 → Nat → SepProp)
    (w0 : BitVec 64) (bs40 : List (BitVec 8)) : SepProp :=
  ∃ₛ rv : SpeRuntimeVal,
    match rv with
    | .copy tag payload40 =>
      ⌜isSpeCopyTag tag = true ∧ payload40.length = 40 ∧
        w0 = speTagBaseWord + BitVec.ofNat 64 tag ∧ bs40 = payload40⌝ ∗ emp
    | .withString tag strBytes tail16 =>
      ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
        ⌜isSpeStringTag tag = true ∧ tail16.length = 16 ∧
          strBytes.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 ∧
          w0 = speTagBaseWord + BitVec.ofNat 64 tag ∧
          bs40 = leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr ++
            leBytes64 (BitVec.ofNat 64 strBytes.length) ++ tail16⌝ ∗
        ptsTo bufPtr .full strBytes ∗ VecU8Tail block cap bufPtr .full strBytes
    | .sessionNotFound none tail40 =>
      ⌜tail40.length = 40 ∧ w0 = vecNoneNicheWord ∧ bs40 = tail40⌝ ∗ emp
    | .sessionNotFound (some nameBytes) tail24 =>
      ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
        ⌜tail24.length = 24 ∧
          nameBytes.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 ∧
          w0 = BitVec.ofNat 64 cap ∧
          bs40 = leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length) ++ tail24⌝ ∗
        ptsTo bufPtr .full nameBytes ∗ VecU8Tail block cap bufPtr .full nameBytes

private theorem speTag_ne_neg2_neg3 {tag : Nat} (hle : tag ≤ 34) :
    speTagBaseWord + BitVec.ofNat 64 tag ≠ resultOkNeg2Word ∧
      speTagBaseWord + BitVec.ofNat 64 tag ≠ (-3#64 : BitVec 64) := by
  have h1 : (speTagBaseWord + BitVec.ofNat 64 tag).toNat = 2 ^ 63 + tag := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show speTagBaseWord.toNat = 2 ^ 63 from rfl,
      Nat.mod_eq_of_lt (by omega : tag < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 2 ^ 63 + tag < 2 ^ 64)]
  have h2 : resultOkNeg2Word.toNat = 2 ^ 64 - 2 := rfl
  have h3 : (-3#64 : BitVec 64).toNat = 2 ^ 64 - 3 := rfl
  exact ⟨fun hc => by have := congrArg BitVec.toNat hc; omega,
         fun hc => by have := congrArg BitVec.toNat hc; omega⟩

theorem speAnyOwn_detach (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) :
    SignalProtocolErrorAnyOwn block ptr .full ⊢
      ∃ₛ (w0 : BitVec 64) (bs40 : List (BitVec 8)),
        ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ bs40.length = 40 ∧
          w0 ≠ resultOkNeg2Word ∧ w0 ≠ (-3#64 : BitVec 64)⌝ ∗
        ptsToU64 ptr .full w0 ∗
        ptsTo (ptr + 8#64) .full bs40 ∗
        SpeDetached block w0 bs40 := by
  unfold SignalProtocolErrorAnyOwn
  apply sepExists_elim; intro rv
  cases rv with
  | copy tag payload40 =>
    dsimp only [SignalProtocolErrorValOwn]
    apply pure_sepConj_elim_left; intro ⟨hp48, hcopy, hlen⟩
    have htag34 : tag ≤ 34 := by
      unfold isSpeCopyTag at hcopy; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcopy
      exact hcopy.1.1.1
    have hne := speTag_ne_neg2_neg3 htag34
    refine Entails.trans ?_ (sepExists_intro _ (speTagBaseWord + BitVec.ofNat 64 tag))
    refine Entails.trans ?_ (sepExists_intro _ payload40)
    refine pure_sepConj_intro_left ⟨hp48, hlen, hne.1, hne.2⟩ ?_
    sep_cancel; unfold SpeDetached; refine Entails.trans ?_ (sepExists_intro _ (.copy tag payload40))
    dsimp only; exact pure_sepConj_intro_left ⟨hcopy, hlen, rfl, rfl⟩ Entails.rfl
  | withString tag strBytes tail16 =>
    dsimp only [SignalProtocolErrorValOwn]
    apply pure_sepConj_elim_left; intro ⟨hp48, hstr, hlen⟩
    have htag34 : tag ≤ 34 := by
      unfold isSpeStringTag at hstr
      simp only [Bool.or_eq_true, beq_iff_eq] at hstr; omega
    have hne := speTag_ne_neg2_neg3 htag34
    sep_rw [rustVecU8Own_open_slice block (ptr + 8#64) .full strBytes]
    simp only [AtomSep.sepExists_sepConj_left, sepConj_assoc]
    apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
    apply pure_sepConj_elim_left; intro ⟨_, hle, hc63, hne_b, hbnd, _⟩
    let bs40 := leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr ++
      leBytes64 (BitVec.ofNat 64 strBytes.length) ++ tail16
    have hbs40 : bs40.length = 40 := by simp [bs40, leBytes64, hlen]
    have hjoin : (ptsToU64 (ptr + 8#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 ((ptr + 8#64) + 8#64) .full bufPtr ∗
        ptsToU64 ((ptr + 8#64) + 16#64) .full (BitVec.ofNat 64 strBytes.length) ∗
        ptsTo (ptr + 32#64) .full tail16) = ptsTo (ptr + 8#64) .full bs40 := by
      have hl (w : BitVec 64) : (leBytes64 w).length = 8 := by simp [leBytes64]
      dsimp only [ptsToU64, bs40]; symm
      rw [ptsTo_append (addr := ptr + 8#64) (by simp [hl, hlen])]
      rw [ptsTo_append (addr := ptr + 8#64) (by simp [hl])]
      rw [ptsTo_append (addr := ptr + 8#64) (by simp [hl])]
      simp only [List.length_append, hl, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]; rfl
    refine Entails.trans ?_ (sepExists_intro _ (speTagBaseWord + BitVec.ofNat 64 tag))
    refine Entails.trans ?_ (sepExists_intro _ bs40)
    refine pure_sepConj_intro_left ⟨hp48, hbs40, hne.1, hne.2⟩ ?_
    refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 ptr .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
      (ptsToU64 (ptr + 8#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 ((ptr + 8#64) + 8#64) .full bufPtr ∗
        ptsToU64 ((ptr + 8#64) + 16#64) .full (BitVec.ofNat 64 strBytes.length) ∗
        ptsTo (ptr + 32#64) .full tail16) ∗
      (ptsTo bufPtr .full strBytes ∗ VecU8Tail block cap bufPtr .full strBytes)) ?_
    rw [hjoin]; sep_cancel; unfold SpeDetached
    refine Entails.trans ?_ (sepExists_intro _ (.withString tag strBytes tail16))
    dsimp only; refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine pure_sepConj_intro_left ⟨hstr, hlen, hle, hc63, hne_b, hbnd, rfl, rfl⟩ ?_
    sep_cancel
  | sessionNotFound opt tail =>
    cases opt with
    | none =>
      dsimp only [SignalProtocolErrorValOwn]
      apply pure_sepConj_elim_left; intro ⟨hp48, hlen⟩
      refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
      refine Entails.trans ?_ (sepExists_intro _ tail)
      refine pure_sepConj_intro_left ⟨hp48, hlen, by decide, by decide⟩ ?_
      sep_cancel; unfold SpeDetached; refine Entails.trans ?_ (sepExists_intro _ (.sessionNotFound none tail))
      dsimp only; exact pure_sepConj_intro_left ⟨hlen, rfl, rfl⟩ Entails.rfl
    | some nameBytes =>
      dsimp only [SignalProtocolErrorValOwn]
      apply pure_sepConj_elim_left; intro ⟨hp48, hlen⟩
      sep_rw [rustVecU8Own_open_slice block ptr .full nameBytes]
      simp only [AtomSep.sepExists_sepConj_left, sepConj_assoc]
      apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
      apply pure_sepConj_elim_left; intro ⟨_, hle, hc63, hne_b, hbnd, _⟩
      let bs40 := leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length) ++ tail
      have hbs40 : bs40.length = 40 := by simp [bs40, leBytes64, hlen]
      have hjoin : (ptsToU64 (ptr + 8#64) .full bufPtr ∗
          ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 nameBytes.length) ∗
          ptsTo (ptr + 24#64) .full tail) = ptsTo (ptr + 8#64) .full bs40 := by
        have hl (w : BitVec 64) : (leBytes64 w).length = 8 := by simp [leBytes64]
        dsimp only [ptsToU64, bs40]; symm
        rw [ptsTo_append (addr := ptr + 8#64) (by simp [hl, hlen])]
        rw [ptsTo_append (addr := ptr + 8#64) (by simp [hl])]
        simp only [List.length_append, hl, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]; rfl
      have hne_w0 : BitVec.ofNat 64 cap ≠ resultOkNeg2Word ∧
          BitVec.ofNat 64 cap ≠ (-3#64 : BitVec 64) := by
        have hc : (BitVec.ofNat 64 cap).toNat = cap := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have h2 : resultOkNeg2Word.toNat = 2 ^ 64 - 2 := rfl
        have h3 : (-3#64 : BitVec 64).toNat = 2 ^ 64 - 3 := rfl
        exact ⟨fun h => by have := congrArg BitVec.toNat h; omega,
               fun h => by have := congrArg BitVec.toNat h; omega⟩
      refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap))
      refine Entails.trans ?_ (sepExists_intro _ bs40)
      refine pure_sepConj_intro_left ⟨hp48, hbs40, hne_w0.1, hne_w0.2⟩ ?_
      refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        (ptsToU64 (ptr + 8#64) .full bufPtr ∗
          ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 nameBytes.length) ∗
          ptsTo (ptr + 24#64) .full tail) ∗
        (ptsTo bufPtr .full nameBytes ∗ VecU8Tail block cap bufPtr .full nameBytes)) ?_
      rw [hjoin]; sep_cancel; unfold SpeDetached
      refine Entails.trans ?_ (sepExists_intro _ (.sessionNotFound (some nameBytes) tail))
      dsimp only; refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      refine pure_sepConj_intro_left ⟨hlen, hle, hc63, hne_b, hbnd, rfl, rfl⟩ ?_
      sep_cancel

theorem speAnyOwn_reattach (block : BitVec 64 → Nat → SepProp)
    (dst w0 : BitVec 64) (bs40 : List (BitVec 8)) (hdst : dst.toNat + 48 ≤ 2 ^ 64) :
    (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bs40 ∗ SpeDetached block w0 bs40) ⊢
      SignalProtocolErrorAnyOwn block dst .full := by
  unfold SpeDetached SignalProtocolErrorAnyOwn
  rw [AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right]
  apply sepExists_elim; intro rv
  cases rv with
  | copy tag payload40 =>
    dsimp only [SignalProtocolErrorValOwn]
    apply pull_pure_3r; intro ⟨hcopy, hlen, hw0, hbs⟩
    rw [hw0, hbs]
    refine Entails.trans ?_ (sepExists_intro _ (.copy tag payload40))
    dsimp only [SignalProtocolErrorValOwn]
    refine pure_sepConj_intro_left ⟨hdst, hcopy, hlen⟩ ?_; sep_cancel
  | withString tag strBytes tail16 =>
    dsimp only [SignalProtocolErrorValOwn]
    rw [AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right]
    apply sepExists_elim; intro cap
    rw [AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right]
    apply sepExists_elim; intro bufPtr
    apply pull_pure_3r; intro ⟨hstr, hlen, hle, hc63, hne_b, hbnd, hw0, hbs⟩
    rw [hw0, hbs]
    have hl (w : BitVec 64) : (leBytes64 w).length = 8 := by simp [leBytes64]
    have hsplit : ptsTo (dst + 8#64) .full
        (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr ++
          leBytes64 (BitVec.ofNat 64 strBytes.length) ++ tail16) =
        (ptsToU64 (dst + 8#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 ((dst + 8#64) + 8#64) .full bufPtr ∗
          ptsToU64 ((dst + 8#64) + 16#64) .full (BitVec.ofNat 64 strBytes.length) ∗
          ptsTo (dst + 32#64) .full tail16) := by
      dsimp only [ptsToU64]
      rw [ptsTo_append (addr := dst + 8#64) (by simp [hl, hlen])]
      rw [ptsTo_append (addr := dst + 8#64) (by simp [hl])]
      rw [ptsTo_append (addr := dst + 8#64) (by simp [hl])]
      simp only [List.length_append, hl, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]; rfl
    rw [hsplit]
    refine Entails.trans ?_ (sepExists_intro _ (.withString tag strBytes tail16))
    dsimp only [SignalProtocolErrorValOwn]
    refine pure_sepConj_intro_left ⟨hdst, hstr, hlen⟩ ?_
    have hclose := rustVecU8Own_close_slice block (hdrPtr := dst + 8#64) (bufPtr := bufPtr)
      (cap := cap) (dq := .full) (bs := strBytes)
      (by rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega)
      hle hc63 hne_b hbnd
    sep_rw [hclose]; sep_cancel
  | sessionNotFound opt tail =>
    cases opt with
    | none =>
      dsimp only [SignalProtocolErrorValOwn]
      apply pull_pure_3r; intro ⟨hlen, hw0, hbs⟩
      rw [hw0, hbs]
      refine Entails.trans ?_ (sepExists_intro _ (.sessionNotFound none tail))
      dsimp only [SignalProtocolErrorValOwn]
      refine pure_sepConj_intro_left ⟨hdst, hlen⟩ ?_; sep_cancel
    | some nameBytes =>
      dsimp only [SignalProtocolErrorValOwn]
      rw [AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right]
      apply sepExists_elim; intro cap
      rw [AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right]
      apply sepExists_elim; intro bufPtr
      apply pull_pure_3r; intro ⟨hlen, hle, hc63, hne_b, hbnd, hw0, hbs⟩
      rw [hw0, hbs]
      have hl (w : BitVec 64) : (leBytes64 w).length = 8 := by simp [leBytes64]
      have hsplit : ptsTo (dst + 8#64) .full
          (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length) ++ tail) =
          (ptsToU64 (dst + 8#64) .full bufPtr ∗
            ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 nameBytes.length) ∗
            ptsTo (dst + 24#64) .full tail) := by
        dsimp only [ptsToU64]
        rw [ptsTo_append (addr := dst + 8#64) (by simp [hl, hlen])]
        rw [ptsTo_append (addr := dst + 8#64) (by simp [hl])]
        simp only [List.length_append, hl, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]; rfl
      rw [hsplit]
      refine Entails.trans ?_ (sepExists_intro _ (.sessionNotFound (some nameBytes) tail))
      dsimp only [SignalProtocolErrorValOwn]
      refine pure_sepConj_intro_left ⟨hdst, hlen⟩ ?_
      have hclose := rustVecU8Own_close_slice block (hdrPtr := dst) (bufPtr := bufPtr)
        (cap := cap) (dq := .full) (bs := nameBytes) (by omega) hle hc63 hne_b hbnd
      sep_rw [hclose]; sep_cancel

/-- 6-word (`w0..w5`) wrapper around `SpeDetached` for word/qword error-shuttle blocks. -/
@[expose] def SpeDetached6 (block : BitVec 64 → Nat → SepProp)
    (w0 w1 w2 w3 w4 w5 : BitVec 64) : SepProp :=
  SpeDetached block w0
    (leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3 ++ leBytes64 w4 ++ leBytes64 w5)

private theorem bs8_eq_leBytes64 {bs : List (BitVec 8)} (h : bs.length = 8) :
    bs = leBytes64 (word64OfBytesLE bs 0) := by
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)]
  simp [h]

private theorem bs40_to_5words {bs40 : List (BitVec 8)} (h : bs40.length = 40) :
    ∃ w1 w2 w3 w4 w5 : BitVec 64,
      bs40 = leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3 ++ leBytes64 w4 ++ leBytes64 w5 := by
  let c0 := bs40.take 8
  let c1 := (bs40.drop 8).take 8
  let c2 := (bs40.drop 16).take 8
  let c3 := (bs40.drop 24).take 8
  let c4 := bs40.drop 32
  have heq : bs40 = c0 ++ c1 ++ c2 ++ c3 ++ c4 := by
    have h1 : bs40 = c0 ++ bs40.drop 8 := (List.take_append_drop 8 bs40).symm
    have h2 : bs40.drop 8 = c1 ++ bs40.drop 16 := by
      simpa [c1, List.drop_drop] using (List.take_append_drop 8 (bs40.drop 8)).symm
    have h3 : bs40.drop 16 = c2 ++ bs40.drop 24 := by
      simpa [c2, List.drop_drop] using (List.take_append_drop 8 (bs40.drop 16)).symm
    have h4 : bs40.drop 24 = c3 ++ c4 := by
      simpa [c3, c4, List.drop_drop] using (List.take_append_drop 8 (bs40.drop 24)).symm
    rw [h1, h2, h3, h4]; simp [List.append_assoc]
  refine ⟨word64OfBytesLE c0 0, word64OfBytesLE c1 0, word64OfBytesLE c2 0,
    word64OfBytesLE c3 0, word64OfBytesLE c4 0, ?_⟩
  rw [← bs8_eq_leBytes64 (by simp [c0, h]), ← bs8_eq_leBytes64 (by simp [c1, h]),
      ← bs8_eq_leBytes64 (by simp [c2, h]), ← bs8_eq_leBytes64 (by simp [c3, h]),
      ← bs8_eq_leBytes64 (by simp [c4, h])]
  exact heq

theorem speAnyOwn_detach6 (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) :
    SignalProtocolErrorAnyOwn block ptr .full ⊢
      ∃ₛ w0 w1 w2 w3 w4 w5 : BitVec 64,
        ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ w0 ≠ resultOkNeg2Word ∧ w0 ≠ (-3#64 : BitVec 64)⌝ ∗
        ptsToU64 ptr .full w0 ∗
        ptsToU64 (ptr + 8#64) .full w1 ∗
        ptsToU64 (ptr + 16#64) .full w2 ∗
        ptsToU64 (ptr + 24#64) .full w3 ∗
        ptsToU64 (ptr + 32#64) .full w4 ∗
        ptsToU64 (ptr + 40#64) .full w5 ∗
        SpeDetached6 block w0 w1 w2 w3 w4 w5 := by
  refine Entails.trans (speAnyOwn_detach block ptr) ?_
  apply sepExists_elim; intro w0; apply sepExists_elim; intro bs40
  apply pure_sepConj_elim_left; intro ⟨hp48, hlen, hne2, hne3⟩
  obtain ⟨w1, w2, w3, w4, w5, rfl⟩ := bs40_to_5words hlen
  rw [← ptsToU64_5_eq (ptr + 8#64) w1 w2 w3 w4 w5]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  refine Entails.trans ?_ (sepExists_intro _ w0)
  refine Entails.trans ?_ (sepExists_intro _ w1)
  refine Entails.trans ?_ (sepExists_intro _ w2)
  refine Entails.trans ?_ (sepExists_intro _ w3)
  refine Entails.trans ?_ (sepExists_intro _ w4)
  refine Entails.trans ?_ (sepExists_intro _ w5)
  exact pure_sepConj_intro_left ⟨hp48, hne2, hne3⟩ Entails.rfl

theorem speAnyOwn_reattach6 (block : BitVec 64 → Nat → SepProp)
    {dst w0 w1 w2 w3 w4 w5 : BitVec 64} (hdst : dst.toNat + 48 ≤ 2 ^ 64) :
    (ptsToU64 dst .full w0 ∗ ptsToU64 (dst + 8#64) .full w1 ∗ ptsToU64 (dst + 16#64) .full w2 ∗
      ptsToU64 (dst + 24#64) .full w3 ∗ ptsToU64 (dst + 32#64) .full w4 ∗
      ptsToU64 (dst + 40#64) .full w5 ∗ SpeDetached6 block w0 w1 w2 w3 w4 w5) ⊢
      SignalProtocolErrorAnyOwn block dst .full := by
  have heq := ptsToU64_5_eq (dst + 8#64) w1 w2 w3 w4 w5
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at heq
  refine Entails.trans ?_
    (speAnyOwn_reattach block dst w0
      (leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3 ++ leBytes64 w4 ++ leBytes64 w5) hdst)
  rw [← heq]; dsimp only [SpeDetached6]; sep_cancel

/-! ## 3. `DirOwn` (`40` B) & `StoresOwn` (`320` B) Detach & Reattach -/

/-- Heap-only payload of a `DirOwn` detached from its 40-byte header bytes `bs40`. -/
@[expose] def DirDetached (block : BitVec 64 → Nat → SepProp)
    (pathPtr : BitVec 64) (pathLen : Nat) (changed : DirChanges)
    (bs40 : List (BitVec 8)) : SepProp :=
  ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
    ⌜changed.length ≤ cap ∧ cap < 2 ^ 63 ∧ 48 * cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 48 * cap ≤ 2 ^ 64 ∧
      bs40 = leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr ++
        leBytes64 (BitVec.ofNat 64 changed.length) ++ leBytes64 pathPtr ++
        leBytes64 (BitVec.ofNat 64 pathLen)⌝ ∗
    (if cap = 0 then emp
     else DirEntrySliceOwn block bufPtr .full changed ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗
       block bufPtr (48 * cap))

theorem dirOwn_detach (block : BitVec 64 → Nat → SepProp)
    (ptr pathPtr : BitVec 64) (pathLen : Nat) (changed : DirChanges) :
    DirOwn block ptr pathPtr pathLen .full changed ⊢
      ∃ₛ bs40 : List (BitVec 8),
        ⌜bs40.length = 40⌝ ∗
        ptsTo ptr .full bs40 ∗
        DirDetached block pathPtr pathLen changed bs40 := by
  unfold DirOwn DirDetached
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro ⟨_hp40, hle, hc63, h48c, hne, hal, hbnd⟩
  let bs40 := leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr ++
    leBytes64 (BitVec.ofNat 64 changed.length) ++ leBytes64 pathPtr ++
    leBytes64 (BitVec.ofNat 64 pathLen)
  have hbs40 : bs40.length = 40 := by simp [bs40, leBytes64]
  refine Entails.trans ?_ (sepExists_intro _ bs40)
  refine pure_sepConj_intro_left hbs40 ?_
  have h5 := ptsToU64_5_eq ptr (BitVec.ofNat 64 cap) bufPtr
    (BitVec.ofNat 64 changed.length) pathPtr (BitVec.ofNat 64 pathLen)
  sep_rw [Entails.of_eq h5]; sep_cancel
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hle, hc63, h48c, hne, hal, hbnd, rfl⟩ ?_
  by_cases hc : cap = 0 <;> simp only [hc, ↓reduceIte] <;> sep_cancel

theorem dirOwn_reattach (block : BitVec 64 → Nat → SepProp)
    (dst pathPtr : BitVec 64) (pathLen : Nat) (changed : DirChanges) (bs40 : List (BitVec 8))
    (hdst : dst.toNat + 40 ≤ 2 ^ 64) :
    (ptsTo dst .full bs40 ∗ DirDetached block pathPtr pathLen changed bs40) ⊢
      DirOwn block dst pathPtr pathLen .full changed := by
  unfold DirDetached DirOwn
  rw [AtomSep.sepExists_sepConj_right]; apply sepExists_elim; intro cap
  rw [AtomSep.sepExists_sepConj_right]; apply sepExists_elim; intro bufPtr
  apply pull_pure_2r; intro ⟨hle, hc63, h48c, hne, hal, hbnd, hbs40⟩
  rw [hbs40, ← ptsToU64_5_eq dst]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hdst, hle, hc63, h48c, hne, hal, hbnd⟩ ?_
  by_cases hc : cap = 0 <;> simp only [hc, ↓reduceIte] <;> sep_cancel

/-- Detached heap ownership for all 8 `Dir`s of `StoresOwn` (`320` B). -/
@[expose] def StoresDetached (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (st : StoresState) (bs320 : List (BitVec 8)) : SepProp :=
  ∃ₛ b0 b1 b2 b3 b4 b5 b6 b7 : List (BitVec 8),
    ⌜b0.length = 40 ∧ b1.length = 40 ∧ b2.length = 40 ∧ b3.length = 40 ∧
      b4.length = 40 ∧ b5.length = 40 ∧ b6.length = 40 ∧ b7.length = 40 ∧
      bs320 = b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7⌝ ∗
    DirDetached block 1#64 0 st.identityOwn b0 ∗
    DirDetached block (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 st.identityPeers b1 ∗
    DirDetached block (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 st.signed b2 ∗
    DirDetached block (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 st.kyberOneTime b3 ∗
    DirDetached block (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 st.kyberLastResort b4 ∗
    DirDetached block (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 st.oneTime b5 ∗
    DirDetached block (pl.atomAddr cst8Atom.id) 8 st.sessions b6 ∗
    DirDetached block (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 st.pubDir b7

private theorem ptsTo_8x40_eq {p : BitVec 64}
    {b0 b1 b2 b3 b4 b5 b6 b7 : List (BitVec 8)}
    (l0 : b0.length = 40) (l1 : b1.length = 40) (l2 : b2.length = 40) (l3 : b3.length = 40)
    (l4 : b4.length = 40) (l5 : b5.length = 40) (l6 : b6.length = 40) (l7 : b7.length = 40) :
    (ptsTo p .full b0 ∗ ptsTo (p + 40#64) .full b1 ∗ ptsTo (p + 80#64) .full b2 ∗
      ptsTo (p + 120#64) .full b3 ∗ ptsTo (p + 160#64) .full b4 ∗ ptsTo (p + 200#64) .full b5 ∗
      ptsTo (p + 240#64) .full b6 ∗ ptsTo (p + 280#64) .full b7) =
      ptsTo p .full (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7) := by
  symm
  rw [ptsTo_append (addr := p) (by simp [l0, l1, l2, l3, l4, l5, l6, l7])]
  rw [ptsTo_append (addr := p) (by simp [l0, l1, l2, l3, l4, l5, l6])]
  rw [ptsTo_append (addr := p) (by simp [l0, l1, l2, l3, l4, l5])]
  rw [ptsTo_append (addr := p) (by simp [l0, l1, l2, l3, l4])]
  rw [ptsTo_append (addr := p) (by simp [l0, l1, l2, l3])]
  rw [ptsTo_append (addr := p) (by simp [l0, l1, l2])]
  rw [ptsTo_append (addr := p) (by simp [l0, l1])]
  simp only [List.length_append, l0, l1, l2, l3, l4, l5, l6, sepConj_assoc]

theorem storesOwn_detach (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (st : StoresState) :
    StoresOwn pl block ptr .full st ⊢
      ∃ₛ bs320 : List (BitVec 8),
        ⌜ptr.toNat + 320 ≤ 2 ^ 64 ∧ bs320.length = 320⌝ ∗
        ptsTo ptr .full bs320 ∗
        StoresDetached pl block st bs320 := by
  unfold StoresOwn
  apply pure_sepConj_elim_left; intro hp320
  sep_rw [dirOwn_detach block ptr 1#64 0 st.identityOwn]
  sep_rw [dirOwn_detach block (ptr + 40#64)
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 st.identityPeers]
  sep_rw [dirOwn_detach block (ptr + 80#64)
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 st.signed]
  sep_rw [dirOwn_detach block (ptr + 120#64)
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 st.kyberOneTime]
  sep_rw [dirOwn_detach block (ptr + 160#64)
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 st.kyberLastResort]
  sep_rw [dirOwn_detach block (ptr + 200#64)
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 st.oneTime]
  sep_rw [dirOwn_detach block (ptr + 240#64) (pl.atomAddr cst8Atom.id) 8 st.sessions]
  sep_rw [dirOwn_detach block (ptr + 280#64)
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 st.pubDir]
  simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right, sepConj_assoc]
  apply sepExists_elim; intro b0; apply sepExists_elim; intro b1
  apply sepExists_elim; intro b2; apply sepExists_elim; intro b3
  apply sepExists_elim; intro b4; apply sepExists_elim; intro b5
  apply sepExists_elim; intro b6; apply sepExists_elim; intro b7
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜b0.length = 40⌝ ∗ ⌜b1.length = 40⌝ ∗ ⌜b2.length = 40⌝ ∗ ⌜b3.length = 40⌝ ∗
    ⌜b4.length = 40⌝ ∗ ⌜b5.length = 40⌝ ∗ ⌜b6.length = 40⌝ ∗ ⌜b7.length = 40⌝ ∗
    (ptsTo ptr .full b0 ∗ ptsTo (ptr + 40#64) .full b1 ∗ ptsTo (ptr + 80#64) .full b2 ∗
      ptsTo (ptr + 120#64) .full b3 ∗ ptsTo (ptr + 160#64) .full b4 ∗
      ptsTo (ptr + 200#64) .full b5 ∗ ptsTo (ptr + 240#64) .full b6 ∗
      ptsTo (ptr + 280#64) .full b7) ∗
    (DirDetached block 1#64 0 st.identityOwn b0 ∗
      DirDetached block (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 st.identityPeers b1 ∗
      DirDetached block (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 st.signed b2 ∗
      DirDetached block (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 st.kyberOneTime b3 ∗
      DirDetached block (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 st.kyberLastResort b4 ∗
      DirDetached block (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 st.oneTime b5 ∗
      DirDetached block (pl.atomAddr cst8Atom.id) 8 st.sessions b6 ∗
      DirDetached block (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 st.pubDir b7)) ?_
  apply pure_sepConj_elim_left; intro l0; apply pure_sepConj_elim_left; intro l1
  apply pure_sepConj_elim_left; intro l2; apply pure_sepConj_elim_left; intro l3
  apply pure_sepConj_elim_left; intro l4; apply pure_sepConj_elim_left; intro l5
  apply pure_sepConj_elim_left; intro l6; apply pure_sepConj_elim_left; intro l7
  rw [ptsTo_8x40_eq l0 l1 l2 l3 l4 l5 l6 l7]
  let bs320 := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7
  have h320 : bs320.length = 320 := by simp [bs320, l0, l1, l2, l3, l4, l5, l6, l7]
  refine Entails.trans ?_ (sepExists_intro _ bs320)
  refine pure_sepConj_intro_left ⟨hp320, h320⟩ ?_
  sep_cancel; unfold StoresDetached
  refine Entails.trans ?_ (sepExists_intro _ b0)
  refine Entails.trans ?_ (sepExists_intro _ b1)
  refine Entails.trans ?_ (sepExists_intro _ b2)
  refine Entails.trans ?_ (sepExists_intro _ b3)
  refine Entails.trans ?_ (sepExists_intro _ b4)
  refine Entails.trans ?_ (sepExists_intro _ b5)
  refine Entails.trans ?_ (sepExists_intro _ b6)
  refine Entails.trans ?_ (sepExists_intro _ b7)
  exact pure_sepConj_intro_left ⟨l0, l1, l2, l3, l4, l5, l6, l7, rfl⟩ Entails.rfl

theorem storesOwn_reattach (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    {dst : BitVec 64} {st : StoresState} {bs320 : List (BitVec 8)}
    (hdst : dst.toNat + 320 ≤ 2 ^ 64) :
    (ptsTo dst .full bs320 ∗ StoresDetached pl block st bs320) ⊢
      StoresOwn pl block dst .full st := by
  unfold StoresDetached StoresOwn
  simp only [AtomSep.sepExists_sepConj_right]
  apply sepExists_elim; intro b0; apply sepExists_elim; intro b1
  apply sepExists_elim; intro b2; apply sepExists_elim; intro b3
  apply sepExists_elim; intro b4; apply sepExists_elim; intro b5
  apply sepExists_elim; intro b6; apply sepExists_elim; intro b7
  apply pull_pure_2r; intro ⟨l0, l1, l2, l3, l4, l5, l6, l7, hbs⟩
  rw [hbs, ← ptsTo_8x40_eq l0 l1 l2 l3 l4 l5 l6 l7]
  refine pure_sepConj_intro_left hdst ?_
  have hbnd (k : Nat) (hk : k + 40 ≤ 320) : (dst + BitVec.ofNat 64 k).toNat + 40 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have r0 := dirOwn_reattach block dst 1#64 0 st.identityOwn b0 (by omega)
  have r1 := dirOwn_reattach block (dst + 40#64)
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 st.identityPeers b1
    (hbnd 40 (by omega))
  have r2 := dirOwn_reattach block (dst + 80#64)
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 st.signed b2
    (hbnd 80 (by omega))
  have r3 := dirOwn_reattach block (dst + 120#64)
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 st.kyberOneTime b3
    (hbnd 120 (by omega))
  have r4 := dirOwn_reattach block (dst + 160#64)
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 st.kyberLastResort b4
    (hbnd 160 (by omega))
  have r5 := dirOwn_reattach block (dst + 200#64)
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 st.oneTime b5
    (hbnd 200 (by omega))
  have r6 := dirOwn_reattach block (dst + 240#64)
    (pl.atomAddr cst8Atom.id) 8 st.sessions b6 (hbnd 240 (by omega))
  have r7 := dirOwn_reattach block (dst + 280#64)
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 st.pubDir b7
    (hbnd 280 (by omega))
  sep_rw [r0]; sep_rw [r1]; sep_rw [r2]; sep_rw [r3]
  sep_rw [r4]; sep_rw [r5]; sep_rw [r6]; sep_rw [r7]; sep_cancel

end LibsignalBinary.Proofs.Cli.MainRunReloc
