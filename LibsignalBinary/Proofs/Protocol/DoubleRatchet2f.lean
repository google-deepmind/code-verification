/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# `RatchetState::consume_message_key` Half-Fraction Read-Borrow Wands (`Protocol.DoubleRatchet2f`)

Defines `VecProtoMessageKeyCapOwn` (explicit capacity `Vec<MessageKey>`) and proves fractional
`halfDq` read-borrowing magic wands preserving `Vec<MessageKey>` capacity across read-only
`find_receiver_chain_index` calls in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.DoubleRatchet2f

open Arm64
open AtomSep (
  Qp Dfrac SepProp Entails emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_split_own ptsTo_agree extract_pers
  sepImp_intro sepImp_mp sepImp_mp_symm
  sepExists_intro sepExists_elim sepExists_sepConj_right
  pure_sepConj_elim_left emp_sepConj sepConj_emp sepConj_mono sepConj_mono_right
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own
  ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn VecProtoMessageKeyOwn
  ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn ProtoChainSliceOwn
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp)

/-! ## 1. `VecProtoMessageKeyCapOwn` & Half-Fraction Read-Borrow Magic Wands -/

/-- Half ownership fraction (`Dfrac.own Qp.half`) for read-only `find_receiver_chain_index` calls. -/
abbrev halfDq : Dfrac := .own Qp.half

private theorem halfDq_ne_full : halfDq ≠ .full := by
  intro h; injection h with hq
  have hv : ((1 : Rat) / 2) = 1 := congrArg Qp.val hq
  grind

/-- `Vec<MessageKey>` ownership at `hdrPtr` with explicit capacity `cap`. -/
@[expose] def VecProtoMessageKeyCapOwn (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (mks : List ProtoMessageKeyData) : SepProp :=
  ∃ₛ bufPtr : BitVec 64,
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
      mks.length ≤ cap ∧ cap < 2 ^ 63 ∧ 104 * cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 104 * cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
    ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
    ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 mks.length) ∗
    (if cap = 0 then emp
     else ProtoMessageKeySliceOwn block bufPtr dq mks ∗
       (if dq = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * mks.length)) (104 * (cap - mks.length)) ∗
          block bufPtr (104 * cap)
        else emp))

theorem vecProtoMessageKeyCapOwn_to_own {block : BitVec 64 → Nat → SepProp}
    {hdrPtr : BitVec 64} {dq : Dfrac} {cap : Nat} {mks : List ProtoMessageKeyData} :
    VecProtoMessageKeyCapOwn block hdrPtr dq cap mks ⊢ VecProtoMessageKeyOwn block hdrPtr dq mks :=
  sepExists_intro (fun c => VecProtoMessageKeyCapOwn block hdrPtr dq c mks) cap

theorem vecProtoMessageKeyOwn_eq_exists_cap (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (mks : List ProtoMessageKeyData) :
    VecProtoMessageKeyOwn block hdrPtr dq mks =
      ∃ₛ cap, VecProtoMessageKeyCapOwn block hdrPtr dq cap mks := rfl

private theorem ptsTo_split_half (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs = (ptsTo addr halfDq bs ∗ ptsTo addr halfDq bs) := by
  unfold Dfrac.full halfDq; rw [Qp.full_eq_half_add_half, ptsTo_split_own]

private theorem borrow_emp : (emp : SepProp) ⊢ emp ∗ (emp -∗ emp) := by
  rw [emp_sepConj]; refine sepImp_intro ?_; rw [emp_sepConj]; exact Entails.rfl

private theorem borrow_ptsTo (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs ⊢ ptsTo addr halfDq bs ∗ (ptsTo addr halfDq bs -∗ ptsTo addr .full bs) := by
  rw [ptsTo_split_half]; refine sepConj_mono_right _ (sepImp_intro ?_)
  rw [← ptsTo_split_half]; exact Entails.rfl

private theorem borrow_pair {A1 A2 B1 B2 : SepProp}
    (h1 : A1 ⊢ B1 ∗ (B1 -∗ A1)) (h2 : A2 ⊢ B2 ∗ (B2 -∗ A2)) :
    (A1 ∗ A2) ⊢ (B1 ∗ B2) ∗ ((B1 ∗ B2) -∗ (A1 ∗ A2)) := by
  refine Entails.trans (sepConj_mono h1 h2) ?_
  have hp1 : ((B1 ∗ (B1 -∗ A1)) ∗ (B2 ∗ (B2 -∗ A2))) =
      ((B1 ∗ B2) ∗ ((B1 -∗ A1) ∗ (B2 -∗ A2))) := by sep_perm
  rw [hp1]; refine sepConj_mono_right _ (sepImp_intro ?_)
  have hp2 : (((B1 -∗ A1) ∗ (B2 -∗ A2)) ∗ (B1 ∗ B2)) =
      ((B1 ∗ (B1 -∗ A1)) ∗ (B2 ∗ (B2 -∗ A2))) := by sep_perm
  rw [hp2]; exact sepConj_mono (sepImp_mp_symm B1 A1) (sepImp_mp_symm B2 A2)

private theorem reunite_ptsTo_agree (addr : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (hlen : bs1.length = bs2.length) :
    (ptsTo addr halfDq bs1 ∗ ptsTo addr halfDq bs2) ⊢ ⌜bs1 = bs2⌝ ∗ ptsTo addr .full bs1 := by
  refine Entails.trans (extract_pers (ptsTo_agree hlen)) (pure_sepConj_elim_left fun heq => ?_)
  subst heq; rw [pure_eq_emp rfl, emp_sepConj, ← ptsTo_split_half]; exact Entails.rfl

private theorem reunite_u64_agree (addr : BitVec 64) (w1 w2 : BitVec 64) :
    (ptsToU64 addr halfDq w1 ∗ ptsToU64 addr halfDq w2) ⊢ ⌜w1 = w2⌝ ∗ ptsToU64 addr .full w1 := by
  dsimp only [ptsToU64]
  refine Entails.trans (reunite_ptsTo_agree addr (leBytes64 w1) (leBytes64 w2) (by simp)) ?_
  refine pure_sepConj_elim_left fun heq => ?_
  have hw : w1 = w2 := by
    have h := congrArg (fun bs => word64OfBytesLE bs 0) heq
    simpa [AtomSep.word64OfBytesLE_leBytes64] using h
  rw [pure_eq_emp hw, emp_sepConj]; exact Entails.rfl

private theorem ptsToU64_split_half (addr : BitVec 64) (w : BitVec 64) :
    ptsToU64 addr .full w = (ptsToU64 addr halfDq w ∗ ptsToU64 addr halfDq w) :=
  ptsTo_split_half addr (leBytes64 w)

theorem rustVecU8Own_borrow (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (bs : List (BitVec 8)) :
    RustVecU8Own block p .full bs ⊢
      RustVecU8Own block p halfDq bs ∗
      (RustVecU8Own block p halfDq bs -∗ RustVecU8Own block p .full bs) := by
  conv_lhs => dsimp only [RustVecU8Own]
  refine sepExists_elim fun cap => sepExists_elim fun buf => ?_
  refine pure_sepConj_elim_left fun ⟨hp24, hle, hc63, hne, hbnd⟩ => ?_
  conv_lhs =>
    rw [ptsToU64_split_half p _, ptsToU64_split_half (p + 8#64) _, ptsToU64_split_half (p + 16#64) _]
  by_cases hc0 : cap = 0
  · subst hc0; conv_lhs => simp only [↓reduceIte, sepConj_emp]
    have hpack_h : (ptsToU64 p halfDq 0#64 ∗ ptsToU64 (p + 8#64) halfDq buf ∗
        ptsToU64 (p + 16#64) halfDq (BitVec.ofNat 64 bs.length)) ⊢
        RustVecU8Own block p halfDq bs := by
      dsimp only [RustVecU8Own]
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine Entails.trans ?_ (sepExists_intro _ buf)
      simp only [↓reduceIte, sepConj_emp]
      rw [pure_eq_emp ⟨hp24, hle, hc63, hne, hbnd⟩, emp_sepConj]; sep_frame
    have hwand : (ptsToU64 p halfDq 0#64 ∗ ptsToU64 (p + 8#64) halfDq buf ∗
        ptsToU64 (p + 16#64) halfDq (BitVec.ofNat 64 bs.length)) ⊢
        (RustVecU8Own block p halfDq bs -∗ RustVecU8Own block p .full bs) := by
      refine sepImp_intro ?_; dsimp only [RustVecU8Own]
      rw [sepExists_sepConj_right]; refine sepExists_elim fun c2 => ?_
      rw [sepExists_sepConj_right]; refine sepExists_elim fun b2 => ?_
      sym_open_inv as ⟨_, _, hc2_63, _, _⟩
      sep_rw [reunite_u64_agree p 0#64 (BitVec.ofNat 64 c2)]
      sym_open_inv as ⟨hc_eq⟩
      sep_rw [reunite_u64_agree (p + 8#64) buf b2]
      sym_open_inv as ⟨hb_eq⟩; subst hb_eq
      have hc2_0 : c2 = 0 := by
        have ht := congrArg BitVec.toNat hc_eq.symm
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht
      subst hc2_0; simp only [↓reduceIte]
      sep_rw [Entails.of_eq (ptsToU64_split_half (p + 16#64) (BitVec.ofNat 64 bs.length)).symm]
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine Entails.trans ?_ (sepExists_intro _ buf)
      simp only [↓reduceIte]; rw [pure_eq_emp ⟨hp24, hle, hc63, hne, hbnd⟩, emp_sepConj]; sep_frame
    exact Entails.trans (by sep_frame) (sepConj_mono hpack_h hwand)
  · conv_lhs => simp only [hc0, ↓reduceIte, ptsTo_split_half buf bs]
    have hpack_h : (ptsToU64 p halfDq (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) halfDq buf ∗
        ptsToU64 (p + 16#64) halfDq (BitVec.ofNat 64 bs.length) ∗ ptsTo buf halfDq bs) ⊢
        RustVecU8Own block p halfDq bs := by
      dsimp only [RustVecU8Own]
      refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ buf)
      simp only [hc0, halfDq_ne_full, ↓reduceIte, sepConj_emp]
      rw [pure_eq_emp ⟨hp24, hle, hc63, hne, hbnd⟩, emp_sepConj]; sep_frame
    have hwand : (ptsToU64 p halfDq (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) halfDq buf ∗
        ptsToU64 (p + 16#64) halfDq (BitVec.ofNat 64 bs.length) ∗ ptsTo buf halfDq bs ∗
        ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) ⊢
        (RustVecU8Own block p halfDq bs -∗ RustVecU8Own block p .full bs) := by
      refine sepImp_intro ?_; dsimp only [RustVecU8Own]
      rw [sepExists_sepConj_right]; refine sepExists_elim fun c2 => ?_
      rw [sepExists_sepConj_right]; refine sepExists_elim fun b2 => ?_
      sym_open_inv as ⟨_, _, hc2_63, _, _⟩
      sep_rw [reunite_u64_agree p (BitVec.ofNat 64 cap) (BitVec.ofNat 64 c2)]
      sym_open_inv as ⟨hc_eq⟩
      sep_rw [reunite_u64_agree (p + 8#64) buf b2]
      sym_open_inv as ⟨hb_eq⟩; subst hb_eq
      have hc2_eq : c2 = cap := by
        have ht := congrArg BitVec.toNat hc_eq.symm
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
        exact ht
      subst c2; simp only [hc0, halfDq_ne_full, ↓reduceIte]
      sep_rw [Entails.of_eq (ptsToU64_split_half (p + 16#64) (BitVec.ofNat 64 bs.length)).symm,
        Entails.of_eq (ptsTo_split_half buf bs).symm]
      refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ buf)
      simp only [hc0, ↓reduceIte]; rw [pure_eq_emp ⟨hp24, hle, hc63, hne, hbnd⟩, emp_sepConj]; sep_frame
    exact Entails.trans (by sep_frame) (sepConj_mono hpack_h hwand)

theorem protoMessageKeyOwn_borrow (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (mk : ProtoMessageKeyData) :
    ProtoMessageKeyOwn block p .full mk ⊢
      ProtoMessageKeyOwn block p halfDq mk ∗
      (ProtoMessageKeyOwn block p halfDq mk -∗ ProtoMessageKeyOwn block p .full mk) := by
  dsimp only [ProtoMessageKeyOwn, ptsToU32]
  refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨hp104, hpad⟩ => ?_
  have hb := borrow_pair (rustVecU8Own_borrow block p mk.cipherKey)
    (borrow_pair (rustVecU8Own_borrow block (p + 24#64) mk.macKey)
      (borrow_pair (rustVecU8Own_borrow block (p + 48#64) mk.iv)
        (borrow_pair (rustVecU8Own_borrow block (p + 72#64) mk.seed)
          (borrow_ptsTo (p + 96#64) (leBytes32 mk.index)))))
  rw [ptsTo_split_half (p + 100#64) pad]
  refine Entails.trans (by sep_rw [hb]; sep_frame : _ ⊢
    ((RustVecU8Own block p halfDq mk.cipherKey ∗ (RustVecU8Own block (p + 24#64) halfDq mk.macKey ∗
      (RustVecU8Own block (p + 48#64) halfDq mk.iv ∗ (RustVecU8Own block (p + 72#64) halfDq mk.seed ∗
        ptsTo (p + 96#64) halfDq (leBytes32 mk.index))))) ∗ ptsTo (p + 100#64) halfDq pad) ∗
    (((RustVecU8Own block p halfDq mk.cipherKey ∗ (RustVecU8Own block (p + 24#64) halfDq mk.macKey ∗
      (RustVecU8Own block (p + 48#64) halfDq mk.iv ∗ (RustVecU8Own block (p + 72#64) halfDq mk.seed ∗
        ptsTo (p + 96#64) halfDq (leBytes32 mk.index))))) -∗
      (RustVecU8Own block p .full mk.cipherKey ∗ (RustVecU8Own block (p + 24#64) .full mk.macKey ∗
        (RustVecU8Own block (p + 48#64) .full mk.iv ∗ (RustVecU8Own block (p + 72#64) .full mk.seed ∗
          ptsTo (p + 96#64) .full (leBytes32 mk.index)))))) ∗ ptsTo (p + 100#64) halfDq pad)) ?_
  refine sepConj_mono ?_ (sepImp_intro ?_)
  · refine Entails.trans ?_ (sepExists_intro _ pad)
    rw [pure_eq_emp ⟨hp104, hpad⟩, emp_sepConj]; sep_frame
  · rw [sepExists_sepConj_right]; refine sepExists_elim fun pad2 => ?_
    sym_open_inv as ⟨_, hpad2⟩
    sep_rw [reunite_ptsTo_agree (p + 100#64) pad pad2 (by omega)]
    sym_open_inv as ⟨_⟩
    have hw := sepImp_mp_symm
      (RustVecU8Own block p halfDq mk.cipherKey ∗ (RustVecU8Own block (p + 24#64) halfDq mk.macKey ∗
        (RustVecU8Own block (p + 48#64) halfDq mk.iv ∗ (RustVecU8Own block (p + 72#64) halfDq mk.seed ∗
          ptsTo (p + 96#64) halfDq (leBytes32 mk.index)))))
      (RustVecU8Own block p .full mk.cipherKey ∗ (RustVecU8Own block (p + 24#64) .full mk.macKey ∗
        (RustVecU8Own block (p + 48#64) .full mk.iv ∗ (RustVecU8Own block (p + 72#64) .full mk.seed ∗
          ptsTo (p + 96#64) .full (leBytes32 mk.index)))))
    refine Entails.trans ?_ (sepExists_intro _ pad)
    rw [pure_eq_emp ⟨hp104, hpad⟩, emp_sepConj]
    sep_rw [hw]; sep_frame

theorem protoMessageKeySliceOwn_borrow (block : BitVec 64 → Nat → SepProp) :
    ∀ (mks : List ProtoMessageKeyData) (p : BitVec 64),
      ProtoMessageKeySliceOwn block p .full mks ⊢
        ProtoMessageKeySliceOwn block p halfDq mks ∗
        (ProtoMessageKeySliceOwn block p halfDq mks -∗ ProtoMessageKeySliceOwn block p .full mks)
  | [], _ => borrow_emp
  | mk :: rest, p =>
    borrow_pair (protoMessageKeyOwn_borrow block p mk)
      (protoMessageKeySliceOwn_borrow block rest (p + 104#64))

theorem vecProtoMessageKeyCapOwn_borrow (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (cap : Nat) (mks : List ProtoMessageKeyData) :
    VecProtoMessageKeyCapOwn block p .full cap mks ⊢
      VecProtoMessageKeyOwn block p halfDq mks ∗
      (VecProtoMessageKeyOwn block p halfDq mks -∗ VecProtoMessageKeyCapOwn block p .full cap mks) := by
  conv_lhs => dsimp only [VecProtoMessageKeyCapOwn]
  refine sepExists_elim fun buf => pure_sepConj_elim_left fun ⟨hp24, hle, hc63, h104, hne, hal, hbnd⟩ => ?_
  conv_lhs =>
    rw [ptsToU64_split_half p _, ptsToU64_split_half (p + 8#64) _, ptsToU64_split_half (p + 16#64) _]
  by_cases hc0 : cap = 0
  · subst hc0; conv_lhs => simp only [↓reduceIte, sepConj_emp]
    have hpack_h : (ptsToU64 p halfDq 0#64 ∗ ptsToU64 (p + 8#64) halfDq buf ∗
        ptsToU64 (p + 16#64) halfDq (BitVec.ofNat 64 mks.length)) ⊢
        VecProtoMessageKeyOwn block p halfDq mks := by
      dsimp only [VecProtoMessageKeyOwn]
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine Entails.trans ?_ (sepExists_intro _ buf)
      simp only [↓reduceIte, sepConj_emp]
      rw [pure_eq_emp ⟨hp24, hle, hc63, h104, hne, hal, hbnd⟩, emp_sepConj]; sep_frame
    have hwand : (ptsToU64 p halfDq 0#64 ∗ ptsToU64 (p + 8#64) halfDq buf ∗
        ptsToU64 (p + 16#64) halfDq (BitVec.ofNat 64 mks.length)) ⊢
        (VecProtoMessageKeyOwn block p halfDq mks -∗ VecProtoMessageKeyCapOwn block p .full 0 mks) := by
      refine sepImp_intro ?_; dsimp only [VecProtoMessageKeyOwn, VecProtoMessageKeyCapOwn]
      rw [sepExists_sepConj_right]; refine sepExists_elim fun c2 => ?_
      rw [sepExists_sepConj_right]; refine sepExists_elim fun b2 => ?_
      sym_open_inv as ⟨_, _, hc2_63, _, _, _, _⟩
      sep_rw [reunite_u64_agree p 0#64 (BitVec.ofNat 64 c2)]
      sym_open_inv as ⟨hc_eq⟩
      sep_rw [reunite_u64_agree (p + 8#64) buf b2]
      sym_open_inv as ⟨hb_eq⟩; subst hb_eq
      have hc2_0 : c2 = 0 := by
        have ht := congrArg BitVec.toNat hc_eq.symm
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht
      subst hc2_0; simp only [↓reduceIte]
      sep_rw [Entails.of_eq (ptsToU64_split_half (p + 16#64) (BitVec.ofNat 64 mks.length)).symm]
      refine Entails.trans ?_ (sepExists_intro _ buf)
      rw [pure_eq_emp ⟨hp24, hle, hc63, h104, hne, hal, hbnd⟩, emp_sepConj]; sep_frame
    exact Entails.trans (by sep_frame) (sepConj_mono hpack_h hwand)
  · conv_lhs => simp only [hc0, ↓reduceIte]
    sep_rw [protoMessageKeySliceOwn_borrow block mks buf]
    have hpack_h : (ptsToU64 p halfDq (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) halfDq buf ∗
        ptsToU64 (p + 16#64) halfDq (BitVec.ofNat 64 mks.length) ∗
        ProtoMessageKeySliceOwn block buf halfDq mks) ⊢
        VecProtoMessageKeyOwn block p halfDq mks := by
      dsimp only [VecProtoMessageKeyOwn]
      refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ buf)
      simp only [hc0, halfDq_ne_full, ↓reduceIte, sepConj_emp]
      rw [pure_eq_emp ⟨hp24, hle, hc63, h104, hne, hal, hbnd⟩, emp_sepConj]; sep_frame
    have hwand : (ptsToU64 p halfDq (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) halfDq buf ∗
        ptsToU64 (p + 16#64) halfDq (BitVec.ofNat 64 mks.length) ∗
        (ProtoMessageKeySliceOwn block buf halfDq mks -∗ ProtoMessageKeySliceOwn block buf .full mks) ∗
        ptsToUninit (buf + BitVec.ofNat 64 (104 * mks.length)) (104 * (cap - mks.length)) ∗
        block buf (104 * cap)) ⊢
        (VecProtoMessageKeyOwn block p halfDq mks -∗ VecProtoMessageKeyCapOwn block p .full cap mks) := by
      refine sepImp_intro ?_; dsimp only [VecProtoMessageKeyOwn, VecProtoMessageKeyCapOwn]
      rw [sepExists_sepConj_right]; refine sepExists_elim fun c2 => ?_
      rw [sepExists_sepConj_right]; refine sepExists_elim fun b2 => ?_
      sym_open_inv as ⟨_, _, hc2_63, _, _, _, _⟩
      sep_rw [reunite_u64_agree p (BitVec.ofNat 64 cap) (BitVec.ofNat 64 c2)]
      sym_open_inv as ⟨hc_eq⟩
      sep_rw [reunite_u64_agree (p + 8#64) buf b2]
      sym_open_inv as ⟨hb_eq⟩; subst hb_eq
      have hc2_eq : c2 = cap := by
        have ht := congrArg BitVec.toNat hc_eq.symm
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
        exact ht
      subst c2; simp only [hc0, halfDq_ne_full, ↓reduceIte]
      sep_rw [Entails.of_eq (ptsToU64_split_half (p + 16#64) (BitVec.ofNat 64 mks.length)).symm]
      have hw := sepImp_mp_symm (ProtoMessageKeySliceOwn block buf halfDq mks)
        (ProtoMessageKeySliceOwn block buf .full mks)
      refine Entails.trans ?_ (sepExists_intro _ buf)
      rw [pure_eq_emp ⟨hp24, hle, hc63, h104, hne, hal, hbnd⟩, emp_sepConj]
      sep_rw [hw]; sep_frame
    exact Entails.trans (by sep_frame) (sepConj_mono hpack_h hwand)

theorem vecProtoMessageKeyOwn_borrow (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (mks : List ProtoMessageKeyData) :
    VecProtoMessageKeyOwn block p .full mks ⊢
      VecProtoMessageKeyOwn block p halfDq mks ∗
      (VecProtoMessageKeyOwn block p halfDq mks -∗ VecProtoMessageKeyOwn block p .full mks) := by
  rw [vecProtoMessageKeyOwn_eq_exists_cap block p .full mks]
  refine sepExists_elim fun cap => Entails.trans (vecProtoMessageKeyCapOwn_borrow block p cap mks) ?_
  refine sepConj_mono_right _ (sepImp_intro ?_)
  exact Entails.trans (sepImp_mp _ _) vecProtoMessageKeyCapOwn_to_own

theorem optProtoChainKeyOwn_borrow (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (opt : Option ProtoChainKeyData) :
    OptProtoChainKeyOwn block p .full opt ⊢
      OptProtoChainKeyOwn block p halfDq opt ∗
      (OptProtoChainKeyOwn block p halfDq opt -∗ OptProtoChainKeyOwn block p .full opt) := by
  cases opt with
  | none =>
    dsimp only [OptProtoChainKeyOwn, ptsToU64]
    refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨hp32, htlen⟩ => ?_
    rw [ptsTo_split_half p _, ptsTo_split_half (p + 8#64) tail]
    refine Entails.trans (by sep_frame : _ ⊢
      (ptsTo p halfDq (leBytes64 vecNoneNicheWord) ∗ ptsTo (p + 8#64) halfDq tail) ∗
      (ptsTo p halfDq (leBytes64 vecNoneNicheWord) ∗ ptsTo (p + 8#64) halfDq tail)) ?_
    refine sepConj_mono ?_ (sepImp_intro ?_)
    · refine Entails.trans ?_ (sepExists_intro _ tail)
      rw [pure_eq_emp ⟨hp32, htlen⟩, emp_sepConj]; sep_frame
    · rw [sepExists_sepConj_right]; refine sepExists_elim fun t2 => ?_
      sym_open_inv as ⟨_, ht2⟩
      sep_rw [reunite_ptsTo_agree (p + 8#64) tail t2 (by omega)]
      sym_open_inv as ⟨_⟩; simp only [← ptsTo_split_half]
      refine Entails.trans ?_ (sepExists_intro _ tail)
      rw [pure_eq_emp ⟨hp32, htlen⟩, emp_sepConj]; sep_frame
  | some ck =>
    dsimp only [OptProtoChainKeyOwn, ptsToU32]
    refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨hp32, hpad⟩ => ?_
    have hb := borrow_pair (rustVecU8Own_borrow block p ck.key)
      (borrow_ptsTo (p + 24#64) (leBytes32 ck.index))
    rw [ptsTo_split_half (p + 28#64) pad]
    refine Entails.trans (by sep_rw [hb]; sep_frame : _ ⊢
      ((RustVecU8Own block p halfDq ck.key ∗ ptsTo (p + 24#64) halfDq (leBytes32 ck.index)) ∗
        ptsTo (p + 28#64) halfDq pad) ∗
      (((RustVecU8Own block p halfDq ck.key ∗ ptsTo (p + 24#64) halfDq (leBytes32 ck.index)) -∗
        (RustVecU8Own block p .full ck.key ∗ ptsTo (p + 24#64) .full (leBytes32 ck.index))) ∗
        ptsTo (p + 28#64) halfDq pad)) ?_
    refine sepConj_mono ?_ (sepImp_intro ?_)
    · refine Entails.trans ?_ (sepExists_intro _ pad)
      rw [pure_eq_emp ⟨hp32, hpad⟩, emp_sepConj]; sep_frame
    · rw [sepExists_sepConj_right]; refine sepExists_elim fun pad2 => ?_
      sym_open_inv as ⟨_, hpad2⟩
      sep_rw [reunite_ptsTo_agree (p + 28#64) pad pad2 (by omega)]
      sym_open_inv as ⟨_⟩
      have hw := sepImp_mp_symm
        (RustVecU8Own block p halfDq ck.key ∗ ptsTo (p + 24#64) halfDq (leBytes32 ck.index))
        (RustVecU8Own block p .full ck.key ∗ ptsTo (p + 24#64) .full (leBytes32 ck.index))
      refine Entails.trans ?_ (sepExists_intro _ pad)
      rw [pure_eq_emp ⟨hp32, hpad⟩, emp_sepConj]; sep_rw [hw]; sep_frame

theorem protoChainOwn_borrow (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (ch : ProtoChainData) :
    ProtoChainOwn block p .full ch ⊢
      ProtoChainOwn block p halfDq ch ∗
      (ProtoChainOwn block p halfDq ch -∗ ProtoChainOwn block p .full ch) := by
  dsimp only [ProtoChainOwn]
  refine pure_sepConj_elim_left fun hp104 => ?_
  simp only [pure_eq_emp hp104, emp_sepConj]
  exact borrow_pair (rustVecU8Own_borrow block p ch.senderRatchetKey)
    (borrow_pair (rustVecU8Own_borrow block (p + 24#64) ch.senderRatchetKeyPrivate)
      (borrow_pair (vecProtoMessageKeyOwn_borrow block (p + 48#64) ch.messageKeys)
        (optProtoChainKeyOwn_borrow block (p + 72#64) ch.chainKey)))

theorem protoChainSliceOwn_borrow (block : BitVec 64 → Nat → SepProp) :
    ∀ (chs : List ProtoChainData) (p : BitVec 64),
      ProtoChainSliceOwn block p .full chs ⊢
        ProtoChainSliceOwn block p halfDq chs ∗
        (ProtoChainSliceOwn block p halfDq chs -∗ ProtoChainSliceOwn block p .full chs)
  | [], _ => borrow_emp
  | ch :: rest, p =>
    borrow_pair (protoChainOwn_borrow block p ch)
      (protoChainSliceOwn_borrow block rest (p + 104#64))

end LibsignalBinary.Proofs.Protocol.DoubleRatchet2f
