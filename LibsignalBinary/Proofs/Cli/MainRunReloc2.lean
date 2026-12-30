/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import

/-!
# Fractional Borrow, `CliAddressOwn`, & `StoresOwn` Split Helpers (`Cli.MainRunReloc2`)

Provides:
1. Lossless `Qp.half` borrow and unborrow combinators (`VecHalfWitness`, `BoxSliceHalfWitness`,
   `CliAddrHalfWitness`) so callee-saved buffer pointers/capacities (`me.name`, `spk_sig`,
   `kpk_pk`, `kpk_sig`) survive HRM calls with `.full` ownership recovered afterwards;
2. `CliAddressOwn` (`32` B) 16-byte pair detach, reattach, and raw cleanup lemmas;
3. `StoresOwn` 3-dir (`encrypt`/`decrypt_signal`/`initiate`) and 7-dir (`decrypt_prekey`) splitters
   in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunReloc2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Qp Entails Reaches
  emp ptsTo ptsToU8 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append ptsTo_split_own ptsTo_agree
  extract_pers word64OfBytesLE_leBytes64
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc sepConj_mono_left
)
open AtomSep.ObjLink (LinkPlacement)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustBoxSliceOwn RustVecU8Own
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliAddressOwn DirOwn StoresState StoresOwn
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  reaches_forget_ptsTo reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  VecU8Tail rustVecU8Own_open_slice rustVecU8Own_close_slice
)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (
  RawHeapBuf reaches_vecTail_to_raw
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

/-! ## 1. Little-Endian Word Algebra & `Qp.half` Splitting / Agreement -/

theorem pull_pure_2r {A rest : SepProp} {P : Prop} {Q : SepProp}
    (hk : P → (A ∗ rest) ⊢ Q) : (A ∗ ⌜P⌝ ∗ rest) ⊢ Q :=
  Entails.trans (by sep_perm : (A ∗ ⌜P⌝ ∗ rest) ⊢ ⌜P⌝ ∗ A ∗ rest) (pure_sepConj_elim_left hk)

theorem pull_pure_3r {A B rest : SepProp} {P : Prop} {Q : SepProp}
    (hk : P → (A ∗ B ∗ rest) ⊢ Q) : (A ∗ B ∗ ⌜P⌝ ∗ rest) ⊢ Q :=
  Entails.trans (by sep_perm : (A ∗ B ∗ ⌜P⌝ ∗ rest) ⊢ ⌜P⌝ ∗ A ∗ B ∗ rest)
    (pure_sepConj_elim_left hk)

theorem pure_to_emp (φ : Prop) : (⌜φ⌝ : SepProp) ⊢ emp := by
  rw [← AtomSep.sepConj_emp ⌜φ⌝]
  exact pure_sepConj_elim_left fun _ => Entails.rfl

theorem leBytes128_append64 (hi lo : BitVec 64) :
    leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi := by
  have hlo : (hi ++ lo).extractLsb' 0 64 = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi64]
  have hhi : (hi ++ lo).extractLsb' 64 64 = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    have hge : ¬ (64 + i < 64) := by omega
    have hsub : 64 + i - 64 = i := by omega
    simp [hi64, hge, hsub]
  unfold leBytes128; rw [hlo, hhi]

theorem word64OfBytesLE_leBytes64_append (w0 : BitVec 64) (rest : List (BitVec 8)) :
    word64OfBytesLE (leBytes64 w0 ++ rest) 0 = w0 := by
  have hle := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := leBytes64 w0 ++ rest) (off := 0)
    (by simp [leBytes64])
  simp only [List.drop_zero] at hle
  have htake : (leBytes64 w0 ++ rest).take 8 = leBytes64 w0 := by
    rw [List.take_append_of_le_length (by simp [leBytes64])]
    exact List.take_of_length_le (by simp [leBytes64])
  rw [htake] at hle
  have hinj := congrArg (fun bs => word64OfBytesLE bs 0) hle
  simpa only [word64OfBytesLE_leBytes64] using hinj

private theorem own_half_ne_full : Dfrac.own Qp.half ≠ Dfrac.full := by
  intro h
  have hq : Qp.half.val = Qp.full.val :=
    congrArg (fun d => match d with | .own q => q.val | .discarded => 0) h
  dsimp only [Qp.half, Qp.full] at hq
  grind

theorem ptsTo_half_split (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs = (ptsTo addr (.own Qp.half) bs ∗ ptsTo addr (.own Qp.half) bs) := by
  change ptsTo addr (.own Qp.full) bs = _
  rw [Qp.full_eq_half_add_half, ptsTo_split_own]

theorem ptsTo_half_merge_agree {addr : BitVec 64} {bs1 bs2 : List (BitVec 8)}
    (hlen : bs1.length = bs2.length) :
    (ptsTo addr (.own Qp.half) bs1 ∗ ptsTo addr (.own Qp.half) bs2) ⊢
      ⌜bs1 = bs2⌝ ∗ ptsTo addr .full bs2 := by
  refine Entails.trans (extract_pers (ptsTo_agree hlen)) ?_
  apply pure_sepConj_elim_left; intro heq; subst heq
  refine pure_sepConj_intro_left rfl ?_
  rw [ptsTo_half_split]; exact Entails.rfl

theorem ptsToU64_half_merge_agree {addr w1 w2 : BitVec 64} :
    (ptsToU64 addr (.own Qp.half) w1 ∗ ptsToU64 addr (.own Qp.half) w2) ⊢
      ⌜w1 = w2⌝ ∗ ptsToU64 addr .full w2 := by
  unfold ptsToU64
  refine Entails.trans (ptsTo_half_merge_agree (by simp)) ?_
  apply pure_sepConj_elim_left; intro heq
  have hw : w1 = w2 := by
    have h := congrArg (fun bs => word64OfBytesLE bs 0) heq
    simpa only [word64OfBytesLE_leBytes64] using h
  exact pure_sepConj_intro_left hw Entails.rfl

/-! ## 2. Lossless `Qp.half` Borrow & Unborrow for `Vec<u8>`, `Box<[u8]>`, & `CliAddressOwn` -/

/-- Caller's retained half-ownership of a `RustVecU8Own` across a read-only fractional borrow. -/
@[expose] def VecHalfWitness (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
    bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
  ptsToU64 hdrPtr (.own Qp.half) (BitVec.ofNat 64 cap) ∗
  ptsToU64 (hdrPtr + 8#64) (.own Qp.half) bufPtr ∗
  ptsToU64 (hdrPtr + 16#64) (.own Qp.half) (BitVec.ofNat 64 bs.length) ∗
  ptsTo bufPtr (.own Qp.half) bs ∗
  VecU8Tail block cap bufPtr .full bs

theorem rustVecU8_borrow_half (block : BitVec 64 → Nat → SepProp)
    {hdrPtr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap) (hc63 : cap < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗
      VecU8Tail block cap bufPtr .full bs) ⊢
      RustVecU8Own block hdrPtr (.own Qp.half) bs ∗
      VecHalfWitness block hdrPtr cap bufPtr bs := by
  have h1 := ptsTo_half_split hdrPtr (leBytes64 (BitVec.ofNat 64 cap))
  have h2 := ptsTo_half_split (hdrPtr + 8#64) (leBytes64 bufPtr)
  have h3 := ptsTo_half_split (hdrPtr + 16#64) (leBytes64 (BitVec.ofNat 64 bs.length))
  have h4 := ptsTo_half_split bufPtr bs
  dsimp only [ptsToU64]
  rw [h1, h2, h3, h4]
  have hclose := rustVecU8Own_close_slice block (hdrPtr := hdrPtr) (bufPtr := bufPtr)
    (cap := cap) (dq := .own Qp.half) (bs := bs) hhdr hle hc63 hne hbnd
  have htail_emp : VecU8Tail block cap bufPtr (.own Qp.half) bs = emp := by
    unfold VecU8Tail; split_ifs with hc hdq
    · rfl
    · exact absurd hdq own_half_ne_full
    · rfl
  rw [htail_emp] at hclose
  unfold VecHalfWitness; dsimp only [ptsToU64]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo hdrPtr (.own Qp.half) (leBytes64 (BitVec.ofNat 64 cap)) ∗
      ptsTo (hdrPtr + 8#64) (.own Qp.half) (leBytes64 bufPtr) ∗
      ptsTo (hdrPtr + 16#64) (.own Qp.half) (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      ptsTo bufPtr (.own Qp.half) bs ∗ emp) ∗
    (ptsTo hdrPtr (.own Qp.half) (leBytes64 (BitVec.ofNat 64 cap)) ∗
      ptsTo (hdrPtr + 8#64) (.own Qp.half) (leBytes64 bufPtr) ∗
      ptsTo (hdrPtr + 16#64) (.own Qp.half) (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      ptsTo bufPtr (.own Qp.half) bs ∗ VecU8Tail block cap bufPtr .full bs)) ?_
  sep_rw [hclose]; sep_cancel

theorem reaches_vec_unborrow_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (cap : Nat)
    (bufPtr : BitVec 64) (bs : List (BitVec 8))
    (hperm : P ⊢ (RustVecU8Own block hdrPtr (.own Qp.half) bs ∗
      VecHalfWitness block hdrPtr cap bufPtr bs) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit hdrPtr 24 ∗ RawHeapBuf block cap bufPtr ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  sep_rw [rustVecU8Own_open_slice block hdrPtr (.own Qp.half) bs]
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro cap'
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro bufPtr'
  rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨_, _, _hc'63, _, _, _⟩
  unfold VecHalfWitness
  refine Reaches.assert_pure
    (φ := hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64) (by sep_cancel) ?_
  rintro ⟨_hhdr, hle, _hc63, hne, hbnd⟩
  have hm0 := ptsToU64_half_merge_agree (addr := hdrPtr)
    (w1 := BitVec.ofNat 64 cap') (w2 := BitVec.ofNat 64 cap)
  have hm1 := ptsToU64_half_merge_agree (addr := hdrPtr + 8#64) (w1 := bufPtr') (w2 := bufPtr)
  have hm2 := ptsToU64_half_merge_agree (addr := hdrPtr + 16#64)
    (w1 := BitVec.ofNat 64 bs.length) (w2 := BitVec.ofNat 64 bs.length)
  sep_rw [hm0]; sep_rw [hm1]; sep_rw [hm2]
  refine Reaches.assert_pure (φ := bufPtr' = bufPtr) (by sep_cancel) fun hptr_eq => ?_
  subst hptr_eq
  have hm_bs := ptsTo_half_merge_agree (addr := bufPtr') (bs1 := bs) (bs2 := bs) rfl
  sep_rw [hm_bs]
  have htail_emp : VecU8Tail block cap' bufPtr' (.own Qp.half) bs = emp := by
    unfold VecU8Tail; split_ifs with hc hdq
    · rfl
    · exact absurd hdq own_half_ne_full
    · rfl
  rw [htail_emp]
  dsimp only [ptsToU64]
  refine reaches_forget_ptsTo hdrPtr 8 (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
  refine reaches_forget_ptsTo (hdrPtr + 8#64) 8
    (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
  refine reaches_merge_uninit hdrPtr 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  rw [show (8 : Nat) + 8 = 16 from rfl]
  refine reaches_forget_ptsTo (hdrPtr + 16#64) 8
    (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
  refine reaches_merge_uninit hdrPtr 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  rw [show (16 : Nat) + 8 = 24 from rfl]
  exact reaches_vecTail_to_raw block cap bufPtr' bs hle hne hbnd
    (by sep_frame; exact Entails.rfl)
    (Reaches.mono_pre (by sep_cancel) hk)

/-- Caller's retained half-ownership of a `RustBoxSliceOwn` across a read-only fractional borrow. -/
@[expose] def BoxSliceHalfWitness (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⌜hdrPtr.toNat + 16 ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63 ∧
    bufPtr ≠ 0#64 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
  ptsToU64 hdrPtr (.own Qp.half) bufPtr ∗
  ptsToU64 (hdrPtr + 8#64) (.own Qp.half) (BitVec.ofNat 64 bs.length) ∗
  (if bs.length = 0 then emp else ptsTo bufPtr (.own Qp.half) bs ∗ block bufPtr bs.length)

theorem rustBoxSlice_borrow_half (block : BitVec 64 → Nat → SepProp)
    {hdrPtr bufPtr : BitVec 64} {bs : List (BitVec 8)}
    (hhdr : hdrPtr.toNat + 16 ≤ 2 ^ 64) (hl63 : bs.length < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full bufPtr ∗
      ptsToU64 (hdrPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      (if bs.length = 0 then emp else ptsTo bufPtr .full bs ∗ block bufPtr bs.length)) ⊢
      RustBoxSliceOwn block hdrPtr (.own Qp.half) bs ∗
      BoxSliceHalfWitness block hdrPtr bufPtr bs := by
  unfold RustBoxSliceOwn BoxSliceHalfWitness
  have h1 := ptsTo_half_split hdrPtr (leBytes64 bufPtr)
  have h2 := ptsTo_half_split (hdrPtr + 8#64) (leBytes64 (BitVec.ofNat 64 bs.length))
  dsimp only [ptsToU64]; rw [h1, h2]
  refine Entails.trans ?_
    (sepConj_mono_left _ (sepExists_intro _ bufPtr))
  by_cases hl0 : bs.length = 0
  · simp only [hl0, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo hdrPtr (.own Qp.half) (leBytes64 bufPtr) ∗
        ptsTo (hdrPtr + 8#64) (.own Qp.half) (leBytes64 0#64)) ∗
      (ptsTo hdrPtr (.own Qp.half) (leBytes64 bufPtr) ∗
        ptsTo (hdrPtr + 8#64) (.own Qp.half) (leBytes64 0#64))) ?_
    exact AtomSep.sepConj_mono
      (pure_sepConj_intro_left ⟨hhdr, by decide, hne, by omega⟩ (by sep_cancel))
      (pure_sepConj_intro_left ⟨hhdr, by decide, hne, by omega⟩ (by sep_cancel))
  · simp only [hl0, own_half_ne_full, ↓reduceIte, ptsTo_half_split bufPtr bs]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo hdrPtr (.own Qp.half) (leBytes64 bufPtr) ∗
        ptsTo (hdrPtr + 8#64) (.own Qp.half) (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        ptsTo bufPtr (.own Qp.half) bs) ∗
      (ptsTo hdrPtr (.own Qp.half) (leBytes64 bufPtr) ∗
        ptsTo (hdrPtr + 8#64) (.own Qp.half) (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        ptsTo bufPtr (.own Qp.half) bs ∗ block bufPtr bs.length)) ?_
    exact AtomSep.sepConj_mono
      (pure_sepConj_intro_left ⟨hhdr, hl63, hne, hbnd⟩ (by sep_cancel))
      (pure_sepConj_intro_left ⟨hhdr, hl63, hne, hbnd⟩ (by sep_cancel))

theorem reaches_boxSlice_unborrow_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64) (bs : List (BitVec 8))
    (hperm : P ⊢ (RustBoxSliceOwn block hdrPtr (.own Qp.half) bs ∗
      BoxSliceHalfWitness block hdrPtr bufPtr bs) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit hdrPtr 16 ∗ RawHeapBuf block bs.length bufPtr ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  unfold RustBoxSliceOwn BoxSliceHalfWitness
  rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_left]
  apply Reaches.exists_left; intro bufPtr'
  refine Reaches.assert_pure
    (φ := hdrPtr.toNat + 16 ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64) (by sep_cancel) ?_
  rintro ⟨_hhdr, _hl63, hne, _hbnd⟩
  have hm0 := ptsToU64_half_merge_agree (addr := hdrPtr) (w1 := bufPtr') (w2 := bufPtr)
  have hm1 := ptsToU64_half_merge_agree (addr := hdrPtr + 8#64)
    (w1 := BitVec.ofNat 64 bs.length) (w2 := BitVec.ofNat 64 bs.length)
  sep_rw [hm0]; sep_rw [hm1]
  refine Reaches.assert_pure (φ := bufPtr' = bufPtr) (by sep_cancel) fun hptr_eq => ?_
  subst hptr_eq
  dsimp only [ptsToU64]
  refine reaches_forget_ptsTo hdrPtr 8 (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
  refine reaches_forget_ptsTo (hdrPtr + 8#64) 8
    (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
  refine reaches_merge_uninit hdrPtr 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  rw [show (8 : Nat) + 8 = 16 from rfl]
  by_cases hl0 : bs.length = 0
  · simp only [hl0, ↓reduceIte]
    rw [hl0] at hk; dsimp only [RawHeapBuf] at hk; simp only [↓reduceIte] at hk
    exact Reaches.mono_pre (by sep_cancel) hk
  · simp only [hl0, own_half_ne_full, ↓reduceIte]
    have hm_bs := ptsTo_half_merge_agree (addr := bufPtr') (bs1 := bs) (bs2 := bs) rfl
    sep_rw [hm_bs]
    refine reaches_forget_ptsTo bufPtr' bs.length (by sep_frame; exact Entails.rfl) rfl ?_
    dsimp only [RawHeapBuf] at hk; simp only [hl0, ↓reduceIte] at hk
    refine Reaches.mono_pre ?_ hk
    have hp : (ptsToUninit bufPtr' bs.length ∗ block bufPtr' bs.length) ⊢
        (⌜bufPtr' ≠ 0#64⌝ ∗ ptsToUninit bufPtr' bs.length ∗ block bufPtr' bs.length) :=
      pure_sepConj_intro_left hne (by sep_cancel)
    sep_rw [hp]; sep_cancel

/-- Caller's retained half-ownership of `CliAddressOwn` (`32` B) across HRM calls. -/
@[expose] def CliAddrHalfWitness (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (lCap : Nat) (lPtr : BitVec 64)
    (lName : List (BitVec 8)) (lDev : BitVec 8) (pad7 : List (BitVec 8)) : SepProp :=
  ⌜pad7.length = 7⌝ ∗
  VecHalfWitness block ptr lCap lPtr lName ∗
  ptsToU8 (ptr + 24#64) (.own Qp.half) lDev ∗
  ptsTo (ptr + 25#64) (.own Qp.half) pad7

/-- Opens `CliAddressOwn` (`me`) into `(lCap, lPtr, qTail, pad7)` for `+0x01cc..+0x01e0`. -/
theorem cliAddr_open_me (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (lName : List (BitVec 8)) (lDev : BitVec 8) :
    CliAddressOwn block ptr .full lName lDev ⊢
      ∃ₛ (lCap : Nat) (lPtr : BitVec 64) (qTail : BitVec 128) (pad7 : List (BitVec 8)),
        ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧
          lName.length ≤ lCap ∧ lCap < 2 ^ 63 ∧ lPtr ≠ 0#64 ∧ lPtr.toNat + lCap ≤ 2 ^ 64 ∧
          leBytes128 qTail = leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: pad7)⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 lCap) ∗
        ptsToU64 (ptr + 8#64) .full lPtr ∗
        ptsToU128 (ptr + 16#64) .full qTail ∗
        ptsTo lPtr .full lName ∗
        VecU8Tail block lCap lPtr .full lName := by
  unfold CliAddressOwn
  apply sepExists_elim; intro pad7
  apply pure_sepConj_elim_left; intro ⟨hp32, hpad7⟩
  sep_rw [rustVecU8Own_open_slice block ptr .full lName]
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro lCap
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro lPtr
  rw [sepConj_assoc]; apply pure_sepConj_elim_left
  rintro ⟨_, hle, hc63, hne, hbnd, _⟩
  let bs16 := leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: pad7)
  have hbs16 : bs16.length = 16 := by simp [bs16, leBytes64, hpad7]
  let qTail := word128OfBytesLE bs16 0
  have hq : leBytes128 qTail = bs16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs16) (off := 0) (by omega)]
    simp only [List.drop_zero]
    exact List.take_of_length_le (by omega)
  have hjoin16 : (ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 lName.length) ∗
      ptsToU8 (ptr + 24#64) .full lDev ∗ ptsTo (ptr + 25#64) .full pad7) =
      ptsToU128 (ptr + 16#64) .full qTail := by
    dsimp only [ptsToU64, ptsToU8, ptsToU128]; rw [hq]; symm
    rw [ptsTo_append (addr := ptr + 16#64) (by simp [leBytes64, hpad7])]
    simp only [AtomSep.length_leBytes64, BitVec.add_assoc, BitVec.reduceAdd]
    have h8 := ptsTo_append (addr := ptr + 24#64) (dq := .full) (bs1 := [lDev]) (bs2 := pad7)
      (by simp [hpad7])
    simp only [List.singleton_append, List.length_cons, List.length_nil, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd] at h8
    rw [h8]
  refine Entails.trans ?_ (sepExists_intro _ lCap)
  refine Entails.trans ?_ (sepExists_intro _ lPtr)
  refine Entails.trans ?_ (sepExists_intro _ qTail)
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine pure_sepConj_intro_left ⟨hp32, hpad7, hle, hc63, hne, hbnd, hq⟩ ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 ptr .full (BitVec.ofNat 64 lCap) ∗
    ptsToU64 (ptr + 8#64) .full lPtr ∗
    (ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 lName.length) ∗
      ptsToU8 (ptr + 24#64) .full lDev ∗ ptsTo (ptr + 25#64) .full pad7) ∗
    ptsTo lPtr .full lName ∗ VecU8Tail block lCap lPtr .full lName) ?_
  rw [hjoin16]; sep_cancel

theorem cliAddr_borrow_half (block : BitVec 64 → Nat → SepProp)
    {ptr lPtr : BitVec 64} {lCap : Nat} {qTail : BitVec 128}
    {lName : List (BitVec 8)} {lDev : BitVec 8} {pad7 : List (BitVec 8)}
    (hp32 : ptr.toNat + 32 ≤ 2 ^ 64) (hpad7 : pad7.length = 7)
    (hle : lName.length ≤ lCap) (hc63 : lCap < 2 ^ 63)
    (hne : lPtr ≠ 0#64) (hbnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hq : leBytes128 qTail = leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: pad7)) :
    (ptsToU64 ptr .full (BitVec.ofNat 64 lCap) ∗
      ptsToU64 (ptr + 8#64) .full lPtr ∗
      ptsToU128 (ptr + 16#64) .full qTail ∗
      ptsTo lPtr .full lName ∗
      VecU8Tail block lCap lPtr .full lName) ⊢
      CliAddressOwn block ptr (.own Qp.half) lName lDev ∗
      CliAddrHalfWitness block ptr lCap lPtr lName lDev pad7 := by
  have hsplit16 : ptsToU128 (ptr + 16#64) .full qTail =
      (ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 lName.length) ∗
        ptsToU8 (ptr + 24#64) .full lDev ∗ ptsTo (ptr + 25#64) .full pad7) := by
    dsimp only [ptsToU128, ptsToU64, ptsToU8]; rw [hq]
    rw [ptsTo_append (addr := ptr + 16#64) (by simp [leBytes64, hpad7])]
    simp only [AtomSep.length_leBytes64, BitVec.add_assoc, BitVec.reduceAdd]
    have h8 := ptsTo_append (addr := ptr + 24#64) (dq := .full) (bs1 := [lDev]) (bs2 := pad7)
      (by simp [hpad7])
    simp only [List.singleton_append, List.length_cons, List.length_nil, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd] at h8
    rw [h8]
  rw [hsplit16]
  have hv := rustVecU8_borrow_half block (hdrPtr := ptr) (bufPtr := lPtr) (cap := lCap)
    (bs := lName) (by omega) hle hc63 hne hbnd
  have hd := ptsTo_half_split (ptr + 24#64) [lDev]
  have hp := ptsTo_half_split (ptr + 25#64) pad7
  dsimp only [ptsToU8]; rw [hd, hp]
  sep_rw [hv]
  unfold CliAddressOwn CliAddrHalfWitness; dsimp only [ptsToU8]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad7))
  refine Entails.trans (by sep_perm : _ ⊢
    (RustVecU8Own block ptr (.own Qp.half) lName ∗
      ptsTo (ptr + 24#64) (.own Qp.half) [lDev] ∗
      ptsTo (ptr + 25#64) (.own Qp.half) pad7) ∗
    (VecHalfWitness block ptr lCap lPtr lName ∗
      ptsTo (ptr + 24#64) (.own Qp.half) [lDev] ∗
      ptsTo (ptr + 25#64) (.own Qp.half) pad7)) ?_
  exact AtomSep.sepConj_mono
    (pure_sepConj_intro_left ⟨hp32, hpad7⟩ (by sep_cancel))
    (pure_sepConj_intro_left hpad7 (by sep_cancel))

theorem reaches_cliAddr_unborrow_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (lCap : Nat) (lPtr : BitVec 64)
    (lName : List (BitVec 8)) (lDev : BitVec 8) (pad7 : List (BitVec 8))
    (hperm : P ⊢ (CliAddressOwn block ptr (.own Qp.half) lName lDev ∗
      CliAddrHalfWitness block ptr lCap lPtr lName lDev pad7) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit ptr 32 ∗ RawHeapBuf block lCap lPtr ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  unfold CliAddressOwn CliAddrHalfWitness
  rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_left]
  apply Reaches.exists_left; intro pad7'
  refine Reaches.assert_pure (φ := pad7'.length = 7 ∧ pad7.length = 7) (by sep_cancel; omega) ?_
  rintro ⟨hpad7', hpad7⟩
  have hm_dev := ptsTo_half_merge_agree (addr := ptr + 24#64) (bs1 := [lDev]) (bs2 := [lDev]) rfl
  have hm_pad := ptsTo_half_merge_agree (addr := ptr + 25#64) (bs1 := pad7') (bs2 := pad7)
    (by omega)
  dsimp only [ptsToU8]; sep_rw [hm_dev]; sep_rw [hm_pad]
  refine reaches_vec_unborrow_raw block ptr lCap lPtr lName (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (ptr + 24#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (ptr + 25#64) 7 (by sep_frame; exact Entails.rfl) hpad7 ?_
  refine reaches_merge_uninit ptr 24 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
  rw [show (24 : Nat) + 1 = 25 from rfl]
  refine reaches_merge_uninit ptr 25 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
  rw [show (25 : Nat) + 7 = 32 from rfl]
  exact Reaches.mono_pre (by sep_cancel) hk

/-! ## 3. `CliAddressOwn` (`remote`, `32` B) Detach, Reattach, & Raw Cleanup -/

/-- Detached heap ownership of `CliAddressOwn` separated from its `32`-byte header `(q0, q1)`. -/
@[expose] def CliAddrDetached (block : BitVec 64 → Nat → SepProp)
    (name : List (BitVec 8)) (dev : BitVec 8) (q0 q1 : BitVec 128) : SepProp :=
  ∃ₛ (cap : Nat) (bufPtr : BitVec 64) (pad7 : List (BitVec 8)),
    ⌜pad7.length = 7 ∧ name.length ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 ∧
      leBytes128 q0 = leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr ∧
      leBytes128 q1 = leBytes64 (BitVec.ofNat 64 name.length) ++ (dev :: pad7)⌝ ∗
    ptsTo bufPtr .full name ∗ VecU8Tail block cap bufPtr .full name

theorem cliAddr_detach_qpair (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (name : List (BitVec 8)) (dev : BitVec 8) :
    CliAddressOwn block ptr .full name dev ⊢
      ∃ₛ (q0 q1 : BitVec 128),
        ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ (leBytes128 q1).getD 8 0#8 = dev⌝ ∗
        ptsToU128 ptr .full q0 ∗
        ptsToU128 (ptr + 16#64) .full q1 ∗
        CliAddrDetached block name dev q0 q1 := by
  refine Entails.trans (cliAddr_open_me block ptr name dev) ?_
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply sepExists_elim; intro q1; apply sepExists_elim; intro pad7
  apply pure_sepConj_elim_left; rintro ⟨hp32, hpad7, hle, hc63, hne, hbnd, hq1⟩
  let q0 : BitVec 128 := bufPtr ++ BitVec.ofNat 64 cap
  have hq0 : leBytes128 q0 = leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr :=
    leBytes128_append64 bufPtr (BitVec.ofNat 64 cap)
  have hjoin0 : (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr) =
      ptsToU128 ptr .full q0 := by
    dsimp only [ptsToU64, ptsToU128]; rw [hq0, ptsTo_append (addr := ptr) (by simp)]; rfl
  have hdev8 : (leBytes128 q1).getD 8 0#8 = dev := by
    rw [hq1]; unfold leBytes64; rfl
  refine Entails.trans ?_ (sepExists_intro _ q0)
  refine Entails.trans ?_ (sepExists_intro _ q1)
  refine pure_sepConj_intro_left ⟨hp32, hdev8⟩ ?_
  rw [← sepConj_assoc, hjoin0]; sep_cancel
  unfold CliAddrDetached
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  exact pure_sepConj_intro_left ⟨hpad7, hle, hc63, hne, hbnd, hq0, hq1⟩ (by sep_cancel)

theorem cliAddr_reattach_qpair (block : BitVec 64 → Nat → SepProp)
    {dst : BitVec 64} {name : List (BitVec 8)} {dev : BitVec 8} {q0 q1 : BitVec 128}
    (hdst : dst.toNat + 32 ≤ 2 ^ 64) :
    (ptsToU128 dst .full q0 ∗ ptsToU128 (dst + 16#64) .full q1 ∗
      CliAddrDetached block name dev q0 q1) ⊢
      CliAddressOwn block dst .full name dev := by
  unfold CliAddrDetached
  rw [AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right]; apply sepExists_elim; intro cap
  rw [AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right]; apply sepExists_elim; intro bufPtr
  rw [AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right]; apply sepExists_elim; intro pad7
  apply pull_pure_3r; rintro ⟨hpad7, hle, hc63, hne, hbnd, hq0, hq1⟩
  have hs0 : ptsToU128 dst .full q0 =
      (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full bufPtr) := by
    dsimp only [ptsToU128, ptsToU64]; rw [hq0, ptsTo_append (addr := dst) (by simp)]; rfl
  have hs1 : ptsToU128 (dst + 16#64) .full q1 =
      (ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 name.length) ∗
        ptsToU8 (dst + 24#64) .full dev ∗ ptsTo (dst + 25#64) .full pad7) := by
    dsimp only [ptsToU128, ptsToU64, ptsToU8]; rw [hq1]
    rw [ptsTo_append (addr := dst + 16#64) (by simp [leBytes64, hpad7])]
    simp only [AtomSep.length_leBytes64, BitVec.add_assoc, BitVec.reduceAdd]
    have h8 := ptsTo_append (addr := dst + 24#64) (dq := .full) (bs1 := [dev]) (bs2 := pad7)
      (by simp [hpad7])
    simp only [List.singleton_append, List.length_cons, List.length_nil, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd] at h8
    rw [h8]
  rw [hs0, hs1]
  have hclose := rustVecU8Own_close_slice block (hdrPtr := dst) (bufPtr := bufPtr) (cap := cap)
    (dq := .full) (bs := name) (by omega) hle hc63 hne hbnd
  unfold CliAddressOwn; refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine pure_sepConj_intro_left ⟨hdst, hpad7⟩ ?_
  sep_rw [hclose]; sep_cancel

theorem reaches_open_cliAddr_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (name : List (BitVec 8)) (dev : BitVec 8)
    (hperm : P ⊢ CliAddressOwn block ptr .full name dev ∗ R)
    (hk : ∀ (pCap : Nat) (pPtr : BitVec 64), pCap < 2 ^ 63 → pPtr ≠ 0#64 →
      Reaches onExit pc
        (ptsToU64 ptr .full (BitVec.ofNat 64 pCap) ∗
          ptsToU64 (ptr + 8#64) .full pPtr ∗
          ptsToUninit (ptr + 16#64) 16 ∗
          RawHeapBuf block pCap pPtr ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hperm
    (sepConj_mono_left R (cliAddr_open_me block ptr name dev))) ?_
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro pCap
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro pPtr
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro _qTail
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro _pad7
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨_, _, hle, hc63, hne, hbnd, _⟩
  refine reaches_forget_ptsTo (ptr + 16#64) 16
    (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) (by simp) ?_
  exact reaches_vecTail_to_raw block pCap pPtr name hle hne hbnd
    (by sep_frame; exact Entails.rfl)
    (Reaches.mono_pre (by sep_perm) (hk pCap pPtr hc63 hne))

/-! ## 4. `StoresOwn` 3-Dir (`encrypt`/`decrypt_signal`/`initiate`) & 7-Dir (`decrypt_prekey`) Splits -/

/-- Remaining 5 `DirOwn`s untouched by `encrypt`, `decrypt_signal`, and `initiate`. -/
@[expose] def StoresRest5 (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (st : StoresState) : SepProp :=
  ⌜ptr.toNat + 320 ≤ 2 ^ 64⌝ ∗
  DirOwn block (ptr + 80#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full st.signed ∗
  DirOwn block (ptr + 120#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full st.kyberOneTime ∗
  DirOwn block (ptr + 160#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full st.kyberLastResort ∗
  DirOwn block (ptr + 200#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full st.oneTime ∗
  DirOwn block (ptr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full st.pubDir

theorem storesOwn_split3 (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (st : StoresState) :
    StoresOwn pl block ptr .full st ⊢
      DirOwn block ptr 1#64 0 .full st.identityOwn ∗
      DirOwn block (ptr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full st.identityPeers ∗
      DirOwn block (ptr + 240#64) (pl.atomAddr cst8Atom.id) 8 .full st.sessions ∗
      StoresRest5 pl block ptr st := by
  unfold StoresOwn StoresRest5; sep_perm

theorem storesOwn_unsplit3 (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (st : StoresState) (c1 c2 c7 : DirChanges) :
    (DirOwn block ptr 1#64 0 .full c1 ∗
      DirOwn block (ptr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
      DirOwn block (ptr + 240#64) (pl.atomAddr cst8Atom.id) 8 .full c7 ∗
      StoresRest5 pl block ptr st) ⊢
      StoresOwn pl block ptr .full
        { st with identityOwn := c1, identityPeers := c2, sessions := c7 } := by
  unfold StoresOwn StoresRest5; dsimp only; sep_perm

/-- Remaining 1 `DirOwn` (`pubDir`) untouched by `decrypt_prekey`. -/
@[expose] def StoresRest1 (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (st : StoresState) : SepProp :=
  ⌜ptr.toNat + 320 ≤ 2 ^ 64⌝ ∗
  DirOwn block (ptr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full st.pubDir

theorem storesOwn_split7 (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (st : StoresState) :
    StoresOwn pl block ptr .full st ⊢
      DirOwn block ptr 1#64 0 .full st.identityOwn ∗
      DirOwn block (ptr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full st.identityPeers ∗
      DirOwn block (ptr + 80#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full st.signed ∗
      DirOwn block (ptr + 120#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full st.kyberOneTime ∗
      DirOwn block (ptr + 160#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full st.kyberLastResort ∗
      DirOwn block (ptr + 200#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full st.oneTime ∗
      DirOwn block (ptr + 240#64) (pl.atomAddr cst8Atom.id) 8 .full st.sessions ∗
      StoresRest1 pl block ptr st := by
  unfold StoresOwn StoresRest1; sep_perm

theorem storesOwn_unsplit7 (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (st : StoresState) (c1 c2 c4 c5 c6 c7 : DirChanges) :
    (DirOwn block ptr 1#64 0 .full c1 ∗
      DirOwn block (ptr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
      DirOwn block (ptr + 80#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full st.signed ∗
      DirOwn block (ptr + 120#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full c4 ∗
      DirOwn block (ptr + 160#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full c5 ∗
      DirOwn block (ptr + 200#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full c6 ∗
      DirOwn block (ptr + 240#64) (pl.atomAddr cst8Atom.id) 8 .full c7 ∗
      StoresRest1 pl block ptr st) ⊢
      StoresOwn pl block ptr .full
        { st with identityOwn := c1, identityPeers := c2, kyberOneTime := c4,
                  kyberLastResort := c5, oneTime := c6, sessions := c7 } := by
  unfold StoresOwn StoresRest1; dsimp only; sep_perm

end LibsignalBinary.Proofs.Cli.MainRunReloc2
