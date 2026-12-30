/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.SpecLemmas.SignalSession.RunProofDefs
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecParse1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ParseAlloc

/-!
# `libsignal-cli` `main` `VecHeapOwn`, `CliAddressOwn` Words, & ASCII Injectivity (`Cli.MainExecParse5`)

Defines `VecHeapOwn`, `vecHeapOwn_dealloc`, `rustVecU8Own_{to,of}_vecHeapOwn`,
`cliAddressOwn_{to,of}_words`, `strVec_head_eq`, `printableAscii_eq_of_bytesOfString_eq`,
`four_bytes_eq_of_word32`, and `six_bytes_eq_of_words` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecParse5

open Arm64 ProofLib
open Arm64.Process (bytesOfString)
open AtomSep (
  SepProp Entails emp ptsTo ptsToU8 ptsToU64 ptsToUninit ptsTo_append
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono_left sepConj_mono_right bupd_mono
)
open CryptoVerification.SignalSession (PrintableAsciiArg)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn)
open LibsignalBinary.Proofs.Cli.ParseAlloc (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (
  sliceDescsBytes sliceDescsBytes_length MainStrVecOwn
)

/-! ## 1. `VecHeapOwn` & `CliAddressOwn` Word Decomposition -/

/-- Heap payload of a `Vec<u8>` / `String` detached from its 24-byte stack header. -/
@[expose] def VecHeapOwn (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
  (if cap = 0 then emp
   else ptsTo bufPtr .full bs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
     block bufPtr cap)

theorem vecHeapOwn_dealloc (block : BitVec 64 → Nat → SepProp)
    {cap : Nat} {bufPtr : BitVec 64} {bs : List (BitVec 8)} (hcap : cap ≠ 0) :
    VecHeapOwn block cap bufPtr bs ⊢ |==>
      (⌜bufPtr ≠ 0#64 ∧ cap < 2 ^ 63 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToUninit bufPtr cap ∗ block bufPtr cap) := by
  unfold VecHeapOwn
  simp only [hcap, ↓reduceIte]
  apply pure_sepConj_elim_left; intro ⟨hle, hc63, hnz, hbnd⟩
  have hjoin : ptsToUninit bufPtr cap =
      (ptsToUninit bufPtr bs.length ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) := by
    have h := AtomSep.ptsToUninit_add (addr := bufPtr) (m := bs.length) (n := cap - bs.length)
      (by omega)
    rwa [show bs.length + (cap - bs.length) = cap by omega] at h
  rw [hjoin]
  have hp : bufPtr ≠ 0#64 ∧ cap < 2 ^ 63 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 := ⟨hnz, hc63, hbnd⟩
  refine Entails.trans ?_ (bupd_mono (pure_sepConj_intro_left hp Entails.rfl))
  sep_frame

theorem rustVecU8Own_to_vecHeapOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Own block ptr .full bs ⊢
      ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
        ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ cap < 2 ^ 63⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        VecHeapOwn block cap bufPtr bs := by
  unfold RustVecU8Own VecHeapOwn
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro ⟨hp24, hle, hc63, hnz, hbnd⟩
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hp24, hc63⟩ ?_
  simp only [↓reduceIte]
  refine Entails.trans ?_
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨hle, hc63, hnz, hbnd⟩ Entails.rfl))))
  by_cases hc : cap = 0 <;> simp only [hc, ↓reduceIte] <;> sep_cancel

theorem rustVecU8Own_of_vecHeapOwn (block : BitVec 64 → Nat → SepProp)
    {ptr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hp24 : ptr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (ptr + 8#64) .full bufPtr ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      VecHeapOwn block cap bufPtr bs) ⊢
      RustVecU8Own block ptr .full bs := by
  unfold RustVecU8Own VecHeapOwn
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [↓reduceIte]
  have hperm :
      (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
          if cap = 0 then emp
          else ptsTo bufPtr .full bs ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
            block bufPtr cap)) ⊢
      (⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        if cap = 0 then emp
        else ptsTo bufPtr .full bs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
          block bufPtr cap) := by sep_perm
  refine Entails.trans hperm ?_
  apply pure_sepConj_elim_left; intro ⟨hle, hc63, hnz, hbnd⟩
  exact pure_sepConj_intro_left ⟨hp24, hle, hc63, hnz, hbnd⟩ Entails.rfl

private theorem leBytes64_head_tail (w : BitVec 64) :
    leBytes64 w =
      w.truncate 8 :: [w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8,
        w.extractLsb' 32 8, w.extractLsb' 40 8, w.extractLsb' 48 8, w.extractLsb' 56 8] := by
  simp only [leBytes64, List.cons.injEq, and_true]
  ext i hi
  simp

theorem cliAddressOwn_to_words (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (name : List (BitVec 8)) (devId : BitVec 8) :
    CliAddressOwn block ptr .full name devId ⊢
      ∃ₛ (cap : Nat) (bufPtr devWord : BitVec 64),
        ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ cap < 2 ^ 63 ∧ devWord.truncate 8 = devId⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 name.length) ∗
        ptsToU64 (ptr + 24#64) .full devWord ∗
        VecHeapOwn block cap bufPtr name := by
  unfold CliAddressOwn
  apply sepExists_elim; intro pad7
  apply pure_sepConj_elim_left; intro ⟨hp32, hlen7⟩
  refine Entails.trans (sepConj_mono_left _ (rustVecU8Own_to_vecHeapOwn block ptr name)) ?_
  rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro cap
  rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro bufPtr
  simp only [AtomSep.sepConj_assoc]
  apply pure_sepConj_elim_left; intro ⟨_, hc63⟩
  let devWord : BitVec 64 := word64OfBytesLE (devId :: pad7) 0
  have hle : leBytes64 devWord = devId :: pad7 := by
    have h := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := devId :: pad7) (off := 0)
      (by simp [hlen7])
    simpa [List.take_of_length_le (by simp [hlen7] : (devId :: pad7).length ≤ 8)] using h
  have htr : devWord.truncate 8 = devId :=
    (List.cons.inj ((leBytes64_head_tail devWord).symm.trans hle)).1
  have hjoin :
      (ptsToU8 (ptr + 24#64) .full devId ∗ ptsTo (ptr + 25#64) .full pad7) =
      ptsToU64 (ptr + 24#64) .full devWord := by
    dsimp only [ptsToU8, ptsToU64]
    rw [hle]
    have h1 := ptsTo_append (addr := ptr + 24#64) (dq := .full) (bs1 := [devId])
      (bs2 := pad7) (by simp [hlen7])
    have ha : (ptr + 24#64) + BitVec.ofNat 64 [devId].length = ptr + 25#64 := by
      change (ptr + 24#64) + 1#64 = ptr + 25#64; bv_omega
    rw [ha] at h1; exact h1.symm
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (sepExists_intro _ devWord)
  refine pure_sepConj_intro_left ⟨hp32, hc63, htr⟩ ?_
  rw [hjoin]
  sep_perm

theorem cliAddressOwn_of_words (block : BitVec 64 → Nat → SepProp)
    {ptr bufPtr devWord : BitVec 64} {cap : Nat} {name : List (BitVec 8)} {devId : BitVec 8}
    (hp32 : ptr.toNat + 32 ≤ 2 ^ 64) (htr : devWord.truncate 8 = devId) :
    (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (ptr + 8#64) .full bufPtr ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 name.length) ∗
      ptsToU64 (ptr + 24#64) .full devWord ∗
      VecHeapOwn block cap bufPtr name) ⊢
      CliAddressOwn block ptr .full name devId := by
  unfold CliAddressOwn
  let pad7 : List (BitVec 8) :=
    [devWord.extractLsb' 8 8, devWord.extractLsb' 16 8, devWord.extractLsb' 24 8,
      devWord.extractLsb' 32 8, devWord.extractLsb' 40 8, devWord.extractLsb' 48 8,
      devWord.extractLsb' 56 8]
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine pure_sepConj_intro_left ⟨hp32, rfl⟩ ?_
  have hsplit :
      ptsToU64 (ptr + 24#64) .full devWord =
      (ptsToU8 (ptr + 24#64) .full devId ∗ ptsTo (ptr + 25#64) .full pad7) := by
    dsimp only [ptsToU64, ptsToU8]
    rw [leBytes64_head_tail devWord, htr]
    have h1 := ptsTo_append (addr := ptr + 24#64) (dq := .full) (bs1 := [devId])
      (bs2 := pad7) (by simp [pad7])
    have ha : (ptr + 24#64) + BitVec.ofNat 64 [devId].length = ptr + 25#64 := by
      change (ptr + 24#64) + 1#64 = ptr + 25#64; bv_omega
    rwa [ha] at h1
  rw [hsplit]
  refine Entails.trans (Q :=
      (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 name.length) ∗
        VecHeapOwn block cap bufPtr name) ∗
      ptsToU8 (ptr + 24#64) .full devId ∗ ptsTo (ptr + 25#64) .full pad7) (by sep_perm) ?_
  exact sepConj_mono_left _ (rustVecU8Own_of_vecHeapOwn block (by omega))

/-! ## 2. `MainStrVecOwn` Head Accessors & ASCII Injectivity -/

theorem strVec_head_eq (block : BitVec 64 → Nat → SepProp)
    {strCap : Nat} {strBufPtr p0 : BitVec 64} {bs0 : List (BitVec 8)}
    {tl : List (BitVec 64 × List (BitVec 8))} (htl : tl.length ≤ 2048) :
    MainStrVecOwn block strCap strBufPtr ((p0, bs0) :: tl) =
      (⌜4 ≤ strCap ∧ ((p0, bs0) :: tl).length ≤ strCap ∧ strCap ≤ 4096 ∧
          strBufPtr ≠ 0#64 ∧ strBufPtr.toNat % 16 = 0 ∧
          strBufPtr.toNat + 16 * strCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 strBufPtr .full p0 ∗
        ptsToU64 (strBufPtr + 8#64) .full (BitVec.ofNat 64 bs0.length) ∗
        ptsTo (strBufPtr + 16#64) .full (sliceDescsBytes tl) ∗
        ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * ((p0, bs0) :: tl).length))
          (16 * (strCap - ((p0, bs0) :: tl).length)) ∗
        block strBufPtr (16 * strCap)) := by
  unfold MainStrVecOwn
  have hcons : sliceDescsBytes ((p0, bs0) :: tl) =
      leBytes64 p0 ++ (leBytes64 (BitVec.ofNat 64 bs0.length) ++ sliceDescsBytes tl) := rfl
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  rw [hcons]
  have hpair := (ptsToU64_pair_eq strBufPtr p0 (BitVec.ofNat 64 bs0.length)).symm
  have happ :
      ptsTo strBufPtr .full
        (leBytes64 p0 ++ (leBytes64 (BitVec.ofNat 64 bs0.length) ++ sliceDescsBytes tl)) =
      (ptsTo strBufPtr .full (leBytes64 p0 ++ leBytes64 (BitVec.ofNat 64 bs0.length)) ∗
        ptsTo (strBufPtr + 16#64) .full (sliceDescsBytes tl)) := by
    rw [← List.append_assoc]
    have hlen16 : (leBytes64 p0 ++ leBytes64 (BitVec.ofNat 64 bs0.length)).length = 16 := rfl
    have h := ptsTo_append (addr := strBufPtr) (dq := .full)
      (bs1 := leBytes64 p0 ++ leBytes64 (BitVec.ofNat 64 bs0.length))
      (bs2 := sliceDescsBytes tl)
      (by rw [hlen16, sliceDescsBytes_length]; omega)
    rwa [hlen16] at h
  rw [happ, hpair]
  simp only [AtomSep.sepConj_assoc]

private theorem ascii_list_inj : ∀ (l1 l2 : List Char),
    (∀ c ∈ l1, c.toNat < 256) → (∀ c ∈ l2, c.toNat < 256) →
    l1.map (fun c => BitVec.ofNat 8 c.toNat) = l2.map (fun c => BitVec.ofNat 8 c.toNat) →
    l1 = l2
  | [], [], _, _, _ => rfl
  | _ :: _, [], _, _, h => by cases h
  | [], _ :: _, _, _, h => by cases h
  | c1 :: r1, c2 :: r2, h1, h2, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have hc : c1 = c2 := by
      apply Char.ext
      apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      have ht := congrArg BitVec.toNat h.1
      have lt1 := h1 c1 List.mem_cons_self
      have lt2 := h2 c2 List.mem_cons_self
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt lt1, Nat.mod_eq_of_lt lt2] at ht
      exact ht
    rw [hc, ascii_list_inj r1 r2 (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
        (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) h.2]

theorem printableAscii_eq_of_bytesOfString_eq {s lit : String}
    (hs : PrintableAsciiArg s) (hlit : ∀ c ∈ lit.toList, c.toNat < 256)
    (heq : bytesOfString s = bytesOfString lit) : s = lit :=
  String.ext (ascii_list_inj s.toList lit.toList
    (fun c hc => Nat.lt_trans (hs.2 c hc).2 (by decide)) hlit heq)

theorem four_bytes_eq_of_word32 {bs : List (BitVec 8)} {w : BitVec 32}
    (hlen : bs.length = 4) (hw : word32OfBytesLE bs 0 = w) :
    bs = leBytes32 w := by
  have h := AtomSep.Pure.leBytes32_word32OfBytesLE (xs := bs) (off := 0) (by omega)
  rw [hw] at h
  simpa [List.take_of_length_le (by omega : bs.length ≤ 4)] using h.symm

theorem six_bytes_eq_of_words {b0 b1 b2 b3 b4 b5 : BitVec 8}
    {w4 : BitVec 32} {w2 : BitVec 16}
    (hw4 : word32OfBytesLE [b0, b1, b2, b3] 0 = w4)
    (hw2 : word16OfBytesLE [b4, b5] 0 = w2) :
    [b0, b1, b2, b3, b4, b5] = leBytes32 w4 ++ leBytes16 w2 := by
  have h1 := AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b0, b1, b2, b3]) (off := 0) (by simp)
  have h2 := AtomSep.Pure.leBytes16_word16OfBytesLE (xs := [b4, b5]) (off := 0) (by simp)
  rw [hw4] at h1; rw [hw2] at h2
  have e1 : [b0, b1, b2, b3] = leBytes32 w4 := by simpa using h1.symm
  have e2 : [b4, b5] = leBytes16 w2 := by simpa using h2.symm
  change [b0, b1, b2, b3] ++ [b4, b5] = _
  rw [e1, e2]

end LibsignalBinary.Proofs.Cli.MainExecParse5
