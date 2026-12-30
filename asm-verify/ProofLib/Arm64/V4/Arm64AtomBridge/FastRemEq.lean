/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2.Unwind
public import ProofLib.Arm64.V4.Arm64Abi
public import ProofLib.Arm64.V4.Arm64AtomTypes
public import ProofLib.Arm64.V4.Arm64Rules
public import ProofLib.Arm64.V4.Arm64RulesMemExt
public import ProofLib.Arm64.V4.Arm64StackProbe
public import ProofLib.Arm64.Core.Lo12Reloc
public import ProofLib.Arm64.Core.ObjUnit
public import ProofLib.Arm64.V4.Arm64AtomBridge.Checkers

import ProofLib.Arm64.BV.Decode
import ProofLib.Core.V4.L1.Prologue
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Arm64.Effects.Hoare
import ProofLib.Core.IPM.Dsl
import ProofLib.Arm64.Logic.World
import ProofLib.Arm64.Sep.Tactics

/-!
# `Arm64AtomBridge.FastRemEq`

Equivalence theorems connecting fast/rem single-step checkers to slow checkers.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V4

open _root_.Arm64
open ProofLib.V4
open ProofLib.V4.L1
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open AtomSep.Effects
open AtomSep.IPM

private theorem checkArm64AtomSingleAdrpFast_eq (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (st : Arm64StepState) (remOps : List Op) :
    checkArm64AtomSingleAdrpFast atom cc hints off st remOps =
      checkArm64AtomSingleAdrp atom cc hints off st remOps := by
  unfold checkArm64AtomSingleAdrpFast checkArm64AtomSingleAdrp
  cases hM : matchSingleAdrpOps? remOps with
  | some _ => rfl
  | none =>
      cases relocSiteAt atom.relocs off with
      | none => rfl
      | some r => dsimp only; split <;> simp

private theorem checkArm64AtomAdrpGotFast_eq (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (st : Arm64StepState) (remOps : List Op) :
    checkArm64AtomAdrpGotFast atom cc hints off st remOps =
      checkArm64AtomAdrpGot atom cc hints off st remOps := by
  unfold checkArm64AtomAdrpGotFast checkArm64AtomAdrpGot
  cases hG : hints.gotRefs with
  | nil =>
      cases relocSiteAt atom.relocs off with
      | none => rfl
      | some r =>
          dsimp only
          split
          · split <;> simp
          · rfl
  | cons g gs =>
      dsimp only
      split
      · rfl
      · rename_i hne
        cases relocSiteAt atom.relocs off with
        | none => rfl
        | some r =>
            dsimp only
            split
            · split
              · exfalso; exact hne _ _ _ _ rfl rfl
              · rfl
            · rfl

private theorem checkArm64AtomGotLdrFast_eq (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (st : Arm64StepState) (remOps : List Op) :
    checkArm64AtomGotLdrFast atom cc hints off st remOps =
      checkArm64AtomGotLdr atom cc hints off st remOps := by
  unfold checkArm64AtomGotLdrFast checkArm64AtomGotLdr
  cases hG : hints.gotRefs with
  | nil =>
      cases relocSiteAt atom.relocs off with
      | none => rfl
      | some r =>
          dsimp only
          split
          · cases arm64GprLoc? _ <;> cases arm64GprLoc? _ <;> try rfl
            dsimp only
            cases arm64Lookup st.locMap _ <;> try rfl
            dsimp only
            cases matchGotLdrOps? remOps with
            | none => rfl
            | some _ => dsimp only; split <;> simp
          · rfl
  | cons g gs =>
      cases hM : matchGotLdrOps? remOps with
      | some _ => rfl
      | none =>
          cases relocSiteAt atom.relocs off with
          | none => rfl
          | some r =>
              dsimp only
              split
              · cases arm64GprLoc? _ <;> cases arm64GprLoc? _ <;> try rfl
                dsimp only
                cases arm64Lookup st.locMap _ <;> rfl
              · rfl

public section

theorem word32OfRem_eq {bs rem : List (BitVec 8)} {off : Nat}
    (hRem : rem = bs.drop off) :
    word32OfRem rem = word32OfBytesLE bs off := by
  subst hRem
  have h : word32OfBytesLE (bs.drop off) 0 = word32OfBytesLE bs off := by
    unfold word32OfBytesLE
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero]
  rw [← h]
  cases bs.drop off with
  | nil => rfl
  | cons b0 r1 =>
    cases r1 with
    | nil => rfl
    | cons b1 r2 =>
      cases r2 with
      | nil => rfl
      | cons b2 r3 =>
        cases r3 with
        | nil => rfl
        | cons b3 rest =>
          simp [word32OfRem, word32OfBytesLE]

end -- public section

private theorem hasAtLeastBytes_eq (k : Nat) (rem : List (BitVec 8)) :
    hasAtLeastBytes k rem = decide (k ≤ rem.length) := by
  induction k generalizing rem with
  | zero => simp [hasAtLeastBytes]
  | succ k ih =>
    cases rem with
    | nil => simp [hasAtLeastBytes]
    | cons _ xs => simp [hasAtLeastBytes, ih]

public section

theorem hasAtLeastBytes_drop {bs rem : List (BitVec 8)} {off k : Nat}
    (hk : 0 < k) (hRem : rem = bs.drop off) :
    hasAtLeastBytes k rem = decide (off + k ≤ bs.length) := by
  rw [hasAtLeastBytes_eq, hRem, List.length_drop]
  exact decide_eq_decide.mpr (by omega)

theorem relaxableAdrpAddWords_eq (atom : CodeAtom) (off : Nat) {w0 w1 : BitVec 32}
    (hw0 : w0 = word32OfBytesLE atom.bytes off)
    (hw1 : w1 = word32OfBytesLE atom.bytes (off + 4)) :
    relaxableAdrpAddWords atom.relocs off w0 w1 = relaxableAdrpAddAt atom off := by
  subst hw0; subst hw1; rfl

end -- public section

private theorem relaxableGotPairWords_eq (atom : CodeAtom) (off : Nat) {w0 w1 : BitVec 32}
    (hw0 : w0 = word32OfBytesLE atom.bytes off)
    (hw1 : w1 = word32OfBytesLE atom.bytes (off + 4)) :
    relaxableGotPairWords atom.relocs off w0 w1 = relaxableGotPairAt atom off := by
  subst hw0; subst hw1; rfl

private theorem relaxableTlsIePairWords_eq (atom : CodeAtom) (off : Nat) {w0 w1 : BitVec 32}
    (hw0 : w0 = word32OfBytesLE atom.bytes off)
    (hw1 : w1 = word32OfBytesLE atom.bytes (off + 4)) :
    relaxableTlsIePairWords atom.relocs off w0 w1 = relaxableTlsIePairAt atom off := by
  subst hw0; subst hw1; rfl

private theorem relaxableAdrpAddPrev_eq (atom : CodeAtom) (off : Nat)
    {prevW? : Option (BitVec 32)} {w0 : BitVec 32}
    (hGe : 4 ≤ off)
    (hPrev : ∀ pw, prevW? = some pw → 4 ≤ off ∧ pw = word32OfBytesLE atom.bytes (off - 4))
    (hw0 : w0 = word32OfBytesLE atom.bytes off) :
    relaxableAdrpAddPrev atom off prevW? w0 = relaxableAdrpAddAt atom (off - 4) := by
  cases hP : prevW? with
  | none => rfl
  | some pw =>
      obtain ⟨_, hpw⟩ := hPrev pw hP
      have hadd : off - 4 + 4 = off := by omega
      unfold relaxableAdrpAddPrev
      dsimp only
      exact relaxableAdrpAddWords_eq atom (off - 4) hpw (by rw [hadd]; exact hw0)

private theorem relaxableGotPairPrev_eq (atom : CodeAtom) (off : Nat)
    {prevW? : Option (BitVec 32)} {w0 : BitVec 32}
    (hGe : 4 ≤ off)
    (hPrev : ∀ pw, prevW? = some pw → 4 ≤ off ∧ pw = word32OfBytesLE atom.bytes (off - 4))
    (hw0 : w0 = word32OfBytesLE atom.bytes off) :
    relaxableGotPairPrev atom off prevW? w0 = relaxableGotPairAt atom (off - 4) := by
  cases hP : prevW? with
  | none => rfl
  | some pw =>
      obtain ⟨_, hpw⟩ := hPrev pw hP
      have hadd : off - 4 + 4 = off := by omega
      unfold relaxableGotPairPrev
      dsimp only
      exact relaxableGotPairWords_eq atom (off - 4) hpw (by rw [hadd]; exact hw0)

private theorem relaxableTlsIePairPrev_eq (atom : CodeAtom) (off : Nat)
    {prevW? : Option (BitVec 32)} {w0 : BitVec 32}
    (hGe : 4 ≤ off)
    (hPrev : ∀ pw, prevW? = some pw → 4 ≤ off ∧ pw = word32OfBytesLE atom.bytes (off - 4))
    (hw0 : w0 = word32OfBytesLE atom.bytes off) :
    relaxableTlsIePairPrev atom off prevW? w0 = relaxableTlsIePairAt atom (off - 4) := by
  cases hP : prevW? with
  | none => rfl
  | some pw =>
      obtain ⟨_, hpw⟩ := hPrev pw hP
      have hadd : off - 4 + 4 = off := by omega
      unfold relaxableTlsIePairPrev
      dsimp only
      exact relaxableTlsIePairWords_eq atom (off - 4) hpw (by rw [hadd]; exact hw0)

private theorem relaxableAdrpAddAt_none_of_kind_ne {atom : CodeAtom} {off : Nat} {r : RelocSite}
    (hRel : relocSiteAt atom.relocs off = some r) (hk : r.kind ≠ .adrpHi21) :
    relaxableAdrpAddAt atom off = none := by
  unfold relaxableAdrpAddAt
  rw [hRel]
  have hne : (r.kind != .adrpHi21) = true := bne_iff_ne.mpr hk
  simp [hne]

private theorem relaxableGotPairAt_none_of_kind_ne {atom : CodeAtom} {off : Nat} {r : RelocSite}
    (hRel : relocSiteAt atom.relocs off = some r) (hk : r.kind ≠ .adrGotPage) :
    relaxableGotPairAt atom off = none := by
  unfold relaxableGotPairAt
  rw [hRel]
  have hne : (r.kind != .adrGotPage) = true := bne_iff_ne.mpr hk
  simp [hne]

private theorem relaxableTlsIePairAt_none_of_kind_ne {atom : CodeAtom} {off : Nat} {r : RelocSite}
    (hRel : relocSiteAt atom.relocs off = some r) (hk : r.kind ≠ .tlsieAdrGottprelPage21) :
    relaxableTlsIePairAt atom off = none := by
  unfold relaxableTlsIePairAt
  rw [hRel]
  have hne : (r.kind != .tlsieAdrGottprelPage21) = true := bne_iff_ne.mpr hk
  simp [hne]

private theorem relaxableAdrpAddAt_prev_none_of_kind_ne {atom : CodeAtom} {off : Nat} {r : RelocSite}
    (hGe : 4 ≤ off) (hRel : relocSiteAt atom.relocs off = some r) (hk : r.kind ≠ .addLo12) :
    relaxableAdrpAddAt atom (off - 4) = none := by
  unfold relaxableAdrpAddAt
  cases relocSiteAt atom.relocs (off - 4) with
  | none => rfl
  | some r1 =>
      dsimp only
      split
      · rfl
      · have hadd : off - 4 + 4 = off := by omega
        rw [hadd, hRel]
        have hfalse : (r.kind == .addLo12) = false := beq_false_of_ne hk
        simp [hfalse]

private theorem relaxableGotPairAt_prev_none_of_kind_ne {atom : CodeAtom} {off : Nat} {r : RelocSite}
    (hGe : 4 ≤ off) (hRel : relocSiteAt atom.relocs off = some r) (hk : r.kind ≠ .ld64GotLo12Nc) :
    relaxableGotPairAt atom (off - 4) = none := by
  unfold relaxableGotPairAt
  cases relocSiteAt atom.relocs (off - 4) with
  | none => rfl
  | some r1 =>
      dsimp only
      split
      · rfl
      · have hadd : off - 4 + 4 = off := by omega
        rw [hadd, hRel]
        have hfalse : (r.kind == .ld64GotLo12Nc) = false := beq_false_of_ne hk
        simp [hfalse]

private theorem relaxableTlsIePairAt_prev_none_of_kind_ne {atom : CodeAtom} {off : Nat}
    {r : RelocSite} (hGe : 4 ≤ off) (hRel : relocSiteAt atom.relocs off = some r)
    (hk : r.kind ≠ .tlsieLd64GottprelLo12Nc) :
    relaxableTlsIePairAt atom (off - 4) = none := by
  unfold relaxableTlsIePairAt
  cases relocSiteAt atom.relocs (off - 4) with
  | none => rfl
  | some r1 =>
      dsimp only
      split
      · rfl
      · have hadd : off - 4 + 4 = off := by omega
        rw [hadd, hRel]
        have hfalse : (r.kind == .tlsieLd64GottprelLo12Nc) = false := beq_false_of_ne hk
        simp [hfalse]

private theorem isStandaloneRelocOffsetRem_eq (atom : CodeAtom) (off : Nat) (r : RelocSite)
    {prevW? : Option (BitVec 32)} {w0 w1 : BitVec 32}
    (hRel : relocSiteAt atom.relocs off = some r)
    (hPrev : ∀ pw, prevW? = some pw → 4 ≤ off ∧ pw = word32OfBytesLE atom.bytes (off - 4))
    (hw0 : w0 = word32OfBytesLE atom.bytes off)
    (hw1 : w1 = word32OfBytesLE atom.bytes (off + 4)) :
    isStandaloneRelocOffsetRem atom off r prevW? w0 w1 =
      isStandaloneRelocOffset atom off := by
  unfold isStandaloneRelocOffsetRem isStandaloneRelocOffset
  by_cases hGe : 4 ≤ off
  · have hDec : decide (4 ≤ off) = true := decide_eq_true hGe
    cases hk : r.kind <;>
      simp only [hDec, Bool.not_true, Bool.false_or,
        relaxableAdrpAddWords_eq atom off hw0 hw1,
        relaxableGotPairWords_eq atom off hw0 hw1,
        relaxableTlsIePairWords_eq atom off hw0 hw1,
        relaxableAdrpAddPrev_eq atom off hGe hPrev hw0,
        relaxableGotPairPrev_eq atom off hGe hPrev hw0,
        relaxableTlsIePairPrev_eq atom off hGe hPrev hw0] <;>
      (try rw [relaxableAdrpAddAt_none_of_kind_ne hRel (by rw [hk]; decide)]) <;>
      (try rw [relaxableGotPairAt_none_of_kind_ne hRel (by rw [hk]; decide)]) <;>
      (try rw [relaxableTlsIePairAt_none_of_kind_ne hRel (by rw [hk]; decide)]) <;>
      (try rw [relaxableAdrpAddAt_prev_none_of_kind_ne hGe hRel (by rw [hk]; decide)]) <;>
      (try rw [relaxableGotPairAt_prev_none_of_kind_ne hGe hRel (by rw [hk]; decide)]) <;>
      (try rw [relaxableTlsIePairAt_prev_none_of_kind_ne hGe hRel (by rw [hk]; decide)]) <;>
      simp
  · have hDec : decide (4 ≤ off) = false := decide_eq_false hGe
    cases hk : r.kind <;>
      simp only [hDec, Bool.not_false, Bool.true_or, Bool.and_true,
        relaxableAdrpAddWords_eq atom off hw0 hw1,
        relaxableGotPairWords_eq atom off hw0 hw1,
        relaxableTlsIePairWords_eq atom off hw0 hw1] <;>
      (try rw [relaxableAdrpAddAt_none_of_kind_ne hRel (by rw [hk]; decide)]) <;>
      (try rw [relaxableGotPairAt_none_of_kind_ne hRel (by rw [hk]; decide)]) <;>
      (try rw [relaxableTlsIePairAt_none_of_kind_ne hRel (by rw [hk]; decide)]) <;>
      simp

private theorem standaloneRelocOpsRem?_eq (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (off : Nat) (r : RelocSite) {prevW? : Option (BitVec 32)} {w0 w1 : BitVec 32}
    (sym : SymId) (symAddend : Int) (st : Arm64StepState)
    (hRel : relocSiteAt atom.relocs off = some r)
    (hPrev : ∀ pw, prevW? = some pw → 4 ≤ off ∧ pw = word32OfBytesLE atom.bytes (off - 4))
    (hw0 : w0 = word32OfBytesLE atom.bytes off)
    (hw1 : w1 = word32OfBytesLE atom.bytes (off + 4)) :
    standaloneRelocOpsRem? atom cc off r prevW? w0 w1 sym symAddend st =
      standaloneRelocOps? atom cc off r sym symAddend st := by
  unfold standaloneRelocOpsRem? standaloneRelocOps?
  rw [isStandaloneRelocOffsetRem_eq atom off r hRel hPrev hw0 hw1]
  split
  · by_cases hGe : 4 ≤ off
    · rw [relaxableAdrpAddPrev_eq atom off hGe hPrev hw0]
    · simp [decide_eq_false hGe]
  · rw [hw0]

public section

theorem checkArm64AtomStandaloneRelocRem_eq (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r : RelocSite)
    {prevW? : Option (BitVec 32)} {w0 w1 : BitVec 32}
    (st : Arm64StepState) (remOps : List Op)
    (hRel : relocSiteAt atom.relocs off = some r)
    (hPrev : ∀ pw, prevW? = some pw → 4 ≤ off ∧ pw = word32OfBytesLE atom.bytes (off - 4))
    (hw0 : w0 = word32OfBytesLE atom.bytes off)
    (hw1 : w1 = word32OfBytesLE atom.bytes (off + 4)) :
    checkArm64AtomStandaloneRelocRem atom cc hints off r prevW? w0 w1 st remOps =
      checkArm64AtomStandaloneReloc atom cc hints off r st remOps := by
  unfold checkArm64AtomStandaloneRelocRem checkArm64AtomStandaloneReloc
  cases remOps with
  | nil => rfl
  | cons op rest =>
      cases op with
      | pure p args =>
          cases p <;> cases args <;> try rfl
          dsimp only
          cases hints.dataRefs.find? _ with
          | none => rfl
          | some _ =>
              dsimp only
              rw [standaloneRelocOpsRem?_eq atom cc off r _ _ st hRel hPrev hw0 hw1]
      | _ => rfl

theorem checkArm64AtomSingleAdrpRem_eq (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r : RelocSite)
    {prevW? : Option (BitVec 32)} {w0 w1 : BitVec 32}
    (st : Arm64StepState) (remOps : List Op)
    (hRel : relocSiteAt atom.relocs off = some r)
    (hPrev : ∀ pw, prevW? = some pw → 4 ≤ off ∧ pw = word32OfBytesLE atom.bytes (off - 4))
    (hw0 : w0 = word32OfBytesLE atom.bytes off)
    (hw1 : w1 = word32OfBytesLE atom.bytes (off + 4)) :
    checkArm64AtomSingleAdrpRem atom cc hints off r prevW? w0 w1 st remOps =
      checkArm64AtomSingleAdrp atom cc hints off st remOps := by
  unfold checkArm64AtomSingleAdrpRem checkArm64AtomSingleAdrp
  rw [hRel, isStandaloneRelocOffsetRem_eq atom off r hRel hPrev hw0 hw1, hw0]
  dsimp only
  cases matchSingleAdrpOps? remOps with
  | some _ => dsimp only; rw [Bool.and_comm]
  | none => dsimp only; split <;> rfl

theorem checkArm64AtomSingleAddLo12Rem_eq (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r : RelocSite)
    {prevW? : Option (BitVec 32)} {w0 w1 : BitVec 32}
    (st : Arm64StepState) (remOps : List Op)
    (hRel : relocSiteAt atom.relocs off = some r)
    (hPrev : ∀ pw, prevW? = some pw → 4 ≤ off ∧ pw = word32OfBytesLE atom.bytes (off - 4))
    (hw0 : w0 = word32OfBytesLE atom.bytes off)
    (hw1 : w1 = word32OfBytesLE atom.bytes (off + 4)) :
    checkArm64AtomSingleAddLo12Rem atom cc hints off r prevW? w0 w1 st remOps =
      checkArm64AtomSingleAddLo12 atom cc hints off st remOps := by
  unfold checkArm64AtomSingleAddLo12Rem checkArm64AtomSingleAddLo12
  rw [hRel, isStandaloneRelocOffsetRem_eq atom off r hRel hPrev hw0 hw1, hw0]
  dsimp only
  have hCond :
      ((r.kind == .addLo12) &&
        ((word32OfBytesLE atom.bytes off &&& 0xffc00000#32) == 0x91000000#32) &&
        isStandaloneRelocOffset atom off) =
      ((r.kind == .addLo12) &&
        isStandaloneRelocOffset atom off &&
        ((word32OfBytesLE atom.bytes off &&& 0xffc00000#32) == 0x91000000#32)) := by
    simp [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
  rw [hCond]
  cases matchLo12AddOps? remOps with
  | some _ => dsimp only
  | none =>
      dsimp only
      split
      · cases arm64GprLoc? _ <;> cases arm64GprLoc? _ <;> try rfl
        dsimp only
        cases arm64Lookup st.locMap _ <;> rfl
      · rfl

theorem checkArm64AtomLdstLo12Rem_eq (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r : RelocSite)
    {prevW? : Option (BitVec 32)} {w0 w1 : BitVec 32}
    (st : Arm64StepState) (remOps : List Op)
    (hRel : relocSiteAt atom.relocs off = some r)
    (hPrev : ∀ pw, prevW? = some pw → 4 ≤ off ∧ pw = word32OfBytesLE atom.bytes (off - 4))
    (hw0 : w0 = word32OfBytesLE atom.bytes off)
    (hw1 : w1 = word32OfBytesLE atom.bytes (off + 4)) :
    checkArm64AtomLdstLo12Rem atom cc hints off r prevW? w0 w1 st remOps =
      checkArm64AtomLdstLo12 atom cc hints off st remOps := by
  unfold checkArm64AtomLdstLo12Rem checkArm64AtomLdstLo12
  rw [hRel, isStandaloneRelocOffsetRem_eq atom off r hRel hPrev hw0 hw1, hw0]

theorem checkArm64AtomLdstLo12ExtRem_eq (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r : RelocSite)
    {prevW? : Option (BitVec 32)} {w0 w1 : BitVec 32}
    (st : Arm64StepState) (remOps : List Op)
    (hRel : relocSiteAt atom.relocs off = some r)
    (hPrev : ∀ pw, prevW? = some pw → 4 ≤ off ∧ pw = word32OfBytesLE atom.bytes (off - 4))
    (hw0 : w0 = word32OfBytesLE atom.bytes off)
    (hw1 : w1 = word32OfBytesLE atom.bytes (off + 4)) :
    checkArm64AtomLdstLo12ExtRem atom cc hints off r prevW? w0 w1 st remOps =
      checkArm64AtomLdstLo12Ext atom cc hints off st remOps := by
  unfold checkArm64AtomLdstLo12ExtRem checkArm64AtomLdstLo12Ext
  cases remOps with
  | nil => rfl
  | cons op rest =>
      cases op with
      | pure p args =>
          cases p <;> cases args <;> try rfl
          dsimp only
          rw [hRel, isStandaloneRelocOffsetRem_eq atom off r hRel hPrev hw0 hw1, hw0]
      | _ => rfl

theorem checkArm64AtomAdrpGotRem_eq (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r : RelocSite)
    {prevW? : Option (BitVec 32)} {w0 w1 : BitVec 32}
    (st : Arm64StepState) (remOps : List Op)
    (hRel : relocSiteAt atom.relocs off = some r)
    (hPrev : ∀ pw, prevW? = some pw → 4 ≤ off ∧ pw = word32OfBytesLE atom.bytes (off - 4))
    (hw0 : w0 = word32OfBytesLE atom.bytes off)
    (hw1 : w1 = word32OfBytesLE atom.bytes (off + 4)) :
    checkArm64AtomAdrpGotRem atom cc hints off r prevW? w0 w1 st remOps =
      checkArm64AtomAdrpGot atom cc hints off st remOps := by
  unfold checkArm64AtomAdrpGotRem checkArm64AtomAdrpGot
  rw [hRel, isStandaloneRelocOffsetRem_eq atom off r hRel hPrev hw0 hw1, hw0]
  dsimp only
  have hCond :
      ((r.kind == .adrGotPage) &&
        ((word32OfBytesLE atom.bytes off &&& 0x9f000000#32) == 0x90000000#32) &&
        isStandaloneRelocOffset atom off) =
      ((r.kind == .adrGotPage) &&
        isStandaloneRelocOffset atom off &&
        ((word32OfBytesLE atom.bytes off &&& 0x9f000000#32) == 0x90000000#32)) := by
    simp [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
  cases hG : hints.gotRefs with
  | nil =>
      dsimp only
      split
      · split <;> simp
      · rfl
  | cons g gs =>
      split
      · rw [hCond]
        split <;> rfl
      · rename_i hne
        split
        · split
          · exfalso; exact hne _ _ _ _ rfl rfl
          · rfl
        · rfl

theorem checkArm64AtomGotLdrRem_eq (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r : RelocSite)
    {prevW? : Option (BitVec 32)} {w0 w1 : BitVec 32}
    (st : Arm64StepState) (remOps : List Op)
    (hRel : relocSiteAt atom.relocs off = some r)
    (hPrev : ∀ pw, prevW? = some pw → 4 ≤ off ∧ pw = word32OfBytesLE atom.bytes (off - 4))
    (hw0 : w0 = word32OfBytesLE atom.bytes off)
    (hw1 : w1 = word32OfBytesLE atom.bytes (off + 4)) :
    checkArm64AtomGotLdrRem atom cc hints off r prevW? w0 w1 st remOps =
      checkArm64AtomGotLdr atom cc hints off st remOps := by
  unfold checkArm64AtomGotLdrRem checkArm64AtomGotLdr
  rw [hRel, isStandaloneRelocOffsetRem_eq atom off r hRel hPrev hw0 hw1, hw0]
  dsimp only
  have hCond :
      ((r.kind == .ld64GotLo12Nc) &&
        ((word32OfBytesLE atom.bytes off &&& 0xffc00000#32) == 0xf9400000#32) &&
        isStandaloneRelocOffset atom off) =
      ((r.kind == .ld64GotLo12Nc) &&
        isStandaloneRelocOffset atom off &&
        ((word32OfBytesLE atom.bytes off &&& 0xffc00000#32) == 0xf9400000#32)) := by
    simp [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
  cases hG : hints.gotRefs with
  | nil =>
      dsimp only
      split
      · cases arm64GprLoc? _ <;> cases arm64GprLoc? _ <;> try rfl
        dsimp only
        cases arm64Lookup st.locMap _ <;> try rfl
        dsimp only
        cases matchGotLdrOps? remOps with
        | none => rfl
        | some _ => dsimp only; split <;> simp
      · rfl
  | cons g gs =>
      cases hM : matchGotLdrOps? remOps with
      | some _ =>
          dsimp only
          rw [hCond]
      | none =>
          dsimp only
          split
          · cases arm64GprLoc? _ <;> cases arm64GprLoc? _ <;> try rfl
            dsimp only
            cases arm64Lookup st.locMap _ <;> rfl
          · rfl

theorem checkArm64AtomAdrpAddRem_eq (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r1 : RelocSite)
    {remBytes : List (BitVec 8)} {w0 w1 : BitVec 32} (st : Arm64StepState) (op : Op)
    (hRem : remBytes = atom.bytes.drop off)
    (hw0 : w0 = word32OfBytesLE atom.bytes off)
    (hw1 : w1 = word32OfBytesLE atom.bytes (off + 4)) :
    checkArm64AtomAdrpAddRem atom cc hints off r1 remBytes w0 w1 st op =
      checkArm64AtomAdrpAdd atom cc hints off r1 st op := by
  unfold checkArm64AtomAdrpAddRem checkArm64AtomAdrpAdd
  rw [hasAtLeastBytes_drop (by omega) hRem, hw0, hw1]
  have hCond : (decide (off % 4 = 0) && decide (off + 8 ≤ atom.bytes.length)) =
      decide (off % 4 = 0 ∧ off + 8 ≤ atom.bytes.length) := by
    by_cases h1 : off % 4 = 0 <;> by_cases h2 : off + 8 ≤ atom.bytes.length <;> simp [h1, h2]
  rw [hCond]

theorem checkArm64AtomGotPairRem_eq (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) {w0 w1 : BitVec 32}
    (st : Arm64StepState) (remOps : List Op)
    (hw0 : w0 = word32OfBytesLE atom.bytes off)
    (hw1 : w1 = word32OfBytesLE atom.bytes (off + 4)) :
    checkArm64AtomGotPairRem atom cc hints off w0 w1 st remOps =
      checkArm64AtomGotPair atom cc hints off st remOps := by
  unfold checkArm64AtomGotPairRem checkArm64AtomGotPair
  rw [relaxableGotPairWords_eq atom off hw0 hw1]

end -- public section

private theorem checkArm64AtomCall26D64Rem_eq (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (off : Nat) (r : RelocSite) {w0 : BitVec 32}
    (st : Arm64StepState) (op : Op)
    (hRel : relocSiteAt atom.relocs off = some r)
    (hw0 : w0 = word32OfBytesLE atom.bytes off) :
    checkArm64AtomCall26D64Rem ccTable cc hints off r w0 st op =
      checkArm64AtomCall26D64 atom ccTable cc hints off st op := by
  unfold checkArm64AtomCall26D64Rem checkArm64AtomCall26D64
  cases op <;> try rfl
  dsimp only
  rw [hRel, hw0]

public section

theorem checkArm64AtomCall26OpsRem_eq (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (off : Nat) (r : RelocSite) {w0 : BitVec 32}
    (st : Arm64StepState) (remOps : List Op)
    (hRel : relocSiteAt atom.relocs off = some r)
    (hw0 : w0 = word32OfBytesLE atom.bytes off) :
    checkArm64AtomCall26OpsRem ccTable cc hints off r w0 st remOps =
      checkArm64AtomCall26Ops atom ccTable cc hints off st remOps := by
  unfold checkArm64AtomCall26OpsRem checkArm64AtomCall26Ops
  cases remOps with
  | nil => rfl
  | cons op rest =>
      cases op <;> try rfl
      dsimp only
      rw [checkArm64AtomCall26D64Rem_eq atom ccTable cc hints off r st _ hRel hw0]
      cases checkArm64AtomCall26D64 atom ccTable cc hints off st _ with
      | none => rfl
      | some stMid =>
          dsimp only
          rw [hRel]

end -- public section

private theorem checkArm64AtomTailJump26AllocRem_eq (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc) (hints : Arm64AtomHints)
    (initFreeSlots : List Int) (off : Nat) (r : RelocSite) {w0 : BitVec 32}
    (st : Arm64StepState) (freeSlots : List Int) (remOps : List Op) (term : Term)
    (hw0 : w0 = word32OfBytesLE atom.bytes off) :
    checkArm64AtomTailJump26AllocRem ccTable cc hints initFreeSlots off r w0 st freeSlots remOps term =
      checkArm64AtomTailJump26Alloc atom ccTable cc hints initFreeSlots off r st freeSlots remOps term := by
  unfold checkArm64AtomTailJump26AllocRem checkArm64AtomTailJump26Alloc
  rw [hw0]

public section

theorem checkArm64AtomTailJump26Rem_eq (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc) (hints : Arm64AtomHints)
    (initFreeSlots : List Int) (off : Nat) (r : RelocSite) {w0 : BitVec 32}
    (st : Arm64StepState) (freeSlots : List Int) (remOps : List Op) (term : Term)
    (hw0 : w0 = word32OfBytesLE atom.bytes off) :
    checkArm64AtomTailJump26Rem ccTable cc hints initFreeSlots off r w0 st freeSlots remOps term =
      checkArm64AtomTailJump26 atom ccTable cc hints initFreeSlots off r st freeSlots remOps term := by
  unfold checkArm64AtomTailJump26Rem checkArm64AtomTailJump26
  rw [checkArm64AtomTailJump26AllocRem_eq atom ccTable cc hints initFreeSlots off r st freeSlots remOps term hw0, hw0]

theorem checkArm64AtomJumpTableRem_eq (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr)
    (off : Nat) {remBytes : List (BitVec 8)} {w0 w1 : BitVec 32}
    (st : Arm64StepState) (term : Term)
    (hRem : remBytes = atom.bytes.drop off)
    (hw0 : w0 = word32OfBytesLE atom.bytes off)
    (hw1 : w1 = word32OfBytesLE atom.bytes (off + 4)) :
    checkArm64AtomJumpTableRem atom cc hints mcfg0
      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
      off remBytes w0 w1 st term =
    checkArm64AtomJumpTable atom cc hints mcfg0 off st term := by
  unfold checkArm64AtomJumpTableRem checkArm64AtomJumpTable
  have hDrop8 : remBytes.drop 8 = atom.bytes.drop (off + 8) := by
    rw [hRem, List.drop_drop, Nat.add_comm]
  have hDrop12 : (remBytes.drop 8).drop 4 = atom.bytes.drop (off + 12) := by
    rw [hDrop8, List.drop_drop]
  have hDrop16 : ((remBytes.drop 8).drop 4).drop 4 = atom.bytes.drop (off + 16) := by
    rw [hDrop12, List.drop_drop]
  have hDrop20 : (((remBytes.drop 8).drop 4).drop 4).drop 4 = atom.bytes.drop (off + 20) := by
    rw [hDrop16, List.drop_drop]
  have hCond : (decide (off % 4 = 0) && decide (off + 24 ≤ atom.bytes.length)) =
      decide (off % 4 = 0 ∧ off + 24 ≤ atom.bytes.length) := by
    by_cases h1 : off % 4 = 0 <;> by_cases h2 : off + 24 ≤ atom.bytes.length <;> simp [h1, h2]
  dsimp only
  rw [relaxableAdrpAddWords_eq atom off hw0 hw1,
      hasAtLeastBytes_drop (by omega) hRem, hCond,
      word32OfRem_eq hDrop8, word32OfRem_eq hDrop12,
      word32OfRem_eq hDrop16, word32OfRem_eq hDrop20]


end -- public section

end ProofLib.Arm64.V4
