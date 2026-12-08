/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.RflKernel
import GeneratedLean.CliAtoms

/-!
# SPQR State Encoding Sub-Atom `CodeAtomLoaded` Windows (`Cli.SpqrSendStateEncodeSubAtom`)

Extracts pre-verified contiguous `CodeAtom` windows (`0x1004..0x1388`, `0x1388..0x18bc`,
`0x19c4..0x1a3c`, `0x1e6c..0x2434`, `0x2434..0x283c`, `0x283c..0x2df4`) from `spqrSendCoinsAtom`
(`13,748` B) so `sym_steps` and `sym_call` across state encoding run in `O(window)` rather than
`O(spqrSendCoinsAtom.bytes.length)` per instruction in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom

open scoped LibsignalBinary.Proofs.Common.RflKernel

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Entails Reaches AbiSpec AbiCallOk codeAt
  pers_dup sepConj_elim_left sepConj_elim_right sepConj_mono_left
  sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (
  AtomId TargetRef RelocSite CodeAtom LinkPlacement CodeAtomLoaded
  codeAt_subslice codeAtomRealizesSlice codeAtomRealizesWords
  relocSiteAt relaxableAdrpAddAt relaxableGotPairAt relaxableTlsIePairAt singleRelocRealizesWord
)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  dropPbChainAtom dropSliceChainEpochAtom dropStatesAtom encLenChainAtom
  encLenChainEpochAtom encLenChunkedCt1SampledAtom encLenChunkedHeaderSentAtom encLenCt1SentAtom
  encLenCt1SentEkReceivedAtom encLenCt2SentAtom encLenEkSentAtom encLenEkSentCt1ReceivedAtom
  encLenHeaderReceivedAtom encLenHeaderSentAtom encLenKeysUnsampledAtom encLenNoHeaderReceivedAtom
  encLenPolyDecoderAtom encLenPolyEncoderAtom encLenV1StateAtom msgEncAuthenticatorAtom
  msgEncChainParamsAtom msgEncCt1SentAtom msgEncEkSentCt1ReceivedAtom msgEncEpochDirectionAtom
  msgEncPolyDecoderAtom msgEncPolyEncoderAtom ratchetDoReserveAtom ratchetEncodeVarintAtom
  spqrSendCoinsAtom spqrSendCoinsJtAtom
)

/-! ## 1. Shifted `LinkPlacement`, Generic `carveSubAtom`, & Computable Sub-Atom Checker -/

/-- Carve a contiguous sub-atom `[startOff, startOff + len)` directly from `parent` without
copying hex byte or relocation literals. -/
@[expose] def carveSubAtom (parent : CodeAtom) (unit : String) (startOff len : Nat) : CodeAtom where
  id := { unit, idx := startOff }
  align := 4
  bytes := (parent.bytes.drop startOff).take len
  relocs := parent.relocs.filterMap fun r =>
    if startOff ≤ r.offset && r.offset < startOff + len then
      some { r with offset := r.offset - startOff }
    else none

@[expose] def shiftAtomAddr (pl : LinkPlacement) (parentId subId : AtomId) (startOff : Nat)
    (id : AtomId) : BitVec 64 :=
  if id == subId then pl.atomAddr parentId + BitVec.ofNat 64 startOff else pl.atomAddr id
@[expose] def shiftVeneerAt (pl : LinkPlacement) (parentId subId : AtomId) (startOff : Nat)
    (id : AtomId) (off : Nat) : Option (BitVec 64) :=
  if id == subId then pl.veneerAt parentId (startOff + off) else pl.veneerAt id off
@[expose] def shiftAtomPl (pl : LinkPlacement) (parentId subId : AtomId) (startOff : Nat) :
    LinkPlacement :=
  { pl with
    atomAddr := shiftAtomAddr pl parentId subId startOff
    veneerAt := shiftVeneerAt pl parentId subId startOff }
theorem shiftAtomPl_atomAddr_self (pl : LinkPlacement) (parentId subId : AtomId) (startOff : Nat) :
    (shiftAtomPl pl parentId subId startOff).atomAddr subId =
      pl.atomAddr parentId + BitVec.ofNat 64 startOff := by
  simp [shiftAtomPl, shiftAtomAddr]
theorem shiftAtomPl_atomAddr_ne (pl : LinkPlacement) (parentId subId id : AtomId)
    (startOff : Nat) (hne : id ≠ subId := by decide) :
    (shiftAtomPl pl parentId subId startOff).atomAddr id = pl.atomAddr id := by
  simp [shiftAtomPl, shiftAtomAddr, hne]
theorem shiftAtomPl_symAddr_apply (pl : LinkPlacement) (parentId subId : AtomId)
    (startOff : Nat) (sym : String) :
    (shiftAtomPl pl parentId subId startOff).symAddr sym = pl.symAddr sym := rfl
@[simp] theorem shiftAtomPl_symAddr (pl : LinkPlacement) (parentId subId : AtomId)
    (startOff : Nat) :
    (shiftAtomPl pl parentId subId startOff).symAddr = pl.symAddr := rfl
@[simp] theorem shiftAtomPl_veneerAt_self (pl : LinkPlacement) (parentId subId : AtomId)
    (startOff off : Nat) :
    (shiftAtomPl pl parentId subId startOff).veneerAt subId off =
      pl.veneerAt parentId (startOff + off) := by
  simp [shiftAtomPl, shiftVeneerAt]
theorem shiftAtomPl_no_veneers {pl : LinkPlacement} {parentId subId : AtomId} {startOff : Nat}
    (h : ∀ id off, pl.veneerAt id off = none) :
    ∀ id off, (shiftAtomPl pl parentId subId startOff).veneerAt id off = none := by
  intro id off; dsimp [shiftAtomPl, shiftVeneerAt]; split <;> exact h _ _
@[expose] def targetNotId (subId : AtomId) : TargetRef → Bool
  | .atom id _ => id != subId
  | .sym _ _ => true
@[expose] def shiftRelocOpt (startOff : Nat) : Option RelocSite → Option RelocSite
  | none => none
  | some r => some { r with offset := r.offset - startOff }
private theorem shiftAtomPl_targetBase {pl : LinkPlacement} {parentId subId : AtomId}
    {startOff : Nat} {t : TargetRef} (h : targetNotId subId t = true) :
    (shiftAtomPl pl parentId subId startOff).targetBase t = pl.targetBase t := by
  cases t with
  | sym _ _ => rfl
  | atom id secOff =>
    simp only [targetNotId, bne_iff_ne, ne_eq] at h
    simp [LinkPlacement.targetBase, shiftAtomPl, shiftAtomAddr, h]
private theorem shiftAtomPl_resolveTarget {pl : LinkPlacement} {parentId subId : AtomId}
    {startOff : Nat} {t : TargetRef} (addend : Int) (h : targetNotId subId t = true) :
    (shiftAtomPl pl parentId subId startOff).resolveTarget t addend =
      pl.resolveTarget t addend := by
  unfold LinkPlacement.resolveTarget
  rw [shiftAtomPl_targetBase h]
private theorem singleRelocRealizesWord_shift {atom subAtom : CodeAtom} {pl : LinkPlacement}
    {startOff subOff : Nat} {w0 wElf : BitVec 32} {r : RelocSite}
    (ht : targetNotId subAtom.id r.target = true) :
    singleRelocRealizesWord subAtom.id (shiftAtomPl pl atom.id subAtom.id startOff)
      ((pl.atomAddr atom.id + BitVec.ofNat 64 startOff) + BitVec.ofNat 64 subOff)
      subOff w0 wElf { r with offset := r.offset - startOff } =
    singleRelocRealizesWord atom.id pl
      (pl.atomAddr atom.id + BitVec.ofNat 64 (startOff + subOff))
      (startOff + subOff) w0 wElf r := by
  have hpc : (pl.atomAddr atom.id + BitVec.ofNat 64 startOff) + BitVec.ofNat 64 subOff =
      pl.atomAddr atom.id + BitVec.ofNat 64 (startOff + subOff) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have huw : (shiftAtomPl pl atom.id subAtom.id startOff).isUndefWeakTarget r.target =
      pl.isUndefWeakTarget r.target := by cases r.target <;> rfl
  unfold singleRelocRealizesWord
  simp only [shiftAtomPl_resolveTarget r.addend ht, hpc, huw, shiftAtomPl_veneerAt_self]
  rfl
@[expose] def subAtomWindowWordsOk (atom subAtom : CodeAtom) (startOff : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | 1, subOff =>
    let pOff := startOff + subOff
    (relaxableAdrpAddAt atom pOff).isNone &&
    (relaxableGotPairAt atom pOff).isNone &&
    (relaxableTlsIePairAt atom pOff).isNone &&
    relocSiteAt subAtom.relocs subOff == shiftRelocOpt startOff (relocSiteAt atom.relocs pOff) &&
    (match relocSiteAt atom.relocs pOff with
     | none => true
     | some r => targetNotId subAtom.id r.target)
  | k' + 2, subOff =>
    let pOff := startOff + subOff
    match relaxableAdrpAddAt subAtom subOff, relaxableAdrpAddAt atom pOff with
    | some (rdS, rS), some (rdP, rP) =>
      rdS == rdP && rS == { rP with offset := rP.offset - startOff } &&
      targetNotId subAtom.id rP.target &&
      subAtomWindowWordsOk atom subAtom startOff k' (subOff + 8)
    | none, none =>
      match relaxableGotPairAt subAtom subOff, relaxableGotPairAt atom pOff with
      | some (rdS, rS), some (rdP, rP) =>
        rdS == rdP && rS == { rP with offset := rP.offset - startOff } &&
        targetNotId subAtom.id rP.target &&
        subAtomWindowWordsOk atom subAtom startOff k' (subOff + 8)
      | none, none =>
        match relaxableTlsIePairAt subAtom subOff, relaxableTlsIePairAt atom pOff with
        | some (rdS, rS), some (rdP, rP) =>
          rdS == rdP && rS == { rP with offset := rP.offset - startOff } &&
          targetNotId subAtom.id rP.target &&
          subAtomWindowWordsOk atom subAtom startOff k' (subOff + 8)
        | none, none =>
          relocSiteAt subAtom.relocs subOff == shiftRelocOpt startOff (relocSiteAt atom.relocs pOff) &&
          (match relocSiteAt atom.relocs pOff with
           | none => true
           | some r => targetNotId subAtom.id r.target) &&
          subAtomWindowWordsOk atom subAtom startOff (k' + 1) (subOff + 4)
        | _, _ => false
      | _, _ => false
    | _, _ => false
termination_by structural m => m
@[expose] def checkSubCodeAtom (atom subAtom : CodeAtom) (startOff : Nat) : Bool :=
  let len := subAtom.bytes.length
  Nat.max atom.align 4 % 4 == 0 &&
  subAtom.align == 4 &&
  startOff % 4 == 0 &&
  len % 4 == 0 &&
  decide (startOff + len ≤ atom.bytes.length) &&
  subAtom.bytes == (atom.bytes.drop startOff).take len &&
  subAtom.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ len)) &&
  (!decide (4 ≤ startOff) ||
    ((relaxableAdrpAddAt atom (startOff - 4)).isNone &&
     (relaxableGotPairAt atom (startOff - 4)).isNone &&
     (relaxableTlsIePairAt atom (startOff - 4)).isNone)) &&
  subAtomWindowWordsOk atom subAtom startOff (len / 4) 0
private theorem getD_take {α : Type} {xs : List α} {n i : Nat} (d : α) (hi : i < n) :
    (xs.take n).getD i d = xs.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
private theorem word32OfBytesLE_take (bs : List (BitVec 8)) {n off : Nat} (h : off + 4 ≤ n) :
    Arm64.word32OfBytesLE (bs.take n) off = Arm64.word32OfBytesLE bs off := by
  unfold Arm64.word32OfBytesLE
  rw [getD_take 0#8 (by omega), getD_take 0#8 (by omega),
      getD_take 0#8 (by omega), getD_take 0#8 (by omega)]
private theorem drop_words_prefix {atom : CodeAtom} {pl : LinkPlacement} {base : BitVec 64}
    {slice : List (BitVec 8)} {startOff : Nat}
    (hno_straddle : (!decide (4 ≤ startOff) ||
      ((relaxableAdrpAddAt atom (startOff - 4)).isNone &&
       (relaxableGotPairAt atom (startOff - 4)).isNone &&
       (relaxableTlsIePairAt atom (startOff - 4)).isNone)) = true) :
    ∀ (n cur : Nat),
      cur % 4 = 0 → startOff % 4 = 0 → cur ≤ startOff → startOff ≤ cur + 4 * n →
      codeAtomRealizesWords atom pl base n cur (atom.bytes.drop cur) (slice.drop cur) = true →
      codeAtomRealizesWords atom pl base (n - (startOff - cur) / 4) startOff
        (atom.bytes.drop startOff) (slice.drop startOff) = true
  | n, cur, _, _, hle, _, hwords => by
    by_cases heq : cur = startOff
    · subst heq; simpa using hwords
    · have hlt : cur + 4 ≤ startOff := by omega
      match n with
      | 0 => omega
      | 1 =>
        have hzero : 1 - (startOff - cur) / 4 = 0 := by omega
        rw [hzero]; rfl
      | k' + 2 =>
        unfold codeAtomRealizesWords at hwords; dsimp only at hwords
        cases ha : relaxableAdrpAddAt atom cur with
        | some p =>
          rw [ha] at hwords; dsimp only at hwords
          rw [Bool.and_eq_true, List.drop_drop, List.drop_drop] at hwords
          have hne4 : startOff ≠ cur + 4 := by
            intro he4; have h4 : 4 ≤ startOff := by omega
            have hsub : startOff - 4 = cur := by omega
            simp [h4, hsub, ha] at hno_straddle
          have hrec := drop_words_prefix hno_straddle k' (cur + 8)
            (by omega) (by assumption) (by omega) (by omega) hwords.2
          have hidx : k' + 2 - (startOff - cur) / 4 = k' - (startOff - (cur + 8)) / 4 := by omega
          rwa [hidx]
        | none =>
          rw [ha] at hwords; dsimp only at hwords
          cases hg : relaxableGotPairAt atom cur with
          | some p =>
            rw [hg] at hwords; dsimp only at hwords
            rw [Bool.and_eq_true, List.drop_drop, List.drop_drop] at hwords
            have hne4 : startOff ≠ cur + 4 := by
              intro he4; have h4 : 4 ≤ startOff := by omega
              have hsub : startOff - 4 = cur := by omega
              simp [h4, hsub, hg] at hno_straddle
            have hrec := drop_words_prefix hno_straddle k' (cur + 8)
              (by omega) (by assumption) (by omega) (by omega) hwords.2
            have hidx : k' + 2 - (startOff - cur) / 4 = k' - (startOff - (cur + 8)) / 4 := by omega
            rwa [hidx]
          | none =>
            rw [hg] at hwords; dsimp only at hwords
            cases ht : relaxableTlsIePairAt atom cur with
            | some p =>
              rw [ht] at hwords; dsimp only at hwords
              rw [Bool.and_eq_true, List.drop_drop, List.drop_drop] at hwords
              have hne4 : startOff ≠ cur + 4 := by
                intro he4; have h4 : 4 ≤ startOff := by omega
                have hsub : startOff - 4 = cur := by omega
                simp [h4, hsub, ht] at hno_straddle
              have hrec := drop_words_prefix hno_straddle k' (cur + 8)
                (by omega) (by assumption) (by omega) (by omega) hwords.2
              have hidx : k' + 2 - (startOff - cur) / 4 = k' - (startOff - (cur + 8)) / 4 := by omega
              rwa [hidx]
            | none =>
              rw [ht] at hwords; dsimp only at hwords
              rw [Bool.and_eq_true, List.drop_drop, List.drop_drop] at hwords
              have hrec := drop_words_prefix hno_straddle (k' + 1) (cur + 4)
                (by omega) (by assumption) hlt (by omega) hwords.2
              have hidx : k' + 2 - (startOff - cur) / 4 = k' + 1 - (startOff - (cur + 4)) / 4 := by omega
              rwa [hidx]
termination_by n _ => n
private theorem window_word_ok {atom subAtom : CodeAtom} {pl : LinkPlacement}
    {startOff subOff : Nat} {w0 wElf : BitVec 32}
    (hrel : (relocSiteAt subAtom.relocs subOff ==
      shiftRelocOpt startOff (relocSiteAt atom.relocs (startOff + subOff))) = true)
    (htgt : (match relocSiteAt atom.relocs (startOff + subOff) with
      | none => true | some r => targetNotId subAtom.id r.target) = true)
    (hp : (match relocSiteAt atom.relocs (startOff + subOff) with
      | none => wElf == w0
      | some r => singleRelocRealizesWord atom.id pl
          (pl.atomAddr atom.id + BitVec.ofNat 64 (startOff + subOff))
          (startOff + subOff) w0 wElf r) = true) :
    (match relocSiteAt subAtom.relocs subOff with
      | none => wElf == w0
      | some r => singleRelocRealizesWord subAtom.id (shiftAtomPl pl atom.id subAtom.id startOff)
          ((pl.atomAddr atom.id + BitVec.ofNat 64 startOff) + BitVec.ofNat 64 subOff)
          subOff w0 wElf r) = true := by
  rw [beq_iff_eq] at hrel; rw [hrel]
  cases hr : relocSiteAt atom.relocs (startOff + subOff) with
  | none => rw [hr] at hp; simpa [shiftRelocOpt] using hp
  | some r =>
    rw [hr] at hp htgt; dsimp only [shiftRelocOpt]
    rwa [singleRelocRealizesWord_shift htgt]
private theorem take_words_window {atom subAtom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {startOff : Nat} :
    ∀ (m rem subOff : Nat),
      m ≤ rem →
      subAtomWindowWordsOk atom subAtom startOff m subOff = true →
      codeAtomRealizesWords atom pl (pl.atomAddr atom.id) rem (startOff + subOff)
        (atom.bytes.drop (startOff + subOff)) (slice.drop (startOff + subOff)) = true →
      codeAtomRealizesWords subAtom (shiftAtomPl pl atom.id subAtom.id startOff)
        (pl.atomAddr atom.id + BitVec.ofNat 64 startOff) m subOff
        ((atom.bytes.drop (startOff + subOff)).take (4 * m))
        ((slice.drop (startOff + subOff)).take (4 * m)) = true
  | 0, _, _, _, _, _ => rfl
  | 1, rem, subOff, hle, hwin, hp => by
    unfold subAtomWindowWordsOk at hwin
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hwin
    rcases hwin with ⟨⟨⟨⟨ha_none, hg_none⟩, ht_none⟩, hrel⟩, htgt⟩
    unfold codeAtomRealizesWords; dsimp only
    rw [word32OfBytesLE_take _ (by omega), word32OfBytesLE_take _ (by omega)]
    match rem with
    | 0 => omega
    | 1 => unfold codeAtomRealizesWords at hp; dsimp only at hp; exact window_word_ok hrel htgt hp
    | r' + 2 =>
      unfold codeAtomRealizesWords at hp; dsimp only at hp
      rw [ha_none, hg_none, ht_none] at hp; dsimp only at hp; rw [Bool.and_eq_true] at hp
      exact window_word_ok hrel htgt hp.1
  | k' + 2, rem, subOff, hle, hwin, hp => by
    match rem with
    | 0 => omega
    | 1 => omega
    | r' + 2 =>
      unfold subAtomWindowWordsOk at hwin; unfold codeAtomRealizesWords at hp ⊢
      dsimp only at hwin hp ⊢
      rw [word32OfBytesLE_take _ (by omega), word32OfBytesLE_take _ (by omega)]
      have hpc : (pl.atomAddr atom.id + BitVec.ofNat 64 startOff) + BitVec.ofNat 64 subOff =
          pl.atomAddr atom.id + BitVec.ofNat 64 (startOff + subOff) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      cases haS : relaxableAdrpAddAt subAtom subOff <;>
        cases haP : relaxableAdrpAddAt atom (startOff + subOff) <;>
        simp only [haS, haP] at hwin hp ⊢
      · cases hgS : relaxableGotPairAt subAtom subOff <;>
          cases hgP : relaxableGotPairAt atom (startOff + subOff) <;>
          simp only [hgS, hgP] at hwin hp ⊢
        · cases htS : relaxableTlsIePairAt subAtom subOff <;>
            cases htP : relaxableTlsIePairAt atom (startOff + subOff) <;>
            simp only [htS, htP] at hwin hp ⊢
          · simp only [Bool.and_eq_true] at hwin hp ⊢
            rcases hwin with ⟨⟨hrel, htgt⟩, hwin_next⟩
            refine ⟨window_word_ok hrel htgt hp.1, ?_⟩
            rw [List.drop_take, List.drop_take, List.drop_drop, List.drop_drop]
            rw [List.drop_drop, List.drop_drop] at hp
            have hm4 : 4 * (k' + 2) - 4 = 4 * (k' + 1) := by omega
            have hoff4 : startOff + subOff + 4 = startOff + (subOff + 4) := by omega
            rw [hm4, hoff4]; rw [hoff4] at hp
            exact take_words_window (k' + 1) (r' + 1) (subOff + 4) (by omega) hwin_next hp.2
          · contradiction
          · contradiction
          · rename_i pS pP; rcases pS with ⟨rdS, rS⟩; rcases pP with ⟨rdP, rP⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hwin hp ⊢
            rcases hwin with ⟨⟨⟨hrd, hrS⟩, htgt⟩, hwin_next⟩; subst hrd; subst hrS
            rw [word32OfBytesLE_take _ (by omega), word32OfBytesLE_take _ (by omega),
                shiftAtomPl_targetBase htgt, hpc]
            refine ⟨hp.1, ?_⟩
            rw [List.drop_take, List.drop_take, List.drop_drop, List.drop_drop]
            rw [List.drop_drop, List.drop_drop] at hp
            have hm8 : 4 * (k' + 2) - 8 = 4 * k' := by omega
            have hoff8 : startOff + subOff + 8 = startOff + (subOff + 8) := by omega
            rw [hm8, hoff8]; rw [hoff8] at hp
            exact take_words_window k' r' (subOff + 8) (by omega) hwin_next hp.2
        · contradiction
        · contradiction
        · rename_i pS pP; rcases pS with ⟨rdS, rS⟩; rcases pP with ⟨rdP, rP⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hwin hp ⊢
          rcases hwin with ⟨⟨⟨hrd, hrS⟩, htgt⟩, hwin_next⟩; subst hrd; subst hrS
          rw [word32OfBytesLE_take _ (by omega), word32OfBytesLE_take _ (by omega),
              shiftAtomPl_targetBase htgt, hpc]
          refine ⟨hp.1, ?_⟩
          rw [List.drop_take, List.drop_take, List.drop_drop, List.drop_drop]
          rw [List.drop_drop, List.drop_drop] at hp
          have hm8 : 4 * (k' + 2) - 8 = 4 * k' := by omega
          have hoff8 : startOff + subOff + 8 = startOff + (subOff + 8) := by omega
          rw [hm8, hoff8]; rw [hoff8] at hp
          exact take_words_window k' r' (subOff + 8) (by omega) hwin_next hp.2
      · contradiction
      · contradiction
      · rename_i pS pP; rcases pS with ⟨rdS, rS⟩; rcases pP with ⟨rdP, rP⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hwin hp ⊢
        rcases hwin with ⟨⟨⟨hrd, hrS⟩, htgt⟩, hwin_next⟩; subst hrd; subst hrS
        rw [word32OfBytesLE_take _ (by omega), word32OfBytesLE_take _ (by omega),
            shiftAtomPl_resolveTarget rP.addend htgt, hpc]
        refine ⟨hp.1, ?_⟩
        rw [List.drop_take, List.drop_take, List.drop_drop, List.drop_drop]
        rw [List.drop_drop, List.drop_drop] at hp
        have hm8 : 4 * (k' + 2) - 8 = 4 * k' := by omega
        have hoff8 : startOff + subOff + 8 = startOff + (subOff + 8) := by omega
        rw [hm8, hoff8]; rw [hoff8] at hp
        exact take_words_window k' r' (subOff + 8) (by omega) hwin_next hp.2
/-! ## 2. `CodeAtomLoaded` & `Reaches` Enter/Exit Combinators -/
theorem codeAtomLoaded_subAtom {atom subAtom : CodeAtom} {pl : LinkPlacement} {startOff : Nat}
    (hok : checkSubCodeAtom atom subAtom startOff = true) :
    CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded subAtom (shiftAtomPl pl atom.id subAtom.id startOff) := by
  have hno_strad : (!decide (4 ≤ startOff) ||
      ((relaxableAdrpAddAt atom (startOff - 4)).isNone &&
       (relaxableGotPairAt atom (startOff - 4)).isNone &&
       (relaxableTlsIePairAt atom (startOff - 4)).isNone)) = true := by
    unfold checkSubCodeAtom at hok; simp only [Bool.and_eq_true] at hok; exact hok.1.2
  unfold checkSubCodeAtom at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨hal_par, hal_sub⟩, hst4⟩, hlen4⟩, hsub_bnd_b⟩, hbytes_eq⟩, hrel_all⟩, _⟩, hwin⟩
  have hsub_bnd : startOff + subAtom.bytes.length ≤ atom.bytes.length := of_decide_eq_true hsub_bnd_b
  unfold CodeAtomLoaded; apply sepExists_elim; intro slice
  apply pure_sepConj_elim_left; intro hreal
  have hreal' := hreal; unfold codeAtomRealizesSlice at hreal'
  simp only [Bool.and_eq_true, beq_iff_eq] at hreal'
  rcases hreal' with ⟨⟨⟨⟨⟨hatom4, hsl_len⟩, hbase_al⟩, hbase_48_b⟩, _⟩, hwords⟩
  have hbase_48 : (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 48 :=
    of_decide_eq_true hbase_48_b
  let len := subAtom.bytes.length
  let subSlice := (slice.drop startOff).take len
  let plSub := shiftAtomPl pl atom.id subAtom.id startOff
  have hsub_len : subSlice.length = len := by
    dsimp only [subSlice, len]; rw [List.length_take, List.length_drop, hsl_len]; omega
  have hst_toNat : (BitVec.ofNat 64 startOff).toNat = startOff := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hadd_toNat : (pl.atomAddr atom.id + BitVec.ofNat 64 startOff).toNat =
      (pl.atomAddr atom.id).toNat + startOff := by
    rw [BitVec.toNat_add, hst_toNat, Nat.mod_eq_of_lt (by omega)]
  have hbase4 : (pl.atomAddr atom.id).toNat % 4 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hal_par)
      (Nat.dvd_of_mod_eq_zero hbase_al))
  have hsub_real : codeAtomRealizesSlice subAtom plSub subSlice = true := by
    unfold codeAtomRealizesSlice; dsimp only [plSub]
    rw [shiftAtomPl_atomAddr_self, hal_sub]
    have hmax4 : Nat.max 4 4 = 4 := rfl; rw [hmax4]
    have hmod4 : ((pl.atomAddr atom.id).toNat + startOff) % 4 = 0 := by omega
    have hb48 : (pl.atomAddr atom.id).toNat + startOff + len ≤ 2 ^ 48 := by omega
    have hdrop := drop_words_prefix (slice := slice) hno_strad
      (atom.bytes.length / 4) 0 (by decide) hst4 (by omega) (by omega)
      (by simpa using hwords)
    have h4len : 4 * (len / 4) = len := by omega
    have hwin' := take_words_window (subAtom := subAtom) (slice := slice) (startOff := startOff)
      (len / 4) (atom.bytes.length / 4 - startOff / 4) 0 (by omega) hwin
      (by simpa using hdrop)
    simp only [Nat.add_zero, h4len] at hwin'
    rw [← hbytes_eq] at hwin'
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨hlen4, hsub_len⟩, by rw [hadd_toNat]; exact hmod4⟩,
      by rw [hadd_toNat]; exact hb48⟩, hrel_all⟩, hwin'⟩
  have hcode_sub : codeAt (pl.atomAddr atom.id) slice ⊢
      codeAt (plSub.atomAddr subAtom.id) subSlice := by
    dsimp only [plSub, subSlice]; rw [shiftAtomPl_atomAddr_self]
    exact codeAt_subslice (by omega) (by omega)
  exact Entails.trans hcode_sub
    (Entails.trans (pure_sepConj_intro_left hsub_real Entails.rfl)
      (sepExists_intro
        (fun sl => ⌜codeAtomRealizesSlice subAtom plSub sl = true⌝ ∗
          codeAt (plSub.atomAddr subAtom.id) sl)
        subSlice))
/-- Lift a symbol `AbiCallOk` contract into a shifted `subAtom` context. -/
theorem liftSymOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (subAtom : CodeAtom) (startOff : Nat)
    {sym : String} {spec : AbiSpec}
    (h : AbiCallOk onExit (pl.symAddr sym) ctx spec) :
    AbiCallOk onExit
      ((shiftAtomPl pl spqrSendCoinsAtom.id subAtom.id startOff).symAddr sym)
      (CodeAtomLoaded subAtom (shiftAtomPl pl spqrSendCoinsAtom.id subAtom.id startOff) ∗ ctx)
      spec := by
  rw [shiftAtomPl_symAddr_apply]
  exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) h
/-- Lift an atom `AbiCallOk` contract into a shifted `subAtom` context (`hne` discharges `by decide`). -/
theorem liftAtomOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (subAtom : CodeAtom) (startOff : Nat)
    {calleeId : AtomId} {spec : AbiSpec}
    (h : AbiCallOk onExit (pl.atomAddr calleeId) ctx spec)
    (hne : calleeId ≠ subAtom.id := by decide) :
    AbiCallOk onExit
      ((shiftAtomPl pl spqrSendCoinsAtom.id subAtom.id startOff).atomAddr calleeId)
      (CodeAtomLoaded subAtom (shiftAtomPl pl spqrSendCoinsAtom.id subAtom.id startOff) ∗ ctx)
      spec := by
  rw [shiftAtomPl_atomAddr_ne pl spqrSendCoinsAtom.id subAtom.id calleeId startOff hne]
  exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) h
/-- Enter a pre-verified `subAtom` window of `spqrSendCoinsAtom` starting at `startOff` at local
offset `localOff`. -/
theorem reaches_with_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff localOff : Nat) {offBv : BitVec 64}
    (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
    (hok : checkSubCodeAtom spqrSendCoinsAtom subAtom startOff = true)
    (hoff : offBv = BitVec.ofNat 64 (startOff + localOff) := by decide)
    (hk :
      let plSub := shiftAtomPl pl spqrSendCoinsAtom.id subAtom.id startOff
      let ctxSub := CodeAtomLoaded subAtom plSub ∗ ctx
      (ctxSub ⊢ CodeAtomLoaded subAtom plSub) →
      Reaches onExit (plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff)
        (ctxSub ∗ rest) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + offBv) (ctx ∗ rest) post := by
  subst hoff
  let plSub := shiftAtomPl pl spqrSendCoinsAtom.id subAtom.id startOff
  have hsub : ctx ⊢ CodeAtomLoaded subAtom plSub :=
    Entails.trans hcode (codeAtomLoaded_subAtom hok)
  have hdup : ctx ⊢ (CodeAtomLoaded subAtom plSub ∗ ctx) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_left ctx hsub)
  have hpc : pl.atomAddr spqrSendCoinsAtom.id + BitVec.ofNat 64 (startOff + localOff) =
      plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff := by
    dsimp only [plSub]
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hpc]
  exact Reaches.mono_pre (sepConj_mono_left rest hdup) (hk (sepConj_elim_left _ _))
/-- Exit a `subAtom` window back to `pl.atomAddr spqrSendCoinsAtom.id + targetOff`. -/
theorem exit_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx rest : SepProp} {post : BitVec 64 → SepProp}
    {subAtom : CodeAtom} {startOff : Nat} {pcSub : BitVec 64} (targetOff : BitVec 64)
    (hpc : pcSub = pl.atomAddr spqrSendCoinsAtom.id + targetOff := by
      try dsimp only []
      rw [shiftAtomPl_atomAddr_self]
      try simp only [BitVec.add_assoc]
      rfl)
    (hk : Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + targetOff) (ctx ∗ rest) post) :
    Reaches onExit pcSub
      ((CodeAtomLoaded subAtom (shiftAtomPl pl spqrSendCoinsAtom.id subAtom.id startOff) ∗ ctx) ∗
        rest) post := by
  rw [hpc]
  exact Reaches.mono_pre (sepConj_mono_left rest (sepConj_elim_right _ _)) hk
/-! ## 3. Pre-Verified `spqrSendCoinsAtom` Encoding Windows (`0x1004..0x2df4`) -/
@[expose] def encSub1004Atom : CodeAtom := carveSubAtom spqrSendCoinsAtom "__spqr_send_enc_sub" 0x1004 0x384
theorem encSub1004Atom_ok : checkSubCodeAtom spqrSendCoinsAtom encSub1004Atom 0x1004 = true := by rfl_kernel

@[expose] def encSub1388Atom : CodeAtom := carveSubAtom spqrSendCoinsAtom "__spqr_send_enc_sub" 0x1388 0x534
theorem encSub1388Atom_ok : checkSubCodeAtom spqrSendCoinsAtom encSub1388Atom 0x1388 = true := by rfl_kernel

@[expose] def encSub19c4Atom : CodeAtom := carveSubAtom spqrSendCoinsAtom "__spqr_send_enc_sub" 0x19c4 0x78
theorem encSub19c4Atom_ok : checkSubCodeAtom spqrSendCoinsAtom encSub19c4Atom 0x19c4 = true := by rfl_kernel

@[expose] def encSub1e6cAtom : CodeAtom := carveSubAtom spqrSendCoinsAtom "__spqr_send_enc_sub" 0x1e6c 0x5c8
theorem encSub1e6cAtom_ok : checkSubCodeAtom spqrSendCoinsAtom encSub1e6cAtom 0x1e6c = true := by rfl_kernel

@[expose] def encSub2434Atom : CodeAtom := carveSubAtom spqrSendCoinsAtom "__spqr_send_enc_sub" 0x2434 0x408
theorem encSub2434Atom_ok : checkSubCodeAtom spqrSendCoinsAtom encSub2434Atom 0x2434 = true := by rfl_kernel

@[expose] def encSub283cAtom : CodeAtom := carveSubAtom spqrSendCoinsAtom "__spqr_send_enc_sub" 0x283c 0x5b8
theorem encSub283cAtom_ok : checkSubCodeAtom spqrSendCoinsAtom encSub283cAtom 0x283c = true := by rfl_kernel

end LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
