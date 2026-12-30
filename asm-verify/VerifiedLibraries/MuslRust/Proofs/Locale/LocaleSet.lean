/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Strings.StrBasic
public import VerifiedLibraries.MuslRust.Proofs.Locale.LocaleC
public import VerifiedLibraries.MuslRust.Proofs.Locale.LocaleGetPure
public import VerifiedLibraries.MuslRust.Proofs.Locale.LocaleGet
public import VerifiedLibraries.MuslRust.Proofs.Locale.LocaleSetPure
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

import ProofLib.Core.Pure.Bytes
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Generated.SetlocaleDecomp

/-!
# Musl `setlocale` (`LocaleSet`)

ProofLib V5 (`MidProg`) machine-code correctness proof for musl 1.2.5's `setlocale(cat, name)`
(`setlocaleAtom`, 147 instructions, `0xb0` stack frame) under single-threaded
`__libc.need_locks == 0`, `__locale_lock == 0`, and unset `MUSL_LOCPATH`:
- `cat > 6`: returns `NULL` immediately;
- `cat < 6`, `name = NULL`: queries `__libc.global_locale.cat[cat]`;
- `cat < 6`, `name ≠ NULL`: calls `__get_locale(cat, name)`, updates category `cat`;
- `cat = 6` (`LC_ALL`), `name = NULL`: formats all 6 categories into static `buf`;
- `cat = 6` (`LC_ALL`), `name ≠ NULL`: splits `name` on `';'`, calls `__get_locale` for
  categories `0..5`, commits all 6 into `__libc.global_locale`, and formats into `buf`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust.Generated.SetlocaleDecomp

/-! ## 1. Public Context, Specification, & Interface -/

public section

/-- Address of `setlocale`'s static `"C\0"` string literal. -/
@[expose] def setlocaleCStrAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr setlocale_str1_8AtomId

/-- Address of `setlocale`'s static 144-byte formatting buffer `buf`. -/
@[expose] def setlocaleBufAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr setlocale_bufAtomId

/-- Persistent rodata context for `setlocale`: padded `"C"` literal and `"C.UTF-8"` name inside
    `__c_dot_utf8 + 16`. -/
@[expose] def localeSetRodataCtx (pl : LinkPlacement) : SepProp :=
  (sepExists fun padC : List (BitVec 8) =>
    cstrPaddedPtsTo (setlocaleCStrAddr pl) .discarded strBytesC padC) ∗
  (sepExists fun padU : List (BitVec 8) =>
    cstrPaddedPtsTo (pl.symAddr "__c_dot_utf8" + 16#64) .discarded strBytesCDotUtf8 padU)

instance instSepPersistentLocaleSetRodataCtx (pl : LinkPlacement) :
    SepPersistent (localeSetRodataCtx pl) := by
  unfold localeSetRodataCtx; infer_instance

/-- Persistent code + rodata context for `setlocale`. -/
@[expose] def localeSetCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded setlocaleAtom pl ∗ localeSetRodataCtx pl

instance instSepPersistentLocaleSetCodeCtx (pl : LinkPlacement) :
    SepPersistent (localeSetCodeCtx pl) := by
  unfold localeSetCodeCtx; infer_instance

/-- Outcome predicate for `setlocale(cat, name)` linking initial/final locale categories,
    cache nodes, and return pointer `ret`. -/
@[expose] def SetlocaleOutcome (pl : LinkPlacement) (cat : BitVec 32) (namePtr : BitVec 64)
    (name : List (BitVec 8)) (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (nodes newNodes : List (BitVec 64 × List (BitVec 8)))
    (cats newCats : Fin 6 → BitVec 64) (ret : BitVec 64) : Prop :=
  if hGt : 6 < cat.toNat then
    newNodes = nodes ∧ newCats = cats ∧ ret = 0#64
  else if hEq : cat.toNat = 6 then
    if namePtr = 0#64 then
      newNodes = nodes ∧ newCats = cats ∧
      ret = setlocaleAllRetPtr (setlocaleCStrAddr pl) (setlocaleBufAddr pl) cats
    else
      SetlocaleAllOutcome pl name envp entries nodes newNodes newCats ∧
      ret = setlocaleAllRetPtr (setlocaleCStrAddr pl) (setlocaleBufAddr pl) newCats
  else
    let idx : Fin 6 := ⟨cat.toNat, by omega⟩
    if namePtr = 0#64 then
      newNodes = nodes ∧ newCats = cats ∧
      ret = localeCatNamePtr (setlocaleCStrAddr pl) (cats idx)
    else
      ∃ lm : BitVec 64,
        GetLocaleOutcome pl cat (localeNormalizeName (localeSelectRaw cat.toNat name envp entries))
          nodes newNodes lm ∧
        newCats = updateCat cats idx lm ∧
        ret = localeCatNamePtr (setlocaleCStrAddr pl) lm

/-- Unified `AbiSpec` for `setlocale(cat, name)` when `need_locks == 0`, `__locale_lock == 0`,
    and `MUSL_LOCPATH` is unset. -/
@[expose] def setlocaleSpec (pl : LinkPlacement)
    (cat : BitVec 32) (namePtr : BitVec 64)
    (dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (name namePad : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (secByte : BitVec 8) (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (cats : Fin 6 → BitVec 64) (bufBs : List (BitVec 8))
    (malStk : Nat) (Pmal : List (BitVec 64 × List (BitVec 8)) → SepProp) : AbiSpec where
  stackNeed := 0xb0 + (0x170 + max 80 malStk)
  pre rb :=
    ⌜rb.x0.truncate 32 = cat ∧ rb.x1 = namePtr ∧
      (namePtr ≠ 0#64 → envLookup strBytesMuslLocpath entries = 0#64) ∧
      pl.symAddr "__c_dot_utf8" ≠ 0#64 ∧ pl.symAddr "__c_dot_utf8" ≠ 0xffffffffffffffff#64 ∧
      LocaleCatsValid pl nodes cats ∧ bufBs.length = 144 ∧
      (setlocaleBufAddr pl).toNat + 144 ≤ 2 ^ 64⌝ ∗
    (if namePtr = 0#64 then emp else cstrPaddedPtsTo namePtr dqName name namePad) ∗
    ptsTo (pl.symAddr "__libc" + 3#64) dqLibc3 [0#8] ∗
    ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32 ∗
    ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
    (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
    ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
    ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗
    localeCachePtsTo head nodes ∗
    muslLocaleStructPtsTo (pl.symAddr "__libc" + 0x38#64) .full
      (cats 0) (cats 1) (cats 2) (cats 3) (cats 4) (cats 5) ∗
    ptsTo (setlocaleBufAddr pl) .full bufBs ∗
    Pmal nodes
  post _ rb' :=
    sepExists fun newHead : BitVec 64 =>
    sepExists fun newNodes : List (BitVec 64 × List (BitVec 8)) =>
    sepExists fun newCats : Fin 6 → BitVec 64 =>
    sepExists fun newBufBs : List (BitVec 8) =>
      ⌜SetlocaleOutcome pl cat namePtr name envp entries nodes newNodes cats newCats rb'.x0 ∧
        LocaleCatsValid pl newNodes newCats ∧ newBufBs.length = 144⌝ ∗
      (if namePtr = 0#64 then emp else cstrPaddedPtsTo namePtr dqName name namePad) ∗
      ptsTo (pl.symAddr "__libc" + 3#64) dqLibc3 [0#8] ∗
      ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32 ∗
      ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
      (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
      ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
      ptsTo (localeCacheHeadAddr pl) .full (leBytes64 newHead) ∗
      localeCachePtsTo newHead newNodes ∗
      muslLocaleStructPtsTo (pl.symAddr "__libc" + 0x38#64) .full
        (newCats 0) (newCats 1) (newCats 2) (newCats 3) (newCats 4) (newCats 5) ∗
      ptsTo (setlocaleBufAddr pl) .full newBufBs ∗
      Pmal newNodes

/-- Placement conditions for `setlocale`. -/
@[expose] def LocaleSetPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "setlocale" = pl.atomAddr setlocaleAtom.id ∧
  pl.veneerAt setlocaleAtom.id 0x30 = none ∧
  pl.veneerAt setlocaleAtom.id 0x48 = none ∧
  pl.veneerAt setlocaleAtom.id 0x7c = none ∧
  pl.veneerAt setlocaleAtom.id 0xe4 = none ∧
  pl.veneerAt setlocaleAtom.id 0x104 = none ∧
  pl.veneerAt setlocaleAtom.id 0x124 = none ∧
  pl.veneerAt setlocaleAtom.id 0x144 = none ∧
  pl.veneerAt setlocaleAtom.id 0x1c8 = none ∧
  pl.veneerAt setlocaleAtom.id 0x1dc = none ∧
  pl.veneerAt setlocaleAtom.id 0x1fc = none ∧
  pl.veneerAt setlocaleAtom.id 0x22c = none

/-- Compositional interface for `setlocale`. -/
structure LocaleSetIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  ctx : SepProp
  [ctx_persistent : SepPersistent ctx]
  setlocale :
    ∀ (cat : BitVec 32) (namePtr : BitVec 64)
      (dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec : Dfrac)
      (name namePad : List (BitVec 8))
      (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
      (secByte : BitVec 8) (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
      (cats : Fin 6 → BitVec 64) (bufBs : List (BitVec 8))
      (malStk : Nat) (Pmal : List (BitVec 64 × List (BitVec 8)) → SepProp),
      (∀ (curNodes : List (BitVec 64 × List (BitVec 8))) (norm : List (BitVec 8)),
        namePtr ≠ 0#64 ∧
        ((cat.toNat = 6 ∧ ∃ k : Nat, k < 6 ∧
            norm = localeNormalizeName (localeSelectRaw k (setlocaleAllPart name k).2 envp entries)) ∨
         (cat.toNat < 6 ∧
            norm = localeNormalizeName (localeSelectRaw cat.toNat name envp entries))) ∧
        norm ≠ strBytesC ∧ norm ≠ strBytesPosix ∧ norm ≠ strBytesCDotUtf8 ∧
        localeCacheFind norm curNodes = none →
        AbiCallOk onExit (pl.symAddr "__libc_malloc") ctx
          (localeMalloc48Spec malStk (Pmal curNodes)
            (fun mRes => Pmal (if mRes = 0#64 then curNodes else (mRes, norm) :: curNodes)))) →
      AbiCallOk onExit (pl.symAddr "setlocale") ctx
        (setlocaleSpec pl cat namePtr dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec
          name namePad envp entries secByte head nodes cats bufBs malStk Pmal)

abbrev LocaleSetGetLocaleHyp (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctxDeps : SepProp) : Prop :=
  ∀ (cat : BitVec 32) (valPtr : BitVec 64)
    (dqVal dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (val valTail : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (secByte : BitVec 8) (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (malStk : Nat) (Pmal : SepProp) (Qmal : BitVec 64 → SepProp),
    (let norm := localeNormalizeName (localeSelectRaw cat.toNat val envp entries)
     norm ≠ strBytesC ∧ norm ≠ strBytesPosix ∧ norm ≠ strBytesCDotUtf8 ∧
       localeCacheFind norm nodes = none →
     AbiCallOk onExit (pl.symAddr "__libc_malloc") (localeSetCodeCtx pl ∗ ctxDeps)
       (localeMalloc48Spec malStk Pmal Qmal)) →
    AbiCallOk onExit (pl.symAddr "__get_locale") (localeSetCodeCtx pl ∗ ctxDeps)
      (getLocaleSpec pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail
        envp entries secByte head nodes malStk Pmal Qmal)

end

/-! ## 2. Local Spatial Bundles & Pure/Spatial Helpers -/

/-- Shared environment, cache, and allocator ownership passed into `__get_locale`. -/
private abbrev localeEnvState (pl : LinkPlacement)
    (dqEnvPtr dqArr dqStr dqSec : Dfrac) (envp : BitVec 64)
    (entries : List (BitVec 64 × List (BitVec 8))) (secByte : BitVec 8)
    (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (Pmal : List (BitVec 64 × List (BitVec 8)) → SepProp) : SepProp :=
  ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
  (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
  ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
  ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗
  localeCachePtsTo head nodes ∗ Pmal nodes

/-- Shared spatial state for the `LC_ALL` formatting loop (Blocks 16–19). -/
private abbrev fmtBaseState (pl : LinkPlacement) (dqLock : Dfrac)
    (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (cats : Fin 6 → BitVec 64) : SepProp :=
  localeSetRodataCtx pl ∗
  ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32 ∗
  localeCachePtsTo head nodes ∗
  ptsTo (pl.symAddr "__libc" + 0x38#64) .full (localeCatsBytes cats)

/-- Spatial state of Block 18/19 with the 144-byte formatting buffer split into `written`/`remBuf`. -/
private abbrev fmtState (pl : LinkPlacement) (dqLock : Dfrac)
    (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (cats : Fin 6 → BitVec 64) (written remBuf : List (BitVec 8)) (F : SepProp) : SepProp :=
  fmtBaseState pl dqLock head nodes cats ∗
  ptsTo (setlocaleBufAddr pl) .full written ∗
  ptsTo (setlocaleBufAddr pl + BitVec.ofNat 64 written.length) .full remBuf ∗ F

/-- Spatial state of the 6-category parsing/update loop (Blocks 10–14). -/
private abbrev allLoopState (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (dqName dqEnvPtr dqArr dqStr dqSec : Dfrac) (envp : BitVec 64)
    (entries : List (BitVec 64 × List (BitVec 8))) (secByte : BitVec 8)
    (Pmal : List (BitVec 64 × List (BitVec 8)) → SepProp)
    (curPtr : BitVec 64) (curS namePad : List (BitVec 8)) (Rname : SepProp)
    (part partTail : List (BitVec 8)) (curHead : BitVec 64)
    (curNodes : List (BitVec 64 × List (BitVec 8))) (accCats : Fin 6 → BitVec 64)
    (k : Nat) (F : SepProp) : SepProp :=
  ptsTo (ab 0 + 8#64) .full (part ++ [0#8] ++ partTail) ∗
  ptsTo (ab 0 + 32#64) .full ((localeCatsBytes accCats).take (8 * k)) ∗
  ptsToUninit (ab 0 + 32#64 + BitVec.ofNat 64 (8 * k)) (48 - 8 * k) ∗
  cstrPaddedPtsTo curPtr dqName curS namePad ∗ Rname ∗
  localeEnvState pl dqEnvPtr dqArr dqStr dqSec envp entries secByte curHead curNodes Pmal ∗ F

/-- Shared body state of `setlocale` (with `__libc + 0x38` in flat `localeCatsBytes` form). -/
private abbrev setlocaleBody (pl : LinkPlacement) (namePtr : BitVec 64)
    (dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (name namePad : List (BitVec 8)) (envp : BitVec 64)
    (entries : List (BitVec 64 × List (BitVec 8))) (secByte : BitVec 8)
    (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (cats : Fin 6 → BitVec 64) (bufBs : List (BitVec 8))
    (Pmal : List (BitVec 64 × List (BitVec 8)) → SepProp) : SepProp :=
  (if namePtr = 0#64 then emp else cstrPaddedPtsTo namePtr dqName name namePad) ∗
  ptsTo (pl.symAddr "__libc" + 3#64) dqLibc3 [0#8] ∗
  ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32 ∗
  localeEnvState pl dqEnvPtr dqArr dqStr dqSec envp entries secByte head nodes Pmal ∗
  ptsTo (pl.symAddr "__libc" + 0x38#64) .full (localeCatsBytes cats) ∗
  ptsTo (setlocaleBufAddr pl) .full bufBs

/-- Allocator hypothesis for `setlocale` (identical shape to `LocaleSetIface.setlocale`). -/
private abbrev SetlocaleMalloc48Hyp (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctxDeps : SepProp) (cat : BitVec 32) (namePtr : BitVec 64) (name : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (malStk : Nat) (Pmal : List (BitVec 64 × List (BitVec 8)) → SepProp) : Prop :=
  ∀ (curNodes : List (BitVec 64 × List (BitVec 8))) (norm : List (BitVec 8)),
    namePtr ≠ 0#64 ∧
    ((cat.toNat = 6 ∧ ∃ k : Nat, k < 6 ∧
        norm = localeNormalizeName (localeSelectRaw k (setlocaleAllPart name k).2 envp entries)) ∨
     (cat.toNat < 6 ∧
        norm = localeNormalizeName (localeSelectRaw cat.toNat name envp entries))) ∧
    norm ≠ strBytesC ∧ norm ≠ strBytesPosix ∧ norm ≠ strBytesCDotUtf8 ∧
    localeCacheFind norm curNodes = none →
    AbiCallOk onExit (pl.symAddr "__libc_malloc") (localeSetCodeCtx pl ∗ ctxDeps)
      (localeMalloc48Spec malStk (Pmal curNodes)
        (fun mRes => Pmal (if mRes = 0#64 then curNodes else (mRes, norm) :: curNodes)))

private theorem bv64_page_add_lo12 (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0x0000000000000fff#64) = a :=
  Pure.pageOf_add_lo12Of a

private theorem sxtw_lsl3_eq (cat : BitVec 32) (hcat : cat.toNat < 6) :
    BitVec.signExtend 64 cat <<< 3 = BitVec.ofNat 64 (8 * cat.toNat) := by
  have h1 : BitVec.signExtend 64 cat = BitVec.ofNat 64 cat.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_signExtend, BitVec.toNat_ofNat]
    have hmsb : cat.msb = false := by rw [BitVec.msb_eq_decide]; simp; omega
    simp [hmsb]
  rw [h1]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

private theorem part_init_bytes :
    leBytes64 0x00382d4654552e43#64 ++ Arm64.leBytes128 0#128 =
    strBytesCDotUtf8 ++ [0#8] ++ List.replicate 16 0#8 := by decide

private theorem cstrPadded_props_extract (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) :
    cstrPaddedPtsTo ptr dq s pad ⊢
      ⌜ptr ≠ 0#64 ∧ 0#8 ∉ s ∧ 7 ≤ pad.length ∧
        ptr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64 ∧ s.length < 2 ^ 63⌝ ∗
      cstrPaddedPtsTo ptr dq s pad := by
  unfold cstrPaddedPtsTo
  refine pure_sepConj_elim_left fun ⟨hp0, h0, hpad, hbd⟩ => ?_
  have hva : ptsTo ptr dq (s ++ [0#8] ++ pad) ⊢
      ⌜ptr.toNat + (s ++ [0#8] ++ pad).length ≤ USER_VA_LIMIT⌝ ∗
      ptsTo ptr dq (s ++ [0#8] ++ pad) := by
    rw [← pers_and_eq_sepConj]; exact sepAnd_intro (ptsTo_va_bound (by simp)) (Entails.refl _)
  refine Entails.trans hva (pure_sepConj_elim_left fun hv => ?_)
  have hlt : USER_VA_LIMIT < 2 ^ 63 := by decide
  have hslt : s.length < 2 ^ 63 := by simp at hv; omega
  exact pure_sepConj_intro_left ⟨hp0, h0, hpad, hbd, hslt⟩
    (pure_sepConj_intro_left ⟨hp0, h0, hpad, hbd⟩ (Entails.refl _))

private theorem cstrPadded_split_prefix (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8))
    (len : Nat) (hle : len ≤ s.length) :
    cstrPaddedPtsTo ptr dq s pad ⊢
      sepExists fun R : SepProp =>
        ⌜(ptsTo ptr dq (s.take len) ∗ R) ⊢ cstrPaddedPtsTo ptr dq s pad⌝ ∗
        ptsTo ptr dq (s.take len) ∗ R := by
  unfold cstrPaddedPtsTo
  refine pure_sepConj_elim_left fun ⟨hp0, h0, hpad, hbd⟩ => ?_
  have hsplit : s ++ [0#8] ++ pad = s.take len ++ (s.drop len ++ [0#8] ++ pad) := by
    rw [← List.append_assoc, ← List.append_assoc, List.take_append_drop]
  have hApp := ptsTo_append (addr := ptr) (dq := dq) (bs1 := s.take len)
    (bs2 := s.drop len ++ [0#8] ++ pad) (by simp; omega)
  rw [← hsplit] at hApp
  let R := ptsTo (ptr + BitVec.ofNat 64 (s.take len).length) dq (s.drop len ++ [0#8] ++ pad)
  refine Entails.trans (Entails.of_eq hApp) (Entails.trans ?_ (sepExists_intro _ R))
  exact pure_sepConj_intro_left
    (Entails.trans (Entails.of_eq hApp.symm) (pure_sepConj_intro_left ⟨hp0, h0, hpad, hbd⟩ (Entails.refl _)))
    (Entails.refl _)

private theorem cstrPadded_read_byte_at (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8))
    (off : Nat) (hoff : off ≤ s.length) :
    cstrPaddedPtsTo ptr dq s pad ⊢
      sepExists fun R : SepProp =>
        ⌜(ptsTo (ptr + BitVec.ofNat 64 off) dq [(s ++ [0#8] ++ pad).getD off 0#8] ∗ R) ⊢
          cstrPaddedPtsTo ptr dq s pad⌝ ∗
        ptsTo (ptr + BitVec.ofNat 64 off) dq [(s ++ [0#8] ++ pad).getD off 0#8] ∗ R := by
  unfold cstrPaddedPtsTo
  refine pure_sepConj_elim_left fun ⟨hp0, h0, hpad, hbd⟩ => ?_
  let bs := s ++ [0#8] ++ pad
  have hlen : off < bs.length := by simp [bs]; omega
  have hpre : (bs.take off).length = off := by simp [bs]; omega
  have hsplit : bs = bs.take off ++ ([bs.getD off 0#8] ++ bs.drop (off + 1)) := by
    have hget : bs[off]'hlen = bs.getD off 0#8 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]; rfl
    calc bs = bs.take off ++ bs.drop off := (List.take_append_drop off bs).symm
      _ = bs.take off ++ (bs[off]'hlen :: bs.drop (off + 1)) := by rw [List.drop_eq_getElem_cons hlen]
      _ = bs.take off ++ ([bs.getD off 0#8] ++ bs.drop (off + 1)) := by rw [hget]; rfl
  have hApp1 := ptsTo_append (addr := ptr) (dq := dq) (bs1 := bs.take off)
    (bs2 := [bs.getD off 0#8] ++ bs.drop (off + 1)) (by simp [bs]; omega)
  rw [← hsplit, hpre] at hApp1
  have hApp2 := ptsTo_append (addr := ptr + BitVec.ofNat 64 off) (dq := dq)
    (bs1 := [bs.getD off 0#8]) (bs2 := bs.drop (off + 1)) (by simp [bs]; omega)
  let R := ptsTo ptr dq (bs.take off) ∗
    ptsTo (ptr + BitVec.ofNat 64 off + BitVec.ofNat 64 1) dq (bs.drop (off + 1))
  have hBack : (ptsTo (ptr + BitVec.ofNat 64 off) dq [bs.getD off 0#8] ∗ R) ⊢
      ⌜ptr ≠ 0#64 ∧ 0#8 ∉ s ∧ 7 ≤ pad.length ∧ ptr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗
      ptsTo ptr dq bs := by
    dsimp only [R]
    sep_apply (Entails.of_eq hApp2.symm)
    sep_apply (Entails.of_eq hApp1.symm)
    exact pure_sepConj_intro_left ⟨hp0, h0, hpad, hbd⟩ (Entails.refl _)
  sep_apply (Entails.of_eq hApp1)
  sep_apply (Entails.of_eq hApp2)
  refine Entails.trans ?_ (sepExists_intro _ R)
  exact pure_sepConj_intro_left hBack (by dsimp only [R]; sep_perm)

private theorem ptsTo_split_at' (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (n : Nat) (hn : n ≤ bs.length) (hbd : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs ⊢
      ptsTo base dq (bs.take n) ∗ ptsTo (base + BitVec.ofNat 64 n) dq (bs.drop n) := by
  have hApp := ptsTo_append (addr := base) (dq := dq) (bs1 := bs.take n) (bs2 := bs.drop n)
    (by simp; omega)
  have ht : (bs.take n).length = n := by simp; omega
  rw [List.take_append_drop, ht] at hApp; exact Entails.of_eq hApp

private theorem ptsTo_merge_at' (base : BitVec 64) (dq : Dfrac) (bs1 bs2 : List (BitVec 8))
    (hbd : bs1.length + bs2.length ≤ 2 ^ 64) :
    (ptsTo base dq bs1 ∗ ptsTo (base + BitVec.ofNat 64 bs1.length) dq bs2) ⊢
      ptsTo base dq (bs1 ++ bs2) :=
  Entails.of_eq (ptsTo_append hbd).symm

private theorem ptsTo_split_head (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hPos : 1 ≤ bs.length) (hbd : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs ⊢
      sepExists fun b : BitVec 8 => ptsTo base dq [b] ∗ ptsTo (base + 1#64) dq (bs.drop 1) := by
  cases bs with
  | nil => simp at hPos
  | cons x tl =>
    refine Entails.trans (ptsTo_split_at' base dq (x :: tl) 1 (by omega) hbd) ?_
    exact sepExists_intro (fun b => ptsTo base dq [b] ∗ ptsTo (base + 1#64) dq ((x :: tl).drop 1)) x

private theorem ptsTo_split_last (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hPos : 1 ≤ bs.length) (hbd : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs ⊢
      sepExists fun b : BitVec 8 =>
        ptsTo base dq (bs.take (bs.length - 1)) ∗
        ptsTo (base + BitVec.ofNat 64 (bs.length - 1)) dq [b] := by
  have hLen : (bs.drop (bs.length - 1)).length = 1 := by simp; omega
  obtain ⟨b, hb⟩ : ∃ b, bs.drop (bs.length - 1) = [b] := by
    cases h : bs.drop (bs.length - 1) with
    | nil => simp [h] at hLen
    | cons x tl => cases tl with | nil => exact ⟨x, rfl⟩ | cons _ _ => simp [h] at hLen
  have hSp := ptsTo_split_at' base dq bs (bs.length - 1) (by omega) hbd
  rw [hb] at hSp
  exact Entails.trans hSp
    (sepExists_intro (fun b' => ptsTo base dq (bs.take (bs.length - 1)) ∗
      ptsTo (base + BitVec.ofNat 64 (bs.length - 1)) dq [b']) b)

private theorem ptsTo_merge_3 (base : BitVec 64) (dq : Dfrac)
    (bs1 : List (BitVec 8)) (b : BitVec 8) (bs2 : List (BitVec 8)) {n1 n2 : Nat}
    (hn1 : bs1.length = n1) (hn2 : n1 + 1 = n2) (hbd : bs1.length + 1 + bs2.length ≤ 2 ^ 64) :
    (ptsTo base dq bs1 ∗
      ptsTo (base + BitVec.ofNat 64 n1) dq [b] ∗
      ptsTo (base + BitVec.ofNat 64 n2) dq bs2) ⊢
      ptsTo base dq ((bs1 ++ [b]) ++ bs2) := by
  have h1 := ptsTo_merge_at' base dq bs1 [b] (by simp; omega)
  have h2 := ptsTo_merge_at' base dq (bs1 ++ [b]) bs2 (by simp; omega)
  have hl2 : (bs1 ++ [b]).length = n2 := by simp; omega
  rw [hn1] at h1; rw [hl2] at h2
  sep_apply h1; exact Entails.trans (by sep_perm) h2

private theorem ptsTo_merge_byte_mid (base : BitVec 64) (dq : Dfrac)
    (bs1 : List (BitVec 8)) (b : BitVec 8) (bs2 : List (BitVec 8)) {n : Nat}
    (hn : bs1.length = n) (hbd : bs1.length + 1 + bs2.length ≤ 2 ^ 64) :
    (ptsTo base dq bs1 ∗
      ptsTo (base + BitVec.ofNat 64 n) dq [b] ∗
      ptsTo (base + BitVec.ofNat 64 n + 1#64) dq bs2) ⊢
      ptsTo base dq (bs1 ++ [b] ++ bs2) := by
  have ha : base + BitVec.ofNat 64 n + 1#64 = base + BitVec.ofNat 64 (n + 1) := by bv_omega
  rw [ha]; exact ptsTo_merge_3 base dq bs1 b bs2 hn rfl hbd

private theorem ptsTo_merge_append_byte (base : BitVec 64) (dq : Dfrac)
    (bs1 bs2 : List (BitVec 8)) (b : BitVec 8) (hbd : bs1.length + bs2.length + 1 ≤ 2 ^ 64) :
    (ptsTo base dq bs1 ∗
      ptsTo (base + BitVec.ofNat 64 bs1.length) dq bs2 ∗
      ptsTo (base + BitVec.ofNat 64 bs1.length + BitVec.ofNat 64 bs2.length) dq [b]) ⊢
      ptsTo base dq (bs1 ++ bs2 ++ [b]) := by
  have h1 := ptsTo_merge_at' base dq bs1 bs2 (by omega)
  have h2 := ptsTo_merge_at' base dq (bs1 ++ bs2) [b] (by simp; omega)
  have ha : base + BitVec.ofNat 64 (bs1 ++ bs2).length =
      base + BitVec.ofNat 64 bs1.length + BitVec.ofNat 64 bs2.length := by
    simp only [List.length_append]; bv_omega
  rw [ha] at h2; sep_apply h1; exact Entails.trans (by sep_perm) h2

private theorem merge_mal_post_nodes (Pmal : List (BitVec 64 × List (BitVec 8)) → SepProp)
    (pl : LinkPlacement) (cat : BitVec 32) (norm : List (BitVec 8))
    (nodes newNodes : List (BitVec 64 × List (BitVec 8))) (res : BitVec 64)
    (hOut : GetLocaleOutcome pl cat norm nodes newNodes res) :
    (if norm = strBytesC ∨ norm = strBytesPosix ∨ norm = strBytesCDotUtf8 ∨
        (localeCacheFind norm nodes).isSome
      then Pmal nodes
      else sepExists fun mRes : BitVec 64 =>
        ⌜(mRes = 0#64 → newNodes = nodes) ∧ (mRes ≠ 0#64 → newNodes = (mRes, norm) :: nodes)⌝ ∗
        Pmal (if mRes = 0#64 then nodes else (mRes, norm) :: nodes)) ⊢ Pmal newNodes := by
  by_cases hc : norm = strBytesC ∨ norm = strBytesPosix ∨ norm = strBytesCDotUtf8 ∨
      (localeCacheFind norm nodes).isSome
  · simp only [hc, ↓reduceIte]
    have hEq : newNodes = nodes := by
      unfold GetLocaleOutcome at hOut
      by_cases hCP : norm = strBytesC ∨ norm = strBytesPosix
      · simp [hCP] at hOut; exact hOut.2.2
      · by_cases hU : norm = strBytesCDotUtf8
        · simp [hU] at hOut; exact hOut.2.2
        · simp [hCP, hU] at hOut
          rcases hc with h | h | h | hF
          · exact absurd (Or.inl h) hCP
          · exact absurd (Or.inr h) hCP
          · exact absurd h hU
          · cases hf : localeCacheFind norm nodes with
            | none => simp [hf] at hF
            | some p => simp [hf] at hOut; exact hOut.2.2
    rw [hEq]; exact Entails.refl _
  · simp only [hc, ↓reduceIte]
    refine sepExists_elim fun mRes => pure_sepConj_elim_left fun ⟨h0, hne⟩ => ?_
    by_cases hm : mRes = 0#64
    · simp only [hm, ↓reduceIte, h0 hm]; exact Entails.refl _
    · simp only [hm, ↓reduceIte, hne hm]; exact Entails.refl _

private theorem localeCats_split_6 (base off : BitVec 64) (dq : Dfrac) (cats : Fin 6 → BitVec 64) :
    ptsTo (base + off) dq (localeCatsBytes cats) =
      (ptsTo (base + off) dq (leBytes64 (cats 0)) ∗
       ptsTo (base + (off + 8#64)) dq (leBytes64 (cats 1)) ∗
       ptsTo (base + (off + 16#64)) dq (leBytes64 (cats 2)) ∗
       ptsTo (base + (off + 24#64)) dq (leBytes64 (cats 3)) ∗
       ptsTo (base + (off + 32#64)) dq (leBytes64 (cats 4)) ∗
       ptsTo (base + (off + 40#64)) dq (leBytes64 (cats 5))) := by
  have hl : ∀ x : BitVec 64, (leBytes64 x).length = 8 := AtomSep.Pure.leBytes64_length
  have hStep : ∀ (a : BitVec 64) (x : BitVec 64) (tl : List (BitVec 8)),
      tl.length ≤ 40 → ptsTo a dq (leBytes64 x ++ tl) =
        (ptsTo a dq (leBytes64 x) ∗ ptsTo (a + 8#64) dq tl) := fun a x tl htl => by
    have h := ptsTo_append (addr := a) (dq := dq) (bs1 := leBytes64 x) (bs2 := tl) (by rw [hl]; omega)
    simpa [hl] using h
  have h1 : localeCatsBytes cats =
      leBytes64 (cats 0) ++ (leBytes64 (cats 1) ++ (leBytes64 (cats 2) ++
      (leBytes64 (cats 3) ++ (leBytes64 (cats 4) ++ leBytes64 (cats 5))))) := by
    unfold localeCatsBytes; simp [List.append_assoc]
  rw [h1, hStep _ _ _ (by simp [hl]), hStep _ _ _ (by simp [hl]),
      hStep _ _ _ (by simp [hl]), hStep _ _ _ (by simp [hl]), hStep _ _ _ (by simp [hl])]
  have hAssoc : ∀ (x y : BitVec 64), base + x + y = base + (x + y) := BitVec.add_assoc base
  rw [hAssoc, hAssoc, hAssoc, hAssoc, hAssoc]
  have h2 : off + 8#64 + 8#64 = off + 16#64 := by bv_omega
  have h3 : off + 16#64 + 8#64 = off + 24#64 := by bv_omega
  have h4 : off + 24#64 + 8#64 = off + 32#64 := by bv_omega
  have h5 : off + 32#64 + 8#64 = off + 40#64 := by bv_omega
  rw [h2, h3, h4, h5]

private theorem cstrPadded_to_cstr (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) :
    cstrPaddedPtsTo ptr dq s pad ⊢ cstrPtsTo ptr dq s pad := by
  unfold cstrPaddedPtsTo cstrPtsTo
  exact pure_sepConj_elim_left fun ⟨_, h0, _, hbd⟩ => pure_sepConj_intro_left ⟨h0, hbd⟩ (Entails.refl _)

private theorem cstr_to_cstrPadded (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8))
    (hp0 : ptr ≠ 0#64) (hpad : 7 ≤ pad.length) :
    cstrPtsTo ptr dq s pad ⊢ cstrPaddedPtsTo ptr dq s pad := by
  unfold cstrPaddedPtsTo cstrPtsTo
  exact pure_sepConj_elim_left fun ⟨h0, hbd⟩ => pure_sepConj_intro_left ⟨hp0, h0, hpad, hbd⟩ (Entails.refl _)

private def SetlocaleAllPrefix (pl : LinkPlacement)
    (name : List (BitVec 8)) (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (initNodes curNodes : List (BitVec 64 × List (BitVec 8)))
    (accCats : Fin 6 → BitVec 64) (k : Nat) (hk : k ≤ 6 := by omega) : Prop :=
  ∃ seqN : Fin (k + 1) → List (BitVec 64 × List (BitVec 8)),
    seqN ⟨0, by omega⟩ = initNodes ∧
    seqN ⟨k, by omega⟩ = curNodes ∧
    ∀ i : Fin k,
      GetLocaleOutcome pl (BitVec.ofNat 32 i.val)
        (localeNormalizeName (localeSelectRaw i.val (setlocaleAllPart name i.val).2 envp entries))
        (seqN ⟨i.val, by omega⟩) (seqN ⟨i.val + 1, by omega⟩)
        (accCats ⟨i.val, by omega⟩)

private theorem setlocaleAllPrefix_zero (pl : LinkPlacement) (name : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (nodes : List (BitVec 64 × List (BitVec 8))) (accCats : Fin 6 → BitVec 64) :
    SetlocaleAllPrefix pl name envp entries nodes nodes accCats 0 :=
  ⟨fun _ => nodes, rfl, rfl, fun i => Fin.elim0 i⟩

private theorem setlocaleAllPrefix_step {pl : LinkPlacement} {name : List (BitVec 8)}
    {envp : BitVec 64} {entries : List (BitVec 64 × List (BitVec 8))}
    {initNodes curNodes midNodes : List (BitVec 64 × List (BitVec 8))}
    {accCats : Fin 6 → BitVec 64} {k : Nat} (hk : k < 6) {lm : BitVec 64}
    (hPref : SetlocaleAllPrefix pl name envp entries initNodes curNodes accCats k (by omega))
    (hOut : GetLocaleOutcome pl (BitVec.ofNat 32 k)
      (localeNormalizeName (localeSelectRaw k (setlocaleAllPart name k).2 envp entries))
      curNodes midNodes lm) :
    SetlocaleAllPrefix pl name envp entries initNodes midNodes (updateCat accCats ⟨k, hk⟩ lm) (k + 1) (by omega) := by
  rcases hPref with ⟨seqN, h0, hkEq, hSteps⟩
  let seqN' : Fin (k + 2) → List (BitVec 64 × List (BitVec 8)) := fun i =>
    if h : i.val < k + 1 then seqN ⟨i.val, h⟩ else midNodes
  refine ⟨seqN', by dsimp only [seqN']; rw [dite_eq_left (by omega)]; exact h0,
    by dsimp only [seqN']; rw [dite_eq_right (by omega)], fun ⟨iv, hiv⟩ => ?_⟩
  by_cases hlt : iv < k
  · have hne : (⟨iv, by omega⟩ : Fin 6) ≠ ⟨k, hk⟩ := fun h => by
      have := Fin.mk.inj h; omega
    dsimp only [seqN']; rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    simp only [updateCat, hne, ↓reduceIte]; exact hSteps ⟨iv, hlt⟩
  · have heq : iv = k := by omega
    subst iv
    dsimp only [seqN']; rw [dite_eq_left (by omega), dite_eq_right (by omega), hkEq]
    simp only [updateCat, ↓reduceIte]; exact hOut

private theorem setlocaleAllOutcome_of_prefix {pl : LinkPlacement} {name : List (BitVec 8)}
    {envp : BitVec 64} {entries : List (BitVec 64 × List (BitVec 8))}
    {nodes newNodes : List (BitVec 64 × List (BitVec 8))} {newCats : Fin 6 → BitVec 64}
    (h : SetlocaleAllPrefix pl name envp entries nodes newNodes newCats 6) :
    SetlocaleAllOutcome pl name envp entries nodes newNodes newCats := by
  rcases h with ⟨seqN, h0, h6, hSteps⟩
  refine ⟨seqN ⟨1, by omega⟩, seqN ⟨2, by omega⟩, seqN ⟨3, by omega⟩,
    seqN ⟨4, by omega⟩, seqN ⟨5, by omega⟩, seqN ⟨6, by omega⟩, ?_,
    hSteps ⟨1, by omega⟩, hSteps ⟨2, by omega⟩, hSteps ⟨3, by omega⟩,
    hSteps ⟨4, by omega⟩, hSteps ⟨5, by omega⟩, h6.symm⟩
  have hs := hSteps ⟨0, by omega⟩; rw [h0] at hs; exact hs

private theorem localeCatsBytes_take_step (accCats : Fin 6 → BitVec 64) {k : Nat} (hk : k < 6)
    (v : BitVec 64) :
    (localeCatsBytes accCats).take (8 * k) ++ leBytes64 v =
      (localeCatsBytes (updateCat accCats ⟨k, hk⟩ v)).take (8 * (k + 1)) := by
  have hl : ∀ x : BitVec 64, (leBytes64 x).length = 8 := AtomSep.Pure.leBytes64_length
  have ht : ∀ (x : BitVec 64) (n : Nat), 8 ≤ n → (leBytes64 x).take n = leBytes64 x :=
    fun x n hn => List.take_of_length_le (by rw [hl]; omega)
  have h0 : ∀ (x : BitVec 64), (leBytes64 x).take 0 = [] := fun _ => rfl
  have hEqFin : ∀ i : Fin 6, (i = ⟨k, hk⟩) ↔ i.val = k :=
    fun i => ⟨fun h => by subst h; rfl, fun h => Fin.ext h⟩
  have h3 : (3 : Fin 6).val = 3 := rfl
  have h4 : (4 : Fin 6).val = 4 := rfl
  have h5 : (5 : Fin 6).val = 5 := rfl
  unfold localeCatsBytes updateCat; simp only [hEqFin]
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    simp [List.take_append, hl, ht, h0, h3, h4, h5, List.append_assoc, List.append_nil, List.nil_append]
  | _ + 6 => omega

private theorem focus_cat_name (pl : LinkPlacement) (hcUtf8_0 : pl.symAddr "__c_dot_utf8" ≠ 0#64)
    (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8))) (p : BitVec 64)
    (hValid : LocaleCatPtrValid pl nodes p) :
    (localeSetRodataCtx pl ∗ localeCachePtsTo head nodes) ⊢
      sepExists fun dqNm : Dfrac => sepExists fun nm : List (BitVec 8) =>
      sepExists fun padNm : List (BitVec 8) => sepExists fun Rnm : SepProp =>
        ⌜nm.length ≤ 23 ∧
          ((cstrPaddedPtsTo (localeCatNamePtr (setlocaleCStrAddr pl) p) dqNm nm padNm ∗ Rnm) ⊢
            localeSetRodataCtx pl ∗ localeCachePtsTo head nodes)⌝ ∗
        cstrPaddedPtsTo (localeCatNamePtr (setlocaleCStrAddr pl) p) dqNm nm padNm ∗ Rnm := by
  have hRodata : localeCatNamePtr (setlocaleCStrAddr pl) p = setlocaleCStrAddr pl →
      (localeSetRodataCtx pl ∗ localeCachePtsTo head nodes) ⊢
        sepExists fun dqNm : Dfrac => sepExists fun nm : List (BitVec 8) =>
        sepExists fun padNm : List (BitVec 8) => sepExists fun Rnm : SepProp =>
          ⌜nm.length ≤ 23 ∧
            ((cstrPaddedPtsTo (localeCatNamePtr (setlocaleCStrAddr pl) p) dqNm nm padNm ∗ Rnm) ⊢
              localeSetRodataCtx pl ∗ localeCachePtsTo head nodes)⌝ ∗
          cstrPaddedPtsTo (localeCatNamePtr (setlocaleCStrAddr pl) p) dqNm nm padNm ∗ Rnm := fun hnp => by
    rw [hnp]
    have hC : localeSetRodataCtx pl ⊢ localeSetRodataCtx pl ∗
        sepExists fun padC => cstrPaddedPtsTo (setlocaleCStrAddr pl) .discarded strBytesC padC :=
      Entails.trans (by sep_perm : _ ⊢ localeSetRodataCtx pl ∗ localeSetRodataCtx pl)
        (sepConj_mono (Entails.refl _) (by unfold localeSetRodataCtx; exact sepConj_elim_left _ _))
    sep_apply hC
    rw [← sepConj_assoc, sepConj_comm (localeSetRodataCtx pl), sepConj_assoc, sepExists_sepConj_left]
    refine sepExists_elim fun padC => ?_
    refine Entails.trans ?_ (sepExists_intro _ .discarded)
    refine Entails.trans ?_ (sepExists_intro _ strBytesC)
    refine Entails.trans ?_ (sepExists_intro _ padC)
    refine Entails.trans ?_ (sepExists_intro _ (localeSetRodataCtx pl ∗ localeCachePtsTo head nodes))
    exact pure_sepConj_intro_left ⟨by decide, by sep_frame⟩ (by sep_perm)
  rcases hValid with h0 | hU | ⟨nm, hMem⟩
  · exact hRodata (by simp [localeCatNamePtr, h0])
  · have hnp : localeCatNamePtr (setlocaleCStrAddr pl) p = pl.symAddr "__c_dot_utf8" + 16#64 := by
      simp [localeCatNamePtr, hU, hcUtf8_0]
    rw [hnp]
    have hU' : localeSetRodataCtx pl ⊢ localeSetRodataCtx pl ∗
        sepExists fun padU => cstrPaddedPtsTo (pl.symAddr "__c_dot_utf8" + 16#64) .discarded strBytesCDotUtf8 padU :=
      Entails.trans (by sep_perm : _ ⊢ localeSetRodataCtx pl ∗ localeSetRodataCtx pl)
        (sepConj_mono (Entails.refl _) (by unfold localeSetRodataCtx; exact sepConj_elim_right _ _))
    sep_apply hU'
    rw [← sepConj_assoc, sepConj_comm (localeSetRodataCtx pl), sepConj_assoc, sepExists_sepConj_left]
    refine sepExists_elim fun padU => ?_
    refine Entails.trans ?_ (sepExists_intro _ .discarded)
    refine Entails.trans ?_ (sepExists_intro _ strBytesCDotUtf8)
    refine Entails.trans ?_ (sepExists_intro _ padU)
    refine Entails.trans ?_ (sepExists_intro _ (localeSetRodataCtx pl ∗ localeCachePtsTo head nodes))
    exact pure_sepConj_intro_left ⟨by decide, by sep_frame⟩ (by sep_perm)
  · by_cases h0 : p = 0#64
    · exact hRodata (by simp [localeCatNamePtr, h0])
    · have hnp : localeCatNamePtr (setlocaleCStrAddr pl) p = p + 16#64 := by
        simp [localeCatNamePtr, h0]
      rw [hnp]; sep_apply (localeCachePtsTo_focus_name hMem)
      rw [sepExists_sepConj_left]; refine sepExists_elim fun padFull => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun R => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hlen, _, _, hBack⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ .full)
      refine Entails.trans ?_ (sepExists_intro _ nm)
      refine Entails.trans ?_ (sepExists_intro _ padFull)
      refine Entails.trans ?_ (sepExists_intro _ (R ∗ localeSetRodataCtx pl))
      have hBackAll : (cstrPaddedPtsTo (p + 16#64) .full nm padFull ∗ (R ∗ localeSetRodataCtx pl)) ⊢
          localeSetRodataCtx pl ∗ localeCachePtsTo head nodes :=
        Entails.trans (by sep_perm) (sepConj_mono (Entails.refl _) hBack)
      exact pure_sepConj_intro_left ⟨hlen, hBackAll⟩ (by sep_perm)

/-! ## 3. ProofLib V5 Environment, Callee Specs, & Lowering Bridge -/

private def setlocaleSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "__locale_lock"
  | 1 => pl.symAddr "__lock"
  | 2 => pl.symAddr "__get_locale"
  | 3 => pl.symAddr "__libc"
  | 4 => setlocaleCStrAddr pl
  | 5 => pl.symAddr "__unlock"
  | 6 => pl.symAddr "memcpy"
  | 7 => pl.symAddr "__strchrnul"
  | 8 => setlocaleBufAddr pl
  | 9 => pl.symAddr "strlen"
  | _ => pl.atomAddr setlocaleAtom.id

private def setlocaleStackOf (malStk : Nat) : SymId → Nat
  | 1 | 5 | 6 | 9 => 0
  | 2 => 0x170 + max 80 malStk
  | 7 => 32
  | _ => 0xb0 + (0x170 + max 80 malStk)

private def setlocaleProg : MidProg :=
  MidProg.add MidProg.empty 10 { fn := setlocale_l2, cc := 0 }

private abbrev lockV4Spec (pl : LinkPlacement) (dqLibc3 : Dfrac) : V4CallSpec SepProp :=
  mkV4GprSpec 1 1 0
    (fun _ => ptsTo (pl.symAddr "__libc" + 3#64) dqLibc3 [0#8])
    (fun _ _ => ptsTo (pl.symAddr "__libc" + 3#64) dqLibc3 [0#8])

private abbrev unlockV4Spec (pl : LinkPlacement) (dqLock : Dfrac) : V4CallSpec SepProp :=
  mkV4GprSpec 1 1 0
    (fun xs => ⌜xs.getD 0 0#64 = pl.symAddr "__locale_lock"⌝ ∗
      ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32)
    (fun _ _ => ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32)

private abbrev strlenV4Spec (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) :
    V4CallSpec SepProp :=
  mkV4GprSpec 4 1 1
    (fun xs => ⌜xs.getD 0 0#64 = ptr⌝ ∗ cstrPaddedPtsTo ptr dq s pad)
    (fun _ rs => ⌜rs.getD 0 0#64 = BitVec.ofNat 64 s.length⌝ ∗ cstrPaddedPtsTo ptr dq s pad)

private abbrev memcpyV4Spec (dst src : BitVec 64) (dq : Dfrac) (dstBs srcBs : List (BitVec 8)) :
    V4CallSpec SepProp :=
  mkV4GprSpec 3 3 1
    (fun xs =>
      ⌜xs.getD 0 0#64 = dst ∧ xs.getD 1 0#64 = src ∧
        dstBs.length = (xs.getD 2 0#64).toNat ∧ srcBs.length = (xs.getD 2 0#64).toNat ∧
        dst.toNat + (xs.getD 2 0#64).toNat ≤ 2 ^ 64 ∧
        src.toNat + (xs.getD 2 0#64).toNat ≤ 2 ^ 64⌝ ∗
      ptsTo dst .full dstBs ∗ ptsTo src dq srcBs)
    (fun _ rs => ⌜rs.getD 0 0#64 = dst⌝ ∗ ptsTo dst .full srcBs ∗ ptsTo src dq srcBs)

private abbrev strchrnulV4Spec (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) :
    V4CallSpec SepProp :=
  mkV4GprSpec 2 2 1
    (fun xs => ⌜xs.getD 0 0#64 = ptr⌝ ∗ cstrPaddedPtsTo ptr dq s pad)
    (fun xs rs =>
      ⌜rs.getD 0 0#64 = match bytesFindIdx s (BitVec.truncate 8 (xs.getD 1 0#64)) with
        | some idx => ptr + BitVec.ofNat 64 idx
        | none => ptr + BitVec.ofNat 64 s.length⌝ ∗
      cstrPaddedPtsTo ptr dq s pad)

private abbrev getLocaleV4Spec (pl : LinkPlacement)
    (cat' : BitVec 32) (valPtr : BitVec 64) (dqVal dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (val valTail : List (BitVec 8)) (envp : BitVec 64)
    (entries : List (BitVec 64 × List (BitVec 8))) (secByte : BitVec 8)
    (head' : BitVec 64) (nodes' : List (BitVec 64 × List (BitVec 8)))
    (Pmal : List (BitVec 64 × List (BitVec 8)) → SepProp) : V4CallSpec SepProp :=
  let norm := localeNormalizeName (localeSelectRaw cat'.toNat val envp entries)
  mkV4GprSpec 2 2 1
    (fun xs =>
      ⌜(xs.getD 0 0#64).truncate 32 = cat' ∧ cat'.toNat < 6 ∧ xs.getD 1 0#64 = valPtr ∧
        envLookup strBytesMuslLocpath entries = 0#64 ∧
        pl.symAddr "__c_dot_utf8" ≠ 0#64 ∧ pl.symAddr "__c_dot_utf8" ≠ 0xffffffffffffffff#64⌝ ∗
      cstrPtsTo valPtr dqVal val valTail ∗
      localeEnvState pl dqEnvPtr dqArr dqStr dqSec envp entries secByte head' nodes' Pmal)
    (fun _ rs =>
      sepExists fun newHead : BitVec 64 =>
      sepExists fun newNodes : List (BitVec 64 × List (BitVec 8)) =>
        ⌜GetLocaleOutcome pl cat' norm nodes' newNodes (rs.getD 0 0#64)⌝ ∗
        cstrPtsTo valPtr dqVal val valTail ∗
        localeEnvState pl dqEnvPtr dqArr dqStr dqSec envp entries secByte newHead newNodes Pmal)

private def setlocaleExt (pl : LinkPlacement) (cat : BitVec 32) (namePtr : BitVec 64)
    (dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (name : List (BitVec 8)) (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (secByte : BitVec 8) (Pmal : List (BitVec 64 × List (BitVec 8)) → SepProp) : Arm64EnvCtx where
  symAddr := setlocaleSymAddr pl
  callConvs := setlocale_ccTable
  calls sym cc spec :=
    (sym = 1 ∧ cc = 1 ∧ spec = lockV4Spec pl dqLibc3) ∨
    (sym = 5 ∧ cc = 1 ∧ spec = unlockV4Spec pl dqLock) ∨
    (sym = 9 ∧ cc = 4 ∧ ∃ ptr dq s pad, spec = strlenV4Spec ptr dq s pad) ∨
    (sym = 6 ∧ cc = 3 ∧ ∃ dst src dq dstBs srcBs, spec = memcpyV4Spec dst src dq dstBs srcBs) ∨
    (sym = 7 ∧ cc = 2 ∧ ∃ ptr dq s pad, spec = strchrnulV4Spec ptr dq s pad) ∨
    (sym = 2 ∧ cc = 2 ∧
      ∃ cat' valPtr dqVal val valTail head' nodes',
        namePtr ≠ 0#64 ∧
        ((cat.toNat = 6 ∧ cat'.toNat < 6 ∧ val = (setlocaleAllPart name cat'.toNat).2) ∨
         (cat.toNat < 6 ∧ cat' = cat ∧ val = name)) ∧
        spec = getLocaleV4Spec pl cat' valPtr dqVal dqEnvPtr dqArr dqStr dqSec
          val valTail envp entries secByte head' nodes' Pmal)
  callsInd _ _ _ := False

private theorem setlocale_veneers_ok (pl : LinkPlacement) (hPl : LocaleSetPlacement pl) :
    emp ⊢ AtomVeneersLoaded setlocaleAtom pl := by
  have ⟨_, h30, h48, h7c, he4, h104, h124, h144, h1c8, h1dc, h1fc, h22c⟩ := hPl
  refine atomVeneersLoaded_of_relocs fun r hmem hkind => ?_
  have hOff : ∀ r' ∈ setlocaleAtom.relocs, (r'.kind = .call26 ∨ r'.kind = .jump26) →
      r'.offset = 0x30 ∨ r'.offset = 0x48 ∨ r'.offset = 0x7c ∨ r'.offset = 0xe4 ∨
      r'.offset = 0x104 ∨ r'.offset = 0x124 ∨ r'.offset = 0x144 ∨ r'.offset = 0x1c8 ∨
      r'.offset = 0x1dc ∨ r'.offset = 0x1fc ∨ r'.offset = 0x22c := by decide
  rcases hOff r hmem hkind with h | h | h | h | h | h | h | h | h | h | h <;> (rw [h]; assumption)

private theorem setlocaleProgLinked (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : LocaleSetPlacement pl)
    (hLock : ∀ dqLibc, AbiCallOk onExit (pl.symAddr "__lock") ctxDeps (lockNoopSpec (pl.symAddr "__libc") dqLibc))
    (hUnlock : ∀ dqLock, AbiCallOk onExit (pl.symAddr "__unlock") ctxDeps (unlockNoopSpec dqLock))
    (hStrlen : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "strlen") ctxDeps (strlenPaddedSpec ptr dq s pad))
    (hMemcpy : ∀ dq dstBs srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctxDeps (memcpySpec dq dstBs srcBs))
    (hStrchrnul : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "__strchrnul") ctxDeps (strchrnulSpec ptr dq s pad))
    (cat : BitVec 32) (namePtr : BitVec 64)
    (hGetLocale : namePtr ≠ 0#64 → LocaleSetGetLocaleHyp onExit pl ctxDeps)
    (dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (name : List (BitVec 8)) (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (secByte : BitVec 8) (malStk : Nat) (Pmal : List (BitVec 64 × List (BitVec 8)) → SepProp)
    (hMalloc48 : SetlocaleMalloc48Hyp onExit pl ctxDeps cat namePtr name envp entries malStk Pmal) :
    Arm64ProgLinked onExit (localeSetCodeCtx pl ∗ ctxDeps) setlocaleProg
      (setlocaleExt pl cat namePtr dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec name envp entries secByte Pmal)
      (setlocaleStackOf malStk) .sysv := by
  have hExt : Arm64ExtSound onExit (localeSetCodeCtx pl ∗ ctxDeps)
      (setlocaleExt pl cat namePtr dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec name envp entries secByte Pmal)
      (setlocaleStackOf malStk) .sysv := by
    intro s cId c sig sp hCall hLk hSig
    have hCc1 : setlocale_ccTable.lookup 1 = some (aapcs64CallConv 1 0 0 0 false) := by decide
    have hCc2 : setlocale_ccTable.lookup 2 = some (aapcs64CallConv 2 1 0 0 false) := by decide
    have hCc3 : setlocale_ccTable.lookup 3 = some (aapcs64CallConv 3 1 0 0 false) := by decide
    have hCc4 : setlocale_ccTable.lookup 4 = some (aapcs64CallConv 1 1 0 0 false) := by decide
    rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, ptr, dq, str, pad, rfl⟩ |
        ⟨rfl, rfl, dst, src, dq, dstBs, srcBs, rfl⟩ | ⟨rfl, rfl, ptr, dq, str, pad, rfl⟩ |
        ⟨rfl, rfl, cat', valPtr, dqVal, val, valTail, head', nodes', hNameNZ, hCatCond, rfl⟩
    · change setlocale_ccTable.lookup 1 = some c at hLk; rw [hCc1] at hLk; cases hLk
      rw [callConvToCallSig?_aapcs64C 1 0 _ .sysv (by omega) (by omega)] at hSig; cases hSig
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hLock dqLibc3))
    · change setlocale_ccTable.lookup 1 = some c at hLk; rw [hCc1] at hLk; cases hLk
      rw [callConvToCallSig?_aapcs64C 1 0 _ .sysv (by omega) (by omega)] at hSig; cases hSig
      have hOk : AbiCallOk onExit (pl.symAddr "__unlock") (localeSetCodeCtx pl ∗ ctxDeps)
          { stackNeed := 0
            pre := fun rb => ⌜rb.x0 = pl.symAddr "__locale_lock"⌝ ∗
              ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32
            post := fun _ _ => ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32 } .sysv := by
        have hBase := AbiCallOk.mono_ctx (sepConj_elim_right (localeSetCodeCtx pl) ctxDeps) (hUnlock dqLock)
        rw [AbiCallOk.def_iff] at hBase ⊢
        intro rb cap hsp hcap; dsimp only [AbiSpec.pre, AbiSpec.post]
        refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜rb.x0 = pl.symAddr "__locale_lock"⌝ ∗ _) ?_
        refine Reaches.pure_left fun hx0 => ?_
        have hR := hBase rb cap hsp hcap; dsimp only [unlockNoopSpec] at hR; rw [hx0] at hR
        exact Reaches.mono_pre (by sep_perm) hR
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hOk
    · change setlocale_ccTable.lookup 4 = some c at hLk; rw [hCc4] at hLk; cases hLk
      rw [callConvToCallSig?_aapcs64C 1 1 _ .sysv (by omega) (by omega)] at hSig; cases hSig
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
        (fun rb => by dsimp only [strlenPaddedSpec, aapcs64GprVals, List.getD]; exact Entails.refl _)
        (fun _ rb' => by dsimp only [strlenPaddedSpec, aapcs64GprVals, List.getD]; exact Entails.refl _)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hStrlen ptr dq str pad))
    · change setlocale_ccTable.lookup 3 = some c at hLk; rw [hCc3] at hLk; cases hLk
      rw [callConvToCallSig?_aapcs64C 3 1 _ .sysv (by omega) (by omega)] at hSig; cases hSig
      have hOk : AbiCallOk onExit (pl.symAddr "memcpy") (localeSetCodeCtx pl ∗ ctxDeps)
          { stackNeed := 0
            pre := fun rb =>
              ⌜rb.x0 = dst ∧ rb.x1 = src ∧ dstBs.length = rb.x2.toNat ∧ srcBs.length = rb.x2.toNat ∧
                dst.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ src.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
              ptsTo dst .full dstBs ∗ ptsTo src dq srcBs
            post := fun _ rb' => ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full srcBs ∗ ptsTo src dq srcBs } .sysv := by
        have hBase := AbiCallOk.mono_ctx (sepConj_elim_right (localeSetCodeCtx pl) ctxDeps) (hMemcpy dq dstBs srcBs)
        rw [AbiCallOk.def_iff] at hBase ⊢
        intro rb cap hsp hcap; dsimp only [AbiSpec.pre, AbiSpec.post]
        refine Reaches.mono_pre (by sep_perm : _ ⊢
          ⌜rb.x0 = dst ∧ rb.x1 = src ∧ dstBs.length = rb.x2.toNat ∧ srcBs.length = rb.x2.toNat ∧
            dst.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ src.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗ _) ?_
        refine Reaches.pure_left fun ⟨hx0, hx1, h1, h2, h3, h4⟩ => ?_
        have hR := hBase rb cap hsp hcap; dsimp only [memcpySpec] at hR; rw [hx0, hx1] at hR
        refine Reaches.conseq ?_ (fun _ => sepConj_mono_right _ (sepExists_mono fun _ =>
          sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by sep_perm))))) hR
        refine Entails.trans (by sep_frame : _ ⊢ (localeSetCodeCtx pl ∗ ctxDeps) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (ptsTo dst .full dstBs ∗ ptsTo src dq srcBs)) ?_
        exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_left ⟨h1, h2, h3, h4⟩ (Entails.refl _))))
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hOk
    · change setlocale_ccTable.lookup 2 = some c at hLk; rw [hCc2] at hLk; cases hLk
      rw [callConvToCallSig?_aapcs64C 2 1 _ .sysv (by omega) (by omega)] at hSig; cases hSig
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
        (fun rb => by dsimp only [strchrnulSpec, aapcs64GprVals, List.getD]; exact Entails.refl _)
        (fun rb rb' => by dsimp only [strchrnulSpec, aapcs64GprVals, List.getD]; exact Entails.refl _)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hStrchrnul ptr dq str pad))
    · change setlocale_ccTable.lookup 2 = some c at hLk; rw [hCc2] at hLk; cases hLk
      rw [callConvToCallSig?_aapcs64C 2 1 _ .sysv (by omega) (by omega)] at hSig; cases hSig
      let norm := localeNormalizeName (localeSelectRaw cat'.toNat val envp entries)
      have hOk := hGetLocale hNameNZ cat' valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail
        envp entries secByte head' nodes' malStk (Pmal nodes')
        (fun mRes => Pmal (if mRes = 0#64 then nodes' else (mRes, norm) :: nodes'))
        (fun h => hMalloc48 nodes' norm ⟨hNameNZ, by
          rcases hCatCond with ⟨h6, hlt, hval⟩ | ⟨hlt, hce, hval⟩
          · exact Or.inl ⟨h6, cat'.toNat, hlt, by dsimp only [norm]; rw [← hval]⟩
          · exact Or.inr ⟨hlt, by dsimp only [norm]; rw [hce, hval]⟩, h⟩)
      refine fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
        (fun rb => by dsimp only [getLocaleSpec, aapcs64GprVals, List.getD]; exact Entails.refl _)
        (fun _ rb' => by
          dsimp only [getLocaleSpec, aapcs64GprVals, List.getD]
          refine sepExists_elim fun nh => sepExists_elim fun nn => pure_sepConj_elim_left fun hOut => ?_
          refine Entails.trans ?_ (sepExists_intro _ nh)
          refine Entails.trans ?_ (sepExists_intro _ nn)
          refine pure_sepConj_intro_left hOut ?_
          sep_apply (merge_mal_post_nodes Pmal pl cat' norm nodes' nn rb'.x0 hOut)
          dsimp only [localeEnvState]; sep_perm)
        hOk
  have hCc0 : setlocale_ccTable.lookup 0 = some setlocale_cc := by decide
  refine arm64ProgLinked_single hExt hCc0 fun envCtx hSymAddr _ _ hEnvCalls => ?_
  have hCode : (localeSetCodeCtx pl ∗ ctxDeps) ⊢ CodeAtomLoaded setlocaleAtom pl := by
    unfold localeSetCodeCtx; exact Entails.trans (sepConj_elim_left _ _) (sepConj_elim_left _ _)
  have hVen : (localeSetCodeCtx pl ∗ ctxDeps) ⊢ AtomVeneersLoaded setlocaleAtom pl :=
    Entails.trans (affine_elim _) (setlocale_veneers_ok pl hPl)
  have hLo := setlocale_lowerSoundWith onExit pl (localeSetCodeCtx pl ∗ ctxDeps) envCtx
    (0x170 + max 80 malStk) (fun d => setlocaleStackOf malStk d.sym) hCode hVen
    (by
      intro d hd; simp only [setlocale_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [setlocaleStackOf] <;> omega)
    (by
      intro desc calleeCc sig spec hMem hLk hSig hCall
      simp only [setlocale_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        refine ⟨rfl, ?_⟩
        dsimp only [LinkPlacement.resolveTarget]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hEnvCalls _ _ calleeCc sig spec hLk hSig hCall)
    (by
      intro desc hMem; rw [hSymAddr]
      simp only [setlocale_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl <;>
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, setlocaleExt, setlocaleSymAddr,
          setlocaleCStrAddr, setlocaleBufAddr, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
    (by
      intro desc hMem; rw [hSymAddr]
      simp only [setlocale_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl <;>
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, setlocaleExt, setlocaleSymAddr,
          setlocaleCStrAddr, setlocaleBufAddr, show BitVec.ofInt 64 0 = 0#64 from rfl,
          show BitVec.ofInt 64 56 = 56#64 from rfl, BitVec.add_zero])
  have hSnEq : setlocale_hints.frameSize + (0x170 + max 80 malStk) = setlocaleStackOf malStk 10 := by
    simp only [setlocale_hints, setlocaleStackOf]
  rw [← hSnEq]
  exact hLo.forget

/-! ## 4. `LC_ALL` Formatting Loop (Blocks 17, 18, 19) -/

private theorem localeCatsAllSame_eq_decide (cats : Fin 6 → BitVec 64) {sameCnt : Nat}
    (hSameIff : sameCnt = 6 ↔ ∀ j : Fin 6, j.val < 6 → cats j = cats 0) :
    localeCatsAllSame cats = decide (sameCnt = 6) := by
  cases hEq6 : decide (sameCnt = 6) with
  | true =>
    have hAll := hSameIff.mp (of_decide_eq_true hEq6)
    unfold localeCatsAllSame
    simp [hAll 1 (by decide), hAll 2 (by decide), hAll 3 (by decide),
      hAll 4 (by decide), hAll 5 (by decide)]
  | false =>
    have hNe6 : sameCnt ≠ 6 := of_decide_eq_false hEq6
    cases hB : localeCatsAllSame cats with
    | false => rfl
    | true =>
      exfalso; apply hNe6; apply hSameIff.mpr
      unfold localeCatsAllSame at hB; simp only [Bool.and_eq_true, beq_iff_eq] at hB
      intro ⟨jv, hjv⟩ _
      match jv with
      | 0 => rfl
      | 1 => exact hB.1.1.1.1.2
      | 2 => exact hB.1.1.1.2
      | 3 => exact hB.1.1.2
      | 4 => exact hB.1.2
      | 5 => exact hB.2
      | _ + 6 => omega

private theorem setlocale_format_all_wp (pl : LinkPlacement)
    (bc : MidBlockCtx arm64V4Arch .erased)
    (hProg : bc.prog = setlocaleProg) (hFn : bc.fn = setlocale_l2)
    (hSym : bc.ext.symAddr = setlocaleSymAddr pl)
    (dqLock : Dfrac)
    (hUnlockCall : bc.ext.calls 5 1 (unlockV4Spec pl dqLock))
    (hStrlenCall : ∀ ptr dq s pad, bc.ext.calls 9 4 (strlenV4Spec ptr dq s pad))
    (hMemcpyCall : ∀ dst src dq dstBs srcBs, bc.ext.calls 6 3 (memcpyV4Spec dst src dq dstBs srcBs))
    (hcUtf8_0 : pl.symAddr "__c_dot_utf8" ≠ 0#64)
    (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (cats : Fin 6 → BitVec 64) (hCatsValid : LocaleCatsValid pl nodes cats)
    (bufBs : List (BitVec 8)) (hBufLen : bufBs.length = 144)
    (hBufBd : (setlocaleBufAddr pl).toNat + 144 ≤ 2 ^ 64)
    (F : SepProp)
    (hRetPost : ∀ newBufBs : List (BitVec 8), newBufBs.length = 144 →
      (fmtBaseState pl dqLock head nodes cats ∗ ptsTo (setlocaleBufAddr pl) .full newBufBs ∗ F) ⊢
      bc.post [.int .w64 (setlocaleAllRetPtr (setlocaleCStrAddr pl) (setlocaleBufAddr pl) cats)]) :
    (fmtBaseState pl dqLock head nodes cats ∗ ptsTo (setlocaleBufAddr pl) .full bufBs ∗ F) ⊢
    bc.wpBlk 17
      [.int .w64 (pl.symAddr "__locale_lock" &&& 0xfffffffffffff000#64),
       .int .w64 (pl.symAddr "__libc" &&& 0xfffffffffffff000#64)] := by
  rcases bc with ⟨prog, ext, cfg, onExit, fn, ab, post, tailPost⟩
  dsimp only [MidBlockCtx.prog, MidBlockCtx.fn, MidBlockCtx.ext, MidBlockCtx.post] at hProg hFn hSym hUnlockCall hStrlenCall hMemcpyCall hRetPost
  subst hProg; subst hFn
  let bc' : MidBlockCtx arm64V4Arch .erased :=
    { prog := setlocaleProg, ext, cfg, onExit, fn := setlocale_l2, ab, post, tailPost }
  have hProgSym : ∀ s : SymId,
      (progArch arm64V4Arch .erased bc'.prog bc'.ext bc'.cfg bc'.onExit).symAddr bc'.ext s =
        setlocaleSymAddr pl s := fun s => by
    change ext.symAddr s = setlocaleSymAddr pl s; rw [hSym]
  change _ ⊢ bc'.wpBlk 17 _
  -- Block 19 (formatting loop exit): store NUL at `bufPtr - 1`, unlock, select return ptr, br 6.
  have hBlk19 : ∀ (written remBuf : List (BitVec 8)) (sameCnt : Nat),
      written.length + remBuf.length = 144 → 1 ≤ written.length → sameCnt ≤ 6 →
      (sameCnt = 6 ↔ ∀ j : Fin 6, j.val < 6 → cats j = cats 0) →
      fmtState pl dqLock head nodes cats written remBuf F ⊢
      bc'.wpBlk 19
        [.int .w64 (localeCatNamePtr (setlocaleCStrAddr pl) (cats 5)),
         .int .w64 (pl.symAddr "__locale_lock" &&& 0xfffffffffffff000#64),
         .int .w64 (setlocaleBufAddr pl + BitVec.ofNat 64 written.length),
         .int .w64 (BitVec.ofNat 64 sameCnt)] := by
    intro written remBuf sameCnt hTot hPos hSameLe hSameIff
    dsimp only [fmtState, fmtBaseState]
    sep_apply (ptsTo_split_last (setlocaleBufAddr pl) .full written hPos (by omega))
    rw [sepExists_sepConj_left]; refine sepExists_elim fun _ => ?_
    prog_enter; prog_pure_n 4
    have hNulAddr : setlocaleBufAddr pl + BitVec.ofNat 64 written.length + 0xffffffffffffffff#64 =
        setlocaleBufAddr pl + BitVec.ofNat 64 (written.length - 1) := by bv_omega
    rw [hNulAddr]; prog_store; prog_pure_n 4
    simp only [hProgSym, setlocaleSymAddr, bv64_page_add_lo12]
    prog_ext_call! hUnlockCall => _
    prog_steps_block; prog_steps_block; simp only [hProgSym, setlocaleSymAddr]
    have hRetEq : (if (BitVec.truncate 32 (BitVec.ofNat 64 sameCnt) != 6#32) = true
        then setlocaleBufAddr pl else localeCatNamePtr (setlocaleCStrAddr pl) (cats 5)) =
        setlocaleAllRetPtr (setlocaleCStrAddr pl) (setlocaleBufAddr pl) cats := by
      unfold setlocaleAllRetPtr; rw [localeCatsAllSame_eq_decide cats hSameIff]
      by_cases h6 : sameCnt = 6
      · subst h6; simp
      · have hNe32 : BitVec.ofNat 32 sameCnt ≠ 6#32 := by bv_omega
        simp [h6, hNe32]
    rw [hRetEq]
    sep_apply (ptsTo_merge_3 (setlocaleBufAddr pl) .full (written.take (written.length - 1))
      0#8 remBuf (n1 := written.length - 1) (n2 := written.length) (by simp) (by omega) (by simp; omega))
    refine Entails.trans ?_
      (hRetPost ((written.take (written.length - 1) ++ [0#8]) ++ remBuf) (by simp; omega))
    dsimp only [fmtBaseState, ptsToU32]; sep_perm
  -- Block 18 loop by strong recursion on remaining iterations `rem` (`k + rem + 1 = 6`).
  have hBlk18 : ∀ (rem k : Nat), k + rem + 1 = 6 →
      ∀ (written remBuf : List (BitVec 8)) (sameCnt : Nat),
        written.length + remBuf.length = 144 → written.length ≤ 24 * k →
        sameCnt ≤ k → (sameCnt = k ↔ ∀ j : Fin 6, j.val < k → cats j = cats 0) →
        fmtState pl dqLock head nodes cats written remBuf F ⊢
        bc'.wpBlk 18
          [.int .w64 (pl.symAddr "__locale_lock" &&& 0xfffffffffffff000#64),
           .int .w64 (setlocaleBufAddr pl + BitVec.ofNat 64 written.length),
           .int .w64 (setlocaleCStrAddr pl), .int .w64 (pl.symAddr "__libc" + 0x38#64),
           .int .w64 0x3b#64, .int .w64 (pl.symAddr "__libc"),
           .int .w64 (BitVec.ofNat 64 (8 * k)), .int .w64 (BitVec.ofNat 64 sameCnt)] := by
    intro rem
    refine Nat.strongRecOn (motive := fun rem => ∀ (k : Nat), k + rem + 1 = 6 →
      ∀ (written remBuf : List (BitVec 8)) (sameCnt : Nat),
        written.length + remBuf.length = 144 → written.length ≤ 24 * k →
        sameCnt ≤ k → (sameCnt = k ↔ ∀ j : Fin 6, j.val < k → cats j = cats 0) →
        fmtState pl dqLock head nodes cats written remBuf F ⊢
        bc'.wpBlk 18
          [.int .w64 (pl.symAddr "__locale_lock" &&& 0xfffffffffffff000#64),
           .int .w64 (setlocaleBufAddr pl + BitVec.ofNat 64 written.length),
           .int .w64 (setlocaleCStrAddr pl), .int .w64 (pl.symAddr "__libc" + 0x38#64),
           .int .w64 0x3b#64, .int .w64 (pl.symAddr "__libc"),
           .int .w64 (BitVec.ofNat 64 (8 * k)), .int .w64 (BitVec.ofNat 64 sameCnt)]) rem
      fun rem ih k hk written remBuf sameCnt hTot hLe hSameLe hSameIff => ?_
    dsimp only [fmtState, fmtBaseState]
    have hkLt : k < 6 := by omega
    let idx : Fin 6 := ⟨k, hkLt⟩
    sep_apply (localeCats_focus_slot (pl.symAddr "__libc" + 0x38#64) .full cats idx)
    rw [sepExists_sepConj_left]; refine sepExists_elim fun RcatK => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hCatKRead, _⟩ => ?_
    prog_enter; prog_pure_n 1
    have hAddrK : BitVec.ofNat 64 (8 * k) + (pl.symAddr "__libc" + 0x38#64) =
        pl.symAddr "__libc" + 0x38#64 + BitVec.ofNat 64 (8 * idx.val) := by simp only [idx]; bv_omega
    rw [hAddrK]; prog_load; sep_apply hCatKRead
    sep_apply (localeCats_focus_slot (pl.symAddr "__libc" + 0x38#64) .full cats 0)
    rw [sepExists_sepConj_left]; refine sepExists_elim fun Rcat0 => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hCat0Read, _⟩ => ?_
    have hAddr0 : pl.symAddr "__libc" + 0x38#64 + BitVec.ofNat 64 (8 * (0 : Fin 6).val) =
        pl.symAddr "__libc" + 0x38#64 := by bv_omega
    rw [hAddr0] at hCat0Read ⊢; prog_pure_n 4; prog_load; sep_apply hCat0Read
    prog_pure_n 25
    let nmPtr := localeCatNamePtr (setlocaleCStrAddr pl) (cats idx)
    let sameNext := if cats idx = cats 0 then sameCnt + 1 else sameCnt
    have hNmEq : (if (cats idx == 0#64) = true then setlocaleCStrAddr pl else cats idx + 16#64) = nmPtr := by
      unfold nmPtr localeCatNamePtr; by_cases h0 : cats idx = 0#64 <;> simp [h0]
    have hSameEq : BitVec.zeroExtend 64
        (if (cats 0 != cats idx) = true then BitVec.truncate 32 (BitVec.ofNat 64 sameCnt)
         else BitVec.truncate 32 (BitVec.ofNat 64 sameCnt) + 1#32) =
        BitVec.ofNat 64 sameNext := by
      dsimp only [sameNext]
      by_cases heq : cats idx = cats 0
      · simp [heq]; bv_omega
      · have hne : (cats 0 != cats idx) = true := bne_iff_ne.mpr (Ne.symm heq)
        simp [heq, hne]; bv_omega
    rw [hNmEq, hSameEq]
    sep_apply (focus_cat_name pl hcUtf8_0 head nodes (cats idx) (hCatsValid idx))
    rw [sepExists_sepConj_left]; refine sepExists_elim fun dqNm => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun nm => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun padNm => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun Rnm => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hNmLen, hNmBack⟩ => ?_
    sep_apply (cstrPadded_props_extract nmPtr dqNm nm padNm)
    refine pure_sepConj_elim_left fun ⟨_, _, _, hNmBd, _⟩ => ?_
    prog_ext_call! (hStrlenCall nmPtr dqNm nm padNm) => lenVal
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hLenRet => ?_
    change lenVal = BitVec.ofNat 64 nm.length at hLenRet; rw [hLenRet]
    prog_pure_n 8
    sep_apply (cstrPadded_split_prefix nmPtr dqNm nm padNm nm.length (Nat.le_refl _))
    rw [sepExists_sepConj_left]; refine sepExists_elim fun Rsrc => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hSrcBack => ?_
    rw [List.take_length] at hSrcBack ⊢
    sep_apply (ptsTo_split_at' (setlocaleBufAddr pl + BitVec.ofNat 64 written.length) .full remBuf
      nm.length (by omega) (by omega))
    prog_ext_call! (hMemcpyCall (setlocaleBufAddr pl + BitVec.ofNat 64 written.length) nmPtr dqNm
        (remBuf.take nm.length) nm) => mcRet
    · refine ⟨rfl, rfl, by simp; omega, by simp; omega, ?_, ?_⟩
      · dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        simp only [BitVec.toNat_ofNat]; omega
    · rw [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
      sep_apply hSrcBack; sep_apply hNmBack
      let remAfter := remBuf.drop nm.length
      sep_apply (ptsTo_split_head (setlocaleBufAddr pl + BitVec.ofNat 64 written.length + BitVec.ofNat 64 nm.length)
        .full remAfter (by simp [remAfter]; omega) (by simp [remAfter]; omega))
      rw [sepExists_sepConj_left]; refine sepExists_elim fun _ => ?_
      prog_pure_n 2; prog_store; prog_steps_block
      let written' := written ++ nm ++ [0x3b#8]
      let remBuf' := remAfter.drop 1
      have hBufPtr' : setlocaleBufAddr pl + BitVec.ofNat 64 written.length + (BitVec.ofNat 64 nm.length + 1#64) =
          setlocaleBufAddr pl + BitVec.ofNat 64 written'.length := by
        simp only [written', List.length_append, List.length_cons, List.length_nil]; bv_omega
      have hRemAddr' : setlocaleBufAddr pl + BitVec.ofNat 64 written.length + BitVec.ofNat 64 nm.length + 1#64 =
          setlocaleBufAddr pl + BitVec.ofNat 64 written'.length := by
        simp only [written', List.length_append, List.length_cons, List.length_nil]; bv_omega
      have hOffNext : BitVec.ofNat 64 (8 * k) + 8#64 = BitVec.ofNat 64 (8 * (k + 1)) := by bv_omega
      rw [hBufPtr', hRemAddr']
      have hSameIff' : sameNext = k + 1 ↔ ∀ j : Fin 6, j.val < k + 1 → cats j = cats 0 := by
        dsimp only [sameNext]; constructor
        · intro hK1 j hj
          by_cases hjeq : j = idx
          · subst hjeq; by_cases hc : cats idx = cats 0 <;> simp [hc] at hK1 ⊢; omega
          · have hlt : j.val < k := by have hne : j.val ≠ k := fun h => hjeq (Fin.ext h); omega
            by_cases hc : cats idx = cats 0 <;> simp [hc] at hK1
            · exact hSameIff.mp (by omega) j hlt
            · omega
        · intro hAll
          have hkEq : cats idx = cats 0 := hAll idx (by simp [idx])
          have hPrev : sameCnt = k := hSameIff.mpr (fun j hj => hAll j (by omega))
          simp [hkEq, hPrev]
      sep_apply (ptsTo_merge_append_byte (setlocaleBufAddr pl) .full written nm 0x3b#8 (by omega))
      change _ ⊢ if (BitVec.ofNat 64 (8 * k) + 8#64 != 0x30#64) = true then
          bc'.wpBlk 18
            [.int .w64 (pl.symAddr "__locale_lock" &&& 0xfffffffffffff000#64),
             .int .w64 (setlocaleBufAddr pl + BitVec.ofNat 64 written'.length),
             .int .w64 (setlocaleCStrAddr pl), .int .w64 (pl.symAddr "__libc" + 0x38#64),
             .int .w64 0x3b#64, .int .w64 (pl.symAddr "__libc"),
             .int .w64 (BitVec.ofNat 64 (8 * k) + 8#64), .int .w64 (BitVec.ofNat 64 sameNext)]
        else
          bc'.wpBlk 19
            [.int .w64 nmPtr, .int .w64 (pl.symAddr "__locale_lock" &&& 0xfffffffffffff000#64),
             .int .w64 (setlocaleBufAddr pl + BitVec.ofNat 64 written'.length),
             .int .w64 (BitVec.ofNat 64 sameNext)]
      rw [hOffNext]
      cases rem with
      | zero =>
        have hk5 : k = 5 := by omega
        subst hk5
        have hExit : (BitVec.ofNat 64 (8 * (5 + 1)) != 0x30#64) = false := by decide
        simp only [hExit, Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans ?_
          (hBlk19 written' remBuf' sameNext (by simp [written', remBuf', remAfter]; omega)
            (by simp [written']; omega) (by dsimp only [sameNext]; split <;> omega) hSameIff')
        dsimp only [fmtState, fmtBaseState, written', remBuf']; sep_perm
      | succ rem' =>
        have hCont : (BitVec.ofNat 64 (8 * (k + 1)) != 0x30#64) = true := by rw [bne_iff_ne]; bv_omega
        simp only [hCont, ↓reduceIte]
        refine Entails.trans ?_
          (ih rem' (Nat.lt_succ_self _) (k + 1) (by omega) written' remBuf' sameNext
            (by simp [written', remBuf', remAfter]; omega) (by simp [written']; omega)
            (by dsimp only [sameNext]; split <;> omega) hSameIff')
        dsimp only [fmtState, fmtBaseState, written', remBuf']; sep_perm
  -- Block 17 setup -> Block 18 with `rem = 5, k = 0`.
  prog_steps_block; simp only [hProgSym, setlocaleSymAddr, bv64_page_add_lo12]
  have hSplit0 : ptsTo (setlocaleBufAddr pl) .full bufBs ⊢
      ptsTo (setlocaleBufAddr pl) .full [] ∗ ptsTo (setlocaleBufAddr pl) .full bufBs := by
    simpa [BitVec.add_zero] using ptsTo_split_at' (setlocaleBufAddr pl) .full bufBs 0 (by omega) (by omega)
  sep_apply hSplit0
  have h18 := hBlk18 5 0 rfl [] bufBs 0 (by simp [hBufLen]) (by simp) (by omega)
    ⟨fun _ j hj => by omega, fun _ => rfl⟩
  dsimp only [fmtState] at h18
  simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero] at h18
  exact Entails.trans (by sep_perm) h18

/-! ## 5. `LC_ALL` 6-Category Parsing & Update Loop (Blocks 10..16) -/

private theorem bv64_sgt_23_iff (n : Nat) (hlt : n < 2 ^ 63) :
    BitVec.slt 23#64 (BitVec.ofNat 64 n) = decide (23 < n) := by
  have hSlt : BitVec.slt 23#64 (BitVec.ofNat 64 n) = decide ((23#64 : BitVec 64).toInt < (BitVec.ofNat 64 n).toInt) := rfl
  have h23 : (23#64 : BitVec 64).toInt = 23 := by decide
  have hn : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hcond : 2 * n < 2 ^ 64 := by omega
    simp [hcond]
  rw [hSlt, h23, hn]; by_cases h : 23 < n <;> simp [h] <;> omega

private theorem ptsToUninit_split_8 (base : BitVec 64) {n : Nat} (hn : 8 ≤ n)
    (hbd : base.toNat + n ≤ 2 ^ 64) :
    ptsToUninit base n ⊢ ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) (n - 8) := by
  have hEq : n = 8 + (n - 8) := by omega
  conv => lhs; rw [hEq]
  exact Entails.of_eq (ptsToUninit_add (addr := base) (m := 8) (n := n - 8) (by omega))

private theorem reclaim_ab0_part_new (base : BitVec 64) (bsPart bsNew : List (BitVec 8))
    (hPart : bsPart.length = 24) (hNew : bsNew.length = 48) :
    (ptsToUninit base 8 ∗ ptsTo (base + 8#64) .full bsPart ∗ ptsTo (base + 32#64) .full bsNew) ⊢
      |==> ptsToUninit base 80 := by
  have hPair := ProofLib.Core.V5.bupd_sep_pair
    (stackFrame_ptsTo_to_uninit_len (addr := base + 8#64) hPart)
    (stackFrame_ptsTo_to_uninit_len (addr := base + 32#64) hNew)
  refine Entails.trans (sepConj_mono (Entails.refl _) hPair) ?_
  refine Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
  have hJ1 : (ptsToUninit (base + 8#64) 24 ∗ ptsToUninit (base + 32#64) 48) ⊢
      ptsToUninit (base + 8#64) 72 := by
    have h := ptsToUninit_add (addr := base + 8#64) (m := 24) (n := 48) (by decide)
    have ha : base + 8#64 + BitVec.ofNat 64 24 = base + 32#64 := by bv_omega
    rw [ha] at h; exact Entails.of_eq h.symm
  exact Entails.trans (sepConj_mono (Entails.refl _) hJ1)
    (Entails.of_eq (ptsToUninit_add (addr := base) (m := 8) (n := 72) (by decide)).symm)

/-- Block 16 (`+0158`): commits `new[0..5]` from `ab 0 + 32` to `__libc + 0x38` (6×`w64`),
    then hands off to `setlocale_format_all_wp` (Block 17) and reclaims `ab 0`. -/
private theorem setlocale_blk16_wp (pl : LinkPlacement)
    (bc : MidBlockCtx arm64V4Arch .erased)
    (hProg : bc.prog = setlocaleProg) (hFn : bc.fn = setlocale_l2)
    (hSym : bc.ext.symAddr = setlocaleSymAddr pl)
    (dqLock : Dfrac)
    (hUnlockCall : bc.ext.calls 5 1 (unlockV4Spec pl dqLock))
    (hStrlenCall : ∀ ptr dq s pad, bc.ext.calls 9 4 (strlenV4Spec ptr dq s pad))
    (hMemcpyCall : ∀ dst src dq dstBs srcBs, bc.ext.calls 6 3 (memcpyV4Spec dst src dq dstBs srcBs))
    (hcUtf8_0 : pl.symAddr "__c_dot_utf8" ≠ 0#64)
    (oldCats accCats : Fin 6 → BitVec 64)
    (curHead : BitVec 64) (curNodes : List (BitVec 64 × List (BitVec 8)))
    (hCatsValid : LocaleCatsValid pl curNodes accCats)
    (partBs bufBs : List (BitVec 8)) (hPartLen : partBs.length = 24)
    (hBufLen : bufBs.length = 144) (hBufBd : (setlocaleBufAddr pl).toNat + 144 ≤ 2 ^ 64)
    (F : SepProp)
    (hRetPost : ∀ newBufBs : List (BitVec 8), newBufBs.length = 144 →
      (ptsToUninit (bc.ab 0) 80 ∗ fmtBaseState pl dqLock curHead curNodes accCats ∗
        ptsTo (setlocaleBufAddr pl) .full newBufBs ∗ F) ⊢
      bc.post [.int .w64 (setlocaleAllRetPtr (setlocaleCStrAddr pl) (setlocaleBufAddr pl) accCats)])
    (hRetBupd : ∀ r, (|==> bc.post r) ⊢ bc.post r) :
    (ptsToUninit (bc.ab 0) 8 ∗ ptsTo (bc.ab 0 + 8#64) .full partBs ∗
      ptsTo (bc.ab 0 + 32#64) .full (localeCatsBytes accCats) ∗
      fmtBaseState pl dqLock curHead curNodes oldCats ∗
      ptsTo (setlocaleBufAddr pl) .full bufBs ∗ F) ⊢
    bc.wpBlk 16 [.int .w64 (pl.symAddr "__locale_lock" &&& 0xfffffffffffff000#64)] := by
  rcases bc with ⟨prog, ext, cfg, onExit, fn, ab, post, tailPost⟩
  dsimp only [MidBlockCtx.prog, MidBlockCtx.fn, MidBlockCtx.ext, MidBlockCtx.ab, MidBlockCtx.post] at hProg hFn hSym hUnlockCall hStrlenCall hMemcpyCall hRetPost hRetBupd ⊢
  subst hProg; subst hFn
  let bc' : MidBlockCtx arm64V4Arch .erased :=
    { prog := setlocaleProg, ext, cfg, onExit, fn := setlocale_l2, ab, post, tailPost }
  have hProgSym : ∀ s : SymId,
      (progArch arm64V4Arch .erased bc'.prog bc'.ext bc'.cfg bc'.onExit).symAddr bc'.ext s =
        setlocaleSymAddr pl s := fun s => by
    change ext.symAddr s = setlocaleSymAddr pl s; rw [hSym]
  change _ ⊢ bc'.wpBlk 16 _
  dsimp only [fmtBaseState]
  have hSplitAcc := localeCats_split_6 (ab 0) 32#64 .full accCats
  have hSplitOld := localeCats_split_6 (pl.symAddr "__libc") 0x38#64 .full oldCats
  have hSplitNew := localeCats_split_6 (pl.symAddr "__libc") 0x38#64 .full accCats
  simp only [show (32#64 : BitVec 64) + 8#64 = 40#64 from rfl,
    show (32#64 : BitVec 64) + 16#64 = 48#64 from rfl,
    show (32#64 : BitVec 64) + 24#64 = 56#64 from rfl,
    show (32#64 : BitVec 64) + 32#64 = 64#64 from rfl,
    show (32#64 : BitVec 64) + 40#64 = 72#64 from rfl] at hSplitAcc
  simp only [show (0x38#64 : BitVec 64) + 8#64 = 0x40#64 from rfl,
    show (0x38#64 : BitVec 64) + 16#64 = 0x48#64 from rfl,
    show (0x38#64 : BitVec 64) + 24#64 = 0x50#64 from rfl,
    show (0x38#64 : BitVec 64) + 32#64 = 0x58#64 from rfl,
    show (0x38#64 : BitVec 64) + 40#64 = 0x60#64 from rfl] at hSplitOld hSplitNew
  rw [hSplitAcc, hSplitOld]
  prog_enter; prog_pure_n 7; simp only [hProgSym, setlocaleSymAddr]
  repeat (first | prog_pure_n 4 | prog_load | prog_store)
  prog_term; prog_term
  sep_apply (Entails.of_eq hSplitAcc.symm)
  sep_apply (Entails.of_eq hSplitNew.symm)
  let Ffmt := ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full partBs ∗
    ptsTo (ab 0 + 32#64) .full (localeCatsBytes accCats) ∗ F
  have hFmt := setlocale_format_all_wp pl bc' rfl rfl hSym dqLock
    hUnlockCall hStrlenCall hMemcpyCall hcUtf8_0 curHead curNodes accCats hCatsValid
    bufBs hBufLen hBufBd Ffmt fun newBufBs hnbLen => by
      dsimp only [Ffmt]
      have hRec := reclaim_ab0_part_new (ab 0) partBs (localeCatsBytes accCats)
        hPartLen (localeCatsBytes_length accCats)
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full partBs ∗
            ptsTo (ab 0 + 32#64) .full (localeCatsBytes accCats)) ∗ _) ?_
      refine Entails.trans (sepConj_mono hRec (Entails.refl _)) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
      exact Entails.trans (AtomSep.bupd_mono (Entails.trans (by sep_perm) (hRetPost newBufBs hnbLen))) (hRetBupd _)
  dsimp only [Ffmt, fmtBaseState] at hFmt
  exact Entails.trans (by sep_perm) hFmt

private theorem setlocale_all_loop_wp (pl : LinkPlacement)
    (bc : MidBlockCtx arm64V4Arch .erased)
    (hProg : bc.prog = setlocaleProg) (hFn : bc.fn = setlocale_l2)
    (dqName dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (namePtr : BitVec 64) (name namePad : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (hNoLocpath : envLookup strBytesMuslLocpath entries = 0#64)
    (hcUtf8_0 : pl.symAddr "__c_dot_utf8" ≠ 0#64)
    (hcUtf8_neg : pl.symAddr "__c_dot_utf8" ≠ 0xffffffffffffffff#64)
    (secByte : BitVec 8)
    (hAbBd : (bc.ab 0).toNat + 80 ≤ 2 ^ 64)
    (Pmal : List (BitVec 64 × List (BitVec 8)) → SepProp)
    (initNodes : List (BitVec 64 × List (BitVec 8)))
    (F : SepProp)
    (hMemcpyCall : ∀ dst src dq dstBs srcBs, bc.ext.calls 6 3 (memcpyV4Spec dst src dq dstBs srcBs))
    (hStrchrnulCall : ∀ ptr dq s pad, bc.ext.calls 7 2 (strchrnulV4Spec ptr dq s pad))
    (hGetLocaleCall : ∀ (k : Nat), k < 6 → ∀ (valPtr : BitVec 64) (valTail : List (BitVec 8))
        (head' : BitVec 64) (nodes' : List (BitVec 64 × List (BitVec 8))),
      bc.ext.calls 2 2
        (getLocaleV4Spec pl (BitVec.ofNat 32 k) valPtr .full dqEnvPtr dqArr dqStr dqSec
          (setlocaleAllPart name k).2 valTail envp entries secByte head' nodes' Pmal))
    (hBlk16 : ∀ (partBs : List (BitVec 8)) (newHead : BitVec 64)
        (newNodes : List (BitVec 64 × List (BitVec 8))) (newCats : Fin 6 → BitVec 64),
      partBs.length = 24 →
      SetlocaleAllOutcome pl name envp entries initNodes newNodes newCats →
      LocaleCatsValid pl newNodes newCats →
      (ptsTo (bc.ab 0 + 8#64) .full partBs ∗
        ptsTo (bc.ab 0 + 32#64) .full (localeCatsBytes newCats) ∗
        cstrPaddedPtsTo namePtr dqName name namePad ∗
        localeEnvState pl dqEnvPtr dqArr dqStr dqSec envp entries secByte newHead newNodes Pmal ∗ F) ⊢
      bc.wpBlk 16 [.int .w64 (pl.symAddr "__locale_lock" &&& 0xfffffffffffff000#64)]) :
    ∀ (rem k : Nat) (hk : k + rem + 1 = 6)
      (curPtr : BitVec 64) (curS : List (BitVec 8)) (Rname : SepProp)
      (part partTail : List (BitVec 8))
      (curHead : BitVec 64) (curNodes : List (BitVec 64 × List (BitVec 8)))
      (accCats : Fin 6 → BitVec 64),
      ((cstrPaddedPtsTo curPtr dqName curS namePad ∗ Rname) ⊢ cstrPaddedPtsTo namePtr dqName name namePad) →
      (0#8 ∉ part ∧ part.length + 1 + partTail.length = 24) →
      SetlocaleAllPrefix pl name envp entries initNodes curNodes accCats k (by omega) →
      (∀ j : Fin 6, j.val < k → LocaleCatPtrValid pl curNodes (accCats j)) →
      (k = 0 → curS = name ∧ part = strBytesCDotUtf8) →
      (0 < k → curS = (setlocaleAllPart name (k - 1)).1 ∧ part = (setlocaleAllPart name (k - 1)).2) →
      allLoopState pl bc.ab dqName dqEnvPtr dqArr dqStr dqSec envp entries secByte Pmal
        curPtr curS namePad Rname part partTail curHead curNodes accCats k F ⊢
      bc.wpBlk 13
        [.int .w64 curPtr, .int .w64 (pl.symAddr "__locale_lock" &&& 0xfffffffffffff000#64),
         .int .w64 (BitVec.ofNat 64 k), .int .w64 (bc.ab 0 + 32#64 + BitVec.ofNat 64 (8 * k)),
         .int .w64 (bc.ab 0 + 8#64)] := by
  rcases bc with ⟨prog, ext, cfg, onExit, fn, ab, post, tailPost⟩
  dsimp only [MidBlockCtx.prog, MidBlockCtx.fn, MidBlockCtx.ext, MidBlockCtx.ab] at hProg hFn hAbBd hMemcpyCall hStrchrnulCall hGetLocaleCall hBlk16 ⊢
  subst hProg; subst hFn
  let bc' : MidBlockCtx arm64V4Arch .erased :=
    { prog := setlocaleProg, ext, cfg, onExit, fn := setlocale_l2, ab, post, tailPost }
  have hPartBd : (ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; have : (8#64 : BitVec 64).toNat = 8 := rfl; omega
  have hNewBd : (ab 0 + 32#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; have : (32#64 : BitVec 64).toNat = 32 := rfl; omega
  -- Strong recursion on remaining iterations `rem` (`k + rem + 1 = 6`).
  intro rem
  refine Nat.strongRecOn (motive := fun rem => ∀ (k : Nat) (hk : k + rem + 1 = 6)
      (curPtr : BitVec 64) (curS : List (BitVec 8)) (Rname : SepProp)
      (part partTail : List (BitVec 8))
      (curHead : BitVec 64) (curNodes : List (BitVec 64 × List (BitVec 8)))
      (accCats : Fin 6 → BitVec 64),
      ((cstrPaddedPtsTo curPtr dqName curS namePad ∗ Rname) ⊢ cstrPaddedPtsTo namePtr dqName name namePad) →
      (0#8 ∉ part ∧ part.length + 1 + partTail.length = 24) →
      SetlocaleAllPrefix pl name envp entries initNodes curNodes accCats k (by omega) →
      (∀ j : Fin 6, j.val < k → LocaleCatPtrValid pl curNodes (accCats j)) →
      (k = 0 → curS = name ∧ part = strBytesCDotUtf8) →
      (0 < k → curS = (setlocaleAllPart name (k - 1)).1 ∧ part = (setlocaleAllPart name (k - 1)).2) →
      allLoopState pl ab dqName dqEnvPtr dqArr dqStr dqSec envp entries secByte Pmal
        curPtr curS namePad Rname part partTail curHead curNodes accCats k F ⊢
      bc'.wpBlk 13
        [.int .w64 curPtr, .int .w64 (pl.symAddr "__locale_lock" &&& 0xfffffffffffff000#64),
         .int .w64 (BitVec.ofNat 64 k), .int .w64 (ab 0 + 32#64 + BitVec.ofNat 64 (8 * k)),
         .int .w64 (ab 0 + 8#64)]) rem
    fun rem ih k hk curPtr curS Rname part partTail curHead curNodes accCats
      hNameBack ⟨hPart0, hPartSum⟩ hPref hAccValid hk0 hkPos => ?_
  have hkLt : k < 6 := by omega
  have hStepEq : setlocalePartStep curS part = setlocaleAllPart name k := by
    cases k with
    | zero => have ⟨hs, hp⟩ := hk0 rfl; rw [hs, hp]; rfl
    | succ k' => have ⟨hs, hp⟩ := hkPos (by omega); simp only [Nat.add_sub_cancel] at hs hp; rw [hs, hp]; rfl
  -- Block 11 (`+00f8`) -> Block 12 (`+0110`) -> `hBlk16` (`rem = 0`) or `ih` (`rem = rem' + 1`).
  have hBlk11 : ∀ (nextPtr : BitVec 64) (nextS : List (BitVec 8)) (Rnext : SepProp)
      (nextPart nextPartTail : List (BitVec 8)),
      ((cstrPaddedPtsTo nextPtr dqName nextS namePad ∗ Rnext) ⊢ cstrPaddedPtsTo namePtr dqName name namePad) →
      nextS = (setlocaleAllPart name k).1 → nextPart = (setlocaleAllPart name k).2 →
      (0#8 ∉ nextPart ∧ nextPart.length + 1 + nextPartTail.length = 24) →
      allLoopState pl ab dqName dqEnvPtr dqArr dqStr dqSec envp entries secByte Pmal
        nextPtr nextS namePad Rnext nextPart nextPartTail curHead curNodes accCats k F ⊢
      bc'.wpBlk 11
        [.int .w64 nextPtr, .int .w64 (pl.symAddr "__locale_lock" &&& 0xfffffffffffff000#64),
         .int .w64 (BitVec.ofNat 64 k), .int .w64 (ab 0 + 32#64 + BitVec.ofNat 64 (8 * k)),
         .int .w64 (ab 0 + 8#64)] := by
    intro nextPtr nextS Rnext nextPart nextPartTail hNextBack hNS hNP ⟨hNP0, hNPSum⟩
    subst hNP
    dsimp only [allLoopState, localeEnvState]
    have hPackPart : ptsTo (ab 0 + 8#64) .full ((setlocaleAllPart name k).2 ++ [0#8] ++ nextPartTail) ⊢
        cstrPtsTo (ab 0 + 8#64) .full (setlocaleAllPart name k).2 nextPartTail := by
      unfold cstrPtsTo; exact pure_sepConj_intro_left ⟨hNP0, by omega⟩ (Entails.refl _)
    sep_apply hPackPart
    prog_enter; prog_pure_n 10
    prog_ext_call! (hGetLocaleCall k hkLt (ab 0 + 8#64) nextPartTail curHead curNodes) => lm
    · refine ⟨?_, ?_, rfl, hNoLocpath, hcUtf8_0, hcUtf8_neg⟩
      · dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; bv_omega
      · rw [BitVec.toNat_ofNat]; omega
    · dsimp only [W.bits] at lm
      rw [sepExists_sepConj_left]; refine sepExists_elim fun newHead => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun newNodes => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hOut => ?_
      dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hOut
      have hUnpackPart : cstrPtsTo (ab 0 + 8#64) .full (setlocaleAllPart name k).2 nextPartTail ⊢
          ptsTo (ab 0 + 8#64) .full ((setlocaleAllPart name k).2 ++ [0#8] ++ nextPartTail) := by
        unfold cstrPtsTo; exact pure_sepConj_elim_left fun _ => Entails.refl _
      sep_apply hUnpackPart
      prog_steps_block
      have hNeNeg1 : (lm + 1#64 == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; have hne := getLocaleOutcome_ne_neg1 hOut; bv_omega
      simp only [hNeNeg1, Bool.false_eq_true, ↓reduceIte]
      have hSlotBd : (ab 0 + 32#64 + BitVec.ofNat 64 (8 * k)).toNat + (48 - 8 * k) ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      sep_apply (ptsToUninit_split_8 (ab 0 + 32#64 + BitVec.ofNat 64 (8 * k)) (by omega) hSlotBd)
      prog_enter; prog_pure_n 2; prog_store; prog_steps_block
      let accCats' := updateCat accCats ⟨k, hkLt⟩ lm
      have hMergeCats : (ptsTo (ab 0 + 32#64) .full ((localeCatsBytes accCats).take (8 * k)) ∗
          ptsTo (ab 0 + 32#64 + BitVec.ofNat 64 (8 * k)) .full (leBytes64 lm)) ⊢
          ptsTo (ab 0 + 32#64) .full ((localeCatsBytes accCats').take (8 * (k + 1))) := by
        have h := ptsTo_merge_at' (ab 0 + 32#64) .full ((localeCatsBytes accCats).take (8 * k))
          (leBytes64 lm) (by simp [localeCatsBytes_length, AtomSep.Pure.leBytes64_length]; omega)
        have hl : ((localeCatsBytes accCats).take (8 * k)).length = 8 * k := by
          simp [localeCatsBytes_length]; omega
        rw [hl, localeCatsBytes_take_step accCats hkLt lm] at h; exact h
      have hNextSlot : ab 0 + 32#64 + BitVec.ofNat 64 (8 * k) + 8#64 =
          ab 0 + 32#64 + BitVec.ofNat 64 (8 * (k + 1)) := by bv_omega
      have hNextK : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k) + 1#32) =
          BitVec.ofNat 64 (k + 1) := by bv_omega
      have hNextRem : 48 - 8 * k - 8 = 48 - 8 * (k + 1) := by omega
      have hKToNat : (BitVec.ofNat 32 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
      have hOut' : GetLocaleOutcome pl (BitVec.ofNat 32 k)
          (localeNormalizeName (localeSelectRaw k (setlocaleAllPart name k).2 envp entries))
          curNodes newNodes lm := by rw [hKToNat] at hOut; exact hOut
      have hPref' := setlocaleAllPrefix_step hkLt hPref hOut'
      have hAccValid' : ∀ j : Fin 6, j.val < k + 1 → LocaleCatPtrValid pl newNodes (accCats' j) := by
        intro j hj
        by_cases hjeq : j = ⟨k, hkLt⟩
        · subst hjeq; simp only [accCats', updateCat, ↓reduceIte]; exact getLocaleOutcome_valid hOut'
        · simp only [accCats', updateCat, hjeq, ↓reduceIte]
          have hlt : j.val < k := by have hne : j.val ≠ k := fun h => hjeq (Fin.ext h); omega
          rcases hAccValid j hlt with h0 | hU | ⟨nm, hMem⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl hU)
          · exact Or.inr (Or.inr ⟨nm, getLocaleOutcome_mono hOut' _ hMem⟩)
      rw [hNextSlot, hNextRem]
      change (ptsTo (ab 0 + 32#64 + BitVec.ofNat 64 (8 * k)) .full (leBytes64 lm) ∗ _) ⊢
        (if (BitVec.truncate 32 (BitVec.ofNat 64 k) + 1#32 == 6#32) = true then
          bc'.wpBlk 16 [.int .w64 (pl.symAddr "__locale_lock" &&& 0xfffffffffffff000#64)]
        else
          bc'.wpBlk 13
            [.int .w64 nextPtr, .int .w64 (pl.symAddr "__locale_lock" &&& 0xfffffffffffff000#64),
             .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k) + 1#32)),
             .int .w64 (ab 0 + 32#64 + BitVec.ofNat 64 (8 * (k + 1))), .int .w64 (ab 0 + 8#64)])
      rw [hNextK]; sep_apply hMergeCats
      cases rem with
      | zero =>
        have hk5 : k = 5 := by omega
        subst hk5
        have hEq6 : (BitVec.truncate 32 (BitVec.ofNat 64 5) + 1#32 == 6#32) = true := by decide
        simp only [hEq6, ↓reduceIte]
        have hTake48 : (localeCatsBytes accCats').take (8 * (5 + 1)) = localeCatsBytes accCats' :=
          List.take_of_length_le (by rw [localeCatsBytes_length]; omega)
        have hUnEmpty : ptsToUninit (ab 0 + 32#64 + BitVec.ofNat 64 (8 * (5 + 1))) (48 - 8 * (5 + 1)) ⊢ emp := by
          have h0 : 48 - 8 * (5 + 1) = 0 := rfl
          rw [h0, ptsToUninit_zero]; exact Entails.refl _
        rw [hTake48]; sep_apply hNextBack; sep_apply hUnEmpty
        refine Entails.trans ?_
          (hBlk16 ((setlocaleAllPart name 5).2 ++ [0#8] ++ nextPartTail) newHead newNodes accCats'
            (by simp; omega) (setlocaleAllOutcome_of_prefix hPref') (fun j => hAccValid' j j.isLt))
        dsimp only [localeEnvState]; sep_perm
      | succ rem' =>
        have hNe6 : (BitVec.truncate 32 (BitVec.ofNat 64 k) + 1#32 == 6#32) = false := by
          rw [beq_eq_false_iff_ne]; bv_omega
        simp only [hNe6, Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans ?_
          (ih rem' (Nat.lt_succ_self _) (k + 1) (by omega) nextPtr nextS Rnext
            (setlocaleAllPart name k).2 nextPartTail newHead newNodes accCats'
            hNextBack ⟨hNP0, hNPSum⟩ hPref' hAccValid'
            (fun h => by omega) (fun _ => ⟨by simpa only [Nat.add_sub_cancel] using hNS, by simp only [Nat.add_sub_cancel]⟩))
        dsimp only [allLoopState, localeEnvState]; sep_perm
  -- Unified Block 14 -> Block 10 helper for `len ≤ 23` and `len ≤ curS.length`.
  have hBlk14 : ∀ (len : Nat) (hLe23 : len ≤ 23) (hLeS : len ≤ curS.length)
      (hCurBd : curPtr.toNat + curS.length + 1 + namePad.length ≤ 2 ^ 64),
      (∀ (nextTail : List (BitVec 8)), (curS.take len).length + 1 + nextTail.length = 24 →
        allLoopState pl ab dqName dqEnvPtr dqArr dqStr dqSec envp entries secByte Pmal
          curPtr curS namePad Rname (curS.take len) nextTail curHead curNodes accCats k F ⊢
        bc'.wpBlk 11
          [.int .w64 (if (BitVec.zeroExtend 32 ((curS ++ [0#8] ++ namePad).getD len 0#8) != 0#32) = true
              then curPtr + BitVec.ofNat 64 len + 1#64 else curPtr),
           .int .w64 (pl.symAddr "__locale_lock" &&& 0xfffffffffffff000#64),
           .int .w64 (BitVec.ofNat 64 k), .int .w64 (ab 0 + 32#64 + BitVec.ofNat 64 (8 * k)),
           .int .w64 (ab 0 + 8#64)]) →
      allLoopState pl ab dqName dqEnvPtr dqArr dqStr dqSec envp entries secByte Pmal
        curPtr curS namePad Rname part partTail curHead curNodes accCats k F ⊢
      bc'.wpBlk 14
        [.int .w64 curPtr, .int .w64 (pl.symAddr "__locale_lock" &&& 0xfffffffffffff000#64),
         .int .w64 (curPtr + BitVec.ofNat 64 len), .int .w64 (BitVec.ofNat 64 k),
         .int .w64 (ab 0 + 32#64 + BitVec.ofNat 64 (8 * k)), .int .w64 (ab 0 + 8#64),
         .int .w64 (BitVec.ofNat 64 len)] := by
    intro len hLe23 hLeS hCurBd hStep11
    dsimp only [allLoopState, localeEnvState]
    prog_steps_block; prog_enter; prog_pure_n 6
    sep_apply (cstrPadded_split_prefix curPtr dqName curS namePad len hLeS)
    rw [sepExists_sepConj_left]; refine sepExists_elim fun Rsrc => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hSrcBack => ?_
    sep_apply (ptsTo_split_at' (ab 0 + 8#64) .full (part ++ [0#8] ++ partTail) len
      (by simp; omega) (by simp; omega))
    prog_ext_call! (hMemcpyCall (ab 0 + 8#64) curPtr dqName
        ((part ++ [0#8] ++ partTail).take len) (curS.take len)) => mcRet
    · dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_take, BitVec.toNat_ofNat, List.length_append, List.length_cons, List.length_nil]; omega
      · simp only [List.length_take, BitVec.toNat_ofNat]; omega
      · simp only [BitVec.toNat_ofNat]; omega
      · simp only [BitVec.toNat_ofNat]; omega
    · rw [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
      sep_apply hSrcBack
      let pDrop := (part ++ [0#8] ++ partTail).drop len
      sep_apply (ptsTo_split_head (ab 0 + 8#64 + BitVec.ofNat 64 len) .full pDrop
        (by simp [pDrop]; omega) (by simp [pDrop]; omega))
      rw [sepExists_sepConj_left]; refine sepExists_elim fun _ => ?_
      prog_pure_n 2; prog_store
      sep_apply (ptsTo_merge_byte_mid (ab 0 + 8#64) .full (curS.take len) 0#8 (pDrop.drop 1)
        (n := len) (by simp; omega) (by simp [pDrop]; omega))
      sep_apply (cstrPadded_read_byte_at curPtr dqName curS namePad len hLeS)
      rw [sepExists_sepConj_left]; refine sepExists_elim fun Rbyte => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hByteBack => ?_
      prog_pure_n 2; prog_load; sep_apply hByteBack
      prog_pure_n 4; prog_term
      refine Entails.trans ?_ (hStep11 (pDrop.drop 1) (by simp [pDrop]; omega))
      dsimp only [allLoopState, localeEnvState]; sep_perm
  -- Step Block 13 (`__strchrnul`) and dispatch to `hBlk14` / `hBlk11`.
  dsimp only [allLoopState, localeEnvState]
  sep_apply (cstrPadded_props_extract curPtr dqName curS namePad)
  refine pure_sepConj_elim_left fun ⟨_, hCur0, _, hCurBd, hCurLt63⟩ => ?_
  prog_enter; prog_pure_n 4
  prog_ext_call! (hStrchrnulCall curPtr dqName curS namePad) => zPtr
  dsimp only [W.bits] at zPtr
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hZRet => ?_
  change zPtr = match bytesFindIdx curS 0x3b#8 with
    | some idx => curPtr + BitVec.ofNat 64 idx
    | none => curPtr + BitVec.ofNat 64 curS.length at hZRet
  prog_steps_block
  cases hFind : bytesFindIdx curS 0x3b#8 with
  | some idx =>
    rw [hFind] at hZRet
    have ⟨hIdxLt, hIdxByte, hAdv⟩ := cstrPadded_advance_semi (ptr := curPtr) (dq := dqName) (pad := namePad) hFind
    have hSub : zPtr - curPtr = BitVec.ofNat 64 idx := by rw [hZRet]; bv_omega
    rw [hSub, bv64_sgt_23_iff idx (by omega)]
    by_cases hLe23 : idx ≤ 23
    · have hGtF : decide (23 < idx) = false := decide_eq_false (by omega)
      simp only [hGtF, Bool.false_eq_true, ↓reduceIte, hZRet]
      refine Entails.trans (by dsimp only [allLoopState, localeEnvState]; sep_perm)
        (hBlk14 idx hLe23 (by omega) hCurBd fun nextTail hTailSum => ?_)
      dsimp only [allLoopState, localeEnvState]
      rw [hIdxByte]
      have hSemiNZ : (BitVec.zeroExtend 32 0x3b#8 != 0#32) = true := by decide
      have hNextPtrEq : curPtr + BitVec.ofNat 64 idx + 1#64 = curPtr + BitVec.ofNat 64 (idx + 1) := by bv_omega
      simp only [hSemiNZ, ↓reduceIte, hNextPtrEq]
      sep_apply hAdv
      rw [sepExists_sepConj_left]; refine sepExists_elim fun Radv => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hAdvBack => ?_
      refine Entails.trans ?_
        (hBlk11 (curPtr + BitVec.ofNat 64 (idx + 1)) (curS.drop (idx + 1)) (Radv ∗ Rname)
          (curS.take idx) nextTail
          (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hAdvBack (Entails.refl _)) hNameBack))
          (by rw [← hStepEq]; unfold setlocalePartStep; simp [hFind, hLe23])
          (by rw [← hStepEq]; unfold setlocalePartStep; simp [hFind, hLe23])
          ⟨fun hm => hCur0 (List.mem_of_mem_take hm), hTailSum⟩)
      dsimp only [allLoopState, localeEnvState]; sep_perm
    · have hGtT : decide (23 < idx) = true := decide_eq_true (by omega)
      simp only [hGtT, ↓reduceIte]
      refine Entails.trans ?_
        (hBlk11 curPtr curS Rname part partTail hNameBack
          (by rw [← hStepEq]; unfold setlocalePartStep; simp [hFind, hLe23])
          (by rw [← hStepEq]; unfold setlocalePartStep; simp [hFind, hLe23]) ⟨hPart0, hPartSum⟩)
      dsimp only [allLoopState, localeEnvState]; sep_perm
  | none =>
    rw [hFind] at hZRet
    have hSub : zPtr - curPtr = BitVec.ofNat 64 curS.length := by rw [hZRet]; bv_omega
    rw [hSub, bv64_sgt_23_iff curS.length (by omega)]
    by_cases hLe23 : curS.length ≤ 23
    · have hGtF : decide (23 < curS.length) = false := decide_eq_false (by omega)
      simp only [hGtF, Bool.false_eq_true, ↓reduceIte, hZRet]
      have hNulByte : (curS ++ [0#8] ++ namePad).getD curS.length 0#8 = 0#8 := by
        rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]; simp
      refine Entails.trans (by dsimp only [allLoopState, localeEnvState]; sep_perm)
        (hBlk14 curS.length hLe23 (Nat.le_refl _) hCurBd fun nextTail hTailSum => ?_)
      rw [List.take_length] at hTailSum ⊢; rw [hNulByte]
      have hNulZ : (BitVec.zeroExtend 32 0#8 != 0#32) = false := by decide
      simp only [hNulZ, Bool.false_eq_true, ↓reduceIte]
      exact Entails.trans (by sep_perm)
        (hBlk11 curPtr curS Rname curS nextTail hNameBack
          (by rw [← hStepEq]; unfold setlocalePartStep; simp [hFind, hLe23])
          (by rw [← hStepEq]; unfold setlocalePartStep; simp [hFind, hLe23]) ⟨hCur0, hTailSum⟩)
    · have hGtT : decide (23 < curS.length) = true := decide_eq_true (by omega)
      simp only [hGtT, ↓reduceIte]
      refine Entails.trans ?_
        (hBlk11 curPtr curS Rname part partTail hNameBack
          (by rw [← hStepEq]; unfold setlocalePartStep; simp [hFind, hLe23])
          (by rw [← hStepEq]; unfold setlocalePartStep; simp [hFind, hLe23]) ⟨hPart0, hPartSum⟩)
      dsimp only [allLoopState, localeEnvState]; sep_perm

/-! ## 6. Top-Level `setlocale` Atom Proof & Public Interface Constructor -/

private theorem setlocale_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : LocaleSetPlacement pl)
    (hLock : ∀ dqLibc, AbiCallOk onExit (pl.symAddr "__lock") ctxDeps (lockNoopSpec (pl.symAddr "__libc") dqLibc))
    (hUnlock : ∀ dqLock, AbiCallOk onExit (pl.symAddr "__unlock") ctxDeps (unlockNoopSpec dqLock))
    (hStrlen : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "strlen") ctxDeps (strlenPaddedSpec ptr dq s pad))
    (hMemcpy : ∀ dq dstBs srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctxDeps (memcpySpec dq dstBs srcBs))
    (hStrchrnul : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "__strchrnul") ctxDeps (strchrnulSpec ptr dq s pad))
    (cat : BitVec 32) (namePtr : BitVec 64)
    (hGetLocale : namePtr ≠ 0#64 → LocaleSetGetLocaleHyp onExit pl ctxDeps)
    (dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (name namePad : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (secByte : BitVec 8) (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (cats : Fin 6 → BitVec 64) (bufBs : List (BitVec 8))
    (malStk : Nat) (Pmal : List (BitVec 64 × List (BitVec 8)) → SepProp)
    (hMalloc48 : SetlocaleMalloc48Hyp onExit pl ctxDeps cat namePtr name envp entries malStk Pmal) :
    AbiCallOk onExit (pl.symAddr "setlocale") (localeSetCodeCtx pl ∗ ctxDeps)
      (setlocaleSpec pl cat namePtr dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec
        name namePad envp entries secByte head nodes cats bufBs malStk Pmal) := by
  have hSymEntry : pl.symAddr "setlocale" =
      (setlocaleExt pl cat namePtr dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec name envp entries secByte Pmal).symAddr 10 :=
    hPl.1
  rw [hSymEntry]
  let ext := setlocaleExt pl cat namePtr dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec name envp entries secByte Pmal
  have hLinked := setlocaleProgLinked onExit pl hPl hLock hUnlock hStrlen hMemcpy hStrchrnul
    cat namePtr hGetLocale dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec name envp entries secByte malStk Pmal hMalloc48
  have hCc0 : ext.callConvs.lookup 0 = some (aapcs64CallConv 2 1 0 0 false) := by
    change setlocale_ccTable.lookup 0 = _; decide
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    ⌜(xs.getD 0 0#64).truncate 32 = cat ∧ xs.getD 1 0#64 = namePtr ∧
      (namePtr ≠ 0#64 → envLookup strBytesMuslLocpath entries = 0#64) ∧
      pl.symAddr "__c_dot_utf8" ≠ 0#64 ∧ pl.symAddr "__c_dot_utf8" ≠ 0xffffffffffffffff#64 ∧
      LocaleCatsValid pl nodes cats ∧ bufBs.length = 144 ∧ (setlocaleBufAddr pl).toNat + 144 ≤ 2 ^ 64⌝ ∗
    setlocaleBody pl namePtr dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec
      name namePad envp entries secByte head nodes cats bufBs Pmal
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs =>
    sepExists fun newHead => sepExists fun newNodes =>
    sepExists fun newCats => sepExists fun newBufBs =>
      ⌜SetlocaleOutcome pl cat namePtr name envp entries nodes newNodes cats newCats (rs.getD 0 0#64) ∧
        LocaleCatsValid pl newNodes newCats ∧ newBufBs.length = 144⌝ ∗
      setlocaleBody pl namePtr dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec
        name namePad envp entries secByte newHead newNodes newCats newBufBs Pmal
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) hLinked hCc0 (Nat.le_refl _) preFn postFn
    (fun rb => by
      simp only [setlocaleSpec, preFn, setlocaleBody, localeEnvState, aapcs64GprVals,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      rw [muslLocaleStructPtsTo_eq_catsBytes]; sep_perm)
    (fun _ rb' => by
      simp only [setlocaleSpec, postFn, setlocaleBody, localeEnvState, aapcs64GprVals,
        List.getD, List.getElem?_cons_zero, Option.getD_some]
      refine sepExists_mono fun _ => sepExists_mono fun _ => sepExists_mono fun _ => sepExists_mono fun _ => ?_
      rw [muslLocaleStructPtsTo_eq_catsBytes]; sep_perm)
    fun xs hLen => ?_
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hLen
  dsimp only [preFn, setlocaleBody, localeEnvState, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map]
  have hDropCtx : (localeSetCodeCtx pl ∗ ctxDeps) ⊢ localeSetRodataCtx pl := by
    unfold localeSetCodeCtx; exact Entails.trans (sepConj_elim_left _ _) (sepConj_elim_right _ _)
  refine Entails.trans (sepConj_mono hDropCtx (Entails.refl _)) ?_
  rw [sepConj_comm (localeSetRodataCtx pl), sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hcat0, hname1, hNoLocpath, hcUtf8_0, hcUtf8_neg, hCatsValid, hBufLen, hBufBd⟩ => ?_
  subst x1
  prog_inline; intro ab _
  have hUnpackAlloca : midAllocaRes inferInstance setlocale_l2.allocas ab ⊢
      ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 80 := by
    change (⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 80 ∗ emp) ⊢ _
    exact Entails.of_eq (by sep_perm)
  sep_apply hUnpackAlloca
  refine pure_sepConj_elim_left fun hAbBd => ?_
  let retPost : List Val → SepProp := fun rets =>
    |==> (midAllocaRes inferInstance setlocale_l2.allocas ab ∗ matchGprList 1 rets (postFn [x0, namePtr]))
  let bc : MidBlockCtx arm64V4Arch .erased :=
    { prog := setlocaleProg, ext := ext, cfg := { tlsBase := 0#64 }, onExit := fun o _ => onExit o,
      fn := setlocale_l2, ab := ab, post := retPost }
  have hProgSym : ∀ s : SymId,
      (progArch arm64V4Arch .erased bc.prog bc.ext bc.cfg bc.onExit).symAddr bc.ext s =
        setlocaleSymAddr pl s := fun _ => rfl
  have hLockCall : ext.calls 1 1 (lockV4Spec pl dqLibc3) := Or.inl ⟨rfl, rfl, rfl⟩
  have hUnlockCall : ext.calls 5 1 (unlockV4Spec pl dqLock) := Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  have hStrlenCall : ∀ ptr dq s pad, ext.calls 9 4 (strlenV4Spec ptr dq s pad) :=
    fun ptr dq s pad => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ptr, dq, s, pad, rfl⟩))
  have hMemcpyCall : ∀ dst src dq dstBs srcBs, ext.calls 6 3 (memcpyV4Spec dst src dq dstBs srcBs) :=
    fun dst src dq dstBs srcBs => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dst, src, dq, dstBs, srcBs, rfl⟩)))
  have hStrchrnulCall : ∀ ptr dq s pad, ext.calls 7 2 (strchrnulV4Spec ptr dq s pad) :=
    fun ptr dq s pad => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ptr, dq, s, pad, rfl⟩))))
  have hPackPost : ∀ (retVal newHead : BitVec 64)
      (newNodes : List (BitVec 64 × List (BitVec 8)))
      (newCats : Fin 6 → BitVec 64) (newBufBs : List (BitVec 8)),
      SetlocaleOutcome pl cat namePtr name envp entries nodes newNodes cats newCats retVal →
      LocaleCatsValid pl newNodes newCats → newBufBs.length = 144 →
      (localeSetRodataCtx pl ∗ ptsToUninit (ab 0) 80 ∗
        setlocaleBody pl namePtr dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec
          name namePad envp entries secByte newHead newNodes newCats newBufBs Pmal) ⊢
      retPost [.int .w64 retVal] := by
    intro retVal newHead newNodes newCats newBufBs hOut hVal' hBL'
    dsimp only [retPost, matchGprList, postFn, List.getD, List.getElem?_cons_zero, Option.getD_some]
    refine Entails.trans ?_ (bupd_intro _)
    have hPackAb : ptsToUninit (ab 0) 80 ⊢ midAllocaRes inferInstance setlocale_l2.allocas ab := by
      change ptsToUninit (ab 0) 80 ⊢ (⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 80 ∗ emp)
      exact pure_sepConj_intro_left hAbBd (by sep_perm)
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0) 80 ∗ _) ?_
    refine sepConj_mono hPackAb ?_
    refine Entails.trans ?_ (sepExists_intro _ newHead)
    refine Entails.trans ?_ (sepExists_intro _ newNodes)
    refine Entails.trans ?_ (sepExists_intro _ newCats)
    refine Entails.trans ?_ (sepExists_intro _ newBufBs)
    exact pure_sepConj_intro_left ⟨hOut, hVal', hBL'⟩ (by sep_perm)
  change _ ⊢ bc.wpFn [.int .w64 x0, .int .w64 namePtr]
  -- Shared Block 5 (`+0064`): select `"C"` vs `lm + 16`, unlock `__locale_lock`, return via Block 6.
  have hBlk5 : ∀ (lm newHead : BitVec 64)
      (newNodes : List (BitVec 64 × List (BitVec 8))) (newCats : Fin 6 → BitVec 64),
      SetlocaleOutcome pl cat namePtr name envp entries nodes newNodes cats newCats
        (localeCatNamePtr (setlocaleCStrAddr pl) lm) →
      LocaleCatsValid pl newNodes newCats →
      (localeSetRodataCtx pl ∗ ptsToUninit (ab 0) 80 ∗
        setlocaleBody pl namePtr dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec
          name namePad envp entries secByte newHead newNodes newCats bufBs Pmal) ⊢
      bc.wpBlk 5 [.int .w64 lm, .int .w64 (pl.symAddr "__locale_lock" &&& 0xfffffffffffff000#64)] := by
    intro lm newHead newNodes newCats hOut hVal'
    dsimp only [setlocaleBody, localeEnvState]
    prog_enter; prog_pure_n 15
    simp only [hProgSym, setlocaleSymAddr, bv64_page_add_lo12]
    prog_ext_call! hUnlockCall => _
    prog_steps_block
    have hNmEq : (if (lm == 0#64) = true then setlocaleCStrAddr pl else lm + 16#64) =
        localeCatNamePtr (setlocaleCStrAddr pl) lm := by
      unfold localeCatNamePtr; by_cases h0 : lm = 0#64 <;> simp [h0]
    rw [hNmEq]
    refine Entails.trans ?_ (hPackPost _ newHead newNodes newCats bufBs hOut hVal' hBufLen)
    dsimp only [setlocaleBody, localeEnvState, ptsToU32]; sep_perm
  -- Block 0 (`+0000`): check `cat > 6`.
  prog_steps_block; rw [hcat0]
  by_cases hGt : 6 < cat.toNat
  · have hUlt : BitVec.ult 6#32 cat = true := by rw [BitVec.ult, decide_eq_true_eq]; exact hGt
    simp only [hUlt, ↓reduceIte]; prog_steps_block
    refine Entails.trans ?_
      (hPackPost 0#64 head nodes cats bufBs (by unfold SetlocaleOutcome; simp [hGt]) hCatsValid hBufLen)
    dsimp only [setlocaleBody, localeEnvState]; sep_perm
  · have hUlt : BitVec.ult 6#32 cat = false := by rw [BitVec.ult, decide_eq_false_iff_not]; exact hGt
    simp only [hUlt, Bool.false_eq_true, ↓reduceIte]
    -- Block 1 (`+0018`): call `__lock`, check `cat == 6`.
    prog_enter; prog_pure_n 15; simp only [hProgSym, setlocaleSymAddr]
    prog_ext_call! hLockCall => _
    prog_steps_block; rw [hcat0]
    by_cases hEq6 : cat.toNat = 6
    · have hCatEq : (cat == 6#32) = true := by rw [beq_iff_eq]; exact BitVec.eq_of_toNat_eq hEq6
      simp only [hCatEq, ↓reduceIte]
      -- Block 7 (`+0094`): `cat = 6` (`LC_ALL`), check `namePtr == 0`.
      prog_steps_block
      by_cases hName0 : namePtr = 0#64
      · -- `cat = 6, name = NULL`: Block 9 -> Block 17 (`setlocale_format_all_wp`).
        simp only [hName0, beq_self_eq_true, ↓reduceIte]
        prog_steps_block; simp only [hProgSym, setlocaleSymAddr]
        let Fq := ptsToUninit (ab 0) 80 ∗ ptsTo (pl.symAddr "__libc" + 3#64) dqLibc3 [0#8] ∗
          ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
          (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
          ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
          ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗ Pmal nodes
        have hOut : SetlocaleOutcome pl cat namePtr name envp entries nodes nodes cats cats
            (setlocaleAllRetPtr (setlocaleCStrAddr pl) (setlocaleBufAddr pl) cats) := by
          rw [hName0]; unfold SetlocaleOutcome; simp [hEq6]
        have hFmt := setlocale_format_all_wp pl bc rfl rfl rfl dqLock
          hUnlockCall hStrlenCall hMemcpyCall hcUtf8_0 head nodes cats hCatsValid
          bufBs hBufLen hBufBd Fq fun newBufBs hnbLen => by
            dsimp only [Fq, fmtBaseState]
            refine Entails.trans ?_ (hPackPost _ head nodes cats newBufBs hOut hCatsValid hnbLen)
            dsimp only [setlocaleBody, localeEnvState]; simp only [hName0, ↓reduceIte]; sep_perm
        exact Entails.trans (by dsimp only [Fq, fmtBaseState]; sep_perm) hFmt
      · -- `cat = 6, name ≠ NULL`: Block 8 -> `setlocale_all_loop_wp` -> `setlocale_blk16_wp`.
        have hNameF : (namePtr == 0#64) = false := beq_eq_false_iff_ne.mpr hName0
        simp only [hNameF, Bool.false_eq_true, ↓reduceIte, hName0]
        prog_alloca_split (ab 0) into [8, 8, 16, 48]
        prog_steps_block
        have hMergePart : (ptsTo (ab 0 + 8#64) .full (leBytes64 0x00382d4654552e43#64) ∗
            ptsTo (ab 0 + 16#64) .full (Arm64.leBytes128 0#128)) ⊢
            ptsTo (ab 0 + 8#64) .full (strBytesCDotUtf8 ++ [0#8] ++ List.replicate 16 0#8) := by
          have h := ptsTo_merge_at' (ab 0 + 8#64) .full (leBytes64 0x00382d4654552e43#64)
            (Arm64.leBytes128 0#128) (by decide)
          have ha : ab 0 + 8#64 + BitVec.ofNat 64 (leBytes64 0x00382d4654552e43#64).length =
              ab 0 + 16#64 := by simp [AtomSep.Pure.leBytes64_length]
          rw [ha, part_init_bytes] at h; exact h
        sep_apply hMergePart
        have hEmptyTake : (emp : SepProp) ⊢ ptsTo (ab 0 + 32#64) .full ((localeCatsBytes cats).take (8 * 0)) := by
          simp only [Nat.mul_zero, List.take_zero, ptsTo_nil]; exact Entails.refl _
        have hGetCallAll : ∀ (k : Nat), k < 6 → ∀ (valPtr : BitVec 64) (valTail : List (BitVec 8))
            (head' : BitVec 64) (nodes' : List (BitVec 64 × List (BitVec 8))),
            ext.calls 2 2
              (getLocaleV4Spec pl (BitVec.ofNat 32 k) valPtr .full dqEnvPtr dqArr dqStr dqSec
                (setlocaleAllPart name k).2 valTail envp entries secByte head' nodes' Pmal) := by
          intro k hk valPtr valTail head' nodes'
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨rfl, rfl, BitVec.ofNat 32 k, valPtr, .full, (setlocaleAllPart name k).2, valTail,
              head', nodes', hName0, Or.inl ⟨hEq6, ?_, ?_⟩, rfl⟩))))
          · rw [BitVec.toNat_ofNat]; omega
          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        -- Note: `Fall'` keeps `localeCachePtsTo head nodes` out because `localeEnvState` already owns it.
        let Fall' := localeSetRodataCtx pl ∗ ptsToUninit (ab 0) 8 ∗
          ptsTo (pl.symAddr "__libc" + 3#64) dqLibc3 [0#8] ∗
          ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32 ∗
          ptsTo (pl.symAddr "__libc" + 0x38#64) .full (localeCatsBytes cats) ∗
          ptsTo (setlocaleBufAddr pl) .full bufBs
        have hLoop := setlocale_all_loop_wp pl bc rfl rfl dqName dqEnvPtr dqArr dqStr dqSec
          namePtr name namePad envp entries (hNoLocpath hName0) hcUtf8_0 hcUtf8_neg secByte hAbBd
          Pmal nodes Fall' hMemcpyCall hStrchrnulCall hGetCallAll
          (fun partBs newHead newNodes newCats hPartLen hAllOut hCatsVal' => by
            dsimp only [Fall']
            let F16 := cstrPaddedPtsTo namePtr dqName name namePad ∗
              ptsTo (pl.symAddr "__libc" + 3#64) dqLibc3 [0#8] ∗
              ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
              (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
              ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
              ptsTo (localeCacheHeadAddr pl) .full (leBytes64 newHead) ∗ Pmal newNodes
            have hOut : SetlocaleOutcome pl cat namePtr name envp entries nodes newNodes cats newCats
                (setlocaleAllRetPtr (setlocaleCStrAddr pl) (setlocaleBufAddr pl) newCats) := by
              unfold SetlocaleOutcome; simp [hEq6, hName0, hAllOut]
            have h16 := setlocale_blk16_wp pl bc rfl rfl rfl dqLock
              hUnlockCall hStrlenCall hMemcpyCall hcUtf8_0 cats newCats newHead newNodes hCatsVal'
              partBs bufBs hPartLen hBufLen hBufBd F16
              (fun newBufBs hnbLen => by
                dsimp only [F16, fmtBaseState]
                refine Entails.trans ?_ (hPackPost _ newHead newNodes newCats newBufBs hOut hCatsVal' hnbLen)
                dsimp only [setlocaleBody, localeEnvState]; simp only [hName0, ↓reduceIte]; sep_perm)
              (fun _ => AtomSep.Entails.of_eq (AtomSep.bupd_trans _))
            exact Entails.trans (by dsimp only [F16, fmtBaseState, localeEnvState]; sep_perm) h16)
          5 0 rfl namePtr name emp strBytesCDotUtf8 (List.replicate 16 0#8) head nodes cats
          (by sep_perm) ⟨by decide, by decide⟩ (setlocaleAllPrefix_zero pl name envp entries nodes cats)
          (fun _ hj => by omega) (fun _ => ⟨rfl, rfl⟩) (fun h => by omega)
        dsimp only [allLoopState, localeEnvState, Fall'] at hLoop
        simp only [Nat.mul_zero, Nat.sub_zero, BitVec.add_zero] at hLoop hEmptyTake
        refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) ?_
        refine Entails.trans (sepConj_mono hEmptyTake (Entails.refl _)) ?_
        exact Entails.trans (by sep_perm) hLoop
    · -- `cat < 6`: Block 2 (`+003c`), check `namePtr == 0`.
      have hCatLt6 : cat.toNat < 6 := by omega
      have hCatNe : (cat == 6#32) = false := by
        rw [beq_eq_false_iff_ne]; intro h; apply hEq6; rw [h]; rfl
      simp only [hCatNe, Bool.false_eq_true, ↓reduceIte]
      let idx : Fin 6 := ⟨cat.toNat, hCatLt6⟩
      have hSlotAddr : pl.symAddr "__libc" + BitVec.ofNat 64 (8 * cat.toNat) + 0x38#64 =
          pl.symAddr "__libc" + 0x38#64 + BitVec.ofNat 64 (8 * idx.val) := by simp only [idx]; bv_omega
      prog_steps_block
      by_cases hName0 : namePtr = 0#64
      · -- `cat < 6, name = NULL`: Block 21 (`+0238`) -> Block 5 (`hBlk5`).
        simp only [hName0, beq_self_eq_true, ↓reduceIte]
        sep_apply (localeCats_focus_slot (pl.symAddr "__libc" + 0x38#64) .full cats idx)
        rw [sepExists_sepConj_left]; refine sepExists_elim fun Rcat => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hCatRead, _⟩ => ?_
        prog_enter; prog_pure_n 8; simp only [hProgSym, setlocaleSymAddr]
        rw [sxtw_lsl3_eq cat hCatLt6, hSlotAddr]
        prog_load; sep_apply hCatRead; prog_term; prog_term
        have hOut : SetlocaleOutcome pl cat namePtr name envp entries nodes nodes cats cats
            (localeCatNamePtr (setlocaleCStrAddr pl) (cats idx)) := by
          rw [hName0]; unfold SetlocaleOutcome; simp [hGt, hEq6, idx]
        refine Entails.trans ?_ (hBlk5 (cats idx) head nodes cats hOut hCatsValid)
        dsimp only [setlocaleBody, localeEnvState]; simp only [hName0, ↓reduceIte, emp_sepConj]; sep_perm
      · -- `cat < 6, name ≠ NULL`: Block 3 (`+0040`) -> Block 4 (`+0054`) -> Block 5 (`hBlk5`).
        have hNameF : (namePtr == 0#64) = false := beq_eq_false_iff_ne.mpr hName0
        simp only [hNameF, Bool.false_eq_true, ↓reduceIte, hName0]
        sep_apply (cstrPadded_props_extract namePtr dqName name namePad)
        refine pure_sepConj_elim_left fun ⟨hnp0, _, hpad7, _, _⟩ => ?_
        sep_apply (cstrPadded_to_cstr namePtr dqName name namePad)
        prog_enter; prog_pure_n 6
        have hGetCall1 : ext.calls 2 2
            (getLocaleV4Spec pl cat namePtr dqName dqEnvPtr dqArr dqStr dqSec
              name namePad envp entries secByte head nodes Pmal) :=
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨rfl, rfl, cat, namePtr, dqName, name, namePad, head, nodes, hName0,
              Or.inr ⟨hCatLt6, rfl, rfl⟩, rfl⟩))))
        prog_ext_call! hGetCall1 => lm
        · exact ⟨trunc32_zext64 cat, hCatLt6, rfl, hNoLocpath hName0, hcUtf8_0, hcUtf8_neg⟩
        · dsimp only [W.bits] at lm
          rw [sepExists_sepConj_left]; refine sepExists_elim fun newHead => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun newNodes => ?_
          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hOutGet => ?_
          dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hOutGet
          sep_apply (cstr_to_cstrPadded namePtr dqName name namePad hnp0 hpad7)
          prog_steps_block
          have hNeNeg1 : (lm + 1#64 == 0#64) = false := by
            rw [beq_eq_false_iff_ne]; have hne := getLocaleOutcome_ne_neg1 hOutGet; bv_omega
          simp only [hNeNeg1, Bool.false_eq_true, ↓reduceIte]
          -- Block 4 (`+0054`): store `lm` at `__libc + 0x38 + 8 * cat`.
          sep_apply (localeCats_focus_slot (pl.symAddr "__libc" + 0x38#64) .full cats idx)
          rw [sepExists_sepConj_left]; refine sepExists_elim fun Rcat => ?_
          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hCatWrite⟩ => ?_
          prog_enter; prog_pure_n 8; simp only [hProgSym, setlocaleSymAddr]
          rw [sxtw_lsl3_eq cat hCatLt6, hSlotAddr]
          prog_store; sep_apply (hCatWrite lm); prog_term; prog_term
          let newCats := updateCat cats idx lm
          have hOut : SetlocaleOutcome pl cat namePtr name envp entries nodes newNodes cats newCats
              (localeCatNamePtr (setlocaleCStrAddr pl) lm) := by
            unfold SetlocaleOutcome; simp [hGt, hEq6, hName0]; exact ⟨lm, hOutGet, rfl, rfl⟩
          have hVal' : LocaleCatsValid pl newNodes newCats :=
            localeCatsValid_update (localeCatsValid_mono (getLocaleOutcome_mono hOutGet) hCatsValid)
              idx (getLocaleOutcome_valid hOutGet)
          refine Entails.trans ?_ (hBlk5 lm newHead newNodes newCats hOut hVal')
          dsimp only [setlocaleBody, localeEnvState]; simp only [hName0, ↓reduceIte]; sep_perm

public def mkLocaleSetIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : LocaleSetPlacement pl)
    (hLock : ∀ dqLibc, AbiCallOk onExit (pl.symAddr "__lock") ctxDeps (lockNoopSpec (pl.symAddr "__libc") dqLibc))
    (hUnlock : ∀ dqLock, AbiCallOk onExit (pl.symAddr "__unlock") ctxDeps (unlockNoopSpec dqLock))
    (hStrlen : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "strlen") ctxDeps (strlenPaddedSpec ptr dq s pad))
    (hMemcpy : ∀ dq dstBs srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctxDeps (memcpySpec dq dstBs srcBs))
    (hStrchrnul : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "__strchrnul") ctxDeps (strchrnulSpec ptr dq s pad))
    (hGetLocale : LocaleSetGetLocaleHyp onExit pl ctxDeps) :
    LocaleSetIface onExit pl where
  ctx := localeSetCodeCtx pl ∗ ctxDeps
  ctx_persistent := inferInstance
  setlocale := fun cat namePtr dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec
      name namePad envp entries secByte head nodes cats bufBs malStk Pmal hMalloc48 =>
    setlocale_atom_ok onExit pl hPl hLock hUnlock hStrlen hMemcpy hStrchrnul cat namePtr
      (fun _ => hGetLocale) dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec name namePad
      envp entries secByte head nodes cats bufBs malStk Pmal hMalloc48

/-- Standalone `setlocale(cat, NULL)` query proof: never invokes `__get_locale` or `__libc_malloc`,
    so `localeGetCodeCtx` is not needed in the context. -/
@[fn_spec "setlocale"]
public theorem setlocale_query_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : LocaleSetPlacement pl)
    (hLock : ∀ dqLibc, AbiCallOk onExit (pl.symAddr "__lock") ctxDeps (lockNoopSpec (pl.symAddr "__libc") dqLibc))
    (hUnlock : ∀ dqLock, AbiCallOk onExit (pl.symAddr "__unlock") ctxDeps (unlockNoopSpec dqLock))
    (hStrlen : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "strlen") ctxDeps (strlenPaddedSpec ptr dq s pad))
    (hMemcpy : ∀ dq dstBs srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctxDeps (memcpySpec dq dstBs srcBs))
    (hStrchrnul : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "__strchrnul") ctxDeps (strchrnulSpec ptr dq s pad))
    (cat : BitVec 32)
    (dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (name namePad : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (secByte : BitVec 8) (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (cats : Fin 6 → BitVec 64) (bufBs : List (BitVec 8))
    (malStk : Nat) (Pmal : List (BitVec 64 × List (BitVec 8)) → SepProp) :
    AbiCallOk onExit (pl.symAddr "setlocale") (localeSetCodeCtx pl ∗ ctxDeps)
      (setlocaleSpec pl cat 0#64 dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec
        name namePad envp entries secByte head nodes cats bufBs malStk Pmal) :=
  setlocale_atom_ok onExit pl hPl hLock hUnlock hStrlen hMemcpy hStrchrnul cat 0#64
    (fun h => absurd rfl h) dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec name namePad
    envp entries secByte head nodes cats bufBs malStk Pmal (fun _ _ h => absurd rfl h.1)

public theorem mkLocaleSetIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : LocaleSetPlacement pl)
    (hLock : ∀ dqLibc, AbiCallOk onExit (pl.symAddr "__lock") ctxDeps (lockNoopSpec (pl.symAddr "__libc") dqLibc))
    (hUnlock : ∀ dqLock, AbiCallOk onExit (pl.symAddr "__unlock") ctxDeps (unlockNoopSpec dqLock))
    (hStrlen : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "strlen") ctxDeps (strlenPaddedSpec ptr dq s pad))
    (hMemcpy : ∀ dq dstBs srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctxDeps (memcpySpec dq dstBs srcBs))
    (hStrchrnul : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "__strchrnul") ctxDeps (strchrnulSpec ptr dq s pad))
    (hGetLocale : LocaleSetGetLocaleHyp onExit pl ctxDeps) :
    (mkLocaleSetIface onExit pl hPl hLock hUnlock hStrlen hMemcpy hStrchrnul hGetLocale).ctx =
      localeSetCodeCtx pl ∗ ctxDeps := by rfl

@[fn_spec "setlocale"]
public theorem setlocale_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : LocaleSetPlacement pl)
    (hLock : ∀ dqLibc, AbiCallOk onExit (pl.symAddr "__lock") ctxDeps (lockNoopSpec (pl.symAddr "__libc") dqLibc))
    (hUnlock : ∀ dqLock, AbiCallOk onExit (pl.symAddr "__unlock") ctxDeps (unlockNoopSpec dqLock))
    (hStrlen : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "strlen") ctxDeps (strlenPaddedSpec ptr dq s pad))
    (hMemcpy : ∀ dq dstBs srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctxDeps (memcpySpec dq dstBs srcBs))
    (hStrchrnul : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "__strchrnul") ctxDeps (strchrnulSpec ptr dq s pad))
    (hGetLocale : LocaleSetGetLocaleHyp onExit pl ctxDeps)
    (cat : BitVec 32) (namePtr : BitVec 64)
    (dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (name namePad : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (secByte : BitVec 8) (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (cats : Fin 6 → BitVec 64) (bufBs : List (BitVec 8))
    (malStk : Nat) (Pmal : List (BitVec 64 × List (BitVec 8)) → SepProp)
    (hMalloc48 : ∀ (curNodes : List (BitVec 64 × List (BitVec 8))) (norm : List (BitVec 8)),
      namePtr ≠ 0#64 ∧
        ((cat.toNat = 6 ∧
            ∃ k, k < 6 ∧ norm = localeNormalizeName (localeSelectRaw k (setlocaleAllPart name k).2 envp entries)) ∨
          cat.toNat < 6 ∧ norm = localeNormalizeName (localeSelectRaw cat.toNat name envp entries)) ∧
        norm ≠ strBytesC ∧ norm ≠ strBytesPosix ∧ norm ≠ strBytesCDotUtf8 ∧
        localeCacheFind norm curNodes = none →
      AbiCallOk onExit (pl.symAddr "__libc_malloc") (localeSetCodeCtx pl ∗ ctxDeps)
        (localeMalloc48Spec malStk (Pmal curNodes)
          (fun mRes => Pmal (if mRes = 0#64 then curNodes else (mRes, norm) :: curNodes)))) :
    AbiCallOk onExit (pl.symAddr "setlocale") (localeSetCodeCtx pl ∗ ctxDeps)
      (setlocaleSpec pl cat namePtr dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec
        name namePad envp entries secByte head nodes cats bufBs malStk Pmal) :=
  setlocale_atom_ok onExit pl hPl hLock hUnlock hStrlen hMemcpy hStrchrnul cat namePtr
    (fun _ => hGetLocale) dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec name namePad
    envp entries secByte head nodes cats bufBs malStk Pmal hMalloc48

end VerifiedLibraries.MuslRust
