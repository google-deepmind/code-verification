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
public import VerifiedLibraries.MuslRust.Proofs.Locale.LocaleEnv
public import VerifiedLibraries.MuslRust.Proofs.Locale.LocaleGetPure

public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import ProofLib.Core.Pure.Bytes
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Generated.GetLocaleDecomp

/-!
# Musl `__get_locale` Machine Proof (`LocaleGet`)

Placement-generic AtomSep `AbiCallOk` proof on **ProofLib V5 Tier 0 (`MidProg`)** for
`musl 1.2.5`'s `__get_locale(int cat, const char *val)` (`193` insns, `0x170` B frame,
`0` live allocas with cold `MUSL_LOCPATH` branch `+0x190` pruned as dead) for all categories
`cat < 6` whenever `MUSL_LOCPATH` is unset.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ABI AtomSep.ObjLink
open AtomSep.ABI.V2 ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust.Generated.GetLocaleDecomp

/-! ## 1. Public Context, Contract, & Placement -/

public section

/-- Address of musl's static `loc_head` cache pointer (`loc_head_4881Atom`). -/
@[expose] def localeCacheHeadAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr loc_head_4881Atom.id

/-- Persistent `.rodata` string tables for `__get_locale`. -/
@[expose] def localeGetRodataCtx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded get_locale_str1_8_off0Atom pl ∗
  RODataAtomLoaded get_locale_str1_8_off18Atom pl ∗
  (sepExists fun hdr : List (BitVec 8) =>
    ⌜hdr.length = 16⌝ ∗ ptsTo (pl.symAddr "__c_dot_utf8") .discarded hdr) ∗
  (sepExists fun padAll : List (BitVec 8) =>
    cstrPaddedPtsTo (pl.atomAddr get_locale_str1_8_off8Atom.id) .discarded strBytesLCAll padAll) ∗
  (sepExists fun padLang : List (BitVec 8) =>
    cstrPaddedPtsTo (pl.atomAddr get_locale_str1_8_off10Atom.id) .discarded strBytesLang padLang) ∗
  (sepExists fun padLoc : List (BitVec 8) =>
    cstrPaddedPtsTo (pl.atomAddr get_locale_str1_8_off20Atom.id) .discarded strBytesMuslLocpath padLoc) ∗
  (sepExists fun pad0 : List (BitVec 8) =>
    cstrPaddedPtsTo (pl.atomAddr envvarsAtom.id + 0#64) .discarded (localeEnvVarName 0) pad0) ∗
  (sepExists fun pad1 : List (BitVec 8) =>
    cstrPaddedPtsTo (pl.atomAddr envvarsAtom.id + 12#64) .discarded (localeEnvVarName 1) pad1) ∗
  (sepExists fun pad2 : List (BitVec 8) =>
    cstrPaddedPtsTo (pl.atomAddr envvarsAtom.id + 24#64) .discarded (localeEnvVarName 2) pad2) ∗
  (sepExists fun pad3 : List (BitVec 8) =>
    cstrPaddedPtsTo (pl.atomAddr envvarsAtom.id + 36#64) .discarded (localeEnvVarName 3) pad3) ∗
  (sepExists fun pad4 : List (BitVec 8) =>
    cstrPaddedPtsTo (pl.atomAddr envvarsAtom.id + 48#64) .discarded (localeEnvVarName 4) pad4) ∗
  (sepExists fun pad5 : List (BitVec 8) =>
    cstrPaddedPtsTo (pl.atomAddr envvarsAtom.id + 60#64) .discarded (localeEnvVarName 5) pad5)

instance instSepPersistentLocaleGetRodataCtx (pl : LinkPlacement) :
    SepPersistent (localeGetRodataCtx pl) := by
  unfold localeGetRodataCtx; infer_instance

/-- Persistent code + rodata context for `__get_locale`. -/
@[expose] def localeGetCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded get_localeAtom pl ∗ localeGetRodataCtx pl

instance instSepPersistentLocaleGetCodeCtx (pl : LinkPlacement) :
    SepPersistent (localeGetCodeCtx pl) := by
  unfold localeGetCodeCtx; infer_instance

/-- Unified `AbiSpec` for `__get_locale(cat, val)` when `MUSL_LOCPATH` is unset. -/
@[expose] def getLocaleSpec (pl : LinkPlacement)
    (cat : BitVec 32) (valPtr : BitVec 64) (dqVal dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (val valTail : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (secByte : BitVec 8) (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (malStk : Nat) (Pmal : SepProp) (Qmal : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := 0x170 + max 80 malStk
  pre rb :=
    ⌜rb.x0.truncate 32 = cat ∧ cat.toNat < 6 ∧ rb.x1 = valPtr ∧
      envLookup strBytesMuslLocpath entries = 0#64 ∧
      pl.symAddr "__c_dot_utf8" ≠ 0#64 ∧ pl.symAddr "__c_dot_utf8" ≠ 0xffffffffffffffff#64⌝ ∗
    cstrPtsTo valPtr dqVal val valTail ∗
    ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
    (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
    ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
    ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗
    localeCachePtsTo head nodes ∗
    Pmal
  post _ rb' :=
    let norm := localeNormalizeName (localeSelectRaw cat.toNat val envp entries)
    sepExists fun newHead : BitVec 64 =>
    sepExists fun newNodes : List (BitVec 64 × List (BitVec 8)) =>
      ⌜GetLocaleOutcome pl cat norm nodes newNodes rb'.x0⌝ ∗
      cstrPtsTo valPtr dqVal val valTail ∗
      ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
      (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
      ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
      ptsTo (localeCacheHeadAddr pl) .full (leBytes64 newHead) ∗
      localeCachePtsTo newHead newNodes ∗
      (if norm = strBytesC ∨ norm = strBytesPosix ∨ norm = strBytesCDotUtf8 ∨
          (localeCacheFind norm nodes).isSome
        then Pmal
        else sepExists fun mRes : BitVec 64 =>
          ⌜(mRes = 0#64 → newNodes = nodes) ∧ (mRes ≠ 0#64 → newNodes = (mRes, norm) :: nodes)⌝ ∗
          Qmal mRes)

/-- Placement conditions for `__get_locale`. -/
@[expose] def LocaleGetPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "__get_locale" = pl.atomAddr get_localeAtom.id ∧
  pl.veneerAt get_localeAtom.id 0x50 = none ∧
  pl.veneerAt get_localeAtom.id 0x74 = none ∧
  pl.veneerAt get_localeAtom.id 0x90 = none ∧
  pl.veneerAt get_localeAtom.id 0x110 = none ∧
  pl.veneerAt get_localeAtom.id 0x140 = none ∧
  pl.veneerAt get_localeAtom.id 0x160 = none ∧
  pl.veneerAt get_localeAtom.id 0x184 = none ∧
  pl.veneerAt get_localeAtom.id 0x2a0 = none ∧
  pl.veneerAt get_localeAtom.id 0x2d4 = none

/-- Compositional interface for `__get_locale`. -/
structure LocaleGetIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  ctx : SepProp
  [ctx_persistent : SepPersistent ctx]
  get_locale : ∀ (cat : BitVec 32) (valPtr : BitVec 64) (dqVal dqEnvPtr dqArr dqStr dqSec : Dfrac)
      (val valTail : List (BitVec 8))
      (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
      (secByte : BitVec 8) (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
      (malStk : Nat) (Pmal : SepProp) (Qmal : BitVec 64 → SepProp),
    (let norm := localeNormalizeName (localeSelectRaw cat.toNat val envp entries)
     norm ≠ strBytesC ∧ norm ≠ strBytesPosix ∧ norm ≠ strBytesCDotUtf8 ∧
       localeCacheFind norm nodes = none →
     AbiCallOk onExit (pl.symAddr "__libc_malloc") ctx (localeMalloc48Spec malStk Pmal Qmal)) →
    AbiCallOk onExit (pl.symAddr "__get_locale") ctx
      (getLocaleSpec pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail
        envp entries secByte head nodes malStk Pmal Qmal)

end

/-! ## 2. Pure & Rodata Helpers -/

private theorem bv64_page_add_lo12 (a : BitVec 64) :
    (a &&& 18446744073709547520#64) + (a &&& 4095#64) = a := by
  have hdisj : ((a &&& 18446744073709547520#64) &&& (a &&& 4095#64)) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h12 : i < 12
    · simp [show (18446744073709547520#64 : BitVec 64).getLsbD i = false by revert i h12; decide]
    · simp [show (4095#64 : BitVec 64).getLsbD i = false by have : i < 64 := hi; revert i h12 this; decide]
  have hor : ((a &&& 18446744073709547520#64) ||| (a &&& 4095#64)) = a := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
    by_cases h12 : i < 12
    · simp [show (18446744073709547520#64 : BitVec 64).getLsbD i = false by revert i h12; decide,
            show (4095#64 : BitVec 64).getLsbD i = true by revert i h12; decide]
    · simp [show (18446744073709547520#64 : BitVec 64).getLsbD i = true by have : i < 64 := hi; revert i h12 this; decide,
            show (4095#64 : BitVec 64).getLsbD i = false by have : i < 64 := hi; revert i h12 this; decide]
  exact (BitVec.add_eq_or_of_and_eq_zero _ _ hdisj).trans hor

private theorem smaddl_envvars_signext (base : BitVec 64) (cat : BitVec 32) (hcat : cat.toNat < 6) :
    base + BitVec.signExtend 64 cat * 12#64 = base + BitVec.ofNat 64 (12 * cat.toNat) := by
  congr 1
  have h1 : BitVec.signExtend 64 cat = BitVec.ofNat 64 cat.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_signExtend, BitVec.toNat_ofNat]
    have hmsb : cat.msb = false := by rw [BitVec.msb_eq_decide]; simp; omega
    simp [hmsb]
  rw [h1]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

private instance instSepPersistentCstrPtsToDisc (p : BitVec 64) (s t : List (BitVec 8)) :
    SepPersistent (cstrPtsTo p .discarded s t) := by
  unfold cstrPtsTo; infer_instance

private theorem cstrPtsTo_dup_no_nul (p : BitVec 64) (dq : Dfrac) (s t : List (BitVec 8)) :
    cstrPtsTo p dq s t ⊢ ⌜0#8 ∉ s⌝ ∗ cstrPtsTo p dq s t := by
  unfold cstrPtsTo; refine pure_sepConj_elim_left fun ⟨h0, hbd⟩ => ?_; sep_frame

private theorem rodata_atom_to_cstr (pl : LinkPlacement) (a : ObjDataAtom) (s : List (BitVec 8))
    (hNoRel : a.relocs = []) (hSz : a.bytes.length = a.size) (hBytes : a.bytes = s ++ [0#8])
    (h0 : 0#8 ∉ s) :
    RODataAtomLoaded a pl ⊢ cstrPtsTo (pl.atomAddr a.id) .discarded s [] := by
  have hro : RODataAtomLoaded a pl ⊢ ptsTo (pl.atomAddr a.id) .discarded (s ++ [0#8]) := by
    rw [← hBytes]; exact roDataAtomLoaded_noRelocs hNoRel hSz
  have hne : (s ++ [0#8] : List (BitVec 8)) ≠ [] := by simp
  refine Entails.trans hro (Entails.trans (Entails.trans (Entails.of_eq (pers_dup _))
    (sepConj_mono (ptsTo_va_bound hne) (Entails.refl _))) (pure_sepConj_elim_left fun hva => ?_))
  have hlt : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
  have hbd : (pl.atomAddr a.id).toNat + s.length + 1 + ([] : List (BitVec 8)).length ≤ 2 ^ 64 := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hva ⊢; omega
  unfold cstrPtsTo; simp only [List.append_nil]; sep_frame

private theorem rodata_c_dot_utf8_cstr (pl : LinkPlacement) :
    localeGetRodataCtx pl ⊢
      localeGetRodataCtx pl ∗
      cstrPtsTo (pl.atomAddr get_locale_str1_8_off0Atom.id) .discarded strBytesCDotUtf8 [] := by
  refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ ?_)
  unfold localeGetRodataCtx
  exact Entails.trans (sepConj_elim_left _ _)
    (rodata_atom_to_cstr pl _ strBytesCDotUtf8 (by decide +kernel) (by decide +kernel) (by decide) (by decide))

private theorem rodata_posix_cstr (pl : LinkPlacement) :
    localeGetRodataCtx pl ⊢
      localeGetRodataCtx pl ∗
      cstrPtsTo (pl.atomAddr get_locale_str1_8_off18Atom.id) .discarded strBytesPosix [] := by
  refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ ?_)
  unfold localeGetRodataCtx
  exact Entails.trans (Entails.trans (by sep_perm) (sepConj_elim_left _ _))
    (rodata_atom_to_cstr pl _ strBytesPosix (by decide +kernel) (by decide +kernel) (by decide) (by decide))

private theorem rodata_hdr_extract (pl : LinkPlacement) :
    localeGetRodataCtx pl ⊢
      localeGetRodataCtx pl ∗
      sepExists fun hdr : List (BitVec 8) =>
        ⌜hdr.length = 16⌝ ∗ ptsTo (pl.symAddr "__c_dot_utf8") .discarded hdr := by
  refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ ?_)
  unfold localeGetRodataCtx; exact Entails.trans (by sep_perm) (sepConj_elim_left _ _)

private theorem rodata_lc_all_extract (pl : LinkPlacement) :
    localeGetRodataCtx pl ⊢
      localeGetRodataCtx pl ∗
      sepExists fun pad : List (BitVec 8) =>
        cstrPaddedPtsTo (pl.atomAddr get_locale_str1_8_off8Atom.id) .discarded strBytesLCAll pad := by
  refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ ?_)
  unfold localeGetRodataCtx; exact Entails.trans (by sep_perm) (sepConj_elim_left _ _)

private theorem rodata_lang_extract (pl : LinkPlacement) :
    localeGetRodataCtx pl ⊢
      localeGetRodataCtx pl ∗
      sepExists fun pad : List (BitVec 8) =>
        cstrPaddedPtsTo (pl.atomAddr get_locale_str1_8_off10Atom.id) .discarded strBytesLang pad := by
  refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ ?_)
  unfold localeGetRodataCtx; exact Entails.trans (by sep_perm) (sepConj_elim_left _ _)

private theorem rodata_locpath_extract (pl : LinkPlacement) :
    localeGetRodataCtx pl ⊢
      localeGetRodataCtx pl ∗
      sepExists fun pad : List (BitVec 8) =>
        cstrPaddedPtsTo (pl.atomAddr get_locale_str1_8_off20Atom.id) .discarded
          strBytesMuslLocpath pad := by
  refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ ?_)
  unfold localeGetRodataCtx; exact Entails.trans (by sep_perm) (sepConj_elim_left _ _)

private theorem rodata_envvar_extract (pl : LinkPlacement) (cat : BitVec 32) (hcat : cat.toNat < 6) :
    localeGetRodataCtx pl ⊢
      localeGetRodataCtx pl ∗
      sepExists fun pad : List (BitVec 8) =>
        cstrPaddedPtsTo (pl.atomAddr envvarsAtom.id + BitVec.ofNat 64 (12 * cat.toNat)) .discarded
          (localeEnvVarName cat.toNat) pad := by
  refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ ?_)
  unfold localeGetRodataCtx
  match hc : cat.toNat with
  | 0 | 1 | 2 | 3 | 4 | 5 => exact Entails.trans (by sep_perm) (sepConj_elim_left _ _)
  | _ + 6 => omega

private theorem val_decodeLE_w8_singleton (b : BitVec 8) :
    Val.decodeLE .w8 [b] = .int .w8 b := by
  unfold Val.decodeLE; rfl

private theorem leBytes64_word64OfBytesLE_len8 {bs : List (BitVec 8)} (hlen : bs.length = 8) :
    leBytes64 (AsmCore.word64OfBytesLE bs 0) = bs := by
  have h := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  simpa [List.take_of_length_le (Nat.le_of_eq hlen)] using h

private theorem cstr_drop_take_byte {s sTail : List (BitVec 8)} {i : Nat} (hi : i ≤ s.length) :
    ((s ++ [0#8] ++ sTail).drop i).take 1 = [(s ++ [0#8]).getD i 0#8] := by
  have hlt : i < (s ++ [0#8] ++ sTail).length := by simp; omega
  have hdrop := List.drop_eq_getElem_cons hlt
  rw [hdrop, List.take_succ_cons, List.take_zero]
  congr 1
  have hlt1 : i < (s ++ [0#8]).length := by simp; omega
  simp only [List.getD, List.getElem?_eq_getElem hlt1, Option.getD_some,
    List.getElem_append_left hlt1]

private theorem wpOps_load_cstr_byte
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {p : BitVec 64} {dq : Dfrac} {s sTail : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hAddr : (envGet env addrVar).as64 = p + BitVec.ofNat 64 i)
    (hi : i ≤ s.length)
    (hCont : (ptsTo p dq (s ++ [0#8] ++ sTail) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        rest (.int .w8 ((s ++ [0#8]).getD i 0#8) :: env) k) :
    (ptsTo p dq (s ++ [0#8] ++ sTail) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.load .w8 addrVar :: rest) env k := by
  refine wpOps_load_slice_erased (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (off := i) hAddr (by simp [MemW.bytes]; omega) ?_
  simp only [MemW.bytes, cstr_drop_take_byte hi, val_decodeLE_w8_singleton]
  exact hCont

private theorem wpOps_load_cstr_byte0
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {p : BitVec 64} {dq : Dfrac} {s sTail : List (BitVec 8)} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = p)
    (hCont : (cstrPtsTo p dq s sTail ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        rest (.int .w8 ((s ++ [0#8]).getD 0 0#8) :: env) k) :
    (cstrPtsTo p dq s sTail ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.load .w8 addrVar :: rest) env k := by
  unfold cstrPtsTo
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨h0, hbd⟩ => ?_
  refine wpOps_load_cstr_byte (i := 0) (by simpa using hAddr) (Nat.zero_le _) ?_
  refine Entails.trans ?_ hCont
  unfold cstrPtsTo; sep_frame

private theorem wpOps_load_cstr_byte1
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {p : BitVec 64} {dq : Dfrac} {s sTail : List (BitVec 8)} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = p + 1#64)
    (hne : 1 ≤ s.length)
    (hCont : (cstrPtsTo p dq s sTail ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        rest (.int .w8 ((s ++ [0#8]).getD 1 0#8) :: env) k) :
    (cstrPtsTo p dq s sTail ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.load .w8 addrVar :: rest) env k := by
  unfold cstrPtsTo
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨h0, hbd⟩ => ?_
  refine wpOps_load_cstr_byte (i := 1) hAddr hne ?_
  refine Entails.trans ?_ hCont
  unfold cstrPtsTo; sep_frame

private theorem envArray_extract_cstr (envp : BitVec 64) (dqArr dqStr : Dfrac)
    (entries : List (BitVec 64 × List (BitVec 8))) (henvNZ : envp ≠ 0#64)
    (name : List (BitVec 8)) {vp : BitVec 64} {vb : List (BitVec 8)}
    (h : envLookupVal name entries = some (vp, vb)) :
    ∃ R : SepProp,
      ((if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ⊢
        ⌜vp ≠ 0#64⌝ ∗ cstrPtsTo vp dqStr vb [] ∗ R) ∧
      ((cstrPtsTo vp dqStr vb [] ∗ R) ⊢
        (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries)) := by
  obtain ⟨R0, hF, hU⟩ := envStringsPtsTo_extract dqStr name entries h
  refine ⟨⌜envp.toNat + 8 * (entries.length + 1) ≤ 2 ^ 64⌝ ∗
      ptsTo envp dqArr (envPtrsBytes entries) ∗ R0, ?_, ?_⟩
  · simp only [henvNZ, ↓reduceIte, envArrayPtsTo]
    refine pure_sepConj_elim_left fun hbd => ?_
    refine Entails.trans (sepConj_mono_right _ hF) ?_
    sep_frame
  · simp only [henvNZ, ↓reduceIte, envArrayPtsTo]
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜envp.toNat + 8 * (entries.length + 1) ≤ 2 ^ 64⌝ ∗
      ptsTo envp dqArr (envPtrsBytes entries) ∗ (cstrPtsTo vp dqStr vb [] ∗ R0)) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ hU)

/-! ## 3. ProofLib V5 `MidProg` Setup, External Callees, & Machine Linking -/

private abbrev getLocaleSelfSym : SymId := 13

private def getLocaleProg : MidProg :=
  MidProg.add MidProg.empty getLocaleSelfSym { fn := getLocale_l2, cc := getLocale_l2.cc }

private def getenvV4Spec (pl : LinkPlacement)
    (namePtr : BitVec 64) (dqEnvPtr dqArr dqStr : Dfrac)
    (name pad : List (BitVec 8)) (envp : BitVec 64)
    (entries : List (BitVec 64 × List (BitVec 8))) : V4CallSpec SepProp :=
  mkV4GprSpec 1 1 1
    (fun xs =>
      match xs with
      | [a0] =>
        ⌜a0 = namePtr⌝ ∗
        cstrPaddedPtsTo namePtr .discarded name pad ∗
        ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
        (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries)
      | _ => ⌜False⌝)
    (fun _ rs =>
      match rs with
      | [r0] =>
        ⌜r0 = if name = [] ∨ 0x3d#8 ∈ name ∨ envp = 0#64 then 0#64 else envLookup name entries⌝ ∗
        cstrPaddedPtsTo namePtr .discarded name pad ∗
        ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
        (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries)
      | _ => ⌜False⌝)

private def strcmpV4Spec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (s1 s2 t1 t2 : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 2 2 1
    (fun xs =>
      match xs with
      | [a0, a1] =>
        ⌜a0 = p1 ∧ a1 = p2⌝ ∗ cstrPtsTo p1 dq1 s1 t1 ∗ cstrPtsTo p2 dq2 s2 t2
      | _ => ⌜False⌝)
    (fun _ rs =>
      match rs with
      | [r0] =>
        ⌜r0 = (bytesCmp s1 s2).zeroExtend 64⌝ ∗ cstrPtsTo p1 dq1 s1 t1 ∗ cstrPtsTo p2 dq2 s2 t2
      | _ => ⌜False⌝)

private def malloc48V4Spec (Pmal : SepProp) (Qmal : BitVec 64 → SepProp) : V4CallSpec SepProp :=
  mkV4GprSpec 1 1 1
    (fun xs =>
      match xs with
      | [a0] => ⌜a0 = 48#64⌝ ∗ Pmal
      | _ => ⌜False⌝)
    (fun _ rs =>
      match rs with
      | [r0] =>
        Qmal r0 ∗
        if r0 = 0#64 then emp
        else sepExists fun raw : List (BitVec 8) =>
          ⌜r0 ≠ 0xffffffffffffffff#64 ∧ raw.length = 48 ∧ r0.toNat + 48 ≤ 2 ^ 64⌝ ∗
          ptsTo r0 .full raw
      | _ => ⌜False⌝)

private def memcpyV4Spec (dq : Dfrac) (dstBs srcBs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 3 3 1
    (fun xs =>
      match xs with
      | [a0, a1, a2] =>
        ⌜dstBs.length = a2.toNat ∧ srcBs.length = a2.toNat ∧
          a0.toNat + a2.toNat ≤ 2 ^ 64 ∧ a1.toNat + a2.toNat ≤ 2 ^ 64⌝ ∗
        ptsTo a0 .full dstBs ∗ ptsTo a1 dq srcBs
      | _ => ⌜False⌝)
    (fun xs rs =>
      match xs, rs with
      | [a0, a1, _], [r0] =>
        ptsTo a0 .full srcBs ∗ ptsTo a1 dq srcBs ∗ ⌜r0 = a0⌝
      | _, _ => ⌜False⌝)

private def getLocaleSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr get_locale_str1_8_off8AtomId
  | 1 => pl.symAddr "getenv"
  | 2 => pl.atomAddr envvarsAtomId
  | 3 => pl.atomAddr get_locale_str1_8_off10AtomId
  | 4 => pl.atomAddr get_locale_str1_8_off0AtomId
  | 5 => pl.symAddr "strcmp"
  | 6 => pl.symAddr "__c_dot_utf8"
  | 7 => pl.atomAddr get_locale_str1_8_off18AtomId
  | 8 => pl.atomAddr loc_head_4881AtomId
  | 9 => pl.symAddr "__libc"
  | 10 => pl.atomAddr get_locale_str1_8_off20AtomId
  | 11 => pl.symAddr "__libc_malloc"
  | 12 => pl.symAddr "memcpy"
  | _ => pl.atomAddr get_localeAtom.id

private def getLocaleStackOf (malStk : Nat) : SymId → Nat
  | 1 => 80
  | 5 => 0
  | 11 => malStk
  | 12 => 0
  | _ => 0x170 + max 80 malStk

private def getLocaleExt (pl : LinkPlacement)
    (dqEnvPtr dqArr dqStr : Dfrac)
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (malAllowed : Prop) (Pmal : SepProp) (Qmal : BitVec 64 → SepProp) : Arm64EnvCtx where
  symAddr := getLocaleSymAddr pl
  calls := fun s cc sp =>
    (s = 1 ∧ cc = 1 ∧ ∃ namePtr name pad,
      sp = getenvV4Spec pl namePtr dqEnvPtr dqArr dqStr name pad envp entries) ∨
    (s = 5 ∧ cc = 2 ∧ ∃ p1 p2 dq1 dq2 s1 s2 t1 t2,
      sp = strcmpV4Spec p1 p2 dq1 dq2 s1 s2 t1 t2) ∨
    (s = 11 ∧ cc = 1 ∧ malAllowed ∧ sp = malloc48V4Spec Pmal Qmal) ∨
    (s = 12 ∧ cc = 3 ∧ ∃ dq dstBs srcBs, sp = memcpyV4Spec dq dstBs srcBs)
  callsInd := fun _ _ _ => False
  callConvs := getLocale_ccTable

private theorem getLocale_ccTable_lookup_0 :
    getLocale_ccTable.lookup 0 = some (aapcs64CallConv 2 1 0 0 false) := by decide

private theorem getLocale_ccTable_lookup_1 :
    getLocale_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide

private theorem getLocale_ccTable_lookup_2 :
    getLocale_ccTable.lookup 2 = some (aapcs64CallConv 2 1 0 0 false) := by decide

private theorem getLocale_ccTable_lookup_3 :
    getLocale_ccTable.lookup 3 = some (aapcs64CallConv 3 1 0 0 false) := by decide

private theorem getLocale_l2_cc_eq : getLocale_l2.cc = 0 := by decide

private theorem ite_true_of {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem ite_false_of {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

private theorem getLocale_cc_eq : getLocale_cc = aapcs64CallConv 2 1 0 0 false := by decide

private theorem progArch_symAddr_eq {P : MidProg} {ext1 ext2 : arm64V4Arch.EnvCtx} {cfg : arm64V4Arch.CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop} (s : SymId) :
    (progArch arm64V4Arch .erased P ext1 cfg onExit).symAddr ext2 s = ext2.symAddr s := rfl

private theorem progArch_symAddr_arm64 {P : MidProg} {ext1 ext2 : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop} (s : SymId) :
    (progArch arm64V4Arch .erased P ext1 cfg onExit).symAddr ext2 s = ext2.symAddr s := rfl

private theorem getLocaleExt_symAddr (pl : LinkPlacement) (dqEnvPtr dqArr dqStr : Dfrac)
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (malAllowed : Prop) (Pmal : SepProp) (Qmal : BitVec 64 → SepProp) (s : SymId) :
    (getLocaleExt pl dqEnvPtr dqArr dqStr envp entries malAllowed Pmal Qmal).symAddr s =
    getLocaleSymAddr pl s := rfl

private theorem getLocaleExt_sound
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hStrcmp : ∀ p1 p2 dq1 dq2 s1 s2 t1 t2,
      AbiCallOk onExit (pl.symAddr "strcmp") ctxDeps (strcmpSpec p1 p2 dq1 dq2 s1 s2 t1 t2))
    (hGetenv : ∀ namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries,
      AbiCallOk onExit (pl.symAddr "getenv") ctxDeps
        (getenvSpec pl namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries))
    (hMemcpy : ∀ dq dstBs srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctxDeps (memcpySpec dq dstBs srcBs))
    (dqEnvPtr dqArr dqStr : Dfrac)
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (malStk : Nat) (malAllowed : Prop) (Pmal : SepProp) (Qmal : BitVec 64 → SepProp)
    (hMalloc48 : malAllowed →
      AbiCallOk onExit (pl.symAddr "__libc_malloc") (localeGetCodeCtx pl ∗ ctxDeps)
        (localeMalloc48Spec malStk Pmal Qmal)) :
    Arm64ExtSound onExit (localeGetCodeCtx pl ∗ ctxDeps)
      (getLocaleExt pl dqEnvPtr dqArr dqStr envp entries malAllowed Pmal Qmal)
      (getLocaleStackOf malStk) .sysv := by
  intro s cId c sig sp hCall hLk hSig
  rcases hCall with ⟨rfl, rfl, namePtr, name, pad, rfl⟩ |
      ⟨rfl, rfl, p1, p2, dq1, dq2, s1, s2, t1, t2, rfl⟩ |
      ⟨rfl, rfl, hMal, rfl⟩ |
      ⟨rfl, rfl, dq, dstBs, srcBs, rfl⟩
  · change getLocale_ccTable.lookup 1 = some c at hLk
    rw [getLocale_ccTable_lookup_1] at hLk; cases hLk
    change callConvToCallSig? (aapcs64CallConv 1 1 0 0 false) 80 .sysv = some sig at hSig
    rw [callConvToCallSig?_aapcs64C 1 1 80 .sysv (by omega) (by omega)] at hSig; cases hSig
    exact fnSpecAt_of_abiCallOk_gpr (nArgs := 1) (nRets := 1) (stackNeed := 80)
      (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
        (hGetenv namePtr .discarded dqEnvPtr dqArr dqStr name pad envp entries))
  · change getLocale_ccTable.lookup 2 = some c at hLk
    rw [getLocale_ccTable_lookup_2] at hLk; cases hLk
    change callConvToCallSig? (aapcs64CallConv 2 1 0 0 false) 0 .sysv = some sig at hSig
    rw [callConvToCallSig?_aapcs64C 2 1 0 .sysv (by omega) (by omega)] at hSig; cases hSig
    exact fnSpecAt_of_abiCallOk_gpr (nArgs := 2) (nRets := 1) (stackNeed := 0)
      (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hStrcmp p1 p2 dq1 dq2 s1 s2 t1 t2))
  · change getLocale_ccTable.lookup 1 = some c at hLk
    rw [getLocale_ccTable_lookup_1] at hLk; cases hLk
    change callConvToCallSig? (aapcs64CallConv 1 1 0 0 false) malStk .sysv = some sig at hSig
    rw [callConvToCallSig?_aapcs64C 1 1 malStk .sysv (by omega) (by omega)] at hSig; cases hSig
    exact fnSpecAt_of_abiCallOk_gpr (nArgs := 1) (nRets := 1) (stackNeed := malStk)
      (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
      (hMalloc48 hMal)
  · change getLocale_ccTable.lookup 3 = some c at hLk
    rw [getLocale_ccTable_lookup_3] at hLk; cases hLk
    change callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) 0 .sysv = some sig at hSig
    rw [callConvToCallSig?_aapcs64C 3 1 0 .sysv (by omega) (by omega)] at hSig; cases hSig
    exact fnSpecAt_of_abiCallOk_gpr (nArgs := 3) (nRets := 1) (stackNeed := 0)
      (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hMemcpy dq dstBs srcBs))

private theorem get_locale_live_veneers (pl : LinkPlacement) (hPl : LocaleGetPlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded get_localeAtom getLocale_hints pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hr hcall hLive => ?_
  have hall : ∀ r' ∈ get_localeAtom.relocs,
      (r'.kind = .call26 ∨ r'.kind = .jump26) →
      r'.offset = 0x50 ∨ r'.offset = 0x74 ∨ r'.offset = 0x90 ∨
      r'.offset = 0x110 ∨ r'.offset = 0x140 ∨ r'.offset = 0x160 ∨
      r'.offset = 0x184 ∨ r'.offset = 0x2a0 ∨ r'.offset = 0x2d4 ∨
      ¬ isLiveAtomOffset getLocale_hints r'.offset := by
    unfold isLiveAtomOffset; decide +kernel
  rcases hall r hr hcall with h | h | h | h | h | h | h | h | h | hdead
  · rw [h]; exact hPl.2.1
  · rw [h]; exact hPl.2.2.1
  · rw [h]; exact hPl.2.2.2.1
  · rw [h]; exact hPl.2.2.2.2.1
  · rw [h]; exact hPl.2.2.2.2.2.1
  · rw [h]; exact hPl.2.2.2.2.2.2.1
  · rw [h]; exact hPl.2.2.2.2.2.2.2.1
  · rw [h]; exact hPl.2.2.2.2.2.2.2.2.1
  · rw [h]; exact hPl.2.2.2.2.2.2.2.2.2
  · exact False.elim (hdead hLive)

private theorem getLocale_lower_sound
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : LocaleGetPlacement pl)
    (malStk : Nat) (ext : Arm64EnvCtx)
    (hSymAddrExt : ext.symAddr = getLocaleSymAddr pl)
    (hConvsExt : ext.callConvs = getLocale_ccTable)
    (envCtx : Arm64EnvCtx)
    (hSymAddr : envCtx.symAddr = ext.symAddr)
    (_hInd : envCtx.callsInd = ext.callsInd)
    (_hConv : envCtx.callConvs = ext.callConvs)
    (hEnvCalls : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
        (sp : V4CallSpec SepProp),
      ext.callConvs.lookup cId = some c →
      callConvToCallSig? c (getLocaleStackOf malStk s) .sysv = some sig' →
      envCtx.calls s cId sp →
      (localeGetCodeCtx pl ∗ ctxDeps) ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr getLocaleSelfSym)
      (localeGetCodeCtx pl ∗ ctxDeps) envCtx
      (aapcs64CallConv 2 1 0 0 false) (getLocaleStackOf malStk getLocaleSelfSym) .sysv getLocale_l2 := by
  let ctx := localeGetCodeCtx pl ∗ ctxDeps
  have hCode : ctx ⊢ CodeAtomLoaded get_localeAtom pl :=
    Entails.trans (sepConj_elim_left _ _) (sepConj_elim_left _ _)
  have hVen : ctx ⊢ AtomLiveVeneersLoaded get_localeAtom getLocale_hints pl :=
    Entails.trans (affine_elim _) (get_locale_live_veneers pl hPl)
  have hLo1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit get_localeAtom pl ctx
    getLocale_ccTable getLocale_cc getLocale_hints getLocale_l1 envCtx
    (max 80 malStk) (fun d => getLocaleStackOf malStk d.sym)
    (by decide) (fun _ h => h) (by decide) hCode hVen getLocale_atom_ok
    (by
      intro d hd
      simp only [getLocale_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> simp only [getLocaleStackOf] <;> omega)
    (by
      intro desc calleeCc sig spec hMem hLk hSig hCall
      have hLk' : ext.callConvs.lookup desc.ccId = some calleeCc := by rw [hConvsExt]; exact hLk
      simp only [getLocale_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, by simpa [hSymAddrExt, getLocaleSymAddr, LinkPlacement.resolveTarget,
          LinkPlacement.targetBase] using hEnvCalls _ _ calleeCc sig spec hLk' hSig hCall⟩)
    (hDataRefs := by
      intro desc hd
      simp only [getLocale_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;>
        simp [hSymAddr, hSymAddrExt, getLocaleSymAddr, LinkPlacement.resolveTarget,
          LinkPlacement.targetBase])
    (hSyms := by
      intro desc hd
      simp only [getLocale_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;>
        simp [hSymAddr, hSymAddrExt, getLocaleSymAddr, LinkPlacement.resolveTarget,
          LinkPlacement.targetBase])
  have hLo2 := Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := getLocale_l2) (fnLo := getLocale_l1)
    (hPers := (inferInstance : SepPersistent ctx)) rfl (Entails.refl _)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx
      (inferInstance : SepPersistent ctx) getLocale_l1 ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    hLo1
  have hEntry : pl.atomAddr get_localeAtom.id = ext.symAddr getLocaleSelfSym := by
    rw [hSymAddrExt]; rfl
  have hSn : getLocale_hints.frameSize + max 80 malStk = getLocaleStackOf malStk getLocaleSelfSym := rfl
  simpa [hEntry, getLocale_cc_eq, hSn] using hLo2.forget

/-! ## 4. V5 Tier-0 (`MidProg`) Block Proofs -/

private def getLocaleEnvBundle (pl : LinkPlacement)
    (valPtr : BitVec 64) (dqVal dqEnvPtr dqArr dqStr : Dfrac)
    (val valTail : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8))) : SepProp :=
  localeGetRodataCtx pl ∗
  cstrPtsTo valPtr dqVal val valTail ∗
  ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
  (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries)

private abbrev getLocaleTail (pl : LinkPlacement) (dqSec : Dfrac) (secByte : BitVec 8)
    (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8))) (Pmal : SepProp) : SepProp :=
  ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
  ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗
  localeCachePtsTo head nodes ∗ Pmal

private abbrev getLocaleState (pl : LinkPlacement)
    (valPtr : BitVec 64) (dqVal dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (val valTail : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (secByte : BitVec 8) (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (Pmal : SepProp) : SepProp :=
  getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries ∗
  getLocaleTail pl dqSec secByte head nodes Pmal

private abbrev getLocaleMalPost (cat : BitVec 32) (val : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (nodes newNodes : List (BitVec 64 × List (BitVec 8)))
    (Pmal : SepProp) (Qmal : BitVec 64 → SepProp) : SepProp :=
  let norm := localeNormalizeName (localeSelectRaw cat.toNat val envp entries)
  if norm = strBytesC ∨ norm = strBytesPosix ∨ norm = strBytesCDotUtf8 ∨
      (localeCacheFind norm nodes).isSome
    then Pmal
    else sepExists fun mRes : BitVec 64 =>
      ⌜(mRes = 0#64 → newNodes = nodes) ∧ (mRes ≠ 0#64 → newNodes = (mRes, norm) :: nodes)⌝ ∗
      Qmal mRes

private def getLocalePost (pl : LinkPlacement)
    (cat : BitVec 32) (valPtr : BitVec 64) (dqVal dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (val valTail : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (secByte : BitVec 8) (nodes : List (BitVec 64 × List (BitVec 8)))
    (Pmal : SepProp) (Qmal : BitVec 64 → SepProp) (rets : List Val) : SepProp :=
  match rets with
  | [.int .w64 res] =>
    let norm := localeNormalizeName (localeSelectRaw cat.toNat val envp entries)
    sepExists fun newHead : BitVec 64 =>
    sepExists fun newNodes : List (BitVec 64 × List (BitVec 8)) =>
      ⌜GetLocaleOutcome pl cat norm nodes newNodes res⌝ ∗
      cstrPtsTo valPtr dqVal val valTail ∗
      ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
      (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
      getLocaleTail pl dqSec secByte newHead newNodes
        (getLocaleMalPost cat val envp entries nodes newNodes Pmal Qmal)
  | _ => ⌜False⌝

private abbrev getLocaleBlkCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (cat : BitVec 32) (valPtr : BitVec 64) (dqVal dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (val valTail : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (secByte : BitVec 8) (nodes : List (BitVec 64 × List (BitVec 8)))
    (malAllowed : Prop) (Pmal : SepProp) (Qmal : BitVec 64 → SepProp)
    (ab : AllocaId → BitVec 64) : MidBlockCtx arm64V4Arch .erased :=
  { prog := getLocaleProg
    ext := getLocaleExt pl dqEnvPtr dqArr dqStr envp entries malAllowed Pmal Qmal
    cfg := { tlsBase := 0#64 }
    onExit := fun o _ => onExit o
    fn := getLocale_l2
    ab := ab
    post := fun rets =>
      |==> (midAllocaRes arm64V4Arch.logic getLocale_l2.allocas ab ∗
        getLocalePost pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail
          envp entries secByte nodes Pmal Qmal rets) }

private theorem getLocale_l2_allocas_nil : getLocale_l2.allocas = [] := by
  rw [getLocale_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl

section LocaleGetBlocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {cat : BitVec 32} {valPtr : BitVec 64} {dqVal dqEnvPtr dqArr dqStr dqSec : Dfrac}
  {val valTail : List (BitVec 8)}
  {envp : BitVec 64} {entries : List (BitVec 64 × List (BitVec 8))}
  {secByte : BitVec 8} {nodes : List (BitVec 64 × List (BitVec 8))}
  {malAllowed : Prop} {Pmal : SepProp} {Qmal : BitVec 64 → SepProp}
  {ab : AllocaId → BitVec 64}

private theorem wpOps_call_strcmp {arg0 arg1 : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {p1 p2 : BitVec 64} {dq1 dq2 : Dfrac}
    {s1 s2 t1 t2 : List (BitVec 8)} {F : SepProp}
    (hArgs : envGetList env [arg0, arg1] = [.int .w64 p1, .int .w64 p2])
    (hCont : (cstrPtsTo p1 dq1 s1 t1 ∗ cstrPtsTo p2 dq2 s2 t2 ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased getLocaleProg
          (getLocaleExt pl dqEnvPtr dqArr dqStr envp entries malAllowed Pmal Qmal)
          { tlsBase := 0#64 } (fun o _ => onExit o)) .erased
        (getLocaleExt pl dqEnvPtr dqArr dqStr envp entries malAllowed Pmal Qmal)
        { tlsBase := 0#64 } ab (fun o _ => onExit o)
        rest (.int .w64 ((bytesCmp s1 s2).zeroExtend 64) :: env) k) :
    (cstrPtsTo p1 dq1 s1 t1 ∗ cstrPtsTo p2 dq2 s2 t2 ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased getLocaleProg
          (getLocaleExt pl dqEnvPtr dqArr dqStr envp entries malAllowed Pmal Qmal)
          { tlsBase := 0#64 } (fun o _ => onExit o)) .erased
        (getLocaleExt pl dqEnvPtr dqArr dqStr envp entries malAllowed Pmal Qmal)
        { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.call 5 2 [arg0, arg1] :: rest) env k := by
  have hExt : (getLocaleExt pl dqEnvPtr dqArr dqStr envp entries malAllowed Pmal Qmal).calls 5 2
      (strcmpV4Spec p1 p2 dq1 dq2 s1 s2 t1 t2) :=
    Or.inr (Or.inl ⟨rfl, rfl, p1, p2, dq1, dq2, s1, s2, t1, t2, rfl⟩)
  refine wpProgOps_call_ext_gpr1 (by rfl) hExt (xs := [p1, p2]) hArgs rfl (F := F)
    (by dsimp only []; sep_frame) fun r => ?_
  dsimp only []
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜r = (bytesCmp s1 s2).zeroExtend 64⌝ ∗ cstrPtsTo p1 dq1 s1 t1 ∗ cstrPtsTo p2 dq2 s2 t2 ∗ F) ?_
  exact pure_sepConj_elim_left fun hr => by subst hr; exact hCont

private theorem wpOps_call_getenv {arg0 : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {keyPtr : BitVec 64} {key : List (BitVec 8)} {head : BitVec 64}
    (hArg : envGetList env [arg0] = [.int .w64 keyPtr])
    (hDup : localeGetRodataCtx pl ⊢
      localeGetRodataCtx pl ∗
      sepExists fun pad : List (BitVec 8) => cstrPaddedPtsTo keyPtr .discarded key pad)
    (hCont : ∀ r : BitVec 64,
      r = (if key = [] ∨ 0x3d#8 ∈ key ∨ envp = 0#64 then 0#64 else envLookup key entries) →
      getLocaleState pl valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail envp entries secByte head nodes Pmal ⊢
        wpOps (progArch arm64V4Arch .erased getLocaleProg
            (getLocaleExt pl dqEnvPtr dqArr dqStr envp entries malAllowed Pmal Qmal)
            { tlsBase := 0#64 } (fun o _ => onExit o)) .erased
          (getLocaleExt pl dqEnvPtr dqArr dqStr envp entries malAllowed Pmal Qmal)
          { tlsBase := 0#64 } ab (fun o _ => onExit o)
          rest (.int .w64 r :: env) k) :
    getLocaleState pl valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail envp entries secByte head nodes Pmal ⊢
      wpOps (progArch arm64V4Arch .erased getLocaleProg
          (getLocaleExt pl dqEnvPtr dqArr dqStr envp entries malAllowed Pmal Qmal)
          { tlsBase := 0#64 } (fun o _ => onExit o)) .erased
        (getLocaleExt pl dqEnvPtr dqArr dqStr envp entries malAllowed Pmal Qmal)
        { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.call 1 1 [arg0] :: rest) env k := by
  have hExtract : getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries ⊢
      (sepExists fun pad : List (BitVec 8) => cstrPaddedPtsTo keyPtr .discarded key pad) ∗
      localeGetRodataCtx pl ∗ cstrPtsTo valPtr dqVal val valTail ∗
      ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
      (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) := by
    unfold getLocaleEnvBundle
    exact Entails.trans (sepConj_mono_left _ hDup) (by sep_perm)
  refine Entails.trans (sepConj_mono_left _ hExtract) ?_
  rw [sepConj_assoc, sepExists_sepConj_left]; refine sepExists_elim fun pad => ?_
  have hExt : (getLocaleExt pl dqEnvPtr dqArr dqStr envp entries malAllowed Pmal Qmal).calls 1 1
      (getenvV4Spec pl keyPtr dqEnvPtr dqArr dqStr key pad envp entries) :=
    Or.inl ⟨rfl, rfl, keyPtr, key, pad, rfl⟩
  refine wpProgOps_call_ext_gpr1 (by rfl) hExt (xs := [keyPtr]) hArg rfl
    (F := localeGetRodataCtx pl ∗ cstrPtsTo valPtr dqVal val valTail ∗
      getLocaleTail pl dqSec secByte head nodes Pmal)
    (by dsimp only []; sep_frame) fun r => ?_
  dsimp only []
  refine Entails.trans (by dsimp only [getLocaleState, getLocaleEnvBundle]; sep_perm : _ ⊢
    ⌜r = if key = [] ∨ 0x3d#8 ∈ key ∨ envp = 0#64 then 0#64 else envLookup key entries⌝ ∗
    cstrPaddedPtsTo keyPtr .discarded key pad ∗
    getLocaleState pl valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail envp entries secByte head nodes Pmal) ?_
  exact pure_sepConj_elim_left fun hr => Entails.trans (sepConj_elim_right _ _) (hCont r hr)

private theorem get_locale_blk18_ok {newNodes : List (BitVec 64 × List (BitVec 8))}
    {newHead res : BitVec 64} {PmalPost Extra : SepProp}
    (hOut : GetLocaleOutcome pl cat
      (localeNormalizeName (localeSelectRaw cat.toNat val envp entries)) nodes newNodes res)
    (hMalPost : PmalPost ⊢ getLocaleMalPost cat val envp entries nodes newNodes Pmal Qmal) :
    (getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries ∗
      getLocaleTail pl dqSec secByte newHead newNodes (PmalPost ∗ Extra)) ⊢
    (getLocaleBlkCtx onExit pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail
      envp entries secByte nodes malAllowed Pmal Qmal ab).wpBlk 18 [.int .w64 res] := by
  prog_steps_block
  dsimp only [getLocaleBlkCtx]
  rw [getLocale_l2_allocas_nil]
  refine Entails.trans ?_ (bupd_intro _)
  dsimp only [midAllocaRes, midAllocaResAux, getLocalePost, getLocaleEnvBundle, getLocaleTail]
  refine Entails.trans (by sep_cancel : _ ⊢
      cstrPtsTo valPtr dqVal val valTail ∗
      ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
      (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
      ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
      ptsTo (localeCacheHeadAddr pl) .full (leBytes64 newHead) ∗
      localeCachePtsTo newHead newNodes ∗ PmalPost) ?_
  refine Entails.trans ?_ (sepConj_mono_right emp (sepExists_intro _ newHead))
  refine Entails.trans ?_ (sepConj_mono_right emp (sepExists_intro _ newNodes))
  rw [emp_sepConj]
  refine pure_sepConj_intro_left hOut ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hMalPost)))))

private theorem get_locale_blk17_ok {head : BitVec 64} {PmalPost Extra : SepProp}
    (hOut : GetLocaleOutcome pl cat
      (localeNormalizeName (localeSelectRaw cat.toNat val envp entries)) nodes nodes 0#64)
    (hMalPost : PmalPost ⊢ getLocaleMalPost cat val envp entries nodes nodes Pmal Qmal) :
    (getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries ∗
      getLocaleTail pl dqSec secByte head nodes (PmalPost ∗ Extra)) ⊢
    (getLocaleBlkCtx onExit pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail
      envp entries secByte nodes malAllowed Pmal Qmal ab).wpBlk 17 [] := by
  prog_steps_block
  exact get_locale_blk18_ok hOut hMalPost

private theorem get_locale_blk23_ok {head : BitVec 64} {PmalPost Extra : SepProp}
    (hOut : GetLocaleOutcome pl cat
      (localeNormalizeName (localeSelectRaw cat.toNat val envp entries)) nodes nodes
      (pl.symAddr "__c_dot_utf8"))
    (hMalPost : PmalPost ⊢ getLocaleMalPost cat val envp entries nodes nodes Pmal Qmal) :
    (getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries ∗
      getLocaleTail pl dqSec secByte head nodes (PmalPost ∗ Extra)) ⊢
    (getLocaleBlkCtx onExit pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail
      envp entries secByte nodes malAllowed Pmal Qmal ab).wpBlk 23 [] := by
  prog_steps_block
  change _ ⊢ (getLocaleBlkCtx onExit pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail
    envp entries secByte nodes malAllowed Pmal Qmal ab).wpBlk 18 [.int .w64 (pl.symAddr "__c_dot_utf8")]
  exact get_locale_blk18_ok hOut hMalPost

/-- Scanner loop (`blk 2 -> 3 -> 4 -> 2`, exiting to `blk 13`): advances `i` to `localeScanFrom s i`. -/
private theorem get_locale_scan_loop
    {cat64 b0_64 srcPtr : BitVec 64} {dqSrc : Dfrac} {s sTail : List (BitVec 8)}
    (h0 : 0#8 ∉ s) {R : SepProp}
    (i : Nat) (hi : i < 23) (his : i ≤ s.length)
    (hCont : (ptsTo srcPtr dqSrc (s ++ [0#8] ++ sTail) ∗ R) ⊢
      (getLocaleBlkCtx onExit pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec
        val valTail envp entries secByte nodes malAllowed Pmal Qmal ab).wpBlk 13
        [.int .w64 cat64, .int .w64 b0_64, .int .w64 srcPtr,
          .int .w64 (BitVec.ofNat 64 (localeScanFrom s i))]) :
    (ptsTo srcPtr dqSrc (s ++ [0#8] ++ sTail) ∗ R) ⊢
      (getLocaleBlkCtx onExit pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec
        val valTail envp entries secByte nodes malAllowed Pmal Qmal ab).wpBlk 2
        [.int .w64 cat64, .int .w64 b0_64, .int .w64 srcPtr,
          .int .w64 (BitVec.zeroExtend 64 ((s ++ [0#8]).getD i 0#8)),
          .int .w64 (BitVec.ofNat 64 i)] := by
  prog_steps_block
  by_cases hSlash : (s ++ [0#8]).getD i 0#8 = 0x2f#8
  · rw [localeScanFrom_step_done s i hi (by rw [hSlash]; rfl)] at hCont
    have h47 : (BitVec.truncate 32 (BitVec.zeroExtend 64 ((s ++ [0#8]).getD i 0#8)) != 47#32) = false := by
      rw [hSlash]; decide
    simp only [h47, Bool.false_eq_true, ↓reduceIte]
    exact hCont
  · have h47 : (BitVec.truncate 32 (BitVec.zeroExtend 64 ((s ++ [0#8]).getD i 0#8)) != 47#32) = true := by
      simp only [bne_iff_ne]; intro heq; apply hSlash; bv_omega
    simp only [h47, ↓reduceIte]
    by_cases hNul : (s ++ [0#8]).getD i 0#8 = 0#8
    · rw [localeScanFrom_step_done s i hi (by rw [hNul]; rfl)] at hCont
      have h0eq : (BitVec.truncate 32 (BitVec.zeroExtend 64 ((s ++ [0#8]).getD i 0#8)) == 0#32) = true := by
        rw [hNul]; decide
      simp only [h0eq, ↓reduceIte]
      exact hCont
    · have h0ne : (BitVec.truncate 32 (BitVec.zeroExtend 64 ((s ++ [0#8]).getD i 0#8)) == 0#32) = false := by
        simp only [beq_eq_false_iff_ne]; intro heq; apply hNul; bv_omega
      simp only [h0ne, Bool.false_eq_true, ↓reduceIte]
      have hStopF : (((s ++ [0#8]).getD i 0#8 == 0x2f#8) || ((s ++ [0#8]).getD i 0#8 == 0#8)) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨hSlash, hNul⟩
      have hi_lt : i < s.length := by
        rcases Nat.lt_or_ge i s.length with hlt | hge
        · exact hlt
        · exfalso; have heq : i = s.length := by omega
          exact hNul (by simp [List.getD, heq])
      rw [localeScanFrom_step_next s i hi hStopF] at hCont
      prog_steps_block
      have hadd : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      by_cases hi23 : i + 1 = 23
      · rw [hi23, localeScanFrom_at_23] at hCont
        rw [ite_true_of (by rw [hadd, hi23]; decide), hadd, hi23]
        exact hCont
      · have hi_next : i + 1 < 23 := by omega
        have hNe23 : ((BitVec.ofNat 64 i + 1#64) == 23#64) = false := by
          rw [hadd]; simp only [beq_eq_false_iff_ne]
          intro heq; have h := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at h; omega
        rw [ite_false_of (by rw [hNe23]; decide)]
        prog_enter; prog_pure_n 1
        refine wpOps_load_cstr_byte (i := i + 1) (by simp [envGet, hadd]) (by omega) ?_
        prog_pure_n 1; prog_term; rw [hadd]
        exact get_locale_scan_loop h0 (i + 1) hi_next (by omega) hCont
termination_by 23 - i

/-- Cache-list search loop (`blk 26 -> 27 -> 28 -> 26`): walks `localeCachePtsTo cur rem`. -/
private theorem get_locale_cache_loop
    {srcPtr : BitVec 64} {dqSrc : Dfrac} {s sTail : List (BitVec 8)}
    (h0 : 0#8 ∉ s) {sLen64 page8 : BitVec 64} :
    let blkCtx := getLocaleBlkCtx onExit pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec
      val valTail envp entries secByte nodes malAllowed Pmal Qmal ab
    ∀ (rem : List (BitVec 64 × List (BitVec 8))) (cur : BitVec 64) (R : SepProp),
      (∀ p, localeCacheFind s rem = some p →
        (cstrPtsTo srcPtr dqSrc s sTail ∗ localeCachePtsTo cur rem ∗ R) ⊢
          blkCtx.wpBlk 36 [.int .w64 p]) →
      (localeCacheFind s rem = none →
        (cstrPtsTo srcPtr dqSrc s sTail ∗ localeCachePtsTo cur rem ∗ R) ⊢
          blkCtx.wpBlk 29 [.int .w64 (cat.zeroExtend 64), .int .w64 srcPtr,
            .int .w64 sLen64, .int .w64 page8]) →
      (cstrPtsTo srcPtr dqSrc s sTail ∗ localeCachePtsTo cur rem ∗ R) ⊢
        blkCtx.wpBlk 26 [.int .w64 (cat.zeroExtend 64), .int .w64 srcPtr,
          .int .w64 sLen64, .int .w64 cur, .int .w64 page8] := by
  intro blkCtx rem
  induction rem with
  | nil =>
    intro cur R _ hMiss
    dsimp only [localeCachePtsTo]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜cur = 0#64⌝ ∗ (cstrPtsTo srcPtr dqSrc s sTail ∗ R)) ?_
    refine pure_sepConj_elim_left fun hcur => ?_; subst hcur
    prog_steps_block
    refine Entails.trans ?_ (hMiss rfl); unfold localeCachePtsTo; sep_frame
  | cons hd rest ih =>
    rcases hd with ⟨p, n⟩
    intro cur R hHit hMiss
    dsimp only [localeCachePtsTo]
    refine Entails.trans (by sep_perm : _ ⊢
      (sepExists fun next : BitVec 64 => ⌜cur = p⌝ ∗ localeMapNodePtsTo p .full n next ∗
        localeCachePtsTo next rest) ∗ (cstrPtsTo srcPtr dqSrc s sTail ∗ R)) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun next => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜cur = p⌝ ∗ localeMapNodePtsTo p .full n next ∗
      (localeCachePtsTo next rest ∗ cstrPtsTo srcPtr dqSrc s sTail ∗ R)) ?_
    refine pure_sepConj_elim_left fun hcur => ?_; subst hcur
    dsimp only [localeMapNodePtsTo]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun hdr => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun pad => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜cur ≠ 0#64 ∧ cur ≠ 0xffffffffffffffff#64 ∧ 0#8 ∉ n ∧ n.length ≤ 23 ∧
        hdr.length = 16 ∧ n.length + 1 + pad.length = 24 ∧ cur.toNat + 48 ≤ 2 ^ 64⌝ ∗
      ptsTo cur .full hdr ∗ ptsTo (cur + 16#64) .full (n ++ [0#8] ++ pad) ∗
      ptsTo (cur + 40#64) .full (leBytes64 next) ∗
      localeCachePtsTo next rest ∗ cstrPtsTo srcPtr dqSrc s sTail ∗ R) ?_
    refine pure_sepConj_elim_left fun ⟨hp0, hpNeg, hn0, hnLen, hhdr, hpad, hpbd⟩ => ?_
    have hbd16 : (cur + 16#64).toNat + n.length + 1 + pad.length ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add]; have h16 : (16#64 : BitVec 64).toNat = 16 := rfl
      rw [h16, Nat.mod_eq_of_lt (by omega)]; omega
    have hNodePack : (ptsTo cur .full hdr ∗ cstrPtsTo (cur + 16#64) .full n pad ∗
        ptsTo (cur + 40#64) .full (leBytes64 next)) ⊢
        localeMapNodePtsTo cur .full n next := by
      dsimp only [localeMapNodePtsTo, cstrPtsTo]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜0#8 ∉ n ∧ (cur + 16#64).toNat + n.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗
        ptsTo cur .full hdr ∗ ptsTo (cur + 16#64) .full (n ++ [0#8] ++ pad) ∗
        ptsTo (cur + 40#64) .full (leBytes64 next)) ?_
      refine pure_sepConj_elim_left fun _ => ?_
      refine Entails.trans ?_ (sepExists_intro _ hdr)
      refine Entails.trans ?_ (sepExists_intro _ pad)
      sep_frame
    have hCachePack : (localeMapNodePtsTo cur .full n next ∗ localeCachePtsTo next rest) ⊢
        localeCachePtsTo cur ((cur, n) :: rest) := by
      dsimp only [localeCachePtsTo]; refine Entails.trans ?_ (sepExists_intro _ next); sep_frame
    prog_steps_block
    prog_branch_false by simp [beq_eq_false_iff_ne.mpr hp0]
    prog_steps_block
    have hcstr : ptsTo (cur + 16#64) .full (n ++ [0#8] ++ pad) ⊢ cstrPtsTo (cur + 16#64) .full n pad := by
      unfold cstrPtsTo; sep_frame
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (cur + 16#64) .full (n ++ [0#8] ++ pad) ∗
      (cstrPtsTo srcPtr dqSrc s sTail ∗
        ptsTo cur .full hdr ∗ ptsTo (cur + 40#64) .full (leBytes64 next) ∗
        localeCachePtsTo next rest ∗ R)) ?_
    refine Entails.trans (sepConj_mono_left _ hcstr) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      cstrPtsTo srcPtr dqSrc s sTail ∗ cstrPtsTo (cur + 16#64) .full n pad ∗
      (ptsTo cur .full hdr ∗ ptsTo (cur + 40#64) .full (leBytes64 next) ∗
        localeCachePtsTo next rest ∗ R)) ?_
    refine wpOps_call_strcmp (by simp [envGetList, envGet]) ?_
    prog_steps_block
    by_cases hzero : bytesCmp s n = 0#32
    · rw [ite_true_of (by simp [hzero])]
      have hfind : localeCacheFind s ((cur, n) :: rest) = some cur := by
        simp [localeCacheFind, (bytesCmp_eq_zero_iff h0 hn0).mp hzero]
      refine Entails.trans ?_ (hHit cur hfind)
      refine Entails.trans (by sep_perm : _ ⊢
        cstrPtsTo srcPtr dqSrc s sTail ∗
        ((ptsTo cur .full hdr ∗ cstrPtsTo (cur + 16#64) .full n pad ∗
          ptsTo (cur + 40#64) .full (leBytes64 next)) ∗
          localeCachePtsTo next rest) ∗ R) ?_
      exact sepConj_mono_right _ (sepConj_mono_left _
        (Entails.trans (sepConj_mono_left _ hNodePack) hCachePack))
    · rw [ite_false_of (fun h => hzero (beq_iff_eq.mp h))]
      have hne : s ≠ n := fun hsn => hzero ((bytesCmp_eq_zero_iff h0 hn0).mpr hsn)
      have hfind : localeCacheFind s ((cur, n) :: rest) = localeCacheFind s rest := by
        simp [localeCacheFind, beq_eq_false_iff_ne.mpr (Ne.symm hne)]
      prog_enter; prog_pure_n 2; prog_load; prog_term
      have hPreNext : (cstrPtsTo srcPtr dqSrc s sTail ∗ cstrPtsTo (cur + 16#64) .full n pad ∗
          ptsTo cur .full hdr ∗ ptsTo (cur + 40#64) .full (leBytes64 next) ∗
          localeCachePtsTo next rest ∗ R) ⊢
          (cstrPtsTo srcPtr dqSrc s sTail ∗ localeCachePtsTo next rest ∗
            (localeMapNodePtsTo cur .full n next ∗ R)) :=
        Entails.trans (by sep_perm : _ ⊢
          cstrPtsTo srcPtr dqSrc s sTail ∗ localeCachePtsTo next rest ∗
          ((ptsTo cur .full hdr ∗ cstrPtsTo (cur + 16#64) .full n pad ∗
            ptsTo (cur + 40#64) .full (leBytes64 next)) ∗ R))
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hNodePack)))
      have hPackBack : (cstrPtsTo srcPtr dqSrc s sTail ∗ localeCachePtsTo next rest ∗
          localeMapNodePtsTo cur .full n next ∗ R) ⊢
          (cstrPtsTo srcPtr dqSrc s sTail ∗ localeCachePtsTo cur ((cur, n) :: rest) ∗ R) :=
        Entails.trans (by sep_perm : _ ⊢
          cstrPtsTo srcPtr dqSrc s sTail ∗
          (localeMapNodePtsTo cur .full n next ∗ localeCachePtsTo next rest) ∗ R)
          (sepConj_mono_right _ (sepConj_mono_left _ hCachePack))
      refine Entails.trans hPreNext (ih next (localeMapNodePtsTo cur .full n next ∗ R)
        (fun pHit hf => Entails.trans hPackBack (hHit pHit (by rw [hfind]; exact hf)))
        (fun hf => Entails.trans hPackBack (hMiss (by rw [hfind]; exact hf))))

private theorem split_hdr16 (addr : BitVec 64) (hdr : List (BitVec 8)) (hlen : hdr.length = 16) :
    ptsTo addr .discarded hdr ⊢
      ptsTo addr .discarded (hdr.take 8) ∗ ptsTo (addr + 8#64) .discarded (hdr.drop 8) := by
  have hne : hdr ≠ [] := by intro h; simp [h] at hlen
  refine Entails.trans (Entails.trans (Entails.of_eq (pers_dup _))
    (sepConj_mono (ptsTo_va_bound hne) (Entails.refl _))) (pure_sepConj_elim_left fun _ => ?_)
  have hlen1 : (hdr.take 8).length = 8 := by simp [hlen]
  have hsp := ptsTo_append (addr := addr) (dq := .discarded) (bs1 := hdr.take 8) (bs2 := hdr.drop 8) (by simp [hlen])
  rw [List.take_append_drop, hlen1] at hsp; exact Entails.of_eq hsp

private theorem split_raw48 (p : BitVec 64) (raw : List (BitVec 8)) (k : Nat)
    (hraw : raw.length = 48) (hk : k ≤ 23) :
    ptsTo p .full raw ⊢
      ptsTo p .full (raw.take 8) ∗
      ptsTo (p + 8#64) .full ((raw.drop 8).take 8) ∗
      ptsTo (p + 16#64) .full ((raw.drop 16).take k) ∗
      ptsTo (p + BitVec.ofNat 64 k + 16#64) .full [raw.getD (16 + k) 0#8] ∗
      ptsTo (p + 16#64 + BitVec.ofNat 64 k + 1#64) .full ((raw.drop (17 + k)).take (23 - k)) ∗
      ptsTo (p + 40#64) .full (raw.drop 40) := by
  have heq1 : raw = raw.take 8 ++ raw.drop 8 := (List.take_append_drop 8 raw).symm
  have heq2 : raw.drop 8 = (raw.drop 8).take 8 ++ raw.drop 16 := by
    rw [← List.drop_drop (i := 8) (j := 8), List.take_append_drop]
  have heq3 : raw.drop 16 = (raw.drop 16).take k ++ raw.drop (16 + k) := by
    rw [← show (raw.drop 16).drop k = raw.drop (16 + k) by rw [List.drop_drop, Nat.add_comm], List.take_append_drop]
  have hlt16k : 16 + k < raw.length := by omega
  have heq4 : raw.drop (16 + k) = [raw.getD (16 + k) 0#8] ++ raw.drop (17 + k) := by
    rw [List.drop_eq_getElem_cons hlt16k, show raw[16 + k]'hlt16k = raw.getD (16 + k) 0#8 by simp [List.getD, hlt16k],
      show 16 + k + 1 = 17 + k by omega]; rfl
  have heq5 : raw.drop (17 + k) = (raw.drop (17 + k)).take (23 - k) ++ raw.drop 40 := by
    rw [← show (raw.drop (17 + k)).drop (23 - k) = raw.drop 40 by rw [List.drop_drop, show 17 + k + (23 - k) = 40 by omega],
      List.take_append_drop]
  have h1 := ptsTo_append (addr := p) (dq := .full) (bs1 := raw.take 8) (bs2 := raw.drop 8) (by simp [hraw])
  have h2 := ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := (raw.drop 8).take 8) (bs2 := raw.drop 16) (by simp [hraw])
  have h3 := ptsTo_append (addr := p + 16#64) (dq := .full) (bs1 := (raw.drop 16).take k) (bs2 := raw.drop (16 + k)) (by simp [hraw]; omega)
  have h4 := ptsTo_append (addr := p + 16#64 + BitVec.ofNat 64 k) (dq := .full) (bs1 := [raw.getD (16 + k) 0#8]) (bs2 := raw.drop (17 + k)) (by simp [hraw]; omega)
  have h5 := ptsTo_append (addr := p + 16#64 + BitVec.ofNat 64 k + 1#64) (dq := .full) (bs1 := (raw.drop (17 + k)).take (23 - k)) (bs2 := raw.drop 40) (by simp [hraw]; omega)
  have hl1 : (raw.take 8).length = 8 := by simp [hraw]
  have hl2 : ((raw.drop 8).take 8).length = 8 := by simp [hraw]
  have hl3 : ((raw.drop 16).take k).length = k := by simp [hraw]; omega
  have hl5 : ((raw.drop (17 + k)).take (23 - k)).length = 23 - k := by simp [hraw]; omega
  have ha16 : p + 8#64 + 8#64 = p + 16#64 := by bv_omega
  have ha16k : p + 16#64 + BitVec.ofNat 64 k = p + BitVec.ofNat 64 k + 16#64 := by bv_omega
  have ha40 : p + 16#64 + BitVec.ofNat 64 k + 1#64 + BitVec.ofNat 64 (23 - k) = p + 40#64 := by
    have : 16 + k + 1 + (23 - k) = 40 := by omega
    bv_omega
  rw [← heq1, hl1] at h1; rw [← heq2, hl2, ha16] at h2; rw [← heq3, hl3] at h3
  rw [← heq4, List.length_singleton] at h4; rw [← heq5, hl5, ha40] at h5
  rw [h1, h2, h3, h4, h5, ha16k]; sep_perm

private theorem join_node_name (p : BitVec 64) (s pad : List (BitVec 8))
    (hlen : s.length ≤ 23) (hpad : s.length + 1 + pad.length = 24) :
    (ptsTo (p + 16#64) .full s ∗
      ptsTo (p + BitVec.ofNat 64 s.length + 16#64) .full [0#8] ∗
      ptsTo (p + 16#64 + BitVec.ofNat 64 s.length + 1#64) .full pad) ⊢
      ptsTo (p + 16#64) .full (s ++ [0#8] ++ pad) := by
  have ha : p + 16#64 + BitVec.ofNat 64 s.length = p + BitVec.ofNat 64 s.length + 16#64 := by bv_omega
  have h1 := ptsTo_append (addr := p + 16#64) (dq := .full) (bs1 := s) (bs2 := [0#8] ++ pad) (by simp; omega)
  have h2 := ptsTo_append (addr := p + 16#64 + BitVec.ofNat 64 s.length) (dq := .full) (bs1 := [0#8]) (bs2 := pad) (by simp; omega)
  rw [List.length_singleton] at h2; rw [List.append_assoc, h1, h2, ha]; sep_perm

/-- Allocation & cache-prepend path (`blk 32 -> 33 / 34`). -/
private theorem get_locale_alloc_blk32 {head srcPtr : BitVec 64} {dqSrc : Dfrac} {s sTail : List (BitVec 8)}
    (hcUtf8_neg : pl.symAddr "__c_dot_utf8" ≠ 0xffffffffffffffff#64)
    (hSelNorm : localeNormalizeName (localeSelectRaw cat.toNat val envp entries) = s)
    (h0 : 0#8 ∉ s) (hlen : s.length ≤ 23)
    (hneC : s ≠ strBytesC) (hnePosix : s ≠ strBytesPosix) (hneUtf8 : s ≠ strBytesCDotUtf8)
    (hMiss : localeCacheFind s nodes = none) (hMal : malAllowed) {envRest : SepProp}
    (hFocus : getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries ⊢
      cstrPtsTo srcPtr dqSrc s sTail ∗ envRest)
    (hUnfocus : (cstrPtsTo srcPtr dqSrc s sTail ∗ envRest) ⊢
      getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries) :
    getLocaleState pl valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail envp entries secByte head nodes Pmal ⊢
    (getLocaleBlkCtx onExit pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail
      envp entries secByte nodes malAllowed Pmal Qmal ab).wpBlk 32
      [.int .w64 (cat.zeroExtend 64), .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 s.length),
       .int .w64 (localeCacheHeadAddr pl &&& 18446744073709547520#64)] := by
  let blkCtx := getLocaleBlkCtx onExit pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec
    val valTail envp entries secByte nodes malAllowed Pmal Qmal ab
  have hNotFast : ¬ (s = strBytesC ∨ s = strBytesPosix ∨ s = strBytesCDotUtf8 ∨
      (localeCacheFind s nodes).isSome) := by simp [hneC, hnePosix, hneUtf8, hMiss]
  prog_steps_block
  have hExtMal : blkCtx.ext.calls 11 1 (malloc48V4Spec Pmal Qmal) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hMal, rfl⟩))
  refine wpProgOps_call_ext_gpr1 (by rfl) hExtMal (xs := [48#64]) (by simp [envGetList, envGet]) rfl
    (F := getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries ∗
      ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
      ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗ localeCachePtsTo head nodes)
    (by dsimp only [getLocaleState, getLocaleTail]; sep_frame) fun mRes => ?_
  dsimp only []
  prog_steps_block
  by_cases hm0 : mRes = 0#64
  · subst hm0
    simp only [↓reduceIte, beq_self_eq_true, sepConj_emp]
    prog_steps_block
    have hMalPost0 : Qmal 0#64 ⊢ getLocaleMalPost cat val envp entries nodes nodes Pmal Qmal := by
      dsimp only [getLocaleMalPost]; rw [hSelNorm]; simp only [hNotFast, ↓reduceIte]
      refine Entails.trans ?_ (sepExists_intro _ 0#64)
      exact pure_sepConj_intro_left ⟨fun _ => trivial, fun h => False.elim (h rfl)⟩ (Entails.refl _)
    by_cases hcz : cat = 0#32
    · rw [ite_true_of (by simp [hcz])]
      have hOut : GetLocaleOutcome pl cat
          (localeNormalizeName (localeSelectRaw cat.toNat val envp entries))
          nodes nodes (pl.symAddr "__c_dot_utf8") := by
        rw [hSelNorm]; simp [GetLocaleOutcome, hcUtf8_neg, hneC, hnePosix, hneUtf8, hMiss, hcz]
      exact Entails.trans (by dsimp only [getLocaleTail]; sep_perm) (get_locale_blk23_ok (head := head) (Extra := emp) hOut hMalPost0)
    · rw [ite_false_of (fun h => hcz (beq_iff_eq.mp h))]
      prog_steps_block
      have hOut : GetLocaleOutcome pl cat
          (localeNormalizeName (localeSelectRaw cat.toNat val envp entries))
          nodes nodes 0#64 := by
        rw [hSelNorm]; simp [GetLocaleOutcome, hneC, hnePosix, hneUtf8, hMiss, hcz]
      exact Entails.trans (by dsimp only [getLocaleTail]; sep_perm) (get_locale_blk17_ok (head := head) (Extra := emp) hOut hMalPost0)
  · simp only [hm0, ↓reduceIte]
    rw [ite_false_of (fun h => hm0 (beq_iff_eq.mp h))]
    refine Entails.trans (by dsimp only [getLocaleState, getLocaleTail]; sep_perm : _ ⊢
      (sepExists fun raw : List (BitVec 8) =>
        ⌜mRes ≠ 0xffffffffffffffff#64 ∧ raw.length = 48 ∧ mRes.toNat + 48 ≤ 2 ^ 64⌝ ∗
        ptsTo mRes .full raw) ∗
      getLocaleState pl valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail envp entries secByte head nodes (Qmal mRes)) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun raw => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpNeg, hrawLen, hpBd⟩ => ?_
    have hHdrDup : getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries ⊢
        getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries ∗
        (sepExists fun hdr : List (BitVec 8) =>
          ⌜hdr.length = 16⌝ ∗ ptsTo (pl.symAddr "__c_dot_utf8") .discarded hdr) := by
      unfold getLocaleEnvBundle; exact Entails.trans (sepConj_mono_left _ (rodata_hdr_extract pl)) (by sep_perm)
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hHdrDup)) ?_
    refine Entails.trans (by dsimp only [getLocaleState, getLocaleTail]; sep_perm : _ ⊢
      (sepExists fun hdr : List (BitVec 8) =>
        ⌜hdr.length = 16⌝ ∗ ptsTo (pl.symAddr "__c_dot_utf8") .discarded hdr) ∗
      (ptsTo mRes .full raw ∗
        getLocaleState pl valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail envp entries secByte head nodes (Qmal mRes))) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun hdr => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hhdrLen => ?_
    refine Entails.trans (sepConj_mono (split_hdr16 _ hdr hhdrLen)
      (sepConj_mono (split_raw48 mRes raw s.length hrawLen hlen) (sepConj_mono_left _ hFocus))) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      cstrPtsTo srcPtr dqSrc s sTail ∗
      ptsTo (pl.symAddr "__c_dot_utf8") .discarded (hdr.take 8) ∗
      ptsTo (pl.symAddr "__c_dot_utf8" + 8#64) .discarded (hdr.drop 8) ∗
      ptsTo mRes .full (raw.take 8) ∗
      ptsTo (mRes + 8#64) .full ((raw.drop 8).take 8) ∗
      ptsTo (mRes + 16#64) .full ((raw.drop 16).take s.length) ∗
      ptsTo (mRes + BitVec.ofNat 64 s.length + 16#64) .full [raw.getD (16 + s.length) 0#8] ∗
      ptsTo (mRes + 16#64 + BitVec.ofNat 64 s.length + 1#64) .full ((raw.drop (17 + s.length)).take (23 - s.length)) ∗
      ptsTo (mRes + 40#64) .full (raw.drop 40) ∗
      envRest ∗ getLocaleTail pl dqSec secByte head nodes (Qmal mRes)) ?_
    unfold cstrPtsTo; rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, hsrcBd⟩ => ?_
    have hSrcSplit := ptsTo_append (addr := srcPtr) (dq := dqSrc) (bs1 := s) (bs2 := [0#8] ++ sTail) (by simp; omega)
    rw [List.append_assoc, hSrcSplit]
    have hHdr0 : hdr.take 8 = leBytes64 (AsmCore.word64OfBytesLE (hdr.take 8) 0) := (leBytes64_word64OfBytesLE_len8 (by simp [hhdrLen])).symm
    have hHdr1 : hdr.drop 8 = leBytes64 (AsmCore.word64OfBytesLE (hdr.drop 8) 0) := (leBytes64_word64OfBytesLE_len8 (by simp [hhdrLen])).symm
    have hRaw0 : raw.take 8 = leBytes64 (AsmCore.word64OfBytesLE (raw.take 8) 0) := (leBytes64_word64OfBytesLE_len8 (by simp [hrawLen])).symm
    have hRaw1 : (raw.drop 8).take 8 = leBytes64 (AsmCore.word64OfBytesLE ((raw.drop 8).take 8) 0) := (leBytes64_word64OfBytesLE_len8 (by simp [hrawLen])).symm
    have hRaw5 : raw.drop 40 = leBytes64 (AsmCore.word64OfBytesLE (raw.drop 40) 0) := (leBytes64_word64OfBytesLE_len8 (by simp [hrawLen])).symm
    rw [hHdr0, hHdr1, hRaw0, hRaw1, hRaw5]
    prog_enter; prog_pure_n 14
    rw [progArch_symAddr_arm64]
    simp only [getLocaleExt_symAddr, getLocaleSymAddr]
    prog_load; prog_store; prog_pure_n 2; prog_load; prog_pure_n 2; prog_store; prog_pure_n 4
    have hExtCpy : blkCtx.ext.calls 12 3 (memcpyV4Spec dqSrc ((raw.drop 16).take s.length) s) :=
      Or.inr (Or.inr (Or.inr ⟨rfl, rfl, dqSrc, (raw.drop 16).take s.length, s, rfl⟩))
    have hLenToNat : (BitVec.ofNat 64 s.length).toNat = s.length := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hm16Bd : (mRes + 16#64).toNat + s.length ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add]; have h16 : (16#64 : BitVec 64).toNat = 16 := rfl
      rw [h16, Nat.mod_eq_of_lt (by omega)]; omega
    refine wpProgOps_call_ext_gpr1 (by rfl) hExtCpy
      (xs := [mRes + 16#64, srcPtr, BitVec.ofNat 64 s.length])
      (by simp [envGetList, envGet]) rfl
      (F := ptsTo (srcPtr + BitVec.ofNat 64 s.length) dqSrc ([0#8] ++ sTail) ∗
        ptsTo (pl.symAddr "__c_dot_utf8") .discarded (leBytes64 (AsmCore.word64OfBytesLE (hdr.take 8) 0)) ∗
        ptsTo (pl.symAddr "__c_dot_utf8" + 8#64) .discarded (leBytes64 (AsmCore.word64OfBytesLE (hdr.drop 8) 0)) ∗
        ptsTo mRes .full (leBytes64 (AsmCore.word64OfBytesLE (hdr.take 8) 0)) ∗
        ptsTo (mRes + 8#64) .full (leBytes64 (AsmCore.word64OfBytesLE (hdr.drop 8) 0)) ∗
        ptsTo (mRes + BitVec.ofNat 64 s.length + 16#64) .full [raw.getD (16 + s.length) 0#8] ∗
        ptsTo (mRes + 16#64 + BitVec.ofNat 64 s.length + 1#64) .full ((raw.drop (17 + s.length)).take (23 - s.length)) ∗
        ptsTo (mRes + 40#64) .full (leBytes64 (AsmCore.word64OfBytesLE (raw.drop 40) 0)) ∗
        envRest ∗ getLocaleTail pl dqSec secByte head nodes (Qmal mRes))
      (by
        dsimp only [Val.encodeLE, Val.as64]
        have hCpyPure : (raw.drop 16 |>.take s.length).length = (BitVec.ofNat 64 s.length).toNat ∧
            s.length = (BitVec.ofNat 64 s.length).toNat ∧
            (mRes + 16#64).toNat + (BitVec.ofNat 64 s.length).toNat ≤ 2 ^ 64 ∧
            srcPtr.toNat + (BitVec.ofNat 64 s.length).toNat ≤ 2 ^ 64 :=
          ⟨by simp [hrawLen, hLenToNat]; omega, by simp [hLenToNat],
           by rw [hLenToNat]; exact hm16Bd, by rw [hLenToNat]; omega⟩
        exact Entails.trans (pure_sepConj_intro_left hCpyPure (Entails.refl _)) (by sep_perm)) fun _rCpy => ?_
    dsimp only []
    prog_pure_n 3; prog_store; prog_pure_n 4
    rw [progArch_symAddr_arm64]; simp only [getLocaleExt_symAddr, getLocaleSymAddr]
    rw [show pl.atomAddr loc_head_4881AtomId = localeCacheHeadAddr pl from rfl, bv64_page_add_lo12]
    dsimp only [getLocaleTail]
    prog_load; prog_pure_n 2; prog_store; prog_pure_n 4
    rw [progArch_symAddr_arm64]; simp only [getLocaleExt_symAddr, getLocaleSymAddr]
    rw [show pl.atomAddr loc_head_4881AtomId = localeCacheHeadAddr pl from rfl, bv64_page_add_lo12]
    prog_store; prog_term
    rw [leBytes64_word64OfBytesLE_len8 (by simp [hhdrLen]), leBytes64_word64OfBytesLE_len8 (by simp [hhdrLen])]
    have hHdrJoin : (ptsTo mRes .full (hdr.take 8) ∗ ptsTo (mRes + 8#64) .full (hdr.drop 8)) ⊢
        ptsTo mRes .full hdr := by
      have hsp := ptsTo_append (addr := mRes) (dq := .full) (bs1 := hdr.take 8) (bs2 := hdr.drop 8) (by simp [hhdrLen])
      rw [List.take_append_drop, show (hdr.take 8).length = 8 by simp [hhdrLen]] at hsp; exact Entails.of_eq hsp.symm
    have hSrcJoin : (ptsTo srcPtr dqSrc s ∗ ptsTo (srcPtr + BitVec.ofNat 64 s.length) dqSrc ([0#8] ++ sTail)) ⊢
        cstrPtsTo srcPtr dqSrc s sTail := by
      unfold cstrPtsTo; rw [List.append_assoc, hSrcSplit]; sep_frame
    let padNode := (raw.drop (17 + s.length)).take (23 - s.length)
    have hPadLen : s.length + 1 + padNode.length = 24 := by dsimp only [padNode]; simp [hrawLen]; omega
    have hOut : GetLocaleOutcome pl cat
        (localeNormalizeName (localeSelectRaw cat.toNat val envp entries))
        nodes ((mRes, s) :: nodes) mRes := by
      rw [hSelNorm]; simp [GetLocaleOutcome, hpNeg, hneC, hnePosix, hneUtf8, hMiss, hm0]
    have hMalPost1 : Qmal mRes ⊢ getLocaleMalPost cat val envp entries nodes ((mRes, s) :: nodes) Pmal Qmal := by
      dsimp only [getLocaleMalPost]; rw [hSelNorm]; simp only [hNotFast, ↓reduceIte]
      refine Entails.trans ?_ (sepExists_intro _ mRes)
      exact pure_sepConj_intro_left ⟨fun h => False.elim (hm0 h), fun _ => rfl⟩ (Entails.refl _)
    refine Entails.trans ?_
      (get_locale_blk18_ok (newNodes := (mRes, s) :: nodes) (newHead := mRes) (res := mRes)
        (PmalPost := Qmal mRes)
        (Extra := ptsTo (pl.symAddr "__c_dot_utf8") .discarded (hdr.take 8) ∗
          ptsTo (pl.symAddr "__c_dot_utf8" + 8#64) .discarded (hdr.drop 8) ∗ ⌜_rCpy = mRes + 16#64⌝)
        hOut hMalPost1)
    refine Entails.trans (by sep_perm : _ ⊢
      ((ptsTo srcPtr dqSrc s ∗ ptsTo (srcPtr + BitVec.ofNat 64 s.length) dqSrc ([0#8] ++ sTail)) ∗ envRest) ∗
      ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
      ptsTo (localeCacheHeadAddr pl) .full (leBytes64 mRes) ∗
      ((ptsTo mRes .full (hdr.take 8) ∗ ptsTo (mRes + 8#64) .full (hdr.drop 8)) ∗
        (ptsTo (mRes + 16#64) .full s ∗
          ptsTo (mRes + BitVec.ofNat 64 s.length + 16#64) .full [0#8] ∗
          ptsTo (mRes + 16#64 + BitVec.ofNat 64 s.length + 1#64) .full padNode) ∗
        ptsTo (mRes + 40#64) .full (leBytes64 head) ∗ localeCachePtsTo head nodes) ∗
      Qmal mRes ∗
      (ptsTo (pl.symAddr "__c_dot_utf8") .discarded (hdr.take 8) ∗
        ptsTo (pl.symAddr "__c_dot_utf8" + 8#64) .discarded (hdr.drop 8) ∗ ⌜_rCpy = mRes + 16#64⌝)) ?_
    refine sepConj_mono (Entails.trans (sepConj_mono_left _ hSrcJoin) hUnfocus)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ ?_)))
    refine Entails.trans (sepConj_mono hHdrJoin (sepConj_mono_left _ (join_node_name mRes s padNode hlen hPadLen))) ?_
    exact pack_locale_node_and_cache mRes s hdr padNode head nodes hm0 hpNeg h0 hlen hhdrLen hPadLen hpBd

/-- Custom locale path (`blk 25 -> 26 -> 29 -> 30 -> 32`): cache walk + `MUSL_LOCPATH` + alloc. -/
private theorem get_locale_custom_blk25 {head srcPtr : BitVec 64} {dqSrc : Dfrac} {s sTail : List (BitVec 8)}
    (hNoLocpath : envLookup strBytesMuslLocpath entries = 0#64)
    (hcUtf8_neg : pl.symAddr "__c_dot_utf8" ≠ 0xffffffffffffffff#64)
    (hSelNorm : localeNormalizeName (localeSelectRaw cat.toNat val envp entries) = s)
    (h0 : 0#8 ∉ s) (hlen : s.length ≤ 23)
    (hneC : s ≠ strBytesC) (hnePosix : s ≠ strBytesPosix) (hneUtf8 : s ≠ strBytesCDotUtf8)
    (hMalOfMiss : localeCacheFind s nodes = none → malAllowed) {envRest : SepProp}
    (hFocus : getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries ⊢
      cstrPtsTo srcPtr dqSrc s sTail ∗ envRest)
    (hUnfocus : (cstrPtsTo srcPtr dqSrc s sTail ∗ envRest) ⊢
      getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries) :
    getLocaleState pl valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail envp entries secByte head nodes Pmal ⊢
    (getLocaleBlkCtx onExit pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail
      envp entries secByte nodes malAllowed Pmal Qmal ab).wpBlk 25
      [.int .w64 (cat.zeroExtend 64), .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 s.length)] := by
  prog_enter; prog_pure_n 7
  rw [progArch_symAddr_eq]
  simp only [getLocaleBlkCtx, getLocaleExt_symAddr, getLocaleSymAddr]
  rw [show pl.atomAddr loc_head_4881AtomId = localeCacheHeadAddr pl from rfl]
  dsimp only [getLocaleState, getLocaleTail]
  prog_load; prog_term
  refine Entails.trans (sepConj_mono_left _ hFocus) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    cstrPtsTo srcPtr dqSrc s sTail ∗ localeCachePtsTo head nodes ∗
    (envRest ∗ ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
      ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗ Pmal)) ?_
  refine get_locale_cache_loop h0 nodes head _ ?_ ?_
  · intro p hfind
    prog_steps_block
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (localeCachePtsTo_find_ne s head nodes hfind))) ?_
    refine Entails.trans (by dsimp only [getLocaleTail]; sep_perm : _ ⊢
      ⌜p ≠ 0#64 ∧ p ≠ 0xffffffffffffffff#64⌝ ∗
      ((cstrPtsTo srcPtr dqSrc s sTail ∗ envRest) ∗
        getLocaleTail pl dqSec secByte head nodes (Pmal ∗ emp))) ?_
    refine pure_sepConj_elim_left fun ⟨_, hpNeg⟩ => ?_
    have hOut : GetLocaleOutcome pl cat
        (localeNormalizeName (localeSelectRaw cat.toNat val envp entries)) nodes nodes p := by
      rw [hSelNorm]; simp [GetLocaleOutcome, hpNeg, hneC, hnePosix, hneUtf8, hfind]
    have hMalHit : Pmal ⊢ getLocaleMalPost cat val envp entries nodes nodes Pmal Qmal := by
      dsimp only [getLocaleMalPost]; rw [hSelNorm, hfind]; simp only [Option.isSome_some, or_true, ↓reduceIte]
      exact Entails.refl _
    exact Entails.trans (sepConj_mono_left _ hUnfocus) (get_locale_blk18_ok (Extra := emp) hOut hMalHit)
  · intro hMiss
    refine Entails.trans (by dsimp only [getLocaleTail]; sep_perm : _ ⊢
      (cstrPtsTo srcPtr dqSrc s sTail ∗ envRest) ∗ getLocaleTail pl dqSec secByte head nodes Pmal) ?_
    refine Entails.trans (sepConj_mono_left _ hUnfocus) ?_
    have hAlloc := get_locale_alloc_blk32 (onExit := onExit) (pl := pl) (cat := cat) (valPtr := valPtr)
      (dqVal := dqVal) (dqEnvPtr := dqEnvPtr) (dqArr := dqArr) (dqStr := dqStr) (dqSec := dqSec)
      (val := val) (valTail := valTail) (envp := envp) (entries := entries)
      (secByte := secByte) (head := head) (nodes := nodes)
      (malAllowed := malAllowed) (Pmal := Pmal) (Qmal := Qmal) (ab := ab)
      hcUtf8_neg hSelNorm h0 hlen hneC hnePosix hneUtf8 hMiss (hMalOfMiss hMiss) hFocus hUnfocus
    prog_enter; prog_pure_n 7
    rw [progArch_symAddr_arm64]; simp only [getLocaleExt_symAddr, getLocaleSymAddr]
    dsimp only [getLocaleTail]
    prog_steps_block
    by_cases hsec : secByte = 0#8
    · rw [ite_false_of (by rw [hsec]; decide)]
      prog_steps_block
      rw [progArch_symAddr_arm64]; simp only [getLocaleExt_symAddr, getLocaleSymAddr]
      refine wpOps_call_getenv (by simp [envGetList, envGet]; rfl) (rodata_locpath_extract pl) fun rLoc hrLoc => ?_
      have hr0 : rLoc = 0#64 := by rw [hrLoc, hNoLocpath]; split <;> rfl
      subst hr0
      prog_pure_n 2; prog_term; prog_term
      exact hAlloc
    · rw [ite_true_of (by simp only [bne_iff_ne]; intro h; apply hsec; bv_omega)]
      exact hAlloc

/-- Name dispatch (`blk 1 -> 2 -> 13..24 -> 25`): validates `s` (non-empty, `0#8 ∉ s`),
    handles `"C"`, `"C.UTF-8"`, `"POSIX"`, or falls through to `get_locale_custom_blk25`. -/
private theorem get_locale_dispatch_blk1 {head srcPtr : BitVec 64} {dqSrc : Dfrac}
    {s sTail : List (BitVec 8)}
    (hNoLocpath : envLookup strBytesMuslLocpath entries = 0#64)
    (hcUtf8_neg : pl.symAddr "__c_dot_utf8" ≠ 0xffffffffffffffff#64)
    (hSelEq : localeSelectRaw cat.toNat val envp entries = s)
    (h0 : 0#8 ∉ s) (hne : s ≠ [])
    (hMalOfCustom :
      localeNormalizeName s ≠ strBytesC ∧ localeNormalizeName s ≠ strBytesPosix ∧
      localeNormalizeName s ≠ strBytesCDotUtf8 ∧
      localeCacheFind (localeNormalizeName s) nodes = none → malAllowed)
    {envRest : SepProp}
    (hFocus : getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries ⊢
      cstrPtsTo srcPtr dqSrc s sTail ∗ envRest)
    (hUnfocus : (cstrPtsTo srcPtr dqSrc s sTail ∗ envRest) ⊢
      getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries) :
    getLocaleState pl valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail envp entries secByte head nodes Pmal ⊢
    (getLocaleBlkCtx onExit pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail
      envp entries secByte nodes malAllowed Pmal Qmal ab).wpBlk 1
      [.int .w64 (cat.zeroExtend 64),
       .int .w64 (BitVec.zeroExtend 64 ((s ++ [0#8]).getD 0 0#8)),
       .int .w64 srcPtr] := by
  let blkCtx := getLocaleBlkCtx onExit pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec
    val valTail envp entries secByte nodes malAllowed Pmal Qmal ab
  have hSelNorm : localeNormalizeName (localeSelectRaw cat.toNat val envp entries) =
      localeNormalizeName s := congrArg localeNormalizeName hSelEq
  have hMalFast : ∀ (hF : localeNormalizeName s = strBytesC ∨
      localeNormalizeName s = strBytesPosix ∨ localeNormalizeName s = strBytesCDotUtf8),
      Pmal ⊢ getLocaleMalPost cat val envp entries nodes nodes Pmal Qmal := fun hF => by
    dsimp only [getLocaleMalPost]; rw [hSelNorm]
    have hCond : localeNormalizeName s = strBytesC ∨ localeNormalizeName s = strBytesPosix ∨
        localeNormalizeName s = strBytesCDotUtf8 ∨ (localeCacheFind (localeNormalizeName s) nodes).isSome := by
      rcases hF with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    rw [ite_true_of hCond]; exact Entails.refl _
  -- Shared `blk 21` handler when `curS ∈ {"C.UTF-8", "POSIX"}` and `localeNormalizeName s = curS`
  have hBlk21 : ∀ (curPtr : BitVec 64) (dqCur : Dfrac) (curS curTail : List (BitVec 8))
      (hCur : curS = strBytesCDotUtf8 ∨ curS = strBytesPosix)
      (hNorm : localeNormalizeName s = curS) (curRest : SepProp)
      (hCurUnf : (cstrPtsTo curPtr dqCur curS curTail ∗ curRest) ⊢
        getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries),
      (cstrPtsTo curPtr dqCur curS curTail ∗ curRest ∗ getLocaleTail pl dqSec secByte head nodes Pmal) ⊢
      blkCtx.wpBlk 21 [.int .w64 (cat.zeroExtend 64), .int .w64 curPtr] :=
    fun curPtr dqCur curS curTail hCur hNorm curRest hCurUnf => by
      have hFast : localeNormalizeName s = strBytesC ∨ localeNormalizeName s = strBytesPosix ∨
          localeNormalizeName s = strBytesCDotUtf8 := by
        rcases hCur with rfl | rfl
        · exact Or.inr (Or.inr hNorm)
        · exact Or.inr (Or.inl hNorm)
      have hPackExit : (cstrPtsTo curPtr dqCur curS curTail ∗ curRest ∗
          getLocaleTail pl dqSec secByte head nodes Pmal) ⊢
          (getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries ∗
            getLocaleTail pl dqSec secByte head nodes (Pmal ∗ emp)) :=
        Entails.trans (by dsimp only [getLocaleTail]; sep_perm : _ ⊢
          (cstrPtsTo curPtr dqCur curS curTail ∗ curRest) ∗
          getLocaleTail pl dqSec secByte head nodes (Pmal ∗ emp))
          (sepConj_mono_left _ hCurUnf)
      prog_steps_block
      by_cases hcz : cat = 0#32
      · rw [ite_false_of (by rw [hcz]; decide)]
        have hlen1 : 1 ≤ curS.length := by rcases hCur with rfl | rfl <;> decide
        prog_enter; prog_pure_n 2
        refine wpOps_load_cstr_byte1 (by simp [envGet]) hlen1 ?_
        prog_steps_block
        rcases hCur with rfl | rfl
        · rw [show (strBytesCDotUtf8 ++ [0#8]).getD 1 0#8 = 0x2e#8 by decide, ite_false_of (by decide)]
          have hOut : GetLocaleOutcome pl cat
              (localeNormalizeName (localeSelectRaw cat.toNat val envp entries))
              nodes nodes (pl.symAddr "__c_dot_utf8") := by
            rw [hSelNorm, hNorm]
            simp [GetLocaleOutcome, hcUtf8_neg, show strBytesCDotUtf8 ≠ strBytesC by decide,
              show strBytesCDotUtf8 ≠ strBytesPosix by decide, hcz]
          exact Entails.trans hPackExit (get_locale_blk23_ok (Extra := emp) hOut (hMalFast hFast))
        · rw [show (strBytesPosix ++ [0#8]).getD 1 0#8 = 0x4f#8 by decide, ite_true_of (by decide)]
          have hOut : GetLocaleOutcome pl cat
              (localeNormalizeName (localeSelectRaw cat.toNat val envp entries)) nodes nodes 0#64 := by
            rw [hSelNorm, hNorm]; simp [GetLocaleOutcome]
          exact Entails.trans hPackExit (get_locale_blk17_ok (Extra := emp) hOut (hMalFast hFast))
      · rw [ite_true_of (bne_iff_ne.mpr hcz)]
        have hOut : GetLocaleOutcome pl cat
            (localeNormalizeName (localeSelectRaw cat.toNat val envp entries)) nodes nodes 0#64 := by
          rw [hSelNorm, hNorm]
          rcases hCur with rfl | rfl
          · simp [GetLocaleOutcome, show strBytesCDotUtf8 ≠ strBytesC by decide,
              show strBytesCDotUtf8 ≠ strBytesPosix by decide, hcz]
          · simp [GetLocaleOutcome]
        exact Entails.trans hPackExit (get_locale_blk17_ok (Extra := emp) hOut (hMalFast hFast))
  -- Shared `blk 20` handler: compares `curPtr` against `"C.UTF-8"`, then `"POSIX"`, else `blk 25`
  have hBlk20 : ∀ (curPtr : BitVec 64) (dqCur : Dfrac) (curS curTail : List (BitVec 8))
      (curLen64 : BitVec 64)
      (hCur0 : 0#8 ∉ curS) (hNorm : localeNormalizeName s = curS) (hneC : curS ≠ strBytesC)
      (hCustomInfo : curS ≠ strBytesCDotUtf8 → curS ≠ strBytesPosix →
        curLen64 = BitVec.ofNat 64 curS.length ∧ curS.length ≤ 23)
      (curRest : SepProp)
      (hCurFoc : getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries ⊢
        cstrPtsTo curPtr dqCur curS curTail ∗ curRest)
      (hCurUnf : (cstrPtsTo curPtr dqCur curS curTail ∗ curRest) ⊢
        getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries),
      getLocaleState pl valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail envp entries secByte head nodes Pmal ⊢
      blkCtx.wpBlk 20
        [.int .w64 (pl.atomAddr get_locale_str1_8_off0AtomId &&& 18446744073709547520#64),
         .int .w64 (cat.zeroExtend 64), .int .w64 curPtr, .int .w64 curLen64] :=
    fun curPtr dqCur curS curTail curLen64 hCur0 hNorm hneC hCustomInfo curRest hCurFoc hCurUnf => by
      have hOff0Dup : getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries ⊢
          getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries ∗
          cstrPtsTo (pl.atomAddr get_locale_str1_8_off0AtomId) .discarded strBytesCDotUtf8 [] := by
        unfold getLocaleEnvBundle; exact Entails.trans (sepConj_mono_left _ (rodata_c_dot_utf8_cstr pl)) (by sep_perm)
      refine Entails.trans (sepConj_mono_left _ (Entails.trans hOff0Dup (sepConj_mono_left _ hCurFoc))) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        cstrPtsTo curPtr dqCur curS curTail ∗
        cstrPtsTo (pl.atomAddr get_locale_str1_8_off0AtomId) .discarded strBytesCDotUtf8 [] ∗
        (curRest ∗ getLocaleTail pl dqSec secByte head nodes Pmal)) ?_
      prog_enter; prog_pure_n 6
      rw [progArch_symAddr_eq]
      simp only [blkCtx, getLocaleBlkCtx, getLocaleExt_symAddr, getLocaleSymAddr]
      rw [bv64_page_add_lo12]
      refine wpOps_call_strcmp (by simp [envGetList, envGet]) ?_
      prog_steps_block
      have h0Utf8 : 0#8 ∉ strBytesCDotUtf8 := by decide
      by_cases hEqU : bytesCmp curS strBytesCDotUtf8 = 0#32
      · rw [ite_false_of (by simp [hEqU])]
        refine Entails.trans (by sep_cancel : _ ⊢
          cstrPtsTo curPtr dqCur curS curTail ∗ curRest ∗ getLocaleTail pl dqSec secByte head nodes Pmal) ?_
        exact hBlk21 curPtr dqCur curS curTail (Or.inl ((bytesCmp_eq_zero_iff hCur0 h0Utf8).mp hEqU)) hNorm curRest hCurUnf
      · rw [ite_true_of (by simp [bne_iff_ne, hEqU])]
        have hNeU : curS ≠ strBytesCDotUtf8 := fun h => hEqU ((bytesCmp_eq_zero_iff hCur0 h0Utf8).mpr h)
        have hSwapPosix : (cstrPtsTo curPtr dqCur curS curTail ∗
            cstrPtsTo (pl.atomAddr get_locale_str1_8_off0AtomId) .discarded strBytesCDotUtf8 [] ∗
            (curRest ∗ getLocaleTail pl dqSec secByte head nodes Pmal)) ⊢
            (cstrPtsTo curPtr dqCur curS curTail ∗
            cstrPtsTo (pl.atomAddr get_locale_str1_8_off18AtomId) .discarded strBytesPosix [] ∗
            (curRest ∗ getLocaleTail pl dqSec secByte head nodes Pmal)) := by
          have hPosixDup : getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries ⊢
              getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries ∗
              cstrPtsTo (pl.atomAddr get_locale_str1_8_off18AtomId) .discarded strBytesPosix [] := by
            unfold getLocaleEnvBundle; exact Entails.trans (sepConj_mono_left _ (rodata_posix_cstr pl)) (by sep_perm)
          refine Entails.trans (by sep_cancel : _ ⊢
            (cstrPtsTo curPtr dqCur curS curTail ∗ curRest) ∗ getLocaleTail pl dqSec secByte head nodes Pmal) ?_
          refine Entails.trans (sepConj_mono_left _ (Entails.trans hCurUnf (Entails.trans hPosixDup (sepConj_mono_left _ hCurFoc)))) ?_
          sep_perm
        refine Entails.trans hSwapPosix ?_
        prog_enter; prog_pure_n 9
        rw [progArch_symAddr_arm64]; simp only [getLocaleExt_symAddr, getLocaleSymAddr]
        refine wpOps_call_strcmp (by simp [envGetList, envGet]) ?_
        prog_steps_block
        have h0Posix : 0#8 ∉ strBytesPosix := by decide
        by_cases hEqP : bytesCmp curS strBytesPosix = 0#32
        · rw [ite_true_of (by simp [hEqP])]
          refine Entails.trans (by sep_cancel : _ ⊢
            cstrPtsTo curPtr dqCur curS curTail ∗ curRest ∗ getLocaleTail pl dqSec secByte head nodes Pmal) ?_
          exact hBlk21 curPtr dqCur curS curTail (Or.inr ((bytesCmp_eq_zero_iff hCur0 h0Posix).mp hEqP)) hNorm curRest hCurUnf
        · rw [ite_false_of (by simp [hEqP])]
          have hNeP : curS ≠ strBytesPosix := fun h => hEqP ((bytesCmp_eq_zero_iff hCur0 h0Posix).mpr h)
          have ⟨hLenEq, hLen23⟩ := hCustomInfo hNeU hNeP
          rw [hLenEq]
          refine Entails.trans (by sep_cancel : _ ⊢
            (cstrPtsTo curPtr dqCur curS curTail ∗ curRest) ∗ getLocaleTail pl dqSec secByte head nodes Pmal) ?_
          refine Entails.trans (sepConj_mono_left _ hCurUnf) ?_
          exact get_locale_custom_blk25 hNoLocpath hcUtf8_neg (hSelNorm.trans hNorm) hCur0 hLen23 hneC hNeP hNeU
            (fun hMiss => hMalOfCustom ⟨by rw [hNorm]; exact hneC, by rw [hNorm]; exact hNeP,
              by rw [hNorm]; exact hNeU, by rw [hNorm]; exact hMiss⟩)
            hCurFoc hCurUnf
  -- Enter `blk 1`, focus `srcPtr`, open `cstrPtsTo`, run `get_locale_scan_loop`
  refine Entails.trans (sepConj_mono_left _ hFocus) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    cstrPtsTo srcPtr dqSrc s sTail ∗ (envRest ∗ getLocaleTail pl dqSec secByte head nodes Pmal)) ?_
  unfold cstrPtsTo; rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, hsrcBd⟩ => ?_
  have hRepackState : (ptsTo srcPtr dqSrc (s ++ [0#8] ++ sTail) ∗
      (envRest ∗ getLocaleTail pl dqSec secByte head nodes Pmal)) ⊢
      getLocaleState pl valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail envp entries secByte head nodes Pmal := by
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo srcPtr dqSrc (s ++ [0#8] ++ sTail) ∗ envRest) ∗ getLocaleTail pl dqSec secByte head nodes Pmal) ?_
    refine sepConj_mono_left _ (Entails.trans (sepConj_mono_left _ ?_) hUnfocus)
    unfold cstrPtsTo; sep_frame
  have hFall19 : ∀ (scanLen64 : BitVec 64) (hNormU : localeNormalizeName s = strBytesCDotUtf8),
      (ptsTo srcPtr dqSrc (s ++ [0#8] ++ sTail) ∗ (envRest ∗ getLocaleTail pl dqSec secByte head nodes Pmal)) ⊢
      blkCtx.wpBlk 19 [.int .w64 (cat.zeroExtend 64), .int .w64 scanLen64] := fun scanLen64 hNormU => by
    prog_enter; prog_pure_n 7
    rw [progArch_symAddr_eq]
    simp only [blkCtx, getLocaleBlkCtx, getLocaleExt_symAddr, getLocaleSymAddr]
    prog_term
    refine Entails.trans hRepackState ?_
    exact hBlk20 (pl.atomAddr get_locale_str1_8_off0AtomId) .discarded strBytesCDotUtf8 []
      scanLen64 (by decide) hNormU (by decide) (fun h _ => False.elim (h rfl))
      (getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries)
      (by unfold getLocaleEnvBundle; exact Entails.trans (sepConj_mono_left _ (rodata_c_dot_utf8_cstr pl)) (by sep_perm))
      (sepConj_elim_right _ _)
  prog_enter; prog_pure_n 5; prog_term
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 ((s ++ [0#8]).getD 0 0#8))) =
      BitVec.zeroExtend 64 ((s ++ [0#8]).getD 0 0#8) by bv_omega]
  refine get_locale_scan_loop h0 0 (by omega) (Nat.zero_le _) ?_
  -- `blk 13`: check `s[0] == '.'`
  prog_steps_block
  by_cases hDot : (s ++ [0#8]).getD 0 0#8 = 0x2e#8
  · rw [ite_true_of (by rw [hDot]; decide)]
    exact hFall19 _ (by rw [localeNormalizeName, ← cstr_head_append hne, hDot]; simp)
  · rw [ite_false_of (by
      have h : (BitVec.truncate 32 (BitVec.zeroExtend 64 ((s ++ [0#8]).getD 0 0#8)) == 46#32) = false := by
        simp only [beq_eq_false_iff_ne]; intro h; apply hDot; bv_omega
      rw [h]; decide)]
    have hndot : s.getD 0 0#8 ≠ 0x2e#8 := by rw [← cstr_head_append hne]; exact hDot
    have ⟨_, hleS⟩ := localeScanFrom_le s 0 (by omega) (by omega) h0
    prog_enter; prog_pure_n 1
    refine wpOps_load_cstr_byte (i := localeScanFrom s 0) (by simp [envGet]) hleS ?_
    prog_steps_block
    by_cases hNul : (s ++ [0#8]).getD (localeScanFrom s 0) 0#8 = 0#8
    · rw [ite_false_of (by rw [hNul]; decide)]
      have ⟨hlenEq, hlen23⟩ := localeScanLen_eq_len_of_nul h0 hNul
      have hNormS : localeNormalizeName s = s := by
        rw [localeNormalizeName, beq_eq_false_iff_ne.mpr hndot]
        change (if (false || ((s ++ [0#8]).getD (localeScanFrom s 0) 0#8 != 0#8)) = true
          then strBytesCDotUtf8 else s) = s
        rw [hNul]; rfl
      rw [show localeScanFrom s 0 = s.length from hlenEq]
      prog_steps_block
      rw [progArch_symAddr_eq]
      simp only [getLocaleBlkCtx, getLocaleExt_symAddr, getLocaleSymAddr]
      by_cases hC0 : (s ++ [0#8]).getD 0 0#8 = 0x43#8
      · rw [ite_false_of (by rw [hC0]; decide)]
        have hlen1 : 1 ≤ s.length := by cases s with | nil => exact False.elim (hne rfl) | cons _ _ => simp
        prog_enter; prog_pure_n 2
        refine wpOps_load_cstr_byte (i := 1) (by simp [envGet]) hlen1 ?_
        prog_steps_block
        by_cases hC1 : (s ++ [0#8]).getD 1 0#8 = 0#8
        · rw [ite_false_of (by rw [hC1]; decide)]
          have hNormC : localeNormalizeName s = strBytesC := hNormS.trans ((cstr_eq_C_iff h0 hC0).mp hC1)
          have hOut : GetLocaleOutcome pl cat
              (localeNormalizeName (localeSelectRaw cat.toNat val envp entries)) nodes nodes 0#64 := by
            rw [hSelNorm, hNormC]; simp [GetLocaleOutcome]
          refine Entails.trans hRepackState ?_
          exact Entails.trans (by dsimp only [getLocaleState, getLocaleTail]; sep_perm)
            (get_locale_blk17_ok (head := head) (Extra := emp) hOut (hMalFast (Or.inl hNormC)))
        · rw [ite_true_of (by simp only [bne_iff_ne]; intro h; apply hC1; bv_omega)]
          refine Entails.trans hRepackState ?_
          exact hBlk20 srcPtr dqSrc s sTail (BitVec.ofNat 64 s.length) h0 hNormS
            (fun h => hC1 ((cstr_eq_C_iff h0 hC0).mpr h)) (fun _ _ => ⟨rfl, hlen23⟩) envRest hFocus hUnfocus
      · rw [ite_true_of (by simp only [bne_iff_ne]; intro h; apply hC0; bv_omega)]
        refine Entails.trans hRepackState ?_
        exact hBlk20 srcPtr dqSrc s sTail (BitVec.ofNat 64 s.length) h0 hNormS
          (cstr_ne_C_of_head_ne hC0) (fun _ _ => ⟨rfl, hlen23⟩) envRest hFocus hUnfocus
    · rw [ite_true_of (by simp only [bne_iff_ne]; intro h; apply hNul; bv_omega)]
      exact hFall19 _ (by rw [localeNormalizeName, localeScanLen, bne_iff_ne.mpr hNul]; simp)

private theorem getLocaleEnvBundle_focus_env
    (henvNZ : envp ≠ 0#64) (name : List (BitVec 8)) {vp : BitVec 64} {vb : List (BitVec 8)}
    (h : envLookupVal name entries = some (vp, vb)) :
    ∃ R : SepProp,
      (getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries ⊢
        ⌜vp ≠ 0#64⌝ ∗ cstrPtsTo vp dqStr vb [] ∗ R) ∧
      (cstrPtsTo vp dqStr vb [] ∗ R ⊢
        getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries) := by
  obtain ⟨R0, hF, hU⟩ := envArray_extract_cstr envp dqArr dqStr entries henvNZ name h
  refine ⟨localeGetRodataCtx pl ∗ cstrPtsTo valPtr dqVal val valTail ∗
      ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗ R0, ?_, ?_⟩
  · unfold getLocaleEnvBundle
    exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hF))) (by sep_perm)
  · unfold getLocaleEnvBundle
    refine Entails.trans (by sep_perm : _ ⊢
      localeGetRodataCtx pl ∗ cstrPtsTo valPtr dqVal val valTail ∗
      ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗ (cstrPtsTo vp dqStr vb [] ∗ R0)) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hU))

private theorem localeSelectRaw_nil_lang (cat : Nat) (envp : BitVec 64)
    (entries : List (BitVec 64 × List (BitVec 8))) (henv : envp ≠ 0#64)
    (hA : ∀ vp v, envLookupVal strBytesLCAll entries = some (vp, v) → v = [])
    (hC : ∀ vp v, envLookupVal (localeEnvVarName cat) entries = some (vp, v) → v = []) :
    localeSelectRaw cat [] envp entries =
      match envLookupVal strBytesLang entries with
      | some (_, v) => if v ≠ [] then v else strBytesCDotUtf8
      | none => strBytesCDotUtf8 := by
  simp only [localeSelectRaw, ne_eq, not_true_eq_false, ↓reduceIte, henv]
  cases h1 : envLookupVal strBytesLCAll entries with
  | none =>
    cases h2 : envLookupVal (localeEnvVarName cat) entries with
    | none => rfl
    | some pv => rcases pv with ⟨vp, v⟩; simp only [hC vp v h2, not_true_eq_false, ↓reduceIte]; rfl
  | some pv =>
    rcases pv with ⟨vp, v⟩; simp only [hA vp v h1, not_true_eq_false, ↓reduceIte]
    cases h2 : envLookupVal (localeEnvVarName cat) entries with
    | none => rfl
    | some pv => rcases pv with ⟨vp, v⟩; simp only [hC vp v h2, not_true_eq_false, ↓reduceIte]; rfl

/-- Entry block & `getenv` cascade (`blk 0 -> blk 5..12 -> blk 1`): selects the effective
    locale string `localeSelectRaw cat.toNat val envp entries` and dispatches via
    `get_locale_dispatch_blk1`. -/
private theorem get_locale_wp_ok {catRaw head : BitVec 64}
    (hcatRaw : catRaw.truncate 32 = cat) (hcat : cat.toNat < 6)
    (hNoLocpath : envLookup strBytesMuslLocpath entries = 0#64)
    (hcUtf8_neg : pl.symAddr "__c_dot_utf8" ≠ 0xffffffffffffffff#64)
    (hMalOfCustom :
      let norm := localeNormalizeName (localeSelectRaw cat.toNat val envp entries)
      norm ≠ strBytesC ∧ norm ≠ strBytesPosix ∧ norm ≠ strBytesCDotUtf8 ∧
        localeCacheFind norm nodes = none → malAllowed) :
    getLocaleState pl valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail envp entries secByte head nodes Pmal ⊢
    (getLocaleBlkCtx onExit pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail
      envp entries secByte nodes malAllowed Pmal Qmal ab).wpBlk 0
      [.int .w64 catRaw, .int .w64 valPtr] := by
  let blkCtx := getLocaleBlkCtx onExit pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail
    envp entries secByte nodes malAllowed Pmal Qmal ab
  let envMiss (k : List (BitVec 8)) : Prop :=
    ∀ vp v, envLookupVal k entries = some (vp, v) → v = []
  -- Helper: dispatch `"C.UTF-8"` at `blk 1` (used by `blk 11` and `blk 12`)
  have hDispFallback : localeSelectRaw cat.toNat val envp entries = strBytesCDotUtf8 →
      getLocaleState pl valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail envp entries secByte head nodes Pmal ⊢
      blkCtx.wpBlk 1 [.int .w64 (cat.zeroExtend 64), .int .w64 0x43#64,
        .int .w64 (pl.atomAddr get_locale_str1_8_off0AtomId)] := fun hSelU => by
    rw [← show BitVec.zeroExtend 64 ((strBytesCDotUtf8 ++ [0#8]).getD 0 0#8) = 0x43#64 by decide]
    exact get_locale_dispatch_blk1 hNoLocpath hcUtf8_neg hSelU (by decide) (by decide)
      (fun h => hMalOfCustom (by rw [hSelU]; exact h))
      (envRest := getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries)
      (by
        unfold getLocaleEnvBundle
        refine Entails.trans (sepConj_mono_left _ (rodata_c_dot_utf8_cstr pl)) ?_
        change _ ⊢ cstrPtsTo (pl.atomAddr get_locale_str1_8_off0Atom.id) .discarded strBytesCDotUtf8 [] ∗ _
        sep_perm)
      (sepConj_elim_right _ _)
  -- Helper: dispatch an env string `(vp, vb)` at `blk 1`
  have hDispEnv : ∀ (key : List (BitVec 8)) (vp : BitVec 64) (vb : List (BitVec 8)),
      envp ≠ 0#64 → envLookupVal key entries = some (vp, vb) → 0#8 ∉ vb → vb ≠ [] →
      localeSelectRaw cat.toNat val envp entries = vb →
      getLocaleState pl valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail envp entries secByte head nodes Pmal ⊢
      blkCtx.wpBlk 1 [.int .w64 (cat.zeroExtend 64),
        .int .w64 (BitVec.zeroExtend 64 ((vb ++ [0#8]).getD 0 0#8)), .int .w64 vp] :=
    fun key vp vb henvNZ hLook h0vb hnevb hSel => by
      obtain ⟨R, hF, hU⟩ := getLocaleEnvBundle_focus_env henvNZ key hLook
      exact get_locale_dispatch_blk1 hNoLocpath hcUtf8_neg hSel h0vb hnevb
        (fun h => hMalOfCustom (by rw [hSel]; exact h)) (Entails.trans hF (sepConj_elim_right _ _)) hU
  -- Helper: `blk 11` and `blk 12` both load `"C.UTF-8"` and jump to `blk 1`
  have hBlk11 : localeSelectRaw cat.toNat val envp entries = strBytesCDotUtf8 →
      getLocaleState pl valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail envp entries secByte head nodes Pmal ⊢
      blkCtx.wpBlk 11 [.int .w64 (cat.zeroExtend 64)] := fun hSelU => by
    prog_enter; prog_pure_n 10
    rw [progArch_symAddr_eq]
    simp only [blkCtx, getLocaleBlkCtx, getLocaleExt_symAddr, getLocaleSymAddr]
    prog_term; exact hDispFallback hSelU
  have hBlk12 : localeSelectRaw cat.toNat val envp entries = strBytesCDotUtf8 →
      getLocaleState pl valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail envp entries secByte head nodes Pmal ⊢
      blkCtx.wpBlk 12 [.int .w64 (cat.zeroExtend 64)] := fun hSelU => by
    prog_enter; prog_pure_n 10
    rw [progArch_symAddr_eq]
    simp only [blkCtx, getLocaleBlkCtx, getLocaleExt_symAddr, getLocaleSymAddr]
    prog_term; exact hDispFallback hSelU
  -- Helper: shared byte-0 check for `blk 6`, `blk 8`, `blk 10`
  have hCheckEnvByte0 : ∀ (key : List (BitVec 8)) (vp : BitVec 64) (vb : List (BitVec 8))
      (henvNZ : envp ≠ 0#64) (hLook : envLookupVal key entries = some (vp, vb))
      (R : SepProp) (hU : cstrPtsTo vp dqStr vb [] ∗ R ⊢
        getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries)
      (fallBlk : BlockId)
      (hFall : vb = [] →
        getLocaleState pl valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail envp entries secByte head nodes Pmal ⊢
        blkCtx.wpBlk fallBlk [.int .w64 (cat.zeroExtend 64)])
      (hSelOfNe : vb ≠ [] → localeSelectRaw cat.toNat val envp entries = vb),
      (cstrPtsTo vp dqStr vb [] ∗ R ∗ getLocaleTail pl dqSec secByte head nodes Pmal) ⊢
      (if (BitVec.zeroExtend 32 ((vb ++ [0#8]).getD 0 0#8) != 0#32) = true
       then blkCtx.wpBlk 1 [.int .w64 (cat.zeroExtend 64),
         .int .w64 (BitVec.zeroExtend 64 ((vb ++ [0#8]).getD 0 0#8)), .int .w64 vp]
       else blkCtx.wpBlk fallBlk [.int .w64 (cat.zeroExtend 64)]) :=
    fun key vp vb henvNZ hLook R hU fallBlk hFall hSelOfNe => by
      have hRepack : (cstrPtsTo vp dqStr vb [] ∗ R ∗ getLocaleTail pl dqSec secByte head nodes Pmal) ⊢
          (⌜0#8 ∉ vb⌝ ∗
            getLocaleState pl valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail envp entries secByte head nodes Pmal) := by
        refine Entails.trans (sepConj_mono_left _ (cstrPtsTo_dup_no_nul vp dqStr vb [])) ?_
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜0#8 ∉ vb⌝ ∗ ((cstrPtsTo vp dqStr vb [] ∗ R) ∗ getLocaleTail pl dqSec secByte head nodes Pmal)) ?_
        exact sepConj_mono_right _ (sepConj_mono_left _ hU)
      refine Entails.trans hRepack (pure_sepConj_elim_left fun h0vb => ?_)
      by_cases hvbZ : (vb ++ [0#8]).getD 0 0#8 = 0#8
      · rw [ite_false_of (by rw [hvbZ]; decide)]
        exact hFall ((cstr_head_eq_zero_iff h0vb).mp hvbZ)
      · rw [ite_true_of (by simp only [bne_iff_ne]; intro h; apply hvbZ; bv_omega)]
        have hvbNe : vb ≠ [] := fun h => by subst h; exact hvbZ rfl
        exact hDispEnv key vp vb henvNZ hLook h0vb hvbNe (hSelOfNe hvbNe)
  -- Helper: shared `getenv` post-call dispatcher for `blk 5/6`, `blk 7/8`, `blk 9/10`
  have hPostGetenv : ∀ (key : List (BitVec 8)) (hKeyOk : ¬ (key = [] ∨ 0x3d#8 ∈ key))
      (r : BitVec 64)
      (hr : r = if key = [] ∨ 0x3d#8 ∈ key ∨ envp = 0#64 then 0#64 else envLookup key entries)
      (fall0Blk nzBlk fallEmptyBlk : BlockId)
      (hNzStep : ∀ (vp : BitVec 64) (vb : List (BitVec 8)) (R : SepProp),
        (cstrPtsTo vp dqStr vb [] ∗ R ∗ getLocaleTail pl dqSec secByte head nodes Pmal) ⊢
        (if (BitVec.zeroExtend 32 ((vb ++ [0#8]).getD 0 0#8) != 0#32) = true
         then blkCtx.wpBlk 1 [.int .w64 (cat.zeroExtend 64),
           .int .w64 (BitVec.zeroExtend 64 ((vb ++ [0#8]).getD 0 0#8)), .int .w64 vp]
         else blkCtx.wpBlk fallEmptyBlk [.int .w64 (cat.zeroExtend 64)]) →
        (cstrPtsTo vp dqStr vb [] ∗ R ∗ getLocaleTail pl dqSec secByte head nodes Pmal) ⊢
        blkCtx.wpBlk nzBlk [.int .w64 vp, .int .w64 (cat.zeroExtend 64), .int .w64 vp])
      (hFall0 : envp = 0#64 ∨ envMiss key →
        getLocaleState pl valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail envp entries secByte head nodes Pmal ⊢
        blkCtx.wpBlk fall0Blk [.int .w64 (cat.zeroExtend 64)])
      (hFallEmpty : envp ≠ 0#64 → envMiss key →
        getLocaleState pl valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail envp entries secByte head nodes Pmal ⊢
        blkCtx.wpBlk fallEmptyBlk [.int .w64 (cat.zeroExtend 64)])
      (hSelHit : ∀ vp vb, envp ≠ 0#64 → envLookupVal key entries = some (vp, vb) → vb ≠ [] →
        localeSelectRaw cat.toNat val envp entries = vb),
      getLocaleState pl valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail envp entries secByte head nodes Pmal ⊢
      (if (r == 0#64) = true
       then blkCtx.wpBlk fall0Blk [.int .w64 (cat.zeroExtend 64)]
       else blkCtx.wpBlk nzBlk [.int .w64 r, .int .w64 (cat.zeroExtend 64), .int .w64 r]) :=
    fun key hKeyOk r hr fall0Blk nzBlk fallEmptyBlk hNzStep hFall0 hFallEmpty hSelHit => by
      by_cases henv : envp = 0#64
      · have hr0 : r = 0#64 := by rw [hr]; simp [henv]
        rw [hr0, ite_true_of (by decide)]; exact hFall0 (Or.inl henv)
      · cases hLook : envLookupVal key entries with
        | none =>
          have hr0 : r = 0#64 := by rw [hr]; simp [hKeyOk, henv, envLookupVal_eq_none_iff _ _ hLook]
          rw [hr0, ite_true_of (by decide)]
          exact hFall0 (Or.inr (fun _ _ h => by rw [hLook] at h; cases h))
        | some pv =>
          rcases pv with ⟨vp, vb⟩
          have hrVp : r = vp := by rw [hr]; simp [hKeyOk, henv, envLookupVal_some_addr _ _ hLook]
          rw [hrVp]
          obtain ⟨R, hF, hU⟩ := getLocaleEnvBundle_focus_env henv key hLook
          refine Entails.trans (sepConj_mono_left _ hF) ?_
          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hvpNZ => ?_
          rw [sepConj_assoc, ite_false_of (by simp [hvpNZ])]
          exact hNzStep vp vb R (hCheckEnvByte0 key vp vb henv hLook R hU fallEmptyBlk
            (fun hNil => hFallEmpty henv (fun _ _ h => by rw [hLook] at h; cases h; exact hNil))
            (fun hNe => hSelHit vp vb henv hLook hNe))
  -- `blk 9`: `getenv("LANG")`
  have hBlk9 : (val = [] ∧ (envp = 0#64 ∨ (envMiss strBytesLCAll ∧ envMiss (localeEnvVarName cat.toNat)))) →
      getLocaleState pl valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail envp entries secByte head nodes Pmal ⊢
      blkCtx.wpBlk 9 [.int .w64 (cat.zeroExtend 64)] := fun ⟨hvalNil, hPrev⟩ => by
    prog_steps_block
    rw [progArch_symAddr_eq]
    simp only [blkCtx, getLocaleBlkCtx, getLocaleExt_symAddr, getLocaleSymAddr]
    refine wpOps_call_getenv (by simp [envGetList, envGet]; rfl) (rodata_lang_extract pl) fun r hr => ?_
    prog_pure_n 4; prog_term; prog_term
    have hSelU : (envp = 0#64 ∨ envMiss strBytesLang) → localeSelectRaw cat.toNat val envp entries = strBytesCDotUtf8 := by
      intro hM; subst hvalNil
      by_cases henv : envp = 0#64
      · simp [localeSelectRaw, henv]
      · rcases hPrev with h0 | ⟨hA, hC⟩
        · exact False.elim (henv h0)
        · rcases hM with h0 | hL
          · exact False.elim (henv h0)
          · rw [localeSelectRaw_nil_lang cat.toNat envp entries henv hA hC]
            cases h3 : envLookupVal strBytesLang entries with
            | none => rfl
            | some pv => rcases pv with ⟨vp, v⟩; simp [hL vp v h3]
    exact hPostGetenv strBytesLang (by decide) r hr 12 10 11
      (fun _ _ _ hC => by prog_steps_block; refine wpOps_load_cstr_byte0 (by simp [envGet]) ?_; prog_steps_block; exact hC)
      (fun hM => hBlk12 (hSelU hM)) (fun _ hL => hBlk11 (hSelU (Or.inr hL)))
      (fun vp vb henv hLook hNe => by
        subst hvalNil; rcases hPrev with h0 | ⟨hA, hC⟩
        · exact False.elim (henv h0)
        · rw [localeSelectRaw_nil_lang cat.toNat envp entries henv hA hC, hLook]; simp [hNe])
  -- `blk 7`: `getenv(envvars[cat])`
  have hBlk7 : (val = [] ∧ (envp = 0#64 ∨ envMiss strBytesLCAll)) →
      getLocaleState pl valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail envp entries secByte head nodes Pmal ⊢
      blkCtx.wpBlk 7 [.int .w64 (cat.zeroExtend 64)] := fun ⟨hvalNil, hPrev⟩ => by
    prog_steps_block
    rw [progArch_symAddr_eq]
    simp only [blkCtx, getLocaleBlkCtx, getLocaleExt_symAddr, getLocaleSymAddr]
    refine wpOps_call_getenv (by simp [envGetList, envGet, smaddl_envvars_signext _ cat hcat]; rfl)
      (rodata_envvar_extract pl cat hcat) fun r hr => ?_
    prog_pure_n 4; prog_term; prog_term
    exact hPostGetenv (localeEnvVarName cat.toNat) (envvar_nonempty_no_eq cat.toNat hcat) r hr 9 8 9
      (fun _ _ _ hC => by prog_steps_block; refine wpOps_load_cstr_byte0 (by simp [envGet]) ?_; prog_steps_block; exact hC)
      (fun hM => hBlk9 ⟨hvalNil, by
        rcases hPrev with h0 | hA
        · exact Or.inl h0
        · rcases hM with h0 | hC
          · exact Or.inl h0
          · exact Or.inr ⟨hA, hC⟩⟩)
      (fun henv hC => hBlk9 ⟨hvalNil, by
        rcases hPrev with h0 | hA
        · exact False.elim (henv h0)
        · exact Or.inr ⟨hA, hC⟩⟩)
      (fun vp vb henv hLook hNe => by
        subst hvalNil; rcases hPrev with h0 | hA
        · exact False.elim (henv h0)
        · simp only [localeSelectRaw, ne_eq, not_true_eq_false, ↓reduceIte, henv]
          cases h1 : envLookupVal strBytesLCAll entries with
          | none => simp [hLook, hNe]
          | some pv => rcases pv with ⟨vp', v'⟩; simp [hA vp' v' h1, hLook, hNe])
  -- `blk 5`: `getenv("LC_ALL")`
  have hBlk5 : val = [] →
      getLocaleState pl valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail envp entries secByte head nodes Pmal ⊢
      blkCtx.wpBlk 5 [.int .w64 (cat.zeroExtend 64)] := fun hvalNil => by
    prog_steps_block
    rw [progArch_symAddr_eq]
    simp only [blkCtx, getLocaleBlkCtx, getLocaleExt_symAddr, getLocaleSymAddr]
    refine wpOps_call_getenv (by simp [envGetList, envGet]; rfl) (rodata_lc_all_extract pl) fun r hr => ?_
    prog_pure_n 4; prog_term; prog_term
    exact hPostGetenv strBytesLCAll (by decide) r hr 7 6 7
      (fun _ _ _ hC => by prog_steps_block; refine wpOps_load_cstr_byte0 (by simp [envGet]) ?_; prog_steps_block; exact hC)
      (fun hM => hBlk7 ⟨hvalNil, hM⟩) (fun _ hA => hBlk7 ⟨hvalNil, Or.inr hA⟩)
      (fun vp vb henv hLook hNe => by subst hvalNil; simp [localeSelectRaw, henv, hLook, hNe])
  -- Entry `blk 0`: check `val[0]`
  have hValFoc : getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries ⊢
      cstrPtsTo valPtr dqVal val valTail ∗
      (localeGetRodataCtx pl ∗ ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
        (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries)) := by
    unfold getLocaleEnvBundle; sep_perm
  have hValUnf : (cstrPtsTo valPtr dqVal val valTail ∗
      (localeGetRodataCtx pl ∗ ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
        (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries))) ⊢
      getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries := by
    unfold getLocaleEnvBundle; sep_perm
  refine Entails.trans (sepConj_mono_left _ hValFoc) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    cstrPtsTo valPtr dqVal val valTail ∗
    ((localeGetRodataCtx pl ∗ ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
        (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries)) ∗
      getLocaleTail pl dqSec secByte head nodes Pmal)) ?_
  prog_steps_block
  refine wpOps_load_cstr_byte0 (by simp [envGet]) ?_
  prog_steps_block
  have hRepackVal : (cstrPtsTo valPtr dqVal val valTail ∗
      ((localeGetRodataCtx pl ∗ ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
          (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries)) ∗
        getLocaleTail pl dqSec secByte head nodes Pmal)) ⊢
      (⌜0#8 ∉ val⌝ ∗
        getLocaleState pl valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail envp entries secByte head nodes Pmal) := by
    refine Entails.trans (sepConj_mono_left _ (cstrPtsTo_dup_no_nul valPtr dqVal val valTail)) ?_
    dsimp only [getLocaleState, getLocaleEnvBundle]; sep_perm
  refine Entails.trans hRepackVal (pure_sepConj_elim_left fun h0val => ?_)
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 catRaw) = cat.zeroExtend 64 by rw [hcatRaw]]
  by_cases hvalZ : (val ++ [0#8]).getD 0 0#8 = 0#8
  · rw [ite_true_of (by rw [hvalZ]; decide)]
    exact hBlk5 ((cstr_head_eq_zero_iff h0val).mp hvalZ)
  · rw [ite_false_of (by
      have h : (BitVec.zeroExtend 32 ((val ++ [0#8]).getD 0 0#8) == 0#32) = false := by
        simp only [beq_eq_false_iff_ne]; intro h; apply hvalZ; bv_omega
      rw [h]; decide)]
    have hvalNe : val ≠ [] := fun h => by subst h; exact hvalZ rfl
    have hSel : localeSelectRaw cat.toNat val envp entries = val := by simp [localeSelectRaw, hvalNe]
    exact get_locale_dispatch_blk1 hNoLocpath hcUtf8_neg hSel h0val hvalNe
      (fun h => hMalOfCustom (by rw [hSel]; exact h)) hValFoc hValUnf

end LocaleGetBlocks

private def getLocaleV4Spec (pl : LinkPlacement)
    (cat : BitVec 32) (valPtr : BitVec 64) (dqVal dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (val valTail : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (secByte : BitVec 8) (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (Pmal : SepProp) (Qmal : BitVec 64 → SepProp) : V4CallSpec SepProp :=
  mkV4GprSpec 0 2 1
    (fun xs =>
      match xs with
      | [a0, a1] =>
        ⌜a0.truncate 32 = cat ∧ cat.toNat < 6 ∧ a1 = valPtr ∧
          envLookup strBytesMuslLocpath entries = 0#64 ∧
          pl.symAddr "__c_dot_utf8" ≠ 0#64 ∧ pl.symAddr "__c_dot_utf8" ≠ 0xffffffffffffffff#64⌝ ∗
        cstrPtsTo valPtr dqVal val valTail ∗
        ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
        (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
        ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
        ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗
        localeCachePtsTo head nodes ∗
        Pmal
      | _ => ⌜False⌝)
    (fun _ rs =>
      match rs with
      | [r0] => getLocalePost pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec
          val valTail envp entries secByte nodes Pmal Qmal [.int .w64 r0]
      | _ => ⌜False⌝)

private theorem get_locale_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : LocaleGetPlacement pl)
    (hStrcmp : ∀ p1 p2 dq1 dq2 s1 s2 t1 t2,
      AbiCallOk onExit (pl.symAddr "strcmp") ctxDeps (strcmpSpec p1 p2 dq1 dq2 s1 s2 t1 t2))
    (hGetenv : ∀ namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries,
      AbiCallOk onExit (pl.symAddr "getenv") ctxDeps
        (getenvSpec pl namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries))
    (hMemcpy : ∀ dq dstBs srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctxDeps (memcpySpec dq dstBs srcBs))
    (cat : BitVec 32) (valPtr : BitVec 64) (dqVal dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (val valTail : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (secByte : BitVec 8) (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (malStk : Nat) (Pmal : SepProp) (Qmal : BitVec 64 → SepProp)
    (hMalloc48 :
      let norm := localeNormalizeName (localeSelectRaw cat.toNat val envp entries)
      norm ≠ strBytesC ∧ norm ≠ strBytesPosix ∧ norm ≠ strBytesCDotUtf8 ∧
        localeCacheFind norm nodes = none →
      AbiCallOk onExit (pl.symAddr "__libc_malloc") (localeGetCodeCtx pl ∗ ctxDeps)
        (localeMalloc48Spec malStk Pmal Qmal)) :
    AbiCallOk onExit (pl.symAddr "__get_locale") (localeGetCodeCtx pl ∗ ctxDeps)
      (getLocaleSpec pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail
        envp entries secByte head nodes malStk Pmal Qmal) := by
  let malAllowed : Prop :=
    let norm := localeNormalizeName (localeSelectRaw cat.toNat val envp entries)
    norm ≠ strBytesC ∧ norm ≠ strBytesPosix ∧ norm ≠ strBytesCDotUtf8 ∧
      localeCacheFind norm nodes = none
  let ext := getLocaleExt pl dqEnvPtr dqArr dqStr envp entries malAllowed Pmal Qmal
  let v4Spec := getLocaleV4Spec pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec
    val valTail envp entries secByte head nodes Pmal Qmal
  have hExt : ∀ s cId c sig' sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      callConvToCallSig? c (getLocaleStackOf malStk s) .sysv = some sig' →
      (localeGetCodeCtx pl ∗ ctxDeps) ⊢
        FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp) :=
    getLocaleExt_sound onExit pl hStrcmp hGetenv hMemcpy dqEnvPtr dqArr dqStr
      envp entries malStk malAllowed Pmal Qmal hMalloc48
  have hSig : callConvToCallSig? (aapcs64CallConv 2 1 0 0 false)
      (getLocaleStackOf malStk getLocaleSelfSym) .sysv =
      some (.c 2 1 (0x170 + max 80 malStk) .sysv) :=
    callConvToCallSig?_aapcs64C 2 1 (0x170 + max 80 malStk) .sysv (by omega) (by omega)
  have hEntry : ext.symAddr getLocaleSelfSym = pl.symAddr "__get_locale" :=
    hPl.1.symm
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (getLocaleStackOf malStk s) .sysv = some sig' →
        envCtx.calls s cId sp →
        (localeGetCodeCtx pl ∗ ctxDeps) ⊢
          FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr getLocaleSelfSym)
        (localeGetCodeCtx pl ∗ ctxDeps) envCtx (aapcs64CallConv 2 1 0 0 false)
        (getLocaleStackOf malStk getLocaleSelfSym) .sysv getLocale_l2 :=
    fun envCtx hSym hInd hConv hEnv =>
      getLocale_lower_sound onExit pl hPl malStk ext rfl rfl envCtx hSym hInd hConv hEnv
  have hWp : ∀ args, ((localeGetCodeCtx pl ∗ ctxDeps) ∗ v4Spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased getLocaleProg ext { tlsBase := 0#64 } (fun o _ => onExit o)
        getLocaleSelfSym getLocale_l2.cc args (v4Spec.post args) := fun args => by
    have hFalse : ∀ {Q : SepProp}, ((localeGetCodeCtx pl ∗ ctxDeps) ∗ ⌜False⌝) ⊢ Q := fun {Q} => by
      rw [sepConj_comm]; exact pure_sepConj_elim_left False.elim
    match args with
    | [.int .w64 catRaw, .int .w64 a1] =>
      dsimp only [v4Spec, getLocaleV4Spec, mkV4GprSpec, matchGprList]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜catRaw.truncate 32 = cat ∧ cat.toNat < 6 ∧ a1 = valPtr ∧
          envLookup strBytesMuslLocpath entries = 0#64 ∧
          pl.symAddr "__c_dot_utf8" ≠ 0#64 ∧
          pl.symAddr "__c_dot_utf8" ≠ 0xffffffffffffffff#64⌝ ∗
        (localeGetCodeCtx pl ∗ ctxDeps) ∗
        cstrPtsTo valPtr dqVal val valTail ∗
        ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
        (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
        ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
        ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗
        localeCachePtsTo head nodes ∗ Pmal) ?_
      refine pure_sepConj_elim_left fun ⟨hcatRaw, hcat, ha1, hNoLoc, _, hcUtf8_neg⟩ => ?_
      subst a1
      have hPostEq' : (fun rets =>
          matchGprList 1 rets fun rs =>
            match rs with
            | [r0] => getLocalePost pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec
                val valTail envp entries secByte nodes Pmal Qmal [.int .w64 r0]
            | _ => ⌜False⌝) =
          getLocalePost pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec
            val valTail envp entries secByte nodes Pmal Qmal := by
        funext rets
        rcases rets with _ | ⟨v, _ | _⟩
        · rfl
        · cases v with | int w _ => cases w <;> rfl | _ => rfl
        · cases v with | int w _ => cases w <;> rfl | _ => rfl
      rw [hPostEq']
      refine wpProgCall_enter (A := arm64V4Arch) (P := getLocaleProg)
        (mf := { fn := getLocale_l2, cc := getLocale_l2.cc })
        (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
      have hDropCtx : ((localeGetCodeCtx pl ∗ ctxDeps) ∗
          cstrPtsTo valPtr dqVal val valTail ∗
          ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
          (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
          ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
          ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗
          localeCachePtsTo head nodes ∗ Pmal) ⊢
          (getLocaleEnvBundle pl valPtr dqVal dqEnvPtr dqArr dqStr val valTail envp entries ∗
            ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
            ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗
            localeCachePtsTo head nodes ∗ Pmal) := by
        unfold localeGetCodeCtx getLocaleEnvBundle; sep_cancel
      refine Entails.trans (sepConj_elim_left _ _) (Entails.trans hDropCtx ?_)
      exact get_locale_wp_ok hcatRaw hcat hNoLoc hcUtf8_neg (fun h => h)
    | [v0] =>
      cases v0 with
      | int w _ => cases w <;> exact hFalse
      | _ => exact hFalse
    | v0 :: v1 :: _ :: _ =>
      cases v0 with
      | int w0 _ =>
        cases w0 <;> (cases v1 with | int w1 _ => cases w1 <;> exact hFalse | _ => exact hFalse)
      | _ => exact hFalse
    | [] | [.int .w8 _, _] | [.int .w16 _, _] | [.int .w32 _, _]
    | [.bool _, _] | [.v128 _, _]
    | [.int .w64 _, .int .w8 _] | [.int .w64 _, .int .w16 _] | [.int .w64 _, .int .w32 _]
    | [.int .w64 _, .bool _] | [.int .w64 _, .v128 _] =>
      exact hFalse
  have hOk := abiCallOk_of_singleMidFn_noTpidr_ctx (ext := ext) (stackOf := getLocaleStackOf malStk)
    (sym := getLocaleSelfSym) (ccId := getLocale_l2.cc) (cc := aapcs64CallConv 2 1 0 0 false)
    (fn := getLocale_l2) (spec := v4Spec)
    hExt (by rw [getLocale_l2_cc_eq]; exact getLocale_ccTable_lookup_0) hSig hLower hWp
  rw [hEntry] at hOk
  exact hOk

/-! ## 5. Public Interface & Entry Theorem -/

public def mkLocaleGetIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : LocaleGetPlacement pl)
    (hStrcmp : ∀ p1 p2 dq1 dq2 s1 s2 t1 t2,
      AbiCallOk onExit (pl.symAddr "strcmp") ctxDeps (strcmpSpec p1 p2 dq1 dq2 s1 s2 t1 t2))
    (hGetenv : ∀ namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries,
      AbiCallOk onExit (pl.symAddr "getenv") ctxDeps
        (getenvSpec pl namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries))
    (hMemcpy : ∀ dq dstBs srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctxDeps (memcpySpec dq dstBs srcBs)) :
    LocaleGetIface onExit pl where
  ctx := localeGetCodeCtx pl ∗ ctxDeps
  ctx_persistent := inferInstance
  get_locale := fun cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail envp entries
      secByte head nodes malStk Pmal Qmal hMalloc48 =>
    get_locale_atom_ok onExit pl hPl hStrcmp hGetenv hMemcpy cat valPtr dqVal dqEnvPtr dqArr dqStr
      dqSec val valTail envp entries secByte head nodes malStk Pmal Qmal hMalloc48

public theorem mkLocaleGetIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : LocaleGetPlacement pl)
    (hStrcmp : ∀ p1 p2 dq1 dq2 s1 s2 t1 t2,
      AbiCallOk onExit (pl.symAddr "strcmp") ctxDeps (strcmpSpec p1 p2 dq1 dq2 s1 s2 t1 t2))
    (hGetenv : ∀ namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries,
      AbiCallOk onExit (pl.symAddr "getenv") ctxDeps
        (getenvSpec pl namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries))
    (hMemcpy : ∀ dq dstBs srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctxDeps (memcpySpec dq dstBs srcBs)) :
    (mkLocaleGetIface onExit pl hPl hStrcmp hGetenv hMemcpy).ctx =
      localeGetCodeCtx pl ∗ ctxDeps := by rfl

/-! ## 6. Standalone `getenv` Corollary (Zero `strerror` Dependency) -/

/-- Standalone placement-generic `AbiCallOk` proof for `getenv(const char *name)` using only
    `CodeAtomLoaded getenvAtom pl`, `GotSlotFrozen pl (TargetRef.sym "__environ" false)`,
    `__strchrnul`, and `strncmp` — with no `strerror` dependency. -/
public theorem getenv_standalone_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hSym : pl.symAddr "getenv" = pl.atomAddr getenvAtom.id)
    (hVenChrnul : pl.veneerAt getenvAtom.id 24 = none)
    (hVenStrncmp : pl.veneerAt getenvAtom.id 100 = none)
    (hChrnul : ∀ ptr dq s pad,
      AbiCallOk onExit (pl.symAddr "__strchrnul") ctxDeps (strchrnulSpec ptr dq s pad))
    (hStrncmp : ∀ p1 p2 dq1 dq2 s1 s2 t1 t2 n,
      AbiCallOk onExit (pl.symAddr "strncmp") ctxDeps (strncmpSpec p1 p2 dq1 dq2 s1 s2 t1 t2 n))
    (namePtr : BitVec 64) (dqName dqEnvPtr dqArr dqStr : Dfrac)
    (name pad : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8))) :
    AbiCallOk onExit (pl.symAddr "getenv")
      ((CodeAtomLoaded getenvAtom pl ∗ GotSlotFrozen pl (TargetRef.sym "__environ" false)) ∗ ctxDeps)
      (getenvSpec pl namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries) := by
  refine AbiCallOk.mono_ctx ?_
    (getenv_sym_ok namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries
      hSym hVenChrnul hVenStrncmp
      (hChrnul namePtr dqName name pad)
      (fun p2 s2 => hStrncmp namePtr p2 dqName dqStr name s2 pad [] name.length))
  have hDup : ctxDeps ⊢ ctxDeps ∗ ctxDeps := Entails.of_eq (pers_dup ctxDeps)
  exact Entails.trans (sepConj_mono_right _ hDup) (by sep_perm)

@[fn_spec "__get_locale"]
public theorem get_locale_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : LocaleGetPlacement pl)
    (hStrcmp : ∀ p1 p2 dq1 dq2 s1 s2 t1 t2,
      AbiCallOk onExit (pl.symAddr "strcmp") ctxDeps (strcmpSpec p1 p2 dq1 dq2 s1 s2 t1 t2))
    (hGetenv : ∀ namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries,
      AbiCallOk onExit (pl.symAddr "getenv") ctxDeps
        (getenvSpec pl namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries))
    (hMemcpy : ∀ dq dstBs srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctxDeps (memcpySpec dq dstBs srcBs))
    (cat : BitVec 32) (valPtr : BitVec 64) (dqVal dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (val valTail : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (secByte : BitVec 8) (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (malStk : Nat) (Pmal : SepProp) (Qmal : BitVec 64 → SepProp)
    (hMalloc48 :
      let norm := localeNormalizeName (localeSelectRaw cat.toNat val envp entries)
      norm ≠ strBytesC ∧ norm ≠ strBytesPosix ∧ norm ≠ strBytesCDotUtf8 ∧
        localeCacheFind norm nodes = none →
      AbiCallOk onExit (pl.symAddr "__libc_malloc") (localeGetCodeCtx pl ∗ ctxDeps)
        (localeMalloc48Spec malStk Pmal Qmal)) :
    AbiCallOk onExit (pl.symAddr "__get_locale") (localeGetCodeCtx pl ∗ ctxDeps)
      (getLocaleSpec pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail
        envp entries secByte head nodes malStk Pmal Qmal) :=
  get_locale_atom_ok onExit pl hPl hStrcmp hGetenv hMemcpy cat valPtr dqVal dqEnvPtr dqArr dqStr
    dqSec val valTail envp entries secByte head nodes malStk Pmal Qmal hMalloc48

end VerifiedLibraries.MuslRust
