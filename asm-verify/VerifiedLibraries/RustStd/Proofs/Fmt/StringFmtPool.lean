/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Pure.Decimal
public import VerifiedLibraries.RustStd.Proofs.Alloc.DoReservePool
public import VerifiedLibraries.RustStd.Proofs.Fmt.WritePrefix
public import VerifiedLibraries.RustStd.Proofs.Fmt.FmtWrite
public import VerifiedLibraries.RustStd.Proofs.Fmt.PadIntegral
public import VerifiedLibraries.RustStd.Proofs.Fmt.PadIntegralSigned
public import VerifiedLibraries.RustStd.Proofs.Fmt.DisplaySigned
public import VerifiedLibraries.RustStd.Proofs.Fmt.StringWriteTemplates
public import VerifiedLibraries.RustStd.Proofs.Fmt.FormatInner

import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.Fmt.DisplayUsize

/-!
# Finite-Budget `String` Formatting Over `RawVecPoolOps` (`VerifiedLibraries.RustStd.Proofs.Fmt.StringFmtPool`)

Instantiates `FmtWriteGuardedVtable` and `FmtWriteGuardedStrCharVtable` for an owning `String`
(`RustVecU8AtPtr`) backed by a pool-polymorphic `RawVecPoolOps B onExit pl` and `liballoc`'s
`<String as core::fmt::Write>` vtable (`allocStringFmtVtableAtom`), then lifts the ProofLib V5
contracts of:
1. `core::fmt::Formatter::pad_integral` (unpadded non-negative fast path),
2. `<usize / u64 as core::fmt::Display>::fmt` (unpadded fast path),
3. `<i32 as core::fmt::Display>::fmt` (both non-negative without `write_char` and full signed
   including `INT32_MIN`),
directly to finite-budget `AbiCallOk` and ProofLib V2 `FnSpecAt` theorems with zero duplicated
symbolic execution.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

public section

/-! ## 1. Finite-Budget `String` Writer State & Guarded Vtables -/

/-- Abstract writer state for a heap-backed `String` (`RustVecU8AtPtr`) over pool state `B`. -/
structure StringPoolFmtState (B : Type) where
  cap : Nat
  bs  : List (BitVec 8)
  b   : B

/-- Deterministic state update after appending `addBs` to a `String` backed by `ops`. -/
@[expose] def stringPoolStep {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (s : StringPoolFmtState B) (addBs : List (BitVec 8)) :
    StringPoolFmtState B where
  cap := optGrowU8Cap s.cap s.bs.length addBs.length
  bs  := s.bs ++ addBs
  b   := ops.afterWriteU8 s.b s.cap s.bs.length addBs.length

/-- Budget and length precondition for appending `addBs` to a `String` backed by `ops`. -/
@[expose] def stringPoolCanWrite {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (maxReq : Nat) (s : StringPoolFmtState B)
    (addBs : List (BitVec 8)) : Prop :=
  s.bs.length + addBs.length < 2 ^ 64 ∧
  ops.CanWriteU8 s.b s.cap s.bs.length addBs.length maxReq

/-- Stack requirement of `liballoc`'s `<String as core::fmt::Write>::{write_str, write_char}` over `ops`. -/
@[expose] def stringPoolWriteStackNeed {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) : Nat :=
  48 + (96 + Nat.max ops.allocStackNeed ops.reallocStackNeed)

/-- Separation-logic receiver ownership for a `String` in state `s` over `ops`. -/
@[expose] def stringPoolRecv {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (maxReq : Nat)
    (outStrPtr : BitVec 64) (s : StringPoolFmtState B) (failed : Bool) : SepProp :=
  ⌜failed = false⌝ ∗
  ∃ₛ ptr : BitVec 64,
    RustVecU8AtPtr ops.Block outStrPtr s.cap ptr s.bs maxReq ∗
    ops.Heap s.b

/-- Deterministic non-failing write transition relation for `stringPoolFmtVtable`. -/
@[expose] def stringPoolOnWrite {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl)
    (s : StringPoolFmtState B) (addBs : List (BitVec 8))
    (s' : StringPoolFmtState B) (failed : Bool) : Prop :=
  failed = false ∧ s' = stringPoolStep ops s addBs

/-- Bundled `liballoc` `String::write_str` code/vtable/relocation assumptions over `pl`. -/
structure AllocStringWriteStrCtx {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (ctx : SepProp) : Prop where
  hops_ctx     : ctx ⊢ ops.Ctx
  hvt          : ctx ⊢ RODataAtomLoaded allocStringFmtVtableAtom pl
  hcode_ws     : ctx ⊢ CodeAtomLoaded
    rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom pl
  hcode_dr     : ctx ⊢ CodeAtomLoaded
    rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom pl
  hcode_fg     : ctx ⊢ CodeAtomLoaded
    rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom pl
  hven_ws      : ∀ off, pl.veneerAt
    rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom.id off = none
  hven_dr      : pl.veneerAt
    rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom.id 0x40 = none
  hven_realloc : pl.veneerAt
    rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id 0x28 = none
  hven_shim    : pl.veneerAt
    rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id 0x54 = none
  hven_alloc   : pl.veneerAt
    rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id 0x60 = none
  hmemcpy      : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)

/-- Extended assumptions adding `liballoc`'s `String::write_char` atom and veneer-freedom. -/
structure AllocStringWriteStrCharCtx {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (ctx : SepProp)
    : Prop extends AllocStringWriteStrCtx ops ctx where
  hcode_wc : ctx ⊢ CodeAtomLoaded
    rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write10write_charAtom pl
  hven_wc  : ∀ off, pl.veneerAt
    rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write10write_charAtom.id off = none

end

private theorem char_ofNat_toNat_lt128 {n : Nat} (h : n < 128) :
    (Char.ofNat n).toNat = n := by
  have hv : n.isValidChar := by simp [Nat.isValidChar]; omega
  simp [Char.ofNat, hv, Char.ofNatAux, Char.toNat]

private theorem utf8Char_ofNat_ascii {ch : BitVec 32} (h : ch.toNat < 0x80) :
    Pure.utf8Char (Char.ofNat ch.toNat) = [ch.truncate 8] := by
  have hval : (Char.ofNat ch.toNat).toNat = ch.toNat := char_ofNat_toNat_lt128 h
  simp only [Pure.utf8Char, hval, h, ↓reduceIte]
  congr 1

private theorem char_ofNat_toNat_ascii {ch : BitVec 32} (h : ch.toNat < 0x80) :
    BitVec.ofNat 32 (Char.ofNat ch.toNat).toNat = ch := by
  rw [char_ofNat_toNat_lt128 h]
  apply BitVec.eq_of_toNat_eq
  simp

public section

/-- Guarded `core::fmt::Write` vtable for an owning `String` backed by `ops : RawVecPoolOps`. -/
@[expose] def stringPoolFmtVtable {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (hws : AllocStringWriteStrCtx ops ctx)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) :
    FmtWriteGuardedVtable onExit ctx (StringPoolFmtState B) where
  vtablePtr := pl.atomAddr allocStringFmtVtableAtom.id
  writeStrFn := pl.atomAddr
    rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom.id
  stackNeed := stringPoolWriteStackNeed ops
  recv := stringPoolRecv ops maxReq
  onWrite := stringPoolOnWrite ops
  canWrite := stringPoolCanWrite ops maxReq
  hvtable_slot := Entails.trans hws.hvt (alloc_string_vtable_write_str_ptr pl)
  hwrite_str := fun dataPtr strPtr dq bs s hcan => by
    rw [AbiCallOk.def_iff]
    intro rb cap hsp hcap
    dsimp only [fmtWriteStrSpec, stringPoolRecv, stringPoolWriteStackNeed] at hcap ⊢
    refine Reaches.mono_pre
      (P' := (∃ₛ oldPtr : BitVec 64,
          RustVecU8AtPtr ops.Block dataPtr s.cap oldPtr s.bs maxReq ∗ ops.Heap s.b) ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ⌜rb.x0 = dataPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
            strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
          ptsTo strPtr dq bs ∗ ⌜false = false⌝))
      (by sep_perm) ?_
    rw [AtomSep.sepExists_sepConj_left]
    refine Reaches.exists_left fun oldPtr => ?_
    have hbase := alloc_string_write_str_atom_ok ops dataPtr oldPtr strPtr dq s.cap s.bs bs s.b
      maxReq hws.hops_ctx hws.hcode_ws hws.hcode_dr hws.hcode_fg hws.hven_ws hws.hven_dr
      hws.hven_realloc hws.hven_shim hws.hven_alloc (hws.hmemcpy dq bs)
    have hrun := AbiCallOk.def_iff.mp hbase rb cap hsp hcap
    refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hrun)
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [stringWriteStrPoolSpec, stringPoolOnWrite, stringPoolStep]
      refine sepExists_elim fun newPtr => ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜rb'.x0 = 0#64⌝ ∗ (ptsTo strPtr dq bs ∗
          (RustVecU8AtPtr ops.Block dataPtr (optGrowU8Cap s.cap s.bs.length bs.length) newPtr (s.bs ++ bs) maxReq ∗
            ops.Heap (ops.afterWriteU8 s.b s.cap s.bs.length bs.length)))) ?_
      refine pure_sepConj_elim_left fun hx0 => ?_
      refine sepConj_mono_right _ ?_
      refine Entails.trans ?_ (sepExists_intro _ false)
      refine Entails.trans ?_ (sepExists_intro _ (stringPoolStep ops s bs))
      refine pure_sepConj_intro_left ⟨⟨rfl, rfl⟩, by rw [hx0]; rfl⟩ ?_
      refine pure_sepConj_intro_left rfl ?_
      dsimp only [stringPoolStep]
      exact sepExists_intro
        (fun ptr => RustVecU8AtPtr ops.Block dataPtr (optGrowU8Cap s.cap s.bs.length bs.length)
          ptr (s.bs ++ bs) maxReq ∗ ops.Heap (ops.afterWriteU8 s.b s.cap s.bs.length bs.length))
        newPtr
    · dsimp only [stringWriteStrPoolSpec]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜rb.x0 = dataPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
          strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          RustVecU8AtPtr ops.Block dataPtr s.cap oldPtr s.bs maxReq ∗
          ptsTo strPtr dq bs ∗ ops.Heap s.b ∗ ⌜false = false⌝)) ?_
      refine pure_sepConj_elim_left fun ⟨h0, h1, h2, hsb⟩ => ?_
      refine Entails.trans (by sep_perm : _ ⊢
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          RustVecU8AtPtr ops.Block dataPtr s.cap oldPtr s.bs maxReq ∗
          ptsTo strPtr dq bs ∗ ops.Heap s.b) ∗ ⌜false = false⌝) ?_
      refine Entails.trans (sepConj_elim_left _ _) ?_
      exact Entails.trans
        (pure_sepConj_intro_left (φ :=
          rb.x0 = dataPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
          strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ s.bs.length + bs.length < 2 ^ 64 ∧
          ops.CanWriteU8 s.b s.cap s.bs.length bs.length maxReq)
          ⟨h0, h1, h2, hsb, hcan.1, hcan.2⟩ Entails.rfl)
        (by sep_perm)

/-- Guarded `FmtWriteGuardedStrCharVtable` for non-negative formatting paths where `write_char` is
    never called (`canWriteChar := fun _ _ => False`, `writeCharStackNeed := 0`), avoiding any
    dependency on `String::write_char` code atoms or veneers. -/
@[expose] def stringPoolFmtNonNegStrCharVtable {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (hws : AllocStringWriteStrCtx ops ctx)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) :
    FmtWriteGuardedStrCharVtable onExit ctx (StringPoolFmtState B) where
  toFmtWriteGuardedVtable := stringPoolFmtVtable ops hws maxReq
  writeCharFn := pl.atomAddr
    rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write10write_charAtom.id
  writeCharStackNeed := 0
  canWriteChar := fun _ _ => False
  hvtable_char_slot := by
    dsimp only [stringPoolFmtVtable]
    simpa [ptsToU64] using Entails.trans hws.hvt (alloc_string_vtable_write_char_ptr pl)
  hwrite_char := fun _ _ _ _ h => False.elim h

/-- Full guarded `FmtWriteGuardedStrCharVtable` supporting both `String::write_str` and ASCII
    `String::write_char` (e.g. negative signed integer `'-'` prefixes) over `RawVecPoolOps`. -/
@[expose] def stringPoolFmtStrCharVtable {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (hwsc : AllocStringWriteStrCharCtx ops ctx)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) :
    FmtWriteGuardedStrCharVtable onExit ctx (StringPoolFmtState B) where
  toFmtWriteGuardedVtable := stringPoolFmtVtable ops hwsc.toAllocStringWriteStrCtx maxReq
  writeCharFn := pl.atomAddr
    rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write10write_charAtom.id
  writeCharStackNeed := stringPoolWriteStackNeed ops
  canWriteChar := fun s ch => stringPoolCanWrite ops maxReq s [ch.truncate 8]
  hvtable_char_slot := by
    dsimp only [stringPoolFmtVtable]
    simpa [ptsToU64] using Entails.trans hwsc.hvt (alloc_string_vtable_write_char_ptr pl)
  hwrite_char := fun dataPtr ch s hlt hcan => by
    rw [AbiCallOk.def_iff]
    intro rb cap hsp hcap
    dsimp only [fmtWriteCharSpec, stringPoolFmtVtable, stringPoolRecv, stringPoolWriteStackNeed] at hcap ⊢
    refine Reaches.mono_pre
      (P' := (∃ₛ oldPtr : BitVec 64,
          RustVecU8AtPtr ops.Block dataPtr s.cap oldPtr s.bs maxReq ∗ ops.Heap s.b) ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ⌜rb.x0 = dataPtr ∧ rb.x1.truncate 32 = ch⌝ ∗ ⌜false = false⌝))
      (by sep_perm) ?_
    rw [AtomSep.sepExists_sepConj_left]
    refine Reaches.exists_left fun oldPtr => ?_
    let c : Char := Char.ofNat ch.toNat
    have hutf8 : Pure.utf8Char c = [ch.truncate 8] := utf8Char_ofNat_ascii hlt
    have hcnat : BitVec.ofNat 32 c.toNat = ch := char_ofNat_toNat_ascii hlt
    have hbase := alloc_string_write_char_atom_ok ops dataPtr oldPtr s.cap s.bs c s.b maxReq
      hwsc.hops_ctx hwsc.hcode_wc hwsc.hcode_dr hwsc.hcode_fg hwsc.hven_wc hwsc.hven_dr
      hwsc.hven_realloc hwsc.hven_shim hwsc.hven_alloc
    have hrun := AbiCallOk.def_iff.mp hbase rb cap hsp hcap
    refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hrun)
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [stringWriteCharPoolSpec, stringPoolFmtVtable, stringPoolRecv, stringPoolOnWrite, stringPoolStep]
      rw [hutf8]
      refine sepExists_elim fun newPtr => ?_
      refine pure_sepConj_elim_left fun hx0 => ?_
      refine Entails.trans ?_ (sepExists_intro _ false)
      refine Entails.trans ?_ (sepExists_intro _ (stringPoolStep ops s [ch.truncate 8]))
      refine pure_sepConj_intro_left ⟨⟨rfl, rfl⟩, by rw [hx0]; rfl⟩ ?_
      refine pure_sepConj_intro_left rfl ?_
      dsimp only [stringPoolStep]
      exact sepExists_intro
        (fun ptr => RustVecU8AtPtr ops.Block dataPtr
          (optGrowU8Cap s.cap s.bs.length [ch.truncate 8].length) ptr
          (s.bs ++ [ch.truncate 8]) maxReq ∗
          ops.Heap (ops.afterWriteU8 s.b s.cap s.bs.length [ch.truncate 8].length))
        newPtr
    · dsimp only [stringWriteCharPoolSpec]
      rw [hutf8, hcnat]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜rb.x0 = dataPtr ∧ rb.x1.truncate 32 = ch⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          RustVecU8AtPtr ops.Block dataPtr s.cap oldPtr s.bs maxReq ∗
          ops.Heap s.b ∗ ⌜false = false⌝)) ?_
      refine pure_sepConj_elim_left fun ⟨h0, h1⟩ => ?_
      refine Entails.trans (by sep_perm : _ ⊢
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          RustVecU8AtPtr ops.Block dataPtr s.cap oldPtr s.bs maxReq ∗
          ops.Heap s.b) ∗ ⌜false = false⌝) ?_
      refine Entails.trans (sepConj_elim_left _ _) ?_
      exact Entails.trans
        (pure_sepConj_intro_left (φ :=
          rb.x0 = dataPtr ∧ rb.x1.truncate 32 = ch ∧ s.bs.length + [ch.truncate 8].length < 2 ^ 64 ∧
          ops.CanWriteU8 s.b s.cap s.bs.length [ch.truncate 8].length maxReq)
          ⟨h0, h1, hcan.1, hcan.2⟩ Entails.rfl)
        (by sep_perm)

/-! ## 2. Finite-Budget `String` `Formatter::pad_integral` (Unpadded Non-Negative Fast Path) -/

/-- Finite-budget `String` specification for `core::fmt::Formatter::pad_integral` on the unpadded
    non-negative fast path (`SIGN_PLUS = 0`, `ALTERNATE = 0`, `width = 0#16`, `w1 = 1#32`,
    `x3 = 0#64`) backed by `ops : RawVecPoolOps`. -/
@[expose] def padIntegralStringPoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl)
    (fmtPtr outStrPtr oldPtr digitsPtr : BitVec 64) (fdq ddq : Dfrac)
    (flags : BitVec 32) (prec : BitVec 16)
    (oldCap : Nat) (curBs digits : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := Nat.max 160 (stringPoolWriteStackNeed ops)
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧
      rb.x1.truncate 32 = 1#32 ∧
      rb.x3 = 0#64 ∧
      rb.x4 = digitsPtr ∧
      rb.x5 = BitVec.ofNat 64 digits.length ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      digitsPtr.toNat + digits.length ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧
      flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes outStrPtr (pl.atomAddr allocStringFmtVtableAtom.id) flags 0#16 prec) ∗
    ptsTo digitsPtr ddq digits ∗
    RustVecU8AtPtr ops.Block outStrPtr oldCap oldPtr curBs maxReq ∗
    ops.Heap b
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 32 = 0#32⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes outStrPtr (pl.atomAddr allocStringFmtVtableAtom.id) flags 0#16 prec) ∗
    ptsTo digitsPtr ddq digits ∗
    ∃ₛ newPtr : BitVec 64,
      RustVecU8AtPtr ops.Block outStrPtr
        (optGrowU8Cap oldCap curBs.length digits.length) newPtr (curBs ++ digits) maxReq ∗
      ops.Heap (ops.afterWriteU8 b oldCap curBs.length digits.length)

#derive_abi_frames padIntegralStringPoolSpec

/-- Placement-generic finite-budget `String` proof of `core::fmt::Formatter::pad_integral`
    (unpadded non-negative fast path) over `RawVecPoolOps`. -/
theorem pad_integral_string_pool_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (hws : AllocStringWriteStrCtx ops ctx)
    (fmtPtr outStrPtr oldPtr digitsPtr : BitVec 64) (fdq ddq : Dfrac)
    (flags : BitVec 32) (prec : BitVec 16)
    (oldCap : Nat) (curBs digits : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hlen : curBs.length + digits.length < 2 ^ 64)
    (hcan : ops.CanWriteU8 b oldCap curBs.length digits.length maxReq)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
      ctx
      (padIntegralStringPoolSpec ops fmtPtr outStrPtr oldPtr digitsPtr fdq ddq flags prec
        oldCap curBs digits b maxReq) := by
  let vt := stringPoolFmtVtable ops hws maxReq
  let s0 : StringPoolFmtState B := ⟨oldCap, curBs, b⟩
  have hcan' : vt.canWrite s0 digits := by
    dsimp only [vt, stringPoolFmtVtable, stringPoolCanWrite]
    exact ⟨hlen, hcan⟩
  have hbase := pad_integral_guarded_atom_ok onExit pl ctx vt fmtPtr outStrPtr fdq flags prec
    digitsPtr ddq digits s0 hcan' hcode_pad hcode_wp hven_wp
  refine AbiCallOk.conseq
    (spec := padIntegralGuardedSpec vt fmtPtr outStrPtr fdq flags prec digitsPtr ddq digits s0)
    (by dsimp only [padIntegralStringPoolSpec, padIntegralGuardedSpec, vt, stringPoolFmtVtable]; omega)
    (fun rb => ?_) (fun _ rb' => ?_) hbase
  · dsimp only [padIntegralStringPoolSpec, padIntegralGuardedSpec, vt, stringPoolFmtVtable,
      stringPoolRecv, s0]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine pure_sepConj_intro_left rfl ?_
    exact sepExists_intro
      (fun ptr => RustVecU8AtPtr ops.Block outStrPtr oldCap ptr curBs maxReq ∗ ops.Heap b) oldPtr
  · dsimp only [padIntegralStringPoolSpec, padIntegralGuardedSpec, vt, stringPoolFmtVtable,
      stringPoolRecv, stringPoolOnWrite, stringPoolStep, s0]
    refine Entails.trans (by sep_perm : _ ⊢
      (∃ₛ failed : Bool, ∃ₛ s' : StringPoolFmtState B,
        ⌜(failed = false ∧ s' = ⟨optGrowU8Cap oldCap curBs.length digits.length, curBs ++ digits,
            ops.afterWriteU8 b oldCap curBs.length digits.length⟩) ∧
          rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
        ⌜failed = false⌝ ∗
        ∃ₛ newPtr : BitVec 64,
          RustVecU8AtPtr ops.Block outStrPtr s'.cap newPtr s'.bs maxReq ∗ ops.Heap s'.b) ∗
      (ptsTo fmtPtr fdq (formatterBytes outStrPtr (pl.atomAddr allocStringFmtVtableAtom.id) flags 0#16 prec) ∗
        ptsTo digitsPtr ddq digits)) ?_
    rw [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun failed => ?_
    rw [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun s' => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜(failed = false ∧ s' = ⟨optGrowU8Cap oldCap curBs.length digits.length, curBs ++ digits,
          ops.afterWriteU8 b oldCap curBs.length digits.length⟩) ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨⟨hfail, hs'⟩, hret⟩ => ?_
    subst hfail; subst hs'
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜false = false⌝ ∗
      ((∃ₛ newPtr : BitVec 64,
          RustVecU8AtPtr ops.Block outStrPtr (optGrowU8Cap oldCap curBs.length digits.length) newPtr
            (curBs ++ digits) maxReq ∗
          ops.Heap (ops.afterWriteU8 b oldCap curBs.length digits.length)) ∗
        ptsTo fmtPtr fdq (formatterBytes outStrPtr (pl.atomAddr allocStringFmtVtableAtom.id) flags 0#16 prec) ∗
        ptsTo digitsPtr ddq digits)) ?_
    refine pure_sepConj_elim_left fun _ => ?_
    refine pure_sepConj_intro_left hret ?_
    sep_perm

/-- Symbol-level finite-budget `String` proof of `core::fmt::Formatter::pad_integral`. -/
theorem pad_integral_string_pool_sym_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (hws : AllocStringWriteStrCtx ops ctx)
    (fmtPtr outStrPtr oldPtr digitsPtr : BitVec 64) (fdq ddq : Dfrac)
    (flags : BitVec 32) (prec : BitVec 16)
    (oldCap : Nat) (curBs digits : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hlen : curBs.length + digits.length < 2 ^ 64)
    (hcan : ops.CanWriteU8 b oldCap curBs.length digits.length maxReq)
    (hsym : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral")
      ctx
      (padIntegralStringPoolSpec ops fmtPtr outStrPtr oldPtr digitsPtr fdq ddq flags prec
        oldCap curBs digits b maxReq) := by
  rw [hsym]
  exact pad_integral_string_pool_atom_ok ops hws fmtPtr outStrPtr oldPtr digitsPtr fdq ddq flags prec
    oldCap curBs digits b maxReq hlen hcan hcode_pad hcode_wp hven_wp

/-- ProofLib V2 `FnSpecAt` lift of `pad_integral_string_pool_sym_ok`. -/
theorem pad_integral_string_pool_fnSpecAt {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (hws : AllocStringWriteStrCtx ops ctx)
    (fmtPtr outStrPtr oldPtr digitsPtr : BitVec 64) (fdq ddq : Dfrac)
    (flags : BitVec 32) (prec : BitVec 16)
    (oldCap : Nat) (curBs digits : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hlen : curBs.length + digits.length < 2 ^ 64)
    (hcan : ops.CanWriteU8 b oldCap curBs.length digits.length maxReq)
    (hsym : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral")
      (CallSpec.ofAbiSpec (CallSig.c 6 1)
        (padIntegralStringPoolSpec ops fmtPtr outStrPtr oldPtr digitsPtr fdq ddq flags prec
          oldCap curBs digits b maxReq)) :=
  fnSpecAt_of_abiCallOk_c 6 1
    (pad_integral_string_pool_sym_ok ops hws fmtPtr outStrPtr oldPtr digitsPtr fdq ddq flags prec
      oldCap curBs digits b maxReq hlen hcan hsym hcode_pad hcode_wp hven_wp)

/-! ## 3. Finite-Budget `String` `<usize / u64 as core::fmt::Display>::fmt` -/

/-- Finite-budget `String` specification for `<usize / u64 as core::fmt::Display>::fmt` on an
    unpadded `Formatter` backed by `ops : RawVecPoolOps`. -/
@[expose] def displayUsizeStringPoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl)
    (valPtr fmtPtr outStrPtr oldPtr : BitVec 64) (vdq fdq : Dfrac) (v : BitVec 64)
    (oldCap : Nat) (curBs : List (BitVec 8)) (b : B)
    (flags : BitVec 32 := defaultFmtFlags) (prec : BitVec 16 := 0#16)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 80 + Nat.max 160 (stringPoolWriteStackNeed ops)
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧
      rb.x1 = fmtPtr ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧
      flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsToU64 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes outStrPtr (pl.atomAddr allocStringFmtVtableAtom.id) flags 0#16 prec) ∗
    RustVecU8AtPtr ops.Block outStrPtr oldCap oldPtr curBs maxReq ∗
    ops.Heap b
  post := fun _ rb' =>
    let digits := formatDecimalNat v.toNat
    ⌜rb'.x0.truncate 32 = 0#32⌝ ∗
    ptsToU64 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes outStrPtr (pl.atomAddr allocStringFmtVtableAtom.id) flags 0#16 prec) ∗
    ∃ₛ newPtr : BitVec 64,
      RustVecU8AtPtr ops.Block outStrPtr
        (optGrowU8Cap oldCap curBs.length digits.length) newPtr (curBs ++ digits) maxReq ∗
      ops.Heap (ops.afterWriteU8 b oldCap curBs.length digits.length)

#derive_abi_frames displayUsizeStringPoolSpec

/-- Placement-generic finite-budget `String` proof of `<usize / u64 as core::fmt::Display>::fmt`
    over `RawVecPoolOps`. -/
theorem display_usize_string_pool_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (hws : AllocStringWriteStrCtx ops ctx)
    (valPtr fmtPtr outStrPtr oldPtr : BitVec 64) (vdq fdq : Dfrac) (v : BitVec 64)
    (oldCap : Nat) (curBs : List (BitVec 8)) (b : B)
    (flags : BitVec 32 := defaultFmtFlags) (prec : BitVec 16 := 0#16)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hlen : curBs.length + (formatDecimalNat v.toNat).length < 2 ^ 64)
    (hcan : ops.CanWriteU8 b oldCap curBs.length (formatDecimalNat v.toNat).length maxReq)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl)
    (hcode_inner : ctx ⊢
      CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_inner : pl.veneerAt
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x2c = none)
    (hven_pad : pl.veneerAt
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x48 = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
      ctx
      (displayUsizeStringPoolSpec ops valPtr fmtPtr outStrPtr oldPtr vdq fdq v oldCap curBs b
        flags prec maxReq) := by
  let vt := stringPoolFmtVtable ops hws maxReq
  let s0 : StringPoolFmtState B := ⟨oldCap, curBs, b⟩
  let digits := formatDecimalNat v.toNat
  have hcan' : vt.canWrite s0 digits := by
    dsimp only [vt, stringPoolFmtVtable, stringPoolCanWrite]
    exact ⟨hlen, hcan⟩
  have hbase := display_u64_guarded_atom_ok onExit pl ctx vt valPtr vdq v fmtPtr outStrPtr fdq
    flags prec s0 hcan' hcode_disp hcode_inner hlut hsym_pad hcode_pad hcode_wp
    hven_inner hven_pad hven_wp
  refine AbiCallOk.conseq
    (spec := displayU64GuardedSpec vt valPtr vdq v fmtPtr outStrPtr fdq flags prec s0)
    (by dsimp only [displayUsizeStringPoolSpec, displayU64GuardedSpec, vt, stringPoolFmtVtable]; omega)
    (fun rb => ?_) (fun _ rb' => ?_) hbase
  · dsimp only [displayUsizeStringPoolSpec, displayU64GuardedSpec, vt, stringPoolFmtVtable,
      stringPoolRecv, s0]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine pure_sepConj_intro_left rfl ?_
    exact sepExists_intro
      (fun ptr => RustVecU8AtPtr ops.Block outStrPtr oldCap ptr curBs maxReq ∗ ops.Heap b) oldPtr
  · dsimp only [displayUsizeStringPoolSpec, displayU64GuardedSpec, vt, stringPoolFmtVtable,
      stringPoolRecv, stringPoolOnWrite, stringPoolStep, s0]
    refine Entails.trans (by sep_perm : _ ⊢
      (∃ₛ failed : Bool, ∃ₛ s' : StringPoolFmtState B,
        ⌜(failed = false ∧ s' = ⟨optGrowU8Cap oldCap curBs.length digits.length, curBs ++ digits,
            ops.afterWriteU8 b oldCap curBs.length digits.length⟩) ∧
          rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
        ⌜failed = false⌝ ∗
        ∃ₛ newPtr : BitVec 64,
          RustVecU8AtPtr ops.Block outStrPtr s'.cap newPtr s'.bs maxReq ∗ ops.Heap s'.b) ∗
      (ptsToU64 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes outStrPtr (pl.atomAddr allocStringFmtVtableAtom.id) flags 0#16 prec))) ?_
    rw [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun failed => ?_
    rw [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun s' => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜(failed = false ∧ s' = ⟨optGrowU8Cap oldCap curBs.length digits.length, curBs ++ digits,
          ops.afterWriteU8 b oldCap curBs.length digits.length⟩) ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨⟨hfail, hs'⟩, hret⟩ => ?_
    subst hfail; subst hs'
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜false = false⌝ ∗
      ((∃ₛ newPtr : BitVec 64,
          RustVecU8AtPtr ops.Block outStrPtr (optGrowU8Cap oldCap curBs.length digits.length) newPtr
            (curBs ++ digits) maxReq ∗
          ops.Heap (ops.afterWriteU8 b oldCap curBs.length digits.length)) ∗
        ptsToU64 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes outStrPtr (pl.atomAddr allocStringFmtVtableAtom.id) flags 0#16 prec))) ?_
    refine pure_sepConj_elim_left fun _ => ?_
    refine pure_sepConj_intro_left hret ?_
    sep_perm

/-- Symbol-level finite-budget `String` proof of `<usize as core::fmt::Display>::fmt`. -/
theorem display_usize_string_pool_sym_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (hws : AllocStringWriteStrCtx ops ctx)
    (valPtr fmtPtr outStrPtr oldPtr : BitVec 64) (vdq fdq : Dfrac) (v : BitVec 64)
    (oldCap : Nat) (curBs : List (BitVec 8)) (b : B)
    (flags : BitVec 32 := defaultFmtFlags) (prec : BitVec 16 := 0#16)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hlen : curBs.length + (formatDecimalNat v.toNat).length < 2 ^ 64)
    (hcan : ops.CanWriteU8 b oldCap curBs.length (formatDecimalNat v.toNat).length maxReq)
    (hsym : pl.symAddr "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt" =
      pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl)
    (hcode_inner : ctx ⊢
      CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_inner : pl.veneerAt
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x2c = none)
    (hven_pad : pl.veneerAt
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x48 = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt")
      ctx
      (displayUsizeStringPoolSpec ops valPtr fmtPtr outStrPtr oldPtr vdq fdq v oldCap curBs b
        flags prec maxReq) := by
  rw [hsym]
  exact display_usize_string_pool_atom_ok ops hws valPtr fmtPtr outStrPtr oldPtr vdq fdq v
    oldCap curBs b flags prec maxReq hlen hcan hcode_disp hcode_inner hlut hsym_pad hcode_pad
    hcode_wp hven_inner hven_pad hven_wp

/-- Symbol-level finite-budget `String` proof of `<u64 as core::fmt::Display>::fmt`. -/
theorem display_u64_string_pool_sym_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (hws : AllocStringWriteStrCtx ops ctx)
    (valPtr fmtPtr outStrPtr oldPtr : BitVec 64) (vdq fdq : Dfrac) (v : BitVec 64)
    (oldCap : Nat) (curBs : List (BitVec 8)) (b : B)
    (flags : BitVec 32 := defaultFmtFlags) (prec : BitVec 16 := 0#16)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hlen : curBs.length + (formatDecimalNat v.toNat).length < 2 ^ 64)
    (hcan : ops.CanWriteU8 b oldCap curBs.length (formatDecimalNat v.toNat).length maxReq)
    (hsym : pl.symAddr "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" =
      pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl)
    (hcode_inner : ctx ⊢
      CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_inner : pl.veneerAt
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x2c = none)
    (hven_pad : pl.veneerAt
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x48 = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt")
      ctx
      (displayUsizeStringPoolSpec ops valPtr fmtPtr outStrPtr oldPtr vdq fdq v oldCap curBs b
        flags prec maxReq) := by
  rw [hsym]
  exact display_usize_string_pool_atom_ok ops hws valPtr fmtPtr outStrPtr oldPtr vdq fdq v
    oldCap curBs b flags prec maxReq hlen hcan hcode_disp hcode_inner hlut hsym_pad hcode_pad
    hcode_wp hven_inner hven_pad hven_wp

/-- ProofLib V2 `FnSpecAt` lift of `display_usize_string_pool_sym_ok`. -/
theorem display_usize_string_pool_fnSpecAt {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (hws : AllocStringWriteStrCtx ops ctx)
    (valPtr fmtPtr outStrPtr oldPtr : BitVec 64) (vdq fdq : Dfrac) (v : BitVec 64)
    (oldCap : Nat) (curBs : List (BitVec 8)) (b : B)
    (flags : BitVec 32 := defaultFmtFlags) (prec : BitVec 16 := 0#16)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hlen : curBs.length + (formatDecimalNat v.toNat).length < 2 ^ 64)
    (hcan : ops.CanWriteU8 b oldCap curBs.length (formatDecimalNat v.toNat).length maxReq)
    (hsym : pl.symAddr "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt" =
      pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl)
    (hcode_inner : ctx ⊢
      CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_inner : pl.veneerAt
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x2c = none)
    (hven_pad : pl.veneerAt
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x48 = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt")
      (CallSpec.ofAbiSpec (CallSig.c 2 1)
        (displayUsizeStringPoolSpec ops valPtr fmtPtr outStrPtr oldPtr vdq fdq v oldCap curBs b
          flags prec maxReq)) :=
  fnSpecAt_of_abiCallOk_c 2 1
    (display_usize_string_pool_sym_ok ops hws valPtr fmtPtr outStrPtr oldPtr vdq fdq v oldCap curBs b
      flags prec maxReq hlen hcan hsym hcode_disp hcode_inner hlut hsym_pad hcode_pad hcode_wp
      hven_inner hven_pad hven_wp)

/-! ## 4. Finite-Budget `String` `<i32 as core::fmt::Display>::fmt` (Non-Negative & Full Signed) -/

/-- Finite-budget `String` specification for `<i32 as core::fmt::Display>::fmt` on a non-negative
    value (`0 ≤ sz ≤ 2^31 - 1`) without requiring `String::write_char`. -/
@[expose] def displayI32NonNegStringPoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl)
    (valPtr fmtPtr outStrPtr oldPtr : BitVec 64) (vdq fdq : Dfrac) (sz : Nat)
    (oldCap : Nat) (curBs : List (BitVec 8)) (b : B)
    (flags : BitVec 32 := defaultFmtFlags) (prec : BitVec 16 := 0#16)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 32 + Nat.max 160 (stringPoolWriteStackNeed ops)
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧
      rb.x1 = fmtPtr ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧
      flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsToU32 valPtr vdq (BitVec.ofNat 32 sz) ∗
    ptsTo fmtPtr fdq (formatterBytes outStrPtr (pl.atomAddr allocStringFmtVtableAtom.id) flags 0#16 prec) ∗
    RustVecU8AtPtr ops.Block outStrPtr oldCap oldPtr curBs maxReq ∗
    ops.Heap b
  post := fun _ rb' =>
    let digits := formatDecimalNat sz
    ⌜rb'.x0.truncate 32 = 0#32⌝ ∗
    ptsToU32 valPtr vdq (BitVec.ofNat 32 sz) ∗
    ptsTo fmtPtr fdq (formatterBytes outStrPtr (pl.atomAddr allocStringFmtVtableAtom.id) flags 0#16 prec) ∗
    ∃ₛ newPtr : BitVec 64,
      RustVecU8AtPtr ops.Block outStrPtr
        (optGrowU8Cap oldCap curBs.length digits.length) newPtr (curBs ++ digits) maxReq ∗
      ops.Heap (ops.afterWriteU8 b oldCap curBs.length digits.length)

#derive_abi_frames displayI32NonNegStringPoolSpec

/-- Placement-generic finite-budget `String` proof of `<i32 as core::fmt::Display>::fmt` for
    non-negative values (`sz ≤ 2^31 - 1`), backed by `ops : RawVecPoolOps` and requiring only
    `AllocStringWriteStrCtx` (zero `write_char` dependency). -/
theorem display_i32_nonneg_string_pool_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (hws : AllocStringWriteStrCtx ops ctx)
    (valPtr fmtPtr outStrPtr oldPtr : BitVec 64) (vdq fdq : Dfrac) (sz : Nat)
    (hsz : sz ≤ 2147483647)
    (oldCap : Nat) (curBs : List (BitVec 8)) (b : B)
    (flags : BitVec 32 := defaultFmtFlags) (prec : BitVec 16 := 0#16)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hlen : curBs.length + (formatDecimalNat sz).length < 2 ^ 64)
    (hcan : ops.CanWriteU8 b oldCap curBs.length (formatDecimalNat sz).length maxReq)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_pad : pl.veneerAt
      rNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmtAtom.id 0x124 = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmtAtom.id)
      ctx
      (displayI32NonNegStringPoolSpec ops valPtr fmtPtr outStrPtr oldPtr vdq fdq sz oldCap curBs b
        flags prec maxReq) := by
  let v : BitVec 32 := BitVec.ofNat 32 sz
  have hmsb : v.msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [v, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sz < 2 ^ 32), decide_eq_false_iff_not]
    omega
  have hnn : i32IsNonNeg v = true := by simp [i32IsNonNeg, hmsb]
  have hmag : i32Mag v = sz := by
    simp only [i32Mag, hmsb, Bool.false_eq_true, ↓reduceIte, v, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : sz < 2 ^ 32)]
  let vt := stringPoolFmtNonNegStrCharVtable ops hws maxReq
  let s0 : StringPoolFmtState B := ⟨oldCap, curBs, b⟩
  let digits := formatDecimalNat sz
  have hcanSigned : PadIntegralSignedCanWrite vt.onWrite vt.canWrite vt.canWriteChar
      (i32IsNonNeg v) (formatDecimalNat (i32Mag v)) s0 := by
    rw [hnn, hmag]
    dsimp only [PadIntegralSignedCanWrite, vt, stringPoolFmtNonNegStrCharVtable,
      stringPoolFmtVtable, stringPoolCanWrite]
    exact ⟨hlen, hcan⟩
  have hbase := display_i32_guarded_atom_ok onExit pl ctx vt valPtr vdq v fmtPtr outStrPtr fdq
    flags prec s0 hcanSigned hcode_disp hlut hsym_pad hcode_pad hcode_wp hven_pad hven_wp
  refine AbiCallOk.conseq
    (spec := displayI32GuardedSpec vt valPtr vdq v fmtPtr outStrPtr fdq flags prec s0)
    (by dsimp only [displayI32NonNegStringPoolSpec, displayI32GuardedSpec, vt,
      stringPoolFmtNonNegStrCharVtable, stringPoolFmtVtable]; simp only [Nat.add_zero]; omega)
    (fun rb => ?_) (fun _ rb' => ?_) hbase
  · dsimp only [displayI32NonNegStringPoolSpec, displayI32GuardedSpec, vt,
      stringPoolFmtNonNegStrCharVtable, stringPoolFmtVtable, stringPoolRecv, s0, v]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine pure_sepConj_intro_left rfl ?_
    exact sepExists_intro
      (fun ptr => RustVecU8AtPtr ops.Block outStrPtr oldCap ptr curBs maxReq ∗ ops.Heap b) oldPtr
  · dsimp only [displayI32NonNegStringPoolSpec, displayI32GuardedSpec, vt,
      stringPoolFmtNonNegStrCharVtable, stringPoolFmtVtable, stringPoolRecv, s0]
    simp only [hnn, hmag, PadIntegralSignedRel_true, stringPoolOnWrite, stringPoolStep]
    refine Entails.trans (by sep_perm : _ ⊢
      (∃ₛ failed : Bool, ∃ₛ s' : StringPoolFmtState B,
        ⌜(failed = false ∧ s' = ⟨optGrowU8Cap oldCap curBs.length digits.length, curBs ++ digits,
            ops.afterWriteU8 b oldCap curBs.length digits.length⟩) ∧
          rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
        ⌜failed = false⌝ ∗
        ∃ₛ newPtr : BitVec 64,
          RustVecU8AtPtr ops.Block outStrPtr s'.cap newPtr s'.bs maxReq ∗ ops.Heap s'.b) ∗
      (ptsToU32 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes outStrPtr (pl.atomAddr allocStringFmtVtableAtom.id) flags 0#16 prec))) ?_
    rw [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun failed => ?_
    rw [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun s' => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜(failed = false ∧ s' = ⟨optGrowU8Cap oldCap curBs.length digits.length, curBs ++ digits,
          ops.afterWriteU8 b oldCap curBs.length digits.length⟩) ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨⟨hfail, hs'⟩, hret⟩ => ?_
    subst hfail; subst hs'
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜false = false⌝ ∗
      ((∃ₛ newPtr : BitVec 64,
          RustVecU8AtPtr ops.Block outStrPtr (optGrowU8Cap oldCap curBs.length digits.length) newPtr
            (curBs ++ digits) maxReq ∗
          ops.Heap (ops.afterWriteU8 b oldCap curBs.length digits.length)) ∗
        ptsToU32 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes outStrPtr (pl.atomAddr allocStringFmtVtableAtom.id) flags 0#16 prec))) ?_
    refine pure_sepConj_elim_left fun _ => ?_
    refine pure_sepConj_intro_left hret ?_
    sep_perm

/-- Symbol-level finite-budget `String` proof of `<i32 as core::fmt::Display>::fmt` for
    non-negative values (`sz ≤ 2^31 - 1`). -/
theorem display_i32_nonneg_string_pool_sym_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (hws : AllocStringWriteStrCtx ops ctx)
    (valPtr fmtPtr outStrPtr oldPtr : BitVec 64) (vdq fdq : Dfrac) (sz : Nat)
    (hsz : sz ≤ 2147483647)
    (oldCap : Nat) (curBs : List (BitVec 8)) (b : B)
    (flags : BitVec 32 := defaultFmtFlags) (prec : BitVec 16 := 0#16)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hlen : curBs.length + (formatDecimalNat sz).length < 2 ^ 64)
    (hcan : ops.CanWriteU8 b oldCap curBs.length (formatDecimalNat sz).length maxReq)
    (hsym : pl.symAddr "_RNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmt" =
      pl.atomAddr rNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmtAtom.id)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_pad : pl.veneerAt
      rNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmtAtom.id 0x124 = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmt")
      ctx
      (displayI32NonNegStringPoolSpec ops valPtr fmtPtr outStrPtr oldPtr vdq fdq sz oldCap curBs b
        flags prec maxReq) := by
  rw [hsym]
  exact display_i32_nonneg_string_pool_atom_ok ops hws valPtr fmtPtr outStrPtr oldPtr vdq fdq sz
    hsz oldCap curBs b flags prec maxReq hlen hcan hcode_disp hlut hsym_pad hcode_pad hcode_wp
    hven_pad hven_wp

/-- ProofLib V2 `FnSpecAt` lift of `display_i32_nonneg_string_pool_sym_ok`. -/
theorem display_i32_nonneg_string_pool_fnSpecAt {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (hws : AllocStringWriteStrCtx ops ctx)
    (valPtr fmtPtr outStrPtr oldPtr : BitVec 64) (vdq fdq : Dfrac) (sz : Nat)
    (hsz : sz ≤ 2147483647)
    (oldCap : Nat) (curBs : List (BitVec 8)) (b : B)
    (flags : BitVec 32 := defaultFmtFlags) (prec : BitVec 16 := 0#16)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hlen : curBs.length + (formatDecimalNat sz).length < 2 ^ 64)
    (hcan : ops.CanWriteU8 b oldCap curBs.length (formatDecimalNat sz).length maxReq)
    (hsym : pl.symAddr "_RNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmt" =
      pl.atomAddr rNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmtAtom.id)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_pad : pl.veneerAt
      rNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmtAtom.id 0x124 = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmt")
      (CallSpec.ofAbiSpec (CallSig.c 2 1)
        (displayI32NonNegStringPoolSpec ops valPtr fmtPtr outStrPtr oldPtr vdq fdq sz oldCap curBs b
          flags prec maxReq)) :=
  fnSpecAt_of_abiCallOk_c 2 1
    (display_i32_nonneg_string_pool_sym_ok ops hws valPtr fmtPtr outStrPtr oldPtr vdq fdq sz hsz
      oldCap curBs b flags prec maxReq hlen hcan hsym hcode_disp hlut hsym_pad hcode_pad hcode_wp
      hven_pad hven_wp)

/-- Post-state of a `String` after writing an arbitrary signed `i32` (`v : BitVec 32`):
    non-negative values perform one `write_str(digits)` step; negative values perform
    `write_char('-')` followed by `write_str(digits)`. -/
@[expose] def stringPoolStepSigned {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (s : StringPoolFmtState B)
    (isNonNeg : Bool) (digits : List (BitVec 8)) : StringPoolFmtState B :=
  if isNonNeg then
    stringPoolStep ops s digits
  else
    stringPoolStep ops (stringPoolStep ops s [0x2d#8]) digits

/-- Finite-budget `String` specification for `<i32 as core::fmt::Display>::fmt` covering all
    two's-complement `v : BitVec 32` values (including negative values and `INT32_MIN`). -/
@[expose] def displayI32StringPoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl)
    (valPtr fmtPtr outStrPtr oldPtr : BitVec 64) (vdq fdq : Dfrac) (v : BitVec 32)
    (oldCap : Nat) (curBs : List (BitVec 8)) (b : B)
    (flags : BitVec 32 := defaultFmtFlags) (prec : BitVec 16 := 0#16)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 32 + Nat.max (160 + stringPoolWriteStackNeed ops) (stringPoolWriteStackNeed ops)
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧
      rb.x1 = fmtPtr ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧
      flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsToU32 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes outStrPtr (pl.atomAddr allocStringFmtVtableAtom.id) flags 0#16 prec) ∗
    RustVecU8AtPtr ops.Block outStrPtr oldCap oldPtr curBs maxReq ∗
    ops.Heap b
  post := fun _ rb' =>
    let sOut := stringPoolStepSigned ops ⟨oldCap, curBs, b⟩ (i32IsNonNeg v) (formatDecimalNat (i32Mag v))
    ⌜rb'.x0.truncate 32 = 0#32⌝ ∗
    ptsToU32 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes outStrPtr (pl.atomAddr allocStringFmtVtableAtom.id) flags 0#16 prec) ∗
    ∃ₛ newPtr : BitVec 64,
      RustVecU8AtPtr ops.Block outStrPtr sOut.cap newPtr sOut.bs maxReq ∗
      ops.Heap sOut.b

#derive_abi_frames displayI32StringPoolSpec

/-- Placement-generic finite-budget `String` proof of `<i32 as core::fmt::Display>::fmt` for all
    two's-complement `v : BitVec 32` values over `RawVecPoolOps`. -/
theorem display_i32_string_pool_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (hwsc : AllocStringWriteStrCharCtx ops ctx)
    (valPtr fmtPtr outStrPtr oldPtr : BitVec 64) (vdq fdq : Dfrac) (v : BitVec 32)
    (oldCap : Nat) (curBs : List (BitVec 8)) (b : B)
    (flags : BitVec 32 := defaultFmtFlags) (prec : BitVec 16 := 0#16)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hcan :
      let s0 : StringPoolFmtState B := ⟨oldCap, curBs, b⟩
      let digits := formatDecimalNat (i32Mag v)
      if i32IsNonNeg v then
        stringPoolCanWrite ops maxReq s0 digits
      else
        stringPoolCanWrite ops maxReq s0 [0x2d#8] ∧
        stringPoolCanWrite ops maxReq (stringPoolStep ops s0 [0x2d#8]) digits)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_pad : pl.veneerAt
      rNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmtAtom.id 0x124 = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmtAtom.id)
      ctx
      (displayI32StringPoolSpec ops valPtr fmtPtr outStrPtr oldPtr vdq fdq v oldCap curBs b
        flags prec maxReq) := by
  let vt := stringPoolFmtStrCharVtable ops hwsc maxReq
  let s0 : StringPoolFmtState B := ⟨oldCap, curBs, b⟩
  let digits := formatDecimalNat (i32Mag v)
  have hcanSigned : PadIntegralSignedCanWrite vt.onWrite vt.canWrite vt.canWriteChar
      (i32IsNonNeg v) digits s0 := by
    dsimp only [PadIntegralSignedCanWrite, vt, stringPoolFmtStrCharVtable, stringPoolFmtVtable,
      stringPoolOnWrite]
    cases hnn : i32IsNonNeg v
    · simp only [hnn, Bool.false_eq_true, ↓reduceIte] at hcan ⊢
      refine ⟨hcan.1, fun sMid hmid => ?_⟩
      rcases hmid with ⟨_, rfl⟩
      exact hcan.2
    · simp only [hnn, ↓reduceIte] at hcan ⊢
      exact hcan
  have hbase := display_i32_guarded_atom_ok onExit pl ctx vt valPtr vdq v fmtPtr outStrPtr fdq
    flags prec s0 hcanSigned hcode_disp hlut hsym_pad hcode_pad hcode_wp hven_pad hven_wp
  refine AbiCallOk.conseq
    (spec := displayI32GuardedSpec vt valPtr vdq v fmtPtr outStrPtr fdq flags prec s0)
    (by dsimp only [displayI32StringPoolSpec, displayI32GuardedSpec, vt,
      stringPoolFmtStrCharVtable, stringPoolFmtVtable]; omega)
    (fun rb => ?_) (fun _ rb' => ?_) hbase
  · dsimp only [displayI32StringPoolSpec, displayI32GuardedSpec, vt, stringPoolFmtStrCharVtable,
      stringPoolFmtVtable, stringPoolRecv, s0]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine pure_sepConj_intro_left rfl ?_
    exact sepExists_intro
      (fun ptr => RustVecU8AtPtr ops.Block outStrPtr oldCap ptr curBs maxReq ∗ ops.Heap b) oldPtr
  · dsimp only [displayI32StringPoolSpec, displayI32GuardedSpec, vt, stringPoolFmtStrCharVtable,
      stringPoolFmtVtable, stringPoolRecv, stringPoolOnWrite, s0]
    refine Entails.trans (by sep_perm : _ ⊢
      (∃ₛ failed : Bool, ∃ₛ s' : StringPoolFmtState B,
        ⌜PadIntegralSignedRel (stringPoolOnWrite ops) (i32IsNonNeg v) digits s0 s' failed ∧
          rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
        ⌜failed = false⌝ ∗
        ∃ₛ newPtr : BitVec 64,
          RustVecU8AtPtr ops.Block outStrPtr s'.cap newPtr s'.bs maxReq ∗ ops.Heap s'.b) ∗
      (ptsToU32 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes outStrPtr (pl.atomAddr allocStringFmtVtableAtom.id) flags 0#16 prec))) ?_
    rw [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun failed => ?_
    rw [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun s' => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜PadIntegralSignedRel (stringPoolOnWrite ops) (i32IsNonNeg v) digits s0 s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hrel, hret⟩ => ?_
    have hdet : failed = false ∧ s' = stringPoolStepSigned ops s0 (i32IsNonNeg v) digits := by
      dsimp only [PadIntegralSignedRel, stringPoolStepSigned, stringPoolOnWrite] at hrel ⊢
      cases hnn : i32IsNonNeg v
      · simp only [hnn, Bool.false_eq_true, ↓reduceIte] at hrel ⊢
        rcases hrel with ⟨_, hbad, _⟩ | ⟨sMid, ⟨_, hsMid⟩, hfail, hs'⟩
        · cases hbad
        · subst hsMid; exact ⟨hfail, hs'⟩
      · simp only [hnn, ↓reduceIte] at hrel ⊢
        exact hrel
    rcases hdet with ⟨hfail, hs'⟩
    subst hfail; subst hs'
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜false = false⌝ ∗
      ((∃ₛ newPtr : BitVec 64,
          RustVecU8AtPtr ops.Block outStrPtr
            (stringPoolStepSigned ops s0 (i32IsNonNeg v) digits).cap newPtr
            (stringPoolStepSigned ops s0 (i32IsNonNeg v) digits).bs maxReq ∗
          ops.Heap (stringPoolStepSigned ops s0 (i32IsNonNeg v) digits).b) ∗
        ptsToU32 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes outStrPtr (pl.atomAddr allocStringFmtVtableAtom.id) flags 0#16 prec))) ?_
    refine pure_sepConj_elim_left fun _ => ?_
    refine pure_sepConj_intro_left hret ?_
    sep_perm

/-- Symbol-level finite-budget `String` proof of `<i32 as core::fmt::Display>::fmt` covering all
    two's-complement `v : BitVec 32` values. -/
theorem display_i32_string_pool_sym_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (hwsc : AllocStringWriteStrCharCtx ops ctx)
    (valPtr fmtPtr outStrPtr oldPtr : BitVec 64) (vdq fdq : Dfrac) (v : BitVec 32)
    (oldCap : Nat) (curBs : List (BitVec 8)) (b : B)
    (flags : BitVec 32 := defaultFmtFlags) (prec : BitVec 16 := 0#16)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hcan :
      let s0 : StringPoolFmtState B := ⟨oldCap, curBs, b⟩
      let digits := formatDecimalNat (i32Mag v)
      if i32IsNonNeg v then
        stringPoolCanWrite ops maxReq s0 digits
      else
        stringPoolCanWrite ops maxReq s0 [0x2d#8] ∧
        stringPoolCanWrite ops maxReq (stringPoolStep ops s0 [0x2d#8]) digits)
    (hsym : pl.symAddr "_RNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmt" =
      pl.atomAddr rNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmtAtom.id)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_pad : pl.veneerAt
      rNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmtAtom.id 0x124 = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmt")
      ctx
      (displayI32StringPoolSpec ops valPtr fmtPtr outStrPtr oldPtr vdq fdq v oldCap curBs b
        flags prec maxReq) := by
  rw [hsym]
  exact display_i32_string_pool_atom_ok ops hwsc valPtr fmtPtr outStrPtr oldPtr vdq fdq v
    oldCap curBs b flags prec maxReq hcan hcode_disp hlut hsym_pad hcode_pad hcode_wp
    hven_pad hven_wp

end

end VerifiedLibraries.RustStd
