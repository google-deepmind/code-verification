/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Cli.Base
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.Coins1

/-!
# CLI Coins CSPRNG & `hex::BytesToHexChars` Proofs (`LibsignalBinary.Proofs.Cli.Coins`)

Proves `0-sorry` `AbiCallOk` (`Reaches`) contracts for the CLI's global randomness tape
(`coins::{NEXT,LEFT}`, `signal_session_coins_fill`, and `<Coins as RngCore>::{fill_bytes,next_u32}`)
and `hex::BytesToHexChars::{next,size_hint}` in `GeneratedLean.CliAtoms` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.Coins

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  CodeAtomLoaded RWDataAtomInit BssDataAtomInit StackBelow Reaches
  regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add rwDataAtomInit_realizes_bytes
  sepConj_mono
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (
  memcpyAtom memsetAtom memcpyUninitSpec memsetUninitSpec
  memcpy_uninit_sym_ok memset_uninit_sym_ok
)
open LibsignalBinary.Proofs.Cli.Coins1 (
  reaches_pure_4th coins_fill_uninit_atom_ok_aux hex_next_atom_ok_aux hex_size_hint_atom_ok_aux
)
open LibsignalBinary.Generated.Cli (
  signal_session_coins_fillAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT_0Atom
  rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT_0Atom
  rNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore10fill_bytesAtom
  rNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32Atom
  rNvXs_CsdsoXup5iQRd_3hexNtB4_15BytesToHexCharsNtNtNtNtCs2kXltWtc1W_4core4iter6traits8iterator8Iterator4nextAtom
  rNvXs_CsdsoXup5iQRd_3hexNtB4_15BytesToHexCharsNtNtNtNtCs2kXltWtc1W_4core4iter6traits8iterator8Iterator9size_hintAtom
)

/-! ## 1. Symbol Names, Placement Invariants, and Code Context -/

/-- Mangled symbol name for `signal_session_coins_fill`. -/
@[expose] def coinsFillSym : String :=
  "signal_session_coins_fill"

/-- Mangled symbol name for `<libsignal_cli_ratchet::Coins as rand_core::RngCore>::fill_bytes`. -/
@[expose] def ratchetCoinsFillBytesSym : String :=
  "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore10fill_bytes"

/-- Mangled symbol name for `<libsignal_cli_ratchet::Coins as rand_core::RngCore>::next_u32`. -/
@[expose] def ratchetCoinsNextU32Sym : String :=
  "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32"

/-- Mangled symbol name for `<hex::BytesToHexChars as Iterator>::next`. -/
@[expose] def bytesToHexNextSym : String :=
  "_RNvXs_CsdsoXup5iQRd_3hexNtB4_15BytesToHexCharsNtNtNtNtCs2kXltWtc1W_4core4iter6traits8iterator8Iterator4next"

/-- Mangled symbol name for `<hex::BytesToHexChars as Iterator>::size_hint`. -/
@[expose] def bytesToHexSizeHintSym : String :=
  "_RNvXs_CsdsoXup5iQRd_3hexNtB4_15BytesToHexCharsNtNtNtNtCs2kXltWtc1W_4core4iter6traits8iterator8Iterator9size_hint"

abbrev nextGlobalAtom := rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT_0Atom
abbrev leftGlobalAtom := rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT_0Atom
abbrev ratchetFillBytesAtom :=
  rNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore10fill_bytesAtom
abbrev ratchetNextU32Atom :=
  rNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32Atom
abbrev hexNextAtom :=
  rNvXs_CsdsoXup5iQRd_3hexNtB4_15BytesToHexCharsNtNtNtNtCs2kXltWtc1W_4core4iter6traits8iterator8Iterator4nextAtom
abbrev hexSizeHintAtom :=
  rNvXs_CsdsoXup5iQRd_3hexNtB4_15BytesToHexCharsNtNtNtNtCs2kXltWtc1W_4core4iter6traits8iterator8Iterator9size_hintAtom

/-- Static placement invariants for `coins` and `hex::BytesToHexChars` atoms in `CliAtoms`. -/
structure CoinsPlacement (pl : LinkPlacement) : Prop where
  sym_coins_fill :
    pl.symAddr coinsFillSym = pl.atomAddr signal_session_coins_fillAtom.id := by decide
  sym_ratchet_fill_bytes :
    pl.symAddr ratchetCoinsFillBytesSym = pl.atomAddr ratchetFillBytesAtom.id := by decide
  sym_ratchet_next_u32 :
    pl.symAddr ratchetCoinsNextU32Sym = pl.atomAddr ratchetNextU32Atom.id := by decide
  sym_hex_next :
    pl.symAddr bytesToHexNextSym = pl.atomAddr hexNextAtom.id := by decide
  sym_hex_size_hint :
    pl.symAddr bytesToHexSizeHintSym = pl.atomAddr hexSizeHintAtom.id := by decide
  sym_memcpy :
    pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by decide
  sym_memset :
    pl.symAddr "memset" = pl.atomAddr memsetAtom.id := by decide
  ndef_coins_fill : pl.undefWeak coinsFillSym = false := by decide
  next_align : (pl.atomAddr nextGlobalAtom.id).toNat % 8 = 0 := by decide
  left_align : (pl.atomAddr leftGlobalAtom.id).toNat % 8 = 0 := by decide
  ven_fill_memcpy :
    pl.veneerAt signal_session_coins_fillAtom.id 0x44 = none := by decide
  ven_fill_memset :
    pl.veneerAt signal_session_coins_fillAtom.id 0x54 = none := by decide
  ven_ratchet_fill_tail :
    pl.veneerAt ratchetFillBytesAtom.id 0x08 = none := by decide
  ven_ratchet_next_u32_call :
    pl.veneerAt ratchetNextU32Atom.id 0x18 = none := by decide

/-- Persistent code context for `coins` and `hex::BytesToHexChars` (including `memcpy`/`memset`). -/
@[expose] def CoinsCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded signal_session_coins_fillAtom pl ∗
  CodeAtomLoaded ratchetFillBytesAtom pl ∗
  CodeAtomLoaded ratchetNextU32Atom pl ∗
  CodeAtomLoaded hexNextAtom pl ∗
  CodeAtomLoaded hexSizeHintAtom pl ∗
  CodeAtomLoaded memcpyAtom pl ∗
  CodeAtomLoaded memsetAtom pl

instance instSepPersistentCoinsCodeCtx (pl : LinkPlacement) :
    SepPersistent (CoinsCodeCtx pl) := by
  unfold CoinsCodeCtx
  infer_instance

/-! ## 2. Pure Tape Model & Global State Ownership -/

/-- Pure `signal_session_coins_fill` draw: takes up to `len` bytes from `tape`, zero-padding past
the end, and returns `(drawnBytes, remainingTape)`. -/
@[expose] def coinsDraw (tape : List (BitVec 8)) (len : Nat) :
    List (BitVec 8) × List (BitVec 8) :=
  let nowLen := min tape.length len
  (tape.take nowLen ++ List.replicate (len - nowLen) 0#8, tape.drop nowLen)

theorem coinsDraw_fst_length (tape : List (BitVec 8)) (len : Nat) :
    (coinsDraw tape len).1.length = len := by
  dsimp only [coinsDraw]
  rw [List.length_append, List.length_take, List.length_replicate]
  omega

theorem coinsDraw_snd_eq_drop (tape : List (BitVec 8)) (len : Nat) :
    (coinsDraw tape len).2 = tape.drop len := by
  dsimp only [coinsDraw]
  by_cases h : tape.length ≤ len
  · rw [Nat.min_eq_left h, List.drop_of_length_le (Nat.le_refl _), List.drop_of_length_le h]
  · rw [Nat.min_eq_right (Nat.le_of_not_le h)]

/-- Little-endian `u32` drawn by `<Coins as RngCore>::next_u32`. -/
@[expose] def coinsDrawU32 (tape : List (BitVec 8)) : BitVec 32 × List (BitVec 8) :=
  let (bs, rem) := coinsDraw tape 4
  (word32OfBytesLE bs 0, rem)

theorem leBytes32_coinsDrawU32 (tape : List (BitVec 8)) :
    leBytes32 (coinsDrawU32 tape).1 = (coinsDraw tape 4).1 := by
  have hlen := coinsDraw_fst_length tape 4
  dsimp only [coinsDrawU32]
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (by omega)]

/-- Ownership of the two writable `coins` globals (`NEXT` and `LEFT`). -/
@[expose] def CoinsGlobalsOwn (pl : LinkPlacement) (nextPtr : BitVec 64) (leftLen : Nat) :
    SepProp :=
  ptsToU64 (pl.atomAddr nextGlobalAtom.id) .full nextPtr ∗
  ptsToU64 (pl.atomAddr leftGlobalAtom.id) .full (BitVec.ofNat 64 leftLen)

/-- Initial pre-`install` state of `NEXT = 1#64` (`ptr::dangling_mut()`) and `LEFT = 0` unpacked
from `RWDataAtomInit NEXT_0Atom ∗ BssDataAtomInit LEFT_0Atom`. -/
theorem coinsGlobals_of_writableInit (pl : LinkPlacement) :
    (RWDataAtomInit nextGlobalAtom pl ∗ BssDataAtomInit leftGlobalAtom pl) ⊢
      CoinsGlobalsOwn pl 1#64 0 := by
  have hnext : RWDataAtomInit nextGlobalAtom pl ⊢
      ptsToU64 (pl.atomAddr nextGlobalAtom.id) .full 1#64 := by
    refine Entails.trans (rwDataAtomInit_realizes_bytes nextGlobalAtom pl) ?_
    change ptsTo (pl.atomAddr nextGlobalAtom.id) .full
      [0x01#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] ⊢
      ptsTo (pl.atomAddr nextGlobalAtom.id) .full (leBytes64 1#64)
    have heq : ([0x01#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] :
        List (BitVec 8)) = leBytes64 1#64 := by decide
    rw [heq]
    exact Entails.rfl
  have hleft : BssDataAtomInit leftGlobalAtom pl ⊢
      ptsToU64 (pl.atomAddr leftGlobalAtom.id) .full 0#64 := by
    unfold BssDataAtomInit ptsToU64
    have heq : List.replicate leftGlobalAtom.size (0#8 : BitVec 8) = leBytes64 0#64 := by decide
    rw [heq]
    exact Entails.rfl
  exact sepConj_mono hnext hleft

/-- Installed coins state: `NEXT` points to `nextPtr`, `LEFT` holds `tape.length`, and `nextPtr`
holds the unread `tape` bytes at fraction `dqTape` (`.discarded` after `coins.leak()`). -/
@[expose] def CoinsState (pl : LinkPlacement) (dqTape : Dfrac)
    (nextPtr : BitVec 64) (tape : List (BitVec 8)) : SepProp :=
  ⌜tape.length < 2 ^ 64 ∧ nextPtr.toNat + tape.length ≤ 2 ^ 64⌝ ∗
  CoinsGlobalsOwn pl nextPtr tape.length ∗
  ptsTo nextPtr dqTape tape

/-- Pre-`install` empty `CoinsState` directly from `RWDataAtomInit NEXT_0 ∗ BssDataAtomInit LEFT_0`. -/
theorem coinsState_empty_of_writableInit (pl : LinkPlacement) (dqTape : Dfrac) :
    (RWDataAtomInit nextGlobalAtom pl ∗ BssDataAtomInit leftGlobalAtom pl) ⊢
      CoinsState pl dqTape 1#64 [] := by
  refine Entails.trans (coinsGlobals_of_writableInit pl) ?_
  unfold CoinsState
  have h1 : (1#64 : BitVec 64).toNat + ([] : List (BitVec 8)).length ≤ 2 ^ 64 := by decide
  have h0 : ([] : List (BitVec 8)).length < 2 ^ 64 := by decide
  simp only [AtomSep.ptsTo_nil]
  exact AtomSep.pure_sepConj_intro_left ⟨h0, h1⟩ (by sep_cancel)

/-- Pure assembly of `CoinsState` after storing `(basePtr, tape.length)` into `NEXT` and `LEFT`
(`coins::install`). -/
theorem coinsState_of_install (pl : LinkPlacement) (dqTape : Dfrac)
    (basePtr : BitVec 64) (tape : List (BitVec 8))
    (hlt : tape.length < 2 ^ 64) (hbnd : basePtr.toNat + tape.length ≤ 2 ^ 64) :
    (CoinsGlobalsOwn pl basePtr tape.length ∗ ptsTo basePtr dqTape tape) ⊢
      CoinsState pl dqTape basePtr tape := by
  unfold CoinsState
  exact AtomSep.pure_sepConj_intro_left ⟨hlt, hbnd⟩ Entails.rfl

/-! ## 3. `signal_session_coins_fill` (`signal_session_coins_fillAtom`) -/

/-- `AbiSpec` for `signal_session_coins_fill(dst, len)` writing into `ptsToUninit dstPtr len`. -/
@[expose] def coinsFillUninitSpec (pl : LinkPlacement) (dqTape : Dfrac)
    (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8)) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜rb.x0 = dstPtr ∧
      rb.x1.toNat = len ∧
      dstPtr.toNat + len ≤ 2 ^ 64⌝ ∗
    ptsToUninit dstPtr len ∗
    CoinsState pl dqTape nextPtr tape
  post := fun _ _ =>
    let nowLen := min tape.length len
    ptsTo dstPtr .full (coinsDraw tape len).1 ∗
    ptsTo nextPtr dqTape (tape.take nowLen) ∗
    CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen)

/-- `AbiSpec` for `signal_session_coins_fill(dst, len)` overwriting `ptsTo dstPtr .full oldDst`. -/
@[expose] def coinsFillSpec (pl : LinkPlacement) (dqTape : Dfrac)
    (dstPtr nextPtr : BitVec 64) (oldDst tape : List (BitVec 8)) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜rb.x0 = dstPtr ∧
      rb.x1.toNat = oldDst.length ∧
      dstPtr.toNat + oldDst.length ≤ 2 ^ 64⌝ ∗
    ptsTo dstPtr .full oldDst ∗
    CoinsState pl dqTape nextPtr tape
  post := fun _ _ =>
    let nowLen := min tape.length oldDst.length
    ptsTo dstPtr .full (coinsDraw tape oldDst.length).1 ∗
    ptsTo nextPtr dqTape (tape.take nowLen) ∗
    CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen)

/-- `signal_session_coins_fillAtom` satisfies `coinsFillUninitSpec` (`0-sorry`). -/
theorem coins_fill_uninit_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8))
    (hpl : CoinsPlacement pl)
    (hctx : ctx ⊢ CoinsCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr signal_session_coins_fillAtom.id) ctx
      (coinsFillUninitSpec pl dqTape dstPtr nextPtr len tape) :=
  coins_fill_uninit_atom_ok_aux dqTape dstPtr nextPtr len tape
    (Entails.trans hctx (by unfold CoinsCodeCtx; sep_cancel))
    hpl.next_align hpl.left_align hpl.ven_fill_memcpy hpl.ven_fill_memset
    (AbiCallOk.mono_ctx (Entails.trans hctx (by unfold CoinsCodeCtx; sep_cancel))
      (memcpy_uninit_sym_ok dqTape (tape.take (min tape.length len)) hpl.sym_memcpy))
    (AbiCallOk.mono_ctx (Entails.trans hctx (by unfold CoinsCodeCtx; sep_cancel))
      (memset_uninit_sym_ok hpl.sym_memset))

/-- Symbol-addressed `signal_session_coins_fill` contract on `ptsToUninit` (`0-sorry`). -/
theorem coins_fill_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8))
    (hpl : CoinsPlacement pl)
    (hctx : ctx ⊢ CoinsCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr coinsFillSym) ctx
      (coinsFillUninitSpec pl dqTape dstPtr nextPtr len tape) := by
  rw [hpl.sym_coins_fill]
  exact coins_fill_uninit_atom_ok dqTape dstPtr nextPtr len tape hpl hctx

/-- `signal_session_coins_fillAtom` satisfies `coinsFillSpec` on initialized `ptsTo` (`0-sorry`). -/
theorem coins_fill_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64) (oldDst tape : List (BitVec 8))
    (hpl : CoinsPlacement pl)
    (hctx : ctx ⊢ CoinsCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr signal_session_coins_fillAtom.id) ctx
      (coinsFillSpec pl dqTape dstPtr nextPtr oldDst tape) := by
  have huninit := coins_fill_uninit_atom_ok (onExit := onExit) dqTape dstPtr nextPtr
    oldDst.length tape hpl hctx
  intro rb cap hsp hcap
  dsimp only [coinsFillSpec]
  exact Reaches.bupd_left
    (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (coinsFillUninitSpec pl dqTape dstPtr nextPtr oldDst.length tape).pre rb)
    (by dsimp only [coinsFillUninitSpec]; sep_frame)
    (huninit rb cap hsp hcap)

/-- Symbol-addressed `signal_session_coins_fill` contract on initialized `ptsTo` (`0-sorry`). -/
theorem coins_fill_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64) (oldDst tape : List (BitVec 8))
    (hpl : CoinsPlacement pl)
    (hctx : ctx ⊢ CoinsCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr coinsFillSym) ctx
      (coinsFillSpec pl dqTape dstPtr nextPtr oldDst tape) := by
  rw [hpl.sym_coins_fill]
  exact coins_fill_atom_ok dqTape dstPtr nextPtr oldDst tape hpl hctx

/-! ## 5. `<Coins as RngCore>::fill_bytes` & `<Coins as RngCore>::next_u32` -/

/-- `AbiSpec` for `<Coins as RngCore>::fill_bytes(&mut self, dst: &mut [u8])`:
ignores `x0` (`&mut Coins` ZST), reads `(dstPtr, len)` from `(x1, x2)`, and fills `dst` from
`CoinsState`. -/
@[expose] def ratchetCoinsFillBytesUninitSpec (pl : LinkPlacement) (dqTape : Dfrac)
    (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8)) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜rb.x1 = dstPtr ∧
      rb.x2.toNat = len ∧
      dstPtr.toNat + len ≤ 2 ^ 64⌝ ∗
    ptsToUninit dstPtr len ∗
    CoinsState pl dqTape nextPtr tape
  post := fun _ _ =>
    let nowLen := min tape.length len
    ptsTo dstPtr .full (coinsDraw tape len).1 ∗
    ptsTo nextPtr dqTape (tape.take nowLen) ∗
    CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen)

#derive_abi_frames ratchetCoinsFillBytesUninitSpec

/-- `<Coins as RngCore>::fill_bytes` (`ratchetFillBytesAtom`) satisfies
`ratchetCoinsFillBytesUninitSpec` (`0-sorry`). -/
theorem ratchet_coins_fill_bytes_uninit_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8))
    (hpl : CoinsPlacement pl)
    (hctx : ctx ⊢ CoinsCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr ratchetFillBytesAtom.id) ctx
      (ratchetCoinsFillBytesUninitSpec pl dqTape dstPtr nextPtr len tape) := by
  have hcode : ctx ⊢ CodeAtomLoaded ratchetFillBytesAtom pl :=
    Entails.trans hctx (by unfold CoinsCodeCtx; sep_cancel)
  have hndef := hpl.ndef_coins_fill
  have hven := hpl.ven_ratchet_fill_tail
  have hcallee := coins_fill_uninit_sym_ok (onExit := onExit) dqTape dstPtr nextPtr len tape
    hpl hctx
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [ratchetCoinsFillBytesUninitSpec]
  refine reaches_pure_4th fun ⟨hx1, hx2, hdst_bnd⟩ => ?_
  sym_steps 2
  sym_call hcallee

/-- Symbol-addressed `<Coins as RngCore>::fill_bytes` contract (`0-sorry`). -/
theorem ratchet_coins_fill_bytes_uninit_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8))
    (hpl : CoinsPlacement pl)
    (hctx : ctx ⊢ CoinsCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr ratchetCoinsFillBytesSym) ctx
      (ratchetCoinsFillBytesUninitSpec pl dqTape dstPtr nextPtr len tape) := by
  rw [hpl.sym_ratchet_fill_bytes]
  exact ratchet_coins_fill_bytes_uninit_atom_ok dqTape dstPtr nextPtr len tape hpl hctx

/-- `AbiSpec` for `<Coins as RngCore>::next_u32(&mut self) -> u32`: draws 4 bytes from `CoinsState`
and returns the little-endian `u32` zero-extended in `x0` (`stackNeed := 112` = `32 + 80`). -/
@[expose] def ratchetCoinsNextU32Spec (pl : LinkPlacement) (dqTape : Dfrac)
    (nextPtr : BitVec 64) (tape : List (BitVec 8)) : AbiSpec where
  stackNeed := 112
  pre := fun _ =>
    CoinsState pl dqTape nextPtr tape
  post := fun _ rb' =>
    let nowLen := min tape.length 4
    ⌜rb'.x0 = (coinsDrawU32 tape).1.zeroExtend 64⌝ ∗
    ptsTo nextPtr dqTape (tape.take nowLen) ∗
    CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen)

#derive_abi_frames ratchetCoinsNextU32Spec

/-- `<Coins as RngCore>::next_u32` (`ratchetNextU32Atom`) satisfies `ratchetCoinsNextU32Spec`
(`0-sorry`). -/
theorem ratchet_coins_next_u32_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dqTape : Dfrac) (nextPtr : BitVec 64) (tape : List (BitVec 8))
    (hpl : CoinsPlacement pl)
    (hctx : ctx ⊢ CoinsCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr ratchetNextU32Atom.id) ctx
      (ratchetCoinsNextU32Spec pl dqTape nextPtr tape) := by
  have hcode : ctx ⊢ CodeAtomLoaded ratchetNextU32Atom pl :=
    Entails.trans hctx (by unfold CoinsCodeCtx; sep_cancel)
  have hndef := hpl.ndef_coins_fill
  have hven := hpl.ven_ratchet_next_u32_call
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [ratchetCoinsNextU32Spec]
  sym_stack_alloc 32
  have hslot_eq :
      rb.sp - 32#64 + BitVec.ofNat 64 (16 + 18446744073709551612) =
        (rb.sp - 32#64 + 16#64) - 4#64 := by
    bv_omega
  have hslot_bnd : ((rb.sp - 32#64 + 16#64) - 4#64).toNat + 4 ≤ 2 ^ 64 := by
    have hsp_lt := rb.sp.isLt
    have hsub : (rb.sp - 32#64).toNat = rb.sp.toNat - 32 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]
      rfl
    have hadd16 : (rb.sp - 32#64 + 16#64).toNat = rb.sp.toNat - 16 := by
      rw [BitVec.toNat_add, hsub]
      change (rb.sp.toNat - 32 + 16) % 2 ^ 64 = _
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hadd16]; change 4 ≤ _; omega), hadd16]
    change rb.sp.toNat - 16 - 4 + 4 ≤ 2 ^ 64
    omega
  have hfill := coins_fill_sym_ok (onExit := onExit) dqTape
    ((rb.sp - 32#64 + 16#64) - 4#64) nextPtr (leBytes32 0#32) tape hpl hctx
  sym_steps
  have htr0 : BitVec.truncate 32 (0#64 : BitVec 64) = 0#32 := rfl
  rw [hslot_eq, htr0]
  have hpure_fill :
      (rb.sp - 32#64 + 16#64) - 4#64 = (rb.sp - 32#64 + 16#64) - 4#64 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)).toNat = (leBytes32 0#32).length ∧
      ((rb.sp - 32#64 + 16#64) - 4#64).toNat + (leBytes32 0#32).length ≤ 2 ^ 64 :=
    ⟨rfl, rfl, hslot_bnd⟩
  sym_call hfill
  rw [← leBytes32_coinsDrawU32 tape, ← hslot_eq]
  sym_steps
  sym_stack_free
  sym_ret

/-- Symbol-addressed `<Coins as RngCore>::next_u32` contract (`0-sorry`). -/
theorem ratchet_coins_next_u32_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dqTape : Dfrac) (nextPtr : BitVec 64) (tape : List (BitVec 8))
    (hpl : CoinsPlacement pl)
    (hctx : ctx ⊢ CoinsCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr ratchetCoinsNextU32Sym) ctx
      (ratchetCoinsNextU32Spec pl dqTape nextPtr tape) := by
  rw [hpl.sym_ratchet_next_u32]
  exact ratchet_coins_next_u32_atom_ok dqTape nextPtr tape hpl hctx

/-! ## 6. `hex::BytesToHexChars` Iterator (`next` & `size_hint`) -/

/-- Pure niche-encoded `Option<char>` word stored in `BytesToHexChars` (`0xffffffff#32` for `None`,
zero-extended ASCII byte for `Some`). -/
@[expose] def encodeOptHexChar (opt : Option (BitVec 8)) : BitVec 32 :=
  match opt with
  | none => 0xffffffff#32
  | some c => c.zeroExtend 32

/-- Pure step of `<BytesToHexChars as Iterator>::next`: yields the cached low-nibble char if
present, else consumes one byte from `rem` and looks up `(table[b >>> 4], table[b &&& 0xf])`. -/
@[expose] def hexIterNextPure (table rem : List (BitVec 8)) (cached : Option (BitVec 8)) :
    Option (BitVec 8) × List (BitVec 8) × Option (BitVec 8) :=
  match cached with
  | some c => (some c, rem, none)
  | none =>
    match rem with
    | [] => (none, [], none)
    | b :: rest =>
      let hi := table.getD (b >>> 4).toNat 0#8
      let lo := table.getD (b &&& 0xf#8).toNat 0#8
      (some hi, rest, some lo)

/-- Return register `w0` (zero-extended to 64 bits) of `<BytesToHexChars as Iterator>::next`. -/
@[expose] def encodeOptHexRet64 (opt : Option (BitVec 8)) : BitVec 64 :=
  (encodeOptHexChar opt).zeroExtend 64

/-- Memory layout of `hex::BytesToHexChars` (`28` bytes at `iterPtr`, 8-byte aligned):
- `+0x00`: `curPtr` (`u64`)
- `+0x08`: `endPtr = curPtr + rem.length` (`u64`)
- `+0x10`: `tablePtr` (`u64`, pointing to a 16-byte ASCII hex table)
- `+0x18`: `encodeOptHexChar cached` (`u32`) -/
@[expose] def BytesToHexCharsOwn (iterPtr curPtr tablePtr : BitVec 64)
    (dqSlice dqTab : Dfrac) (table rem : List (BitVec 8)) (cached : Option (BitVec 8)) :
    SepProp :=
  ⌜iterPtr.toNat % 8 = 0 ∧
    iterPtr.toNat + 28 ≤ 2 ^ 64 ∧
    curPtr.toNat + rem.length ≤ 2 ^ 64 ∧
    rem.length < 2 ^ 63 ∧
    table.length = 16 ∧
    tablePtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
  ptsToU64 iterPtr .full curPtr ∗
  ptsToU64 (iterPtr + 8#64) .full (curPtr + BitVec.ofNat 64 rem.length) ∗
  ptsToU64 (iterPtr + 16#64) .full tablePtr ∗
  ptsToU32 (iterPtr + 24#64) .full (encodeOptHexChar cached) ∗
  ptsTo curPtr dqSlice rem ∗
  ptsTo tablePtr dqTab table

/-- `AbiSpec` for `<BytesToHexChars as Iterator>::next(&mut self)`. -/
@[expose] def hexNextSpec (iterPtr curPtr tablePtr : BitVec 64)
    (dqSlice dqTab : Dfrac) (table rem : List (BitVec 8)) (cached : Option (BitVec 8)) :
    AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = iterPtr⌝ ∗
    BytesToHexCharsOwn iterPtr curPtr tablePtr dqSlice dqTab table rem cached
  post := fun _ rb' =>
    let (out, rem', cached') := hexIterNextPure table rem cached
    let adv := if cached.isNone && !rem.isEmpty then 1 else 0
    ⌜rb'.x0 = encodeOptHexRet64 out⌝ ∗
    ptsTo curPtr dqSlice (rem.take adv) ∗
    BytesToHexCharsOwn iterPtr (curPtr + BitVec.ofNat 64 adv) tablePtr
      dqSlice dqTab table rem' cached'

/-- `<BytesToHexChars as Iterator>::next` (`hexNextAtom`) satisfies `hexNextSpec` (`0-sorry`). -/
theorem hex_next_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (iterPtr curPtr tablePtr : BitVec 64)
    (dqSlice dqTab : Dfrac) (table rem : List (BitVec 8)) (cached : Option (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr hexNextAtom.id)
      (CodeAtomLoaded hexNextAtom pl)
      (hexNextSpec iterPtr curPtr tablePtr dqSlice dqTab table rem cached) :=
  hex_next_atom_ok_aux onExit pl iterPtr curPtr tablePtr dqSlice dqTab table rem cached

/-- Symbol-addressed `<BytesToHexChars as Iterator>::next` contract (`0-sorry`). -/
theorem hex_next_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (iterPtr curPtr tablePtr : BitVec 64)
    (dqSlice dqTab : Dfrac) (table rem : List (BitVec 8)) (cached : Option (BitVec 8))
    (hpl : CoinsPlacement pl)
    (hctx : ctx ⊢ CoinsCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr bytesToHexNextSym) ctx
      (hexNextSpec iterPtr curPtr tablePtr dqSlice dqTab table rem cached) := by
  rw [hpl.sym_hex_next]
  exact AbiCallOk.mono_ctx (Entails.trans hctx (by unfold CoinsCodeCtx; sep_cancel))
    (hex_next_atom_ok onExit pl iterPtr curPtr tablePtr dqSlice dqTab table rem cached)

/-- Exact item count returned by `<BytesToHexChars as Iterator>::size_hint`. -/
@[expose] def hexIterLenPure (rem : List (BitVec 8)) (cached : Option (BitVec 8)) : Nat :=
  2 * rem.length + (if cached.isSome then 1 else 0)

/-- `AbiSpec` for `<BytesToHexChars as Iterator>::size_hint(&self) -> (usize, Option<usize>)`
writing `(len, Some(len))` (`24` bytes: `[len, 1, len]`) to `sretPtr` (`x8`). -/
@[expose] def hexSizeHintSpec (sretPtr iterPtr curPtr tablePtr : BitVec 64)
    (dqSlice dqTab : Dfrac) (table rem : List (BitVec 8)) (cached : Option (BitVec 8)) :
    AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧
      rb.x0 = iterPtr ∧
      sretPtr.toNat % 8 = 0 ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      rem.length < 2 ^ 62⌝ ∗
    ptsToUninit sretPtr 24 ∗
    BytesToHexCharsOwn iterPtr curPtr tablePtr dqSlice dqTab table rem cached
  post := fun _ _ =>
    let n := BitVec.ofNat 64 (hexIterLenPure rem cached)
    ptsToU64 sretPtr .full n ∗
    ptsToU64 (sretPtr + 8#64) .full 1#64 ∗
    ptsToU64 (sretPtr + 16#64) .full n ∗
    BytesToHexCharsOwn iterPtr curPtr tablePtr dqSlice dqTab table rem cached

/-- `<BytesToHexChars as Iterator>::size_hint` (`hexSizeHintAtom`) satisfies `hexSizeHintSpec`
(`0-sorry`). -/
theorem hex_size_hint_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sretPtr iterPtr curPtr tablePtr : BitVec 64)
    (dqSlice dqTab : Dfrac) (table rem : List (BitVec 8)) (cached : Option (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr hexSizeHintAtom.id)
      (CodeAtomLoaded hexSizeHintAtom pl)
      (hexSizeHintSpec sretPtr iterPtr curPtr tablePtr dqSlice dqTab table rem cached) :=
  hex_size_hint_atom_ok_aux onExit pl sretPtr iterPtr curPtr tablePtr dqSlice dqTab table rem cached

/-- Symbol-addressed `<BytesToHexChars as Iterator>::size_hint` contract (`0-sorry`). -/
theorem hex_size_hint_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr iterPtr curPtr tablePtr : BitVec 64)
    (dqSlice dqTab : Dfrac) (table rem : List (BitVec 8)) (cached : Option (BitVec 8))
    (hpl : CoinsPlacement pl)
    (hctx : ctx ⊢ CoinsCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr bytesToHexSizeHintSym) ctx
      (hexSizeHintSpec sretPtr iterPtr curPtr tablePtr dqSlice dqTab table rem cached) := by
  rw [hpl.sym_hex_size_hint]
  exact AbiCallOk.mono_ctx (Entails.trans hctx (by unfold CoinsCodeCtx; sep_cancel))
    (hex_size_hint_atom_ok onExit pl sretPtr iterPtr curPtr tablePtr dqSlice dqTab table rem cached)

/-! ## 5. Shared Tape-Advance & Stride-4 Draw Helpers -/

@[expose] def coinsDw (tape : List (BitVec 8)) (bOff j : Nat) : BitVec 32 :=
  (coinsDrawU32 (tape.drop (bOff + 4 * j))).1

@[expose] def coinsTb (tape : List (BitVec 8)) (bOff j : Nat) : BitVec 8 :=
  tape.getD (bOff + 4 * j) 0#8

theorem drawWord_truncate8 (tape : List (BitVec 8)) (off : Nat) :
    (coinsDrawU32 (tape.drop off)).1.truncate 8 = tape.getD off 0#8 := by
  unfold coinsDrawU32 coinsDraw word32OfBytesLE; dsimp only
  have hget0 : ((tape.drop off).take (min (tape.drop off).length 4) ++
      List.replicate (4 - min (tape.drop off).length 4) 0#8).getD 0 0#8 =
      tape.getD off 0#8 := by
    cases hts : tape.drop off with
    | nil =>
      have hle : tape.length ≤ off := List.drop_eq_nil_iff.mp hts
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
    | cons b rest =>
      have hmin : min (b :: rest).length 4 = min rest.length 3 + 1 := by simp; omega
      have hget : tape.getD off 0#8 = b := by
        have h1 : (tape.drop off).getD 0 0#8 = tape.getD off 0#8 := by simp [List.getD_eq_getElem?_getD]
        rw [← h1, hts]; rfl
      rw [hmin, hget]; rfl
  rw [hget0]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_append]
  simp [hi]

theorem coinsDw_truncate8 (tape : List (BitVec 8)) (bOff j : Nat) :
    (coinsDw tape bOff j).truncate 8 = tape.getD (bOff + 4 * j) 0#8 :=
  drawWord_truncate8 tape (bOff + 4 * j)

theorem tape_take_min_append (tape : List (BitVec 8)) (m step : Nat) :
    tape.take (Nat.min m tape.length) ++
      (tape.drop m).take (Nat.min (tape.drop m).length step) =
      tape.take (Nat.min (m + step) tape.length) := by
  have h1 : tape.take (Nat.min m tape.length) = tape.take m := by rw [List.take_eq_take_iff]; simp
  have h2 : (tape.drop m).take (Nat.min (tape.drop m).length step) = (tape.drop m).take step := by
    rw [List.take_eq_take_iff]; simp [Nat.min_comm]
  have h3 : tape.take (Nat.min (m + step) tape.length) = tape.take (m + step) := by
    rw [List.take_eq_take_iff]; simp
  rw [h1, h2, h3]
  have hsplit : tape.take (m + step) = (tape.take (m + step)).take m ++ (tape.take (m + step)).drop m :=
    (List.take_append_drop m (tape.take (m + step))).symm
  rw [hsplit, List.take_take, Nat.min_eq_left (by omega), List.drop_take,
    show m + step - m = step by omega]

theorem coins_advance_merge (pl : LinkPlacement) (nextPtr : BitVec 64) (dqTape : Dfrac)
    (tape : List (BitVec 8)) (m step : Nat) (hstep : m + step ≤ 2 ^ 64) :
    (ptsTo nextPtr dqTape (tape.take (Nat.min m tape.length)) ∗
     ptsTo (nextPtr + BitVec.ofNat 64 (Nat.min m tape.length)) dqTape
       ((tape.drop m).take (Nat.min (tape.drop m).length step)) ∗
     CoinsState pl dqTape
       ((nextPtr + BitVec.ofNat 64 (Nat.min m tape.length)) +
         BitVec.ofNat 64 (Nat.min (tape.drop m).length step))
       ((tape.drop m).drop (Nat.min (tape.drop m).length step))) =
    (ptsTo nextPtr dqTape (tape.take (Nat.min (m + step) tape.length)) ∗
     CoinsState pl dqTape
       (nextPtr + BitVec.ofNat 64 (Nat.min (m + step) tape.length))
       (tape.drop (m + step))) := by
  have hlen1 : (tape.take (Nat.min m tape.length)).length = Nat.min m tape.length := by
    rw [List.length_take, Nat.min_eq_left (Nat.min_le_right _ _)]
  have hlen2 : ((tape.drop m).take (Nat.min (tape.drop m).length step)).length =
      Nat.min (tape.drop m).length step := by
    rw [List.length_take, Nat.min_eq_left (Nat.min_le_left _ _)]
  have hsum : Nat.min m tape.length + Nat.min (tape.drop m).length step =
      Nat.min (m + step) tape.length := by
    rw [List.length_drop]; simp only [Nat.min_def]; split <;> split <;> split <;> omega
  have hdrop : (tape.drop m).drop (Nat.min (tape.drop m).length step) = tape.drop (m + step) := by
    rw [List.drop_drop]; simp only [Nat.min_def]
    split
    · rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by simp at *; omega)]
    · rfl
  have hptr : (nextPtr + BitVec.ofNat 64 (Nat.min m tape.length)) +
      BitVec.ofNat 64 (Nat.min (tape.drop m).length step) =
      nextPtr + BitVec.ofNat 64 (Nat.min (m + step) tape.length) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hsum]
  have hpts : (ptsTo nextPtr dqTape (tape.take (Nat.min m tape.length)) ∗
      ptsTo (nextPtr + BitVec.ofNat 64 (Nat.min m tape.length)) dqTape
        ((tape.drop m).take (Nat.min (tape.drop m).length step))) =
      ptsTo nextPtr dqTape (tape.take (Nat.min (m + step) tape.length)) := by
    have hsum_le : (tape.take (Nat.min m tape.length)).length +
        ((tape.drop m).take (Nat.min (tape.drop m).length step)).length ≤ 2 ^ 64 := by
      rw [hlen1, hlen2, hsum]; exact Nat.le_trans (Nat.min_le_left _ _) hstep
    have h := AtomSep.ptsTo_append (addr := nextPtr) (dq := dqTape)
      (bs1 := tape.take (Nat.min m tape.length))
      (bs2 := (tape.drop m).take (Nat.min (tape.drop m).length step)) hsum_le
    rw [hlen1, tape_take_min_append] at h; exact h.symm
  rw [← AtomSep.sepConj_assoc, hpts, hptr, hdrop]

theorem reaches_coins_merge {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (pl : LinkPlacement) (nextPtr : BitVec 64) (dqTape : Dfrac)
    (tape : List (BitVec 8)) (m step m' : Nat) (hm' : m + step = m') (hstep : m' ≤ 2 ^ 64)
    (hperm : P ⊢
      (ptsTo nextPtr dqTape (tape.take (Nat.min m tape.length)) ∗
       ptsTo (nextPtr + BitVec.ofNat 64 (Nat.min m tape.length)) dqTape
         ((tape.drop m).take (Nat.min (tape.drop m).length step)) ∗
       CoinsState pl dqTape
         (nextPtr + BitVec.ofNat 64 (Nat.min m tape.length + Nat.min (tape.drop m).length step))
         ((tape.drop m).drop (Nat.min (tape.drop m).length step))) ∗ R)
    (hk : Reaches onExit pc
      (ptsTo nextPtr dqTape (tape.take (Nat.min m' tape.length)) ∗
       CoinsState pl dqTape
         (nextPtr + BitVec.ofNat 64 (Nat.min m' tape.length))
         (tape.drop m') ∗ R) post) :
    Reaches onExit pc P post := by
  subst hm'
  refine Reaches.mono_pre hperm ?_
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, coins_advance_merge pl nextPtr dqTape tape m step hstep,
    AtomSep.sepConj_assoc]
  exact hk

end LibsignalBinary.Proofs.Cli.Coins
