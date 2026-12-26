/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import ProofLib.Arm64.ABI.FrameAuto
import GeneratedLean.VDec.CliV5CoinsFillDecomp
import GeneratedLean.VDec.CliV5CoinsFillBytesDecomp
import GeneratedLean.VDec.CliV5CoinsNextU32Decomp

/-!
# CLI Coins CSPRNG Proofs (`LibsignalBinary.Proofs.Cli.Coins`)

Proves `0-sorry` `AbiCallOk` (`Reaches`) contracts for the CLI's global randomness tape
(`coins::{NEXT,LEFT}`, `signal_session_coins_fill`, and `<Coins as RngCore>::{fill_bytes,next_u32}`)
in `GeneratedLean.CliAtoms` (`LibsignalBinary`) using ProofLib V5 (`MidProg` over verified
`arm64-decompile` certificates).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.Coins

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  CodeAtomLoaded RWDataAtomInit BssDataAtomInit StackBelow Reaches regsOwn ptsTo ptsToU8 ptsToU32
  ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add rwDataAtomInit_realizes_bytes sepConj_mono)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyAtom memsetAtom memcpyUninitSpec memsetUninitSpec
  memcpy_uninit_sym_ok memset_uninit_sym_ok)
open LibsignalBinary.Generated.Cli (signal_session_coins_fillAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT_0Atom
  rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT_0Atom
  rNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore10fill_bytesAtom
  rNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32Atom
  rNvXs_CsdsoXup5iQRd_3hexNtB4_15BytesToHexCharsNtNtNtNtCs2kXltWtc1W_4core4iter6traits8iterator8Iterator4nextAtom
  rNvXs_CsdsoXup5iQRd_3hexNtB4_15BytesToHexCharsNtNtNtNtCs2kXltWtc1W_4core4iter6traits8iterator8Iterator9size_hintAtom)

/-! ## 1. Symbol Names, Placement Invariants, and Code Context -/

/-- Mangled symbol name for `signal_session_coins_fill`. -/
@[expose] def coinsFillSym : String := "signal_session_coins_fill"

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
  sym_coins_fill : pl.symAddr coinsFillSym = pl.atomAddr signal_session_coins_fillAtom.id := by decide
  sym_ratchet_fill_bytes : pl.symAddr ratchetCoinsFillBytesSym = pl.atomAddr ratchetFillBytesAtom.id := by decide
  sym_ratchet_next_u32 : pl.symAddr ratchetCoinsNextU32Sym = pl.atomAddr ratchetNextU32Atom.id := by decide
  sym_hex_next : pl.symAddr bytesToHexNextSym = pl.atomAddr hexNextAtom.id := by decide
  sym_hex_size_hint : pl.symAddr bytesToHexSizeHintSym = pl.atomAddr hexSizeHintAtom.id := by decide
  sym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by decide
  sym_memset : pl.symAddr "memset" = pl.atomAddr memsetAtom.id := by decide
  ndef_coins_fill : pl.undefWeak coinsFillSym = false := by decide
  next_align : (pl.atomAddr nextGlobalAtom.id).toNat % 8 = 0 := by decide
  left_align : (pl.atomAddr leftGlobalAtom.id).toNat % 8 = 0 := by decide
  ven_fill_memcpy : pl.veneerAt signal_session_coins_fillAtom.id 0x44 = none := by decide
  ven_fill_memset : pl.veneerAt signal_session_coins_fillAtom.id 0x54 = none := by decide
  ven_ratchet_fill_tail : pl.veneerAt ratchetFillBytesAtom.id 0x08 = none := by decide
  ven_ratchet_next_u32_call : pl.veneerAt ratchetNextU32Atom.id 0x18 = none := by decide

/-- Persistent code context for `coins` and `hex::BytesToHexChars` (including `memcpy`/`memset`). -/
@[expose] def CoinsCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded signal_session_coins_fillAtom pl ∗ CodeAtomLoaded ratchetFillBytesAtom pl ∗
  CodeAtomLoaded ratchetNextU32Atom pl ∗ CodeAtomLoaded hexNextAtom pl ∗
  CodeAtomLoaded hexSizeHintAtom pl ∗ CodeAtomLoaded memcpyAtom pl ∗ CodeAtomLoaded memsetAtom pl

instance instSepPersistentCoinsCodeCtx (pl : LinkPlacement) :
    SepPersistent (CoinsCodeCtx pl) := by
  unfold CoinsCodeCtx; infer_instance

/-! ## 2. Pure Tape Model & Global State Ownership -/

/-- Pure `signal_session_coins_fill` draw: takes up to `len` bytes from `tape`, zero-padding past
the end, and returns `(drawnBytes, remainingTape)`. -/
@[expose] def coinsDraw (tape : List (BitVec 8)) (len : Nat) : List (BitVec 8) × List (BitVec 8) :=
  let nowLen := min tape.length len
  (tape.take nowLen ++ List.replicate (len - nowLen) 0#8, tape.drop nowLen)

theorem coinsDraw_fst_length (tape : List (BitVec 8)) (len : Nat) :
    (coinsDraw tape len).1.length = len := by
  dsimp only [coinsDraw]; rw [List.length_append, List.length_take, List.length_replicate]; omega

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
@[expose] def CoinsGlobalsOwn (pl : LinkPlacement) (nextPtr : BitVec 64) (leftLen : Nat) : SepProp :=
  ptsToU64 (pl.atomAddr nextGlobalAtom.id) .full nextPtr ∗
  ptsToU64 (pl.atomAddr leftGlobalAtom.id) .full (BitVec.ofNat 64 leftLen)

/-- Initial pre-`install` state of `NEXT = 1#64` (`ptr::dangling_mut()`) and `LEFT = 0` unpacked
from `RWDataAtomInit NEXT_0Atom ∗ BssDataAtomInit LEFT_0Atom`. -/
theorem coinsGlobals_of_writableInit (pl : LinkPlacement) :
    (RWDataAtomInit nextGlobalAtom pl ∗ BssDataAtomInit leftGlobalAtom pl) ⊢
      CoinsGlobalsOwn pl 1#64 0 := by
  refine sepConj_mono (Entails.trans (rwDataAtomInit_realizes_bytes nextGlobalAtom pl) ?_) ?_
  · change ptsTo (pl.atomAddr nextGlobalAtom.id) .full nextGlobalAtom.bytes ⊢
      ptsTo (pl.atomAddr nextGlobalAtom.id) .full (leBytes64 1#64)
    rw [show nextGlobalAtom.bytes = leBytes64 1#64 by decide]; exact Entails.rfl
  · unfold BssDataAtomInit ptsToU64
    rw [show List.replicate leftGlobalAtom.size (0#8 : BitVec 8) = leBytes64 0#64 by decide]
    exact Entails.rfl

/-- Installed coins state: `NEXT` points to `nextPtr`, `LEFT` holds `tape.length`, and `nextPtr`
holds the unread `tape` bytes at fraction `dqTape` (`.discarded` after `coins.leak()`). -/
@[expose] def CoinsState (pl : LinkPlacement) (dqTape : Dfrac)
    (nextPtr : BitVec 64) (tape : List (BitVec 8)) : SepProp :=
  ⌜tape.length < 2 ^ 64 ∧ nextPtr.toNat + tape.length ≤ 2 ^ 64⌝ ∗
  CoinsGlobalsOwn pl nextPtr tape.length ∗ ptsTo nextPtr dqTape tape

/-- Pre-`install` empty `CoinsState` directly from `RWDataAtomInit NEXT_0 ∗ BssDataAtomInit LEFT_0`. -/
theorem coinsState_empty_of_writableInit (pl : LinkPlacement) (dqTape : Dfrac) :
    (RWDataAtomInit nextGlobalAtom pl ∗ BssDataAtomInit leftGlobalAtom pl) ⊢
      CoinsState pl dqTape 1#64 [] := by
  refine Entails.trans (coinsGlobals_of_writableInit pl) ?_
  unfold CoinsState; simp only [AtomSep.ptsTo_nil]
  exact AtomSep.pure_sepConj_intro_left ⟨by decide, by decide⟩ (by sep_cancel)

/-- Pure assembly of `CoinsState` after storing `(basePtr, tape.length)` into `NEXT` and `LEFT`. -/
theorem coinsState_of_install (pl : LinkPlacement) (dqTape : Dfrac)
    (basePtr : BitVec 64) (tape : List (BitVec 8))
    (hlt : tape.length < 2 ^ 64) (hbnd : basePtr.toNat + tape.length ≤ 2 ^ 64) :
    (CoinsGlobalsOwn pl basePtr tape.length ∗ ptsTo basePtr dqTape tape) ⊢
      CoinsState pl dqTape basePtr tape :=
  AtomSep.pure_sepConj_intro_left ⟨hlt, hbnd⟩ Entails.rfl

/-! ## 3. `signal_session_coins_fill`, `fill_bytes`, & `next_u32` (ProofLib V5) -/

/-- `AbiSpec` for `signal_session_coins_fill(dst, len)` writing into `ptsToUninit dstPtr len`. -/
@[expose] def coinsFillUninitSpec (pl : LinkPlacement) (dqTape : Dfrac)
    (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8)) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜rb.x0 = dstPtr ∧ rb.x1.toNat = len ∧ dstPtr.toNat + len ≤ 2 ^ 64⌝ ∗
    ptsToUninit dstPtr len ∗ CoinsState pl dqTape nextPtr tape
  post := fun _ _ =>
    let nowLen := min tape.length len
    ptsTo dstPtr .full (coinsDraw tape len).1 ∗ ptsTo nextPtr dqTape (tape.take nowLen) ∗
    CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen)

/-- `AbiSpec` for `signal_session_coins_fill(dst, len)` overwriting `ptsTo dstPtr .full oldDst`. -/
@[expose] def coinsFillSpec (pl : LinkPlacement) (dqTape : Dfrac)
    (dstPtr nextPtr : BitVec 64) (oldDst tape : List (BitVec 8)) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜rb.x0 = dstPtr ∧ rb.x1.toNat = oldDst.length ∧ dstPtr.toNat + oldDst.length ≤ 2 ^ 64⌝ ∗
    ptsTo dstPtr .full oldDst ∗ CoinsState pl dqTape nextPtr tape
  post := fun _ _ =>
    let nowLen := min tape.length oldDst.length
    ptsTo dstPtr .full (coinsDraw tape oldDst.length).1 ∗ ptsTo nextPtr dqTape (tape.take nowLen) ∗
    CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen)

private theorem bv_sub_of_le {a b : Nat} (ha : a < 2 ^ 64) (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le]
  · simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  · rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
    exact hle

private theorem ptr_add_rem_bound (p : BitVec 64) {k n : Nat} (hk : k ≤ n)
    (hb : p.toNat + n ≤ 2 ^ 64) :
    (p + BitVec.ofNat 64 k).toNat + (n - k) ≤ 2 ^ 64 := by
  by_cases hlt : k < n
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show n - k = 0 by omega, Nat.add_zero]; exact Nat.le_of_lt (p + BitVec.ofNat 64 k).isLt

private def memcpyUninitPreFn (dq : Dfrac) (srcBs : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [dst, src, n] =>
    ⌜srcBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs
  | _ => ⌜False⌝

private def memcpyUninitPostFn (dq : Dfrac) (srcBs : List (BitVec 8)) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, src, _], [r0] => ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜r0 = dst⌝
  | _, _ => ⌜False⌝

private def memsetUninitPreFn : List (BitVec 64) → SepProp
  | [dst, _, n] => ⌜dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst n.toNat
  | _ => ⌜False⌝

private def memsetUninitPostFn : List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, c, n], [r0] =>
    ptsTo dst .full (List.replicate n.toNat (BitVec.truncate 8 c)) ∗ ⌜r0 = dst⌝
  | _, _ => ⌜False⌝

private def coinsFillUninitPreFn (pl : LinkPlacement) (dqTape : Dfrac)
    (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8)) :
    List (BitVec 64) → SepProp
  | [x0, x1] =>
    ⌜x0 = dstPtr ∧ x1.toNat = len ∧ dstPtr.toNat + len ≤ 2 ^ 64⌝ ∗
    ptsToUninit dstPtr len ∗ CoinsState pl dqTape nextPtr tape
  | _ => ⌜False⌝

private def coinsFillPostFn (pl : LinkPlacement) (dqTape : Dfrac)
    (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8)) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | _, _ =>
    let nowLen := min tape.length len
    ptsTo dstPtr .full (coinsDraw tape len).1 ∗ ptsTo nextPtr dqTape (tape.take nowLen) ∗
    CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen)

private theorem resolveTarget_sym_zero (pl : LinkPlacement) (s : String) :
    pl.resolveTarget (.sym s false) 0 = pl.symAddr s := by
  change pl.symAddr s + 0#64 = pl.symAddr s; simp

private theorem ctx_entails_veneers {ctx : SepProp} {atom : AtomSep.ObjLink.CodeAtom}
    {pl : LinkPlacement}
    (hno : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      pl.veneerAt atom.id r.offset = none) :
    ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded atom pl :=
  Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs hno)

/-- `signal_session_coins_fillAtom` satisfies `coinsFillUninitSpec` (`0-sorry`, ProofLib V5). -/
theorem coins_fill_uninit_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8))
    (hpl : CoinsPlacement pl) (hctx : ctx ⊢ CoinsCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr signal_session_coins_fillAtom.id) ctx
      (coinsFillUninitSpec pl dqTape dstPtr nextPtr len tape) := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5 in
  open GeneratedLean.VDec.CliV5CoinsFillDecomp
    (cliCoinsFill_ccTable cliCoinsFill_hints cliCoinsFill_l2 cliCoinsFill_lowerSound) in
  let nowLen := min tape.length len
  let srcTake := tape.take nowLen
  let symAddr : SymId → BitVec 64
    | 0 => pl.atomAddr nextGlobalAtom.id
    | 1 => pl.atomAddr leftGlobalAtom.id
    | 2 => pl.symAddr "memcpy"
    | 3 => pl.symAddr "memset"
    | _ => pl.atomAddr signal_session_coins_fillAtom.id
  let stackOf : SymId → Nat := fun s => if s = 4 then 80 else 0
  let ext0 := Arm64EnvCtx.empty symAddr cliCoinsFill_ccTable
  let ext1 := ext0.withCall 2 1
    (Bridges.mkV4GprSpec 1 3 1 (memcpyUninitPreFn dqTape srcTake) (memcpyUninitPostFn dqTape srcTake))
  let ext := ext1.withCall 3 1 (Bridges.mkV4GprSpec 1 3 1 memsetUninitPreFn memsetUninitPostFn)
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_empty symAddr cliCoinsFill_ccTable stackOf) (by rfl) (Nat.zero_le _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (AbiCallOk.mono_ctx (Entails.trans hctx (by unfold CoinsCodeCtx; sep_cancel))
        (memcpy_uninit_sym_ok dqTape srcTake hpl.sym_memcpy))
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr hExt1 (by rfl) (Nat.zero_le _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (AbiCallOk.mono_ctx (Entails.trans hctx (by unfold CoinsCodeCtx; sep_cancel))
        (memset_uninit_sym_ok hpl.sym_memset))
  let prog : MidProg := MidProg.add MidProg.empty 4 { fn := cliCoinsFill_l2, cc := 0 }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rfl) ?_
    intro envCtx hSym _ _ hEnv
    refine arm64NoTpidr_to_with (cliCoinsFill_lowerSound onExit pl ctx envCtx
      (Entails.trans hctx (by unfold CoinsCodeCtx; sep_cancel))
      (ctx_entails_veneers fun r hr hk => by
        simp only [signal_session_coins_fillAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp_all [hpl.ven_fill_memcpy, hpl.ven_fill_memset])
      (fun desc calleeCc sig spec hMem hLk hSig hCall => by
        simp only [cliCoinsFill_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl
        · exact ⟨rfl, resolveTarget_sym_zero pl "memcpy" ▸ hEnv 2 1 calleeCc sig spec hLk hSig hCall⟩
        · exact ⟨rfl, resolveTarget_sym_zero pl "memset" ▸ hEnv 3 1 calleeCc sig spec hLk hSig hCall⟩)
      (fun desc hMem => by
        simp only [cliCoinsFill_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl
        · rw [hSym]; change pl.atomAddr nextGlobalAtom.id + 0#64 = pl.atomAddr nextGlobalAtom.id + 0#64 + 0#64; simp
        · rw [hSym]; change pl.atomAddr leftGlobalAtom.id + 0#64 = pl.atomAddr leftGlobalAtom.id + 0#64 + 0#64; simp))
  refine abiCallOk_of_wpProgCall_gpr (sym := 4) (ccId := 0) (nArgs := 2) (nRets := 1) (tp := 0#64)
    hLinked (by rfl) (Nat.le_refl 80)
    (preFn := coinsFillUninitPreFn pl dqTape dstPtr nextPtr len tape)
    (postFn := coinsFillPostFn pl dqTape dstPtr nextPtr len tape)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hLen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hLen
  dsimp only [coinsFillUninitPreFn, CoinsState, CoinsGlobalsOwn]
  refine Entails.trans (by sep_frame : _ ⊢
      ⌜(x0 = dstPtr ∧ x1.toNat = len ∧ dstPtr.toNat + len ≤ 2 ^ 64) ∧
        (tape.length < 2 ^ 64 ∧ nextPtr.toNat + tape.length ≤ 2 ^ 64)⌝ ∗
      (ctx ∗ ptsToUninit dstPtr len ∗
        ptsToU64 (pl.atomAddr nextGlobalAtom.id) .full nextPtr ∗
        ptsToU64 (pl.atomAddr leftGlobalAtom.id) .full (BitVec.ofNat 64 tape.length) ∗
        ptsTo nextPtr dqTape tape)) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨⟨hx0, hx1_len, hdst_bnd⟩, ⟨htape_lt, hnext_bnd⟩⟩ => ?_
  subst x0
  have hlen_lt : len < 2 ^ 64 := by rw [← hx1_len]; exact x1.isLt
  have hx1_eq : x1 = BitVec.ofNat 64 len := by rw [← hx1_len]; simp
  subst x1
  have hnow_le_len : nowLen ≤ len := Nat.min_le_right _ _
  have hnow_le_tape : nowLen ≤ tape.length := Nat.min_le_left _ _
  have hnow_toNat : (BitVec.ofNat 64 nowLen).toNat = nowLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrem_sub_toNat : (BitVec.ofNat 64 len - BitVec.ofNat 64 nowLen).toNat = len - nowLen := by
    rw [bv_sub_of_le hlen_lt hnow_le_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have htl : srcTake.length = nowLen := List.length_take_of_le hnow_le_tape
  have hdst_split : ptsToUninit dstPtr len =
      (ptsToUninit dstPtr (BitVec.ofNat 64 nowLen).toNat ∗
       ptsToUninit (dstPtr + BitVec.ofNat 64 nowLen)
         (BitVec.ofNat 64 len - BitVec.ofNat 64 nowLen).toNat) := by
    rw [hnow_toNat, hrem_sub_toNat, ← ptsToUninit_add (by omega), Nat.add_sub_of_le hnow_le_len]
  have htape_split : ptsTo nextPtr dqTape tape =
      (ptsTo nextPtr dqTape srcTake ∗
       ptsTo (nextPtr + BitVec.ofNat 64 nowLen) dqTape (tape.drop nowLen)) := by
    have hsp_app := ptsTo_append (addr := nextPtr) (dq := dqTape)
      (bs1 := srcTake) (bs2 := tape.drop nowLen) (by rw [htl, List.length_drop]; omega)
    rwa [List.take_append_drop, htl] at hsp_app
  rw [hdst_split, htape_split]
  prog_inline; intro ab _
  wp_erased_enter_l2
  prog_steps_block
  have hult1 : BitVec.ult (BitVec.ofNat 64 tape.length) (BitVec.ofNat 64 len) =
      decide (tape.length < len) := by
    simp [BitVec.ult, Nat.mod_eq_of_lt htape_lt, Nat.mod_eq_of_lt hlen_lt]
  have hmin_if : (if tape.length < len then BitVec.ofNat 64 tape.length else BitVec.ofNat 64 len) =
      BitVec.ofNat 64 nowLen := by
    dsimp only [nowLen]
    by_cases h : tape.length < len
    · simp [h, Nat.min_eq_left (Nat.le_of_lt h)]
    · simp [h, Nat.min_eq_right (Nat.le_of_not_lt h)]
  simp only [hult1, decide_eq_true_eq, hmin_if]
  prog_ext_call! => _r0
  prog_steps_block
  prog_ext_call! => _r1
  · rw [hrem_sub_toNat]; exact ptr_add_rem_bound dstPtr hnow_le_len hdst_bnd
  · prog_steps_block
    have hzero8 : BitVec.truncate 8 (0#64 : BitVec 64) = 0#8 := rfl
    have htape_sub_eq : BitVec.ofNat 64 tape.length - BitVec.ofNat 64 nowLen =
        BitVec.ofNat 64 (tape.drop nowLen).length := by
      rw [bv_sub_of_le htape_lt hnow_le_tape, List.length_drop]
    have hmerge_dst : (ptsTo dstPtr .full srcTake ∗
         ptsTo (dstPtr + BitVec.ofNat 64 nowLen) .full
           (List.replicate (len - nowLen) 0#8)) = ptsTo dstPtr .full (coinsDraw tape len).1 := by
      dsimp only [coinsDraw]; rw [ptsTo_append (by rw [htl, List.length_replicate]; omega), htl]
    have hdrop_lt : (tape.drop nowLen).length < 2 ^ 64 := by rw [List.length_drop]; omega
    have hnext_add_bnd : (nextPtr + BitVec.ofNat 64 nowLen).toNat +
        (tape.drop nowLen).length ≤ 2 ^ 64 := by
      rw [List.length_drop]; exact ptr_add_rem_bound nextPtr hnow_le_tape hnext_bnd
    dsimp only [Bridges.matchGprList, coinsFillPostFn, CoinsState, CoinsGlobalsOwn]
    simp only [hrem_sub_toNat, hzero8, htape_sub_eq]
    rw [← hmerge_dst]
    refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (AtomSep.pure_sepConj_intro_left ⟨hdrop_lt, hnext_add_bnd⟩ Entails.rfl)))
    sep_cancel

/-- Symbol-addressed `signal_session_coins_fill` contract on `ptsToUninit` (`0-sorry`). -/
theorem coins_fill_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64)
    (len : Nat) (tape : List (BitVec 8)) (hpl : CoinsPlacement pl) (hctx : ctx ⊢ CoinsCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr coinsFillSym) ctx
      (coinsFillUninitSpec pl dqTape dstPtr nextPtr len tape) :=
  hpl.sym_coins_fill ▸ coins_fill_uninit_atom_ok dqTape dstPtr nextPtr len tape hpl hctx

/-- `signal_session_coins_fillAtom` satisfies `coinsFillSpec` on initialized `ptsTo` (`0-sorry`). -/
theorem coins_fill_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64)
    (oldDst tape : List (BitVec 8)) (hpl : CoinsPlacement pl) (hctx : ctx ⊢ CoinsCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr signal_session_coins_fillAtom.id) ctx
      (coinsFillSpec pl dqTape dstPtr nextPtr oldDst tape) := fun rb cap hsp hcap =>
  Reaches.bupd_left (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (coinsFillUninitSpec pl dqTape dstPtr nextPtr oldDst.length tape).pre rb)
    (by dsimp only [coinsFillSpec, coinsFillUninitSpec]; sep_frame)
    (coins_fill_uninit_atom_ok dqTape dstPtr nextPtr oldDst.length tape hpl hctx rb cap hsp hcap)

/-- Symbol-addressed `signal_session_coins_fill` contract on initialized `ptsTo` (`0-sorry`). -/
theorem coins_fill_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64)
    (oldDst tape : List (BitVec 8)) (hpl : CoinsPlacement pl) (hctx : ctx ⊢ CoinsCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr coinsFillSym) ctx
      (coinsFillSpec pl dqTape dstPtr nextPtr oldDst tape) :=
  hpl.sym_coins_fill ▸ coins_fill_atom_ok dqTape dstPtr nextPtr oldDst tape hpl hctx

/-- `AbiSpec` for `<Coins as RngCore>::fill_bytes(&mut self, dst: &mut [u8])`. -/
@[expose] def ratchetCoinsFillBytesUninitSpec (pl : LinkPlacement) (dqTape : Dfrac)
    (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8)) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜rb.x1 = dstPtr ∧ rb.x2.toNat = len ∧ dstPtr.toNat + len ≤ 2 ^ 64⌝ ∗
    ptsToUninit dstPtr len ∗ CoinsState pl dqTape nextPtr tape
  post := fun _ _ =>
    let nowLen := min tape.length len
    ptsTo dstPtr .full (coinsDraw tape len).1 ∗ ptsTo nextPtr dqTape (tape.take nowLen) ∗
    CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen)

#derive_abi_frames ratchetCoinsFillBytesUninitSpec

/-- `<Coins as RngCore>::fill_bytes` (`ratchetFillBytesAtom`) satisfies
`ratchetCoinsFillBytesUninitSpec` (`0-sorry`, ProofLib V5). -/
theorem ratchet_coins_fill_bytes_uninit_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8))
    (hpl : CoinsPlacement pl) (hctx : ctx ⊢ CoinsCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr ratchetFillBytesAtom.id) ctx
      (ratchetCoinsFillBytesUninitSpec pl dqTape dstPtr nextPtr len tape) := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5 in
  open GeneratedLean.VDec.CliV5CoinsFillBytesDecomp
    (cliCoinsFillBytes_ccTable cliCoinsFillBytes_hints cliCoinsFillBytes_l2
      cliCoinsFillBytes_lowerSoundWith) in
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr coinsFillSym
    | _ => pl.atomAddr ratchetFillBytesAtom.id
  let stackOf : SymId → Nat := fun _ => 80
  let ext0 := Arm64EnvCtx.empty symAddr cliCoinsFillBytes_ccTable
  let ext := ext0.withCall 0 1
    (Bridges.mkV4GprSpec 1 2 1 (coinsFillUninitPreFn pl dqTape dstPtr nextPtr len tape)
      (coinsFillPostFn pl dqTape dstPtr nextPtr len tape))
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_empty symAddr cliCoinsFillBytes_ccTable stackOf)
      (by rfl) (Nat.le_refl 80) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (coins_fill_uninit_sym_ok (onExit := onExit) dqTape dstPtr nextPtr len tape hpl hctx)
  let abP := FrameChunksAbLayout cliCoinsFillBytes_hints.frameSize cliCoinsFillBytes_hints.chunks
  let prog : MidProg :=
    MidProg.add MidProg.empty 1 { fn := cliCoinsFillBytes_l2, cc := 0, abPred := abP }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rfl) ?_
    intro envCtx hSym _ hCc hEnv
    refine cliCoinsFillBytes_lowerSoundWith onExit pl ctx envCtx 80 (fun _ => 80)
      (Entails.trans hctx (by unfold CoinsCodeCtx; sep_cancel))
      (ctx_entails_veneers fun r hr _ => by
        simp only [rNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore10fill_bytesAtom,
          List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr; simp [hpl.ven_ratchet_fill_tail])
      (fun _ _ => Nat.le_refl 80)
      (fun desc calleeCc sig spec hMem hLk hSig hCall => by
        simp only [cliCoinsFillBytes_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        subst hMem
        exact ⟨rfl, resolveTarget_sym_zero pl coinsFillSym ▸ hEnv 0 1 calleeCc sig spec hLk hSig hCall⟩)
  refine abiCallOk_of_wpProgCall_gpr (sym := 1) (ccId := 0) (nArgs := 3) (nRets := 1) (tp := 0#64)
    hLinked (by rfl) (Nat.le_refl 80)
    (preFn := fun xs => match xs with
      | [_, x1, x2] =>
        ⌜x1 = dstPtr ∧ x2.toNat = len ∧ dstPtr.toNat + len ≤ 2 ^ 64⌝ ∗
        ptsToUninit dstPtr len ∗ CoinsState pl dqTape nextPtr tape
      | _ => ⌜False⌝)
    (postFn := coinsFillPostFn pl dqTape dstPtr nextPtr len tape)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hLen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hLen
  dsimp only
  prog_inline; intro ab _
  wp_erased_enter_l2
  prog_steps_block
  prog_ext_call! => _r0
  dsimp only [Bridges.matchGprList, coinsFillPostFn]
  sep_cancel

/-- Symbol-addressed `<Coins as RngCore>::fill_bytes` contract (`0-sorry`). -/
theorem ratchet_coins_fill_bytes_uninit_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8))
    (hpl : CoinsPlacement pl) (hctx : ctx ⊢ CoinsCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr ratchetCoinsFillBytesSym) ctx
      (ratchetCoinsFillBytesUninitSpec pl dqTape dstPtr nextPtr len tape) :=
  hpl.sym_ratchet_fill_bytes ▸
    ratchet_coins_fill_bytes_uninit_atom_ok dqTape dstPtr nextPtr len tape hpl hctx

/-- `AbiSpec` for `<Coins as RngCore>::next_u32(&mut self) -> u32` (`stackNeed := 112`). -/
@[expose] def ratchetCoinsNextU32Spec (pl : LinkPlacement) (dqTape : Dfrac)
    (nextPtr : BitVec 64) (tape : List (BitVec 8)) : AbiSpec where
  stackNeed := 112
  pre := fun _ => CoinsState pl dqTape nextPtr tape
  post := fun _ rb' =>
    let nowLen := min tape.length 4
    ⌜rb'.x0 = (coinsDrawU32 tape).1.zeroExtend 64⌝ ∗ ptsTo nextPtr dqTape (tape.take nowLen) ∗
    CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen)

#derive_abi_frames ratchetCoinsNextU32Spec

private def coinsFill4ZeroSpec (pl : LinkPlacement) (dqTape : Dfrac)
    (nextPtr : BitVec 64) (tape : List (BitVec 8)) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜rb.x1.toNat = 4 ∧ rb.x0.toNat + 4 ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 .full (leBytes32 0#32) ∗ CoinsState pl dqTape nextPtr tape
  post := fun rb _ =>
    let nowLen := min tape.length 4
    ptsTo rb.x0 .full (coinsDraw tape 4).1 ∗ ptsTo nextPtr dqTape (tape.take nowLen) ∗
    CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen)

private def coinsFill4ZeroPreFn (pl : LinkPlacement) (dqTape : Dfrac)
    (nextPtr : BitVec 64) (tape : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [x0, x1] =>
    ⌜x1.toNat = 4 ∧ x0.toNat + 4 ≤ 2 ^ 64⌝ ∗
    ptsTo x0 .full (leBytes32 0#32) ∗ CoinsState pl dqTape nextPtr tape
  | _ => ⌜False⌝

private def coinsFill4ZeroPostFn (pl : LinkPlacement) (dqTape : Dfrac)
    (nextPtr : BitVec 64) (tape : List (BitVec 8)) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [x0, _], _ =>
    let nowLen := min tape.length 4
    ptsTo x0 .full (coinsDraw tape 4).1 ∗ ptsTo nextPtr dqTape (tape.take nowLen) ∗
    CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen)
  | _, _ => ⌜False⌝

/-- `<Coins as RngCore>::next_u32` (`ratchetNextU32Atom`) satisfies `ratchetCoinsNextU32Spec`
(`0-sorry`, ProofLib V5). -/
theorem ratchet_coins_next_u32_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dqTape : Dfrac) (nextPtr : BitVec 64)
    (tape : List (BitVec 8)) (hpl : CoinsPlacement pl) (hctx : ctx ⊢ CoinsCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr ratchetNextU32Atom.id) ctx
      (ratchetCoinsNextU32Spec pl dqTape nextPtr tape) := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5 in
  open GeneratedLean.VDec.CliV5CoinsNextU32Decomp
    (cliCoinsNextU32_ccTable cliCoinsNextU32_hints cliCoinsNextU32_l2
      cliCoinsNextU32_lowerSoundWith) in
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr coinsFillSym
    | _ => pl.atomAddr ratchetNextU32Atom.id
  let stackOf : SymId → Nat := fun s => if s = 1 then 112 else 80
  let ext0 := Arm64EnvCtx.empty symAddr cliCoinsNextU32_ccTable
  let ext := ext0.withCall 0 1
    (Bridges.mkV4GprSpec 1 2 1 (coinsFill4ZeroPreFn pl dqTape nextPtr tape)
      (coinsFill4ZeroPostFn pl dqTape nextPtr tape))
  have hFill4 : AbiCallOk onExit (pl.symAddr coinsFillSym) ctx
      (coinsFill4ZeroSpec pl dqTape nextPtr tape) := fun rb cap hsp hcap =>
    Reaches.mono_pre
      (by
        dsimp only [coinsFill4ZeroSpec, coinsFillSpec]
        refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
        exact AtomSep.pure_sepConj_elim_left fun ⟨hx1, hbnd⟩ =>
          AtomSep.pure_sepConj_intro_left ⟨rfl, hx1, hbnd⟩ Entails.rfl)
      (coins_fill_sym_ok (onExit := onExit) dqTape rb.x0 nextPtr (leBytes32 0#32) tape hpl hctx
        rb cap hsp hcap)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_empty symAddr cliCoinsNextU32_ccTable stackOf)
      (by rfl) (Nat.le_refl 80) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hFill4
  let abP := FrameChunksAbLayout cliCoinsNextU32_hints.frameSize cliCoinsNextU32_hints.chunks
  let prog : MidProg :=
    MidProg.add MidProg.empty 1 { fn := cliCoinsNextU32_l2, cc := 0, abPred := abP }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rfl) ?_
    intro envCtx hSym _ hCc hEnv
    refine cliCoinsNextU32_lowerSoundWith onExit pl ctx envCtx 80 (fun _ => 80)
      (Entails.trans hctx (by unfold CoinsCodeCtx; sep_cancel))
      (ctx_entails_veneers fun r hr _ => by
        simp only [rNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32Atom,
          List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr; simp [hpl.ven_ratchet_next_u32_call])
      (fun _ _ => Nat.le_refl 80)
      (fun desc calleeCc sig spec hMem hLk hSig hCall => by
        simp only [cliCoinsNextU32_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        subst hMem
        exact ⟨rfl, resolveTarget_sym_zero pl coinsFillSym ▸ hEnv 0 1 calleeCc sig spec hLk hSig hCall⟩)
  refine abiCallOk_of_wpProgCall_gpr (sym := 1) (ccId := 0) (nArgs := 0) (nRets := 1) (tp := 0#64)
    hLinked (by rfl) (Nat.le_refl 112)
    (preFn := fun _ => CoinsState pl dqTape nextPtr tape)
    (postFn := fun _ rs => match rs with
      | [r0] =>
        let nowLen := min tape.length 4
        ⌜r0 = (coinsDrawU32 tape).1.zeroExtend 64⌝ ∗ ptsTo nextPtr dqTape (tape.take nowLen) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen)
      | _ => ⌜False⌝)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hLen
  rcases xs with _ | _ <;> simp at hLen
  dsimp only
  prog_inline; intro ab _
  prog_alloca_split (ab 0) into [12, 4]
  wp_erased_enter_l2
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢
      ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗
        (ptsTo (ab 0 + 12#64) .full (leBytes32 0#32) ∗
          CoinsState pl dqTape nextPtr tape ∗ ptsToUninit (ab 0) 12 ∗ ctx)) ?_
  refine AtomSep.pure_sepConj_elim_left fun hab_bnd => ?_
  prog_ext_call! => _r0
  · refine ⟨rfl, ?_⟩
    exact ptr_add_rem_bound (ab 0) (k := 12) (n := 16) (by omega) hab_bnd
  · rw [← leBytes32_coinsDrawU32 tape,
      show ptsTo (ab 0 + 12#64) .full (leBytes32 (coinsDrawU32 tape).1) =
        ptsToU32 (ab 0 + 12#64) .full (coinsDrawU32 tape).1 from rfl]
    prog_steps_block
    prog_reclaim
    dsimp only [Bridges.matchGprList]
    exact AtomSep.pure_sepConj_intro_left rfl (by sep_cancel)

/-- Symbol-addressed `<Coins as RngCore>::next_u32` contract (`0-sorry`). -/
theorem ratchet_coins_next_u32_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dqTape : Dfrac) (nextPtr : BitVec 64)
    (tape : List (BitVec 8)) (hpl : CoinsPlacement pl) (hctx : ctx ⊢ CoinsCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr ratchetCoinsNextU32Sym) ctx
      (ratchetCoinsNextU32Spec pl dqTape nextPtr tape) :=
  hpl.sym_ratchet_next_u32 ▸ ratchet_coins_next_u32_atom_ok dqTape nextPtr tape hpl hctx

/-! ## 4. Shared Tape-Advance & Stride-4 Draw Helpers -/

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
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (List.drop_eq_nil_iff.mp hts)]
    | cons b rest =>
      have hmin : min (b :: rest).length 4 = min rest.length 3 + 1 := by simp; omega
      have hget : tape.getD off 0#8 = b := by
        have h1 : (tape.drop off).getD 0 0#8 = tape.getD off 0#8 := by simp [List.getD_eq_getElem?_getD]
        rw [← h1, hts]; rfl
      rw [hmin, hget]; rfl
  rw [hget0]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_append]; simp [hi]

theorem coinsDw_truncate8 (tape : List (BitVec 8)) (bOff j : Nat) :
    (coinsDw tape bOff j).truncate 8 = tape.getD (bOff + 4 * j) 0#8 :=
  drawWord_truncate8 tape (bOff + 4 * j)

theorem tape_take_min_append (tape : List (BitVec 8)) (m step : Nat) :
    tape.take (Nat.min m tape.length) ++
      (tape.drop m).take (Nat.min (tape.drop m).length step) =
      tape.take (Nat.min (m + step) tape.length) := by
  rw [show tape.take (Nat.min m tape.length) = tape.take m by rw [List.take_eq_take_iff]; simp,
    show (tape.drop m).take (Nat.min (tape.drop m).length step) = (tape.drop m).take step by
      rw [List.take_eq_take_iff]; simp [Nat.min_comm],
    show tape.take (Nat.min (m + step) tape.length) = tape.take (m + step) by
      rw [List.take_eq_take_iff]; simp]
  have h := List.take_append_drop m (tape.take (m + step))
  rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take,
    show m + step - m = step by omega] at h
  exact h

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
       (nextPtr + BitVec.ofNat 64 (Nat.min (m + step) tape.length)) (tape.drop (m + step))) := by
  have hlen1 : (tape.take (Nat.min m tape.length)).length = Nat.min m tape.length := by
    rw [List.length_take, Nat.min_eq_left (Nat.min_le_right _ _)]
  have hlen2 : ((tape.drop m).take (Nat.min (tape.drop m).length step)).length =
      Nat.min (tape.drop m).length step := by
    rw [List.length_take, Nat.min_eq_left (Nat.min_le_left _ _)]
  have hsum : Nat.min m tape.length + Nat.min (tape.drop m).length step =
      Nat.min (m + step) tape.length := by
    rw [List.length_drop]; simp only [Nat.min_def]; split <;> split <;> split <;> omega
  have hdrop : (tape.drop m).drop (Nat.min (tape.drop m).length step) = tape.drop (m + step) := by
    rw [List.drop_drop]; simp only [Nat.min_def]; split
    · rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by simp at *; omega)]
    · rfl
  have hpts := AtomSep.ptsTo_append (addr := nextPtr) (dq := dqTape)
    (bs1 := tape.take (Nat.min m tape.length))
    (bs2 := (tape.drop m).take (Nat.min (tape.drop m).length step))
    (by rw [hlen1, hlen2, hsum]; exact Nat.le_trans (Nat.min_le_left _ _) hstep)
  rw [hlen1, tape_take_min_append] at hpts
  rw [← AtomSep.sepConj_assoc, ← hpts, BitVec.add_assoc, ← BitVec.ofNat_add, hsum, hdrop]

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
       CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min m' tape.length))
         (tape.drop m') ∗ R) post) :
    Reaches onExit pc P post := by
  subst hm'; refine Reaches.mono_pre hperm ?_
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, coins_advance_merge pl nextPtr dqTape tape m step hstep,
    AtomSep.sepConj_assoc]
  exact hk

end LibsignalBinary.Proofs.Cli.Coins
