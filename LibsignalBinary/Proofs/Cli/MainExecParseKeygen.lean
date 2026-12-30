/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import ProofLib.Arm64.V5
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.SpecLemmas.SignalSession.RunProofDefs
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Defs
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecParse1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecMain1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecMain2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunKeygenBase
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
public import GeneratedLean.VDec.CliV5MainDecomp -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.IoBase
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.ParseConcat2
import LibsignalBinary.Proofs.Cli.MainExecParse2
import LibsignalBinary.Proofs.Cli.MainExecParse3
import LibsignalBinary.Proofs.Cli.MainExecParse4
import LibsignalBinary.Proofs.Cli.MainExecParse7
import LibsignalBinary.Proofs.Cli.MainExecMain2a
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `libsignal-cli` `Call::Keygen` V5 Parsing & Pre-`cli::run` Setup (`Cli.MainExecParseKeygen`)

Verifies the `keygen` command path of `cliMain_l2` (`GeneratedLean.VDec.CliV5MainDecomp`) in
ProofLib V5 (`0` legacy `sym_*` tactics), aligned to `v0.92.0` `FsTree`:
1. `pack_keygen_callOwn_at_78`: spatial packing of `CliCallOwn (.keygen meName meDev n)` at
   `spF + 0x78`.
2. `main_parse_keygen_ok`: `b0..b15 -> b39 -> b20..b25 -> u32::from_str (≤ 100) -> b78` on
   `argv = ["keygen", addrStr, countStr]`.
3. `main_postparse_keygen_ok`: `b78 -> b79 -> b80 -> b81 -> b83..b85 -> b96 -> b97` up to
   `call 28 6` (`cli::run`), freeing `strVec`, loading `"coins"`, installing `NEXT`/`LEFT`,
   and packing `CliCallOwn .keygen` + empty `StoresOwn`.
4. `main_keygen_to_run_ok`: end-to-end composition from `cliMain_l2` entry (`b0`) to `b97`'s
   `cli::run` call site.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecParseKeygen

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome bytesOfString)
open AtomSep (
  SepProp Dfrac Entails AbiSpec MachineRegs
  emp ptsTo ptsToU64 ptsToU32 ptsToUninit ptsTo_append
  fdCredit fdCredit_add fsTreeOwn
  pers_dup pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_right
  sepExists_elim sepExists_intro bupd_mono
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (Val AllocaId BlockId SymId wpBlockTerm wpOps wpTerm)
open ProofLib.Core.V5 (MidProg leBytes64_len)
open ProofLib.Arm64.V4 (Arm64EnvCtx arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5 (mkV4SretSpec)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (PrintableAsciiArg ArgvFitsInitialStack)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord)
open LibsignalBinary.Proofs.Runtime.Defs (
  openatCap cstrPaddedPtsTo utf8Validate FromUtf8ResultOwn
)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsGlobalsOwn CoinsState nextGlobalAtom leftGlobalAtom
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  parseCliAddress CliCallVal CliCallOwn CliAddressOwn CliOptAddressOwn StoresOwn
)
open LibsignalBinary.Proofs.Cli.IoDefs (
  FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS IO_CALL_PHYS IO_CALL_SLOTS
  RustVecU8Buf
  file_cap_le_max_malloc_req mallocPhysCost_le_io_step mallocSlotsCost_le_io_step
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  coinsPathBytes cliAddressAllocLen cliAddressSpec
)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (
  sliceDescsBytes sliceDescsBytes_length
  CliArgvCstrsOwn MainCstrBufOwn
  printableAsciiArg_bytesOfString argvFitsInitialStack_count_and_len
  cliArgvCstrsOwn_getElem cliArgvCstrsOwn_slice_ptsTo
)
open LibsignalBinary.Proofs.Cli.MainExecParse2 (sliceDescsBytes_take1)
open LibsignalBinary.Proofs.Cli.MainExecParse4 (split_frame_argv_collect)
open LibsignalBinary.Proofs.Cli.MainExecParse5 (
  VecHeapOwn cliAddressOwn_to_words cliAddressOwn_of_words
)
open LibsignalBinary.Proofs.Cli.MainExecParse7 (
  pairs_eq_of_len3 cliAddressAllocLen_le optAllocPhysCost_le_io_step optAllocSlotsCost_le_io_step
)
open LibsignalBinary.Proofs.Cli.MainExecMain1 (Cst16Ro pack_empty_stores_at_310)
open LibsignalBinary.Proofs.Cli.MainExecMain2 (CoinsTreeValid CoinsSretPost)
open LibsignalBinary.Proofs.Cli.MainExecMain2a (
  ofNat_add_one_ne_zero rustVecU8Buf_len_le_cap rustVecU8Buf_leak_persist
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenBase (parseDecimalU32Digits parseU32DecimalBytes)
open LibsignalBinary.Generated.Cli (
  cst8Atom
  cst16_off40Atom cst16_off50Atom cst16_off60Atom cst16_off70Atom cst16_off80Atom cst16_off90Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom lanon_003f00a79e91920624d59726495b7b90_53Atom
  lanon_003f00a79e91920624d59726495b7b90_97Atom
)
open GeneratedLean.VDec.CliV5MainDecomp (cliMain_l2)
open scoped LibsignalBinary.Proofs.Common.FastSep

/-! ## 1. Pure Decimal `u32` Parsing & `CliCallOwn .keygen` Packing -/

private theorem leBytes64_zext64_u32 (n : BitVec 32) :
    leBytes64 (n.zeroExtend 64) = leBytes32 n ++ [0#8, 0#8, 0#8, 0#8] := by
  have hze : (n.zeroExtend 64).toNat = n.toNat := by bv_omega
  unfold leBytes64 leBytes32 BitVec.extractLsb'; rw [hze]
  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le n.isLt (by decide))]

/-- Pure spatial packing lemma converting the concrete words stored at `spF + 0x78 .. +0xb0`
and `VecHeapOwn` into `CliCallOwn block (spF + 0x78#64) .full (.keygen meName meDev n)` (`C16`). -/
theorem pack_keygen_callOwn_at_78 (block : BitVec 64 → Nat → SepProp) (spF : BitVec 64)
    (h56 : (spF + 0x78#64).toNat + 56 ≤ 2 ^ 64)
    {nameCap : Nat} {namePtr devWord x21 x22 x25 x26 w40 w48 w58 : BitVec 64}
    {meName : List (BitVec 8)} {meDev : BitVec 8} {n : BitVec 32}
    (htr : devWord.truncate 8 = meDev)
    (hx21 : x21 = n.zeroExtend 64) (hx22 : x22 = namePtr) (hx25 : x25 = speTagBaseWord)
    (hw40 : w40 = BitVec.ofNat 64 meName.length) (hw48 : w48 = devWord)
    (hw58 : w58 = BitVec.ofNat 64 nameCap) :
    (VecHeapOwn block nameCap namePtr meName ∗
      ptsTo (spF + 0x78#64) .full (leBytes64 x25 ++ leBytes64 w58) ∗
      ptsTo (spF + 0x88#64) .full (leBytes64 x22 ++ leBytes64 w40) ∗
      ptsTo (spF + 0x98#64) .full (leBytes64 w48 ++ leBytes64 x21) ∗
      ptsTo (spF + 0xa8#64) .full (leBytes64 x26)) ⊢
    CliCallOwn block (spF + 0x78#64) .full (.keygen meName meDev n) := by
  rw [← ptsToU64_pair_eq (spF + 0x78#64), ← ptsToU64_pair_eq (spF + 0x88#64), ← ptsToU64_pair_eq (spF + 0x98#64)]
  change VecHeapOwn block nameCap namePtr meName ∗
    (ptsToU64 (spF + 0x78#64) .full x25 ∗ ptsToU64 ((spF + 0x78#64) + 8#64) .full w58) ∗
    (ptsToU64 (spF + 0x88#64) .full x22 ∗ ptsToU64 ((spF + 0x88#64) + 8#64) .full w40) ∗
    (ptsToU64 (spF + 0x98#64) .full w48 ∗ ptsToU64 ((spF + 0x98#64) + 8#64) .full x21) ∗
    ptsToU64 (spF + 0xa8#64) .full x26 ⊢ _
  rw [hx21, hx22, hx25, hw40, hw48, hw58]; unfold CliCallOwn
  refine Entails.trans ?_ (sepExists_intro _ ([0#8, 0#8, 0#8, 0#8] ++ leBytes64 x26))
  refine pure_sepConj_intro_left ⟨h56, rfl⟩ ?_
  have hn_split : (ptsToU64 ((spF + 0x98#64) + 8#64) .full (n.zeroExtend 64) ∗ ptsToU64 (spF + 0xa8#64) .full x26) =
      (ptsToU32 ((spF + 0x78#64) + 40#64) .full n ∗ ptsTo ((spF + 0x78#64) + 44#64) .full ([0#8, 0#8, 0#8, 0#8] ++ leBytes64 x26)) := by
    unfold ptsToU64 ptsToU32
    rw [show (spF + 0x98#64) + 8#64 = (spF + 0x78#64) + 40#64 by bv_omega, leBytes64_zext64_u32 n,
        ptsTo_append (by simp [leBytes32]), show (leBytes32 n).length = 4 from rfl,
        show ((spF + 0x78#64) + 40#64) + BitVec.ofNat 64 4 = (spF + 0x78#64) + 44#64 by bv_omega, AtomSep.sepConj_assoc]
    congr 1; rw [ptsTo_append (by simp [leBytes64]), show ([0#8, 0#8, 0#8, 0#8] : List (BitVec 8)).length = 4 from rfl,
        show ((spF + 0x78#64) + 44#64) + BitVec.ofNat 64 4 = spF + 0xa8#64 by bv_omega]
  rw [show (spF + 0x88#64) + 8#64 = ((spF + 0x78#64) + 8#64) + 16#64 by bv_omega,
      show spF + 0x88#64 = ((spF + 0x78#64) + 8#64) + 8#64 by bv_omega,
      show spF + 0x98#64 = ((spF + 0x78#64) + 8#64) + 24#64 by bv_omega]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 (spF + 0x78#64) .full speTagBaseWord ∗
    (ptsToU64 ((spF + 0x78#64) + 8#64) .full (BitVec.ofNat 64 nameCap) ∗
      ptsToU64 (((spF + 0x78#64) + 8#64) + 8#64) .full namePtr ∗
      ptsToU64 (((spF + 0x78#64) + 8#64) + 16#64) .full (BitVec.ofNat 64 meName.length) ∗
      ptsToU64 (((spF + 0x78#64) + 8#64) + 24#64) .full devWord ∗ VecHeapOwn block nameCap namePtr meName) ∗
    (ptsToU64 ((spF + 0x98#64) + 8#64) .full (n.zeroExtend 64) ∗ ptsToU64 (spF + 0xa8#64) .full x26)) ?_
  rw [hn_split]
  exact sepConj_mono Entails.rfl (sepConj_mono (cliAddressOwn_of_words block (by bv_omega) htr) Entails.rfl)

private theorem pack_keygen_callOwn_at_78_u64 (block : BitVec 64 → Nat → SepProp) (spF : BitVec 64)
    (h56 : (spF + 120#64).toNat + 56 ≤ 2 ^ 64)
    {nameCap : Nat} {namePtr devWord x26 : BitVec 64}
    {meName : List (BitVec 8)} {meDev : BitVec 8} {n : BitVec 32}
    (htr : devWord.truncate 8 = meDev) :
    (VecHeapOwn block nameCap namePtr meName ∗
      ptsToU64 (spF + 120#64) .full speTagBaseWord ∗
      ptsToU64 (spF + 128#64) .full (BitVec.ofNat 64 nameCap) ∗
      ptsToU64 (spF + 136#64) .full namePtr ∗
      ptsToU64 (spF + 144#64) .full (BitVec.ofNat 64 meName.length) ∗
      ptsToU64 (spF + 152#64) .full devWord ∗
      ptsToU64 (spF + 160#64) .full (n.zeroExtend 64) ∗
      ptsToU64 (spF + 168#64) .full x26) ⊢
    CliCallOwn block (spF + 120#64) .full (.keygen meName meDev n) := by
  have h := pack_keygen_callOwn_at_78 block spF h56 (nameCap := nameCap) (namePtr := namePtr)
    (devWord := devWord) (x21 := n.zeroExtend 64) (x22 := namePtr) (x25 := speTagBaseWord)
    (x26 := x26) (w40 := BitVec.ofNat 64 meName.length) (w48 := devWord) (w58 := BitVec.ofNat 64 nameCap)
    htr rfl rfl rfl rfl rfl rfl
  rw [← ptsToU64_pair_eq (spF + 0x78#64), ← ptsToU64_pair_eq (spF + 0x88#64), ← ptsToU64_pair_eq (spF + 0x98#64)] at h
  change _ ⊢ _ at h
  simpa only [show (spF + 0x78#64) = spF + 120#64 from rfl,
              show (spF + 120#64) + 8#64 = spF + 128#64 by bv_omega,
              show (spF + 0x88#64) = spF + 136#64 from rfl,
              show (spF + 136#64) + 8#64 = spF + 144#64 by bv_omega,
              show (spF + 0x98#64) = spF + 152#64 from rfl,
              show (spF + 152#64) + 8#64 = spF + 160#64 by bv_omega,
              show (spF + 0xa8#64) = spF + 168#64 from rfl] using
    Entails.trans (by sep_perm) h

private theorem parseU32DecimalBytes_some {bs : List (BitVec 8)} {n : BitVec 32}
    (h : parseU32DecimalBytes bs = some n) :
    ∃ (b0 : BitVec 8) (rest : List (BitVec 8)) (v : Nat),
      bs = b0 :: rest ∧ (if b0 = 0x2b#8 then rest else b0 :: rest) ≠ [] ∧
      parseDecimalU32Digits 0 (if b0 = 0x2b#8 then rest else b0 :: rest) = some v ∧ v ≤ 100 ∧ n = BitVec.ofNat 32 v := by
  unfold parseU32DecimalBytes at h; split at h
  · cases h
  · cases h
  · rename_i b0 rest _; dsimp only at h
    cases hd_eq : (if b0 = 0x2b#8 then rest else b0 :: rest) with
    | nil => rw [hd_eq] at h; cases h
    | cons d0 ds =>
      rw [hd_eq] at h
      cases hparse : parseDecimalU32Digits 0 (d0 :: ds) with
      | none => rw [hparse] at h; cases h
      | some v =>
        rw [hparse] at h; by_cases hle : v ≤ 100
        · simp only [hle, ↓reduceIte] at h; injection h with hn
          exact ⟨b0, rest, v, rfl, by rw [hd_eq]; simp, by rw [hd_eq]; exact hparse, hle, hn.symm⟩
        · simp only [hle, ↓reduceIte] at h; cases h

private theorem parseDecimalU32Digits_cons {acc : Nat} {b : BitVec 8} {rest : List (BitVec 8)} {v : Nat}
    (h : parseDecimalU32Digits acc (b :: rest) = some v) :
    (b - 0x30#8).toNat ≤ 9 ∧ acc * 10 + (b - 0x30#8).toNat < 2 ^ 32 ∧
    parseDecimalU32Digits (acc * 10 + (b - 0x30#8).toNat) rest = some v := by
  unfold parseDecimalU32Digits at h; dsimp only at h
  by_cases h1 : 9 < (b - 0x30#8).toNat
  · simp only [h1, ↓reduceIte] at h; cases h
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : 2 ^ 32 ≤ acc * 10 + (b - 0x30#8).toNat
    · simp only [h2, ↓reduceIte] at h; cases h
    · simp only [h2, ↓reduceIte] at h; exact ⟨by omega, by omega, h⟩

private theorem parseDecimalU32Digits_nil {acc v : Nat} (h : parseDecimalU32Digits acc [] = some v) : acc = v := by
  unfold parseDecimalU32Digits at h; injection h

private theorem zext32_sub48_eq {b : BitVec 8} (hle : (b - 0x30#8).toNat ≤ 9) :
    BitVec.zeroExtend 32 b - 0x30#32 = BitVec.ofNat 32 (b - 0x30#8).toNat := by bv_omega

private theorem zext64_sub48_eq {b : BitVec 8} (hle : (b - 0x30#8).toNat ≤ 9) :
    BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b - 0x30#32) = BitVec.ofNat 64 (b - 0x30#8).toNat := by bv_omega

private theorem sub48_ugt9_false {b : BitVec 8} (hle : (b - 0x30#8).toNat ≤ 9) :
    BitVec.ult 9#32 (BitVec.zeroExtend 32 b - 0x30#32) = false := by
  rw [zext32_sub48_eq hle, BitVec.ult]; exact decide_eq_false (by bv_omega)

private theorem madd10_u32_eq {acc d : Nat} (hacc : acc < 2 ^ 32) (hd : d ≤ 9) (hlt : acc * 10 + d < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d) + BitVec.truncate 32 (BitVec.ofNat 64 acc) * 0xa#32) =
      BitVec.ofNat 64 (acc * 10 + d) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  have : (2 ^ 32 : Nat) < 2 ^ 64 := by decide
  rw [Nat.mod_eq_of_lt (by omega : d < 2 ^ 64), Nat.mod_eq_of_lt (by omega : d < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : acc < 2 ^ 64), Nat.mod_eq_of_lt hacc,
      Nat.mod_eq_of_lt (by omega : acc * 10 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : d + acc * 10 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : d + acc * 10 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : acc * 10 + d < 2 ^ 64)]; omega

private theorem umull10_eq {acc : Nat} (hacc : acc < 2 ^ 32) (_h10 : acc * 10 < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 acc)) * 10#64 =
      BitVec.ofNat 64 (acc * 10) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have : (2 ^ 32 : Nat) < 2 ^ 64 := by decide
  rw [Nat.mod_eq_of_lt (by omega : acc < 2 ^ 64), Nat.mod_eq_of_lt hacc, Nat.mod_eq_of_lt (by omega : acc < 2 ^ 64)]

private theorem umull10_hi32_zero {acc : Nat} (h10 : acc * 10 < 2 ^ 32) :
    (BitVec.ofNat 64 (acc * 10) &&& 0xffffffff00000000#64) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases h32 : i < 32
  · have hm : ∀ j : Fin 32, (0xffffffff00000000#64).getLsbD j.val = false := by decide
    rw [hm ⟨i, h32⟩, Bool.and_false]
  · rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h10 (Nat.pow_le_pow_right (by decide) (by omega))), Bool.and_false, Bool.false_and]

private theorem adds_u32_eq {acc d : Nat} (hd : d ≤ 9) (h10 : acc * 10 < 2 ^ 32) (hlt : acc * 10 + d < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 d + BitVec.truncate 32 (BitVec.ofNat 64 (acc * 10))) =
      BitVec.ofNat 64 (acc * 10 + d) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  have : (2 ^ 32 : Nat) < 2 ^ 64 := by decide
  rw [Nat.mod_eq_of_lt (by omega : d < 2 ^ 32), Nat.mod_eq_of_lt (by omega : acc * 10 < 2 ^ 64), Nat.mod_eq_of_lt h10,
      Nat.mod_eq_of_lt (by omega : d + acc * 10 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : d + acc * 10 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : acc * 10 + d < 2 ^ 64)]; omega

private theorem ovf_addU_u32_false {acc d : Nat} (hd : d ≤ 9) (h10 : acc * 10 < 2 ^ 32) (hlt : acc * 10 + d < 2 ^ 32) :
    ProofLib.V4.evalOvfPred .addU .w32 (BitVec.ofNat 32 d) (BitVec.truncate 32 (BitVec.ofNat 64 (acc * 10))) = false := by
  dsimp only [ProofLib.V4.evalOvfPred]
  have h1 : (BitVec.ofNat 32 d).toNat = d := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h2 : (BitVec.truncate 32 (BitVec.ofNat 64 (acc * 10))).toNat = acc * 10 := by
    have : (2 ^ 32 : Nat) < 2 ^ 64 := by decide
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : acc * 10 < 2 ^ 64), Nat.mod_eq_of_lt h10]
  rw [h1, h2]
  exact decide_eq_false (by change ¬ 2 ^ 32 ≤ d + acc * 10; omega)

private theorem shl32_and1_zero (x : BitVec 64) : ((x <<< 32) &&& 1#64) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases h0 : i = 0
  · subst h0; simp
  · have h1 : (1#64 : BitVec 64).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h1, Bool.and_false]

private theorem shl32_lshr32_ofNat {v : Nat} (hv : v < 2 ^ 32) :
    ((BitVec.ofNat 64 v <<< 32) >>> 32) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have h64 : v < 2 ^ 64 := Nat.lt_trans hv (by decide)
  have hmul : v * 2 ^ 32 < 2 ^ 64 := by
    calc v * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hv (by decide)
    _ = 2 ^ 64 := by decide
  rw [Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt hmul, Nat.mul_div_cancel _ (by decide)]

private theorem adrp_add_eq (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0x0000000000000fff#64) = a := by
  have hhi : a &&& 0xfffffffffffff000#64 = (a >>> 12) <<< 12 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h : i < 12
    · have hm : ∀ j : Fin 12, (0xfffffffffffff000#64 : BitVec 64).getLsbD j.val = false := by decide
      rw [hm ⟨i, h⟩]; simp [h]
    · have hm : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = true := by revert i hi h; decide
      have hsub : 12 + (i - 12) = i := by omega
      simp [h, hm, hi, hsub]
  have hlo : a &&& 0x0000000000000fff#64 = BitVec.ofNat 64 (a.toNat % 4096) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0x0000000000000fff#64 : BitVec 64).toNat = 2 ^ 12 - 1 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.toNat % 4096 < 2 ^ 64)]
    exact Nat.and_two_pow_sub_one_eq_mod a.toNat 12
  rw [hhi, hlo]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  have ha := a.isLt
  have h1 : a.toNat >>> 12 = a.toNat / 4096 := Nat.shiftRight_eq_div_pow _ 12
  have h2 : (a.toNat / 4096) <<< 12 = (a.toNat / 4096) * 4096 := Nat.shiftLeft_eq _ 12
  rw [h1, h2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-! ## 2. Abstract Call Bundle & Opaque V5 Block/Entry Wrappers for `cliMain_l2` -/

@[expose] def kgRegsOfGpr : List (BitVec 64) → MachineRegs
  | [] => default
  | [x0] => { (default : MachineRegs) with x0 := x0 }
  | [x0, x1] => { (default : MachineRegs) with x0 := x0, x1 := x1 }
  | [x0, x1, x2] => { (default : MachineRegs) with x0 := x0, x1 := x1, x2 := x2 }
  | [x0, x1, x2, x3] => { (default : MachineRegs) with x0 := x0, x1 := x1, x2 := x2, x3 := x3 }
  | x0 :: x1 :: x2 :: x3 :: x4 :: _ =>
    { (default : MachineRegs) with x0 := x0, x1 := x1, x2 := x2, x3 := x3, x4 := x4 }

@[expose] def kgGprPre (abi : AbiSpec) (xs : List (BitVec 64)) : SepProp :=
  abi.pre (kgRegsOfGpr xs)

@[expose] def kgGprPost0 (abi : AbiSpec) (xs _rs : List (BitVec 64)) : SepProp :=
  abi.post (kgRegsOfGpr xs) default

/-- Callee contracts and symbol-address bindings on `(P, ext)` required by `cliMain_l2`'s
`keygen` parsing (`b0..b77`) and pre-`cli::run` setup (`b78..b97`). Parameterized over arbitrary
`(P, ext)` so `MainExecKeygenTop` can supply its own `DeserHeap0` / `KeygenPoolContracts` specs
for `sym 28` (`cli::run`) and `Stores::commit` (`b98..b171`). -/
structure KeygenMainCalls {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (P : MidProg) (ext : Arm64EnvCtx) : Prop where
  fns_none :
    P.fns 1 = none ∧ P.fns 2 = none ∧ P.fns 3 = none ∧ P.fns 4 = none ∧
    P.fns 6 = none ∧ P.fns 9 = none ∧ P.fns 12 = none
  sym_11 : ext.symAddr 11 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id
  sym_13 : ext.symAddr 13 = pl.atomAddr nextGlobalAtom.id
  sym_14 : ext.symAddr 14 = pl.atomAddr leftGlobalAtom.id
  sym_15 : ext.symAddr 15 = pl.atomAddr cst16_off50Atom.id
  sym_16 : ext.symAddr 16 = pl.atomAddr cst16_off40Atom.id
  sym_17 : ext.symAddr 17 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id
  sym_18 : ext.symAddr 18 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id
  sym_19 : ext.symAddr 19 = pl.atomAddr cst16_off70Atom.id
  sym_20 : ext.symAddr 20 = pl.atomAddr cst16_off60Atom.id
  sym_21 : ext.symAddr 21 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id
  sym_22 : ext.symAddr 22 = pl.atomAddr cst16_off90Atom.id
  sym_23 : ext.symAddr 23 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id
  sym_24 : ext.symAddr 24 = pl.atomAddr cst16_off80Atom.id
  sym_25 : ext.symAddr 25 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id
  sym_26 : ext.symAddr 26 = pl.atomAddr cst8Atom.id
  sym_27 : ext.symAddr 27 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id
  call_noAllocShim :
    ext.calls 1 2 (mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp))
  call_alloc : ∀ pa sa : Nat,
    ext.calls 2 3
      (mkV4GprSpec 3 2 1
        (fun xs => match xs with
          | [sizeW, alignW] =>
            ⌜1 ≤ sizeW.toNat ∧ sizeW.toNat ≤ MAX_MALLOC_REQ ∧
              (alignW = 1#64 ∨ alignW = 2#64 ∨ alignW = 4#64 ∨ alignW = 8#64 ∨ alignW = 16#64) ∧
              alignW.toNat ≤ sizeW.toNat ∧
              mallocPhysCost sizeW.toNat ≤ pa ∧ mallocSlotsCost sizeW.toNat ≤ sa⌝ ∗
            m.Heap pa sa
          | _ => ⌜False⌝)
        (fun xs rs => match xs, rs with
          | [sizeW, _], [ptr] =>
            ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + sizeW.toNat ≤ 2 ^ 64⌝ ∗
            ptsToUninit ptr sizeW.toNat ∗ m.Block ptr sizeW.toNat ∗
            m.Heap (pa - mallocPhysCost sizeW.toNat) (sa - mallocSlotsCost sizeW.toNat)
          | _, _ => ⌜False⌝))
  call_strlen : ∀ (sPtr : BitVec 64) (bs pad : List (BitVec 8)),
    ext.calls 3 4
      (mkV4GprSpec 4 1 1
        (fun xs => match xs with
          | [x0] => ⌜x0 = sPtr⌝ ∗ cstrPaddedPtsTo sPtr .discarded bs pad
          | _ => ⌜False⌝)
        (fun _ rs => match rs with
          | [lenW] => ⌜lenW = BitVec.ofNat 64 bs.length⌝ ∗ cstrPaddedPtsTo sPtr .discarded bs pad
          | _ => ⌜False⌝))
  call_fromUtf8 : ∀ (slicePtr sretPtr : BitVec 64) (bs : List (BitVec 8)),
    ext.calls 4 5
      (mkV4SretSpec 5 2
        (fun sret xs => match xs with
          | [p0, lenW] =>
            ⌜p0 = slicePtr ∧ lenW = BitVec.ofNat 64 bs.length ∧ sret = sretPtr ∧
              slicePtr ≠ 0#64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
              sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
              bs.length < 2 ^ 63⌝ ∗
            ptsTo slicePtr .discarded bs ∗ ptsToUninit sretPtr 24
          | _ => ⌜False⌝)
        (fun _ _ => ptsTo slicePtr .discarded bs ∗ FromUtf8ResultOwn sretPtr slicePtr bs.length (utf8Validate bs)))
  call_address : ∀ (sretPtr strPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat),
    ext.calls 6 7
      (mkV4GprSpec 7 3 0
        (kgGprPre (cliAddressSpec m sretPtr strPtr dq bs pa sa))
        (kgGprPost0 (cliAddressSpec m sretPtr strPtr dq bs pa sa)))
  call_dealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
    ext.calls 9 7
      (mkV4GprSpec 7 3 0
        (fun xs => match xs with
          | [pW, _, _] => ⌜pW = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa
          | _ => ⌜False⌝)
        (fun _ _ => m.Heap pa sa))
  call_readFileCoins : ∀ (sretPtr pathPtr : BitVec 64) (dqFs : Dfrac)
      (tree : FsTree) (rawCoins? : Option (List (BitVec 8))) (pa sa : Nat),
    ext.calls 12 5
      (mkV4SretSpec 5 2
        (fun sret xs => match xs with
          | [pW, lenW] =>
            ⌜sret = sretPtr ∧ pW = pathPtr ∧ lenW = 5#64 ∧
              sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
              pathPtr.toNat + 5 ≤ 2 ^ 64 ∧ CoinsTreeValid tree rawCoins? ∧
              IO_CALL_PHYS ≤ pa ∧ IO_CALL_SLOTS ≤ sa⌝ ∗
            ptsToUninit sretPtr 24 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
            ptsTo pathPtr .discarded coinsPathBytes ∗ m.Heap pa sa
          | _ => ⌜False⌝)
        (fun _ _ =>
          openatCap ∗ fsTreeOwn dqFs tree ∗ ptsTo pathPtr .discarded coinsPathBytes ∗
          CoinsSretPost m sretPtr rawCoins? pa sa))

/-- Exposed block-WP wrapper on `cliMain_l2`. -/
@[expose] def kgBlk (onExit : ProcessOutcome → Prop) (P : MidProg) (ext : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (tp : BitVec 64) (Q : List Val → SepProp)
    (b : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm
    (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o))
    .erased ext { tlsBase := tp } cliMain_l2 ab
    (fun rs => |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic cliMain_l2.allocas ab ∗ Q rs))
    (fun rs => |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic cliMain_l2.allocas ab ∗ Q rs))
    (fun o _ => onExit o) b args

/-- Exposed continuation WP at `b97` immediately before `.call 28 6 [36, 35, 26, 25, 24]` (`cli::run`). -/
@[expose] def kgAtCliRun (onExit : ProcessOutcome → Prop) (P : MidProg) (ext : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (tp : BitVec 64) (Q : List Val → SepProp)
    (cstrPtr : BitVec 64) (v27 : BitVec 64) : SepProp :=
  wpOps
    (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o))
    .erased ext { tlsBase := tp } ab (fun o _ => onExit o)
    [.call 28 6 [36, 35, 26, 25, 24],
     .pure (.allocaAddr 0 440) [],
     .load .w64 0,
     .pure (.const .w64 1#64) [],
     .pure (.bin .add .w64) [1, 0],
     .pure (.const .w64 0#64) [],
     .pure (.cmp .eq .w64) [1, 0]]
    ([Val.int .w64 (ab 0 + 1096#64), Val.int .w64 (ab 0 + 1088#64),
      Val.int .w64 0#64, Val.int .w64 (ab 0 + 1080#64),
      Val.int .w64 (ab 0 + 1056#64), Val.int .w64 0#64, Val.int .w64 (ab 0 + 1040#64),
      Val.int .w64 0#64, Val.int .w64 (ab 0 + 1000#64),
      Val.int .w64 0#64, Val.int .w64 (ab 0 + 960#64),
      Val.int .w64 0#64, Val.int .w64 (ab 0 + 920#64),
      Val.int .w64 0#64, Val.int .w64 (ab 0 + 880#64),
      Val.int .w64 0#64, Val.int .w64 (ab 0 + 840#64),
      Val.int .w64 0#64, Val.int .w64 (ab 0 + 816#64),
      Val.int .w64 0#64, Val.int .w64 (ab 0 + 824#64),
      Val.int .w64 0#64, Val.int .w64 (ab 0 + 800#64),
      Val.v128 (word128OfBytesLE cst16_off90Atom.bytes 0),
      Val.int .w64 0#64, Val.int .w64 1#64,
      Val.int .w64 (ab 0 + 784#64), Val.int .w64 6#64,
      Val.int .w64 v27,
      Val.int .w64 (ab 0 + 120#64), Val.int .w64 cstrPtr,
      Val.int .w64 (ab 0 + 1152#64), Val.int .w64 3#64,
      Val.int .w64 (ab 0 + 784#64), Val.int .w64 (ab 0 + 784#64),
      Val.int .w64 (ab 0 + 120#64), Val.int .w64 (ab 0 + 440#64)])
    (fun env' =>
      wpTerm
        (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o))
        .erased ext 97
        (kgBlk onExit P ext ab tp Q)
        (fun rs => |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic cliMain_l2.allocas ab ∗ Q rs))
        (fun rs => |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic cliMain_l2.allocas ab ∗ Q rs))
        (.condBr 0 140 [38, 36] 98 [40, 39, 38, 37, 36, 35]) env')

private theorem kgBlk_bupd_elim {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {tp : BitVec 64} {Q : List Val → SepProp}
    {blkId : BlockId} {args : List Val} {R : SepProp}
    (hAbs : ProofLib.Core.V5.blockAbsorbsBupd cliMain_l2 10 blkId true = true := by decide)
    (h : R ⊢ kgBlk onExit P ext ab tp Q blkId args) :
    (|==> R) ⊢ kgBlk onExit P ext ab tp Q blkId args := by
  dsimp only [kgBlk] at h ⊢
  exact Entails.trans (bupd_mono h)
    (ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs (A := arm64V4Arch) (fuel := 10) (postBupd := true)
      (fun _ _ => Entails.of_eq (AtomSep.bupd_trans _)) hAbs)

/-! ## 3. Inlined `u32::from_str` (`≤ 100`) on `cliMain_l2` (`b25..b77 -> b78`) -/

/-- `b250 -> b76 -> b77 -> b78` when `v ≤ 100`. -/
private theorem kg_u32_b250_to_b78 {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {tp : BitVec 64} {Q : List Val → SepProp}
    (nameCapW strPtr namePtr cstrPtr x26 nameLenW : BitVec 64)
    (v : Nat) (remP : SepProp) (hv : v ≤ 100)
    (hCont :
      ptsToU64 (ab 0 + 64#64) .full nameLenW ∗
      ptsToU64 (ab 0 + 88#64) .full nameCapW ∗
      remP ⊢
      kgBlk onExit P ext ab tp Q 78
        [.int .w64 strPtr, .int .w64 namePtr, .int .w64 3#64, .int .w64 (ab 0 + 1152#64),
         .int .w64 (BitVec.ofNat 64 v), .int .w64 cstrPtr, .int .w64 x26, .int .w64 4#64,
         .int .w64 speTagBaseWord, .int .w64 0#64]) :
    ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 8 ∗ remP ⊢
    kgBlk onExit P ext ab tp Q 250
      [.int .w64 nameCapW, .int .w64 strPtr, .int .w64 namePtr, .int .w64 3#64,
       .int .w64 (ab 0 + 1152#64), .int .w64 cstrPtr, .int .w64 x26, .int .w64 4#64,
       .int .w64 (BitVec.ofNat 64 v <<< 32), .int .w64 nameLenW] := by
  have hv32 : v < 2 ^ 32 := by omega
  have hUge : BitVec.ule 0x65#64 (BitVec.ofNat 64 v) = false := by
    rw [BitVec.ule]; exact decide_eq_false (by bv_omega)
  dsimp only [kgBlk]
  prog_enter; prog_steps_block
  rw [shl32_lshr32_ofNat hv32, hUge]
  simp only [Bool.false_eq_true, ↓reduceIte]
  prog_enter; prog_steps_block
  prog_enter; prog_steps_block
  exact Entails.trans (by sep_perm) hCont

/-- `b74 -> b250 -> b76 -> b77 -> b78` when `v ≤ 100`. -/
private theorem kg_u32_b74_to_b78 {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {tp : BitVec 64} {Q : List Val → SepProp}
    (nameCapW strPtr namePtr cstrPtr x26 nameLenW : BitVec 64)
    (v : Nat) (remP : SepProp) (hv : v ≤ 100)
    (hCont :
      ptsToU64 (ab 0 + 64#64) .full nameLenW ∗
      ptsToU64 (ab 0 + 88#64) .full nameCapW ∗
      remP ⊢
      kgBlk onExit P ext ab tp Q 78
        [.int .w64 strPtr, .int .w64 namePtr, .int .w64 3#64, .int .w64 (ab 0 + 1152#64),
         .int .w64 (BitVec.ofNat 64 v), .int .w64 cstrPtr, .int .w64 x26, .int .w64 4#64,
         .int .w64 speTagBaseWord, .int .w64 0#64]) :
    ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 8 ∗ remP ⊢
    kgBlk onExit P ext ab tp Q 74
      [.int .w64 nameCapW, .int .w64 strPtr, .int .w64 namePtr, .int .w64 3#64,
       .int .w64 (ab 0 + 1152#64), .int .w64 3#64, .int .w64 cstrPtr, .int .w64 x26, .int .w64 4#64,
       .int .w64 nameLenW, .int .w64 (BitVec.ofNat 64 v)] := by
  dsimp only [kgBlk]
  prog_enter; prog_steps_block
  rw [shl32_and1_zero]
  simp only [beq_self_eq_true, ↓reduceIte]
  exact kg_u32_b250_to_b78 nameCapW strPtr namePtr cstrPtr x26 nameLenW v remP hv hCont

/-- `b68 -> b69 -> b70 -> b71 -> b68` decimal digit loop for `digits.length ≥ 9`, exiting to `b74`. -/
private theorem kg_u32_loop_b68 {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {tp : BitVec 64} {Q : List Val → SepProp}
    (nameCapW strPtr namePtr cstrPtr x26 nameLenW : BitVec 64)
    (v : Nat) (remP : SepProp)
    (rem : List (BitVec 8)) :
    ∀ (curPtr : BitVec 64) (acc : Nat),
      acc < 2 ^ 32 →
      curPtr.toNat + rem.length < 2 ^ 64 →
      parseDecimalU32Digits acc rem = some v →
      (ptsTo curPtr .discarded rem ∗ remP ⊢
        kgBlk onExit P ext ab tp Q 74
          [.int .w64 nameCapW, .int .w64 strPtr, .int .w64 namePtr, .int .w64 3#64,
           .int .w64 (ab 0 + 1152#64), .int .w64 3#64, .int .w64 cstrPtr, .int .w64 x26, .int .w64 4#64,
           .int .w64 nameLenW, .int .w64 (BitVec.ofNat 64 v)]) →
      ptsTo curPtr .discarded rem ∗ remP ⊢
      kgBlk onExit P ext ab tp Q 68
        [.int .w64 nameCapW, .int .w64 strPtr, .int .w64 namePtr, .int .w64 3#64,
         .int .w64 (ab 0 + 1152#64), .int .w64 3#64, .int .w64 cstrPtr, .int .w64 x26, .int .w64 4#64,
         .int .w64 curPtr, .int .w64 nameLenW, .int .w64 (BitVec.ofNat 64 rem.length),
         .int .w64 (BitVec.ofNat 64 acc), .int .w64 0xa#64] := by
  induction rem generalizing remP with
  | nil =>
    intro curPtr acc _ _ hparse hCont
    have hacc_v := parseDecimalU32Digits_nil hparse
    subst hacc_v
    dsimp only [kgBlk]
    prog_enter; prog_steps_block
    exact hCont
  | cons b rest ih =>
    intro curPtr acc hacc hbnd hparse hCont
    simp only [List.length_cons] at hbnd
    obtain ⟨hd, hlt, hparse'⟩ := parseDecimalU32Digits_cons hparse
    have h10 : acc * 10 < 2 ^ 32 := by omega
    have hlen_ne0 : (BitVec.ofNat 64 (rest.length + 1) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have htn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at htn
      rw [Nat.mod_eq_of_lt (by omega : rest.length + 1 < 2 ^ 64)] at htn; omega
    have hsub1 : BitVec.ofNat 64 (rest.length + 1) - 1#64 = BitVec.ofNat 64 rest.length := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : rest.length + 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : rest.length < 2 ^ 64)]
      omega
    have hsplit : ptsTo curPtr .discarded (b :: rest) =
        (ptsTo curPtr .discarded [b] ∗ ptsTo (curPtr + 1#64) .discarded rest) := by
      rw [show (b :: rest) = [b] ++ rest from rfl,
          ptsTo_append (by simp; omega)]
      rfl
    rw [hsplit]
    dsimp only [kgBlk]
    -- b68 (`rem != 0`) -> b69 (`umull10 hi32 == 0`) -> b70 (`digit ≤ 9`, `add carry == 0`) -> b71 -> b68
    prog_enter; prog_steps_block
    simp only [List.length_cons]
    rw [hlen_ne0, ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
    prog_enter; prog_steps_block
    rw [umull10_eq hacc h10, umull10_hi32_zero h10]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    rw [sub48_ugt9_false hd, zext32_sub48_eq hd, ovf_addU_u32_false hd h10 hlt,
        adds_u32_eq hd h10 hlt]
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    rw [hsub1]
    have hNext := ih (ptsTo curPtr .discarded [b] ∗ remP) (curPtr + 1#64) (acc * 10 + (b - 0x30#8).toNat) hlt
      (by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega : curPtr.toNat + 1 < 2 ^ 64)]
        omega)
      hparse'
      (by
        refine Entails.trans (by sep_perm : _ ⊢ (ptsTo curPtr .discarded [b] ∗ ptsTo (curPtr + 1#64) .discarded rest) ∗ remP) ?_
        rw [← hsplit]; exact hCont)
    exact Entails.trans (by sep_perm) hNext

/-- `b49..b66 -> b74 | b250 -> b78`: unrolled 1..8 digit fast path for `u32::from_str` (`v ≤ 100`). -/
private theorem kg_u32_fast_b49 {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {tp : BitVec 64} {Q : List Val → SepProp}
    (nameCapW strPtr namePtr cstrPtr x26 nameLenW dPtr : BitVec 64)
    (digits : List (BitVec 8)) (v : Nat) (remP : SepProp)
    (hne : digits ≠ []) (hlen_lt9 : digits.length < 9)
    (hd_bnd : dPtr.toNat + digits.length < 2 ^ 64)
    (hparse : parseDecimalU32Digits 0 digits = some v) (hv : v ≤ 100)
    (hCont :
      ptsTo dPtr .discarded digits ∗
      ptsToU64 (ab 0 + 64#64) .full nameLenW ∗
      ptsToU64 (ab 0 + 88#64) .full nameCapW ∗
      remP ⊢
      kgBlk onExit P ext ab tp Q 78
        [.int .w64 strPtr, .int .w64 namePtr, .int .w64 3#64, .int .w64 (ab 0 + 1152#64),
         .int .w64 (BitVec.ofNat 64 v), .int .w64 cstrPtr, .int .w64 x26, .int .w64 4#64,
         .int .w64 speTagBaseWord, .int .w64 0#64]) :
    ptsTo dPtr .discarded digits ∗
    ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 8 ∗ remP ⊢
    kgBlk onExit P ext ab tp Q 49
      [.int .w64 nameCapW, .int .w64 strPtr, .int .w64 namePtr, .int .w64 3#64,
       .int .w64 (ab 0 + 1152#64), .int .w64 3#64, .int .w64 cstrPtr, .int .w64 x26, .int .w64 4#64,
       .int .w64 dPtr, .int .w64 nameLenW, .int .w64 (BitVec.ofNat 64 digits.length)] := by
  have hFin74 : ∀ (R : SepProp),
      (R ⊢ ptsTo dPtr .discarded digits) →
      R ∗ ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 8 ∗ remP ⊢
      kgBlk onExit P ext ab tp Q 74
        [.int .w64 nameCapW, .int .w64 strPtr, .int .w64 namePtr, .int .w64 3#64,
         .int .w64 (ab 0 + 1152#64), .int .w64 3#64, .int .w64 cstrPtr, .int .w64 x26, .int .w64 4#64,
         .int .w64 nameLenW, .int .w64 (BitVec.ofNat 64 v)] := fun R hR =>
    Entails.trans (by sep_perm)
      (kg_u32_b74_to_b78 nameCapW strPtr namePtr cstrPtr x26 nameLenW v (R ∗ remP) hv
        (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono hR Entails.rfl)))
          (Entails.trans (by sep_perm) hCont)))
  have hFin250 : ∀ (R : SepProp),
      (R ⊢ ptsTo dPtr .discarded digits) →
      R ∗ ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 8 ∗ remP ⊢
      kgBlk onExit P ext ab tp Q 250
        [.int .w64 nameCapW, .int .w64 strPtr, .int .w64 namePtr, .int .w64 3#64,
         .int .w64 (ab 0 + 1152#64), .int .w64 cstrPtr, .int .w64 x26, .int .w64 4#64,
         .int .w64 (BitVec.ofNat 64 v <<< 32), .int .w64 nameLenW] := fun R hR =>
    Entails.trans (by sep_perm)
      (kg_u32_b250_to_b78 nameCapW strPtr namePtr cstrPtr x26 nameLenW v (R ∗ remP) hv
        (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono hR Entails.rfl)))
          (Entails.trans (by sep_perm) hCont)))
  -- Unfold `digits` byte-by-byte (1..8 bytes)
  rcases digits with _ | ⟨d0, r1⟩
  · exact False.elim (hne rfl)
  simp only [List.length_cons] at hlen_lt9 hd_bnd
  obtain ⟨hd0, hlt0, hp1⟩ := parseDecimalU32Digits_cons hparse
  simp only [Nat.zero_mul, Nat.zero_add] at hlt0 hp1
  have hlen_ne0 : (BitVec.ofNat 64 (r1.length + 1) == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have htn := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at htn
    rw [Nat.mod_eq_of_lt (by omega : r1.length + 1 < 2 ^ 64)] at htn; omega
  have hsp0 : ptsTo dPtr .discarded (d0 :: r1) =
      (ptsTo dPtr .discarded [d0] ∗ ptsTo (dPtr + 1#64) .discarded r1) := by
    rw [show (d0 :: r1) = [d0] ++ r1 from rfl, ptsTo_append (by simp at hd_bnd ⊢; omega)]; rfl
  rw [hsp0]
  dsimp only [kgBlk]
  prog_enter; prog_steps_block
  simp only [List.length_cons]
  rw [hlen_ne0, ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
  prog_enter; prog_steps_block
  rw [sub48_ugt9_false hd0, zext64_sub48_eq hd0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  prog_enter; prog_steps_block
  rcases r1 with _ | ⟨d1, r2⟩
  · -- len = 1
    have hv0 := parseDecimalU32Digits_nil hp1; subst hv0
    simp only [List.length_nil, Nat.zero_add]
    rw [show (BitVec.ofNat 64 1 == 1#64) = true by decide, ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]
    exact hFin74 _ (by rw [hsp0]; sep_perm)
  simp only [List.length_cons] at hd_bnd
  obtain ⟨hd1, hlt1, hp2⟩ := parseDecimalU32Digits_cons hp1
  have hlen_ne1 : (BitVec.ofNat 64 (r2.length + 2) == 1#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have htn := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at htn
    rw [Nat.mod_eq_of_lt (by omega : r2.length + 2 < 2 ^ 64)] at htn; omega
  simp only [List.length_cons, Nat.add_assoc, Nat.reduceAdd]
  rw [hlen_ne1, ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
  have hsp1 : ptsTo (dPtr + 1#64) .discarded (d1 :: r2) =
      (ptsTo (dPtr + 1#64) .discarded [d1] ∗ ptsTo (dPtr + 2#64) .discarded r2) := by
    rw [show (d1 :: r2) = [d1] ++ r2 from rfl,
        ptsTo_append (by simp only [List.length_singleton]; omega),
        show (dPtr + 1#64) + BitVec.ofNat 64 [d1].length = dPtr + 2#64 by simp only [List.length_singleton]; bv_omega]
  rw [hsp1]
  prog_enter; prog_steps_block
  rw [sub48_ugt9_false hd1, zext64_sub48_eq hd1]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_enter; prog_steps_block
  rw [madd10_u32_eq hlt0 hd1 hlt1]
  rcases r2 with _ | ⟨d2, r3⟩
  · -- len = 2
    have hv1 := parseDecimalU32Digits_nil hp2; subst hv1
    simp only [List.length_nil, Nat.zero_add]
    rw [show (BitVec.ofNat 64 2 == 2#64) = true by decide, ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]
    exact hFin74 _ (by rw [hsp0, hsp1]; sep_perm)
  simp only [List.length_cons] at hd_bnd
  obtain ⟨hd2, hlt2, hp3⟩ := parseDecimalU32Digits_cons hp2
  have hlen_ne2 : (BitVec.ofNat 64 (r3.length + 3) == 2#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have htn := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at htn
    rw [Nat.mod_eq_of_lt (by omega : r3.length + 3 < 2 ^ 64)] at htn; omega
  simp only [List.length_cons, Nat.add_assoc, Nat.reduceAdd]
  rw [hlen_ne2, ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
  have hsp2 : ptsTo (dPtr + 2#64) .discarded (d2 :: r3) =
      (ptsTo (dPtr + 2#64) .discarded [d2] ∗ ptsTo (dPtr + 3#64) .discarded r3) := by
    rw [show (d2 :: r3) = [d2] ++ r3 from rfl,
        ptsTo_append (by simp only [List.length_singleton]; omega),
        show (dPtr + 2#64) + BitVec.ofNat 64 [d2].length = dPtr + 3#64 by simp only [List.length_singleton]; bv_omega]
  rw [hsp2]
  prog_enter; prog_steps_block
  rw [sub48_ugt9_false hd2, zext64_sub48_eq hd2]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_enter; prog_steps_block
  rw [madd10_u32_eq hlt1 hd2 hlt2]
  rcases r3 with _ | ⟨d3, r4⟩
  · -- len = 3
    have hv2 := parseDecimalU32Digits_nil hp3; subst hv2
    simp only [List.length_nil, Nat.zero_add]
    rw [show (BitVec.ofNat 64 3 == 3#64) = true by decide, ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]
    exact hFin74 _ (by rw [hsp0, hsp1, hsp2]; sep_perm)
  simp only [List.length_cons] at hd_bnd
  obtain ⟨hd3, hlt3, hp4⟩ := parseDecimalU32Digits_cons hp3
  have hlen_ne3 : (BitVec.ofNat 64 (r4.length + 4) == 3#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have htn := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at htn
    rw [Nat.mod_eq_of_lt (by omega : r4.length + 4 < 2 ^ 64)] at htn; omega
  simp only [List.length_cons, Nat.add_assoc, Nat.reduceAdd]
  rw [hlen_ne3, ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
  have hsp3 : ptsTo (dPtr + 3#64) .discarded (d3 :: r4) =
      (ptsTo (dPtr + 3#64) .discarded [d3] ∗ ptsTo (dPtr + 4#64) .discarded r4) := by
    rw [show (d3 :: r4) = [d3] ++ r4 from rfl,
        ptsTo_append (by simp only [List.length_singleton]; omega),
        show (dPtr + 3#64) + BitVec.ofNat 64 [d3].length = dPtr + 4#64 by simp only [List.length_singleton]; bv_omega]
  rw [hsp3]
  prog_enter; prog_steps_block
  rw [sub48_ugt9_false hd3, zext64_sub48_eq hd3]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_enter; prog_steps_block
  rw [madd10_u32_eq hlt2 hd3 hlt3]
  rcases r4 with _ | ⟨d4, r5⟩
  · -- len = 4
    have hv3 := parseDecimalU32Digits_nil hp4; subst hv3
    simp only [List.length_nil, Nat.zero_add]
    rw [show (BitVec.ofNat 64 4 == 4#64) = true by decide, ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]
    exact hFin74 _ (by rw [hsp0, hsp1, hsp2, hsp3]; sep_perm)
  simp only [List.length_cons] at hd_bnd
  obtain ⟨hd4, hlt4, hp5⟩ := parseDecimalU32Digits_cons hp4
  have hlen_ne4 : (BitVec.ofNat 64 (r5.length + 5) == 4#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have htn := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at htn
    rw [Nat.mod_eq_of_lt (by omega : r5.length + 5 < 2 ^ 64)] at htn; omega
  simp only [List.length_cons, Nat.add_assoc, Nat.reduceAdd]
  rw [hlen_ne4, ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
  have hsp4 : ptsTo (dPtr + 4#64) .discarded (d4 :: r5) =
      (ptsTo (dPtr + 4#64) .discarded [d4] ∗ ptsTo (dPtr + 5#64) .discarded r5) := by
    rw [show (d4 :: r5) = [d4] ++ r5 from rfl,
        ptsTo_append (by simp only [List.length_singleton]; omega),
        show (dPtr + 4#64) + BitVec.ofNat 64 [d4].length = dPtr + 5#64 by simp only [List.length_singleton]; bv_omega]
  rw [hsp4]
  prog_enter; prog_steps_block
  rw [sub48_ugt9_false hd4, zext64_sub48_eq hd4]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_enter; prog_steps_block
  rw [madd10_u32_eq hlt3 hd4 hlt4]
  rcases r5 with _ | ⟨d5, r6⟩
  · -- len = 5
    have hv4 := parseDecimalU32Digits_nil hp5; subst hv4
    simp only [List.length_nil, Nat.zero_add]
    rw [show (BitVec.ofNat 64 5 == 5#64) = true by decide, ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]
    exact hFin74 _ (by rw [hsp0, hsp1, hsp2, hsp3, hsp4]; sep_perm)
  simp only [List.length_cons] at hd_bnd
  obtain ⟨hd5, hlt5, hp6⟩ := parseDecimalU32Digits_cons hp5
  have hlen_ne5 : (BitVec.ofNat 64 (r6.length + 6) == 5#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have htn := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at htn
    rw [Nat.mod_eq_of_lt (by omega : r6.length + 6 < 2 ^ 64)] at htn; omega
  simp only [List.length_cons, Nat.add_assoc, Nat.reduceAdd]
  rw [hlen_ne5, ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
  have hsp5 : ptsTo (dPtr + 5#64) .discarded (d5 :: r6) =
      (ptsTo (dPtr + 5#64) .discarded [d5] ∗ ptsTo (dPtr + 6#64) .discarded r6) := by
    rw [show (d5 :: r6) = [d5] ++ r6 from rfl,
        ptsTo_append (by simp only [List.length_singleton]; omega),
        show (dPtr + 5#64) + BitVec.ofNat 64 [d5].length = dPtr + 6#64 by simp only [List.length_singleton]; bv_omega]
  rw [hsp5]
  prog_enter; prog_steps_block
  rw [sub48_ugt9_false hd5, zext64_sub48_eq hd5]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_enter; prog_steps_block
  rw [madd10_u32_eq hlt4 hd5 hlt5]
  rcases r6 with _ | ⟨d6, r7⟩
  · -- len = 6
    have hv5 := parseDecimalU32Digits_nil hp6; subst hv5
    simp only [List.length_nil, Nat.zero_add]
    rw [show (BitVec.ofNat 64 6 == 6#64) = true by decide, ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]
    exact hFin74 _ (by rw [hsp0, hsp1, hsp2, hsp3, hsp4, hsp5]; sep_perm)
  simp only [List.length_cons] at hd_bnd
  obtain ⟨hd6, hlt6, hp7⟩ := parseDecimalU32Digits_cons hp6
  have hlen_ne6 : (BitVec.ofNat 64 (r7.length + 7) == 6#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have htn := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at htn
    rw [Nat.mod_eq_of_lt (by omega : r7.length + 7 < 2 ^ 64)] at htn; omega
  simp only [List.length_cons, Nat.add_assoc, Nat.reduceAdd]
  rw [hlen_ne6, ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
  have hsp6 : ptsTo (dPtr + 6#64) .discarded (d6 :: r7) =
      (ptsTo (dPtr + 6#64) .discarded [d6] ∗ ptsTo (dPtr + 7#64) .discarded r7) := by
    rw [show (d6 :: r7) = [d6] ++ r7 from rfl,
        ptsTo_append (by simp only [List.length_singleton]; omega),
        show (dPtr + 6#64) + BitVec.ofNat 64 [d6].length = dPtr + 7#64 by simp only [List.length_singleton]; bv_omega]
  rw [hsp6]
  prog_enter; prog_steps_block
  rw [sub48_ugt9_false hd6, zext64_sub48_eq hd6]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_enter; prog_steps_block
  rw [madd10_u32_eq hlt5 hd6 hlt6]
  rcases r7 with _ | ⟨d7, r8⟩
  · -- len = 7
    have hv6 := parseDecimalU32Digits_nil hp7; subst hv6
    simp only [List.length_nil, Nat.zero_add]
    rw [show (BitVec.ofNat 64 7 == 7#64) = true by decide, ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]
    exact hFin74 _ (by rw [hsp0, hsp1, hsp2, hsp3, hsp4, hsp5, hsp6]; sep_perm)
  rcases r8 with _ | ⟨d8, r9⟩
  · -- len = 8
    obtain ⟨hd7, hlt7, hp8⟩ := parseDecimalU32Digits_cons hp7
    have hv7 := parseDecimalU32Digits_nil hp8; subst hv7
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]
    rw [show (BitVec.ofNat 64 8 == 7#64) = false by decide,
        ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
    prog_enter; prog_steps_block
    rw [sub48_ugt9_false hd7, zext64_sub48_eq hd7]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    rw [madd10_u32_eq hlt6 hd7 hlt7, shl32_and1_zero]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    prog_enter
    exact hFin250 _ (by rw [hsp0, hsp1, hsp2, hsp3, hsp4, hsp5, hsp6]; sep_perm)
  · simp only [List.length_cons] at hlen_lt9; omega

/-- `b25 -> b26 -> (b47 | b27 -> b28 -> b29) -> b48 -> (b67..b74 | b49..b66) -> b78`:
full inlined `u32::from_str().ok().filter(|n| *n <= 100)` proof on `cliMain_l2`. -/
private theorem kg_u32_b25_to_b78 {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {tp : BitVec 64} {Q : List Val → SepProp}
    (nameCapW strPtr namePtr nameLenW devWord cstrPtr p2Ptr : BitVec 64)
    (p2Bs : List (BitVec 8)) (n : BitVec 32) (remP : SepProp)
    (hp2_bnd : p2Ptr.toNat + p2Bs.length < 2 ^ 64)
    (hParse : parseU32DecimalBytes p2Bs = some n)
    (hCont :
      ptsTo p2Ptr .discarded p2Bs ∗
      ptsToU64 (ab 0 + 64#64) .full nameLenW ∗
      ptsToU64 (ab 0 + 72#64) .full devWord ∗
      ptsToU64 (ab 0 + 88#64) .full nameCapW ∗
      ptsToU64 (ab 0 + 448#64) .full namePtr ∗
      ptsToU64 (ab 0 + 456#64) .full nameLenW ∗
      ptsToU64 (ab 0 + 464#64) .full devWord ∗
      remP ⊢
      kgBlk onExit P ext ab tp Q 78
        [.int .w64 strPtr, .int .w64 namePtr, .int .w64 3#64, .int .w64 (ab 0 + 1152#64),
         .int .w64 (n.zeroExtend 64), .int .w64 cstrPtr, .int .w64 (BitVec.ofNat 64 p2Bs.length), .int .w64 4#64,
         .int .w64 speTagBaseWord, .int .w64 0#64]) :
    ptsTo p2Ptr .discarded p2Bs ∗
    ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 8 ∗
    ptsToU64 (ab 0 + 448#64) .full namePtr ∗
    ptsToU64 (ab 0 + 456#64) .full nameLenW ∗
    ptsToU64 (ab 0 + 464#64) .full devWord ∗
    remP ⊢
    kgBlk onExit P ext ab tp Q 25
      [.int .w64 nameCapW, .int .w64 strPtr, .int .w64 3#64, .int .w64 (ab 0 + 1152#64),
       .int .w64 3#64, .int .w64 cstrPtr, .int .w64 (BitVec.ofNat 64 p2Bs.length), .int .w64 4#64,
       .int .w64 p2Ptr] := by
  obtain ⟨b0, rest, v, hbs_eq, hd_ne, hd_parse, hv_le, hn_eq⟩ := parseU32DecimalBytes_some hParse
  subst hbs_eq; subst hn_eq
  simp only [List.length_cons] at hp2_bnd
  have hn_ze : (BitVec.ofNat 32 v).zeroExtend 64 = BitVec.ofNat 64 v := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : v < 2 ^ 32), Nat.mod_eq_of_lt (by omega : v < 2 ^ 64)]
  rw [hn_ze] at hCont
  have hlen_ne0 : (BitVec.ofNat 64 (rest.length + 1) == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have htn := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at htn
    rw [Nat.mod_eq_of_lt (by omega : rest.length + 1 < 2 ^ 64)] at htn; omega
  have hsp0 : ptsTo p2Ptr .discarded (b0 :: rest) =
      (ptsTo p2Ptr .discarded [b0] ∗ ptsTo (p2Ptr + 1#64) .discarded rest) := by
    rw [show (b0 :: rest) = [b0] ++ rest from rfl, ptsTo_append (by simp; omega)]; rfl
  -- Helper from `b48` once `b0` has been loaded
  have hAt48 :
      ptsTo p2Ptr .discarded [b0] ∗ ptsTo (p2Ptr + 1#64) .discarded rest ∗
      ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToU64 (ab 0 + 72#64) .full devWord ∗
      ptsToUninit (ab 0 + 88#64) 8 ∗
      ptsToU64 (ab 0 + 448#64) .full namePtr ∗
      ptsToU64 (ab 0 + 456#64) .full nameLenW ∗
      ptsToU64 (ab 0 + 464#64) .full devWord ∗
      remP ⊢
      kgBlk onExit P ext ab tp Q 48
        [.int .w64 nameCapW, .int .w64 strPtr, .int .w64 namePtr, .int .w64 3#64,
         .int .w64 (ab 0 + 1152#64), .int .w64 3#64, .int .w64 cstrPtr,
         .int .w64 (BitVec.ofNat 64 (rest.length + 1)), .int .w64 4#64,
         .int .w64 p2Ptr, .int .w64 (b0.zeroExtend 64), .int .w64 nameLenW] := by
    have htr32 : BitVec.truncate 32 (b0.zeroExtend 64) = b0.zeroExtend 32 := by bv_omega
    set digits := if b0 = 0x2b#8 then rest else b0 :: rest
    set dPtr := if b0 = 0x2b#8 then p2Ptr + 1#64 else p2Ptr
    have hd_len_eq : BitVec.ofNat 64 (rest.length + 1) -
        BitVec.zeroExtend 64 (if (b0.zeroExtend 32 != 0x2b#32) = true then 0#32 else 1#32) =
        BitVec.ofNat 64 digits.length := by
      by_cases hplus : b0 = 0x2b#8
      · subst hplus; simp only [digits, ↓reduceIte]
        have : (BitVec.zeroExtend 32 (0x2b#8 : BitVec 8) != 0x2b#32) = false := by decide
        rw [this]; simp only [Bool.false_eq_true, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
        rw [Nat.mod_eq_of_lt (by omega : rest.length + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : rest.length < 2 ^ 64)]
        omega
      · have hne32 : (b0.zeroExtend 32 != 0x2b#32) = true := by
          rw [bne_iff_ne]; intro heq; apply hplus; bv_omega
        simp only [digits, hplus, ↓reduceIte, hne32, List.length_cons]
        rw [show BitVec.zeroExtend 64 (0#32 : BitVec 32) = 0#64 from rfl, BitVec.sub_zero]
    have hd_ptr_eq : (if (b0.zeroExtend 32 != 0x2b#32) = true then p2Ptr else p2Ptr + 1#64) = dPtr := by
      by_cases hplus : b0 = 0x2b#8
      · subst hplus; simp only [dPtr, ↓reduceIte]
        have : (BitVec.zeroExtend 32 (0x2b#8 : BitVec 8) != 0x2b#32) = false := by decide
        rw [this]; rfl
      · have hne32 : (b0.zeroExtend 32 != 0x2b#32) = true := by
          rw [bne_iff_ne]; intro heq; apply hplus; bv_omega
        simp only [dPtr, hplus, ↓reduceIte, hne32]
    have hd_bnd : dPtr.toNat + digits.length < 2 ^ 64 := by
      by_cases hplus : b0 = 0x2b#8
      · simp only [dPtr, digits, hplus, ↓reduceIte]
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega : p2Ptr.toNat + 1 < 2 ^ 64)]; omega
      · simp only [dPtr, digits, hplus, ↓reduceIte, List.length_cons]; omega
    have hDigitsPts : ∀ (R : SepProp),
        (ptsTo dPtr .discarded digits ∗ (if b0 = 0x2b#8 then ptsTo p2Ptr .discarded [b0] else emp) ∗ R) =
        (ptsTo p2Ptr .discarded [b0] ∗ ptsTo (p2Ptr + 1#64) .discarded rest ∗ R) := fun R => by
      by_cases hplus : b0 = 0x2b#8
      · simp only [dPtr, digits, hplus, ↓reduceIte]
        rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm (ptsTo (p2Ptr + 1#64) .discarded rest), AtomSep.sepConj_assoc]
      · simp only [dPtr, digits, hplus, ↓reduceIte, AtomSep.emp_sepConj, hsp0, AtomSep.sepConj_assoc]
    dsimp only [kgBlk]
    prog_enter; prog_steps_block
    rw [htr32, hd_len_eq, hd_ptr_eq]
    by_cases hge9 : 9 ≤ digits.length
    · have hCond : BitVec.ule 9#64 (BitVec.ofNat 64 digits.length) = true := by
        rw [BitVec.ule]; exact decide_eq_true (by
          simp only [BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : digits.length < 2 ^ 64)]; omega)
      rw [hCond, ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]
      -- b67 -> b68 loop -> b74 -> b250 -> b78
      prog_enter; prog_steps_block
      set Rloop : SepProp :=
        (if b0 = 0x2b#8 then ptsTo p2Ptr .discarded [b0] else emp) ∗
        ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToU64 (ab 0 + 72#64) .full devWord ∗
        ptsToUninit (ab 0 + 88#64) 8 ∗
        ptsToU64 (ab 0 + 448#64) .full namePtr ∗
        ptsToU64 (ab 0 + 456#64) .full nameLenW ∗
        ptsToU64 (ab 0 + 464#64) .full devWord ∗ remP
      have hLoop := kg_u32_loop_b68 (onExit := onExit) (P := P) (ext := ext) (ab := ab) (tp := tp) (Q := Q)
        nameCapW strPtr namePtr cstrPtr (BitVec.ofNat 64 (rest.length + 1)) nameLenW v Rloop digits dPtr 0 (by decide) hd_bnd hd_parse
        (by
          refine Entails.trans (by dsimp only [Rloop]; sep_perm : _ ⊢
            ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 8 ∗
            (ptsTo dPtr .discarded digits ∗ (if b0 = 0x2b#8 then ptsTo p2Ptr .discarded [b0] else emp) ∗
             ptsToU64 (ab 0 + 72#64) .full devWord ∗
             ptsToU64 (ab 0 + 448#64) .full namePtr ∗
             ptsToU64 (ab 0 + 456#64) .full nameLenW ∗
             ptsToU64 (ab 0 + 464#64) .full devWord ∗ remP)) ?_
          exact kg_u32_b74_to_b78 nameCapW strPtr namePtr cstrPtr (BitVec.ofNat 64 (rest.length + 1)) nameLenW v _ hv_le
            (by
              refine Entails.trans (by sep_perm : _ ⊢
                (ptsTo dPtr .discarded digits ∗ (if b0 = 0x2b#8 then ptsTo p2Ptr .discarded [b0] else emp) ∗
                 ptsToU64 (ab 0 + 64#64) .full nameLenW ∗ ptsToU64 (ab 0 + 72#64) .full devWord ∗
                 ptsToU64 (ab 0 + 88#64) .full nameCapW ∗
                 ptsToU64 (ab 0 + 448#64) .full namePtr ∗ ptsToU64 (ab 0 + 456#64) .full nameLenW ∗
                 ptsToU64 (ab 0 + 464#64) .full devWord ∗ remP)) ?_
              rw [hDigitsPts, ← AtomSep.sepConj_assoc, ← hsp0]
              exact Entails.trans (by sep_perm) hCont))
      refine Entails.trans ?_ hLoop
      dsimp only [Rloop]
      rw [← hDigitsPts]
      sep_perm
    · have hCond : BitVec.ule 9#64 (BitVec.ofNat 64 digits.length) = false := by
        rw [BitVec.ule]; exact decide_eq_false (by
          simp only [BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : digits.length < 2 ^ 64)]; omega)
      rw [hCond, ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
      set Rfast : SepProp :=
        (if b0 = 0x2b#8 then ptsTo p2Ptr .discarded [b0] else emp) ∗
        ptsToU64 (ab 0 + 72#64) .full devWord ∗
        ptsToU64 (ab 0 + 448#64) .full namePtr ∗
        ptsToU64 (ab 0 + 456#64) .full nameLenW ∗
        ptsToU64 (ab 0 + 464#64) .full devWord ∗ remP
      have hFast := kg_u32_fast_b49 (onExit := onExit) (P := P) (ext := ext) (ab := ab) (tp := tp) (Q := Q)
        nameCapW strPtr namePtr cstrPtr (BitVec.ofNat 64 (rest.length + 1)) nameLenW dPtr digits v Rfast hd_ne (by omega) hd_bnd hd_parse hv_le
        (by
          refine Entails.trans (by dsimp only [Rfast]; sep_perm : _ ⊢
            (ptsTo dPtr .discarded digits ∗ (if b0 = 0x2b#8 then ptsTo p2Ptr .discarded [b0] else emp) ∗
             ptsToU64 (ab 0 + 64#64) .full nameLenW ∗ ptsToU64 (ab 0 + 72#64) .full devWord ∗
             ptsToU64 (ab 0 + 88#64) .full nameCapW ∗
             ptsToU64 (ab 0 + 448#64) .full namePtr ∗ ptsToU64 (ab 0 + 456#64) .full nameLenW ∗
             ptsToU64 (ab 0 + 464#64) .full devWord ∗ remP)) ?_
          rw [hDigitsPts, ← AtomSep.sepConj_assoc, ← hsp0]
          exact Entails.trans (by sep_perm) hCont)
      refine Entails.trans ?_ hFast
      dsimp only [Rfast]
      rw [← hDigitsPts]
      sep_perm
  -- Step `b25 -> b26 -> (b47 | b27 -> b28 -> b29) -> b48`
  rw [hsp0]
  dsimp only [kgBlk]
  prog_enter; prog_steps_block
  simp only [List.length_cons]
  rw [hlen_ne0, ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
  prog_enter; prog_steps_block
  by_cases h1 : rest.length = 0
  · -- len = 1: `b26 -> b27 -> b28 -> b29 -> b48`
    have hrest_nil : rest = [] := List.eq_nil_of_length_eq_zero h1
    subst hrest_nil
    have hb0_ne_plus : b0 ≠ 0x2b#8 := fun h => by simp [h] at hd_ne
    have hb0_digit : (b0 - 0x30#8).toNat ≤ 9 := by
      simp only [hb0_ne_plus, ↓reduceIte] at hd_parse
      exact (parseDecimalU32Digits_cons hd_parse).1
    have hplus32 : (b0.zeroExtend 32 == 0x2b#32) = false := by
      rw [beq_eq_false_iff_ne]; intro h; apply hb0_ne_plus; bv_omega
    have hminus32 : (BitVec.truncate 32 (b0.zeroExtend 64) == 0x2d#32) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have htn := congrArg BitVec.toNat h
      have hb0 := b0.isLt
      simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 32)] at htn
      have hsub := hb0_digit
      rw [BitVec.toNat_sub] at hsub
      change (256 - 48 + b0.toNat) % 256 ≤ 9 at hsub
      omega
    simp only [List.length_nil, Nat.zero_add]
    rw [show (BitVec.ofNat 64 1 != 1#64) = false by decide,
        ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
    prog_enter; prog_steps_block
    rw [hplus32, ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
    prog_enter; prog_steps_block
    rw [hminus32, ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
    prog_enter
    simp only [List.length_nil, Nat.zero_add] at hAt48
    exact Entails.trans (by sep_perm) hAt48
  · -- len ≠ 1: `b26 -> b47 -> b48`
    have hne1 : (BitVec.ofNat 64 (rest.length + 1) != 1#64) = true := by
      rw [bne_iff_ne]; intro h
      have htn := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at htn
      rw [Nat.mod_eq_of_lt (by omega : rest.length + 1 < 2 ^ 64)] at htn; omega
    rw [hne1, ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]
    prog_enter; prog_steps_block
    exact Entails.trans (by sep_perm) hAt48

/-! ## 4. Keygen Argument Collection & Parsing (`b0..b15 -> b39 -> b20..b77 -> b78`) -/

/-- `b7..b8`: single `strlen` step for `pairs` (`k < 3`). -/
private theorem kg_strlen_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {tp : BitVec 64} {Q : List Val → SepProp}
    (hCalls : KeygenMainCalls m P ext)
    (argvPlus8 cstrBufPtr : BitVec 64)
    (pairs : List (BitVec 64 × List (BitVec 8))) (k : Nat) (R : SepProp)
    (hk : k < 3) (hlen3 : pairs.length = 3)
    (hargv_bnd : argvPlus8.toNat + 24 ≤ 2 ^ 64)
    (_hcb_bnd : cstrBufPtr.toNat + 48 ≤ 2 ^ 64)
    (hCont :
      if hnext : k + 1 < 3 then
        (CliArgvCstrsOwn argvPlus8 pairs ∗
          ptsToU64 (cstrBufPtr + BitVec.ofNat 64 (16 * k)) .full (pairs[k]'(by omega)).1 ∗
          ptsToU64 (cstrBufPtr + BitVec.ofNat 64 (16 * k) + 8#64) .full (BitVec.ofNat 64 (pairs[k]'(by omega)).2.length) ∗
          ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * (k + 1))) (16 * (3 - (k + 1))) ∗ R) ⊢
        kgBlk onExit P ext ab tp Q 7
          [.int .w64 (cstrBufPtr + BitVec.ofNat 64 (16 * (k + 1))), .int .w64 3#64, .int .w64 (ab 0 + 1152#64),
           .int .w64 argvPlus8, .int .w64 cstrBufPtr, .int .w64 3#64, .int .w64 (BitVec.ofNat 64 (k + 1))]
      else
        (CliArgvCstrsOwn argvPlus8 pairs ∗
          ptsToU64 (cstrBufPtr + BitVec.ofNat 64 (16 * k)) .full (pairs[k]'(by omega)).1 ∗
          ptsToU64 (cstrBufPtr + BitVec.ofNat 64 (16 * k) + 8#64) .full (BitVec.ofNat 64 (pairs[k]'(by omega)).2.length) ∗ R) ⊢
        kgBlk onExit P ext ab tp Q 8
          [.int .w64 (cstrBufPtr + 48#64), .int .w64 3#64, .int .w64 (ab 0 + 1152#64),
           .int .w64 cstrBufPtr, .int .w64 3#64]) :
    (CliArgvCstrsOwn argvPlus8 pairs ∗
      ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * k)) (16 * (3 - k)) ∗ R) ⊢
    kgBlk onExit P ext ab tp Q 7
      [.int .w64 (cstrBufPtr + BitVec.ofNat 64 (16 * k)), .int .w64 3#64, .int .w64 (ab 0 + 1152#64),
       .int .w64 argvPlus8, .int .w64 cstrBufPtr, .int .w64 3#64, .int .w64 (BitVec.ofNat 64 k)] := by
  have hk_lt : k < pairs.length := by omega
  have hget := cliArgvCstrsOwn_getElem (argvPtr := argvPlus8) hk_lt (by omega)
  have hshl3 : (BitVec.ofNat 64 k) <<< 3 = BitVec.ofNat 64 (8 * k) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have hstep16 : (cstrBufPtr + BitVec.ofNat 64 (16 * k)) + 16#64 = cstrBufPtr + BitVec.ofNat 64 (16 * (k + 1)) := by
    rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]; congr 1
  have hk1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  have hsplit : ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * k)) (16 * (3 - k)) =
      (ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * k)) 8 ∗
        ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * k) + 8#64) 8 ∗
        ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * (k + 1))) (16 * (3 - (k + 1)))) := by
    rw [show 16 * (3 - k) = 16 + 16 * (3 - (k + 1)) by omega,
        AtomSep.ptsToUninit_add (addr := cstrBufPtr + BitVec.ofNat 64 (16 * k)) (m := 16) (n := 16 * (3 - (k + 1))) (by omega),
        show (cstrBufPtr + BitVec.ofNat 64 (16 * k)) + BitVec.ofNat 64 16 = cstrBufPtr + BitVec.ofNat 64 (16 * (k + 1)) from hstep16,
        AtomSep.ptsToUninit_add (addr := cstrBufPtr + BitVec.ofNat 64 (16 * k)) (m := 8) (n := 8) (by decide),
        AtomSep.sepConj_assoc]
  refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup _))) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ hget)) ?_
  rw [AtomSep.sepConj_assoc, AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  apply sepExists_elim; intro pad
  rw [hsplit]
  dsimp only [kgBlk]
  prog_enter; prog_steps_block
  rw [hshl3]
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 hCalls.fns_none.2.2.1
    (hCalls.call_strlen (pairs[k]'hk_lt).1 (pairs[k]'hk_lt).2 pad)
    (xs := [(pairs[k]'hk_lt).1])
    (F := CliArgvCstrsOwn argvPlus8 pairs ∗
      ptsToU64 (argvPlus8 + BitVec.ofNat 64 (8 * k)) .discarded (pairs[k]'hk_lt).1 ∗
      ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * k)) 8 ∗
      ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * k) + 8#64) 8 ∗
      ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * (k + 1))) (16 * (3 - (k + 1))) ∗ R)
    rfl rfl
    (Entails.trans (by sep_perm) (sepConj_mono (pure_sepConj_intro_left rfl Entails.rfl) Entails.rfl)) ?_
  intro lenW
  rw [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun hlenW => ?_
  subst hlenW
  prog_steps_block
  rw [hstep16, hk1]
  by_cases hnext : k + 1 < 3
  · have hNeT : (3#64 != BitVec.ofNat 64 (k + 1)) = true := by
      rw [bne_iff_ne]; intro h
      have htn := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at htn; omega
    rw [hNeT, ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]
    simp only [hnext, ↓reduceDIte] at hCont
    refine Entails.trans (by sep_perm : _ ⊢
      (cstrPaddedPtsTo (pairs[k]'hk_lt).1 .discarded (pairs[k]'hk_lt).2 pad ∗
        ptsToU64 (argvPlus8 + BitVec.ofNat 64 (8 * k)) .discarded (pairs[k]'hk_lt).1) ∗ _) ?_
    refine Entails.trans (sepConj_elim_right _ _) ?_
    exact Entails.trans (by sep_perm) hCont
  · have hk2 : k = 2 := by omega
    subst hk2
    simp only [Nat.reduceAdd, Nat.lt_irrefl, ↓reduceDIte] at hCont
    have h48 : cstrBufPtr + BitVec.ofNat 64 (16 * 3) = cstrBufPtr + 48#64 := rfl
    rw [h48]
    refine Entails.trans (by sep_perm : _ ⊢
      (cstrPaddedPtsTo (pairs[2]'hk_lt).1 .discarded (pairs[2]'hk_lt).2 pad ∗
        ptsToU64 (argvPlus8 + 16#64) .discarded (pairs[2]'hk_lt).1 ∗
        ptsToUninit (cstrBufPtr + 48#64) 0) ∗ _) ?_
    refine Entails.trans (sepConj_elim_right _ _) ?_
    exact Entails.trans (by sep_perm) hCont

/-- `b12 -> b13 -> b14`: single `from_utf8` + push step (`pushed ∈ {1, 2}`, `strCap = 4`). -/
private theorem kg_push_str_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {tp : BitVec 64} {Q : List Val → SepProp}
    (hCalls : KeygenMainCalls m P ext)
    (argvPlus8 cstrBufPtr strPtr : BitVec 64)
    (pairs : List (BitVec 64 × List (BitVec 8)))
    (pushed : Nat) (w0 w1 w2 : BitVec 64) (R : SepProp)
    (hp_ge : 1 ≤ pushed) (hp_lt : pushed < 3) (hlen3 : pairs.length = 3)
    (hlen63 : (pairs[pushed]'(by omega)).2.length < 2 ^ 63)
    (hutf8 : utf8Validate (pairs[pushed]'(by omega)).2 = none)
    (hargv_bnd : argvPlus8.toNat + 24 ≤ 2 ^ 64)
    (hcb_bnd : cstrBufPtr.toNat + 48 ≤ 2 ^ 64)
    (_hstr_bnd : strPtr.toNat + 64 ≤ 2 ^ 64)
    (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64) (hab8 : (ab 0).toNat % 8 = 0)
    (hcb_nz : cstrBufPtr ≠ 0#64) (hcb_al : cstrBufPtr.toNat % 16 = 0)
    (hCont :
      if hnext : pushed + 1 < 3 then
        (CliArgvCstrsOwn argvPlus8 pairs ∗
          ptsToU64 (ab 0 + 440#64) .full 0#64 ∗
          ptsToU64 (ab 0 + 448#64) .full (pairs[pushed]'(by omega)).1 ∗
          ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 (pairs[pushed]'(by omega)).2.length) ∗
          ptsToU64 (ab 0 + 784#64) .full 4#64 ∗
          ptsToU64 (ab 0 + 792#64) .full strPtr ∗
          ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 (pushed + 1)) ∗
          ptsTo strPtr .full (sliceDescsBytes (pairs.take (pushed + 1))) ∗
          ptsToUninit (strPtr + BitVec.ofNat 64 (16 * (pushed + 1))) (16 * (4 - (pushed + 1))) ∗
          MainCstrBufOwn m.Block cstrBufPtr pairs ∗ R) ⊢
        kgBlk onExit P ext ab tp Q 12
          [.int .w64 strPtr, .int .w64 (cstrBufPtr + 48#64), .int .w64 3#64, .int .w64 (ab 0 + 1152#64),
           .int .w64 (BitVec.ofNat 64 (pushed + 1)), .int .w64 cstrBufPtr,
           .int .w64 (BitVec.ofNat 64 (16 * pushed)), .int .w64 (cstrBufPtr + 16#64)]
      else
        (CliArgvCstrsOwn argvPlus8 pairs ∗
          ptsToU64 (ab 0 + 440#64) .full 0#64 ∗
          ptsToU64 (ab 0 + 448#64) .full (pairs[pushed]'(by omega)).1 ∗
          ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 (pairs[pushed]'(by omega)).2.length) ∗
          ptsToU64 (ab 0 + 784#64) .full 4#64 ∗
          ptsToU64 (ab 0 + 792#64) .full strPtr ∗
          ptsToU64 (ab 0 + 800#64) .full 3#64 ∗
          ptsTo strPtr .full (sliceDescsBytes pairs) ∗
          ptsToUninit (strPtr + 48#64) 16 ∗
          MainCstrBufOwn m.Block cstrBufPtr pairs ∗ R) ⊢
        kgBlk onExit P ext ab tp Q 39
          [.int .w64 3#64, .int .w64 (ab 0 + 1152#64), .int .w64 3#64,
           .int .w64 cstrBufPtr, .int .w64 (cstrBufPtr + 32#64), .int .w64 4#64]) :
    (CliArgvCstrsOwn argvPlus8 pairs ∗
      ptsToU64 (ab 0 + 440#64) .full w0 ∗
      ptsToU64 (ab 0 + 448#64) .full w1 ∗
      ptsToU64 (ab 0 + 456#64) .full w2 ∗
      ptsToU64 (ab 0 + 784#64) .full 4#64 ∗
      ptsToU64 (ab 0 + 792#64) .full strPtr ∗
      ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 pushed) ∗
      ptsTo strPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
      ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pushed)) (16 * (4 - pushed)) ∗
      MainCstrBufOwn m.Block cstrBufPtr pairs ∗ R) ⊢
    kgBlk onExit P ext ab tp Q 12
      [.int .w64 strPtr, .int .w64 (cstrBufPtr + 48#64), .int .w64 3#64, .int .w64 (ab 0 + 1152#64),
       .int .w64 (BitVec.ofNat 64 pushed), .int .w64 cstrBufPtr,
       .int .w64 (BitVec.ofNat 64 (16 * (pushed - 1))), .int .w64 (cstrBufPtr + 16#64)] := by
  have hp_lt' : pushed < pairs.length := by omega
  have hpe : pairs.isEmpty = false := by cases pairs with | nil => simp at hlen3 | cons _ _ => rfl
  have hcb_addr : (cstrBufPtr + 16#64) + BitVec.ofNat 64 (16 * (pushed - 1)) =
      cstrBufPtr + BitVec.ofNat 64 (16 * pushed) := by
    rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
    exact congrArg (cstrBufPtr + BitVec.ofNat 64 ·) (by omega)
  have hcb_split : ptsTo cstrBufPtr .full (sliceDescsBytes pairs) =
      (ptsTo cstrBufPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
       ptsToU64 (cstrBufPtr + BitVec.ofNat 64 (16 * pushed)) .full (pairs[pushed]'hp_lt').1 ∗
       ptsToU64 (cstrBufPtr + BitVec.ofNat 64 (16 * pushed) + 8#64) .full (BitVec.ofNat 64 (pairs[pushed]'hp_lt').2.length) ∗
       ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * (pushed + 1))) .full (sliceDescsBytes (pairs.drop (pushed + 1)))) := by
    have hsplit_list : pairs = pairs.take pushed ++ (pairs[pushed]'hp_lt') :: pairs.drop (pushed + 1) := by
      have h1 := (List.take_append_drop pushed pairs).symm
      rw [List.drop_eq_getElem_cons hp_lt'] at h1; exact h1
    have hsd : sliceDescsBytes pairs =
        sliceDescsBytes (pairs.take pushed) ++
          (leBytes64 (pairs[pushed]'hp_lt').1 ++ leBytes64 (BitVec.ofNat 64 (pairs[pushed]'hp_lt').2.length)) ++
          sliceDescsBytes (pairs.drop (pushed + 1)) := by
      conv_lhs => rw [hsplit_list]
      simp only [sliceDescsBytes, List.flatMap_append, List.flatMap_cons, List.append_assoc]
    have hlt1 : (sliceDescsBytes (pairs.take pushed)).length = 16 * pushed := by
      rw [sliceDescsBytes_length, List.length_take]; omega
    have hlt2 : (leBytes64 (pairs[pushed]'hp_lt').1 ++ leBytes64 (BitVec.ofNat 64 (pairs[pushed]'hp_lt').2.length)).length = 16 := by simp
    have hlt3 : (sliceDescsBytes (pairs.drop (pushed + 1))).length = 16 * (pairs.length - (pushed + 1)) := by
      rw [sliceDescsBytes_length, List.length_drop]
    rw [hsd, ptsTo_append (by simp only [List.length_append, hlt1, hlt2, hlt3]; omega),
        List.length_append, hlt1, hlt2, show 16 * pushed + 16 = 16 * (pushed + 1) by omega,
        ptsTo_append (by simp only [hlt1, hlt2]; omega), hlt1,
        ptsTo_append (by simp only [leBytes64_len]; omega), leBytes64_len,
        AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]; rfl
  have hab440_nz : ab 0 + 440#64 ≠ 0#64 := by
    intro h0; have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_add, show (440#64 : BitVec 64).toNat = 440 from rfl,
        Nat.mod_eq_of_lt (by omega : (ab 0).toNat + 440 < 2 ^ 64), BitVec.toNat_zero] at this; omega
  have hab440_al : (ab 0 + 440#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, show (440#64 : BitVec 64).toNat = 440 from rfl,
        Nat.mod_eq_of_lt (by omega : (ab 0).toNat + 440 < 2 ^ 64)]; omega
  have hab440_bnd : (ab 0 + 440#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (440#64 : BitVec 64).toNat = 440 from rfl,
        Nat.mod_eq_of_lt (by omega : (ab 0).toNat + 440 < 2 ^ 64)]; omega
  have h440_un : ptsToU64 (ab 0 + 440#64) .full w0 ∗ ptsToU64 (ab 0 + 448#64) .full w1 ∗
      ptsToU64 (ab 0 + 456#64) .full w2 ⊢ |==> ptsToUninit (ab 0 + 440#64) 24 := by
    rw [AtomSep.ptsToUninit_add (addr := ab 0 + 440#64) (m := 8) (n := 16) (by decide),
        show (ab 0 + 440#64) + 8#64 = ab 0 + 448#64 by bv_omega,
        AtomSep.ptsToUninit_add (addr := ab 0 + 448#64) (m := 8) (n := 8) (by decide),
        show (ab 0 + 448#64) + 8#64 = ab 0 + 456#64 by bv_omega]
    unfold ptsToU64
    change _ ⊢ |==> (ptsToUninit (ab 0 + 440#64) (leBytes64 w0).length ∗
      ptsToUninit (ab 0 + 448#64) (leBytes64 w1).length ∗
      ptsToUninit (ab 0 + 456#64) (leBytes64 w2).length)
    sep_frame
  have hSlice := cliArgvCstrsOwn_slice_ptsTo (argvPtr := argvPlus8) hp_lt' (by omega)
  refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup _))) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ hSlice)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜(pairs[pushed]'hp_lt').1 ≠ 0#64 ∧ 0#8 ∉ (pairs[pushed]'hp_lt').2 ∧
      (pairs[pushed]'hp_lt').1.toNat + (pairs[pushed]'hp_lt').2.length < 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun ⟨hp_nz, _, hp_bnd⟩ => ?_)
  unfold MainCstrBufOwn; simp only [hpe, Bool.false_eq_true, ↓reduceIte]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜cstrBufPtr ≠ 0#64 ∧ cstrBufPtr.toNat % 16 = 0 ∧ cstrBufPtr.toNat + 16 * pairs.length ≤ 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun _ => ?_)
  rw [hcb_split]
  dsimp only [kgBlk]
  prog_enter; prog_steps_block
  rw [hcb_addr]
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_sret_bupd hCalls.fns_none.2.2.2.1
    (hCalls.call_fromUtf8 (pairs[pushed]'hp_lt').1 (ab 0 + 440#64) (pairs[pushed]'hp_lt').2)
    (xs := [(pairs[pushed]'hp_lt').1, BitVec.ofNat 64 (pairs[pushed]'hp_lt').2.length])
    (sretPtr := ab 0 + 440#64)
    (F := CliArgvCstrsOwn argvPlus8 pairs ∗
      ptsToU64 (ab 0 + 784#64) .full 4#64 ∗ ptsToU64 (ab 0 + 792#64) .full strPtr ∗
      ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 pushed) ∗
      ptsTo strPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
      ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pushed)) (16 * (4 - pushed)) ∗
      ptsTo cstrBufPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
      ptsToU64 (cstrBufPtr + BitVec.ofNat 64 (16 * pushed)) .full (pairs[pushed]'hp_lt').1 ∗
      ptsToU64 (cstrBufPtr + BitVec.ofNat 64 (16 * pushed) + 8#64) .full (BitVec.ofNat 64 (pairs[pushed]'hp_lt').2.length) ∗
      ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * (pushed + 1))) .full (sliceDescsBytes (pairs.drop (pushed + 1))) ∗
      m.Block cstrBufPtr (16 * pairs.length) ∗ R)
    rfl rfl ?_ ?_
  · refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 (ab 0 + 440#64) .full w0 ∗ ptsToU64 (ab 0 + 448#64) .full w1 ∗ ptsToU64 (ab 0 + 456#64) .full w2) ∗ _) ?_
    refine Entails.trans (sepConj_mono h440_un Entails.rfl) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)
    exact Entails.trans (by sep_perm)
      (sepConj_mono (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hp_nz, by omega, hab440_nz, hab440_al, hab440_bnd, hlen63⟩ Entails.rfl) Entails.rfl)
  · unfold FromUtf8ResultOwn; simp only [hutf8]
    rw [show (ab 0 + 440#64) + 8#64 = ab 0 + 448#64 by bv_omega,
        show (ab 0 + 440#64) + 16#64 = ab 0 + 456#64 by bv_omega]
    have h440_split : ptsToU64 (ab 0 + 440#64) .full 0#64 =
        (ptsTo (ab 0 + 440#64) .full [0#8, 0#8, 0#8, 0#8] ∗
         ptsTo (ab 0 + 444#64) .full [0#8, 0#8, 0#8, 0#8]) := by
      unfold ptsToU64
      have h : leBytes64 (0#64 : BitVec 64) = [0#8, 0#8, 0#8, 0#8] ++ [0#8, 0#8, 0#8, 0#8] := by decide
      rw [h, ptsTo_append (by decide), show ([0#8, 0#8, 0#8, 0#8] : List (BitVec 8)).length = 4 from rfl,
          show (ab 0 + 440#64) + BitVec.ofNat 64 4 = ab 0 + 444#64 by bv_omega]
    rw [h440_split]
    prog_steps_block
    rw [← h440_split]
    prog_branch_false
    have hNeCap : (BitVec.ofNat 64 pushed == 4#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have htn := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at htn; omega
    prog_enter; prog_steps_block
    rw [hNeCap, ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
    -- b14: write `(ptr, len)` at `strPtr + 16 * pushed`, increment `pushed`
    have hshl4 : (BitVec.ofNat 64 pushed) <<< 4 = BitVec.ofNat 64 (16 * pushed) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hstr_split : ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pushed)) (16 * (4 - pushed)) =
        (ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pushed)) 8 ∗
         ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pushed) + 8#64) 8 ∗
         ptsToUninit (strPtr + BitVec.ofNat 64 (16 * (pushed + 1))) (16 * (4 - (pushed + 1)))) := by
      rw [show 16 * (4 - pushed) = 16 + 16 * (4 - (pushed + 1)) by omega,
          AtomSep.ptsToUninit_add (addr := strPtr + BitVec.ofNat 64 (16 * pushed)) (m := 16) (n := 16 * (4 - (pushed + 1))) (by omega),
          show (strPtr + BitVec.ofNat 64 (16 * pushed)) + BitVec.ofNat 64 16 = strPtr + BitVec.ofNat 64 (16 * (pushed + 1)) by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1,
          AtomSep.ptsToUninit_add (addr := strPtr + BitVec.ofNat 64 (16 * pushed)) (m := 8) (n := 8) (by decide),
          AtomSep.sepConj_assoc]
    rw [hstr_split]
    prog_enter; prog_steps_block
    have hpush1 : BitVec.ofNat 64 pushed + 1#64 = BitVec.ofNat 64 (pushed + 1) := by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    have hadd16_idx : BitVec.ofNat 64 (16 * (pushed - 1)) + 16#64 = BitVec.ofNat 64 (16 * pushed) := by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hstr_grow : (ptsTo strPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
        ptsToU64 (strPtr + BitVec.ofNat 64 (16 * pushed)) .full (pairs[pushed]'hp_lt').1 ∗
        ptsToU64 (strPtr + BitVec.ofNat 64 (16 * pushed) + 8#64) .full (BitVec.ofNat 64 (pairs[pushed]'hp_lt').2.length)) =
        ptsTo strPtr .full (sliceDescsBytes (pairs.take (pushed + 1))) := by
      have htake_eq : sliceDescsBytes (pairs.take (pushed + 1)) =
          sliceDescsBytes (pairs.take pushed) ++
            (leBytes64 (pairs[pushed]'hp_lt').1 ++ leBytes64 (BitVec.ofNat 64 (pairs[pushed]'hp_lt').2.length)) := by
        rw [List.take_succ_eq_append_getElem hp_lt']
        simp only [sliceDescsBytes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hlen_t : (sliceDescsBytes (pairs.take pushed)).length = 16 * pushed := by
        rw [sliceDescsBytes_length, List.length_take]; omega
      rw [htake_eq, ptsTo_append (by simp [hlen_t]; omega), hlen_t,
          ptsTo_append (by simp), leBytes64_len]; rfl
    have hcb_repack :
        (ptsTo cstrBufPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
         ptsToU64 (cstrBufPtr + BitVec.ofNat 64 (16 * pushed)) .full (pairs[pushed]'hp_lt').1 ∗
         ptsToU64 (cstrBufPtr + BitVec.ofNat 64 (16 * pushed) + 8#64) .full (BitVec.ofNat 64 (pairs[pushed]'hp_lt').2.length) ∗
         ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * (pushed + 1))) .full (sliceDescsBytes (pairs.drop (pushed + 1))) ∗
         m.Block cstrBufPtr (16 * pairs.length)) ⊢ MainCstrBufOwn m.Block cstrBufPtr pairs := by
      unfold MainCstrBufOwn; simp only [hpe, Bool.false_eq_true, ↓reduceIte]
      rw [hcb_split]
      exact pure_sepConj_intro_left ⟨hcb_nz, hcb_al, by omega⟩ (by sep_perm)
    rw [hpush1, hadd16_idx]
    by_cases hnext : pushed + 1 < 3
    · have hp1 : pushed = 1 := by omega
      subst hp1
      have hEndNe : (cstrBufPtr + 48#64 != cstrBufPtr + 32#64) = true := by
        rw [bne_iff_ne]; intro h
        have h' := congrArg (fun x => x - cstrBufPtr) h
        rw [BitVec.add_comm cstrBufPtr 48#64, BitVec.add_sub_cancel,
            BitVec.add_comm cstrBufPtr 32#64, BitVec.add_sub_cancel] at h'
        exact absurd h' (by decide)
      rw [show cstrBufPtr + BitVec.ofNat 64 (16 * 1) + 16#64 = cstrBufPtr + 32#64 by bv_omega,
          hEndNe, ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]
      simp only [Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte] at hCont
      dsimp only [ProofLib.V4.Val.encodeLE]
      refine Entails.trans (by sep_perm : _ ⊢
        ptsTo (pairs[1]'hp_lt').1 .discarded (pairs[1]'hp_lt').2 ∗
        (ptsTo strPtr .full (sliceDescsBytes (pairs.take 1)) ∗
         ptsToU64 (strPtr + 16#64) .full (pairs[1]'hp_lt').1 ∗
         ptsToU64 (strPtr + 16#64 + 8#64) .full (BitVec.ofNat 64 (pairs[1]'hp_lt').2.length)) ∗
        (ptsTo cstrBufPtr .full (sliceDescsBytes (pairs.take 1)) ∗
         ptsToU64 (cstrBufPtr + 16#64) .full (pairs[1]'hp_lt').1 ∗
         ptsToU64 (cstrBufPtr + 16#64 + 8#64) .full (BitVec.ofNat 64 (pairs[1]'hp_lt').2.length) ∗
         ptsTo (cstrBufPtr + 32#64) .full (sliceDescsBytes (pairs.drop 2)) ∗
         m.Block cstrBufPtr (16 * pairs.length)) ∗ _) ?_
      refine Entails.trans (sepConj_elim_right _ _) ?_
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 (16 * 1) from rfl, hstr_grow]
      refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hcb_repack Entails.rfl)) ?_
      exact Entails.trans (by sep_perm) hCont
    · have hp2 : pushed = 2 := by omega
      subst hp2
      have hTakeAll : pairs.take 3 = pairs := List.take_of_length_le (by omega)
      rw [show cstrBufPtr + BitVec.ofNat 64 (16 * 2) + 16#64 = cstrBufPtr + 48#64 by bv_omega,
          bne_self_eq_false, ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
      -- b15 -> b39
      prog_enter; prog_steps_block
      simp only [Nat.reduceAdd, Nat.lt_irrefl, ↓reduceDIte] at hCont
      dsimp only [ProofLib.V4.Val.encodeLE]
      refine Entails.trans (by sep_perm : _ ⊢
        ptsTo (pairs[2]'hp_lt').1 .discarded (pairs[2]'hp_lt').2 ∗
        (ptsTo strPtr .full (sliceDescsBytes (pairs.take 2)) ∗
         ptsToU64 (strPtr + 32#64) .full (pairs[2]'hp_lt').1 ∗
         ptsToU64 (strPtr + 32#64 + 8#64) .full (BitVec.ofNat 64 (pairs[2]'hp_lt').2.length)) ∗
        (ptsTo cstrBufPtr .full (sliceDescsBytes (pairs.take 2)) ∗
         ptsToU64 (cstrBufPtr + 32#64) .full (pairs[2]'hp_lt').1 ∗
         ptsToU64 (cstrBufPtr + 32#64 + 8#64) .full (BitVec.ofNat 64 (pairs[2]'hp_lt').2.length) ∗
         ptsTo (cstrBufPtr + 48#64) .full (sliceDescsBytes (pairs.drop 3)) ∗
         m.Block cstrBufPtr (16 * pairs.length)) ∗ _) ?_
      refine Entails.trans (sepConj_elim_right _ _) ?_
      rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 (16 * 2) from rfl, hstr_grow, hTakeAll]
      refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hcb_repack Entails.rfl)) ?_
      exact Entails.trans (by sep_perm) hCont

/-- `b0..b15 -> b39 -> b20..b25 -> u32::from_str (≤ 100) -> b78` for valid `keygen` arguments
`["keygen", addrStr, countStr]` on `cliMain_l2` (`0` legacy `sym_*`). -/
theorem main_parse_keygen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {tp : BitVec 64} {Q : List Val → SepProp}
    (hCalls : KeygenMainCalls m P ext)
    (argv0Ptr : BitVec 64)
    (addrStr countStr : String)
    (meName : List (BitVec 8)) (meDev : BitVec 8) (n : BitVec 32)
    (pairs : List (BitVec 64 × List (BitVec 8)))
    (physAvail slotsAvail : Nat) (remP : SepProp)
    (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64) (hab8 : (ab 0).toNat % 8 = 0)
    (hlen3 : pairs.length = 3)
    (h0_bs : (pairs[0]'(by omega)).2 = bytesOfString "keygen")
    (h1_bs : (pairs[1]'(by omega)).2 = bytesOfString addrStr)
    (h2_bs : (pairs[2]'(by omega)).2 = bytesOfString countStr)
    (hascii : ∀ a ∈ ["keygen", addrStr, countStr], PrintableAsciiArg a)
    (hfit : ArgvFitsInitialStack ["keygen", addrStr, countStr])
    (hargv_bnd : (argv0Ptr + 8#64).toNat + 24 ≤ 2 ^ 64)
    (haddr : parseCliAddress uuidTryParse (bytesOfString addrStr) = some (meName, meDev))
    (hcount : parseU32DecimalBytes (bytesOfString countStr) = some n)
    (hphys : 4 * IO_STEP_PHYS ≤ physAvail) (hslots : 4 * IO_STEP_SLOTS ≤ slotsAvail)
    (hCont : ∀ (cstrBufPtr strPtr namePtr devWord x26 : BitVec 64) (nameCap pa1 sa1 : Nat),
      physAvail - 3 * IO_STEP_PHYS ≤ pa1 → slotsAvail - 3 * IO_STEP_SLOTS ≤ sa1 →
      cstrBufPtr ≠ 0#64 → strPtr ≠ 0#64 → devWord.truncate 8 = meDev →
      (ptsToUninit (ab 0) 64 ∗
       ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 meName.length) ∗
       ptsToU64 (ab 0 + 72#64) .full devWord ∗
       ptsToUninit (ab 0 + 80#64) 8 ∗
       ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 nameCap) ∗
       ptsToUninit (ab 0 + 96#64) 24 ∗
       ptsToUninit (ab 0 + 120#64) 320 ∗
       ptsToUninit (ab 0 + 440#64) 24 ∗
       ptsToUninit (ab 0 + 464#64) 320 ∗
       ptsToUninit (ab 0 + 784#64) 320 ∗
       ptsToUninit (ab 0 + 1104#64) 48 ∗
       VecHeapOwn m.Block nameCap namePtr meName ∗
       ptsToUninit strPtr 64 ∗ m.Block strPtr 64 ∗
       ptsToUninit cstrBufPtr 48 ∗ m.Block cstrBufPtr 48 ∗
       m.Heap pa1 sa1 ∗ remP) ⊢
      kgBlk onExit P ext ab tp Q 78
        [.int .w64 strPtr, .int .w64 namePtr, .int .w64 3#64, .int .w64 (ab 0 + 1152#64),
         .int .w64 (n.zeroExtend 64), .int .w64 cstrBufPtr, .int .w64 x26, .int .w64 4#64,
         .int .w64 speTagBaseWord, .int .w64 0#64]) :
    (CliArgvCstrsOwn (argv0Ptr + 8#64) pairs ∗
      ptsToUninit (ab 0) 1152 ∗ m.Heap physAvail slotsAvail ∗ remP) ⊢
    kgBlk onExit P ext ab tp Q 0 [.int .w64 4#64, .int .w64 argv0Ptr] := by
  have hfit_props := argvFitsInitialStack_count_and_len hfit
  have hBnd : ∀ off sz : Nat, 1 ≤ sz → off + sz ≤ 1152 → (ab 0 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 :=
    fun off sz hsz hle => by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (ab 0).toNat + off < 2 ^ 64)]; omega
  have hutf8_0 : utf8Validate (pairs[0]'(by omega)).2 = none := by
    rw [h0_bs]; exact (printableAsciiArg_bytesOfString (hascii "keygen" (by simp))).2.2.2.2
  have hutf8_1 : utf8Validate (pairs[1]'(by omega)).2 = none := by
    rw [h1_bs]; exact (printableAsciiArg_bytesOfString (hascii addrStr (by simp))).2.2.2.2
  have hutf8_2 : utf8Validate (pairs[2]'(by omega)).2 = none := by
    rw [h2_bs]; exact (printableAsciiArg_bytesOfString (hascii countStr (by simp))).2.2.2.2
  have hlen63_0 : (pairs[0]'(by omega)).2.length < 2 ^ 63 := by
    rw [h0_bs]; have := hfit_props.2 "keygen" (by simp); omega
  have hlen63_1 : (pairs[1]'(by omega)).2.length < 2 ^ 63 := by
    rw [h1_bs]; have := hfit_props.2 addrStr (by simp); omega
  have hlen63_2 : (pairs[2]'(by omega)).2.length < 2 ^ 63 := by
    rw [h2_bs]; have := hfit_props.2 countStr (by simp); omega
  have hAlloc48Pa : mallocPhysCost 48 ≤ physAvail := by
    have := mallocPhysCost_le_io_step (req := 48) (by dsimp [FILE_CAP]; decide); omega
  have hAlloc48Sa : mallocSlotsCost 48 ≤ slotsAvail := by
    have := mallocSlotsCost_le_io_step (req := 48); omega
  -- Split `ptsToUninit (ab 0) 1152` for `b0..b15`
  rw [split_frame_argv_collect (ab 0) hab]
  dsimp only [kgBlk]
  -- b0 -> b3 -> b4 (`no_alloc_shim`, `alloc(48, 8)`)
  prog_enter; prog_steps_block
  simp only [show (4#64 <<< 32).sshiftRight 32 = (4#64 : BitVec 64) by decide,
    show ((4#64 : BitVec 64) == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte,
    show BitVec.zeroExtend 64 (1#32 : BitVec 32) = (1#64 : BitVec 64) by decide,
    show (4#64 : BitVec 64) - 1#64 = (3#64 : BitVec 64) by decide,
    show (3#64 : BitVec 64) <<< 4 = (48#64 : BitVec 64) by decide,
    show ((3#64 : BitVec 64) >>> 60 == 0#64) = true by decide,
    show BitVec.ule 0x7ffffffffffffff8#64 (48#64 : BitVec 64) = false by decide,
    show ((48#64 : BitVec 64) == 0x7ffffffffffffff8#64) = false by decide,
    Bool.not_false, Bool.and_true]
  prog_enter; prog_steps_block
  prog_enter; prog_steps_block
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 hCalls.fns_none.1 hCalls.call_noAllocShim
    (xs := []) (F := _) rfl rfl (Entails.of_eq (AtomSep.emp_sepConj _).symm) ?_
  prog_steps_block
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 hCalls.fns_none.2.1 (hCalls.call_alloc physAvail slotsAvail)
    (xs := [48#64, 8#64]) (F := _) rfl rfl
    (Entails.trans (by sep_perm)
      (sepConj_mono (pure_sepConj_intro_left ⟨by decide, Nat.le_trans (by dsimp [FILE_CAP]; decide : 48 ≤ FILE_CAP) file_cap_le_max_malloc_req,
        Or.inr (Or.inr (Or.inr (Or.inl rfl))), by decide, hAlloc48Pa, hAlloc48Sa⟩ Entails.rfl) Entails.rfl)) ?_
  intro cstrBufPtr
  rw [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hcb_nz, hcb_al, hcb_bnd⟩ => ?_
  rw [show (48#64 : BitVec 64).toNat = 48 from rfl] at hcb_bnd ⊢
  have hcb_ne0 : (cstrBufPtr == 0#64) = false := beq_eq_false_iff_ne.mpr hcb_nz
  prog_steps_block
  rw [hcb_ne0, ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
  -- b5 -> b6 -> b7 (3 `strlen` steps -> b8)
  iterate 2 (prog_enter; prog_steps_block)
  set pa1 := physAvail - mallocPhysCost 48
  set sa1 := slotsAvail - mallocSlotsCost 48
  have hpa1_ge : physAvail - IO_STEP_PHYS ≤ pa1 := by
    have := mallocPhysCost_le_io_step (req := 48) (by dsimp [FILE_CAP]; decide); dsimp [pa1]; omega
  have hsa1_ge : slotsAvail - IO_STEP_SLOTS ≤ sa1 := by
    have := mallocSlotsCost_le_io_step (req := 48); dsimp [sa1]; omega
  have hcb0 : cstrBufPtr + BitVec.ofNat 64 (16 * 0) = cstrBufPtr := by simp
  dsimp only [ProofLib.V4.Val.encodeLE]
  have hStep0 := kg_strlen_step (ab := ab) (tp := tp) (Q := Q) hCalls (argv0Ptr + 8#64) cstrBufPtr pairs 0
    (ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 432 ∗
     ptsToUninit (ab 0 + 0x1b8#64) 24 ∗ ptsToUninit (ab 0 + 0x1d0#64) 320 ∗
     ptsToUninit (ab 0 + 0x310#64) 24 ∗ ptsToUninit (ab 0 + 0x328#64) 344 ∗
     m.Block cstrBufPtr 48 ∗ m.Heap pa1 sa1 ∗ remP)
    (by decide) hlen3 hargv_bnd hcb_bnd
  rw [hcb0] at hStep0
  refine Entails.trans (by sep_perm) (hStep0 ?_)
  simp only [Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte]
  have hStep1 := kg_strlen_step (ab := ab) (tp := tp) (Q := Q) hCalls (argv0Ptr + 8#64) cstrBufPtr pairs 1
    (ptsToU64 cstrBufPtr .full (pairs[0]'(by omega)).1 ∗
     ptsToU64 (cstrBufPtr + 8#64) .full (BitVec.ofNat 64 (pairs[0]'(by omega)).2.length) ∗
     ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 432 ∗
     ptsToUninit (ab 0 + 0x1b8#64) 24 ∗ ptsToUninit (ab 0 + 0x1d0#64) 320 ∗
     ptsToUninit (ab 0 + 0x310#64) 24 ∗ ptsToUninit (ab 0 + 0x328#64) 344 ∗
     m.Block cstrBufPtr 48 ∗ m.Heap pa1 sa1 ∗ remP)
    (by decide) hlen3 hargv_bnd hcb_bnd
  refine Entails.trans (by sep_perm) (hStep1 ?_)
  simp only [Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte]
  have hStep2 := kg_strlen_step (ab := ab) (tp := tp) (Q := Q) hCalls (argv0Ptr + 8#64) cstrBufPtr pairs 2
    (ptsToU64 (cstrBufPtr + 16#64) .full (pairs[1]'(by omega)).1 ∗
     ptsToU64 (cstrBufPtr + 16#64 + 8#64) .full (BitVec.ofNat 64 (pairs[1]'(by omega)).2.length) ∗
     ptsToU64 cstrBufPtr .full (pairs[0]'(by omega)).1 ∗
     ptsToU64 (cstrBufPtr + 8#64) .full (BitVec.ofNat 64 (pairs[0]'(by omega)).2.length) ∗
     ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 432 ∗
     ptsToUninit (ab 0 + 0x1b8#64) 24 ∗ ptsToUninit (ab 0 + 0x1d0#64) 320 ∗
     ptsToUninit (ab 0 + 0x310#64) 24 ∗ ptsToUninit (ab 0 + 0x328#64) 344 ∗
     m.Block cstrBufPtr 48 ∗ m.Heap pa1 sa1 ∗ remP)
    (by decide) hlen3 hargv_bnd hcb_bnd
  refine Entails.trans (by sep_perm) (hStep2 ?_)
  simp only [Nat.reduceAdd, Nat.lt_irrefl, ↓reduceDIte]
  -- At `b8`: `from_utf8` on `pairs[0]`
  obtain ⟨p0, p1, p2, hp_eq⟩ := pairs_eq_of_len3 hlen3
  subst hp_eq
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0_bs h1_bs h2_bs hutf8_0 hutf8_1 hutf8_2 hlen63_0 hlen63_1 hlen63_2 ⊢
  have hs0 := cliArgvCstrsOwn_slice_ptsTo (argvPtr := argv0Ptr + 8#64) (pairs := [p0, p1, p2]) (k := 0) (by simp) (by simpa using hargv_bnd)
  simp only [List.getElem_cons_zero] at hs0
  refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup _))) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ hs0)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜p0.1 ≠ 0#64 ∧ 0#8 ∉ p0.2 ∧ p0.1.toNat + p0.2.length < 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun ⟨hp0_nz, _, hp0_bnd⟩ => ?_)
  have hab440_nz : ab 0 + 440#64 ≠ 0#64 := by
    intro h0; have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_add, show (440#64 : BitVec 64).toNat = 440 from rfl,
        Nat.mod_eq_of_lt (by omega : (ab 0).toNat + 440 < 2 ^ 64), BitVec.toNat_zero] at this; omega
  have hab440_al : (ab 0 + 440#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, show (440#64 : BitVec 64).toNat = 440 from rfl,
        Nat.mod_eq_of_lt (by omega : (ab 0).toNat + 440 < 2 ^ 64)]; omega
  dsimp only [kgBlk]
  prog_enter; prog_steps_block
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_sret hCalls.fns_none.2.2.2.1
    (hCalls.call_fromUtf8 p0.1 (ab 0 + 440#64) p0.2)
    (xs := [p0.1, BitVec.ofNat 64 p0.2.length]) (sretPtr := ab 0 + 440#64) (F := _) rfl rfl
    (Entails.trans (by sep_perm)
      (sepConj_mono (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hp0_nz, by omega, hab440_nz, hab440_al, hBnd 440 24 (by decide) (by decide), hlen63_0⟩ Entails.rfl) Entails.rfl)) ?_
  unfold FromUtf8ResultOwn; simp only [hutf8_0]
  rw [show (ab 0 + 440#64) + 8#64 = ab 0 + 448#64 by bv_omega,
      show (ab 0 + 440#64) + 16#64 = ab 0 + 456#64 by bv_omega]
  prog_steps_block
  -- b9: `no_alloc_shim` + `alloc(64, 8)`
  prog_enter; prog_steps_block
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 hCalls.fns_none.1 hCalls.call_noAllocShim
    (xs := []) (F := _) rfl rfl (Entails.of_eq (AtomSep.emp_sepConj _).symm) ?_
  prog_steps_block
  have hAlloc64Pa : mallocPhysCost 64 ≤ pa1 := by
    have := mallocPhysCost_le_io_step (req := 64) (by dsimp [FILE_CAP]; decide); omega
  have hAlloc64Sa : mallocSlotsCost 64 ≤ sa1 := by
    have := mallocSlotsCost_le_io_step (req := 64); omega
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 hCalls.fns_none.2.1 (hCalls.call_alloc pa1 sa1)
    (xs := [64#64, 8#64]) (F := _) rfl rfl
    (Entails.trans (by sep_perm)
      (sepConj_mono (pure_sepConj_intro_left ⟨by decide, Nat.le_trans (by dsimp [FILE_CAP]; decide : 64 ≤ FILE_CAP) file_cap_le_max_malloc_req,
        Or.inr (Or.inr (Or.inr (Or.inl rfl))), by decide, hAlloc64Pa, hAlloc64Sa⟩ Entails.rfl) Entails.rfl)) ?_
  intro strPtr
  rw [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hstr_nz, hstr_al, hstr_bnd⟩ => ?_
  rw [show (64#64 : BitVec 64).toNat = 64 from rfl] at hstr_bnd ⊢
  have hstr_ne0 : (strPtr == 0#64) = false := beq_eq_false_iff_ne.mpr hstr_nz
  prog_steps_block
  rw [hstr_ne0, ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
  -- b10 -> b11 -> b12
  have hsplit_str64 : ptsToUninit strPtr 64 =
      (ptsToUninit strPtr 8 ∗ ptsToUninit (strPtr + 8#64) 8 ∗ ptsToUninit (strPtr + 16#64) 48) := by
    rw [AtomSep.ptsToUninit_add (addr := strPtr) (m := 16) (n := 48) (by decide),
        AtomSep.ptsToUninit_add (addr := strPtr) (m := 8) (n := 8) (by decide), AtomSep.sepConj_assoc]
  have hsplit_784 : ptsToUninit (ab 0 + 784#64) 24 =
      (ptsToUninit (ab 0 + 784#64) 8 ∗ ptsToUninit (ab 0 + 792#64) 8 ∗ ptsToUninit (ab 0 + 800#64) 8) := by
    rw [AtomSep.ptsToUninit_add (addr := ab 0 + 784#64) (m := 8) (n := 16) (by decide),
        show (ab 0 + 784#64) + 8#64 = ab 0 + 792#64 by bv_omega,
        AtomSep.ptsToUninit_add (addr := ab 0 + 792#64) (m := 8) (n := 8) (by decide),
        show (ab 0 + 792#64) + 8#64 = ab 0 + 800#64 by bv_omega]
  rw [hsplit_str64, hsplit_784]
  prog_enter; prog_steps_block
  prog_enter; prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE]
  have hstr_take1 : (ptsTo strPtr .full (leBytes64 p0.1) ∗
      ptsTo (strPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 p0.2.length))) =
      ptsTo strPtr .full (sliceDescsBytes ([p0, p1, p2].take 1)) := by
    have h := sliceDescsBytes_take1 (pairs := [p0, p1, p2]) (by simp)
    rw [← h, ptsTo_append (by simp only [leBytes64_len]; omega), leBytes64_len]; rfl
  have hcb_pack : (ptsToU64 cstrBufPtr .full p0.1 ∗ ptsToU64 (cstrBufPtr + 8#64) .full (BitVec.ofNat 64 p0.2.length) ∗
      ptsToU64 (cstrBufPtr + 16#64) .full p1.1 ∗ ptsToU64 (cstrBufPtr + 16#64 + 8#64) .full (BitVec.ofNat 64 p1.2.length) ∗
      ptsToU64 (cstrBufPtr + 32#64) .full p2.1 ∗ ptsToU64 (cstrBufPtr + 32#64 + 8#64) .full (BitVec.ofNat 64 p2.2.length) ∗
      m.Block cstrBufPtr 48) ⊢ MainCstrBufOwn m.Block cstrBufPtr [p0, p1, p2] := by
    unfold MainCstrBufOwn; simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have hsd : ptsTo cstrBufPtr .full (sliceDescsBytes [p0, p1, p2]) =
        (ptsToU64 cstrBufPtr .full p0.1 ∗ ptsToU64 (cstrBufPtr + 8#64) .full (BitVec.ofNat 64 p0.2.length) ∗
         ptsToU64 (cstrBufPtr + 16#64) .full p1.1 ∗ ptsToU64 (cstrBufPtr + 16#64 + 8#64) .full (BitVec.ofNat 64 p1.2.length) ∗
         ptsToU64 (cstrBufPtr + 32#64) .full p2.1 ∗ ptsToU64 (cstrBufPtr + 32#64 + 8#64) .full (BitVec.ofNat 64 p2.2.length)) := by
      simp only [sliceDescsBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      rw [ptsTo_append (by simp), leBytes64_len,
          ptsTo_append (by simp), leBytes64_len, show (cstrBufPtr + 8#64) + 8#64 = cstrBufPtr + 16#64 by bv_omega,
          ptsTo_append (by simp), leBytes64_len,
          ptsTo_append (by simp), leBytes64_len, show (cstrBufPtr + 16#64 + 8#64) + 8#64 = cstrBufPtr + 32#64 by bv_omega,
          ptsTo_append (by simp), leBytes64_len]; rfl
    rw [hsd]
    exact pure_sepConj_intro_left ⟨hcb_nz, hcb_al, by simpa using hcb_bnd⟩ (by sep_perm)
  set pa2 := pa1 - mallocPhysCost 64
  set sa2 := sa1 - mallocSlotsCost 64
  have hpa2_ge : physAvail - 2 * IO_STEP_PHYS ≤ pa2 := by
    have := mallocPhysCost_le_io_step (req := 64) (by dsimp [FILE_CAP]; decide); dsimp [pa2]; omega
  have hsa2_ge : slotsAvail - 2 * IO_STEP_SLOTS ≤ sa2 := by
    have := mallocSlotsCost_le_io_step (req := 64); dsimp [sa2]; omega
  set Rpush : SepProp :=
    ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 432 ∗
    ptsToUninit (ab 0 + 0x1d0#64) 320 ∗ ptsToUninit (ab 0 + 0x328#64) 344 ∗
    m.Block strPtr 64 ∗ m.Heap pa2 sa2 ∗ remP
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo p0.1 .discarded p0.2 ∗
    (ptsTo strPtr .full (leBytes64 p0.1) ∗ ptsTo (strPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 p0.2.length))) ∗
    (ptsToU64 cstrBufPtr .full p0.1 ∗ ptsToU64 (cstrBufPtr + 8#64) .full (BitVec.ofNat 64 p0.2.length) ∗
     ptsToU64 (cstrBufPtr + 16#64) .full p1.1 ∗ ptsToU64 (cstrBufPtr + 16#64 + 8#64) .full (BitVec.ofNat 64 p1.2.length) ∗
     ptsToU64 (cstrBufPtr + 32#64) .full p2.1 ∗ ptsToU64 (cstrBufPtr + 32#64 + 8#64) .full (BitVec.ofNat 64 p2.2.length) ∗
     m.Block cstrBufPtr 48) ∗ _) ?_
  refine Entails.trans (sepConj_elim_right _ _) ?_
  rw [hstr_take1]
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hcb_pack Entails.rfl)) ?_
  -- Two `kg_push_str_step` calls (`pushed = 1`, `pushed = 2`) -> `b39`
  refine Entails.trans (by dsimp only [Rpush]; sep_perm)
    (kg_push_str_step hCalls (argv0Ptr + 8#64) cstrBufPtr strPtr [p0, p1, p2] 1
      0#64 p0.1 (BitVec.ofNat 64 p0.2.length) Rpush
      (by decide) (by decide) rfl hlen63_1 hutf8_1 hargv_bnd hcb_bnd hstr_bnd hab hab8 hcb_nz hcb_al ?_)
  simp only [Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte]
  refine Entails.trans (by sep_perm)
    (kg_push_str_step hCalls (argv0Ptr + 8#64) cstrBufPtr strPtr [p0, p1, p2] 2
      0#64 p1.1 (BitVec.ofNat 64 p1.2.length) Rpush
      (by decide) (by decide) rfl hlen63_2 hutf8_2 hargv_bnd hcb_bnd hstr_bnd hab hab8 hcb_nz hcb_al ?_)
  simp only [Nat.reduceAdd, Nat.lt_irrefl, ↓reduceDIte]
  -- At `b39`: extract `p0`, `p1`, `p2` slices and step `b39 -> b20 -> b21 -> b22 -> b23 -> b24`
  have hs0' := cliArgvCstrsOwn_slice_ptsTo (argvPtr := argv0Ptr + 8#64) (pairs := [p0, p1, p2]) (k := 0) (by simp) (by simpa using hargv_bnd)
  have hs1' := cliArgvCstrsOwn_slice_ptsTo (argvPtr := argv0Ptr + 8#64) (pairs := [p0, p1, p2]) (k := 1) (by simp) (by simpa using hargv_bnd)
  have hs2' := cliArgvCstrsOwn_slice_ptsTo (argvPtr := argv0Ptr + 8#64) (pairs := [p0, p1, p2]) (k := 2) (by simp) (by simpa using hargv_bnd)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hs0' hs1' hs2'
  refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup _))) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (Entails.of_eq (pers_dup _)))) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono (sepConj_mono hs0' hs1') hs2')) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜p0.1 ≠ 0#64 ∧ 0#8 ∉ p0.2 ∧ p0.1.toNat + p0.2.length < 2 ^ 64⌝ ∗
    ⌜p1.1 ≠ 0#64 ∧ 0#8 ∉ p1.2 ∧ p1.1.toNat + p1.2.length < 2 ^ 64⌝ ∗
    ⌜p2.1 ≠ 0#64 ∧ 0#8 ∉ p2.2 ∧ p2.1.toNat + p2.2.length < 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun ⟨_, _, hp0_bnd'⟩ => pure_sepConj_elim_left fun ⟨_, _, hp1_bnd'⟩ =>
     pure_sepConj_elim_left fun ⟨_, _, hp2_bnd'⟩ => ?_)
  have hStr3 : ptsTo strPtr .full (sliceDescsBytes [p0, p1, p2]) =
      (ptsToU64 strPtr .full p0.1 ∗ ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 p0.2.length) ∗
       ptsToU64 (strPtr + 16#64) .full p1.1 ∗ ptsToU64 (strPtr + 24#64) .full (BitVec.ofNat 64 p1.2.length) ∗
       ptsToU64 (strPtr + 32#64) .full p2.1 ∗ ptsToU64 (strPtr + 40#64) .full (BitVec.ofNat 64 p2.2.length)) := by
    simp only [sliceDescsBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    rw [ptsTo_append (by simp), leBytes64_len,
        ptsTo_append (by simp), leBytes64_len, show (strPtr + 8#64) + 8#64 = strPtr + 16#64 by bv_omega,
        ptsTo_append (by simp), leBytes64_len, show (strPtr + 16#64) + 8#64 = strPtr + 24#64 by bv_omega,
        ptsTo_append (by simp), leBytes64_len, show (strPtr + 24#64) + 8#64 = strPtr + 32#64 by bv_omega,
        ptsTo_append (by simp), leBytes64_len, show (strPtr + 32#64) + 8#64 = strPtr + 40#64 by bv_omega]; rfl
  have hp0_lit : p0.2 = [0x6b#8, 0x65#8, 0x79#8, 0x67#8, 0x65#8, 0x6e#8] := by
    simpa [bytesOfString] using h0_bs
  have hp0_split : ptsTo p0.1 .discarded [0x6b#8, 0x65#8, 0x79#8, 0x67#8, 0x65#8, 0x6e#8] =
      (AtomSep.ptsToU32 p0.1 .discarded 0x6779656b#32 ∗ AtomSep.ptsToU16 (p0.1 + 4#64) .discarded 0x6e65#16) := by
    rw [show ([0x6b#8, 0x65#8, 0x79#8, 0x67#8, 0x65#8, 0x6e#8] : List (BitVec 8)) =
          [0x6b#8, 0x65#8, 0x79#8, 0x67#8] ++ [0x65#8, 0x6e#8] from rfl,
        ptsTo_append (by decide)]; rfl
  rw [hStr3, hp0_lit, hp0_split]
  dsimp only [kgBlk, Rpush]
  -- b39 -> b20 -> b21 -> b22 -> b23 -> b24 (stops at `call 6 7` = `address`)
  iterate 6 (prog_enter; prog_steps_block)
  -- Prepare `ab 0 + 440..472` (`32` bytes uninit) for `address`
  have h464_split : ptsToUninit (ab 0 + 464#64) 320 =
      (ptsToUninit (ab 0 + 464#64) 8 ∗ ptsToUninit (ab 0 + 472#64) 312) := by
    rw [AtomSep.ptsToUninit_add (addr := ab 0 + 464#64) (m := 8) (n := 312) (by decide),
        show (ab 0 + 464#64) + 8#64 = ab 0 + 472#64 by bv_omega]
  have h440_32_un : ptsToU64 (ab 0 + 440#64) .full 0#64 ∗ ptsToU64 (ab 0 + 448#64) .full p2.1 ∗
      ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 p2.2.length) ∗ ptsToUninit (ab 0 + 464#64) 8 ⊢
      |==> ptsToUninit (ab 0 + 440#64) 32 := by
    rw [AtomSep.ptsToUninit_add (addr := ab 0 + 440#64) (m := 8) (n := 24) (by decide),
        show (ab 0 + 440#64) + 8#64 = ab 0 + 448#64 by bv_omega,
        AtomSep.ptsToUninit_add (addr := ab 0 + 448#64) (m := 8) (n := 16) (by decide),
        show (ab 0 + 448#64) + 8#64 = ab 0 + 456#64 by bv_omega,
        AtomSep.ptsToUninit_add (addr := ab 0 + 456#64) (m := 8) (n := 8) (by decide),
        show (ab 0 + 456#64) + 8#64 = ab 0 + 464#64 by bv_omega]
    unfold ptsToU64
    change _ ⊢ |==> (ptsToUninit (ab 0 + 440#64) (leBytes64 0#64).length ∗
      ptsToUninit (ab 0 + 448#64) (leBytes64 p2.1).length ∗
      ptsToUninit (ab 0 + 456#64) (leBytes64 (BitVec.ofNat 64 p2.2.length)).length ∗
      ptsToUninit (ab 0 + 464#64) 8)
    sep_frame
  have hAddrLenLe : p1.2.length ≤ 16384 := by rw [h1_bs]; exact hfit_props.2 addrStr (by simp)
  have hAddrAllocLe : cliAddressAllocLen p1.2 ≤ FILE_CAP :=
    Nat.le_trans (cliAddressAllocLen_le p1.2) (by dsimp [FILE_CAP]; omega)
  have hAddrPa : optAllocPhysCost (cliAddressAllocLen p1.2) ≤ pa2 := by
    have := optAllocPhysCost_le_io_step hAddrAllocLe; omega
  have hAddrSa : optAllocSlotsCost (cliAddressAllocLen p1.2) ≤ sa2 := by
    have := optAllocSlotsCost_le_io_step (cliAddressAllocLen p1.2); omega
  rw [h464_split]
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd hCalls.fns_none.2.2.2.2.1
    (hCalls.call_address (ab 0 + 440#64) p1.1 .discarded p1.2 pa2 sa2)
    (xs := [ab 0 + 440#64, p1.1, BitVec.ofNat 64 p1.2.length])
    (F := AtomSep.ptsToU32 p0.1 .discarded 0x6779656b#32 ∗ AtomSep.ptsToU16 (p0.1 + 4#64) .discarded 0x6e65#16 ∗
      ptsTo p2.1 .discarded p2.2 ∗
      ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 432 ∗
      ptsToUninit (ab 0 + 472#64) 312 ∗
      ptsToU64 (ab 0 + 784#64) .full 4#64 ∗ ptsToU64 (ab 0 + 792#64) .full strPtr ∗
      ptsToU64 (ab 0 + 800#64) .full 3#64 ∗ ptsToUninit (ab 0 + 808#64) 344 ∗
      ptsToU64 strPtr .full p0.1 ∗ ptsToU64 (strPtr + 8#64) .full 6#64 ∗
      ptsToU64 (strPtr + 16#64) .full p1.1 ∗ ptsToU64 (strPtr + 24#64) .full (BitVec.ofNat 64 p1.2.length) ∗
      ptsToU64 (strPtr + 32#64) .full p2.1 ∗ ptsToU64 (strPtr + 40#64) .full (BitVec.ofNat 64 p2.2.length) ∗
      ptsToUninit (strPtr + 48#64) 16 ∗ m.Block strPtr 64 ∗
      MainCstrBufOwn m.Block cstrBufPtr [p0, p1, p2] ∗ remP) rfl rfl ?_ ?_
  · refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 (ab 0 + 440#64) .full 0#64 ∗ ptsToU64 (ab 0 + 448#64) .full p2.1 ∗
       ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 p2.2.length) ∗ ptsToUninit (ab 0 + 464#64) 8) ∗ _) ?_
    refine Entails.trans (sepConj_mono h440_32_un Entails.rfl) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)
    exact Entails.trans (by sep_perm)
      (sepConj_mono (pure_sepConj_intro_left ⟨rfl, rfl, rfl, by omega, hBnd 440 32 (by decide) (by decide), by omega, hAddrPa, hAddrSa⟩ Entails.rfl) Entails.rfl)
  · dsimp only [kgGprPost0, cliAddressSpec]
    rw [h1_bs, haddr]
    unfold CliOptAddressOwn; dsimp only
    refine Entails.trans (by sep_perm : _ ⊢
      (LibsignalBinary.Proofs.Cli.ExtDepsTypes.CliAddressOwn m.Block (ab 0 + 440#64) .full meName meDev) ∗ _) ?_
    refine Entails.trans (sepConj_mono (cliAddressOwn_to_words m.Block (ab 0 + 440#64) meName meDev) Entails.rfl) ?_
    simp only [AtomSep.sepExists_sepConj_left]
    apply sepExists_elim; intro nameCap; apply sepExists_elim; intro namePtr; apply sepExists_elim; intro devWord
    rw [AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, hCap63, htr⟩ => ?_
    rw [show (ab 0 + 440#64) + 8#64 = ab 0 + 448#64 by bv_omega,
        show (ab 0 + 440#64) + 16#64 = ab 0 + 456#64 by bv_omega,
        show (ab 0 + 440#64) + 24#64 = ab 0 + 464#64 by bv_omega]
    prog_steps_block
    rw [beq_eq_false_iff_ne.mpr (ofNat_add_one_ne_zero hCap63),
        ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
    -- Split `ptsToUninit (ab 0 + 8#64) 432` to expose slots `64, 72, 88` before entering `b25`
    have h432_split : ptsToUninit (ab 0 + 8#64) 432 =
        (ptsToUninit (ab 0 + 8#64) 56 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
         ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 8 ∗ ptsToUninit (ab 0 + 96#64) 24 ∗
         ptsToUninit (ab 0 + 120#64) 320) := by
      rw [AtomSep.ptsToUninit_add (addr := ab 0 + 8#64) (m := 56) (n := 376) (by decide),
          show (ab 0 + 8#64) + 56#64 = ab 0 + 64#64 by bv_omega,
          AtomSep.ptsToUninit_add (addr := ab 0 + 64#64) (m := 8) (n := 368) (by decide),
          show (ab 0 + 64#64) + 8#64 = ab 0 + 72#64 by bv_omega,
          AtomSep.ptsToUninit_add (addr := ab 0 + 72#64) (m := 8) (n := 360) (by decide),
          show (ab 0 + 72#64) + 8#64 = ab 0 + 80#64 by bv_omega,
          AtomSep.ptsToUninit_add (addr := ab 0 + 80#64) (m := 8) (n := 352) (by decide),
          show (ab 0 + 80#64) + 8#64 = ab 0 + 88#64 by bv_omega,
          AtomSep.ptsToUninit_add (addr := ab 0 + 88#64) (m := 8) (n := 344) (by decide),
          show (ab 0 + 88#64) + 8#64 = ab 0 + 96#64 by bv_omega,
          AtomSep.ptsToUninit_add (addr := ab 0 + 96#64) (m := 24) (n := 320) (by decide),
          show (ab 0 + 96#64) + 24#64 = ab 0 + 120#64 by bv_omega]
    rw [h432_split]
    set pa3 := pa2 - optAllocPhysCost (cliAddressAllocLen (bytesOfString addrStr))
    set sa3 := sa2 - optAllocSlotsCost (cliAddressAllocLen (bytesOfString addrStr))
    have hpa3_ge : physAvail - 3 * IO_STEP_PHYS ≤ pa3 := by
      have hle : cliAddressAllocLen (bytesOfString addrStr) ≤ FILE_CAP := by rw [← h1_bs]; exact hAddrAllocLe
      have := optAllocPhysCost_le_io_step hle; dsimp [pa3]; omega
    have hsa3_ge : slotsAvail - 3 * IO_STEP_SLOTS ≤ sa3 := by
      have := optAllocSlotsCost_le_io_step (cliAddressAllocLen (bytesOfString addrStr)); dsimp [sa3]; omega
    -- Run inlined `u32::from_str` (`b25..b77 -> b78`)
    refine Entails.trans (by sep_perm)
      (kg_u32_b25_to_b78 (BitVec.ofNat 64 nameCap) strPtr namePtr (BitVec.ofNat 64 meName.length) devWord
        cstrBufPtr p2.1 p2.2 n _ hp2_bnd' (by rw [h2_bs]; exact hcount) ?_)
    -- At `b78`: forget initialized stack slots, `strPtr` descriptors, and `MainCstrBufOwn` to uninit via `kgBlk_bupd_elim`
    have h0_64 : ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 56 ⊢ |==> ptsToUninit (ab 0) 64 := by
      rw [AtomSep.ptsToUninit_add (addr := ab 0) (m := 8) (n := 56) (by decide)]
      change ptsTo (ab 0) .full (leBytes64 0#64) ∗ _ ⊢ |==> (ptsToUninit (ab 0) (leBytes64 0#64).length ∗ _)
      sep_frame
    have h440_24 : ptsToU64 (ab 0 + 440#64) .full (BitVec.ofNat 64 nameCap) ∗
        ptsToU64 (ab 0 + 448#64) .full namePtr ∗ ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 meName.length) ⊢
        |==> ptsToUninit (ab 0 + 440#64) 24 := by
      rw [AtomSep.ptsToUninit_add (addr := ab 0 + 440#64) (m := 8) (n := 16) (by decide),
          show (ab 0 + 440#64) + 8#64 = ab 0 + 448#64 by bv_omega,
          AtomSep.ptsToUninit_add (addr := ab 0 + 448#64) (m := 8) (n := 8) (by decide),
          show (ab 0 + 448#64) + 8#64 = ab 0 + 456#64 by bv_omega]
      unfold ptsToU64
      change _ ⊢ |==> (ptsToUninit (ab 0 + 440#64) (leBytes64 (BitVec.ofNat 64 nameCap)).length ∗
        ptsToUninit (ab 0 + 448#64) (leBytes64 namePtr).length ∗
        ptsToUninit (ab 0 + 456#64) (leBytes64 (BitVec.ofNat 64 meName.length)).length)
      sep_frame
    have h464_320 : ptsToU64 (ab 0 + 464#64) .full devWord ∗ ptsToUninit (ab 0 + 472#64) 312 ⊢
        |==> ptsToUninit (ab 0 + 464#64) 320 := by
      rw [AtomSep.ptsToUninit_add (addr := ab 0 + 464#64) (m := 8) (n := 312) (by decide),
          show (ab 0 + 464#64) + 8#64 = ab 0 + 472#64 by bv_omega]
      unfold ptsToU64
      change _ ⊢ |==> (ptsToUninit (ab 0 + 464#64) (leBytes64 devWord).length ∗ _)
      sep_frame
    have h784_368 : ptsToU64 (ab 0 + 784#64) .full 4#64 ∗ ptsToU64 (ab 0 + 792#64) .full strPtr ∗
        ptsToU64 (ab 0 + 800#64) .full 3#64 ∗ ptsToUninit (ab 0 + 808#64) 344 ⊢
        |==> (ptsToUninit (ab 0 + 784#64) 320 ∗ ptsToUninit (ab 0 + 1104#64) 48) := by
      rw [show ptsToUninit (ab 0 + 784#64) 320 ∗ ptsToUninit (ab 0 + 1104#64) 48 = ptsToUninit (ab 0 + 784#64) 368 by
            rw [AtomSep.ptsToUninit_add (addr := ab 0 + 784#64) (m := 320) (n := 48) (by decide),
                show (ab 0 + 784#64) + 320#64 = ab 0 + 1104#64 by bv_omega],
          AtomSep.ptsToUninit_add (addr := ab 0 + 784#64) (m := 8) (n := 360) (by decide),
          show (ab 0 + 784#64) + 8#64 = ab 0 + 792#64 by bv_omega,
          AtomSep.ptsToUninit_add (addr := ab 0 + 792#64) (m := 8) (n := 352) (by decide),
          show (ab 0 + 792#64) + 8#64 = ab 0 + 800#64 by bv_omega,
          AtomSep.ptsToUninit_add (addr := ab 0 + 800#64) (m := 8) (n := 344) (by decide),
          show (ab 0 + 800#64) + 8#64 = ab 0 + 808#64 by bv_omega]
      unfold ptsToU64
      change _ ⊢ |==> (ptsToUninit (ab 0 + 784#64) (leBytes64 4#64).length ∗
        ptsToUninit (ab 0 + 792#64) (leBytes64 strPtr).length ∗
        ptsToUninit (ab 0 + 800#64) (leBytes64 3#64).length ∗
        ptsToUninit (ab 0 + 808#64) 344)
      sep_frame
    have hStrUn : ptsToU64 strPtr .full p0.1 ∗ ptsToU64 (strPtr + 8#64) .full 6#64 ∗
        ptsToU64 (strPtr + 16#64) .full p1.1 ∗ ptsToU64 (strPtr + 24#64) .full (BitVec.ofNat 64 (bytesOfString addrStr).length) ∗
        ptsToU64 (strPtr + 32#64) .full p2.1 ∗ ptsToU64 (strPtr + 40#64) .full (BitVec.ofNat 64 p2.2.length) ∗
        ptsToUninit (strPtr + 48#64) 16 ⊢ |==> ptsToUninit strPtr 64 := by
      rw [AtomSep.ptsToUninit_add (addr := strPtr) (m := 8) (n := 56) (by decide),
          AtomSep.ptsToUninit_add (addr := strPtr + 8#64) (m := 8) (n := 48) (by decide),
          show (strPtr + 8#64) + 8#64 = strPtr + 16#64 by bv_omega,
          AtomSep.ptsToUninit_add (addr := strPtr + 16#64) (m := 8) (n := 40) (by decide),
          show (strPtr + 16#64) + 8#64 = strPtr + 24#64 by bv_omega,
          AtomSep.ptsToUninit_add (addr := strPtr + 24#64) (m := 8) (n := 32) (by decide),
          show (strPtr + 24#64) + 8#64 = strPtr + 32#64 by bv_omega,
          AtomSep.ptsToUninit_add (addr := strPtr + 32#64) (m := 8) (n := 24) (by decide),
          show (strPtr + 32#64) + 8#64 = strPtr + 40#64 by bv_omega,
          AtomSep.ptsToUninit_add (addr := strPtr + 40#64) (m := 8) (n := 16) (by decide),
          show (strPtr + 40#64) + 8#64 = strPtr + 48#64 by bv_omega]
      unfold ptsToU64
      change _ ⊢ |==> (ptsToUninit strPtr (leBytes64 p0.1).length ∗
        ptsToUninit (strPtr + 8#64) (leBytes64 6#64).length ∗
        ptsToUninit (strPtr + 16#64) (leBytes64 p1.1).length ∗
        ptsToUninit (strPtr + 24#64) (leBytes64 (BitVec.ofNat 64 (bytesOfString addrStr).length)).length ∗
        ptsToUninit (strPtr + 32#64) (leBytes64 p2.1).length ∗
        ptsToUninit (strPtr + 40#64) (leBytes64 (BitVec.ofNat 64 p2.2.length)).length ∗
        ptsToUninit (strPtr + 48#64) 16)
      sep_frame
    have hCbUn : MainCstrBufOwn m.Block cstrBufPtr [p0, p1, p2] ⊢
        |==> (ptsToUninit cstrBufPtr 48 ∗ m.Block cstrBufPtr 48) := by
      unfold MainCstrBufOwn; simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      refine pure_sepConj_elim_left fun _ => ?_
      change ptsTo cstrBufPtr .full (sliceDescsBytes [p0, p1, p2]) ∗ m.Block cstrBufPtr 48 ⊢
        |==> (ptsToUninit cstrBufPtr (sliceDescsBytes [p0, p1, p2]).length ∗ m.Block cstrBufPtr 48)
      sep_frame
    refine Entails.trans (by sep_perm : _ ⊢
      (AtomSep.ptsToU32 p0.1 .discarded 0x6779656b#32 ∗ AtomSep.ptsToU16 (p0.1 + 4#64) .discarded 0x6e65#16 ∗
       ptsTo p1.1 .discarded (bytesOfString addrStr) ∗ ptsTo p2.1 .discarded p2.2) ∗
      (ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 56) ∗
      (ptsToU64 (ab 0 + 440#64) .full (BitVec.ofNat 64 nameCap) ∗
       ptsToU64 (ab 0 + 448#64) .full namePtr ∗ ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 meName.length)) ∗
      (ptsToU64 (ab 0 + 464#64) .full devWord ∗ ptsToUninit (ab 0 + 472#64) 312) ∗
      (ptsToU64 (ab 0 + 784#64) .full 4#64 ∗ ptsToU64 (ab 0 + 792#64) .full strPtr ∗
       ptsToU64 (ab 0 + 800#64) .full 3#64 ∗ ptsToUninit (ab 0 + 808#64) 344) ∗
      (ptsToU64 strPtr .full p0.1 ∗ ptsToU64 (strPtr + 8#64) .full 6#64 ∗
       ptsToU64 (strPtr + 16#64) .full p1.1 ∗ ptsToU64 (strPtr + 24#64) .full (BitVec.ofNat 64 (bytesOfString addrStr).length) ∗
       ptsToU64 (strPtr + 32#64) .full p2.1 ∗ ptsToU64 (strPtr + 40#64) .full (BitVec.ofNat 64 p2.2.length) ∗
       ptsToUninit (strPtr + 48#64) 16) ∗
      MainCstrBufOwn m.Block cstrBufPtr [p0, p1, p2] ∗ _) ?_
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans (sepConj_mono h0_64 (sepConj_mono h440_24 (sepConj_mono h464_320
      (sepConj_mono h784_368 (sepConj_mono hStrUn (sepConj_mono hCbUn Entails.rfl)))))) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (AtomSep.bupd_frame_r _ _)))))) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (AtomSep.bupd_sepConj _ _))))) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (AtomSep.bupd_sepConj _ _)))) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (AtomSep.bupd_sepConj _ _))) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (AtomSep.bupd_sepConj _ _)) ?_
    refine Entails.trans (AtomSep.bupd_sepConj _ _) ?_
    refine kgBlk_bupd_elim (blkId := 78) (by decide) ?_
    exact Entails.trans (by sep_perm)
      (hCont cstrBufPtr strPtr namePtr devWord (BitVec.ofNat 64 p2.2.length) nameCap pa3 sa3 hpa3_ge hsa3_ge hcb_nz hstr_nz htr)

/-! ## 5. Keygen Post-Parse Setup (`b78 -> b79 -> b80 -> b81 -> b83..b85 -> b96 -> b97` up to `cli::run`) -/

private theorem ptsToUninit_split_stores_open (p : BitVec 64) :
    ptsToUninit p 320 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 8 ∗
       ptsToUninit (p + 48#64) 8 ∗ ptsToUninit (p + 56#64) 8 ∗ ptsToUninit (p + 64#64) 8 ∗
       ptsToUninit (p + 72#64) 16 ∗ ptsToUninit (p + 88#64) 8 ∗ ptsToUninit (p + 96#64) 8 ∗
       ptsToUninit (p + 104#64) 8 ∗ ptsToUninit (p + 112#64) 16 ∗ ptsToUninit (p + 128#64) 8 ∗
       ptsToUninit (p + 136#64) 8 ∗ ptsToUninit (p + 144#64) 8 ∗ ptsToUninit (p + 152#64) 16 ∗
       ptsToUninit (p + 168#64) 8 ∗ ptsToUninit (p + 176#64) 8 ∗ ptsToUninit (p + 184#64) 8 ∗
       ptsToUninit (p + 192#64) 16 ∗ ptsToUninit (p + 208#64) 8 ∗ ptsToUninit (p + 216#64) 8 ∗
       ptsToUninit (p + 224#64) 8 ∗ ptsToUninit (p + 232#64) 16 ∗ ptsToUninit (p + 248#64) 8 ∗
       ptsToUninit (p + 256#64) 8 ∗ ptsToUninit (p + 264#64) 8 ∗ ptsToUninit (p + 272#64) 16 ∗
       ptsToUninit (p + 288#64) 8 ∗ ptsToUninit (p + 296#64) 8 ∗ ptsToUninit (p + 304#64) 8 ∗
       ptsToUninit (p + 312#64) 8) := by
  rw [AtomSep.ptsToUninit_add (addr := p) (m := 8) (n := 312) (by decide),
      AtomSep.ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 304) (by decide),
      show (p + 8#64) + 8#64 = p + 16#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 296) (by decide),
      show (p + 16#64) + 8#64 = p + 24#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 24#64) (m := 8) (n := 288) (by decide),
      show (p + 24#64) + 8#64 = p + 32#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 32#64) (m := 8) (n := 280) (by decide),
      show (p + 32#64) + 8#64 = p + 40#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 40#64) (m := 8) (n := 272) (by decide),
      show (p + 40#64) + 8#64 = p + 48#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 48#64) (m := 8) (n := 264) (by decide),
      show (p + 48#64) + 8#64 = p + 56#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 56#64) (m := 8) (n := 256) (by decide),
      show (p + 56#64) + 8#64 = p + 64#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 64#64) (m := 8) (n := 248) (by decide),
      show (p + 64#64) + 8#64 = p + 72#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 72#64) (m := 16) (n := 232) (by decide),
      show (p + 72#64) + 16#64 = p + 88#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 88#64) (m := 8) (n := 224) (by decide),
      show (p + 88#64) + 8#64 = p + 96#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 96#64) (m := 8) (n := 216) (by decide),
      show (p + 96#64) + 8#64 = p + 104#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 104#64) (m := 8) (n := 208) (by decide),
      show (p + 104#64) + 8#64 = p + 112#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 112#64) (m := 16) (n := 192) (by decide),
      show (p + 112#64) + 16#64 = p + 128#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 128#64) (m := 8) (n := 184) (by decide),
      show (p + 128#64) + 8#64 = p + 136#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 136#64) (m := 8) (n := 176) (by decide),
      show (p + 136#64) + 8#64 = p + 144#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 144#64) (m := 8) (n := 168) (by decide),
      show (p + 144#64) + 8#64 = p + 152#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 152#64) (m := 16) (n := 152) (by decide),
      show (p + 152#64) + 16#64 = p + 168#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 168#64) (m := 8) (n := 144) (by decide),
      show (p + 168#64) + 8#64 = p + 176#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 176#64) (m := 8) (n := 136) (by decide),
      show (p + 176#64) + 8#64 = p + 184#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 184#64) (m := 8) (n := 128) (by decide),
      show (p + 184#64) + 8#64 = p + 192#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 192#64) (m := 16) (n := 112) (by decide),
      show (p + 192#64) + 16#64 = p + 208#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 208#64) (m := 8) (n := 104) (by decide),
      show (p + 208#64) + 8#64 = p + 216#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 216#64) (m := 8) (n := 96) (by decide),
      show (p + 216#64) + 8#64 = p + 224#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 224#64) (m := 8) (n := 88) (by decide),
      show (p + 224#64) + 8#64 = p + 232#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 232#64) (m := 16) (n := 72) (by decide),
      show (p + 232#64) + 16#64 = p + 248#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 248#64) (m := 8) (n := 64) (by decide),
      show (p + 248#64) + 8#64 = p + 256#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 256#64) (m := 8) (n := 56) (by decide),
      show (p + 256#64) + 8#64 = p + 264#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 264#64) (m := 8) (n := 48) (by decide),
      show (p + 264#64) + 8#64 = p + 272#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 272#64) (m := 16) (n := 32) (by decide),
      show (p + 272#64) + 16#64 = p + 288#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 288#64) (m := 8) (n := 24) (by decide),
      show (p + 288#64) + 8#64 = p + 296#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 296#64) (m := 8) (n := 16) (by decide),
      show (p + 296#64) + 8#64 = p + 304#64 by bv_omega,
      AtomSep.ptsToUninit_add (addr := p + 304#64) (m := 8) (n := 8) (by decide),
      show (p + 304#64) + 8#64 = p + 312#64 by bv_omega]

/-- `b78 -> b79 -> b80 -> b81 -> b83 -> b84 -> b85 -> b96 -> b97` up to `call 28 6` (`cli::run`)
for `Call::Keygen`, aligned to `v0.92.0` `FsTree` (`0` legacy `sym_*`). -/
theorem main_postparse_keygen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {tp : BitVec 64} {Q : List Val → SepProp}
    (hCalls : KeygenMainCalls m P ext)
    (cstrBufPtr strPtr namePtr devWord x26 : BitVec 64)
    (nameCap pa0 sa0 : Nat)
    (meName : List (BitVec 8)) (meDev : BitVec 8) (n : BitVec 32)
    (tree : FsTree) (rawCoins? : Option (List (BitVec 8))) (remP : SepProp)
    (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64) (hab8 : (ab 0).toNat % 8 = 0)
    (hstr_nz : strPtr ≠ 0#64) (htr : devWord.truncate 8 = meDev)
    (hCoinsPathBnd : (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id).toNat + 5 ≤ 2 ^ 64)
    (hCoinsValid : CoinsTreeValid tree rawCoins?)
    (hCoinsCap : (rawCoins?.getD []).length ≤ FILE_CAP)
    (hIoPa : IO_CALL_PHYS ≤ pa0) (hIoSa : IO_CALL_SLOTS ≤ sa0)
    (hCont : ∀ (pa1 sa1 : Nat) (coinsPtr v27 : BitVec 64),
      pa0 - IO_CALL_PHYS ≤ pa1 → sa0 - IO_CALL_SLOTS ≤ sa1 →
      (CliCallOwn m.Block (ab 0 + 120#64) .full (.keygen meName meDev n) ∗
       StoresOwn pl m.Block (ab 0 + 784#64) .full {} ∗
       CoinsState pl .discarded coinsPtr (rawCoins?.getD []) ∗
       Cst16Ro pl ∗
       ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes ∗
       openatCap ∗ fsTreeOwn .full tree ∗
       ptsToUninit (ab 0) 56 ∗
       ptsToU64 (ab 0 + 56#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 meName.length) ∗
       ptsToU64 (ab 0 + 72#64) .full devWord ∗
       ptsToU64 (ab 0 + 80#64) .full 1#64 ∗
       ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 nameCap) ∗
       ptsTo (ab 0 + 96#64) .full (leBytes128 0x00000000000000010000000000000000#128) ∗
       ptsToU64 (ab 0 + 112#64) .full 0#64 ∗
       ptsToUninit (ab 0 + 176#64) 264 ∗
       ptsToUninit (ab 0 + 440#64) 344 ∗
       ptsToUninit (ab 0 + 1104#64) 48 ∗
       ptsToUninit cstrBufPtr 48 ∗ m.Block cstrBufPtr 48 ∗
       m.Heap pa1 sa1 ∗ remP) ⊢
      kgAtCliRun onExit P ext ab tp Q cstrBufPtr v27) :
    (VecHeapOwn m.Block nameCap namePtr meName ∗
     CoinsGlobalsOwn pl 1#64 0 ∗
     Cst16Ro pl ∗
     ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes ∗
     openatCap ∗ fsTreeOwn .full tree ∗
     ptsToUninit (ab 0) 64 ∗
     ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 meName.length) ∗
     ptsToU64 (ab 0 + 72#64) .full devWord ∗
     ptsToUninit (ab 0 + 80#64) 8 ∗
     ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 nameCap) ∗
     ptsToUninit (ab 0 + 96#64) 24 ∗
     ptsToUninit (ab 0 + 120#64) 320 ∗
     ptsToUninit (ab 0 + 440#64) 24 ∗
     ptsToUninit (ab 0 + 464#64) 320 ∗
     ptsToUninit (ab 0 + 784#64) 320 ∗
     ptsToUninit (ab 0 + 1104#64) 48 ∗
     ptsToUninit strPtr 64 ∗ m.Block strPtr 64 ∗
     ptsToUninit cstrBufPtr 48 ∗ m.Block cstrBufPtr 48 ∗
     m.Heap pa0 sa0 ∗ remP) ⊢
    kgBlk onExit P ext ab tp Q 78
      [.int .w64 strPtr, .int .w64 namePtr, .int .w64 3#64, .int .w64 (ab 0 + 1152#64),
       .int .w64 (n.zeroExtend 64), .int .w64 cstrBufPtr, .int .w64 x26, .int .w64 4#64,
       .int .w64 speTagBaseWord, .int .w64 0#64] := by
  have hBnd : ∀ off sz : Nat, 1 ≤ sz → off + sz ≤ 1152 → (ab 0 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 :=
    fun off sz hsz hle => by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (ab 0).toNat + off < 2 ^ 64)]; omega
  have hMod8 : ∀ off : Nat, off < 1152 → off % 8 = 0 → (ab 0 + BitVec.ofNat 64 off).toNat % 8 = 0 :=
    fun off hlt hm => by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (ab 0).toNat + off < 2 ^ 64)]; omega
  have hNz : ∀ off : Nat, 1 ≤ off → off < 1152 → ab 0 + BitVec.ofNat 64 off ≠ 0#64 :=
    fun off h1 hlt h0 => by
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (ab 0).toNat + off < 2 ^ 64), BitVec.toNat_zero] at this; omega
  have hProgSym : ∀ s : SymId,
      (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o)).symAddr ext s =
      ext.symAddr s := fun _ => rfl
  -- b78 -> b79 (dealloc `strPtr`, `64` bytes)
  dsimp only [kgBlk, speTagBaseWord]
  prog_enter; prog_steps_block
  prog_enter; prog_steps_block
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 hCalls.fns_none.2.2.2.2.2.1
    (hCalls.call_dealloc strPtr 64 pa0 sa0)
    (xs := [strPtr, 64#64, 8#64]) (F := _) rfl rfl
    (Entails.trans (by sep_perm) (sepConj_mono (pure_sepConj_intro_left ⟨rfl, hstr_nz⟩ Entails.rfl) Entails.rfl)) ?_
  prog_steps_block
  -- b80 -> b81 (tag `speTagBaseWord`: skip `read_stdin`, write empty stdin Vec at `ab 0 + 96/80/112`)
  have h96_split : ptsToUninit (ab 0 + 96#64) 24 =
      (ptsToUninit (ab 0 + 96#64) 16 ∗ ptsToUninit (ab 0 + 112#64) 8) := by
    rw [AtomSep.ptsToUninit_add (addr := ab 0 + 96#64) (m := 16) (n := 8) (by decide),
        show (ab 0 + 96#64) + 16#64 = ab 0 + 112#64 by bv_omega]
  rw [h96_split]
  prog_branch_false
  prog_enter; prog_steps_block
  -- b83: `read_file("coins")`
  prog_enter; prog_steps_block
  rw [hProgSym 11, hCalls.sym_11]
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_sret hCalls.fns_none.2.2.2.2.2.2
    (hCalls.call_readFileCoins (ab 0 + 440#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id)
      .full tree rawCoins? pa0 sa0)
    (xs := [pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id, 5#64])
    (sretPtr := ab 0 + 440#64) (F := _) rfl rfl
    (Entails.trans (by sep_perm)
      (sepConj_mono (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hNz 440 (by decide) (by decide),
        hMod8 440 (by decide) (by decide), hBnd 440 24 (by decide) (by decide),
        hCoinsPathBnd, hCoinsValid, hIoPa, hIoSa⟩ Entails.rfl) Entails.rfl)) ?_
  unfold CoinsSretPost; simp only [hCoinsCap, ↓reduceIte]
  simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  apply sepExists_elim; intro cCap; apply sepExists_elim; intro cPtr
  apply sepExists_elim; intro pa1; apply sepExists_elim; intro sa1
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜cCap ≤ FILE_CAP ∧ pa0 - IO_CALL_PHYS ≤ pa1 ∧ sa0 - IO_CALL_SLOTS ≤ sa1⌝ ∗ _)
    (pure_sepConj_elim_left fun ⟨hcCapLe, hpa1, hsa1⟩ => ?_)
  have hcCap63 : cCap < 2 ^ 63 := by dsimp [FILE_CAP] at hcCapLe; omega
  rw [show (ab 0 + 440#64) + 8#64 = ab 0 + 448#64 by bv_omega,
      show (ab 0 + 440#64) + 16#64 = ab 0 + 456#64 by bv_omega]
  -- b83 check `cCap + 1 != 0` -> b84 check `0 + 1 != 0` -> b85 (store `NEXT`/`LEFT` globals) -> b96
  prog_steps_block
  rw [beq_eq_false_iff_ne.mpr (ofNat_add_one_ne_zero hcCap63),
      ite_eq_right_iff.mpr (fun h => False.elim (Bool.false_ne_true h))]
  prog_enter; prog_steps_block
  unfold CoinsGlobalsOwn
  conv_lhs => rw [← hCalls.sym_13, ← hCalls.sym_14]
  prog_enter; prog_steps_block
  conv_lhs => rw [hCalls.sym_13, hCalls.sym_14]
  -- Leak `RustVecU8Buf` into persistent `CoinsState` + forget `ab 0 + 440..464` to uninit via `kgBlk_bupd_elim` at `b96`
  have h440_join : ptsToU64 (ab 0 + 440#64) .full (BitVec.ofNat 64 cCap) ∗
      ptsToU64 (ab 0 + 448#64) .full cPtr ∗
      ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 (rawCoins?.getD []).length) ∗
      ptsToUninit (ab 0 + 464#64) 320 ⊢ |==> ptsToUninit (ab 0 + 440#64) 344 := by
    rw [AtomSep.ptsToUninit_add (addr := ab 0 + 440#64) (m := 8) (n := 336) (by decide),
        show (ab 0 + 440#64) + 8#64 = ab 0 + 448#64 by bv_omega,
        AtomSep.ptsToUninit_add (addr := ab 0 + 448#64) (m := 8) (n := 328) (by decide),
        show (ab 0 + 448#64) + 8#64 = ab 0 + 456#64 by bv_omega,
        AtomSep.ptsToUninit_add (addr := ab 0 + 456#64) (m := 8) (n := 320) (by decide),
        show (ab 0 + 456#64) + 8#64 = ab 0 + 464#64 by bv_omega]
    unfold ptsToU64
    change _ ⊢ |==> (ptsToUninit (ab 0 + 440#64) (leBytes64 (BitVec.ofNat 64 cCap)).length ∗
      ptsToUninit (ab 0 + 448#64) (leBytes64 cPtr).length ∗
      ptsToUninit (ab 0 + 456#64) (leBytes64 (BitVec.ofNat 64 (rawCoins?.getD []).length)).length ∗
      ptsToUninit (ab 0 + 464#64) 320)
    sep_frame
  have hCoinsState :
      ptsToU64 (pl.atomAddr nextGlobalAtom.id) .full cPtr ∗
      ptsToU64 (pl.atomAddr leftGlobalAtom.id) .full (BitVec.ofNat 64 (rawCoins?.getD []).length) ∗
      RustVecU8Buf m.Block cCap cPtr (rawCoins?.getD []) ⊢
      |==> CoinsState pl .discarded cPtr (rawCoins?.getD []) :=
    Entails.trans (by unfold CoinsGlobalsOwn; sep_perm) (rustVecU8Buf_leak_persist pl m.Block hcCap63)
  have h0_split : ptsToUninit (ab 0) 64 = (ptsToUninit (ab 0) 56 ∗ ptsToUninit (ab 0 + 56#64) 8) := by
    rw [AtomSep.ptsToUninit_add (addr := ab 0) (m := 56) (n := 8) (by decide)]
  have h120_split : ptsToUninit (ab 0 + 120#64) 320 =
      (ptsToUninit (ab 0 + 120#64) 8 ∗ ptsToUninit (ab 0 + 128#64) 8 ∗ ptsToUninit (ab 0 + 136#64) 8 ∗
       ptsToUninit (ab 0 + 144#64) 8 ∗ ptsToUninit (ab 0 + 152#64) 8 ∗ ptsToUninit (ab 0 + 160#64) 8 ∗
       ptsToUninit (ab 0 + 168#64) 8 ∗ ptsToUninit (ab 0 + 176#64) 264) := by
    rw [AtomSep.ptsToUninit_add (addr := ab 0 + 120#64) (m := 8) (n := 312) (by decide),
        show (ab 0 + 120#64) + 8#64 = ab 0 + 128#64 by bv_omega,
        AtomSep.ptsToUninit_add (addr := ab 0 + 128#64) (m := 8) (n := 304) (by decide),
        show (ab 0 + 128#64) + 8#64 = ab 0 + 136#64 by bv_omega,
        AtomSep.ptsToUninit_add (addr := ab 0 + 136#64) (m := 8) (n := 296) (by decide),
        show (ab 0 + 136#64) + 8#64 = ab 0 + 144#64 by bv_omega,
        AtomSep.ptsToUninit_add (addr := ab 0 + 144#64) (m := 8) (n := 288) (by decide),
        show (ab 0 + 144#64) + 8#64 = ab 0 + 152#64 by bv_omega,
        AtomSep.ptsToUninit_add (addr := ab 0 + 152#64) (m := 8) (n := 280) (by decide),
        show (ab 0 + 152#64) + 8#64 = ab 0 + 160#64 by bv_omega,
        AtomSep.ptsToUninit_add (addr := ab 0 + 160#64) (m := 8) (n := 272) (by decide),
        show (ab 0 + 160#64) + 8#64 = ab 0 + 168#64 by bv_omega,
        AtomSep.ptsToUninit_add (addr := ab 0 + 168#64) (m := 8) (n := 264) (by decide),
        show (ab 0 + 168#64) + 8#64 = ab 0 + 176#64 by bv_omega]
  have hc40 : cst16_off40Atom.bytes = leBytes128 (word128OfBytesLE cst16_off40Atom.bytes 0) := by decide
  have hc50 : cst16_off50Atom.bytes = leBytes128 (word128OfBytesLE cst16_off50Atom.bytes 0) := by decide
  have hc60 : cst16_off60Atom.bytes = leBytes128 (word128OfBytesLE cst16_off60Atom.bytes 0) := by decide
  have hc70 : cst16_off70Atom.bytes = leBytes128 (word128OfBytesLE cst16_off70Atom.bytes 0) := by decide
  have hc80 : cst16_off80Atom.bytes = leBytes128 (word128OfBytesLE cst16_off80Atom.bytes 0) := by decide
  have hc90 : cst16_off90Atom.bytes = leBytes128 (word128OfBytesLE cst16_off90Atom.bytes 0) := by decide
  -- Step `b96` purely, then eliminate `|==>` (`hCoinsState` + `h440_join`) at `b97` entry, then step `b97` to `.call 28 6`
  prog_branch_true
  rw [h0_split, h120_split, ptsToUninit_split_stores_open (ab 0 + 784#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  unfold Cst16Ro
  rw [hc40, hc50, hc60, hc70, hc80, hc90]
  prog_enter
  conv_lhs => rw [← hCalls.sym_16, ← hCalls.sym_15, ← hCalls.sym_20, ← hCalls.sym_19, ← hCalls.sym_24, ← hCalls.sym_22]
  prog_steps_block
  change _ ⊢ kgBlk onExit P ext ab tp Q 97 _
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 (pl.atomAddr nextGlobalAtom.id) .full cPtr ∗
     ptsToU64 (pl.atomAddr leftGlobalAtom.id) .full (BitVec.ofNat 64 (rawCoins?.getD []).length) ∗
     RustVecU8Buf m.Block cCap cPtr (rawCoins?.getD [])) ∗
    (ptsToU64 (ab 0 + 440#64) .full (BitVec.ofNat 64 cCap) ∗
     ptsToU64 (ab 0 + 448#64) .full cPtr ∗
     ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 (rawCoins?.getD []).length) ∗
     ptsToUninit (ab 0 + 464#64) 320) ∗ _) ?_
  refine Entails.trans (sepConj_mono hCoinsState (sepConj_mono h440_join Entails.rfl)) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (AtomSep.bupd_frame_r _ _)) ?_
  refine Entails.trans (AtomSep.bupd_sepConj _ _) ?_
  refine kgBlk_bupd_elim (blkId := 97) (by decide) ?_
  dsimp only [kgBlk]
  prog_enter; prog_steps_block
  conv_lhs =>
    rw [hProgSym 17, hProgSym 18, hProgSym 21, hProgSym 23, hProgSym 25, hProgSym 26, hProgSym 27,
        hCalls.sym_17, hCalls.sym_18, hCalls.sym_21, hCalls.sym_23, hCalls.sym_25, hCalls.sym_26, hCalls.sym_27,
        hCalls.sym_16, hCalls.sym_15, hCalls.sym_20, hCalls.sym_19, hCalls.sym_24, hCalls.sym_22,
        ← hc40, ← hc50, ← hc60, ← hc70, ← hc80, ← hc90]
  have hPackCall :
      VecHeapOwn m.Block nameCap namePtr meName ∗
      ptsToU64 (ab 0 + 120#64) .full speTagBaseWord ∗
      ptsToU64 (ab 0 + 128#64) .full (BitVec.ofNat 64 nameCap) ∗
      ptsToU64 (ab 0 + 136#64) .full namePtr ∗
      ptsToU64 (ab 0 + 144#64) .full (BitVec.ofNat 64 meName.length) ∗
      ptsToU64 (ab 0 + 152#64) .full devWord ∗
      ptsToU64 (ab 0 + 160#64) .full (n.zeroExtend 64) ∗
      ptsToU64 (ab 0 + 168#64) .full x26 ⊢
      CliCallOwn m.Block (ab 0 + 120#64) .full (.keygen meName meDev n) :=
    pack_keygen_callOwn_at_78_u64 m.Block (ab 0) (hBnd 120 56 (by decide) (by decide)) htr
  have hPackStores :
      ptsToU64 (ab 0 + 784#64) .full 0#64 ∗ ptsToU64 (ab 0 + 792#64) .full 8#64 ∗
      ptsToU64 (ab 0 + 800#64) .full 0#64 ∗ ptsToU64 (ab 0 + 808#64) .full 1#64 ∗
      ptsToU64 (ab 0 + 816#64) .full 0#64 ∗ ptsToU64 (ab 0 + 824#64) .full 0#64 ∗
      ptsToU64 (ab 0 + 832#64) .full 8#64 ∗ ptsToU64 (ab 0 + 840#64) .full 0#64 ∗
      ptsToU64 (ab 0 + 848#64) .full (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) ∗
      ptsTo (ab 0 + 856#64) .full (leBytes128 (word128OfBytesLE cst16_off40Atom.bytes 0)) ∗
      ptsToU64 (ab 0 + 872#64) .full 8#64 ∗ ptsToU64 (ab 0 + 880#64) .full 0#64 ∗
      ptsToU64 (ab 0 + 888#64) .full (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) ∗
      ptsTo (ab 0 + 896#64) .full (leBytes128 (word128OfBytesLE cst16_off50Atom.bytes 0)) ∗
      ptsToU64 (ab 0 + 912#64) .full 8#64 ∗ ptsToU64 (ab 0 + 920#64) .full 0#64 ∗
      ptsToU64 (ab 0 + 928#64) .full (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) ∗
      ptsTo (ab 0 + 936#64) .full (leBytes128 (word128OfBytesLE cst16_off60Atom.bytes 0)) ∗
      ptsToU64 (ab 0 + 952#64) .full 8#64 ∗ ptsToU64 (ab 0 + 960#64) .full 0#64 ∗
      ptsToU64 (ab 0 + 968#64) .full (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) ∗
      ptsTo (ab 0 + 976#64) .full (leBytes128 (word128OfBytesLE cst16_off70Atom.bytes 0)) ∗
      ptsToU64 (ab 0 + 992#64) .full 8#64 ∗ ptsToU64 (ab 0 + 1000#64) .full 0#64 ∗
      ptsToU64 (ab 0 + 1008#64) .full (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) ∗
      ptsTo (ab 0 + 1016#64) .full (leBytes128 (word128OfBytesLE cst16_off80Atom.bytes 0)) ∗
      ptsToU64 (ab 0 + 1032#64) .full 8#64 ∗ ptsToU64 (ab 0 + 1040#64) .full 0#64 ∗
      ptsToU64 (ab 0 + 1048#64) .full (pl.atomAddr cst8Atom.id) ∗
      ptsTo (ab 0 + 1056#64) .full (leBytes128 (word128OfBytesLE cst16_off90Atom.bytes 0)) ∗
      ptsToU64 (ab 0 + 1072#64) .full 8#64 ∗ ptsToU64 (ab 0 + 1080#64) .full 0#64 ∗
      ptsToU64 (ab 0 + 1088#64) .full (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) ∗
      ptsToU64 (ab 0 + 1096#64) .full 6#64 ⊢ StoresOwn pl m.Block (ab 0 + 784#64) .full {} :=
    pack_empty_stores_at_310 pl m.Block (hBnd 784 320 (by decide) (by decide))
  rw [← hc40, ← hc50, ← hc60, ← hc70, ← hc80, ← hc90] at hPackStores
  have hDec1 : ProofLib.V4.Val.decodeLE .w64 (List.take 8 (List.drop 0 (leBytes64 1#64))) =
      Val.int .w64 1#64 := by decide
  rw [hDec1, hProgSym 27]
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64, ProofLib.V4.Val.as128, speTagBaseWord]
  conv_lhs => rw [← hc90]
  refine Entails.trans (by dsimp only [ptsToU64, speTagBaseWord]; sep_perm : _ ⊢
    (VecHeapOwn m.Block nameCap namePtr meName ∗
     ptsToU64 (ab 0 + 120#64) .full speTagBaseWord ∗
     ptsToU64 (ab 0 + 128#64) .full (BitVec.ofNat 64 nameCap) ∗
     ptsToU64 (ab 0 + 136#64) .full namePtr ∗
     ptsToU64 (ab 0 + 144#64) .full (BitVec.ofNat 64 meName.length) ∗
     ptsToU64 (ab 0 + 152#64) .full devWord ∗
     ptsToU64 (ab 0 + 160#64) .full (n.zeroExtend 64) ∗
     ptsToU64 (ab 0 + 168#64) .full x26) ∗
    (ptsToU64 (ab 0 + 784#64) .full 0#64 ∗ ptsToU64 (ab 0 + 792#64) .full 8#64 ∗
     ptsToU64 (ab 0 + 800#64) .full 0#64 ∗ ptsToU64 (ab 0 + 808#64) .full 1#64 ∗
     ptsToU64 (ab 0 + 816#64) .full 0#64 ∗ ptsToU64 (ab 0 + 824#64) .full 0#64 ∗
     ptsToU64 (ab 0 + 832#64) .full 8#64 ∗ ptsToU64 (ab 0 + 840#64) .full 0#64 ∗
     ptsToU64 (ab 0 + 848#64) .full (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) ∗
     ptsTo (ab 0 + 856#64) .full cst16_off40Atom.bytes ∗
     ptsToU64 (ab 0 + 872#64) .full 8#64 ∗ ptsToU64 (ab 0 + 880#64) .full 0#64 ∗
     ptsToU64 (ab 0 + 888#64) .full (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) ∗
     ptsTo (ab 0 + 896#64) .full cst16_off50Atom.bytes ∗
     ptsToU64 (ab 0 + 912#64) .full 8#64 ∗ ptsToU64 (ab 0 + 920#64) .full 0#64 ∗
     ptsToU64 (ab 0 + 928#64) .full (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) ∗
     ptsTo (ab 0 + 936#64) .full cst16_off60Atom.bytes ∗
     ptsToU64 (ab 0 + 952#64) .full 8#64 ∗ ptsToU64 (ab 0 + 960#64) .full 0#64 ∗
     ptsToU64 (ab 0 + 968#64) .full (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) ∗
     ptsTo (ab 0 + 976#64) .full cst16_off70Atom.bytes ∗
     ptsToU64 (ab 0 + 992#64) .full 8#64 ∗ ptsToU64 (ab 0 + 1000#64) .full 0#64 ∗
     ptsToU64 (ab 0 + 1008#64) .full (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) ∗
     ptsTo (ab 0 + 1016#64) .full cst16_off80Atom.bytes ∗
     ptsToU64 (ab 0 + 1032#64) .full 8#64 ∗ ptsToU64 (ab 0 + 1040#64) .full 0#64 ∗
     ptsToU64 (ab 0 + 1048#64) .full (pl.atomAddr cst8Atom.id) ∗
     ptsTo (ab 0 + 1056#64) .full cst16_off90Atom.bytes ∗
     ptsToU64 (ab 0 + 1072#64) .full 8#64 ∗ ptsToU64 (ab 0 + 1080#64) .full 0#64 ∗
     ptsToU64 (ab 0 + 1088#64) .full (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) ∗
     ptsToU64 (ab 0 + 1096#64) .full 6#64) ∗ _) ?_
  refine Entails.trans (sepConj_mono hPackCall (sepConj_mono hPackStores Entails.rfl)) ?_
  change _ ⊢ kgAtCliRun onExit P ext ab tp Q cstrBufPtr (ext.symAddr 27)
  exact Entails.trans (by unfold Cst16Ro; sep_perm) (hCont pa1 sa1 cPtr (ext.symAddr 27) hpa1 hsa1)

/-- End-to-end V5 `keygen` pipeline from `cliMain_l2` entry (`b0`) through `b97`'s `cli::run`
call site, composing `main_parse_keygen_ok` and `main_postparse_keygen_ok`. -/
theorem main_keygen_to_run_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {P : MidProg} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {tp : BitVec 64} {Q : List Val → SepProp}
    (hCalls : KeygenMainCalls m P ext)
    (argv0Ptr : BitVec 64)
    (addrStr countStr : String)
    (meName : List (BitVec 8)) (meDev : BitVec 8) (n : BitVec 32)
    (pairs : List (BitVec 64 × List (BitVec 8)))
    (tree : FsTree) (rawCoins? : Option (List (BitVec 8)))
    (physAvail slotsAvail : Nat) (remP : SepProp)
    (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64) (hab8 : (ab 0).toNat % 8 = 0)
    (hlen3 : pairs.length = 3)
    (h0_bs : (pairs[0]'(by omega)).2 = bytesOfString "keygen")
    (h1_bs : (pairs[1]'(by omega)).2 = bytesOfString addrStr)
    (h2_bs : (pairs[2]'(by omega)).2 = bytesOfString countStr)
    (hascii : ∀ a ∈ ["keygen", addrStr, countStr], PrintableAsciiArg a)
    (hfit : ArgvFitsInitialStack ["keygen", addrStr, countStr])
    (hargv_bnd : (argv0Ptr + 8#64).toNat + 24 ≤ 2 ^ 64)
    (haddr : parseCliAddress uuidTryParse (bytesOfString addrStr) = some (meName, meDev))
    (hcount : parseU32DecimalBytes (bytesOfString countStr) = some n)
    (hCoinsPathBnd : (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id).toNat + 5 ≤ 2 ^ 64)
    (hCoinsValid : CoinsTreeValid tree rawCoins?)
    (hCoinsCap : (rawCoins?.getD []).length ≤ FILE_CAP)
    (hphys : 4 * IO_STEP_PHYS + IO_CALL_PHYS ≤ physAvail)
    (hslots : 4 * IO_STEP_SLOTS + IO_CALL_SLOTS ≤ slotsAvail)
    (hCont : ∀ (cstrBufPtr devWord coinsPtr v27 : BitVec 64) (nameCap pa1 sa1 : Nat),
      physAvail - 3 * IO_STEP_PHYS - IO_CALL_PHYS ≤ pa1 →
      slotsAvail - 3 * IO_STEP_SLOTS - IO_CALL_SLOTS ≤ sa1 →
      cstrBufPtr ≠ 0#64 → devWord.truncate 8 = meDev →
      (CliCallOwn m.Block (ab 0 + 120#64) .full (.keygen meName meDev n) ∗
       StoresOwn pl m.Block (ab 0 + 784#64) .full {} ∗
       CoinsState pl .discarded coinsPtr (rawCoins?.getD []) ∗
       Cst16Ro pl ∗
       ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes ∗
       openatCap ∗ fsTreeOwn .full tree ∗
       ptsToUninit (ab 0) 56 ∗
       ptsToU64 (ab 0 + 56#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 meName.length) ∗
       ptsToU64 (ab 0 + 72#64) .full devWord ∗
       ptsToU64 (ab 0 + 80#64) .full 1#64 ∗
       ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 nameCap) ∗
       ptsTo (ab 0 + 96#64) .full (leBytes128 0x00000000000000010000000000000000#128) ∗
       ptsToU64 (ab 0 + 112#64) .full 0#64 ∗
       ptsToUninit (ab 0 + 176#64) 264 ∗
       ptsToUninit (ab 0 + 440#64) 344 ∗
       ptsToUninit (ab 0 + 1104#64) 48 ∗
       ptsToUninit cstrBufPtr 48 ∗ m.Block cstrBufPtr 48 ∗
       m.Heap pa1 sa1 ∗ remP) ⊢
      kgAtCliRun onExit P ext ab tp Q cstrBufPtr v27) :
    (CliArgvCstrsOwn (argv0Ptr + 8#64) pairs ∗
     CoinsGlobalsOwn pl 1#64 0 ∗
     Cst16Ro pl ∗
     ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes ∗
     openatCap ∗ fsTreeOwn .full tree ∗
     ptsToUninit (ab 0) 1152 ∗ m.Heap physAvail slotsAvail ∗ remP) ⊢
    kgBlk onExit P ext ab tp Q 0 [.int .w64 4#64, .int .w64 argv0Ptr] := by
  refine Entails.trans (by sep_perm)
    (main_parse_keygen_ok hCalls argv0Ptr addrStr countStr meName meDev n pairs physAvail slotsAvail
      (CoinsGlobalsOwn pl 1#64 0 ∗ Cst16Ro pl ∗
       ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes ∗
       openatCap ∗ fsTreeOwn .full tree ∗ remP)
      hab hab8 hlen3 h0_bs h1_bs h2_bs hascii hfit hargv_bnd haddr hcount (by omega) (by omega) ?_)
  intro cstrBufPtr strPtr namePtr devWord x26 nameCap pa1 sa1 hpa1 hsa1 hcb_nz hstr_nz htr
  refine Entails.trans (by sep_perm)
    (main_postparse_keygen_ok hCalls cstrBufPtr strPtr namePtr devWord x26 nameCap pa1 sa1
      meName meDev n tree rawCoins? remP hab hab8 hstr_nz htr hCoinsPathBnd hCoinsValid hCoinsCap
      (by omega) (by omega) ?_)
  intro pa2 sa2 coinsPtr v27 hpa2 hsa2
  exact hCont cstrBufPtr devWord coinsPtr v27 nameCap pa2 sa2 (by omega) (by omega) hcb_nz htr

end LibsignalBinary.Proofs.Cli.MainExecParseKeygen
