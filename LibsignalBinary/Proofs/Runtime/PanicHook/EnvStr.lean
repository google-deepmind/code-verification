/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.RustStd
public import GeneratedLean.PanicHookAtoms -- proof-setup: allow-public-import

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import GeneratedLean.VDec.PhV5StrchrnulDecomp
import GeneratedLean.VDec.PhV5CstrFromBytesDecomp
import GeneratedLean.VDec.PhV5GetBacktraceStyleDecomp

/-!
# ProofLib V5 Proofs for `PanicHook` Env & C-String Helpers (`Runtime.PanicHook.EnvStr`)
Placement-generic V5 proofs for `CStr::from_bytes_with_nul` (60i, Tier 1), Musl `__strchrnul`
(42i, Tier 1), and `std::panic::get_backtrace_style` (98i, Tier 0 `MidProg`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.PanicHook.EnvStr

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit emp)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded)
open VerifiedLibraries.RustStd (aarch64Cas1Spec)
open LibsignalBinary.Generated.PanicHook (
  strchrnulAtom rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nulAtom
  rNvNtCsiKaSbYLw9fL_3std5panic19get_backtrace_styleAtom rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom
  rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom
  lanon_1699e6c0cf99637dfdb5a66151c647f0_267Atom lanon_1699e6c0cf99637dfdb5a66151c647f0_74Atom)

/-! ## Public Contracts -/

/-- Null-terminated `"RUST_BACKTRACE\0"` (15 bytes). -/
@[expose] def rustBacktraceCStr15 : List (BitVec 8) :=
  [0x52#8, 0x55#8, 0x53#8, 0x54#8, 0x5f#8, 0x42#8, 0x41#8, 0x43#8, 0x4b#8, 0x54#8, 0x52#8, 0x41#8, 0x43#8, 0x45#8, 0x00#8]

/-- Contract for `CStr::from_bytes_with_nul(bufPtr, 15)` writing `Ok(&CStr)` `[0, bufPtr, 15]` to `x8`. -/
@[expose] def cstrFromBytes15Spec (bufPtr outPtr : BitVec 64) (dq : Dfrac) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = bufPtr ∧ rb.x1 = 15#64 ∧ rb.x8 = outPtr ∧ bufPtr.toNat + 15 ≤ 2 ^ 64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsTo bufPtr dq rustBacktraceCStr15 ∗ ptsToUninit outPtr 24
  post := fun _ _ => ptsTo bufPtr dq rustBacktraceCStr15 ∗ ptsToU64 outPtr .full 0#64 ∗ ptsTo (outPtr + 8#64) .full (leBytes64 bufPtr ++ leBytes64 15#64)
#derive_abi_frames cstrFromBytes15Spec

/-- Contract for Musl `__strchrnul(bufPtr, '=')` on `"RUST_BACKTRACE\0" ++ [padByte]`. -/
@[expose] def strchrnulRustBtSpec (bufPtr : BitVec 64) (dq : Dfrac) (padByte : BitVec 8) : AbiSpec where
  stackNeed := 32
  pre := fun rb => ⌜rb.x0 = bufPtr ∧ rb.x1 = 61#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsTo bufPtr dq (rustBacktraceCStr15 ++ [padByte])
  post := fun _ rb' => ⌜rb'.x0 = bufPtr + 14#64⌝ ∗ ptsTo bufPtr dq (rustBacktraceCStr15 ++ [padByte])
#derive_abi_frames strchrnulRustBtSpec

/-- Empty `environ`: `__environ` holds `envpPtr`, and `[envpPtr] = NULL`. -/
@[expose] def EmptyEnviron (pl : LinkPlacement) (dqPtr dqNull : Dfrac) (envpPtr : BitVec 64) : SepProp :=
  ⌜envpPtr.toNat % 8 = 0 ∧ envpPtr.toNat + 8 ≤ 2 ^ 64 ∧ (pl.symAddr "__environ").toNat % 8 = 0 ∧ (pl.symAddr "__environ").toNat + 8 ≤ 2 ^ 64⌝ ∗
  ptsToU64 (pl.symAddr "__environ") dqPtr envpPtr ∗ ptsToU64 envpPtr dqNull 0#64

/-- Shared LSE-atomics, Rust std env-lock, and `EmptyEnviron` state preserved by panic env lookups. -/
abbrev PanicEnvState (pl : LinkPlacement) (dqLse dqPtr dqNull : Dfrac) (lseFlag : BitVec 8) (envpPtr : BitVec 64) : SepProp :=
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  ptsToU32 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 112#64) .full 0#32 ∗
  ptsToU8 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 120#64) .full 0#8 ∗
  EmptyEnviron pl dqPtr dqNull envpPtr

/-- Contract for `std::sys::env::unix::getenv::{{closure}}` returning `None` (`-1`) under `EmptyEnviron`. -/
@[expose] def unixGetenvEmptySpec (pl : LinkPlacement) (bufPtr outPtr : BitVec 64)
    (dqBuf dqLse dqPtr dqNull : Dfrac) (padByte lseFlag : BitVec 8) (outBs : List (BitVec 8)) (envpPtr : BitVec 64) : AbiSpec where
  stackNeed := 128
  pre := fun rb =>
    ⌜rb.x1 = bufPtr ∧ rb.x8 = outPtr ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 16 ≤ 2 ^ 64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ outBs.length = 24⌝ ∗
    ptsTo bufPtr dqBuf (rustBacktraceCStr15 ++ [padByte]) ∗ ptsTo outPtr .full outBs ∗ PanicEnvState pl dqLse dqPtr dqNull lseFlag envpPtr
  post := fun _ _ =>
    ptsTo bufPtr dqBuf (rustBacktraceCStr15 ++ [padByte]) ∗ ptsTo outPtr .full (leBytes64 0xffffffffffffffff#64 ++ outBs.drop 8) ∗ PanicEnvState pl dqLse dqPtr dqNull lseFlag envpPtr
#derive_abi_frames unixGetenvEmptySpec

/-- Contract for `std::panic::get_backtrace_style()` under `EmptyEnviron` with `SHOULD_CAPTURE = 0`. -/
@[expose] def getBacktraceStyleSpec (pl : LinkPlacement) (dqLse dqPtr dqNull : Dfrac) (lseFlag : BitVec 8) (envpPtr : BitVec 64) : AbiSpec where
  stackNeed := 592
  pre := fun _ => ptsToU8 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom.id) .full 0#8 ∗ PanicEnvState pl dqLse dqPtr dqNull lseFlag envpPtr
  post := fun _ rb' => ⌜rb'.x0.truncate 32 = 2#32⌝ ∗ ptsToU8 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom.id) .full 3#8 ∗ PanicEnvState pl dqLse dqPtr dqNull lseFlag envpPtr
#derive_abi_frames getBacktraceStyleSpec

/-! ## Section 1: `CStr::from_bytes_with_nul` (Tier 1 `BufReaches`) -/

open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open GeneratedLean.VDec.PhV5CstrFromBytesDecomp (phCstrFromBytes_l2 phCstrFromBytes_cc phCstrFromBytes_ccTable phCstrFromBytes_lowerSound)
open GeneratedLean.VDec.PhV5StrchrnulDecomp (phStrchrnul_l2 phStrchrnul_cc phStrchrnul_ccTable phStrchrnul_lowerSound)
open GeneratedLean.VDec.PhV5GetBacktraceStyleDecomp (phGetBacktraceStyle_l2 phGetBacktraceStyle_cc phGetBacktraceStyle_ccTable phGetBacktraceStyle_hints phGetBacktraceStyle_lowerSoundWith)

private def rustBacktrace14 : List (BitVec 8) := rustBacktraceCStr15.take 14
private theorem rb15_bytes_ne : ∀ i : Fin 14, rustBacktraceCStr15[i.1] ≠ 0#8 ∧ rustBacktraceCStr15[i.1] ≠ 61#8 := by decide
private theorem ent_pure_sep {φ : Prop} {P Q : SepProp} (hφ : φ) (h : P ⊢ Q) : P ⊢ ⌜φ⌝ ∗ Q :=
  AtomSep.Entails.trans (by sep_perm : P ⊢ emp ∗ P) (AtomSep.sepConj_mono (AtomSep.pure_intro hφ) h)
private theorem ptsTo_merge {a1 a2 : BitVec 64} {bs1 bs2 : List (BitVec 8)} (ha : a2 = a1 + BitVec.ofNat 64 bs1.length) :
    ptsTo a1 .full bs1 ∗ ptsTo a2 .full bs2 ⊢ ptsTo a1 .full (bs1 ++ bs2) :=
  AtomSep.IPM.ptsTo_merge_at (L := arm64V4Arch.logic) ha

private def cstr15Inv (bufPtr outPtr : BitVec 64) (dq : Dfrac) (b : BlockId) (vs : List Val) (rs : RegEnv) (m : BufMem) (k : Nat) : Prop :=
  let v0 : List Val := [.int .w64 outPtr, .int .w64 bufPtr, .int .w64 15#64]
  rs = initRegs Mem2RegPlan.empty ∧
  m = [BufCell.init bufPtr dq rustBacktraceCStr15, BufCell.uninit outPtr 8, BufCell.uninit (outPtr + 8#64) 8, BufCell.uninit (outPtr + 16#64) 8] ∧
  match b with
  | 0 => vs = v0 ∧ 38 ≤ k | 1 => vs = v0 ∧ 37 ≤ k | 2 => vs = v0 ∧ 36 ≤ k | 23 => vs = v0 ∧ 1 ≤ k
  | 3 => ∃ idx ≤ 14, vs = [.int .w64 outPtr, .int .w64 bufPtr, .int .w64 15#64, .int .w64 (BitVec.ofNat 64 idx)] ∧ 2 * (14 - idx) + 4 ≤ k
  | 4 => ∃ idx < 14, vs = [.int .w64 outPtr, .int .w64 bufPtr, .int .w64 15#64, .int .w64 (BitVec.ofNat 64 idx)] ∧ 2 * (14 - idx) + 3 ≤ k
  | 22 => vs = [.int .w64 outPtr, .int .w64 bufPtr, .int .w64 15#64, .int .w64 14#64] ∧ 2 ≤ k
  | _ => False

private theorem cstr15_bufReaches (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (bufPtr outPtr : BitVec 64) (dq : Dfrac) :
    BufReaches (promoteFn phCstrFromBytes_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' => (∃ nrs, out = .ret [] nrs) ∧
        m' = [BufCell.init bufPtr dq rustBacktraceCStr15, BufCell.init outPtr .full (leBytes64 0#64),
              BufCell.init (outPtr + 8#64) .full (leBytes64 bufPtr), BufCell.init (outPtr + 16#64) .full (leBytes64 15#64)])
      phCstrFromBytes_l2.entry [.int .w64 outPtr, .int .w64 bufPtr, .int .w64 15#64] (initRegs Mem2RegPlan.empty)
      [BufCell.init bufPtr dq rustBacktraceCStr15, BufCell.uninit outPtr 8, BufCell.uninit (outPtr + 8#64) 8, BufCell.uninit (outPtr + 16#64) 8] := by
  have hLenB : rustBacktraceCStr15.length = 15 := rfl
  refine BufReaches.of_cfgTable_blocks [0, 1, 2, 3, 4, 22, 23] (cstr15Inv bufPtr outPtr dq) ?_ 0 (by decide) _ _ _ 38 ⟨rfl, rfl, rfl, Nat.le_refl _⟩
  v5_cfg_cases
  · rcases hInv with ⟨rfl, rfl, rfl, hk⟩; v5_vcgen_block; exact hJump 1 (by decide) _ _ _ (k - 1) (by omega) ⟨rfl, rfl, rfl, by omega⟩
  · rcases hInv with ⟨rfl, rfl, rfl, hk⟩; v5_vcgen_block; exact hJump 2 (by decide) _ _ _ (k - 1) (by omega) ⟨rfl, rfl, rfl, by omega⟩
  · rcases hInv with ⟨rfl, rfl, rfl, hk⟩; v5_vcgen_block; exact hJump 3 (by decide) _ _ _ (k - 1) (by omega) ⟨rfl, rfl, 0, by omega, rfl, by omega⟩
  · rcases hInv with ⟨rfl, rfl, idx, hIdxLe, rfl, hk⟩; v5_vcgen_block
    · by_cases hlt : idx < 14
      · exact False.elim ((rb15_bytes_ne ⟨idx, hlt⟩).1 (by bv_solve))
      · obtain rfl : idx = 14 := (by omega); exact hJump 22 (by decide) _ _ _ (k - 1) (by omega) ⟨rfl, rfl, rfl, by omega⟩
    · by_cases hlt : idx < 14
      · exact hJump 4 (by decide) _ _ _ (k - 1) (by omega) ⟨rfl, rfl, idx, hlt, rfl, by omega⟩
      · obtain rfl : idx = 14 := (by omega); rw [show rustBacktraceCStr15[14] = 0#8 from rfl] at hCond; exact Bool.noConfusion hCond
  · rcases hInv with ⟨rfl, rfl, idx, hIdxLt, rfl, hk⟩; v5_vcgen_block
    exact hJump 3 (by decide) _ _ _ (k - 1) (by omega) ⟨rfl, rfl, idx + 1, by omega, by simp [BitVec.ofNat_add], by omega⟩
  · rcases hInv with ⟨rfl, rfl, rfl, hk⟩; v5_vcgen_block; exact hJump 23 (by decide) _ _ _ (k - 1) (by omega) ⟨rfl, rfl, rfl, by omega⟩
  · rcases hInv with ⟨rfl, rfl, rfl, hk⟩; v5_vcgen; simp [Val.encodeLE]

/-- Placement-generic ProofLib V5 proof of `CStr::from_bytes_with_nul` on `"RUST_BACKTRACE\0"`. -/
theorem cstr_from_bytes_with_nul_15_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (bufPtr outPtr : BitVec 64) (dq : Dfrac)
    (hCode : ctx ⊢ CodeAtomLoaded rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nulAtom pl) :
    AbiCallOk onExit (pl.atomAddr rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nulAtom.id)
      ctx (cstrFromBytes15Spec bufPtr outPtr dq) := by
  let v4Spec : V4CallSpec SepProp := ⟨0, fun args => ⌜args = [.int .w64 outPtr, .int .w64 bufPtr, .int .w64 15#64] ∧ bufPtr.toNat + 15 ≤ 2 ^ 64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsTo bufPtr dq rustBacktraceCStr15 ∗ ptsToUninit outPtr 24,
    fun _ _ => ptsTo bufPtr dq rustBacktraceCStr15 ∗ ptsToU64 outPtr .full 0#64 ∗ ptsTo (outPtr + 8#64) .full (leBytes64 bufPtr ++ leBytes64 15#64)⟩
  refine abiCallOk_of_funcIR_buf_noTpidr_conseq (plan := Mem2RegPlan.empty) (checkMem2Reg_empty phCstrFromBytes_l2) rfl (Nat.le_refl 0)
    (phCstrFromBytes_lowerSound onExit pl ctx (Arm64EnvCtx.empty (fun _ => 0#64) phCstrFromBytes_ccTable) hCode
      (AtomSep.Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noRelocs rfl))) v4Spec ?_ (fun _ _ => AtomSep.Entails.refl _) ?_
  · intro rb; dsimp only [cstrFromBytes15Spec, v4Spec, readCallConvArgs, phCstrFromBytes_cc]
    exact AtomSep.pure_sepConj_elim_left fun ⟨hx0, hx1, hx8, hb, ha, ho⟩ =>
      ent_pure_sep ⟨by change [Val.int .w64 rb.x8, Val.int .w64 rb.x0, Val.int .w64 rb.x1] = _; rw [hx8, hx0, hx1], hb, ha, ho⟩ (AtomSep.Entails.refl _)
  · intro args ab; dsimp only [v4Spec]
    refine AtomSep.pure_sepConj_elim_left fun ⟨hargs, _, _, _⟩ => ?_; subst hargs
    refine bufWitness_intro (ab := ab) (F := emp) (cstr15_bufReaches _ ab bufPtr outPtr dq) ?_ ?_
    · dsimp only [interpBufMem, interpBufCell, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]
      rw [show (24 : Nat) = 8 + 16 from rfl, AtomSep.ptsToUninit_split outPtr 8 16 (by omega), show (16 : Nat) = 8 + 8 from rfl,
        AtomSep.ptsToUninit_split (outPtr + 8#64) 8 8 (by omega), show (outPtr + 8#64) + 8#64 = outPtr + 16#64 by bv_solve]; sep_perm
    · dsimp only [interpBufMem, interpBufCell, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep, ptsToU64]
      sep_apply (ptsTo_merge (a1 := outPtr + 8#64) (a2 := outPtr + 16#64) (bs1 := leBytes64 bufPtr) (bs2 := leBytes64 15#64)
        (by change outPtr + 16#64 = (outPtr + 8#64) + BitVec.ofNat 64 8; bv_solve)); sep_perm

/-! ## Section 2: Musl `__strchrnul` (Tier 1 `BufReaches`) -/

private theorem rb_swar_word1_nonzero (padByte : BitVec 8) :
    let w : BitVec 64 := AsmCore.word64OfBytesLE [0x4b#8, 0x54#8, 0x52#8, 0x41#8, 0x43#8, 0x45#8, 0x00#8, padByte] 0
    let kRep : BitVec 64 := 61#64 * 0x0101010101010101#64
    (((w + 0xfefefefefefefeff#64) &&& ~~~w ||| ((w ^^^ kRep) + 0xfefefefefefefeff#64) &&& ~~~(w ^^^ kRep)) &&& 0x8080808080808080#64 != 0#64) = true := by
  revert padByte; decide +kernel

private def strchrnulRbInv (bufPtr : BitVec 64) (dq : Dfrac) (padByte : BitVec 8) (b : BlockId) (vs : List Val) (rs : RegEnv) (m : BufMem) (k : Nat) : Prop :=
  let kRep : BitVec 64 := 61#64 * 0x0101010101010101#64
  rs = initRegs Mem2RegPlan.empty ∧ m = [BufCell.init bufPtr dq (rustBacktraceCStr15 ++ [padByte])] ∧
  match b with
  | 0 => vs = [.int .w64 bufPtr, .int .w64 61#64] ∧ 60 ≤ k
  | 3 => vs = [.int .w64 61#64, .int .w64 bufPtr] ∧ 59 ≤ k | 7 => vs = [.int .w64 61#64, .int .w64 bufPtr] ∧ 58 ≤ k
  | 8 => (vs = [.int .w64 61#64, .int .w64 bufPtr, .int .w64 0xfefefefefefefeff#64, .int .w64 kRep] ∧ 50 ≤ k) ∨
      (vs = [.int .w64 61#64, .int .w64 (bufPtr + 8#64), .int .w64 0xfefefefefefefeff#64, .int .w64 kRep] ∧ 48 ≤ k)
  | 9 => vs = [.int .w64 61#64, .int .w64 bufPtr, .int .w64 0xfefefefefefefeff#64, .int .w64 kRep] ∧ 49 ≤ k
  | 11 => ∃ idx, 8 ≤ idx ∧ idx ≤ 14 ∧ vs = [.int .w64 61#64, .int .w64 (bufPtr + BitVec.ofNat 64 idx)] ∧ 3 * (14 - idx) + 6 ≤ k
  | 12 => ∃ idx, 8 ≤ idx ∧ idx < 14 ∧ vs = [.int .w64 61#64, .int .w64 (bufPtr + BitVec.ofNat 64 idx), .bool false] ∧ 3 * (14 - idx) + 5 ≤ k
  | 10 => ∃ idx, 8 ≤ idx ∧ idx < 14 ∧ vs = [.int .w64 61#64, .int .w64 (bufPtr + BitVec.ofNat 64 idx)] ∧ 3 * (14 - idx) + 4 ≤ k
  | 6 => vs = [.int .w64 (bufPtr + 14#64)] ∧ 1 ≤ k
  | _ => False

private theorem strchrnul_rb_bufReaches (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (bufPtr : BitVec 64) (dq : Dfrac) (padByte : BitVec 8) (hAlign : bufPtr.toNat % 8 = 0) :
    BufReaches (promoteFn phStrchrnul_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' => (∃ nrs, out = .ret [.int .w64 (bufPtr + 14#64)] nrs) ∧ m' = [BufCell.init bufPtr dq (rustBacktraceCStr15 ++ [padByte])])
      phStrchrnul_l2.entry [.int .w64 bufPtr, .int .w64 61#64] (initRegs Mem2RegPlan.empty) [BufCell.init bufPtr dq (rustBacktraceCStr15 ++ [padByte])] := by
  have hLenB : (rustBacktraceCStr15 ++ [padByte]).length = 16 := rfl
  have hLen15 : rustBacktraceCStr15.length = 15 := rfl
  refine BufReaches.of_cfgTable_blocks [0, 3, 7, 8, 9, 11, 12, 10, 6] (strchrnulRbInv bufPtr dq padByte) ?_ 0 (by decide) _ _ _ 60 ⟨rfl, rfl, rfl, Nat.le_refl _⟩
  v5_cfg_cases
  · rcases hInv with ⟨rfl, rfl, rfl, hk⟩; v5_vcgen_block; exact hJump 3 (by decide) _ _ _ (k - 1) (by omega) ⟨rfl, rfl, rfl, by omega⟩
  · rcases hInv with ⟨rfl, rfl, rfl, hk⟩
    have hMask0 : (bufPtr &&& 7#64) = 0#64 := BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_and, Nat.and_two_pow_sub_one_eq_mod (n := 3)]; omega)
    v5_vcgen_block; exact hJump 7 (by decide) _ _ _ (k - 1) (by omega) ⟨rfl, rfl, rfl, by omega⟩
  · rcases hInv with ⟨rfl, rfl, rfl, hk⟩; v5_vcgen_block; exact hJump 8 (by decide) _ _ _ (k - 1) (by omega) ⟨rfl, rfl, Or.inl ⟨rfl, by omega⟩⟩
  · rcases hInv with ⟨rfl, rfl, ⟨rfl, hk⟩ | ⟨rfl, hk⟩⟩
    · buf_enter; buf_load 0
      · simpa [BitVec.add_zero] using BufCell.read_init_at bufPtr dq (rustBacktraceCStr15 ++ [padByte]) 0 .w64 (by omega) (by dsimp [MemW.bytes]; omega)
      rw [show List.take MemW.w64.bytes (rustBacktraceCStr15 ++ [padByte]) = [0x52#8, 0x55#8, 0x53#8, 0x54#8, 0x5f#8, 0x42#8, 0x41#8, 0x43#8] from rfl]
      dsimp only [Val.decodeLE]; buf_pure 16; buf_branch
      · rename_i hCond; exact False.elim (by revert hCond; decide)
      · exact hJump 9 (by decide) _ _ _ (k - 1) (by omega) ⟨rfl, rfl, rfl, by omega⟩
    · buf_enter; buf_load 0
      · exact BufCell.read_init_at bufPtr dq (rustBacktraceCStr15 ++ [padByte]) 8 .w64 (by omega) (by dsimp [MemW.bytes]; omega)
      rw [show List.take MemW.w64.bytes (List.drop 8 (rustBacktraceCStr15 ++ [padByte])) = [0x4b#8, 0x54#8, 0x52#8, 0x41#8, 0x43#8, 0x45#8, 0x00#8, padByte] from rfl]
      dsimp only [Val.decodeLE]; buf_pure 16; buf_branch
      · exact hJump 11 (by decide) _ _ _ (k - 1) (by omega) ⟨rfl, rfl, 8, by omega, by omega, rfl, by omega⟩
      · rename_i hCond; rw [rb_swar_word1_nonzero padByte] at hCond; exact False.elim (hCond rfl)
  · rcases hInv with ⟨rfl, rfl, rfl, hk⟩; v5_vcgen_block; exact hJump 8 (by decide) _ _ _ (k - 1) (by omega) ⟨rfl, rfl, Or.inr ⟨rfl, by omega⟩⟩
  · rcases hInv with ⟨rfl, rfl, idx, hLo, hHi, rfl, hk⟩; v5_vcgen_block
    · by_cases hlt : idx < 14
      · rw [List.getElem_append_left (by omega)] at hCond; exact False.elim ((rb15_bytes_ne ⟨idx, hlt⟩).1 (by bv_solve))
      · obtain rfl : idx = 14 := (by omega); exact hJump 6 (by decide) _ _ _ (k - 1) (by omega) ⟨rfl, rfl, rfl, by omega⟩
    · by_cases hlt : idx < 14
      · have hNe61 : rustBacktraceCStr15[idx]'(by omega) ≠ 61#8 := (rb15_bytes_ne ⟨idx, hlt⟩).2
        refine hJump 12 (by decide) _ _ _ (k - 1) (by omega) ⟨rfl, rfl, idx, hLo, hlt, ?_, by omega⟩
        rw [List.getElem_append_left (by omega), show (BitVec.zeroExtend 32 (rustBacktraceCStr15[idx]'(by omega)) == 61#32) = false by bv_solve]
      · obtain rfl : idx = 14 := (by omega)
        rw [List.getElem_append_left (by omega), show rustBacktraceCStr15[14] = 0#8 from rfl] at hCond; exact Bool.noConfusion hCond
  · rcases hInv with ⟨rfl, rfl, idx, hLo, hlt, rfl, hk⟩; buf_enter; buf_branch
    · rename_i hCond; cases hCond
    · exact hJump 10 (by decide) _ _ _ (k - 1) (by omega) ⟨rfl, rfl, idx, hLo, hlt, rfl, by omega⟩
  · rcases hInv with ⟨rfl, rfl, idx, hLo, hlt, rfl, hk⟩; v5_vcgen_block
    exact hJump 11 (by decide) _ _ _ (k - 1) (by omega) ⟨rfl, rfl, idx + 1, by omega, by omega, by simp [BitVec.ofNat_add, BitVec.add_assoc], by omega⟩
  · rcases hInv with ⟨rfl, rfl, rfl, hk⟩; v5_vcgen

/-- Placement-generic ProofLib V5 proof of Musl `__strchrnul(bufPtr, '=')` on `"RUST_BACKTRACE\0" ++ [padByte]`. -/
theorem strchrnul_rust_backtrace_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (bufPtr : BitVec 64) (dq : Dfrac) (padByte : BitVec 8)
    (hCode : ctx ⊢ CodeAtomLoaded strchrnulAtom pl) (hVen : ctx ⊢ AtomVeneersLoaded strchrnulAtom pl) :
    AbiCallOk onExit (pl.atomAddr strchrnulAtom.id) ctx (strchrnulRustBtSpec bufPtr dq padByte) := by
  let v4Spec : V4CallSpec SepProp := ⟨0, fun args => ⌜args = [.int .w64 bufPtr, .int .w64 61#64] ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsTo bufPtr dq (rustBacktraceCStr15 ++ [padByte]),
    fun _ rets => ⌜rets = [.int .w64 (bufPtr + 14#64)]⌝ ∗ ptsTo bufPtr dq (rustBacktraceCStr15 ++ [padByte])⟩
  refine abiCallOk_of_funcIR_buf_noTpidr_conseq (plan := Mem2RegPlan.empty) (checkMem2Reg_empty phStrchrnul_l2) rfl (Nat.le_refl 32)
    (phStrchrnul_lowerSound onExit pl ctx (Arm64EnvCtx.empty (fun _ => 0#64) phStrchrnul_ccTable) hCode hVen (fun _ _ _ _ _ _ _ h => False.elim h)) v4Spec ?_ ?_ ?_
  · intro rb; dsimp only [strchrnulRustBtSpec, v4Spec, readCallConvArgs, phStrchrnul_cc]
    exact AtomSep.pure_sepConj_elim_left fun ⟨hx0, hx1, ha, hb⟩ => ent_pure_sep ⟨by change [Val.int .w64 rb.x0, Val.int .w64 rb.x1] = _; rw [hx0, hx1], ha, hb⟩ (AtomSep.Entails.refl _)
  · intro _ rb'; dsimp only [strchrnulRustBtSpec, v4Spec, readCallConvRets, phStrchrnul_cc]
    refine AtomSep.pure_sepConj_elim_left fun hret => ?_
    change [Val.int .w64 rb'.x0] = _ at hret; simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hret
    exact ent_pure_sep hret (AtomSep.Entails.refl _)
  · intro args ab; dsimp only [v4Spec]
    refine AtomSep.pure_sepConj_elim_left fun ⟨hargs, ha, _⟩ => ?_; subst hargs
    refine bufWitness_intro (ab := ab) (F := emp) (strchrnul_rb_bufReaches _ ab bufPtr dq padByte ha) ?_ ?_
    · dsimp only [interpBufMem, interpBufCell, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]; sep_perm
    · dsimp only [interpBufMem, interpBufCell, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]; exact ent_pure_sep rfl (by sep_perm)

/-! ## Section 3: `std::panic::get_backtrace_style` (Tier 0 `MidProg`) -/

private def cstr15V4Spec : V4CallSpec SepProp where
  cc := 1
  pre := fun | [.int .w64 b, .int .w64 len, .int .w64 o] => ⌜len = 15#64 ∧ b.toNat + 15 ≤ 2 ^ 64 ∧ o.toNat % 8 = 0 ∧ o.toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsTo b .full rustBacktraceCStr15 ∗ ptsToUninit o 24 | _ => ⌜False⌝
  post := fun | [.int .w64 b, .int .w64 _, .int .w64 o], rets => ⌜rets = []⌝ ∗ ptsTo b .full rustBacktraceCStr15 ∗ ptsToU64 o .full 0#64 ∗ ptsTo (o + 8#64) .full (leBytes64 b ++ leBytes64 15#64) | _, _ => ⌜False⌝

private def unixGetenvV4Spec (pl : LinkPlacement) (dqLse dqPtr dqNull : Dfrac) (lseFlag : BitVec 8) (envpPtr : BitVec 64) : V4CallSpec SepProp where
  cc := 1
  pre := fun | [_, .int .w64 b, .int .w64 o] => ∃ₛ (pb : BitVec 8) (outBs : List (BitVec 8)), ⌜b.toNat % 8 = 0 ∧ b.toNat + 16 ≤ 2 ^ 64 ∧ o.toNat % 8 = 0 ∧ o.toNat + 24 ≤ 2 ^ 64 ∧ outBs.length = 24⌝ ∗ ptsTo b .full (rustBacktraceCStr15 ++ [pb]) ∗ ptsTo o .full outBs ∗ PanicEnvState pl dqLse dqPtr dqNull lseFlag envpPtr | _ => ⌜False⌝
  post := fun | [_, .int .w64 b, .int .w64 o], rets => ⌜rets = []⌝ ∗ ∃ₛ (pb : BitVec 8) (tail16 : List (BitVec 8)), ⌜tail16.length = 16⌝ ∗ ptsTo b .full (rustBacktraceCStr15 ++ [pb]) ∗ ptsTo o .full (leBytes64 0xffffffffffffffff#64 ++ tail16) ∗ PanicEnvState pl dqLse dqPtr dqNull lseFlag envpPtr | _, _ => ⌜False⌝

private def cas1RelaxV4Spec (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) : V4CallSpec SepProp where
  cc := 4
  pre := fun | [.int .w64 exp, .int .w64 _, .int .w64 ptr] => ⌜exp.truncate 8 = 0#8⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU8 ptr .full 0#8 | _ => ⌜False⌝
  post := fun | [.int .w64 _, .int .w64 des, .int .w64 ptr], rets => ⌜rets = [.int .w64 0#64]⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU8 ptr .full (des.truncate 8) | _, _ => ⌜False⌝

private theorem reaches_pull_exists {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {α : Type} {A B C : SepProp} {P : α → SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ x, AtomSep.Reaches onExit pc (A ∗ B ∗ C ∗ P x) post) : AtomSep.Reaches onExit pc (A ∗ B ∗ C ∗ (∃ₛ x, P x)) post := by
  have hL : (∃ₛ x, P x) ∗ (A ∗ B ∗ C) = ∃ₛ x, (P x ∗ (A ∗ B ∗ C)) := AtomSep.IPM.instIpmLogicAtomSep.sepExistsT_sepConj_left P (A ∗ B ∗ C)
  exact AtomSep.Reaches.conseq (AtomSep.Entails.trans (by sep_perm) (AtomSep.Entails.trans (AtomSep.Entails.of_eq hL) (AtomSep.sepExists_mono fun _ => by sep_perm))) (fun _ => AtomSep.Entails.refl _) (AtomSep.Reaches.exists_left h)
private theorem reaches_pull_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {A B C R : SepProp} {φ : Prop} {post : BitVec 64 → SepProp}
    (h : φ → AtomSep.Reaches onExit pc (A ∗ B ∗ C ∗ R) post) : AtomSep.Reaches onExit pc (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) post :=
  AtomSep.Reaches.conseq (P' := ⌜φ⌝ ∗ (A ∗ B ∗ C ∗ R)) (by sep_perm) (fun _ => AtomSep.Entails.refl _) (AtomSep.Reaches.pure_left h)
private theorem reaches_conseq3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {α : Type} {A B C P1 P2 : SepProp}
    {D : BitVec 64 → SepProp} {E F G Q1 Q2 : α → SepProp} (hP : P1 ⊢ P2) (hQ : ∀ rb', Q2 rb' ⊢ Q1 rb')
    (h : AtomSep.Reaches onExit pc (A ∗ B ∗ C ∗ P2) fun r => D r ∗ ∃ₛ rb', E rb' ∗ F rb' ∗ G rb' ∗ Q2 rb') :
    AtomSep.Reaches onExit pc (A ∗ B ∗ C ∗ P1) fun r => D r ∗ ∃ₛ rb', E rb' ∗ F rb' ∗ G rb' ∗ Q1 rb' :=
  AtomSep.Reaches.conseq (AtomSep.sepConj_mono_right _ <| AtomSep.sepConj_mono_right _ <| AtomSep.sepConj_mono_right _ hP)
    (fun _ => AtomSep.sepConj_mono_right _ <| AtomSep.sepExists_mono fun rb' => AtomSep.sepConj_mono_right _ <| AtomSep.sepConj_mono_right _ <| AtomSep.sepConj_mono_right _ (hQ rb')) h
private theorem ent_elim_pure_mid {φ : Prop} {P Q R : SepProp} (h : φ → (P ∗ Q ⊢ R)) : P ∗ ⌜φ⌝ ∗ Q ⊢ R :=
  AtomSep.Entails.trans (by sep_perm : P ∗ ⌜φ⌝ ∗ Q ⊢ ⌜φ⌝ ∗ (P ∗ Q)) (AtomSep.pure_sepConj_elim_left h)
private theorem ent_materialize_call {P : MidProg} {ext : arm64V4Arch.EnvCtx} {cfg : arm64V4Arch.CallCfg} {ab : AllocaId → BitVec 64} {onExit}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp} {Pre R : SepProp} (addr : BitVec 64) (len : Nat)
    (hPull : Pre ⊢ ptsToUninit addr len ∗ R) (h : ∀ bs : List (BitVec 8), bs.length = len → ptsTo addr .full bs ∗ R ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit (.call sym cc argVars :: rest) env k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit (.call sym cc argVars :: rest) env k :=
  AtomSep.Entails.trans hPull ((ProofLib.Core.V5.instElimUninitWpOpsProgCall arm64V4Arch P ext cfg ab onExit sym cc argVars rest env k).elim_uninit addr len R h)
private theorem ptsTo_uninit_of_len {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) : ptsTo a .full bs ⊢ |==> ptsToUninit a n :=
  h ▸ AtomSep.ptsTo_uninit_of_full a bs
private theorem ptsToUninit_merge {a1 a2 : BitVec 64} {n1 n2 : Nat} (ha : a1 + BitVec.ofNat 64 n1 = a2) (hb : n1 + n2 ≤ 2 ^ 64) :
    ptsToUninit a1 n1 ∗ ptsToUninit a2 n2 ⊢ ptsToUninit a1 (n1 + n2) := by subst ha; rw [AtomSep.ptsToUninit_split a1 n1 n2 hb]; exact AtomSep.Entails.refl _

private theorem fnSpecAt_cstr15 {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    (hCstr : ∀ bufPtr outPtr, AbiCallOk onExit entry ctx (cstrFromBytes15Spec bufPtr outPtr .full)) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit entry (V4CallSpec.toCallSpec (aapcs64SretCallSig 2 0 .sysv) cstr15V4Spec) := by
  rw [AtomSep.ABI.V2.fnSpecAt_iff_abiCallOk, AtomSep.AbiCallOk.def_iff]; intro rb cap hsp _
  dsimp only [AtomSep.ABI.V2.CallSpec.toAbiSpec, V4CallSpec.toCallSpec, cstr15V4Spec, aapcs64SretCallSig, AtomSep.ABI.V2.CallSig.readArgs, AtomSep.ABI.V2.CallSig.readRets, AtomSep.ABI.V2.RegLoc.read]
  exact reaches_conseq3 (AtomSep.pure_sepConj_elim_left fun ⟨h15, hb, ha, ho⟩ => ent_pure_sep ⟨rfl, h15, rfl, hb, ha, ho⟩ (AtomSep.Entails.refl _))
    (fun _ => ent_pure_sep rfl (AtomSep.Entails.refl _)) (AtomSep.AbiCallOk.def_iff.mp (hCstr rb.x0 rb.x8) rb cap hsp (Nat.zero_le cap))

private theorem fnSpecAt_unixGetenv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (dqLse dqPtr dqNull : Dfrac) (lseFlag : BitVec 8) (envpPtr : BitVec 64)
    (hUnix : ∀ bufPtr outPtr padByte outBs, AbiCallOk onExit (pl.atomAddr rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom.id) ctx (unixGetenvEmptySpec pl bufPtr outPtr .full dqLse dqPtr dqNull padByte lseFlag outBs envpPtr)) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.atomAddr rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom.id) (V4CallSpec.toCallSpec (aapcs64SretCallSig 2 128 .sysv) (unixGetenvV4Spec pl dqLse dqPtr dqNull lseFlag envpPtr)) := by
  rw [AtomSep.ABI.V2.fnSpecAt_iff_abiCallOk, AtomSep.AbiCallOk.def_iff]; intro rb cap hsp hcap
  dsimp only [AtomSep.ABI.V2.CallSpec.toAbiSpec, V4CallSpec.toCallSpec, unixGetenvV4Spec, aapcs64SretCallSig, AtomSep.ABI.V2.CallSig.readArgs, AtomSep.ABI.V2.CallSig.readRets, AtomSep.ABI.V2.RegLoc.read]
  exact reaches_pull_exists fun pb => reaches_pull_exists fun outBs => reaches_pull_pure fun ⟨h1, h2, h3, h4, h5⟩ =>
    reaches_conseq3 (by dsimp only [unixGetenvEmptySpec]; exact ent_pure_sep ⟨rfl, rfl, h1, h2, h3, h4, h5⟩ (AtomSep.Entails.refl _))
      (fun _ => by refine ent_pure_sep rfl (AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro (x := pb) _)); refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro (x := outBs.drop 8) _); exact ent_pure_sep (by simp [h5]) (AtomSep.Entails.refl _))
      (AtomSep.AbiCallOk.def_iff.mp (hUnix rb.x1 rb.x8 pb outBs) rb cap hsp hcap)

private theorem fnSpecAt_cas1Relax {onExit : ProcessOutcome → Prop} {entry lseAddr : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    (dqLse : Dfrac) (lseFlag : BitVec 8) (hCas1 : AbiCallOk onExit entry ctx (aarch64Cas1Spec lseAddr dqLse lseFlag 0#8)) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit entry (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv) (cas1RelaxV4Spec lseAddr dqLse lseFlag)) := by
  rw [AtomSep.ABI.V2.fnSpecAt_iff_abiCallOk, AtomSep.AbiCallOk.def_iff]; intro rb cap hsp _
  dsimp only [AtomSep.ABI.V2.CallSpec.toAbiSpec, V4CallSpec.toCallSpec]
  rw [show List.map abiValToValExact ((AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv).readArgs rb) = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] from rfl]; dsimp only [cas1RelaxV4Spec]
  exact reaches_pull_pure fun hexp => reaches_conseq3 (by dsimp only [aarch64Cas1Spec]; sep_perm)
    (fun rb' => by
      rw [show List.map abiValToValExact ((AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv).readRets rb') = [.int .w64 rb'.x0] from rfl]; dsimp only [aarch64Cas1Spec, cas1RelaxV4Spec]
      exact AtomSep.pure_sepConj_elim_left fun ⟨hx0', _⟩ => by rw [hexp]; simp only [beq_self_eq_true]; exact ent_pure_sep (by rw [hx0']; rfl) (AtomSep.Entails.refl _))
    (AtomSep.AbiCallOk.def_iff.mp hCas1 rb cap hsp (Nat.zero_le cap))

/-- Placement-generic ProofLib V5 Tier-0 `MidProg` proof of `std::panic::get_backtrace_style()`
under `EmptyEnviron` with `SHOULD_CAPTURE = 0`, parameterized over its three live callees. -/
theorem get_backtrace_style_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dqLse dqPtr dqNull : Dfrac) (lseFlag : BitVec 8) (envpPtr : BitVec 64)
    (hCode : ctx ⊢ CodeAtomLoaded rNvNtCsiKaSbYLw9fL_3std5panic19get_backtrace_styleAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded rNvNtCsiKaSbYLw9fL_3std5panic19get_backtrace_styleAtom pl)
    (hRo267 : ctx ⊢ RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_267Atom pl)
    (hCstr : ∀ bufPtr outPtr, AbiCallOk onExit (pl.symAddr "_RNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nul") ctx (cstrFromBytes15Spec bufPtr outPtr .full))
    (hUnix : ∀ bufPtr outPtr padByte outBs, AbiCallOk onExit (pl.atomAddr rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom.id) ctx
      (unixGetenvEmptySpec pl bufPtr outPtr .full dqLse dqPtr dqNull padByte lseFlag outBs envpPtr))
    (hCas1 : AbiCallOk onExit (pl.symAddr "__aarch64_cas1_relax") ctx (aarch64Cas1Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#8)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std5panic19get_backtrace_styleAtom.id) ctx (getBacktraceStyleSpec pl dqLse dqPtr dqNull lseFlag envpPtr) := by
  let scAddr := pl.atomAddr rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom.id
  let ro267Addr := pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_267Atom.id
  let lseAddr := pl.symAddr "__aarch64_have_lse_atomics"
  let symAddr : SymId → BitVec 64 := fun
    | 0 => scAddr | 1 => ro267Addr | 2 => pl.symAddr "_RNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nul"
    | 3 => pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_74Atom.id | 4 => pl.atomAddr rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom.id
    | 5 => pl.symAddr "_RNvXsd_NtNtCs2kXltWtc1W_4core2io5errorNtB5_11CustomOwnerNtNtNtB9_3ops4drop4Drop4drop" | 6 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
    | 7 => pl.symAddr "__aarch64_cas1_relax" | 8 => pl.atomAddr rNvNtCsiKaSbYLw9fL_3std5panic19get_backtrace_styleAtom.id | _ => 0#64
  let stackOf : SymId → Nat := fun s => if s == 4 then 128 else if s == 8 then 592 else 0
  let ext : Arm64EnvCtx := ProofLib.Arm64.V5.Arm64EnvCtx.withCall (ProofLib.Arm64.V5.Arm64EnvCtx.withCall (ProofLib.Arm64.V5.Arm64EnvCtx.withCall
    (Arm64EnvCtx.empty symAddr phGetBacktraceStyle_ccTable) 2 1 cstr15V4Spec) 4 1 (unixGetenvV4Spec pl dqLse dqPtr dqNull lseFlag envpPtr)) 7 4 (cas1RelaxV4Spec lseAddr dqLse lseFlag)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := arm64ExtSound_withCall (arm64ExtSound_withCall (arm64ExtSound_withCall
    (arm64ExtSound_empty symAddr phGetBacktraceStyle_ccTable stackOf) (by rfl) (by rfl) (fnSpecAt_cstr15 hCstr)) (by rfl) (by rfl) (fnSpecAt_unixGetenv dqLse dqPtr dqNull lseFlag envpPtr hUnix))
    (by rfl) (by rfl) (fnSpecAt_cas1Relax dqLse lseFlag hCas1)
  let mf : MidFn := { fn := phGetBacktraceStyle_l2, cc := 0, abPred := FrameChunksAbLayout phGetBacktraceStyle_hints.frameSize phGetBacktraceStyle_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx (MidProg.add MidProg.empty 8 mf) ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rfl) fun envCtx hSym _ _ hEnv =>
      phGetBacktraceStyle_lowerSoundWith onExit pl ctx envCtx 128 (fun d => stackOf d.sym) hCode hVen (by decide)
        (fun desc calleeCc sig spec hMem hLk hSig hCall => by
          have hRes : pl.isUndefWeakTarget desc.target = false ∧ desc.flavor = .sysv ∧ pl.resolveTarget desc.target desc.addend = ext.symAddr desc.sym := by
            simp only [phGetBacktraceStyle_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, by dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, ext, ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr]; simp; try rfl⟩
          rw [hRes.2.1] at hSig; exact ⟨hRes.1, hRes.2.2.symm ▸ hEnv desc.sym desc.ccId calleeCc sig spec hLk hSig hCall⟩)
        (fun desc hMem => by rw [hSym]; simp only [phGetBacktraceStyle_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
                             rcases hMem with rfl | rfl | rfl <;> (dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, ext, ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr, scAddr, ro267Addr]; simp; rfl))
        (fun desc hMem => by rw [hSym]; simp only [phGetBacktraceStyle_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
                             rcases hMem with rfl; dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, ext, ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr, scAddr]; simp; rfl)
  let v4Spec : V4CallSpec SepProp := ⟨0, fun args => ⌜args = []⌝ ∗ ptsToU8 scAddr .full 0#8 ∗ PanicEnvState pl dqLse dqPtr dqNull lseFlag envpPtr,
    fun _ rets => ∃ₛ rv : BitVec 64, ⌜rets = [.int .w64 rv] ∧ rv.truncate 32 = 2#32⌝ ∗ ptsToU8 scAddr .full 3#8 ∗ PanicEnvState pl dqLse dqPtr dqNull lseFlag envpPtr⟩
  have hBase := abiCallOk_of_wpProgCall_ctx (tp := 0#64) hLinked (sym := 8) (ccId := 0) (cc := phGetBacktraceStyle_cc) (spec := v4Spec) (by rfl) (by rfl) fun args => by
    have hRoPts : ctx ⊢ ptsTo ro267Addr .discarded rustBacktrace14 :=
      (show lanon_1699e6c0cf99637dfdb5a66151c647f0_267Atom.bytes = rustBacktrace14 by decide) ▸ hRo267.trans (AtomSep.ObjLink.roDataAtomLoaded_noRelocs (by decide))
    dsimp only [v4Spec]; refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ hRoPts) (ent_elim_pure_mid fun hArgs => ?_); subst hArgs; prog_inline; intro ab hAb
    have hAbAlign : (ab 0).toNat % 16 = 0 := by rcases hAb with ⟨sp0, hsp16, rfl⟩; change (sp0 + 0xfffffffffffffe30#64).toNat % 16 = 0; bv_solve
    prog_alloca_split (ab 0) into [24, 8, 6, 1, 1, 368, 24]
    refine ent_elim_pure_mid fun hAbBnd => ?_; change (ab 0).toNat + 432 ≤ 2 ^ 64 at hAbBnd; prog_enter; prog_steps_block; prog_steps_block
    conv => rhs; arg 8; change [Val.int .w64 (ab 0 + 24#64), Val.int .w64 ro267Addr, Val.int .w64 (ab 0 + 432#64)]
    prog_steps_block
    rw [show Val.encodeLE .w64 (Val.decodeLE .w64 (List.take MemW.w64.bytes (List.drop 0 rustBacktrace14))) = [0x52#8, 0x55#8, 0x53#8, 0x54#8, 0x5f#8, 0x42#8] ++ [0x41#8, 0x43#8] by decide,
      show Val.encodeLE .w8 (Val.int .w8 0#8) = [0x00#8] from rfl]
    refine AtomSep.Entails.trans (Q := |==> _) ?_ (ProofLib.Core.V5.instElimBupdWpOpsStore (progArch arm64V4Arch .erased (MidProg.empty.add 8 mf) ext {} (fun o _ => onExit o)) ext {} ab (fun o _ => onExit o) _ _ _ _ _ _).elim_bupd
    rw [AtomSep.ptsTo_append (by decide)]; dsimp only [List.length]; rw [show (ab 0 + 24#64) + BitVec.ofNat 64 6 = ab 0 + 30#64 by bv_solve]
    sep_apply (AtomSep.ptsTo_uninit_of_full (ab 0 + 30#64) [0x41#8, 0x43#8])
    sep_apply (ptsToUninit_merge (a1 := ab 0 + 30#64) (a2 := ab 0 + 32#64) (n1 := 2) (n2 := 6) (by bv_solve) (by omega))
    refine AtomSep.Entails.trans ?_ (AtomSep.bupd_intro _); prog_steps_block
    rw [show Val.encodeLE .w64 (Val.decodeLE .w64 (List.take MemW.w64.bytes (List.drop 6 rustBacktrace14))) = [0x41#8, 0x43#8, 0x4b#8, 0x54#8, 0x52#8, 0x41#8, 0x43#8, 0x45#8] by decide]
    sep_apply (ptsTo_merge (a1 := ab 0 + 24#64) (a2 := ab 0 + 30#64) (bs1 := [0x52#8, 0x55#8, 0x53#8, 0x54#8, 0x5f#8, 0x42#8]) (bs2 := [0x41#8, 0x43#8, 0x4b#8, 0x54#8, 0x52#8, 0x41#8, 0x43#8, 0x45#8]) (by change ab 0 + 30#64 = (ab 0 + 24#64) + 6#64; bv_solve))
    sep_apply (ptsTo_merge (a1 := ab 0 + 24#64) (a2 := ab 0 + 38#64) (bs1 := [0x52#8, 0x55#8, 0x53#8, 0x54#8, 0x5f#8, 0x42#8] ++ [0x41#8, 0x43#8, 0x4b#8, 0x54#8, 0x52#8, 0x41#8, 0x43#8, 0x45#8]) (bs2 := [0x00#8]) (by change ab 0 + 38#64 = (ab 0 + 24#64) + 14#64; bv_solve))
    change ptsTo (ab 0 + 24#64) .full rustBacktraceCStr15 ∗ _ ⊢ _; prog_ext_call! => _
    · exact ⟨rfl, by bv_solve, by bv_solve, by bv_solve⟩
    rw [show (ab 0 + 408#64) + 8#64 = ab 0 + 416#64 by bv_solve, AtomSep.ptsTo_append (by simp), show (leBytes64 (ab 0 + 24#64)).length = 8 by simp [leBytes64], show (ab 0 + 416#64) + BitVec.ofNat 64 8 = ab 0 + 424#64 by bv_solve]
    prog_steps_block; prog_steps_block
    refine ent_materialize_call (ab 0 + 39#64) 1 (by sep_perm) fun padBs hPadLen => ?_
    rcases padBs with _ | ⟨padByte, _ | _⟩ <;> simp at hPadLen
    refine ent_materialize_call (ab 0) 24 (by sep_perm) fun outBs hOutLen => ?_
    sep_apply (ptsTo_merge (a1 := ab 0 + 24#64) (a2 := ab 0 + 39#64) (bs1 := rustBacktraceCStr15) (bs2 := [padByte]) (by change ab 0 + 39#64 = (ab 0 + 24#64) + 15#64; bv_solve))
    have hPackUnix : ptsTo (ab 0 + 24#64) .full (rustBacktraceCStr15 ++ [padByte]) ∗ ptsTo (ab 0) .full outBs ∗ PanicEnvState pl dqLse dqPtr dqNull lseFlag envpPtr ⊢
        (unixGetenvV4Spec pl dqLse dqPtr dqNull lseFlag envpPtr).pre [.int .w64 0#64, .int .w64 (ab 0 + 24#64), .int .w64 (ab 0)] := by
      refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro (x := padByte) _); refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro (x := outBs) _)
      exact ent_pure_sep ⟨by bv_solve, by bv_solve, by bv_solve, by bv_solve, hOutLen⟩ (AtomSep.Entails.refl _)
    sep_apply hPackUnix
    refine arm64WpProgOps_call_ext (spec := unixGetenvV4Spec pl dqLse dqPtr dqNull lseFlag envpPtr) (by rfl) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (AtomSep.Entails.refl _) fun rets2 => ?_
    dsimp only [unixGetenvV4Spec, envGetList, List.map, envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD]
    rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun hRets2 => ?_; subst hRets2; dsimp only [List.reverse_nil, List.nil_append]
    refine AtomSep.Entails.trans (AtomSep.Entails.of_eq (AtomSep.IPM.instIpmLogicAtomSep.sepExistsT_sepConj_left _ _))
      (AtomSep.sepExists_elim fun padByte' => AtomSep.Entails.trans (AtomSep.Entails.of_eq (AtomSep.IPM.instIpmLogicAtomSep.sepExistsT_sepConj_left _ _)) (AtomSep.sepExists_elim fun tail16 => ?_))
    change (_ ∗ _) ⊢ _; rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun hTail16 => ?_
    rw [AtomSep.ptsTo_append (addr := ab 0) (by simp [hTail16]), show (leBytes64 0xffffffffffffffff#64).length = 8 by decide, show ab 0 + BitVec.ofNat 64 8 = ab 0 + 8#64 by bv_solve]
    prog_steps_block
    rw [show Val.decodeLE .w64 (List.take 8 (List.drop 0 (leBytes64 0xffffffffffffffff#64))) = .int .w64 0xffffffffffffffff#64 by decide, ite_eq_left (by decide)]
    prog_steps_block; rw [ite_eq_left (by decide)]; prog_steps_block; prog_steps_block
    conv => rhs; arg 8; change [Val.int .w64 0#64, Val.int .w32 0#32, Val.int .w32 0#32, Val.int .w32 0#32, Val.int .w64 scAddr, Val.int .w64 3#64, Val.int .w64 2#64]
    dsimp only [PanicEnvState]
    have hPackCas : ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU8 scAddr .full 0#8 ⊢ (cas1RelaxV4Spec lseAddr dqLse lseFlag).pre [.int .w64 0#64, .int .w64 3#64, .int .w64 scAddr] := ent_pure_sep rfl (AtomSep.Entails.refl _)
    sep_apply hPackCas; refine arm64WpProgOps_call_ext (spec := cas1RelaxV4Spec lseAddr dqLse lseFlag) (by rfl) (Or.inl ⟨rfl, rfl, rfl⟩) (AtomSep.Entails.refl _) fun rets3 => ?_
    dsimp only [cas1RelaxV4Spec, envGetList, List.map, envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD]
    rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun hRets3 => ?_; subst hRets3; rw [show BitVec.truncate 8 3#64 = 3#8 from rfl]; prog_steps_block; prog_steps_block
    have hPackRet : ptsToU8 scAddr .full 3#8 ∗ PanicEnvState pl dqLse dqPtr dqNull lseFlag envpPtr ⊢
        ∃ₛ rv : BitVec 64, ⌜[Val.int .w64 2#64] = [.int .w64 rv] ∧ rv.truncate 32 = 2#32⌝ ∗ ptsToU8 scAddr .full 3#8 ∗ PanicEnvState pl dqLse dqPtr dqNull lseFlag envpPtr := by
      refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro (x := 2#64) _); exact ent_pure_sep ⟨rfl, rfl⟩ (AtomSep.Entails.refl _)
    dsimp only [PanicEnvState] at hPackRet; sep_apply hPackRet
    sep_apply (ptsTo_uninit_of_len (a := ab 0) (by decide : (leBytes64 0xffffffffffffffff#64).length = 8)); sep_apply (ptsTo_uninit_of_len (a := ab 0 + 8#64) hTail16)
    sep_apply (ptsTo_uninit_of_len (a := ab 0 + 24#64) (by simp [rustBacktraceCStr15] : (rustBacktraceCStr15 ++ [padByte']).length = 16))
    sep_apply (ptsTo_uninit_of_len (a := ab 0 + 408#64) (by decide : (leBytes64 0#64).length = 8)); sep_apply (ptsTo_uninit_of_len (a := ab 0 + 416#64) (by simp [leBytes64] : (leBytes64 (ab 0 + 24#64)).length = 8)); sep_apply (ptsTo_uninit_of_len (a := ab 0 + 424#64) (by decide : (leBytes64 15#64).length = 8))
    refine AtomSep.Entails.trans (ent_pure_sep hAbBnd (AtomSep.Entails.refl _)) ?_
    prog_reclaim; exact AtomSep.Entails.trans (by sep_perm) (AtomSep.sepConj_elim_left _ _)
  refine hBase.conseq (Nat.le_refl 592)
    (fun _ => by dsimp only [getBacktraceStyleSpec, V4CallSpec.toAbiSpec, v4Spec, scAddr]; exact ent_pure_sep rfl (AtomSep.Entails.refl _))
    (fun _ rb' => by
      dsimp only [getBacktraceStyleSpec, V4CallSpec.toAbiSpec, v4Spec, readCallConvRets, phGetBacktraceStyle_cc, scAddr]
      refine AtomSep.sepExists_elim fun rv => AtomSep.pure_sepConj_elim_left fun ⟨hret, htr⟩ => ?_
      change [Val.int .w64 rb'.x0] = _ at hret; simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hret; subst hret; exact ent_pure_sep htr (AtomSep.Entails.refl _))

end LibsignalBinary.Proofs.Runtime.PanicHook.EnvStr
