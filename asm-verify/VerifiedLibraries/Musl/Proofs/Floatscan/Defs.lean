/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.Floatscan

import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.Sep.Array
import ProofLib.Arm64.Sep.StackFrame
import ProofLib.Arm64.Sep.Tactics

/-!
# Shared Separation-Logic Invariants & Contracts for `strtod` / `__floatscan` (`VerifiedLibraries.Musl.Proofs.Floatscan.Defs`)

Defines the reusable musl `FILE` memory invariants (`shFileMem`, `shFilePreShlim`, `shStringFile`),
the unreachable `__shgetc` contract (`deadShgetcSpec`, `deadShgetc_ok`), parameterized callee
contracts (`fs*Spec`), exact stack-need formulas, canonical `AbiSpec`s for all 7 functions
(`__shlim`, `scanexp`, `hexfloat`, `__floatscan`, `strtox`, `strtod`, `strtold`), `uint32_t`
ring-buffer separation-logic helpers (`ptsToWords32`), and `binary128` non-NaN / `F128ResultEq`
helpers for ProofLib V5 machine-code proofs.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Floatscan

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Musl.Pure

public section

/-! ## 1. Musl `FILE` Memory Invariants & String Validity -/

/-- Ownership of the 6 `uint64_t` fields of musl's `FILE` struct accessed by `__shlim`, `scanexp`,
    `hexfloat`, `__floatscan`, and `strtox`:
    `+0x08` (`rpos`), `+0x10` (`rend`), `+0x58` (`buf`), `+0xb8` (`shend`), `+0xc0` (`shlim`),
    and `+0xc8` (`shcnt`). -/
@[expose] def shFileMem (fPtr rpos rend buf shend shlim shcnt : BitVec 64) : SepProp :=
  ptsToU64 (fPtr + 0x08#64) .full rpos ∗
  ptsToU64 (fPtr + 0x10#64) .full rend ∗
  ptsToU64 (fPtr + 0x58#64) .full buf ∗
  ptsToU64 (fPtr + 0xb8#64) .full shend ∗
  ptsToU64 (fPtr + 0xc0#64) .full shlim ∗
  ptsToU64 (fPtr + 0xc8#64) .full shcnt

/-- Pre-`__shlim` ownership of musl's `FILE` struct: initialized `rpos`, `rend`, `buf` fields and
    three 8-byte uninitialized slots at `+0xb8` (`shend`), `+0xc0` (`shlim`), `+0xc8` (`shcnt`). -/
@[expose] def shFilePreShlim (fPtr rpos rend buf : BitVec 64) : SepProp :=
  ptsToU64 (fPtr + 0x08#64) .full rpos ∗
  ptsToU64 (fPtr + 0x10#64) .full rend ∗
  ptsToU64 (fPtr + 0x58#64) .full buf ∗
  ptsToUninit (fPtr + 0xb8#64) 8 ∗
  ptsToUninit (fPtr + 0xc0#64) 8 ∗
  ptsToUninit (fPtr + 0xc8#64) 8

/-- Downgrade initialized `shend`, `shlim`, and `shcnt` slots of `shFileMem` to `shFilePreShlim`
    before re-invoking `__shlim`. -/
theorem shFileMem_to_preShlim (fPtr rpos rend buf shend shlim shcnt : BitVec 64) :
    shFileMem fPtr rpos rend buf shend shlim shcnt ⊢
      |==> shFilePreShlim fPtr rpos rend buf := by
  unfold shFileMem shFilePreShlim
  have hbupdPair : ∀ {P1 P2 Q1 Q2 : SepProp},
      (P1 ⊢ |==> Q1) → (P2 ⊢ |==> Q2) → ((P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2)) := by
    intro P1 P2 Q1 Q2 h1 h2
    have h := Entails.trans (sepConj_mono h1 h2)
      (Entails.trans (bupd_frame_l _ _) (bupd_mono (bupd_frame_r _ _)))
    rwa [bupd_trans] at h
  have h1 := AtomSep.ptsToU64_to_uninit (fPtr + 0xb8#64) shend
  have h2 := AtomSep.ptsToU64_to_uninit (fPtr + 0xc0#64) shlim
  have h3 := AtomSep.ptsToU64_to_uninit (fPtr + 0xc8#64) shcnt
  have h123 := hbupdPair h1 (hbupdPair h2 h3)
  exact Entails.trans
    (sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) h123)))
    (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (bupd_frame_l _ _)))
      (Entails.trans (sepConj_mono (Entails.refl _) (bupd_frame_l _ _)) (bupd_frame_l _ _)))

/-- Split a contiguous 24-byte uninitialized region at `fPtr + 0xb8` into the three 8-byte
    uninitialized `shend`/`shlim`/`shcnt` slots of `shFilePreShlim`. -/
theorem ptsToUninit24_to_three8 (fPtr : BitVec 64) :
    ptsToUninit (fPtr + 0xb8#64) 24 ⊢
      ptsToUninit (fPtr + 0xb8#64) 8 ∗
      ptsToUninit (fPtr + 0xc0#64) 8 ∗
      ptsToUninit (fPtr + 0xc8#64) 8 := by
  have ha1 : fPtr + 0xb8#64 + BitVec.ofNat 64 8 = fPtr + 0xc0#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha2 : fPtr + 0xc0#64 + BitVec.ofNat 64 8 = fPtr + 0xc8#64 := by
    rw [BitVec.add_assoc]; rfl
  have h1 : ptsToUninit (fPtr + 0xb8#64) 24 ⊢
      ptsToUninit (fPtr + 0xb8#64) 8 ∗ ptsToUninit (fPtr + 0xc0#64) 16 :=
    spatial_ptsToUninit_carve_prefix rfl ha1 (by omega) (by omega)
  have h2 : ptsToUninit (fPtr + 0xc0#64) 16 ⊢
      ptsToUninit (fPtr + 0xc0#64) 8 ∗ ptsToUninit (fPtr + 0xc8#64) 8 :=
    spatial_ptsToUninit_carve_prefix rfl ha2 (by omega) (by omega)
  exact Entails.trans h1 (sepConj_mono (Entails.refl _) h2)

/-- Valid NUL-terminated string buffer `[bufPtr, bufPtr + bs.length)` positioned at cursor `pos`.
    The strict bound `bufPtr.toNat + bs.length < 2^64 - 1` guarantees that neither `bufPtr + i`
    nor `bufPtr + bs.length` ever wraps or equals `shend = 0xffffffffffffffff#64`, so `__shgetc`
    is never invoked while scanning up to and including the terminating NUL byte. -/
@[expose] def ShStringValid (bufPtr : BitVec 64) (bs : List (BitVec 8)) (pos : Nat) : Prop :=
  bs.getLast? = some 0#8 ∧ pos < bs.length ∧ bufPtr.toNat + bs.length < 2 ^ 64 - 1

/-- Bundled separation-logic resource for an in-memory NUL-terminated string `FILE`
    (`rend = shend = -1`, `shlim = 0`) positioned at byte offset `pos` of `bs`. -/
@[expose] def shStringFile (fPtr bufPtr : BitVec 64) (bs : List (BitVec 8))
    (pos : Nat) (shcnt : BitVec 64) (dq : Dfrac := .discarded) : SepProp :=
  shFileMem fPtr (bufPtr + BitVec.ofNat 64 pos) 0xffffffffffffffff#64
    bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
  ptsTo bufPtr dq bs ∗
  ⌜ShStringValid bufPtr bs pos⌝

/-- Valid `(bits, emin, sign)` triple passed by `__floatscan` to `hexfloat`:
    `prec ∈ {0, 1, 2}` and `sign ∈ {+1, -1}`. -/
@[expose] def HexfloatArgsValid (bits emin sign : BitVec 32) : Prop :=
  (∃ prec : Nat, prec < 3 ∧ bits = floatscanBits prec ∧ emin = floatscanEmin prec) ∧
  (sign = 1#32 ∨ sign = -1#32)

/-- Optional writable `char **endptr` precondition (`NULL` or 8-byte uninitialized slot). -/
@[expose] def optEndPtrPre (endPtr : BitVec 64) : SepProp :=
  if endPtr = 0#64 then emp else ptsToUninit endPtr 8

/-- Optional written `char **endptr` postcondition (`NULL` or `*endptr = val`). -/
@[expose] def optEndPtrPost (endPtr val : BitVec 64) : SepProp :=
  if endPtr = 0#64 then emp else ptsToU64 endPtr .full val

theorem ShStringValid.addr_ne_neg1 {bufPtr : BitVec 64} {bs : List (BitVec 8)} {pos i : Nat}
    (h : ShStringValid bufPtr bs pos) (hi : i ≤ bs.length) :
    bufPtr + BitVec.ofNat 64 i ≠ 0xffffffffffffffff#64 := by
  intro heq
  have hto := congrArg BitVec.toNat heq
  have hlt := h.2.2
  have h1 : (bufPtr + BitVec.ofNat 64 i).toNat = bufPtr.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hi64 : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
    rw [hi64]
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
  omega

theorem ShStringValid.drop_getLast? {bufPtr : BitVec 64} {bs : List (BitVec 8)} {pos : Nat}
    (h : ShStringValid bufPtr bs pos) :
    (bs.drop pos).getLast? = some 0#8 := by
  have hpos : pos < bs.length := h.2.1
  rw [List.getLast?_drop]
  have hnotle : ¬ (bs.length ≤ pos) := by omega
  simp [hnotle, h.1]

theorem scanexpAccum_consumed_lt (acc : Nat) :
    ∀ (bs : List (BitVec 8)), bs.getLast? = some 0#8 →
      (scanexpAccum acc bs).2 < bs.length
  | [], h => by simp at h
  | [b], h => by
    simp at h
    subst h
    simp [scanexpAccum, isDecimalDigitByte]
  | b :: b' :: rest, h => by
    have hlast : (b' :: rest).getLast? = some 0#8 := by simpa using h
    unfold scanexpAccum
    split
    · have ih := scanexpAccum_consumed_lt
        (if acc < 92233720368547758 then 10 * acc + (b - 0x30#8).toNat else acc)
        (b' :: rest) hlast
      simp only [List.length_cons] at ih ⊢
      omega
    · simp

theorem scanexpPure_consumed_lt (bs : List (BitVec 8)) (pok : BitVec 32)
    (h : bs.getLast? = some 0#8) :
    (scanexpPure bs pok).2 < bs.length := by
  match bs with
  | [] => simp at h
  | [b0] =>
    simp at h; subst h
    simp [scanexpPure, isDecimalDigitByte]
  | b0 :: b1 :: rest =>
    have hlast : (b1 :: rest).getLast? = some 0#8 := by simpa using h
    unfold scanexpPure
    dsimp only
    split
    · split
      · have ih := scanexpAccum_consumed_lt 0 (b1 :: rest) hlast
        simp only [List.length_cons] at ih ⊢
        omega
      · split <;> simp
    · split
      · exact scanexpAccum_consumed_lt 0 (b0 :: b1 :: rest) h
      · simp

/-! ## 2. Unreachable `__shgetc` Contract -/

/-- Unreachable callee contract for `__shgetc` (`pre = ⌜False⌝`, `stackNeed = 0`).
    Valid at any address and context because `ShStringValid` keeps `f->rpos ≠ f->shend`. -/
@[expose] def deadShgetcSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => ⌜False⌝
  post := fun _ _ => ⌜False⌝

#derive_abi_frames deadShgetcSpec

/-- `deadShgetcSpec` holds at any entry address and code context (vacuously via `⌜False⌝`). -/
theorem deadShgetc_ok (onExit : ProcessOutcome → Prop) (addr : BitVec 64) (ctx : SepProp)
    (flavor : AbiFlavor := .sysv) :
    AbiCallOk onExit addr ctx deadShgetcSpec flavor := by
  have hPull : ∀ (rb : MachineRegs) (cap : Nat),
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ deadShgetcSpec.pre rb) ⊢
        (⌜False⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)) := by
    intro rb cap
    dsimp only [deadShgetcSpec]
    sep_perm
  cases flavor <;> intro rb cap _ _
  · exact Reaches.mono_pre (hPull rb cap) (Reaches.pure_left False.elim)
  · exact Reaches.mono_pre (hPull rb cap) (Reaches.pure_left False.elim)
  · exact Reaches.mono_pre (hPull rb cap) (Reaches.pure_left False.elim)

/-! ## 3. Parameterized Callee Contracts & Exact Stack-Need Formulas -/

/-- Domain on which `hexfloat` and `decfloat` invoke `__multf3`: either one operand has zero low
    64 bits (all `±1.0L`, `0.5L`, `1e9L`, `int32`/`uint32` conversions, `LDBL_MIN`), or
    `a = ±LDBL_MAX ∧ b = LDBL_MAX` (overflow to `±∞`). Every case agrees identically between
    exact IEEE-754 `f128Mul` and Zig 0.17.1 `compiler_rt` `__multf3`. -/
@[expose] def FsMulDomain (a b : BitVec 128) : Prop :=
  a.extractLsb' 0 64 = 0#64 ∨ b.extractLsb' 0 64 = 0#64 ∨
  ((a = f128LdblMax ∨ a = f128Neg f128LdblMax) ∧ b = f128LdblMax)

/-- Maximal non-underflow domain for `__divtf3` (definitionally identical to `F128DivNoUnderflow`). -/
@[expose] def FsDivNoUnderflow (a b : BitVec 128) : Prop :=
  match fpFormat128.unpackFp a, fpFormat128.unpackFp b with
  | .finite _ sigA expA, .finite _ sigB expB =>
    let e := expA - expB + 16382
    if 0 ≤ e then sigB ≤ sigA * 2 ^ e.toNat
    else sigB * 2 ^ (-e).toNat ≤ sigA
  | _, _ => True

/-- Callee contract for `__addtf3` (definitionally equal to `F128.addtf3Spec` at `stackNeed = 160`). -/
@[expose] def fsAddSpec (stackNeed : Nat := 160) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post rb rb' := ⌜F128ResultEq (f128Add rb.simd.v0 rb.simd.v1) rb'.simd.v0⌝

/-- Callee contract for `__subtf3` (definitionally equal to `F128.subtf3Spec` at `stackNeed = 144`). -/
@[expose] def fsSubSpec (stackNeed : Nat := 144) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post rb rb' := ⌜F128ResultEq (f128Sub rb.simd.v0 rb.simd.v1) rb'.simd.v0⌝

/-- Callee contract for `__multf3` on `FsMulDomain`. -/
@[expose] def fsMulSpec (stackNeed : Nat := 256) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post rb rb' :=
    ⌜FsMulDomain rb.simd.v0 rb.simd.v1 → F128ResultEq (f128Mul rb.simd.v0 rb.simd.v1) rb'.simd.v0⌝

/-- Callee contract for `__divtf3` (definitionally equal to `F128.divtf3Spec` at `stackNeed = 320`). -/
@[expose] def fsDivSpec (stackNeed : Nat := 320) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post rb rb' :=
    ⌜FsDivNoUnderflow rb.simd.v0 rb.simd.v1 →
      F128ResultEq (f128Div rb.simd.v0 rb.simd.v1) rb'.simd.v0⌝

/-- Callee contract for `fmodl` (definitionally equal to `F128.fmodf128Spec stackNeed`). -/
@[expose] def fsFmodSpec (stackNeed : Nat := 624) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post rb rb' := ⌜F128FmodRel rb.simd.v0 rb.simd.v1 rb'.simd.v0⌝

/-- Callee contract for `scalbnl` (definitionally equal to `Math.scalbnlSpec stackNeed`). -/
@[expose] def fsScalbnlSpec (stackNeed : Nat := 336) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post rb rb' := ⌜F128ResultEq (scalbnlModelStd rb.simd.v0 (BitVec.truncate 32 rb.x0)) rb'.simd.v0⌝

/-- Callee contract for `__eqtf2` / `__netf2` (definitionally equal to `F128.cmptf2Spec` at `48`). -/
@[expose] def fsCmpLeSpec (stackNeed : Nat := 48) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post rb rb' := ⌜rb'.x0 = (f128CmpLe rb.simd.v0 rb.simd.v1).zeroExtend 64⌝

/-- Callee contract for `__getf2` (definitionally equal to `F128.getf2Spec` at `48`). -/
@[expose] def fsCmpGeSpec (stackNeed : Nat := 48) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post rb rb' := ⌜rb'.x0 = (f128CmpGe rb.simd.v0 rb.simd.v1).zeroExtend 64⌝

/-- Callee contract for `__floatsitf` (definitionally equal to `F128.floatsitfSpec` at `32`). -/
@[expose] def fsFloatsitfSpec (stackNeed : Nat := 32) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post rb rb' := ⌜rb'.simd.v0 = f128OfInt32 (rb.x0.truncate 32)⌝

/-- Callee contract for `__floatunsitf` (definitionally equal to `F128.floatunsitfSpec` at `32`). -/
@[expose] def fsFloatunsitfSpec (stackNeed : Nat := 32) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post rb rb' := ⌜rb'.simd.v0 = f128OfUInt32 (rb.x0.truncate 32)⌝

/-- Callee contract for `__extenddftf2` (definitionally equal to `F128.extenddftf2Spec` at `32`). -/
@[expose] def fsExtenddftf2Spec (stackNeed : Nat := 32) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post rb rb' := ⌜rb'.simd.v0 = f64ToF128 (rb.simd.v0.truncate 64)⌝

/-- Callee contract for `__extendsftf2` (definitionally equal to `F128.extendsftf2Spec` at `32`). -/
@[expose] def fsExtendsftf2Spec (stackNeed : Nat := 32) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post rb rb' := ⌜rb'.simd.v0 = f32ToF128 (rb.simd.v0.truncate 32)⌝

/-- Callee contract for `__trunctfdf2` (definitionally equal to `F128.trunctfdf2Spec` at `32`). -/
@[expose] def fsTrunctfdf2Spec (stackNeed : Nat := 32) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post rb rb' := ⌜rb'.simd.v0.truncate 64 = f128ToF64 rb.simd.v0⌝

/-- Callee contract for `fabsl` (definitionally equal to `F128.fabsf128Spec` at `32`). -/
@[expose] def fsFabslSpec (stackNeed : Nat := 32) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post rb rb' := ⌜rb'.simd.v0 = f128Abs rb.simd.v0⌝

/-- Callee contract for `copysignl` (definitionally equal to `F128.copysignlSpec` at `48`). -/
@[expose] def fsCopysignlSpec (stackNeed : Nat := 48) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post rb rb' := ⌜rb'.simd.v0 = f128Copysign rb.simd.v0 rb.simd.v1⌝

/-- Callee contract for `scalbn` (definitionally equal to `Math.scalbnSpec` at `0`). -/
@[expose] def fsScalbnSpec (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post rb rb' :=
    ⌜rb'.simd.v0.truncate 64 = scalbnF64Model (rb.simd.v0.truncate 64) (rb.x0.truncate 32)⌝

/-- Callee contract for `___errno_location` (definitionally equal to `errnoLocationSpec tp` at `0`). -/
@[expose] def fsErrnoLocationSpec (tp : BitVec 64) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre _ := tpidrOwn .discarded tp
  post _ rb' := tpidrOwn .discarded tp ∗ ⌜rb'.x0 = tp - 0xa4#64⌝

#derive_abi_frames fsAddSpec
#derive_abi_frames fsSubSpec
#derive_abi_frames fsMulSpec
#derive_abi_frames fsDivSpec
#derive_abi_frames fsFmodSpec
#derive_abi_frames fsScalbnlSpec
#derive_abi_frames fsCmpLeSpec
#derive_abi_frames fsCmpGeSpec
#derive_abi_frames fsFloatsitfSpec
#derive_abi_frames fsFloatunsitfSpec
#derive_abi_frames fsExtenddftf2Spec
#derive_abi_frames fsExtendsftf2Spec
#derive_abi_frames fsTrunctfdf2Spec
#derive_abi_frames fsFabslSpec
#derive_abi_frames fsCopysignlSpec
#derive_abi_frames fsScalbnSpec
#derive_abi_frames fsErrnoLocationSpec

/-- Exact stack requirement of `__shlim` (`0` B frame, `0` callees). -/
@[expose] def shlimStackNeed : Nat := 0

/-- Exact stack requirement of `scanexp` (`80` B frame + `shgetcStack`, default `80` B). -/
@[expose] def scanexpStackNeed (shgetcStack : Nat := 0) : Nat :=
  80 + shgetcStack

/-- Exact stack requirement of `hexfloat` (`176` B frame + max callee stack, default `512` B). -/
@[expose] def hexfloatStackNeed (scanexpStack : Nat := 80) (scalbnlStack : Nat := 336) : Nat :=
  176 + Nat.max 320 (Nat.max scanexpStack scalbnlStack)

/-- Exact stack requirement of `__floatscan` (`8368` B frame + max callee stack, default `8992` B). -/
@[expose] def floatscanStackNeed (hexfloatStack : Nat := 512) (fmodlStack : Nat := 624)
    (scalbnlStack : Nat := 336) : Nat :=
  8368 + Nat.max 320 (Nat.max hexfloatStack (Nat.max fmodlStack scalbnlStack))

/-- Exact stack requirement of `strtox` (`288` B frame + `floatscanStack`, default `9280` B). -/
@[expose] def strtoxStackNeed (floatscanStack : Nat := 8992) : Nat :=
  288 + floatscanStack

/-- Exact stack requirement of `strtod` (`16` B frame + `max strtoxStack 32`, default `9296` B). -/
@[expose] def strtodStackNeed (strtoxStack : Nat := 9280) : Nat :=
  16 + Nat.max strtoxStack 32

/-- Exact stack requirement of `strtold` (`0` B frame, tail-calls `strtox`, default `9280` B). -/
@[expose] def strtoldStackNeed (strtoxStack : Nat := 9280) : Nat :=
  strtoxStack

/-! ## 4. Canonical `AbiSpec`s for All 7 Functions -/

/-- Canonical AAPCS64 contract for musl `__shlim(FILE *f, off_t lim)` (`0` B stack). -/
@[expose] def shlimSpec (fPtr rpos rend buf : BitVec 64) : AbiSpec where
  stackNeed := shlimStackNeed
  pre rb :=
    ⌜rb.x0 = fPtr⌝ ∗
    shFilePreShlim fPtr rpos rend buf
  post rb _ :=
    let lim := rb.x1
    let shend' := if lim ≠ 0#64 ∧ BitVec.slt lim (rend - rpos) then rpos + lim else rend
    shFileMem fPtr rpos rend buf shend' lim (buf - rpos)

/-- Canonical AAPCS64 contract for musl `scanexp(FILE *f, int pok)` (`80` B stack). -/
@[expose] def scanexpSpec (fPtr bufPtr : BitVec 64) (bs : List (BitVec 8))
    (pos : Nat) (shcnt : BitVec 64) (stackNeed : Nat := scanexpStackNeed)
    (dq : Dfrac := .discarded) : AbiSpec where
  stackNeed := stackNeed
  pre rb :=
    ⌜rb.x0 = fPtr ∧ ShStringValid bufPtr bs pos⌝ ∗
    shFileMem fPtr (bufPtr + BitVec.ofNat 64 pos) 0xffffffffffffffff#64
      bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
    ptsTo bufPtr dq bs
  post rb rb' :=
    let res := scanexpPure (bs.drop pos) (rb.x1.truncate 32)
    ⌜rb'.x0 = res.1 ∧ pos + res.2 < bs.length⌝ ∗
    shFileMem fPtr (bufPtr + BitVec.ofNat 64 (pos + res.2)) 0xffffffffffffffff#64
      bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
    ptsTo bufPtr dq bs

/-- Canonical AAPCS64 contract for musl `hexfloat(FILE *f, int bits, int emin, int sign, int pok)`.
    `pos` is the byte offset immediately after the `"0x"` / `"0X"` prefix (so `2 ≤ pos`), and
    `hexfloatPure.consumed` includes those 2 prefix bytes (so `rpos' = bufPtr + (pos - 2 + consumed)`). -/
@[expose] def hexfloatSpec (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (pos : Nat) (shcnt : BitVec 64) (oldErrno : BitVec 32)
    (stackNeed : Nat := hexfloatStackNeed) (dq : Dfrac := .discarded) : AbiSpec where
  stackNeed := stackNeed
  pre rb :=
    ⌜rb.x0 = fPtr ∧ 2 ≤ pos ∧ ShStringValid bufPtr bs pos ∧
      HexfloatArgsValid (rb.x1.truncate 32) (rb.x2.truncate 32) (rb.x3.truncate 32)⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
    shFileMem fPtr (bufPtr + BitVec.ofNat 64 pos) 0xffffffffffffffff#64
      bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
    ptsTo bufPtr dq bs
  post rb rb' :=
    let res := hexfloatPure muslF128Ops (bs.drop pos)
      (rb.x1.truncate 32) (rb.x2.truncate 32) (rb.x3.truncate 32) (rb.x4.truncate 32)
    let rpos' := bufPtr + BitVec.ofNat 64 (pos - 2 + res.consumed)
    let shcnt' := if res.didResetShlim then bufPtr - rpos' else shcnt
    ⌜rb'.simd.v0 = res.retVal ∧ pos - 2 + res.consumed < bs.length⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsToU32 (tp - 0xa4#64) .full (res.errnoOpt.getD oldErrno) ∗
    shFileMem fPtr rpos' 0xffffffffffffffff#64 bufPtr 0xffffffffffffffff#64 0#64 shcnt' ∗
    ptsTo bufPtr dq bs

/-- Canonical AAPCS64 contract for musl `__floatscan(FILE *f, int prec, int pok)`. -/
@[expose] def floatscanSpec (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (pos : Nat) (shcnt : BitVec 64) (oldErrno : BitVec 32)
    (stackNeed : Nat := floatscanStackNeed) (dq : Dfrac := .discarded) : AbiSpec where
  stackNeed := stackNeed
  pre rb :=
    ⌜rb.x0 = fPtr ∧ ShStringValid bufPtr bs pos⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
    shFileMem fPtr (bufPtr + BitVec.ofNat 64 pos) 0xffffffffffffffff#64
      bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
    ptsTo bufPtr dq bs
  post rb rb' :=
    let res := floatscanPure muslF128Ops (bs.drop pos) (rb.x1.truncate 32) (rb.x2.truncate 32)
    let rpos' := bufPtr + BitVec.ofNat 64 (pos + res.consumed)
    let shcnt' := if res.didResetShlim then bufPtr - rpos' else shcnt
    ⌜rb'.simd.v0 = res.retVal ∧ pos + res.consumed < bs.length⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsToU32 (tp - 0xa4#64) .full (res.errnoOpt.getD oldErrno) ∗
    shFileMem fPtr rpos' 0xffffffffffffffff#64 bufPtr 0xffffffffffffffff#64 0#64 shcnt' ∗
    ptsTo bufPtr dq bs

/-- Canonical AAPCS64 contract for musl `strtox(const char *s, char **p, int prec)`.
    Supports both `endPtr = 0#64` (`NULL`) and non-null writable `endPtr`. -/
@[expose] def strtoxSpec (sPtr endPtr tp : BitVec 64) (bs : List (BitVec 8))
    (oldErrno : BitVec 32) (stackNeed : Nat := strtoxStackNeed)
    (dq : Dfrac := .discarded) : AbiSpec where
  stackNeed := stackNeed
  pre rb :=
    ⌜rb.x0 = sPtr ∧ rb.x1 = endPtr ∧ ShStringValid sPtr bs 0⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
    ptsTo sPtr dq bs ∗
    optEndPtrPre endPtr
  post rb rb' :=
    let res := strtoxPure muslF128Ops bs (rb.x2.truncate 32) oldErrno
    ⌜rb'.simd.v0 = res.retVal ∧ res.consumed < bs.length⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsToU32 (tp - 0xa4#64) .full res.errnoOut ∗
    ptsTo sPtr dq bs ∗
    optEndPtrPost endPtr (sPtr + BitVec.ofNat 64 res.consumed)

/-- Canonical AAPCS64 contract for musl `strtod(const char *s, char **p)`.
    Returns the `binary64` result in `d0` (`rb'.simd.v0.truncate 64`) and supports both `NULL` and
    non-null writable `endPtr`. -/
@[expose] def strtodSpec (sPtr endPtr tp : BitVec 64) (bs : List (BitVec 8))
    (oldErrno : BitVec 32) (stackNeed : Nat := strtodStackNeed)
    (dq : Dfrac := .discarded) : AbiSpec where
  stackNeed := stackNeed
  pre rb :=
    ⌜rb.x0 = sPtr ∧ rb.x1 = endPtr ∧ ShStringValid sPtr bs 0⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
    ptsTo sPtr dq bs ∗
    optEndPtrPre endPtr
  post _ rb' :=
    let res := strtodPure muslF128Ops bs oldErrno
    ⌜rb'.simd.v0.truncate 64 = res.retVal ∧ res.consumed < bs.length⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsToU32 (tp - 0xa4#64) .full res.errnoOut ∗
    ptsTo sPtr dq bs ∗
    optEndPtrPost endPtr (sPtr + BitVec.ofNat 64 res.consumed)

/-- Canonical AAPCS64 contract for musl `strtold(const char *s, char **p)`.
    Returns the `binary128` result in `q0` (`rb'.simd.v0`) and supports both `NULL` and non-null
    writable `endPtr`. -/
@[expose] def strtoldSpec (sPtr endPtr tp : BitVec 64) (bs : List (BitVec 8))
    (oldErrno : BitVec 32) (stackNeed : Nat := strtoldStackNeed)
    (dq : Dfrac := .discarded) : AbiSpec where
  stackNeed := stackNeed
  pre rb :=
    ⌜rb.x0 = sPtr ∧ rb.x1 = endPtr ∧ ShStringValid sPtr bs 0⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
    ptsTo sPtr dq bs ∗
    optEndPtrPre endPtr
  post _ rb' :=
    let res := strtoldPure muslF128Ops bs oldErrno
    ⌜rb'.simd.v0 = res.retVal ∧ res.consumed < bs.length⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsToU32 (tp - 0xa4#64) .full res.errnoOut ∗
    ptsTo sPtr dq bs ∗
    optEndPtrPost endPtr (sPtr + BitVec.ofNat 64 res.consumed)

#derive_abi_frames shlimSpec
#derive_abi_frames scanexpSpec
#derive_abi_frames hexfloatSpec
#derive_abi_frames floatscanSpec
#derive_abi_frames strtoxSpec
#derive_abi_frames strtodSpec
#derive_abi_frames strtoldSpec

/-! ## 5. Ring-Buffer `uint32_t` Array Helpers (`ptsToWords32`) -/

/-- Contiguous writable array of little-endian 32-bit unsigned words (`uint32_t[n]`) at `base`. -/
@[expose] def ptsToWords32 (base : BitVec 64) (arr : List (BitVec 32)) : SepProp :=
  ptsTo base .full (arr.flatMap leBytes32)

/-- Group a byte list into little-endian 32-bit words (consuming 4 bytes per word). -/
@[expose] def bytesToWords32 : List (BitVec 8) → List (BitVec 32)
  | b0 :: b1 :: b2 :: b3 :: rest => (b3 ++ b2 ++ b1 ++ b0) :: bytesToWords32 rest
  | _ => []

theorem leBytes32_of_bytes (b0 b1 b2 b3 : BitVec 8) :
    leBytes32 (b3 ++ b2 ++ b1 ++ b0) = [b0, b1, b2, b3] := by
  simp only [leBytes32, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add,
      BitVec.getLsbD_append, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append]
    split; · omega
    split; · exact congrArg b1.getLsbD (by omega)
    omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append]
    split; · omega
    split; · omega
    split; · exact congrArg b2.getLsbD (by omega)
    omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append]
    split; · omega
    split; · omega
    split; · omega
    exact congrArg b3.getLsbD (by omega)

theorem bytesToWords32_length :
    ∀ {bs : List (BitVec 8)} {n : Nat}, bs.length = 4 * n →
      (bytesToWords32 bs).length = n
  | [], 0, _ => rfl
  | [], n + 1, h => by simp at h
  | [_], _, h => by simp at h; omega
  | [_, _], _, h => by simp at h; omega
  | [_, _, _], _, h => by simp at h; omega
  | b0 :: b1 :: b2 :: b3 :: rest, n + 1, h => by
    simp only [List.length_cons] at h
    simp only [bytesToWords32, List.length_cons]
    exact congrArg (· + 1) (bytesToWords32_length (n := n) (by omega))
  | _ :: _ :: _ :: _ :: _, 0, h => by simp at h

theorem flatMap_leBytes32_bytesToWords32 :
    ∀ {bs : List (BitVec 8)} {n : Nat}, bs.length = 4 * n →
      (bytesToWords32 bs).flatMap leBytes32 = bs
  | [], 0, _ => rfl
  | [], n + 1, h => by simp at h
  | [_], _, h => by simp at h; omega
  | [_, _], _, h => by simp at h; omega
  | [_, _, _], _, h => by simp at h; omega
  | b0 :: b1 :: b2 :: b3 :: rest, n + 1, h => by
    simp only [List.length_cons] at h
    simp only [bytesToWords32, List.flatMap_cons, leBytes32_of_bytes, List.cons_append,
      List.nil_append]
    rw [flatMap_leBytes32_bytesToWords32 (n := n) (by omega)]
  | _ :: _ :: _ :: _ :: _, 0, h => by simp at h

theorem flatMap_leBytes32_length (arr : List (BitVec 32)) :
    (arr.flatMap leBytes32).length = 4 * arr.length := by
  induction arr with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
    have h4 : (leBytes32 w).length = 4 := by simp [leBytes32]
    omega

/-- Convert a materialized `4 * n`-byte `ptsTo` buffer (e.g. from `prog_materialize` on
    `ptsToUninit xBase 8192`) into `ptsToWords32` of length `n`. -/
theorem ptsTo_to_ptsToWords32 {base : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (h : bs.length = 4 * n) :
    ptsTo base .full bs ⊢
      ∃ₛ arr : List (BitVec 32), ⌜arr.length = n⌝ ∗ ptsToWords32 base arr := by
  refine Entails.trans ?_ (sepExists_intro _ (bytesToWords32 bs))
  unfold ptsToWords32
  rw [flatMap_leBytes32_bytesToWords32 h]
  have hemp : ptsTo base .full bs ⊢ emp ∗ ptsTo base .full bs := by sep_perm
  exact Entails.trans hemp
    (sepConj_mono (pure_intro (bytesToWords32_length h)) (Entails.refl _))

/-- Reclaim a `ptsToWords32` buffer back into `|==> ptsToUninit base (4 * arr.length)`. -/
theorem ptsToWords32_to_uninit (base : BitVec 64) (arr : List (BitVec 32)) :
    ptsToWords32 base arr ⊢ |==> ptsToUninit base (4 * arr.length) :=
  stackFrame_ptsTo_to_uninit_len (flatMap_leBytes32_length arr)

/-- Read-only focus of element `i < arr.length` inside `ptsToWords32`. -/
theorem ptsToWords32_focus_ro {base addr : BitVec 64} {arr : List (BitVec 32)} {i : Nat}
    (hi : i < arr.length) (h264 : 4 * arr.length ≤ 2 ^ 64)
    (haddr : addr = base + BitVec.ofNat 64 (4 * i)) :
    ptsToWords32 base arr ⊢
      ptsToU32 addr .full (arr[i]'hi) ∗
      (ptsToU32 addr .full (arr[i]'hi) -∗ ptsToWords32 base arr) := by
  have henc : ∀ x ∈ arr, (leBytes32 x).length = 4 := fun _ _ => by simp [leBytes32]
  unfold ptsToWords32 ptsToU32
  rw [ptsTo_flatMap_eq_PtsToArray henc h264]
  exact PtsToArray_focus_ro hi haddr

/-- Read-write focus of element `i < arr.length` inside `ptsToWords32`. -/
theorem ptsToWords32_focus_rw {base addr : BitVec 64} {arr : List (BitVec 32)} {i : Nat}
    (hi : i < arr.length) (h264 : 4 * arr.length ≤ 2 ^ 64)
    (haddr : addr = base + BitVec.ofNat 64 (4 * i)) :
    ptsToWords32 base arr ⊢
      ptsToU32 addr .full (arr[i]'hi) ∗
      (∀ₛ v : BitVec 32, ptsToU32 addr .full v -∗ ptsToWords32 base (arr.set i v)) := by
  have henc : ∀ x ∈ arr, (leBytes32 x).length = 4 := fun _ _ => by simp [leBytes32]
  unfold ptsToWords32 ptsToU32
  rw [ptsTo_flatMap_eq_PtsToArray henc h264]
  refine Entails.trans (PtsToArray_focus_rw hi haddr) (sepConj_mono (Entails.refl _) ?_)
  refine sepForall_intro fun v => Entails.trans (sepForall_elim _ v) ?_
  have henc' : ∀ x ∈ arr.set i v, (leBytes32 x).length = 4 := fun _ _ => by simp [leBytes32]
  have h264' : 4 * (arr.set i v).length ≤ 2 ^ 64 := by simpa using h264
  rw [ptsTo_flatMap_eq_PtsToArray henc' h264']
  exact Entails.refl _

theorem ringSet_length (arr : List (BitVec 32)) (i : Nat) (v : BitVec 32) :
    (ringSet arr i v).length = arr.length := by
  simp [ringSet]

/-- Read-only ring-buffer focus at index `i % 2048` for `decfloat`'s `uint32_t x[2048]`. -/
theorem ptsToWords32_ring_focus_ro {base addr : BitVec 64} {arr : List (BitVec 32)}
    (hlen : arr.length = 2048) (i : Nat)
    (haddr : addr = base + BitVec.ofNat 64 (4 * (i % 2048))) :
    ptsToWords32 base arr ⊢
      ptsToU32 addr .full (ringGet arr i) ∗
      (ptsToU32 addr .full (ringGet arr i) -∗ ptsToWords32 base arr) := by
  have hi : i % 2048 < arr.length := by omega
  have h264 : 4 * arr.length ≤ 2 ^ 64 := by omega
  have hget : arr[i % 2048]'hi = ringGet arr i := by
    simp [ringGet, List.getD, List.getElem?_eq_getElem hi]
  simpa only [hget] using ptsToWords32_focus_ro hi h264 haddr

/-- Read-write ring-buffer focus at index `i % 2048` for `decfloat`'s `uint32_t x[2048]`. -/
theorem ptsToWords32_ring_focus_rw {base addr : BitVec 64} {arr : List (BitVec 32)}
    (hlen : arr.length = 2048) (i : Nat)
    (haddr : addr = base + BitVec.ofNat 64 (4 * (i % 2048))) :
    ptsToWords32 base arr ⊢
      ptsToU32 addr .full (ringGet arr i) ∗
      (∀ₛ v : BitVec 32, ptsToU32 addr .full v -∗ ptsToWords32 base (ringSet arr i v)) := by
  have hi : i % 2048 < arr.length := by omega
  have h264 : 4 * arr.length ≤ 2 ^ 64 := by omega
  have hget : arr[i % 2048]'hi = ringGet arr i := by
    simp [ringGet, List.getD, List.getElem?_eq_getElem hi]
  simpa only [hget, ringSet] using ptsToWords32_focus_rw hi h264 haddr

/-! ## 6. IEEE-754 `binary128` Non-NaN & `F128ResultEq` Helpers -/

/-- True iff `x` is a finite `binary128` number (zero, subnormal, or normal; neither `±∞` nor NaN). -/
@[expose] def f128IsFinite (x : BitVec 128) : Bool :=
  f128Exp x != 0x7fff#15

theorem f128ResultEq_eq_of_not_nan {expected actual : BitVec 128}
    (h : F128ResultEq expected actual) (hNotNaN : f128IsNaN expected = false) :
    actual = expected := by
  unfold F128ResultEq at h
  simpa [hNotNaN] using h

theorem f128IsNaN_of_isFinite {x : BitVec 128} (h : f128IsFinite x = true) :
    f128IsNaN x = false := by
  unfold f128IsFinite at h
  unfold f128IsNaN
  have hne : f128Exp x ≠ 0x7fff#15 := by simpa using h
  simp [hne]

theorem f128IsInf_of_isFinite {x : BitVec 128} (h : f128IsFinite x = true) :
    f128IsInf x = false := by
  unfold f128IsFinite at h
  unfold f128IsInf
  have hne : f128Exp x ≠ 0x7fff#15 := by simpa using h
  simp [hne]

theorem f128IsFinite_neg (x : BitVec 128) : f128IsFinite (f128Neg x) = f128IsFinite x := by
  have hEq : f128Exp (f128Neg x) = f128Exp x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    unfold f128Exp f128Neg
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_xor,
      BitVec.getLsbD_append]
    have hge : ¬ (112 + i < 64) := by omega
    simp only [hge, ↓reduceIte]
    have hhi : (0x8000000000000000#64 : BitVec 64) = 1#64 <<< 63 := rfl
    rw [hhi, BitVec.getLsbD_shiftLeft]
    have hlt : 112 + i - 64 < 63 := by omega
    simp [hlt]
  simp only [f128IsFinite, hEq]

theorem f128IsFinite_abs (x : BitVec 128) : f128IsFinite (f128Abs x) = f128IsFinite x := by
  have hEq : f128Exp (f128Abs x) = f128Exp x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    unfold f128Exp f128Abs
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_and]
    have hmask : (0x7fffffffffffffffffffffffffffffff#128 : BitVec 128) =
        (0x7fffffffffffffff#64 ++ 0xffffffffffffffff#64) := rfl
    rw [hmask, BitVec.getLsbD_append]
    have hge : ¬ (112 + i < 64) := by omega
    simp only [hge, ↓reduceIte]
    have hhi : (0x7fffffffffffffff#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 63 - 1) := rfl
    rw [hhi, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    have hlt1 : 112 + i - 64 < 63 := by omega
    have hlt2 : 112 + i - 64 < 64 := by omega
    simp [hlt1, hlt2]
  simp only [f128IsFinite, hEq]

theorem f128IsFinite_copysign (x y : BitVec 128) :
    f128IsFinite (f128Copysign x y) = f128IsFinite x := by
  unfold f128IsFinite f128Exp f128Copysign
  have hEq : (f128Abs x ||| (y &&& 0x80000000000000000000000000000000#128)).extractLsb' 112 15 =
      (f128Abs x).extractLsb' 112 15 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_or,
      BitVec.getLsbD_and]
    have hmask : (0x80000000000000000000000000000000#128 : BitVec 128) =
        (0x8000000000000000#64 ++ 0#64) := rfl
    rw [hmask, BitVec.getLsbD_append]
    have hge : ¬ (112 + i < 64) := by omega
    simp only [hge, ↓reduceIte]
    have hhi : (0x8000000000000000#64 : BitVec 64) = 1#64 <<< 63 := rfl
    rw [hhi, BitVec.getLsbD_shiftLeft]
    have hlt : 112 + i - 64 < 63 := by omega
    simp [hlt]
  rw [hEq]
  exact f128IsFinite_abs x

end -- public section

private theorem f128IsFinite_of_exp_mant (k m : Nat) (hk : k < 32) (hm : m < 2 ^ 112) :
    f128IsFinite (BitVec.ofNat 128 ((16383 + k) * 2 ^ 112 + m)) = true := by
  have hlt128 : (16383 + k) * 2 ^ 112 + m < 2 ^ 128 :=
    calc (16383 + k) * 2 ^ 112 + m
        < (16383 + k) * 2 ^ 112 + 2 ^ 112 := Nat.add_lt_add_left hm _
      _ = (16383 + k + 1) * 2 ^ 112 := by rw [Nat.add_mul (16383 + k) 1, Nat.one_mul]
      _ ≤ 2 ^ 16 * 2 ^ 112 := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ 128 := (Nat.pow_add 2 16 112).symm
  have hexp : (f128Exp (BitVec.ofNat 128 ((16383 + k) * 2 ^ 112 + m))).toNat = 16383 + k := by
    unfold f128Exp
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt128,
        Nat.shiftRight_eq_div_pow, Nat.mul_comm (16383 + k),
        Nat.mul_add_div (Nat.two_pow_pos 112), Nat.div_eq_of_lt hm, Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)
  unfold f128IsFinite
  simp only [bne_iff_ne, ne_eq]
  intro heq
  have hto := congrArg BitVec.toNat heq
  rw [hexp] at hto
  have h32767 : (0x7fff#15 : BitVec 15).toNat = 32767 := rfl
  omega

private theorem f128_lo64_zero_of_exp_mant (k d : Nat) (hk : k < 32) :
    (BitVec.ofNat 128 ((16383 + k) * 2 ^ 112 + d * 2 ^ (112 - k))).extractLsb' 0 64 = 0#64 := by
  have hdvd1 : 2 ^ 64 ∣ (16383 + k) * 2 ^ 112 :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_mul_left _ _)
  have hdvd2 : 2 ^ 64 ∣ d * 2 ^ (112 - k) :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_mul_left _ _)
  have hdvd : 2 ^ 64 ∣ ((16383 + k) * 2 ^ 112 + d * 2 ^ (112 - k)) :=
    Nat.dvd_add hdvd1 hdvd2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)), Nat.mod_eq_zero_of_dvd hdvd]
  rfl

public section

theorem f128IsFinite_ofUInt32 (u : BitVec 32) : f128IsFinite (f128OfUInt32 u) = true := by
  unfold f128OfUInt32
  split
  · rfl
  · rename_i hne
    have huNe : u ≠ 0#32 := by simpa using hne
    have huNe0 : u.toNat ≠ 0 := fun h0 => huNe (BitVec.eq_of_toNat_eq (by simpa using h0))
    have hlog : Nat.log2 u.toNat < 32 := (Nat.log2_lt huNe0).mpr u.isLt
    have hlt2 : u.toNat < 2 ^ (Nat.log2 u.toNat + 1) := Nat.lt_log2_self
    have h1 : u.toNat - 2 ^ Nat.log2 u.toNat < 2 ^ Nat.log2 u.toNat := by
      rw [Nat.pow_succ] at hlt2; omega
    have hrem : (u.toNat - 2 ^ Nat.log2 u.toNat) * 2 ^ (112 - Nat.log2 u.toNat) < 2 ^ 112 :=
      calc (u.toNat - 2 ^ Nat.log2 u.toNat) * 2 ^ (112 - Nat.log2 u.toNat)
          < 2 ^ Nat.log2 u.toNat * 2 ^ (112 - Nat.log2 u.toNat) :=
            Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
        _ = 2 ^ 112 := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    exact f128IsFinite_of_exp_mant _ _ hlog hrem

theorem f128IsFinite_ofInt32 (s : BitVec 32) : f128IsFinite (f128OfInt32 s) = true := by
  unfold f128OfInt32
  split
  · rfl
  · split
    · have hfin := f128IsFinite_ofUInt32 (-s)
      unfold f128IsFinite f128Exp at hfin ⊢
      have heq : (1#128 <<< 127 ||| f128OfUInt32 (-s)).extractLsb' 112 15 =
          (f128OfUInt32 (-s)).extractLsb' 112 15 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_or,
          BitVec.getLsbD_shiftLeft]
        have hlt : 112 + i < 127 := by omega
        simp [hlt]
      rwa [heq]
    · simpa using f128IsFinite_ofUInt32 s

theorem f128OfUInt32_lo64_zero (u : BitVec 32) :
    (f128OfUInt32 u).extractLsb' 0 64 = 0#64 := by
  unfold f128OfUInt32
  split
  · rfl
  · rename_i hne
    have huNe : u ≠ 0#32 := by simpa using hne
    have huNe0 : u.toNat ≠ 0 := fun h0 => huNe (BitVec.eq_of_toNat_eq (by simpa using h0))
    have hlog : Nat.log2 u.toNat < 32 := (Nat.log2_lt huNe0).mpr u.isLt
    exact f128_lo64_zero_of_exp_mant _ _ hlog

theorem f128OfInt32_lo64_zero (s : BitVec 32) :
    (f128OfInt32 s).extractLsb' 0 64 = 0#64 := by
  unfold f128OfInt32
  split
  · rfl
  · split
    · have h0 := f128OfUInt32_lo64_zero (-s)
      have heq : (1#128 <<< 127 ||| f128OfUInt32 (-s)).extractLsb' 0 64 =
          (f128OfUInt32 (-s)).extractLsb' 0 64 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_or,
          BitVec.getLsbD_shiftLeft, Nat.zero_add]
        have hlt : i < 127 := by omega
        simp [hlt]
      rwa [heq]
    · simpa using f128OfUInt32_lo64_zero s

end -- public section

private theorem f128IsNaN_of_packNat (sign : Bool) (exp frac : Nat)
    (hexp : exp < 0x7fff) :
    f128IsNaN (BitVec.ofNat 128 (fpFormat128.packNat sign exp frac)) = false := by
  have hexpEq : f128Exp (BitVec.ofNat 128 (fpFormat128.packNat sign exp frac)) =
      BitVec.ofNat 15 exp := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    unfold f128Exp AsmCore.FpFormat.packNat fpFormat128
    have hs : Nat.testBit (if sign then 1 <<< (15 + 112) else 0) (112 + i) = false := by
      cases sign
      · exact Nat.zero_testBit _
      · simp only [↓reduceIte]
        rw [Nat.testBit_shiftLeft]
        have hlt127 : ¬ (112 + i ≥ 15 + 112) := by omega
        simp [hlt127]
    have hm : Nat.testBit (frac % (1 <<< 112)) (112 + i) = false := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos 112))
        (Nat.pow_le_pow_right (by omega) (by omega)))
    have he : Nat.testBit ((exp % (1 <<< 15)) <<< 112) (112 + i) = Nat.testBit exp i := by
      rw [Nat.testBit_shiftLeft]
      have hge112 : 112 + i ≥ 112 := by omega
      have hsub112 : 112 + i - 112 = i := by omega
      rw [decide_eq_true hge112, Bool.true_and, hsub112, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.mod_eq_of_lt (by omega)]
    have hlt128 : 112 + i < 128 := by omega
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and,
      BitVec.getLsbD_ofNat, decide_eq_true hlt128, Bool.true_and,
      BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and,
      Nat.testBit_or, Nat.testBit_or, hs, he, hm]
    simp
  unfold f128IsNaN
  rw [hexpEq]
  have hne : BitVec.ofNat 15 exp ≠ 0x7fff#15 := by
    intro h
    have hto := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at hto
    have hmod : exp % 2 ^ 15 = exp := Nat.mod_eq_of_lt (by omega)
    omega
  simp [hne]

private theorem f128IsNaN_of_packZero (sign : Bool) :
    f128IsNaN (BitVec.ofNat 128 (fpFormat128.packZero sign)) = false :=
  f128IsNaN_of_packNat sign 0 0 (by decide)

private theorem f128IsNaN_of_packInf (sign : Bool) :
    f128IsNaN (BitVec.ofNat 128 (fpFormat128.packInf sign)) = false := by
  have hmant : f128Mant (BitVec.ofNat 128 (fpFormat128.packInf sign)) = 0#112 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    unfold f128Mant AsmCore.FpFormat.packInf AsmCore.FpFormat.packNat fpFormat128
    have hs : Nat.testBit (if sign then 1 <<< (15 + 112) else 0) i = false := by
      cases sign
      · exact Nat.zero_testBit _
      · simp only [↓reduceIte]
        rw [Nat.testBit_shiftLeft]
        have hlt : ¬ (i ≥ 15 + 112) := by omega
        simp [hlt]
    have he : Nat.testBit ((fpFormat128.maxExp % (1 <<< 15)) <<< 112) i = false := by
      rw [Nat.testBit_shiftLeft]
      have hlt : ¬ (i ≥ 112) := by omega
      simp [hlt]
    have hm : Nat.testBit (0 % (1 <<< 112)) i = false := by
      rw [Nat.zero_mod]; exact Nat.zero_testBit _
    have hlt128 : i < 128 := by omega
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, Nat.zero_add,
      BitVec.getLsbD_ofNat, decide_eq_true hlt128, Bool.true_and, BitVec.getLsbD_zero,
      Nat.testBit_or, Nat.testBit_or]
    change (Nat.testBit (if sign then 1 <<< (15 + 112) else 0) i ||
      Nat.testBit ((fpFormat128.maxExp % (1 <<< 15)) <<< 112) i ||
      Nat.testBit (0 % (1 <<< 112)) i) = false
    rw [hs, he, hm]
    rfl
  unfold f128IsNaN
  simp [hmant]

private theorem unpackRaw_exp_eq (x : BitVec 128) :
    (fpFormat128.unpackRaw (@BitVec.toNat fpFormat128.width x)).2.1 = (f128Exp x).toNat := by
  change (fpFormat128.unpackRaw x.toNat).2.1 = (f128Exp x).toNat
  unfold AsmCore.FpFormat.unpackRaw f128Exp fpFormat128
  simp only [BitVec.extractLsb'_toNat]
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]

private theorem unpackRaw_frac_eq (x : BitVec 128) :
    (fpFormat128.unpackRaw (@BitVec.toNat fpFormat128.width x)).2.2 = (f128Mant x).toNat := by
  change (fpFormat128.unpackRaw x.toNat).2.2 = (f128Mant x).toNat
  unfold AsmCore.FpFormat.unpackRaw f128Mant fpFormat128
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]

private theorem unpackFp_not_nan_of_isNaN_false {x : BitVec 128}
    (h : f128IsNaN x = false) :
    ∀ snan, fpFormat128.unpackFp x ≠ .nan snan := by
  intro snan hnan
  dsimp only [AsmCore.FpFormat.unpackFp] at hnan
  rw [unpackRaw_exp_eq, unpackRaw_frac_eq] at hnan
  have hmax : fpFormat128.maxExp = 32767 := rfl
  rw [hmax] at hnan
  unfold f128IsNaN at h
  simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq, ne_eq] at h
  by_cases he : (f128Exp x).toNat = 32767
  · by_cases hm : (f128Mant x).toNat = 0
    · simp [he, hm] at hnan
    · rcases h with h1 | h2
      · apply h1; apply BitVec.eq_of_toNat_eq
        have h32767 : (0x7fff#15 : BitVec 15).toNat = 32767 := rfl
        omega
      · have hm0 : (f128Mant x).toNat = 0 := congrArg BitVec.toNat h2
        omega
  · simp [he] at hnan
    split at hnan <;> simp at hnan

private theorem unpackFp_not_inf_of_isInf_false {x : BitVec 128}
    (h : f128IsInf x = false) :
    ∀ s, fpFormat128.unpackFp x ≠ .inf s := by
  intro s hinf
  dsimp only [AsmCore.FpFormat.unpackFp] at hinf
  rw [unpackRaw_exp_eq, unpackRaw_frac_eq] at hinf
  have hmax : fpFormat128.maxExp = 32767 := rfl
  rw [hmax] at hinf
  unfold f128IsInf at h
  simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  by_cases he : (f128Exp x).toNat = 32767
  · by_cases hm : (f128Mant x).toNat = 0
    · rcases h with h1 | h2
      · apply h1; apply BitVec.eq_of_toNat_eq
        have h32767 : (0x7fff#15 : BitVec 15).toNat = 32767 := rfl
        omega
      · apply h2; apply BitVec.eq_of_toNat_eq
        have h0 : (0#112 : BitVec 112).toNat = 0 := rfl
        omega
    · simp [he, hm] at hinf
  · simp [he] at hinf
    split at hinf <;> simp at hinf

private theorem unpackFp_not_zero_of_isZero_false {x : BitVec 128}
    (h : f128IsZero x = false) :
    ∀ s, fpFormat128.unpackFp x ≠ .zero s := by
  intro s hz
  dsimp only [AsmCore.FpFormat.unpackFp] at hz
  rw [unpackRaw_exp_eq, unpackRaw_frac_eq] at hz
  by_cases h0 : (f128Exp x).toNat = 0 ∧ (f128Mant x).toNat = 0
  · have he0Nat : (f128Exp x).toNat = 0 := h0.1
    have hm0Nat : (f128Mant x).toNat = 0 := h0.2
    have hAbsZero : f128Abs x = 0#128 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      unfold f128Abs
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases h127 : i = 127
      · subst h127
        have hmask : (0x7fffffffffffffffffffffffffffffff#128 : BitVec 128) =
            (0x7fffffffffffffff#64 ++ 0xffffffffffffffff#64) := rfl
        have hbit : (0x7fffffffffffffff#64 ++ 0xffffffffffffffff#64 : BitVec 128).getLsbD 127 = false := by
          decide
        rw [hmask, hbit]
        simp
      · have hxb : x.getLsbD i = false := by
          by_cases h112 : i < 112
          · have hm0 : f128Mant x = 0#112 := BitVec.eq_of_toNat_eq (by simpa using hm0Nat)
            have := congrArg (fun v => v.getLsbD i) hm0
            simpa [f128Mant, BitVec.getLsbD_extractLsb', h112] using this
          · have he0 : f128Exp x = 0#15 := BitVec.eq_of_toNat_eq (by simpa using he0Nat)
            have hi' : i - 112 < 15 := by omega
            have := congrArg (fun v => v.getLsbD (i - 112)) he0
            have hadd : 112 + (i - 112) = i := by omega
            simpa [f128Exp, BitVec.getLsbD_extractLsb', hi', hadd] using this
        simp [hxb]
    unfold f128IsZero at h
    simp [hAbsZero] at h
  · have hne : ((f128Exp x).toNat == 0 && (f128Mant x).toNat == 0) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      exact Classical.not_and_iff_not_or_not.mp h0
    split at hz
    · split at hz <;> simp at hz
    · simp [hne] at hz

private theorem fpProcessNaNs2_none_of_not_nan {a b : BitVec 128}
    (ha : f128IsNaN a = false) (hb : f128IsNaN b = false) :
    fpProcessNaNs2 fpFormat128 a b = none := by
  unfold fpProcessNaNs2
  have hna := unpackFp_not_nan_of_isNaN_false ha
  have hnb := unpackFp_not_nan_of_isNaN_false hb
  cases hua : fpFormat128.unpackFp a with
  | nan sn => exact False.elim (hna sn hua)
  | _ =>
    cases hub : fpFormat128.unpackFp b with
    | nan sn => exact False.elim (hnb sn hub)
    | _ => rfl

private theorem pow2F128Bits_finite_nonzero (k : BitVec 32)
    (hk1 : 1 ≤ k.toNat) (hk2 : k.toNat < 0x7fff) :
    f128IsFinite (pow2F128Bits k) = true ∧ f128IsZero (pow2F128Bits k) = false := by
  have hval : (pow2F128Bits k).toNat = k.toNat * 2 ^ 112 := by
    unfold pow2F128Bits
    simp only [BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod, Nat.shiftLeft_eq,
      BitVec.toNat_shiftLeft, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat,
      Nat.shiftRight_zero, Nat.or_zero]
    have hk16 : k.toNat % 2 ^ 16 = k.toNat := Nat.mod_eq_of_lt (by omega)
    have hk64 : k.toNat % 2 ^ 64 = k.toNat := Nat.mod_eq_of_lt (by omega)
    have hk48 : k.toNat * 2 ^ 48 % 2 ^ 64 = k.toNat * 2 ^ 48 := Nat.mod_eq_of_lt (by omega)
    rw [hk16, hk64, hk48, Nat.mul_assoc]
  have hexpEq : (f128Exp (pow2F128Bits k)).toNat = k.toNat := by
    unfold f128Exp
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hval]
    rw [Nat.mul_div_cancel _ (Nat.two_pow_pos 112)]
    exact Nat.mod_eq_of_lt (by omega)
  constructor
  · unfold f128IsFinite
    simp only [bne_iff_ne, ne_eq]
    intro heq
    have hto := congrArg BitVec.toNat heq
    have h32767 : (0x7fff#15 : BitVec 15).toNat = 32767 := rfl
    omega
  · unfold f128IsZero
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro heq
    have hfin := congrArg f128Exp heq
    have habs : f128Exp (f128Abs (pow2F128Bits k)) = f128Exp (pow2F128Bits k) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      unfold f128Exp f128Abs
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_and]
      have hmask : (0x7fffffffffffffffffffffffffffffff#128 : BitVec 128) =
          (0x7fffffffffffffff#64 ++ 0xffffffffffffffff#64) := rfl
      rw [hmask, BitVec.getLsbD_append]
      have hge : ¬ (112 + i < 64) := by omega
      simp only [hge, ↓reduceIte]
      have hhi : (0x7fffffffffffffff#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 63 - 1) := rfl
      rw [hhi, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
      have hlt1 : 112 + i - 64 < 63 := by omega
      have hlt2 : 112 + i - 64 < 64 := by omega
      simp [hlt1, hlt2]
    rw [habs] at hfin
    have hto := congrArg BitVec.toNat hfin
    have h0 : (f128Exp 0#128).toNat = 0 := by decide
    omega

private theorem f128IsNaN_fpRoundDyadicRN_aux (sign : Bool) (qFinal : Nat) (ulpExp2Final : Int) :
    f128IsNaN (BitVec.ofNat 128
      (if ulpExp2Final > fpFormat128.maxExp2 then
        fpFormat128.packInf sign
      else if qFinal < (1 <<< fpFormat128.fracBits) then
        fpFormat128.packNat sign 0 qFinal
      else
        let biasedExp := (ulpExp2Final - fpFormat128.minExp2 + 1).toNat
        let frac := qFinal - (1 <<< fpFormat128.fracBits)
        fpFormat128.packNat sign biasedExp frac)) = false := by
  split
  · exact f128IsNaN_of_packInf sign
  · rename_i hnotgt
    split
    · exact f128IsNaN_of_packNat sign 0 qFinal (by decide)
    · have hmin : fpFormat128.minExp2 = -16494 := by decide
      have hmax : fpFormat128.maxExp2 = 16271 := by decide
      exact f128IsNaN_of_packNat sign _ _ (by omega)

public section

/-- `fpRoundDyadicRN` over `binary128` never produces NaN. -/
theorem f128IsNaN_fpRoundDyadicRN (sign : Bool) (sig : Nat) (exp2 : Int) (stickyIn : Bool) :
    f128IsNaN (BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 sign sig exp2 stickyIn)) = false := by
  unfold fpRoundDyadicRN
  split
  · exact f128IsNaN_of_packZero sign
  · exact f128IsNaN_fpRoundDyadicRN_aux sign _ _

end

private theorem f128IsNaN_fpAddFiniteDyadicRN_aux (s1 s2 : Bool) (m1A m2A : Nat)
    (expA : Int) (st : Bool) :
    f128IsNaN (BitVec.ofNat 128
      (if s1 == s2 then
        fpRoundDyadicRN fpFormat128 s1 (m1A + m2A) expA st
      else if !st then
        if m1A == m2A then
          fpFormat128.packZero false
        else if m1A > m2A then
          fpRoundDyadicRN fpFormat128 s1 (m1A - m2A) expA false
        else
          fpRoundDyadicRN fpFormat128 s2 (m2A - m1A) expA false
      else
        fpRoundDyadicRN fpFormat128 s1 (m1A - m2A - 1) expA true)) = false := by
  split
  · exact f128IsNaN_fpRoundDyadicRN ..
  · split
    · split
      · exact f128IsNaN_of_packZero false
      · split
        · exact f128IsNaN_fpRoundDyadicRN ..
        · exact f128IsNaN_fpRoundDyadicRN ..
    · exact f128IsNaN_fpRoundDyadicRN ..

public section

theorem f128IsNaN_f128Add_of_finite {a b : BitVec 128}
    (ha : f128IsFinite a = true) (hb : f128IsFinite b = true) :
    f128IsNaN (f128Add a b) = false := by
  unfold f128Add fpAddRN
  have hna := f128IsNaN_of_isFinite ha
  have hnb := f128IsNaN_of_isFinite hb
  rw [fpProcessNaNs2_none_of_not_nan hna hnb]
  have hia := unpackFp_not_inf_of_isInf_false (f128IsInf_of_isFinite ha)
  have hib := unpackFp_not_inf_of_isInf_false (f128IsInf_of_isFinite hb)
  have hna' := unpackFp_not_nan_of_isNaN_false hna
  have hnb' := unpackFp_not_nan_of_isNaN_false hnb
  cases hua : fpFormat128.unpackFp a with
  | nan sn => exact False.elim (hna' sn hua)
  | inf s => exact False.elim (hia s hua)
  | zero sA =>
    cases hub : fpFormat128.unpackFp b with
    | nan sn => exact False.elim (hnb' sn hub)
    | inf s => exact False.elim (hib s hub)
    | zero sB => exact f128IsNaN_of_packZero (sA && sB)
    | finite _ _ _ => exact hnb
  | finite sA sigA expA =>
    cases hub : fpFormat128.unpackFp b with
    | nan sn => exact False.elim (hnb' sn hub)
    | inf s => exact False.elim (hib s hub)
    | zero _ => exact hna
    | finite sB sigB expB =>
      unfold fpAddFiniteDyadicRN
      exact f128IsNaN_fpAddFiniteDyadicRN_aux _ _ _ _ _ _

theorem f128IsNaN_f128Sub_of_finite {a b : BitVec 128}
    (ha : f128IsFinite a = true) (hb : f128IsFinite b = true) :
    f128IsNaN (f128Sub a b) = false := by
  unfold f128Sub fpSubRN
  rw [fpProcessNaNs2_none_of_not_nan (f128IsNaN_of_isFinite ha) (f128IsNaN_of_isFinite hb)]
  have hnb : f128IsFinite (fpNegPure fpFormat128 b) = true := by
    have : fpNegPure fpFormat128 b = f128Neg b := by
      unfold fpNegPure f128Neg fpFormat128
      congr 1
    rw [this, f128IsFinite_neg]
    exact hb
  exact f128IsNaN_f128Add_of_finite ha hnb

theorem f128IsNaN_f128Mul_of_finite {a b : BitVec 128}
    (ha : f128IsFinite a = true) (hb : f128IsFinite b = true) :
    f128IsNaN (f128Mul a b) = false := by
  unfold f128Mul fpMulRN
  have hna := f128IsNaN_of_isFinite ha
  have hnb := f128IsNaN_of_isFinite hb
  rw [fpProcessNaNs2_none_of_not_nan hna hnb]
  have hia := unpackFp_not_inf_of_isInf_false (f128IsInf_of_isFinite ha)
  have hib := unpackFp_not_inf_of_isInf_false (f128IsInf_of_isFinite hb)
  have hna' := unpackFp_not_nan_of_isNaN_false hna
  have hnb' := unpackFp_not_nan_of_isNaN_false hnb
  cases hua : fpFormat128.unpackFp a with
  | nan sn => exact False.elim (hna' sn hua)
  | inf s => exact False.elim (hia s hua)
  | zero _ =>
    cases hub : fpFormat128.unpackFp b with
    | nan sn => exact False.elim (hnb' sn hub)
    | inf s => exact False.elim (hib s hub)
    | zero _ => exact f128IsNaN_of_packZero _
    | finite _ _ _ => exact f128IsNaN_of_packZero _
  | finite _ _ _ =>
    cases hub : fpFormat128.unpackFp b with
    | nan sn => exact False.elim (hnb' sn hub)
    | inf s => exact False.elim (hib s hub)
    | zero _ => exact f128IsNaN_of_packZero _
    | finite _ _ _ => exact f128IsNaN_fpRoundDyadicRN ..

theorem f128IsNaN_f128Div_of_finite_nonzero {a b : BitVec 128}
    (ha : f128IsFinite a = true) (hb : f128IsFinite b = true) (hbz : f128IsZero b = false) :
    f128IsNaN (f128Div a b) = false := by
  unfold f128Div fpDivRN
  have hna := f128IsNaN_of_isFinite ha
  have hnb := f128IsNaN_of_isFinite hb
  rw [fpProcessNaNs2_none_of_not_nan hna hnb]
  have hia := unpackFp_not_inf_of_isInf_false (f128IsInf_of_isFinite ha)
  have hib := unpackFp_not_inf_of_isInf_false (f128IsInf_of_isFinite hb)
  have hzb := unpackFp_not_zero_of_isZero_false hbz
  have hna' := unpackFp_not_nan_of_isNaN_false hna
  have hnb' := unpackFp_not_nan_of_isNaN_false hnb
  cases hua : fpFormat128.unpackFp a with
  | nan sn => exact False.elim (hna' sn hua)
  | inf s => exact False.elim (hia s hua)
  | zero _ =>
    cases hub : fpFormat128.unpackFp b with
    | nan sn => exact False.elim (hnb' sn hub)
    | inf s => exact False.elim (hib s hub)
    | zero s => exact False.elim (hzb s hub)
    | finite _ _ _ => exact f128IsNaN_of_packZero _
  | finite _ _ _ =>
    cases hub : fpFormat128.unpackFp b with
    | nan sn => exact False.elim (hnb' sn hub)
    | inf s => exact False.elim (hib s hub)
    | zero s => exact False.elim (hzb s hub)
    | finite _ _ _ => exact f128IsNaN_fpRoundDyadicRN ..

theorem f128IsNaN_f128Fmod_of_finite_nonzero {a b : BitVec 128}
    (ha : f128IsFinite a = true) (hb : f128IsFinite b = true) (hbz : f128IsZero b = false) :
    f128IsNaN (f128Fmod a b) = false := by
  unfold f128Fmod
  have hna := f128IsNaN_of_isFinite ha
  have hnb := f128IsNaN_of_isFinite hb
  have hia := unpackFp_not_inf_of_isInf_false (f128IsInf_of_isFinite ha)
  have hib := unpackFp_not_inf_of_isInf_false (f128IsInf_of_isFinite hb)
  have hzb := unpackFp_not_zero_of_isZero_false hbz
  have hna' := unpackFp_not_nan_of_isNaN_false hna
  have hnb' := unpackFp_not_nan_of_isNaN_false hnb
  cases hua : fpFormat128.unpackFp a with
  | nan sn => exact False.elim (hna' sn hua)
  | inf s => exact False.elim (hia s hua)
  | zero _ =>
    cases hub : fpFormat128.unpackFp b with
    | nan sn => exact False.elim (hnb' sn hub)
    | inf s => exact False.elim (hib s hub)
    | zero s => exact False.elim (hzb s hub)
    | finite _ _ _ => exact f128IsNaN_of_packZero _
  | finite _ _ _ =>
    cases hub : fpFormat128.unpackFp b with
    | nan sn => exact False.elim (hnb' sn hub)
    | inf s => exact False.elim (hib s hub)
    | zero s => exact False.elim (hzb s hub)
    | finite _ _ _ =>
      dsimp only
      split
      · exact f128IsNaN_of_packZero _
      · exact f128IsNaN_fpRoundDyadicRN ..

theorem f128IsNaN_f128Mul_of_not_nan_finite_nonzero {a b : BitVec 128}
    (ha : f128IsNaN a = false) (hb : f128IsFinite b = true) (hbz : f128IsZero b = false) :
    f128IsNaN (f128Mul a b) = false := by
  unfold f128Mul fpMulRN
  have hnb := f128IsNaN_of_isFinite hb
  rw [fpProcessNaNs2_none_of_not_nan ha hnb]
  have hib := unpackFp_not_inf_of_isInf_false (f128IsInf_of_isFinite hb)
  have hzb := unpackFp_not_zero_of_isZero_false hbz
  have hna' := unpackFp_not_nan_of_isNaN_false ha
  have hnb' := unpackFp_not_nan_of_isNaN_false hnb
  cases hua : fpFormat128.unpackFp a with
  | nan sn => exact False.elim (hna' sn hua)
  | inf _ =>
    cases hub : fpFormat128.unpackFp b with
    | nan sn => exact False.elim (hnb' sn hub)
    | inf s => exact False.elim (hib s hub)
    | zero s => exact False.elim (hzb s hub)
    | finite _ _ _ => exact f128IsNaN_of_packInf _
  | zero _ =>
    cases hub : fpFormat128.unpackFp b with
    | nan sn => exact False.elim (hnb' sn hub)
    | inf s => exact False.elim (hib s hub)
    | zero s => exact False.elim (hzb s hub)
    | finite _ _ _ => exact f128IsNaN_of_packZero _
  | finite _ _ _ =>
    cases hub : fpFormat128.unpackFp b with
    | nan sn => exact False.elim (hnb' sn hub)
    | inf s => exact False.elim (hib s hub)
    | zero s => exact False.elim (hzb s hub)
    | finite _ _ _ => exact f128IsNaN_fpRoundDyadicRN ..

theorem f128IsNaN_scalbnlModelStd_of_not_nan {x : BitVec 128} (n : BitVec 32)
    (hx : f128IsNaN x = false) :
    f128IsNaN (scalbnlModelStd x n) = false := by
  unfold scalbnlModelStd scalbnlModel
  have hrange : ∀ m : BitVec 32, -16382 ≤ m.toInt → m.toInt ≤ 16383 →
      1 ≤ (m + 16383#32).toNat ∧ (m + 16383#32).toNat < 0x7fff := by
    intro m hlo hhi
    have hto : (m + 16383#32).toNat = (m.toInt + 16383).toNat := by
      have hm : m.toInt = if m.toNat < 2 ^ 31 then (m.toNat : Int) else (m.toNat : Int) - 2 ^ 32 := by
        rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      split at hm <;> omega
    omega
  have hcPos : f128IsFinite (0x7ffe000000000000#64 ++ 0#64) = true ∧
      f128IsZero (0x7ffe000000000000#64 ++ 0#64) = false := by decide
  have hcNeg : f128IsFinite (0x0072000000000000#64 ++ 0#64) = true ∧
      f128IsZero (0x0072000000000000#64 ++ 0#64) = false := by decide
  have hsub : ∀ (a : BitVec 32) (c : Nat),
      (c : Int) ≤ a.toInt → a.toInt ≤ 2 ^ 31 - 1 →
      (a - BitVec.ofNat 32 c).toInt = a.toInt - (c : Int) := by
    intro a c h1 h2
    have hto : (a - BitVec.ofNat 32 c).toInt = (a.toInt - (BitVec.ofNat 32 c).toInt).bmod (2 ^ 32) :=
      BitVec.toInt_sub
    have hc : (BitVec.ofNat 32 c).toInt = (c : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
      have hmod : c % 2 ^ 32 = c := Nat.mod_eq_of_lt (by omega)
      rw [hmod]; split <;> omega
    rw [hto, hc]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hadd : ∀ (a : BitVec 32) (c : Nat),
      -(2 ^ 31 : Int) ≤ a.toInt → a.toInt + (c : Int) ≤ 2 ^ 31 - 1 →
      c < 2 ^ 31 →
      (a + BitVec.ofNat 32 c).toInt = a.toInt + (c : Int) := by
    intro a c h1 h2 h3
    have hto : (a + BitVec.ofNat 32 c).toInt = (a.toInt + (BitVec.ofNat 32 c).toInt).bmod (2 ^ 32) :=
      BitVec.toInt_add a (BitVec.ofNat 32 c)
    have hc : (BitVec.ofNat 32 c).toInt = (c : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
      have hmod : c % 2 ^ 32 = c := Nat.mod_eq_of_lt (by omega)
      rw [hmod]; split <;> omega
    rw [hto, hc]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hmulPow : ∀ (y : BitVec 128) (m : BitVec 32),
      f128IsNaN y = false → -16382 ≤ m.toInt → m.toInt ≤ 16383 →
      f128IsNaN (f128Mul y (pow2F128Bits (m + 16383#32))) = false := by
    intro y m hy hlo hhi
    have hr := hrange m hlo hhi
    have hp := pow2F128Bits_finite_nonzero (m + 16383#32) hr.1 hr.2
    exact f128IsNaN_f128Mul_of_not_nan_finite_nonzero hy hp.1 hp.2
  have hnBounds : -(2 ^ 31 : Int) ≤ n.toInt ∧ n.toInt ≤ 2 ^ 31 - 1 := by
    have := n.le_toInt; have := n.toInt_lt; omega
  by_cases h1 : 16383 < n.toInt
  · simp only [h1, ↓reduceIte]
    have hx1 := f128IsNaN_f128Mul_of_not_nan_finite_nonzero hx hcPos.1 hcPos.2
    have hn1 : (n - 16383#32).toInt = n.toInt - 16383 := hsub n 16383 (by omega) hnBounds.2
    by_cases h2 : 16383 < (n - 16383#32).toInt
    · simp only [h2, ↓reduceIte]
      have hx2 := f128IsNaN_f128Mul_of_not_nan_finite_nonzero hx1 hcPos.1 hcPos.2
      have hn2e : (n - 32766#32).toInt = n.toInt - 32766 := hsub n 32766 (by omega) hnBounds.2
      refine hmulPow _ _ hx2 ?_ ?_
      · split
        · omega
        · have : (16383#32 : BitVec 32).toInt = 16383 := by decide
          omega
      · split
        · assumption
        · have : (16383#32 : BitVec 32).toInt = 16383 := by decide
          omega
    · simp only [h2, ↓reduceIte]
      exact hmulPow _ _ hx1 (by omega) (by omega)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : -16382 ≤ n.toInt
    · simp only [h2, ↓reduceIte]
      exact hmulPow _ _ hx (by omega) (by omega)
    · simp only [h2, ↓reduceIte]
      have hx1 := f128IsNaN_f128Mul_of_not_nan_finite_nonzero hx hcNeg.1 hcNeg.2
      have hn1 : (n + 16269#32).toInt = n.toInt + 16269 :=
        hadd n 16269 hnBounds.1 (by omega) (by decide)
      by_cases h3 : -16382 ≤ (n + 16269#32).toInt
      · simp only [h3, ↓reduceIte]
        exact hmulPow _ _ hx1 (by omega) (by omega)
      · simp only [h3, ↓reduceIte]
        have hx2 := f128IsNaN_f128Mul_of_not_nan_finite_nonzero hx1 hcNeg.1 hcNeg.2
        have hn2e : (n + 32538#32).toInt = n.toInt + 32538 :=
          hadd n 32538 hnBounds.1 (by omega) (by decide)
        refine hmulPow _ _ hx2 ?_ ?_
        · split
          · assumption
          · have : (BitVec.ofInt 32 (-16382)).toInt = -16382 := by decide
            omega
        · split
          · omega
          · have : (BitVec.ofInt 32 (-16382)).toInt = -16382 := by decide
            omega

end

end VerifiedLibraries.Musl.Floatscan
