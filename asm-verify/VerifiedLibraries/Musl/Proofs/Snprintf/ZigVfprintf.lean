/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreEnv
public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreFp
import ProofLib.Arm64.ABI.FrameAuto
import VerifiedLibraries.Musl.Generated.ZigSnprintfVfprintfV4
import VerifiedLibraries.Musl.Generated.ZigSnprintfVsnprintfV4
import VerifiedLibraries.Musl.Generated.ZigSnprintfSnprintfV4
import ProofLib.Arm64.V5

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Snprintf.Zig

open AsmCore.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5 ProofLib.Core.V5
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.ZigSnprintfVfprintfV4
open VerifiedLibraries.Musl.Generated.ZigSnprintfVsnprintfV4
open VerifiedLibraries.Musl.Generated.ZigSnprintfSnprintfV4

/-! ## 1. Stack Budgets & Public Specifications (`vfprintf`, `vsnprintf`, `snprintf`) -/

public section

/-- Exact stack budget for `zigVfprintf` (`384` B frame + `zigPrintfCoreStackNeed = 8336`). -/
@[expose] def zigVfprintfStackNeed : Nat := 384 + zigPrintfCoreStackNeed

/-- Exact stack budget for `zigVsnprintf` (`336` B frame + `zigVfprintfStackNeed = 8720`). -/
@[expose] def zigVsnprintfStackNeed : Nat := 336 + zigVfprintfStackNeed

/-- Exact stack budget for `zigSnprintf` (`256` B frame + `zigVsnprintfStackNeed = 9056`). -/
@[expose] def zigSnprintfStackNeed : Nat := 256 + zigVsnprintfStackNeed

/-- Caller output-buffer precondition for `vsnprintf` / `snprintf`:
    - `bufCap = 0`: no caller buffer memory required (`outBuf` may be NULL).
    - `bufCap > 0, tail = none`: uninitialized writable `bufCap`-byte buffer.
    - `bufCap > 0, tail = some initBuf`: initialized `bufCap`-byte buffer. -/
@[expose] def SnOutPre (outBuf : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) : SepProp :=
  if bufCap = 0 then
    ⌜tail.isNone ∨ tail = some []⌝
  else
    ⌜bufCap < 2 ^ 64 ∧ outBuf.toNat + bufCap ≤ 2 ^ 64⌝ ∗
    match tail with
    | none => ptsToUninit outBuf bufCap
    | some initBuf => ⌜initBuf.length = bufCap⌝ ∗ ptsTo outBuf .full initBuf

/-- Caller output-buffer postcondition for `vsnprintf` / `snprintf`:
    - `bufCap = 0`: `emp` (zero caller bytes modified).
    - `bufCap > 0, tail = none`: `snTruncate bufCap out` followed by untouched uninit tail.
    - `bufCap > 0, tail = some initBuf`: `snWriteBuf initBuf out` (exact NUL-terminated prefix
      preserving `initBuf.drop (snTruncate bufCap out).length`). -/
@[expose] def SnOutPost (outBuf : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (out : List (BitVec 8)) : SepProp :=
  if bufCap = 0 then
    emp
  else
    match tail with
    | none =>
        let written := snTruncate bufCap out
        ptsTo outBuf .full written ∗
        ptsToUninit (outBuf + BitVec.ofNat 64 written.length) (bufCap - written.length)
    | some initBuf =>
        ptsTo outBuf .full (snWriteBuf initBuf out)

/-- Pure variadic argument alignment for `snprintf`: `mems.map FmtArgMem.rawVal` is a prefix of
    `[x3, x4, x5, x6, x7] ++ stackSlots`. -/
@[expose] def SnprintfArgsMatch (x3 x4 x5 x6 x7 : BitVec 64)
    (stackSlots : List (BitVec 64)) (mems : List FmtArgMem) : Prop :=
  let all := [x3, x4, x5, x6, x7] ++ stackSlots
  ∃ hLen : mems.length ≤ all.length,
    ∀ (k : Nat) (hk : k < mems.length), all[k]'(by omega) = (mems[k]'hk).rawVal

/-- AAPCS64 contract for Zig/musl `vfprintf(f, fmt, ap)` on an unlocked (`f->lock = -1`)
    unbuffered (`f->buf_size = 0`) `snprintf` stream: uses its 80-byte local `internal_buf` across
    `__towrite` + `printf_core`, flushes via `f->write(f, 0, 0)` (`sn_write`), restores `f->buf`
    and `f->buf_size = 0`, preserves caller's `va_list` cursor at `idx0`, and returns
    `BitVec.ofNat 64 out.length`. -/
@[expose] def zigVfprintfSpec (sc : SnStreamCfg) (vc : VaListCfg) (fmtAddr : BitVec 64)
    (fmtDq lockDq : Dfrac) (towriteDone : Bool) (idx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem) (acc : List (BitVec 8)) : AbiSpec where
  stackNeed := zigVfprintfStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sc.fAddr ∧ sc.fAddr ≠ 0#64 ∧ sc.fBufSize = 0 ∧
      rb.x1 = fmtAddr ∧ rb.x2 = vc.apAddr ∧
      FmtItemsValid items mems ∧ VaSlotsMatch vc idx0 mems ∧
      fmtAddr.toNat + (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 ∧
      (fmtItemsFmtBytes items).length < 2 ^ 31⌝ ∗
    ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
    sc.fileOwn towriteDone acc ∗
    ptsToU32 (sc.fAddr + 0x8c#64) lockDq 0xffffffff#32 ∗
    vc.own idx0 ∗
    fmtArgsMem mems
  post := fun _ rb' =>
    let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
    ⌜rb'.x0 = BitVec.ofNat 64 out.length⌝ ∗
    ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
    SnFileRaw sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr sc.fBuf 0
      sc.bufCap sc.tail false (acc ++ out) [] ∗
    ptsToU32 (sc.fAddr + 0x8c#64) lockDq 0xffffffff#32 ∗
    vc.own idx0 ∗
    fmtArgsMem mems

/-- AAPCS64 contract for Zig/musl `vsnprintf(s, n, fmt, ap)` covering both `bufCap = 0` and
    `0 < bufCap < 2^64` (uninitialized `tail = none` or initialized `tail = some initBuf`),
    preserving caller's `va_list` at `idx0` and returning `BitVec.ofNat 64 out.length`. -/
@[expose] def zigVsnprintfSpec (outBuf fmtAddr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq : Dfrac) (vc : VaListCfg) (idx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem) : AbiSpec where
  stackNeed := zigVsnprintfStackNeed
  pre := fun rb =>
    ⌜rb.x0 = outBuf ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtAddr ∧ rb.x3 = vc.apAddr ∧
      bufCap < 2 ^ 64 ∧
      FmtItemsValid items mems ∧ VaSlotsMatch vc idx0 mems ∧
      fmtAddr.toNat + (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 ∧
      (fmtItemsFmtBytes items).length < 2 ^ 31⌝ ∗
    SnOutPre outBuf bufCap tail ∗
    ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
    vc.own idx0 ∗
    fmtArgsMem mems
  post := fun _ rb' =>
    let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
    ⌜rb'.x0 = BitVec.ofNat 64 out.length⌝ ∗
    SnOutPost outBuf bufCap tail out ∗
    ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
    vc.own idx0 ∗
    fmtArgsMem mems

/-- AAPCS64 contract for Zig/musl `snprintf(s, n, fmt, ...)` supporting `0..5` GPR variadic
    arguments (`x3..x7`) plus arbitrary caller stack arguments `stackSlots` at `rb.sp`, covering
    both `bufCap = 0` and `0 < bufCap < 2^64` (uninitialized or initialized buffers). -/
@[expose] def zigSnprintfSpec (outBuf fmtAddr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq : Dfrac) (stackSlots : List (BitVec 64))
    (items : List FmtItem) (mems : List FmtArgMem) : AbiSpec where
  stackNeed := zigSnprintfStackNeed
  pre := fun rb =>
    ⌜rb.x0 = outBuf ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtAddr ∧
      bufCap < 2 ^ 64 ∧
      FmtItemsValid items mems ∧
      SnprintfArgsMatch rb.x3 rb.x4 rb.x5 rb.x6 rb.x7 stackSlots mems ∧
      fmtAddr.toNat + (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 ∧
      (fmtItemsFmtBytes items).length < 2 ^ 31⌝ ∗
    SnOutPre outBuf bufCap tail ∗
    ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
    ptsToU64List rb.sp .full stackSlots ∗
    fmtArgsMem mems
  post := fun rb rb' =>
    let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
    ⌜rb'.x0 = BitVec.ofNat 64 out.length⌝ ∗
    SnOutPost outBuf bufCap tail out ∗
    ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
    ptsToU64List rb.sp .full stackSlots ∗
    fmtArgsMem mems

/-- Pure variadic argument alignment for FP-capable `snprintf`: `mems` matches the AAPCS64
    `VaFpCfg` register save areas (`x3..x7`, `v0..v7`) plus caller stack slots `stackSlots`
    starting at `(0, 0, 0)` (assuming 16-byte-aligned caller stack pointer). -/
@[expose] def SnprintfFpArgsMatch (x3 x4 x5 x6 x7 : BitVec 64)
    (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 128) (stackSlots : List (BitVec 64))
    (mems : List FmtArgMem) : Prop :=
  VaFpSlotsMatch
    { apAddr := 0#64, dq := .full, grTop := 0#64, vrTop := 0#64, stackBase := 0#64,
      gprSlots := [x3, x4, x5, x6, x7],
      vrSlots := [v0, v1, v2, v3, v4, v5, v6, v7],
      stackSlots := stackSlots } 0 0 0 mems

/-- FP-capable AAPCS64 contract for Zig/musl `vfprintf(f, fmt, ap)` on an unlocked (`f->lock = -1`)
    unbuffered (`f->buf_size = 0`) `snprintf` stream over `VaFpCfg` / `VaFpOwn`, supporting mixed
    integer, string, pointer, character, and decimal floating-point (`%e`/`%E`/`%f`/`%F`/`%g`/`%G`)
    directives and preserving caller's `va_list` cursor at `(grIdx0, vrIdx0, stkIdx0)`. -/
@[expose] def zigVfprintfFpSpec (sc : SnStreamCfg) (vc : VaFpCfg) (fmtAddr : BitVec 64)
    (fmtDq lockDq : Dfrac) (towriteDone : Bool) (grIdx0 vrIdx0 stkIdx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem) (acc : List (BitVec 8)) : AbiSpec where
  stackNeed := zigVfprintfStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sc.fAddr ∧ sc.fAddr ≠ 0#64 ∧ sc.fBufSize = 0 ∧
      rb.x1 = fmtAddr ∧ rb.x2 = vc.apAddr ∧
      FmtItemsFpValid items mems ∧ VaFpSlotsMatch vc grIdx0 vrIdx0 stkIdx0 mems ∧
      fmtAddr.toNat + (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 ∧
      (fmtItemsFmtBytes items).length < 2 ^ 31⌝ ∗
    ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
    sc.fileOwn towriteDone acc ∗
    ptsToU32 (sc.fAddr + 0x8c#64) lockDq 0xffffffff#32 ∗
    vc.own grIdx0 vrIdx0 stkIdx0 ∗
    fmtArgsMem mems
  post := fun _ rb' =>
    let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
    ⌜rb'.x0 = BitVec.ofNat 64 out.length⌝ ∗
    ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
    SnFileRaw sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr sc.fBuf 0
      sc.bufCap sc.tail false (acc ++ out) [] ∗
    ptsToU32 (sc.fAddr + 0x8c#64) lockDq 0xffffffff#32 ∗
    vc.own grIdx0 vrIdx0 stkIdx0 ∗
    fmtArgsMem mems

#derive_abi_frames zigVfprintfFpSpec

/-- FP-capable AAPCS64 contract for Zig/musl `vsnprintf(s, n, fmt, ap)` over `VaFpCfg` / `VaFpOwn`,
    covering both `bufCap = 0` and `0 < bufCap < 2^64` (uninitialized or initialized buffers),
    preserving caller's `va_list` cursor at `(grIdx0, vrIdx0, stkIdx0)`. -/
@[expose] def zigVsnprintfFpSpec (outBuf fmtAddr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq : Dfrac) (vc : VaFpCfg)
    (grIdx0 vrIdx0 stkIdx0 : Nat) (items : List FmtItem) (mems : List FmtArgMem) : AbiSpec where
  stackNeed := zigVsnprintfStackNeed
  pre := fun rb =>
    ⌜rb.x0 = outBuf ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtAddr ∧ rb.x3 = vc.apAddr ∧
      bufCap < 2 ^ 64 ∧
      FmtItemsFpValid items mems ∧ VaFpSlotsMatch vc grIdx0 vrIdx0 stkIdx0 mems ∧
      fmtAddr.toNat + (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 ∧
      (fmtItemsFmtBytes items).length < 2 ^ 31⌝ ∗
    SnOutPre outBuf bufCap tail ∗
    ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
    vc.own grIdx0 vrIdx0 stkIdx0 ∗
    fmtArgsMem mems
  post := fun _ rb' =>
    let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
    ⌜rb'.x0 = BitVec.ofNat 64 out.length⌝ ∗
    SnOutPost outBuf bufCap tail out ∗
    ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
    vc.own grIdx0 vrIdx0 stkIdx0 ∗
    fmtArgsMem mems

#derive_abi_frames zigVsnprintfFpSpec

/-- FP-capable AAPCS64 contract for Zig/musl `snprintf(s, n, fmt, ...)` supporting `0..5` GPR
    variadic arguments (`x3..x7`), `0..8` FP/SIMD variadic arguments (`v0..v7`), and arbitrary
    caller stack arguments `stackSlots` at `rb.sp`, covering both `bufCap = 0` and
    `0 < bufCap < 2^64`. -/
@[expose] def zigSnprintfFpSpec (outBuf fmtAddr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq : Dfrac) (stackSlots : List (BitVec 64))
    (items : List FmtItem) (mems : List FmtArgMem) : AbiSpec where
  stackNeed := zigSnprintfStackNeed
  pre := fun rb =>
    ⌜rb.x0 = outBuf ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtAddr ∧
      bufCap < 2 ^ 64 ∧
      FmtItemsFpValid items mems ∧
      SnprintfFpArgsMatch rb.x3 rb.x4 rb.x5 rb.x6 rb.x7
        rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5 rb.simd.v6 rb.simd.v7
        stackSlots mems ∧
      fmtAddr.toNat + (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 ∧
      (fmtItemsFmtBytes items).length < 2 ^ 31⌝ ∗
    SnOutPre outBuf bufCap tail ∗
    ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
    ptsToU64List rb.sp .full stackSlots ∗
    fmtArgsMem mems
  post := fun rb rb' =>
    let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
    ⌜rb'.x0 = BitVec.ofNat 64 out.length⌝ ∗
    SnOutPost outBuf bufCap tail out ∗
    ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
    ptsToU64List rb.sp .full stackSlots ∗
    fmtArgsMem mems

#derive_abi_frames zigSnprintfFpSpec

end

/-! ## 2. Private Memory, `va_list` Copy, & `FILE` Layout Helpers -/

private theorem leBytes64_append32 (hi lo : BitVec 32) :
    AsmCore.leBytes64 (hi ++ lo) = AsmCore.leBytes32 lo ++ AsmCore.leBytes32 hi := by
  simp only [AsmCore.leBytes64, AsmCore.leBytes32, List.cons_append, List.nil_append,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i h; simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append]; split <;> first | omega | rfl | (congr 1; omega))

private theorem ptsToU64_pair_eq_u128 (addr : BitVec 64) (dq : Dfrac) (lo hi : BitVec 64) :
    (ptsToU64 addr dq lo ∗ ptsToU64 (addr + 8#64) dq hi) =
      ptsToU128 addr dq (hi ++ lo) := by
  unfold ptsToU128 ptsToU64
  rw [ProofLib.Core.V5.leBytes128_append64]
  have hL1 : (AsmCore.leBytes64 lo).length = 8 := by simp [AsmCore.leBytes64]
  have hL2 : (AsmCore.leBytes64 hi).length = 8 := by simp [AsmCore.leBytes64]
  rw [ptsTo_append (by omega), hL1]

private theorem ptsToU32_pair_eq_u64 (addr : BitVec 64) (dq : Dfrac) (lo hi : BitVec 32) :
    (ptsToU32 addr dq lo ∗ ptsToU32 (addr + 4#64) dq hi) =
      ptsToU64 addr dq (hi ++ lo) := by
  unfold ptsToU64 ptsToU32
  rw [leBytes64_append32]
  have hL1 : (AsmCore.leBytes32 lo).length = 4 := by simp [AsmCore.leBytes32]
  have hL2 : (AsmCore.leBytes32 hi).length = 4 := by simp [AsmCore.leBytes32]
  rw [ptsTo_append (by omega), hL1]

private theorem ptsToU64_u32_u32_eq_u128 (addr : BitVec 64) (dq : Dfrac)
    (v0 : BitVec 64) (v1 v2 : BitVec 32) :
    (ptsToU64 addr dq v0 ∗ ptsToU32 (addr + 8#64) dq v1 ∗ ptsToU32 (addr + 12#64) dq v2) =
      ptsToU128 addr dq ((v2 ++ v1) ++ v0) := by
  have ha : addr + 12#64 = (addr + 8#64) + 4#64 := by bv_omega
  rw [ha, ptsToU32_pair_eq_u64, ptsToU64_pair_eq_u128]

/-- Pack/unpack a 32-byte `VaListCursor` as two adjacent `ptsToU128` words for `ldp q, q` / `stp q, q`
    `va_copy` sequences. -/
private theorem vaListCursor_eq_u128 (apAddr grTop stackBase : BitVec 64) (gprLen idx : Nat)
    (vrTop : BitVec 64) (vrOffs : BitVec 32) :
    let stackPtr :=
      if idx ≤ gprLen then stackBase else stackBase + BitVec.ofNat 64 (8 * (idx - gprLen))
    let grOffs : BitVec 32 :=
      if idx ≤ gprLen then -BitVec.ofNat 32 (8 * (gprLen - idx)) else 0#32
    VaListCursor apAddr grTop stackBase gprLen idx vrTop vrOffs =
      (⌜gprLen ≤ 8⌝ ∗
        ptsToU128 apAddr .full (grTop ++ stackPtr) ∗
        ptsToU128 (apAddr + 16#64) .full ((vrOffs ++ grOffs) ++ vrTop)) := by
  intro stackPtr grOffs
  unfold VaListCursor
  dsimp only
  have h1 : apAddr + 24#64 = (apAddr + 16#64) + 8#64 := by bv_omega
  have h2 : apAddr + 28#64 = (apAddr + 16#64) + 12#64 := by bv_omega
  rw [h1, h2]
  have hL := ptsToU64_pair_eq_u128 apAddr .full stackPtr grTop
  have hR := ptsToU64_u32_u32_eq_u128 (apAddr + 16#64) .full vrTop grOffs vrOffs
  rw [← hL, ← hR]
  apply Entails.antisymm <;> sep_perm

private theorem ptsToUninit_coalesce2 {a b : BitVec 64} {m n : Nat}
    (h : b = a + BitVec.ofNat 64 m) :
    (ptsToUninit a m ∗ ptsToUninit b n) ⊢ ptsToUninit a (m + n) := by
  subst h; exact AtomSep.ptsToUninit_coalesce_entails rfl

private theorem list_replicate_add (m n : Nat) (v : BitVec 8) :
    List.replicate (m + n) v = List.replicate m v ++ List.replicate n v := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.add_right_comm, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem ptsTo_replicate_split (a : BitVec 64) (dq : Dfrac) (v : BitVec 8) (m n : Nat)
    (hBound : m + n ≤ 2 ^ 64) :
    ptsTo a dq (List.replicate (m + n) v) =
      (ptsTo a dq (List.replicate m v) ∗
        ptsTo (a + BitVec.ofNat 64 m) dq (List.replicate n v)) := by
  rw [list_replicate_add, ptsTo_append (by simp; omega), List.length_replicate]

private theorem leBytes32_zero : AsmCore.leBytes32 0#32 = List.replicate 4 0#8 := by decide
private theorem leBytes64_zero : AsmCore.leBytes64 0#64 = List.replicate 8 0#8 := by decide
private theorem leBytes128_zero : AsmCore.leBytes128 0#128 = List.replicate 16 0#8 := by decide

private theorem ptsToU32_zero_of_rep (a : BitVec 64) :
    ptsTo a .full (List.replicate 4 0#8) = ptsToU32 a .full 0#32 := by
  unfold ptsToU32; rw [leBytes32_zero]

private theorem ptsToU64_zero_of_rep (a : BitVec 64) :
    ptsTo a .full (List.replicate 8 0#8) = ptsToU64 a .full 0#64 := by
  unfold ptsToU64; rw [leBytes64_zero]

private theorem ptsToU128_zero_of_rep (a : BitVec 64) :
    ptsTo a .full (List.replicate 16 0#8) = ptsToU128 a .full 0#128 := by
  unfold ptsToU128; rw [leBytes128_zero]

private theorem ptsTo_to_uninit_sep (a : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo a .full bs ⊢ |==> ptsToUninit a bs.length :=
  AtomSep.spatial_ptsTo_bupd_uninit_0 (Entails.refl _) rfl rfl

private theorem ptsToU128_to_uninit_sep (a : BitVec 64) (v : BitVec 128) :
    ptsToU128 a .full v ⊢ |==> ptsToUninit a 16 := by
  unfold ptsToU128
  exact AtomSep.spatial_ptsTo_bupd_uninit_0 (Entails.refl _) (by simp [AsmCore.leBytes128]) rfl

/-- Unused zero-initialized padding slices inside musl's 232-byte `FILE` struct. -/
private def FileUnusedPad (fAddr : BitVec 64) : SepProp :=
  ptsToUninit (fAddr + 0x04#64) 4 ∗
  ptsToUninit (fAddr + 0x18#64) 8 ∗
  ptsToUninit (fAddr + 0x30#64) 8 ∗
  ptsToUninit (fAddr + 0x40#64) 8 ∗
  ptsToUninit (fAddr + 0x50#64) 8 ∗
  ptsToUninit (fAddr + 0x68#64) 32 ∗
  ptsToUninit (fAddr + 0x94#64) 4 ∗
  ptsToUninit (fAddr + 0xa0#64) 72

/-- Split a 232-byte zeroed `FILE` buffer from `memset(f, 0, 232)` into the 12 active `FILE` fields
    plus `FileUnusedPad fAddr`. -/
private theorem memset_file_split (fAddr : BitVec 64) :
    ptsTo fAddr .full (List.replicate 232 0#8) ⊢ |==> (
      ptsToU32 fAddr .full 0#32 ∗
      ptsToU128 (fAddr + 0x08#64) .full 0#128 ∗
      ptsToU64 (fAddr + 0x20#64) .full 0#64 ∗
      ptsToU64 (fAddr + 0x28#64) .full 0#64 ∗
      ptsToU64 (fAddr + 0x38#64) .full 0#64 ∗
      ptsToU64 (fAddr + 0x48#64) .full 0#64 ∗
      ptsToU64 (fAddr + 0x58#64) .full 0#64 ∗
      ptsToU64 (fAddr + 0x60#64) .full 0#64 ∗
      ptsToU32 (fAddr + 0x88#64) .full 0#32 ∗
      ptsToU32 (fAddr + 0x8c#64) .full 0#32 ∗
      ptsToU32 (fAddr + 0x90#64) .full 0#32 ∗
      ptsToU64 (fAddr + 0x98#64) .full 0#64 ∗
      FileUnusedPad fAddr) := by
  have hSplit :
      ptsTo fAddr .full (List.replicate 232 0#8) =
        (ptsTo fAddr .full (List.replicate 4 0#8) ∗
         ptsTo (fAddr + 0x04#64) .full (List.replicate 4 0#8) ∗
         ptsTo (fAddr + 0x08#64) .full (List.replicate 16 0#8) ∗
         ptsTo (fAddr + 0x18#64) .full (List.replicate 8 0#8) ∗
         ptsTo (fAddr + 0x20#64) .full (List.replicate 8 0#8) ∗
         ptsTo (fAddr + 0x28#64) .full (List.replicate 8 0#8) ∗
         ptsTo (fAddr + 0x30#64) .full (List.replicate 8 0#8) ∗
         ptsTo (fAddr + 0x38#64) .full (List.replicate 8 0#8) ∗
         ptsTo (fAddr + 0x40#64) .full (List.replicate 8 0#8) ∗
         ptsTo (fAddr + 0x48#64) .full (List.replicate 8 0#8) ∗
         ptsTo (fAddr + 0x50#64) .full (List.replicate 8 0#8) ∗
         ptsTo (fAddr + 0x58#64) .full (List.replicate 8 0#8) ∗
         ptsTo (fAddr + 0x60#64) .full (List.replicate 8 0#8) ∗
         ptsTo (fAddr + 0x68#64) .full (List.replicate 32 0#8) ∗
         ptsTo (fAddr + 0x88#64) .full (List.replicate 4 0#8) ∗
         ptsTo (fAddr + 0x8c#64) .full (List.replicate 4 0#8) ∗
         ptsTo (fAddr + 0x90#64) .full (List.replicate 4 0#8) ∗
         ptsTo (fAddr + 0x94#64) .full (List.replicate 4 0#8) ∗
         ptsTo (fAddr + 0x98#64) .full (List.replicate 8 0#8) ∗
         ptsTo (fAddr + 0xa0#64) .full (List.replicate 72 0#8)) := by
    have hs : ∀ (a : BitVec 64) (m n : Nat), m + n ≤ 256 →
        ptsTo a .full (List.replicate (m + n) 0#8) =
          (ptsTo a .full (List.replicate m 0#8) ∗
            ptsTo (a + BitVec.ofNat 64 m) .full (List.replicate n 0#8)) :=
      fun a m n h => ptsTo_replicate_split a .full 0#8 m n (by omega)
    rw [show (232 : Nat) = 4 + 228 from rfl, hs _ 4 228 (by decide)]
    rw [show (228 : Nat) = 4 + 224 from rfl, hs _ 4 224 (by decide)]
    rw [show (224 : Nat) = 16 + 208 from rfl, hs _ 16 208 (by decide)]
    rw [show (208 : Nat) = 8 + 200 from rfl, hs _ 8 200 (by decide)]
    rw [show (200 : Nat) = 8 + 192 from rfl, hs _ 8 192 (by decide)]
    rw [show (192 : Nat) = 8 + 184 from rfl, hs _ 8 184 (by decide)]
    rw [show (184 : Nat) = 8 + 176 from rfl, hs _ 8 176 (by decide)]
    rw [show (176 : Nat) = 8 + 168 from rfl, hs _ 8 168 (by decide)]
    rw [show (168 : Nat) = 8 + 160 from rfl, hs _ 8 160 (by decide)]
    rw [show (160 : Nat) = 8 + 152 from rfl, hs _ 8 152 (by decide)]
    rw [show (152 : Nat) = 8 + 144 from rfl, hs _ 8 144 (by decide)]
    rw [show (144 : Nat) = 8 + 136 from rfl, hs _ 8 136 (by decide)]
    rw [show (136 : Nat) = 8 + 128 from rfl, hs _ 8 128 (by decide)]
    rw [show (128 : Nat) = 32 + 96 from rfl, hs _ 32 96 (by decide)]
    rw [show (96 : Nat) = 4 + 92 from rfl, hs _ 4 92 (by decide)]
    rw [show (92 : Nat) = 4 + 88 from rfl, hs _ 4 88 (by decide)]
    rw [show (88 : Nat) = 4 + 84 from rfl, hs _ 4 84 (by decide)]
    rw [show (84 : Nat) = 4 + 80 from rfl, hs _ 4 80 (by decide)]
    rw [show (80 : Nat) = 8 + 72 from rfl, hs _ 8 72 (by decide)]
    simp only [BitVec.add_assoc]
    rfl
  rw [hSplit, ptsToU32_zero_of_rep fAddr, ptsToU128_zero_of_rep (fAddr + 0x08#64),
    ptsToU64_zero_of_rep (fAddr + 0x20#64), ptsToU64_zero_of_rep (fAddr + 0x28#64),
    ptsToU64_zero_of_rep (fAddr + 0x38#64), ptsToU64_zero_of_rep (fAddr + 0x48#64),
    ptsToU64_zero_of_rep (fAddr + 0x58#64), ptsToU64_zero_of_rep (fAddr + 0x60#64),
    ptsToU32_zero_of_rep (fAddr + 0x88#64), ptsToU32_zero_of_rep (fAddr + 0x8c#64),
    ptsToU32_zero_of_rep (fAddr + 0x90#64), ptsToU64_zero_of_rep (fAddr + 0x98#64)]
  have hd : ∀ (a : BitVec 64) (n : Nat),
      ptsTo a .full (List.replicate n 0#8) ⊢ |==> ptsToUninit a n := fun a n => by
    have h := ptsTo_to_uninit_sep a (List.replicate n 0#8)
    rwa [List.length_replicate] at h
  unfold FileUnusedPad
  have hPad :
      (ptsTo (fAddr + 0x04#64) .full (List.replicate 4 0#8) ∗
       ptsTo (fAddr + 0x18#64) .full (List.replicate 8 0#8) ∗
       ptsTo (fAddr + 0x30#64) .full (List.replicate 8 0#8) ∗
       ptsTo (fAddr + 0x40#64) .full (List.replicate 8 0#8) ∗
       ptsTo (fAddr + 0x50#64) .full (List.replicate 8 0#8) ∗
       ptsTo (fAddr + 0x68#64) .full (List.replicate 32 0#8) ∗
       ptsTo (fAddr + 0x94#64) .full (List.replicate 4 0#8) ∗
       ptsTo (fAddr + 0xa0#64) .full (List.replicate 72 0#8)) ⊢ |==> (
       ptsToUninit (fAddr + 0x04#64) 4 ∗
       ptsToUninit (fAddr + 0x18#64) 8 ∗
       ptsToUninit (fAddr + 0x30#64) 8 ∗
       ptsToUninit (fAddr + 0x40#64) 8 ∗
       ptsToUninit (fAddr + 0x50#64) 8 ∗
       ptsToUninit (fAddr + 0x68#64) 32 ∗
       ptsToUninit (fAddr + 0x94#64) 4 ∗
       ptsToUninit (fAddr + 0xa0#64) 72) :=
    bupd_pair (hd _ 4) (bupd_pair (hd _ 8) (bupd_pair (hd _ 8) (bupd_pair (hd _ 8)
      (bupd_pair (hd _ 8) (bupd_pair (hd _ 32) (bupd_pair (hd _ 4) (hd _ 72)))))))
  let fields : SepProp :=
    ptsToU32 fAddr .full 0#32 ∗ ptsToU128 (fAddr + 0x08#64) .full 0#128 ∗
    ptsToU64 (fAddr + 0x20#64) .full 0#64 ∗ ptsToU64 (fAddr + 0x28#64) .full 0#64 ∗
    ptsToU64 (fAddr + 0x38#64) .full 0#64 ∗ ptsToU64 (fAddr + 0x48#64) .full 0#64 ∗
    ptsToU64 (fAddr + 0x58#64) .full 0#64 ∗ ptsToU64 (fAddr + 0x60#64) .full 0#64 ∗
    ptsToU32 (fAddr + 0x88#64) .full 0#32 ∗ ptsToU32 (fAddr + 0x8c#64) .full 0#32 ∗
    ptsToU32 (fAddr + 0x90#64) .full 0#32 ∗ ptsToU64 (fAddr + 0x98#64) .full 0#64
  refine Entails.trans (by dsimp only [fields]; sep_perm)
    (Entails.trans (sepConj_mono (Entails.refl fields) hPad)
      (Entails.trans (bupd_frame_l _ _) (bupd_mono (by dsimp only [fields]; sep_perm))))

/-- Reclaim the 12 active `FILE` fields + `FileUnusedPad fAddr` back to `|==> ptsToUninit fAddr 232`. -/
private theorem file_fields_reclaim (fAddr : BitVec 64)
    (flags mode lock lbf : BitVec 32) (rposRend : BitVec 128)
    (wend wpos wbase writeFn fBuf fBufSize cookie : BitVec 64) :
    (ptsToU32 fAddr .full flags ∗
     ptsToU128 (fAddr + 0x08#64) .full rposRend ∗
     ptsToU64 (fAddr + 0x20#64) .full wend ∗
     ptsToU64 (fAddr + 0x28#64) .full wpos ∗
     ptsToU64 (fAddr + 0x38#64) .full wbase ∗
     ptsToU64 (fAddr + 0x48#64) .full writeFn ∗
     ptsToU64 (fAddr + 0x58#64) .full fBuf ∗
     ptsToU64 (fAddr + 0x60#64) .full fBufSize ∗
     ptsToU32 (fAddr + 0x88#64) .full mode ∗
     ptsToU32 (fAddr + 0x8c#64) .full lock ∗
     ptsToU32 (fAddr + 0x90#64) .full lbf ∗
     ptsToU64 (fAddr + 0x98#64) .full cookie ∗
     FileUnusedPad fAddr) ⊢ |==> ptsToUninit fAddr 232 := by
  unfold FileUnusedPad
  have hDown :=
    bupd_pair (AtomSep.ptsToU32_to_uninit fAddr flags)
      (bupd_pair (ptsToU128_to_uninit_sep (fAddr + 0x08#64) rposRend)
      (bupd_pair (AtomSep.ptsToU64_to_uninit (fAddr + 0x20#64) wend)
      (bupd_pair (AtomSep.ptsToU64_to_uninit (fAddr + 0x28#64) wpos)
      (bupd_pair (AtomSep.ptsToU64_to_uninit (fAddr + 0x38#64) wbase)
      (bupd_pair (AtomSep.ptsToU64_to_uninit (fAddr + 0x48#64) writeFn)
      (bupd_pair (AtomSep.ptsToU64_to_uninit (fAddr + 0x58#64) fBuf)
      (bupd_pair (AtomSep.ptsToU64_to_uninit (fAddr + 0x60#64) fBufSize)
      (bupd_pair (AtomSep.ptsToU32_to_uninit (fAddr + 0x88#64) mode)
      (bupd_pair (AtomSep.ptsToU32_to_uninit (fAddr + 0x8c#64) lock)
      (bupd_pair (AtomSep.ptsToU32_to_uninit (fAddr + 0x90#64) lbf)
        (AtomSep.ptsToU64_to_uninit (fAddr + 0x98#64) cookie)))))))))))
  refine Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono hDown (Entails.refl _))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
  have c1 := ptsToUninit_coalesce2 (a := fAddr + 0x98#64) (b := fAddr + 0xa0#64) (m := 8) (n := 72) (by bv_omega)
  have c2 := ptsToUninit_coalesce2 (a := fAddr + 0x94#64) (b := fAddr + 0x98#64) (m := 4) (n := 80) (by bv_omega)
  have c3 := ptsToUninit_coalesce2 (a := fAddr + 0x90#64) (b := fAddr + 0x94#64) (m := 4) (n := 84) (by bv_omega)
  have c4 := ptsToUninit_coalesce2 (a := fAddr + 0x8c#64) (b := fAddr + 0x90#64) (m := 4) (n := 88) (by bv_omega)
  have c5 := ptsToUninit_coalesce2 (a := fAddr + 0x88#64) (b := fAddr + 0x8c#64) (m := 4) (n := 92) (by bv_omega)
  have c6 := ptsToUninit_coalesce2 (a := fAddr + 0x68#64) (b := fAddr + 0x88#64) (m := 32) (n := 96) (by bv_omega)
  have c7 := ptsToUninit_coalesce2 (a := fAddr + 0x60#64) (b := fAddr + 0x68#64) (m := 8) (n := 128) (by bv_omega)
  have c8 := ptsToUninit_coalesce2 (a := fAddr + 0x58#64) (b := fAddr + 0x60#64) (m := 8) (n := 136) (by bv_omega)
  have c9 := ptsToUninit_coalesce2 (a := fAddr + 0x50#64) (b := fAddr + 0x58#64) (m := 8) (n := 144) (by bv_omega)
  have c10 := ptsToUninit_coalesce2 (a := fAddr + 0x48#64) (b := fAddr + 0x50#64) (m := 8) (n := 152) (by bv_omega)
  have c11 := ptsToUninit_coalesce2 (a := fAddr + 0x40#64) (b := fAddr + 0x48#64) (m := 8) (n := 160) (by bv_omega)
  have c12 := ptsToUninit_coalesce2 (a := fAddr + 0x38#64) (b := fAddr + 0x40#64) (m := 8) (n := 168) (by bv_omega)
  have c13 := ptsToUninit_coalesce2 (a := fAddr + 0x30#64) (b := fAddr + 0x38#64) (m := 8) (n := 176) (by bv_omega)
  have c14 := ptsToUninit_coalesce2 (a := fAddr + 0x28#64) (b := fAddr + 0x30#64) (m := 8) (n := 184) (by bv_omega)
  have c15 := ptsToUninit_coalesce2 (a := fAddr + 0x20#64) (b := fAddr + 0x28#64) (m := 8) (n := 192) (by bv_omega)
  have c16 := ptsToUninit_coalesce2 (a := fAddr + 0x18#64) (b := fAddr + 0x20#64) (m := 8) (n := 200) (by bv_omega)
  have c17 := ptsToUninit_coalesce2 (a := fAddr + 0x08#64) (b := fAddr + 0x18#64) (m := 16) (n := 208) (by bv_omega)
  have c18 := ptsToUninit_coalesce2 (a := fAddr + 0x04#64) (b := fAddr + 0x08#64) (m := 4) (n := 224) (by bv_omega)
  have c19 := ptsToUninit_coalesce2 (a := fAddr) (b := fAddr + 0x04#64) (m := 4) (n := 228) (by bv_omega)
  -- Chain sequentially via `sep_perm`
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono c1 (Entails.refl _)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono c2 (Entails.refl _)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono c3 (Entails.refl _)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono c4 (Entails.refl _)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono c5 (Entails.refl _)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono c6 (Entails.refl _)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono c7 (Entails.refl _)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono c8 (Entails.refl _)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono c9 (Entails.refl _)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono c10 (Entails.refl _)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono c11 (Entails.refl _)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono c12 (Entails.refl _)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono c13 (Entails.refl _)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono c14 (Entails.refl _)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono c15 (Entails.refl _)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono c16 (Entails.refl _)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono c17 (Entails.refl _)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono c18 (Entails.refl _)) ?_)
  exact Entails.trans (by sep_perm) c19

/-- Extract `SnOutPost` plus reclaimable stack cookie + dummy byte from `SnCookieOwn`. -/
private theorem snCookieOwn_to_outPost (cookieAddr outBuf dummyAddr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (flushed : List (BitVec 8)) :
    (SnCookieOwn cookieAddr outBuf dummyAddr bufCap tail flushed ∗
      (if bufCap = 0 then emp else ptsToUninit dummyAddr 1)) ⊢ |==> (
      ptsToUninit cookieAddr 16 ∗
      ptsToUninit dummyAddr 1 ∗
      SnOutPost outBuf bufCap tail flushed) := by
  by_cases h0 : bufCap = 0
  · subst h0
    simp only [SnCookieOwn, SnOutPost, ↓reduceIte]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun _ => ?_
    have hD := bupd_pair (AtomSep.ptsToU64_to_uninit cookieAddr dummyAddr)
      (bupd_pair (AtomSep.ptsToU64_to_uninit (cookieAddr + 8#64) 0#64)
        (ptsTo_to_uninit_sep dummyAddr [0#8]))
    refine Entails.trans (by sep_perm) (Entails.trans hD (bupd_mono ?_))
    have hc : (ptsToUninit cookieAddr 8 ∗ ptsToUninit (cookieAddr + 8#64) 8) ⊢ ptsToUninit cookieAddr 16 :=
      ptsToUninit_coalesce2 (m := 8) (n := 8) (by bv_omega)
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hc (Entails.refl _)) (by sep_perm))
  · have hCap : 1 ≤ bufCap := by omega
    simp only [h0, ↓reduceIte, SnOutPost]
    cases tail with
    | none =>
        dsimp only
        have h1 := snCookieOwn_to_snTruncate (cookieAddr := cookieAddr) (outBuf := outBuf)
          (dummyAddr := dummyAddr) (flushed := flushed) hCap
        refine Entails.trans (sepConj_mono h1 (Entails.refl _)) ?_
        have hC := bupd_pair
          (AtomSep.ptsToU64_to_uninit cookieAddr (outBuf + BitVec.ofNat 64 (min flushed.length (bufCap - 1))))
          (AtomSep.ptsToU64_to_uninit (cookieAddr + 8#64) (BitVec.ofNat 64 (bufCap - 1 - min flushed.length (bufCap - 1))))
        refine Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono hC (Entails.refl _))
            (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
        have hc : (ptsToUninit cookieAddr 8 ∗ ptsToUninit (cookieAddr + 8#64) 8) ⊢ ptsToUninit cookieAddr 16 :=
          ptsToUninit_coalesce2 (m := 8) (n := 8) (by bv_omega)
        exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hc (Entails.refl _)) (by sep_perm))
    | some initBuf =>
        dsimp only
        have h1 := snCookieOwn_to_snWriteBuf (cookieAddr := cookieAddr) (outBuf := outBuf)
          (dummyAddr := dummyAddr) (initBuf := initBuf) (flushed := flushed) hCap
        refine Entails.trans (sepConj_mono h1 (Entails.refl _)) ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun _ => ?_
        have hC := bupd_pair
          (AtomSep.ptsToU64_to_uninit cookieAddr (outBuf + BitVec.ofNat 64 (min flushed.length (bufCap - 1))))
          (AtomSep.ptsToU64_to_uninit (cookieAddr + 8#64) (BitVec.ofNat 64 (bufCap - 1 - min flushed.length (bufCap - 1))))
        refine Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono hC (Entails.refl _))
            (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
        have hc : (ptsToUninit cookieAddr 8 ∗ ptsToUninit (cookieAddr + 8#64) 8) ⊢ ptsToUninit cookieAddr 16 :=
          ptsToUninit_coalesce2 (m := 8) (n := 8) (by bv_omega)
        exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hc (Entails.refl _)) (by sep_perm))

/-! ## 3. `zig_vfprintf_ok` (ProofLib V5 `MidProg`) -/

private def vfprintfSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr zigPrintfCoreAtom.id
  | 1 => pl.symAddr "__lockfile"
  | 2 => pl.symAddr "__towrite"
  | 3 => pl.symAddr "__unlockfile"
  | 10 => pl.atomAddr zigVfprintfAtom.id
  | _ => 0#64

private def vfprintfStackOf : SymId → Nat
  | 0 => zigPrintfCoreStackNeed
  | 2 => zigTowriteStackNeed
  | 10 => zigVfprintfStackNeed
  | _ => 0

private def vfprintfPass1V4Spec (fmtAddr : BitVec 64) (fmtDq : Dfrac) (items : List FmtItem)
    (p : BitVec 64 × BitVec 64 × BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec 1 5 1
    (fun xs =>
      match xs with
      | [x0, x1, x2, x3, x4] =>
          ⌜x0 = 0#64 ∧ x1 = fmtAddr ∧ x2 = p.1 ∧ x3 = p.2.1 ∧ x4 = p.2.2 ∧
            FmtItemsSyntaxValid items ∧
            fmtAddr.toNat + (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 ∧
            (fmtItemsFmtBytes items).length < 2 ^ 31⌝ ∗
          ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items)
      | _ => ⌜False⌝)
    (fun _ rs =>
      match rs with
      | [r0] => ⌜r0 = 0#64⌝ ∗ ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items)
      | _ => ⌜False⌝)

private def vfprintfPass2V4Spec (sc : SnStreamCfg) (vc : VaListCfg) (fmtAddr : BitVec 64)
    (fmtDq : Dfrac) (idx0 : Nat) (items : List FmtItem) (mems : List FmtArgMem)
    (acc : List (BitVec 8)) (p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) :
    V4CallSpec SepProp :=
  let sc' : SnStreamCfg := { sc with fBuf := p.1, fBufSize := 80 }
  let vc' : VaListCfg := { vc with apAddr := p.2.1 }
  let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
  mkV4GprSpec 1 5 1
    (fun xs =>
      match xs with
      | [x0, x1, x2, x3, x4] =>
          ⌜x0 = sc'.fAddr ∧ sc'.fAddr ≠ 0#64 ∧ x1 = fmtAddr ∧ x2 = vc'.apAddr ∧
            x3 = p.2.2.1 ∧ x4 = p.2.2.2 ∧
            FmtItemsValid items mems ∧ VaSlotsMatch vc' idx0 mems ∧
            fmtAddr.toNat + (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 ∧ out.length < 2 ^ 31⌝ ∗
          ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ sc'.fileOwn true acc ∗
          vc'.own idx0 ∗ fmtArgsMem mems
      | _ => ⌜False⌝)
    (fun _ rs =>
      match rs with
      | [r0] =>
          ⌜r0 = BitVec.ofNat 64 out.length⌝ ∗
          ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ sc'.fileOwn true (acc ++ out) ∗
          vc'.own (idx0 + fmtItemsArgCount items) ∗ fmtArgsMem mems
      | _ => ⌜False⌝)

private def vfprintfTowriteV4Spec (sc : SnStreamCfg) (acc : List (BitVec 8))
    (fBuf : BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec 2 1 1
    (fun xs =>
      match xs with
      | [x0] =>
          ⌜x0 = sc.fAddr⌝ ∗
          SnFileOwn sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr fBuf 80
            sc.bufCap sc.tail false acc
      | _ => ⌜False⌝)
    (fun _ rs =>
      match rs with
      | [r0] =>
          ⌜r0.truncate 32 = 0#32⌝ ∗
          SnFileOwn sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr fBuf 80
            sc.bufCap sc.tail true acc
      | _ => ⌜False⌝)

private def vfprintfSnWriteV4Spec (sc : SnStreamCfg) (acc : List (BitVec 8))
    (fBuf : BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec 3 3 1
    (fun xs =>
      match xs with
      | [x0, x1, x2] =>
          ⌜x0 = sc.fAddr ∧ x1 = 0#64 ∧ x2 = 0#64⌝ ∗
          SnFileOwn sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr fBuf 80
            sc.bufCap sc.tail true acc
      | _ => ⌜False⌝)
    (fun _ rs =>
      match rs with
      | [r0] =>
          ⌜r0 = 0#64⌝ ∗
          SnFileRaw sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr fBuf 80
            sc.bufCap sc.tail true acc []
      | _ => ⌜False⌝)

private def vfprintfEnvCtx (pl : LinkPlacement) (sc : SnStreamCfg) (vc : VaListCfg)
    (fmtAddr : BitVec 64) (fmtDq : Dfrac) (idx0 : Nat) (items : List FmtItem)
    (mems : List FmtArgMem) (acc : List (BitVec 8)) : Arm64EnvCtx :=
  let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
  let base : Arm64EnvCtx :=
    { Arm64EnvCtx.empty (vfprintfSymAddr pl) zigVfprintf_ccTable with
      callsInd := fun tgt ccId spec =>
        tgt = sc.snWriteAddr ∧ ccId = 3 ∧
        ∃ fBuf : BitVec 64, spec = vfprintfSnWriteV4Spec sc (acc ++ out) fBuf }
  ((base.withCallFam 0 1 (vfprintfPass1V4Spec fmtAddr fmtDq items))
    |>.withCallFam 0 1 (vfprintfPass2V4Spec sc vc fmtAddr fmtDq idx0 items mems acc))
    |>.withCallFam 2 2 (vfprintfTowriteV4Spec sc acc)

private def vfprintfAbPred : (AllocaId → BitVec 64) → Prop :=
  FrameChunksAbLayoutMin zigVfprintfStackNeed 384 zigVfprintf_hints.chunks

private def vfprintfProg : MidProg :=
  MidProg.add MidProg.empty 10
    { fn := zigVfprintf_l2, cc := 0, abPred := vfprintfAbPred }

private theorem allocaRes_vfprintf_eq (ab : AllocaId → BitVec 64) :
    midAllocaRes AtomSep.IPM.instIpmLogicAtomSep zigVfprintf_l2.allocas ab =
      (⌜(ab 0).toNat + 320 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 320 ∗ emp) := rfl

private theorem elim_snFileRaw {fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf : BitVec 64}
    {fBufSize bufCap : Nat} {tail : Option (List (BitVec 8))} {td : Bool}
    {flushed buffered : List (BitVec 8)} {F R : SepProp}
    (h : ∀ mode : BitVec 32,
      fBuf ≠ 0#64 → fBuf.toNat + fBufSize < 2 ^ 64 →
      buffered.length ≤ fBufSize → (td = false → buffered = []) →
      (ptsToU32 fAddr .full 0#32 ∗ ptsToU128 (fAddr + 0x08#64) .full 0#128 ∗
       ptsToU64 (fAddr + 0x20#64) .full (if td then fBuf + BitVec.ofNat 64 fBufSize else 0#64) ∗
       ptsToU64 (fAddr + 0x28#64) .full (if td then fBuf + BitVec.ofNat 64 buffered.length else 0#64) ∗
       ptsToU64 (fAddr + 0x38#64) .full (if td then fBuf else 0#64) ∗
       ptsToU64 (fAddr + 0x48#64) .full snWriteAddr ∗
       ptsToU64 (fAddr + 0x58#64) .full fBuf ∗
       ptsToU64 (fAddr + 0x60#64) .full (BitVec.ofNat 64 fBufSize) ∗
       ptsToU32 (fAddr + 0x88#64) .full mode ∗
       ptsToU32 (fAddr + 0x90#64) .full 0xffffffff#32 ∗
       ptsToU64 (fAddr + 0x98#64) .full cookieAddr ∗
       ptsTo fBuf .full buffered ∗
       ptsToUninit (fBuf + BitVec.ofNat 64 buffered.length) (fBufSize - buffered.length) ∗
       SnCookieOwn cookieAddr outBuf dummyAddr bufCap tail flushed ∗ F) ⊢ R) :
    (SnFileRaw fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail td
      flushed buffered ∗ F) ⊢ R := by
  unfold SnFileRaw
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro mode
  rw [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨h1, h2, h3, h4⟩
  exact Entails.trans (by sep_perm) (h mode h1 h2 h3 h4)

private theorem elim_snFileOwn {sc : SnStreamCfg} {td : Bool} {acc : List (BitVec 8)}
    {F R : SepProp}
    (h : ∀ flushed buffered mode, flushed ++ buffered = acc →
      sc.fBuf ≠ 0#64 → sc.fBuf.toNat + sc.fBufSize < 2 ^ 64 →
      buffered.length ≤ sc.fBufSize → (td = false → buffered = []) →
      (ptsToU32 sc.fAddr .full 0#32 ∗ ptsToU128 (sc.fAddr + 0x08#64) .full 0#128 ∗
       ptsToU64 (sc.fAddr + 0x20#64) .full (if td then sc.fBuf + BitVec.ofNat 64 sc.fBufSize else 0#64) ∗
       ptsToU64 (sc.fAddr + 0x28#64) .full (if td then sc.fBuf + BitVec.ofNat 64 buffered.length else 0#64) ∗
       ptsToU64 (sc.fAddr + 0x38#64) .full (if td then sc.fBuf else 0#64) ∗
       ptsToU64 (sc.fAddr + 0x48#64) .full sc.snWriteAddr ∗
       ptsToU64 (sc.fAddr + 0x58#64) .full sc.fBuf ∗
       ptsToU64 (sc.fAddr + 0x60#64) .full (BitVec.ofNat 64 sc.fBufSize) ∗
       ptsToU32 (sc.fAddr + 0x88#64) .full mode ∗
       ptsToU32 (sc.fAddr + 0x90#64) .full 0xffffffff#32 ∗
       ptsToU64 (sc.fAddr + 0x98#64) .full sc.cookieAddr ∗
       ptsTo sc.fBuf .full buffered ∗
       ptsToUninit (sc.fBuf + BitVec.ofNat 64 buffered.length) (sc.fBufSize - buffered.length) ∗
       SnCookieOwn sc.cookieAddr sc.outBuf sc.dummyAddr sc.bufCap sc.tail flushed ∗ F) ⊢ R) :
    (sc.fileOwn td acc ∗ F) ⊢ R := by
  unfold SnStreamCfg.fileOwn SnFileOwn
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro flushed
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro buffered
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hAcc
  exact elim_snFileRaw fun mode h1 h2 h3 h4 => h flushed buffered mode hAcc h1 h2 h3 h4

private theorem elim_vaListOwn {vc : VaListCfg} {idx : Nat} {F R : SepProp}
    (h : ∀ (vrTop : BitVec 64) (vrOffs : BitVec 32),
      (VaListCursor vc.apAddr vc.grTop vc.stackBase vc.gprSlots.length idx vrTop vrOffs ∗
       VaListBacking vc.dq vc.grTop vc.stackBase vc.gprSlots vc.stackSlots ∗ F) ⊢ R) :
    (vc.own idx ∗ F) ⊢ R := by
  unfold VaListCfg.own VaListOwn
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro vrTop
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro vrOffs
  rw [sepConj_assoc]
  exact h vrTop vrOffs

private theorem vfprintf_l2_eq_raise :
    zigVfprintf_l2 = ProofLib.V4.L2.raiseFn .erased zigVfprintf_l1 {} := rfl

private theorem arm64ExtSound_vfprintf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {sc : SnStreamCfg} {vc : VaListCfg}
    {fmtAddr : BitVec 64} {fmtDq : Dfrac} {idx0 : Nat} {items : List FmtItem}
    {mems : List FmtArgMem} {acc : List (BitVec 8)}
    (hPass1 : ∀ ap2 nlArg nlType,
      AbiCallOk onExit (pl.atomAddr zigPrintfCoreAtom.id) ctx
        (zigPrintfCorePass1Spec fmtAddr ap2 nlArg nlType fmtDq items))
    (hPass2 : ∀ fBuf ap2 nlArg nlType,
      AbiCallOk onExit (pl.atomAddr zigPrintfCoreAtom.id) ctx
        (zigPrintfCorePass2Spec { sc with fBuf := fBuf, fBufSize := 80 } { vc with apAddr := ap2 }
          fmtAddr nlArg nlType fmtDq idx0 items mems acc))
    (hTowrite : ∀ fBuf,
      AbiCallOk onExit (pl.symAddr "__towrite") ctx
        (zigTowriteSpec sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr fBuf 80
          sc.bufCap sc.tail false acc)) :
    Arm64ExtSound onExit ctx
      (vfprintfEnvCtx pl sc vc fmtAddr fmtDq idx0 items mems acc) vfprintfStackOf .sysv := by
  unfold vfprintfEnvCtx
  refine arm64ExtSound_withCallFam_abiCallOk_gpr
    (arm64ExtSound_withCallFam_abiCallOk_gpr
      (arm64ExtSound_withCallFam_abiCallOk_gpr
        (fun _ _ _ _ _ h => False.elim h)
        rfl (fun _ => Nat.le_refl _)
        (fun p rb => by
          dsimp only [aapcs64GprVals, zigPrintfCorePass1Spec]
          exact Entails.refl _)
        (fun p rb rb' => by
          dsimp only [aapcs64GprVals, zigPrintfCorePass1Spec]
          exact Entails.refl _)
        (fun p => hPass1 p.1 p.2.1 p.2.2))
      rfl (fun _ => Nat.le_refl _)
      (fun p rb => by
        dsimp only [aapcs64GprVals, zigPrintfCorePass2Spec]
        exact Entails.refl _)
      (fun p rb rb' => by
        dsimp only [aapcs64GprVals, zigPrintfCorePass2Spec]
        exact Entails.refl _)
      (fun p => hPass2 p.1 p.2.1 p.2.2.1 p.2.2.2))
    rfl (fun _ => Nat.le_refl _)
    (fun fBuf rb => by
      dsimp only [aapcs64GprVals, zigTowriteSpec]
      refine pure_sepConj_elim_left fun h => ?_
      exact pure_sepConj_intro_left ⟨h, Or.inl rfl⟩ (Entails.refl _))
    (fun fBuf rb rb' => by
      dsimp only [aapcs64GprVals, zigTowriteSpec]
      exact Entails.refl _)
    (fun fBuf => hTowrite fBuf)

/-- Machine-code soundness of Zig/musl `vfprintf(f, fmt, ap)` (`zigVfprintfAtom`, 84 insns)
    parameterized by `AbiCallOk` hypotheses for `printf_core` (Pass 1 & Pass 2), `__towrite`,
    and indirect `f->write` (`sn_write`). -/
public theorem zig_vfprintf_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded zigVfprintfAtom pl)
    (hVen : ∀ off, pl.veneerAt zigVfprintfAtom.id off = none)
    (sc : SnStreamCfg) (vc : VaListCfg) (fmtAddr : BitVec 64)
    (fmtDq lockDq : Dfrac) (towriteDone : Bool) (idx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem) (acc : List (BitVec 8))
    (hPass1 : ∀ ap2 nlArg nlType,
      AbiCallOk onExit (pl.atomAddr zigPrintfCoreAtom.id) ctx
        (zigPrintfCorePass1Spec fmtAddr ap2 nlArg nlType fmtDq items))
    (hPass2 : ∀ fBuf ap2 nlArg nlType,
      AbiCallOk onExit (pl.atomAddr zigPrintfCoreAtom.id) ctx
        (zigPrintfCorePass2Spec { sc with fBuf := fBuf, fBufSize := 80 } { vc with apAddr := ap2 }
          fmtAddr nlArg nlType fmtDq idx0 items mems acc))
    (hTowrite : ∀ fBuf,
      AbiCallOk onExit (pl.symAddr "__towrite") ctx
        (zigTowriteSpec sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr fBuf 80
          sc.bufCap sc.tail false acc))
    (hSnWrite : ∀ fBuf,
      AbiCallOk onExit sc.snWriteAddr ctx
        (zigSnWriteSpec sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr fBuf 0#64
          80 sc.bufCap sc.tail .full (acc ++ fmtItemsBytes items (mems.map FmtArgMem.toArg)) [])) :
    AbiCallOk onExit (pl.atomAddr zigVfprintfAtom.id) ctx
      (zigVfprintfSpec sc vc fmtAddr fmtDq lockDq towriteDone idx0 items mems acc) := by
  let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
  let ext := vfprintfEnvCtx pl sc vc fmtAddr fmtDq idx0 items mems acc
  have hExt : Arm64ExtSound onExit ctx ext vfprintfStackOf .sysv :=
    arm64ExtSound_vfprintf hPass1 hPass2 hTowrite
  have hLinked : Arm64ProgLinked onExit ctx vfprintfProg ext vfprintfStackOf .sysv := by
    refine (arm64ProgLinked_empty hExt).add (cc := zigVfprintf_cc) rfl ?_
    intro envCtx hSym hInd hCc hCalls
    have hMin : Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr zigVfprintfAtom.id) ctx
        envCtx zigVfprintf_cc (384 + zigPrintfCoreStackNeed) .sysv vfprintfAbPred zigVfprintf_l1 := by
      refine arm64AtomBridge_abiLowerSoundTermNoTpidrWithMin onExit zigVfprintfAtom pl ctx
        zigVfprintf_ccTable zigVfprintf_cc zigVfprintf_hints zigVfprintf_l1 envCtx
        zigPrintfCoreStackNeed (fun d => vfprintfStackOf d.sym)
        rfl (fun _ hl => hl) hCode
        (Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noVeneers hVen))
        zigVfprintf_atom_ok zigVfprintf_no_tpidr
        (by intro d hd; simp only [zigVfprintf_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl <;> decide)
        (fun desc calleeCc sig spec hd hLk hSig hCall => by
          have hTarget : pl.isUndefWeakTarget desc.target = false ∧
              pl.resolveTarget desc.target desc.addend = ext.symAddr desc.sym ∧
              desc.flavor = .sysv := by
            simp only [zigVfprintf_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl
            · exact ⟨rfl, (by
                have hId : zigPrintfCoreAtom.id = zigPrintfCoreAtomId := rfl
                change pl.resolveTarget (.atom zigPrintfCoreAtomId 0) 0 = pl.atomAddr zigPrintfCoreAtom.id
                rw [hId, LinkPlacement.resolveTarget_atom_zero]), rfl⟩
            · exact ⟨rfl, (by
                change pl.resolveTarget (.sym "__lockfile" false) 0 = pl.symAddr "__lockfile"
                exact LinkPlacement.resolveTarget_sym_zero _ _ _), rfl⟩
            · exact ⟨rfl, (by
                change pl.resolveTarget (.sym "__towrite" false) 0 = pl.symAddr "__towrite"
                exact LinkPlacement.resolveTarget_sym_zero _ _ _), rfl⟩
            · exact ⟨rfl, (by
                change pl.resolveTarget (.sym "__unlockfile" false) 0 = pl.symAddr "__unlockfile"
                exact LinkPlacement.resolveTarget_sym_zero _ _ _), rfl⟩
          refine ⟨hTarget.1, ?_⟩
          rw [hTarget.2.1]
          rw [hTarget.2.2] at hSig
          exact hCalls desc.sym desc.ccId calleeCc sig spec hLk hSig hCall)
        (hDataRefs := by intro _ h; cases h)
        (hIndCalls := fun desc calleeCc targetPc spec hd hLk hCall => by
          rw [hInd] at hCall
          rcases hCall with ⟨rfl, _, fBuf, rfl⟩
          simp only [zigVfprintf_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl
          have hCcEq : calleeCc = aapcs64CallConv 3 1 0 0 false := by
            simp only [zigVfprintf_ccTable, zigVfprintf_ccEntries] at hLk
            exact Option.some.inj hLk.symm
          subst hCcEq
          refine ⟨zigSnWriteStackNeed, CallSig.c 3 1 zigSnWriteStackNeed .sysv,
            by decide, rfl, ?_⟩
          exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
            (fun rb => by
              dsimp only [aapcs64GprVals, zigSnWriteSpec]
              refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2⟩ => ?_
              have hNil : emp ⊢ ptsTo 0#64 .full [] := by rw [ptsTo_nil]; exact Entails.refl _
              refine pure_sepConj_intro_left ⟨hx0, hx1, hx2, by decide, by decide⟩ ?_
              exact Entails.trans (by sep_perm) (sepConj_mono hNil (Entails.refl _)))
            (fun rb rb' => by
              dsimp only [aapcs64GprVals, zigSnWriteSpec]
              refine pure_sepConj_elim_left fun hr0 => ?_
              rw [List.append_nil, ptsTo_nil]
              exact pure_sepConj_intro_left hr0 (by sep_perm))
            (hSnWrite fBuf))
        (hGotRefs := by intro _ h; cases h)
        (hSyms := by intro _ h; cases h)
        (hTailTop := Or.inr (Or.inl (by decide)))
    rw [vfprintf_l2_eq_raise]
    exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines
      (ProofLib.V4.L2.raiseFn_meta .erased zigVfprintf_l1 {}).2.2 (affine_elim ctx)
      (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased emp AtomSep.sepPersistent_emp
        zigVfprintf_l1 {} (by intro _ _ h; cases h) (by intro _ _ h; cases h)) hMin
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 3) (nRets := 1)
    hLinked rfl (Nat.le_refl _)
    (fun xs =>
      match xs with
      | [x0, x1, x2] =>
          ⌜x0 = sc.fAddr ∧ sc.fAddr ≠ 0#64 ∧ sc.fBufSize = 0 ∧
            x1 = fmtAddr ∧ x2 = vc.apAddr ∧
            FmtItemsValid items mems ∧ VaSlotsMatch vc idx0 mems ∧
            fmtAddr.toNat + (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 ∧
            (fmtItemsFmtBytes items).length < 2 ^ 31⌝ ∗
          ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
          sc.fileOwn towriteDone acc ∗
          ptsToU32 (sc.fAddr + 0x8c#64) lockDq 0xffffffff#32 ∗
          vc.own idx0 ∗
          fmtArgsMem mems
      | _ => ⌜False⌝)
    (fun _ rs =>
      match rs with
      | [r0] =>
          ⌜r0 = BitVec.ofNat 64 out.length⌝ ∗
          ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
          SnFileRaw sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr sc.fBuf 0
            sc.bufCap sc.tail false (acc ++ out) [] ∗
          ptsToU32 (sc.fAddr + 0x8c#64) lockDq 0xffffffff#32 ∗
          vc.own idx0 ∗
          fmtArgsMem mems
      | _ => ⌜False⌝)
    (fun rb => by dsimp only [aapcs64GprVals, zigVfprintfSpec]; exact Entails.refl _)
    (fun rb rb' => by dsimp only [aapcs64GprVals, zigVfprintfSpec]; exact Entails.refl _)
    (fun xs hLen => by
      match xs with
      | [x0, x1, x2] =>
          prog_inline
          intro ab hLay
          have hBufNe : ab 0 ≠ 0#64 :=
            FrameChunksAbLayoutMin.ab_ne_zero hLay (by decide) (by decide) (by decide)
          rw [allocaRes_vfprintf_eq]
          dsimp only
          -- Extract pure preconditions, `allocaRes` bound, `SnFileOwn`, and `VaListOwn`
          rw [sepConj_assoc, sepConj_comm ctx _, sepConj_assoc, sepConj_assoc]
          apply pure_sepConj_elim_left
          rintro ⟨hx0, hFNe, hBufSz0, hx1, hx2, hItemsValid, hVaMatch, hFmtVa, hFmtLen⟩
          subst x0; subst x1; subst x2
          have hOutLt : out.length < 2 ^ 31 := hItemsValid.2.2.2
          refine Entails.trans (Q := ⌜(ab 0).toNat + 320 ≤ 2 ^ 64⌝ ∗
            (ptsToUninit (ab 0) 320 ∗ ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
             sc.fileOwn towriteDone acc ∗ ptsToU32 (sc.fAddr + 0x8c#64) lockDq 0xffffffff#32 ∗
             vc.own idx0 ∗ fmtArgsMem mems ∗ ctx)) (by sep_perm) ?_
          apply pure_sepConj_elim_left; intro hAbVa
          refine Entails.trans (Q := sc.fileOwn towriteDone acc ∗
            (ptsToUninit (ab 0) 320 ∗ ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
             ptsToU32 (sc.fAddr + 0x8c#64) lockDq 0xffffffff#32 ∗
             vc.own idx0 ∗ fmtArgsMem mems ∗ ctx)) (by sep_perm) ?_
          refine elim_snFileOwn fun flushed buffered mode hAccEq hFBufNe hFBufVa hBufLen _ => ?_
          have hBufNil : buffered = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hBufNil
          simp only [List.append_nil] at hAccEq
          subst hAccEq
          rw [hBufSz0, ptsTo_nil, List.length_nil, Nat.sub_zero, ptsToUninit_zero]
          have h40 : sc.fAddr + 0x28#64 = sc.fAddr + 0x20#64 + 8#64 := by bv_omega
          -- Combine `f->wend` (`+0x20`) and `f->wpos` (`+0x28`) into a 128-bit pair for `stp xzr, xzr`
          have hPair20 :
              (ptsToU64 (sc.fAddr + 0x20#64) .full (if towriteDone then sc.fBuf + 0#64 else 0#64) ∗
               ptsToU64 (sc.fAddr + 0x28#64) .full (if towriteDone then sc.fBuf + 0#64 else 0#64)) =
              ptsToU128 (sc.fAddr + 0x20#64) .full
                ((if towriteDone then sc.fBuf + 0#64 else 0#64) ++
                 (if towriteDone then sc.fBuf + 0#64 else 0#64)) := by
            rw [h40]; exact ptsToU64_pair_eq_u128 (sc.fAddr + 0x20#64) .full _ _
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl] at *
          refine Entails.trans (Q := vc.own idx0 ∗
            (ptsToU32 sc.fAddr .full 0#32 ∗ ptsToU128 (sc.fAddr + 0x08#64) .full 0#128 ∗
             ptsToU128 (sc.fAddr + 0x20#64) .full
               ((if towriteDone then sc.fBuf + 0#64 else 0#64) ++
                (if towriteDone then sc.fBuf + 0#64 else 0#64)) ∗
             ptsToU64 (sc.fAddr + 0x38#64) .full (if towriteDone then sc.fBuf else 0#64) ∗
             ptsToU64 (sc.fAddr + 0x48#64) .full sc.snWriteAddr ∗
             ptsToU64 (sc.fAddr + 0x58#64) .full sc.fBuf ∗
             ptsToU64 (sc.fAddr + 0x60#64) .full 0#64 ∗
             ptsToU32 (sc.fAddr + 0x88#64) .full mode ∗
             ptsToU32 (sc.fAddr + 0x90#64) .full 0xffffffff#32 ∗
             ptsToU64 (sc.fAddr + 0x98#64) .full sc.cookieAddr ∗
             SnCookieOwn sc.cookieAddr sc.outBuf sc.dummyAddr sc.bufCap sc.tail flushed ∗
             ptsToUninit (ab 0) 320 ∗ ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
             ptsToU32 (sc.fAddr + 0x8c#64) lockDq 0xffffffff#32 ∗ fmtArgsMem mems ∗ ctx))
            (by rw [← hPair20]; sep_perm) ?_
          refine elim_vaListOwn fun vrTop vrOffs => ?_
          rw [vaListCursor_eq_u128, sepConj_assoc, sepConj_assoc]
          apply pure_sepConj_elim_left; intro hGprLen
          -- Split 320-byte stack frame: 80B internal_buf, 160B nl_arg, 16+16+8B nl_type, 8B pad, 16+16B ap2
          prog_alloca_split (ab 0) into [80, 160, 16, 16, 8, 8, 16, 16]
          -- Step entry through Pass-1 call to `printf_core(NULL, fmt, ap2, nl_arg, nl_type)`
          prog_steps
          prog_ext_call! (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
            (Arm64EnvCtx.withCallFam_self _ _ _ _ (ab 0 + 288#64, ab 0 + 80#64, ab 0 + 240#64)))) => r1
          · exact ⟨rfl, rfl, by bv_omega, by bv_omega, by bv_omega, hItemsValid.1, hFmtVa, hFmtLen⟩
          rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hr1; subst hr1
          -- After Pass 1 (`r1 = 0`): skip `__lockfile` (`f->lock = -1`), swap in `internal_buf` (80 B)
          prog_steps
          -- Bundle invariant frame atoms that stay untouched through `__towrite`, Pass 2, and `sn_write`
          let q0 : BitVec 128 := vc.grTop ++
            (if idx0 ≤ vc.gprSlots.length then vc.stackBase
             else vc.stackBase + BitVec.ofNat 64 (8 * (idx0 - vc.gprSlots.length)))
          let q1 : BitVec 128 :=
            (vrOffs ++ (if idx0 ≤ vc.gprSlots.length then -BitVec.ofNat 32 (8 * (vc.gprSlots.length - idx0)) else 0#32)) ++ vrTop
          let F_const : SepProp :=
            ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
            ptsToU32 (sc.fAddr + 0x8c#64) lockDq 0xffffffff#32 ∗
            ptsToU128 vc.apAddr .full q0 ∗
            ptsToU128 (vc.apAddr + 16#64) .full q1 ∗
            ptsToUninit (ab 0 + 80#64) 160 ∗
            ptsTo (ab 0 + 240#64) .full (Val.encodeLE .w128 (Val.v128 0#128)) ∗
            ptsTo (ab 0 + 256#64) .full (Val.encodeLE .w128 (Val.v128 0#128)) ∗
            ptsTo (ab 0 + 272#64) .full (Val.encodeLE .w64 (Val.int .w64 0#64)) ∗
            ptsToUninit (ab 0 + 280#64) 8 ∗
            fmtArgsMem mems ∗ ctx
          -- Pack `SnFileOwn` with `fBuf := ab 0`, `fBufSize := 80`, `towriteDone := false`
          have hAbVa80 : (ab 0).toNat + 80 < 2 ^ 64 := by omega
          have hPackToWrite :
              (ptsTo sc.fAddr .full (Val.encodeLE .w32 (Val.int .w32 0#32)) ∗
               ptsToU128 (sc.fAddr + 8#64) .full 0#128 ∗
               ptsTo (sc.fAddr + 32#64) .full (Val.encodeLE .w128 (Val.v128 0#128)) ∗
               ptsTo (sc.fAddr + 56#64) .full (Val.encodeLE .w64 (Val.int .w64 0#64)) ∗
               ptsToU64 (sc.fAddr + 72#64) .full sc.snWriteAddr ∗
               ptsTo (sc.fAddr + 88#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0))) ∗
               ptsTo (sc.fAddr + 96#64) .full (Val.encodeLE .w64 (Val.int .w64 80#64)) ∗
               ptsToU32 (sc.fAddr + 136#64) .full mode ∗
               ptsToU32 (sc.fAddr + 144#64) .full 0xffffffff#32 ∗
               ptsToU64 (sc.fAddr + 152#64) .full sc.cookieAddr ∗
               ptsToUninit (ab 0) 80 ∗
               SnCookieOwn sc.cookieAddr sc.outBuf sc.dummyAddr sc.bufCap sc.tail flushed) ⊢
              SnFileOwn sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr (ab 0) 80
                sc.bufCap sc.tail false flushed := by
            refine Entails.trans ?_ (snFileRaw_to_own (flushed := flushed) (buffered := []) (List.append_nil _))
            unfold SnFileRaw
            refine Entails.trans ?_ (sepExists_intro _ mode)
            refine pure_sepConj_intro_left ⟨hBufNe, hAbVa80, by decide, fun _ => rfl⟩ ?_
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.sub_zero, ptsTo_nil]
            have h0 : BitVec.ofNat 64 0 = 0#64 := rfl
            rw [h0, BitVec.add_zero]
            have hUn128 : ptsTo (sc.fAddr + 32#64) .full (Val.encodeLE .w128 (Val.v128 0#128)) =
                (ptsToU64 (sc.fAddr + 32#64) .full 0#64 ∗ ptsToU64 (sc.fAddr + 40#64) .full 0#64) := by
              rw [h40, ptsToU64_pair_eq_u128]; rfl
            rw [hUn128]
            dsimp only [Val.encodeLE, ptsToU64, ptsToU32]
            sep_perm
          let F_ap2Raw : SepProp :=
            ptsTo (ab 0 + 288#64) .full (Val.encodeLE .w128 (Val.v128 q0)) ∗
            ptsTo (ab 0 + 304#64) .full (Val.encodeLE .w128 (Val.v128 q1)) ∗
            VaListBacking vc.dq vc.grTop vc.stackBase vc.gprSlots vc.stackSlots
          refine Entails.trans (by dsimp only [F_const, F_ap2Raw, q0, q1]; sep_perm)
            (Entails.trans (sepConj_mono hPackToWrite (Entails.refl (F_ap2Raw ∗ F_const))) ?_)
          prog_ext_call! (Arm64EnvCtx.withCallFam_self _ _ _ _ (ab 0)) => r2
          rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hr2
          -- After `__towrite` (`r2.truncate 32 = 0`): step to Pass 2 `printf_core(f, fmt, ap2, nl_arg, nl_type)`
          prog_steps
          prog_branch_true
          prog_steps
          -- Pack `VaListOwn (ab 0 + 288#64) ... idx0` from the copied 32-byte cursor + `VaListBacking`
          have hPackAp2 : F_ap2Raw ⊢ VaListCfg.own { vc with apAddr := ab 0 + 288#64 } idx0 := by
            unfold VaListCfg.own VaListOwn
            dsimp only [F_ap2Raw, q0, q1]
            refine Entails.trans ?_ (sepExists_intro _ vrTop)
            refine Entails.trans ?_ (sepExists_intro _ vrOffs)
            rw [vaListCursor_eq_u128]
            have h304 : ab 0 + 288#64 + 16#64 = ab 0 + 304#64 := by bv_omega
            rw [h304]
            dsimp only [Val.encodeLE, ptsToU128]
            refine Entails.trans (sepConj_mono (pure_sepConj_intro_left hGprLen (Entails.refl _)) (Entails.refl _)) ?_
            sep_perm
          let scBuf : SnStreamCfg := { sc with fBuf := ab 0, fBufSize := 80 }
          refine Entails.trans (by dsimp only [scBuf, SnStreamCfg.fileOwn]; sep_perm)
            (Entails.trans (sepConj_mono hPackAp2 (Entails.refl (scBuf.fileOwn true flushed ∗ F_const))) ?_)
          dsimp only [F_const]
          prog_ext_call! (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _
            (ab 0, ab 0 + 288#64, ab 0 + 80#64, ab 0 + 240#64))) => r3
          dsimp only
          rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hr3; subst hr3
          -- After Pass 2: peek `f->write` for `blr x8`, then call `sn_write(f, 0, 0)` to flush `internal_buf`
          let va2Post : SepProp :=
            VaListCfg.own { vc with apAddr := ab 0 + 288#64 } (idx0 + fmtItemsArgCount items)
          refine Entails.trans (Q := scBuf.fileOwn true (flushed ++ out) ∗ (va2Post ∗ F_const))
            (by dsimp only [scBuf, va2Post, F_const]; sep_perm) ?_
          refine elim_snFileOwn (sc := scBuf)
            fun fl2 bf2 mode2 hAcc2 hNe2 hVa2 hLen2 hTd2 => ?_
          prog_steps
          simp only [beq_iff_eq, hFBufNe, ↓reduceIte]
          prog_steps
          -- Repack `SnFileOwn` for indirect call `sn_write(f, 0, 0)`
          have hRepack2 :
              (ptsToU32 sc.fAddr .full 0#32 ∗ ptsToU128 (sc.fAddr + 8#64) .full 0#128 ∗
               ptsToU64 (sc.fAddr + 32#64) .full (ab 0 + BitVec.ofNat 64 80) ∗
               ptsToU64 (sc.fAddr + 40#64) .full (ab 0 + BitVec.ofNat 64 bf2.length) ∗
               ptsToU64 (sc.fAddr + 56#64) .full (ab 0) ∗
               ptsToU64 (sc.fAddr + 72#64) .full sc.snWriteAddr ∗
               ptsToU64 (sc.fAddr + 88#64) .full (ab 0) ∗
               ptsToU64 (sc.fAddr + 96#64) .full (BitVec.ofNat 64 80) ∗
               ptsToU32 (sc.fAddr + 136#64) .full mode2 ∗
               ptsToU32 (sc.fAddr + 144#64) .full 0xffffffff#32 ∗
               ptsToU64 (sc.fAddr + 152#64) .full sc.cookieAddr ∗
               ptsTo (ab 0) .full bf2 ∗
               ptsToUninit (ab 0 + BitVec.ofNat 64 bf2.length) (80 - bf2.length) ∗
               SnCookieOwn sc.cookieAddr sc.outBuf sc.dummyAddr sc.bufCap sc.tail fl2) ⊢
              SnFileOwn sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr (ab 0) 80
                sc.bufCap sc.tail true (flushed ++ out) := by
            refine Entails.trans ?_ (snFileRaw_to_own (flushed := fl2) (buffered := bf2) hAcc2)
            unfold SnFileRaw
            refine Entails.trans ?_ (sepExists_intro _ mode2)
            refine pure_sepConj_intro_left ⟨hNe2, hVa2, hLen2, hTd2⟩ ?_
            simp only [↓reduceIte]
            sep_perm
          refine Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono hRepack2 (Entails.refl (va2Post ∗ F_const))) ?_)
          prog_ind_call! (⟨rfl, rfl, ab 0, rfl⟩ :
            arm64V4Arch.hasCallInd ext sc.snWriteAddr 3 (vfprintfSnWriteV4Spec sc (flushed ++ out) (ab 0))) => r4
          rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hr4; subst hr4
          -- After `sn_write(f, 0, 0)`: unpack flushed `SnFileRaw`, step epilogue to `ret`
          refine elim_snFileRaw fun mode3 _ _ _ _ => ?_
          simp only [↓reduceIte, List.length_nil, Nat.sub_zero, ptsTo_nil]
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
          -- Step `ldr x8, [x19, #0x28]` + `stp x23, xzr, [x19, #0x58]`, then fuse `f+0x20, f+0x28` for `stp xzr, xzr`
          prog_steps
          have hPair20Post :
              (ptsToU64 (sc.fAddr + 32#64) .full (ab 0 + 80#64) ∗
               ptsToU64 (sc.fAddr + 40#64) .full (ab 0)) =
              ptsToU128 (sc.fAddr + 32#64) .full (ab 0 ++ (ab 0 + 80#64)) := by
            rw [h40]; exact ptsToU64_pair_eq_u128 (sc.fAddr + 32#64) .full _ _
          rw [← sepConj_assoc (ptsToU64 (sc.fAddr + 32#64) .full (ab 0 + 80#64)), hPair20Post]
          prog_steps
          -- Reclaim `ap2` cursor + `nl_type` + `internal_buf` and pack postcondition
          have hPackFilePost :
              (ptsTo sc.fAddr .full (Val.encodeLE .w32 (Val.int .w32 0#32)) ∗
               ptsToU128 (sc.fAddr + 8#64) .full 0#128 ∗
               ptsTo (sc.fAddr + 32#64) .full (Val.encodeLE .w128 (Val.v128 0#128)) ∗
               ptsTo (sc.fAddr + 56#64) .full (Val.encodeLE .w64 (Val.int .w64 0#64)) ∗
               ptsToU64 (sc.fAddr + 72#64) .full sc.snWriteAddr ∗
               ptsTo (sc.fAddr + 88#64) .full (Val.encodeLE .w64 (Val.int .w64 sc.fBuf)) ∗
               ptsTo (sc.fAddr + 96#64) .full (Val.encodeLE .w64 (Val.int .w64 0#64)) ∗
               ptsToU32 (sc.fAddr + 136#64) .full mode3 ∗
               ptsToU32 (sc.fAddr + 144#64) .full 0xffffffff#32 ∗
               ptsToU64 (sc.fAddr + 152#64) .full sc.cookieAddr ∗
               SnCookieOwn sc.cookieAddr sc.outBuf sc.dummyAddr sc.bufCap sc.tail (flushed ++ out)) ⊢
              SnFileRaw sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr sc.fBuf 0
                sc.bufCap sc.tail false (flushed ++ out) [] := by
            unfold SnFileRaw
            refine Entails.trans ?_ (sepExists_intro _ mode3)
            refine pure_sepConj_intro_left ⟨hFBufNe, by rw [hBufSz0] at hFBufVa; exact hFBufVa, by decide, fun _ => rfl⟩ ?_
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.sub_zero, ptsTo_nil, ptsToUninit_zero]
            have hUn128 : ptsTo (sc.fAddr + 32#64) .full (Val.encodeLE .w128 (Val.v128 0#128)) =
                (ptsToU64 (sc.fAddr + 32#64) .full 0#64 ∗ ptsToU64 (sc.fAddr + 40#64) .full 0#64) := by
              rw [h40, ptsToU64_pair_eq_u128]; rfl
            rw [hUn128]
            dsimp only [Val.encodeLE, ptsToU64, ptsToU32]
            sep_perm
          let filePost : SepProp :=
            SnFileRaw sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr sc.fBuf 0
              sc.bufCap sc.tail false (flushed ++ out) []
          refine Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono hPackFilePost (Entails.refl (ptsToUninit (ab 0) 80 ∗ va2Post ∗ F_const))) ?_)
          refine Entails.trans (Q := va2Post ∗ (filePost ∗ ptsToUninit (ab 0) 80 ∗ F_const))
            (by sep_perm) ?_
          refine elim_vaListOwn (vc := { vc with apAddr := ab 0 + 288#64 })
            fun vrTop' vrOffs' => ?_
          have hAp2Down := vaListCursor_to_uninit (ab 0 + 288#64) vc.grTop vc.stackBase
            vc.gprSlots.length (idx0 + fmtItemsArgCount items) vrTop' vrOffs'
          have hNlDown :
              (ptsTo (ab 0 + 240#64) .full (Val.encodeLE .w128 (Val.v128 0#128)) ∗
               ptsTo (ab 0 + 256#64) .full (Val.encodeLE .w128 (Val.v128 0#128)) ∗
               ptsTo (ab 0 + 272#64) .full (Val.encodeLE .w64 (Val.int .w64 0#64))) ⊢
              |==> (ptsToUninit (ab 0 + 240#64) 16 ∗ ptsToUninit (ab 0 + 256#64) 16 ∗
                    ptsToUninit (ab 0 + 272#64) 8) :=
            bupd_pair (ptsToU128_to_uninit_sep (ab 0 + 240#64) 0#128)
              (bupd_pair (ptsToU128_to_uninit_sep (ab 0 + 256#64) 0#128)
                (AtomSep.ptsToU64_to_uninit (ab 0 + 272#64) 0#64))
          have hRestoreVa :
              (ptsToU128 vc.apAddr .full q0 ∗
               ptsToU128 (vc.apAddr + 16#64) .full q1 ∗
               VaListBacking vc.dq vc.grTop vc.stackBase vc.gprSlots vc.stackSlots) ⊢
              vc.own idx0 := by
            unfold VaListCfg.own VaListOwn
            dsimp only [q0, q1]
            refine Entails.trans ?_ (sepExists_intro _ vrTop)
            refine Entails.trans ?_ (sepExists_intro _ vrOffs)
            rw [vaListCursor_eq_u128]
            refine Entails.trans (sepConj_mono (pure_sepConj_intro_left hGprLen (Entails.refl _)) (Entails.refl _)) ?_
            sep_perm
          let F_rem : SepProp :=
            filePost ∗ ptsToUninit (ab 0) 80 ∗ ptsToUninit (ab 0 + 80#64) 160 ∗
            ptsToUninit (ab 0 + 280#64) 8 ∗ ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
            ptsToU32 (sc.fAddr + 0x8c#64) lockDq 0xffffffff#32 ∗ fmtArgsMem mems ∗ ctx
          have hDown := bupd_pair hAp2Down hNlDown
          refine Entails.trans (by dsimp only [F_const, F_rem]; sep_perm)
            (Entails.trans (sepConj_mono hDown (sepConj_mono hRestoreVa (Entails.refl F_rem)))
              (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
          -- Split `ptsToUninit (ab 0 + 288#64) 32` into 16 + 16 and close the postcondition!
          dsimp only [F_rem, filePost, matchGprList]
          have hSplit32 : ptsToUninit (ab 0 + 288#64) 32 =
              (ptsToUninit (ab 0 + 288#64) 16 ∗ ptsToUninit (ab 0 + 304#64) 16) := by
            have h304 : ab 0 + 288#64 + 16#64 = ab 0 + 304#64 := by bv_omega
            rw [← h304]
            exact ProofLib.Core.V5.ptsToUninit_split_at (ab 0 + 288#64) 16 16 (by decide)
          rw [hSplit32]
          have hRetEq :
              (BitVec.zeroExtend 64
                (if (ab 0 != 0#64) = true then BitVec.truncate 32 (BitVec.ofNat 64 out.length)
                 else 0xffffffff#32)) = BitVec.ofNat 64 out.length := by
            simp only [bne_iff_ne, ne_eq, hBufNe, not_false_eq_true, ↓reduceIte]
            apply BitVec.eq_of_toNat_eq; simp; omega
          refine Entails.trans ?_
            (sepConj_mono
              (pure_sepConj_intro_left hAbVa (Entails.refl _))
              (pure_sepConj_intro_left hRetEq (Entails.refl _)))
          sep_perm)

/-! ## 4. `zig_vsnprintf_ok` (ProofLib V5 `MidProg`, 39 insns) -/

private def vsnprintfSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "memset"
  | 1 => pl.atomAddr zigSnWriteAtomId
  | 2 => pl.symAddr "vfprintf"
  | 10 => pl.atomAddr zigVsnprintfAtomId
  | _ => 0#64

private def vsnprintfStackOf : SymId → Nat
  | 0 => 16
  | 2 => zigVfprintfStackNeed
  | 10 => zigVsnprintfStackNeed
  | _ => 0

private def vsnprintfMemsetV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 1
    (fun xs =>
      match xs with
      | [x0, _, x2] =>
          ⌜x2 = 232#64 ∧ x0.toNat + 232 ≤ 2 ^ 64⌝ ∗ ptsToUninit x0 232
      | _ => ⌜False⌝)
    (fun xs rs =>
      match xs, rs with
      | [x0, x1, x2], [r0] =>
          ptsTo x0 .full (List.replicate x2.toNat (x1.truncate 8)) ∗ ⌜r0 = x0⌝
      | _, _ => ⌜False⌝)

private def vsnprintfVfprintfV4Spec (pl : LinkPlacement) (outBuf fmtAddr : BitVec 64)
    (bufCap : Nat) (tail : Option (List (BitVec 8))) (fmtDq : Dfrac) (vc : VaListCfg)
    (idx0 : Nat) (items : List FmtItem) (mems : List FmtArgMem) (ab0 : BitVec 64) :
    V4CallSpec SepProp :=
  let sc : SnStreamCfg :=
    { fAddr := ab0 + 32#64
      snWriteAddr := pl.atomAddr zigSnWriteAtomId
      cookieAddr := ab0 + 264#64
      outBuf := outBuf
      dummyAddr := ab0 + 286#64
      fBuf := ab0 + 287#64
      fBufSize := 0
      bufCap := bufCap
      tail := tail }
  let vc' : VaListCfg := { vc with apAddr := ab0 }
  let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
  mkV4GprSpec 1 3 1
    (fun xs =>
      match xs with
      | [x0, x1, x2] =>
          ⌜x0 = sc.fAddr ∧ sc.fAddr ≠ 0#64 ∧ sc.fBufSize = 0 ∧
            x1 = fmtAddr ∧ x2 = vc'.apAddr ∧
            FmtItemsValid items mems ∧ VaSlotsMatch vc' idx0 mems ∧
            fmtAddr.toNat + (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 ∧
            (fmtItemsFmtBytes items).length < 2 ^ 31⌝ ∗
          ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
          sc.fileOwn false [] ∗
          ptsToU32 (sc.fAddr + 0x8c#64) .full 0xffffffff#32 ∗
          vc'.own idx0 ∗
          fmtArgsMem mems
      | _ => ⌜False⌝)
    (fun _ rs =>
      match rs with
      | [r0] =>
          ⌜r0 = BitVec.ofNat 64 out.length⌝ ∗
          ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
          SnFileRaw sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr sc.fBuf 0
            sc.bufCap sc.tail false ([] ++ out) [] ∗
          ptsToU32 (sc.fAddr + 0x8c#64) .full 0xffffffff#32 ∗
          vc'.own idx0 ∗
          fmtArgsMem mems
      | _ => ⌜False⌝)

private def vsnprintfEnvCtx (pl : LinkPlacement) (outBuf fmtAddr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq : Dfrac) (vc : VaListCfg) (idx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem) : Arm64EnvCtx :=
  ((Arm64EnvCtx.empty (vsnprintfSymAddr pl) zigVsnprintf_ccTable).withCall 0 1 vsnprintfMemsetV4Spec)
    |>.withCallFam 2 1 (vsnprintfVfprintfV4Spec pl outBuf fmtAddr bufCap tail fmtDq vc idx0 items mems)

private def vsnprintfAbPred : (AllocaId → BitVec 64) → Prop :=
  FrameChunksAbLayout zigVsnprintf_hints.frameSize zigVsnprintf_hints.chunks

private def vsnprintfProg : MidProg :=
  MidProg.add MidProg.empty 10
    { fn := zigVsnprintf_l2, cc := 0, abPred := vsnprintfAbPred }

private theorem wpOps_store_bupd_elim {P : SepProp} {P_prog : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    (h : P ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg onExit) .erased ext cfg ab onExit
      (.store w addrVar valVar :: rest) env k) :
    (|==> P) ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg onExit) .erased ext cfg ab onExit
      (.store w addrVar valVar :: rest) env k := by
  have hElim := @AtomSep.IPM.ElimBupd.elim_bupd SepProp AtomSep.IPM.instIpmLogicAtomSep
    (wpOps (progArch arm64V4Arch .erased P_prog ext cfg onExit) .erased ext cfg ab onExit
      (.store w addrVar valVar :: rest) env k)
    (instElimBupdWpOpsStore (progArch arm64V4Arch .erased P_prog ext cfg onExit) ext cfg ab onExit w addrVar valVar rest env k)
  exact Entails.trans (bupd_mono h) hElim

private theorem allocaRes_vsnprintf_eq (ab : AllocaId → BitVec 64) :
    midAllocaRes AtomSep.IPM.instIpmLogicAtomSep zigVsnprintf_l2.allocas ab =
      (⌜(ab 0).toNat + 288 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 288 ∗ emp) := rfl

/-- Prepare byte 0 of `outBuf` as `ptsToUninit outBuf 1` for `strb wzr, [outBuf]` when `bufCap > 0`,
    leaving `SnTailOwn outBuf bufCap 0 tail` intact. -/
private theorem snOutPre_prepare_nul {outBuf : BitVec 64} {bufCap : Nat}
    {tail : Option (List (BitVec 8))} (hPos : 1 ≤ bufCap) :
    SnOutPre outBuf bufCap tail ⊢ |==> (
      ⌜bufCap < 2 ^ 64 ∧ outBuf.toNat + bufCap ≤ 2 ^ 64⌝ ∗
      ptsToUninit outBuf 1 ∗
      SnTailOwn outBuf bufCap 0 tail) := by
  have hNe0 : bufCap ≠ 0 := by omega
  simp only [SnOutPre, hNe0, ↓reduceIte]
  apply pure_sepConj_elim_left; intro hBnd
  cases tail with
  | none =>
      dsimp only [SnTailOwn]
      have hSplit : ptsToUninit outBuf bufCap =
          (ptsToUninit outBuf 1 ∗ ptsToUninit (outBuf + BitVec.ofNat 64 (0 + 1)) (bufCap - 1 - 0)) := by
        have h := ProofLib.Core.V5.ptsToUninit_split_at outBuf 1 (bufCap - 1) (by omega)
        rwa [show 1 + (bufCap - 1) = bufCap by omega] at h
      rw [hSplit]
      exact Entails.trans (pure_sepConj_intro_left hBnd (Entails.refl _)) (bupd_intro _)
  | some initBuf =>
      dsimp only [SnTailOwn]
      apply pure_sepConj_elim_left; intro hLen
      cases initBuf with
      | nil => simp at hLen; omega
      | cons b0 bs =>
          have hSplit : ptsTo outBuf .full (b0 :: bs) =
              (ptsTo outBuf .full [b0] ∗ ptsTo (outBuf + BitVec.ofNat 64 (0 + 1)) .full bs) := by
            have hCons : b0 :: bs = [b0] ++ bs := rfl
            rw [hCons, ptsTo_append (by simp at hLen ⊢; omega)]
            rfl
          rw [hSplit]
          have hDown : ptsTo outBuf .full [b0] ⊢ |==> ptsToUninit outBuf 1 :=
            ptsTo_to_uninit_sep outBuf [b0]
          have hDrop : (b0 :: bs).drop (0 + 1) = bs := rfl
          rw [hDrop]
          refine Entails.trans (sepConj_mono hDown (pure_sepConj_intro_left hLen (Entails.refl _))) ?_
          refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
          exact pure_sepConj_intro_left hBnd (by sep_perm)

/-- Machine-code soundness of Zig/musl `vsnprintf(s, n, fmt, ap)` (`zigVsnprintfAtom`, 39 insns)
    parameterized by `AbiCallOk` hypotheses for `memset` and `vfprintf`. -/
public theorem zig_vsnprintf_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded zigVsnprintfAtom pl)
    (hVen : ∀ off, pl.veneerAt zigVsnprintfAtom.id off = none)
    (outBuf fmtAddr : BitVec 64) (bufCap : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq : Dfrac) (vc : VaListCfg) (idx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hVfprintf : ∀ ab0 : BitVec 64,
      AbiCallOk onExit (pl.symAddr "vfprintf") ctx
        (zigVfprintfSpec
          { fAddr := ab0 + 32#64
            snWriteAddr := pl.atomAddr zigSnWriteAtomId
            cookieAddr := ab0 + 264#64
            outBuf := outBuf
            dummyAddr := ab0 + 286#64
            fBuf := ab0 + 287#64
            fBufSize := 0
            bufCap := bufCap
            tail := tail }
          { vc with apAddr := ab0 } fmtAddr fmtDq .full false idx0 items mems [])) :
    AbiCallOk onExit (pl.atomAddr zigVsnprintfAtom.id) ctx
      (zigVsnprintfSpec outBuf fmtAddr bufCap tail fmtDq vc idx0 items mems) := by
  let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
  let ext := vsnprintfEnvCtx pl outBuf fmtAddr bufCap tail fmtDq vc idx0 items mems
  have hExt : Arm64ExtSound onExit ctx ext vsnprintfStackOf .sysv := by
    unfold ext vsnprintfEnvCtx
    refine arm64ExtSound_withCallFam_abiCallOk_gpr
      (arm64ExtSound_withCall_abiCallOk_gpr
        (arm64ExtSound_empty _ _ _)
        rfl (Nat.le_refl _)
        (fun rb => by
          dsimp only [aapcs64GprVals, zigMemsetUninitSpec]
          apply pure_sepConj_elim_left; rintro ⟨hx2, hVa⟩
          rw [hx2]; exact pure_sepConj_intro_left hVa (Entails.refl _))
        (fun rb rb' => by
          dsimp only [aapcs64GprVals, zigMemsetUninitSpec]
          exact Entails.refl _)
        hMemset)
      rfl (fun _ => Nat.le_refl _)
      (fun ab0 rb => by dsimp only [aapcs64GprVals, zigVfprintfSpec]; exact Entails.refl _)
      (fun ab0 rb rb' => by dsimp only [aapcs64GprVals, zigVfprintfSpec]; exact Entails.refl _)
      hVfprintf
  have hLinked : Arm64ProgLinked onExit ctx vsnprintfProg ext vsnprintfStackOf .sysv := by
    refine (arm64ProgLinked_empty hExt).add (cc := zigVsnprintf_cc) rfl ?_
    intro envCtx hSym hInd hCc hCalls
    refine zigVsnprintf_lowerSoundWith onExit pl ctx envCtx zigVfprintfStackNeed
      (fun d => vsnprintfStackOf d.sym) hCode
      (Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noVeneers hVen))
      (by intro d hd; simp only [zigVsnprintf_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;> decide)
      (fun desc calleeCc sig spec hd hLk hSig hCall => by
        have hTarget : pl.isUndefWeakTarget desc.target = false ∧
            pl.resolveTarget desc.target desc.addend = ext.symAddr desc.sym ∧
            desc.flavor = .sysv := by
          simp only [zigVsnprintf_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · exact ⟨rfl, (by
              change pl.resolveTarget (.sym "memset" false) 0 = pl.symAddr "memset"
              exact LinkPlacement.resolveTarget_sym_zero _ _ _), rfl⟩
          · exact ⟨rfl, (by
              change pl.resolveTarget (.sym "vfprintf" false) 0 = pl.symAddr "vfprintf"
              exact LinkPlacement.resolveTarget_sym_zero _ _ _), rfl⟩
        refine ⟨hTarget.1, ?_⟩
        rw [hTarget.2.1]; rw [hTarget.2.2] at hSig
        exact hCalls desc.sym desc.ccId calleeCc sig spec hLk hSig hCall)
      (fun desc hd => by
        simp only [zigVsnprintf_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl
        rw [hSym]
        change pl.atomAddr zigSnWriteAtomId = pl.resolveTarget (.atom zigSnWriteAtomId 0) 0
        rw [LinkPlacement.resolveTarget_atom_zero])
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 4) (nRets := 1)
    hLinked rfl (Nat.le_refl _)
    (fun xs =>
      match xs with
      | [x0, x1, x2, x3] =>
          ⌜x0 = outBuf ∧ x1 = BitVec.ofNat 64 bufCap ∧ x2 = fmtAddr ∧ x3 = vc.apAddr ∧
            bufCap < 2 ^ 64 ∧
            FmtItemsValid items mems ∧ VaSlotsMatch vc idx0 mems ∧
            fmtAddr.toNat + (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 ∧
            (fmtItemsFmtBytes items).length < 2 ^ 31⌝ ∗
          SnOutPre outBuf bufCap tail ∗
          ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
          vc.own idx0 ∗
          fmtArgsMem mems
      | _ => ⌜False⌝)
    (fun _ rs =>
      match rs with
      | [r0] =>
          ⌜r0 = BitVec.ofNat 64 out.length⌝ ∗
          SnOutPost outBuf bufCap tail out ∗
          ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
          vc.own idx0 ∗
          fmtArgsMem mems
      | _ => ⌜False⌝)
    (fun rb => by dsimp only [aapcs64GprVals, zigVsnprintfSpec]; exact Entails.refl _)
    (fun rb rb' => by dsimp only [aapcs64GprVals, zigVsnprintfSpec]; exact Entails.refl _)
    (fun xs hLen => by
      match xs with
      | [x0, x1, x2, x3] =>
          prog_inline
          intro ab _
          rw [allocaRes_vsnprintf_eq]
          dsimp only
          rw [sepConj_assoc, sepConj_comm ctx _, sepConj_assoc, sepConj_assoc]
          apply pure_sepConj_elim_left
          rintro ⟨hx0, hx1, hx2, hx3, hCap64, hItemsValid, hVaMatch, hFmtVa, hFmtLen⟩
          subst x0; subst x1; subst x2; subst x3
          refine Entails.trans (Q := ⌜(ab 0).toNat + 288 ≤ 2 ^ 64⌝ ∗
            (ptsToUninit (ab 0) 288 ∗ SnOutPre outBuf bufCap tail ∗
             ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ vc.own idx0 ∗ fmtArgsMem mems ∗ ctx))
            (by sep_perm) ?_
          apply pure_sepConj_elim_left; intro hAbVa
          refine Entails.trans (Q := vc.own idx0 ∗
            (ptsToUninit (ab 0) 288 ∗ SnOutPre outBuf bufCap tail ∗
             ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ fmtArgsMem mems ∗ ctx))
            (by sep_perm) ?_
          refine elim_vaListOwn fun vrTop vrOffs => ?_
          rw [vaListCursor_eq_u128, sepConj_assoc, sepConj_assoc]
          apply pure_sepConj_elim_left; intro hGprLen
          -- Split 288-byte local stack frame: 16+16 ap_copy, 232 FILE f, 8+8 cookie, 6 pad, 1 dummy, 1 fBuf
          prog_alloca_split (ab 0) into [16, 16, 232, 8, 8, 6, 1, 1]
          -- Step up to `bl memset(ab 0 + 32, 0, 232)`
          prog_steps
          prog_ext_call! (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCall_self _ _ _ _)) => r0
          · exact ⟨rfl, by bv_omega⟩
          rw [sepConj_comm (ptsTo _ _ _) ⌜_⌝, sepConj_assoc]
          apply pure_sepConj_elim_left; intro hr0; subst hr0
          rw [show List.replicate (232#64 : BitVec 64).toNat ((0#64 : BitVec 64).truncate 8) =
              List.replicate 232 0#8 from rfl]
          -- Shared setup/reclaim helpers for both `bufCap = 0` and `1 ≤ bufCap`
          have hFileSplit := memset_file_split (ab 0 + 32#64)
          have hOff48 : (ab 0 + 32#64) + 0x48#64 = ab 0 + 104#64 := by bv_omega
          have hOff58 : (ab 0 + 32#64) + 0x58#64 = ab 0 + 120#64 := by bv_omega
          have hOff8c : (ab 0 + 32#64) + 0x8c#64 = ab 0 + 172#64 := by bv_omega
          have hOff90 : (ab 0 + 32#64) + 0x90#64 = ab 0 + 176#64 := by bv_omega
          have hOff98 : (ab 0 + 32#64) + 0x98#64 = ab 0 + 184#64 := by bv_omega
          have hFAddrNe : ab 0 + 32#64 ≠ 0#64 := by bv_omega
          have hFBufNe : ab 0 + 287#64 ≠ 0#64 := by bv_omega
          have hFBufVa : (ab 0 + 287#64).toNat + 0 < 2 ^ 64 := by bv_omega
          let q0 : BitVec 128 := vc.grTop ++
            (if idx0 ≤ vc.gprSlots.length then vc.stackBase
             else vc.stackBase + BitVec.ofNat 64 (8 * (idx0 - vc.gprSlots.length)))
          let q1 : BitVec 128 :=
            (vrOffs ++ (if idx0 ≤ vc.gprSlots.length then -BitVec.ofNat 32 (8 * (vc.gprSlots.length - idx0)) else 0#32)) ++ vrTop
          let scVsn : SnStreamCfg :=
            { fAddr := ab 0 + 32#64, snWriteAddr := pl.atomAddr zigSnWriteAtomId,
              cookieAddr := ab 0 + 264#64, outBuf := outBuf, dummyAddr := ab 0 + 286#64,
              fBuf := ab 0 + 287#64, fBufSize := 0, bufCap := bufCap, tail := tail }
          let fileFields : SepProp :=
            ptsToU32 (ab 0 + 32#64) .full 0#32 ∗
            ptsToU128 ((ab 0 + 32#64) + 0x08#64) .full 0#128 ∗
            ptsToU64 ((ab 0 + 32#64) + 0x20#64) .full 0#64 ∗
            ptsToU64 ((ab 0 + 32#64) + 0x28#64) .full 0#64 ∗
            ptsToU64 ((ab 0 + 32#64) + 0x38#64) .full 0#64 ∗
            ptsTo (ab 0 + 104#64) .full (Val.encodeLE .w64 (Val.int .w64 (pl.atomAddr zigSnWriteAtomId))) ∗
            ptsTo (ab 0 + 120#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0 + 287#64))) ∗
            ptsToU64 ((ab 0 + 32#64) + 0x60#64) .full 0#64 ∗
            ptsToU32 ((ab 0 + 32#64) + 0x88#64) .full 0#32 ∗
            ptsTo (ab 0 + 172#64) .full (Val.encodeLE .w32 (Val.int .w32 0xffffffff#32)) ∗
            ptsTo (ab 0 + 176#64) .full (Val.encodeLE .w32 (Val.int .w32 0xffffffff#32)) ∗
            ptsTo (ab 0 + 184#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0 + 264#64)))
          have hPackFile :
              (fileFields ∗
               SnCookieOwn (ab 0 + 264#64) outBuf (ab 0 + 286#64) bufCap tail []) ⊢
              (scVsn.fileOwn false [] ∗ ptsToU32 (scVsn.fAddr + 0x8c#64) .full 0xffffffff#32) := by
            unfold SnStreamCfg.fileOwn
            refine Entails.trans ?_ (sepConj_mono (snFileRaw_to_own (flushed := []) (buffered := []) rfl) (Entails.refl _))
            have hRaw :
                (ptsToU32 (ab 0 + 32#64) .full 0#32 ∗ ptsToU128 ((ab 0 + 32#64) + 0x08#64) .full 0#128 ∗
                 ptsToU64 ((ab 0 + 32#64) + 0x20#64) .full 0#64 ∗ ptsToU64 ((ab 0 + 32#64) + 0x28#64) .full 0#64 ∗
                 ptsToU64 ((ab 0 + 32#64) + 0x38#64) .full 0#64 ∗
                 ptsTo (ab 0 + 104#64) .full (Val.encodeLE .w64 (Val.int .w64 (pl.atomAddr zigSnWriteAtomId))) ∗
                 ptsTo (ab 0 + 120#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0 + 287#64))) ∗
                 ptsToU64 ((ab 0 + 32#64) + 0x60#64) .full 0#64 ∗ ptsToU32 ((ab 0 + 32#64) + 0x88#64) .full 0#32 ∗
                 ptsTo (ab 0 + 176#64) .full (Val.encodeLE .w32 (Val.int .w32 0xffffffff#32)) ∗
                 ptsTo (ab 0 + 184#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0 + 264#64))) ∗
                 SnCookieOwn (ab 0 + 264#64) outBuf (ab 0 + 286#64) bufCap tail []) ⊢
                SnFileRaw scVsn.fAddr scVsn.snWriteAddr scVsn.cookieAddr scVsn.outBuf scVsn.dummyAddr
                  scVsn.fBuf 0 scVsn.bufCap scVsn.tail false [] [] := by
              unfold SnFileRaw; dsimp only [scVsn]
              refine Entails.trans ?_ (sepExists_intro _ 0#32)
              refine pure_sepConj_intro_left ⟨hFBufNe, hFBufVa, by decide, fun _ => rfl⟩ ?_
              simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.sub_zero, ptsTo_nil, ptsToUninit_zero]
              rw [← hOff48, ← hOff58, ← hOff90, ← hOff98]
              dsimp only [Val.encodeLE, ptsToU64, ptsToU32]; sep_perm
            refine Entails.trans ?_ (sepConj_mono hRaw (Entails.refl _))
            dsimp only [scVsn, fileFields]
            rw [← hOff8c]; dsimp only [Val.encodeLE, ptsToU32]; sep_perm
          have hPackApCopy :
              (ptsTo (ab 0) .full (Val.encodeLE .w128 (Val.v128 q0)) ∗
               ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (Val.v128 q1)) ∗
               VaListBacking vc.dq vc.grTop vc.stackBase vc.gprSlots vc.stackSlots) ⊢
              VaListCfg.own { vc with apAddr := ab 0 } idx0 := by
            unfold VaListCfg.own VaListOwn
            dsimp only [q0, q1]
            refine Entails.trans ?_ (sepExists_intro _ vrTop)
            refine Entails.trans ?_ (sepExists_intro _ vrOffs)
            rw [vaListCursor_eq_u128]
            dsimp only [Val.encodeLE, ptsToU128]
            refine Entails.trans (sepConj_mono (pure_sepConj_intro_left hGprLen (Entails.refl _)) (Entails.refl _)) ?_
            sep_perm
          have hReclaimPost :
              (SnFileRaw scVsn.fAddr scVsn.snWriteAddr scVsn.cookieAddr scVsn.outBuf scVsn.dummyAddr
                 scVsn.fBuf 0 scVsn.bufCap scVsn.tail false ([] ++ out) [] ∗
               ptsToU32 (scVsn.fAddr + 0x8c#64) .full 0xffffffff#32 ∗
               FileUnusedPad (ab 0 + 32#64) ∗
               (if bufCap = 0 then emp else ptsToUninit (ab 0 + 286#64) 1) ∗
               VaListCfg.own { vc with apAddr := ab 0 } idx0 ∗
               ptsToU128 vc.apAddr .full q0 ∗
               ptsToU128 (vc.apAddr + 16#64) .full q1) ⊢
              |==> (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
                    ptsToUninit (ab 0 + 32#64) 232 ∗ ptsToUninit (ab 0 + 264#64) 8 ∗
                    ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 286#64) 1 ∗
                    SnOutPost outBuf bufCap tail out ∗ vc.own idx0) := by
            refine elim_snFileRaw fun mode _ _ _ _ => ?_
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.sub_zero,
              ptsTo_nil, ptsToUninit_zero, List.nil_append]
            refine Entails.trans (Q := VaListCfg.own { vc with apAddr := ab 0 } idx0 ∗ _)
              (by sep_perm) ?_
            refine elim_vaListOwn (vc := { vc with apAddr := ab 0 }) fun vrTop' vrOffs' => ?_
            have hFileDown := file_fields_reclaim (ab 0 + 32#64) 0#32 mode 0xffffffff#32
              0xffffffff#32 0#128 0#64 0#64 0#64 (pl.atomAddr zigSnWriteAtomId)
              (ab 0 + 287#64) 0#64 (ab 0 + 264#64)
            have hCookieDown := snCookieOwn_to_outPost (ab 0 + 264#64) outBuf (ab 0 + 286#64)
              bufCap tail out
            have hApDown := vaListCursor_to_uninit (ab 0) vc.grTop vc.stackBase
              vc.gprSlots.length idx0 vrTop' vrOffs'
            have hRestoreVa :
                (ptsToU128 vc.apAddr .full q0 ∗ ptsToU128 (vc.apAddr + 16#64) .full q1 ∗
                 VaListBacking vc.dq vc.grTop vc.stackBase vc.gprSlots vc.stackSlots) ⊢
                vc.own idx0 := by
              unfold VaListCfg.own VaListOwn
              dsimp only [q0, q1]
              refine Entails.trans ?_ (sepExists_intro _ vrTop)
              refine Entails.trans ?_ (sepExists_intro _ vrOffs)
              rw [vaListCursor_eq_u128]
              refine Entails.trans (sepConj_mono (pure_sepConj_intro_left hGprLen (Entails.refl _)) (Entails.refl _)) ?_
              sep_perm
            have hAll := bupd_pair hFileDown (bupd_pair hCookieDown hApDown)
            refine Entails.trans (by dsimp only [scVsn]; sep_perm)
              (Entails.trans (sepConj_mono hAll hRestoreVa)
                (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
            have hSp32 : ptsToUninit (ab 0) 32 = (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16) :=
              ProofLib.Core.V5.ptsToUninit_split_at (ab 0) 16 16 (by decide)
            have hSp16 : ptsToUninit (ab 0 + 264#64) 16 =
                (ptsToUninit (ab 0 + 264#64) 8 ∗ ptsToUninit (ab 0 + 272#64) 8) := by
              have h272 : ab 0 + 264#64 + 8#64 = ab 0 + 272#64 := by bv_omega
              rw [← h272]; exact ProofLib.Core.V5.ptsToUninit_split_at (ab 0 + 264#64) 8 8 (by decide)
            rw [hSp32, hSp16]
            sep_perm
          let F_vsn : SepProp :=
            FileUnusedPad (ab 0 + 32#64) ∗
            ptsToU128 vc.apAddr .full q0 ∗ ptsToU128 (vc.apAddr + 16#64) .full q1 ∗
            ptsToUninit (ab 0 + 280#64) 6 ∗ ptsToUninit (ab 0 + 287#64) 1 ∗ ctx
          -- Step pure ops after `memset` up to the first `FILE` field store (`[sp, #0x68]`)
          prog_steps
          -- Case split `bufCap = 0` vs `1 ≤ bufCap` to resolve `c.s` (`dummyAddr` vs `outBuf`)
          by_cases h0 : bufCap = 0
          · subst h0
            simp only [SnOutPre, ↓reduceIte]
            refine Entails.trans (Q := ⌜tail.isNone = true ∨ tail = some []⌝ ∗
              (ptsTo (ab 0 + 32#64) .full (List.replicate 232 0#8) ∗
               ptsTo (ab 0 + 272#64) .full (Val.encodeLE .w64 (Val.int .w64 (BitVec.ofNat 64 0 - BitVec.zeroExtend 64 (if (BitVec.ofNat 64 0 == 0#64) = true then 0#32 else 1#32)))) ∗
               ptsTo (ab 0 + 264#64) .full (Val.encodeLE .w64 (Val.int .w64 (if (BitVec.ofNat 64 0 == 0#64) = true then ab 0 + 286#64 else outBuf))) ∗
               ptsToU128 vc.apAddr .full q0 ∗ ptsToU128 (vc.apAddr + 16#64) .full q1 ∗
               VaListBacking vc.dq vc.grTop vc.stackBase vc.gprSlots vc.stackSlots ∗
               ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
               ptsToUninit (ab 0 + 280#64) 6 ∗ ptsToUninit (ab 0 + 286#64) 1 ∗ ptsToUninit (ab 0 + 287#64) 1 ∗
               ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ fmtArgsMem mems ∗ ctx))
              (by dsimp only [q0, q1]; sep_perm) ?_
            apply pure_sepConj_elim_left; intro hTail0
            refine Entails.trans (sepConj_mono hFileSplit (Entails.refl _)) ?_
            refine Entails.trans (bupd_frame_r _ _) (wpOps_store_bupd_elim ?_)
            rw [hOff48, hOff58, hOff8c, hOff90, hOff98]
            simp only [show (BitVec.ofNat 64 0 == 0#64) = true from rfl, ↓reduceIte,
              show BitVec.ofNat 64 0 - BitVec.zeroExtend 64 0#32 = 0#64 from rfl]
            prog_steps
            have hCookie0 :
                (ptsTo (ab 0 + 264#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0 + 286#64))) ∗
                 ptsTo (ab 0 + 272#64) .full (Val.encodeLE .w64 (Val.int .w64 0#64)) ∗
                 ptsTo (ab 0 + 286#64) .full (Val.encodeLE .w8 (Val.int .w8 0#8))) ⊢
                SnCookieOwn (ab 0 + 264#64) outBuf (ab 0 + 286#64) 0 tail [] := by
              simp only [SnCookieOwn, ↓reduceIte]
              refine pure_sepConj_intro_left hTail0 ?_
              have h272 : ab 0 + 264#64 + 8#64 = ab 0 + 272#64 := by bv_omega
              rw [h272]; dsimp only [Val.encodeLE, ptsToU64]; sep_perm
            refine Entails.trans (by dsimp only [F_vsn, fileFields]; sep_perm)
              (Entails.trans
                (sepConj_mono (Entails.trans (sepConj_mono (Entails.refl fileFields) hCookie0) hPackFile)
                  (sepConj_mono hPackApCopy (Entails.refl (ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ fmtArgsMem mems ∗ F_vsn)))) ?_)
            dsimp only [scVsn]
            prog_ext_call (Arm64EnvCtx.withCallFam_self _ _ _ _ (ab 0)) with F_vsn
            · dsimp only [vsnprintfVfprintfV4Spec, mkV4GprSpec, matchGprList]
              refine Entails.trans ?_
                (sepConj_mono
                  (pure_sepConj_intro_left
                    ⟨rfl, hFAddrNe, rfl, rfl, rfl, hItemsValid, hVaMatch, hFmtVa, hFmtLen⟩
                    (Entails.refl _))
                  (Entails.refl F_vsn))
              sep_perm
            · intro rets
              dsimp only [vsnprintfVfprintfV4Spec, mkV4GprSpec, matchGprList]
              cases rets with
              | nil => exact pure_sepConj_elim_left False.elim
              | cons r1 rs =>
                cases r1 with
                | int w r1 =>
                  cases w with
                  | w64 =>
                    cases rs with
                    | nil =>
                      dsimp only [matchGprList]
                      rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hr1; subst hr1
                      prog_steps
                      refine Entails.trans (by dsimp only [F_vsn, scVsn]; simp only [↓reduceIte]; sep_perm)
                        (Entails.trans
                          (sepConj_mono hReclaimPost
                            (Entails.refl (ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ fmtArgsMem mems ∗
                              ptsToUninit (ab 0 + 280#64) 6 ∗ ptsToUninit (ab 0 + 287#64) 1 ∗ ctx)))
                          (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
                      dsimp only [matchGprList]
                      refine Entails.trans ?_
                        (sepConj_mono (pure_sepConj_intro_left hAbVa (Entails.refl _))
                          (pure_sepConj_intro_left rfl (Entails.refl _)))
                      sep_perm
                    | cons _ _ => exact pure_sepConj_elim_left False.elim
                  | _ => exact pure_sepConj_elim_left False.elim
                | _ => exact pure_sepConj_elim_left False.elim
          · have hPos : 1 ≤ bufCap := by omega
            have hCapNe : (BitVec.ofNat 64 bufCap == 0#64) = false := by
              rw [Bool.eq_false_iff]; intro h
              have := congrArg BitVec.toNat (beq_iff_eq.mp h)
              simp [Nat.mod_eq_of_lt hCap64] at this; omega
            have hCapSub : BitVec.ofNat 64 bufCap - BitVec.zeroExtend 64 1#32 = BitVec.ofNat 64 (bufCap - 1) := by
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
            have hPrep := snOutPre_prepare_nul (outBuf := outBuf) (tail := tail) hPos
            refine Entails.trans (Q := (ptsTo (ab 0 + 32#64) .full (List.replicate 232 0#8) ∗
               SnOutPre outBuf bufCap tail) ∗
              (ptsTo (ab 0 + 272#64) .full (Val.encodeLE .w64 (Val.int .w64 (BitVec.ofNat 64 bufCap - BitVec.zeroExtend 64 (if (BitVec.ofNat 64 bufCap == 0#64) = true then 0#32 else 1#32)))) ∗
               ptsTo (ab 0 + 264#64) .full (Val.encodeLE .w64 (Val.int .w64 (if (BitVec.ofNat 64 bufCap == 0#64) = true then ab 0 + 286#64 else outBuf))) ∗
               ptsToU128 vc.apAddr .full q0 ∗ ptsToU128 (vc.apAddr + 16#64) .full q1 ∗
               VaListBacking vc.dq vc.grTop vc.stackBase vc.gprSlots vc.stackSlots ∗
               ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
               ptsToUninit (ab 0 + 280#64) 6 ∗ ptsToUninit (ab 0 + 286#64) 1 ∗ ptsToUninit (ab 0 + 287#64) 1 ∗
               ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ fmtArgsMem mems ∗ ctx))
              (by dsimp only [q0, q1]; sep_perm) ?_
            refine Entails.trans (sepConj_mono (bupd_pair hFileSplit hPrep) (Entails.refl _)) ?_
            refine Entails.trans (bupd_frame_r _ _) (wpOps_store_bupd_elim ?_)
            rw [hOff48, hOff58, hOff8c, hOff90, hOff98]
            simp only [hCapNe, Bool.false_eq_true, ↓reduceIte, hCapSub]
            refine Entails.trans (Q := ⌜bufCap < 2 ^ 64 ∧ outBuf.toNat + bufCap ≤ 2 ^ 64⌝ ∗ _)
              (by sep_perm) ?_
            apply pure_sepConj_elim_left; intro hOutBnd
            prog_steps
            have hCookiePos :
                (ptsTo (ab 0 + 264#64) .full (Val.encodeLE .w64 (Val.int .w64 outBuf)) ∗
                 ptsTo (ab 0 + 272#64) .full (Val.encodeLE .w64 (Val.int .w64 (BitVec.ofNat 64 (bufCap - 1)))) ∗
                 ptsTo outBuf .full (Val.encodeLE .w8 (Val.int .w8 0#8)) ∗
                 SnTailOwn outBuf bufCap 0 tail) ⊢
                SnCookieOwn (ab 0 + 264#64) outBuf (ab 0 + 286#64) bufCap tail [] := by
              simp only [SnCookieOwn, h0, ↓reduceIte, List.take_nil, List.length_nil, Nat.sub_zero,
                ptsTo_nil, BitVec.add_zero]
              refine pure_sepConj_intro_left hOutBnd ?_
              have h272 : ab 0 + 264#64 + 8#64 = ab 0 + 272#64 := by bv_omega
              rw [h272]; dsimp only [Val.encodeLE, ptsToU64]; sep_perm
            refine Entails.trans (by dsimp only [F_vsn, fileFields]; sep_perm)
              (Entails.trans
                (sepConj_mono (Entails.trans (sepConj_mono (Entails.refl fileFields) hCookiePos) hPackFile)
                  (sepConj_mono hPackApCopy (Entails.refl (ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
                    fmtArgsMem mems ∗ ptsToUninit (ab 0 + 286#64) 1 ∗ F_vsn)))) ?_)
            dsimp only [scVsn]
            prog_ext_call (Arm64EnvCtx.withCallFam_self _ _ _ _ (ab 0)) with (ptsToUninit (ab 0 + 286#64) 1 ∗ F_vsn)
            · dsimp only [vsnprintfVfprintfV4Spec, mkV4GprSpec, matchGprList]
              refine Entails.trans ?_
                (sepConj_mono
                  (pure_sepConj_intro_left
                    ⟨rfl, hFAddrNe, rfl, rfl, rfl, hItemsValid, hVaMatch, hFmtVa, hFmtLen⟩
                    (Entails.refl _))
                  (Entails.refl (ptsToUninit (ab 0 + 286#64) 1 ∗ F_vsn)))
              sep_perm
            · intro rets
              dsimp only [vsnprintfVfprintfV4Spec, mkV4GprSpec, matchGprList]
              cases rets with
              | nil => exact pure_sepConj_elim_left False.elim
              | cons r1 rs =>
                cases r1 with
                | int w r1 =>
                  cases w with
                  | w64 =>
                    cases rs with
                    | nil =>
                      dsimp only [matchGprList]
                      rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hr1; subst hr1
                      prog_steps
                      refine Entails.trans (by dsimp only [F_vsn, scVsn]; simp only [h0, ↓reduceIte]; sep_perm)
                        (Entails.trans
                          (sepConj_mono hReclaimPost
                            (Entails.refl (ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ fmtArgsMem mems ∗
                              ptsToUninit (ab 0 + 280#64) 6 ∗ ptsToUninit (ab 0 + 287#64) 1 ∗ ctx)))
                          (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
                      dsimp only [matchGprList]
                      refine Entails.trans ?_
                        (sepConj_mono (pure_sepConj_intro_left hAbVa (Entails.refl _))
                          (pure_sepConj_intro_left rfl (Entails.refl _)))
                      sep_perm
                    | cons _ _ => exact pure_sepConj_elim_left False.elim
                  | _ => exact pure_sepConj_elim_left False.elim
                | _ => exact pure_sepConj_elim_left False.elim
    )

/-! ## 5. `zig_snprintf_ok` (ProofLib V5 `MidProg` with `AtSp` Stack Arguments) -/

private def snprintfSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "vsnprintf"
  | _ => 0#64

private def snprintfStackOf : SymId → Nat
  | 0 => zigVsnprintfStackNeed
  | _ => 0

private def snprintfVsnprintfV4Spec (outBuf fmtAddr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq : Dfrac) (items : List FmtItem)
    (mems : List FmtArgMem) (vc : VaListCfg) : V4CallSpec SepProp :=
  let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
  mkV4GprSpec 1 4 1
    (fun xs =>
      match xs with
      | [x0, x1, x2, x3] =>
          ⌜x0 = outBuf ∧ x1 = BitVec.ofNat 64 bufCap ∧ x2 = fmtAddr ∧ x3 = vc.apAddr ∧
            bufCap < 2 ^ 64 ∧
            FmtItemsValid items mems ∧ VaSlotsMatch vc 0 mems ∧
            fmtAddr.toNat + (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 ∧
            (fmtItemsFmtBytes items).length < 2 ^ 31⌝ ∗
          SnOutPre outBuf bufCap tail ∗
          ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
          vc.own 0 ∗
          fmtArgsMem mems
      | _ => ⌜False⌝)
    (fun _ rs =>
      match rs with
      | [r0] =>
          ⌜r0 = BitVec.ofNat 64 out.length⌝ ∗
          SnOutPost outBuf bufCap tail out ∗
          ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
          vc.own 0 ∗
          fmtArgsMem mems
      | _ => ⌜False⌝)

private def snprintfExtEnv (pl : LinkPlacement) (outBuf fmtAddr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq : Dfrac)
    (items : List FmtItem) (mems : List FmtArgMem) : Arm64EnvCtx :=
  (Arm64EnvCtx.empty (snprintfSymAddr pl) zigSnprintf_ccTable).withCallFam
    0 1 (snprintfVsnprintfV4Spec outBuf fmtAddr bufCap tail fmtDq items mems)

private def snprintfV4Spec (outBuf fmtAddr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq : Dfrac) (stackSlots : List (BitVec 64))
    (items : List FmtItem) (mems : List FmtArgMem) (sp0 : BitVec 64) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [Val.int .w64 a0, Val.int .w64 a1, Val.int .w64 a2,
       Val.int .w64 a3, Val.int .w64 a4, Val.int .w64 a5,
       Val.int .w64 a6, Val.int .w64 a7,
       Val.v128 _, Val.v128 _, Val.v128 _, Val.v128 _,
       Val.v128 _, Val.v128 _, Val.v128 _, Val.v128 _] =>
      ⌜a0 = outBuf ∧ a1 = BitVec.ofNat 64 bufCap ∧ a2 = fmtAddr ∧
        bufCap < 2 ^ 64 ∧
        FmtItemsValid items mems ∧
        SnprintfArgsMatch a3 a4 a5 a6 a7 stackSlots mems ∧
        fmtAddr.toNat + (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 ∧
        (fmtItemsFmtBytes items).length < 2 ^ 31⌝ ∗
      SnOutPre outBuf bufCap tail ∗
      ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
      ptsToU64List sp0 .full stackSlots ∗
      fmtArgsMem mems
    | _ => ⌜False⌝
  post := fun _ rets =>
    match rets with
    | [Val.int .w64 r0] =>
      let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
      ⌜r0 = BitVec.ofNat 64 out.length⌝ ∗
      SnOutPost outBuf bufCap tail out ∗
      ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
      ptsToU64List sp0 .full stackSlots ∗
      fmtArgsMem mems
    | _ => ⌜False⌝

private theorem allocaRes_snprintf_eq (ab : AllocaId → BitVec 64) :
    midAllocaRes arm64V4Arch.logic zigSnprintf_l1.allocas ab =
      (⌜(ab 0).toNat + 240 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 240 ∗ emp) := rfl

private theorem vaSlotsMatch_of_snprintfArgsMatch (apAddr grTop stackBase : BitVec 64)
    (dq : Dfrac) (a3 a4 a5 a6 a7 : BitVec 64) (stackSlots : List (BitVec 64))
    (mems : List FmtArgMem)
    (hMatch : SnprintfArgsMatch a3 a4 a5 a6 a7 stackSlots mems) :
    VaSlotsMatch
      { apAddr := apAddr, dq := dq, grTop := grTop, stackBase := stackBase,
        gprSlots := [a3, a4, a5, a6, a7], stackSlots := stackSlots } 0 mems := by
  obtain ⟨hLen, hEq⟩ := hMatch
  refine ⟨by simpa [VaListCfg.allSlots] using hLen, fun k hk => ?_⟩
  simpa [VaListCfg.allSlots] using hEq k hk

private theorem snprintf_frame_reclaim (b : BitVec 64)
    (q0 q1 q2 q3 q4 q5 q6 q7 v0 v1 : BitVec 128)
    (a3 a4 a5 a6 a7 : BitVec 64) (vrTop : BitVec 64) (vrOffs : BitVec 32) (sp0 : BitVec 64) :
    (ptsTo b .full (Val.encodeLE .w128 (Val.v128 q0)) ∗
     ptsTo (b + 16#64) .full (Val.encodeLE .w128 (Val.v128 q1)) ∗
     ptsTo (b + 32#64) .full (Val.encodeLE .w128 (Val.v128 q2)) ∗
     ptsTo (b + 48#64) .full (Val.encodeLE .w128 (Val.v128 q3)) ∗
     ptsTo (b + 64#64) .full (Val.encodeLE .w128 (Val.v128 q4)) ∗
     ptsTo (b + 80#64) .full (Val.encodeLE .w128 (Val.v128 q5)) ∗
     ptsTo (b + 96#64) .full (Val.encodeLE .w128 (Val.v128 q6)) ∗
     ptsTo (b + 112#64) .full (Val.encodeLE .w128 (Val.v128 q7)) ∗
     ptsToUninit (b + 128#64) 8 ∗
     ptsToU64List ((b + 176#64) - BitVec.ofNat 64 (8 * 5)) .full [a3, a4, a5, a6, a7] ∗
     VaListCursor (b + 176#64) (b + 176#64) sp0 5 0 vrTop vrOffs ∗
     ptsToU128 (b + 208#64) .full v0 ∗
     ptsToU128 (b + 224#64) .full v1) ⊢
    |==> (
     ptsToUninit b 16 ∗ ptsToUninit (b + 16#64) 16 ∗
     ptsToUninit (b + 32#64) 16 ∗ ptsToUninit (b + 48#64) 16 ∗
     ptsToUninit (b + 64#64) 16 ∗ ptsToUninit (b + 80#64) 16 ∗
     ptsToUninit (b + 96#64) 16 ∗ ptsToUninit (b + 112#64) 16 ∗
     ptsToUninit (b + 128#64) 8 ∗
     ptsToUninit (b + 136#64) 8 ∗ ptsToUninit (b + 144#64) 8 ∗
     ptsToUninit (b + 152#64) 8 ∗ ptsToUninit (b + 160#64) 8 ∗
     ptsToUninit (b + 168#64) 8 ∗
     ptsToUninit (b + 176#64) 16 ∗ ptsToUninit (b + 192#64) 16 ∗
     ptsToUninit (b + 208#64) 8 ∗ ptsToUninit (b + 216#64) 8 ∗
     ptsToUninit (b + 224#64) 8 ∗ ptsToUninit (b + 232#64) 8) := by
  have hQ : ∀ (a : BitVec 64) (v : BitVec 128),
      ptsTo a .full (Val.encodeLE .w128 (Val.v128 v)) ⊢ |==> ptsToUninit a 16 := fun a v =>
    AtomSep.spatial_ptsTo_bupd_uninit_0 (Entails.refl _) (by simp [Val.encodeLE, AsmCore.leBytes128]) rfl
  have hGpr :
      ptsToU64List ((b + 176#64) - BitVec.ofNat 64 (8 * 5)) .full [a3, a4, a5, a6, a7] ⊢
      |==> (ptsToUninit (b + 136#64) 8 ∗ ptsToUninit (b + 144#64) 8 ∗
            ptsToUninit (b + 152#64) 8 ∗ ptsToUninit (b + 160#64) 8 ∗
            ptsToUninit (b + 168#64) 8) := by
    simp only [ptsToU64List, sepConj_emp]
    have ha0 : (b + 176#64) - BitVec.ofNat 64 (8 * 5) = b + 136#64 := by bv_omega
    have ha1 : (b + 136#64) + 8#64 = b + 144#64 := by bv_omega
    have ha2 : (b + 144#64) + 8#64 = b + 152#64 := by bv_omega
    have ha3 : (b + 152#64) + 8#64 = b + 160#64 := by bv_omega
    have ha4 : (b + 160#64) + 8#64 = b + 168#64 := by bv_omega
    rw [ha0, ha1, ha2, ha3, ha4]
    have hU : ∀ (a : BitVec 64) (v : BitVec 64), ptsToU64 a .full v ⊢ |==> ptsToUninit a 8 :=
      fun a v => AtomSep.spatial_ptsTo_bupd_uninit_0 (Entails.refl _) (by simp [AsmCore.leBytes64]) rfl
    exact bupd_pair (hU _ a3) (bupd_pair (hU _ a4) (bupd_pair (hU _ a5) (bupd_pair (hU _ a6) (hU _ a7))))
  have hCur : VaListCursor (b + 176#64) (b + 176#64) sp0 5 0 vrTop vrOffs ⊢
      |==> (ptsToUninit (b + 176#64) 16 ∗ ptsToUninit (b + 192#64) 16) := by
    refine Entails.trans (vaListCursor_to_uninit (b + 176#64) (b + 176#64) sp0 5 0 vrTop vrOffs) (bupd_mono ?_)
    have hS : ptsToUninit (b + 176#64) 32 = (ptsToUninit (b + 176#64) 16 ∗ ptsToUninit ((b + 176#64) + BitVec.ofNat 64 16) 16) :=
      ProofLib.Core.V5.ptsToUninit_split_at (b + 176#64) 16 16 (by omega)
    rw [show (b + 176#64) + BitVec.ofNat 64 16 = b + 192#64 by bv_omega] at hS
    rw [hS]; exact Entails.refl _
  have hSplit16 : ∀ (a : BitVec 64) (v : BitVec 128),
      ptsToU128 a .full v ⊢ |==> (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 8) := fun a v => by
    refine Entails.trans (ptsToU128_to_uninit_sep a v) (bupd_mono ?_)
    have hS : ptsToUninit a 16 = (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 8) :=
      ProofLib.Core.V5.ptsToUninit_split_at a 8 8 (by omega)
    rw [hS]; exact Entails.refl _
  have hV0 : ptsToU128 (b + 208#64) .full v0 ⊢
      |==> (ptsToUninit (b + 208#64) 8 ∗ ptsToUninit (b + 216#64) 8) := by
    have := hSplit16 (b + 208#64) v0
    rwa [show (b + 208#64) + 8#64 = b + 216#64 by bv_omega] at this
  have hV1 : ptsToU128 (b + 224#64) .full v1 ⊢
      |==> (ptsToUninit (b + 224#64) 8 ∗ ptsToUninit (b + 232#64) 8) := by
    have := hSplit16 (b + 224#64) v1
    rwa [show (b + 224#64) + 8#64 = b + 232#64 by bv_omega] at this
  refine Entails.trans
    (bupd_pair (hQ _ q0) (bupd_pair (hQ _ q1) (bupd_pair (hQ _ q2) (bupd_pair (hQ _ q3)
      (bupd_pair (hQ _ q4) (bupd_pair (hQ _ q5) (bupd_pair (hQ _ q6) (bupd_pair (hQ _ q7)
        (bupd_pair (bupd_intro _) (bupd_pair hGpr (bupd_pair hCur (bupd_pair hV0 hV1))))))))))))
    (bupd_mono (by sep_perm))

/-- Verified AAPCS64 machine-code proof of Zig/musl `snprintf(s, n, fmt, ...)` (`zigSnprintfAtom`,
    27 insns) on ProofLib V5 `MidProg` with `AtSp` stack-argument support: saves `x3..x7` and
    `q0..q7` on the local stack, constructs the AAPCS64 `va_list` pointing at `gr_top` and
    caller's `rb.sp`, delegates to `vsnprintf`, and returns `BitVec.ofNat 64 out.length`. -/
public theorem zig_snprintf_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded zigSnprintfAtom pl)
    (hVen : ∀ off, pl.veneerAt zigSnprintfAtom.id off = none)
    (outBuf fmtAddr : BitVec 64) (bufCap : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq : Dfrac) (stackSlots : List (BitVec 64))
    (items : List FmtItem) (mems : List FmtArgMem)
    (hVsn : ∀ vc : VaListCfg,
      AbiCallOk onExit (pl.symAddr "vsnprintf") ctx
        (zigVsnprintfSpec outBuf fmtAddr bufCap tail fmtDq vc 0 items mems)) :
    AbiCallOk onExit (pl.atomAddr zigSnprintfAtom.id) ctx
      (zigSnprintfSpec outBuf fmtAddr bufCap tail fmtDq stackSlots items mems) := by
  let ext := snprintfExtEnv pl outBuf fmtAddr bufCap tail fmtDq items mems
  have hExtBase : Arm64ExtSound onExit ctx ext snprintfStackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (arm64ExtSound_empty _ _ _) rfl (fun _ => Nat.le_refl _)
      (fun vc rb => by dsimp only [aapcs64GprVals, zigVsnprintfSpec]; exact Entails.refl _)
      (fun vc rb rb' => by dsimp only [aapcs64GprVals, zigVsnprintfSpec]; exact Entails.refl _)
      hVsn
  have hExtAtSp : ∀ (sp0 : BitVec 64) (ab : AllocaId → BitVec 64),
      FrameChunksAbLayoutAt sp0 zigSnprintf_hints.frameSize zigSnprintf_hints.chunks ab →
      Arm64ExtSoundAtSp onExit ctx ext snprintfStackOf
        (frameChunksCallerSp zigSnprintf_hints.frameSize zigSnprintf_hints.chunks ab) .sysv :=
    fun _ _ _ => arm64ExtSoundAtSp_of_extSound hExtBase
  have hLower :
      Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit (pl.atomAddr zigSnprintfAtom.id) ctx
        (fun ab => machEnvCtxAtSp onExit ctx ext snprintfStackOf
          (frameChunksCallerSp zigSnprintf_hints.frameSize zigSnprintf_hints.chunks ab) .sysv)
        zigSnprintf_cc zigSnprintfStackNeed .sysv
        (fun sp0 ab => FrameChunksAbLayoutAt sp0 zigSnprintf_hints.frameSize zigSnprintf_hints.chunks ab)
        zigSnprintf_l1 := by
    refine arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp onExit zigSnprintfAtom pl ctx
      zigSnprintf_ccTable zigSnprintf_cc zigSnprintf_hints zigSnprintf_l1
      (fun ab => machEnvCtxAtSp onExit ctx ext snprintfStackOf
        (frameChunksCallerSp zigSnprintf_hints.frameSize zigSnprintf_hints.chunks ab) .sysv)
      zigVsnprintfStackNeed (fun d => snprintfStackOf d.sym)
      rfl (fun _ hl => hl) hCode
      (Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noVeneers hVen))
      zigSnprintf_atom_ok
      (by intro d hd; simp only [zigSnprintf_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl; exact Nat.le_refl _)
      (fun ab desc calleeCc sig spec _ _ hd hLk hSig hCall => by
        simp only [zigSnprintf_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl
        refine ⟨rfl, ?_⟩
        have hRes : pl.resolveTarget (.sym "vsnprintf" false) 0 = ext.symAddr 0 := by
          change pl.resolveTarget (.sym "vsnprintf" false) 0 = pl.symAddr "vsnprintf"
          exact LinkPlacement.resolveTarget_sym_zero _ _ _
        rw [hRes]
        exact machEnvCtxAtSp_fnSpecAt hLk hSig hCall)
  have hAbiSp := abiCallOk_of_wpFnTerm_noTpidrAtSp
    (extFn := fun _ => ext) (stackOf := snprintfStackOf)
    (callerSpOf := fun ab => frameChunksCallerSp zigSnprintf_hints.frameSize zigSnprintf_hints.chunks ab)
    (spec := snprintfV4Spec outBuf fmtAddr bufCap tail fmtDq stackSlots items mems)
    hExtAtSp hLower (fun sp0 args ab hLay => by
      dsimp only [snprintfV4Spec]
      split
      · rename_i a0 a1 a2 a3 a4 a5 a6 a7 q0 q1 q2 q3 q4 q5 q6 q7
        rw [allocaRes_snprintf_eq, sepConj_emp, sepConj_assoc]
        apply pure_sepConj_elim_left
        rintro ⟨ha0, ha1, ha2, hCap64, hItemsValid, hArgsMatch, hFmtVa, hFmtLen⟩
        subst a0; subst a1; subst a2
        refine Entails.trans (Q := ⌜(ab 0).toNat + 240 ≤ 2 ^ 64⌝ ∗
          (ptsToUninit (ab 0) 240 ∗ SnOutPre outBuf bufCap tail ∗
           ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
           ptsToU64List sp0 .full stackSlots ∗ fmtArgsMem mems))
          (by sep_perm) ?_
        apply pure_sepConj_elim_left; intro hAbVa
        have hSpEq : ab 0 + 256#64 = sp0 :=
          FrameChunksAbLayoutAt.ab0_add_frameSize_eq_sp0 hLay (by decide)
        prog_enter
        -- Split 240 B local frame: 8*16 q0..q7, 8 pad, 5*8 GPR save, 2*16 ap_copy, 4*8 va_list init
        prog_alloca_split (ab 0) into
          [16, 16, 16, 16, 16, 16, 16, 16, 8, 8, 8, 8, 8, 8, 16, 16, 8, 8, 8, 8]
        -- Step up to `ldur q0, [ab 0 + 208]`
        prog_steps
        -- Combine the four 8-byte `va_list` init words at `ab 0 + 208..239` into two 16-byte words
        have h216 : (ab 0 + 208#64) + 8#64 = ab 0 + 216#64 := by bv_omega
        have h232 : (ab 0 + 224#64) + 8#64 = ab 0 + 232#64 := by bv_omega
        have hPair0 :
            (ptsTo (ab 0 + 208#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0 + 256#64))) ∗
             ptsTo (ab 0 + 216#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0 + 176#64)))) =
            ptsToU128 (ab 0 + 208#64) .full ((ab 0 + 176#64) ++ (ab 0 + 256#64)) := by
          rw [← h216]; exact ptsToU64_pair_eq_u128 _ .full _ _
        have hPair1 :
            (ptsTo (ab 0 + 224#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0 + 128#64))) ∗
             ptsTo (ab 0 + 232#64) .full (Val.encodeLE .w64 (Val.int .w64 0xffffff80ffffffd8#64))) =
            ptsToU128 (ab 0 + 224#64) .full (0xffffff80ffffffd8#64 ++ (ab 0 + 128#64)) := by
          rw [← h232]; exact ptsToU64_pair_eq_u128 _ .full _ _
        -- Step through `ldur q0, q1`, GPR/SIMD saves, and `stp q0, q1 [ab 0 + 176]` up to `bl vsnprintf`
        have hCombine :
            (ptsTo (ab 0 + 208#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0 + 256#64))) ∗
             ptsTo (ab 0 + 216#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0 + 176#64))) ∗
             ptsTo (ab 0 + 224#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0 + 128#64))) ∗
             ptsTo (ab 0 + 232#64) .full (Val.encodeLE .w64 (Val.int .w64 0xffffff80ffffffd8#64))) ⊢
            (ptsToU128 (ab 0 + 208#64) .full ((ab 0 + 176#64) ++ (ab 0 + 256#64)) ∗
             ptsToU128 (ab 0 + 224#64) .full (0xffffff80ffffffd8#64 ++ (ab 0 + 128#64))) := by
          rw [← hPair0, ← hPair1]; sep_perm
        refine Entails.trans (Q :=
          (ptsTo (ab 0 + 208#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0 + 256#64))) ∗
           ptsTo (ab 0 + 216#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0 + 176#64))) ∗
           ptsTo (ab 0 + 224#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0 + 128#64))) ∗
           ptsTo (ab 0 + 232#64) .full (Val.encodeLE .w64 (Val.int .w64 0xffffff80ffffffd8#64))) ∗ _)
          (by sep_perm)
          (Entails.trans (sepConj_mono hCombine (Entails.refl _)) ?_)
        prog_steps
        -- Build `VaListOwn` for `vcSn` at `ab 0 + 176`
        let vcSn : VaListCfg :=
          { apAddr := ab 0 + 176#64, dq := .full, grTop := ab 0 + 176#64,
            stackBase := sp0, gprSlots := [a3, a4, a5, a6, a7], stackSlots := stackSlots }
        have hVaOwn :
            (ptsTo (ab 0 + 176#64) .full (Val.encodeLE .w128 (Val.v128 ((ab 0 + 176#64) ++ (ab 0 + 256#64)))) ∗
             ptsTo (ab 0 + 192#64) .full (Val.encodeLE .w128 (Val.v128 (0xffffff80ffffffd8#64 ++ (ab 0 + 128#64)))) ∗
             ptsTo (ab 0 + 136#64) .full (Val.encodeLE .w64 (Val.int .w64 a3)) ∗
             ptsTo (ab 0 + 144#64) .full (Val.encodeLE .w64 (Val.int .w64 a4)) ∗
             ptsTo (ab 0 + 152#64) .full (Val.encodeLE .w64 (Val.int .w64 a5)) ∗
             ptsTo (ab 0 + 160#64) .full (Val.encodeLE .w64 (Val.int .w64 a6)) ∗
             ptsTo (ab 0 + 168#64) .full (Val.encodeLE .w64 (Val.int .w64 a7)) ∗
             ptsToU64List sp0 .full stackSlots) ⊢
            vcSn.own 0 := by
          have hUn0 :
              ptsTo (ab 0 + 176#64) .full (Val.encodeLE .w128 (Val.v128 ((ab 0 + 176#64) ++ (ab 0 + 256#64)))) =
              (ptsToU64 (ab 0 + 176#64) .full sp0 ∗ ptsToU64 ((ab 0 + 176#64) + 8#64) .full (ab 0 + 176#64)) := by
            rw [hSpEq]; exact (ptsToU64_pair_eq_u128 (ab 0 + 176#64) .full sp0 (ab 0 + 176#64)).symm
          have hOffsEq : (0xffffff80#32 ++ 0xffffffd8#32 : BitVec 64) = 0xffffff80ffffffd8#64 := by decide
          have hUn1 :
              ptsTo (ab 0 + 192#64) .full (Val.encodeLE .w128 (Val.v128 (0xffffff80ffffffd8#64 ++ (ab 0 + 128#64)))) =
              (ptsToU64 ((ab 0 + 176#64) + 16#64) .full (ab 0 + 128#64) ∗
               ptsToU32 ((ab 0 + 176#64) + 24#64) .full 0xffffffd8#32 ∗
               ptsToU32 ((ab 0 + 176#64) + 28#64) .full 0xffffff80#32) := by
            have h192 : (ab 0 + 176#64) + 16#64 = ab 0 + 192#64 := by bv_omega
            have h200 : (ab 0 + 176#64) + 24#64 = (ab 0 + 192#64) + 8#64 := by bv_omega
            have h204 : (ab 0 + 176#64) + 28#64 = (ab 0 + 192#64) + 12#64 := by bv_omega
            rw [h192, h200, h204, ← hOffsEq]
            exact (ptsToU64_u32_u32_eq_u128 (ab 0 + 192#64) .full (ab 0 + 128#64) 0xffffffd8#32 0xffffff80#32).symm
          have hg0 : (ab 0 + 176#64) - 40#64 = ab 0 + 136#64 := by bv_omega
          have hg1 : (ab 0 + 176#64) - 32#64 = ab 0 + 144#64 := by bv_omega
          have hg2 : (ab 0 + 176#64) - 24#64 = ab 0 + 152#64 := by bv_omega
          have hg3 : (ab 0 + 176#64) - 16#64 = ab 0 + 160#64 := by bv_omega
          have hg4 : (ab 0 + 176#64) - 8#64 = ab 0 + 168#64 := by bv_omega
          refine Entails.trans ?_ (vaListOwn_of_gprSlots (ab 0 + 176#64) (ab 0 + 176#64) sp0
            (ab 0 + 128#64) 0xffffff80#32 .full a3 a4 a5 a6 a7 stackSlots)
          rw [hUn0, hUn1, hg0, hg1, hg2, hg3, hg4]
          dsimp only [Val.encodeLE, ptsToU64]
          sep_perm
        let F_sn : SepProp :=
          ptsTo (ab 0) .full (Val.encodeLE .w128 (Val.v128 q0)) ∗
          ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (Val.v128 q1)) ∗
          ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (Val.v128 q2)) ∗
          ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (Val.v128 q3)) ∗
          ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (Val.v128 q4)) ∗
          ptsTo (ab 0 + 80#64) .full (Val.encodeLE .w128 (Val.v128 q5)) ∗
          ptsTo (ab 0 + 96#64) .full (Val.encodeLE .w128 (Val.v128 q6)) ∗
          ptsTo (ab 0 + 112#64) .full (Val.encodeLE .w128 (Val.v128 q7)) ∗
          ptsToUninit (ab 0 + 128#64) 8 ∗
          ptsToU128 (ab 0 + 208#64) .full ((ab 0 + 176#64) ++ (ab 0 + 256#64)) ∗
          ptsToU128 (ab 0 + 224#64) .full (0xffffff80ffffffd8#64 ++ (ab 0 + 128#64))
        refine Entails.trans (by dsimp only [F_sn]; sep_perm)
          (Entails.trans
            (sepConj_mono hVaOwn
              (Entails.refl (SnOutPre outBuf bufCap tail ∗
                ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ fmtArgsMem mems ∗ F_sn))) ?_)
        have hVaMatch := vaSlotsMatch_of_snprintfArgsMatch (ab 0 + 176#64) (ab 0 + 176#64) sp0
          .full a3 a4 a5 a6 a7 stackSlots mems hArgsMatch
        prog_ext_call (Arm64EnvCtx.withCallFam_self _ _ _ _ vcSn) with F_sn
        · dsimp only [snprintfVsnprintfV4Spec, mkV4GprSpec, matchGprList, vcSn]
          refine Entails.trans ?_
            (sepConj_mono
              (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, hCap64, hItemsValid, hVaMatch, hFmtVa, hFmtLen⟩
                (Entails.refl _))
              (Entails.refl F_sn))
          sep_perm
        · intro rets
          dsimp only [snprintfVsnprintfV4Spec, mkV4GprSpec, matchGprList]
          cases rets with
          | nil => exact pure_sepConj_elim_left False.elim
          | cons r0 rs =>
            cases r0 with
            | int w r0 =>
              cases w with
              | w64 =>
                cases rs with
                | nil =>
                  dsimp only [matchGprList]
                  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hr0; subst hr0
                  prog_steps
                  refine Entails.trans (Q := vcSn.own 0 ∗
                    (SnOutPost outBuf bufCap tail (fmtItemsBytes items (mems.map FmtArgMem.toArg)) ∗
                     ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ fmtArgsMem mems ∗ F_sn))
                    (by sep_perm) ?_
                  refine elim_vaListOwn fun vrTop vrOffs => ?_
                  dsimp only [vcSn, VaListBacking, List.length_cons, List.length_nil]
                  have hReclaim := snprintf_frame_reclaim (ab 0) q0 q1 q2 q3 q4 q5 q6 q7
                    ((ab 0 + 176#64) ++ (ab 0 + 256#64))
                    (0xffffff80ffffffd8#64 ++ (ab 0 + 128#64))
                    a3 a4 a5 a6 a7 vrTop vrOffs sp0
                  refine Entails.trans (by dsimp only [F_sn]; sep_perm)
                    (Entails.trans
                      (sepConj_mono hReclaim
                        (Entails.refl (SnOutPost outBuf bufCap tail (fmtItemsBytes items (mems.map FmtArgMem.toArg)) ∗
                          ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
                          ptsToU64List sp0 .full stackSlots ∗ fmtArgsMem mems)))
                      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
                  refine Entails.trans ?_
                    (sepConj_mono
                      (pure_sepConj_intro_left hAbVa (Entails.refl _))
                      (pure_sepConj_intro_left rfl (Entails.refl _)))
                  sep_perm
                | cons _ _ => exact pure_sepConj_elim_left False.elim
              | _ => exact pure_sepConj_elim_left False.elim
            | _ => exact pure_sepConj_elim_left False.elim
      · exact pure_sepConj_elim_left False.elim)
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hAbiSp

/-! ## 6. FP-Capable `zig_vfprintf_fp_ok`, `zig_vsnprintf_fp_ok`, & `zig_snprintf_fp_ok` -/

/-- Pack/unpack a 32-byte `VaFpCursor` as two adjacent `ptsToU128` words for `ldp q, q` / `stp q, q`
    `va_copy` sequences. -/
private theorem vaFpCursor_eq_u128 (apAddr grTop vrTop stackBase : BitVec 64)
    (gprLen vrLen grIdx vrIdx stkIdx : Nat) :
    let stackPtr := stackBase + BitVec.ofNat 64 (8 * stkIdx)
    let grOffs : BitVec 32 :=
      if grIdx < gprLen then -BitVec.ofNat 32 (8 * (gprLen - grIdx)) else 0#32
    let vrOffs : BitVec 32 :=
      if vrIdx < vrLen then -BitVec.ofNat 32 (16 * (vrLen - vrIdx)) else 0#32
    VaFpCursor apAddr grTop vrTop stackBase gprLen vrLen grIdx vrIdx stkIdx =
      (⌜gprLen ≤ 8 ∧ vrLen ≤ 8 ∧ grIdx ≤ gprLen ∧ vrIdx ≤ vrLen⌝ ∗
        ptsToU128 apAddr .full (grTop ++ stackPtr) ∗
        ptsToU128 (apAddr + 16#64) .full ((vrOffs ++ grOffs) ++ vrTop)) := by
  intro stackPtr grOffs vrOffs
  unfold VaFpCursor
  dsimp only
  have h1 : apAddr + 24#64 = (apAddr + 16#64) + 8#64 := by bv_omega
  have h2 : apAddr + 28#64 = (apAddr + 16#64) + 12#64 := by bv_omega
  rw [h1, h2]
  have hL := ptsToU64_pair_eq_u128 apAddr .full stackPtr grTop
  have hR := ptsToU64_u32_u32_eq_u128 (apAddr + 16#64) .full vrTop grOffs vrOffs
  rw [← hL, ← hR]
  apply Entails.antisymm <;> sep_perm

private theorem elim_vaFpOwn_u128 {vc : VaFpCfg} {grIdx vrIdx stkIdx : Nat} {F R : SepProp}
    (h : vc.gprSlots.length ≤ 8 ∧ vc.vrSlots.length ≤ 8 ∧
         grIdx ≤ vc.gprSlots.length ∧ vrIdx ≤ vc.vrSlots.length →
      (ptsToU128 vc.apAddr .full (vc.grTop ++ (vc.stackBase + BitVec.ofNat 64 (8 * stkIdx))) ∗
       ptsToU128 (vc.apAddr + 16#64) .full
         (((if vrIdx < vc.vrSlots.length then -BitVec.ofNat 32 (16 * (vc.vrSlots.length - vrIdx)) else 0#32) ++
           (if grIdx < vc.gprSlots.length then -BitVec.ofNat 32 (8 * (vc.gprSlots.length - grIdx)) else 0#32)) ++
          vc.vrTop) ∗
       VaFpBacking vc.dq vc.grTop vc.vrTop vc.stackBase vc.gprSlots vc.vrSlots vc.stackSlots ∗ F) ⊢ R) :
    (vc.own grIdx vrIdx stkIdx ∗ F) ⊢ R := by
  unfold VaFpCfg.own VaFpOwn
  rw [vaFpCursor_eq_u128, sepConj_assoc, sepConj_assoc, sepConj_assoc]
  exact pure_sepConj_elim_left h

private theorem vaFpSlotsMatch_with_apAddr (vc : VaFpCfg) (ap2 : BitVec 64)
    (grIdx vrIdx stkIdx : Nat) (mems : List FmtArgMem) :
    VaFpSlotsMatch { vc with apAddr := ap2 } grIdx vrIdx stkIdx mems =
      VaFpSlotsMatch vc grIdx vrIdx stkIdx mems := by
  induction mems generalizing grIdx vrIdx stkIdx with
  | nil => rfl
  | cons m ms ih =>
    cases m <;> simp only [VaFpSlotsMatch, ih]

private def vfprintfFpPass2V4Spec (sc : SnStreamCfg) (vc : VaFpCfg) (fmtAddr : BitVec 64)
    (fmtDq : Dfrac) (grIdx0 vrIdx0 stkIdx0 : Nat) (items : List FmtItem) (mems : List FmtArgMem)
    (acc : List (BitVec 8)) (p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) :
    V4CallSpec SepProp :=
  let sc' : SnStreamCfg := { sc with fBuf := p.1, fBufSize := 80 }
  let vc' : VaFpCfg := { vc with apAddr := p.2.1 }
  let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
  let fin := vaFpFinalIdx vc' grIdx0 vrIdx0 stkIdx0 mems
  mkV4GprSpec 1 5 1
    (fun xs =>
      match xs with
      | [x0, x1, x2, x3, x4] =>
          ⌜x0 = sc'.fAddr ∧ sc'.fAddr ≠ 0#64 ∧ x1 = fmtAddr ∧ x2 = vc'.apAddr ∧
            x3 = p.2.2.1 ∧ x4 = p.2.2.2 ∧
            FmtItemsFpValid items mems ∧ VaFpSlotsMatch vc' grIdx0 vrIdx0 stkIdx0 mems ∧
            fmtAddr.toNat + (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 ∧ out.length < 2 ^ 31⌝ ∗
          ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ sc'.fileOwn true acc ∗
          vc'.own grIdx0 vrIdx0 stkIdx0 ∗ fmtArgsMem mems
      | _ => ⌜False⌝)
    (fun _ rs =>
      match rs with
      | [r0] =>
          ⌜r0 = BitVec.ofNat 64 out.length⌝ ∗
          ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ sc'.fileOwn true (acc ++ out) ∗
          vc'.own fin.1 fin.2.1 fin.2.2 ∗ fmtArgsMem mems
      | _ => ⌜False⌝)

private def vfprintfFpEnvCtx (pl : LinkPlacement) (sc : SnStreamCfg) (vc : VaFpCfg)
    (fmtAddr : BitVec 64) (fmtDq : Dfrac) (grIdx0 vrIdx0 stkIdx0 : Nat) (items : List FmtItem)
    (mems : List FmtArgMem) (acc : List (BitVec 8)) : Arm64EnvCtx :=
  let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
  let base : Arm64EnvCtx :=
    { Arm64EnvCtx.empty (vfprintfSymAddr pl) zigVfprintf_ccTable with
      callsInd := fun tgt ccId spec =>
        tgt = sc.snWriteAddr ∧ ccId = 3 ∧
        ∃ fBuf : BitVec 64, spec = vfprintfSnWriteV4Spec sc (acc ++ out) fBuf }
  ((base.withCallFam 0 1 (vfprintfPass1V4Spec fmtAddr fmtDq items))
    |>.withCallFam 0 1 (vfprintfFpPass2V4Spec sc vc fmtAddr fmtDq grIdx0 vrIdx0 stkIdx0 items mems acc))
    |>.withCallFam 2 2 (vfprintfTowriteV4Spec sc acc)

private theorem arm64ExtSound_vfprintf_fp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {sc : SnStreamCfg} {vc : VaFpCfg}
    {fmtAddr : BitVec 64} {fmtDq : Dfrac} {grIdx0 vrIdx0 stkIdx0 : Nat} {items : List FmtItem}
    {mems : List FmtArgMem} {acc : List (BitVec 8)}
    (hPass1 : ∀ ap2 nlArg nlType,
      AbiCallOk onExit (pl.atomAddr zigPrintfCoreAtom.id) ctx
        (zigPrintfCorePass1Spec fmtAddr ap2 nlArg nlType fmtDq items))
    (hPass2 : ∀ fBuf ap2 nlArg nlType,
      AbiCallOk onExit (pl.atomAddr zigPrintfCoreAtom.id) ctx
        (zigPrintfCorePass2FpSpec { sc with fBuf := fBuf, fBufSize := 80 } { vc with apAddr := ap2 }
          fmtAddr nlArg nlType fmtDq grIdx0 vrIdx0 stkIdx0 items mems acc))
    (hTowrite : ∀ fBuf,
      AbiCallOk onExit (pl.symAddr "__towrite") ctx
        (zigTowriteSpec sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr fBuf 80
          sc.bufCap sc.tail false acc)) :
    Arm64ExtSound onExit ctx
      (vfprintfFpEnvCtx pl sc vc fmtAddr fmtDq grIdx0 vrIdx0 stkIdx0 items mems acc)
      vfprintfStackOf .sysv := by
  unfold vfprintfFpEnvCtx
  refine arm64ExtSound_withCallFam_abiCallOk_gpr
    (arm64ExtSound_withCallFam_abiCallOk_gpr
      (arm64ExtSound_withCallFam_abiCallOk_gpr
        (fun _ _ _ _ _ h => False.elim h)
        rfl (fun _ => Nat.le_refl _)
        (fun p rb => by
          dsimp only [aapcs64GprVals, zigPrintfCorePass1Spec]
          exact Entails.refl _)
        (fun p rb rb' => by
          dsimp only [aapcs64GprVals, zigPrintfCorePass1Spec]
          exact Entails.refl _)
        (fun p => hPass1 p.1 p.2.1 p.2.2))
      rfl (fun _ => Nat.le_refl _)
      (fun p rb => by
        dsimp only [aapcs64GprVals, zigPrintfCorePass2FpSpec]
        exact Entails.refl _)
      (fun p rb rb' => by
        dsimp only [aapcs64GprVals, zigPrintfCorePass2FpSpec]
        exact Entails.refl _)
      (fun p => hPass2 p.1 p.2.1 p.2.2.1 p.2.2.2))
    rfl (fun _ => Nat.le_refl _)
    (fun fBuf rb => by
      dsimp only [aapcs64GprVals, zigTowriteSpec]
      refine pure_sepConj_elim_left fun h => ?_
      exact pure_sepConj_intro_left ⟨h, Or.inl rfl⟩ (Entails.refl _))
    (fun fBuf rb rb' => by
      dsimp only [aapcs64GprVals, zigTowriteSpec]
      exact Entails.refl _)
    (fun fBuf => hTowrite fBuf)

/-- FP-capable machine-code soundness of Zig/musl `vfprintf(f, fmt, ap)` (`zigVfprintfAtom`, 84 insns)
    on ProofLib V5 `MidProg`, parameterized by `AbiCallOk` hypotheses for `printf_core` (Pass 1 &
    FP Pass 2), `__towrite`, and indirect `f->write` (`sn_write`). -/
public theorem zig_vfprintf_fp_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded zigVfprintfAtom pl)
    (hVen : ∀ off, pl.veneerAt zigVfprintfAtom.id off = none)
    (sc : SnStreamCfg) (vc : VaFpCfg) (fmtAddr : BitVec 64)
    (fmtDq lockDq : Dfrac) (towriteDone : Bool) (grIdx0 vrIdx0 stkIdx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem) (acc : List (BitVec 8))
    (hPass1 : ∀ ap2 nlArg nlType,
      AbiCallOk onExit (pl.atomAddr zigPrintfCoreAtom.id) ctx
        (zigPrintfCorePass1Spec fmtAddr ap2 nlArg nlType fmtDq items))
    (hPass2 : ∀ fBuf ap2 nlArg nlType,
      AbiCallOk onExit (pl.atomAddr zigPrintfCoreAtom.id) ctx
        (zigPrintfCorePass2FpSpec { sc with fBuf := fBuf, fBufSize := 80 } { vc with apAddr := ap2 }
          fmtAddr nlArg nlType fmtDq grIdx0 vrIdx0 stkIdx0 items mems acc))
    (hTowrite : ∀ fBuf,
      AbiCallOk onExit (pl.symAddr "__towrite") ctx
        (zigTowriteSpec sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr fBuf 80
          sc.bufCap sc.tail false acc))
    (hSnWrite : ∀ fBuf,
      AbiCallOk onExit sc.snWriteAddr ctx
        (zigSnWriteSpec sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr fBuf 0#64
          80 sc.bufCap sc.tail .full (acc ++ fmtItemsBytes items (mems.map FmtArgMem.toArg)) [])) :
    AbiCallOk onExit (pl.atomAddr zigVfprintfAtom.id) ctx
      (zigVfprintfFpSpec sc vc fmtAddr fmtDq lockDq towriteDone grIdx0 vrIdx0 stkIdx0 items mems acc) := by
  let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
  let ext := vfprintfFpEnvCtx pl sc vc fmtAddr fmtDq grIdx0 vrIdx0 stkIdx0 items mems acc
  have hExt : Arm64ExtSound onExit ctx ext vfprintfStackOf .sysv :=
    arm64ExtSound_vfprintf_fp hPass1 hPass2 hTowrite
  have hLinked : Arm64ProgLinked onExit ctx vfprintfProg ext vfprintfStackOf .sysv := by
    refine (arm64ProgLinked_empty hExt).add (cc := zigVfprintf_cc) rfl ?_
    intro envCtx hSym hInd hCc hCalls
    have hMin : Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr zigVfprintfAtom.id) ctx
        envCtx zigVfprintf_cc (384 + zigPrintfCoreStackNeed) .sysv vfprintfAbPred zigVfprintf_l1 := by
      refine arm64AtomBridge_abiLowerSoundTermNoTpidrWithMin onExit zigVfprintfAtom pl ctx
        zigVfprintf_ccTable zigVfprintf_cc zigVfprintf_hints zigVfprintf_l1 envCtx
        zigPrintfCoreStackNeed (fun d => vfprintfStackOf d.sym)
        rfl (fun _ hl => hl) hCode
        (Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noVeneers hVen))
        zigVfprintf_atom_ok zigVfprintf_no_tpidr
        (by intro d hd; simp only [zigVfprintf_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl <;> decide)
        (fun desc calleeCc sig spec hd hLk hSig hCall => by
          have hTarget : pl.isUndefWeakTarget desc.target = false ∧
              pl.resolveTarget desc.target desc.addend = ext.symAddr desc.sym ∧
              desc.flavor = .sysv := by
            simp only [zigVfprintf_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl
            · exact ⟨rfl, (by
                have hId : zigPrintfCoreAtom.id = zigPrintfCoreAtomId := rfl
                change pl.resolveTarget (.atom zigPrintfCoreAtomId 0) 0 = pl.atomAddr zigPrintfCoreAtom.id
                rw [hId, LinkPlacement.resolveTarget_atom_zero]), rfl⟩
            · exact ⟨rfl, (by
                change pl.resolveTarget (.sym "__lockfile" false) 0 = pl.symAddr "__lockfile"
                exact LinkPlacement.resolveTarget_sym_zero _ _ _), rfl⟩
            · exact ⟨rfl, (by
                change pl.resolveTarget (.sym "__towrite" false) 0 = pl.symAddr "__towrite"
                exact LinkPlacement.resolveTarget_sym_zero _ _ _), rfl⟩
            · exact ⟨rfl, (by
                change pl.resolveTarget (.sym "__unlockfile" false) 0 = pl.symAddr "__unlockfile"
                exact LinkPlacement.resolveTarget_sym_zero _ _ _), rfl⟩
          refine ⟨hTarget.1, ?_⟩
          rw [hTarget.2.1]
          rw [hTarget.2.2] at hSig
          exact hCalls desc.sym desc.ccId calleeCc sig spec hLk hSig hCall)
        (hDataRefs := by intro _ h; cases h)
        (hIndCalls := fun desc calleeCc targetPc spec hd hLk hCall => by
          rw [hInd] at hCall
          rcases hCall with ⟨rfl, _, fBuf, rfl⟩
          simp only [zigVfprintf_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl
          have hCcEq : calleeCc = aapcs64CallConv 3 1 0 0 false := by
            simp only [zigVfprintf_ccTable, zigVfprintf_ccEntries] at hLk
            exact Option.some.inj hLk.symm
          subst hCcEq
          refine ⟨zigSnWriteStackNeed, CallSig.c 3 1 zigSnWriteStackNeed .sysv,
            by decide, rfl, ?_⟩
          exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
            (fun rb => by
              dsimp only [aapcs64GprVals, zigSnWriteSpec]
              refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2⟩ => ?_
              have hNil : emp ⊢ ptsTo 0#64 .full [] := by rw [ptsTo_nil]; exact Entails.refl _
              refine pure_sepConj_intro_left ⟨hx0, hx1, hx2, by decide, by decide⟩ ?_
              exact Entails.trans (by sep_perm) (sepConj_mono hNil (Entails.refl _)))
            (fun rb rb' => by
              dsimp only [aapcs64GprVals, zigSnWriteSpec]
              refine pure_sepConj_elim_left fun hr0 => ?_
              rw [List.append_nil, ptsTo_nil]
              exact pure_sepConj_intro_left hr0 (by sep_perm))
            (hSnWrite fBuf))
        (hGotRefs := by intro _ h; cases h)
        (hSyms := by intro _ h; cases h)
        (hTailTop := Or.inr (Or.inl (by decide)))
    rw [vfprintf_l2_eq_raise]
    exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines
      (ProofLib.V4.L2.raiseFn_meta .erased zigVfprintf_l1 {}).2.2 (affine_elim ctx)
      (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased emp AtomSep.sepPersistent_emp
        zigVfprintf_l1 {} (by intro _ _ h; cases h) (by intro _ _ h; cases h)) hMin
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 3) (nRets := 1)
    hLinked rfl (Nat.le_refl _)
    (fun xs =>
      match xs with
      | [x0, x1, x2] =>
          ⌜x0 = sc.fAddr ∧ sc.fAddr ≠ 0#64 ∧ sc.fBufSize = 0 ∧
            x1 = fmtAddr ∧ x2 = vc.apAddr ∧
            FmtItemsFpValid items mems ∧ VaFpSlotsMatch vc grIdx0 vrIdx0 stkIdx0 mems ∧
            fmtAddr.toNat + (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 ∧
            (fmtItemsFmtBytes items).length < 2 ^ 31⌝ ∗
          ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
          sc.fileOwn towriteDone acc ∗
          ptsToU32 (sc.fAddr + 0x8c#64) lockDq 0xffffffff#32 ∗
          vc.own grIdx0 vrIdx0 stkIdx0 ∗
          fmtArgsMem mems
      | _ => ⌜False⌝)
    (fun _ rs =>
      match rs with
      | [r0] =>
          ⌜r0 = BitVec.ofNat 64 out.length⌝ ∗
          ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
          SnFileRaw sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr sc.fBuf 0
            sc.bufCap sc.tail false (acc ++ out) [] ∗
          ptsToU32 (sc.fAddr + 0x8c#64) lockDq 0xffffffff#32 ∗
          vc.own grIdx0 vrIdx0 stkIdx0 ∗
          fmtArgsMem mems
      | _ => ⌜False⌝)
    (fun rb => by dsimp only [aapcs64GprVals, zigVfprintfFpSpec]; exact Entails.refl _)
    (fun rb rb' => by dsimp only [aapcs64GprVals, zigVfprintfFpSpec]; exact Entails.refl _)
    (fun xs hLen => by
      match xs with
      | [x0, x1, x2] =>
          prog_inline
          intro ab hLay
          have hBufNe : ab 0 ≠ 0#64 :=
            FrameChunksAbLayoutMin.ab_ne_zero hLay (by decide) (by decide) (by decide)
          rw [allocaRes_vfprintf_eq]
          dsimp only
          rw [sepConj_assoc, sepConj_comm ctx _, sepConj_assoc, sepConj_assoc]
          apply pure_sepConj_elim_left
          rintro ⟨hx0, hFNe, hBufSz0, hx1, hx2, hItemsValid, hVaMatch, hFmtVa, hFmtLen⟩
          subst x0; subst x1; subst x2
          have hOutLt : out.length < 2 ^ 31 := hItemsValid.2.2.2
          refine Entails.trans (Q := ⌜(ab 0).toNat + 320 ≤ 2 ^ 64⌝ ∗
            (ptsToUninit (ab 0) 320 ∗ ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
             sc.fileOwn towriteDone acc ∗ ptsToU32 (sc.fAddr + 0x8c#64) lockDq 0xffffffff#32 ∗
             vc.own grIdx0 vrIdx0 stkIdx0 ∗ fmtArgsMem mems ∗ ctx)) (by sep_perm) ?_
          apply pure_sepConj_elim_left; intro hAbVa
          refine Entails.trans (Q := sc.fileOwn towriteDone acc ∗
            (ptsToUninit (ab 0) 320 ∗ ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
             ptsToU32 (sc.fAddr + 0x8c#64) lockDq 0xffffffff#32 ∗
             vc.own grIdx0 vrIdx0 stkIdx0 ∗ fmtArgsMem mems ∗ ctx)) (by sep_perm) ?_
          refine elim_snFileOwn fun flushed buffered mode hAccEq hFBufNe hFBufVa hBufLen _ => ?_
          have hBufNil : buffered = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hBufNil
          simp only [List.append_nil] at hAccEq
          subst hAccEq
          rw [hBufSz0, ptsTo_nil, List.length_nil, Nat.sub_zero, ptsToUninit_zero]
          have h40 : sc.fAddr + 0x28#64 = sc.fAddr + 0x20#64 + 8#64 := by bv_omega
          have hPair20 :
              (ptsToU64 (sc.fAddr + 0x20#64) .full (if towriteDone then sc.fBuf + 0#64 else 0#64) ∗
               ptsToU64 (sc.fAddr + 0x28#64) .full (if towriteDone then sc.fBuf + 0#64 else 0#64)) =
              ptsToU128 (sc.fAddr + 0x20#64) .full
                ((if towriteDone then sc.fBuf + 0#64 else 0#64) ++
                 (if towriteDone then sc.fBuf + 0#64 else 0#64)) := by
            rw [h40]; exact ptsToU64_pair_eq_u128 (sc.fAddr + 0x20#64) .full _ _
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl] at *
          refine Entails.trans (Q := vc.own grIdx0 vrIdx0 stkIdx0 ∗
            (ptsToU32 sc.fAddr .full 0#32 ∗ ptsToU128 (sc.fAddr + 0x08#64) .full 0#128 ∗
             ptsToU128 (sc.fAddr + 0x20#64) .full
               ((if towriteDone then sc.fBuf + 0#64 else 0#64) ++
                (if towriteDone then sc.fBuf + 0#64 else 0#64)) ∗
             ptsToU64 (sc.fAddr + 0x38#64) .full (if towriteDone then sc.fBuf else 0#64) ∗
             ptsToU64 (sc.fAddr + 0x48#64) .full sc.snWriteAddr ∗
             ptsToU64 (sc.fAddr + 0x58#64) .full sc.fBuf ∗
             ptsToU64 (sc.fAddr + 0x60#64) .full 0#64 ∗
             ptsToU32 (sc.fAddr + 0x88#64) .full mode ∗
             ptsToU32 (sc.fAddr + 0x90#64) .full 0xffffffff#32 ∗
             ptsToU64 (sc.fAddr + 0x98#64) .full sc.cookieAddr ∗
             SnCookieOwn sc.cookieAddr sc.outBuf sc.dummyAddr sc.bufCap sc.tail flushed ∗
             ptsToUninit (ab 0) 320 ∗ ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
             ptsToU32 (sc.fAddr + 0x8c#64) lockDq 0xffffffff#32 ∗ fmtArgsMem mems ∗ ctx))
            (by rw [← hPair20]; sep_perm) ?_
          refine elim_vaFpOwn_u128 fun hVaIdxBnd => ?_
          prog_alloca_split (ab 0) into [80, 160, 16, 16, 8, 8, 16, 16]
          prog_steps
          prog_ext_call! (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
            (Arm64EnvCtx.withCallFam_self _ _ _ _ (ab 0 + 288#64, ab 0 + 80#64, ab 0 + 240#64)))) => r1
          · exact ⟨rfl, rfl, by bv_omega, by bv_omega, by bv_omega, hItemsValid.1, hFmtVa, hFmtLen⟩
          rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hr1; subst hr1
          prog_steps
          let q0 : BitVec 128 := vc.grTop ++ (vc.stackBase + BitVec.ofNat 64 (8 * stkIdx0))
          let q1 : BitVec 128 :=
            ((if vrIdx0 < vc.vrSlots.length then -BitVec.ofNat 32 (16 * (vc.vrSlots.length - vrIdx0)) else 0#32) ++
             (if grIdx0 < vc.gprSlots.length then -BitVec.ofNat 32 (8 * (vc.gprSlots.length - grIdx0)) else 0#32)) ++
            vc.vrTop
          let F_const : SepProp :=
            ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
            ptsToU32 (sc.fAddr + 0x8c#64) lockDq 0xffffffff#32 ∗
            ptsToU128 vc.apAddr .full q0 ∗
            ptsToU128 (vc.apAddr + 16#64) .full q1 ∗
            ptsToUninit (ab 0 + 80#64) 160 ∗
            ptsTo (ab 0 + 240#64) .full (Val.encodeLE .w128 (Val.v128 0#128)) ∗
            ptsTo (ab 0 + 256#64) .full (Val.encodeLE .w128 (Val.v128 0#128)) ∗
            ptsTo (ab 0 + 272#64) .full (Val.encodeLE .w64 (Val.int .w64 0#64)) ∗
            ptsToUninit (ab 0 + 280#64) 8 ∗
            fmtArgsMem mems ∗ ctx
          have hAbVa80 : (ab 0).toNat + 80 < 2 ^ 64 := by omega
          have hPackToWrite :
              (ptsTo sc.fAddr .full (Val.encodeLE .w32 (Val.int .w32 0#32)) ∗
               ptsToU128 (sc.fAddr + 8#64) .full 0#128 ∗
               ptsTo (sc.fAddr + 32#64) .full (Val.encodeLE .w128 (Val.v128 0#128)) ∗
               ptsTo (sc.fAddr + 56#64) .full (Val.encodeLE .w64 (Val.int .w64 0#64)) ∗
               ptsToU64 (sc.fAddr + 72#64) .full sc.snWriteAddr ∗
               ptsTo (sc.fAddr + 88#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0))) ∗
               ptsTo (sc.fAddr + 96#64) .full (Val.encodeLE .w64 (Val.int .w64 80#64)) ∗
               ptsToU32 (sc.fAddr + 136#64) .full mode ∗
               ptsToU32 (sc.fAddr + 144#64) .full 0xffffffff#32 ∗
               ptsToU64 (sc.fAddr + 152#64) .full sc.cookieAddr ∗
               ptsToUninit (ab 0) 80 ∗
               SnCookieOwn sc.cookieAddr sc.outBuf sc.dummyAddr sc.bufCap sc.tail flushed) ⊢
              SnFileOwn sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr (ab 0) 80
                sc.bufCap sc.tail false flushed := by
            refine Entails.trans ?_ (snFileRaw_to_own (flushed := flushed) (buffered := []) (List.append_nil _))
            unfold SnFileRaw
            refine Entails.trans ?_ (sepExists_intro _ mode)
            refine pure_sepConj_intro_left ⟨hBufNe, hAbVa80, by decide, fun _ => rfl⟩ ?_
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.sub_zero, ptsTo_nil]
            have h0 : BitVec.ofNat 64 0 = 0#64 := rfl
            rw [h0, BitVec.add_zero]
            have hUn128 : ptsTo (sc.fAddr + 32#64) .full (Val.encodeLE .w128 (Val.v128 0#128)) =
                (ptsToU64 (sc.fAddr + 32#64) .full 0#64 ∗ ptsToU64 (sc.fAddr + 40#64) .full 0#64) := by
              rw [h40, ptsToU64_pair_eq_u128]; rfl
            rw [hUn128]
            dsimp only [Val.encodeLE, ptsToU64, ptsToU32]
            sep_perm
          let F_ap2Raw : SepProp :=
            ptsTo (ab 0 + 288#64) .full (Val.encodeLE .w128 (Val.v128 q0)) ∗
            ptsTo (ab 0 + 304#64) .full (Val.encodeLE .w128 (Val.v128 q1)) ∗
            VaFpBacking vc.dq vc.grTop vc.vrTop vc.stackBase vc.gprSlots vc.vrSlots vc.stackSlots
          refine Entails.trans (by dsimp only [F_const, F_ap2Raw, q0, q1]; sep_perm)
            (Entails.trans (sepConj_mono hPackToWrite (Entails.refl (F_ap2Raw ∗ F_const))) ?_)
          prog_ext_call! (Arm64EnvCtx.withCallFam_self _ _ _ _ (ab 0)) => r2
          rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hr2
          prog_steps
          prog_branch_true
          prog_steps
          have hPackAp2 : F_ap2Raw ⊢
              VaFpCfg.own { vc with apAddr := ab 0 + 288#64 } grIdx0 vrIdx0 stkIdx0 := by
            unfold VaFpCfg.own VaFpOwn
            dsimp only [F_ap2Raw, q0, q1]
            rw [vaFpCursor_eq_u128]
            have h304 : ab 0 + 288#64 + 16#64 = ab 0 + 304#64 := by bv_omega
            rw [h304]
            dsimp only [Val.encodeLE, ptsToU128]
            refine Entails.trans (sepConj_mono (pure_sepConj_intro_left hVaIdxBnd (Entails.refl _)) (Entails.refl _)) ?_
            sep_perm
          let scBuf : SnStreamCfg := { sc with fBuf := ab 0, fBufSize := 80 }
          refine Entails.trans (by dsimp only [scBuf, SnStreamCfg.fileOwn]; sep_perm)
            (Entails.trans (sepConj_mono hPackAp2 (Entails.refl (scBuf.fileOwn true flushed ∗ F_const))) ?_)
          dsimp only [F_const]
          have hVaMatch2 :
              VaFpSlotsMatch { vc with apAddr := ab 0 + 288#64 } grIdx0 vrIdx0 stkIdx0 mems := by
            rwa [vaFpSlotsMatch_with_apAddr]
          prog_ext_call! (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _
            (ab 0, ab 0 + 288#64, ab 0 + 80#64, ab 0 + 240#64))) => r3
          dsimp only
          rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hr3; subst hr3
          let fin := vaFpFinalIdx { vc with apAddr := ab 0 + 288#64 } grIdx0 vrIdx0 stkIdx0 mems
          let va2Post : SepProp :=
            VaFpCfg.own { vc with apAddr := ab 0 + 288#64 } fin.1 fin.2.1 fin.2.2
          refine Entails.trans (Q := scBuf.fileOwn true (flushed ++ out) ∗ (va2Post ∗ F_const))
            (by dsimp only [scBuf, va2Post, fin, F_const]; sep_perm) ?_
          refine elim_snFileOwn (sc := scBuf)
            fun fl2 bf2 mode2 hAcc2 hNe2 hVa2 hLen2 hTd2 => ?_
          prog_steps
          simp only [beq_iff_eq, hFBufNe, ↓reduceIte]
          prog_steps
          have hRepack2 :
              (ptsToU32 sc.fAddr .full 0#32 ∗ ptsToU128 (sc.fAddr + 8#64) .full 0#128 ∗
               ptsToU64 (sc.fAddr + 32#64) .full (ab 0 + BitVec.ofNat 64 80) ∗
               ptsToU64 (sc.fAddr + 40#64) .full (ab 0 + BitVec.ofNat 64 bf2.length) ∗
               ptsToU64 (sc.fAddr + 56#64) .full (ab 0) ∗
               ptsToU64 (sc.fAddr + 72#64) .full sc.snWriteAddr ∗
               ptsToU64 (sc.fAddr + 88#64) .full (ab 0) ∗
               ptsToU64 (sc.fAddr + 96#64) .full (BitVec.ofNat 64 80) ∗
               ptsToU32 (sc.fAddr + 136#64) .full mode2 ∗
               ptsToU32 (sc.fAddr + 144#64) .full 0xffffffff#32 ∗
               ptsToU64 (sc.fAddr + 152#64) .full sc.cookieAddr ∗
               ptsTo (ab 0) .full bf2 ∗
               ptsToUninit (ab 0 + BitVec.ofNat 64 bf2.length) (80 - bf2.length) ∗
               SnCookieOwn sc.cookieAddr sc.outBuf sc.dummyAddr sc.bufCap sc.tail fl2) ⊢
              SnFileOwn sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr (ab 0) 80
                sc.bufCap sc.tail true (flushed ++ out) := by
            refine Entails.trans ?_ (snFileRaw_to_own (flushed := fl2) (buffered := bf2) hAcc2)
            unfold SnFileRaw
            refine Entails.trans ?_ (sepExists_intro _ mode2)
            refine pure_sepConj_intro_left ⟨hNe2, hVa2, hLen2, hTd2⟩ ?_
            simp only [↓reduceIte]
            sep_perm
          refine Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono hRepack2 (Entails.refl (va2Post ∗ F_const))) ?_)
          prog_ind_call! (⟨rfl, rfl, ab 0, rfl⟩ :
            arm64V4Arch.hasCallInd ext sc.snWriteAddr 3 (vfprintfSnWriteV4Spec sc (flushed ++ out) (ab 0))) => r4
          rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hr4; subst hr4
          refine elim_snFileRaw fun mode3 _ _ _ _ => ?_
          simp only [↓reduceIte, List.length_nil, Nat.sub_zero, ptsTo_nil]
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
          prog_steps
          have hPair20Post :
              (ptsToU64 (sc.fAddr + 32#64) .full (ab 0 + 80#64) ∗
               ptsToU64 (sc.fAddr + 40#64) .full (ab 0)) =
              ptsToU128 (sc.fAddr + 32#64) .full (ab 0 ++ (ab 0 + 80#64)) := by
            rw [h40]; exact ptsToU64_pair_eq_u128 (sc.fAddr + 32#64) .full _ _
          rw [← sepConj_assoc (ptsToU64 (sc.fAddr + 32#64) .full (ab 0 + 80#64)), hPair20Post]
          prog_steps
          have hPackFilePost :
              (ptsTo sc.fAddr .full (Val.encodeLE .w32 (Val.int .w32 0#32)) ∗
               ptsToU128 (sc.fAddr + 8#64) .full 0#128 ∗
               ptsTo (sc.fAddr + 32#64) .full (Val.encodeLE .w128 (Val.v128 0#128)) ∗
               ptsTo (sc.fAddr + 56#64) .full (Val.encodeLE .w64 (Val.int .w64 0#64)) ∗
               ptsToU64 (sc.fAddr + 72#64) .full sc.snWriteAddr ∗
               ptsTo (sc.fAddr + 88#64) .full (Val.encodeLE .w64 (Val.int .w64 sc.fBuf)) ∗
               ptsTo (sc.fAddr + 96#64) .full (Val.encodeLE .w64 (Val.int .w64 0#64)) ∗
               ptsToU32 (sc.fAddr + 136#64) .full mode3 ∗
               ptsToU32 (sc.fAddr + 144#64) .full 0xffffffff#32 ∗
               ptsToU64 (sc.fAddr + 152#64) .full sc.cookieAddr ∗
               SnCookieOwn sc.cookieAddr sc.outBuf sc.dummyAddr sc.bufCap sc.tail (flushed ++ out)) ⊢
              SnFileRaw sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr sc.fBuf 0
                sc.bufCap sc.tail false (flushed ++ out) [] := by
            unfold SnFileRaw
            refine Entails.trans ?_ (sepExists_intro _ mode3)
            refine pure_sepConj_intro_left ⟨hFBufNe, by rw [hBufSz0] at hFBufVa; exact hFBufVa, by decide, fun _ => rfl⟩ ?_
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.sub_zero, ptsTo_nil, ptsToUninit_zero]
            have hUn128 : ptsTo (sc.fAddr + 32#64) .full (Val.encodeLE .w128 (Val.v128 0#128)) =
                (ptsToU64 (sc.fAddr + 32#64) .full 0#64 ∗ ptsToU64 (sc.fAddr + 40#64) .full 0#64) := by
              rw [h40, ptsToU64_pair_eq_u128]; rfl
            rw [hUn128]
            dsimp only [Val.encodeLE, ptsToU64, ptsToU32]
            sep_perm
          let filePost : SepProp :=
            SnFileRaw sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr sc.fBuf 0
              sc.bufCap sc.tail false (flushed ++ out) []
          refine Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono hPackFilePost (Entails.refl (ptsToUninit (ab 0) 80 ∗ va2Post ∗ F_const))) ?_)
          have hUnfVa2 : va2Post =
              (VaFpCursor (ab 0 + 288#64) vc.grTop vc.vrTop vc.stackBase
                 vc.gprSlots.length vc.vrSlots.length fin.1 fin.2.1 fin.2.2 ∗
               VaFpBacking vc.dq vc.grTop vc.vrTop vc.stackBase vc.gprSlots vc.vrSlots vc.stackSlots) := rfl
          rw [hUnfVa2]
          have hAp2Down := vaFpCursor_to_uninit (ab 0 + 288#64) vc.grTop vc.vrTop vc.stackBase
            vc.gprSlots.length vc.vrSlots.length fin.1 fin.2.1 fin.2.2
          have hNlDown :
              (ptsTo (ab 0 + 240#64) .full (Val.encodeLE .w128 (Val.v128 0#128)) ∗
               ptsTo (ab 0 + 256#64) .full (Val.encodeLE .w128 (Val.v128 0#128)) ∗
               ptsTo (ab 0 + 272#64) .full (Val.encodeLE .w64 (Val.int .w64 0#64))) ⊢
              |==> (ptsToUninit (ab 0 + 240#64) 16 ∗ ptsToUninit (ab 0 + 256#64) 16 ∗
                    ptsToUninit (ab 0 + 272#64) 8) :=
            bupd_pair (ptsToU128_to_uninit_sep (ab 0 + 240#64) 0#128)
              (bupd_pair (ptsToU128_to_uninit_sep (ab 0 + 256#64) 0#128)
                (AtomSep.ptsToU64_to_uninit (ab 0 + 272#64) 0#64))
          have hRestoreVa :
              (ptsToU128 vc.apAddr .full q0 ∗
               ptsToU128 (vc.apAddr + 16#64) .full q1 ∗
               VaFpBacking vc.dq vc.grTop vc.vrTop vc.stackBase vc.gprSlots vc.vrSlots vc.stackSlots) ⊢
              vc.own grIdx0 vrIdx0 stkIdx0 := by
            unfold VaFpCfg.own VaFpOwn
            dsimp only [q0, q1]
            rw [vaFpCursor_eq_u128]
            refine Entails.trans (sepConj_mono (pure_sepConj_intro_left hVaIdxBnd (Entails.refl _)) (Entails.refl _)) ?_
            sep_perm
          let F_rem : SepProp :=
            filePost ∗ ptsToUninit (ab 0) 80 ∗ ptsToUninit (ab 0 + 80#64) 160 ∗
            ptsToUninit (ab 0 + 280#64) 8 ∗ ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
            ptsToU32 (sc.fAddr + 0x8c#64) lockDq 0xffffffff#32 ∗ fmtArgsMem mems ∗ ctx
          have hDown := bupd_pair hAp2Down hNlDown
          refine Entails.trans (by dsimp only [F_const, F_rem]; sep_perm)
            (Entails.trans (sepConj_mono hDown (sepConj_mono hRestoreVa (Entails.refl F_rem)))
              (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
          dsimp only [F_rem, filePost, matchGprList]
          have hSplit32 : ptsToUninit (ab 0 + 288#64) 32 =
              (ptsToUninit (ab 0 + 288#64) 16 ∗ ptsToUninit (ab 0 + 304#64) 16) := by
            have h304 : ab 0 + 288#64 + 16#64 = ab 0 + 304#64 := by bv_omega
            rw [← h304]
            exact ProofLib.Core.V5.ptsToUninit_split_at (ab 0 + 288#64) 16 16 (by decide)
          rw [hSplit32]
          have hRetEq :
              (BitVec.zeroExtend 64
                (if (ab 0 != 0#64) = true then BitVec.truncate 32 (BitVec.ofNat 64 out.length)
                 else 0xffffffff#32)) = BitVec.ofNat 64 out.length := by
            simp only [bne_iff_ne, ne_eq, hBufNe, not_false_eq_true, ↓reduceIte]
            apply BitVec.eq_of_toNat_eq; simp; omega
          refine Entails.trans ?_
            (sepConj_mono
              (pure_sepConj_intro_left hAbVa (Entails.refl _))
              (pure_sepConj_intro_left hRetEq (Entails.refl _)))
          sep_perm)

private def vsnprintfFpVfprintfV4Spec (pl : LinkPlacement) (outBuf fmtAddr : BitVec 64)
    (bufCap : Nat) (tail : Option (List (BitVec 8))) (fmtDq : Dfrac) (vc : VaFpCfg)
    (grIdx0 vrIdx0 stkIdx0 : Nat) (items : List FmtItem) (mems : List FmtArgMem) (ab0 : BitVec 64) :
    V4CallSpec SepProp :=
  let sc : SnStreamCfg :=
    { fAddr := ab0 + 32#64
      snWriteAddr := pl.atomAddr zigSnWriteAtomId
      cookieAddr := ab0 + 264#64
      outBuf := outBuf
      dummyAddr := ab0 + 286#64
      fBuf := ab0 + 287#64
      fBufSize := 0
      bufCap := bufCap
      tail := tail }
  let vc' : VaFpCfg := { vc with apAddr := ab0 }
  let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
  mkV4GprSpec 1 3 1
    (fun xs =>
      match xs with
      | [x0, x1, x2] =>
          ⌜x0 = sc.fAddr ∧ sc.fAddr ≠ 0#64 ∧ sc.fBufSize = 0 ∧
            x1 = fmtAddr ∧ x2 = vc'.apAddr ∧
            FmtItemsFpValid items mems ∧ VaFpSlotsMatch vc' grIdx0 vrIdx0 stkIdx0 mems ∧
            fmtAddr.toNat + (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 ∧
            (fmtItemsFmtBytes items).length < 2 ^ 31⌝ ∗
          ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
          sc.fileOwn false [] ∗
          ptsToU32 (sc.fAddr + 0x8c#64) .full 0xffffffff#32 ∗
          vc'.own grIdx0 vrIdx0 stkIdx0 ∗
          fmtArgsMem mems
      | _ => ⌜False⌝)
    (fun _ rs =>
      match rs with
      | [r0] =>
          ⌜r0 = BitVec.ofNat 64 out.length⌝ ∗
          ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
          SnFileRaw sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr sc.fBuf 0
            sc.bufCap sc.tail false ([] ++ out) [] ∗
          ptsToU32 (sc.fAddr + 0x8c#64) .full 0xffffffff#32 ∗
          vc'.own grIdx0 vrIdx0 stkIdx0 ∗
          fmtArgsMem mems
      | _ => ⌜False⌝)

private def vsnprintfFpEnvCtx (pl : LinkPlacement) (outBuf fmtAddr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq : Dfrac) (vc : VaFpCfg)
    (grIdx0 vrIdx0 stkIdx0 : Nat) (items : List FmtItem) (mems : List FmtArgMem) : Arm64EnvCtx :=
  ((Arm64EnvCtx.empty (vsnprintfSymAddr pl) zigVsnprintf_ccTable).withCall 0 1 vsnprintfMemsetV4Spec)
    |>.withCallFam 2 1
      (vsnprintfFpVfprintfV4Spec pl outBuf fmtAddr bufCap tail fmtDq vc grIdx0 vrIdx0 stkIdx0 items mems)

/-- FP-capable machine-code soundness of Zig/musl `vsnprintf(s, n, fmt, ap)` (`zigVsnprintfAtom`,
    39 insns) on ProofLib V5 `MidProg`, parameterized by `AbiCallOk` hypotheses for `memset` and
    `vfprintf`. -/
public theorem zig_vsnprintf_fp_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded zigVsnprintfAtom pl)
    (hVen : ∀ off, pl.veneerAt zigVsnprintfAtom.id off = none)
    (outBuf fmtAddr : BitVec 64) (bufCap : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq : Dfrac) (vc : VaFpCfg) (grIdx0 vrIdx0 stkIdx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hVfprintf : ∀ ab0 : BitVec 64,
      AbiCallOk onExit (pl.symAddr "vfprintf") ctx
        (zigVfprintfFpSpec
          { fAddr := ab0 + 32#64
            snWriteAddr := pl.atomAddr zigSnWriteAtomId
            cookieAddr := ab0 + 264#64
            outBuf := outBuf
            dummyAddr := ab0 + 286#64
            fBuf := ab0 + 287#64
            fBufSize := 0
            bufCap := bufCap
            tail := tail }
          { vc with apAddr := ab0 } fmtAddr fmtDq .full false grIdx0 vrIdx0 stkIdx0 items mems [])) :
    AbiCallOk onExit (pl.atomAddr zigVsnprintfAtom.id) ctx
      (zigVsnprintfFpSpec outBuf fmtAddr bufCap tail fmtDq vc grIdx0 vrIdx0 stkIdx0 items mems) := by
  let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
  let ext := vsnprintfFpEnvCtx pl outBuf fmtAddr bufCap tail fmtDq vc grIdx0 vrIdx0 stkIdx0 items mems
  have hExt : Arm64ExtSound onExit ctx ext vsnprintfStackOf .sysv := by
    unfold ext vsnprintfFpEnvCtx
    refine arm64ExtSound_withCallFam_abiCallOk_gpr
      (arm64ExtSound_withCall_abiCallOk_gpr
        (arm64ExtSound_empty _ _ _)
        rfl (Nat.le_refl _)
        (fun rb => by
          dsimp only [aapcs64GprVals, zigMemsetUninitSpec]
          apply pure_sepConj_elim_left; rintro ⟨hx2, hVa⟩
          rw [hx2]; exact pure_sepConj_intro_left hVa (Entails.refl _))
        (fun rb rb' => by
          dsimp only [aapcs64GprVals, zigMemsetUninitSpec]
          exact Entails.refl _)
        hMemset)
      rfl (fun _ => Nat.le_refl _)
      (fun ab0 rb => by dsimp only [aapcs64GprVals, zigVfprintfFpSpec]; exact Entails.refl _)
      (fun ab0 rb rb' => by dsimp only [aapcs64GprVals, zigVfprintfFpSpec]; exact Entails.refl _)
      hVfprintf
  have hLinked : Arm64ProgLinked onExit ctx vsnprintfProg ext vsnprintfStackOf .sysv := by
    refine (arm64ProgLinked_empty hExt).add (cc := zigVsnprintf_cc) rfl ?_
    intro envCtx hSym hInd hCc hCalls
    refine zigVsnprintf_lowerSoundWith onExit pl ctx envCtx zigVfprintfStackNeed
      (fun d => vsnprintfStackOf d.sym) hCode
      (Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noVeneers hVen))
      (by intro d hd; simp only [zigVsnprintf_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;> decide)
      (fun desc calleeCc sig spec hd hLk hSig hCall => by
        have hTarget : pl.isUndefWeakTarget desc.target = false ∧
            pl.resolveTarget desc.target desc.addend = ext.symAddr desc.sym ∧
            desc.flavor = .sysv := by
          simp only [zigVsnprintf_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · exact ⟨rfl, (by
              change pl.resolveTarget (.sym "memset" false) 0 = pl.symAddr "memset"
              exact LinkPlacement.resolveTarget_sym_zero _ _ _), rfl⟩
          · exact ⟨rfl, (by
              change pl.resolveTarget (.sym "vfprintf" false) 0 = pl.symAddr "vfprintf"
              exact LinkPlacement.resolveTarget_sym_zero _ _ _), rfl⟩
        refine ⟨hTarget.1, ?_⟩
        rw [hTarget.2.1]; rw [hTarget.2.2] at hSig
        exact hCalls desc.sym desc.ccId calleeCc sig spec hLk hSig hCall)
      (fun desc hd => by
        simp only [zigVsnprintf_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl
        rw [hSym]
        change pl.atomAddr zigSnWriteAtomId = pl.resolveTarget (.atom zigSnWriteAtomId 0) 0
        rw [LinkPlacement.resolveTarget_atom_zero])
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 4) (nRets := 1)
    hLinked rfl (Nat.le_refl _)
    (fun xs =>
      match xs with
      | [x0, x1, x2, x3] =>
          ⌜x0 = outBuf ∧ x1 = BitVec.ofNat 64 bufCap ∧ x2 = fmtAddr ∧ x3 = vc.apAddr ∧
            bufCap < 2 ^ 64 ∧
            FmtItemsFpValid items mems ∧ VaFpSlotsMatch vc grIdx0 vrIdx0 stkIdx0 mems ∧
            fmtAddr.toNat + (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 ∧
            (fmtItemsFmtBytes items).length < 2 ^ 31⌝ ∗
          SnOutPre outBuf bufCap tail ∗
          ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
          vc.own grIdx0 vrIdx0 stkIdx0 ∗
          fmtArgsMem mems
      | _ => ⌜False⌝)
    (fun _ rs =>
      match rs with
      | [r0] =>
          ⌜r0 = BitVec.ofNat 64 out.length⌝ ∗
          SnOutPost outBuf bufCap tail out ∗
          ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
          vc.own grIdx0 vrIdx0 stkIdx0 ∗
          fmtArgsMem mems
      | _ => ⌜False⌝)
    (fun rb => by dsimp only [aapcs64GprVals, zigVsnprintfFpSpec]; exact Entails.refl _)
    (fun rb rb' => by dsimp only [aapcs64GprVals, zigVsnprintfFpSpec]; exact Entails.refl _)
    (fun xs hLen => by
      match xs with
      | [x0, x1, x2, x3] =>
          prog_inline
          intro ab _
          rw [allocaRes_vsnprintf_eq]
          dsimp only
          rw [sepConj_assoc, sepConj_comm ctx _, sepConj_assoc, sepConj_assoc]
          apply pure_sepConj_elim_left
          rintro ⟨hx0, hx1, hx2, hx3, hCap64, hItemsValid, hVaMatch, hFmtVa, hFmtLen⟩
          subst x0; subst x1; subst x2; subst x3
          refine Entails.trans (Q := ⌜(ab 0).toNat + 288 ≤ 2 ^ 64⌝ ∗
            (ptsToUninit (ab 0) 288 ∗ SnOutPre outBuf bufCap tail ∗
             ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
             vc.own grIdx0 vrIdx0 stkIdx0 ∗ fmtArgsMem mems ∗ ctx))
            (by sep_perm) ?_
          apply pure_sepConj_elim_left; intro hAbVa
          refine Entails.trans (Q := vc.own grIdx0 vrIdx0 stkIdx0 ∗
            (ptsToUninit (ab 0) 288 ∗ SnOutPre outBuf bufCap tail ∗
             ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ fmtArgsMem mems ∗ ctx))
            (by sep_perm) ?_
          refine elim_vaFpOwn_u128 fun hVaIdxBnd => ?_
          prog_alloca_split (ab 0) into [16, 16, 232, 8, 8, 6, 1, 1]
          prog_steps
          prog_ext_call! (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCall_self _ _ _ _)) => r0
          · exact ⟨rfl, by bv_omega⟩
          rw [sepConj_comm (ptsTo _ _ _) ⌜_⌝, sepConj_assoc]
          apply pure_sepConj_elim_left; intro hr0; subst hr0
          rw [show List.replicate (232#64 : BitVec 64).toNat ((0#64 : BitVec 64).truncate 8) =
              List.replicate 232 0#8 from rfl]
          have hFileSplit := memset_file_split (ab 0 + 32#64)
          have hOff48 : (ab 0 + 32#64) + 0x48#64 = ab 0 + 104#64 := by bv_omega
          have hOff58 : (ab 0 + 32#64) + 0x58#64 = ab 0 + 120#64 := by bv_omega
          have hOff8c : (ab 0 + 32#64) + 0x8c#64 = ab 0 + 172#64 := by bv_omega
          have hOff90 : (ab 0 + 32#64) + 0x90#64 = ab 0 + 176#64 := by bv_omega
          have hOff98 : (ab 0 + 32#64) + 0x98#64 = ab 0 + 184#64 := by bv_omega
          have hFAddrNe : ab 0 + 32#64 ≠ 0#64 := by bv_omega
          have hFBufNe : ab 0 + 287#64 ≠ 0#64 := by bv_omega
          have hFBufVa : (ab 0 + 287#64).toNat + 0 < 2 ^ 64 := by bv_omega
          let q0 : BitVec 128 := vc.grTop ++ (vc.stackBase + BitVec.ofNat 64 (8 * stkIdx0))
          let q1 : BitVec 128 :=
            ((if vrIdx0 < vc.vrSlots.length then -BitVec.ofNat 32 (16 * (vc.vrSlots.length - vrIdx0)) else 0#32) ++
             (if grIdx0 < vc.gprSlots.length then -BitVec.ofNat 32 (8 * (vc.gprSlots.length - grIdx0)) else 0#32)) ++
            vc.vrTop
          let scVsn : SnStreamCfg :=
            { fAddr := ab 0 + 32#64, snWriteAddr := pl.atomAddr zigSnWriteAtomId,
              cookieAddr := ab 0 + 264#64, outBuf := outBuf, dummyAddr := ab 0 + 286#64,
              fBuf := ab 0 + 287#64, fBufSize := 0, bufCap := bufCap, tail := tail }
          let fileFields : SepProp :=
            ptsToU32 (ab 0 + 32#64) .full 0#32 ∗
            ptsToU128 ((ab 0 + 32#64) + 0x08#64) .full 0#128 ∗
            ptsToU64 ((ab 0 + 32#64) + 0x20#64) .full 0#64 ∗
            ptsToU64 ((ab 0 + 32#64) + 0x28#64) .full 0#64 ∗
            ptsToU64 ((ab 0 + 32#64) + 0x38#64) .full 0#64 ∗
            ptsTo (ab 0 + 104#64) .full (Val.encodeLE .w64 (Val.int .w64 (pl.atomAddr zigSnWriteAtomId))) ∗
            ptsTo (ab 0 + 120#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0 + 287#64))) ∗
            ptsToU64 ((ab 0 + 32#64) + 0x60#64) .full 0#64 ∗
            ptsToU32 ((ab 0 + 32#64) + 0x88#64) .full 0#32 ∗
            ptsTo (ab 0 + 172#64) .full (Val.encodeLE .w32 (Val.int .w32 0xffffffff#32)) ∗
            ptsTo (ab 0 + 176#64) .full (Val.encodeLE .w32 (Val.int .w32 0xffffffff#32)) ∗
            ptsTo (ab 0 + 184#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0 + 264#64)))
          have hPackFile :
              (fileFields ∗
               SnCookieOwn (ab 0 + 264#64) outBuf (ab 0 + 286#64) bufCap tail []) ⊢
              (scVsn.fileOwn false [] ∗ ptsToU32 (scVsn.fAddr + 0x8c#64) .full 0xffffffff#32) := by
            unfold SnStreamCfg.fileOwn
            refine Entails.trans ?_ (sepConj_mono (snFileRaw_to_own (flushed := []) (buffered := []) rfl) (Entails.refl _))
            have hRaw :
                (ptsToU32 (ab 0 + 32#64) .full 0#32 ∗ ptsToU128 ((ab 0 + 32#64) + 0x08#64) .full 0#128 ∗
                 ptsToU64 ((ab 0 + 32#64) + 0x20#64) .full 0#64 ∗ ptsToU64 ((ab 0 + 32#64) + 0x28#64) .full 0#64 ∗
                 ptsToU64 ((ab 0 + 32#64) + 0x38#64) .full 0#64 ∗
                 ptsTo (ab 0 + 104#64) .full (Val.encodeLE .w64 (Val.int .w64 (pl.atomAddr zigSnWriteAtomId))) ∗
                 ptsTo (ab 0 + 120#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0 + 287#64))) ∗
                 ptsToU64 ((ab 0 + 32#64) + 0x60#64) .full 0#64 ∗ ptsToU32 ((ab 0 + 32#64) + 0x88#64) .full 0#32 ∗
                 ptsTo (ab 0 + 176#64) .full (Val.encodeLE .w32 (Val.int .w32 0xffffffff#32)) ∗
                 ptsTo (ab 0 + 184#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0 + 264#64))) ∗
                 SnCookieOwn (ab 0 + 264#64) outBuf (ab 0 + 286#64) bufCap tail []) ⊢
                SnFileRaw scVsn.fAddr scVsn.snWriteAddr scVsn.cookieAddr scVsn.outBuf scVsn.dummyAddr
                  scVsn.fBuf 0 scVsn.bufCap scVsn.tail false [] [] := by
              unfold SnFileRaw; dsimp only [scVsn]
              refine Entails.trans ?_ (sepExists_intro _ 0#32)
              refine pure_sepConj_intro_left ⟨hFBufNe, hFBufVa, by decide, fun _ => rfl⟩ ?_
              simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.sub_zero, ptsTo_nil, ptsToUninit_zero]
              rw [← hOff48, ← hOff58, ← hOff90, ← hOff98]
              dsimp only [Val.encodeLE, ptsToU64, ptsToU32]; sep_perm
            refine Entails.trans ?_ (sepConj_mono hRaw (Entails.refl _))
            dsimp only [scVsn, fileFields]
            rw [← hOff8c]; dsimp only [Val.encodeLE, ptsToU32]; sep_perm
          have hPackApCopy :
              (ptsTo (ab 0) .full (Val.encodeLE .w128 (Val.v128 q0)) ∗
               ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (Val.v128 q1)) ∗
               VaFpBacking vc.dq vc.grTop vc.vrTop vc.stackBase vc.gprSlots vc.vrSlots vc.stackSlots) ⊢
              VaFpCfg.own { vc with apAddr := ab 0 } grIdx0 vrIdx0 stkIdx0 := by
            unfold VaFpCfg.own VaFpOwn
            dsimp only [q0, q1]
            rw [vaFpCursor_eq_u128]
            dsimp only [Val.encodeLE, ptsToU128]
            refine Entails.trans (sepConj_mono (pure_sepConj_intro_left hVaIdxBnd (Entails.refl _)) (Entails.refl _)) ?_
            sep_perm
          have hReclaimPost :
              (SnFileRaw scVsn.fAddr scVsn.snWriteAddr scVsn.cookieAddr scVsn.outBuf scVsn.dummyAddr
                 scVsn.fBuf 0 scVsn.bufCap scVsn.tail false ([] ++ out) [] ∗
               ptsToU32 (scVsn.fAddr + 0x8c#64) .full 0xffffffff#32 ∗
               FileUnusedPad (ab 0 + 32#64) ∗
               (if bufCap = 0 then emp else ptsToUninit (ab 0 + 286#64) 1) ∗
               VaFpCfg.own { vc with apAddr := ab 0 } grIdx0 vrIdx0 stkIdx0 ∗
               ptsToU128 vc.apAddr .full q0 ∗
               ptsToU128 (vc.apAddr + 16#64) .full q1) ⊢
              |==> (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
                    ptsToUninit (ab 0 + 32#64) 232 ∗ ptsToUninit (ab 0 + 264#64) 8 ∗
                    ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 286#64) 1 ∗
                    SnOutPost outBuf bufCap tail out ∗ vc.own grIdx0 vrIdx0 stkIdx0) := by
            refine elim_snFileRaw fun mode _ _ _ _ => ?_
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.sub_zero,
              ptsTo_nil, ptsToUninit_zero, List.nil_append]
            unfold VaFpCfg.own VaFpOwn
            have hFileDown := file_fields_reclaim (ab 0 + 32#64) 0#32 mode 0xffffffff#32
              0xffffffff#32 0#128 0#64 0#64 0#64 (pl.atomAddr zigSnWriteAtomId)
              (ab 0 + 287#64) 0#64 (ab 0 + 264#64)
            have hCookieDown := snCookieOwn_to_outPost (ab 0 + 264#64) outBuf (ab 0 + 286#64)
              bufCap tail out
            have hApDown := vaFpCursor_to_uninit (ab 0) vc.grTop vc.vrTop vc.stackBase
              vc.gprSlots.length vc.vrSlots.length grIdx0 vrIdx0 stkIdx0
            have hRestoreVa :
                (ptsToU128 vc.apAddr .full q0 ∗ ptsToU128 (vc.apAddr + 16#64) .full q1 ∗
                 VaFpBacking vc.dq vc.grTop vc.vrTop vc.stackBase vc.gprSlots vc.vrSlots vc.stackSlots) ⊢
                VaFpCursor vc.apAddr vc.grTop vc.vrTop vc.stackBase vc.gprSlots.length vc.vrSlots.length
                  grIdx0 vrIdx0 stkIdx0 ∗
                VaFpBacking vc.dq vc.grTop vc.vrTop vc.stackBase vc.gprSlots vc.vrSlots vc.stackSlots := by
              dsimp only [q0, q1]
              rw [vaFpCursor_eq_u128]
              refine Entails.trans (sepConj_mono (pure_sepConj_intro_left hVaIdxBnd (Entails.refl _)) (Entails.refl _)) ?_
              sep_perm
            have hAll := bupd_pair hFileDown (bupd_pair hCookieDown hApDown)
            refine Entails.trans (by dsimp only [scVsn]; sep_perm)
              (Entails.trans (sepConj_mono hAll hRestoreVa)
                (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
            have hSp32 : ptsToUninit (ab 0) 32 = (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16) :=
              ProofLib.Core.V5.ptsToUninit_split_at (ab 0) 16 16 (by decide)
            have hSp16 : ptsToUninit (ab 0 + 264#64) 16 =
                (ptsToUninit (ab 0 + 264#64) 8 ∗ ptsToUninit (ab 0 + 272#64) 8) := by
              have h272 : ab 0 + 264#64 + 8#64 = ab 0 + 272#64 := by bv_omega
              rw [← h272]; exact ProofLib.Core.V5.ptsToUninit_split_at (ab 0 + 264#64) 8 8 (by decide)
            rw [hSp32, hSp16]
            sep_perm
          let F_vsn : SepProp :=
            FileUnusedPad (ab 0 + 32#64) ∗
            ptsToU128 vc.apAddr .full q0 ∗ ptsToU128 (vc.apAddr + 16#64) .full q1 ∗
            ptsToUninit (ab 0 + 280#64) 6 ∗ ptsToUninit (ab 0 + 287#64) 1 ∗ ctx
          have hVaMatch2 : VaFpSlotsMatch { vc with apAddr := ab 0 } grIdx0 vrIdx0 stkIdx0 mems := by
            rwa [vaFpSlotsMatch_with_apAddr]
          prog_steps
          by_cases h0 : bufCap = 0
          · subst h0
            simp only [SnOutPre, ↓reduceIte]
            refine Entails.trans (Q := ⌜tail.isNone = true ∨ tail = some []⌝ ∗
              (ptsTo (ab 0 + 32#64) .full (List.replicate 232 0#8) ∗
               ptsTo (ab 0 + 272#64) .full (Val.encodeLE .w64 (Val.int .w64 (BitVec.ofNat 64 0 - BitVec.zeroExtend 64 (if (BitVec.ofNat 64 0 == 0#64) = true then 0#32 else 1#32)))) ∗
               ptsTo (ab 0 + 264#64) .full (Val.encodeLE .w64 (Val.int .w64 (if (BitVec.ofNat 64 0 == 0#64) = true then ab 0 + 286#64 else outBuf))) ∗
               ptsToU128 vc.apAddr .full q0 ∗ ptsToU128 (vc.apAddr + 16#64) .full q1 ∗
               VaFpBacking vc.dq vc.grTop vc.vrTop vc.stackBase vc.gprSlots vc.vrSlots vc.stackSlots ∗
               ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
               ptsToUninit (ab 0 + 280#64) 6 ∗ ptsToUninit (ab 0 + 286#64) 1 ∗ ptsToUninit (ab 0 + 287#64) 1 ∗
               ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ fmtArgsMem mems ∗ ctx))
              (by dsimp only [q0, q1]; sep_perm) ?_
            apply pure_sepConj_elim_left; intro hTail0
            refine Entails.trans (sepConj_mono hFileSplit (Entails.refl _)) ?_
            refine Entails.trans (bupd_frame_r _ _) (wpOps_store_bupd_elim ?_)
            rw [hOff48, hOff58, hOff8c, hOff90, hOff98]
            simp only [show (BitVec.ofNat 64 0 == 0#64) = true from rfl, ↓reduceIte,
              show BitVec.ofNat 64 0 - BitVec.zeroExtend 64 0#32 = 0#64 from rfl]
            prog_steps
            have hCookie0 :
                (ptsTo (ab 0 + 264#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0 + 286#64))) ∗
                 ptsTo (ab 0 + 272#64) .full (Val.encodeLE .w64 (Val.int .w64 0#64)) ∗
                 ptsTo (ab 0 + 286#64) .full (Val.encodeLE .w8 (Val.int .w8 0#8))) ⊢
                SnCookieOwn (ab 0 + 264#64) outBuf (ab 0 + 286#64) 0 tail [] := by
              simp only [SnCookieOwn, ↓reduceIte]
              refine pure_sepConj_intro_left hTail0 ?_
              have h272 : ab 0 + 264#64 + 8#64 = ab 0 + 272#64 := by bv_omega
              rw [h272]; dsimp only [Val.encodeLE, ptsToU64]; sep_perm
            refine Entails.trans (by dsimp only [F_vsn, fileFields]; sep_perm)
              (Entails.trans
                (sepConj_mono (Entails.trans (sepConj_mono (Entails.refl fileFields) hCookie0) hPackFile)
                  (sepConj_mono hPackApCopy (Entails.refl (ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ fmtArgsMem mems ∗ F_vsn)))) ?_)
            dsimp only [scVsn]
            prog_ext_call (Arm64EnvCtx.withCallFam_self _ _ _ _ (ab 0)) with F_vsn
            · dsimp only [vsnprintfFpVfprintfV4Spec, mkV4GprSpec, matchGprList]
              refine Entails.trans ?_
                (sepConj_mono
                  (pure_sepConj_intro_left
                    ⟨rfl, hFAddrNe, rfl, rfl, rfl, hItemsValid, hVaMatch2, hFmtVa, hFmtLen⟩
                    (Entails.refl _))
                  (Entails.refl F_vsn))
              sep_perm
            · intro rets
              dsimp only [vsnprintfFpVfprintfV4Spec, mkV4GprSpec, matchGprList]
              cases rets with
              | nil => exact pure_sepConj_elim_left False.elim
              | cons r1 rs =>
                cases r1 with
                | int w r1 =>
                  cases w with
                  | w64 =>
                    cases rs with
                    | nil =>
                      dsimp only [matchGprList]
                      rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hr1; subst hr1
                      prog_steps
                      refine Entails.trans (by dsimp only [F_vsn, scVsn]; simp only [↓reduceIte]; sep_perm)
                        (Entails.trans
                          (sepConj_mono hReclaimPost
                            (Entails.refl (ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ fmtArgsMem mems ∗
                              ptsToUninit (ab 0 + 280#64) 6 ∗ ptsToUninit (ab 0 + 287#64) 1 ∗ ctx)))
                          (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
                      dsimp only [matchGprList]
                      refine Entails.trans ?_
                        (sepConj_mono (pure_sepConj_intro_left hAbVa (Entails.refl _))
                          (pure_sepConj_intro_left rfl (Entails.refl _)))
                      sep_perm
                    | cons _ _ => exact pure_sepConj_elim_left False.elim
                  | _ => exact pure_sepConj_elim_left False.elim
                | _ => exact pure_sepConj_elim_left False.elim
          · have hPos : 1 ≤ bufCap := by omega
            have hCapNe : (BitVec.ofNat 64 bufCap == 0#64) = false := by
              rw [Bool.eq_false_iff]; intro h
              have := congrArg BitVec.toNat (beq_iff_eq.mp h)
              simp [Nat.mod_eq_of_lt hCap64] at this; omega
            have hCapSub : BitVec.ofNat 64 bufCap - BitVec.zeroExtend 64 1#32 = BitVec.ofNat 64 (bufCap - 1) := by
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
            have hPrep := snOutPre_prepare_nul (outBuf := outBuf) (tail := tail) hPos
            refine Entails.trans (Q := (ptsTo (ab 0 + 32#64) .full (List.replicate 232 0#8) ∗
               SnOutPre outBuf bufCap tail) ∗
              (ptsTo (ab 0 + 272#64) .full (Val.encodeLE .w64 (Val.int .w64 (BitVec.ofNat 64 bufCap - BitVec.zeroExtend 64 (if (BitVec.ofNat 64 bufCap == 0#64) = true then 0#32 else 1#32)))) ∗
               ptsTo (ab 0 + 264#64) .full (Val.encodeLE .w64 (Val.int .w64 (if (BitVec.ofNat 64 bufCap == 0#64) = true then ab 0 + 286#64 else outBuf))) ∗
               ptsToU128 vc.apAddr .full q0 ∗ ptsToU128 (vc.apAddr + 16#64) .full q1 ∗
               VaFpBacking vc.dq vc.grTop vc.vrTop vc.stackBase vc.gprSlots vc.vrSlots vc.stackSlots ∗
               ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
               ptsToUninit (ab 0 + 280#64) 6 ∗ ptsToUninit (ab 0 + 286#64) 1 ∗ ptsToUninit (ab 0 + 287#64) 1 ∗
               ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ fmtArgsMem mems ∗ ctx))
              (by dsimp only [q0, q1]; sep_perm) ?_
            refine Entails.trans (sepConj_mono (bupd_pair hFileSplit hPrep) (Entails.refl _)) ?_
            refine Entails.trans (bupd_frame_r _ _) (wpOps_store_bupd_elim ?_)
            rw [hOff48, hOff58, hOff8c, hOff90, hOff98]
            simp only [hCapNe, Bool.false_eq_true, ↓reduceIte, hCapSub]
            refine Entails.trans (Q := ⌜bufCap < 2 ^ 64 ∧ outBuf.toNat + bufCap ≤ 2 ^ 64⌝ ∗ _)
              (by sep_perm) ?_
            apply pure_sepConj_elim_left; intro hOutBnd
            prog_steps
            have hCookiePos :
                (ptsTo (ab 0 + 264#64) .full (Val.encodeLE .w64 (Val.int .w64 outBuf)) ∗
                 ptsTo (ab 0 + 272#64) .full (Val.encodeLE .w64 (Val.int .w64 (BitVec.ofNat 64 (bufCap - 1)))) ∗
                 ptsTo outBuf .full (Val.encodeLE .w8 (Val.int .w8 0#8)) ∗
                 SnTailOwn outBuf bufCap 0 tail) ⊢
                SnCookieOwn (ab 0 + 264#64) outBuf (ab 0 + 286#64) bufCap tail [] := by
              simp only [SnCookieOwn, h0, ↓reduceIte, List.take_nil, List.length_nil, Nat.sub_zero,
                ptsTo_nil, BitVec.add_zero]
              refine pure_sepConj_intro_left hOutBnd ?_
              have h272 : ab 0 + 264#64 + 8#64 = ab 0 + 272#64 := by bv_omega
              rw [h272]; dsimp only [Val.encodeLE, ptsToU64]; sep_perm
            refine Entails.trans (by dsimp only [F_vsn, fileFields]; sep_perm)
              (Entails.trans
                (sepConj_mono (Entails.trans (sepConj_mono (Entails.refl fileFields) hCookiePos) hPackFile)
                  (sepConj_mono hPackApCopy (Entails.refl (ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
                    fmtArgsMem mems ∗ ptsToUninit (ab 0 + 286#64) 1 ∗ F_vsn)))) ?_)
            dsimp only [scVsn]
            prog_ext_call (Arm64EnvCtx.withCallFam_self _ _ _ _ (ab 0)) with (ptsToUninit (ab 0 + 286#64) 1 ∗ F_vsn)
            · dsimp only [vsnprintfFpVfprintfV4Spec, mkV4GprSpec, matchGprList]
              refine Entails.trans ?_
                (sepConj_mono
                  (pure_sepConj_intro_left
                    ⟨rfl, hFAddrNe, rfl, rfl, rfl, hItemsValid, hVaMatch2, hFmtVa, hFmtLen⟩
                    (Entails.refl _))
                  (Entails.refl (ptsToUninit (ab 0 + 286#64) 1 ∗ F_vsn)))
              sep_perm
            · intro rets
              dsimp only [vsnprintfFpVfprintfV4Spec, mkV4GprSpec, matchGprList]
              cases rets with
              | nil => exact pure_sepConj_elim_left False.elim
              | cons r1 rs =>
                cases r1 with
                | int w r1 =>
                  cases w with
                  | w64 =>
                    cases rs with
                    | nil =>
                      dsimp only [matchGprList]
                      rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hr1; subst hr1
                      prog_steps
                      refine Entails.trans (by dsimp only [F_vsn, scVsn]; simp only [h0, ↓reduceIte]; sep_perm)
                        (Entails.trans
                          (sepConj_mono hReclaimPost
                            (Entails.refl (ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ fmtArgsMem mems ∗
                              ptsToUninit (ab 0 + 280#64) 6 ∗ ptsToUninit (ab 0 + 287#64) 1 ∗ ctx)))
                          (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
                      dsimp only [matchGprList]
                      refine Entails.trans ?_
                        (sepConj_mono (pure_sepConj_intro_left hAbVa (Entails.refl _))
                          (pure_sepConj_intro_left rfl (Entails.refl _)))
                      sep_perm
                    | cons _ _ => exact pure_sepConj_elim_left False.elim
                  | _ => exact pure_sepConj_elim_left False.elim
                | _ => exact pure_sepConj_elim_left False.elim)

private def snprintfFpVsnprintfV4Spec (outBuf fmtAddr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq : Dfrac) (items : List FmtItem)
    (mems : List FmtArgMem) (vc : VaFpCfg) : V4CallSpec SepProp :=
  let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
  mkV4GprSpec 1 4 1
    (fun xs =>
      match xs with
      | [x0, x1, x2, x3] =>
          ⌜x0 = outBuf ∧ x1 = BitVec.ofNat 64 bufCap ∧ x2 = fmtAddr ∧ x3 = vc.apAddr ∧
            bufCap < 2 ^ 64 ∧
            FmtItemsFpValid items mems ∧ VaFpSlotsMatch vc 0 0 0 mems ∧
            fmtAddr.toNat + (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 ∧
            (fmtItemsFmtBytes items).length < 2 ^ 31⌝ ∗
          SnOutPre outBuf bufCap tail ∗
          ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
          vc.own 0 0 0 ∗
          fmtArgsMem mems
      | _ => ⌜False⌝)
    (fun _ rs =>
      match rs with
      | [r0] =>
          ⌜r0 = BitVec.ofNat 64 out.length⌝ ∗
          SnOutPost outBuf bufCap tail out ∗
          ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
          vc.own 0 0 0 ∗
          fmtArgsMem mems
      | _ => ⌜False⌝)

private def snprintfFpExtEnv (pl : LinkPlacement) (outBuf fmtAddr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq : Dfrac)
    (items : List FmtItem) (mems : List FmtArgMem) : Arm64EnvCtx :=
  (Arm64EnvCtx.empty (snprintfSymAddr pl) zigSnprintf_ccTable).withCallFam
    0 1 (snprintfFpVsnprintfV4Spec outBuf fmtAddr bufCap tail fmtDq items mems)

private def snprintfFpV4Spec (outBuf fmtAddr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq : Dfrac) (stackSlots : List (BitVec 64))
    (items : List FmtItem) (mems : List FmtArgMem) (sp0 : BitVec 64) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [Val.int .w64 a0, Val.int .w64 a1, Val.int .w64 a2,
       Val.int .w64 a3, Val.int .w64 a4, Val.int .w64 a5,
       Val.int .w64 a6, Val.int .w64 a7,
       Val.v128 q0, Val.v128 q1, Val.v128 q2, Val.v128 q3,
       Val.v128 q4, Val.v128 q5, Val.v128 q6, Val.v128 q7] =>
      ⌜a0 = outBuf ∧ a1 = BitVec.ofNat 64 bufCap ∧ a2 = fmtAddr ∧
        bufCap < 2 ^ 64 ∧
        FmtItemsFpValid items mems ∧
        SnprintfFpArgsMatch a3 a4 a5 a6 a7 q0 q1 q2 q3 q4 q5 q6 q7 stackSlots mems ∧
        fmtAddr.toNat + (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 ∧
        (fmtItemsFmtBytes items).length < 2 ^ 31⌝ ∗
      SnOutPre outBuf bufCap tail ∗
      ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
      ptsToU64List sp0 .full stackSlots ∗
      fmtArgsMem mems
    | _ => ⌜False⌝
  post := fun _ rets =>
    match rets with
    | [Val.int .w64 r0] =>
      let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
      ⌜r0 = BitVec.ofNat 64 out.length⌝ ∗
      SnOutPost outBuf bufCap tail out ∗
      ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
      ptsToU64List sp0 .full stackSlots ∗
      fmtArgsMem mems
    | _ => ⌜False⌝

private theorem vaFpSlotsMatch_realign {ap1 ap2 gr1 gr2 vr1 vr2 sb1 sb2 : BitVec 64}
    {dq1 dq2 : Dfrac} {gprSlots : List (BitVec 64)} {vrSlots : List (BitVec 128)}
    {stackSlots : List (BitVec 64)} (hAlign : sb1.toNat % 16 = sb2.toNat % 16)
    (grIdx vrIdx stkIdx : Nat) (mems : List FmtArgMem) :
    VaFpSlotsMatch
        { apAddr := ap1, dq := dq1, grTop := gr1, vrTop := vr1, stackBase := sb1,
          gprSlots := gprSlots, vrSlots := vrSlots, stackSlots := stackSlots }
        grIdx vrIdx stkIdx mems →
    VaFpSlotsMatch
        { apAddr := ap2, dq := dq2, grTop := gr2, vrTop := vr2, stackBase := sb2,
          gprSlots := gprSlots, vrSlots := vrSlots, stackSlots := stackSlots }
        grIdx vrIdx stkIdx mems := by
  induction mems generalizing grIdx vrIdx stkIdx with
  | nil => intro _; trivial
  | cons m ms ih =>
    cases m with
    | int _ | str _ _ _ _ | nullStr =>
      rintro ⟨h, hv, hRest⟩
      exact ⟨h, hv, ih _ _ _ hRest⟩
    | f64 d =>
      rintro ⟨h, hv, hRest⟩
      exact ⟨h, hv, ih _ _ _ hRest⟩
    | f128 q =>
      rintro ⟨h, hv, hRest⟩
      have h2 : VaFpHasLdbl sb2 vrSlots stackSlots vrIdx stkIdx := by
        rcases h with hV | ⟨hS, hAl⟩
        · exact Or.inl hV
        · refine Or.inr ⟨hS, ?_⟩
          have hAnd15 : ∀ x : BitVec 64, (x &&& 15#64).toNat = x.toNat % 16 := fun x => by
            simpa [BitVec.toNat_and] using Nat.and_two_pow_sub_one_eq_mod x.toNat 4
          have hAl' : (sb1 + BitVec.ofNat 64 (8 * stkIdx)) &&& 15#64 = 0#64 := hAl
          have h1 : (sb1 + BitVec.ofNat 64 (8 * stkIdx)).toNat % 16 = 0 := by
            have := congrArg BitVec.toNat hAl'; rw [hAnd15] at this; exact this
          apply BitVec.eq_of_toNat_eq
          rw [hAnd15]
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1 ⊢
          omega
      have hv2 : vaFpLdblVal sb2 vrSlots stackSlots vrIdx stkIdx h2 = q := by
        unfold vaFpLdblVal at hv ⊢
        by_cases hV : vrIdx < vrSlots.length
        · simp only [hV, ↓reduceDIte] at hv ⊢; exact hv
        · simp only [hV, ↓reduceDIte] at hv ⊢; exact hv
      exact ⟨h2, hv2, ih _ _ _ hRest⟩

private theorem snprintf_fp_frame_reclaim (b : BitVec 64)
    (q0 q1 q2 q3 q4 q5 q6 q7 v0 v1 : BitVec 128)
    (a3 a4 a5 a6 a7 : BitVec 64) (sp0 : BitVec 64) :
    (ptsToU128List ((b + 128#64) - BitVec.ofNat 64 (16 * 8)) .full [q0, q1, q2, q3, q4, q5, q6, q7] ∗
     ptsToUninit (b + 128#64) 8 ∗
     ptsToU64List ((b + 176#64) - BitVec.ofNat 64 (8 * 5)) .full [a3, a4, a5, a6, a7] ∗
     VaFpCursor (b + 176#64) (b + 176#64) (b + 128#64) sp0 5 8 0 0 0 ∗
     ptsToU128 (b + 208#64) .full v0 ∗
     ptsToU128 (b + 224#64) .full v1) ⊢
    |==> (
     ptsToUninit b 16 ∗ ptsToUninit (b + 16#64) 16 ∗
     ptsToUninit (b + 32#64) 16 ∗ ptsToUninit (b + 48#64) 16 ∗
     ptsToUninit (b + 64#64) 16 ∗ ptsToUninit (b + 80#64) 16 ∗
     ptsToUninit (b + 96#64) 16 ∗ ptsToUninit (b + 112#64) 16 ∗
     ptsToUninit (b + 128#64) 8 ∗
     ptsToUninit (b + 136#64) 8 ∗ ptsToUninit (b + 144#64) 8 ∗
     ptsToUninit (b + 152#64) 8 ∗ ptsToUninit (b + 160#64) 8 ∗
     ptsToUninit (b + 168#64) 8 ∗
     ptsToUninit (b + 176#64) 16 ∗ ptsToUninit (b + 192#64) 16 ∗
     ptsToUninit (b + 208#64) 8 ∗ ptsToUninit (b + 216#64) 8 ∗
     ptsToUninit (b + 224#64) 8 ∗ ptsToUninit (b + 232#64) 8) := by
  have hVr :
      ptsToU128List ((b + 128#64) - BitVec.ofNat 64 (16 * 8)) .full [q0, q1, q2, q3, q4, q5, q6, q7] ⊢
      |==> (ptsToUninit b 16 ∗ ptsToUninit (b + 16#64) 16 ∗
            ptsToUninit (b + 32#64) 16 ∗ ptsToUninit (b + 48#64) 16 ∗
            ptsToUninit (b + 64#64) 16 ∗ ptsToUninit (b + 80#64) 16 ∗
            ptsToUninit (b + 96#64) 16 ∗ ptsToUninit (b + 112#64) 16) := by
    simp only [ptsToU128List, sepConj_emp]
    have hq0 : (b + 128#64) - BitVec.ofNat 64 (16 * 8) = b := by bv_omega
    have hq1 : b + 16#64 + 16#64 = b + 32#64 := by bv_omega
    have hq2 : b + 32#64 + 16#64 = b + 48#64 := by bv_omega
    have hq3 : b + 48#64 + 16#64 = b + 64#64 := by bv_omega
    have hq4 : b + 64#64 + 16#64 = b + 80#64 := by bv_omega
    have hq5 : b + 80#64 + 16#64 = b + 96#64 := by bv_omega
    have hq6 : b + 96#64 + 16#64 = b + 112#64 := by bv_omega
    rw [hq0, hq1, hq2, hq3, hq4, hq5, hq6]
    exact bupd_pair (ptsToU128_to_uninit_sep _ q0) (bupd_pair (ptsToU128_to_uninit_sep _ q1)
      (bupd_pair (ptsToU128_to_uninit_sep _ q2) (bupd_pair (ptsToU128_to_uninit_sep _ q3)
        (bupd_pair (ptsToU128_to_uninit_sep _ q4) (bupd_pair (ptsToU128_to_uninit_sep _ q5)
          (bupd_pair (ptsToU128_to_uninit_sep _ q6) (ptsToU128_to_uninit_sep _ q7)))))))
  have hGpr :
      ptsToU64List ((b + 176#64) - BitVec.ofNat 64 (8 * 5)) .full [a3, a4, a5, a6, a7] ⊢
      |==> (ptsToUninit (b + 136#64) 8 ∗ ptsToUninit (b + 144#64) 8 ∗
            ptsToUninit (b + 152#64) 8 ∗ ptsToUninit (b + 160#64) 8 ∗
            ptsToUninit (b + 168#64) 8) := by
    simp only [ptsToU64List, sepConj_emp]
    have ha0 : (b + 176#64) - BitVec.ofNat 64 (8 * 5) = b + 136#64 := by bv_omega
    have ha1 : (b + 136#64) + 8#64 = b + 144#64 := by bv_omega
    have ha2 : (b + 144#64) + 8#64 = b + 152#64 := by bv_omega
    have ha3 : (b + 152#64) + 8#64 = b + 160#64 := by bv_omega
    have ha4 : (b + 160#64) + 8#64 = b + 168#64 := by bv_omega
    rw [ha0, ha1, ha2, ha3, ha4]
    have hU : ∀ (a : BitVec 64) (v : BitVec 64), ptsToU64 a .full v ⊢ |==> ptsToUninit a 8 :=
      fun a v => AtomSep.spatial_ptsTo_bupd_uninit_0 (Entails.refl _) (by simp [AsmCore.leBytes64]) rfl
    exact bupd_pair (hU _ a3) (bupd_pair (hU _ a4) (bupd_pair (hU _ a5) (bupd_pair (hU _ a6) (hU _ a7))))
  have hCur : VaFpCursor (b + 176#64) (b + 176#64) (b + 128#64) sp0 5 8 0 0 0 ⊢
      |==> (ptsToUninit (b + 176#64) 16 ∗ ptsToUninit (b + 192#64) 16) := by
    refine Entails.trans (vaFpCursor_to_uninit (b + 176#64) (b + 176#64) (b + 128#64) sp0 5 8 0 0 0) (bupd_mono ?_)
    have hS : ptsToUninit (b + 176#64) 32 = (ptsToUninit (b + 176#64) 16 ∗ ptsToUninit ((b + 176#64) + BitVec.ofNat 64 16) 16) :=
      ProofLib.Core.V5.ptsToUninit_split_at (b + 176#64) 16 16 (by omega)
    rw [show (b + 176#64) + BitVec.ofNat 64 16 = b + 192#64 by bv_omega] at hS
    rw [hS]; exact Entails.refl _
  have hSplit16 : ∀ (a : BitVec 64) (v : BitVec 128),
      ptsToU128 a .full v ⊢ |==> (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 8) := fun a v => by
    refine Entails.trans (ptsToU128_to_uninit_sep a v) (bupd_mono ?_)
    have hS : ptsToUninit a 16 = (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 8) :=
      ProofLib.Core.V5.ptsToUninit_split_at a 8 8 (by omega)
    rw [hS]; exact Entails.refl _
  have hV0 : ptsToU128 (b + 208#64) .full v0 ⊢
      |==> (ptsToUninit (b + 208#64) 8 ∗ ptsToUninit (b + 216#64) 8) := by
    have := hSplit16 (b + 208#64) v0
    rwa [show (b + 208#64) + 8#64 = b + 216#64 by bv_omega] at this
  have hV1 : ptsToU128 (b + 224#64) .full v1 ⊢
      |==> (ptsToUninit (b + 224#64) 8 ∗ ptsToUninit (b + 232#64) 8) := by
    have := hSplit16 (b + 224#64) v1
    rwa [show (b + 224#64) + 8#64 = b + 232#64 by bv_omega] at this
  refine Entails.trans
    (bupd_pair hVr (bupd_pair (bupd_intro _) (bupd_pair hGpr (bupd_pair hCur (bupd_pair hV0 hV1)))))
    (bupd_mono (by sep_perm))

/-- FP-capable verified AAPCS64 machine-code proof of Zig/musl `snprintf(s, n, fmt, ...)`
    (`zigSnprintfAtom`, 27 insns) on ProofLib V5 `MidProg` with `AtSp` stack-argument support:
    saves `x3..x7` and `q0..q7` on the local stack, builds the full FP-capable AAPCS64 `VaFpOwn`
    (`vr_top = sp+0x80`, `vr_offs = -128`, `gr_top = sp+0xb0`, `gr_offs = -40`, `stack = rb.sp`),
    delegates to `vsnprintf`, and returns `BitVec.ofNat 64 out.length`. -/
public theorem zig_snprintf_fp_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded zigSnprintfAtom pl)
    (hVen : ∀ off, pl.veneerAt zigSnprintfAtom.id off = none)
    (outBuf fmtAddr : BitVec 64) (bufCap : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq : Dfrac) (stackSlots : List (BitVec 64))
    (items : List FmtItem) (mems : List FmtArgMem)
    (hVsn : ∀ vc : VaFpCfg,
      AbiCallOk onExit (pl.symAddr "vsnprintf") ctx
        (zigVsnprintfFpSpec outBuf fmtAddr bufCap tail fmtDq vc 0 0 0 items mems)) :
    AbiCallOk onExit (pl.atomAddr zigSnprintfAtom.id) ctx
      (zigSnprintfFpSpec outBuf fmtAddr bufCap tail fmtDq stackSlots items mems) := by
  let ext := snprintfFpExtEnv pl outBuf fmtAddr bufCap tail fmtDq items mems
  have hExtBase : Arm64ExtSound onExit ctx ext snprintfStackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (arm64ExtSound_empty _ _ _) rfl (fun _ => Nat.le_refl _)
      (fun vc rb => by dsimp only [aapcs64GprVals, zigVsnprintfFpSpec]; exact Entails.refl _)
      (fun vc rb rb' => by dsimp only [aapcs64GprVals, zigVsnprintfFpSpec]; exact Entails.refl _)
      hVsn
  have hExtAtSp : ∀ (sp0 : BitVec 64) (ab : AllocaId → BitVec 64),
      FrameChunksAbLayoutAt sp0 zigSnprintf_hints.frameSize zigSnprintf_hints.chunks ab →
      Arm64ExtSoundAtSp onExit ctx ext snprintfStackOf
        (frameChunksCallerSp zigSnprintf_hints.frameSize zigSnprintf_hints.chunks ab) .sysv :=
    fun _ _ _ => arm64ExtSoundAtSp_of_extSound hExtBase
  have hLower :
      Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit (pl.atomAddr zigSnprintfAtom.id) ctx
        (fun ab => machEnvCtxAtSp onExit ctx ext snprintfStackOf
          (frameChunksCallerSp zigSnprintf_hints.frameSize zigSnprintf_hints.chunks ab) .sysv)
        zigSnprintf_cc zigSnprintfStackNeed .sysv
        (fun sp0 ab => FrameChunksAbLayoutAt sp0 zigSnprintf_hints.frameSize zigSnprintf_hints.chunks ab)
        zigSnprintf_l1 := by
    refine arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp onExit zigSnprintfAtom pl ctx
      zigSnprintf_ccTable zigSnprintf_cc zigSnprintf_hints zigSnprintf_l1
      (fun ab => machEnvCtxAtSp onExit ctx ext snprintfStackOf
        (frameChunksCallerSp zigSnprintf_hints.frameSize zigSnprintf_hints.chunks ab) .sysv)
      zigVsnprintfStackNeed (fun d => snprintfStackOf d.sym)
      rfl (fun _ hl => hl) hCode
      (Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noVeneers hVen))
      zigSnprintf_atom_ok
      (by intro d hd; simp only [zigSnprintf_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl; exact Nat.le_refl _)
      (fun ab desc calleeCc sig spec _ _ hd hLk hSig hCall => by
        simp only [zigSnprintf_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl
        refine ⟨rfl, ?_⟩
        have hRes : pl.resolveTarget (.sym "vsnprintf" false) 0 = ext.symAddr 0 := by
          change pl.resolveTarget (.sym "vsnprintf" false) 0 = pl.symAddr "vsnprintf"
          exact LinkPlacement.resolveTarget_sym_zero _ _ _
        rw [hRes]
        exact machEnvCtxAtSp_fnSpecAt hLk hSig hCall)
  have hAbiSp := abiCallOk_of_wpFnTerm_noTpidrAtSp
    (extFn := fun _ => ext) (stackOf := snprintfStackOf)
    (callerSpOf := fun ab => frameChunksCallerSp zigSnprintf_hints.frameSize zigSnprintf_hints.chunks ab)
    (spec := snprintfFpV4Spec outBuf fmtAddr bufCap tail fmtDq stackSlots items mems)
    hExtAtSp hLower (fun sp0 args ab hLay => by
      dsimp only [snprintfFpV4Spec]
      split
      · rename_i a0 a1 a2 a3 a4 a5 a6 a7 q0 q1 q2 q3 q4 q5 q6 q7
        rw [allocaRes_snprintf_eq, sepConj_emp, sepConj_assoc]
        apply pure_sepConj_elim_left
        rintro ⟨ha0, ha1, ha2, hCap64, hItemsValid, hArgsMatch, hFmtVa, hFmtLen⟩
        subst a0; subst a1; subst a2
        refine Entails.trans (Q := ⌜(ab 0).toNat + 240 ≤ 2 ^ 64⌝ ∗
          (ptsToUninit (ab 0) 240 ∗ SnOutPre outBuf bufCap tail ∗
           ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
           ptsToU64List sp0 .full stackSlots ∗ fmtArgsMem mems))
          (by sep_perm) ?_
        apply pure_sepConj_elim_left; intro hAbVa
        have hSpEq : ab 0 + 256#64 = sp0 :=
          FrameChunksAbLayoutAt.ab0_add_frameSize_eq_sp0 hLay (by decide)
        prog_enter
        prog_alloca_split (ab 0) into
          [16, 16, 16, 16, 16, 16, 16, 16, 8, 8, 8, 8, 8, 8, 16, 16, 8, 8, 8, 8]
        prog_steps
        have h216 : (ab 0 + 208#64) + 8#64 = ab 0 + 216#64 := by bv_omega
        have h232 : (ab 0 + 224#64) + 8#64 = ab 0 + 232#64 := by bv_omega
        have hPair0 :
            (ptsTo (ab 0 + 208#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0 + 256#64))) ∗
             ptsTo (ab 0 + 216#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0 + 176#64)))) =
            ptsToU128 (ab 0 + 208#64) .full ((ab 0 + 176#64) ++ (ab 0 + 256#64)) := by
          rw [← h216]; exact ptsToU64_pair_eq_u128 _ .full _ _
        have hPair1 :
            (ptsTo (ab 0 + 224#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0 + 128#64))) ∗
             ptsTo (ab 0 + 232#64) .full (Val.encodeLE .w64 (Val.int .w64 0xffffff80ffffffd8#64))) =
            ptsToU128 (ab 0 + 224#64) .full (0xffffff80ffffffd8#64 ++ (ab 0 + 128#64)) := by
          rw [← h232]; exact ptsToU64_pair_eq_u128 _ .full _ _
        have hCombine :
            (ptsTo (ab 0 + 208#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0 + 256#64))) ∗
             ptsTo (ab 0 + 216#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0 + 176#64))) ∗
             ptsTo (ab 0 + 224#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0 + 128#64))) ∗
             ptsTo (ab 0 + 232#64) .full (Val.encodeLE .w64 (Val.int .w64 0xffffff80ffffffd8#64))) ⊢
            (ptsToU128 (ab 0 + 208#64) .full ((ab 0 + 176#64) ++ (ab 0 + 256#64)) ∗
             ptsToU128 (ab 0 + 224#64) .full (0xffffff80ffffffd8#64 ++ (ab 0 + 128#64))) := by
          rw [← hPair0, ← hPair1]; sep_perm
        refine Entails.trans (Q :=
          (ptsTo (ab 0 + 208#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0 + 256#64))) ∗
           ptsTo (ab 0 + 216#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0 + 176#64))) ∗
           ptsTo (ab 0 + 224#64) .full (Val.encodeLE .w64 (Val.int .w64 (ab 0 + 128#64))) ∗
           ptsTo (ab 0 + 232#64) .full (Val.encodeLE .w64 (Val.int .w64 0xffffff80ffffffd8#64))) ∗ _)
          (by sep_perm)
          (Entails.trans (sepConj_mono hCombine (Entails.refl _)) ?_)
        prog_steps
        let vcSn : VaFpCfg :=
          { apAddr := ab 0 + 176#64, dq := .full, grTop := ab 0 + 176#64,
            vrTop := ab 0 + 128#64, stackBase := sp0,
            gprSlots := [a3, a4, a5, a6, a7],
            vrSlots := [q0, q1, q2, q3, q4, q5, q6, q7],
            stackSlots := stackSlots }
        have hVaOwn :
            (ptsTo (ab 0 + 176#64) .full (Val.encodeLE .w128 (Val.v128 ((ab 0 + 176#64) ++ (ab 0 + 256#64)))) ∗
             ptsTo (ab 0 + 192#64) .full (Val.encodeLE .w128 (Val.v128 (0xffffff80ffffffd8#64 ++ (ab 0 + 128#64)))) ∗
             ptsTo (ab 0 + 136#64) .full (Val.encodeLE .w64 (Val.int .w64 a3)) ∗
             ptsTo (ab 0 + 144#64) .full (Val.encodeLE .w64 (Val.int .w64 a4)) ∗
             ptsTo (ab 0 + 152#64) .full (Val.encodeLE .w64 (Val.int .w64 a5)) ∗
             ptsTo (ab 0 + 160#64) .full (Val.encodeLE .w64 (Val.int .w64 a6)) ∗
             ptsTo (ab 0 + 168#64) .full (Val.encodeLE .w64 (Val.int .w64 a7)) ∗
             ptsTo (ab 0) .full (Val.encodeLE .w128 (Val.v128 q0)) ∗
             ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (Val.v128 q1)) ∗
             ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (Val.v128 q2)) ∗
             ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (Val.v128 q3)) ∗
             ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (Val.v128 q4)) ∗
             ptsTo (ab 0 + 80#64) .full (Val.encodeLE .w128 (Val.v128 q5)) ∗
             ptsTo (ab 0 + 96#64) .full (Val.encodeLE .w128 (Val.v128 q6)) ∗
             ptsTo (ab 0 + 112#64) .full (Val.encodeLE .w128 (Val.v128 q7)) ∗
             ptsToU64List sp0 .full stackSlots) ⊢
            vcSn.own 0 0 0 := by
          have hUn0 :
              ptsTo (ab 0 + 176#64) .full (Val.encodeLE .w128 (Val.v128 ((ab 0 + 176#64) ++ (ab 0 + 256#64)))) =
              (ptsToU64 (ab 0 + 176#64) .full sp0 ∗ ptsToU64 ((ab 0 + 176#64) + 8#64) .full (ab 0 + 176#64)) := by
            rw [hSpEq]; exact (ptsToU64_pair_eq_u128 (ab 0 + 176#64) .full sp0 (ab 0 + 176#64)).symm
          have hOffsEq : (0xffffff80#32 ++ 0xffffffd8#32 : BitVec 64) = 0xffffff80ffffffd8#64 := by decide
          have hUn1 :
              ptsTo (ab 0 + 192#64) .full (Val.encodeLE .w128 (Val.v128 (0xffffff80ffffffd8#64 ++ (ab 0 + 128#64)))) =
              (ptsToU64 ((ab 0 + 176#64) + 16#64) .full (ab 0 + 128#64) ∗
               ptsToU32 ((ab 0 + 176#64) + 24#64) .full 0xffffffd8#32 ∗
               ptsToU32 ((ab 0 + 176#64) + 28#64) .full 0xffffff80#32) := by
            have h192 : (ab 0 + 176#64) + 16#64 = ab 0 + 192#64 := by bv_omega
            have h200 : (ab 0 + 176#64) + 24#64 = (ab 0 + 192#64) + 8#64 := by bv_omega
            have h204 : (ab 0 + 176#64) + 28#64 = (ab 0 + 192#64) + 12#64 := by bv_omega
            rw [h192, h200, h204, ← hOffsEq]
            exact (ptsToU64_u32_u32_eq_u128 (ab 0 + 192#64) .full (ab 0 + 128#64) 0xffffffd8#32 0xffffff80#32).symm
          have hGprEq :
              ptsToU64List ((ab 0 + 176#64) - BitVec.ofNat 64 (8 * 5)) .full [a3, a4, a5, a6, a7] =
              (ptsToU64 (ab 0 + 136#64) .full a3 ∗
               ptsToU64 (ab 0 + 144#64) .full a4 ∗
               ptsToU64 (ab 0 + 152#64) .full a5 ∗
               ptsToU64 (ab 0 + 160#64) .full a6 ∗
               ptsToU64 (ab 0 + 168#64) .full a7) := by
            simp only [ptsToU64List, sepConj_emp]
            have ha0 : (ab 0 + 176#64) - BitVec.ofNat 64 (8 * 5) = ab 0 + 136#64 := by bv_omega
            have ha1 : (ab 0 + 136#64) + 8#64 = ab 0 + 144#64 := by bv_omega
            have ha2 : (ab 0 + 144#64) + 8#64 = ab 0 + 152#64 := by bv_omega
            have ha3 : (ab 0 + 152#64) + 8#64 = ab 0 + 160#64 := by bv_omega
            have ha4 : (ab 0 + 160#64) + 8#64 = ab 0 + 168#64 := by bv_omega
            rw [ha0, ha1, ha2, ha3, ha4]
          have hVrEq :
              ptsToU128List ((ab 0 + 128#64) - BitVec.ofNat 64 (16 * 8)) .full [q0, q1, q2, q3, q4, q5, q6, q7] =
              (ptsToU128 (ab 0) .full q0 ∗
               ptsToU128 (ab 0 + 16#64) .full q1 ∗
               ptsToU128 (ab 0 + 32#64) .full q2 ∗
               ptsToU128 (ab 0 + 48#64) .full q3 ∗
               ptsToU128 (ab 0 + 64#64) .full q4 ∗
               ptsToU128 (ab 0 + 80#64) .full q5 ∗
               ptsToU128 (ab 0 + 96#64) .full q6 ∗
               ptsToU128 (ab 0 + 112#64) .full q7) := by
            simp only [ptsToU128List, sepConj_emp]
            have hq0 : (ab 0 + 128#64) - BitVec.ofNat 64 (16 * 8) = ab 0 := by bv_omega
            have hq1 : ab 0 + 16#64 + 16#64 = ab 0 + 32#64 := by bv_omega
            have hq2 : ab 0 + 32#64 + 16#64 = ab 0 + 48#64 := by bv_omega
            have hq3 : ab 0 + 48#64 + 16#64 = ab 0 + 64#64 := by bv_omega
            have hq4 : ab 0 + 64#64 + 16#64 = ab 0 + 80#64 := by bv_omega
            have hq5 : ab 0 + 80#64 + 16#64 = ab 0 + 96#64 := by bv_omega
            have hq6 : ab 0 + 96#64 + 16#64 = ab 0 + 112#64 := by bv_omega
            rw [hq0, hq1, hq2, hq3, hq4, hq5, hq6]
          refine Entails.trans ?_
            (vaFpOwn_of_slots (ab 0 + 176#64) (ab 0 + 176#64) (ab 0 + 128#64) sp0 .full
              [a3, a4, a5, a6, a7] [q0, q1, q2, q3, q4, q5, q6, q7] stackSlots
              (by simp) (by simp))
          simp only [List.length_cons, List.length_nil]
          rw [hUn0, hUn1, hGprEq, hVrEq,
            show (-BitVec.ofNat 32 (8 * 5) : BitVec 32) = 0xffffffd8#32 from by decide,
            show (-BitVec.ofNat 32 (16 * 8) : BitVec 32) = 0xffffff80#32 from by decide]
          dsimp only [Val.encodeLE, ptsToU64, ptsToU128]
          sep_perm
        let F_sn : SepProp :=
          ptsToUninit (ab 0 + 128#64) 8 ∗
          ptsToU128 (ab 0 + 208#64) .full ((ab 0 + 176#64) ++ (ab 0 + 256#64)) ∗
          ptsToU128 (ab 0 + 224#64) .full (0xffffff80ffffffd8#64 ++ (ab 0 + 128#64))
        refine Entails.trans (by dsimp only [F_sn]; sep_perm)
          (Entails.trans
            (sepConj_mono hVaOwn
              (Entails.refl (SnOutPre outBuf bufCap tail ∗
                ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ fmtArgsMem mems ∗ F_sn))) ?_)
        have hVaMatch : VaFpSlotsMatch vcSn 0 0 0 mems :=
          vaFpSlotsMatch_realign (by simpa using hLay.1.symm) 0 0 0 mems hArgsMatch
        prog_ext_call (Arm64EnvCtx.withCallFam_self _ _ _ _ vcSn) with F_sn
        · dsimp only [snprintfFpVsnprintfV4Spec, mkV4GprSpec, matchGprList, vcSn]
          refine Entails.trans ?_
            (sepConj_mono
              (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, hCap64, hItemsValid, hVaMatch, hFmtVa, hFmtLen⟩
                (Entails.refl _))
              (Entails.refl F_sn))
          sep_perm
        · intro rets
          dsimp only [snprintfFpVsnprintfV4Spec, mkV4GprSpec, matchGprList]
          cases rets with
          | nil => exact pure_sepConj_elim_left False.elim
          | cons r0 rs =>
            cases r0 with
            | int w r0 =>
              cases w with
              | w64 =>
                cases rs with
                | nil =>
                  dsimp only [matchGprList]
                  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hr0; subst hr0
                  prog_steps
                  unfold VaFpCfg.own VaFpOwn VaFpBacking
                  dsimp only [vcSn, List.length_cons, List.length_nil]
                  refine Entails.trans (Q := ⌜5 ≤ 8 ∧ 8 ≤ 8⌝ ∗ _) (by sep_perm) ?_
                  apply pure_sepConj_elim_left; intro _
                  have hReclaim := snprintf_fp_frame_reclaim (ab 0) q0 q1 q2 q3 q4 q5 q6 q7
                    ((ab 0 + 176#64) ++ (ab 0 + 256#64))
                    (0xffffff80ffffffd8#64 ++ (ab 0 + 128#64))
                    a3 a4 a5 a6 a7 sp0
                  refine Entails.trans (by dsimp only [F_sn]; sep_perm)
                    (Entails.trans
                      (sepConj_mono hReclaim
                        (Entails.refl (SnOutPost outBuf bufCap tail (fmtItemsBytes items (mems.map FmtArgMem.toArg)) ∗
                          ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
                          ptsToU64List sp0 .full stackSlots ∗ fmtArgsMem mems)))
                      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
                  refine Entails.trans ?_
                    (sepConj_mono
                      (pure_sepConj_intro_left hAbVa (Entails.refl _))
                      (pure_sepConj_intro_left rfl (Entails.refl _)))
                  sep_perm
                | cons _ _ => exact pure_sepConj_elim_left False.elim
              | _ => exact pure_sepConj_elim_left False.elim
            | _ => exact pure_sepConj_elim_left False.elim
      · exact pure_sepConj_elim_left False.elim)
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hAbiSp

end VerifiedLibraries.Musl.Snprintf.Zig
