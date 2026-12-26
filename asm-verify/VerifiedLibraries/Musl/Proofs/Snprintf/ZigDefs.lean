/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.F128
public import VerifiedLibraries.Musl.Proofs.Pure.SnprintfFmt
public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigAtoms

import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.StackFrame
import ProofLib.Core.BV.Solve
import ProofLib.Core.Pure.Bytes
import ProofLib.Arm64.IPM.Arm64

/-!
# Shared V5 Contracts & Spatial Invariants for Zig 0.17.1 / Musl 1.2.5 `snprintf`
(`VerifiedLibraries.Musl.Proofs.Snprintf.ZigDefs`)

Defines:
- Canonical and bundle placement predicates (`ZigSnprintfPlacement`, `ZigSnprintfBundlePlacement`)
  and exact leaf stack budgets (`zigTowriteStackNeed`, `zigSnWriteStackNeed`, `zigFwritexStackNeed`,
  `zigPadStackNeed`, `zigPopArgStackNeed`).
- Unified stream ownership (`SnCookieOwn`, `SnFileRaw`, `SnFileOwn`) covering both `bufCap = 0`
  (dummy 1-byte sink, untouched caller buffer) and `bufCap > 0` (either uninitialized `ptsToUninit`
  or initialized `snWriteBuf` tail preservation), arbitrary internal write buffer size (`0` or `80`),
  and both pre-`__towrite` and post-`__towrite` states.
- Unified AAPCS64 `va_list` ownership (`VaListCursor`, `VaListBacking`, `VaListOwn`) supporting
  arbitrary GPR register-save slots (`0..8`) followed by arbitrary stack arguments while preserving
  backing slots for caller stack reclamation (`snprintf`, `vsnprintf`, `vfprintf`).
- Exact `AbiSpec`s for all 5 leaf atoms (`zigTowriteSpec`, `zigSnWriteSpec`, `zigFwritexSpec`,
  `zigPadSpec`, `zigPopArgSpec`) and pure narrowing (`popArgNarrow`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Snprintf.Zig

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI AtomSep.ABI.V2
open AtomSep.Pure (leBytes64_length leBytes32_length)
open VerifiedLibraries.Musl
open VerifiedLibraries.Musl.Pure

public section

/-! ## 1. Callee Contracts, Placement Predicates, & Stack Budgets -/

/-- Contract for `memset(dst, c, n)` over uninitialized writable destination memory
    (definitionally equal to `VerifiedLibraries.Musl.memsetUninitSpec` at `stackNeed := 16`). -/
@[expose] def zigMemsetUninitSpec (stackNeed : Nat := 16) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 rb.x2.toNat
  post := fun rb rb' =>
    ptsTo rb.x0 .full (List.replicate rb.x2.toNat (rb.x1.truncate 8)) ∗
    ⌜rb'.x0 = rb.x0⌝

/-- Contract for `memcpy(dst, src, n)` copying `ptsTo src dq srcBs` into uninitialized destination
    memory (definitionally equal to `VerifiedLibraries.Musl.memcpyUninitSpec` at `stackNeed := 16`). -/
@[expose] def zigMemcpyUninitSpec (dq : Dfrac) (srcBs : List (BitVec 8))
    (stackNeed : Nat := 16) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜srcBs.length = rb.x2.toNat ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 rb.x2.toNat ∗
    ptsTo rb.x1 dq srcBs
  post := fun rb rb' =>
    ptsTo rb.x0 .full srcBs ∗
    ptsTo rb.x1 dq srcBs ∗
    ⌜rb'.x0 = rb.x0⌝

/-- Exact stack budget for `zigTowrite` (`0` B frame, `0` callees). -/
@[expose] def zigTowriteStackNeed : Nat := 0
/-- Exact stack budget for `zigSnWrite` (`64` B frame + `16` B `memcpy`). -/
@[expose] def zigSnWriteStackNeed : Nat := 80
/-- Exact stack budget for `zigFwritex` (`64` B frame + `16` B `memcpy`; tail-call `sn_write` fits in `80` B). -/
@[expose] def zigFwritexStackNeed : Nat := 80
/-- Exact stack budget for `zigPad` (`304` B frame + `80` B `__fwritex`). -/
@[expose] def zigPadStackNeed : Nat := 384
/-- Exact stack budget for `zigPopArg` (`32` B frame, dead float callee `0` B). -/
@[expose] def zigPopArgStackNeed : Nat := 32
/-- Exact stack budget for `zigPopArg` on floating-point paths (`32` B frame + `32` B `__extenddftf2`). -/
@[expose] def popArgFpStackNeed : Nat := 64

/-- Linker placement side conditions for canonical Zig 0.17.1 / musl 1.2.5 `snprintf` atoms. -/
structure ZigSnprintfPlacement (pl : LinkPlacement) : Prop where
  sym_snprintf  : pl.symAddr "snprintf"  = pl.atomAddr zigSnprintfAtom.id
  sym_vsnprintf : pl.symAddr "vsnprintf" = pl.atomAddr zigVsnprintfAtom.id
  sym_vfprintf  : pl.symAddr "vfprintf"  = pl.atomAddr zigVfprintfAtom.id
  sym_fwritex   : pl.symAddr "__fwritex" = pl.atomAddr zigFwritexAtom.id
  sym_towrite   : pl.symAddr "__towrite" = pl.atomAddr zigTowriteAtom.id
  veneer_none   : ∀ id off, pl.veneerAt id off = none

/-- Linker placement side conditions for an arbitrary caller `ZigSnprintfAtomBundle`. -/
structure ZigSnprintfBundlePlacement (b : ZigSnprintfAtomBundle) (pl : LinkPlacement) : Prop where
  sym_snprintf  : pl.symAddr "snprintf"  = pl.atomAddr b.snprintf.id
  sym_vsnprintf : pl.symAddr "vsnprintf" = pl.atomAddr b.vsnprintf.id
  sym_vfprintf  : pl.symAddr "vfprintf"  = pl.atomAddr b.vfprintf.id
  sym_fwritex   : pl.symAddr "__fwritex" = pl.atomAddr b.fwritex.id
  sym_towrite   : pl.symAddr "__towrite" = pl.atomAddr b.towrite.id
  veneer_none   : ∀ id off, pl.veneerAt id off = none

/-- Transport a caller `ZigSnprintfBundlePlacement b pl` to canonical `ZigSnprintfPlacement`. -/
theorem ZigSnprintfBundlePlacement.toCanonical {b : ZigSnprintfAtomBundle} {pl : LinkPlacement}
    (hpl : ZigSnprintfBundlePlacement b pl) :
    ZigSnprintfPlacement (remapAtomPlacement b.idMap pl) where
  sym_snprintf := by
    have h : b.idMap zigSnprintfAtom.id = b.snprintf.id := by
      unfold ZigSnprintfAtomBundle.idMap zigSnprintfAtom zigSnprintfAtomId; rfl
    simpa [remapAtomPlacement, h] using hpl.sym_snprintf
  sym_vsnprintf := by
    have h : b.idMap zigVsnprintfAtom.id = b.vsnprintf.id := by
      unfold ZigSnprintfAtomBundle.idMap zigVsnprintfAtom zigSnprintfAtomId zigVsnprintfAtomId; rfl
    simpa [remapAtomPlacement, h] using hpl.sym_vsnprintf
  sym_vfprintf := by
    have h : b.idMap zigVfprintfAtom.id = b.vfprintf.id := by
      unfold ZigSnprintfAtomBundle.idMap zigVfprintfAtom zigSnprintfAtomId zigVsnprintfAtomId
        zigSnWriteAtomId zigVfprintfAtomId; rfl
    simpa [remapAtomPlacement, h] using hpl.sym_vfprintf
  sym_fwritex := by
    have h : b.idMap zigFwritexAtom.id = b.fwritex.id := by
      unfold ZigSnprintfAtomBundle.idMap zigFwritexAtom zigSnprintfAtomId zigVsnprintfAtomId
        zigSnWriteAtomId zigVfprintfAtomId zigPrintfCoreAtomId zigPopArgAtomId zigPadAtomId
        zigFwritexAtomId; rfl
    simpa [remapAtomPlacement, h] using hpl.sym_fwritex
  sym_towrite := by
    have h : b.idMap zigTowriteAtom.id = b.towrite.id := by
      unfold ZigSnprintfAtomBundle.idMap zigTowriteAtom zigSnprintfAtomId zigVsnprintfAtomId
        zigSnWriteAtomId zigVfprintfAtomId zigPrintfCoreAtomId zigPopArgAtomId zigPadAtomId
        zigFwritexAtomId zigTowriteAtomId; rfl
    simpa [remapAtomPlacement, h] using hpl.sym_towrite
  veneer_none id off := hpl.veneer_none (b.idMap id) off

/-! ## 2. Unified `SnCookieOwn`, `SnFileRaw`, and `SnFileOwn` -/

/-- Untouched destination buffer tail beyond the NUL terminator at `outBuf + writtenLen`:
    - `tail = none`: uninitialized writable suffix `ptsToUninit`.
    - `tail = some initBuf`: initialized suffix preserving `initBuf.drop (writtenLen + 1)`. -/
@[expose] def SnTailOwn (outBuf : BitVec 64) (bufCap writtenLen : Nat)
    (tail : Option (List (BitVec 8))) : SepProp :=
  match tail with
  | none =>
      ptsToUninit (outBuf + BitVec.ofNat 64 (writtenLen + 1)) (bufCap - 1 - writtenLen)
  | some initBuf =>
      ⌜initBuf.length = bufCap⌝ ∗
      ptsTo (outBuf + BitVec.ofNat 64 (writtenLen + 1)) .full (initBuf.drop (writtenLen + 1))

/-- Ownership of musl's `struct cookie { char *s; size_t n; }` at `cookieAddr` together with the
    caller's output buffer (`bufCap > 0`) or 1-byte dummy sink (`bufCap = 0`), after logical byte
    stream `flushed` has been flushed into the cookie and NUL-terminated. -/
@[expose] def SnCookieOwn (cookieAddr outBuf dummyAddr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (flushed : List (BitVec 8)) : SepProp :=
  if bufCap = 0 then
    ⌜tail.isNone ∨ tail = some []⌝ ∗
    ptsToU64 cookieAddr .full dummyAddr ∗
    ptsToU64 (cookieAddr + 8#64) .full 0#64 ∗
    ptsTo dummyAddr .full [0#8]
  else
    let cap := bufCap - 1
    let written := flushed.take cap
    let writtenLen := written.length
    ⌜bufCap < 2 ^ 64 ∧ outBuf.toNat + bufCap ≤ 2 ^ 64⌝ ∗
    ptsToU64 cookieAddr .full (outBuf + BitVec.ofNat 64 writtenLen) ∗
    ptsToU64 (cookieAddr + 8#64) .full (BitVec.ofNat 64 (cap - writtenLen)) ∗
    ptsTo outBuf .full written ∗
    ptsTo (outBuf + BitVec.ofNat 64 writtenLen) .full [0#8] ∗
    SnTailOwn outBuf bufCap writtenLen tail

/-- Exact internal-buffer ownership of musl's `FILE` struct at `fAddr` wired to `sn_write`
    (`snWriteAddr`) and `SnCookieOwn` at `cookieAddr`, with explicit `towriteDone`, `flushed`,
    and `buffered` byte lists. -/
@[expose] def SnFileRaw (fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf : BitVec 64)
    (fBufSize bufCap : Nat) (tail : Option (List (BitVec 8)))
    (towriteDone : Bool) (flushed buffered : List (BitVec 8)) : SepProp :=
  ∃ₛ (mode : BitVec 32),
    ⌜fBuf ≠ 0#64 ∧ fBuf.toNat + fBufSize < 2 ^ 64 ∧
      buffered.length ≤ fBufSize ∧ (towriteDone = false → buffered = [])⌝ ∗
    ptsToU32 fAddr .full 0#32 ∗
    ptsToU128 (fAddr + 0x08#64) .full 0#128 ∗
    ptsToU64 (fAddr + 0x20#64) .full (if towriteDone then fBuf + BitVec.ofNat 64 fBufSize else 0#64) ∗
    ptsToU64 (fAddr + 0x28#64) .full (if towriteDone then fBuf + BitVec.ofNat 64 buffered.length else 0#64) ∗
    ptsToU64 (fAddr + 0x38#64) .full (if towriteDone then fBuf else 0#64) ∗
    ptsToU64 (fAddr + 0x48#64) .full snWriteAddr ∗
    ptsToU64 (fAddr + 0x58#64) .full fBuf ∗
    ptsToU64 (fAddr + 0x60#64) .full (BitVec.ofNat 64 fBufSize) ∗
    ptsToU32 (fAddr + 0x88#64) .full mode ∗
    ptsToU32 (fAddr + 0x90#64) .full 0xffffffff#32 ∗
    ptsToU64 (fAddr + 0x98#64) .full cookieAddr ∗
    ptsTo fBuf .full buffered ∗
    ptsToUninit (fBuf + BitVec.ofNat 64 buffered.length) (fBufSize - buffered.length) ∗
    SnCookieOwn cookieAddr outBuf dummyAddr bufCap tail flushed

/-- Unified `snprintf` stream ownership hiding the split between bytes already flushed into
    `cookie` and bytes still buffered in `f->buf`, exposing only `towriteDone` and the logical
    accumulated byte stream `acc = flushed ++ buffered`. -/
@[expose] def SnFileOwn (fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf : BitVec 64)
    (fBufSize bufCap : Nat) (tail : Option (List (BitVec 8)))
    (towriteDone : Bool) (acc : List (BitVec 8)) : SepProp :=
  ∃ₛ (flushed buffered : List (BitVec 8)),
    ⌜flushed ++ buffered = acc⌝ ∗
    SnFileRaw fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
      towriteDone flushed buffered

/-- Pack a concrete `SnFileRaw` into `SnFileOwn`. -/
theorem snFileRaw_to_own {fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf : BitVec 64}
    {fBufSize bufCap : Nat} {tail : Option (List (BitVec 8))} {towriteDone : Bool}
    {flushed buffered acc : List (BitVec 8)} (hEq : flushed ++ buffered = acc) :
    SnFileRaw fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
      towriteDone flushed buffered ⊢
    SnFileOwn fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
      towriteDone acc := by
  unfold SnFileOwn
  refine Entails.trans ?_ (sepExists_intro _ flushed)
  refine Entails.trans ?_ (sepExists_intro _ buffered)
  exact pure_sepConj_intro_left hEq (Entails.refl _)

/-- Carve `k` uninitialized writable bytes starting at `outBuf + writtenLen` from an uninitialized
    1-byte terminator slot plus `SnTailOwn`, leaving 1 uninitialized terminator byte at
    `outBuf + writtenLen + k` plus the updated `SnTailOwn`. -/
theorem snCookie_prepare_copy_uninit {outBuf : BitVec 64} {bufCap writtenLen k : Nat}
    {tail : Option (List (BitVec 8))}
    (hkPos : 1 ≤ k) (hBound : writtenLen + k ≤ bufCap - 1) (hVa : outBuf.toNat + bufCap ≤ 2 ^ 64) :
    (ptsToUninit (outBuf + BitVec.ofNat 64 writtenLen) 1 ∗
     SnTailOwn outBuf bufCap writtenLen tail) ⊢
    |==> (ptsToUninit (outBuf + BitVec.ofNat 64 writtenLen) k ∗
          ptsToUninit (outBuf + BitVec.ofNat 64 (writtenLen + k)) 1 ∗
          SnTailOwn outBuf bufCap (writtenLen + k) tail) := by
  have hAddr1 : outBuf + BitVec.ofNat 64 writtenLen + BitVec.ofNat 64 1 =
      outBuf + BitVec.ofNat 64 (writtenLen + 1) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hAddr2 : outBuf + BitVec.ofNat 64 (writtenLen + 1) + BitVec.ofNat 64 (k - 1) =
      outBuf + BitVec.ofNat 64 (writtenLen + k) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hsum : (writtenLen + 1) + (k - 1) = writtenLen + k := by omega
    rw [← Nat.add_mod, hsum]
  have hAddr3 : outBuf + BitVec.ofNat 64 (writtenLen + k) + BitVec.ofNat 64 1 =
      outBuf + BitVec.ofNat 64 (writtenLen + k + 1) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hMerge : ∀ {P : SepProp},
      (ptsToUninit (outBuf + BitVec.ofNat 64 writtenLen) 1 ∗
       ptsToUninit (outBuf + BitVec.ofNat 64 (writtenLen + 1)) (k - 1) ∗ P) ⊢
      (ptsToUninit (outBuf + BitVec.ofNat 64 writtenLen) k ∗ P) := by
    intro P
    have hm := AtomSep.ptsToUninit_coalesce_entails (m := 1) (n := k - 1) hAddr1
    have hkEq : 1 + (k - 1) = k := by omega
    rw [hkEq] at hm
    exact Entails.trans (by sep_perm) (sepConj_mono hm (Entails.refl P))
  cases tail with
  | none =>
    dsimp only [SnTailOwn]
    have hSplit1 : ptsToUninit (outBuf + BitVec.ofNat 64 (writtenLen + 1)) (bufCap - 1 - writtenLen) ⊢
        ptsToUninit (outBuf + BitVec.ofNat 64 (writtenLen + 1)) (k - 1) ∗
        ptsToUninit (outBuf + BitVec.ofNat 64 (writtenLen + k)) (bufCap - writtenLen - k) := by
      have hsub : bufCap - 1 - writtenLen = (k - 1) + (bufCap - writtenLen - k) := by omega
      rw [hsub, AtomSep.ptsToUninit_split _ _ _ (by omega), hAddr2]
      exact Entails.refl _
    have hSplit2 : ptsToUninit (outBuf + BitVec.ofNat 64 (writtenLen + k)) (bufCap - writtenLen - k) ⊢
        ptsToUninit (outBuf + BitVec.ofNat 64 (writtenLen + k)) 1 ∗
        ptsToUninit (outBuf + BitVec.ofNat 64 (writtenLen + k + 1)) (bufCap - 1 - (writtenLen + k)) := by
      have hsub : bufCap - writtenLen - k = 1 + (bufCap - 1 - (writtenLen + k)) := by omega
      rw [hsub, AtomSep.ptsToUninit_split _ _ _ (by omega), hAddr3]
      exact Entails.refl _
    have hTail := Entails.trans hSplit1 (sepConj_mono (Entails.refl _) hSplit2)
    exact Entails.trans (sepConj_mono (Entails.refl _) hTail)
      (Entails.trans (Entails.trans (by sep_perm) hMerge) (bupd_intro _))
  | some initBuf =>
    dsimp only [SnTailOwn]
    refine Entails.trans (by sep_perm :
        (ptsToUninit (outBuf + BitVec.ofNat 64 writtenLen) 1 ∗
         (⌜initBuf.length = bufCap⌝ ∗
          ptsTo (outBuf + BitVec.ofNat 64 (writtenLen + 1)) .full (initBuf.drop (writtenLen + 1)))) ⊢
        (⌜initBuf.length = bufCap⌝ ∗
         (ptsToUninit (outBuf + BitVec.ofNat 64 writtenLen) 1 ∗
          ptsTo (outBuf + BitVec.ofNat 64 (writtenLen + 1)) .full (initBuf.drop (writtenLen + 1)))))
      (pure_sepConj_elim_left fun hLen => ?_)
    have hDropLen : (initBuf.drop (writtenLen + 1)).length = bufCap - 1 - writtenLen := by
      simp [hLen]; omega
    let segA := (initBuf.drop (writtenLen + 1)).take (k - 1)
    let segB := ((initBuf.drop (writtenLen + 1)).drop (k - 1)).take 1
    let segC := initBuf.drop (writtenLen + k + 1)
    have hSplitBs : initBuf.drop (writtenLen + 1) = segA ++ (segB ++ segC) := by
      have h3' : ((initBuf.drop (writtenLen + 1)).drop (k - 1)).drop 1 = segC := by
        dsimp only [segC]
        rw [List.drop_drop, List.drop_drop,
          show writtenLen + 1 + (k - 1 + 1) = writtenLen + k + 1 by omega]
      calc initBuf.drop (writtenLen + 1)
          = segA ++ (initBuf.drop (writtenLen + 1)).drop (k - 1) :=
              (List.take_append_drop (k - 1) _).symm
        _ = segA ++ (segB ++ ((initBuf.drop (writtenLen + 1)).drop (k - 1)).drop 1) := by
              congr 1; exact (List.take_append_drop 1 _).symm
        _ = segA ++ (segB ++ segC) := by rw [h3']
    have hLenA : segA.length = k - 1 := by simp [segA, hDropLen]; omega
    have hLenB : segB.length = 1 := by simp [segB, hLen]; omega
    have hPtsSplit : ptsTo (outBuf + BitVec.ofNat 64 (writtenLen + 1)) .full (initBuf.drop (writtenLen + 1)) ⊢
        ptsTo (outBuf + BitVec.ofNat 64 (writtenLen + 1)) .full segA ∗
        ptsTo (outBuf + BitVec.ofNat 64 (writtenLen + k)) .full segB ∗
        ptsTo (outBuf + BitVec.ofNat 64 (writtenLen + k + 1)) .full segC := by
      have hAp1 := ptsTo_append (addr := outBuf + BitVec.ofNat 64 (writtenLen + 1)) (dq := .full)
        (bs1 := segA) (bs2 := segB ++ segC) (by simp [hLenA, hLenB, segC, hLen]; omega)
      have hAp2 := ptsTo_append (addr := outBuf + BitVec.ofNat 64 (writtenLen + k)) (dq := .full)
        (bs1 := segB) (bs2 := segC) (by simp [hLenB, segC, hLen]; omega)
      rw [hLenA, hAddr2] at hAp1
      rw [hLenB, hAddr3] at hAp2
      rw [hSplitBs, hAp1, hAp2]
      exact Entails.refl _
    have hDownA : ptsTo (outBuf + BitVec.ofNat 64 (writtenLen + 1)) .full segA ⊢
        |==> ptsToUninit (outBuf + BitVec.ofNat 64 (writtenLen + 1)) (k - 1) :=
      AtomSep.stackFrame_ptsTo_to_uninit_len hLenA
    have hDownB : ptsTo (outBuf + BitVec.ofNat 64 (writtenLen + k)) .full segB ⊢
        |==> ptsToUninit (outBuf + BitVec.ofNat 64 (writtenLen + k)) 1 :=
      AtomSep.stackFrame_ptsTo_to_uninit_len hLenB
    have hBupdPair : ∀ {P1 P2 Q1 Q2 : SepProp},
        (P1 ⊢ |==> Q1) → (P2 ⊢ |==> Q2) → ((P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2)) := by
      intro P1 P2 Q1 Q2 ha hb
      have h := Entails.trans (sepConj_mono ha hb)
        (Entails.trans (bupd_frame_l _ _) (bupd_mono (bupd_frame_r _ _)))
      rwa [bupd_trans] at h
    have hDownAB := hBupdPair hDownA hDownB
    have hPerm : (ptsToUninit (outBuf + BitVec.ofNat 64 writtenLen) 1 ∗
        (ptsTo (outBuf + BitVec.ofNat 64 (writtenLen + 1)) .full segA ∗
         ptsTo (outBuf + BitVec.ofNat 64 (writtenLen + k)) .full segB ∗
         ptsTo (outBuf + BitVec.ofNat 64 (writtenLen + k + 1)) .full segC)) ⊢
        ((ptsTo (outBuf + BitVec.ofNat 64 (writtenLen + 1)) .full segA ∗
          ptsTo (outBuf + BitVec.ofNat 64 (writtenLen + k)) .full segB) ∗
         (ptsToUninit (outBuf + BitVec.ofNat 64 writtenLen) 1 ∗
          ptsTo (outBuf + BitVec.ofNat 64 (writtenLen + k + 1)) .full segC)) := by sep_perm
    have hStep1 := Entails.trans (sepConj_mono (Entails.refl _) hPtsSplit)
      (Entails.trans hPerm (sepConj_mono hDownAB (Entails.refl _)))
    have hStep2 := Entails.trans hStep1 (bupd_frame_r _ _)
    refine Entails.trans hStep2 (bupd_mono ?_)
    refine Entails.trans (by sep_perm) (Entails.trans hMerge ?_)
    refine sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_)
    exact pure_sepConj_intro_left hLen (Entails.refl _)

/-- Carve `k` uninitialized writable bytes starting at `outBuf + writtenLen` (consuming the old NUL
    terminator byte plus `k - 1` bytes from `SnTailOwn`) and leave 1 uninitialized byte at
    `outBuf + writtenLen + k` for the new NUL terminator plus the updated `SnTailOwn`. -/
theorem snCookie_prepare_copy {outBuf : BitVec 64} {bufCap writtenLen k : Nat}
    {tail : Option (List (BitVec 8))}
    (hkPos : 1 ≤ k) (hBound : writtenLen + k ≤ bufCap - 1) (hVa : outBuf.toNat + bufCap ≤ 2 ^ 64) :
    (ptsTo (outBuf + BitVec.ofNat 64 writtenLen) .full [0#8] ∗
     SnTailOwn outBuf bufCap writtenLen tail) ⊢
    |==> (ptsToUninit (outBuf + BitVec.ofNat 64 writtenLen) k ∗
          ptsToUninit (outBuf + BitVec.ofNat 64 (writtenLen + k)) 1 ∗
          SnTailOwn outBuf bufCap (writtenLen + k) tail) := by
  have h1 : ptsTo (outBuf + BitVec.ofNat 64 writtenLen) .full [0#8] ⊢
      |==> ptsToUninit (outBuf + BitVec.ofNat 64 writtenLen) 1 :=
    AtomSep.stackFrame_ptsTo_to_uninit_len rfl
  have hStep : (ptsTo (outBuf + BitVec.ofNat 64 writtenLen) .full [0#8] ∗
      SnTailOwn outBuf bufCap writtenLen tail) ⊢
      |==> (ptsToUninit (outBuf + BitVec.ofNat 64 writtenLen) 1 ∗
            SnTailOwn outBuf bufCap writtenLen tail) :=
    Entails.trans (sepConj_mono h1 (Entails.refl _)) (bupd_frame_r _ _)
  have hNext := Entails.trans hStep (bupd_mono (snCookie_prepare_copy_uninit hkPos hBound hVa))
  rwa [bupd_trans] at hNext

/-- Extract the final truncated + uninitialized-tail buffer from `SnCookieOwn` (`tail = none`, `bufCap ≥ 1`). -/
theorem snCookieOwn_to_snTruncate {cookieAddr outBuf dummyAddr : BitVec 64} {bufCap : Nat}
    {flushed : List (BitVec 8)} (hCap : 1 ≤ bufCap) :
    SnCookieOwn cookieAddr outBuf dummyAddr bufCap none flushed ⊢
      ptsToU64 cookieAddr .full (outBuf + BitVec.ofNat 64 (min flushed.length (bufCap - 1))) ∗
      ptsToU64 (cookieAddr + 8#64) .full (BitVec.ofNat 64 (bufCap - 1 - min flushed.length (bufCap - 1))) ∗
      ptsTo outBuf .full (snTruncate bufCap flushed) ∗
      ptsToUninit (outBuf + BitVec.ofNat 64 (snTruncate bufCap flushed).length)
        (bufCap - (snTruncate bufCap flushed).length) := by
  have hne : bufCap ≠ 0 := by omega
  unfold SnCookieOwn SnTailOwn
  simp only [hne, ↓reduceIte, List.length_take]
  refine pure_sepConj_elim_left fun ⟨hLt, hVa⟩ => ?_
  rw [snTruncate_pos hCap]
  simp only [List.length_append, List.length_take, List.length_singleton]
  have hMin : min (bufCap - 1) flushed.length = min flushed.length (bufCap - 1) := Nat.min_comm _ _
  rw [hMin]
  have hSub : bufCap - (min flushed.length (bufCap - 1) + 1) =
      bufCap - 1 - min flushed.length (bufCap - 1) := by omega
  rw [hSub]
  have hJoin : (ptsTo outBuf .full (flushed.take (bufCap - 1)) ∗
      ptsTo (outBuf + BitVec.ofNat 64 (min flushed.length (bufCap - 1))) .full [0#8]) ⊢
      ptsTo outBuf .full (flushed.take (bufCap - 1) ++ [0#8]) := by
    rw [ptsTo_append (by simp; omega), List.length_take, hMin]
    exact Entails.refl _
  exact Entails.trans (by sep_perm)
    (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono hJoin (Entails.refl _))))

/-- Extract the full `snWriteBuf initBuf flushed` destination buffer from `SnCookieOwn` (`tail = some initBuf`, `bufCap ≥ 1`). -/
theorem snCookieOwn_to_snWriteBuf {cookieAddr outBuf dummyAddr : BitVec 64} {bufCap : Nat}
    {initBuf flushed : List (BitVec 8)} (hCap : 1 ≤ bufCap) :
    SnCookieOwn cookieAddr outBuf dummyAddr bufCap (some initBuf) flushed ⊢
      ⌜initBuf.length = bufCap⌝ ∗
      ptsToU64 cookieAddr .full (outBuf + BitVec.ofNat 64 (min flushed.length (bufCap - 1))) ∗
      ptsToU64 (cookieAddr + 8#64) .full (BitVec.ofNat 64 (bufCap - 1 - min flushed.length (bufCap - 1))) ∗
      ptsTo outBuf .full (snWriteBuf initBuf flushed) := by
  have hne : bufCap ≠ 0 := by omega
  unfold SnCookieOwn SnTailOwn
  simp only [hne, ↓reduceIte, List.length_take]
  refine pure_sepConj_elim_left fun ⟨hLt, hVa⟩ => ?_
  have hMin : min (bufCap - 1) flushed.length = min flushed.length (bufCap - 1) := Nat.min_comm _ _
  rw [hMin]
  refine Entails.trans (by sep_perm :
      (ptsToU64 cookieAddr .full (outBuf + BitVec.ofNat 64 (min flushed.length (bufCap - 1))) ∗
       ptsToU64 (cookieAddr + 8#64) .full (BitVec.ofNat 64 (bufCap - 1 - min flushed.length (bufCap - 1))) ∗
       ptsTo outBuf .full (flushed.take (bufCap - 1)) ∗
       ptsTo (outBuf + BitVec.ofNat 64 (min flushed.length (bufCap - 1))) .full [0#8] ∗
       (⌜initBuf.length = bufCap⌝ ∗
        ptsTo (outBuf + BitVec.ofNat 64 (min flushed.length (bufCap - 1) + 1)) .full
          (initBuf.drop (min flushed.length (bufCap - 1) + 1)))) ⊢
      (⌜initBuf.length = bufCap⌝ ∗
       (ptsToU64 cookieAddr .full (outBuf + BitVec.ofNat 64 (min flushed.length (bufCap - 1))) ∗
        ptsToU64 (cookieAddr + 8#64) .full (BitVec.ofNat 64 (bufCap - 1 - min flushed.length (bufCap - 1))) ∗
        ptsTo outBuf .full (flushed.take (bufCap - 1)) ∗
        ptsTo (outBuf + BitVec.ofNat 64 (min flushed.length (bufCap - 1))) .full [0#8] ∗
        ptsTo (outBuf + BitVec.ofNat 64 (min flushed.length (bufCap - 1) + 1)) .full
          (initBuf.drop (min flushed.length (bufCap - 1) + 1)))))
    (pure_sepConj_elim_left fun hLen => ?_)
  refine pure_sepConj_intro_left hLen ?_
  unfold snWriteBuf
  rw [hLen]
  simp only [hne, ↓reduceIte, List.length_append, List.length_take, List.length_singleton, hMin]
  have hJoin1 : (ptsTo outBuf .full (flushed.take (bufCap - 1)) ∗
      ptsTo (outBuf + BitVec.ofNat 64 (min flushed.length (bufCap - 1))) .full [0#8]) ⊢
      ptsTo outBuf .full (flushed.take (bufCap - 1) ++ [0#8]) := by
    rw [ptsTo_append (by simp; omega), List.length_take, hMin]
    exact Entails.refl _
  have hJoin2 : (ptsTo outBuf .full (flushed.take (bufCap - 1) ++ [0#8]) ∗
      ptsTo (outBuf + BitVec.ofNat 64 (min flushed.length (bufCap - 1) + 1)) .full
        (initBuf.drop (min flushed.length (bufCap - 1) + 1))) ⊢
      ptsTo outBuf .full ((flushed.take (bufCap - 1) ++ [0#8]) ++
        initBuf.drop (min flushed.length (bufCap - 1) + 1)) := by
    have hApp := ptsTo_append (addr := outBuf) (dq := .full)
      (bs1 := flushed.take (bufCap - 1) ++ [0#8])
      (bs2 := initBuf.drop (min flushed.length (bufCap - 1) + 1))
      (by simp [hLen]; omega)
    simp only [List.length_append, List.length_take, List.length_singleton, hMin] at hApp
    rw [hApp]
    exact Entails.refl _
  have hJoin := Entails.trans (sepConj_mono hJoin1 (Entails.refl _)) hJoin2
  exact Entails.trans (by sep_perm)
    (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hJoin))

/-! ## 3. Unified AAPCS64 `va_list` Ownership (`VaListCursor`, `VaListBacking`, `VaListOwn`) -/

/-- Contiguous array of 64-bit little-endian words (`8` bytes each). -/
@[expose] def ptsToU64List (base : BitVec 64) (dq : Dfrac) : List (BitVec 64) → SepProp
  | [] => emp
  | v :: vs => ptsToU64 base dq v ∗ ptsToU64List (base + 8#64) dq vs

/-- Focus element `i` of `ptsToU64List` as a read-only frame + restoring wand (or split). -/
theorem ptsToU64List_focus {base : BitVec 64} {dq : Dfrac} :
    ∀ (xs : List (BitVec 64)) (i : Nat) (hi : i < xs.length),
      ptsToU64List base dq xs ⊢
        ptsToU64 (base + BitVec.ofNat 64 (8 * i)) dq xs[i] ∗
        (ptsToU64 (base + BitVec.ofNat 64 (8 * i)) dq xs[i] -∗ ptsToU64List base dq xs)
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | v :: vs, 0, _ => by
    simp only [ptsToU64List, Nat.mul_zero, List.getElem_cons_zero]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact sepConj_mono (Entails.refl _) (sepImp_intro (by sep_perm))
  | v :: vs, i + 1, hi => by
    simp only [ptsToU64List, List.getElem_cons_succ]
    have hi' : i < vs.length := by simp at hi; omega
    have ih := ptsToU64List_focus (base := base + 8#64) (dq := dq) vs i hi'
    have hAddr : base + 8#64 + BitVec.ofNat 64 (8 * i) = base + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have h8 : 8 + 8 * i = 8 * (i + 1) := by omega
      rw [← Nat.add_mod, h8]
    rw [hAddr] at ih
    refine Entails.trans (sepConj_mono (Entails.refl _) ih) ?_
    refine Entails.trans (by sep_perm) (sepConj_mono (Entails.refl _) ?_)
    exact sepImp_intro (by
      rw [sepConj_assoc]
      exact sepConj_mono (Entails.refl _) (sepImp_mp _ _))

/-- Mutable 32-byte AAPCS64 `va_list` header at `apAddr` positioned at argument index `idx`
    across `gprLen` (`≤ 8`) GPR register-save slots and arbitrary stack arguments. -/
@[expose] def VaListCursor (apAddr grTop stackBase : BitVec 64) (gprLen idx : Nat)
    (vrTop : BitVec 64) (vrOffs : BitVec 32) : SepProp :=
  let stackPtr :=
    if idx ≤ gprLen then stackBase else stackBase + BitVec.ofNat 64 (8 * (idx - gprLen))
  let grOffs : BitVec 32 :=
    if idx ≤ gprLen then -BitVec.ofNat 32 (8 * (gprLen - idx)) else 0#32
  ⌜gprLen ≤ 8⌝ ∗
  ptsToU64 apAddr .full stackPtr ∗
  ptsToU64 (apAddr + 8#64) .full grTop ∗
  ptsToU64 (apAddr + 16#64) .full vrTop ∗
  ptsToU32 (apAddr + 24#64) .full grOffs ∗
  ptsToU32 (apAddr + 28#64) .full vrOffs

/-- Immutable backing slots for AAPCS64 `va_list`: `gprSlots` (`≤ 8` slots immediately below
    `grTop`) and `stackSlots` (starting at `stackBase`), owned with arbitrary fraction `dq`. -/
@[expose] def VaListBacking (dq : Dfrac) (grTop stackBase : BitVec 64)
    (gprSlots stackSlots : List (BitVec 64)) : SepProp :=
  ⌜gprSlots.length ≤ 8⌝ ∗
  ptsToU64List (grTop - BitVec.ofNat 64 (8 * gprSlots.length)) dq gprSlots ∗
  ptsToU64List stackBase dq stackSlots

/-- Bundled AAPCS64 `va_list` ownership at `apAddr`: 32-byte mutable header + preserved backing
    slots `(gprSlots, stackSlots)` positioned at argument index `idx`. -/
@[expose] def VaListOwn (apAddr : BitVec 64) (dq : Dfrac)
    (grTop stackBase : BitVec 64) (gprSlots stackSlots : List (BitVec 64))
    (idx : Nat) : SepProp :=
  ∃ₛ (vrTop : BitVec 64) (vrOffs : BitVec 32),
    VaListCursor apAddr grTop stackBase gprSlots.length idx vrTop vrOffs ∗
    VaListBacking dq grTop stackBase gprSlots stackSlots

/-- Construct `VaListOwn` from `snprintf`'s 5 GPR register-save slots `x3..x7` (`grOffs = -40#32`)
    plus optional stack arguments `stackSlots`. -/
theorem vaListOwn_of_gprSlots (apAddr grTop stackBase vrTop : BitVec 64) (vrOffs : BitVec 32)
    (dq : Dfrac) (x3 x4 x5 x6 x7 : BitVec 64) (stackSlots : List (BitVec 64)) :
    (ptsToU64 apAddr .full stackBase ∗
     ptsToU64 (apAddr + 8#64) .full grTop ∗
     ptsToU64 (apAddr + 16#64) .full vrTop ∗
     ptsToU32 (apAddr + 24#64) .full 0xffffffd8#32 ∗
     ptsToU32 (apAddr + 28#64) .full vrOffs ∗
     ptsToU64 (grTop - 40#64) dq x3 ∗
     ptsToU64 (grTop - 32#64) dq x4 ∗
     ptsToU64 (grTop - 24#64) dq x5 ∗
     ptsToU64 (grTop - 16#64) dq x6 ∗
     ptsToU64 (grTop - 8#64) dq x7 ∗
     ptsToU64List stackBase dq stackSlots) ⊢
    VaListOwn apAddr dq grTop stackBase [x3, x4, x5, x6, x7] stackSlots 0 := by
  unfold VaListOwn VaListCursor VaListBacking
  refine Entails.trans ?_ (sepExists_intro _ vrTop)
  refine Entails.trans ?_ (sepExists_intro _ vrOffs)
  have hLen5 : ([x3, x4, x5, x6, x7] : List (BitVec 64)).length = 5 := rfl
  rw [hLen5]
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  have hOffs : -(BitVec.ofNat 32 (8 * 5)) = 0xffffffd8#32 := by decide
  have h40 : BitVec.ofNat 64 (8 * 5) = 40#64 := by decide
  have ha1 : grTop - 40#64 + 8#64 = grTop - 32#64 := by bv_omega
  have ha2 : grTop - 32#64 + 8#64 = grTop - 24#64 := by bv_omega
  have ha3 : grTop - 24#64 + 8#64 = grTop - 16#64 := by bv_omega
  have ha4 : grTop - 16#64 + 8#64 = grTop - 8#64 := by bv_omega
  rw [hOffs, h40]
  dsimp only [ptsToU64List]
  rw [ha1, ha2, ha3, ha4]
  refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left (by decide) (Entails.refl _))
    (pure_sepConj_intro_left (by decide) (Entails.refl _)))
  sep_perm

/-- Construct `VaListOwn` for an arbitrary `va_list` with `gprSlots.length ≤ 8` GPR save slots and
    arbitrary `stackSlots`. -/
theorem vaListOwn_of_stackArgs (apAddr grTop stackBase vrTop : BitVec 64) (vrOffs : BitVec 32)
    (dq : Dfrac) (gprSlots stackSlots : List (BitVec 64)) (hLen : gprSlots.length ≤ 8) :
    (ptsToU64 apAddr .full stackBase ∗
     ptsToU64 (apAddr + 8#64) .full grTop ∗
     ptsToU64 (apAddr + 16#64) .full vrTop ∗
     ptsToU32 (apAddr + 24#64) .full (-BitVec.ofNat 32 (8 * gprSlots.length)) ∗
     ptsToU32 (apAddr + 28#64) .full vrOffs ∗
     ptsToU64List (grTop - BitVec.ofNat 64 (8 * gprSlots.length)) dq gprSlots ∗
     ptsToU64List stackBase dq stackSlots) ⊢
    VaListOwn apAddr dq grTop stackBase gprSlots stackSlots 0 := by
  unfold VaListOwn VaListCursor VaListBacking
  refine Entails.trans ?_ (sepExists_intro _ vrTop)
  refine Entails.trans ?_ (sepExists_intro _ vrOffs)
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left hLen (Entails.refl _))
    (pure_sepConj_intro_left hLen (Entails.refl _)))
  sep_perm

/-- Downgrade a 32-byte `VaListCursor` to `|==> ptsToUninit apAddr 32` for stack reclamation. -/
theorem vaListCursor_to_uninit (apAddr grTop stackBase : BitVec 64) (gprLen idx : Nat)
    (vrTop : BitVec 64) (vrOffs : BitVec 32) :
    VaListCursor apAddr grTop stackBase gprLen idx vrTop vrOffs ⊢
      |==> ptsToUninit apAddr 32 := by
  unfold VaListCursor
  refine pure_sepConj_elim_left fun _ => ?_
  have hbupdPair : ∀ {P1 P2 Q1 Q2 : SepProp},
      (P1 ⊢ |==> Q1) → (P2 ⊢ |==> Q2) → ((P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2)) := by
    intro P1 P2 Q1 Q2 h1 h2
    have h := Entails.trans (sepConj_mono h1 h2)
      (Entails.trans (bupd_frame_l _ _) (bupd_mono (bupd_frame_r _ _)))
    rwa [bupd_trans] at h
  have h0 := AtomSep.ptsToU64_to_uninit apAddr
    (if idx ≤ gprLen then stackBase else stackBase + BitVec.ofNat 64 (8 * (idx - gprLen)))
  have h1 := AtomSep.ptsToU64_to_uninit (apAddr + 8#64) grTop
  have h2 := AtomSep.ptsToU64_to_uninit (apAddr + 16#64) vrTop
  have h3 := AtomSep.ptsToU32_to_uninit (apAddr + 24#64)
    (if idx ≤ gprLen then -BitVec.ofNat 32 (8 * (gprLen - idx)) else 0#32)
  have h4 := AtomSep.ptsToU32_to_uninit (apAddr + 28#64) vrOffs
  have hAll := hbupdPair h0 (hbupdPair h1 (hbupdPair h2 (hbupdPair h3 h4)))
  refine Entails.trans hAll (bupd_mono ?_)
  have hm34 : (ptsToUninit (apAddr + 24#64) 4 ∗ ptsToUninit (apAddr + 28#64) 4) ⊢
      ptsToUninit (apAddr + 24#64) 8 :=
    AtomSep.ptsToUninit_coalesce_entails (m := 4) (n := 4) (by bv_omega)
  have hm234 : (ptsToUninit (apAddr + 16#64) 8 ∗ ptsToUninit (apAddr + 24#64) 8) ⊢
      ptsToUninit (apAddr + 16#64) 16 :=
    AtomSep.ptsToUninit_coalesce_entails (m := 8) (n := 8) (by bv_omega)
  have hm1234 : (ptsToUninit (apAddr + 8#64) 8 ∗ ptsToUninit (apAddr + 16#64) 16) ⊢
      ptsToUninit (apAddr + 8#64) 24 :=
    AtomSep.ptsToUninit_coalesce_entails (m := 8) (n := 16) (by bv_omega)
  have hm01234 : (ptsToUninit apAddr 8 ∗ ptsToUninit (apAddr + 8#64) 24) ⊢
      ptsToUninit apAddr 32 :=
    AtomSep.ptsToUninit_coalesce_entails (m := 8) (n := 24) (by bv_omega)
  exact Entails.trans (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hm34)))
    (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hm234))
      (Entails.trans (sepConj_mono (Entails.refl _) hm1234) hm01234))

/-! ## 3b. FP-Capable AAPCS64 `va_list` Ownership (`ptsToU128List`, `VaFpCursor`, `VaFpBacking`, `VaFpOwn`) -/

/-- Contiguous array of 128-bit little-endian words (`16` bytes each). -/
@[expose] def ptsToU128List (base : BitVec 64) (dq : Dfrac) : List (BitVec 128) → SepProp
  | [] => emp
  | v :: vs => ptsToU128 base dq v ∗ ptsToU128List (base + 16#64) dq vs

/-- Focus element `i` of `ptsToU128List` as a read-only frame + restoring wand. -/
theorem ptsToU128List_focus {base : BitVec 64} {dq : Dfrac} :
    ∀ (xs : List (BitVec 128)) (i : Nat) (hi : i < xs.length),
      ptsToU128List base dq xs ⊢
        ptsToU128 (base + BitVec.ofNat 64 (16 * i)) dq xs[i] ∗
        (ptsToU128 (base + BitVec.ofNat 64 (16 * i)) dq xs[i] -∗ ptsToU128List base dq xs)
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | v :: vs, 0, _ => by
    simp only [ptsToU128List, Nat.mul_zero, List.getElem_cons_zero]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact sepConj_mono (Entails.refl _) (sepImp_intro (by sep_perm))
  | v :: vs, i + 1, hi => by
    simp only [ptsToU128List, List.getElem_cons_succ]
    have hi' : i < vs.length := by simp at hi; omega
    have ih := ptsToU128List_focus (base := base + 16#64) (dq := dq) vs i hi'
    have hAddr : base + 16#64 + BitVec.ofNat 64 (16 * i) = base + BitVec.ofNat 64 (16 * (i + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have h16 : 16 + 16 * i = 16 * (i + 1) := by omega
      rw [← Nat.add_mod, h16]
    rw [hAddr] at ih
    refine Entails.trans (sepConj_mono (Entails.refl _) ih) ?_
    refine Entails.trans (by sep_perm) (sepConj_mono (Entails.refl _) ?_)
    exact sepImp_intro (by
      rw [sepConj_assoc]
      exact sepConj_mono (Entails.refl _) (sepImp_mp _ _))

/-- Expose the low 64-bit word (`v.truncate 64`) of a 16-byte `ptsToU128` slot with restoring wand. -/
theorem ptsToU128_expose_lo64 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 128) :
    ptsToU128 addr dq v ⊢
      ptsToU64 addr dq (v.truncate 64) ∗
      (ptsToU64 addr dq (v.truncate 64) -∗ ptsToU128 addr dq v) := by
  have hLo : v.extractLsb' 0 64 = v.truncate 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, decide_true,
      Bool.true_and, Nat.zero_add]
  rw [ptsToU128_split64, hLo]
  exact sepConj_mono (Entails.refl _) (sepImp_intro (by sep_perm))

/-- Focus the low 64-bit `double` word (`xs[i].truncate 64`) of element `i` in `ptsToU128List`. -/
theorem ptsToU128List_focus_lo64 {base : BitVec 64} {dq : Dfrac}
    (xs : List (BitVec 128)) (i : Nat) (hi : i < xs.length) :
    ptsToU128List base dq xs ⊢
      ptsToU64 (base + BitVec.ofNat 64 (16 * i)) dq (xs[i].truncate 64) ∗
      (ptsToU64 (base + BitVec.ofNat 64 (16 * i)) dq (xs[i].truncate 64) -∗
        ptsToU128List base dq xs) := by
  have h1 := ptsToU128List_focus (base := base) (dq := dq) xs i hi
  have h2 := ptsToU128_expose_lo64 (base + BitVec.ofNat 64 (16 * i)) dq xs[i]
  refine Entails.trans h1 (Entails.trans (sepConj_mono h2 (Entails.refl _)) ?_)
  refine Entails.trans (by sep_perm) (sepConj_mono (Entails.refl _) ?_)
  refine sepImp_intro ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToU64 (base + BitVec.ofNat 64 (16 * i)) dq (xs[i].truncate 64) -∗
            ptsToU128 (base + BitVec.ofNat 64 (16 * i)) dq xs[i]) ∗
           ptsToU64 (base + BitVec.ofNat 64 (16 * i)) dq (xs[i].truncate 64)) ∗
          (ptsToU128 (base + BitVec.ofNat 64 (16 * i)) dq xs[i] -∗ ptsToU128List base dq xs)) ?_
  refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
  rw [sepConj_comm]; exact sepImp_mp _ _

/-- Focus two consecutive 64-bit words `xs[i]` (low) and `xs[i + 1]` (high) of `ptsToU64List` as
    a single 128-bit little-endian slot `xs[i + 1] ++ xs[i]` with a restoring wand. -/
theorem ptsToU64List_focus_pair128 {base : BitVec 64} {dq : Dfrac} :
    ∀ (xs : List (BitVec 64)) (i : Nat) (hi : i + 1 < xs.length),
      ptsToU64List base dq xs ⊢
        ptsToU128 (base + BitVec.ofNat 64 (8 * i)) dq (xs[i + 1] ++ xs[i]'(by omega)) ∗
        (ptsToU128 (base + BitVec.ofNat 64 (8 * i)) dq (xs[i + 1] ++ xs[i]'(by omega)) -∗
          ptsToU64List base dq xs)
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | [_], _, hi => by simp at hi
  | v0 :: v1 :: vs, 0, _ => by
    simp only [ptsToU64List, Nat.mul_zero, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hLo : (v1 ++ v0).extractLsb' 0 64 = v0 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, decide_true,
        Bool.true_and, Nat.zero_add, ↓reduceIte]
    have hHi : (v1 ++ v0).extractLsb' 64 64 = v1 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      have hNotLt : ¬ (64 + j < 64) := by omega
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, decide_true,
        Bool.true_and, hNotLt, ↓reduceIte, Nat.add_sub_cancel_left]
    have hPair : ptsToU128 base dq (v1 ++ v0) =
        (ptsToU64 base dq v0 ∗ ptsToU64 (base + 8#64) dq v1) := by
      rw [ptsToU128_split64, hLo, hHi]
    rw [hPair]
    refine Entails.trans (by sep_perm) (sepConj_mono (Entails.refl _) (sepImp_intro (by sep_perm)))
  | v0 :: v1 :: vs, i + 1, hi => by
    simp only [ptsToU64List, List.getElem_cons_succ]
    have hi' : i + 1 < (v1 :: vs).length := by simp only [List.length_cons] at hi ⊢; omega
    have ih := ptsToU64List_focus_pair128 (base := base + 8#64) (dq := dq) (v1 :: vs) i hi'
    have hAddr : base + 8#64 + BitVec.ofNat 64 (8 * i) = base + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have h8 : 8 + 8 * i = 8 * (i + 1) := by omega
      rw [← Nat.add_mod, h8]
    rw [hAddr] at ih
    dsimp only [ptsToU64List] at ih ⊢
    refine Entails.trans (sepConj_mono (Entails.refl _) ih) ?_
    refine Entails.trans (by sep_perm) (sepConj_mono (Entails.refl _) ?_)
    exact sepImp_intro (by
      rw [sepConj_assoc]
      exact sepConj_mono (Entails.refl _) (sepImp_mp _ _))

/-- Mutable 32-byte AAPCS64 `va_list` header at `apAddr` tracking independent GPR (`grIdx`),
    FP/SIMD (`vrIdx`), and stack (`stkIdx`) cursors across `gprLen` (`≤ 8`) GPR save slots,
    `vrLen` (`≤ 8`) 16-byte VR save slots, and stack argument slots starting at `stackBase`. -/
@[expose] def VaFpCursor (apAddr grTop vrTop stackBase : BitVec 64)
    (gprLen vrLen grIdx vrIdx stkIdx : Nat) : SepProp :=
  let stackPtr := stackBase + BitVec.ofNat 64 (8 * stkIdx)
  let grOffs : BitVec 32 :=
    if grIdx < gprLen then -BitVec.ofNat 32 (8 * (gprLen - grIdx)) else 0#32
  let vrOffs : BitVec 32 :=
    if vrIdx < vrLen then -BitVec.ofNat 32 (16 * (vrLen - vrIdx)) else 0#32
  ⌜gprLen ≤ 8 ∧ vrLen ≤ 8 ∧ grIdx ≤ gprLen ∧ vrIdx ≤ vrLen⌝ ∗
  ptsToU64 apAddr .full stackPtr ∗
  ptsToU64 (apAddr + 8#64) .full grTop ∗
  ptsToU64 (apAddr + 16#64) .full vrTop ∗
  ptsToU32 (apAddr + 24#64) .full grOffs ∗
  ptsToU32 (apAddr + 28#64) .full vrOffs

/-- Immutable backing slots for FP-capable AAPCS64 `va_list`: `gprSlots` (`≤ 8` 8-byte slots below
    `grTop`), `vrSlots` (`≤ 8` 16-byte slots below `vrTop`), and `stackSlots` (8-byte slots starting
    at `stackBase`), owned with arbitrary fraction `dq`. -/
@[expose] def VaFpBacking (dq : Dfrac) (grTop vrTop stackBase : BitVec 64)
    (gprSlots : List (BitVec 64)) (vrSlots : List (BitVec 128))
    (stackSlots : List (BitVec 64)) : SepProp :=
  ⌜gprSlots.length ≤ 8 ∧ vrSlots.length ≤ 8⌝ ∗
  ptsToU64List (grTop - BitVec.ofNat 64 (8 * gprSlots.length)) dq gprSlots ∗
  ptsToU128List (vrTop - BitVec.ofNat 64 (16 * vrSlots.length)) dq vrSlots ∗
  ptsToU64List stackBase dq stackSlots

/-- Bundled FP-capable AAPCS64 `va_list` ownership at `apAddr`: 32-byte mutable header + preserved
    backing slots `(gprSlots, vrSlots, stackSlots)` positioned at `(grIdx, vrIdx, stkIdx)`. -/
@[expose] def VaFpOwn (apAddr : BitVec 64) (dq : Dfrac)
    (grTop vrTop stackBase : BitVec 64)
    (gprSlots : List (BitVec 64)) (vrSlots : List (BitVec 128))
    (stackSlots : List (BitVec 64)) (grIdx vrIdx stkIdx : Nat) : SepProp :=
  VaFpCursor apAddr grTop vrTop stackBase gprSlots.length vrSlots.length grIdx vrIdx stkIdx ∗
  VaFpBacking dq grTop vrTop stackBase gprSlots vrSlots stackSlots

/-- Construct an initial `VaFpOwn` at `(0, 0, 0)` from raw AAPCS64 header fields and backing slots. -/
theorem vaFpOwn_of_slots (apAddr grTop vrTop stackBase : BitVec 64) (dq : Dfrac)
    (gprSlots : List (BitVec 64)) (vrSlots : List (BitVec 128)) (stackSlots : List (BitVec 64))
    (hGpr : gprSlots.length ≤ 8) (hVr : vrSlots.length ≤ 8) :
    (ptsToU64 apAddr .full stackBase ∗
     ptsToU64 (apAddr + 8#64) .full grTop ∗
     ptsToU64 (apAddr + 16#64) .full vrTop ∗
     ptsToU32 (apAddr + 24#64) .full (-BitVec.ofNat 32 (8 * gprSlots.length)) ∗
     ptsToU32 (apAddr + 28#64) .full (-BitVec.ofNat 32 (16 * vrSlots.length)) ∗
     ptsToU64List (grTop - BitVec.ofNat 64 (8 * gprSlots.length)) dq gprSlots ∗
     ptsToU128List (vrTop - BitVec.ofNat 64 (16 * vrSlots.length)) dq vrSlots ∗
     ptsToU64List stackBase dq stackSlots) ⊢
    VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots 0 0 0 := by
  unfold VaFpOwn VaFpCursor VaFpBacking
  have hStk0 : stackBase + BitVec.ofNat 64 (8 * 0) = stackBase := by simp
  have hGr0 : (if 0 < gprSlots.length then -BitVec.ofNat 32 (8 * (gprSlots.length - 0)) else 0#32) =
      -BitVec.ofNat 32 (8 * gprSlots.length) := by
    by_cases h : 0 < gprSlots.length
    · simp [h]
    · have hz : gprSlots.length = 0 := by omega
      simp [hz]
  have hVr0 : (if 0 < vrSlots.length then -BitVec.ofNat 32 (16 * (vrSlots.length - 0)) else 0#32) =
      -BitVec.ofNat 32 (16 * vrSlots.length) := by
    by_cases h : 0 < vrSlots.length
    · simp [h]
    · have hz : vrSlots.length = 0 := by omega
      simp [hz]
  dsimp only []
  rw [hStk0, hGr0, hVr0]
  refine Entails.trans ?_
    (sepConj_mono
      (pure_sepConj_intro_left ⟨hGpr, hVr, Nat.zero_le _, Nat.zero_le _⟩ (Entails.refl _))
      (pure_sepConj_intro_left ⟨hGpr, hVr⟩ (Entails.refl _)))
  sep_perm

/-- Downgrade a 32-byte `VaFpCursor` to `|==> ptsToUninit apAddr 32` for stack reclamation. -/
theorem vaFpCursor_to_uninit (apAddr grTop vrTop stackBase : BitVec 64)
    (gprLen vrLen grIdx vrIdx stkIdx : Nat) :
    VaFpCursor apAddr grTop vrTop stackBase gprLen vrLen grIdx vrIdx stkIdx ⊢
      |==> ptsToUninit apAddr 32 := by
  unfold VaFpCursor
  refine pure_sepConj_elim_left fun _ => ?_
  have hbupdPair : ∀ {P1 P2 Q1 Q2 : SepProp},
      (P1 ⊢ |==> Q1) → (P2 ⊢ |==> Q2) → ((P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2)) := by
    intro P1 P2 Q1 Q2 h1 h2
    have h := Entails.trans (sepConj_mono h1 h2)
      (Entails.trans (bupd_frame_l _ _) (bupd_mono (bupd_frame_r _ _)))
    rwa [bupd_trans] at h
  have h0 := AtomSep.ptsToU64_to_uninit apAddr (stackBase + BitVec.ofNat 64 (8 * stkIdx))
  have h1 := AtomSep.ptsToU64_to_uninit (apAddr + 8#64) grTop
  have h2 := AtomSep.ptsToU64_to_uninit (apAddr + 16#64) vrTop
  have h3 := AtomSep.ptsToU32_to_uninit (apAddr + 24#64)
    (if grIdx < gprLen then -BitVec.ofNat 32 (8 * (gprLen - grIdx)) else 0#32)
  have h4 := AtomSep.ptsToU32_to_uninit (apAddr + 28#64)
    (if vrIdx < vrLen then -BitVec.ofNat 32 (16 * (vrLen - vrIdx)) else 0#32)
  have hAll := hbupdPair h0 (hbupdPair h1 (hbupdPair h2 (hbupdPair h3 h4)))
  refine Entails.trans hAll (bupd_mono ?_)
  have hm34 : (ptsToUninit (apAddr + 24#64) 4 ∗ ptsToUninit (apAddr + 28#64) 4) ⊢
      ptsToUninit (apAddr + 24#64) 8 :=
    AtomSep.ptsToUninit_coalesce_entails (m := 4) (n := 4) (by bv_omega)
  have hm234 : (ptsToUninit (apAddr + 16#64) 8 ∗ ptsToUninit (apAddr + 24#64) 8) ⊢
      ptsToUninit (apAddr + 16#64) 16 :=
    AtomSep.ptsToUninit_coalesce_entails (m := 8) (n := 8) (by bv_omega)
  have hm1234 : (ptsToUninit (apAddr + 8#64) 8 ∗ ptsToUninit (apAddr + 16#64) 16) ⊢
      ptsToUninit (apAddr + 8#64) 24 :=
    AtomSep.ptsToUninit_coalesce_entails (m := 8) (n := 16) (by bv_omega)
  have hm01234 : (ptsToUninit apAddr 8 ∗ ptsToUninit (apAddr + 8#64) 24) ⊢
      ptsToUninit apAddr 32 :=
    AtomSep.ptsToUninit_coalesce_entails (m := 8) (n := 24) (by bv_omega)
  exact Entails.trans (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hm34)))
    (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hm234))
      (Entails.trans (sepConj_mono (Entails.refl _) hm1234) hm01234))

/-- Convert an integer-only `VaListCursor` with `vrOffs = 0#32` plus `VaListBacking` into `VaFpOwn`
    with `vrSlots = []`, `vrIdx = 0`, `grIdx = min idx gprSlots.length`, and
    `stkIdx = idx - gprSlots.length`. -/
theorem vaFpOwn_of_vaListCursor (apAddr : BitVec 64) (dq : Dfrac)
    (grTop vrTop stackBase : BitVec 64) (gprSlots stackSlots : List (BitVec 64)) (idx : Nat) :
    (VaListCursor apAddr grTop stackBase gprSlots.length idx vrTop 0#32 ∗
     VaListBacking dq grTop stackBase gprSlots stackSlots) ⊢
    VaFpOwn apAddr dq grTop vrTop stackBase gprSlots [] stackSlots
      (min idx gprSlots.length) 0 (idx - gprSlots.length) := by
  unfold VaListCursor VaListBacking VaFpOwn VaFpCursor VaFpBacking
  dsimp only [List.length_nil, ptsToU128List]
  have hStkEq : (if idx ≤ gprSlots.length then stackBase
      else stackBase + BitVec.ofNat 64 (8 * (idx - gprSlots.length))) =
      stackBase + BitVec.ofNat 64 (8 * (idx - gprSlots.length)) := by
    by_cases h : idx ≤ gprSlots.length
    · have hz : idx - gprSlots.length = 0 := by omega
      simp [h, hz]
    · simp [h]
  have hGrEq : (if idx ≤ gprSlots.length then -BitVec.ofNat 32 (8 * (gprSlots.length - idx))
      else 0#32) =
      (if min idx gprSlots.length < gprSlots.length then
        -BitVec.ofNat 32 (8 * (gprSlots.length - min idx gprSlots.length))
      else 0#32) := by
    by_cases hlt : idx < gprSlots.length
    · have hle : idx ≤ gprSlots.length := Nat.le_of_lt hlt
      have hmin : min idx gprSlots.length = idx := Nat.min_eq_left hle
      simp [hle, hmin, hlt]
    · by_cases heq : idx = gprSlots.length
      · subst heq; simp
      · have hnle : ¬ idx ≤ gprSlots.length := by omega
        have hmin : min idx gprSlots.length = gprSlots.length := Nat.min_eq_right (by omega)
        simp [hnle, hmin]
  rw [hStkEq, hGrEq]
  simp only [Nat.lt_irrefl, ↓reduceIte]
  refine Entails.trans (by sep_perm :
      ((⌜gprSlots.length ≤ 8⌝ ∗ _) ∗ (⌜gprSlots.length ≤ 8⌝ ∗ _)) ⊢
      (⌜gprSlots.length ≤ 8⌝ ∗ (⌜gprSlots.length ≤ 8⌝ ∗ _))) ?_
  refine pure_sepConj_elim_left fun hGpr => pure_sepConj_elim_left fun _ => ?_
  refine Entails.trans ?_
    (sepConj_mono
      (pure_sepConj_intro_left ⟨hGpr, by omega, Nat.min_le_right _ _, Nat.le_refl 0⟩ (Entails.refl _))
      (pure_sepConj_intro_left ⟨hGpr, by omega⟩ (Entails.refl _)))
  sep_perm

/-- Downgrade `VaFpOwn` with arbitrary `vrSlots` at integer cursor
    `(min idx gprSlots.length, vrIdx, idx - gprSlots.length)` to `VaListOwn ... idx`, framing out
    the `ptsToU128List` VR backing slots. -/
theorem vaListOwn_frame_of_vaFpOwn (apAddr : BitVec 64) (dq : Dfrac)
    (grTop vrTop stackBase : BitVec 64) (gprSlots : List (BitVec 64))
    (vrSlots : List (BitVec 128)) (stackSlots : List (BitVec 64)) (idx vrIdx : Nat) :
    VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots
      (min idx gprSlots.length) vrIdx (idx - gprSlots.length) ⊢
    VaListOwn apAddr dq grTop stackBase gprSlots stackSlots idx ∗
    ptsToU128List (vrTop - BitVec.ofNat 64 (16 * vrSlots.length)) dq vrSlots := by
  unfold VaFpOwn VaFpCursor VaFpBacking VaListOwn VaListCursor VaListBacking
  dsimp only []
  have hStkEq : stackBase + BitVec.ofNat 64 (8 * (idx - gprSlots.length)) =
      (if idx ≤ gprSlots.length then stackBase
       else stackBase + BitVec.ofNat 64 (8 * (idx - gprSlots.length))) := by
    by_cases h : idx ≤ gprSlots.length
    · have hz : idx - gprSlots.length = 0 := by omega
      simp [h, hz]
    · simp [h]
  have hGrEq : (if min idx gprSlots.length < gprSlots.length then
        -BitVec.ofNat 32 (8 * (gprSlots.length - min idx gprSlots.length))
      else 0#32) =
      (if idx ≤ gprSlots.length then -BitVec.ofNat 32 (8 * (gprSlots.length - idx))
       else 0#32) := by
    by_cases hlt : idx < gprSlots.length
    · have hle : idx ≤ gprSlots.length := Nat.le_of_lt hlt
      have hmin : min idx gprSlots.length = idx := Nat.min_eq_left hle
      simp [hle, hmin, hlt]
    · by_cases heq : idx = gprSlots.length
      · subst heq; simp
      · have hnle : ¬ idx ≤ gprSlots.length := by omega
        have hmin : min idx gprSlots.length = gprSlots.length := Nat.min_eq_right (by omega)
        simp [hnle, hmin]
  rw [← hStkEq, hGrEq]
  refine Entails.trans (by sep_perm :
      ((⌜gprSlots.length ≤ 8 ∧ vrSlots.length ≤ 8 ∧ min idx gprSlots.length ≤ gprSlots.length ∧
          vrIdx ≤ vrSlots.length⌝ ∗ _) ∗
       (⌜gprSlots.length ≤ 8 ∧ vrSlots.length ≤ 8⌝ ∗ _)) ⊢
      (⌜gprSlots.length ≤ 8 ∧ vrSlots.length ≤ 8 ∧ min idx gprSlots.length ≤ gprSlots.length ∧
          vrIdx ≤ vrSlots.length⌝ ∗
       (⌜gprSlots.length ≤ 8 ∧ vrSlots.length ≤ 8⌝ ∗ _))) ?_
  refine pure_sepConj_elim_left fun hC => pure_sepConj_elim_left fun _ => ?_
  let vrOffs : BitVec 32 :=
    if vrIdx < vrSlots.length then -BitVec.ofNat 32 (16 * (vrSlots.length - vrIdx)) else 0#32
  refine Entails.trans ?_ (sepConj_mono (sepExists_intro _ vrTop) (Entails.refl _))
  refine Entails.trans ?_ (sepConj_mono (sepExists_intro _ vrOffs) (Entails.refl _))
  refine Entails.trans ?_
    (sepConj_mono
      (sepConj_mono (pure_sepConj_intro_left hC.1 (Entails.refl _))
        (pure_sepConj_intro_left hC.1 (Entails.refl _)))
      (Entails.refl _))
  dsimp only [vrOffs]
  sep_perm

/-- Downgrade `VaFpOwn` with empty `vrSlots = []` (`vrIdx = 0`) at integer cursor
    `(min idx gprSlots.length, 0, idx - gprSlots.length)` to `VaListOwn ... idx`. -/
theorem vaListOwn_of_vaFpOwn (apAddr : BitVec 64) (dq : Dfrac)
    (grTop vrTop stackBase : BitVec 64) (gprSlots stackSlots : List (BitVec 64)) (idx : Nat) :
    VaFpOwn apAddr dq grTop vrTop stackBase gprSlots [] stackSlots
      (min idx gprSlots.length) 0 (idx - gprSlots.length) ⊢
    VaListOwn apAddr dq grTop stackBase gprSlots stackSlots idx := by
  have h := vaListOwn_frame_of_vaFpOwn apAddr dq grTop vrTop stackBase gprSlots [] stackSlots idx 0
  dsimp only [ptsToU128List] at h
  exact Entails.trans h (by sep_perm)

/-- Next `grIdx` after consuming one integer/pointer argument from `VaFpOwn`. -/
@[expose] def vaFpNextIntGrIdx (gprLen grIdx : Nat) : Nat :=
  if grIdx < gprLen then grIdx + 1 else grIdx

/-- Next `stkIdx` after consuming one integer/pointer argument from `VaFpOwn`. -/
@[expose] def vaFpNextIntStkIdx (gprLen grIdx stkIdx : Nat) : Nat :=
  if grIdx < gprLen then stkIdx else stkIdx + 1

/-- Next `vrIdx` after consuming one `double` argument from `VaFpOwn`. -/
@[expose] def vaFpNextDblVrIdx (vrLen vrIdx : Nat) : Nat :=
  if vrIdx < vrLen then vrIdx + 1 else vrIdx

/-- Next `stkIdx` after consuming one `double` argument from `VaFpOwn`. -/
@[expose] def vaFpNextDblStkIdx (vrLen vrIdx stkIdx : Nat) : Nat :=
  if vrIdx < vrLen then stkIdx else stkIdx + 1

/-- Next `vrIdx` after consuming one `long double` argument from `VaFpOwn`. -/
@[expose] def vaFpNextLdblVrIdx (vrLen vrIdx : Nat) : Nat :=
  if vrIdx < vrLen then vrIdx + 1 else vrIdx

/-- Next `stkIdx` after consuming one 16-byte-aligned `long double` argument from `VaFpOwn`. -/
@[expose] def vaFpNextLdblStkIdx (vrLen vrIdx stkIdx : Nat) : Nat :=
  if vrIdx < vrLen then stkIdx else stkIdx + 2

/-- Precondition that one integer/pointer argument slot is available at `(grIdx, stkIdx)`. -/
@[expose] def VaFpHasInt (gprSlots stackSlots : List (BitVec 64)) (grIdx stkIdx : Nat) : Prop :=
  grIdx < gprSlots.length ∨ stkIdx < stackSlots.length

/-- Value of the next integer/pointer argument at `(grIdx, stkIdx)`. -/
@[expose] def vaFpIntVal (gprSlots stackSlots : List (BitVec 64)) (grIdx stkIdx : Nat)
    (h : VaFpHasInt gprSlots stackSlots grIdx stkIdx) : BitVec 64 :=
  if hG : grIdx < gprSlots.length then gprSlots[grIdx]
  else stackSlots[stkIdx]'(h.resolve_left hG)

/-- Precondition that one 8-byte `double` slot is available at `(vrIdx, stkIdx)`. -/
@[expose] def VaFpHasDbl (vrSlots : List (BitVec 128)) (stackSlots : List (BitVec 64))
    (vrIdx stkIdx : Nat) : Prop :=
  vrIdx < vrSlots.length ∨ stkIdx < stackSlots.length

/-- Value of the next `double` argument (`BitVec 64`) at `(vrIdx, stkIdx)`: low 64 bits of
    `vrSlots[vrIdx]` when a VR save slot remains, else `stackSlots[stkIdx]`. -/
@[expose] def vaFpDblVal (vrSlots : List (BitVec 128)) (stackSlots : List (BitVec 64))
    (vrIdx stkIdx : Nat) (h : VaFpHasDbl vrSlots stackSlots vrIdx stkIdx) : BitVec 64 :=
  if hV : vrIdx < vrSlots.length then (vrSlots[vrIdx]).truncate 64
  else stackSlots[stkIdx]'(h.resolve_left hV)

/-- Precondition that one 16-byte `long double` slot is available at `(vrIdx, stkIdx)`:
    either a VR save slot or two consecutive 16B-aligned stack slots. -/
@[expose] def VaFpHasLdbl (stackBase : BitVec 64) (vrSlots : List (BitVec 128))
    (stackSlots : List (BitVec 64)) (vrIdx stkIdx : Nat) : Prop :=
  vrIdx < vrSlots.length ∨
  (stkIdx + 1 < stackSlots.length ∧ (stackBase + BitVec.ofNat 64 (8 * stkIdx)) &&& 15#64 = 0#64)

/-- Value of the next `long double` argument (`BitVec 128`) at `(vrIdx, stkIdx)`: `vrSlots[vrIdx]`
    when a VR save slot remains, else `stackSlots[stkIdx + 1] ++ stackSlots[stkIdx]`. -/
@[expose] def vaFpLdblVal (stackBase : BitVec 64) (vrSlots : List (BitVec 128))
    (stackSlots : List (BitVec 64)) (vrIdx stkIdx : Nat)
    (h : VaFpHasLdbl stackBase vrSlots stackSlots vrIdx stkIdx) : BitVec 128 :=
  if hV : vrIdx < vrSlots.length then vrSlots[vrIdx]
  else
    let hS := (h.resolve_left hV).1
    stackSlots[stkIdx + 1]'hS ++ stackSlots[stkIdx]'(by omega)

/-- Inline `va_arg(ap, int/u64)` GPR-slot step helper on `VaFpOwn`: exposes `gr_top`, `gr_offs`,
    and the 64-bit GPR slot `gprSlots[grIdx]`, and returns a restoring wand into
    `VaFpOwn ... (grIdx + 1) vrIdx stkIdx` while preserving `vrIdx` and `vrSlots`. -/
theorem vaFpOwn_step_int_gpr (apAddr : BitVec 64) (dq : Dfrac)
    (grTop vrTop stackBase : BitVec 64)
    (gprSlots : List (BitVec 64)) (vrSlots : List (BitVec 128)) (stackSlots : List (BitVec 64))
    (grIdx vrIdx stkIdx : Nat) (hGpr : grIdx < gprSlots.length) :
    let slotAddr := grTop - BitVec.ofNat 64 (8 * gprSlots.length) + BitVec.ofNat 64 (8 * grIdx)
    let grOffs := -BitVec.ofNat 32 (8 * (gprSlots.length - grIdx))
    VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots grIdx vrIdx stkIdx ⊢
      ⌜gprSlots.length ≤ 8 ∧ 1 ≤ gprSlots.length - grIdx ∧ gprSlots.length - grIdx ≤ 8⌝ ∗
      ptsToU64 (apAddr + 8#64) .full grTop ∗
      ptsToU32 (apAddr + 24#64) .full grOffs ∗
      ptsToU64 slotAddr dq gprSlots[grIdx] ∗
      ((ptsToU64 (apAddr + 8#64) .full grTop ∗
        ptsToU32 (apAddr + 24#64) .full (grOffs + 8#32) ∗
        ptsToU64 slotAddr dq gprSlots[grIdx]) -∗
       VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots (grIdx + 1) vrIdx stkIdx) := by
  intro slotAddr grOffs
  unfold VaFpOwn VaFpCursor VaFpBacking
  simp only [hGpr, ↓reduceIte]
  refine Entails.trans (by sep_perm :
      ((⌜gprSlots.length ≤ 8 ∧ vrSlots.length ≤ 8 ∧ grIdx ≤ gprSlots.length ∧
          vrIdx ≤ vrSlots.length⌝ ∗ _) ∗
       (⌜gprSlots.length ≤ 8 ∧ vrSlots.length ≤ 8⌝ ∗ _)) ⊢
      (⌜gprSlots.length ≤ 8 ∧ vrSlots.length ≤ 8 ∧ grIdx ≤ gprSlots.length ∧
          vrIdx ≤ vrSlots.length⌝ ∗
       (⌜gprSlots.length ≤ 8 ∧ vrSlots.length ≤ 8⌝ ∗ _))) ?_
  refine pure_sepConj_elim_left fun hC => pure_sepConj_elim_left fun _ => ?_
  have hBnd : gprSlots.length ≤ 8 ∧ 1 ≤ gprSlots.length - grIdx ∧ gprSlots.length - grIdx ≤ 8 :=
    ⟨hC.1, by omega, by omega⟩
  have hFocus := ptsToU64List_focus (base := grTop - BitVec.ofNat 64 (8 * gprSlots.length))
    (dq := dq) gprSlots grIdx hGpr
  have hNextOffs : grOffs + 8#32 =
      (if grIdx + 1 < gprSlots.length then -BitVec.ofNat 32 (8 * (gprSlots.length - (grIdx + 1)))
       else 0#32) := by
    dsimp only [grOffs]
    have hMul : 8 * (gprSlots.length - grIdx) = 8 * (gprSlots.length - (grIdx + 1)) + 8 := by omega
    rw [hMul, BitVec.ofNat_add]
    by_cases hLt : grIdx + 1 < gprSlots.length
    · simp only [hLt, ↓reduceIte]; bv_omega
    · have hZero : gprSlots.length - (grIdx + 1) = 0 := by omega
      simp only [hLt, ↓reduceIte, hZero, Nat.mul_zero]
      bv_omega
  refine pure_sepConj_intro_left hBnd ?_
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hFocus (Entails.refl _)) ?_)
  refine Entails.trans (by sep_perm)
    (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_)))
  refine sepImp_intro ?_
  rw [hNextOffs]
  have hRest : (ptsToU64 slotAddr dq gprSlots[grIdx] ∗
      (ptsToU64 slotAddr dq gprSlots[grIdx] -∗
        ptsToU64List (grTop - BitVec.ofNat 64 (8 * gprSlots.length)) dq gprSlots)) ⊢
      ptsToU64List (grTop - BitVec.ofNat 64 (8 * gprSlots.length)) dq gprSlots := by
    rw [sepConj_comm]; exact sepImp_mp _ _
  refine Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono hRest (Entails.refl _)) ?_)
  refine Entails.trans ?_
    (sepConj_mono
      (pure_sepConj_intro_left ⟨hC.1, hC.2.1, by omega, hC.2.2.2⟩ (Entails.refl _))
      (pure_sepConj_intro_left ⟨hC.1, hC.2.1⟩ (Entails.refl _)))
  sep_perm

/-- Inline `va_arg(ap, int/u64)` stack-slot step helper on `VaFpOwn`: exposes `gr_offs = 0`,
    `stack`, and the 64-bit stack slot `stackSlots[stkIdx]`, and returns a restoring wand into
    `VaFpOwn ... grIdx vrIdx (stkIdx + 1)` while preserving `vrIdx` and `vrSlots`. -/
theorem vaFpOwn_step_int_stk (apAddr : BitVec 64) (dq : Dfrac)
    (grTop vrTop stackBase : BitVec 64)
    (gprSlots : List (BitVec 64)) (vrSlots : List (BitVec 128)) (stackSlots : List (BitVec 64))
    (grIdx vrIdx stkIdx : Nat) (hNotGpr : ¬ grIdx < gprSlots.length)
    (hStk : stkIdx < stackSlots.length) :
    let slotAddr := stackBase + BitVec.ofNat 64 (8 * stkIdx)
    VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots grIdx vrIdx stkIdx ⊢
      ptsToU32 (apAddr + 24#64) .full 0#32 ∗
      ptsToU64 apAddr .full slotAddr ∗
      ptsToU64 slotAddr dq stackSlots[stkIdx] ∗
      ((ptsToU32 (apAddr + 24#64) .full 0#32 ∗
        ptsToU64 apAddr .full (slotAddr + 8#64) ∗
        ptsToU64 slotAddr dq stackSlots[stkIdx]) -∗
       VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots grIdx vrIdx (stkIdx + 1)) := by
  intro slotAddr
  unfold VaFpOwn VaFpCursor VaFpBacking
  simp only [hNotGpr, ↓reduceIte]
  refine Entails.trans (by sep_perm :
      ((⌜gprSlots.length ≤ 8 ∧ vrSlots.length ≤ 8 ∧ grIdx ≤ gprSlots.length ∧
          vrIdx ≤ vrSlots.length⌝ ∗ _) ∗
       (⌜gprSlots.length ≤ 8 ∧ vrSlots.length ≤ 8⌝ ∗ _)) ⊢
      (⌜gprSlots.length ≤ 8 ∧ vrSlots.length ≤ 8 ∧ grIdx ≤ gprSlots.length ∧
          vrIdx ≤ vrSlots.length⌝ ∗
       (⌜gprSlots.length ≤ 8 ∧ vrSlots.length ≤ 8⌝ ∗ _))) ?_
  refine pure_sepConj_elim_left fun hC => pure_sepConj_elim_left fun _ => ?_
  have hFocus := ptsToU64List_focus (base := stackBase) (dq := dq) stackSlots stkIdx hStk
  have hNextStk : slotAddr + 8#64 = stackBase + BitVec.ofNat 64 (8 * (stkIdx + 1)) := by
    dsimp only [slotAddr]
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h8 : 8 * stkIdx + 8 = 8 * (stkIdx + 1) := by omega
    rw [← Nat.add_mod, h8]
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hFocus (Entails.refl _)) ?_)
  refine Entails.trans (by sep_perm)
    (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_)))
  refine sepImp_intro ?_
  rw [hNextStk]
  have hRest : (ptsToU64 slotAddr dq stackSlots[stkIdx] ∗
      (ptsToU64 slotAddr dq stackSlots[stkIdx] -∗ ptsToU64List stackBase dq stackSlots)) ⊢
      ptsToU64List stackBase dq stackSlots := by
    rw [sepConj_comm]; exact sepImp_mp _ _
  refine Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono hRest (Entails.refl _)) ?_)
  refine Entails.trans ?_
    (sepConj_mono
      (pure_sepConj_intro_left hC (Entails.refl _))
      (pure_sepConj_intro_left ⟨hC.1, hC.2.1⟩ (Entails.refl _)))
  sep_perm

/-- Inline `va_arg(ap, int)` 32-bit GPR-slot step helper on `VaFpOwn` (for `*` width / `.*`
    precision): exposes `ptsToU32 slotAddr dq (gprSlots[grIdx].truncate 32)` and restores
    `VaFpOwn ... (grIdx + 1) vrIdx stkIdx` while preserving `vrIdx` and `vrSlots`. -/
theorem vaFpOwn_step_int32_gpr (apAddr : BitVec 64) (dq : Dfrac)
    (grTop vrTop stackBase : BitVec 64)
    (gprSlots : List (BitVec 64)) (vrSlots : List (BitVec 128)) (stackSlots : List (BitVec 64))
    (grIdx vrIdx stkIdx : Nat) (hGpr : grIdx < gprSlots.length) :
    let slotAddr := grTop - BitVec.ofNat 64 (8 * gprSlots.length) + BitVec.ofNat 64 (8 * grIdx)
    let grOffs := -BitVec.ofNat 32 (8 * (gprSlots.length - grIdx))
    VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots grIdx vrIdx stkIdx ⊢
      ⌜gprSlots.length ≤ 8 ∧ 1 ≤ gprSlots.length - grIdx ∧ gprSlots.length - grIdx ≤ 8⌝ ∗
      ptsToU64 (apAddr + 8#64) .full grTop ∗
      ptsToU32 (apAddr + 24#64) .full grOffs ∗
      ptsToU32 slotAddr dq (gprSlots[grIdx].truncate 32) ∗
      ((ptsToU64 (apAddr + 8#64) .full grTop ∗
        ptsToU32 (apAddr + 24#64) .full (grOffs + 8#32) ∗
        ptsToU32 slotAddr dq (gprSlots[grIdx].truncate 32)) -∗
       VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots (grIdx + 1) vrIdx stkIdx) := by
  intro slotAddr grOffs
  have hStep := vaFpOwn_step_int_gpr apAddr dq grTop vrTop stackBase
    gprSlots vrSlots stackSlots grIdx vrIdx stkIdx hGpr
  have hSplit : ptsToU64 slotAddr dq gprSlots[grIdx] ⊢
      ptsToU32 slotAddr dq (gprSlots[grIdx].truncate 32) ∗
      (ptsToU32 slotAddr dq (gprSlots[grIdx].truncate 32) -∗
        ptsToU64 slotAddr dq gprSlots[grIdx]) := by
    let v := gprSlots[grIdx]
    have hBytes : leBytes64 v = leBytes32 (v.truncate 32) ++ leBytes32 ((v >>> 32).truncate 32) := by
      have hT : ∀ s, s + 8 ≤ 32 → BitVec.extractLsb' s 8 (v.truncate 32) = BitVec.extractLsb' s 8 v := by
        intro s hs; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, decide_true,
          Bool.true_and, (by omega : s + i < 32)]
      have hS : ∀ s, s + 8 ≤ 32 →
          BitVec.extractLsb' s 8 ((v >>> 32).truncate 32) = BitVec.extractLsb' (32 + s) 8 v := by
        intro s hs; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
          hi, decide_true, Bool.true_and, (by omega : s + i < 32)]
        congr 1; omega
      simp only [leBytes64, leBytes32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
      exact ⟨(hT 0 (by omega)).symm, (hT 8 (by omega)).symm, (hT 16 (by omega)).symm,
        (hT 24 (by omega)).symm, (hS 0 (by omega)).symm, (hS 8 (by omega)).symm,
        (hS 16 (by omega)).symm, (hS 24 (by omega)).symm⟩
    unfold ptsToU64 ptsToU32
    rw [hBytes, ptsTo_append (by simp [leBytes32])]
    exact sepConj_mono (Entails.refl _) (sepImp_intro (by sep_perm))
  refine Entails.trans hStep (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hSplit (Entails.refl _)) ?_)
  refine Entails.trans (by sep_perm)
    (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_)))
  refine sepImp_intro ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToU32 slotAddr dq (gprSlots[grIdx].truncate 32) -∗
            ptsToU64 slotAddr dq gprSlots[grIdx]) ∗
           ptsToU32 slotAddr dq (gprSlots[grIdx].truncate 32)) ∗
          (ptsToU64 (apAddr + 8#64) .full grTop ∗
           ptsToU32 (apAddr + 24#64) .full (grOffs + 8#32) ∗
           ((ptsToU64 (apAddr + 8#64) .full grTop ∗
             ptsToU32 (apAddr + 24#64) .full (grOffs + 8#32) ∗
             ptsToU64 slotAddr dq gprSlots[grIdx]) -∗
            VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots (grIdx + 1) vrIdx stkIdx))) ?_
  refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ (((ptsToU64 (apAddr + 8#64) .full grTop ∗
             ptsToU32 (apAddr + 24#64) .full (grOffs + 8#32) ∗
             ptsToU64 slotAddr dq gprSlots[grIdx]) -∗
            VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots (grIdx + 1) vrIdx stkIdx) ∗
           (ptsToU64 (apAddr + 8#64) .full grTop ∗
            ptsToU32 (apAddr + 24#64) .full (grOffs + 8#32) ∗
            ptsToU64 slotAddr dq gprSlots[grIdx]))) (sepImp_mp _ _)

/-- Inline `va_arg(ap, int)` 32-bit stack-slot step helper on `VaFpOwn` (for `*` width / `.*`
    precision): exposes `ptsToU32 slotAddr dq (stackSlots[stkIdx].truncate 32)` and restores
    `VaFpOwn ... grIdx vrIdx (stkIdx + 1)` while preserving `vrIdx` and `vrSlots`. -/
theorem vaFpOwn_step_int32_stk (apAddr : BitVec 64) (dq : Dfrac)
    (grTop vrTop stackBase : BitVec 64)
    (gprSlots : List (BitVec 64)) (vrSlots : List (BitVec 128)) (stackSlots : List (BitVec 64))
    (grIdx vrIdx stkIdx : Nat) (hNotGpr : ¬ grIdx < gprSlots.length)
    (hStk : stkIdx < stackSlots.length) :
    let slotAddr := stackBase + BitVec.ofNat 64 (8 * stkIdx)
    VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots grIdx vrIdx stkIdx ⊢
      ptsToU32 (apAddr + 24#64) .full 0#32 ∗
      ptsToU64 apAddr .full slotAddr ∗
      ptsToU32 slotAddr dq (stackSlots[stkIdx].truncate 32) ∗
      ((ptsToU32 (apAddr + 24#64) .full 0#32 ∗
        ptsToU64 apAddr .full (slotAddr + 8#64) ∗
        ptsToU32 slotAddr dq (stackSlots[stkIdx].truncate 32)) -∗
       VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots grIdx vrIdx (stkIdx + 1)) := by
  intro slotAddr
  have hStep := vaFpOwn_step_int_stk apAddr dq grTop vrTop stackBase
    gprSlots vrSlots stackSlots grIdx vrIdx stkIdx hNotGpr hStk
  have hSplit : ptsToU64 slotAddr dq stackSlots[stkIdx] ⊢
      ptsToU32 slotAddr dq (stackSlots[stkIdx].truncate 32) ∗
      (ptsToU32 slotAddr dq (stackSlots[stkIdx].truncate 32) -∗
        ptsToU64 slotAddr dq stackSlots[stkIdx]) := by
    let v := stackSlots[stkIdx]
    have hBytes : leBytes64 v = leBytes32 (v.truncate 32) ++ leBytes32 ((v >>> 32).truncate 32) := by
      have hT : ∀ s, s + 8 ≤ 32 → BitVec.extractLsb' s 8 (v.truncate 32) = BitVec.extractLsb' s 8 v := by
        intro s hs; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, decide_true,
          Bool.true_and, (by omega : s + i < 32)]
      have hS : ∀ s, s + 8 ≤ 32 →
          BitVec.extractLsb' s 8 ((v >>> 32).truncate 32) = BitVec.extractLsb' (32 + s) 8 v := by
        intro s hs; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
          hi, decide_true, Bool.true_and, (by omega : s + i < 32)]
        congr 1; omega
      simp only [leBytes64, leBytes32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
      exact ⟨(hT 0 (by omega)).symm, (hT 8 (by omega)).symm, (hT 16 (by omega)).symm,
        (hT 24 (by omega)).symm, (hS 0 (by omega)).symm, (hS 8 (by omega)).symm,
        (hS 16 (by omega)).symm, (hS 24 (by omega)).symm⟩
    unfold ptsToU64 ptsToU32
    rw [hBytes, ptsTo_append (by simp [leBytes32])]
    exact sepConj_mono (Entails.refl _) (sepImp_intro (by sep_perm))
  refine Entails.trans hStep ?_
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hSplit (Entails.refl _)) ?_)
  refine Entails.trans (by sep_perm)
    (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_)))
  refine sepImp_intro ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToU32 slotAddr dq (stackSlots[stkIdx].truncate 32) -∗
            ptsToU64 slotAddr dq stackSlots[stkIdx]) ∗
           ptsToU32 slotAddr dq (stackSlots[stkIdx].truncate 32)) ∗
          (ptsToU32 (apAddr + 24#64) .full 0#32 ∗
           ptsToU64 apAddr .full (slotAddr + 8#64) ∗
           ((ptsToU32 (apAddr + 24#64) .full 0#32 ∗
             ptsToU64 apAddr .full (slotAddr + 8#64) ∗
             ptsToU64 slotAddr dq stackSlots[stkIdx]) -∗
            VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots grIdx vrIdx (stkIdx + 1)))) ?_
  refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ (((ptsToU32 (apAddr + 24#64) .full 0#32 ∗
             ptsToU64 apAddr .full (slotAddr + 8#64) ∗
             ptsToU64 slotAddr dq stackSlots[stkIdx]) -∗
            VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots grIdx vrIdx (stkIdx + 1)) ∗
           (ptsToU32 (apAddr + 24#64) .full 0#32 ∗
            ptsToU64 apAddr .full (slotAddr + 8#64) ∗
            ptsToU64 slotAddr dq stackSlots[stkIdx]))) (sepImp_mp _ _)

/-! ## 4. Pure `pop_arg` Narrowing & `pad` Length -/

/-- Exact musl 1.2.5 AArch64 `pop_arg` integer/pointer narrowing for state codes `st ∈ [9..24]`. -/
@[expose] def popArgNarrow (st : BitVec 32) (v : BitVec 64) : BitVec 64 :=
  if st = 10#32 then (v.truncate 32).signExtend 64
  else if st = 11#32 then (v.truncate 32).zeroExtend 64
  else if st = 15#32 then (v.truncate 16).signExtend 64
  else if st = 16#32 then (v.truncate 16).zeroExtend 64
  else if st = 17#32 then (v.truncate 8).signExtend 64
  else if st = 18#32 then (v.truncate 8).zeroExtend 64
  else v

/-- Number of pad bytes emitted by musl `pad(f, c, w, l, fl)` (`0 ≤ w, l < 2^31`). -/
@[expose] def zigPadLen (w l fl : BitVec 32) : Nat :=
  if (fl &&& 0x12000#32) ≠ 0#32 ∨ w.toNat ≤ l.toNat then 0 else w.toNat - l.toNat

/-! ## 5. Leaf `AbiSpec` Contracts (`__towrite`, `sn_write`, `__fwritex`, `pad`, `pop_arg`) -/

/-- AAPCS64 contract for Zig/musl `__towrite(f)` on any flushed `SnFileRaw` (`buffered = []`),
    working uniformly for both `towriteDone = false` (transitions to `true`) and `towriteDone = true`
    (preserves `true`). -/
@[expose] def zigTowriteRawSpec (fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf : BitVec 64)
    (fBufSize bufCap : Nat) (tail : Option (List (BitVec 8))) (towriteDone : Bool)
    (acc : List (BitVec 8)) : AbiSpec where
  stackNeed := zigTowriteStackNeed
  pre := fun rb =>
    ⌜rb.x0 = fAddr⌝ ∗
    SnFileRaw fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
      towriteDone acc []
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 32 = 0#32⌝ ∗
    SnFileRaw fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
      true acc []

/-- AAPCS64 contract for Zig/musl `__towrite(f)` on `SnFileOwn` (transitions `false → true`, or
    preserves `true` when `fBufSize = 0`, returning `w0 = 0`). -/
@[expose] def zigTowriteSpec (fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf : BitVec 64)
    (fBufSize bufCap : Nat) (tail : Option (List (BitVec 8))) (towriteDone : Bool)
    (acc : List (BitVec 8)) : AbiSpec where
  stackNeed := zigTowriteStackNeed
  pre := fun rb =>
    ⌜rb.x0 = fAddr ∧ (towriteDone = false ∨ fBufSize = 0)⌝ ∗
    SnFileOwn fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
      towriteDone acc
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 32 = 0#32⌝ ∗
    SnFileOwn fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
      true acc

/-- AAPCS64 contract for Zig/musl `sn_write(f, src, len)` flushing all buffered bytes in `f->buf`
    plus `srcBytes` (`dq`-fraction read-only source, including `src = 0, len = 0` for `vfprintf`'s
    final flush) into `SnCookieOwn` and resetting `buffered := []`, returning `x0 = len`. -/
@[expose] def zigSnWriteSpec (fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf srcAddr : BitVec 64)
    (fBufSize bufCap : Nat) (tail : Option (List (BitVec 8))) (dq : Dfrac)
    (acc srcBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := zigSnWriteStackNeed
  pre := fun rb =>
    ⌜rb.x0 = fAddr ∧ rb.x1 = srcAddr ∧ rb.x2 = BitVec.ofNat 64 srcBytes.length ∧
      srcBytes.length < 2 ^ 64 ∧ srcAddr.toNat + srcBytes.length ≤ 2 ^ 64⌝ ∗
    ptsTo srcAddr dq srcBytes ∗
    SnFileOwn fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
      true acc
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 srcBytes.length⌝ ∗
    ptsTo srcAddr dq srcBytes ∗
    SnFileRaw fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
      true (acc ++ srcBytes) []

/-- AAPCS64 contract for Zig/musl `__fwritex(src, len, f)`: initializes `f` via `__towrite` if
    `towriteDone = false`, then either buffers `srcBytes` in `f->buf` or flushes via `sn_write`,
    transitioning `SnFileOwn ... acc` → `SnFileOwn ... true (acc ++ srcBytes)` and returning `len`. -/
@[expose] def zigFwritexSpec (fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf srcAddr : BitVec 64)
    (fBufSize bufCap : Nat) (tail : Option (List (BitVec 8))) (dq : Dfrac)
    (towriteDone : Bool) (acc srcBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := zigFwritexStackNeed
  pre := fun rb =>
    ⌜rb.x0 = srcAddr ∧ rb.x1 = BitVec.ofNat 64 srcBytes.length ∧ rb.x2 = fAddr ∧
      srcBytes.length < 2 ^ 64 ∧ srcAddr.toNat + srcBytes.length ≤ 2 ^ 64⌝ ∗
    ptsTo srcAddr dq srcBytes ∗
    SnFileOwn fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
      towriteDone acc
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 srcBytes.length⌝ ∗
    ptsTo srcAddr dq srcBytes ∗
    SnFileOwn fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
      true (acc ++ srcBytes)

/-- AAPCS64 contract for Zig/musl `pad(f, c, w, l, fl)`: no-op when `fl & (LEFT_ADJ|ZERO_PAD) ≠ 0`
    or `l ≥ w`; otherwise writes `w - l` copies of `c.truncate 8` in `256`-byte chunks via `memset`
    + `__fwritex`, updating `SnFileOwn ... acc` → `SnFileOwn ... (acc ++ replicate padLen c)`. -/
@[expose] def zigPadSpec (fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf : BitVec 64)
    (fBufSize bufCap : Nat) (tail : Option (List (BitVec 8))) (towriteDone : Bool)
    (acc : List (BitVec 8)) (c : BitVec 8) (w l fl : BitVec 32) : AbiSpec where
  stackNeed := zigPadStackNeed
  pre := fun rb =>
    ⌜rb.x0 = fAddr ∧ rb.x1.truncate 8 = c ∧ rb.x2.truncate 32 = w ∧
      rb.x3.truncate 32 = l ∧ rb.x4.truncate 32 = fl ∧
      w.toNat < 2 ^ 31 ∧ l.toNat < 2 ^ 31⌝ ∗
    SnFileOwn fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
      towriteDone acc
  post := fun _ _ =>
    let n := zigPadLen w l fl
    SnFileOwn fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
      (towriteDone || decide (0 < n)) (acc ++ List.replicate n c)

/-- AAPCS64 contract for Zig/musl `pop_arg(arg, st, ap)` across all 16 integer/pointer state codes
    `st ∈ [9..24]`: pops `(gprSlots ++ stackSlots)[idx]` from `VaListOwn`, stores `popArgNarrow st v`
    into `[arg .. arg + 8)`, and advances `VaListOwn` to `idx + 1`. -/
@[expose] def zigPopArgSpec (argAddr apAddr grTop stackBase : BitVec 64) (dq : Dfrac)
    (gprSlots stackSlots : List (BitVec 64)) (idx : Nat) (st : BitVec 32)
    (hIdx : idx < (gprSlots ++ stackSlots).length) : AbiSpec where
  stackNeed := zigPopArgStackNeed
  pre := fun rb =>
    ⌜rb.x0 = argAddr ∧ rb.x1.truncate 32 = st ∧ rb.x2 = apAddr ∧
      9 ≤ st.toNat ∧ st.toNat ≤ 24⌝ ∗
    ptsToUninit argAddr 8 ∗
    VaListOwn apAddr dq grTop stackBase gprSlots stackSlots idx
  post := fun _ _ =>
    ptsToU64 argAddr .full (popArgNarrow st ((gprSlots ++ stackSlots)[idx])) ∗
    VaListOwn apAddr dq grTop stackBase gprSlots stackSlots (idx + 1)

/-- FP-capable AAPCS64 contract for Zig/musl `pop_arg(arg, st, ap)` across all 16 integer/pointer
    state codes `st ∈ [9..24]`: pops one GPR or stack slot from `VaFpOwn`, stores `popArgNarrow st v`
    into `[arg .. arg + 8)`, and advances `(grIdx, stkIdx)` while preserving `vrIdx` and `vrSlots`. -/
@[expose] def zigPopArgFpIntSpec (argAddr apAddr grTop vrTop stackBase : BitVec 64) (dq : Dfrac)
    (gprSlots : List (BitVec 64)) (vrSlots : List (BitVec 128)) (stackSlots : List (BitVec 64))
    (grIdx vrIdx stkIdx : Nat) (st : BitVec 32)
    (hHas : VaFpHasInt gprSlots stackSlots grIdx stkIdx) : AbiSpec where
  stackNeed := zigPopArgStackNeed
  pre := fun rb =>
    ⌜rb.x0 = argAddr ∧ rb.x1.truncate 32 = st ∧ rb.x2 = apAddr ∧
      9 ≤ st.toNat ∧ st.toNat ≤ 24⌝ ∗
    ptsToUninit argAddr 8 ∗
    VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots grIdx vrIdx stkIdx
  post := fun _ _ =>
    ptsToU64 argAddr .full (popArgNarrow st (vaFpIntVal gprSlots stackSlots grIdx stkIdx hHas)) ∗
    VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots
      (vaFpNextIntGrIdx gprSlots.length grIdx) vrIdx
      (vaFpNextIntStkIdx gprSlots.length grIdx stkIdx)

#derive_abi_frames zigPopArgFpIntSpec

/-- FP-capable AAPCS64 contract for Zig/musl `pop_arg(arg, 25, ap)` (`argDbl` / `double`):
    pops a 64-bit `double` from `vrSlots[vrIdx]` (low 64 bits) or `stackSlots[stkIdx]`, widens it
    to IEEE-754 `binary128` via `__extenddftf2`, stores `f64ToF128 d` into `[arg .. arg + 16)`,
    and advances `(vrIdx, stkIdx)` (`stackNeed = 64`). -/
@[expose] def zigPopArgDblSpec (argAddr apAddr grTop vrTop stackBase : BitVec 64) (dq : Dfrac)
    (gprSlots : List (BitVec 64)) (vrSlots : List (BitVec 128)) (stackSlots : List (BitVec 64))
    (grIdx vrIdx stkIdx : Nat)
    (hHas : VaFpHasDbl vrSlots stackSlots vrIdx stkIdx) : AbiSpec where
  stackNeed := popArgFpStackNeed
  pre := fun rb =>
    ⌜rb.x0 = argAddr ∧ rb.x1.truncate 32 = 25#32 ∧ rb.x2 = apAddr⌝ ∗
    ptsToUninit argAddr 16 ∗
    VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots grIdx vrIdx stkIdx
  post := fun _ _ =>
    ptsToU128 argAddr .full (f64ToF128 (vaFpDblVal vrSlots stackSlots vrIdx stkIdx hHas)) ∗
    VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots
      grIdx (vaFpNextDblVrIdx vrSlots.length vrIdx)
      (vaFpNextDblStkIdx vrSlots.length vrIdx stkIdx)

#derive_abi_frames zigPopArgDblSpec

/-- FP-capable AAPCS64 contract for Zig/musl `pop_arg(arg, 26, ap)` (`argLdbl` / `long double`):
    pops a 128-bit `long double` from `vrSlots[vrIdx]` or two 16B-aligned stack slots
    `stackSlots[stkIdx..stkIdx+1]`, stores it into `[arg .. arg + 16)`, and advances `(vrIdx, stkIdx)`
    (`stackNeed = 32`). -/
@[expose] def zigPopArgLdblSpec (argAddr apAddr grTop vrTop stackBase : BitVec 64) (dq : Dfrac)
    (gprSlots : List (BitVec 64)) (vrSlots : List (BitVec 128)) (stackSlots : List (BitVec 64))
    (grIdx vrIdx stkIdx : Nat)
    (hHas : VaFpHasLdbl stackBase vrSlots stackSlots vrIdx stkIdx) : AbiSpec where
  stackNeed := zigPopArgStackNeed
  pre := fun rb =>
    ⌜rb.x0 = argAddr ∧ rb.x1.truncate 32 = 26#32 ∧ rb.x2 = apAddr⌝ ∗
    ptsToUninit argAddr 16 ∗
    VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots grIdx vrIdx stkIdx
  post := fun _ _ =>
    ptsToU128 argAddr .full (vaFpLdblVal stackBase vrSlots stackSlots vrIdx stkIdx hHas) ∗
    VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots
      grIdx (vaFpNextLdblVrIdx vrSlots.length vrIdx)
      (vaFpNextLdblStkIdx vrSlots.length vrIdx stkIdx)

#derive_abi_frames zigPopArgLdblSpec

end

end VerifiedLibraries.Musl.Snprintf.Zig
