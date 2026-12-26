/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2.FnSpecAt
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Extra.Template
public import VerifiedLibraries.MuslRust.Proofs.Extra.StrExtraAtoms
public import VerifiedLibraries.MuslRust.Proofs.Pure.Ctype
public import VerifiedLibraries.MuslRust.Proofs.Pure.StrExtra

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Generated.ExtraStrcasecmpDecomp
import VerifiedLibraries.MuslRust.Generated.ExtraStrcasecmpLDecomp
import VerifiedLibraries.MuslRust.Generated.ExtraStrncasecmpDecomp
import VerifiedLibraries.MuslRust.Generated.ExtraStrncasecmpLDecomp
import VerifiedLibraries.MuslRust.Generated.ExtraStrcpyDecomp
import VerifiedLibraries.MuslRust.Generated.ExtraStrncpyDecomp

/-!
# Verified Extra String Routines (`VerifiedLibraries.MuslRust.Proofs.Extra.StrExtra`)

ProofLib V5 (`MidProg`) machine-code proofs for stock Rust 1.98.1 `self-contained/libc.a`
`strcasecmp`, `__strcasecmp_l`, `strncasecmp`, `__strncasecmp_l`, `strcpy`, and `strncpy`,
parameterized by callee `AbiCallOk` hypotheses (`tolower`, `__stpcpy`, `__stpncpy`) so this
module stays decoupled from sibling lanes.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.Extra

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust
open VerifiedLibraries.MuslRust.Pure

/-! ## 1. Public Contracts -/

public section

/-- Callee contract expected for `tolower(c)` inside `strcasecmp` and `strncasecmp`
    (matches `asciiToLower32` in the low 32 bits of `x0`). -/
@[expose] def tolowerCalleeSpec (sn : Nat := 0) : AbiSpec where
  stackNeed := sn
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.x0.truncate 32 = asciiToLower32 (rb.x0.truncate 32)⌝

#derive_abi_frames tolowerCalleeSpec

/-- Exact contract for `strcasecmp(s1, s2)` on NUL-terminated byte strings `s1 ++ [0]` and
    `s2 ++ [0]` (`stackNeed := 48 + tolowerStack`). -/
@[expose] def strcasecmpSpec (s1 s2 : List (BitVec 8)) (dq1 dq2 : Dfrac)
    (tolowerStack : Nat := 0) : AbiSpec where
  stackNeed := 48 + tolowerStack
  pre := fun rb =>
    ⌜0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧
      rb.x0.toNat + s1.length + 1 ≤ 2 ^ 64 ∧
      rb.x1.toNat + s2.length + 1 ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 dq1 (s1 ++ [0#8]) ∗
    ptsTo rb.x1 dq2 (s2 ++ [0#8])
  post := fun rb rb' =>
    ⌜rb'.x0.truncate 32 = cStrcasecmp s1 s2⌝ ∗
    ptsTo rb.x0 dq1 (s1 ++ [0#8]) ∗
    ptsTo rb.x1 dq2 (s2 ++ [0#8])

#derive_abi_frames strcasecmpSpec

/-- Exact contract for `__strcasecmp_l(s1, s2, loc)` (tail-calls `strcasecmp`, ignoring `loc`). -/
@[expose] def strcasecmpLSpec (s1 s2 : List (BitVec 8)) (dq1 dq2 : Dfrac)
    (tolowerStack : Nat := 0) : AbiSpec :=
  strcasecmpSpec s1 s2 dq1 dq2 tolowerStack

#derive_abi_frames strcasecmpLSpec

/-- Buffer-level contract for `strncasecmp(bs1, bs2, n)` (`stackNeed := 64 + tolowerStack`).
    Works on arbitrary buffers `bs1`, `bs2` whenever each either has length `≥ n` or contains a NUL. -/
@[expose] def strncasecmpBufSpec (bs1 bs2 : List (BitVec 8)) (dq1 dq2 : Dfrac)
    (tolowerStack : Nat := 0) : AbiSpec where
  stackNeed := 64 + tolowerStack
  pre := fun rb =>
    ⌜strncpySrcOk bs1 rb.x2.toNat ∧ strncpySrcOk bs2 rb.x2.toNat ∧
      rb.x0.toNat + bs1.length ≤ 2 ^ 64 ∧
      rb.x1.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 dq1 bs1 ∗
    ptsTo rb.x1 dq2 bs2
  post := fun rb rb' =>
    ⌜rb'.x0.truncate 32 = cStrncasecmpBuf bs1 bs2 rb.x2.toNat⌝ ∗
    ptsTo rb.x0 dq1 bs1 ∗
    ptsTo rb.x1 dq2 bs2

#derive_abi_frames strncasecmpBufSpec

/-- NUL-terminated C-string contract for `strncasecmp(s1, s2, n)`. -/
@[expose] def strncasecmpSpec (s1 s2 : List (BitVec 8)) (dq1 dq2 : Dfrac)
    (tolowerStack : Nat := 0) : AbiSpec where
  stackNeed := 64 + tolowerStack
  pre := fun rb =>
    ⌜0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧
      rb.x0.toNat + s1.length + 1 ≤ 2 ^ 64 ∧
      rb.x1.toNat + s2.length + 1 ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 dq1 (s1 ++ [0#8]) ∗
    ptsTo rb.x1 dq2 (s2 ++ [0#8])
  post := fun rb rb' =>
    ⌜rb'.x0.truncate 32 = cStrncasecmp s1 s2 rb.x2.toNat⌝ ∗
    ptsTo rb.x0 dq1 (s1 ++ [0#8]) ∗
    ptsTo rb.x1 dq2 (s2 ++ [0#8])

#derive_abi_frames strncasecmpSpec

/-- Buffer-level contract for `__strncasecmp_l(bs1, bs2, n, loc)`. -/
@[expose] def strncasecmpLBufSpec (bs1 bs2 : List (BitVec 8)) (dq1 dq2 : Dfrac)
    (tolowerStack : Nat := 0) : AbiSpec :=
  strncasecmpBufSpec bs1 bs2 dq1 dq2 tolowerStack

#derive_abi_frames strncasecmpLBufSpec

/-- NUL-terminated C-string contract for `__strncasecmp_l(s1, s2, n, loc)`. -/
@[expose] def strncasecmpLSpec (s1 s2 : List (BitVec 8)) (dq1 dq2 : Dfrac)
    (tolowerStack : Nat := 0) : AbiSpec :=
  strncasecmpSpec s1 s2 dq1 dq2 tolowerStack

#derive_abi_frames strncasecmpLSpec

/-- Exact source readability condition for musl `__stpcpy(dst, src)` / `strcpy(dst, src)`:
    `0#8 ∉ s`, no address wrap over `s ++ [0#8] ++ pad`, and when `(dst ^^^ src) &&& 7 = 0`
    the 8-byte aligned word containing the terminating NUL stays inside `s ++ [0#8] ++ pad`. -/
@[expose] def stpcpySrcOk (dst src : BitVec 64) (s pad : List (BitVec 8)) : Prop :=
  0#8 ∉ s ∧
  src.toNat + s.length + 1 + pad.length ≤ 2 ^ 64 ∧
  ((dst ^^^ src) &&& 7#64 = 0#64 → (7 - (src.toNat + s.length) % 8) ≤ pad.length)

/-- General contract for `__stpcpy(dst, src)` overwriting `ptsTo dst .full oldDst` (`stackNeed := 0`). -/
@[expose] def stpcpySpec (dq : Dfrac) (oldDst s pad : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜stpcpySrcOk rb.x0 rb.x1 s pad ∧
      oldDst.length = s.length + 1 ∧
      rb.x0.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 .full oldDst ∗
    ptsTo rb.x1 dq (s ++ [0#8] ++ pad)
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0 + BitVec.ofNat 64 s.length⌝ ∗
    ptsTo rb.x0 .full (s ++ [0#8]) ∗
    ptsTo rb.x1 dq (s ++ [0#8] ++ pad)

#derive_abi_frames stpcpySpec

/-- General contract for `__stpcpy(dst, src)` into `ptsToUninit dst (s.length + 1)` (`stackNeed := 0`). -/
@[expose] def stpcpyUninitSpec (dq : Dfrac) (s pad : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜stpcpySrcOk rb.x0 rb.x1 s pad ∧
      rb.x0.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 (s.length + 1) ∗
    ptsTo rb.x1 dq (s ++ [0#8] ++ pad)
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0 + BitVec.ofNat 64 s.length⌝ ∗
    ptsTo rb.x0 .full (s ++ [0#8]) ∗
    ptsTo rb.x1 dq (s ++ [0#8] ++ pad)

#derive_abi_frames stpcpyUninitSpec

/-- Padded-source contract for `__stpcpy(dst, src)` over `cstrAlignedTailPtsTo` (`stackNeed := 0`). -/
@[expose] def stpcpyPaddedSpec (dq : Dfrac) (oldDst s pad : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜oldDst.length = s.length + 1 ∧ rb.x0.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 .full oldDst ∗
    cstrAlignedTailPtsTo rb.x1 dq s pad
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0 + BitVec.ofNat 64 s.length⌝ ∗
    ptsTo rb.x0 .full (s ++ [0#8]) ∗
    cstrAlignedTailPtsTo rb.x1 dq s pad

#derive_abi_frames stpcpyPaddedSpec

/-- Padded-source uninit-destination contract for `__stpcpy(dst, src)` (`stackNeed := 0`). -/
@[expose] def stpcpyUninitPaddedSpec (dq : Dfrac) (s pad : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 (s.length + 1) ∗
    cstrAlignedTailPtsTo rb.x1 dq s pad
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0 + BitVec.ofNat 64 s.length⌝ ∗
    ptsTo rb.x0 .full (s ++ [0#8]) ∗
    cstrAlignedTailPtsTo rb.x1 dq s pad

#derive_abi_frames stpcpyUninitPaddedSpec

/-- General contract for `strcpy(dst, src)` overwriting `ptsTo dst .full oldDst` (`stackNeed := 32`). -/
@[expose] def strcpySpec (dq : Dfrac) (oldDst s pad : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜stpcpySrcOk rb.x0 rb.x1 s pad ∧
      oldDst.length = s.length + 1 ∧
      rb.x0.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 .full oldDst ∗
    ptsTo rb.x1 dq (s ++ [0#8] ++ pad)
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    ptsTo rb.x0 .full (s ++ [0#8]) ∗
    ptsTo rb.x1 dq (s ++ [0#8] ++ pad)

#derive_abi_frames strcpySpec

/-- General contract for `strcpy(dst, src)` into `ptsToUninit dst (s.length + 1)` (`stackNeed := 32`). -/
@[expose] def strcpyUninitSpec (dq : Dfrac) (s pad : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜stpcpySrcOk rb.x0 rb.x1 s pad ∧
      rb.x0.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 (s.length + 1) ∗
    ptsTo rb.x1 dq (s ++ [0#8] ++ pad)
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    ptsTo rb.x0 .full (s ++ [0#8]) ∗
    ptsTo rb.x1 dq (s ++ [0#8] ++ pad)

#derive_abi_frames strcpyUninitSpec

/-- Padded-source contract for `strcpy(dst, src)` over `cstrAlignedTailPtsTo` (`stackNeed := 32`). -/
@[expose] def strcpyPaddedSpec (dq : Dfrac) (oldDst s pad : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜oldDst.length = s.length + 1 ∧ rb.x0.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 .full oldDst ∗
    cstrAlignedTailPtsTo rb.x1 dq s pad
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    ptsTo rb.x0 .full (s ++ [0#8]) ∗
    cstrAlignedTailPtsTo rb.x1 dq s pad

#derive_abi_frames strcpyPaddedSpec

/-- Padded-source uninit-destination contract for `strcpy(dst, src)` (`stackNeed := 32`). -/
@[expose] def strcpyUninitPaddedSpec (dq : Dfrac) (s pad : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 (s.length + 1) ∗
    cstrAlignedTailPtsTo rb.x1 dq s pad
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    ptsTo rb.x0 .full (s ++ [0#8]) ∗
    cstrAlignedTailPtsTo rb.x1 dq s pad

#derive_abi_frames strcpyUninitPaddedSpec

/-- Buffer-level contract for `__stpncpy(dst, src, n)` overwriting `ptsTo dst .full oldDst`
    (`n ≤ srcBs.length`, strictly reading within `[src, src + n)`, `stackNeed := 32`). -/
@[expose] def stpncpyBufSpec (dq : Dfrac) (oldDst srcBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜oldDst.length = rb.x2.toNat ∧
      rb.x2.toNat ≤ srcBs.length ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
      rb.x1.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 .full oldDst ∗
    ptsTo rb.x1 dq srcBs
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0 + BitVec.ofNat 64 (cStrncpyCopyLen rb.x2.toNat srcBs)⌝ ∗
    ptsTo rb.x0 .full (cStrncpyBufBytes srcBs rb.x2.toNat) ∗
    ptsTo rb.x1 dq srcBs

#derive_abi_frames stpncpyBufSpec

/-- Buffer-level contract for `__stpncpy(dst, src, n)` into `ptsToUninit dst n` (`stackNeed := 32`). -/
@[expose] def stpncpyUninitBufSpec (dq : Dfrac) (srcBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x2.toNat ≤ srcBs.length ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
      rb.x1.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 rb.x2.toNat ∗
    ptsTo rb.x1 dq srcBs
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0 + BitVec.ofNat 64 (cStrncpyCopyLen rb.x2.toNat srcBs)⌝ ∗
    ptsTo rb.x0 .full (cStrncpyBufBytes srcBs rb.x2.toNat) ∗
    ptsTo rb.x1 dq srcBs

#derive_abi_frames stpncpyUninitBufSpec

/-- Padded C-string contract for `__stpncpy(dst, src, n)` overwriting `oldDst` (`stackNeed := 32`). -/
@[expose] def stpncpyPaddedSpec (dq : Dfrac) (oldDst s pad : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜oldDst.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 .full oldDst ∗
    cstrAlignedTailPtsTo rb.x1 dq s pad
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0 + BitVec.ofNat 64 (min s.length rb.x2.toNat)⌝ ∗
    ptsTo rb.x0 .full (cStrncpyBytes s rb.x2.toNat) ∗
    cstrAlignedTailPtsTo rb.x1 dq s pad

#derive_abi_frames stpncpyPaddedSpec

/-- Padded C-string contract for `__stpncpy(dst, src, n)` into `ptsToUninit dst n` (`stackNeed := 32`). -/
@[expose] def stpncpyUninitPaddedSpec (dq : Dfrac) (s pad : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 rb.x2.toNat ∗
    cstrAlignedTailPtsTo rb.x1 dq s pad
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0 + BitVec.ofNat 64 (min s.length rb.x2.toNat)⌝ ∗
    ptsTo rb.x0 .full (cStrncpyBytes s rb.x2.toNat) ∗
    cstrAlignedTailPtsTo rb.x1 dq s pad

#derive_abi_frames stpncpyUninitPaddedSpec

/-- Exact C-string contract for `__stpncpy(dst, src, n)` when `n ≤ s.length + 1` (no tail pad needed). -/
@[expose] def stpncpySpec (dq : Dfrac) (oldDst s : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜0#8 ∉ s ∧
      oldDst.length = rb.x2.toNat ∧
      rb.x2.toNat ≤ s.length + 1 ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
      rb.x1.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 .full oldDst ∗
    ptsTo rb.x1 dq (s ++ [0#8])
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0 + BitVec.ofNat 64 (min s.length rb.x2.toNat)⌝ ∗
    ptsTo rb.x0 .full (cStrncpyBytes s rb.x2.toNat) ∗
    ptsTo rb.x1 dq (s ++ [0#8])

#derive_abi_frames stpncpySpec

/-- Buffer-level contract for `strncpy(dst, src, n)` overwriting `ptsTo dst .full oldDst` (`stackNeed := 64`). -/
@[expose] def strncpyBufSpec (dq : Dfrac) (oldDst srcBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜oldDst.length = rb.x2.toNat ∧
      rb.x2.toNat ≤ srcBs.length ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
      rb.x1.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 .full oldDst ∗
    ptsTo rb.x1 dq srcBs
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    ptsTo rb.x0 .full (cStrncpyBufBytes srcBs rb.x2.toNat) ∗
    ptsTo rb.x1 dq srcBs

#derive_abi_frames strncpyBufSpec

/-- Buffer-level contract for `strncpy(dst, src, n)` into `ptsToUninit dst n` (`stackNeed := 64`). -/
@[expose] def strncpyUninitBufSpec (dq : Dfrac) (srcBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜rb.x2.toNat ≤ srcBs.length ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
      rb.x1.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 rb.x2.toNat ∗
    ptsTo rb.x1 dq srcBs
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    ptsTo rb.x0 .full (cStrncpyBufBytes srcBs rb.x2.toNat) ∗
    ptsTo rb.x1 dq srcBs

#derive_abi_frames strncpyUninitBufSpec

/-- Padded C-string contract for `strncpy(dst, src, n)` overwriting `oldDst` (`stackNeed := 64`). -/
@[expose] def strncpyPaddedSpec (dq : Dfrac) (oldDst s pad : List (BitVec 8)) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜oldDst.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 .full oldDst ∗
    cstrAlignedTailPtsTo rb.x1 dq s pad
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    ptsTo rb.x0 .full (cStrncpyBytes s rb.x2.toNat) ∗
    cstrAlignedTailPtsTo rb.x1 dq s pad

#derive_abi_frames strncpyPaddedSpec

/-- Padded C-string contract for `strncpy(dst, src, n)` into `ptsToUninit dst n` (`stackNeed := 64`). -/
@[expose] def strncpyUninitPaddedSpec (dq : Dfrac) (s pad : List (BitVec 8)) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 rb.x2.toNat ∗
    cstrAlignedTailPtsTo rb.x1 dq s pad
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    ptsTo rb.x0 .full (cStrncpyBytes s rb.x2.toNat) ∗
    cstrAlignedTailPtsTo rb.x1 dq s pad

#derive_abi_frames strncpyUninitPaddedSpec

/-- Exact C-string contract for `strncpy(dst, src, n)` when `n ≤ s.length + 1` (no tail pad needed). -/
@[expose] def strncpySpec (dq : Dfrac) (oldDst s : List (BitVec 8)) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜0#8 ∉ s ∧
      oldDst.length = rb.x2.toNat ∧
      rb.x2.toNat ≤ s.length + 1 ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
      rb.x1.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 .full oldDst ∗
    ptsTo rb.x1 dq (s ++ [0#8])
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    ptsTo rb.x0 .full (cStrncpyBytes s rb.x2.toNat) ∗
    ptsTo rb.x1 dq (s ++ [0#8])

#derive_abi_frames strncpySpec

/-- Transport `AtomVeneersLoaded atom pl` onto a canonical template `canon` under
    `remapAtomPlacement idMap pl` whenever `matchesCodeAtomTemplate idMap canon atom = true`. -/
theorem atomVeneersLoaded_of_matchesCodeAtomTemplate
    {idMap : AtomId → AtomId} {canon atom : CodeAtom} {pl : LinkPlacement}
    (hMatch : matchesCodeAtomTemplate idMap canon atom = true := by decide) :
    AtomVeneersLoaded atom pl ⊢ AtomVeneersLoaded canon (remapAtomPlacement idMap pl) := by
  unfold matchesCodeAtomTemplate at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨⟨⟨hId, _⟩, hRelocs⟩, _⟩, _⟩ := hMatch
  unfold AtomVeneersLoaded
  refine pers_mono ?_
  refine sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_
  rw [sepConj_comm]
  refine pure_sepConj_elim_left fun ⟨hMem, hKind, hVen⟩ => ?_
  have hMem' : remapReloc idMap r ∈ atom.relocs := by
    rw [hRelocs]; exact List.mem_map_of_mem hMem
  have hKind' : (remapReloc idMap r).kind = .call26 ∨ (remapReloc idMap r).kind = .jump26 := hKind
  have hVen' : pl.veneerAt atom.id (remapReloc idMap r).offset = some v := by
    simpa [remapReloc, remapAtomPlacement, hId] using hVen
  have hRes : (remapAtomPlacement idMap pl).resolveTarget r.target r.addend =
      pl.resolveTarget (remapReloc idMap r).target (remapReloc idMap r).addend := by
    cases r with | mk off k tgt add =>
    cases tgt <;> simp [remapReloc, remapTargetRef, remapAtomPlacement,
      LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  rw [hRes]
  refine Entails.trans (sepForall_elim _ (remapReloc idMap r)) ?_
  refine Entails.trans (sepForall_elim _ v) ?_
  exact Entails.trans (pure_sepConj_intro_left ⟨hMem', hKind', hVen'⟩ (Entails.refl _))
    (sepImp_mp_symm _ _)

end

/-! ## 2. Internal V5 Linking Helpers -/

open VerifiedLibraries.MuslRust.Generated.ExtraStrcasecmpDecomp
open VerifiedLibraries.MuslRust.Generated.ExtraStrcasecmpLDecomp
open VerifiedLibraries.MuslRust.Generated.ExtraStrncasecmpDecomp
open VerifiedLibraries.MuslRust.Generated.ExtraStrncasecmpLDecomp
open VerifiedLibraries.MuslRust.Generated.ExtraStrcpyDecomp
open VerifiedLibraries.MuslRust.Generated.ExtraStrncpyDecomp

private theorem ptsTo_cons_split {addr : BitVec 64} {dq : Dfrac} {b : BitVec 8} {bs : List (BitVec 8)}
    (h : bs.length + 1 ≤ 2 ^ 64) :
    ptsTo addr dq (b :: bs) = (ptsTo addr dq [b] ∗ ptsTo (addr + 1#64) dq bs) := by
  simpa using (ptsTo_append (addr := addr) (dq := dq) (bs1 := [b]) (bs2 := bs)
    (by simp; omega))

private theorem bv8_trunc32_zext64 (a : BitVec 8) :
    (a.zeroExtend 64).truncate 32 = a.zeroExtend 32 := by bv_omega

private theorem bv32_trunc32_zext64 (x : BitVec 32) :
    (x.zeroExtend 64).truncate 32 = x := by bv_omega

private theorem bv8_zext32_inj {a b : BitVec 8} (h : a.zeroExtend 32 = b.zeroExtend 32) :
    a = b := by bv_omega

private theorem bv64_ofNat_succ_sub_one (k : Nat) :
    BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
  have h : BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k + 1#64 := BitVec.ofNat_add k 1
  rw [h]; generalize BitVec.ofNat 64 k = v; bv_omega

private theorem bv64_sub_add_one (a b c : BitVec 64) :
    a - (b + 1#64) + c = (a - b + c) - 1#64 := by bv_omega

private theorem bv64_self_sub_add_pred (p n : BitVec 64) (hn : 1 ≤ n.toNat) :
    p - p + (n - 1#64) = BitVec.ofNat 64 (n.toNat - 1) := by
  have h1 : p - p + (n - 1#64) = n - 1#64 := by bv_omega
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem bv8_zext32_sub_zero_iff (a b : BitVec 8) :
    a.zeroExtend 32 - b.zeroExtend 32 = 0#32 ↔ a = b := by bv_omega

private theorem extraStrcasecmp_frameSize_eq : extraStrcasecmp_hints.frameSize = 48 := by decide
private theorem extraStrcasecmpL_frameSize_eq : extraStrcasecmpL_hints.frameSize = 0 := by decide
private theorem extraStrncasecmp_frameSize_eq : extraStrncasecmp_hints.frameSize = 64 := by decide
private theorem extraStrncasecmpL_frameSize_eq : extraStrncasecmpL_hints.frameSize = 0 := by decide
private theorem extraStrcpy_frameSize_eq : extraStrcpy_hints.frameSize = 32 := by decide
private theorem extraStrncpy_frameSize_eq : extraStrncpy_hints.frameSize = 32 := by decide

private theorem extraStrcpy_cc0 :
    extraStrcpy_ccTable.lookup 0 = some (aapcs64CallConv 2 1 0 0 false) := by decide
private theorem extraStrcpy_cc1 :
    extraStrcpy_ccTable.lookup 1 = some (aapcs64CallConv 2 1 0 0 false) := by decide
private theorem extraStrcpy_cc_eq : extraStrcpy_cc = aapcs64CallConv 2 1 0 0 false := by decide

private theorem extraStrncpy_cc0 :
    extraStrncpy_ccTable.lookup 0 = some (aapcs64CallConv 3 1 0 0 false) := by decide
private theorem extraStrncpy_cc1 :
    extraStrncpy_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := by decide
private theorem extraStrncpy_cc_eq : extraStrncpy_cc = aapcs64CallConv 3 1 0 0 false := by decide

private theorem extraStrcasecmpL_cc0 :
    extraStrcasecmpL_ccTable.lookup 0 = some (aapcs64CallConv 3 1 0 0 false) := by decide
private theorem extraStrcasecmpL_cc1 :
    extraStrcasecmpL_ccTable.lookup 1 = some (aapcs64CallConv 2 1 0 0 false) := by decide
private theorem extraStrcasecmpL_cc_eq : extraStrcasecmpL_cc = aapcs64CallConv 3 1 0 0 false := by decide

private theorem extraStrncasecmpL_cc0 :
    extraStrncasecmpL_ccTable.lookup 0 = some (aapcs64CallConv 4 1 0 0 false) := by decide
private theorem extraStrncasecmpL_cc1 :
    extraStrncasecmpL_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := by decide
private theorem extraStrncasecmpL_cc_eq : extraStrncasecmpL_cc = aapcs64CallConv 4 1 0 0 false := by decide

private theorem extraStrcasecmp_cc0 :
    extraStrcasecmp_ccTable.lookup 0 = some (aapcs64CallConv 2 1 0 0 false) := by decide
private theorem extraStrcasecmp_cc1 :
    extraStrcasecmp_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide
private theorem extraStrcasecmp_cc_eq : extraStrcasecmp_cc = aapcs64CallConv 2 1 0 0 false := by decide

private theorem extraStrncasecmp_cc0 :
    extraStrncasecmp_ccTable.lookup 0 = some (aapcs64CallConv 3 1 0 0 false) := by decide
private theorem extraStrncasecmp_cc1 :
    extraStrncasecmp_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide
private theorem extraStrncasecmp_cc_eq : extraStrncasecmp_cc = aapcs64CallConv 3 1 0 0 false := by decide

/-! ### 2a. `strcpy` & `strncpy` Generic Wrapper Proofs (9 insns each) -/

/-- Generic V5 wrapper proof for `strcpyCanonAtom`: saves `x0`, calls `__stpcpy(x0, x1)`,
    and returns `x0`, adding `32` bytes of stack headroom. -/
public theorem strcpy_generic_canon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded strcpyCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded strcpyCanonAtom pl)
    {calleeSpec : AbiSpec} {pre post : BitVec 64 → BitVec 64 → SepProp}
    (hCalleePre : ∀ rb : MachineRegs, pre rb.x0 rb.x1 ⊢ calleeSpec.pre rb)
    (hCalleePost : ∀ rb rb' : MachineRegs, calleeSpec.post rb rb' ⊢ post rb.x0 rb.x1)
    (hStpcpy : AbiCallOk onExit (pl.symAddr "__stpcpy") ctx calleeSpec) :
    AbiCallOk onExit (pl.atomAddr strcpyCanonAtom.id) ctx
      { stackNeed := 32 + calleeSpec.stackNeed
        pre := fun rb => pre rb.x0 rb.x1
        post := fun rb rb' => ⌜rb'.x0 = rb.x0⌝ ∗ post rb.x0 rb.x1 } := by
  let symSelf : SymId := 100
  let symAddr : SymId → BitVec 64 := fun s =>
    if s = symSelf then pl.atomAddr strcpyCanonAtom.id else pl.symAddr "__stpcpy"
  let stackOf : SymId → Nat := fun s =>
    if s = symSelf then 32 + calleeSpec.stackNeed else calleeSpec.stackNeed
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with | [a, b] => pre a b | _ => ⌜False⌝
  let postCalleeFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs _ =>
    match xs with | [a, b] => post a b | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs =>
    match xs, rs with | [a, b], [r] => ⌜r = a⌝ ∗ post a b | _, _ => ⌜False⌝
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr extraStrcpy_ccTable).withCall 0 1
      (mkV4GprSpec 1 2 1 preFn postCalleeFn)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (abiSpec := calleeSpec)
      (arm64ExtSound_empty symAddr extraStrcpy_ccTable stackOf)
      extraStrcpy_cc1 (by simp [stackOf, symSelf])
      (fun rb => by simpa [preFn, aapcs64GprVals] using hCalleePre rb)
      (fun rb rb' => by simpa [postCalleeFn, aapcs64GprVals] using hCalleePost rb rb')
      (by simpa [Arm64EnvCtx.empty, symAddr, symSelf] using hStpcpy)
  let mf : MidFn :=
    { fn := extraStrcpy_l2, cc := 0,
      abPred := FrameChunksAbLayout extraStrcpy_hints.frameSize extraStrcpy_hints.chunks }
  let P : MidProg := MidProg.add MidProg.empty symSelf mf
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) extraStrcpy_cc0 ?_
    intro envCtx hSym _ hConv hCalls
    have hLower := extraStrcpy_lowerSoundWith onExit pl ctx envCtx
      calleeSpec.stackNeed (fun _ => calleeSpec.stackNeed) hCode hVen
      (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig sp hMem hLk hSig hCall => by
        simp only [extraStrcpy_hints, List.mem_singleton] at hMem; subst hMem
        refine ⟨rfl, ?_⟩
        have hAddr : pl.resolveTarget (TargetRef.sym "__stpcpy" false) 0 = ext.symAddr 0 := by
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ext,
            ProofLib.Arm64.V4.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr, symSelf]
        rw [hAddr]
        exact hCalls 0 1 calleeCc sig sp hLk hSig hCall)
    change Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr strcpyCanonAtom.id) ctx envCtx
      (aapcs64CallConv 2 1 0 0 false) (32 + calleeSpec.stackNeed) .sysv
      (FrameChunksAbLayout extraStrcpy_hints.frameSize extraStrcpy_hints.chunks) extraStrcpy_l2
    rw [← extraStrcpy_cc_eq, ← extraStrcpy_frameSize_eq]
    exact hLower
  exact abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := symSelf) (ccId := 0)
    (nArgs := 2) (nRets := 1) hLinked extraStrcpy_cc0 (by simp [stackOf, symSelf])
    preFn postFn
    (fun rb => by simp [preFn, aapcs64GprVals]; exact Entails.refl _)
    (fun rb rb' => by simp [postFn, aapcs64GprVals]; exact Entails.refl _)
    (fun xs hLen => by
      rcases xs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hLen
      refine Entails.trans (sepConj_elim_right _ _) ?_
      dsimp only [preFn, postFn, List.map]
      prog_inline
      intro ab _
      prog_steps_block
      prog_ext_call! => r0
      prog_steps_block
      dsimp only [matchGprList]
      exact pure_sepConj_intro_left rfl (sepConj_elim_left _ _))

/-- Generic V5 wrapper proof for `strncpyCanonAtom`: saves `x0`, calls `__stpncpy(x0, x1, x2)`,
    and returns `x0`, adding `32` bytes of stack headroom. -/
public theorem strncpy_generic_canon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded strncpyCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded strncpyCanonAtom pl)
    {calleeSpec : AbiSpec} {pre post : BitVec 64 → BitVec 64 → BitVec 64 → SepProp}
    (hCalleePre : ∀ rb : MachineRegs, pre rb.x0 rb.x1 rb.x2 ⊢ calleeSpec.pre rb)
    (hCalleePost : ∀ rb rb' : MachineRegs, calleeSpec.post rb rb' ⊢ post rb.x0 rb.x1 rb.x2)
    (hStpncpy : AbiCallOk onExit (pl.symAddr "__stpncpy") ctx calleeSpec) :
    AbiCallOk onExit (pl.atomAddr strncpyCanonAtom.id) ctx
      { stackNeed := 32 + calleeSpec.stackNeed
        pre := fun rb => pre rb.x0 rb.x1 rb.x2
        post := fun rb rb' => ⌜rb'.x0 = rb.x0⌝ ∗ post rb.x0 rb.x1 rb.x2 } := by
  let symSelf : SymId := 100
  let symAddr : SymId → BitVec 64 := fun s =>
    if s = symSelf then pl.atomAddr strncpyCanonAtom.id else pl.symAddr "__stpncpy"
  let stackOf : SymId → Nat := fun s =>
    if s = symSelf then 32 + calleeSpec.stackNeed else calleeSpec.stackNeed
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with | [a, b, c] => pre a b c | _ => ⌜False⌝
  let postCalleeFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs _ =>
    match xs with | [a, b, c] => post a b c | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs =>
    match xs, rs with | [a, b, c], [r] => ⌜r = a⌝ ∗ post a b c | _, _ => ⌜False⌝
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr extraStrncpy_ccTable).withCall 0 1
      (mkV4GprSpec 1 3 1 preFn postCalleeFn)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (abiSpec := calleeSpec)
      (arm64ExtSound_empty symAddr extraStrncpy_ccTable stackOf)
      extraStrncpy_cc1 (by simp [stackOf, symSelf])
      (fun rb => by simpa [preFn, aapcs64GprVals] using hCalleePre rb)
      (fun rb rb' => by simpa [postCalleeFn, aapcs64GprVals] using hCalleePost rb rb')
      (by simpa [Arm64EnvCtx.empty, symAddr, symSelf] using hStpncpy)
  let mf : MidFn :=
    { fn := extraStrncpy_l2, cc := 0,
      abPred := FrameChunksAbLayout extraStrncpy_hints.frameSize extraStrncpy_hints.chunks }
  let P : MidProg := MidProg.add MidProg.empty symSelf mf
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) extraStrncpy_cc0 ?_
    intro envCtx hSym _ hConv hCalls
    have hLower := extraStrncpy_lowerSoundWith onExit pl ctx envCtx
      calleeSpec.stackNeed (fun _ => calleeSpec.stackNeed) hCode hVen
      (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig sp hMem hLk hSig hCall => by
        simp only [extraStrncpy_hints, List.mem_singleton] at hMem; subst hMem
        refine ⟨rfl, ?_⟩
        have hAddr : pl.resolveTarget (TargetRef.sym "__stpncpy" false) 0 = ext.symAddr 0 := by
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ext,
            ProofLib.Arm64.V4.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr, symSelf]
        rw [hAddr]
        exact hCalls 0 1 calleeCc sig sp hLk hSig hCall)
    change Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr strncpyCanonAtom.id) ctx envCtx
      (aapcs64CallConv 3 1 0 0 false) (32 + calleeSpec.stackNeed) .sysv
      (FrameChunksAbLayout extraStrncpy_hints.frameSize extraStrncpy_hints.chunks) extraStrncpy_l2
    rw [← extraStrncpy_cc_eq, ← extraStrncpy_frameSize_eq]
    exact hLower
  exact abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := symSelf) (ccId := 0)
    (nArgs := 3) (nRets := 1) hLinked extraStrncpy_cc0 (by simp [stackOf, symSelf])
    preFn postFn
    (fun rb => by simp [preFn, aapcs64GprVals]; exact Entails.refl _)
    (fun rb rb' => by simp [postFn, aapcs64GprVals]; exact Entails.refl _)
    (fun xs hLen => by
      rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hLen
      refine Entails.trans (sepConj_elim_right _ _) ?_
      dsimp only [preFn, postFn, List.map]
      prog_inline
      intro ab _
      prog_steps_block
      prog_ext_call! => r0
      prog_steps_block
      dsimp only [matchGprList]
      exact pure_sepConj_intro_left rfl (sepConj_elim_left _ _))

/-! ### 2b. `__strcasecmp_l` & `__strncasecmp_l` Tail-Call Wrappers (1 insn each) -/

/-- Generic V5 wrapper proof for `strcasecmpLCanonAtom` (`b strcasecmp`, ignoring `x2`). -/
public theorem strcasecmpL_generic_canon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded strcasecmpLCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded strcasecmpLCanonAtom pl)
    {calleeSpec : AbiSpec} {pre : BitVec 64 → BitVec 64 → SepProp}
    {post : BitVec 64 → BitVec 64 → BitVec 64 → SepProp}
    (hCalleePre : ∀ rb : MachineRegs, pre rb.x0 rb.x1 ⊢ calleeSpec.pre rb)
    (hCalleePost : ∀ rb rb' : MachineRegs, calleeSpec.post rb rb' ⊢ post rb.x0 rb.x1 rb'.x0)
    (hCallee : AbiCallOk onExit (pl.symAddr "strcasecmp") ctx calleeSpec) :
    AbiCallOk onExit (pl.atomAddr strcasecmpLCanonAtom.id) ctx
      { stackNeed := calleeSpec.stackNeed
        pre := fun rb => pre rb.x0 rb.x1
        post := fun rb rb' => post rb.x0 rb.x1 rb'.x0 } := by
  let symSelf : SymId := 100
  let symAddr : SymId → BitVec 64 := fun s =>
    if s = symSelf then pl.atomAddr strcasecmpLCanonAtom.id else pl.symAddr "strcasecmp"
  let stackOf : SymId → Nat := fun _ => calleeSpec.stackNeed
  let preCalleeFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with | [a, b] => pre a b | _ => ⌜False⌝
  let postCalleeFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs =>
    match xs, rs with | [a, b], [r] => post a b r | _, _ => ⌜False⌝
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with | [a, b, _] => pre a b | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs =>
    match xs, rs with | [a, b, _], [r] => post a b r | _, _ => ⌜False⌝
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr extraStrcasecmpL_ccTable).withCall 0 1
      (mkV4GprSpec 1 2 1 preCalleeFn postCalleeFn)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (abiSpec := calleeSpec)
      (arm64ExtSound_empty symAddr extraStrcasecmpL_ccTable stackOf)
      extraStrcasecmpL_cc1 (by simp [stackOf])
      (fun rb => by simpa [preCalleeFn, aapcs64GprVals] using hCalleePre rb)
      (fun rb rb' => by simpa [postCalleeFn, aapcs64GprVals] using hCalleePost rb rb')
      (by simpa [Arm64EnvCtx.empty, symAddr, symSelf] using hCallee)
  let mf : MidFn :=
    { fn := extraStrcasecmpL_l2, cc := 0,
      abPred := FrameChunksAbLayout extraStrcasecmpL_hints.frameSize extraStrcasecmpL_hints.chunks }
  let P : MidProg := MidProg.add MidProg.empty symSelf mf
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) extraStrcasecmpL_cc0 ?_
    intro envCtx hSym _ hConv hCalls
    have hLower := extraStrcasecmpL_lowerSoundWith onExit pl ctx envCtx
      calleeSpec.stackNeed (fun _ => calleeSpec.stackNeed) hCode hVen
      (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig sp hMem hLk hSig hCall => by
        simp only [extraStrcasecmpL_hints, List.mem_singleton] at hMem; subst hMem
        refine ⟨rfl, ?_⟩
        have hAddr : pl.resolveTarget (TargetRef.sym "strcasecmp" false) 0 = ext.symAddr 0 := by
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ext,
            ProofLib.Arm64.V4.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr, symSelf]
        rw [hAddr]
        exact hCalls 0 1 calleeCc sig sp hLk hSig hCall)
    change Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr strcasecmpLCanonAtom.id) ctx envCtx
      (aapcs64CallConv 3 1 0 0 false) calleeSpec.stackNeed .sysv
      (FrameChunksAbLayout extraStrcasecmpL_hints.frameSize extraStrcasecmpL_hints.chunks) extraStrcasecmpL_l2
    rw [← extraStrcasecmpL_cc_eq, ← Nat.zero_add calleeSpec.stackNeed, ← extraStrcasecmpL_frameSize_eq]
    exact hLower
  exact abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := symSelf) (ccId := 0)
    (nArgs := 3) (nRets := 1) hLinked extraStrcasecmpL_cc0 (by simp [stackOf])
    preFn postFn
    (fun rb => by simp [preFn, aapcs64GprVals]; exact Entails.refl _)
    (fun rb rb' => by simp [postFn, aapcs64GprVals]; exact Entails.refl _)
    (fun xs hLen => by
      rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hLen
      refine Entails.trans (sepConj_elim_right _ _) ?_
      dsimp only [preFn, postFn, List.map]
      prog_inline
      intro ab _
      prog_steps_block
      prog_ext_call! => r0
      dsimp only [matchGprList]
      exact sepConj_elim_left _ _)

/-- Generic V5 wrapper proof for `strncasecmpLCanonAtom` (`b strncasecmp`, ignoring `x3`). -/
public theorem strncasecmpL_generic_canon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded strncasecmpLCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded strncasecmpLCanonAtom pl)
    {calleeSpec : AbiSpec} {pre : BitVec 64 → BitVec 64 → BitVec 64 → SepProp}
    {post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp}
    (hCalleePre : ∀ rb : MachineRegs, pre rb.x0 rb.x1 rb.x2 ⊢ calleeSpec.pre rb)
    (hCalleePost : ∀ rb rb' : MachineRegs, calleeSpec.post rb rb' ⊢ post rb.x0 rb.x1 rb.x2 rb'.x0)
    (hCallee : AbiCallOk onExit (pl.symAddr "strncasecmp") ctx calleeSpec) :
    AbiCallOk onExit (pl.atomAddr strncasecmpLCanonAtom.id) ctx
      { stackNeed := calleeSpec.stackNeed
        pre := fun rb => pre rb.x0 rb.x1 rb.x2
        post := fun rb rb' => post rb.x0 rb.x1 rb.x2 rb'.x0 } := by
  let symSelf : SymId := 100
  let symAddr : SymId → BitVec 64 := fun s =>
    if s = symSelf then pl.atomAddr strncasecmpLCanonAtom.id else pl.symAddr "strncasecmp"
  let stackOf : SymId → Nat := fun _ => calleeSpec.stackNeed
  let preCalleeFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with | [a, b, c] => pre a b c | _ => ⌜False⌝
  let postCalleeFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs =>
    match xs, rs with | [a, b, c], [r] => post a b c r | _, _ => ⌜False⌝
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with | [a, b, c, _] => pre a b c | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs =>
    match xs, rs with | [a, b, c, _], [r] => post a b c r | _, _ => ⌜False⌝
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr extraStrncasecmpL_ccTable).withCall 0 1
      (mkV4GprSpec 1 3 1 preCalleeFn postCalleeFn)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (abiSpec := calleeSpec)
      (arm64ExtSound_empty symAddr extraStrncasecmpL_ccTable stackOf)
      extraStrncasecmpL_cc1 (by simp [stackOf])
      (fun rb => by simpa [preCalleeFn, aapcs64GprVals] using hCalleePre rb)
      (fun rb rb' => by simpa [postCalleeFn, aapcs64GprVals] using hCalleePost rb rb')
      (by simpa [Arm64EnvCtx.empty, symAddr, symSelf] using hCallee)
  let mf : MidFn :=
    { fn := extraStrncasecmpL_l2, cc := 0,
      abPred := FrameChunksAbLayout extraStrncasecmpL_hints.frameSize extraStrncasecmpL_hints.chunks }
  let P : MidProg := MidProg.add MidProg.empty symSelf mf
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) extraStrncasecmpL_cc0 ?_
    intro envCtx hSym _ hConv hCalls
    have hLower := extraStrncasecmpL_lowerSoundWith onExit pl ctx envCtx
      calleeSpec.stackNeed (fun _ => calleeSpec.stackNeed) hCode hVen
      (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig sp hMem hLk hSig hCall => by
        simp only [extraStrncasecmpL_hints, List.mem_singleton] at hMem; subst hMem
        refine ⟨rfl, ?_⟩
        have hAddr : pl.resolveTarget (TargetRef.sym "strncasecmp" false) 0 = ext.symAddr 0 := by
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ext,
            ProofLib.Arm64.V4.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr, symSelf]
        rw [hAddr]
        exact hCalls 0 1 calleeCc sig sp hLk hSig hCall)
    change Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr strncasecmpLCanonAtom.id) ctx envCtx
      (aapcs64CallConv 4 1 0 0 false) calleeSpec.stackNeed .sysv
      (FrameChunksAbLayout extraStrncasecmpL_hints.frameSize extraStrncasecmpL_hints.chunks) extraStrncasecmpL_l2
    rw [← extraStrncasecmpL_cc_eq, ← Nat.zero_add calleeSpec.stackNeed, ← extraStrncasecmpL_frameSize_eq]
    exact hLower
  exact abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := symSelf) (ccId := 0)
    (nArgs := 4) (nRets := 1) hLinked extraStrncasecmpL_cc0 (by simp [stackOf])
    preFn postFn
    (fun rb => by simp [preFn, aapcs64GprVals]; exact Entails.refl _)
    (fun rb rb' => by simp [postFn, aapcs64GprVals]; exact Entails.refl _)
    (fun xs hLen => by
      rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at hLen
      refine Entails.trans (sepConj_elim_right _ _) ?_
      dsimp only [preFn, postFn, List.map]
      prog_inline
      intro ab _
      prog_steps_block
      prog_ext_call! => r0
      dsimp only [matchGprList]
      exact sepConj_elim_left _ _)

/-! ### 2c. `strcasecmp` & `strncasecmp` Proofs (V5 `MidProg` Loops) -/

/-- Canonical V5 proof for `strcasecmpCanonAtom` parameterized by `tolowerCalleeSpec`. -/
public theorem strcasecmp_canon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded strcasecmpCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded strcasecmpCanonAtom pl)
    (s1 s2 : List (BitVec 8)) (dq1 dq2 : Dfrac) (tolowerStack : Nat := 0)
    (hTolower : AbiCallOk onExit (pl.symAddr "tolower") ctx (tolowerCalleeSpec tolowerStack)) :
    AbiCallOk onExit (pl.atomAddr strcasecmpCanonAtom.id) ctx
      (strcasecmpSpec s1 s2 dq1 dq2 tolowerStack) := by
  let symSelf : SymId := 100
  let symAddr : SymId → BitVec 64 := fun s =>
    if s = symSelf then pl.atomAddr strcasecmpCanonAtom.id else pl.symAddr "tolower"
  let stackOf : SymId → Nat := fun s =>
    if s = symSelf then 48 + tolowerStack else tolowerStack
  let preTolower : List (BitVec 64) → SepProp := fun _ => emp
  let postTolower : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs =>
    match xs, rs with
    | [c], [r] => ⌜r.truncate 32 = asciiToLower32 (c.truncate 32)⌝
    | _, _ => ⌜False⌝
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr extraStrcasecmp_ccTable).withCall 0 1
      (mkV4GprSpec 1 1 1 preTolower postTolower)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (abiSpec := tolowerCalleeSpec tolowerStack)
      (arm64ExtSound_empty symAddr extraStrcasecmp_ccTable stackOf)
      extraStrcasecmp_cc1 (by simp [stackOf, symSelf, tolowerCalleeSpec])
      (fun _ => Entails.refl _)
      (fun rb rb' => by simp [postTolower, aapcs64GprVals, tolowerCalleeSpec]; exact Entails.refl _)
      (by simpa [Arm64EnvCtx.empty, symAddr, symSelf] using hTolower)
  let mf : MidFn :=
    { fn := extraStrcasecmp_l2, cc := 0,
      abPred := FrameChunksAbLayout extraStrcasecmp_hints.frameSize extraStrcasecmp_hints.chunks }
  let P : MidProg := MidProg.add MidProg.empty symSelf mf
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) extraStrcasecmp_cc0 ?_
    intro envCtx hSym _ hConv hCalls
    have hLower := extraStrcasecmp_lowerSoundWith onExit pl ctx envCtx
      tolowerStack (fun _ => tolowerStack) hCode hVen
      (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig sp hMem hLk hSig hCall => by
        simp only [extraStrcasecmp_hints, List.mem_singleton] at hMem; subst hMem
        refine ⟨rfl, ?_⟩
        have hAddr : pl.resolveTarget (TargetRef.sym "tolower" false) 0 = ext.symAddr 0 := by
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ext,
            ProofLib.Arm64.V4.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr, symSelf]
        rw [hAddr]
        exact hCalls 0 1 calleeCc sig sp hLk hSig hCall)
    change Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr strcasecmpCanonAtom.id) ctx envCtx
      (aapcs64CallConv 2 1 0 0 false) (48 + tolowerStack) .sysv
      (FrameChunksAbLayout extraStrcasecmp_hints.frameSize extraStrcasecmp_hints.chunks) extraStrcasecmp_l2
    rw [← extraStrcasecmp_cc_eq, ← extraStrcasecmp_frameSize_eq]
    exact hLower
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [p1, p2] =>
        ⌜0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧
          p1.toNat + s1.length + 1 ≤ 2 ^ 64 ∧ p2.toNat + s2.length + 1 ≤ 2 ^ 64⌝ ∗
        ptsTo p1 dq1 (s1 ++ [0#8]) ∗ ptsTo p2 dq2 (s2 ++ [0#8])
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs =>
    match xs, rs with
    | [p1, p2], [r] =>
        ⌜r.truncate 32 = cStrcasecmp s1 s2⌝ ∗
        ptsTo p1 dq1 (s1 ++ [0#8]) ∗ ptsTo p2 dq2 (s2 ++ [0#8])
    | _, _ => ⌜False⌝
  exact abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := symSelf) (ccId := 0)
    (nArgs := 2) (nRets := 1) hLinked extraStrcasecmp_cc0 (by simp [stackOf, symSelf, strcasecmpSpec])
    preFn postFn
    (fun rb => by simp [preFn, aapcs64GprVals, strcasecmpSpec]; exact Entails.refl _)
    (fun rb rb' => by simp [postFn, aapcs64GprVals, strcasecmpSpec]; exact Entails.refl _)
    (fun xs hLen => by
      rcases xs with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩ <;> simp at hLen
      refine Entails.trans (sepConj_elim_right _ _) ?_
      dsimp only [preFn, postFn, List.map]
      refine pure_sepConj_elim_left fun ⟨hNo1, hNo2, hB1, hB2⟩ => ?_
      prog_inline
      intro ab _
      prog_steps_block
      have hExit : ∀ (a b : BitVec 8) (q2 : BitVec 64) (G : SepProp),
          ((G ∗ ptsTo q2 dq2 [b]) ⊢
            (ptsTo p1 dq1 (s1 ++ [0#8]) ∗ ptsTo p2 dq2 (s2 ++ [0#8]))) →
          ((asciiLower a).zeroExtend 32 - (asciiLower b).zeroExtend 32 = cStrcasecmp s1 s2) →
          (G ∗ ptsTo q2 dq2 [b]) ⊢
          wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
            .erased ext { tlsBase := 0#64 } extraStrcasecmp_l2 ab
            (fun rets => matchGprList 1 rets (postFn [p1, p2]))
            (fun rets => matchGprList 1 rets (postFn [p1, p2]))
            (fun o _ => onExit o) 7 [.int .w64 q2, .int .w64 (a.zeroExtend 64)] := by
        intro a b q2 G hG hVal
        prog_steps_block
        prog_ext_call! => r1
        refine pure_sepConj_elim_left fun hr1 => ?_
        prog_steps_block
        prog_ext_call! => r2
        refine pure_sepConj_elim_left fun hr2 => ?_
        prog_steps_block
        dsimp only [matchGprList]
        refine pure_sepConj_intro_left ?_ (Entails.trans (by sep_perm) hG)
        have h1 : r1.truncate 32 = (asciiLower a).zeroExtend 32 := by
          rw [hr1, bv8_trunc32_zext64, bv32_trunc32_zext64]; exact asciiToLower32_zext8 a
        have h2 : r2.truncate 32 = (asciiLower b).zeroExtend 32 := by
          rw [hr2, bv8_trunc32_zext64]; exact asciiToLower32_zext8 b
        simpa [bv32_trunc32_zext64, h1, h2] using hVal
      have hLoop : ∀ (r1 r2 : List (BitVec 8)) (q1 q2 : BitVec 64) (F : SepProp),
          0#8 ∉ r1 → 0#8 ∉ r2 →
          q1.toNat + r1.length + 1 ≤ 2 ^ 64 → q2.toNat + r2.length + 1 ≤ 2 ^ 64 →
          cStrcasecmp r1 r2 = cStrcasecmp s1 s2 →
          ((F ∗ ptsTo q1 dq1 (r1 ++ [0#8]) ∗ ptsTo q2 dq2 (r2 ++ [0#8])) ⊢
            (ptsTo p1 dq1 (s1 ++ [0#8]) ∗ ptsTo p2 dq2 (s2 ++ [0#8]))) →
          (F ∗ ptsTo q1 dq1 (r1 ++ [0#8]) ∗ ptsTo q2 dq2 (r2 ++ [0#8])) ⊢
          wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
            .erased ext { tlsBase := 0#64 } extraStrcasecmp_l2 ab
            (fun rets => matchGprList 1 rets (postFn [p1, p2]))
            (fun rets => matchGprList 1 rets (postFn [p1, p2]))
            (fun o _ => onExit o) 2 [.int .w64 q2, .int .w64 q1] := by
        intro r1
        induction r1 with
        | nil =>
          intro r2 q1 q2 F _ hNr2 hQ1 hQ2 hCmp hRecomb
          cases r2 with
          | nil =>
            dsimp only [List.nil_append]
            prog_steps_block
            simp only [List.getElem_singleton]
            change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 7 [.int .w64 q2, .int .w64 ((0#8 : BitVec 8).zeroExtend 64)]
            refine Entails.trans (by sep_perm)
              (hExit 0#8 0#8 q2 (F ∗ ptsTo q1 dq1 [0#8])
                (Entails.trans (by sep_perm) (by simpa using hRecomb)) ?_)
            simpa [cStrcasecmp, asciiLower_zero] using hCmp
          | cons b ys =>
            have hSplit2 : ptsTo q2 dq2 ((b :: ys) ++ [0#8]) =
                (ptsTo q2 dq2 [b] ∗ ptsTo (q2 + 1#64) dq2 (ys ++ [0#8])) := by
              simpa [List.cons_append] using (ptsTo_cons_split (addr := q2) (dq := dq2) (b := b)
                (bs := ys ++ [0#8]) (by simp at hQ2 ⊢; omega))
            rw [hSplit2]
            dsimp only [List.nil_append]
            prog_steps_block
            simp only [List.getElem_singleton]
            change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 7 [.int .w64 q2, .int .w64 ((0#8 : BitVec 8).zeroExtend 64)]
            refine Entails.trans (by sep_perm)
              (hExit 0#8 b q2 (F ∗ ptsTo q1 dq1 [0#8] ∗ ptsTo (q2 + 1#64) dq2 (ys ++ [0#8]))
                (Entails.trans (by rw [hSplit2]; dsimp only [List.nil_append]; sep_perm) hRecomb) ?_)
            simpa [cStrcasecmp, asciiLower_zero] using hCmp
        | cons a xs ih =>
          intro r2 q1 q2 F hNr1 hNr2 hQ1 hQ2 hCmp hRecomb
          have ha : a ≠ 0#8 := fun h => hNr1 (by simp [h])
          have ha32 : (a.zeroExtend 32 == 0#32) = false := by
            rw [beq_eq_false_iff_ne]; intro h; exact ha (bv8_zext32_inj h)
          have hSplit1 : ptsTo q1 dq1 ((a :: xs) ++ [0#8]) =
              (ptsTo q1 dq1 [a] ∗ ptsTo (q1 + 1#64) dq1 (xs ++ [0#8])) := by
            simpa [List.cons_append] using (ptsTo_cons_split (addr := q1) (dq := dq1) (b := a)
              (bs := xs ++ [0#8]) (by simp at hQ1 ⊢; omega))
          cases r2 with
          | nil =>
            rw [hSplit1]
            dsimp only [List.nil_append]
            prog_steps_block
            simp only [ha32, Bool.false_eq_true, ↓reduceIte]
            prog_steps_block
            simp only [List.getElem_singleton]
            change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 7 [.int .w64 q2, .int .w64 (a.zeroExtend 64)]
            refine Entails.trans (by sep_perm)
              (hExit a 0#8 q2 (F ∗ ptsTo q1 dq1 [a] ∗ ptsTo (q1 + 1#64) dq1 (xs ++ [0#8]))
                (Entails.trans (by rw [hSplit1]; dsimp only [List.nil_append]; sep_perm) hRecomb) ?_)
            simpa [cStrcasecmp, asciiLower_zero] using hCmp
          | cons b ys =>
            have hb : b ≠ 0#8 := fun h => hNr2 (by simp [h])
            have hb32 : (b.zeroExtend 32 == 0#32) = false := by
              rw [beq_eq_false_iff_ne]; intro h; exact hb (bv8_zext32_inj h)
            have hSplit2 : ptsTo q2 dq2 ((b :: ys) ++ [0#8]) =
                (ptsTo q2 dq2 [b] ∗ ptsTo (q2 + 1#64) dq2 (ys ++ [0#8])) := by
              simpa [List.cons_append] using (ptsTo_cons_split (addr := q2) (dq := dq2) (b := b)
                (bs := ys ++ [0#8]) (by simp at hQ2 ⊢; omega))
            rw [hSplit1, hSplit2]
            prog_steps_block
            simp only [ha32, Bool.false_eq_true, ↓reduceIte]
            prog_steps_block
            simp only [hb32, Bool.false_eq_true, ↓reduceIte]
            prog_steps_block
            have hxs : 0#8 ∉ xs := fun h => hNr1 (by simp [h])
            have hys : 0#8 ∉ ys := fun h => hNr2 (by simp [h])
            have hQ1' : (q1 + 1#64).toNat + xs.length + 1 ≤ 2 ^ 64 := by
              simp only [List.length_cons] at hQ1
              rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
            have hQ2' : (q2 + 1#64).toNat + ys.length + 1 ≤ 2 ^ 64 := by
              simp only [List.length_cons] at hQ2
              rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
            have hRecombNext :
                ((F ∗ ptsTo q1 dq1 [a] ∗ ptsTo q2 dq2 [b]) ∗
                  ptsTo (q1 + 1#64) dq1 (xs ++ [0#8]) ∗ ptsTo (q2 + 1#64) dq2 (ys ++ [0#8])) ⊢
                (ptsTo p1 dq1 (s1 ++ [0#8]) ∗ ptsTo p2 dq2 (s2 ++ [0#8])) := by
              refine Entails.trans ?_ hRecomb
              rw [hSplit1, hSplit2]; sep_perm
            by_cases hab : a = b
            · subst hab
              simp only [bv8_trunc32_zext64, beq_self_eq_true, ↓reduceIte]
              prog_steps_block
              have hCmp' : cStrcasecmp xs ys = cStrcasecmp s1 s2 := by
                simpa [cStrcasecmp] using hCmp
              exact Entails.trans (by sep_perm)
                (ih ys (q1 + 1#64) (q2 + 1#64) (F ∗ ptsTo q1 dq1 [a] ∗ ptsTo q2 dq2 [a])
                  hxs hys hQ1' hQ2' hCmp' hRecombNext)
            · have hNe32 : (a.zeroExtend 32 == b.zeroExtend 32) = false := by
                rw [beq_eq_false_iff_ne]; intro h; exact hab (bv8_zext32_inj h)
              simp only [bv8_trunc32_zext64, hNe32, Bool.false_eq_true, ↓reduceIte]
              prog_steps_block
              prog_ext_call! => la
              refine pure_sepConj_elim_left fun hla => ?_
              prog_steps_block
              prog_ext_call! => lb
              refine pure_sepConj_elim_left fun hlb => ?_
              prog_steps_block
              have hla' : la.truncate 32 = (asciiLower a).zeroExtend 32 := by
                rw [hla, bv32_trunc32_zext64]; exact asciiToLower32_zext8 a
              have hlb' : lb.truncate 32 = (asciiLower b).zeroExtend 32 := by
                rw [hlb, bv8_trunc32_zext64]; exact asciiToLower32_zext8 b
              by_cases hLow : asciiLower a = asciiLower b
              · have hEqLow : (la.truncate 32 == lb.truncate 32) = true := by
                  simp [hla', hlb', hLow]
                simp only [hEqLow, ↓reduceIte]
                prog_steps_block
                have hCmp' : cStrcasecmp xs ys = cStrcasecmp s1 s2 := by
                  simpa [cStrcasecmp, hLow] using hCmp
                exact Entails.trans (by sep_perm)
                  (ih ys (q1 + 1#64) (q2 + 1#64) (F ∗ ptsTo q1 dq1 [a] ∗ ptsTo q2 dq2 [b])
                    hxs hys hQ1' hQ2' hCmp' hRecombNext)
              · have hNeLow : (la.truncate 32 == lb.truncate 32) = false := by
                  rw [beq_eq_false_iff_ne, hla', hlb']; intro h; exact hLow (bv8_zext32_inj h)
                simp only [hNeLow, Bool.false_eq_true, ↓reduceIte]
                prog_steps_block
                have hCmp' : (asciiLower a).zeroExtend 32 - (asciiLower b).zeroExtend 32 =
                    cStrcasecmp s1 s2 := by
                  simpa [cStrcasecmp, hLow] using hCmp
                exact Entails.trans (by sep_perm)
                  (hExit a b q2
                    (F ∗ ptsTo q1 dq1 [a] ∗ ptsTo (q1 + 1#64) dq1 (xs ++ [0#8]) ∗
                      ptsTo (q2 + 1#64) dq2 (ys ++ [0#8]))
                    (Entails.trans (by rw [hSplit1, hSplit2]; sep_perm) hRecomb) hCmp')
      exact Entails.trans (by sep_perm)
        (hLoop s1 s2 p1 p2 emp hNo1 hNo2 hB1 hB2 rfl (sepConj_elim_right _ _)))

/-- Canonical V5 proof for `strncasecmpCanonAtom` parameterized by `tolowerCalleeSpec`. -/
public theorem strncasecmp_buf_canon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded strncasecmpCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded strncasecmpCanonAtom pl)
    (bs1 bs2 : List (BitVec 8)) (dq1 dq2 : Dfrac) (tolowerStack : Nat := 0)
    (hTolower : AbiCallOk onExit (pl.symAddr "tolower") ctx (tolowerCalleeSpec tolowerStack)) :
    AbiCallOk onExit (pl.atomAddr strncasecmpCanonAtom.id) ctx
      (strncasecmpBufSpec bs1 bs2 dq1 dq2 tolowerStack) := by
  let symSelf : SymId := 100
  let symAddr : SymId → BitVec 64 := fun s =>
    if s = symSelf then pl.atomAddr strncasecmpCanonAtom.id else pl.symAddr "tolower"
  let stackOf : SymId → Nat := fun s =>
    if s = symSelf then 64 + tolowerStack else tolowerStack
  let preTolower : List (BitVec 64) → SepProp := fun _ => emp
  let postTolower : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs =>
    match xs, rs with
    | [c], [r] => ⌜r.truncate 32 = asciiToLower32 (c.truncate 32)⌝
    | _, _ => ⌜False⌝
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr extraStrncasecmp_ccTable).withCall 0 1
      (mkV4GprSpec 1 1 1 preTolower postTolower)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (abiSpec := tolowerCalleeSpec tolowerStack)
      (arm64ExtSound_empty symAddr extraStrncasecmp_ccTable stackOf)
      extraStrncasecmp_cc1 (by simp [stackOf, symSelf, tolowerCalleeSpec])
      (fun _ => Entails.refl _)
      (fun rb rb' => by simp [postTolower, aapcs64GprVals, tolowerCalleeSpec]; exact Entails.refl _)
      (by simpa [Arm64EnvCtx.empty, symAddr, symSelf] using hTolower)
  let mf : MidFn :=
    { fn := extraStrncasecmp_l2, cc := 0,
      abPred := FrameChunksAbLayout extraStrncasecmp_hints.frameSize extraStrncasecmp_hints.chunks }
  let P : MidProg := MidProg.add MidProg.empty symSelf mf
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) extraStrncasecmp_cc0 ?_
    intro envCtx hSym _ hConv hCalls
    have hLower := extraStrncasecmp_lowerSoundWith onExit pl ctx envCtx
      tolowerStack (fun _ => tolowerStack) hCode hVen
      (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig sp hMem hLk hSig hCall => by
        simp only [extraStrncasecmp_hints, List.mem_singleton] at hMem; subst hMem
        refine ⟨rfl, ?_⟩
        have hAddr : pl.resolveTarget (TargetRef.sym "tolower" false) 0 = ext.symAddr 0 := by
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ext,
            ProofLib.Arm64.V4.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr, symSelf]
        rw [hAddr]
        exact hCalls 0 1 calleeCc sig sp hLk hSig hCall)
    change Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr strncasecmpCanonAtom.id) ctx envCtx
      (aapcs64CallConv 3 1 0 0 false) (64 + tolowerStack) .sysv
      (FrameChunksAbLayout extraStrncasecmp_hints.frameSize extraStrncasecmp_hints.chunks) extraStrncasecmp_l2
    rw [← extraStrncasecmp_cc_eq, ← extraStrncasecmp_frameSize_eq]
    exact hLower
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [p1, p2, n] =>
        ⌜strncpySrcOk bs1 n.toNat ∧ strncpySrcOk bs2 n.toNat ∧
          p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
        ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs =>
    match xs, rs with
    | [p1, p2, n], [r] =>
        ⌜r.truncate 32 = cStrncasecmpBuf bs1 bs2 n.toNat⌝ ∗
        ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2
    | _, _ => ⌜False⌝
  exact abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := symSelf) (ccId := 0)
    (nArgs := 3) (nRets := 1) hLinked extraStrncasecmp_cc0 (by simp [stackOf, symSelf, strncasecmpBufSpec])
    preFn postFn
    (fun rb => by simp [preFn, aapcs64GprVals, strncasecmpBufSpec]; exact Entails.refl _)
    (fun rb rb' => by simp [postFn, aapcs64GprVals, strncasecmpBufSpec]; exact Entails.refl _)
    (fun xs hLen => by
      rcases xs with _ | ⟨p1, _ | ⟨p2, _ | ⟨n, _ | _⟩⟩⟩ <;> simp at hLen
      refine Entails.trans (sepConj_elim_right _ _) ?_
      dsimp only [preFn, postFn, List.map]
      refine pure_sepConj_elim_left fun ⟨hOk1, hOk2, hB1, hB2⟩ => ?_
      prog_inline
      intro ab _
      prog_steps_block
      by_cases hn0 : n = 0#64
      · subst hn0
        simp only [beq_self_eq_true, ↓reduceIte]
        prog_steps_block
        dsimp only [matchGprList]
        exact pure_sepConj_intro_left (by simp [cStrncasecmpBuf]) (Entails.refl _)
      · have hnNe : (n == 0#64) = false := beq_false_of_ne hn0
        simp only [hnNe, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        have hnPos : 1 ≤ n.toNat := by
          have : n.toNat ≠ 0 := fun h => hn0 (BitVec.eq_of_toNat_eq (by simpa using h))
          omega
        have hExit : ∀ (a b : BitVec 8) (q2 : BitVec 64) (G : SepProp),
            ((G ∗ ptsTo q2 dq2 [b]) ⊢ (ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2)) →
            ((asciiLower a).zeroExtend 32 - (asciiLower b).zeroExtend 32 =
              cStrncasecmpBuf bs1 bs2 n.toNat) →
            (G ∗ ptsTo q2 dq2 [b]) ⊢
            wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
              .erased ext { tlsBase := 0#64 } extraStrncasecmp_l2 ab
              (fun rets => matchGprList 1 rets (postFn [p1, p2, n]))
              (fun rets => matchGprList 1 rets (postFn [p1, p2, n]))
              (fun o _ => onExit o) 8 [.int .w64 (a.zeroExtend 64), .int .w64 q2] := by
          intro a b q2 G hG hVal
          prog_steps_block
          prog_ext_call! => r1
          refine pure_sepConj_elim_left fun hr1 => ?_
          prog_steps_block
          prog_ext_call! => r2
          refine pure_sepConj_elim_left fun hr2 => ?_
          prog_steps_block
          dsimp only [matchGprList]
          refine pure_sepConj_intro_left ?_ (Entails.trans (by sep_perm) hG)
          have h1 : r1.truncate 32 = (asciiLower a).zeroExtend 32 := by
            rw [hr1, bv8_trunc32_zext64, bv32_trunc32_zext64]; exact asciiToLower32_zext8 a
          have h2 : r2.truncate 32 = (asciiLower b).zeroExtend 32 := by
            rw [hr2, bv8_trunc32_zext64]; exact asciiToLower32_zext8 b
          simpa [bv32_trunc32_zext64, h1, h2] using hVal
        have hLoop : ∀ (k : Nat) (r1 r2 : List (BitVec 8)) (q1 q2 : BitVec 64) (F : SepProp),
            strncpySrcOk r1 (k + 1) → strncpySrcOk r2 (k + 1) →
            q1.toNat + r1.length ≤ 2 ^ 64 → q2.toNat + r2.length ≤ 2 ^ 64 →
            p1 - q1 + (n - 1#64) = BitVec.ofNat 64 k →
            k < 2 ^ 64 →
            cStrncasecmpBuf r1 r2 (k + 1) = cStrncasecmpBuf bs1 bs2 n.toNat →
            ((F ∗ ptsTo q1 dq1 r1 ∗ ptsTo q2 dq2 r2) ⊢ (ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2)) →
            (F ∗ ptsTo q1 dq1 r1 ∗ ptsTo q2 dq2 r2) ⊢
            wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
              .erased ext { tlsBase := 0#64 } extraStrncasecmp_l2 ab
              (fun rets => matchGprList 1 rets (postFn [p1, p2, n]))
              (fun rets => matchGprList 1 rets (postFn [p1, p2, n]))
              (fun o _ => onExit o) 3
              [.int .w64 q1, .int .w64 q2, .int .w64 p1, .int .w64 (n - 1#64)] := by
          intro k
          induction k with
          | zero =>
            intro r1 r2 q1 q2 F hS1 hS2 hQ1 hQ2 hCnt _ hCmp hRecomb
            rcases r1 with _ | ⟨a, xs⟩
            · simp [strncpySrcOk] at hS1
            rcases r2 with _ | ⟨b, ys⟩
            · simp [strncpySrcOk] at hS2
            have hSplit1 : ptsTo q1 dq1 (a :: xs) =
                (ptsTo q1 dq1 [a] ∗ ptsTo (q1 + 1#64) dq1 xs) :=
              ptsTo_cons_split (by simp at hQ1 ⊢; omega)
            have hSplit2 : ptsTo q2 dq2 (b :: ys) =
                (ptsTo q2 dq2 [b] ∗ ptsTo (q2 + 1#64) dq2 ys) :=
              ptsTo_cons_split (by simp at hQ2 ⊢; omega)
            have hExitVal : (asciiLower a).zeroExtend 32 - (asciiLower b).zeroExtend 32 =
                cStrncasecmpBuf bs1 bs2 n.toNat := by
              rw [← hCmp]
              simp only [cStrncasecmpBuf]
              split
              · rfl
              · rename_i hNot
                have hEq : asciiLower a = asciiLower b := by
                  cases hB : (asciiLower a == asciiLower b)
                  · exfalso; apply hNot; simp [bne, hB]
                  · exact beq_iff_eq.mp hB
                simp [hEq]
            have hToExit : (F ∗ ptsTo q1 dq1 [a] ∗ ptsTo (q1 + 1#64) dq1 xs ∗
                ptsTo (q2 + 1#64) dq2 ys) ∗ ptsTo q2 dq2 [b] ⊢
                ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2 := by
              refine Entails.trans ?_ hRecomb
              rw [hSplit1, hSplit2]; sep_perm
            rw [hSplit1, hSplit2]
            prog_steps_block
            by_cases ha : a = 0#8
            · subst ha
              simp only [show ((0#8 : BitVec 8).zeroExtend 32 == 0#32) = true from rfl, ↓reduceIte]
              exact Entails.trans (by sep_perm) (hExit 0#8 b q2 _ hToExit hExitVal)
            · have ha32 : (a.zeroExtend 32 == 0#32) = false := by
                rw [beq_eq_false_iff_ne]; intro h; exact ha (bv8_zext32_inj h)
              simp only [ha32, Bool.false_eq_true, ↓reduceIte]
              rw [hCnt]
              simp only [beq_self_eq_true]
              prog_steps_block
              exact Entails.trans (by sep_perm) (hExit a b q2 _ hToExit hExitVal)
          | succ k ih =>
            intro r1 r2 q1 q2 F hS1 hS2 hQ1 hQ2 hCnt hKLt hCmp hRecomb
            rcases r1 with _ | ⟨a, xs⟩
            · simp [strncpySrcOk] at hS1
            rcases r2 with _ | ⟨b, ys⟩
            · simp [strncpySrcOk] at hS2
            have hSplit1 : ptsTo q1 dq1 (a :: xs) =
                (ptsTo q1 dq1 [a] ∗ ptsTo (q1 + 1#64) dq1 xs) :=
              ptsTo_cons_split (by simp at hQ1 ⊢; omega)
            have hSplit2 : ptsTo q2 dq2 (b :: ys) =
                (ptsTo q2 dq2 [b] ∗ ptsTo (q2 + 1#64) dq2 ys) :=
              ptsTo_cons_split (by simp at hQ2 ⊢; omega)
            have hToExit : (F ∗ ptsTo q1 dq1 [a] ∗ ptsTo (q1 + 1#64) dq1 xs ∗
                ptsTo (q2 + 1#64) dq2 ys) ∗ ptsTo q2 dq2 [b] ⊢
                ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2 := by
              refine Entails.trans ?_ hRecomb
              rw [hSplit1, hSplit2]; sep_perm
            have hCntNe : (BitVec.ofNat 64 (k + 1) == 0#64) = false := by
              rw [beq_eq_false_iff_ne]; intro h
              have := congrArg BitVec.toNat h
              simp only [BitVec.toNat_ofNat] at this
              omega
            rw [hSplit1, hSplit2]
            prog_steps_block
            by_cases ha : a = 0#8
            · subst ha
              simp only [show ((0#8 : BitVec 8).zeroExtend 32 == 0#32) = true from rfl, ↓reduceIte]
              have hExitVal : (asciiLower 0#8).zeroExtend 32 - (asciiLower b).zeroExtend 32 =
                  cStrncasecmpBuf bs1 bs2 n.toNat := by
                simpa [cStrncasecmpBuf] using hCmp
              exact Entails.trans (by sep_perm) (hExit 0#8 b q2 _ hToExit hExitVal)
            · have ha32 : (a.zeroExtend 32 == 0#32) = false := by
                rw [beq_eq_false_iff_ne]; intro h; exact ha (bv8_zext32_inj h)
              simp only [ha32, Bool.false_eq_true, ↓reduceIte]
              rw [hCnt, hCntNe]
              prog_steps_block
              by_cases hb : b = 0#8
              · subst hb
                simp only [show ((0#8 : BitVec 8).zeroExtend 32 == 0#32) = true from rfl, ↓reduceIte]
                have hExitVal : (asciiLower a).zeroExtend 32 - (asciiLower 0#8).zeroExtend 32 =
                    cStrncasecmpBuf bs1 bs2 n.toNat := by
                  simpa [cStrncasecmpBuf] using hCmp
                exact Entails.trans (by sep_perm) (hExit a 0#8 q2 _ hToExit hExitVal)
              · have hb32 : (b.zeroExtend 32 == 0#32) = false := by
                  rw [beq_eq_false_iff_ne]; intro h; exact hb (bv8_zext32_inj h)
                simp only [hb32, Bool.false_eq_true, ↓reduceIte]
                prog_steps_block
                have hS1' : strncpySrcOk xs (k + 1) := by
                  rcases hS1 with hLe | hMem
                  · left; simp only [List.length_cons] at hLe; omega
                  · right; rcases List.mem_cons.mp hMem with hEq | hIn
                    · exact absurd hEq.symm ha
                    · exact hIn
                have hS2' : strncpySrcOk ys (k + 1) := by
                  rcases hS2 with hLe | hMem
                  · left; simp only [List.length_cons] at hLe; omega
                  · right; rcases List.mem_cons.mp hMem with hEq | hIn
                    · exact absurd hEq.symm hb
                    · exact hIn
                have hQ1' : (q1 + 1#64).toNat + xs.length ≤ 2 ^ 64 := by
                  simp only [List.length_cons] at hQ1
                  rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
                have hQ2' : (q2 + 1#64).toNat + ys.length ≤ 2 ^ 64 := by
                  simp only [List.length_cons] at hQ2
                  rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
                have hCnt' : p1 - (q1 + 1#64) + (n - 1#64) = BitVec.ofNat 64 k := by
                  rw [bv64_sub_add_one, hCnt, bv64_ofNat_succ_sub_one]
                have hRecombNext :
                    ((F ∗ ptsTo q1 dq1 [a] ∗ ptsTo q2 dq2 [b]) ∗
                      ptsTo (q1 + 1#64) dq1 xs ∗ ptsTo (q2 + 1#64) dq2 ys) ⊢
                    (ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2) := by
                  refine Entails.trans ?_ hRecomb
                  rw [hSplit1, hSplit2]; sep_perm
                by_cases hab : a = b
                · subst hab
                  simp only [bv8_trunc32_zext64, beq_self_eq_true, ↓reduceIte]
                  prog_steps_block
                  have hCmp' : cStrncasecmpBuf xs ys (k + 1) = cStrncasecmpBuf bs1 bs2 n.toNat := by
                    simpa [cStrncasecmpBuf, ha] using hCmp
                  exact Entails.trans (by sep_perm)
                    (ih xs ys (q1 + 1#64) (q2 + 1#64) (F ∗ ptsTo q1 dq1 [a] ∗ ptsTo q2 dq2 [a])
                      hS1' hS2' hQ1' hQ2' hCnt' (by omega) hCmp' hRecombNext)
                · have hNe32 : (a.zeroExtend 32 == b.zeroExtend 32) = false := by
                    rw [beq_eq_false_iff_ne]; intro h; exact hab (bv8_zext32_inj h)
                  simp only [bv8_trunc32_zext64, hNe32, Bool.false_eq_true, ↓reduceIte]
                  prog_steps_block
                  prog_ext_call! => la
                  refine pure_sepConj_elim_left fun hla => ?_
                  prog_steps_block
                  prog_ext_call! => lb
                  refine pure_sepConj_elim_left fun hlb => ?_
                  prog_steps_block
                  have hla' : la.truncate 32 = (asciiLower a).zeroExtend 32 := by
                    rw [hla, bv32_trunc32_zext64]; exact asciiToLower32_zext8 a
                  have hlb' : lb.truncate 32 = (asciiLower b).zeroExtend 32 := by
                    rw [hlb, bv8_trunc32_zext64]; exact asciiToLower32_zext8 b
                  by_cases hLow : asciiLower a = asciiLower b
                  · have hEqLow : (la.truncate 32 == lb.truncate 32) = true := by
                      simp [hla', hlb', hLow]
                    simp only [hEqLow, ↓reduceIte]
                    prog_steps_block
                    have hCmp' : cStrncasecmpBuf xs ys (k + 1) = cStrncasecmpBuf bs1 bs2 n.toNat := by
                      simpa [cStrncasecmpBuf, ha, hb, hLow] using hCmp
                    exact Entails.trans (by sep_perm)
                      (ih xs ys (q1 + 1#64) (q2 + 1#64) (F ∗ ptsTo q1 dq1 [a] ∗ ptsTo q2 dq2 [b])
                        hS1' hS2' hQ1' hQ2' hCnt' (by omega) hCmp' hRecombNext)
                  · have hNeLow : (la.truncate 32 == lb.truncate 32) = false := by
                      rw [beq_eq_false_iff_ne, hla', hlb']; intro h; exact hLow (bv8_zext32_inj h)
                    simp only [hNeLow, Bool.false_eq_true, ↓reduceIte]
                    prog_steps_block
                    have hExitVal : (asciiLower a).zeroExtend 32 - (asciiLower b).zeroExtend 32 =
                        cStrncasecmpBuf bs1 bs2 n.toNat := by
                      simpa [cStrncasecmpBuf, ha, hb, hLow] using hCmp
                    exact Entails.trans (by sep_perm) (hExit a b q2 _ hToExit hExitVal)
        have hCnt0 : p1 - p1 + (n - 1#64) = BitVec.ofNat 64 (n.toNat - 1) :=
          bv64_self_sub_add_pred p1 n hnPos
        exact Entails.trans (by sep_perm)
          (hLoop (n.toNat - 1) bs1 bs2 p1 p2 emp
            (by rwa [Nat.sub_add_cancel hnPos])
            (by rwa [Nat.sub_add_cancel hnPos])
            hB1 hB2 hCnt0 (by omega)
            (by rw [Nat.sub_add_cancel hnPos])
            (sepConj_elim_right _ _)))

/-! ## 3. Concrete Canonical & Arbitrary-`CodeAtom` Exports -/

private theorem abiCallOk_conseq_pure {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {s1 s2 : AbiSpec} {φ : MachineRegs → Prop}
    (hStack : s1.stackNeed ≤ s2.stackNeed)
    (hPre : ∀ rb, s2.pre rb ⊢ (⌜φ rb⌝ ∗ s1.pre rb))
    (hPost : ∀ rb rb', φ rb → s1.post rb rb' ⊢ s2.post rb rb')
    (hOk : AbiCallOk onExit entry ctx s1) :
    AbiCallOk onExit entry ctx s2 := by
  rw [AbiCallOk.def_iff] at hOk ⊢
  intro rb cap hsp hcap
  have h1 : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ s2.pre rb) ⊢
      (⌜φ rb⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ s1.pre rb)) := by
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPre rb)))) ?_
    sep_perm
  refine Reaches.mono_pre h1 (Reaches.pure_left fun hφ => ?_)
  exact Reaches.mono_post
    (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPost rb rb' hφ)))))
    (hOk rb cap hsp (Nat.le_trans hStack hcap))

public section

/-- C-string canonical proof for `strncasecmpCanonAtom` (`strncasecmpSpec`). -/
theorem strncasecmp_canon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded strncasecmpCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded strncasecmpCanonAtom pl)
    (s1 s2 : List (BitVec 8)) (dq1 dq2 : Dfrac) (tolowerStack : Nat := 0)
    (hTolower : AbiCallOk onExit (pl.symAddr "tolower") ctx (tolowerCalleeSpec tolowerStack)) :
    AbiCallOk onExit (pl.atomAddr strncasecmpCanonAtom.id) ctx
      (strncasecmpSpec s1 s2 dq1 dq2 tolowerStack) := by
  refine abiCallOk_conseq_pure
    (s1 := strncasecmpBufSpec (s1 ++ [0#8]) (s2 ++ [0#8]) dq1 dq2 tolowerStack)
    (φ := fun _ => 0#8 ∉ s1 ∧ 0#8 ∉ s2) (Nat.le_refl _)
    (fun rb => ?_) (fun rb rb' ⟨h1, h2⟩ => ?_)
    (strncasecmp_buf_canon_ok hCode hVen (s1 ++ [0#8]) (s2 ++ [0#8]) dq1 dq2 tolowerStack hTolower)
  · simp only [strncasecmpSpec, strncasecmpBufSpec]
    refine pure_sepConj_elim_left fun ⟨h1, h2, hB1, hB2⟩ => ?_
    refine pure_sepConj_intro_left ⟨h1, h2⟩ ?_
    exact pure_sepConj_intro_left
      ⟨Or.inr (by simp), Or.inr (by simp), by simp; omega, by simp; omega⟩ (Entails.refl _)
  · simp only [strncasecmpSpec, strncasecmpBufSpec]
    refine pure_sepConj_elim_left fun hRet => ?_
    refine pure_sepConj_intro_left ?_ (Entails.refl _)
    have hEq := cStrncasecmpBuf_cstr s1 s2 [] [] h1 h2 rb.x2.toNat
    simp only [List.append_nil] at hEq
    exact hRet.trans hEq

/-- Arbitrary-`CodeAtom` proof for `strcasecmp` via `matchesCodeAtomTemplate`. -/
theorem strcasecmp_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strcasecmpCanonAtom atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (s1 s2 : List (BitVec 8)) (dq1 dq2 : Dfrac) (tolowerStack : Nat := 0)
    (hTolower : AbiCallOk onExit (pl.symAddr "tolower") ctx (tolowerCalleeSpec tolowerStack)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (strcasecmpSpec s1 s2 dq1 dq2 tolowerStack) := by
  rw [← remapAtomPlacement_atomAddr hMatch]
  exact strcasecmp_canon_ok
    (Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch))
    (Entails.trans hVen (atomVeneersLoaded_of_matchesCodeAtomTemplate hMatch))
    s1 s2 dq1 dq2 tolowerStack hTolower

/-- Arbitrary-`CodeAtom` proof for `__strcasecmp_l` (`strcasecmpLSpec`). -/
theorem strcasecmpL_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strcasecmpLCanonAtom atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (s1 s2 : List (BitVec 8)) (dq1 dq2 : Dfrac) (tolowerStack : Nat := 0)
    (hStrcasecmp : AbiCallOk onExit (pl.symAddr "strcasecmp") ctx
      (strcasecmpSpec s1 s2 dq1 dq2 tolowerStack)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (strcasecmpLSpec s1 s2 dq1 dq2 tolowerStack) := by
  rw [← remapAtomPlacement_atomAddr hMatch]
  exact strcasecmpL_generic_canon_ok
    (Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch))
    (Entails.trans hVen (atomVeneersLoaded_of_matchesCodeAtomTemplate hMatch))
    (pre := fun p1 p2 =>
      ⌜0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧
        p1.toNat + s1.length + 1 ≤ 2 ^ 64 ∧ p2.toNat + s2.length + 1 ≤ 2 ^ 64⌝ ∗
      ptsTo p1 dq1 (s1 ++ [0#8]) ∗ ptsTo p2 dq2 (s2 ++ [0#8]))
    (post := fun p1 p2 r =>
      ⌜r.truncate 32 = cStrcasecmp s1 s2⌝ ∗
      ptsTo p1 dq1 (s1 ++ [0#8]) ∗ ptsTo p2 dq2 (s2 ++ [0#8]))
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hStrcasecmp

/-- Arbitrary-`CodeAtom` buffer proof for `strncasecmp` (`strncasecmpBufSpec`). -/
theorem strncasecmp_buf_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strncasecmpCanonAtom atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (bs1 bs2 : List (BitVec 8)) (dq1 dq2 : Dfrac) (tolowerStack : Nat := 0)
    (hTolower : AbiCallOk onExit (pl.symAddr "tolower") ctx (tolowerCalleeSpec tolowerStack)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (strncasecmpBufSpec bs1 bs2 dq1 dq2 tolowerStack) := by
  rw [← remapAtomPlacement_atomAddr hMatch]
  exact strncasecmp_buf_canon_ok
    (Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch))
    (Entails.trans hVen (atomVeneersLoaded_of_matchesCodeAtomTemplate hMatch))
    bs1 bs2 dq1 dq2 tolowerStack hTolower

/-- Arbitrary-`CodeAtom` C-string proof for `strncasecmp` (`strncasecmpSpec`). -/
theorem strncasecmp_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strncasecmpCanonAtom atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (s1 s2 : List (BitVec 8)) (dq1 dq2 : Dfrac) (tolowerStack : Nat := 0)
    (hTolower : AbiCallOk onExit (pl.symAddr "tolower") ctx (tolowerCalleeSpec tolowerStack)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (strncasecmpSpec s1 s2 dq1 dq2 tolowerStack) := by
  rw [← remapAtomPlacement_atomAddr hMatch]
  exact strncasecmp_canon_ok
    (Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch))
    (Entails.trans hVen (atomVeneersLoaded_of_matchesCodeAtomTemplate hMatch))
    s1 s2 dq1 dq2 tolowerStack hTolower

/-- Arbitrary-`CodeAtom` buffer proof for `__strncasecmp_l` (`strncasecmpLBufSpec`). -/
theorem strncasecmpL_buf_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strncasecmpLCanonAtom atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (bs1 bs2 : List (BitVec 8)) (dq1 dq2 : Dfrac) (tolowerStack : Nat := 0)
    (hStrncasecmp : AbiCallOk onExit (pl.symAddr "strncasecmp") ctx
      (strncasecmpBufSpec bs1 bs2 dq1 dq2 tolowerStack)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (strncasecmpLBufSpec bs1 bs2 dq1 dq2 tolowerStack) := by
  rw [← remapAtomPlacement_atomAddr hMatch]
  exact strncasecmpL_generic_canon_ok
    (Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch))
    (Entails.trans hVen (atomVeneersLoaded_of_matchesCodeAtomTemplate hMatch))
    (pre := fun p1 p2 n =>
      ⌜strncpySrcOk bs1 n.toNat ∧ strncpySrcOk bs2 n.toNat ∧
        p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
      ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2)
    (post := fun p1 p2 n r =>
      ⌜r.truncate 32 = cStrncasecmpBuf bs1 bs2 n.toNat⌝ ∗
      ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hStrncasecmp

/-- Arbitrary-`CodeAtom` C-string proof for `__strncasecmp_l` (`strncasecmpLSpec`). -/
theorem strncasecmpL_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strncasecmpLCanonAtom atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (s1 s2 : List (BitVec 8)) (dq1 dq2 : Dfrac) (tolowerStack : Nat := 0)
    (hStrncasecmp : AbiCallOk onExit (pl.symAddr "strncasecmp") ctx
      (strncasecmpSpec s1 s2 dq1 dq2 tolowerStack)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (strncasecmpLSpec s1 s2 dq1 dq2 tolowerStack) := by
  rw [← remapAtomPlacement_atomAddr hMatch]
  exact strncasecmpL_generic_canon_ok
    (Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch))
    (Entails.trans hVen (atomVeneersLoaded_of_matchesCodeAtomTemplate hMatch))
    (pre := fun p1 p2 _ =>
      ⌜0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧
        p1.toNat + s1.length + 1 ≤ 2 ^ 64 ∧ p2.toNat + s2.length + 1 ≤ 2 ^ 64⌝ ∗
      ptsTo p1 dq1 (s1 ++ [0#8]) ∗ ptsTo p2 dq2 (s2 ++ [0#8]))
    (post := fun p1 p2 n r =>
      ⌜r.truncate 32 = cStrncasecmp s1 s2 n.toNat⌝ ∗
      ptsTo p1 dq1 (s1 ++ [0#8]) ∗ ptsTo p2 dq2 (s2 ++ [0#8]))
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hStrncasecmp

/-- Generic arbitrary-`CodeAtom` proof for `strcpy`. -/
theorem strcpy_generic_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strcpyCanonAtom atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    {calleeSpec : AbiSpec} {pre post : BitVec 64 → BitVec 64 → SepProp}
    (hCalleePre : ∀ rb : MachineRegs, pre rb.x0 rb.x1 ⊢ calleeSpec.pre rb)
    (hCalleePost : ∀ rb rb' : MachineRegs, calleeSpec.post rb rb' ⊢ post rb.x0 rb.x1)
    (hStpcpy : AbiCallOk onExit (pl.symAddr "__stpcpy") ctx calleeSpec) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      { stackNeed := 32 + calleeSpec.stackNeed
        pre := fun rb => pre rb.x0 rb.x1
        post := fun rb rb' => ⌜rb'.x0 = rb.x0⌝ ∗ post rb.x0 rb.x1 } := by
  rw [← remapAtomPlacement_atomAddr hMatch]
  exact strcpy_generic_canon_ok
    (Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch))
    (Entails.trans hVen (atomVeneersLoaded_of_matchesCodeAtomTemplate hMatch))
    hCalleePre hCalleePost hStpcpy

/-- Arbitrary-`CodeAtom` proof for `strcpy` (`strcpySpec`, parameterized by `__stpcpy`). -/
theorem strcpy_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strcpyCanonAtom atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (dq : Dfrac) (oldDst s pad : List (BitVec 8))
    (hStpcpy : AbiCallOk onExit (pl.symAddr "__stpcpy") ctx (stpcpySpec dq oldDst s pad)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (strcpySpec dq oldDst s pad) :=
  strcpy_generic_codeAtom_ok hMatch hCode hVen
    (pre := fun dst src =>
      ⌜stpcpySrcOk dst src s pad ∧ oldDst.length = s.length + 1 ∧
        dst.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
      ptsTo dst .full oldDst ∗ ptsTo src dq (s ++ [0#8] ++ pad))
    (post := fun dst src =>
      ptsTo dst .full (s ++ [0#8]) ∗ ptsTo src dq (s ++ [0#8] ++ pad))
    (fun _ => Entails.refl _) (fun _ _ => sepConj_elim_right _ _) hStpcpy

/-- Arbitrary-`CodeAtom` uninit-destination proof for `strcpy` (`strcpyUninitSpec`). -/
theorem strcpy_uninit_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strcpyCanonAtom atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (dq : Dfrac) (s pad : List (BitVec 8))
    (hStpcpy : AbiCallOk onExit (pl.symAddr "__stpcpy") ctx (stpcpyUninitSpec dq s pad)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (strcpyUninitSpec dq s pad) :=
  strcpy_generic_codeAtom_ok hMatch hCode hVen
    (pre := fun dst src =>
      ⌜stpcpySrcOk dst src s pad ∧ dst.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst (s.length + 1) ∗ ptsTo src dq (s ++ [0#8] ++ pad))
    (post := fun dst src =>
      ptsTo dst .full (s ++ [0#8]) ∗ ptsTo src dq (s ++ [0#8] ++ pad))
    (fun _ => Entails.refl _) (fun _ _ => sepConj_elim_right _ _) hStpcpy

/-- Arbitrary-`CodeAtom` padded-source proof for `strcpy` (`strcpyPaddedSpec`). -/
theorem strcpy_padded_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strcpyCanonAtom atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (dq : Dfrac) (oldDst s pad : List (BitVec 8))
    (hStpcpy : AbiCallOk onExit (pl.symAddr "__stpcpy") ctx (stpcpyPaddedSpec dq oldDst s pad)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (strcpyPaddedSpec dq oldDst s pad) :=
  strcpy_generic_codeAtom_ok hMatch hCode hVen
    (pre := fun dst src =>
      ⌜oldDst.length = s.length + 1 ∧ dst.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
      ptsTo dst .full oldDst ∗ cstrAlignedTailPtsTo src dq s pad)
    (post := fun dst src =>
      ptsTo dst .full (s ++ [0#8]) ∗ cstrAlignedTailPtsTo src dq s pad)
    (fun _ => Entails.refl _) (fun _ _ => sepConj_elim_right _ _) hStpcpy

/-- Arbitrary-`CodeAtom` uninit-destination padded-source proof for `strcpy` (`strcpyUninitPaddedSpec`). -/
theorem strcpy_uninit_padded_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strcpyCanonAtom atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (dq : Dfrac) (s pad : List (BitVec 8))
    (hStpcpy : AbiCallOk onExit (pl.symAddr "__stpcpy") ctx (stpcpyUninitPaddedSpec dq s pad)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (strcpyUninitPaddedSpec dq s pad) :=
  strcpy_generic_codeAtom_ok hMatch hCode hVen
    (pre := fun dst src =>
      ⌜dst.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst (s.length + 1) ∗ cstrAlignedTailPtsTo src dq s pad)
    (post := fun dst src =>
      ptsTo dst .full (s ++ [0#8]) ∗ cstrAlignedTailPtsTo src dq s pad)
    (fun _ => Entails.refl _) (fun _ _ => sepConj_elim_right _ _) hStpcpy

/-- Generic arbitrary-`CodeAtom` proof for `strncpy`. -/
theorem strncpy_generic_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strncpyCanonAtom atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    {calleeSpec : AbiSpec} {pre post : BitVec 64 → BitVec 64 → BitVec 64 → SepProp}
    (hCalleePre : ∀ rb : MachineRegs, pre rb.x0 rb.x1 rb.x2 ⊢ calleeSpec.pre rb)
    (hCalleePost : ∀ rb rb' : MachineRegs, calleeSpec.post rb rb' ⊢ post rb.x0 rb.x1 rb.x2)
    (hStpncpy : AbiCallOk onExit (pl.symAddr "__stpncpy") ctx calleeSpec) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      { stackNeed := 32 + calleeSpec.stackNeed
        pre := fun rb => pre rb.x0 rb.x1 rb.x2
        post := fun rb rb' => ⌜rb'.x0 = rb.x0⌝ ∗ post rb.x0 rb.x1 rb.x2 } := by
  rw [← remapAtomPlacement_atomAddr hMatch]
  exact strncpy_generic_canon_ok
    (Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch))
    (Entails.trans hVen (atomVeneersLoaded_of_matchesCodeAtomTemplate hMatch))
    hCalleePre hCalleePost hStpncpy

/-- Arbitrary-`CodeAtom` buffer proof for `strncpy` (`strncpyBufSpec`, parameterized by `__stpncpy`). -/
theorem strncpy_buf_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strncpyCanonAtom atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (dq : Dfrac) (oldDst srcBs : List (BitVec 8))
    (hStpncpy : AbiCallOk onExit (pl.symAddr "__stpncpy") ctx (stpncpyBufSpec dq oldDst srcBs)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (strncpyBufSpec dq oldDst srcBs) :=
  strncpy_generic_codeAtom_ok hMatch hCode hVen
    (pre := fun dst src n =>
      ⌜oldDst.length = n.toNat ∧ n.toNat ≤ srcBs.length ∧
        dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
      ptsTo dst .full oldDst ∗ ptsTo src dq srcBs)
    (post := fun dst src n =>
      ptsTo dst .full (cStrncpyBufBytes srcBs n.toNat) ∗ ptsTo src dq srcBs)
    (fun _ => Entails.refl _) (fun _ _ => sepConj_elim_right _ _) hStpncpy

/-- Arbitrary-`CodeAtom` uninit-destination buffer proof for `strncpy` (`strncpyUninitBufSpec`). -/
theorem strncpy_uninit_buf_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strncpyCanonAtom atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hStpncpy : AbiCallOk onExit (pl.symAddr "__stpncpy") ctx (stpncpyUninitBufSpec dq srcBs)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (strncpyUninitBufSpec dq srcBs) :=
  strncpy_generic_codeAtom_ok hMatch hCode hVen
    (pre := fun dst src n =>
      ⌜n.toNat ≤ srcBs.length ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧
        src.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs)
    (post := fun dst src n =>
      ptsTo dst .full (cStrncpyBufBytes srcBs n.toNat) ∗ ptsTo src dq srcBs)
    (fun _ => Entails.refl _) (fun _ _ => sepConj_elim_right _ _) hStpncpy

/-- Arbitrary-`CodeAtom` padded-source proof for `strncpy` (`strncpyPaddedSpec`). -/
theorem strncpy_padded_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strncpyCanonAtom atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (dq : Dfrac) (oldDst s pad : List (BitVec 8))
    (hStpncpy : AbiCallOk onExit (pl.symAddr "__stpncpy") ctx (stpncpyPaddedSpec dq oldDst s pad)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (strncpyPaddedSpec dq oldDst s pad) :=
  strncpy_generic_codeAtom_ok hMatch hCode hVen
    (pre := fun dst src n =>
      ⌜oldDst.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
      ptsTo dst .full oldDst ∗ cstrAlignedTailPtsTo src dq s pad)
    (post := fun dst src n =>
      ptsTo dst .full (cStrncpyBytes s n.toNat) ∗ cstrAlignedTailPtsTo src dq s pad)
    (fun _ => Entails.refl _) (fun _ _ => sepConj_elim_right _ _) hStpncpy

/-- Arbitrary-`CodeAtom` uninit-destination padded-source proof for `strncpy` (`strncpyUninitPaddedSpec`). -/
theorem strncpy_uninit_padded_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strncpyCanonAtom atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (dq : Dfrac) (s pad : List (BitVec 8))
    (hStpncpy : AbiCallOk onExit (pl.symAddr "__stpncpy") ctx (stpncpyUninitPaddedSpec dq s pad)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (strncpyUninitPaddedSpec dq s pad) :=
  strncpy_generic_codeAtom_ok hMatch hCode hVen
    (pre := fun dst src n =>
      ⌜dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst n.toNat ∗ cstrAlignedTailPtsTo src dq s pad)
    (post := fun dst src n =>
      ptsTo dst .full (cStrncpyBytes s n.toNat) ∗ cstrAlignedTailPtsTo src dq s pad)
    (fun _ => Entails.refl _) (fun _ _ => sepConj_elim_right _ _) hStpncpy

/-- Arbitrary-`CodeAtom` exact C-string proof for `strncpy` (`strncpySpec`). -/
theorem strncpy_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strncpyCanonAtom atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (dq : Dfrac) (oldDst s : List (BitVec 8))
    (hStpncpy : AbiCallOk onExit (pl.symAddr "__stpncpy") ctx (stpncpySpec dq oldDst s)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (strncpySpec dq oldDst s) :=
  strncpy_generic_codeAtom_ok hMatch hCode hVen
    (pre := fun dst src n =>
      ⌜0#8 ∉ s ∧ oldDst.length = n.toNat ∧ n.toNat ≤ s.length + 1 ∧
        dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
      ptsTo dst .full oldDst ∗ ptsTo src dq (s ++ [0#8]))
    (post := fun dst src n =>
      ptsTo dst .full (cStrncpyBytes s n.toNat) ∗ ptsTo src dq (s ++ [0#8]))
    (fun _ => Entails.refl _) (fun _ _ => sepConj_elim_right _ _) hStpncpy

end

end VerifiedLibraries.MuslRust.Extra
