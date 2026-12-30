/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Base64SimdX86.Spec.Base64
public import SpecsX86.Linux
public import AsmCore.Surface.FileBytes
meta import AsmCore.Surface.FileBytes

/-!
# Trusted x86-64 Library API Specification for `aklomp/base64` v0.6.0 (`CaseStudies.Base64SimdX86.Spec.Top`)

- **Role:** Trusted x86-64 library API specification (`Role::Spec`, `0` theorems; imports **only**
  [`Spec/Base64.lean`](Base64.lean), `SpecsX86.Linux`, and `AsmCore.Surface.FileBytes` — zero
  `Arm64`, zero `ProofLib`, zero CLI wrapper).
- **Artifact (`Implementation/libbase64_x86_64.elf`, `39,664` B):** Static Linux x86-64 (`ET_EXEC`,
  `EM_X86_64`) library image compiled deterministically by
  `./CaseStudies/Base64SimdX86/Implementation/rebuild-elf-x86.sh` (`zig 0.17.1` + `ld.lld`, zero
  libc, zero custom C glue) from unmodified downloaded upstream `aklomp/base64` v0.6.0
  (`HAVE_AVX2=1`, `HAVE_SSSE3=1`, plain scalar fallback, runtime `CPUID`/`XGETBV` dispatch).
- **Runtime Dispatch (`CpuProfile.Valid`):** `subroutineOkCpu` quantifies universally over every
  `WellFormedEntry` state whose `CpuProfile` satisfies `CpuProfile.Valid`, forcing one proof to
  verify `CPUID`/`XGETBV` dispatch and all three backend paths (256-bit AVX2, 128-bit SSSE3, and
  scalar plain fallback) against the single pure RFC 4648 model in `Spec/Base64.lean`.
- **Headline Statement (`Base64SimdX86Stmt`):** Existentially packages the library's 16-byte global
  codec dispatch cache (`codecState : CpuProfile → SepProp`), asserts `subroutineOkCpu` for both
  `base64_encode` and `base64_decode` (`flags = 0`), and requires an explicit `.bss` initialization
  entailment (`elfRwInitSep img ⊢ codecState cpu ∗ anyHeap` for every `cpu.Valid`) ruling out
  vacuous state predicates.
-/

set_option autoImplicit false

@[expose] public section

namespace CaseStudies.Base64SimdX86

open AsmCore AsmCore.Process X86 X86.Process SpecsX86
open scoped SpecsX86

/-! ## 1. SHA-256-Pinned Static x86-64 ELF64 Library Artifact -/

set_option maxRecDepth 2000000 in
/-- Raw ELF64 (`ET_EXEC`, `EM_X86_64`) bytes of
    `CaseStudies/Base64SimdX86/Implementation/libbase64_x86_64.elf` (`39,664` bytes), pinned by
    SHA-256. -/
noncomputable def libbase64X86Bytes : List (BitVec 8) :=
  file_bytes% "../Implementation/libbase64_x86_64.elf"
    sha256 "c7e5667c28b5563697419f87912c592068830473a45a5fafe0a43732edd73f34"

/-- Static x86-64 ELF library handle for `SpecsX86` subroutine contracts. -/
noncomputable def libbase64X86 : ElfLib := ⟨libbase64X86Bytes⟩

/-! ## 2. CPU-Profile-Quantified Subroutine Judgment & `.bss` Init Predicate -/

/-- Framed total-correctness Linux System V AMD64 subroutine contract over `Program.pureMem`
    quantifying over every `WellFormedEntry` state whose `CpuProfile` satisfies `CpuProfile.Valid`
    (covering AVX2, SSSE3, scalar baseline, and OS `XCR0` disablement). -/
def subroutineOkCpu {α : Type} (lib : ElfLib) (sym : String) (spec : SpecsX86.Spec α) : Prop :=
  ∃ img entry,
    parseElf lib.bytes = .ok img ∧
    findSymbolAddr? img sym = some entry ∧
    subroutine_ok_with .sysv Program.pureMem (ElfCodeLoaded img) entry spec
      (fun s => WellFormedEntry s ∧ s.cpu.Valid)

/-- Ownership of all writable (`Perm.rw`) `PT_LOAD` segments of `img` with their initial ELF-loaded
    bytes (including zero-initialized `.bss`). -/
def elfRwInitSep (img : ElfImage) : SepProp :=
  img.segments.foldr
    (fun reg acc => if reg.perm == Perm.rw then (reg.start ↦ₛ reg.bytes) ∗ acc else acc)
    emp

/-- Downward stack frame budget (bytes) for `base64_encode` (exceeding the 128-byte SysV red zone). -/
def encodeStackBytes : Nat := 1024

/-- Downward stack frame budget (bytes) for `base64_decode` (exceeding the 128-byte SysV red zone). -/
def decodeStackBytes : Nat := 1024

/-! ## 3. Library API Contracts: `base64_encode` and `base64_decode` -/

/-- Logical ghost arguments for `base64_encode(src, srclen, out, outlen, 0)`. -/
structure EncodeArgs where
  src        : BitVec 64
  srcBytes   : List (BitVec 8)
  out        : BitVec 64
  outInit    : List (BitVec 8)
  outlenPtr  : BitVec 64
  outlenInit : BitVec 64

/-- System V AMD64 API specification for
    `void base64_encode(const char *src, size_t srclen, char *out, size_t *outlen, int flags)`
    with `flags = 0` (runtime `CPUID`/`XGETBV` dispatch across AVX2, SSSE3, and scalar fallback). -/
def base64EncodeSpec (codecState : CpuProfile → SepProp) : SpecsX86.Spec EncodeArgs where
  pre a s0 :=
    ⌜s0.readReg64 .rdi = a.src ∧
     s0.readReg64 .rsi = BitVec.ofNat 64 a.srcBytes.length ∧
     s0.readReg64 .rdx = a.out ∧
     s0.readReg64 .rcx = a.outlenPtr ∧
     s0.readReg32 .r8 = 0#32 ∧
     a.srcBytes.length < 2 ^ 61 ∧
     a.outInit.length = Base64.encodedLen a.srcBytes.length ∧
     a.src.toNat + a.srcBytes.length ≤ 2 ^ 64 ∧
     a.out.toNat + a.outInit.length ≤ 2 ^ 64 ∧
     a.outlenPtr.toNat + 8 ≤ 2 ^ 64 ∧
     encodeStackBytes ≤ (s0.readReg64 .rsp).toNat⌝ ∗
    codecState s0.cpu ∗
    (a.src ↦ᵣ a.srcBytes) ∗
    (a.out ↦ₛ a.outInit) ∗
    (a.outlenPtr ↦₆₄ a.outlenInit) ∗
    stackFrame s0 encodeStackBytes
  post a s0 sf :=
    ⌜sf.cpu = s0.cpu⌝ ∗
    codecState sf.cpu ∗
    (a.src ↦ᵣ a.srcBytes) ∗
    (a.out ↦ₛ Base64.encode a.srcBytes) ∗
    (a.outlenPtr ↦₆₄ BitVec.ofNat 64 (Base64.encodedLen a.srcBytes.length)) ∗
    stackFrame s0 encodeStackBytes

/-- Logical ghost arguments for `base64_decode(src, srclen, out, outlen, 0)`. -/
structure DecodeArgs where
  src        : BitVec 64
  srcBytes   : List (BitVec 8)
  out        : BitVec 64
  outInit    : List (BitVec 8)
  outlenPtr  : BitVec 64
  outlenInit : BitVec 64

/-- System V AMD64 API specification for
    `int base64_decode(const char *src, size_t srclen, char *out, size_t *outlen, int flags)`
    with `flags = 0` (runtime `CPUID`/`XGETBV` dispatch across AVX2, SSSE3, and scalar fallback).
    Returns `1` and writes the exact decoded bytes and length on valid RFC 4648 input, or returns
    `0` without out-of-bounds writes on invalid input. -/
def base64DecodeSpec (codecState : CpuProfile → SepProp) : SpecsX86.Spec DecodeArgs where
  pre a s0 :=
    ⌜s0.readReg64 .rdi = a.src ∧
     s0.readReg64 .rsi = BitVec.ofNat 64 a.srcBytes.length ∧
     s0.readReg64 .rdx = a.out ∧
     s0.readReg64 .rcx = a.outlenPtr ∧
     s0.readReg32 .r8 = 0#32 ∧
     a.srcBytes.length < 2 ^ 61 ∧
     a.outInit.length = Base64.decodedBufCap a.srcBytes.length ∧
     a.src.toNat + a.srcBytes.length ≤ 2 ^ 64 ∧
     a.out.toNat + a.outInit.length ≤ 2 ^ 64 ∧
     a.outlenPtr.toNat + 8 ≤ 2 ^ 64 ∧
     decodeStackBytes ≤ (s0.readReg64 .rsp).toNat⌝ ∗
    codecState s0.cpu ∗
    (a.src ↦ᵣ a.srcBytes) ∗
    (a.out ↦ₛ a.outInit) ∗
    (a.outlenPtr ↦₆₄ a.outlenInit) ∗
    stackFrame s0 decodeStackBytes
  post a s0 sf :=
    match Base64.decode a.srcBytes with
    | some decoded =>
      ⌜sf.cpu = s0.cpu ∧ sf.readReg32 .rax = 1#32⌝ ∗
      (∃∗ tail : List (BitVec 8),
        ⌜tail.length = a.outInit.length - decoded.length⌝ ∗
        codecState sf.cpu ∗
        (a.src ↦ᵣ a.srcBytes) ∗
        (a.out ↦ₛ (decoded ++ tail)) ∗
        (a.outlenPtr ↦₆₄ BitVec.ofNat 64 decoded.length) ∗
        stackFrame s0 decodeStackBytes)
    | none =>
      ⌜sf.cpu = s0.cpu ∧ sf.readReg32 .rax = 0#32⌝ ∗
      (∃∗ outAfter : List (BitVec 8), ∃∗ outlenAfter : BitVec 64,
        ⌜outAfter.length = a.outInit.length⌝ ∗
        codecState sf.cpu ∗
        (a.src ↦ᵣ a.srcBytes) ∗
        (a.out ↦ₛ outAfter) ∗
        (a.outlenPtr ↦₆₄ outlenAfter) ∗
        stackFrame s0 decodeStackBytes)

/-! ## 4. Headline End-to-End API Specification Statement -/

/-- End-to-end trusted x86-64 library API specification for `libbase64_x86_64.elf`:
    there exists a library dispatch-cache invariant `codecState : CpuProfile → SepProp` such that
    1. `base64_encode(..., flags = 0)` satisfies `base64EncodeSpec codecState` across all
       `CpuProfile.Valid` x86-64 CPUs,
    2. `base64_decode(..., flags = 0)` satisfies `base64DecodeSpec codecState` across all
       `CpuProfile.Valid` x86-64 CPUs, and
    3. the initial ELF-loaded writable `.bss` of `libbase64_x86_64.elf` establishes
       `codecState cpu` (with unused tail framed by `anyHeap`) for every `CpuProfile.Valid cpu`. -/
def Base64SimdX86Stmt : Prop :=
  ∃ (codecState : CpuProfile → SepProp),
    subroutineOkCpu libbase64X86 "base64_encode" (base64EncodeSpec codecState) ∧
    subroutineOkCpu libbase64X86 "base64_decode" (base64DecodeSpec codecState) ∧
    (∃ img,
      parseElf libbase64X86Bytes = .ok img ∧
      ∀ cpu : CpuProfile, cpu.Valid →
        (elfRwInitSep img ⊢ codecState cpu ∗ anyHeap))

end CaseStudies.Base64SimdX86

end
