/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# x86-64 CPUID Feature Profile & OS XCR0 State (`X86.Trusted.ISA.CpuProfile`)

Defines the per-state architectural CPU feature profile (`CpuVendor`, `CpuProfile`) governing
`CPUID`, `XGETBV`, and per-instruction CPUID feature gates across optional x86-64 extensions.
`CpuProfile.Valid` enforces only the minimal OS/XCR0 enablement invariants mandated by the Intel
SDM (`osxsave → xsave`, `osAvx → osxsave ∧ avx`, `osAvx512 → osAvx ∧ avx512f`), leaving hardware
feature bits unconstrained so whole-binary specifications cover every runtime-dispatched path.
-/

set_option autoImplicit false

@[expose] public section

namespace X86

/-- Vendor string reported in `CPUID` leaf `0` (`EBX:EDX:ECX`). -/
inductive CpuVendor where
  | generic
  | intel
  | amd
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Architectural CPUID feature flags and OS `XCR0` state-enablement bits carried on `CpuState`. -/
structure CpuProfile where
  vendor          : CpuVendor := .generic
  -- Leaf 01H:ECX
  sse3            : Bool := false
  pclmulqdq       : Bool := false
  ssse3           : Bool := false
  fma             : Bool := false
  cmpxchg16b      : Bool := false
  sse4_1          : Bool := false
  sse4_2          : Bool := false
  movbe           : Bool := false
  popcnt          : Bool := false
  aes             : Bool := false
  xsave           : Bool := false
  osxsave         : Bool := false
  avx             : Bool := false
  f16c            : Bool := false
  rdrand          : Bool := false
  -- Leaf 07H.0:EBX
  fsgsbase        : Bool := false
  bmi1            : Bool := false
  avx2            : Bool := false
  bmi2            : Bool := false
  erms            : Bool := false
  avx512f         : Bool := false
  avx512dq        : Bool := false
  rdseed          : Bool := false
  adx             : Bool := false
  avx512ifma      : Bool := false
  clflushopt      : Bool := false
  clwb            : Bool := false
  avx512cd        : Bool := false
  sha             : Bool := false
  avx512bw        : Bool := false
  avx512vl        : Bool := false
  -- Leaf 07H.0:ECX
  avx512vbmi      : Bool := false
  avx512vbmi2     : Bool := false
  gfni            : Bool := false
  vaes            : Bool := false
  vpclmulqdq      : Bool := false
  avx512vnni      : Bool := false
  avx512bitalg    : Bool := false
  avx512vpopcntdq : Bool := false
  rdpid           : Bool := false
  -- Leaf 07H.0:EDX
  fsrm            : Bool := false
  -- Leaf 80000001H:ECX
  lahfLm          : Bool := false
  lzcnt           : Bool := false
  prefetchw       : Bool := false
  -- Leaf 80000001H:EDX
  rdtscp          : Bool := false
  -- OS XCR0 enablement
  osAvx           : Bool := false
  osAvx512        : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq

namespace CpuProfile

/-- Minimal SDM-mandated OS/XCR0 consistency invariants on `CpuProfile`. Hardware feature bits
    remain unconstrained so specifications cover arbitrary combinations across real silicon. -/
def Valid (p : CpuProfile) : Prop :=
  (p.osxsave = true → p.xsave = true) ∧
  (p.osAvx = true → p.osxsave = true ∧ p.avx = true) ∧
  (p.osAvx512 = true → p.osAvx = true ∧ p.avx512f = true)

instance (p : CpuProfile) : Decidable p.Valid :=
  inferInstanceAs (Decidable
    ((p.osxsave = true → p.xsave = true) ∧
     (p.osAvx = true → p.osxsave = true ∧ p.avx = true) ∧
     (p.osAvx512 = true → p.osAvx = true ∧ p.avx512f = true)))

/-- Baseline x86-64-v1 profile (SSE/SSE2 only, no optional extensions enabled). -/
def baseline : CpuProfile := {}

/-- x86-64-v2 microarchitecture level (`CMPXCHG16B`, `LAHF`/`SAHF`, `POPCNT`, `SSE3`..`SSE4.2`). -/
def x86_64_v2 : CpuProfile :=
  { sse3       := true
    ssse3      := true
    cmpxchg16b := true
    sse4_1     := true
    sse4_2     := true
    popcnt     := true
    lahfLm     := true }

/-- x86-64-v3 microarchitecture level (`x86_64_v2` + `AVX`, `AVX2`, `BMI1`, `BMI2`, `F16C`, `FMA`,
    `LZCNT`, `MOVBE`, `XSAVE`/`OSXSAVE` with OS AVX state enabled). -/
def x86_64_v3 : CpuProfile :=
  { x86_64_v2 with
    fma     := true
    movbe   := true
    xsave   := true
    osxsave := true
    avx     := true
    f16c    := true
    bmi1    := true
    avx2    := true
    bmi2    := true
    lzcnt   := true
    osAvx   := true }

/-- x86-64-v3 plus standard cryptographic and system extensions (`PCLMULQDQ`, `AES`, `ADX`, `SHA`,
    `RDRAND`, `RDSEED`, `FSGSBASE`, `ERMS`, `PREFETCHW`, `RDTSCP`). -/
def x86_64_v3_crypto : CpuProfile :=
  { x86_64_v3 with
    pclmulqdq := true
    aes       := true
    rdrand    := true
    fsgsbase  := true
    erms      := true
    rdseed    := true
    adx       := true
    sha       := true
    prefetchw := true
    rdtscp    := true }

/-- x86-64-v4 plus AVX-512 vector cryptographic extensions (`AVX-512{F,DQ,CD,BW,VL,IFMA,VBMI,VBMI2,
    VNNI,BITALG,VPOPCNTDQ}`, `GFNI`, `VAES`, `VPCLMULQDQ`, `CLFLUSHOPT`, `CLWB`, `RDPID`, `FSRM`,
    and OS AVX-512 state enabled). -/
def x86_64_v4_crypto : CpuProfile :=
  { x86_64_v3_crypto with
    avx512f         := true
    avx512dq        := true
    avx512ifma      := true
    clflushopt      := true
    clwb            := true
    avx512cd        := true
    avx512bw        := true
    avx512vl        := true
    avx512vbmi      := true
    avx512vbmi2     := true
    gfni            := true
    vaes            := true
    vpclmulqdq      := true
    avx512vnni      := true
    avx512bitalg    := true
    avx512vpopcntdq := true
    rdpid           := true
    fsrm            := true
    osAvx512        := true }

/-- Whether AVX state and instructions are both hardware-supported and OS-enabled (`XCR0[2:1]`). -/
@[inline] def avxEnabled (p : CpuProfile) : Bool :=
  p.avx && p.xsave && p.osxsave && p.osAvx

/-- Whether AVX2 is both hardware-supported and OS-enabled. -/
@[inline] def avx2Enabled (p : CpuProfile) : Bool :=
  p.avxEnabled && p.avx2

/-- Whether AVX-512F is both hardware-supported and OS-enabled (`XCR0[7:5]`). -/
@[inline] def avx512Enabled (p : CpuProfile) : Bool :=
  p.avxEnabled && p.avx512f && p.osAvx512

/-- Architectural `XCR0` value returned by `XGETBV` with `ECX = 0`:
    bits `[1:0] = 0b11` (x87 + SSE), bit `2` (AVX/YMM) when `osAvx`, and bits `[7:5] = 0b111`
    (opmask + ZMM_Hi256 + Hi16_ZMM) when `osAvx512`. -/
def xcr0Value (p : CpuProfile) : BitVec 64 :=
  0x0000000000000003#64 |||
  (if p.osAvx then 0x0000000000000004#64 else 0#64) |||
  (if p.osAvx512 then 0x00000000000000E0#64 else 0#64)

/-- Helper: set bit `n` in a 32-bit word when `b = true`. -/
@[inline] def bit32 (b : Bool) (n : Nat) : BitVec 32 :=
  if b then 1#32 <<< n else 0#32

/-- Evaluate `CPUID` for input `(eax, ecx)`, returning `(EAX, EBX, ECX, EDX)` per Intel SDM
    Vol. 1 Ch. 21 and Vol. 2A `CPUID`. -/
def cpuidLeaf (p : CpuProfile) (eax ecx : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  match eax.toNat with
  | 0x00000000 =>
    -- Basic leaf 0: max basic leaf (7) and 12-byte vendor ID in EBX:EDX:ECX.
    match p.vendor with
    | .intel   => (7#32, 0x756e6547#32, 0x6c65746e#32, 0x49656e69#32)
    | .amd     => (7#32, 0x68747541#32, 0x444d4163#32, 0x69746e65#32)
    | .generic => (7#32, 0#32, 0#32, 0#32)
  | 0x00000001 =>
    let outEax : BitVec 32 := 0x00000F00#32
    let outEbx : BitVec 32 := 0x00000800#32 -- 64-byte CLFLUSH line size (bits 15:8 = 8)
    let outEcx : BitVec 32 :=
      bit32 p.sse3 0 |||
      bit32 p.pclmulqdq 1 |||
      bit32 p.ssse3 9 |||
      bit32 p.fma 12 |||
      bit32 p.cmpxchg16b 13 |||
      bit32 p.sse4_1 19 |||
      bit32 p.sse4_2 20 |||
      bit32 p.movbe 22 |||
      bit32 p.popcnt 23 |||
      bit32 p.aes 25 |||
      bit32 p.xsave 26 |||
      bit32 p.osxsave 27 |||
      bit32 p.avx 28 |||
      bit32 p.f16c 29 |||
      bit32 p.rdrand 30
    -- Baseline x86-64-v1 feature flags: FPU[0], TSC[4], CX8[8], CMOV[15], CLFSH[19],
    -- MMX[23], FXSR[24], SSE[25], SSE2[26].
    let outEdx : BitVec 32 :=
      bit32 true 0 ||| bit32 true 4 ||| bit32 true 8 ||| bit32 true 15 |||
      bit32 true 19 ||| bit32 true 23 ||| bit32 true 24 ||| bit32 true 25 |||
      bit32 true 26
    (outEax, outEbx, outEcx, outEdx)
  | 0x00000007 =>
    if ecx == 0#32 then
      let outEbx : BitVec 32 :=
        bit32 p.fsgsbase 0 |||
        bit32 p.bmi1 3 |||
        bit32 p.avx2 5 |||
        bit32 p.bmi2 8 |||
        bit32 p.erms 9 |||
        bit32 p.avx512f 16 |||
        bit32 p.avx512dq 17 |||
        bit32 p.rdseed 18 |||
        bit32 p.adx 19 |||
        bit32 p.avx512ifma 21 |||
        bit32 p.clflushopt 23 |||
        bit32 p.clwb 24 |||
        bit32 p.avx512cd 28 |||
        bit32 p.sha 29 |||
        bit32 p.avx512bw 30 |||
        bit32 p.avx512vl 31
      let outEcx : BitVec 32 :=
        bit32 p.avx512vbmi 1 |||
        bit32 p.avx512vbmi2 6 |||
        bit32 p.gfni 8 |||
        bit32 p.vaes 9 |||
        bit32 p.vpclmulqdq 10 |||
        bit32 p.avx512vnni 11 |||
        bit32 p.avx512bitalg 12 |||
        bit32 p.avx512vpopcntdq 14 |||
        bit32 p.rdpid 22
      let outEdx : BitVec 32 :=
        bit32 p.fsrm 4
      (0#32, outEbx, outEcx, outEdx)
    else
      (0#32, 0#32, 0#32, 0#32)
  | 0x80000000 =>
    (0x80000001#32, 0#32, 0#32, 0#32)
  | 0x80000001 =>
    let outEcx : BitVec 32 :=
      bit32 p.lahfLm 0 |||
      bit32 p.lzcnt 5 |||
      bit32 p.prefetchw 8
    -- Baseline long-mode features: SYSCALL[11], NX[20], optional RDTSCP[27], LM[29].
    let outEdx : BitVec 32 :=
      bit32 true 11 |||
      bit32 true 20 |||
      bit32 p.rdtscp 27 |||
      bit32 true 29
    (0#32, 0#32, outEcx, outEdx)
  | _ =>
    (0#32, 0#32, 0#32, 0#32)

/-- Relational `XCR0` agreement predicate for `XGETBV` (`ECX = 0`): constrains the modeled OS state
    component bits (`XCR0[2:0]` and `XCR0[7:5]`, mask `0xE7`) to match `p.xcr0Value`, while leaving
    all unmodeled and unimplemented `XCR0` bits (e.g. MPX, PKRU bit 9, AMX, APX) unconstrained per
    Intel SDM Vol. 2D `XGETBV`. -/
def xcr0Agrees (p : CpuProfile) (xcr0 : BitVec 64) : Prop :=
  (xcr0 &&& 0x00000000000000E7#64) = p.xcr0Value

/-- Modeled feature-bit mask for `CPUID` leaf `01H:ECX`. -/
def cpuidLeaf1EcxMask : BitVec 32 :=
  bit32 true 0 ||| bit32 true 1 ||| bit32 true 9 ||| bit32 true 12 ||| bit32 true 13 |||
  bit32 true 19 ||| bit32 true 20 ||| bit32 true 22 ||| bit32 true 23 ||| bit32 true 25 |||
  bit32 true 26 ||| bit32 true 27 ||| bit32 true 28 ||| bit32 true 29 ||| bit32 true 30

/-- Modeled baseline feature-bit mask for `CPUID` leaf `01H:EDX`. -/
def cpuidLeaf1EdxMask : BitVec 32 :=
  bit32 true 0 ||| bit32 true 4 ||| bit32 true 8 ||| bit32 true 15 ||| bit32 true 19 |||
  bit32 true 23 ||| bit32 true 24 ||| bit32 true 25 ||| bit32 true 26

/-- Modeled feature-bit mask for `CPUID` leaf `07H.0:EBX`. -/
def cpuidLeaf7EbxMask : BitVec 32 :=
  bit32 true 0 ||| bit32 true 3 ||| bit32 true 5 ||| bit32 true 8 ||| bit32 true 9 |||
  bit32 true 16 ||| bit32 true 17 ||| bit32 true 18 ||| bit32 true 19 ||| bit32 true 21 |||
  bit32 true 23 ||| bit32 true 24 ||| bit32 true 28 ||| bit32 true 29 ||| bit32 true 30 |||
  bit32 true 31

/-- Modeled feature-bit mask for `CPUID` leaf `07H.0:ECX`. -/
def cpuidLeaf7EcxMask : BitVec 32 :=
  bit32 true 1 ||| bit32 true 6 ||| bit32 true 8 ||| bit32 true 9 ||| bit32 true 10 |||
  bit32 true 11 ||| bit32 true 12 ||| bit32 true 14 ||| bit32 true 22

/-- Modeled feature-bit mask for `CPUID` leaf `07H.0:EDX`. -/
def cpuidLeaf7EdxMask : BitVec 32 :=
  bit32 true 4

/-- Modeled feature-bit mask for `CPUID` leaf `80000001H:ECX`. -/
def cpuidExt1EcxMask : BitVec 32 :=
  bit32 true 0 ||| bit32 true 5 ||| bit32 true 8

/-- Modeled feature-bit mask for `CPUID` leaf `80000001H:EDX`. -/
def cpuidExt1EdxMask : BitVec 32 :=
  bit32 true 11 ||| bit32 true 20 ||| bit32 true 27 ||| bit32 true 29

/-- Relational `CPUID` agreement predicate for `(leaf, subleaf) -> (eax, ebx, ecx, edx)`:
    constrains only the modeled `CpuProfile` feature bits, vendor ID (when `.intel`/`.amd`), and
    minimum supported leaf numbers (leaf `0` assumes max basic leaf `≥ 7`; leaf `0x80000000`
    assumes max extended leaf `≥ 0x80000001`), while leaving stepping, dynamic per-core APIC ID
    (`01H:EBX[31:24]`), unmodeled feature flags (e.g. `HTT`, `SMEP`, `SMAP`, `PKU`, `HYPERVISOR`),
    and all unmodeled leaves/subleaves unconstrained. -/
def cpuidAgrees (p : CpuProfile) (leaf subleaf eax ebx ecx edx : BitVec 32) : Prop :=
  let (_, refEbx, refEcx, refEdx) := p.cpuidLeaf leaf subleaf
  match leaf.toNat with
  | 0x00000000 =>
    eax.toNat ≥ 7 ∧
    match p.vendor with
    | .intel | .amd => ebx = refEbx ∧ ecx = refEcx ∧ edx = refEdx
    | .generic      => True
  | 0x00000001 =>
    (ecx &&& cpuidLeaf1EcxMask) = refEcx ∧
    (edx &&& cpuidLeaf1EdxMask) = refEdx
  | 0x00000007 =>
    if subleaf == 0#32 then
      (ebx &&& cpuidLeaf7EbxMask) = refEbx ∧
      (ecx &&& cpuidLeaf7EcxMask) = refEcx ∧
      (edx &&& cpuidLeaf7EdxMask) = refEdx
    else True
  | 0x80000000 =>
    eax.toNat ≥ 0x80000001
  | 0x80000001 =>
    (ecx &&& cpuidExt1EcxMask) = refEcx ∧
    (edx &&& cpuidExt1EdxMask) = refEdx
  | _ => True

end CpuProfile

end X86
