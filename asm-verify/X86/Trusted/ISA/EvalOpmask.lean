/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.EvalAlu

/-!
# x86-64 AVX-512 VEX Opmask (`k0..k7`) Semantics (`X86.Trusted.ISA.EvalOpmask`)

Defines CPUID feature-gating predicates and execution evaluators for all VEX-encoded AVX-512
opmask instructions (`KMOV{B,W,D,Q}`, `KAND*`, `KANDN*`, `KOR*`, `KXNOR*`, `KXOR*`, `KADD*`,
`KNOT*`, `KSHIFTL*`, `KSHIFTR*`, `KORTEST*`, and `KTEST*`).

Every opmask register write zero-extends to 64 bits (`writeKMask`), and `KMOV{B,W,D,Q}` writes to
a general-purpose register zero-extend to 64 bits per Intel SDM Vol. 2A.
-/

set_option autoImplicit false

@[expose] public section

namespace X86

/-! ## Opmask CPUID Feature Gates -/

/-- CPUID feature gate for `KMOV{B,W,D,Q}`, `KNOT{B,W,D,Q}`, and `KSHIFT{L,R}{B,W,D,Q}`:
    `W16` requires `AVX512F`; `B8` requires `AVX512DQ`; `D32`/`Q64` require `AVX512BW`. -/
@[inline] def opmaskSizeEnabled (sz : OpSize) (cpu : CpuProfile) : Bool :=
  cpu.avx512Enabled &&
    match sz with
    | .W16        => true
    | .B8         => cpu.avx512dq
    | .D32 | .Q64 => cpu.avx512bw

/-- CPUID feature gate for binary opmask ALU (`KADD{B,W}` require `AVX512DQ`; other ops use
    `opmaskSizeEnabled`). -/
@[inline] def opmaskBinEnabled (op : OpmaskBinOp) (sz : OpSize) (cpu : CpuProfile) : Bool :=
  match op, sz with
  | .kadd, .W16 => cpu.avx512Enabled && cpu.avx512dq
  | _, _        => opmaskSizeEnabled sz cpu

/-- CPUID feature gate for opmask tests (`KTEST{B,W}` require `AVX512DQ`; `KORTESTW` requires
    `AVX512F`; `KORTESTB` requires `AVX512DQ`; `D32`/`Q64` require `AVX512BW`). -/
@[inline] def opmaskTestEnabled (op : OpmaskTestOp) (sz : OpSize) (cpu : CpuProfile) : Bool :=
  match op, sz with
  | .ktest, .W16 => cpu.avx512Enabled && cpu.avx512dq
  | _, _         => opmaskSizeEnabled sz cpu

/-! ## Opmask Evaluators -/

/-- Execute `KMOV{B,W,D,Q}` across all four architectural forms (`k←k/m`, `m←k`, `k←r`, `r←k`). -/
def evalOpmaskMov {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (sz : OpSize) (dst src : KMaskRm)
    (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !opmaskSizeEnabled sz s.cpu then
    EvalResult.fault s "#UD: KMOV requires AVX-512F/DQ/BW"
  else
    let mask := opSizeMask sz
    let srcVal : Except String (BitVec 64) :=
      match src with
      | .kreg k   => .ok (s.readKMask k &&& mask)
      | .gpr r    => .ok (s.readReg64 r &&& mask)
      | .mem addr =>
        match readOpSize s.mem sz (evalAddr s addr insnLen) with
        | some v => .ok (v &&& mask)
        | none   => .error "#PF: unreadable memory (kmov)"
    match srcVal with
    | .error msg => EvalResult.fault s msg
    | .ok v =>
      let nextRip := s.rip + BitVec.ofNat 64 insnLen
      match dst with
      | .kreg k => EvalResult.pure ((s.writeKMask k v).setRip nextRip)
      | .gpr r  => EvalResult.pure ((s.writeReg64 r v).setRip nextRip)
      | .mem addr =>
        match writeOpSize s.mem sz (evalAddr s addr insnLen) v with
        | some m' => EvalResult.pure ((s.setMem m').setRip nextRip)
        | none    => EvalResult.fault s "#PF: unwritable memory (kmov)"

/-- Execute binary opmask ALU (`KAND`/`KANDN`/`KOR`/`KXNOR`/`KXOR`/`KADD` `{B,W,D,Q}`). -/
def evalOpmaskBin {OsExt VmExt : Type} (op : OpmaskBinOp) (sz : OpSize)
    (dst src1 src2 : KMaskReg) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !opmaskBinEnabled op sz s.cpu then
    EvalResult.fault s "#UD: opmask ALU requires AVX-512F/DQ/BW"
  else
    let m := opSizeMask sz
    let a := s.readKMask src1 &&& m
    let b := s.readKMask src2 &&& m
    let res : BitVec 64 :=
      match op with
      | .kand  => a &&& b
      | .kandn => ((~~~a) &&& b) &&& m
      | .kor   => a ||| b
      | .kxnor => (~~~(a ^^^ b)) &&& m
      | .kxor  => a ^^^ b
      | .kadd  => (a + b) &&& m
    EvalResult.pure ((s.writeKMask dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `KNOT{B,W,D,Q}` (bitwise complement masked to `sz`, zero-extended to 64 bits). -/
def evalOpmaskNot {OsExt VmExt : Type} (sz : OpSize) (dst src : KMaskReg) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !opmaskSizeEnabled sz s.cpu then
    EvalResult.fault s "#UD: KNOT requires AVX-512F/DQ/BW"
  else
    let m := opSizeMask sz
    let res := (~~~(s.readKMask src)) &&& m
    EvalResult.pure ((s.writeKMask dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `KSHIFTL{B,W,D,Q}` / `KSHIFTR{B,W,D,Q}` (shift count `≥ sz.bits` produces `0`). -/
def evalOpmaskShift {OsExt VmExt : Type} (op : OpmaskShiftOp) (sz : OpSize)
    (dst src : KMaskReg) (imm : BitVec 8) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !opmaskSizeEnabled sz s.cpu then
    EvalResult.fault s "#UD: KSHIFT requires AVX-512F/DQ/BW"
  else
    let m := opSizeMask sz
    let v := s.readKMask src &&& m
    let cnt := imm.toNat
    let res : BitVec 64 :=
      if cnt ≥ sz.bits then 0#64
      else
        match op with
        | .kshiftl => (v <<< cnt) &&& m
        | .kshiftr => v >>> cnt
    EvalResult.pure ((s.writeKMask dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `KORTEST{B,W,D,Q}` and `KTEST{B,W,D,Q}` updating `ZF`/`CF` and clearing
    `OF`/`SF`/`AF`/`PF` (preserving `DF`). -/
def evalOpmaskTest {OsExt VmExt : Type} (op : OpmaskTestOp) (sz : OpSize)
    (src1 src2 : KMaskReg) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !opmaskTestEnabled op sz s.cpu then
    EvalResult.fault s "#UD: KORTEST/KTEST requires AVX-512F/DQ/BW"
  else
    let m := opSizeMask sz
    let a := s.readKMask src1 &&& m
    let b := s.readKMask src2 &&& m
    let (zf, cf) : Bool × Bool :=
      match op with
      | .kortest =>
        let t := a ||| b
        (t == 0#64, t == m)
      | .ktest =>
        ((b &&& a) == 0#64, (b &&& ((~~~a) &&& m)) == 0#64)
    let flags : RFlags :=
      { cf := cf, pf := false, af := false, zf := zf, sf := false, of := false, df := s.rflags.df }
    EvalResult.pure ((s.setRFlags flags).setRip (s.rip + BitVec.ofNat 64 insnLen))

end X86
