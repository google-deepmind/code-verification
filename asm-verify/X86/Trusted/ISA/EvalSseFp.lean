/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.EvalSse

/-!
# x86-64 Packed Floating-Point, Shuffle, Half-Move, and Non-Temporal Semantics (`X86.Trusted.ISA.EvalSseFp`)

Defines pure 128-bit kernels and instruction evaluators for:
- Packed IEEE-754 arithmetic (`ADD`/`SUB`/`MUL`/`DIV`/`SQRT`/`MIN`/`MAX` for `PS`/`PD`),
- Packed IEEE-754 predicate comparisons (`CMPPS`/`CMPPD`),
- Packed SSE2 conversions (`CVTPS2PD`, `CVTPD2PS`, `CVTDQ2PS`, `CVTPS2DQ`, `CVTTPS2DQ`,
  `CVTDQ2PD`, `CVTPD2DQ`, `CVTTPD2DQ`),
- SSE4.1 floating-point rounding (`ROUNDSS`/`ROUNDSD`/`ROUNDPS`/`ROUNDPD`),
- Floating-point shuffles, lane unpacks/duplicates, sign-mask extraction, half-XMM moves
  (`SHUFPS`/`SHUFPD`, `MOVHLPS`/`MOVLHPS`, `UNPCK*`, `MOVSHDUP`/`MOVSLDUP`/`MOVDDUP`,
  `MOVMSKPS`/`MOVMSKPD`, `MOVHPS`/`MOVLPS`/`MOVHPD`/`MOVLPD`),
- `LDDQU` and non-temporal moves (`MOVNTI`, `MOVNTPS`/`MOVNTPD`/`MOVNTDQ`, `MOVNTDQA`).
-/

set_option autoImplicit false

@[expose] public section

namespace X86

/-! ## Pure 128-Bit Packed FP & Shuffle Kernels -/

/-- Apply a packed `f32` operation (`4` lanes) to `(a, b)`, returning `(result128, combinedMxcsrFlags)`. -/
def computePackedPs (op : SsePackedFpOp) (rm : FpRoundMode) (a b : BitVec 128) :
    BitVec 128 × BitVec 32 :=
  let evalLane (i : Nat) : BitVec 32 × BitVec 32 :=
    let la := xmmLane a 32 i
    let lb := xmmLane b 32 i
    match op with
    | .add  => addss la lb rm
    | .sub  => subss la lb rm
    | .mul  => mulss la lb rm
    | .div  => divss la lb rm
    | .sqrt => sqrtss lb rm
    | .min  => minss la lb
    | .max  => maxss la lb
  let (r0, f0) := evalLane 0
  let (r1, f1) := evalLane 1
  let (r2, f2) := evalLane 2
  let (r3, f3) := evalLane 3
  (r3 ++ r2 ++ r1 ++ r0, f0 ||| f1 ||| f2 ||| f3)

/-- Apply a packed `f64` operation (`2` lanes) to `(a, b)`, returning `(result128, combinedMxcsrFlags)`. -/
def computePackedPd (op : SsePackedFpOp) (rm : FpRoundMode) (a b : BitVec 128) :
    BitVec 128 × BitVec 32 :=
  let evalLane (i : Nat) : BitVec 64 × BitVec 32 :=
    let la := xmmLane a 64 i
    let lb := xmmLane b 64 i
    match op with
    | .add  => addsd la lb rm
    | .sub  => subsd la lb rm
    | .mul  => mulsd la lb rm
    | .div  => divsd la lb rm
    | .sqrt => sqrtsd lb rm
    | .min  => minsd la lb
    | .max  => maxsd la lb
  let (r0, f0) := evalLane 0
  let (r1, f1) := evalLane 1
  (r1 ++ r0, f0 ||| f1)

/-- Pure 128-bit `CMPPS` / `CMPPD` with predicate `imm[2:0]`. -/
def computePackedFpCmp (w : SsePackedFpWidth) (pred3 : Nat) (a b : BitVec 128) :
    BitVec 128 × BitVec 32 :=
  match w with
  | .ps =>
    let (r0, f0) := cmppsPred pred3 (xmmLane a 32 0) (xmmLane b 32 0)
    let (r1, f1) := cmppsPred pred3 (xmmLane a 32 1) (xmmLane b 32 1)
    let (r2, f2) := cmppsPred pred3 (xmmLane a 32 2) (xmmLane b 32 2)
    let (r3, f3) := cmppsPred pred3 (xmmLane a 32 3) (xmmLane b 32 3)
    (r3 ++ r2 ++ r1 ++ r0, f0 ||| f1 ||| f2 ||| f3)
  | .pd =>
    let (r0, f0) := cmppdPred pred3 (xmmLane a 64 0) (xmmLane b 64 0)
    let (r1, f1) := cmppdPred pred3 (xmmLane a 64 1) (xmmLane b 64 1)
    (r1 ++ r0, f0 ||| f1)

/-- Pure 128-bit `SHUFPS` (`isPd = false`) or `SHUFPD` (`isPd = true`). -/
def computeShufFp128 (isPd : Bool) (a b : BitVec 128) (imm : BitVec 8) : BitVec 128 :=
  if isPd then
    let lo := xmmLane a 64 (if imm.getLsbD 0 then 1 else 0)
    let hi := xmmLane b 64 (if imm.getLsbD 1 then 1 else 0)
    hi ++ lo
  else
    let l0 := xmmLane a 32 ((imm >>> 0) &&& 3#8).toNat
    let l1 := xmmLane a 32 ((imm >>> 2) &&& 3#8).toNat
    let l2 := xmmLane b 32 ((imm >>> 4) &&& 3#8).toNat
    let l3 := xmmLane b 32 ((imm >>> 6) &&& 3#8).toNat
    l3 ++ l2 ++ l1 ++ l0

/-- Pure 128-bit `SseFpLaneOp` evaluation on `(a, b : BitVec 128)`. -/
def computeFpLane128 (op : SseFpLaneOp) (a b : BitVec 128) : BitVec 128 :=
  match op with
  | .movhlps  => xmmLane a 64 1 ++ xmmLane b 64 1
  | .movlhps  => xmmLane b 64 0 ++ xmmLane a 64 0
  | .unpcklps => xmmLane b 32 1 ++ xmmLane a 32 1 ++ xmmLane b 32 0 ++ xmmLane a 32 0
  | .unpckhps => xmmLane b 32 3 ++ xmmLane a 32 3 ++ xmmLane b 32 2 ++ xmmLane a 32 2
  | .unpcklpd => xmmLane b 64 0 ++ xmmLane a 64 0
  | .unpckhpd => xmmLane b 64 1 ++ xmmLane a 64 1
  | .movshdup => xmmLane b 32 3 ++ xmmLane b 32 3 ++ xmmLane b 32 1 ++ xmmLane b 32 1
  | .movsldup => xmmLane b 32 2 ++ xmmLane b 32 2 ++ xmmLane b 32 0 ++ xmmLane b 32 0
  | .movddup  => xmmLane b 64 0 ++ xmmLane b 64 0

/-! ## Instruction Evaluators -/

/-- Execute packed IEEE-754 arithmetic (`ADDPS`/`ADDPD`/`SUB*`/`MUL*`/`DIV*`/`SQRT*`/`MIN*`/`MAX*`),
    enforcing 16-byte memory alignment and updating `MXCSR` sticky flags. -/
def evalSsePackedFp {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : SsePackedFpOp)
    (w : SsePackedFpWidth) (dst : XmmReg) (src : XmmRm) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !mxcsrModeSupported s.mxcsr then
    EvalResult.fault s "unmodeled MXCSR mode (FTZ/DAZ/unmasked FP)"
  else
  let rm := FpRoundMode.ofMxcsr s.mxcsr
  let nextRip := s.rip + BitVec.ofNat 64 insnLen
  match readXmmRm128 s src insnLen true with
  | .error msg => EvalResult.fault s msg
  | .ok b =>
    let a := s.readXmm dst
    let (res, flags) :=
      match w with
      | .ps => computePackedPs op rm a b
      | .pd => computePackedPd op rm a b
    EvalResult.pure (((s.writeXmm dst res).setMxcsr (s.mxcsr ||| flags)).setRip nextRip)

/-- Execute `CMPPS`/`CMPPD` (`imm[2:0]` predicate `0..7`, 16B aligned memory operand). -/
def evalSsePackedFpCmp {OsExt VmExt : Type} [AsmCore.VmMeta VmExt]
    (w : SsePackedFpWidth) (dst : XmmReg) (src : XmmRm) (imm : BitVec 8)
    (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !mxcsrModeSupported s.mxcsr then
    EvalResult.fault s "unmodeled MXCSR mode (FTZ/DAZ/unmasked FP)"
  else
  let nextRip := s.rip + BitVec.ofNat 64 insnLen
  match readXmmRm128 s src insnLen true with
  | .error msg => EvalResult.fault s msg
  | .ok b =>
    let (res, flags) := computePackedFpCmp w (imm.toNat % 8) (s.readXmm dst) b
    EvalResult.pure (((s.writeXmm dst res).setMxcsr (s.mxcsr ||| flags)).setRip nextRip)

/-- Execute packed SSE2 conversion (`CVTPS2PD`, `CVTPD2PS`, `CVTDQ2PS`, `CVTPS2DQ`, `CVTTPS2DQ`,
    `CVTDQ2PD`, `CVTPD2DQ`, `CVTTPD2DQ`).
    - `CVTPS2PD` and `CVTDQ2PD` perform 8-byte unaligned memory loads (`m64`).
    - All other variants perform 16-byte aligned memory loads (`m128`).
    - `CVTPD2PS`, `CVTPD2DQ`, and `CVTTPD2DQ` zero `DEST[127:64]`. -/
def evalSseCvt {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : SseCvtOp)
    (dst : XmmReg) (src : XmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !mxcsrModeSupported s.mxcsr then
    EvalResult.fault s "unmodeled MXCSR mode (FTZ/DAZ/unmasked FP)"
  else
  let rm := FpRoundMode.ofMxcsr s.mxcsr
  let nextRip := s.rip + BitVec.ofNat 64 insnLen
  match op with
  | .cvtps2pd =>
    match readXmmRm64 s src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok lo64 =>
      let (r0, f0) := cvtss2sd (lo64.extractLsb' 0 32) rm
      let (r1, f1) := cvtss2sd (lo64.extractLsb' 32 32) rm
      let res := r1 ++ r0
      EvalResult.pure (((s.writeXmm dst res).setMxcsr (s.mxcsr ||| f0 ||| f1)).setRip nextRip)
  | .cvtdq2pd =>
    match readXmmRm64 s src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok lo64 =>
      let (r0, f0) := cvtsi2sd32 (lo64.extractLsb' 0 32) rm
      let (r1, f1) := cvtsi2sd32 (lo64.extractLsb' 32 32) rm
      let res := r1 ++ r0
      EvalResult.pure (((s.writeXmm dst res).setMxcsr (s.mxcsr ||| f0 ||| f1)).setRip nextRip)
  | .cvtpd2ps =>
    match readXmmRm128 s src insnLen true with
    | .error msg => EvalResult.fault s msg
    | .ok v =>
      let (r0, f0) := cvtsd2ss (xmmLane v 64 0) rm
      let (r1, f1) := cvtsd2ss (xmmLane v 64 1) rm
      let res : BitVec 128 := 0#64 ++ r1 ++ r0
      EvalResult.pure (((s.writeXmm dst res).setMxcsr (s.mxcsr ||| f0 ||| f1)).setRip nextRip)
  | .cvtdq2ps =>
    match readXmmRm128 s src insnLen true with
    | .error msg => EvalResult.fault s msg
    | .ok v =>
      let (r0, f0) := cvtsi2ss32 (xmmLane v 32 0) rm
      let (r1, f1) := cvtsi2ss32 (xmmLane v 32 1) rm
      let (r2, f2) := cvtsi2ss32 (xmmLane v 32 2) rm
      let (r3, f3) := cvtsi2ss32 (xmmLane v 32 3) rm
      let res := r3 ++ r2 ++ r1 ++ r0
      EvalResult.pure (((s.writeXmm dst res).setMxcsr (s.mxcsr ||| f0 ||| f1 ||| f2 ||| f3)).setRip nextRip)
  | .cvtps2dq | .cvttps2dq =>
    let effRm := if op == .cvttps2dq then FpRoundMode.RTZ else rm
    match readXmmRm128 s src insnLen true with
    | .error msg => EvalResult.fault s msg
    | .ok v =>
      let (r0, f0) := cvtss2si32 (xmmLane v 32 0) effRm
      let (r1, f1) := cvtss2si32 (xmmLane v 32 1) effRm
      let (r2, f2) := cvtss2si32 (xmmLane v 32 2) effRm
      let (r3, f3) := cvtss2si32 (xmmLane v 32 3) effRm
      let res := r3 ++ r2 ++ r1 ++ r0
      EvalResult.pure (((s.writeXmm dst res).setMxcsr (s.mxcsr ||| f0 ||| f1 ||| f2 ||| f3)).setRip nextRip)
  | .cvtpd2dq | .cvttpd2dq =>
    let effRm := if op == .cvttpd2dq then FpRoundMode.RTZ else rm
    match readXmmRm128 s src insnLen true with
    | .error msg => EvalResult.fault s msg
    | .ok v =>
      let (r0, f0) := cvtsd2si32 (xmmLane v 64 0) effRm
      let (r1, f1) := cvtsd2si32 (xmmLane v 64 1) effRm
      let res : BitVec 128 := 0#64 ++ r1 ++ r0
      EvalResult.pure (((s.writeXmm dst res).setMxcsr (s.mxcsr ||| f0 ||| f1)).setRip nextRip)

/-- Execute `ROUNDSS`/`ROUNDSD`/`ROUNDPS`/`ROUNDPD` (`SSE4.1`). -/
def evalSseRound {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (kind : SseRoundKind)
    (dst : XmmReg) (src : XmmRm) (imm : BitVec 8) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.sse4_1 then
    EvalResult.fault s "#UD: round* requires SSE4.1"
  else if !mxcsrModeSupported s.mxcsr then
    EvalResult.fault s "unmodeled MXCSR mode (FTZ/DAZ/unmasked FP)"
  else
    let (rm, suppressPE) := roundImmControl s.mxcsr imm
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    match kind with
    | .roundss =>
      match readXmmRm32 s src insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok v =>
        let (r, f) := roundss v rm suppressPE
        let res := mergeLow32 (s.readXmm dst) r
        EvalResult.pure (((s.writeXmm dst res).setMxcsr (s.mxcsr ||| f)).setRip nextRip)
    | .roundsd =>
      match readXmmRm64 s src insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok v =>
        let (r, f) := roundsd v rm suppressPE
        let res := mergeLow64 (s.readXmm dst) r
        EvalResult.pure (((s.writeXmm dst res).setMxcsr (s.mxcsr ||| f)).setRip nextRip)
    | .roundps =>
      match readXmmRm128 s src insnLen true with
      | .error msg => EvalResult.fault s msg
      | .ok v =>
        let (r0, f0) := roundss (xmmLane v 32 0) rm suppressPE
        let (r1, f1) := roundss (xmmLane v 32 1) rm suppressPE
        let (r2, f2) := roundss (xmmLane v 32 2) rm suppressPE
        let (r3, f3) := roundss (xmmLane v 32 3) rm suppressPE
        let res := r3 ++ r2 ++ r1 ++ r0
        EvalResult.pure (((s.writeXmm dst res).setMxcsr (s.mxcsr ||| f0 ||| f1 ||| f2 ||| f3)).setRip nextRip)
    | .roundpd =>
      match readXmmRm128 s src insnLen true with
      | .error msg => EvalResult.fault s msg
      | .ok v =>
        let (r0, f0) := roundsd (xmmLane v 64 0) rm suppressPE
        let (r1, f1) := roundsd (xmmLane v 64 1) rm suppressPE
        let res := r1 ++ r0
        EvalResult.pure (((s.writeXmm dst res).setMxcsr (s.mxcsr ||| f0 ||| f1)).setRip nextRip)

/-- Execute `SHUFPS` (`isPd = false`) or `SHUFPD` (`isPd = true`), 16B aligned memory operand. -/
def evalSseShufFp {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (isPd : Bool)
    (dst : XmmReg) (src : XmmRm) (imm : BitVec 8) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  match readXmmRm128 s src insnLen true with
  | .error msg => EvalResult.fault s msg
  | .ok b =>
    let res := computeShufFp128 isPd (s.readXmm dst) b imm
    EvalResult.pure ((s.writeXmm dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `MOVHLPS`/`MOVLHPS`/`UNPCK*`/`MOVSHDUP`/`MOVSLDUP`/`MOVDDUP`. -/
def evalSseFpLane {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : SseFpLaneOp)
    (dst : XmmReg) (src : XmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  let nextRip := s.rip + BitVec.ofNat 64 insnLen
  match op with
  | .movhlps | .movlhps =>
    match src with
    | .xmm r =>
      let res := computeFpLane128 op (s.readXmm dst) (s.readXmm r)
      EvalResult.pure ((s.writeXmm dst res).setRip nextRip)
    | .mem _ => EvalResult.fault s "#UD: movhlps/movlhps require register operand"
  | .unpcklps | .unpckhps | .unpcklpd | .unpckhpd =>
    match readXmmRm128 s src insnLen true with
    | .error msg => EvalResult.fault s msg
    | .ok b =>
      let res := computeFpLane128 op (s.readXmm dst) b
      EvalResult.pure ((s.writeXmm dst res).setRip nextRip)
  | .movshdup | .movsldup =>
    if !s.cpu.sse3 then
      EvalResult.fault s "#UD: movshdup/movsldup require SSE3"
    else
      match readXmmRm128 s src insnLen true with
      | .error msg => EvalResult.fault s msg
      | .ok b =>
        let res := computeFpLane128 op (s.readXmm dst) b
        EvalResult.pure ((s.writeXmm dst res).setRip nextRip)
  | .movddup =>
    if !s.cpu.sse3 then
      EvalResult.fault s "#UD: movddup requires SSE3"
    else
      match readXmmRm64 s src insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok lo64 =>
        let res := lo64 ++ lo64
        EvalResult.pure ((s.writeXmm dst res).setRip nextRip)

/-- Execute `MOVMSKPS` (`isPd = false`, 4-bit sign mask) or `MOVMSKPD` (`isPd = true`, 2-bit sign mask),
    zero-extended to 64 bits. -/
def evalSseMovmskFp {OsExt VmExt : Type} (isPd : Bool) (dst : Reg64) (src : XmmReg)
    (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  let v := s.readXmm src
  let mask : BitVec 64 :=
    if isPd then
      (if v.getLsbD 63 then 1#64 else 0#64) |||
      (if v.getLsbD 127 then 2#64 else 0#64)
    else
      (if v.getLsbD 31 then 1#64 else 0#64) |||
      (if v.getLsbD 63 then 2#64 else 0#64) |||
      (if v.getLsbD 95 then 4#64 else 0#64) |||
      (if v.getLsbD 127 then 8#64 else 0#64)
  EvalResult.pure ((s.writeReg64 dst mask).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute 64-bit half-XMM unaligned load/store (`MOVHPS`/`MOVLPS`/`MOVHPD`/`MOVLPD`). -/
def evalSseHalfMem {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : SseHalfMemOp)
    (reg : XmmReg) (addr : MemAddr) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  let va := evalAddr s addr insnLen
  let nextRip := s.rip + BitVec.ofNat 64 insnLen
  match op with
  | .movlpsLoad | .movlpdLoad =>
    match readOpSize s.mem .Q64 va with
    | none   => EvalResult.fault s "#PF: unreadable memory"
    | some v =>
      let res := mergeLow64 (s.readXmm reg) v
      EvalResult.pure ((s.writeXmm reg res).setRip nextRip)
  | .movhpsLoad | .movhpdLoad =>
    match readOpSize s.mem .Q64 va with
    | none   => EvalResult.fault s "#PF: unreadable memory"
    | some v =>
      let oldLo := (s.readXmm reg).extractLsb' 0 64
      EvalResult.pure ((s.writeXmm reg (v ++ oldLo)).setRip nextRip)
  | .movlpsStore | .movlpdStore =>
    let v := (s.readXmm reg).extractLsb' 0 64
    match writeOpSize s.mem .Q64 va v with
    | none    => EvalResult.fault s "#PF: unwritable memory"
    | some m' => EvalResult.pure ((s.setMem m').setRip nextRip)
  | .movhpsStore | .movhpdStore =>
    let v := (s.readXmm reg).extractLsb' 64 64
    match writeOpSize s.mem .Q64 va v with
    | none    => EvalResult.fault s "#PF: unwritable memory"
    | some m' => EvalResult.pure ((s.setMem m').setRip nextRip)

/-- Execute `LDDQU xmm, m128` (`SSE3`, 16-byte unaligned load). -/
def evalLddqu {OsExt VmExt : Type} [AsmCore.VmMeta VmExt]
    (dst : XmmReg) (addr : MemAddr) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.sse3 then
    EvalResult.fault s "#UD: lddqu requires SSE3"
  else
    match readMem128 s.mem (evalAddr s addr insnLen) false with
    | .error msg => EvalResult.fault s msg
    | .ok v      => EvalResult.pure ((s.writeXmm dst v).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `MOVNTI m32/m64, r32/r64` (SSE2 non-temporal store, unaligned allowed). -/
def evalMovnti {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (sz : OpSize)
    (addr : MemAddr) (src : Reg64) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  let v := s.readRegSize sz src
  match writeOpSize s.mem sz (evalAddr s addr insnLen) v with
  | none    => EvalResult.fault s "#PF: unwritable memory"
  | some m' => EvalResult.pure ((s.setMem m').setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `MOVNTDQ`/`MOVNTPS`/`MOVNTPD` (16-byte aligned non-temporal store). -/
def evalMovnt128 {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (_kind : Movnt128Kind)
    (addr : MemAddr) (src : XmmReg) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  match writeMem128 s.mem (evalAddr s addr insnLen) (s.readXmm src) true with
  | .error msg => EvalResult.fault s msg
  | .ok m'     => EvalResult.pure ((s.setMem m').setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `MOVNTDQA xmm, m128` (`SSE4.1`, 16-byte aligned non-temporal load). -/
def evalMovntdqa {OsExt VmExt : Type} [AsmCore.VmMeta VmExt]
    (dst : XmmReg) (addr : MemAddr) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.sse4_1 then
    EvalResult.fault s "#UD: movntdqa requires SSE4.1"
  else
    match readMem128 s.mem (evalAddr s addr insnLen) true with
    | .error msg => EvalResult.fault s msg
    | .ok v      => EvalResult.pure ((s.writeXmm dst v).setRip (s.rip + BitVec.ofNat 64 insnLen))

end X86
