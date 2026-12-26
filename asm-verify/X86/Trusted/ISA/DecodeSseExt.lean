/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.DecodePrefix

/-!
# x86-64 Extended SSE1–SSE4.2 Decoder (`X86.Trusted.ISA.DecodeSseExt`)

Decodes extended legacy SSE1, SSE2, SSE3, SSSE3, SSE4.1, and SSE4.2 instructions across the
`0F`, `0F 38`, and `0F 3A` opcode maps:
- `decodeSse0FExt`: remaining `0F` SSE1/SSE2/SSE3 packed integer, packed FP, conversions,
  shuffles, half-XMM moves, lane duplicates, `LDDQU`, and non-temporal stores (`MOVNTI`,
  `MOVNTPS`, `MOVNTPD`, `MOVNTDQ`).
- `decodeSse0F38`: `0F 38` SSSE3/SSE4.1/SSE4.2 packed integer ops, variable blends, `PTEST`,
  `PMOVZX*`/`PMOVSX*`, `MOVNTDQA`, and `CRC32` (`F2 0F 38 F0/F1`, including `66 F2 0F 38 F1`).
- `decodeSse0F3A`: `0F 3A` `ROUND*`, immediate blends, `PALIGNR`, `PINSR{B,D,Q}`,
  `PEXTR{B,W,D,Q}`, `INSERTPS`, `EXTRACTPS`, and `PCMP{E,I}STR{I,M}`.
-/

set_option autoImplicit false

@[expose] public section

namespace X86

/-- Helper to decode a standard `xmm, xmm/m` instruction with ModR/M only. -/
def decodeXmmRegRmExt (pfx : Prefixes) (c : Cursor)
    (mk : XmmReg → XmmRm → Instr) : Option (Instr × Nat) := do
  let (m, c1) ← decodeModRM pfx c
  pure (mk (m.xmmReg pfx) (m.xmmRm pfx), c1.pos)

/-- Helper to decode an `xmm, xmm/m, imm8` instruction. -/
def decodeXmmRegRmImm (pfx : Prefixes) (c : Cursor)
    (mk : XmmReg → XmmRm → BitVec 8 → Instr) : Option (Instr × Nat) := do
  let (m, c1) ← decodeModRM pfx c
  let (imm, c2) ← c1.readU8
  pure (mk (m.xmmReg pfx) (m.xmmRm pfx) imm, c2.pos)

/-- Helper to decode a `66`-prefixed extended packed integer operation (`xmm, xmm/m128`). -/
def decodePackedExt66 (pfx : Prefixes) (c : Cursor)
    (op : SsePackedIntExtOp) : Option (Instr × Nat) :=
  if pfx.ssePfx == .p66 then
    decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt op d s)
  else
    none

/-- Helper to decode a packed FP binary/unary operation (`NP` = `.ps`, `66` = `.pd`). -/
def decodePackedFp0F (pfx : Prefixes) (c : Cursor)
    (op : SsePackedFpOp) : Option (Instr × Nat) :=
  match pfx.ssePfx with
  | .none => decodeXmmRegRmExt pfx c (fun d s => .ssePackedFp op .ps d s)
  | .p66  => decodeXmmRegRmExt pfx c (fun d s => .ssePackedFp op .pd d s)
  | _     => none

/-- Decode extended SSE1/SSE2/SSE3 instructions under the `0F` two-byte opcode map.
    Invoked as a fallback from `decodeSse0F` for opcodes and prefix combinations not handled by
    baseline `DecodeSse`. Rejects `LOCK` (`F0`). -/
def decodeSse0FExt (pfx : Prefixes) (op2 : BitVec 8) (c : Cursor) : Option (Instr × Nat) :=
  if pfx.hasLock then none else
  let sp := pfx.ssePfx
  match op2.toNat with
  -- MOVHLPS (NP reg) / MOVLPS load (NP mem) / MOVLPD load (66 mem) / MOVDDUP (F2) / MOVSLDUP (F3)
  | 0x12 => do
    let (m, c1) ← decodeModRM pfx c
    match sp with
    | .none =>
      match m.mem with
      | some addr => pure (.sseHalfMem .movlpsLoad (m.xmmReg pfx) addr, c1.pos)
      | none      => pure (.sseFpLane .movhlps (m.xmmReg pfx) (m.xmmRm pfx), c1.pos)
    | .p66 =>
      match m.mem with
      | some addr => pure (.sseHalfMem .movlpdLoad (m.xmmReg pfx) addr, c1.pos)
      | none      => none
    | .pF2 => pure (.sseFpLane .movddup (m.xmmReg pfx) (m.xmmRm pfx), c1.pos)
    | .pF3 => pure (.sseFpLane .movsldup (m.xmmReg pfx) (m.xmmRm pfx), c1.pos)
  -- MOVLPS store (NP mem) / MOVLPD store (66 mem)
  | 0x13 => do
    let (m, c1) ← decodeModRM pfx c
    match sp, m.mem with
    | .none, some addr => pure (.sseHalfMem .movlpsStore (m.xmmReg pfx) addr, c1.pos)
    | .p66,  some addr => pure (.sseHalfMem .movlpdStore (m.xmmReg pfx) addr, c1.pos)
    | _, _             => none
  -- UNPCKLPS (NP) / UNPCKLPD (66)
  | 0x14 =>
    match sp with
    | .none => decodeXmmRegRmExt pfx c (fun d s => .sseFpLane .unpcklps d s)
    | .p66  => decodeXmmRegRmExt pfx c (fun d s => .sseFpLane .unpcklpd d s)
    | _     => none
  -- UNPCKHPS (NP) / UNPCKHPD (66)
  | 0x15 =>
    match sp with
    | .none => decodeXmmRegRmExt pfx c (fun d s => .sseFpLane .unpckhps d s)
    | .p66  => decodeXmmRegRmExt pfx c (fun d s => .sseFpLane .unpckhpd d s)
    | _     => none
  -- MOVLHPS (NP reg) / MOVHPS load (NP mem) / MOVHPD load (66 mem) / MOVSHDUP (F3)
  | 0x16 => do
    let (m, c1) ← decodeModRM pfx c
    match sp with
    | .none =>
      match m.mem with
      | some addr => pure (.sseHalfMem .movhpsLoad (m.xmmReg pfx) addr, c1.pos)
      | none      => pure (.sseFpLane .movlhps (m.xmmReg pfx) (m.xmmRm pfx), c1.pos)
    | .p66 =>
      match m.mem with
      | some addr => pure (.sseHalfMem .movhpdLoad (m.xmmReg pfx) addr, c1.pos)
      | none      => none
    | .pF3 => pure (.sseFpLane .movshdup (m.xmmReg pfx) (m.xmmRm pfx), c1.pos)
    | .pF2 => none
  -- MOVHPS store (NP mem) / MOVHPD store (66 mem)
  | 0x17 => do
    let (m, c1) ← decodeModRM pfx c
    match sp, m.mem with
    | .none, some addr => pure (.sseHalfMem .movhpsStore (m.xmmReg pfx) addr, c1.pos)
    | .p66,  some addr => pure (.sseHalfMem .movhpdStore (m.xmmReg pfx) addr, c1.pos)
    | _, _             => none
  -- MOVNTPS (NP mem) / MOVNTPD (66 mem)
  | 0x2B => do
    let (m, c1) ← decodeModRM pfx c
    match sp, m.mem with
    | .none, some addr => pure (.movnt128 .ntps addr (m.xmmReg pfx), c1.pos)
    | .p66,  some addr => pure (.movnt128 .ntpd addr (m.xmmReg pfx), c1.pos)
    | _, _             => none
  -- MOVMSKPS (NP reg-only) / MOVMSKPD (66 reg-only)
  | 0x50 =>
    match sp with
    | .none | .p66 => do
      let (m, c1) ← decodeModRM pfx c
      if !m.isReg then none
      else pure (.sseMovmskFp (sp == .p66) (m.reg64 pfx) (XmmReg.ofRexBit pfx.rexB m.rmBits), c1.pos)
    | _ => none
  -- Packed FP arithmetic (NP = PS, 66 = PD; F3/F2 are scalar and handled in DecodeSse)
  | 0x51 => decodePackedFp0F pfx c .sqrt
  | 0x58 => decodePackedFp0F pfx c .add
  | 0x59 => decodePackedFp0F pfx c .mul
  | 0x5A =>
    match sp with
    | .none => decodeXmmRegRmExt pfx c (fun d s => .sseCvt .cvtps2pd d s)
    | .p66  => decodeXmmRegRmExt pfx c (fun d s => .sseCvt .cvtpd2ps d s)
    | _     => none
  | 0x5B =>
    match sp with
    | .none => decodeXmmRegRmExt pfx c (fun d s => .sseCvt .cvtdq2ps d s)
    | .p66  => decodeXmmRegRmExt pfx c (fun d s => .sseCvt .cvtps2dq d s)
    | .pF3  => decodeXmmRegRmExt pfx c (fun d s => .sseCvt .cvttps2dq d s)
    | .pF2  => none
  | 0x5C => decodePackedFp0F pfx c .sub
  | 0x5D => decodePackedFp0F pfx c .min
  | 0x5E => decodePackedFp0F pfx c .div
  | 0x5F => decodePackedFp0F pfx c .max
  -- Packed integer SSE2 pack ops
  | 0x63 => decodePackedExt66 pfx c .packsswb
  | 0x67 => decodePackedExt66 pfx c .packuswb
  | 0x6B => decodePackedExt66 pfx c .packssdw
  -- CMPPS (NP) / CMPPD (66)
  | 0xC2 =>
    match sp with
    | .none => decodeXmmRegRmImm pfx c (fun d s imm => .ssePackedFpCmp .ps d s imm)
    | .p66  => decodeXmmRegRmImm pfx c (fun d s imm => .ssePackedFpCmp .pd d s imm)
    | _     => none
  -- MOVNTI m32/m64, r32/r64 (NP 0F C3 /r, memory operand only)
  | 0xC3 =>
    if sp == .none then do
      let (m, c1) ← decodeModRM pfx c
      match m.mem with
      | some addr =>
        let sz : OpSize := if pfx.rexW then .Q64 else .D32
        pure (.movnti sz addr (m.reg64 pfx), c1.pos)
      | none => none
    else none
  -- SHUFPS (NP) / SHUFPD (66)
  | 0xC6 =>
    match sp with
    | .none => decodeXmmRegRmImm pfx c (fun d s imm => .sseShufFp false d s imm)
    | .p66  => decodeXmmRegRmImm pfx c (fun d s imm => .sseShufFp true d s imm)
    | _     => none
  -- Packed integer SSE2 multiply / saturating arithmetic / average / min / max / sad
  | 0xD5 => decodePackedExt66 pfx c .pmullw
  | 0xD8 => decodePackedExt66 pfx c .psubusb
  | 0xD9 => decodePackedExt66 pfx c .psubusw
  | 0xDC => decodePackedExt66 pfx c .paddusb
  | 0xDD => decodePackedExt66 pfx c .paddusw
  | 0xE3 => decodePackedExt66 pfx c .pavgw
  | 0xE4 => decodePackedExt66 pfx c .pmulhuw
  | 0xE5 => decodePackedExt66 pfx c .pmulhw
  -- CVTDQ2PD (F3) / CVTPD2DQ (F2) / CVTTPD2DQ (66)
  | 0xE6 =>
    match sp with
    | .pF3 => decodeXmmRegRmExt pfx c (fun d s => .sseCvt .cvtdq2pd d s)
    | .pF2 => decodeXmmRegRmExt pfx c (fun d s => .sseCvt .cvtpd2dq d s)
    | .p66 => decodeXmmRegRmExt pfx c (fun d s => .sseCvt .cvttpd2dq d s)
    | .none => none
  -- MOVNTDQ m128, xmm (66 0F E7 /r, memory operand only)
  | 0xE7 =>
    if sp == .p66 then do
      let (m, c1) ← decodeModRM pfx c
      match m.mem with
      | some addr => pure (.movnt128 .ntdq addr (m.xmmReg pfx), c1.pos)
      | none      => none
    else none
  | 0xE8 => decodePackedExt66 pfx c .psubsb
  | 0xE9 => decodePackedExt66 pfx c .psubsw
  | 0xEA => decodePackedExt66 pfx c .pminsw
  | 0xEC => decodePackedExt66 pfx c .paddsb
  | 0xED => decodePackedExt66 pfx c .paddsw
  | 0xEE => decodePackedExt66 pfx c .pmaxsw
  -- LDDQU xmm, m128 (F2 0F F0 /r, SSE3, memory operand only)
  | 0xF0 =>
    if sp == .pF2 then do
      let (m, c1) ← decodeModRM pfx c
      match m.mem with
      | some addr => pure (.lddqu (m.xmmReg pfx) addr, c1.pos)
      | none      => none
    else none
  | 0xF4 => decodePackedExt66 pfx c .pmuludq
  | 0xF5 => decodePackedExt66 pfx c .pmaddwd
  | 0xF6 => decodePackedExt66 pfx c .psadbw
  | _    => none

/-- Decode SSE/SSSE3/SSE4.1/SSE4.2 instructions under the three-byte `0F 38 xx` opcode map
    (including `F2 0F 38 F0/F1` `CRC32`). Rejects `LOCK` (`F0`). -/
def decodeSse0F38 (pfx : Prefixes) (op3 : BitVec 8) (c : Cursor) : Option (Instr × Nat) :=
  if pfx.hasLock then none else
  match op3.toNat with
  -- CRC32 (SSE4.2): F2 0F 38 F0 (r/m8) and F2 0F 38 F1 (r/m16 with 66, r/m32 default, r/m64 with REX.W).
  | 0xF0 =>
    if pfx.repPrefix == .repne then do
      let (m, c1) ← decodeModRM pfx c
      let dstSz : OpSize := if pfx.rexW then .Q64 else .D32
      pure (.crc32 dstSz .B8 (m.reg64 pfx) (m.rmOp pfx true), c1.pos)
    else none
  | 0xF1 =>
    if pfx.repPrefix == .repne then do
      let (m, c1) ← decodeModRM pfx c
      let (dstSz, srcSz) : OpSize × OpSize :=
        if pfx.rexW then (.Q64, .Q64)
        else if pfx.has66 then (.D32, .W16)
        else (.D32, .D32)
      pure (.crc32 dstSz srcSz (m.reg64 pfx) (m.rmOp pfx false), c1.pos)
    else none
  -- SHA-NI (NP 0F 38 C8..CD: requires no 66/F2/F3 prefix).
  | 0xC8 => if pfx.ssePfx == .none then decodeXmmRegRmExt pfx c (fun d s => .shaOp .sha1NextE d s) else none
  | 0xC9 => if pfx.ssePfx == .none then decodeXmmRegRmExt pfx c (fun d s => .shaOp .sha1Msg1 d s) else none
  | 0xCA => if pfx.ssePfx == .none then decodeXmmRegRmExt pfx c (fun d s => .shaOp .sha1Msg2 d s) else none
  | 0xCB => if pfx.ssePfx == .none then decodeXmmRegRmExt pfx c (fun d s => .shaOp .sha256Rnds2 d s) else none
  | 0xCC => if pfx.ssePfx == .none then decodeXmmRegRmExt pfx c (fun d s => .shaOp .sha256Msg1 d s) else none
  | 0xCD => if pfx.ssePfx == .none then decodeXmmRegRmExt pfx c (fun d s => .shaOp .sha256Msg2 d s) else none
  -- All remaining 0F 38 SSE/SSSE3/SSE4.1/SSE4.2/AES-NI/GFNI encodings require mandatory prefix `66`.
  | n =>
    if pfx.ssePfx != .p66 then none else
    match n with
    -- SSSE3
    | 0x00 => decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt .pshufb d s)
    | 0x01 => decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt .phaddw d s)
    | 0x02 => decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt .phaddd d s)
    | 0x03 => decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt .phaddsw d s)
    | 0x04 => decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt .pmaddubsw d s)
    | 0x05 => decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt .phsubw d s)
    | 0x06 => decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt .phsubd d s)
    | 0x07 => decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt .phsubsw d s)
    | 0x08 => decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt .psignb d s)
    | 0x09 => decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt .psignw d s)
    | 0x0A => decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt .psignd d s)
    | 0x0B => decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt .pmulhrsw d s)
    -- SSE4.1 variable blends & PTEST
    | 0x10 => decodeXmmRegRmExt pfx c (fun d s => .sseBlendVar .pblendvb d s)
    | 0x14 => decodeXmmRegRmExt pfx c (fun d s => .sseBlendVar .blendvps d s)
    | 0x15 => decodeXmmRegRmExt pfx c (fun d s => .sseBlendVar .blendvpd d s)
    | 0x17 => decodeXmmRegRmExt pfx c (fun d s => .ptest d s)
    -- SSSE3 packed absolute value
    | 0x1C => decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt .pabsb d s)
    | 0x1D => decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt .pabsw d s)
    | 0x1E => decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt .pabsd d s)
    -- SSE4.1 PMOVSX*
    | 0x20 => decodeXmmRegRmExt pfx c (fun d s => .ssePmovExt .sxBW d s)
    | 0x21 => decodeXmmRegRmExt pfx c (fun d s => .ssePmovExt .sxBD d s)
    | 0x22 => decodeXmmRegRmExt pfx c (fun d s => .ssePmovExt .sxBQ d s)
    | 0x23 => decodeXmmRegRmExt pfx c (fun d s => .ssePmovExt .sxWD d s)
    | 0x24 => decodeXmmRegRmExt pfx c (fun d s => .ssePmovExt .sxWQ d s)
    | 0x25 => decodeXmmRegRmExt pfx c (fun d s => .ssePmovExt .sxDQ d s)
    -- SSE4.1 PMULDQ / PCMPEQQ / MOVNTDQA / PACKUSDW
    | 0x28 => decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt .pmuldq d s)
    | 0x29 => decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt .pcmpeqq d s)
    | 0x2A => do
      let (m, c1) ← decodeModRM pfx c
      match m.mem with
      | some addr => pure (.movntdqa (m.xmmReg pfx) addr, c1.pos)
      | none      => none
    | 0x2B => decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt .packusdw d s)
    -- SSE4.1 PMOVZX*
    | 0x30 => decodeXmmRegRmExt pfx c (fun d s => .ssePmovExt .zxBW d s)
    | 0x31 => decodeXmmRegRmExt pfx c (fun d s => .ssePmovExt .zxBD d s)
    | 0x32 => decodeXmmRegRmExt pfx c (fun d s => .ssePmovExt .zxBQ d s)
    | 0x33 => decodeXmmRegRmExt pfx c (fun d s => .ssePmovExt .zxWD d s)
    | 0x34 => decodeXmmRegRmExt pfx c (fun d s => .ssePmovExt .zxWQ d s)
    | 0x35 => decodeXmmRegRmExt pfx c (fun d s => .ssePmovExt .zxDQ d s)
    -- SSE4.2 PCMPGTQ
    | 0x37 => decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt .pcmpgtq d s)
    -- SSE4.1 PMIN* / PMAX* / PMULLD
    | 0x38 => decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt .pminsb d s)
    | 0x39 => decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt .pminsd d s)
    | 0x3A => decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt .pminuw d s)
    | 0x3B => decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt .pminud d s)
    | 0x3C => decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt .pmaxsb d s)
    | 0x3D => decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt .pmaxsd d s)
    | 0x3E => decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt .pmaxuw d s)
    | 0x3F => decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt .pmaxud d s)
    | 0x40 => decodeXmmRegRmExt pfx c (fun d s => .ssePackedIntExt .pmulld d s)
    -- GFNI: GF2P8MULB (66 0F 38 CF)
    | 0xCF => decodeXmmRegRmExt pfx c (fun d s => .gf2p8Mul d s)
    -- AES-NI: AESIMC (DB), AESENC (DC), AESENCLAST (DD), AESDEC (DE), AESDECLAST (DF)
    | 0xDB => decodeXmmRegRmExt pfx c (fun d s => .aesImc d s)
    | 0xDC => decodeXmmRegRmExt pfx c (fun d s => .aesRound .enc d s)
    | 0xDD => decodeXmmRegRmExt pfx c (fun d s => .aesRound .encLast d s)
    | 0xDE => decodeXmmRegRmExt pfx c (fun d s => .aesRound .dec d s)
    | 0xDF => decodeXmmRegRmExt pfx c (fun d s => .aesRound .decLast d s)
    | _    => none

/-- Decode SSSE3/SSE4.1/SSE4.2/AES-NI/PCLMULQDQ/SHA-NI/GFNI instructions under the three-byte
    `0F 3A xx` opcode map. Rejects `LOCK` (`F0`). -/
def decodeSse0F3A (pfx : Prefixes) (c : Cursor) : Option (Instr × Nat) := do
  if pfx.hasLock then none else
  let (op3, c1) ← c.readU8
  match pfx.ssePfx with
  | .none =>
    match op3.toNat with
    -- SHA-NI: SHA1RNDS4 (NP 0F 3A CC /r ib)
    | 0xCC => decodeXmmRegRmImm pfx c1 (fun d s imm => .sha1Rnds4 d s imm)
    | _    => none
  | .p66 =>
    match op3.toNat with
    -- SSE4.1 ROUNDPS / ROUNDPD / ROUNDSS / ROUNDSD
    | 0x08 => decodeXmmRegRmImm pfx c1 (fun d s imm => .sseRound .roundps d s imm)
    | 0x09 => decodeXmmRegRmImm pfx c1 (fun d s imm => .sseRound .roundpd d s imm)
    | 0x0A => decodeXmmRegRmImm pfx c1 (fun d s imm => .sseRound .roundss d s imm)
    | 0x0B => decodeXmmRegRmImm pfx c1 (fun d s imm => .sseRound .roundsd d s imm)
    -- SSE4.1 BLENDPS / BLENDPD / PBLENDW
    | 0x0C => decodeXmmRegRmImm pfx c1 (fun d s imm => .sseBlendImm .blendps d s imm)
    | 0x0D => decodeXmmRegRmImm pfx c1 (fun d s imm => .sseBlendImm .blendpd d s imm)
    | 0x0E => decodeXmmRegRmImm pfx c1 (fun d s imm => .sseBlendImm .pblendw d s imm)
    -- SSSE3 PALIGNR
    | 0x0F => decodeXmmRegRmImm pfx c1 (fun d s imm => .palignr d s imm)
    -- SSE4.1 PEXTRB / PEXTRW / PEXTRD / PEXTRQ / EXTRACTPS (ModRM:r/m = dst, ModRM:reg = xmm src)
    | 0x14 => do
      let (m, c2) ← decodeModRM pfx c1
      let (imm, c3) ← c2.readU8
      pure (.pextr .b8 (m.rmOp pfx false) (m.xmmReg pfx) imm, c3.pos)
    | 0x15 => do
      let (m, c2) ← decodeModRM pfx c1
      let (imm, c3) ← c2.readU8
      pure (.pextrw41 (m.rmOp pfx false) (m.xmmReg pfx) imm, c3.pos)
    | 0x16 => do
      let (m, c2) ← decodeModRM pfx c1
      let (imm, c3) ← c2.readU8
      let w : SseElemWidth := if pfx.rexW then .q64 else .d32
      pure (.pextr w (m.rmOp pfx false) (m.xmmReg pfx) imm, c3.pos)
    | 0x17 => do
      let (m, c2) ← decodeModRM pfx c1
      let (imm, c3) ← c2.readU8
      pure (.extractps (m.rmOp pfx false) (m.xmmReg pfx) imm, c3.pos)
    -- SSE4.1 PINSRB / INSERTPS / PINSRD / PINSRQ (ModRM:reg = xmm dst, ModRM:r/m = src)
    | 0x20 => do
      let (m, c2) ← decodeModRM pfx c1
      let (imm, c3) ← c2.readU8
      pure (.pinsr .b8 (m.xmmReg pfx) (m.rmOp pfx false) imm, c3.pos)
    | 0x21 => decodeXmmRegRmImm pfx c1 (fun d s imm => .insertps d s imm)
    | 0x22 => do
      let (m, c2) ← decodeModRM pfx c1
      let (imm, c3) ← c2.readU8
      let w : SseElemWidth := if pfx.rexW then .q64 else .d32
      pure (.pinsr w (m.xmmReg pfx) (m.rmOp pfx false) imm, c3.pos)
    -- PCLMULQDQ (66 0F 3A 44 /r ib)
    | 0x44 => decodeXmmRegRmImm pfx c1 (fun d s imm => .pclmulqdq d s imm)
    -- SSE4.2 PCMPESTRM / PCMPESTRI / PCMPISTRM / PCMPISTRI
    | 0x60 => decodeXmmRegRmImm pfx c1 (fun d s imm => .pcmpStr (.estrm pfx.rexW) d s imm)
    | 0x61 => decodeXmmRegRmImm pfx c1 (fun d s imm => .pcmpStr (.estri pfx.rexW) d s imm)
    | 0x62 => decodeXmmRegRmImm pfx c1 (fun d s imm => .pcmpStr .istrm d s imm)
    | 0x63 => decodeXmmRegRmImm pfx c1 (fun d s imm => .pcmpStr .istri d s imm)
    -- GFNI: GF2P8AFFINEQB (CE), GF2P8AFFINEINVQB (CF)
    | 0xCE => decodeXmmRegRmImm pfx c1 (fun d s imm => .gf2p8Affine .affine d s imm)
    | 0xCF => decodeXmmRegRmImm pfx c1 (fun d s imm => .gf2p8Affine .affineInv d s imm)
    -- AES-NI: AESKEYGENASSIST (DF)
    | 0xDF => decodeXmmRegRmImm pfx c1 (fun d s imm => .aesKeygenAssist d s imm)
    | _    => none
  | _ => none

end X86
