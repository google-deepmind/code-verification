/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.DecodePrefix
public import X86.Trusted.ISA.DecodeSseExt

/-!
# x86-64 SSE / SSE2 Two-Byte (`0F xx`) Decoder

Decodes baseline x86-64 SSE and SSE2 instructions under the `0F` two-byte opcode map:
128-bit and scalar XMM moves, bitwise logic, packed integer arithmetic/comparisons/shuffles/
shifts, scalar IEEE-754 arithmetic/comparisons/conversions, and `LDMXCSR`/`STMXCSR`.
-/

@[expose] public section

namespace X86

/-- Helper to decode a standard `xmm, xmm/m` SSE instruction. -/
def decodeXmmRegRm (pfx : Prefixes) (c : Cursor)
    (mk : XmmReg → XmmRm → Instr) : Option (Instr × Nat) := do
  let (m, c1) ← decodeModRM pfx c
  pure (mk (m.xmmReg pfx) (m.xmmRm pfx), c1.pos)

/-- Helper to decode a packed integer SSE2 instruction requiring the `66` mandatory prefix. -/
def decodePacked66 (pfx : Prefixes) (c : Cursor)
    (op : SsePackedIntOp) : Option (Instr × Nat) :=
  if pfx.ssePfx == .p66 then
    decodeXmmRegRm pfx c (fun dst src => .ssePackedInt op dst src)
  else
    none

/-- Helper to decode a scalar SSE/SSE2 binary FP instruction (`F3` = `SS`, `F2` = `SD`). -/
def decodeScalarFpBin (pfx : Prefixes) (c : Cursor)
    (op : SseFpBinOp) : Option (Instr × Nat) :=
  match pfx.ssePfx with
  | .pF3 => decodeXmmRegRm pfx c (fun dst src => .sseFpBin op .f32 dst src)
  | .pF2 => decodeXmmRegRm pfx c (fun dst src => .sseFpBin op .f64 dst src)
  | _    => none

/-- Decode an SSE/SSE2 instruction given its second opcode byte `op2` (after `0F`).
    Rejects `LOCK` (`F0`) directly (SSE/SSE2 instructions are never lockable). -/
def decodeSse0F (pfx : Prefixes) (op2 : BitVec 8) (c : Cursor) : Option (Instr × Nat) :=
  if pfx.hasLock then none else
  let sp := pfx.ssePfx
  match op2.toNat with
  -- MOVUPS / MOVUPD / MOVSS / MOVSD (load / reg-reg)
  | 0x10 =>
    match sp with
    | .none | .p66 => decodeXmmRegRm pfx c (fun d s => .sseMove128 .movups (.xmm d) s)
    | .pF3         => decodeXmmRegRm pfx c (fun d s => .movss (.xmm d) s)
    | .pF2         => decodeXmmRegRm pfx c (fun d s => .movsd (.xmm d) s)
  -- MOVUPS / MOVUPD / MOVSS / MOVSD (store / reg-reg)
  | 0x11 => do
    let (m, c1) ← decodeModRM pfx c
    let dst := m.xmmRm pfx
    let src := XmmRm.xmm (m.xmmReg pfx)
    match sp with
    | .none | .p66 => pure (.sseMove128 .movups dst src, c1.pos)
    | .pF3         => pure (.movss dst src, c1.pos)
    | .pF2         => pure (.movsd dst src, c1.pos)
  -- MOVAPS / MOVAPD (load / reg-reg)
  | 0x28 =>
    match sp with
    | .none | .p66 => decodeXmmRegRm pfx c (fun d s => .sseMove128 .movaps (.xmm d) s)
    | _            => none
  -- MOVAPS / MOVAPD (store / reg-reg)
  | 0x29 =>
    match sp with
    | .none | .p66 => do
      let (m, c1) ← decodeModRM pfx c
      pure (.sseMove128 .movaps (m.xmmRm pfx) (.xmm (m.xmmReg pfx)), c1.pos)
    | _ => none
  -- CVTSI2SS / CVTSI2SD
  | 0x2A =>
    let srcSz : OpSize := if pfx.rexW then .Q64 else .D32
    match sp with
    | .pF3 => do
      let (m, c1) ← decodeModRM pfx c
      pure (.cvtsi2s .f32 srcSz (m.xmmReg pfx) (m.rmOp pfx false), c1.pos)
    | .pF2 => do
      let (m, c1) ← decodeModRM pfx c
      pure (.cvtsi2s .f64 srcSz (m.xmmReg pfx) (m.rmOp pfx false), c1.pos)
    | _ => none
  -- CVTTSS2SI / CVTTSD2SI
  | 0x2C =>
    let dstSz : OpSize := if pfx.rexW then .Q64 else .D32
    match sp with
    | .pF3 => do
      let (m, c1) ← decodeModRM pfx c
      pure (.cvtts2si .f32 dstSz (m.reg64 pfx) (m.xmmRm pfx), c1.pos)
    | .pF2 => do
      let (m, c1) ← decodeModRM pfx c
      pure (.cvtts2si .f64 dstSz (m.reg64 pfx) (m.xmmRm pfx), c1.pos)
    | _ => none
  -- CVTSS2SI / CVTSD2SI
  | 0x2D =>
    let dstSz : OpSize := if pfx.rexW then .Q64 else .D32
    match sp with
    | .pF3 => do
      let (m, c1) ← decodeModRM pfx c
      pure (.cvts2si .f32 dstSz (m.reg64 pfx) (m.xmmRm pfx), c1.pos)
    | .pF2 => do
      let (m, c1) ← decodeModRM pfx c
      pure (.cvts2si .f64 dstSz (m.reg64 pfx) (m.xmmRm pfx), c1.pos)
    | _ => none
  -- UCOMISS / UCOMISD
  | 0x2E =>
    match sp with
    | .none => decodeXmmRegRm pfx c (fun l r => .sseFpCmp false .f32 l r)
    | .p66  => decodeXmmRegRm pfx c (fun l r => .sseFpCmp false .f64 l r)
    | _     => none
  -- COMISS / COMISD
  | 0x2F =>
    match sp with
    | .none => decodeXmmRegRm pfx c (fun l r => .sseFpCmp true .f32 l r)
    | .p66  => decodeXmmRegRm pfx c (fun l r => .sseFpCmp true .f64 l r)
    | _     => none
  -- SQRTSS / SQRTSD
  | 0x51 =>
    match sp with
    | .pF3 => decodeXmmRegRm pfx c (fun d s => .sseFpSqrt .f32 d s)
    | .pF2 => decodeXmmRegRm pfx c (fun d s => .sseFpSqrt .f64 d s)
    | _    => none
  -- ANDPS / ANDPD
  | 0x54 =>
    match sp with
    | .none => decodeXmmRegRm pfx c (fun d s => .sseBitwise .andps d s)
    | .p66  => decodeXmmRegRm pfx c (fun d s => .sseBitwise .andpd d s)
    | _     => none
  -- ANDNPS / ANDNPD
  | 0x55 =>
    match sp with
    | .none => decodeXmmRegRm pfx c (fun d s => .sseBitwise .andnps d s)
    | .p66  => decodeXmmRegRm pfx c (fun d s => .sseBitwise .andnpd d s)
    | _     => none
  -- ORPS / ORPD
  | 0x56 =>
    match sp with
    | .none => decodeXmmRegRm pfx c (fun d s => .sseBitwise .orps d s)
    | .p66  => decodeXmmRegRm pfx c (fun d s => .sseBitwise .orpd d s)
    | _     => none
  -- XORPS / XORPD
  | 0x57 =>
    match sp with
    | .none => decodeXmmRegRm pfx c (fun d s => .sseBitwise .xorps d s)
    | .p66  => decodeXmmRegRm pfx c (fun d s => .sseBitwise .xorpd d s)
    | _     => none
  -- Scalar FP binary ops & precision conversions
  | 0x58 => decodeScalarFpBin pfx c .add
  | 0x59 => decodeScalarFpBin pfx c .mul
  | 0x5A =>
    match sp with
    | .pF3 => decodeXmmRegRm pfx c (fun d s => .cvtss2sd d s)
    | .pF2 => decodeXmmRegRm pfx c (fun d s => .cvtsd2ss d s)
    | _    => none
  | 0x5C => decodeScalarFpBin pfx c .sub
  | 0x5D => decodeScalarFpBin pfx c .min
  | 0x5E => decodeScalarFpBin pfx c .div
  | 0x5F => decodeScalarFpBin pfx c .max
  -- Packed integer unpack & compare
  | 0x60 => decodePacked66 pfx c (.punpckl .b8)
  | 0x61 => decodePacked66 pfx c (.punpckl .w16)
  | 0x62 => decodePacked66 pfx c (.punpckl .d32)
  | 0x64 => decodePacked66 pfx c (.pcmpgt .b8)
  | 0x65 => decodePacked66 pfx c (.pcmpgt .w16)
  | 0x66 => decodePacked66 pfx c (.pcmpgt .d32)
  | 0x68 => decodePacked66 pfx c (.punpckh .b8)
  | 0x69 => decodePacked66 pfx c (.punpckh .w16)
  | 0x6A => decodePacked66 pfx c (.punpckh .d32)
  | 0x6C => decodePacked66 pfx c (.punpckl .q64)
  | 0x6D => decodePacked66 pfx c (.punpckh .q64)
  -- MOVD / MOVQ (GP/mem -> XMM)
  | 0x6E =>
    if sp == .p66 then do
      let (m, c1) ← decodeModRM pfx c
      if pfx.rexW then
        pure (.movqToXmm (m.xmmReg pfx) (m.rmOp pfx false), c1.pos)
      else
        pure (.movdToXmm (m.xmmReg pfx) (m.rmOp pfx false), c1.pos)
    else none
  -- MOVDQA / MOVDQU (load / reg-reg)
  | 0x6F =>
    match sp with
    | .p66 => decodeXmmRegRm pfx c (fun d s => .sseMove128 .movdqa (.xmm d) s)
    | .pF3 => decodeXmmRegRm pfx c (fun d s => .sseMove128 .movdqu (.xmm d) s)
    | _    => none
  -- PSHUFD / PSHUFLW / PSHUFHW
  | 0x70 =>
    let op? : Option SseShuffleOp :=
      match sp with
      | .p66 => some .pshufd
      | .pF2 => some .pshuflw
      | .pF3 => some .pshufhw
      | .none => none
    match op? with
    | none => none
    | some op => do
      let (m, c1) ← decodeModRM pfx c
      let (imm, c2) ← c1.readU8
      pure (.sseShuffle op (m.xmmReg pfx) (m.xmmRm pfx) imm, c2.pos)
  -- Packed integer immediate shifts (Group 12/13/14: 66 0F 71/72/73, mod == 3)
  | 0x71 =>
    if sp == .p66 then do
      let (m, c1) ← decodeModRM pfx c
      if !m.isReg then none
      else
        let op ← match m.regBits.toNat with
          | 2 => some (SseShiftOp.psrl .w16)
          | 4 => some (SseShiftOp.psra .w16)
          | 6 => some (SseShiftOp.psll .w16)
          | _ => none
        let (imm, c2) ← c1.readU8
        pure (.sseShiftImm op (XmmReg.ofRexBit pfx.rexB m.rmBits) imm, c2.pos)
    else none
  | 0x72 =>
    if sp == .p66 then do
      let (m, c1) ← decodeModRM pfx c
      if !m.isReg then none
      else
        let op ← match m.regBits.toNat with
          | 2 => some (SseShiftOp.psrl .d32)
          | 4 => some (SseShiftOp.psra .d32)
          | 6 => some (SseShiftOp.psll .d32)
          | _ => none
        let (imm, c2) ← c1.readU8
        pure (.sseShiftImm op (XmmReg.ofRexBit pfx.rexB m.rmBits) imm, c2.pos)
    else none
  | 0x73 =>
    if sp == .p66 then do
      let (m, c1) ← decodeModRM pfx c
      if !m.isReg then none
      else
        let op ← match m.regBits.toNat with
          | 2 => some (SseShiftOp.psrl .q64)
          | 3 => some SseShiftOp.psrldq
          | 6 => some (SseShiftOp.psll .q64)
          | 7 => some SseShiftOp.pslldq
          | _ => none
        let (imm, c2) ← c1.readU8
        pure (.sseShiftImm op (XmmReg.ofRexBit pfx.rexB m.rmBits) imm, c2.pos)
    else none
  -- PCMPEQB / PCMPEQW / PCMPEQD
  | 0x74 => decodePacked66 pfx c (.pcmpeq .b8)
  | 0x75 => decodePacked66 pfx c (.pcmpeq .w16)
  | 0x76 => decodePacked66 pfx c (.pcmpeq .d32)
  -- MOVD/MOVQ (XMM -> GP/mem) or MOVQ (xmm/m64 -> xmm)
  | 0x7E =>
    match sp with
    | .p66 => do
      let (m, c1) ← decodeModRM pfx c
      if pfx.rexW then
        pure (.movqFromXmm (m.rmOp pfx false) (m.xmmReg pfx), c1.pos)
      else
        pure (.movdFromXmm (m.rmOp pfx false) (m.xmmReg pfx), c1.pos)
    | .pF3 =>
      decodeXmmRegRm pfx c (fun d s => .movqXmm (.xmm d) s)
    | _ => none
  -- MOVDQA / MOVDQU (store / reg-reg)
  | 0x7F =>
    match sp with
    | .p66 => do
      let (m, c1) ← decodeModRM pfx c
      pure (.sseMove128 .movdqa (m.xmmRm pfx) (.xmm (m.xmmReg pfx)), c1.pos)
    | .pF3 => do
      let (m, c1) ← decodeModRM pfx c
      pure (.sseMove128 .movdqu (m.xmmRm pfx) (.xmm (m.xmmReg pfx)), c1.pos)
    | _ => none
  -- PINSRW (66 0F C4)
  | 0xC4 =>
    if sp == .p66 then do
      let (m, c1) ← decodeModRM pfx c
      let (imm, c2) ← c1.readU8
      pure (.pinsrw (m.xmmReg pfx) (m.rmOp pfx false) imm, c2.pos)
    else none
  -- PEXTRW (66 0F C5, mod == 3)
  | 0xC5 =>
    if sp == .p66 then do
      let (m, c1) ← decodeModRM pfx c
      if !m.isReg then none
      else
        let (imm, c2) ← c1.readU8
        pure (.pextrw (m.reg64 pfx) (XmmReg.ofRexBit pfx.rexB m.rmBits) imm, c2.pos)
    else none
  -- Packed integer register shifts & arithmetic/logic
  | 0xD1 => if sp == .p66 then decodeXmmRegRm pfx c (fun d s => .sseShiftReg (.psrl .w16) d s) else none
  | 0xD2 => if sp == .p66 then decodeXmmRegRm pfx c (fun d s => .sseShiftReg (.psrl .d32) d s) else none
  | 0xD3 => if sp == .p66 then decodeXmmRegRm pfx c (fun d s => .sseShiftReg (.psrl .q64) d s) else none
  | 0xD4 => decodePacked66 pfx c (.padd .q64)
  -- MOVQ (66 0F D6: xmm -> xmm/m64)
  | 0xD6 =>
    if sp == .p66 then do
      let (m, c1) ← decodeModRM pfx c
      pure (.movqXmm (m.xmmRm pfx) (.xmm (m.xmmReg pfx)), c1.pos)
    else none
  -- PMOVMSKB (66 0F D7, mod == 3)
  | 0xD7 =>
    if sp == .p66 then do
      let (m, c1) ← decodeModRM pfx c
      if !m.isReg then none
      else pure (.pmovmskb (m.reg64 pfx) (XmmReg.ofRexBit pfx.rexB m.rmBits), c1.pos)
    else none
  | 0xDA => decodePacked66 pfx c .pminub
  | 0xDB => if sp == .p66 then decodeXmmRegRm pfx c (fun d s => .sseBitwise .pand d s) else none
  | 0xDE => decodePacked66 pfx c .pmaxub
  | 0xDF => if sp == .p66 then decodeXmmRegRm pfx c (fun d s => .sseBitwise .pandn d s) else none
  | 0xE0 => decodePacked66 pfx c .pavgb
  | 0xE1 => if sp == .p66 then decodeXmmRegRm pfx c (fun d s => .sseShiftReg (.psra .w16) d s) else none
  | 0xE2 => if sp == .p66 then decodeXmmRegRm pfx c (fun d s => .sseShiftReg (.psra .d32) d s) else none
  | 0xEB => if sp == .p66 then decodeXmmRegRm pfx c (fun d s => .sseBitwise .por d s) else none
  | 0xEF => if sp == .p66 then decodeXmmRegRm pfx c (fun d s => .sseBitwise .pxor d s) else none
  | 0xF1 => if sp == .p66 then decodeXmmRegRm pfx c (fun d s => .sseShiftReg (.psll .w16) d s) else none
  | 0xF2 => if sp == .p66 then decodeXmmRegRm pfx c (fun d s => .sseShiftReg (.psll .d32) d s) else none
  | 0xF3 => if sp == .p66 then decodeXmmRegRm pfx c (fun d s => .sseShiftReg (.psll .q64) d s) else none
  | 0xF8 => decodePacked66 pfx c (.psub .b8)
  | 0xF9 => decodePacked66 pfx c (.psub .w16)
  | 0xFA => decodePacked66 pfx c (.psub .d32)
  | 0xFB => decodePacked66 pfx c (.psub .q64)
  | 0xFC => decodePacked66 pfx c (.padd .b8)
  | 0xFD => decodePacked66 pfx c (.padd .w16)
  | 0xFE => decodePacked66 pfx c (.padd .d32)
  | _    => none

/-- Decode an SSE1–SSE4.2 instruction under the `0F` two-byte opcode map, combining baseline
    `DecodeSse` (`decodeSse0FBase`) with extended `DecodeSseExt` (`decodeSse0FExt`). -/
def decodeSse0FAll (pfx : Prefixes) (op2 : BitVec 8) (c : Cursor) : Option (Instr × Nat) :=
  match decodeSse0F pfx op2 c with
  | some r => some r
  | none   => decodeSse0FExt pfx op2 c

end X86
