/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Base64SimdX86.Generated.Base64X86Atoms
public import CaseStudies.Base64SimdX86.Proofs.StreamContract
public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit

import CaseStudies.Base64SimdX86.Generated.Base64X86Ssse3EncodeCerts
import CaseStudies.Base64SimdX86.Proofs.DataTables
import CaseStudies.Base64SimdX86.Proofs.Base64StreamBridge
import CaseStudies.Base64SimdX86.Proofs.Base64SimdPure
import ProofLib.Core.Pure.Bytes
import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Program.Tiers
import ProofLib.X86.Sep.Tactics

/-!
# SSSE3 Base64 Stream Encoder Proof (`CaseStudies.Base64SimdX86.Proofs.Ssse3Encode`)

- **Layer / Role**: Untrusted machine-code proof (`CaseStudies.Base64SimdX86:Proof`).
- **Main theorem**: `base64_stream_encode_ssse3_fnSpecAt`, proving that the compiled
  `base64_stream_encode_ssse3` code atom satisfies `StreamContract.streamEncodeFnSpec` over
  an arbitrary `pl : LinkPlacement` whenever `c.ssse3 = true`.
- **Architecture**:
  1. Register local Tier-1 `@[local buf_isa_raw]` steppers for the 9 SSSE3/SSE2 SIMD `RawId`s
     used by the encoder (`pshufb`, `pand`, `por`, `pcmpgtb`, `paddb`, `psubb`, `pmulhuw`,
     `pmullw`, `psubusb`) over `x86SimdBufRawSem`.
  2. Prove the 38-block lowered V4 CFG bottom-up in pure Tier-1 `BufReaches` (`Mem2RegPlan.empty`):
     - Epilogue (`B37`) and bytewise Duff tail (`B28..B36`, `rem ≤ 3`);
     - 12-bit table scalar tail (`B13..B27`, `rem1 ≤ 15`, where the 8x loop `B15..B16` is
       mathematically unreachable);
     - SSSE3 12-to-16 byte tails (`B7..B12`) and 8x-unrolled SSSE3 loop (`B6`, `BufReaches.loop_nat`);
     - Entry dispatch and 8x constant load (`B0..B5`).
  3. Bridge `base64_stream_encode_ssse3LowerCert` under `ctx ∗ X86.cpuOwn c` via
     `FnSpec.of_wpFnTerm_ctx` + `wpFnTerm_of_wpPromotedBlock_noKept` +
     `wpPromotedBlock_of_bufReaches`, then peel persistent `X86.cpuOwn c` from `streamEncodeFnSpec`.
-/

set_option autoImplicit false

namespace CaseStudies.Base64SimdX86.Proofs.Ssse3Encode

open _root_.X86 (CpuProfile)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering
open CaseStudies.Base64SimdX86
open CaseStudies.Base64SimdX86.X86
open CaseStudies.Base64SimdX86.Generated.Base64X86Ssse3EncodeCerts
open CaseStudies.Base64SimdX86.Proofs
open CaseStudies.Base64SimdX86.Proofs.DataTables
open CaseStudies.Base64SimdX86.Proofs.Base64SimdPure
open CaseStudies.Base64SimdX86.Proofs.Base64StreamBridge
open scoped X86.SepNotation

/-! ## 1. Tier-1 `BufRawSem` & Local SSSE3 `@[local buf_isa_raw]` Steppers -/

private def x86SimdBufRawSem : BufRawSem where
  rawTable := x86RawTable
  rawRel r ins outs := ∃ cfg : X86CallCfg, x86RawRel cfg r ins outs

private instance instBufRawSoundX86Simd (cfg : X86CallCfg) :
    BufRawSound x86SimdBufRawSem x86V4Arch cfg where
  rawTable_ok _ _ _ _ h := ⟨_, _, _, h, rfl⟩
  rawRel_ok _ _ _ _ _ _ _ h := ⟨cfg, h⟩

section LocalSsse3RawSteppers

variable {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
  {argVars : List VarId} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
  {k : List Val → RegEnv → FuncM α} {m : BufMem} {Q : α → BufMem → Prop}

private theorem buf_step_x86_det1
    {id : RawId} {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    {ins : List Val} {out : Val}
    (hTab : x86RawTable id = some (eff, timing, retTys))
    (hIns : envGetList env argVars = ins)
    (hDet : ∀ cfg outs', x86RawRel cfg id ins outs' → outs' = [out])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (out :: env) regs k) Q x86SimdBufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw id argVars) :: rest) env regs k) Q x86SimdBufRawSem :=
  buf_step_isaRaw_det1 (raw := x86SimdBufRawSem) hTab hIns (fun outs' ⟨cfg, hc⟩ => hDet cfg outs' hc) hCont

@[local buf_isa_raw 11]
private theorem buf_step_x86_pshufb {a b : BitVec 128}
    (hIns : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (X86.computePackedIntExt .pshufb a b) :: env) regs k) Q x86SimdBufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 11 argVars) :: rest) env regs k) Q x86SimdBufRawSem :=
  buf_step_x86_det1 rfl hIns (fun _ _ h => by simpa [x86RawRel, argAt, Val.as128] using h) hCont

@[local buf_isa_raw 12]
private theorem buf_step_x86_pand {a b : BitVec 128}
    (hIns : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (a &&& b) :: env) regs k) Q x86SimdBufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 12 argVars) :: rest) env regs k) Q x86SimdBufRawSem :=
  buf_step_x86_det1 rfl hIns (fun _ _ h => by simpa [x86RawRel, argAt, Val.as128] using h) hCont

@[local buf_isa_raw 13]
private theorem buf_step_x86_por {a b : BitVec 128}
    (hIns : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (a ||| b) :: env) regs k) Q x86SimdBufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 13 argVars) :: rest) env regs k) Q x86SimdBufRawSem :=
  buf_step_x86_det1 rfl hIns (fun _ _ h => by simpa [x86RawRel, argAt, Val.as128] using h) hCont

@[local buf_isa_raw 28]
private theorem buf_step_x86_pcmpgtb {a b : BitVec 128}
    (hIns : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (X86.computePackedInt (.pcmpgt .b8) a b) :: env) regs k) Q x86SimdBufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 28 argVars) :: rest) env regs k) Q x86SimdBufRawSem :=
  buf_step_x86_det1 rfl hIns (fun _ _ h => by simpa [x86RawRel, argAt, Val.as128] using h) hCont

@[local buf_isa_raw 32]
private theorem buf_step_x86_paddb {a b : BitVec 128}
    (hIns : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (X86.computePackedInt (.padd .b8) a b) :: env) regs k) Q x86SimdBufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 32 argVars) :: rest) env regs k) Q x86SimdBufRawSem :=
  buf_step_x86_det1 rfl hIns (fun _ _ h => by simpa [x86RawRel, argAt, Val.as128] using h) hCont

@[local buf_isa_raw 36]
private theorem buf_step_x86_psubb {a b : BitVec 128}
    (hIns : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (X86.computePackedInt (.psub .b8) a b) :: env) regs k) Q x86SimdBufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 36 argVars) :: rest) env regs k) Q x86SimdBufRawSem :=
  buf_step_x86_det1 rfl hIns (fun _ _ h => by simpa [x86RawRel, argAt, Val.as128] using h) hCont

@[local buf_isa_raw 111]
private theorem buf_step_x86_pmulhuw {a b : BitVec 128}
    (hIns : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (X86.computePackedIntExt .pmulhuw a b) :: env) regs k) Q x86SimdBufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 111 argVars) :: rest) env regs k) Q x86SimdBufRawSem :=
  buf_step_x86_det1 rfl hIns (fun _ _ h => by simpa [x86RawRel, argAt, Val.as128] using h) hCont

@[local buf_isa_raw 112]
private theorem buf_step_x86_pmullw {a b : BitVec 128}
    (hIns : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (X86.computePackedIntExt .pmullw a b) :: env) regs k) Q x86SimdBufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 112 argVars) :: rest) env regs k) Q x86SimdBufRawSem :=
  buf_step_x86_det1 rfl hIns (fun _ _ h => by simpa [x86RawRel, argAt, Val.as128] using h) hCont

@[local buf_isa_raw 113]
private theorem buf_step_x86_psubusb {a b : BitVec 128}
    (hIns : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (X86.computePackedIntExt .psubusb a b) :: env) regs k) Q x86SimdBufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 113 argVars) :: rest) env regs k) Q x86SimdBufRawSem :=
  buf_step_x86_det1 rfl hIns (fun _ _ h => by simpa [x86RawRel, argAt, Val.as128] using h) hCont

end LocalSsse3RawSteppers

/-! ## 2. Pure Arithmetic, SIMD Equivalence, & Buffer Helpers -/

private theorem paddb_comm (a b : BitVec 128) :
    X86.computePackedInt (.padd .b8) a b = X86.computePackedInt (.padd .b8) b a := by
  apply eq_of_xmmLane_eq (w := 8) (by decide) (by decide)
  intro i hi
  simp only [X86.computePackedInt, X86.SseElemSize.bits, X86.SseElemSize.lanes]
  rw [xmmLane_packLanes (by decide) hi (by omega), xmmLane_packLanes (by decide) hi (by omega)]
  exact BitVec.add_comm _ _

private theorem mulhU_magic_div (x : Nat) (hx : x < 2 ^ 61) :
    ((x * 0xaaaaaaaaaaaaaaab) / 2 ^ 64) / 2 = x / 3 := by
  have hq : x = 3 * (x / 3) + x % 3 := (Nat.div_add_mod x 3).symm
  have hr : x % 3 < 3 := Nat.mod_lt x (by decide)
  omega

private theorem mulhU_magic_div12 (x : Nat) (hx : x < 2 ^ 61) :
    ((x * 0xaaaaaaaaaaaaaaab) / 2 ^ 64) / 8 = x / 12 := by
  have h := mulhU_magic_div x hx
  omega

private theorem mulhU_magic_div96 (x : Nat) (hx : x < 2 ^ 61) :
    ((x * 0xaaaaaaaaaaaaaaab) / 2 ^ 64) / 64 = x / 96 := by
  have h := mulhU_magic_div x hx
  omega

private theorem mulhU_magic_div3_bv {x : Nat} (hx : x < 2 ^ 61) :
    evalBinOp .mulhU .w64 (BitVec.ofNat 64 x) 0xaaaaaaaaaaaaaaab#64 >>> 1 = BitVec.ofNat 64 (x / 3) := by
  apply BitVec.eq_of_toNat_eq
  simp only [evalBinOp, W.bits, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have h1 : x % 2 ^ 64 = x := Nat.mod_eq_of_lt (by omega)
  have h2 : (0xaaaaaaaaaaaaaaab : Nat) % 2 ^ 64 = 0xaaaaaaaaaaaaaaab := by decide
  rw [h1, h2]
  have hlt : x * 0xaaaaaaaaaaaaaaab / 2 ^ 64 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt, show (2 ^ 1 : Nat) = 2 by decide, mulhU_magic_div x hx]
  exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem mulhU_magic_div12_bv {x : Nat} (hx : x < 2 ^ 61) :
    evalBinOp .mulhU .w64 (BitVec.ofNat 64 x) 0xaaaaaaaaaaaaaaab#64 >>> 3 = BitVec.ofNat 64 (x / 12) := by
  apply BitVec.eq_of_toNat_eq
  simp only [evalBinOp, W.bits, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have h1 : x % 2 ^ 64 = x := Nat.mod_eq_of_lt (by omega)
  have h2 : (0xaaaaaaaaaaaaaaab : Nat) % 2 ^ 64 = 0xaaaaaaaaaaaaaaab := by decide
  rw [h1, h2]
  have hlt : x * 0xaaaaaaaaaaaaaaab / 2 ^ 64 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt, show (2 ^ 3 : Nat) = 8 by decide, mulhU_magic_div12 x hx]
  exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem mulhU_magic_div96_bv {x : Nat} (hx : x < 2 ^ 61) :
    evalBinOp .mulhU .w64 (BitVec.ofNat 64 x) 0xaaaaaaaaaaaaaaab#64 >>> 6 = BitVec.ofNat 64 (x / 96) := by
  apply BitVec.eq_of_toNat_eq
  simp only [evalBinOp, W.bits, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have h1 : x % 2 ^ 64 = x := Nat.mod_eq_of_lt (by omega)
  have h2 : (0xaaaaaaaaaaaaaaab : Nat) % 2 ^ 64 = 0xaaaaaaaaaaaaaaab := by decide
  rw [h1, h2]
  have hlt : x * 0xaaaaaaaaaaaaaaab / 2 ^ 64 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt, show (2 ^ 6 : Nat) = 64 by decide, mulhU_magic_div96 x hx]
  exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem bv64_add_neg_ofNat {x k : Nat} (hk : k ≤ x) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x + (0#64 - BitVec.ofNat 64 k) = BitVec.ofNat 64 (x - k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : x - k < 2 ^ 64)]
  omega

private theorem bv64_add_neg1 {x : Nat} (h1 : 1 ≤ x) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x + 0xffffffffffffffff#64 = BitVec.ofNat 64 (x - 1) := by
  rw [show (0xffffffffffffffff#64 : BitVec 64) = 0#64 - BitVec.ofNat 64 1 by decide]
  exact bv64_add_neg_ofNat h1 hx

private theorem bv64_add_neg4 {x : Nat} (h4 : 4 ≤ x) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x + 0xfffffffffffffffc#64 = BitVec.ofNat 64 (x - 4) := by
  rw [show (0xfffffffffffffffc#64 : BitVec 64) = 0#64 - BitVec.ofNat 64 4 by decide]
  exact bv64_add_neg_ofNat h4 hx

private theorem bv64_sub_neg128 (p : BitVec 64) : p - 0xffffffffffffff80#64 = p + 128#64 := by
  rw [show (0xffffffffffffff80#64 : BitVec 64) = -(128#64) by decide, BitVec.sub_neg]

private theorem bv64_trunc8_and_bit_eq_zero (q k : Nat) (hk : k < 8) :
    ((BitVec.ofNat 64 q).truncate 8 &&& BitVec.ofNat 8 (2 ^ k) == 0#8) = decide ((q / 2 ^ k) % 2 = 0) := by
  have hMod : ((BitVec.ofNat 64 q).truncate 8 &&& BitVec.ofNat 8 (2 ^ k)).toNat =
      if (q / 2 ^ k) % 2 = 0 then 0 else 2 ^ k := by
    have hpow : 2 ^ k < 256 := by
      have : 2 ^ k ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hToNat : ((BitVec.ofNat 64 q).truncate 8).toNat = q % 256 := by
      simp [BitVec.truncate]
    rw [BitVec.toNat_and, hToNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpow]
    have hTest : (q % 256).testBit k = decide ((q / 2 ^ k) % 2 = 1) := by
      rw [show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow,
          decide_eq_true hk, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
    have hAnd : (q % 256 &&& 2 ^ k) = if (q % 256).testBit k then 2 ^ k else 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hi : k = i
      · subst hi; cases hB : (q % 256).testBit k <;> simp
      · cases hB : (q % 256).testBit k <;> simp [hi]
    rw [hAnd, hTest]
    by_cases h0 : (q / 2 ^ k) % 2 = 0
    · simp [h0]
    · have h1 : (q / 2 ^ k) % 2 = 1 := by omega
      simp [h1]
  by_cases h0 : (q / 2 ^ k) % 2 = 0
  · simp only [h0, decide_true, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [hMod]
    simp [h0]
  · simp only [h0, decide_false, beq_eq_false_iff_ne]
    intro hEq
    have hZ := congrArg BitVec.toNat hEq
    simp only [hMod, h0, ↓reduceIte] at hZ
    have hZ0 : (0#8 : BitVec 8).toNat = 0 := rfl
    rw [hZ0] at hZ
    have : 0 < 2 ^ k := Nat.two_pow_pos k
    omega

private theorem bv64_align16_and_eq_zero {a : BitVec 64} (h : a.toNat % 16 = 0) :
    (a &&& 15#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have h15 : (15#64 : BitVec 64).toNat = 15 := rfl
  have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
  rw [h15, h0, show (15 : Nat) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  exact h

private theorem updateBytes_take_append {bs pfx chunk : List (BitVec 8)} {pos : Nat}
    (hPos : pos + chunk.length ≤ bs.length) (hTake : bs.take pos = pfx) :
    (updateBytes bs pos chunk).length = bs.length ∧
    (updateBytes bs pos chunk).take (pos + chunk.length) = pfx ++ chunk := by
  have hPfxLen : pfx.length = pos := by
    rw [← hTake, List.length_take]; omega
  refine ⟨?_, ?_⟩
  · simp only [updateBytes, List.length_append, List.length_take, List.length_drop]
    omega
  · simp only [updateBytes, hTake]
    have hLen : (pfx ++ chunk).length = pos + chunk.length := by
      rw [List.length_append, hPfxLen]
    rw [List.take_append_of_le_length (by omega), ← hLen, List.take_length]

private theorem updateBytes_w8_take_append {bs pfx : List (BitVec 8)} {pos : Nat} {b : BitVec 8}
    (hPos : pos + 1 ≤ bs.length) (hTake : bs.take pos = pfx) :
    (updateBytes bs pos [b]).length = bs.length ∧
    (updateBytes bs pos [b]).take (pos + 1) = pfx ++ [b] :=
  updateBytes_take_append (chunk := [b]) hPos hTake

private theorem encode_take_length {src : List (BitVec 8)} {off : Nat}
    (h3 : off % 3 = 0) (hoff : off ≤ src.length) :
    (Base64.encode (src.take off)).length = (off / 3) * 4 := by
  have hlen : (src.take off).length = off := by rw [List.length_take]; omega
  have h := streamEncodePrefix_length (src.take off)
  have hEq : streamEncodePrefix (src.take off) = Base64.encode (src.take off) := by
    have hf := streamEncode_final_eq_encode (src.take off)
    have hrem : streamEncodeRemBytes (src.take off) = 0 := by
      simp [streamEncodeRemBytes, hlen, h3]
    simpa [hrem, streamEncodeFinalSuffix] using hf
  rw [← hEq, h, hlen, h3, Nat.add_zero]

private theorem encode_take_add {src : List (BitVec 8)} {off k : Nat}
    (h3 : off % 3 = 0) (hk3 : k % 3 = 0) (hoff : off + k ≤ src.length) :
    Base64.encode (src.take off) ++ Base64.encode ((src.drop off).take k) =
      Base64.encode (src.take (off + k)) := by
  have hsplit : src.take (off + k) = src.take off ++ (src.drop off).take k :=
    List.take_add (l := src) (i := off) (j := k)
  have hlen1 : (src.take off).length % 3 = 0 := by
    rw [List.length_take]; omega
  have hlen2 : ((src.drop off).take k).length % 3 = 0 := by
    rw [List.length_take, List.length_drop]; omega
  have hA := streamEncodePrefix_append_triplets (src.take off) ((src.drop off).take k) hlen1
  have h1 : streamEncodePrefix (src.take (off + k)) = Base64.encode (src.take (off + k)) := by
    have hf := streamEncode_final_eq_encode (src.take (off + k))
    have hrem : streamEncodeRemBytes (src.take (off + k)) = 0 := by
      simp [streamEncodeRemBytes, List.length_take]; omega
    simpa [hrem, streamEncodeFinalSuffix] using hf
  have h2 : streamEncodePrefix ((src.drop off).take k) = Base64.encode ((src.drop off).take k) := by
    have hf := streamEncode_final_eq_encode ((src.drop off).take k)
    have hrem : streamEncodeRemBytes ((src.drop off).take k) = 0 := by
      simp [streamEncodeRemBytes, List.length_take, List.length_drop]; omega
    simpa [hrem, streamEncodeFinalSuffix] using hf
  rw [← h1, hsplit, hA, h2]

private theorem enc12Bit_idx1_eq (be : BitVec 32) :
    (be >>> 20).zeroExtend 64 + (be >>> 20).zeroExtend 64 =
      BitVec.ofNat 64 (2 * ((be >>> 20).truncate 12).toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : (be >>> 20).toNat < 4096 := by
    have := be.isLt
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  omega

private theorem enc12Bit_mask_bit (j : Nat) (hj : j < 31) :
    (0x1ffe#32 : BitVec 32).getLsbD (j + 1) = (0xfff#32 : BitVec 32).getLsbD j := by
  revert j hj; decide

private theorem enc12Bit_idx2_eq (be : BitVec 32) :
    (((be >>> 7) &&& 0x1ffe#32).zeroExtend 64) =
      BitVec.ofNat 64 (2 * (((be >>> 8) &&& 0xfff#32).truncate 12).toNat) := by
  have hEq : (be >>> 7) &&& 0x1ffe#32 = ((be >>> 8) &&& 0xfff#32) <<< 1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    cases i with
    | zero =>
      simp only [Nat.add_zero, show (0x1ffe#32 : BitVec 32).getLsbD 0 = false by decide,
        Bool.and_false]
      rfl
    | succ j =>
      have hj : j < 31 := by omega
      have hmask := enc12Bit_mask_bit j hj
      have h78 : 7 + (j + 1) = 8 + j := by omega
      rw [h78, hmask, Nat.add_sub_cancel, decide_eq_true hi, decide_eq_false (by omega : ¬(j + 1 < 1))]
      simp
  have hlt : ((be >>> 8) &&& 0xfff#32).toNat < 4096 := by
    rw [BitVec.toNat_and, show (0xfff#32 : BitVec 32).toNat = 2 ^ 12 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [hEq]
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat]
  omega

private theorem getD_drop_take {xs : List (BitVec 8)} {off n k : Nat} (hk : k < n) :
    ((xs.drop off).take n).getD k 0#8 = xs.getD (off + k) 0#8 := by
  simp [List.getD, List.getElem?_drop, hk]

private theorem word32OfBytesLE_drop_take (src : List (BitVec 8)) (off : Nat) :
    AsmCore.word32OfBytesLE ((src.drop off).take 4) 0 = AsmCore.word32OfBytesLE src off := by
  simp only [AsmCore.word32OfBytesLE, Nat.zero_add,
    getD_drop_take (by omega : 0 < 4), getD_drop_take (by omega : 1 < 4),
    getD_drop_take (by omega : 2 < 4), getD_drop_take (by omega : 3 < 4), Nat.add_zero]

private theorem word128OfBytesLE_drop_take (src : List (BitVec 8)) (off : Nat) :
    AsmCore.word128OfBytesLE ((src.drop off).take 16) 0 = AsmCore.word128OfBytesLE src off := by
  simp only [AsmCore.word128OfBytesLE, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE,
    Nat.zero_add, Nat.add_assoc,
    getD_drop_take (by omega : 0 < 16), getD_drop_take (by omega : 1 < 16),
    getD_drop_take (by omega : 2 < 16), getD_drop_take (by omega : 3 < 16),
    getD_drop_take (by omega : 4 < 16), getD_drop_take (by omega : 5 < 16),
    getD_drop_take (by omega : 6 < 16), getD_drop_take (by omega : 7 < 16),
    getD_drop_take (by omega : 8 < 16), getD_drop_take (by omega : 9 < 16),
    getD_drop_take (by omega : 10 < 16), getD_drop_take (by omega : 11 < 16),
    getD_drop_take (by omega : 12 < 16), getD_drop_take (by omega : 13 < 16),
    getD_drop_take (by omega : 14 < 16), getD_drop_take (by omega : 15 < 16), Nat.add_zero]

private theorem encode_write_bounds_general {n off : Nat}
    (h3 : off % 3 = 0) (h16 : off + 16 ≤ n) :
    (off / 3) * 4 + 16 ≤ Base64.encodedLen n :=
  (encode_write_bounds h3).2.2.1 h16

private theorem encode_write_bounds_4 {n off : Nat}
    (h3 : off % 3 = 0) (h4 : off + 4 ≤ n) :
    (off / 3) * 4 + 4 ≤ Base64.encodedLen n :=
  (encode_write_bounds h3).1 h4

private theorem encodedLen_le_2p64 {n : Nat} (hn : n < 2 ^ 61) :
    Base64.encodedLen n ≤ 2 ^ 64 := by
  simp only [Base64.encodedLen]
  omega

private theorem ssse3_write_step {src outBuf : List (BitVec 8)} {off : Nat}
    (h3 : off % 3 = 0) (hoff : off + 16 ≤ src.length)
    (hOutLen : outBuf.length = Base64.encodedLen src.length)
    (hTake : outBuf.take ((off / 3) * 4) = Base64.encode (src.take off)) :
    let v := AsmCore.word128OfBytesLE src off
    let chunk := AsmCore.leBytes128 (encTranslate128 (encReshuffle128 encShufMaskLo0 v))
    let outBuf' := updateBytes outBuf ((off / 3) * 4) chunk
    outBuf'.length = Base64.encodedLen src.length ∧
    outBuf'.take (((off + 12) / 3) * 4) = Base64.encode (src.take (off + 12)) := by
  intro v chunk outBuf'
  have hsliceLen : ((src.drop off).take 16).length = 16 := by
    rw [List.length_take, List.length_drop]; omega
  have hvEq : v = AsmCore.word128OfBytesLE ((src.drop off).take 16) 0 :=
    (word128OfBytesLE_drop_take src off).symm
  have hv : xmmBytes v = (src.drop off).take 16 := by
    rw [hvEq]
    exact xmmBytes_word128OfBytesLE hsliceLen
  have hStep := (ssse3_enc_step_slice hoff hv).1
  have hChunkLen : chunk.length = 16 := by
    change (AsmCore.leBytes128 _).length = 16
    simp [AsmCore.leBytes128]
  have hBound : (off / 3) * 4 + chunk.length ≤ outBuf.length := by
    rw [hChunkLen, hOutLen]
    exact encode_write_bounds_general h3 hoff
  have hUpd := updateBytes_take_append hBound hTake
  have hPos : (off / 3) * 4 + chunk.length = ((off + 12) / 3) * 4 := by
    rw [hChunkLen]; omega
  refine ⟨by rw [hUpd.1, hOutLen], ?_⟩
  rw [← hPos, hUpd.2]
  dsimp only [chunk]
  rw [hStep]
  exact encode_take_add h3 (by decide) (by omega)

private theorem enc12Bit_write_step {src outBuf : List (BitVec 8)} {off : Nat}
    (h3 : off % 3 = 0) (hoff : off + 4 ≤ src.length)
    (hOutLen : outBuf.length = Base64.encodedLen src.length)
    (hTake : outBuf.take ((off / 3) * 4) = Base64.encode (src.take off)) :
    let w32 := AsmCore.word32OfBytesLE src off
    let be := bvBswap .w32 w32
    let wLo := enc12BitTable ((be >>> 20).truncate 12)
    let wHi := enc12BitTable (((be >>> 8) &&& 0xfff#32).truncate 12)
    let out1 := updateBytes outBuf ((off / 3) * 4) (AsmCore.leBytes16 wLo)
    let out2 := updateBytes out1 ((off / 3) * 4 + 2) (AsmCore.leBytes16 wHi)
    out2.length = Base64.encodedLen src.length ∧
    out2.take (((off + 3) / 3) * 4) = Base64.encode (src.take (off + 3)) := by
  intro w32 be wLo wHi out1 out2
  have hwEq : w32 = AsmCore.word32OfBytesLE ((src.drop off).take 4) 0 :=
    (word32OfBytesLE_drop_take src off).symm
  have hStep := (enc12Bit_step32_slice hoff).1
  have hBnd4 : (off / 3) * 4 + 4 ≤ outBuf.length := by
    rw [hOutLen]; exact encode_write_bounds_4 h3 hoff
  have hLen16a : (AsmCore.leBytes16 wLo).length = 2 := by simp [AsmCore.leBytes16]
  have hLen16b : (AsmCore.leBytes16 wHi).length = 2 := by simp [AsmCore.leBytes16]
  have hUpd1 := updateBytes_take_append (chunk := AsmCore.leBytes16 wLo) (by omega) hTake
  have hUpd2 := updateBytes_take_append (chunk := AsmCore.leBytes16 wHi) (pos := (off / 3) * 4 + 2)
    (by rw [hUpd1.1]; omega) (by simpa [hLen16a] using hUpd1.2)
  have hPos : (off / 3) * 4 + 2 + (AsmCore.leBytes16 wHi).length = ((off + 3) / 3) * 4 := by
    rw [hLen16b]; omega
  refine ⟨by rw [hUpd2.1, hUpd1.1, hOutLen], ?_⟩
  rw [← hPos, hUpd2.2, List.append_assoc]
  have hOut4 : AsmCore.leBytes16 wLo ++ AsmCore.leBytes16 wHi = Base64.encode ((src.drop off).take 3) := by
    have hBe : be = bvBswap .w32 (AsmCore.word32OfBytesLE ((src.drop off).take 4) 0) := by
      simp only [be, hwEq]
    simpa only [wLo, wHi, hBe] using hStep
  rw [hOut4]
  exact encode_take_add h3 (by decide) (by omega)

/-! ## 3. Canonical `BufMem` Layout, Context Bundle, & Promoted Function -/

private abbrev ssse3EncFn : V4Fn := base64_stream_encode_ssse3L2Fn

private abbrev ssse3EncPfn : PromotedFn := promoteFn ssse3EncFn Mem2RegPlan.empty

private theorem ssse3Enc_mem2reg_ok : checkMem2Reg ssse3EncFn Mem2RegPlan.empty = true := by
  decide

private abbrev ssse3EncSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 1  => pl.atomAddr cst16_off30Atom.id
  | 2  => pl.atomAddr cst16_offc0Atom.id
  | 3  => pl.atomAddr cst16_offb0Atom.id
  | 4  => pl.atomAddr cst16_off20Atom.id
  | 5  => pl.atomAddr cst16_off100Atom.id
  | 6  => pl.atomAddr cst16_off70Atom.id
  | 7  => pl.atomAddr cst16_off50Atom.id
  | 8  => pl.atomAddr cst16_offa0Atom.id
  | 9  => pl.atomAddr base64_table_enc_12bitAtom.id
  | 10 => pl.atomAddr base64_table_enc_6bitAtom.id
  | _  => 0#64

private structure EncCtx where
  pl        : LinkPlacement
  statePtr  : BitVec 64
  srcPtr    : BitVec 64
  outPtr    : BitVec 64
  outlenPtr : BitVec 64
  srcBytes  : List (BitVec 8)
  outInit   : List (BitVec 8)
  statePad  : List (BitVec 8)
  outlenInit : BitVec 64
  hSrcLt    : srcBytes.length < 2 ^ 61
  hOutInit  : outInit.length = Base64.encodedLen srcBytes.length
  hPadLen   : statePad.length = 3
  hAl30     : (pl.atomAddr cst16_off30Atom.id &&& 15#64) = 0#64
  hAlC0     : (pl.atomAddr cst16_offc0Atom.id &&& 15#64) = 0#64
  hAlB0     : (pl.atomAddr cst16_offb0Atom.id &&& 15#64) = 0#64
  hAl20     : (pl.atomAddr cst16_off20Atom.id &&& 15#64) = 0#64
  hAl100    : (pl.atomAddr cst16_off100Atom.id &&& 15#64) = 0#64
  hAl70     : (pl.atomAddr cst16_off70Atom.id &&& 15#64) = 0#64
  hAl50     : (pl.atomAddr cst16_off50Atom.id &&& 15#64) = 0#64
  hAlA0     : (pl.atomAddr cst16_offa0Atom.id &&& 15#64) = 0#64

private abbrev encBufMem (E : EncCtx) (stateBuf outBuf outlenBuf : List (BitVec 8)) : BufMem :=
  [ .init E.statePtr .full stateBuf
  , .init E.srcPtr .discarded E.srcBytes
  , .init E.outPtr .full outBuf
  , .init E.outlenPtr .full outlenBuf
  , .init (E.pl.atomAddr base64_table_enc_6bitAtom.id) .discarded base64_table_enc_6bitAtom.bytes
  , .init (E.pl.atomAddr base64_table_enc_12bitAtom.id) .discarded base64_table_enc_12bitAtom.bytes
  , .init (E.pl.atomAddr cst16_off30Atom.id) .discarded (AsmCore.leBytes128 encShufMaskLo0)
  , .init (E.pl.atomAddr cst16_offc0Atom.id) .discarded (AsmCore.leBytes128 encMaskT0)
  , .init (E.pl.atomAddr cst16_offb0Atom.id) .discarded (AsmCore.leBytes128 encMulHiMask)
  , .init (E.pl.atomAddr cst16_off20Atom.id) .discarded (AsmCore.leBytes128 encMaskT2)
  , .init (E.pl.atomAddr cst16_off100Atom.id) .discarded (AsmCore.leBytes128 encMulLoMask)
  , .init (E.pl.atomAddr cst16_off70Atom.id) .discarded (AsmCore.leBytes128 encSub51)
  , .init (E.pl.atomAddr cst16_off50Atom.id) .discarded (AsmCore.leBytes128 encCmp25)
  , .init (E.pl.atomAddr cst16_offa0Atom.id) .discarded (AsmCore.leBytes128 encTranslateLut) ]

private def FinalStop (E : EncCtx) : StepOutcome → BufMem → Prop :=
  fun out m' =>
    ∃ (rets : List Val) (nrs : RegEnv) (carryAfter : BitVec 8) (outBuf' : List (BitVec 8)),
      out = .ret rets nrs ∧
      (streamEncodeRemBytes E.srcBytes ≠ 0 → carryAfter = streamEncodeCarry E.srcBytes) ∧
      outBuf'.length = E.outInit.length ∧
      outBuf'.take (streamEncodePrefix E.srcBytes).length = streamEncodePrefix E.srcBytes ∧
      m' = encBufMem E
        (base64StateBytes (BitVec.ofNat 32 (streamEncodeRemBytes E.srcBytes)) 0#32 carryAfter E.statePad)
        outBuf'
        (AsmCore.leBytes64 (BitVec.ofNat 64 (streamEncodePrefix E.srcBytes).length))

/-- Step an `Op.assert` whose condition evaluates to `true`. -/
private theorem buf_step_assert_true
    {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {condVar : VarId} {rest : List PromotedOp}
    {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {m : BufMem} {Q : α → BufMem → Prop}
    (hCond : (envGet env condVar).asBool = true)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest env regs k) Q x86SimdBufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.assert condVar) :: rest) env regs k) Q x86SimdBufRawSem := by
  simp only [evalPromotedOps, hCond]
  exact BufFuncMReaches.assert rfl hCont

/-- Step a store into Cell 2 (`E.outPtr`) while binding a fresh atomic `outBuf'` variable so
    multi-chunk blocks never accumulate nested `updateBytes` trees in `BufMem`. -/
private theorem buf_step_store_out_fresh
    {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {w : MemW} {addrVar valVar : VarId} {rest : List PromotedOp}
    {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {E : EncCtx} {sBuf outBuf olBuf : List (BitVec 8)}
    {Q : α → BufMem → Prop}
    {pos : Nat} {v : Val} {bs : List (BitVec 8)}
    (hAddr : (envGet env addrVar).as64 = E.outPtr + BitVec.ofNat 64 pos)
    (hVal : envGet env valVar = v)
    (hEnc : Val.encodeLE w v = bs)
    (hBound : outBuf.length ≤ 2 ^ 64)
    (hRoom : pos + w.bytes ≤ outBuf.length)
    (hCont : ∀ outBuf' : List (BitVec 8), outBuf' = updateBytes outBuf pos bs →
      BufFuncMReaches (encBufMem E sBuf outBuf' olBuf)
        (evalPromotedOps symAddr ab tls rest env regs k) Q x86SimdBufRawSem) :
    BufFuncMReaches (encBufMem E sBuf outBuf olBuf)
      (evalPromotedOps symAddr ab tls (.orig (.store w addrVar valVar) :: rest) env regs k) Q x86SimdBufRawSem := by
  have hWr : (BufCell.init E.outPtr .full outBuf).write (E.outPtr + BitVec.ofNat 64 pos) w v =
      some [.init E.outPtr .full (updateBytes outBuf pos bs)] := by
    rw [← hEnc]
    exact BufCell.write_init_at E.outPtr outBuf pos w v hBound hRoom
  exact buf_step_store_at_eq (idx := 2) hAddr hVal rfl hWr rfl (hCont _ rfl)

/-- Read a 16-byte SIMD constant cell initialized with `AsmCore.leBytes128 c`. -/
private theorem read_cst16_cell (base : BitVec 64) (c : BitVec 128) :
    (BufCell.init base .discarded (AsmCore.leBytes128 c)).read base .w128 = some (.v128 c) := by
  have hLen : (AsmCore.leBytes128 c).length = 16 := by simp [AsmCore.leBytes128]
  have hRd := BufCell.read_init_w128 base .discarded (AsmCore.leBytes128 c) 0 (by omega) (by omega)
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, AtomSep.Pure.word128OfBytesLE_leBytes128] using hRd

private theorem ssse3_kernel_eqA (v : BitVec 128) :
    let s := X86.computePackedIntExt .pshufb v encShufMaskLo0
    let t0 := s &&& encMaskT0
    let t1 := X86.computePackedIntExt .pmulhuw t0 encMulHiMask
    let t2 := s &&& encMaskT2
    let t3 := X86.computePackedIntExt .pmullw t2 encMulLoMask
    let r := t3 ||| t1
    let idx0 := X86.computePackedIntExt .psubusb r encSub51
    let mask := X86.computePackedInt (.pcmpgt .b8) r encCmp25
    let idx := X86.computePackedInt (.psub .b8) idx0 mask
    let off := X86.computePackedIntExt .pshufb encTranslateLut idx
    X86.computePackedInt (.padd .b8) off r =
      encTranslate128 (encReshuffle128 encShufMaskLo0 v) := by
  dsimp only [encTranslate128, encReshuffle128]
  rw [BitVec.or_comm _ (X86.computePackedIntExt .pmulhuw _ _), paddb_comm]

private theorem ssse3_kernel_eqB (v : BitVec 128) :
    let s := X86.computePackedIntExt .pshufb v encShufMaskLo0
    let t0 := encMaskT0 &&& s
    let t1 := X86.computePackedIntExt .pmulhuw t0 encMulHiMask
    let t2 := s &&& encMaskT2
    let t3 := X86.computePackedIntExt .pmullw t2 encMulLoMask
    let r := t3 ||| t1
    let idx0 := X86.computePackedIntExt .psubusb r encSub51
    let mask := X86.computePackedInt (.pcmpgt .b8) r encCmp25
    let idx := X86.computePackedInt (.psub .b8) idx0 mask
    let off := X86.computePackedIntExt .pshufb encTranslateLut idx
    X86.computePackedInt (.padd .b8) off r =
      encTranslate128 (encReshuffle128 encShufMaskLo0 v) := by
  dsimp only [encTranslate128, encReshuffle128]
  rw [BitVec.and_comm encMaskT0, BitVec.or_comm _ (X86.computePackedIntExt .pmulhuw _ _), paddb_comm]

/-! ## 4. Epilogue (`B37`) and Bytewise Duff Tail (`B28..B36`) -/

private theorem state_update_bytes_carry (E : EncCtx) (rem : BitVec 32) (carry : BitVec 8) :
    let s0 := base64StateBytes 0#32 0#32 0#8 E.statePad
    let s1 := updateBytes s0 0 (AsmCore.leBytes32 rem)
    let s2 := updateBytes s1 8 [carry]
    s2 = base64StateBytes rem 0#32 carry E.statePad := by
  have hPad := E.hPadLen
  cases hP : E.statePad with
  | nil => simp [hP] at hPad
  | cons p0 r0 =>
    cases r0 with
    | nil => simp [hP] at hPad
    | cons p1 r1 =>
      cases r1 with
      | nil => simp [hP] at hPad
      | cons p2 r2 =>
        cases r2 with
        | nil =>
            simp [base64StateBytes, updateBytes, AsmCore.leBytes32]
        | cons _ _ => simp [hP] at hPad

private theorem blk37_reaches (E : EncCtx) (ab : AllocaId → BitVec 64)
    (outBuf : List (BitVec 8)) (carry : BitVec 8)
    (hCarry : streamEncodeRemBytes E.srcBytes ≠ 0 → carry = streamEncodeCarry E.srcBytes)
    (hOutLen : outBuf.length = E.outInit.length)
    (hTake : outBuf.take (streamEncodePrefix E.srcBytes).length = streamEncodePrefix E.srcBytes) :
    BufReaches ssse3EncPfn (ssse3EncSymAddr E.pl) ab 0#64 (FinalStop E) 37
      [ .int .w64 (BitVec.ofNat 64 (streamEncodeRemBytes E.srcBytes))
      , .int .w64 E.outPtr
      , .int .w64 (E.outPtr + BitVec.ofNat 64 (streamEncodePrefix E.srcBytes).length)
      , .int .w64 E.statePtr
      , .int .w64 E.outlenPtr
      , .int .w64 (carry.zeroExtend 64) ] []
      (encBufMem E (base64StateBytes 0#32 0#32 0#8 E.statePad) outBuf (AsmCore.leBytes64 E.outlenInit))
      x86SimdBufRawSem := by
  have hStateLen : (base64StateBytes 0#32 0#32 0#8 E.statePad).length = 12 := by
    simp [base64StateBytes, AsmCore.leBytes32, E.hPadLen]
  have hOutlenLen : (AsmCore.leBytes64 E.outlenInit).length = 8 := by
    simp [AsmCore.leBytes64]
  buf_steps
  buf_store 0
  · exact BufCell.write_init_zero E.statePtr _ .w32 _ (by omega) (by rw [hStateLen]; decide)
  buf_steps
  buf_store 0
  · have hLen1 : (updateBytes (base64StateBytes 0#32 0#32 0#8 E.statePad) 0
        (Val.encodeLE .w32 (.int .w32 ((BitVec.ofNat 64 (streamEncodeRemBytes E.srcBytes)).truncate 32)))).length = 12 := by
      simp [updateBytes, Val.encodeLE, AsmCore.leBytes32, hStateLen]
    exact BufCell.write_init_at E.statePtr _ 8 .w8 _ (by rw [hLen1]; decide) (by rw [hLen1]; decide)
  buf_steps
  buf_store 3
  · exact BufCell.write_init_zero E.outlenPtr _ .w64 _ (by omega) (by rw [hOutlenLen]; decide)
  buf_steps
  refine ⟨_, _, carry, outBuf, rfl, hCarry, hOutLen, hTake, ?_⟩
  simp only [encBufMem, List.cons_append, List.nil_append, Val.encodeLE]
  simp only [Val.asInt, dite_true]
  have hSub : (E.outPtr + BitVec.ofNat 64 (streamEncodePrefix E.srcBytes).length) - E.outPtr =
      BitVec.ofNat 64 (streamEncodePrefix E.srcBytes).length := by bv_omega
  have hTrunc32 : (BitVec.ofNat 64 (streamEncodeRemBytes E.srcBytes)).truncate 32 =
      BitVec.ofNat 32 (streamEncodeRemBytes E.srcBytes) := by
    apply BitVec.eq_of_toNat_eq
    simp
  have hOutlenUpd : updateBytes (AsmCore.leBytes64 E.outlenInit) 0
      (AsmCore.leBytes64 (BitVec.ofNat 64 (streamEncodePrefix E.srcBytes).length)) =
      AsmCore.leBytes64 (BitVec.ofNat 64 (streamEncodePrefix E.srcBytes).length) := by
    simp [updateBytes, AsmCore.leBytes64]
  rw [hTrunc32, hSub, hOutlenUpd, state_update_bytes_carry E]

private theorem bvInsertBits_zeroExtend8 (a b : BitVec 8) :
    bvInsertBits 0 8 (a.zeroExtend 64) (b.zeroExtend 64) = b.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [bvInsertBits_getLsbD 0 8 _ _ hi]
  by_cases h8 : i < 8
  · simp [h8]
  · have ha : a.getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem?_getD]
      simp [show ¬(i < 8) from h8]
    have hb : b.getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem?_getD]
      simp [show ¬(i < 8) from h8]
    simp only [h8, Nat.zero_le, Nat.zero_add, and_false, ↓reduceIte, BitVec.zeroExtend,
      BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, ha, hb]

private theorem truncate8_zeroExtend64 (x : BitVec 8) : (x.zeroExtend 64).truncate 8 = x := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth]
  omega

private theorem read_enc6bit_cell (pl : LinkPlacement) (v : BitVec 6) {addr : BitVec 64}
    (hAddr : addr = pl.atomAddr base64_table_enc_6bitAtom.id + BitVec.ofNat 64 v.toNat) :
    (BufCell.init (pl.atomAddr base64_table_enc_6bitAtom.id) .discarded base64_table_enc_6bitAtom.bytes).read addr .w8 =
      some (.int .w8 (enc6BitTable v)) := by
  rw [hAddr]
  have hlen := base64_table_enc_6bitAtom_bytes_length
  have hlt : v.toNat < base64_table_enc_6bitAtom.bytes.length := by have := v.isLt; omega
  have hrd := BufCell.read_init_w8 (pl.atomAddr base64_table_enc_6bitAtom.id) .discarded
    base64_table_enc_6bitAtom.bytes v.toNat (by omega) hlt
  rw [base64_table_enc_6bit_eq_enc6BitTable v] at hrd
  exact hrd

private theorem read_enc12bit_cell (pl : LinkPlacement) (idx : BitVec 12) {addr : BitVec 64}
    (hAddr : addr = pl.atomAddr base64_table_enc_12bitAtom.id + BitVec.ofNat 64 (2 * idx.toNat)) :
    (BufCell.init (pl.atomAddr base64_table_enc_12bitAtom.id) .discarded base64_table_enc_12bitAtom.bytes).read addr .w16 =
      some (.int .w16 (enc12BitTable idx)) := by
  rw [hAddr]
  have hlen := base64_table_enc_12bitAtom_bytes_length
  have hlt : 2 * idx.toNat + 2 ≤ base64_table_enc_12bitAtom.bytes.length := by have := idx.isLt; omega
  have hrd := BufCell.read_init_w16 (pl.atomAddr base64_table_enc_12bitAtom.id) .discarded
    base64_table_enc_12bitAtom.bytes (2 * idx.toNat) (by omega) hlt
  rw [base64_table_enc_12bit_word16 idx] at hrd
  exact hrd

private theorem idx6_b0_eq (b0 : BitVec 8) :
    (b0.zeroExtend 32 >>> 2).zeroExtend 64 = BitVec.ofNat 64 ((b0 >>> 2).truncate 6).toNat := by
  apply BitVec.eq_of_toNat_eq
  have hb := b0.isLt
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

private theorem idx6_b1_eq (b0 b1 : BitVec 8) :
    (((b0 <<< 4) &&& 0x30#8).zeroExtend 64 ||| (b1.zeroExtend 32 >>> 4).zeroExtend 64) =
      BitVec.ofNat 64 ((((b0 <<< 4) &&& 0x30#8) ||| (b1 >>> 4)).truncate 6).toNat := by
  have hb1 : (b1.zeroExtend 32 >>> 4).zeroExtend 64 = (b1 >>> 4).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    have hb := b1.isLt
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    omega
  rw [hb1]
  have hlt : (((b0 <<< 4) &&& 0x30#8) ||| (b1 >>> 4)).toNat < 64 :=
    (duffEncode_idx_bounds b0 b1 0#8).2.1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_or, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  have ha := ((b0 <<< 4) &&& 0x30#8).isLt
  have hc := (b1 >>> 4).isLt
  rw [Nat.mod_eq_of_lt (by omega : ((b0 <<< 4) &&& 0x30#8).toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (b1 >>> 4).toNat < 2 ^ 64)]
  have hlt' : (((b0 <<< 4) &&& 0x30#8).toNat ||| (b1 >>> 4).toNat) < 64 := by
    simpa [BitVec.toNat_or] using hlt
  omega

private theorem idx6_b2a_eq (b1 b2 : BitVec 8) :
    (((b1 <<< 2) &&& 0x3C#8).zeroExtend 64 ||| (b2.zeroExtend 32 >>> 6).zeroExtend 64) =
      BitVec.ofNat 64 ((((b1 <<< 2) &&& 0x3C#8) ||| (b2 >>> 6)).truncate 6).toNat := by
  have hb2 : (b2.zeroExtend 32 >>> 6).zeroExtend 64 = (b2 >>> 6).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    have hb := b2.isLt
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    omega
  rw [hb2]
  have hlt : (((b1 <<< 2) &&& 0x3C#8) ||| (b2 >>> 6)).toNat < 64 :=
    (duffEncode_idx_bounds 0#8 b1 b2).2.2.1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_or, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  have ha := ((b1 <<< 2) &&& 0x3C#8).isLt
  have hc := (b2 >>> 6).isLt
  rw [Nat.mod_eq_of_lt (by omega : ((b1 <<< 2) &&& 0x3C#8).toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (b2 >>> 6).toNat < 2 ^ 64)]
  have hlt' : (((b1 <<< 2) &&& 0x3C#8).toNat ||| (b2 >>> 6).toNat) < 64 := by
    simpa [BitVec.toNat_or] using hlt
  omega

private theorem idx6_b2b_eq (b2 : BitVec 8) :
    (b2.zeroExtend 32 &&& 0x3F#32).zeroExtend 64 = BitVec.ofNat 64 ((b2 &&& 0x3F#8).truncate 6).toNat := by
  have hlt : (b2 &&& 0x3F#8).toNat < 64 := (duffEncode_idx_bounds 0#8 0#8 b2).2.2.2
  apply BitVec.eq_of_toNat_eq
  have hb := b2.isLt
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_and, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : b2.toNat < 2 ^ 32)]
  have h63a : (0x3F : Nat) % 2 ^ 32 = 63 := by decide
  have h63b : (0x3F : Nat) % 2 ^ 8 = 63 := by decide
  have hlt' : (b2.toNat &&& 63) < 64 := by simpa [BitVec.toNat_and, h63b] using hlt
  simp only [h63a]
  omega

private theorem drop_eq_nil_of_eq {α : Type} {xs : List α} {off : Nat} (h : xs.length = off) :
    xs.drop off = [] := by
  simp [h]

private theorem drop_eq_singleton_of_add1 {α : Type} {xs : List α} {off : Nat}
    (h : xs.length = off + 1) :
    xs.drop off = [xs[off]'(by omega)] := by
  have hlen : (xs.drop off).length = 1 := by simp [h]
  match hd : xs.drop off with
  | [b0] =>
    have h0 : (xs.drop off)[0]'(by rw [hlen]; decide) = b0 := by simp [hd]
    simp only [List.getElem_drop, Nat.add_zero] at h0
    simp [h0]
  | [] => simp [hd] at hlen
  | _ :: _ :: _ => simp [hd] at hlen

private theorem drop_eq_pair_of_add2 {α : Type} {xs : List α} {off : Nat}
    (h : xs.length = off + 2) :
    xs.drop off = [xs[off]'(by omega), xs[off + 1]'(by omega)] := by
  have hlen : (xs.drop off).length = 2 := by simp [h]
  match hd : xs.drop off with
  | [b0, b1] =>
    have h0 : (xs.drop off)[0]'(by rw [hlen]; decide) = b0 := by simp [hd]
    have h1 : (xs.drop off)[1]'(by rw [hlen]; decide) = b1 := by simp [hd]
    simp only [List.getElem_drop, Nat.add_zero] at h0 h1
    simp [h0, h1]
  | [] => simp [hd] at hlen
  | [_] => simp [hd] at hlen
  | _ :: _ :: _ :: _ => simp [hd] at hlen

private theorem drop_eq_triple_of_add3 {α : Type} {xs : List α} {off : Nat}
    (h : xs.length = off + 3) :
    xs.drop off = [xs[off]'(by omega), xs[off + 1]'(by omega), xs[off + 2]'(by omega)] := by
  have hlen : (xs.drop off).length = 3 := by simp [h]
  match hd : xs.drop off with
  | [b0, b1, b2] =>
    have h0 : (xs.drop off)[0]'(by rw [hlen]; decide) = b0 := by simp [hd]
    have h1 : (xs.drop off)[1]'(by rw [hlen]; decide) = b1 := by simp [hd]
    have h2 : (xs.drop off)[2]'(by rw [hlen]; decide) = b2 := by simp [hd]
    simp only [List.getElem_drop, Nat.add_zero] at h0 h1 h2
    simp [h0, h1, h2]
  | [] => simp [hd] at hlen
  | [_] => simp [hd] at hlen
  | [_, _] => simp [hd] at hlen
  | _ :: _ :: _ :: _ :: _ => simp [hd] at hlen

private theorem blk28_reaches (E : EncCtx) (ab : AllocaId → BitVec 64)
    (off : Nat) (outBuf : List (BitVec 8)) (carry : BitVec 8)
    (h3 : off % 3 = 0) (hoff : off ≤ E.srcBytes.length) (hremLe : E.srcBytes.length - off ≤ 3)
    (hOutLen : outBuf.length = E.outInit.length)
    (hTake : outBuf.take ((off / 3) * 4) = Base64.encode (E.srcBytes.take off)) :
    BufReaches ssse3EncPfn (ssse3EncSymAddr E.pl) ab 0#64 (FinalStop E) 28
      [ .int .w64 E.outPtr
      , .int .w64 (BitVec.ofNat 64 (E.srcBytes.length - off))
      , .int .w64 (E.outPtr + BitVec.ofNat 64 ((off / 3) * 4))
      , .int .w64 E.statePtr
      , .int .w64 E.outlenPtr
      , .int .w64 (carry.zeroExtend 64)
      , .int .w64 (E.srcPtr + BitVec.ofNat 64 off) ] []
      (encBufMem E (base64StateBytes 0#32 0#32 0#8 E.statePad) outBuf (AsmCore.leBytes64 E.outlenInit))
      x86SimdBufRawSem := by
  have hSrcBnd : E.srcBytes.length ≤ 2 ^ 64 := by have := E.hSrcLt; omega
  have hOutBnd : outBuf.length ≤ 2 ^ 64 := by
    rw [hOutLen, E.hOutInit]; exact encodedLen_le_2p64 E.hSrcLt
  have hSplit : E.srcBytes = E.srcBytes.take off ++ E.srcBytes.drop off := (List.take_append_drop off E.srcBytes).symm
  have hTakeLen3 : (E.srcBytes.take off).length % 3 = 0 := by rw [List.length_take]; omega
  have hPfxSplit : streamEncodePrefix E.srcBytes =
      Base64.encode (E.srcBytes.take off) ++ streamEncodePrefix (E.srcBytes.drop off) := by
    simpa only [← hSplit] using streamEncodePrefix_append_triplets (E.srcBytes.take off) (E.srcBytes.drop off) hTakeLen3
  have hCarrySplit : streamEncodeCarry E.srcBytes = streamEncodeCarry (E.srcBytes.drop off) := by
    simpa only [← hSplit] using streamEncodeCarry_append_triplets (E.srcBytes.take off) (E.srcBytes.drop off) hTakeLen3
  have hPfxLenEq : (streamEncodePrefix E.srcBytes).length = (off / 3) * 4 + (E.srcBytes.length - off) % 3 +
      ((E.srcBytes.length - off) / 3) * 4 := by
    rw [streamEncodePrefix_length]; omega
  have hCase : E.srcBytes.length - off = 0 ∨ E.srcBytes.length - off = 1 ∨
      E.srcBytes.length - off = 2 ∨ E.srcBytes.length - off = 3 := by omega
  rcases hCase with hR0 | hR1 | hR2 | hR3
  · -- Case rem = 0: B28 -> B35 -> B37
    have hRem : streamEncodeRemBytes E.srcBytes = 0 := by simp [streamEncodeRemBytes]; omega
    have hPfx : streamEncodePrefix E.srcBytes = Base64.encode (E.srcBytes.take off) := by
      rw [hPfxSplit, drop_eq_nil_of_eq (by omega)]; simp [streamEncodePrefix]
    have hPfxLen : (streamEncodePrefix E.srcBytes).length = (off / 3) * 4 := by
      rw [streamEncodePrefix_length]; omega
    rw [hR0]
    buf_enter; buf_pure
    buf_enter; buf_pure
    simpa only [hRem, hPfxLen] using
      blk37_reaches E ab outBuf carry (fun h => absurd hRem h) hOutLen (by rw [hPfxLen, hPfx]; exact hTake)
  · -- Case rem = 1: B28 -> B29 -> B30 -> B36 -> B37
    have hRem : streamEncodeRemBytes E.srcBytes = 1 := by simp [streamEncodeRemBytes]; omega
    have hDrop : E.srcBytes.drop off = [E.srcBytes[off]'(by omega)] := drop_eq_singleton_of_add1 (by omega)
    let b0 := E.srcBytes[off]'(by omega)
    have hStep1 := duffEncode_step1 b0
    have hPfx : streamEncodePrefix E.srcBytes =
        Base64.encode (E.srcBytes.take off) ++ [enc6BitTable ((b0 >>> 2).truncate 6)] := by
      rw [hPfxSplit, hDrop, hStep1.1]
    have hPfxLen : (streamEncodePrefix E.srcBytes).length = (off / 3) * 4 + 1 := by
      rw [streamEncodePrefix_length]; omega
    have hCarryEq : streamEncodeCarry E.srcBytes = (b0 <<< 4) &&& 0x30#8 := by
      rw [hCarrySplit, hDrop, hStep1.2.2]
    have hOutRoom : (off / 3) * 4 + 1 ≤ outBuf.length := by
      rw [hOutLen, E.hOutInit]; simp [Base64.encodedLen]; omega
    rw [hR1]
    buf_steps
    buf_load 1
    · exact BufCell.read_init_w8 E.srcPtr .discarded E.srcBytes off hSrcBnd (by omega)
    buf_steps
    buf_load 4
    · exact read_enc6bit_cell E.pl ((b0 >>> 2).truncate 6)
        (by rw [BitVec.add_comm, idx6_b0_eq]; rfl)
    buf_steps
    buf_store 2
    · exact BufCell.write_init_at E.outPtr outBuf ((off / 3) * 4) .w8 _ hOutBnd (by simp [MemW.bytes]; omega)
    buf_steps
    buf_load 1
    · exact BufCell.read_init_w8 E.srcPtr .discarded E.srcBytes off hSrcBnd (by omega)
    buf_pure
    buf_enter; buf_pure
    buf_enter; buf_pure
    have hUpd := updateBytes_w8_take_append (b := enc6BitTable ((b0 >>> 2).truncate 6)) hOutRoom hTake
    have hPtr : E.outPtr + BitVec.ofNat 64 ((off / 3) * 4) + 1#64 =
        E.outPtr + BitVec.ofNat 64 (streamEncodePrefix E.srcBytes).length := by
      rw [hPfxLen]; bv_omega
    have hGoal := blk37_reaches E ab
      (updateBytes outBuf ((off / 3) * 4) [enc6BitTable ((b0 >>> 2).truncate 6)])
      ((b0 <<< 4) &&& 0x30#8) (fun _ => hCarryEq.symm)
      (by rw [hUpd.1, hOutLen]) (by rw [hPfxLen, hUpd.2, hPfx])
    simpa only [hRem, hPtr, bvInsertBits_zeroExtend8, List.cons_append, List.nil_append,
      Val.encodeLE, Val.asInt, dite_true] using hGoal
  · -- Case rem = 2: B28 -> B29 -> B30 -> B31 -> B32 -> B34 -> B37
    have hRem : streamEncodeRemBytes E.srcBytes = 2 := by simp [streamEncodeRemBytes]; omega
    have hDrop : E.srcBytes.drop off = [E.srcBytes[off]'(by omega), E.srcBytes[off + 1]'(by omega)] :=
      drop_eq_pair_of_add2 (by omega)
    let b0 := E.srcBytes[off]'(by omega)
    let b1 := E.srcBytes[off + 1]'(by omega)
    have hStep2 := duffEncode_step2 b0 b1
    let c1 : BitVec 8 := (b0 <<< 4) &&& 0x30#8
    let c2 : BitVec 8 := (b1 <<< 2) &&& 0x3C#8
    let e0 := enc6BitTable ((b0 >>> 2).truncate 6)
    let e1 := enc6BitTable ((c1 ||| (b1 >>> 4)).truncate 6)
    have hPfx : streamEncodePrefix E.srcBytes = Base64.encode (E.srcBytes.take off) ++ [e0, e1] := by
      rw [hPfxSplit, hDrop]; exact congrArg (Base64.encode (E.srcBytes.take off) ++ ·) hStep2.1
    have hPfxLen : (streamEncodePrefix E.srcBytes).length = (off / 3) * 4 + 2 := by
      rw [streamEncodePrefix_length]; omega
    have hCarryEq : streamEncodeCarry E.srcBytes = c2 := by
      rw [hCarrySplit, hDrop]; exact hStep2.2.2
    have hOutRoom : (off / 3) * 4 + 2 ≤ outBuf.length := by
      rw [hOutLen, E.hOutInit]; simp [Base64.encodedLen]; omega
    rw [hR2]
    buf_steps
    buf_load 1
    · exact BufCell.read_init_w8 E.srcPtr .discarded E.srcBytes off hSrcBnd (by omega)
    buf_steps
    buf_load 4
    · exact read_enc6bit_cell E.pl ((b0 >>> 2).truncate 6)
        (by rw [BitVec.add_comm, idx6_b0_eq]; rfl)
    buf_steps
    buf_store 2
    · exact BufCell.write_init_at E.outPtr outBuf ((off / 3) * 4) .w8 _ hOutBnd (by simp [MemW.bytes]; omega)
    buf_steps
    buf_load 1
    · exact BufCell.read_init_w8 E.srcPtr .discarded E.srcBytes off hSrcBnd (by omega)
    buf_steps
    have hUpd1 := updateBytes_w8_take_append (b := e0) (by omega) hTake
    let out1 := updateBytes outBuf ((off / 3) * 4) [e0]
    have hSrc1 : E.srcPtr + BitVec.ofNat 64 off + 1#64 = E.srcPtr + BitVec.ofNat 64 (off + 1) := by bv_omega
    have hOut1Ptr : E.outPtr + BitVec.ofNat 64 ((off / 3) * 4) + 1#64 =
        E.outPtr + BitVec.ofNat 64 ((off / 3) * 4 + 1) := by bv_omega
    buf_load 1
    · rw [hSrc1]; exact BufCell.read_init_w8 E.srcPtr .discarded E.srcBytes (off + 1) hSrcBnd (by omega)
    buf_steps
    buf_load 4
    · exact read_enc6bit_cell E.pl ((c1 ||| (b1 >>> 4)).truncate 6)
        (by rw [BitVec.add_comm, bvInsertBits_zeroExtend8, truncate8_zeroExtend64, idx6_b1_eq b0 b1]; rfl)
    buf_steps
    buf_store 2
    · rw [hOut1Ptr]
      exact BufCell.write_init_at E.outPtr out1 ((off / 3) * 4 + 1) .w8 _
        (by rw [hUpd1.1]; exact hOutBnd) (by rw [hUpd1.1]; simp [MemW.bytes]; omega)
    buf_steps
    buf_load 1
    · rw [hSrc1]; exact BufCell.read_init_w8 E.srcPtr .discarded E.srcBytes (off + 1) hSrcBnd (by omega)
    buf_pure
    buf_enter; buf_pure
    buf_enter; buf_pure
    have hUpd2 := updateBytes_w8_take_append (bs := out1) (pos := (off / 3) * 4 + 1) (b := e1)
      (by rw [hUpd1.1]; omega) hUpd1.2
    have hPtr : E.outPtr + BitVec.ofNat 64 ((off / 3) * 4) + 2#64 =
        E.outPtr + BitVec.ofNat 64 (streamEncodePrefix E.srcBytes).length := by
      rw [hPfxLen]; bv_omega
    have hTake2 : (updateBytes out1 ((off / 3) * 4 + 1) [e1]).take (streamEncodePrefix E.srcBytes).length =
        streamEncodePrefix E.srcBytes := by
      rw [hPfxLen, hUpd2.2, List.append_assoc, hPfx]; rfl
    have hGoal := blk37_reaches E ab
      (updateBytes out1 ((off / 3) * 4 + 1) [e1]) c2 (fun _ => hCarryEq.symm)
      (by rw [hUpd2.1, hUpd1.1, hOutLen]) hTake2
    simpa only [hRem, hPtr, out1, c2, bvInsertBits_zeroExtend8, List.cons_append, List.nil_append,
      Val.encodeLE, Val.asInt, dite_true] using hGoal
  · -- Case rem = 3: B28 -> B29 -> B30 -> B31 -> B32 -> B33 -> B28(rem=0) -> B35 -> B37
    have hRem : streamEncodeRemBytes E.srcBytes = 0 := by simp [streamEncodeRemBytes]; omega
    have hDrop : E.srcBytes.drop off =
        [E.srcBytes[off]'(by omega), E.srcBytes[off + 1]'(by omega), E.srcBytes[off + 2]'(by omega)] :=
      drop_eq_triple_of_add3 (by omega)
    let b0 := E.srcBytes[off]'(by omega)
    let b1 := E.srcBytes[off + 1]'(by omega)
    let b2 := E.srcBytes[off + 2]'(by omega)
    have hStep3 := duffEncode_step3 b0 b1 b2 []
    let c1 : BitVec 8 := (b0 <<< 4) &&& 0x30#8
    let c2 : BitVec 8 := (b1 <<< 2) &&& 0x3C#8
    let e0 := enc6BitTable ((b0 >>> 2).truncate 6)
    let e1 := enc6BitTable ((c1 ||| (b1 >>> 4)).truncate 6)
    let e2 := enc6BitTable ((c2 ||| (b2 >>> 6)).truncate 6)
    let e3 := enc6BitTable ((b2 &&& 0x3F#8).truncate 6)
    have hPfx : streamEncodePrefix E.srcBytes = Base64.encode (E.srcBytes.take off) ++ [e0, e1, e2, e3] := by
      rw [hPfxSplit, hDrop]
      have h3' := hStep3.2.1
      simp only [streamEncodePrefix, List.append_nil] at h3'
      exact congrArg (Base64.encode (E.srcBytes.take off) ++ ·) h3'
    have hPfxLen : (streamEncodePrefix E.srcBytes).length = (off / 3) * 4 + 4 := by
      rw [streamEncodePrefix_length]; omega
    have hOutRoom : (off / 3) * 4 + 4 ≤ outBuf.length := by
      rw [hOutLen, E.hOutInit]; simp [Base64.encodedLen]; omega
    rw [hR3]
    buf_steps
    buf_load 1
    · exact BufCell.read_init_w8 E.srcPtr .discarded E.srcBytes off hSrcBnd (by omega)
    buf_steps
    buf_load 4
    · exact read_enc6bit_cell E.pl ((b0 >>> 2).truncate 6) (by rw [BitVec.add_comm, idx6_b0_eq]; rfl)
    buf_steps
    buf_store 2
    · exact BufCell.write_init_at E.outPtr outBuf ((off / 3) * 4) .w8 _ hOutBnd (by simp [MemW.bytes]; omega)
    buf_steps
    buf_load 1
    · exact BufCell.read_init_w8 E.srcPtr .discarded E.srcBytes off hSrcBnd (by omega)
    buf_steps
    have hUpd1 := updateBytes_w8_take_append (b := e0) (by omega) hTake
    let out1 := updateBytes outBuf ((off / 3) * 4) [e0]
    have hSrc1 : E.srcPtr + BitVec.ofNat 64 off + 1#64 = E.srcPtr + BitVec.ofNat 64 (off + 1) := by bv_omega
    have hOut1Ptr : E.outPtr + BitVec.ofNat 64 ((off / 3) * 4) + 1#64 =
        E.outPtr + BitVec.ofNat 64 ((off / 3) * 4 + 1) := by bv_omega
    buf_load 1
    · rw [hSrc1]; exact BufCell.read_init_w8 E.srcPtr .discarded E.srcBytes (off + 1) hSrcBnd (by omega)
    buf_steps
    buf_load 4
    · exact read_enc6bit_cell E.pl ((c1 ||| (b1 >>> 4)).truncate 6)
        (by rw [BitVec.add_comm, bvInsertBits_zeroExtend8, truncate8_zeroExtend64, idx6_b1_eq b0 b1]; rfl)
    buf_steps
    buf_store 2
    · rw [hOut1Ptr]
      exact BufCell.write_init_at E.outPtr out1 ((off / 3) * 4 + 1) .w8 _
        (by rw [hUpd1.1]; exact hOutBnd) (by rw [hUpd1.1]; simp [MemW.bytes]; omega)
    buf_steps
    buf_load 1
    · rw [hSrc1]; exact BufCell.read_init_w8 E.srcPtr .discarded E.srcBytes (off + 1) hSrcBnd (by omega)
    buf_steps
    have hUpd2 := updateBytes_w8_take_append (bs := out1) (pos := (off / 3) * 4 + 1) (b := e1)
      (by rw [hUpd1.1]; omega) hUpd1.2
    let out2 := updateBytes out1 ((off / 3) * 4 + 1) [e1]
    have hSrc2 : E.srcPtr + BitVec.ofNat 64 off + 2#64 = E.srcPtr + BitVec.ofNat 64 (off + 2) := by bv_omega
    have hOut2Ptr : E.outPtr + BitVec.ofNat 64 ((off / 3) * 4) + 2#64 =
        E.outPtr + BitVec.ofNat 64 ((off / 3) * 4 + 2) := by bv_omega
    have hOut3Ptr : E.outPtr + BitVec.ofNat 64 ((off / 3) * 4) + 3#64 =
        E.outPtr + BitVec.ofNat 64 ((off / 3) * 4 + 3) := by bv_omega
    buf_load 1
    · rw [hSrc2]; exact BufCell.read_init_w8 E.srcPtr .discarded E.srcBytes (off + 2) hSrcBnd (by omega)
    buf_steps
    buf_load 4
    · exact read_enc6bit_cell E.pl ((c2 ||| (b2 >>> 6)).truncate 6)
        (by rw [BitVec.add_comm, bvInsertBits_zeroExtend8, truncate8_zeroExtend64, idx6_b2a_eq b1 b2]; rfl)
    buf_steps
    buf_store 2
    · rw [hOut2Ptr]
      exact BufCell.write_init_at E.outPtr out2 ((off / 3) * 4 + 2) .w8 _
        (by rw [hUpd2.1, hUpd1.1]; exact hOutBnd) (by rw [hUpd2.1, hUpd1.1]; simp [MemW.bytes]; omega)
    buf_steps
    buf_load 1
    · rw [hSrc2]; exact BufCell.read_init_w8 E.srcPtr .discarded E.srcBytes (off + 2) hSrcBnd (by omega)
    buf_steps
    buf_load 4
    · exact read_enc6bit_cell E.pl ((b2 &&& 0x3F#8).truncate 6)
        (by rw [BitVec.add_comm, idx6_b2b_eq]; rfl)
    buf_steps
    buf_store 2
    · have hUpd3 := updateBytes_w8_take_append (bs := out2) (pos := (off / 3) * 4 + 2) (b := e2)
        (by rw [hUpd2.1, hUpd1.1]; omega) hUpd2.2
      rw [hOut3Ptr]
      exact BufCell.write_init_at E.outPtr (updateBytes out2 ((off / 3) * 4 + 2) [e2])
        ((off / 3) * 4 + 3) .w8 _
        (by rw [hUpd3.1, hUpd2.1, hUpd1.1]; exact hOutBnd)
        (by rw [hUpd3.1, hUpd2.1, hUpd1.1]; simp [MemW.bytes]; omega)
    buf_pure
    buf_enter; buf_pure
    buf_enter; buf_pure
    have hUpd3 := updateBytes_w8_take_append (bs := out2) (pos := (off / 3) * 4 + 2) (b := e2)
      (by rw [hUpd2.1, hUpd1.1]; omega) hUpd2.2
    have hUpd4 := updateBytes_w8_take_append (bs := updateBytes out2 ((off / 3) * 4 + 2) [e2])
      (pos := (off / 3) * 4 + 3) (b := e3)
      (by rw [hUpd3.1, hUpd2.1, hUpd1.1]; omega) hUpd3.2
    have hPtr : E.outPtr + BitVec.ofNat 64 ((off / 3) * 4) + 4#64 =
        E.outPtr + BitVec.ofNat 64 (streamEncodePrefix E.srcBytes).length := by
      rw [hPfxLen]; bv_omega
    have hTake4 : (updateBytes (updateBytes out2 ((off / 3) * 4 + 2) [e2]) ((off / 3) * 4 + 3) [e3]).take
        (streamEncodePrefix E.srcBytes).length = streamEncodePrefix E.srcBytes := by
      rw [hPfxLen, hUpd4.2]
      simp only [List.append_assoc, hPfx]; rfl
    have hGoal := blk37_reaches E ab
      (updateBytes (updateBytes out2 ((off / 3) * 4 + 2) [e2]) ((off / 3) * 4 + 3) [e3])
      c2 (fun h => absurd hRem h)
      (by rw [hUpd4.1, hUpd3.1, hUpd2.1, hUpd1.1, hOutLen]) hTake4
    simpa only [hRem, hPtr, out2, out1, c2, bvInsertBits_zeroExtend8, List.cons_append, List.nil_append,
      Val.encodeLE, Val.asInt, dite_true] using hGoal

/-! ## 5. Stage 2: 12-Bit Table Scalar Tail (`B13..B27`, `rem1 ≤ 15`) -/

private theorem blk21_reaches (E : EncCtx) (ab : AllocaId → BitVec 64)
    (off : Nat) (outBuf : List (BitVec 8)) (carry : BitVec 8)
    (h3 : off % 3 = 0) (hoff : off ≤ E.srcBytes.length) (hremLe : E.srcBytes.length - off ≤ 3)
    (hOutLen : outBuf.length = E.outInit.length)
    (hTake : outBuf.take ((off / 3) * 4) = Base64.encode (E.srcBytes.take off)) :
    BufReaches ssse3EncPfn (ssse3EncSymAddr E.pl) ab 0#64 (FinalStop E) 21
      [ .int .w64 E.outPtr
      , .int .w64 (BitVec.ofNat 64 E.srcBytes.length)
      , .int .w64 (E.outPtr + BitVec.ofNat 64 ((off / 3) * 4))
      , .int .w64 E.srcPtr
      , .int .w64 E.statePtr
      , .int .w64 E.outlenPtr
      , .int .w64 (carry.zeroExtend 64)
      , .int .w64 (E.srcPtr + BitVec.ofNat 64 off) ] []
      (encBufMem E (base64StateBytes 0#32 0#32 0#8 E.statePad) outBuf (AsmCore.leBytes64 E.outlenInit))
      x86SimdBufRawSem := by
  buf_enter; buf_pure
  have hRem : BitVec.ofNat 64 E.srcBytes.length + E.srcPtr - (E.srcPtr + BitVec.ofNat 64 off) =
      BitVec.ofNat 64 (E.srcBytes.length - off) := by
    have hle : off ≤ E.srcBytes.length := hoff
    have hlt : E.srcBytes.length < 2 ^ 64 := by have := E.hSrcLt; omega
    have hsub : BitVec.ofNat 64 E.srcBytes.length - BitVec.ofNat 64 off =
        BitVec.ofNat 64 (E.srcBytes.length - off) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
    rw [← hsub]; bv_omega
  rw [hRem]
  exact blk28_reaches E ab off outBuf carry h3 hoff hremLe hOutLen hTake

private theorem enc12Bit_out1_len {outBuf : List (BitVec 8)} {pos : Nat} (w : BitVec 16)
    (hRoom : pos + 2 ≤ outBuf.length) :
    (updateBytes outBuf pos (AsmCore.leBytes16 w)).length = outBuf.length := by
  simp only [updateBytes, List.length_append, List.length_take, List.length_drop, AsmCore.leBytes16,
    List.length_cons, List.length_nil]
  omega

/-- Step one 12-bit table chunk at `off + 3 * k`, producing a fresh atomic `outNext`. -/
local macro "step_enc12_chunk" E:ident "," off:ident "," k:term "," _h3:ident ","
    outCur:ident "," hOutLenCur:ident "," hTakeCur:ident "=>"
    outNext:ident "," hOutLenNext:ident "," hTakeNext:ident : tactic =>
  `(tactic| (
    have hL_c := $hOutLenCur
    have hT_c := $hTakeCur
    have hSrcBnd_c : ($E).srcBytes.length ≤ 2 ^ 64 := by have := ($E).hSrcLt; omega
    have hOutBnd_c : ($outCur).length ≤ 2 ^ 64 := by
      rw [hL_c, ($E).hOutInit]; exact encodedLen_le_2p64 ($E).hSrcLt
    have h3_c : ($off + 3 * $k) % 3 = 0 := by omega
    have h4_c : $off + 3 * $k + 4 ≤ ($E).srcBytes.length := by omega
    have hOutRoom_c : (($off + 3 * $k) / 3) * 4 + 4 ≤ ($outCur).length := by
      rw [hL_c, ($E).hOutInit]; exact encode_write_bounds_4 h3_c h4_c
    have hPos0_c : (($off + 3 * $k) / 3) * 4 = ($off / 3) * 4 + 4 * $k := by omega
    have hPos2_c : (($off + 3 * $k) / 3) * 4 + 2 = ($off / 3) * 4 + (4 * $k + 2) := by omega
    buf_load 1
    · first
      | (rw [show ($E).srcPtr + BitVec.ofNat 64 $off + BitVec.ofNat 64 (3 * $k) =
            ($E).srcPtr + BitVec.ofNat 64 ($off + 3 * $k) by bv_omega]
         exact BufCell.read_init_w32 ($E).srcPtr .discarded ($E).srcBytes ($off + 3 * $k) hSrcBnd_c h4_c)
      | (rw [show ($E).srcPtr + BitVec.ofNat 64 $off =
            ($E).srcPtr + BitVec.ofNat 64 ($off + 3 * $k) by rw [show $off + 3 * $k = $off by omega]]
         exact BufCell.read_init_w32 ($E).srcPtr .discarded ($E).srcBytes ($off + 3 * $k) hSrcBnd_c h4_c)
    buf_pure
    buf_load 5
    · exact read_enc12bit_cell ($E).pl
        (((bvBswap .w32 (AsmCore.word32OfBytesLE ($E).srcBytes ($off + 3 * $k))) >>> 20).truncate 12)
        (by rw [BitVec.add_comm]; congr 1; exact enc12Bit_idx1_eq _)
    buf_pure
    apply buf_step_store_out_fresh (pos := (($off + 3 * $k) / 3) * 4)
      (v := .int .w16 (enc12BitTable (((bvBswap .w32 (AsmCore.word32OfBytesLE ($E).srcBytes ($off + 3 * $k))) >>> 20).truncate 12)))
      (bs := AsmCore.leBytes16 (enc12BitTable (((bvBswap .w32 (AsmCore.word32OfBytesLE ($E).srcBytes ($off + 3 * $k))) >>> 20).truncate 12)))
    · simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
      rw [hPos0_c]; bv_omega
    · rfl
    · simp only [Val.encodeLE, Val.asInt, dite_true]
    · exact hOutBnd_c
    · simp only [MemW.bytes]; omega
    intro outMid_c hOutMid_c
    have hMidLen_c : outMid_c.length = ($outCur).length := by
      rw [hOutMid_c]; exact enc12Bit_out1_len _ (by omega)
    buf_pure
    buf_load 5
    · exact read_enc12bit_cell ($E).pl
        ((((bvBswap .w32 (AsmCore.word32OfBytesLE ($E).srcBytes ($off + 3 * $k))) >>> 8) &&& 0xfff#32).truncate 12)
        (by rw [BitVec.add_comm]; congr 1; exact enc12Bit_idx2_eq _)
    buf_pure
    apply buf_step_store_out_fresh (pos := (($off + 3 * $k) / 3) * 4 + 2)
      (v := .int .w16 (enc12BitTable ((((bvBswap .w32 (AsmCore.word32OfBytesLE ($E).srcBytes ($off + 3 * $k))) >>> 8) &&& 0xfff#32).truncate 12)))
      (bs := AsmCore.leBytes16 (enc12BitTable ((((bvBswap .w32 (AsmCore.word32OfBytesLE ($E).srcBytes ($off + 3 * $k))) >>> 8) &&& 0xfff#32).truncate 12)))
    · simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
      rw [hPos2_c]; bv_omega
    · rfl
    · simp only [Val.encodeLE, Val.asInt, dite_true]
    · rw [hMidLen_c]; exact hOutBnd_c
    · rw [hMidLen_c]; simp only [MemW.bytes]; omega
    intro $outNext hOutNext_c
    buf_pure
    have hStep_c := enc12Bit_write_step h3_c h4_c (by rw [hL_c, ($E).hOutInit])
      (by first | exact hT_c | (simpa only [Nat.mul_zero, Nat.add_zero] using hT_c))
    have $hOutLenNext : ($outNext).length = ($E).outInit.length := by
      rw [hOutNext_c, hOutMid_c, hStep_c.1, ($E).hOutInit]
    have $hTakeNext : ($outNext).take ((($off + 3 * ($k + 1)) / 3) * 4) =
        Base64.encode (($E).srcBytes.take ($off + 3 * ($k + 1))) := by
      rw [hOutNext_c, hOutMid_c]
      simpa only [show $off + 3 * $k + 3 = $off + 3 * ($k + 1) by omega] using hStep_c.2
    clear hL_c hT_c hSrcBnd_c hOutBnd_c h3_c h4_c hOutRoom_c hPos0_c hPos2_c
      outMid_c hOutMid_c hMidLen_c hOutNext_c hStep_c))

private theorem blk20_reaches (E : EncCtx) (ab : AllocaId → BitVec 64)
    (off : Nat) (outBuf : List (BitVec 8)) (carry : BitVec 8)
    (h3 : off % 3 = 0) (h4 : off + 4 ≤ E.srcBytes.length) (hremLe : E.srcBytes.length - (off + 3) ≤ 3)
    (hOutLen : outBuf.length = E.outInit.length)
    (hTake : outBuf.take ((off / 3) * 4) = Base64.encode (E.srcBytes.take off)) :
    BufReaches ssse3EncPfn (ssse3EncSymAddr E.pl) ab 0#64 (FinalStop E) 20
      [ .int .w64 E.outPtr
      , .int .w64 (BitVec.ofNat 64 E.srcBytes.length)
      , .int .w64 (E.outPtr + BitVec.ofNat 64 ((off / 3) * 4))
      , .int .w64 E.srcPtr
      , .int .w64 E.statePtr
      , .int .w64 E.outlenPtr
      , .int .w64 (carry.zeroExtend 64)
      , .int .w64 (E.srcPtr + BitVec.ofNat 64 off) ] []
      (encBufMem E (base64StateBytes 0#32 0#32 0#8 E.statePad) outBuf (AsmCore.leBytes64 E.outlenInit))
      x86SimdBufRawSem := by
  buf_enter; buf_pure
  step_enc12_chunk E, off, 0, h3, outBuf, hOutLen, hTake => out1, hOutLen1, hTake1
  have hSrcNext : E.srcPtr + BitVec.ofNat 64 off + 3#64 = E.srcPtr + BitVec.ofNat 64 (off + 3) := by bv_omega
  have hOutNext : E.outPtr + BitVec.ofNat 64 ((off / 3) * 4) + 4#64 =
      E.outPtr + BitVec.ofNat 64 (((off + 3) / 3) * 4) := by
    rw [show ((off + 3) / 3) * 4 = (off / 3) * 4 + 4 by omega]; bv_omega
  rw [hSrcNext, hOutNext]
  exact blk21_reaches E ab (off + 3) out1 carry (by omega) (by omega) hremLe hOutLen1
    (by simpa only [show off + 3 * (0 + 1) = off + 3 by omega] using hTake1)

private theorem blk26_reaches (E : EncCtx) (ab : AllocaId → BitVec 64)
    (off r9 : Nat) (outBuf : List (BitVec 8)) (carry : BitVec 8)
    (hr9 : r9 = 2 ∨ r9 = 3)
    (h3 : off % 3 = 0)
    (hNeed : off + 3 * r9 + 1 ≤ E.srcBytes.length)
    (hremLe : E.srcBytes.length - (off + 3 * r9) ≤ 3)
    (hOutLen : outBuf.length = E.outInit.length)
    (hTake : outBuf.take ((off / 3) * 4) = Base64.encode (E.srcBytes.take off)) :
    BufReaches ssse3EncPfn (ssse3EncSymAddr E.pl) ab 0#64 (FinalStop E) 26
      [ .int .w64 E.outPtr
      , .int .w64 (BitVec.ofNat 64 E.srcBytes.length)
      , .int .w64 (E.outPtr + BitVec.ofNat 64 ((off / 3) * 4))
      , .int .w64 E.srcPtr
      , .int .w64 E.statePtr
      , .int .w64 E.outlenPtr
      , .int .w64 (BitVec.ofNat 64 r9)
      , .int .w64 (carry.zeroExtend 64)
      , .int .w64 (E.srcPtr + BitVec.ofNat 64 off) ] []
      (encBufMem E (base64StateBytes 0#32 0#32 0#8 E.statePad) outBuf (AsmCore.leBytes64 E.outlenInit))
      x86SimdBufRawSem := by
  buf_enter; buf_pure
  step_enc12_chunk E, off, 0, h3, outBuf, hOutLen, hTake => out1, hOutLen1, hTake1
  step_enc12_chunk E, off, 1, h3, out1, hOutLen1, hTake1 => out2, hOutLen2, hTake2
  have hSrc6 : E.srcPtr + BitVec.ofNat 64 off + 6#64 = E.srcPtr + BitVec.ofNat 64 (off + 6) := by bv_omega
  have hOut8 : E.outPtr + BitVec.ofNat 64 ((off / 3) * 4) + 8#64 =
      E.outPtr + BitVec.ofNat 64 (((off + 6) / 3) * 4) := by
    rw [show ((off + 6) / 3) * 4 = (off / 3) * 4 + 8 by omega]; bv_omega
  rcases hr9 with rfl | rfl
  · simp only [show ((BitVec.ofNat 64 2).truncate 8 &&& 1#8 != 0#8) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    buf_enter; buf_pure
    rw [hSrc6, hOut8]
    exact blk21_reaches E ab (off + 6) out2 carry (by omega) (by omega) (by omega) hOutLen2
      (by simpa only [show off + 3 * (1 + 1) = off + 6 by omega] using hTake2)
  · simp only [show ((BitVec.ofNat 64 3).truncate 8 &&& 1#8 != 0#8) = true by decide, ↓reduceIte]
    rw [hSrc6, hOut8]
    exact blk20_reaches E ab (off + 6) out2 carry (by omega) (by omega) (by omega) hOutLen2
      (by simpa only [show off + 3 * (1 + 1) = off + 6 by omega] using hTake2)

private theorem blk25_reaches (E : EncCtx) (ab : AllocaId → BitVec 64)
    (off : Nat) (outBuf : List (BitVec 8)) (carry : BitVec 8)
    (h3 : off % 3 = 0)
    (hNeed : off + 13 ≤ E.srcBytes.length)
    (hremLe : E.srcBytes.length - (off + 12) ≤ 3)
    (hOutLen : outBuf.length = E.outInit.length)
    (hTake : outBuf.take ((off / 3) * 4) = Base64.encode (E.srcBytes.take off)) :
    BufReaches ssse3EncPfn (ssse3EncSymAddr E.pl) ab 0#64 (FinalStop E) 25
      [ .int .w64 E.outPtr
      , .int .w64 (BitVec.ofNat 64 E.srcBytes.length)
      , .int .w64 (E.outPtr + BitVec.ofNat 64 ((off / 3) * 4))
      , .int .w64 E.srcPtr
      , .int .w64 E.statePtr
      , .int .w64 E.outlenPtr
      , .int .w64 4#64
      , .int .w64 (carry.zeroExtend 64)
      , .int .w64 (E.srcPtr + BitVec.ofNat 64 off) ] []
      (encBufMem E (base64StateBytes 0#32 0#32 0#8 E.statePad) outBuf (AsmCore.leBytes64 E.outlenInit))
      x86SimdBufRawSem := by
  buf_enter; buf_pure
  step_enc12_chunk E, off, 0, h3, outBuf, hOutLen, hTake => out1, hOutLen1, hTake1
  step_enc12_chunk E, off, 1, h3, out1, hOutLen1, hTake1 => out2, hOutLen2, hTake2
  step_enc12_chunk E, off, 2, h3, out2, hOutLen2, hTake2 => out3, hOutLen3, hTake3
  step_enc12_chunk E, off, 3, h3, out3, hOutLen3, hTake3 => out4, hOutLen4, hTake4
  -- r9 = 4: bit 1 is 0 -> T => B19; in B19 bit 0 is 0 -> T => B21
  simp only [↓reduceIte]
  buf_enter; buf_pure
  simp only [↓reduceIte]
  have hSrc12 : E.srcPtr + BitVec.ofNat 64 off + 12#64 = E.srcPtr + BitVec.ofNat 64 (off + 12) := by bv_omega
  have hOut16 : E.outPtr + BitVec.ofNat 64 ((off / 3) * 4) + 16#64 =
      E.outPtr + BitVec.ofNat 64 (((off + 12) / 3) * 4) := by
    rw [show ((off + 12) / 3) * 4 = (off / 3) * 4 + 16 by omega]; bv_omega
  rw [hSrc12, hOut16]
  exact blk21_reaches E ab (off + 12) out4 carry (by omega) (by omega) hremLe hOutLen4
    (by simpa only [show off + 3 * (3 + 1) = off + 12 by omega] using hTake4)

private theorem blk17_reaches (E : EncCtx) (ab : AllocaId → BitVec 64)
    (off r9 : Nat) (outBuf : List (BitVec 8)) (carry : BitVec 8)
    (h3 : off % 3 = 0) (hoff : off + 4 ≤ E.srcBytes.length) (hremLe : E.srcBytes.length - off ≤ 15)
    (hr9Eq : r9 = (E.srcBytes.length - off - 1) / 3)
    (hOutLen : outBuf.length = E.outInit.length)
    (hTake : outBuf.take ((off / 3) * 4) = Base64.encode (E.srcBytes.take off)) :
    BufReaches ssse3EncPfn (ssse3EncSymAddr E.pl) ab 0#64 (FinalStop E) 17
      [ .int .w64 E.outPtr
      , .int .w64 (E.outPtr + BitVec.ofNat 64 ((off / 3) * 4))
      , .int .w64 E.srcPtr
      , .int .w64 E.statePtr
      , .int .w64 E.outlenPtr
      , .int .w64 (BitVec.ofNat 64 r9)
      , .int .w64 (carry.zeroExtend 64)
      , .int .w64 (E.srcPtr + BitVec.ofNat 64 off)
      , .int .w64 (BitVec.ofNat 64 E.srcBytes.length) ] []
      (encBufMem E (base64StateBytes 0#32 0#32 0#8 E.statePad) outBuf (AsmCore.leBytes64 E.outlenInit))
      x86SimdBufRawSem := by
  have hr9Cases : r9 = 1 ∨ r9 = 2 ∨ r9 = 3 ∨ r9 = 4 := by omega
  rcases hr9Cases with rfl | rfl | rfl | rfl
  · -- r9 = 1: B17 -> B18 -> B19 -> B20
    buf_enter; buf_pure; simp only [Bool.false_eq_true, ↓reduceIte]
    buf_enter; buf_pure; simp only [Bool.false_eq_true, ↓reduceIte]
    buf_enter; buf_pure; simp only [Bool.false_eq_true, ↓reduceIte]
    exact blk20_reaches E ab off outBuf carry h3 (by omega) (by omega) hOutLen hTake
  · -- r9 = 2: B17 -> B18 -> B26
    buf_enter; buf_pure; simp only [Bool.false_eq_true, ↓reduceIte]
    buf_enter; buf_pure; simp only [↓reduceIte]
    exact blk26_reaches E ab off 2 outBuf carry (Or.inl rfl) h3 (by omega) (by omega) hOutLen hTake
  · -- r9 = 3: B17 -> B18 -> B26
    buf_enter; buf_pure; simp only [Bool.false_eq_true, ↓reduceIte]
    buf_enter; buf_pure; simp only [↓reduceIte]
    exact blk26_reaches E ab off 3 outBuf carry (Or.inr rfl) h3 (by omega) (by omega) hOutLen hTake
  · -- r9 = 4: B17 -> B25
    buf_enter; buf_pure; simp only [↓reduceIte]
    exact blk25_reaches E ab off outBuf carry h3 (by omega) (by omega) hOutLen hTake

private theorem blk14_reaches (E : EncCtx) (ab : AllocaId → BitVec 64)
    (off : Nat) (outBuf : List (BitVec 8)) (carry : BitVec 8)
    (h3 : off % 3 = 0) (hoff : off + 4 ≤ E.srcBytes.length) (hremLe : E.srcBytes.length - off ≤ 15)
    (hOutLen : outBuf.length = E.outInit.length)
    (hTake : outBuf.take ((off / 3) * 4) = Base64.encode (E.srcBytes.take off)) :
    BufReaches ssse3EncPfn (ssse3EncSymAddr E.pl) ab 0#64 (FinalStop E) 14
      [ .int .w64 E.outPtr
      , .int .w64 (BitVec.ofNat 64 E.srcBytes.length)
      , .int .w64 (E.outPtr + BitVec.ofNat 64 ((off / 3) * 4))
      , .int .w64 E.srcPtr
      , .int .w64 E.statePtr
      , .int .w64 E.outlenPtr
      , .int .w64 (carry.zeroExtend 64)
      , .int .w64 (BitVec.ofNat 64 (E.srcBytes.length - off))
      , .int .w64 (E.srcPtr + BitVec.ofNat 64 off) ] []
      (encBufMem E (base64StateBytes 0#32 0#32 0#8 E.statePad) outBuf (AsmCore.leBytes64 E.outlenInit))
      x86SimdBufRawSem := by
  buf_enter; buf_pure
  have hSub1 : BitVec.ofNat 64 (E.srcBytes.length - off) + 0xffffffffffffffff#64 =
      BitVec.ofNat 64 (E.srcBytes.length - off - 1) :=
    bv64_add_neg1 (by omega) (by have := E.hSrcLt; omega)
  have hUlt25 : BitVec.ult (BitVec.ofNat 64 (E.srcBytes.length - off)) 0x19#64 = true := by
    simp [BitVec.ult]; omega
  have hDiv3 : evalBinOp .mulhU .w64 (BitVec.ofNat 64 (E.srcBytes.length - off - 1)) 0xaaaaaaaaaaaaaaab#64 >>> 1 =
      BitVec.ofNat 64 ((E.srcBytes.length - off - 1) / 3) :=
    mulhU_magic_div3_bv (x := E.srcBytes.length - off - 1) (by omega)
  simp only [hUlt25, ↓reduceIte, hSub1, hDiv3]
  exact blk17_reaches E ab off ((E.srcBytes.length - off - 1) / 3) outBuf carry
    h3 hoff hremLe rfl hOutLen hTake

private theorem blk13_reaches (E : EncCtx) (ab : AllocaId → BitVec 64)
    (off : Nat) (outBuf : List (BitVec 8)) (carry : BitVec 8)
    (h3 : off % 3 = 0) (hoff : off ≤ E.srcBytes.length) (hremLe : E.srcBytes.length - off ≤ 15)
    (hOutLen : outBuf.length = E.outInit.length)
    (hTake : outBuf.take ((off / 3) * 4) = Base64.encode (E.srcBytes.take off)) :
    BufReaches ssse3EncPfn (ssse3EncSymAddr E.pl) ab 0#64 (FinalStop E) 13
      [ .int .w64 E.outPtr
      , .int .w64 (BitVec.ofNat 64 E.srcBytes.length)
      , .int .w64 (E.outPtr + BitVec.ofNat 64 ((off / 3) * 4))
      , .int .w64 E.srcPtr
      , .int .w64 E.statePtr
      , .int .w64 E.outlenPtr
      , .int .w64 (carry.zeroExtend 64)
      , .int .w64 (E.srcPtr + BitVec.ofNat 64 off) ] []
      (encBufMem E (base64StateBytes 0#32 0#32 0#8 E.statePad) outBuf (AsmCore.leBytes64 E.outlenInit))
      x86SimdBufRawSem := by
  have hRem1 : E.srcPtr - (E.srcPtr + BitVec.ofNat 64 off) + BitVec.ofNat 64 E.srcBytes.length =
      BitVec.ofNat 64 (E.srcBytes.length - off) := by
    have hlt : E.srcBytes.length < 2 ^ 64 := by have := E.hSrcLt; omega
    have hsub : BitVec.ofNat 64 E.srcBytes.length - BitVec.ofNat 64 off =
        BitVec.ofNat 64 (E.srcBytes.length - off) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
    rw [← hsub]; bv_omega
  buf_enter; buf_pure
  rw [hRem1]
  by_cases hLt4 : E.srcBytes.length - off < 4
  · have hUlt : BitVec.ult (BitVec.ofNat 64 (E.srcBytes.length - off)) 4#64 = true := by
      simp [BitVec.ult]; omega
    simp only [hUlt, ↓reduceIte]
    exact blk21_reaches E ab off outBuf carry h3 hoff (by omega) hOutLen hTake
  · have hUlt : BitVec.ult (BitVec.ofNat 64 (E.srcBytes.length - off)) 4#64 = false := by
      simp [BitVec.ult]; omega
    simp only [hUlt, Bool.false_eq_true, ↓reduceIte]
    exact blk14_reaches E ab off outBuf carry h3 (by omega) hremLe hOutLen hTake

/-! ## 6. Stage 1: SSSE3 12-to-16 Byte Loop, Tails, & Entry (`B0..B12`) -/

/-- Step one aligned 16-byte SIMD constant load (`Op.assert` + `Op.load .w128`) from Cell `cellIdx`. -/
local macro "step_cst16" cellIdx:num "," hAl:term : tactic =>
  `(tactic| (
    have hAl_s := $hAl
    try buf_steps
    apply buf_step_assert_true
    · simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.asBool, ssse3EncSymAddr, hAl_s, beq_self_eq_true]
    try buf_steps
    buf_load $cellIdx
    · exact read_cst16_cell _ _
    clear hAl_s))

/-- Step the 16-byte SSSE3 output store at `(off + 12 * k) / 3 * 4`, introducing a fresh atomic
    `outNext` buffer with updated length and `Base64.encode` prefix invariants. -/
local macro "step_ssse3_store" E:ident "," off:ident "," k:term ","
    outCur:ident "," hOutLenCur:ident "," hTakeCur:ident "," kernelEq:ident "=>"
    outNext:ident "," hOutLenNext:ident "," hTakeNext:ident : tactic =>
  `(tactic| (
    have hL_s := $hOutLenCur
    have hT_s := $hTakeCur
    have h3_s : ($off + 12 * $k) % 3 = 0 := by omega
    have h16_s : $off + 12 * $k + 16 ≤ ($E).srcBytes.length := by omega
    have hOutBnd_s : ($outCur).length ≤ 2 ^ 64 := by
      rw [hL_s, ($E).hOutInit]; exact encodedLen_le_2p64 ($E).hSrcLt
    have hOutRoom_s : (($off + 12 * $k) / 3) * 4 + 16 ≤ ($outCur).length := by
      rw [hL_s, ($E).hOutInit]; exact encode_write_bounds_general h3_s h16_s
    have hPos_s : (($off + 12 * $k) / 3) * 4 = ($off / 3) * 4 + 16 * $k := by omega
    apply buf_step_store_out_fresh (pos := (($off + 12 * $k) / 3) * 4)
      (v := .v128 (encTranslate128 (encReshuffle128 encShufMaskLo0 (AsmCore.word128OfBytesLE ($E).srcBytes ($off + 12 * $k)))))
      (bs := AsmCore.leBytes128 (encTranslate128 (encReshuffle128 encShufMaskLo0 (AsmCore.word128OfBytesLE ($E).srcBytes ($off + 12 * $k)))))
    · simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
      rw [hPos_s]; bv_omega
    · simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      exact congrArg Val.v128 ($kernelEq _)
    · rfl
    · exact hOutBnd_s
    · simp only [MemW.bytes]; omega
    intro $outNext hOutNext_s
    have hStep_s := ssse3_write_step h3_s h16_s (by rw [hL_s, ($E).hOutInit])
      (by first | exact hT_s | (simpa only [Nat.mul_zero, Nat.add_zero] using hT_s))
    have $hOutLenNext : ($outNext).length = ($E).outInit.length := by
      rw [hOutNext_s, hStep_s.1, ($E).hOutInit]
    have $hTakeNext : ($outNext).take ((($off + 12 * ($k + 1)) / 3) * 4) =
        Base64.encode (($E).srcBytes.take ($off + 12 * ($k + 1))) := by
      rw [hOutNext_s]
      simpa only [show $off + 12 * $k + 12 = $off + 12 * ($k + 1) by omega] using hStep_s.2
    clear hL_s hT_s h3_s h16_s hOutBnd_s hOutRoom_s hPos_s hOutNext_s hStep_s))

/-- Step one full straight-line SSSE3 chunk (`movdqu` load, 11 SIMD ops, `movdqu` store) at
    `off + 12 * k`, producing a fresh atomic `outNext`. -/
local macro "step_ssse3_chunk" E:ident "," off:ident "," k:term ","
    outCur:ident "," hOutLenCur:ident "," hTakeCur:ident "," kernelEq:ident "=>"
    outNext:ident "," hOutLenNext:ident "," hTakeNext:ident : tactic =>
  `(tactic| (
    have hSrcBnd_s : ($E).srcBytes.length ≤ 2 ^ 64 := by have := ($E).hSrcLt; omega
    buf_steps
    buf_load 1
    · first
      | (rw [show ($E).srcPtr + BitVec.ofNat 64 $off + BitVec.ofNat 64 (12 * $k) =
            ($E).srcPtr + BitVec.ofNat 64 ($off + 12 * $k) by bv_omega]
         exact BufCell.read_init_w128 ($E).srcPtr .discarded ($E).srcBytes ($off + 12 * $k) hSrcBnd_s (by omega))
      | (rw [show ($E).srcPtr + BitVec.ofNat 64 $off =
            ($E).srcPtr + BitVec.ofNat 64 ($off + 12 * $k) by rw [show $off + 12 * $k = $off by omega]]
         exact BufCell.read_init_w128 ($E).srcPtr .discarded ($E).srcBytes ($off + 12 * $k) hSrcBnd_s (by omega))
    buf_steps
    step_ssse3_store $E, $off, $k, $outCur, $hOutLenCur, $hTakeCur, $kernelEq => $outNext, $hOutLenNext, $hTakeNext
    clear hSrcBnd_s))

private theorem blk11_reaches (E : EncCtx) (ab : AllocaId → BitVec 64)
    (off q : Nat) (outBuf : List (BitVec 8)) (carry : BitVec 8)
    (hGe16 : 16 ≤ E.srcBytes.length)
    (hq : q = (E.srcBytes.length - 4) / 12)
    (hoff : off = 12 * (2 * (q / 2)))
    (hOutLen : outBuf.length = E.outInit.length)
    (hTake : outBuf.take ((off / 3) * 4) = Base64.encode (E.srcBytes.take off)) :
    BufReaches ssse3EncPfn (ssse3EncSymAddr E.pl) ab 0#64 (FinalStop E) 11
      [ .int .w64 E.outPtr
      , .int .w64 (BitVec.ofNat 64 E.srcBytes.length)
      , .int .w64 (E.outPtr + BitVec.ofNat 64 ((off / 3) * 4))
      , .int .w64 E.srcPtr
      , .int .w64 E.statePtr
      , .int .w64 E.outlenPtr
      , .int .w64 (BitVec.ofNat 64 q)
      , .int .w64 (carry.zeroExtend 64)
      , .int .w64 (E.srcPtr + BitVec.ofNat 64 off) ] []
      (encBufMem E (base64StateBytes 0#32 0#32 0#8 E.statePad) outBuf (AsmCore.leBytes64 E.outlenInit))
      x86SimdBufRawSem := by
  buf_enter; buf_pure
  rw [bv64_trunc8_and_bit_eq_zero q 0 (by decide)]
  by_cases hb : q % 2 = 0
  · simp only [Nat.pow_zero, Nat.div_one, hb, decide_true, ↓reduceIte]
    exact blk13_reaches E ab off outBuf carry (by omega) (by omega) (by omega) hOutLen hTake
  · simp only [Nat.pow_zero, Nat.div_one, hb, decide_false, Bool.false_eq_true, ↓reduceIte]
    -- B12: 1x SSSE3 with interleaved aligned cst16 loads (Form B)
    have hSrcBnd : E.srcBytes.length ≤ 2 ^ 64 := by have := E.hSrcLt; omega
    buf_enter; buf_steps
    buf_load 1
    · exact BufCell.read_init_w128 E.srcPtr .discarded E.srcBytes off hSrcBnd (by omega)
    step_cst16 6, E.hAl30; step_cst16 7, E.hAlC0; step_cst16 8, E.hAlB0; step_cst16 9, E.hAl20
    step_cst16 10, E.hAl100; step_cst16 11, E.hAl70; step_cst16 12, E.hAl50; step_cst16 13, E.hAlA0
    buf_steps
    step_ssse3_store E, off, 0, outBuf, hOutLen, hTake, ssse3_kernel_eqB => out1, hOutLen1, hTake1
    buf_pure
    rw [show E.srcPtr + BitVec.ofNat 64 off + 12#64 = E.srcPtr + BitVec.ofNat 64 (off + 12) by bv_omega,
        show E.outPtr + BitVec.ofNat 64 ((off / 3) * 4) + 16#64 =
          E.outPtr + BitVec.ofNat 64 (((off + 12) / 3) * 4) by
          rw [show ((off + 12) / 3) * 4 = (off / 3) * 4 + 16 by omega]; bv_omega]
    exact blk13_reaches E ab (off + 12) out1 carry (by omega) (by omega) (by omega) hOutLen1
      (by simpa only [show off + 12 * (0 + 1) = off + 12 by omega] using hTake1)

private theorem blk9_reaches (E : EncCtx) (ab : AllocaId → BitVec 64)
    (off q : Nat) (outBuf : List (BitVec 8)) (carry : BitVec 8)
    (hGe16 : 16 ≤ E.srcBytes.length)
    (hq : q = (E.srcBytes.length - 4) / 12)
    (hoff : off = 12 * (4 * (q / 4)))
    (hOutLen : outBuf.length = E.outInit.length)
    (hTake : outBuf.take ((off / 3) * 4) = Base64.encode (E.srcBytes.take off)) :
    BufReaches ssse3EncPfn (ssse3EncSymAddr E.pl) ab 0#64 (FinalStop E) 9
      [ .int .w64 E.outPtr
      , .int .w64 (E.outPtr + BitVec.ofNat 64 ((off / 3) * 4))
      , .int .w64 E.srcPtr
      , .int .w64 E.statePtr
      , .int .w64 E.outlenPtr
      , .int .w64 (BitVec.ofNat 64 q)
      , .int .w64 (carry.zeroExtend 64)
      , .int .w64 (E.srcPtr + BitVec.ofNat 64 off)
      , .int .w64 (BitVec.ofNat 64 E.srcBytes.length) ] []
      (encBufMem E (base64StateBytes 0#32 0#32 0#8 E.statePad) outBuf (AsmCore.leBytes64 E.outlenInit))
      x86SimdBufRawSem := by
  buf_enter; buf_pure
  rw [bv64_trunc8_and_bit_eq_zero q 1 (by decide)]
  by_cases hb : (q / 2) % 2 = 0
  · simp only [show (2 ^ 1 : Nat) = 2 by decide, hb, decide_true, ↓reduceIte]
    exact blk11_reaches E ab off q outBuf carry hGe16 hq (by omega) hOutLen hTake
  · simp only [show (2 ^ 1 : Nat) = 2 by decide, hb, decide_false, Bool.false_eq_true, ↓reduceIte]
    -- B10: 2x SSSE3 (chunk 0 interleaved cst16 Form A; chunk 1 Form B)
    have hSrcBnd : E.srcBytes.length ≤ 2 ^ 64 := by have := E.hSrcLt; omega
    buf_enter; buf_steps
    buf_load 1
    · exact BufCell.read_init_w128 E.srcPtr .discarded E.srcBytes off hSrcBnd (by omega)
    step_cst16 6, E.hAl30; step_cst16 7, E.hAlC0; step_cst16 8, E.hAlB0; step_cst16 9, E.hAl20
    step_cst16 10, E.hAl100; step_cst16 11, E.hAl70; step_cst16 12, E.hAl50; step_cst16 13, E.hAlA0
    buf_steps
    step_ssse3_store E, off, 0, outBuf, hOutLen, hTake, ssse3_kernel_eqA => out1, hOutLen1, hTake1
    step_ssse3_chunk E, off, 1, out1, hOutLen1, hTake1, ssse3_kernel_eqB => out2, hOutLen2, hTake2
    buf_pure
    rw [show E.srcPtr + BitVec.ofNat 64 off + 24#64 = E.srcPtr + BitVec.ofNat 64 (off + 24) by bv_omega,
        show E.outPtr + BitVec.ofNat 64 ((off / 3) * 4) + 32#64 =
          E.outPtr + BitVec.ofNat 64 (((off + 24) / 3) * 4) by
          rw [show ((off + 24) / 3) * 4 = (off / 3) * 4 + 32 by omega]; bv_omega]
    exact blk11_reaches E ab (off + 24) q out2 carry hGe16 hq (by omega) hOutLen2
      (by simpa only [show off + 12 * (1 + 1) = off + 24 by omega] using hTake2)

private theorem blk7_reaches (E : EncCtx) (ab : AllocaId → BitVec 64)
    (off q : Nat) (outBuf : List (BitVec 8)) (carry : BitVec 8)
    (hGe16 : 16 ≤ E.srcBytes.length)
    (hq : q = (E.srcBytes.length - 4) / 12)
    (hoff : off = 96 * (q / 8))
    (hOutLen : outBuf.length = E.outInit.length)
    (hTake : outBuf.take ((off / 3) * 4) = Base64.encode (E.srcBytes.take off)) :
    BufReaches ssse3EncPfn (ssse3EncSymAddr E.pl) ab 0#64 (FinalStop E) 7
      [ .int .w64 E.outPtr
      , .int .w64 (E.outPtr + BitVec.ofNat 64 ((off / 3) * 4))
      , .int .w64 E.srcPtr
      , .int .w64 E.statePtr
      , .int .w64 E.outlenPtr
      , .int .w64 (BitVec.ofNat 64 q)
      , .int .w64 (carry.zeroExtend 64)
      , .int .w64 (E.srcPtr + BitVec.ofNat 64 off)
      , .int .w64 (BitVec.ofNat 64 E.srcBytes.length) ] []
      (encBufMem E (base64StateBytes 0#32 0#32 0#8 E.statePad) outBuf (AsmCore.leBytes64 E.outlenInit))
      x86SimdBufRawSem := by
  buf_enter; buf_pure
  rw [bv64_trunc8_and_bit_eq_zero q 2 (by decide)]
  by_cases hb : (q / 4) % 2 = 0
  · simp only [show (2 ^ 2 : Nat) = 4 by decide, hb, decide_true, ↓reduceIte]
    exact blk9_reaches E ab off q outBuf carry hGe16 hq (by omega) hOutLen hTake
  · simp only [show (2 ^ 2 : Nat) = 4 by decide, hb, decide_false, Bool.false_eq_true, ↓reduceIte]
    -- B8: 4x SSSE3 (chunk 0 interleaved cst16 Form A; chunks 1-2 Form A; chunk 3 Form B)
    have hSrcBnd : E.srcBytes.length ≤ 2 ^ 64 := by have := E.hSrcLt; omega
    buf_enter; buf_steps
    buf_load 1
    · exact BufCell.read_init_w128 E.srcPtr .discarded E.srcBytes off hSrcBnd (by omega)
    step_cst16 6, E.hAl30; step_cst16 7, E.hAlC0; step_cst16 8, E.hAlB0; step_cst16 9, E.hAl20
    step_cst16 10, E.hAl100; step_cst16 11, E.hAl70; step_cst16 12, E.hAl50; step_cst16 13, E.hAlA0
    buf_steps
    step_ssse3_store E, off, 0, outBuf, hOutLen, hTake, ssse3_kernel_eqA => out1, hOutLen1, hTake1
    step_ssse3_chunk E, off, 1, out1, hOutLen1, hTake1, ssse3_kernel_eqA => out2, hOutLen2, hTake2
    step_ssse3_chunk E, off, 2, out2, hOutLen2, hTake2, ssse3_kernel_eqA => out3, hOutLen3, hTake3
    step_ssse3_chunk E, off, 3, out3, hOutLen3, hTake3, ssse3_kernel_eqB => out4, hOutLen4, hTake4
    buf_pure
    rw [show E.srcPtr + BitVec.ofNat 64 off + 48#64 = E.srcPtr + BitVec.ofNat 64 (off + 48) by bv_omega,
        show E.outPtr + BitVec.ofNat 64 ((off / 3) * 4) + 64#64 =
          E.outPtr + BitVec.ofNat 64 (((off + 48) / 3) * 4) by
          rw [show ((off + 48) / 3) * 4 = (off / 3) * 4 + 64 by omega]; bv_omega]
    exact blk9_reaches E ab (off + 48) q out4 carry hGe16 hq (by omega) hOutLen4
      (by simpa only [show off + 12 * (3 + 1) = off + 48 by omega] using hTake4)

private theorem blk6_step_once (E : EncCtx) (ab : AllocaId → BitVec 64)
    (off q n : Nat) (outBuf : List (BitVec 8)) (carry : BitVec 8)
    (hGe16 : 16 ≤ E.srcBytes.length)
    (hq : q = (E.srcBytes.length - 4) / 12)
    (h3 : off % 3 = 0)
    (hoffEnd : off + 96 * (n + 1) = 96 * (q / 8))
    (hOutLen : outBuf.length = E.outInit.length)
    (hTake : outBuf.take ((off / 3) * 4) = Base64.encode (E.srcBytes.take off))
    (hLoop : ∀ (m : Nat) (out8 : List (BitVec 8)), n = m + 1 →
      out8.length = E.outInit.length →
      out8.take (((off + 96) / 3) * 4) = Base64.encode (E.srcBytes.take (off + 96)) →
      BufReaches ssse3EncPfn (ssse3EncSymAddr E.pl) ab 0#64 (FinalStop E) 6
        [ .int .w64 E.outPtr
        , .int .w64 (BitVec.ofNat 64 (m + 1))
        , .int .w64 (E.outPtr + BitVec.ofNat 64 (((off + 96) / 3) * 4))
        , .int .w64 E.srcPtr
        , .int .w64 E.statePtr
        , .int .w64 E.outlenPtr
        , .int .w64 (BitVec.ofNat 64 q)
        , .int .w64 (carry.zeroExtend 64)
        , .int .w64 (E.srcPtr + BitVec.ofNat 64 (off + 96))
        , .int .w64 (BitVec.ofNat 64 E.srcBytes.length)
        , .v128 encShufMaskLo0, .v128 encMaskT0, .v128 encMulHiMask, .v128 encMaskT2
        , .v128 encMulLoMask, .v128 encSub51, .v128 encCmp25, .v128 encTranslateLut ] []
        (encBufMem E (base64StateBytes 0#32 0#32 0#8 E.statePad) out8 (AsmCore.leBytes64 E.outlenInit))
        x86SimdBufRawSem) :
    BufReaches ssse3EncPfn (ssse3EncSymAddr E.pl) ab 0#64 (FinalStop E) 6
      [ .int .w64 E.outPtr
      , .int .w64 (BitVec.ofNat 64 (n + 1))
      , .int .w64 (E.outPtr + BitVec.ofNat 64 ((off / 3) * 4))
      , .int .w64 E.srcPtr
      , .int .w64 E.statePtr
      , .int .w64 E.outlenPtr
      , .int .w64 (BitVec.ofNat 64 q)
      , .int .w64 (carry.zeroExtend 64)
      , .int .w64 (E.srcPtr + BitVec.ofNat 64 off)
      , .int .w64 (BitVec.ofNat 64 E.srcBytes.length)
      , .v128 encShufMaskLo0, .v128 encMaskT0, .v128 encMulHiMask, .v128 encMaskT2
      , .v128 encMulLoMask, .v128 encSub51, .v128 encCmp25, .v128 encTranslateLut ] []
      (encBufMem E (base64StateBytes 0#32 0#32 0#8 E.statePad) outBuf (AsmCore.leBytes64 E.outlenInit))
      x86SimdBufRawSem := by
  buf_enter
  step_ssse3_chunk E, off, 0, outBuf, hOutLen, hTake, ssse3_kernel_eqA => out1, hOutLen1, hTake1
  step_ssse3_chunk E, off, 1, out1, hOutLen1, hTake1, ssse3_kernel_eqA => out2, hOutLen2, hTake2
  step_ssse3_chunk E, off, 2, out2, hOutLen2, hTake2, ssse3_kernel_eqA => out3, hOutLen3, hTake3
  step_ssse3_chunk E, off, 3, out3, hOutLen3, hTake3, ssse3_kernel_eqA => out4, hOutLen4, hTake4
  step_ssse3_chunk E, off, 4, out4, hOutLen4, hTake4, ssse3_kernel_eqA => out5, hOutLen5, hTake5
  step_ssse3_chunk E, off, 5, out5, hOutLen5, hTake5, ssse3_kernel_eqA => out6, hOutLen6, hTake6
  step_ssse3_chunk E, off, 6, out6, hOutLen6, hTake6, ssse3_kernel_eqA => out7, hOutLen7, hTake7
  step_ssse3_chunk E, off, 7, out7, hOutLen7, hTake7, ssse3_kernel_eqA => out8, hOutLen8, hTake8
  buf_pure
  have hDec : BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 n :=
    bv64_add_neg1 (by omega) (by have := E.hSrcLt; omega)
  have hSrc96 : E.srcPtr + BitVec.ofNat 64 off + 96#64 = E.srcPtr + BitVec.ofNat 64 (off + 96) := by bv_omega
  have hOut128 : E.outPtr + BitVec.ofNat 64 ((off / 3) * 4) - 0xffffffffffffff80#64 =
      E.outPtr + BitVec.ofNat 64 (((off + 96) / 3) * 4) := by
    rw [bv64_sub_neg128, show ((off + 96) / 3) * 4 = (off / 3) * 4 + 128 by omega]; bv_omega
  have hTake8' : out8.take (((off + 96) / 3) * 4) = Base64.encode (E.srcBytes.take (off + 96)) := by
    simpa only [show off + 12 * (7 + 1) = off + 96 by omega] using hTake8
  rw [hDec, hSrc96, hOut128]
  cases n with
  | zero =>
    simp only [show (BitVec.ofNat 64 0 != 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
    exact blk7_reaches E ab (off + 96) q out8 carry hGe16 hq (by omega) hOutLen8 hTake8'
  | succ m =>
    have hNe : (BitVec.ofNat 64 (m + 1) != 0#64) = true := by
      rw [bne_iff_ne]; intro hEq
      have hZ := congrArg BitVec.toNat hEq
      have hLt : m + 1 < 2 ^ 64 := by have := E.hSrcLt; omega
      simp [Nat.mod_eq_of_lt hLt] at hZ
    simp only [hNe, ↓reduceIte]
    exact hLoop m out8 rfl hOutLen8 hTake8'

private theorem blk6_loop_reaches (E : EncCtx) (ab : AllocaId → BitVec 64)
    (n off q : Nat) (outBuf : List (BitVec 8)) (carry : BitVec 8)
    (hGe16 : 16 ≤ E.srcBytes.length)
    (hq : q = (E.srcBytes.length - 4) / 12)
    (h3 : off % 3 = 0)
    (hoffEnd : off + 96 * (n + 1) = 96 * (q / 8))
    (hOutLen : outBuf.length = E.outInit.length)
    (hTake : outBuf.take ((off / 3) * 4) = Base64.encode (E.srcBytes.take off)) :
    BufReaches ssse3EncPfn (ssse3EncSymAddr E.pl) ab 0#64 (FinalStop E) 6
      [ .int .w64 E.outPtr
      , .int .w64 (BitVec.ofNat 64 (n + 1))
      , .int .w64 (E.outPtr + BitVec.ofNat 64 ((off / 3) * 4))
      , .int .w64 E.srcPtr
      , .int .w64 E.statePtr
      , .int .w64 E.outlenPtr
      , .int .w64 (BitVec.ofNat 64 q)
      , .int .w64 (carry.zeroExtend 64)
      , .int .w64 (E.srcPtr + BitVec.ofNat 64 off)
      , .int .w64 (BitVec.ofNat 64 E.srcBytes.length)
      , .v128 encShufMaskLo0, .v128 encMaskT0, .v128 encMulHiMask, .v128 encMaskT2
      , .v128 encMulLoMask, .v128 encSub51, .v128 encCmp25, .v128 encTranslateLut ] []
      (encBufMem E (base64StateBytes 0#32 0#32 0#8 E.statePad) outBuf (AsmCore.leBytes64 E.outlenInit))
      x86SimdBufRawSem := by
  induction n generalizing off outBuf with
  | zero =>
    exact blk6_step_once E ab off q 0 outBuf carry hGe16 hq h3 hoffEnd hOutLen hTake
      (fun _ _ h => by cases h)
  | succ m ih =>
    exact blk6_step_once E ab off q (m + 1) outBuf carry hGe16 hq h3 hoffEnd hOutLen hTake
      (fun m' out8 hm hOL hTk => by
        cases hm
        exact ih (off + 96) out8 (by omega) (by omega) hOL hTk)

private theorem blk0_reaches (E : EncCtx) (ab : AllocaId → BitVec 64) (arg5 : Val) :
    BufReaches ssse3EncPfn (ssse3EncSymAddr E.pl) ab 0#64 (FinalStop E) 0
      [ .int .w64 E.statePtr
      , .int .w64 E.srcPtr
      , .int .w64 (BitVec.ofNat 64 E.srcBytes.length)
      , .int .w64 E.outPtr
      , .int .w64 E.outlenPtr
      , arg5 ] []
      (encBufMem E (base64StateBytes 0#32 0#32 0#8 E.statePad) E.outInit (AsmCore.leBytes64 E.outlenInit))
      x86SimdBufRawSem := by
  have hStateLen : (base64StateBytes 0#32 0#32 0#8 E.statePad).length = 12 := by
    simp [base64StateBytes, AsmCore.leBytes32, E.hPadLen]
  have hTake0 : E.outInit.take ((0 / 3) * 4) = Base64.encode (E.srcBytes.take 0) := by
    simp [Base64.encode]
  buf_enter; buf_pure
  buf_load 0
  · simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      BufCell.read_init_w32 E.statePtr .full (base64StateBytes 0#32 0#32 0#8 E.statePad) 0
        (by omega) (by omega)
  buf_pure
  buf_load 0
  · exact BufCell.read_init_w8 E.statePtr .full (base64StateBytes 0#32 0#32 0#8 E.statePad) 8
      (by omega) (by omega)
  buf_pure
  have hBytes0 : AsmCore.word32OfBytesLE (base64StateBytes 0#32 0#32 0#8 E.statePad) 0 = 0#32 := by
    simp [base64StateBytes, AsmCore.leBytes32, AsmCore.word32OfBytesLE]
  have hCarry0 : (base64StateBytes 0#32 0#32 0#8 E.statePad)[8]'(by omega) = 0#8 := by
    simp [base64StateBytes, AsmCore.leBytes32]
  simp only [hBytes0, hCarry0, show (0#32 == 2#32) = false by decide, Bool.false_eq_true, ↓reduceIte]
  buf_enter; buf_pure
  simp only [Bool.false_eq_true, ↓reduceIte]
  buf_enter; buf_pure
  simp only [Bool.false_eq_true, ↓reduceIte]
  buf_enter; buf_pure
  by_cases hLt16 : E.srcBytes.length < 16
  · have hUlt : BitVec.ult (BitVec.ofNat 64 E.srcBytes.length) 16#64 = true := by
      simp [BitVec.ult, Nat.mod_eq_of_lt (by have := E.hSrcLt; omega : E.srcBytes.length < 2 ^ 64)]; omega
    simp only [hUlt, ↓reduceIte]
    simpa only [show ((0 / 3) * 4 : Nat) = 0 by decide, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      blk13_reaches E ab 0 E.outInit 0#8 (by decide) (by omega) (by omega) rfl hTake0
  · have hUlt : BitVec.ult (BitVec.ofNat 64 E.srcBytes.length) 16#64 = false := by
      simp [BitVec.ult, Nat.mod_eq_of_lt (by have := E.hSrcLt; omega : E.srcBytes.length < 2 ^ 64)]; omega
    simp only [hUlt, Bool.false_eq_true, ↓reduceIte]
    -- B4: r10 = srclen - 4, r9 = (srclen - 4) / 12
    buf_enter; buf_pure
    have hSub4 : BitVec.ofNat 64 E.srcBytes.length + 0xfffffffffffffffc#64 =
        BitVec.ofNat 64 (E.srcBytes.length - 4) :=
      bv64_add_neg4 (by omega) (by have := E.hSrcLt; omega)
    have hDiv12 : evalBinOp .mulhU .w64 (BitVec.ofNat 64 (E.srcBytes.length - 4)) 0xaaaaaaaaaaaaaaab#64 >>> 3 =
        BitVec.ofNat 64 ((E.srcBytes.length - 4) / 12) :=
      mulhU_magic_div12_bv (x := E.srcBytes.length - 4) (by have := E.hSrcLt; omega)
    rw [hSub4, hDiv12]
    by_cases hLt96 : E.srcBytes.length - 4 < 96
    · have hUlt96 : BitVec.ult (BitVec.ofNat 64 (E.srcBytes.length - 4)) 96#64 = true := by
        simp [BitVec.ult, Nat.mod_eq_of_lt (by have := E.hSrcLt; omega : E.srcBytes.length - 4 < 2 ^ 64)]; omega
      simp only [hUlt96, ↓reduceIte]
      simpa only [show ((0 / 3) * 4 : Nat) = 0 by decide, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
        blk7_reaches E ab 0 ((E.srcBytes.length - 4) / 12) E.outInit 0#8
          (by omega) rfl (by omega) rfl hTake0
    · have hUlt96 : BitVec.ult (BitVec.ofNat 64 (E.srcBytes.length - 4)) 96#64 = false := by
        simp [BitVec.ult, Nat.mod_eq_of_lt (by have := E.hSrcLt; omega : E.srcBytes.length - 4 < 2 ^ 64)]; omega
      simp only [hUlt96, Bool.false_eq_true, ↓reduceIte]
      -- B5: rdx = (srclen - 4) / 96 >= 1, load all 8 aligned cst16 constants -> B6
      buf_enter
      step_cst16 6, E.hAl30; step_cst16 7, E.hAlC0; step_cst16 8, E.hAlB0; step_cst16 9, E.hAl20
      step_cst16 10, E.hAl100; step_cst16 11, E.hAl70; step_cst16 12, E.hAl50; step_cst16 13, E.hAlA0
      buf_pure
      have hDiv96 : evalBinOp .mulhU .w64 (BitVec.ofNat 64 (E.srcBytes.length - 4)) 0xaaaaaaaaaaaaaaab#64 >>> 6 =
          BitVec.ofNat 64 ((E.srcBytes.length - 4) / 96) :=
        mulhU_magic_div96_bv (x := E.srcBytes.length - 4) (by have := E.hSrcLt; omega)
      rw [hDiv96]
      have hTrips : (E.srcBytes.length - 4) / 96 = ((E.srcBytes.length - 4) / 12) / 8 - 1 + 1 := by omega
      rw [hTrips]
      simpa only [show ((0 / 3) * 4 : Nat) = 0 by decide, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
        blk6_loop_reaches E ab (((E.srcBytes.length - 4) / 12) / 8 - 1) 0
          ((E.srcBytes.length - 4) / 12) E.outInit 0#8
          (by omega) rfl (by decide) (by omega) rfl hTake0

/-! ## 7. Lowering Bridge & Exported `FnSpecAt` Theorem -/

private def isExpectedDataRef (d : X86DataRefSite) : Bool :=
  d.effAddend == 0 && (
    (d.symId == 1  && d.target == .atom cst16_off30Atom.id 0) ||
    (d.symId == 2  && d.target == .atom cst16_offc0Atom.id 0) ||
    (d.symId == 3  && d.target == .atom cst16_offb0Atom.id 0) ||
    (d.symId == 4  && d.target == .atom cst16_off20Atom.id 0) ||
    (d.symId == 5  && d.target == .atom cst16_off100Atom.id 0) ||
    (d.symId == 6  && d.target == .atom cst16_off70Atom.id 0) ||
    (d.symId == 7  && d.target == .atom cst16_off50Atom.id 0) ||
    (d.symId == 8  && d.target == .atom cst16_offa0Atom.id 0) ||
    (d.symId == 9  && d.target == .sym "base64_table_enc_12bit" false) ||
    (d.symId == 10 && d.target == .sym "base64_table_enc_6bit" false))

private theorem ssse3Enc_dataRefs_ok :
    base64_stream_encode_ssse3Cert.dataRefs.all isExpectedDataRef = true := by
  decide

private theorem ssse3Enc_envOk
    {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    {c : CpuProfile}
    (hc : c.ssse3 = true)
    (hCode : ctx ⊢ CodeAtomLoaded base64_stream_encode_ssse3Atom pl)
    (hSymEnc6 : pl.symAddr "base64_table_enc_6bit" = pl.atomAddr base64_table_enc_6bitAtom.id)
    (hSymEnc12 : pl.symAddr "base64_table_enc_12bit" = pl.atomAddr base64_table_enc_12bitAtom.id)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    X86AtomEnvOk runCfg .erased none (ctx ∗ X86.cpuOwn c) pl
      { symAddr := ssse3EncSymAddr pl, calls := fun _ _ _ => False, callsInd := fun _ _ _ => False }
      (fun _ => 0) base64_stream_encode_ssse3Cert where
  codeLoaded := X86.Entails.trans (X86.sepConj_elim_left _ _) hCode
  noExtern := hNoExt
  calleeAddrs := by intro _ h; cases h
  calleeSound := by intro _ h; cases h
  calleeStacks := by intro _ h; cases h
  dataRefAddrs := by
    intro d hd
    have hExp := List.all_eq_true.mp ssse3Enc_dataRefs_ok d hd
    simp only [isExpectedDataRef, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hExp
    rcases hExp with ⟨hEff, hCases⟩
    rw [hEff]
    rcases hCases with
      ((((((((⟨hId, hTgt⟩ | ⟨hId, hTgt⟩) | ⟨hId, hTgt⟩) | ⟨hId, hTgt⟩) | ⟨hId, hTgt⟩) |
        ⟨hId, hTgt⟩) | ⟨hId, hTgt⟩) | ⟨hId, hTgt⟩) | ⟨hId, hTgt⟩) | ⟨hId, hTgt⟩ <;>
    · rw [hId, hTgt]
      simp [ssse3EncSymAddr, LinkPlacement.isUndefWeakTarget, LinkPlacement.targetBase,
        hSymEnc6, hSymEnc12]
  cpuOk :=
    cpuOk_of_profile (req := .ssse3) (by simpa [X86CpuReq.holds] using hc)
      (X86.sepConj_elim_right _ _)

private theorem pers_ctx_rodata_align16 {ctx : X86.SepProp} {atom : _root_.X86.ObjLink.ObjDataAtom}
    {pl : LinkPlacement} (hAlign : atom.align = 16)
    (hAtom : ctx ⊢ RODataAtomLoaded atom pl) :
    ctx ⊢ ⌜(pl.atomAddr atom.id &&& 15#64) = 0#64⌝ := by
  refine X86.Entails.trans hAtom (X86.Entails.trans (_root_.X86.ObjLink.roDataAtomLoaded_bounds atom pl) ?_)
  refine X86.pure_elim fun ⟨hMod, _⟩ => X86.pure_intro (bv64_align16_and_eq_zero ?_)
  simpa [hAlign] using hMod

private theorem pers_extract_pure {ctx P Q : X86.SepProp} [X86.SepPersistent ctx] {φ : Prop}
    (hPure : ctx ⊢ ⌜φ⌝) (hCont : φ → (ctx ∗ P) ⊢ Q) :
    (ctx ∗ P) ⊢ Q := by
  have hDup : ctx ⊢ (ctx ∗ ctx) := X86.Entails.of_eq (X86.pers_dup ctx)
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.trans hDup (X86.sepConj_mono_left _ hPure))) ?_
  refine X86.Entails.trans (by sep_perm : ((⌜φ⌝ ∗ ctx) ∗ P) ⊢ (⌜φ⌝ ∗ (ctx ∗ P))) ?_
  exact X86.pure_sepConj_elim_left hCont

private theorem pers_pull_rodata {ctx R : X86.SepProp} [X86.SepPersistent ctx]
    (hR : ctx ⊢ R) :
    ctx ⊢ (ctx ∗ R) :=
  X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_right _ hR)

private theorem list_take5_eq_len6 {α : Type} {xs : List α} {a0 a1 a2 a3 a4 : α}
    (hTake : xs.take 5 = [a0, a1, a2, a3, a4]) (hLen : xs.length = 6) :
    ∃ a5 : α, xs = [a0, a1, a2, a3, a4, a5] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp_all

public section

/-- Placement-generic functional correctness and memory safety of `base64_stream_encode_ssse3`
    under any CPU profile with SSSE3 support (`c.ssse3 = true`). -/
public theorem base64_stream_encode_ssse3_fnSpecAt
    {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (c : CpuProfile)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes outInit statePad : List (BitVec 8))
    (outlenInit : BitVec 64)
    (hc : c.ssse3 = true)
    (hCode : ctx ⊢ CodeAtomLoaded base64_stream_encode_ssse3Atom pl)
    (hEnc6 : ctx ⊢ RODataAtomLoaded base64_table_enc_6bitAtom pl)
    (hEnc12 : ctx ⊢ RODataAtomLoaded base64_table_enc_12bitAtom pl)
    (hCst30 : ctx ⊢ RODataAtomLoaded cst16_off30Atom pl)
    (hCstC0 : ctx ⊢ RODataAtomLoaded cst16_offc0Atom pl)
    (hCstB0 : ctx ⊢ RODataAtomLoaded cst16_offb0Atom pl)
    (hCst20 : ctx ⊢ RODataAtomLoaded cst16_off20Atom pl)
    (hCst100 : ctx ⊢ RODataAtomLoaded cst16_off100Atom pl)
    (hCst70 : ctx ⊢ RODataAtomLoaded cst16_off70Atom pl)
    (hCst50 : ctx ⊢ RODataAtomLoaded cst16_off50Atom pl)
    (hCstA0 : ctx ⊢ RODataAtomLoaded cst16_offa0Atom pl)
    (hSymEnc6 : pl.symAddr "base64_table_enc_6bit" = pl.atomAddr base64_table_enc_6bitAtom.id)
    (hSymEnc12 : pl.symAddr "base64_table_enc_12bit" = pl.atomAddr base64_table_enc_12bitAtom.id)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    FnSpecAt runCfg (pl.atomAddr base64_stream_encode_ssse3Atom.id) ctx
      (streamEncodeFnSpec c statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad outlenInit) := by
  let fnSpec := streamEncodeFnSpec c statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad outlenInit
  let envCtx : ProofLib.X86.V4.X86EnvCtx :=
    { symAddr := ssse3EncSymAddr pl, calls := fun _ _ _ => False, callsInd := fun _ _ _ => False }
  have hEnv := ssse3Enc_envOk (runCfg := runCfg) (pl := pl) (ctx := ctx) (c := c)
    hc hCode hSymEnc6 hSymEnc12 hNoExt
  have hCert := base64_stream_encode_ssse3LowerCert (runCfg := runCfg) (tls := none)
    (ctx := ctx ∗ X86.cpuOwn c) hEnv
  -- Step 1: Build `FnSpecAt` under `ctx ∗ X86.cpuOwn c`, keeping `args = readCallConvArgs base64Sysv6CC rb` (len 6).
  have hAtCpu : FnSpecAt runCfg (pl.atomAddr base64_stream_encode_ssse3Atom.id) (ctx ∗ X86.cpuOwn c) fnSpec := by
    intro rb retAddr cap hsp hdf hcap
    obtain ⟨ab, _, hReach⟩ :=
      hCert rb retAddr cap (fnSpec.spec.post (readCallConvArgs fnSpec.cc rb))
        (fnSpec.spec.post (readCallConvArgs fnSpec.cc rb)) hsp hdf hcap
    refine X86.Reaches.conseq ?_ ?_ hReach
    · have hdup : (ctx ∗ X86.cpuOwn c) ⊢ ((ctx ∗ X86.cpuOwn c) ∗ (ctx ∗ X86.cpuOwn c)) :=
        X86.Entails.of_eq (X86.pers_dup (ctx ∗ X86.cpuOwn c))
      refine X86.Entails.trans (X86.sepConj_mono_left _ hdup) ?_
      refine X86.Entails.trans (by sep_perm :
        (((ctx ∗ X86.cpuOwn c) ∗ (ctx ∗ X86.cpuOwn c)) ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
          X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb)) ⊢
        ((ctx ∗ X86.cpuOwn c) ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
          X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          (ctx ∗ fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb)))) ?_
      refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))
      refine X86.sepImp_intro ?_
      refine X86.Entails.trans (by sep_perm :
        ((ctx ∗ fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb)) ∗ midAllocaRes x86V4Arch.logic ssse3EncFn.allocas ab) ⊢
        (ctx ∗ (fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb) ∗ midAllocaRes x86V4Arch.logic ssse3EncFn.allocas ab))) ?_
      refine X86.Entails.trans ?_ (uninitBupd_intro x86V4Arch.logic _)
      -- Discharge `wpFnTerm` via Tier-1 `BufReaches` (`blk0_reaches`)
      refine pers_extract_pure (pers_ctx_rodata_align16 rfl hCst30) fun hAl30 => ?_
      refine pers_extract_pure (pers_ctx_rodata_align16 rfl hCstC0) fun hAlC0 => ?_
      refine pers_extract_pure (pers_ctx_rodata_align16 rfl hCstB0) fun hAlB0 => ?_
      refine pers_extract_pure (pers_ctx_rodata_align16 rfl hCst20) fun hAl20 => ?_
      refine pers_extract_pure (pers_ctx_rodata_align16 rfl hCst100) fun hAl100 => ?_
      refine pers_extract_pure (pers_ctx_rodata_align16 rfl hCst70) fun hAl70 => ?_
      refine pers_extract_pure (pers_ctx_rodata_align16 rfl hCst50) fun hAl50 => ?_
      refine pers_extract_pure (pers_ctx_rodata_align16 rfl hCstA0) fun hAlA0 => ?_
      -- Unpack `streamEncodeFnSpec` pure precondition
      dsimp only [fnSpec, streamEncodeFnSpec]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (⌜(readCallConvArgs base64Sysv6CC rb).take 5 =
              [.int .w64 statePtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
               .int .w64 outPtr, .int .w64 outlenPtr] ∧
            srcBytes.length < 2 ^ 61 ∧
            outInit.length = Base64.encodedLen srcBytes.length ∧
            statePad.length = 3⌝ ∗
          (ctx ∗
            (X86.cpuOwn c ∗
             X86.ptsTo statePtr .full (base64StateBytes 0#32 0#32 0#8 statePad) ∗
             X86.ptsTo srcPtr .discarded srcBytes ∗
             X86.ptsTo outPtr .full outInit ∗
             X86.ptsTo outlenPtr .full (AsmCore.leBytes64 outlenInit) ∗
             midAllocaRes x86V4Arch.logic ssse3EncFn.allocas ab)))) ?_
      refine X86.pure_sepConj_elim_left fun ⟨hArgs5, hSrcLt, hOutInit, hPadLen⟩ => ?_
      have hArgsLen : (readCallConvArgs base64Sysv6CC rb).length = 6 := rfl
      obtain ⟨arg5, hArgsEq⟩ := list_take5_eq_len6 hArgs5 hArgsLen
      let E : EncCtx :=
        { pl := pl, statePtr := statePtr, srcPtr := srcPtr, outPtr := outPtr, outlenPtr := outlenPtr
          srcBytes := srcBytes, outInit := outInit, statePad := statePad, outlenInit := outlenInit
          hSrcLt := hSrcLt, hOutInit := hOutInit, hPadLen := hPadLen
          hAl30 := hAl30, hAlC0 := hAlC0, hAlB0 := hAlB0, hAl20 := hAl20
          hAl100 := hAl100, hAl70 := hAl70, hAl50 := hAl50, hAlA0 := hAlA0 }
      -- Extract all 10 persistent `.discarded` rodata `ptsTo` cells from `ctx`
      have hRo : ctx ⊢
          (X86.ptsTo (pl.atomAddr base64_table_enc_6bitAtom.id) .discarded base64_table_enc_6bitAtom.bytes ∗
           X86.ptsTo (pl.atomAddr base64_table_enc_12bitAtom.id) .discarded base64_table_enc_12bitAtom.bytes ∗
           X86.ptsTo (pl.atomAddr cst16_off30Atom.id) .discarded (AsmCore.leBytes128 encShufMaskLo0) ∗
           X86.ptsTo (pl.atomAddr cst16_offc0Atom.id) .discarded (AsmCore.leBytes128 encMaskT0) ∗
           X86.ptsTo (pl.atomAddr cst16_offb0Atom.id) .discarded (AsmCore.leBytes128 encMulHiMask) ∗
           X86.ptsTo (pl.atomAddr cst16_off20Atom.id) .discarded (AsmCore.leBytes128 encMaskT2) ∗
           X86.ptsTo (pl.atomAddr cst16_off100Atom.id) .discarded (AsmCore.leBytes128 encMulLoMask) ∗
           X86.ptsTo (pl.atomAddr cst16_off70Atom.id) .discarded (AsmCore.leBytes128 encSub51) ∗
           X86.ptsTo (pl.atomAddr cst16_off50Atom.id) .discarded (AsmCore.leBytes128 encCmp25) ∗
           X86.ptsTo (pl.atomAddr cst16_offa0Atom.id) .discarded (AsmCore.leBytes128 encTranslateLut)) := by
        refine X86.Entails.trans (pers_pull_rodata (X86.Entails.trans hEnc6 (base64_table_enc_6bit_ptsTo pl))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ (pers_pull_rodata (X86.Entails.trans hEnc12 (base64_table_enc_12bit_ptsTo pl)))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (pers_pull_rodata (X86.Entails.trans hCst30 (cst16_off30_ptsTo pl))))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (pers_pull_rodata (X86.Entails.trans hCstC0 (cst16_offc0_ptsTo pl)))))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (pers_pull_rodata (X86.Entails.trans hCstB0 (cst16_offb0_ptsTo pl))))))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (pers_pull_rodata (X86.Entails.trans hCst20 (cst16_off20_ptsTo pl)))))))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (pers_pull_rodata (X86.Entails.trans hCst100 (cst16_off100_ptsTo pl))))))))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (pers_pull_rodata (X86.Entails.trans hCst70 (cst16_off70_ptsTo pl)))))))))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (pers_pull_rodata (X86.Entails.trans hCst50 (cst16_off50_ptsTo pl))))))))))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.Entails.trans hCstA0 (cst16_offa0_ptsTo pl))))))))))) ?_
        sep_perm
      have hAllNil : ssse3EncFn.allocas = [] := rfl
      -- Apply Tier-1 `wpFnTerm_of_wpPromotedBlock_noKept` + `wpPromotedBlock_of_bufReaches`
      have hWp :=
        wpFnTerm_of_wpPromotedBlock_noKept (A := x86V4Arch) (envCtx := envCtx)
          (cfg := mkCallCfg none) (ab := ab) (onExit := fun o _ => runCfg.onExit o)
          ssse3EncFn Mem2RegPlan.empty ssse3Enc_mem2reg_ok rfl
          (interpBufMem x86V4Arch.logic
            (encBufMem E (base64StateBytes 0#32 0#32 0#8 E.statePad) E.outInit (AsmCore.leBytes64 E.outlenInit)) ∗
            X86.cpuOwn c)
          (fun _ =>
            let pfx := streamEncodePrefix srcBytes
            let rem := streamEncodeRemBytes srcBytes
            X86.cpuOwn c ∗
            (∃ₛ carryAfter, ⌜rem ≠ 0 → carryAfter = streamEncodeCarry srcBytes⌝ ∗
              X86.ptsTo statePtr .full (base64StateBytes (BitVec.ofNat 32 rem) 0#32 carryAfter statePad)) ∗
            X86.ptsTo srcPtr .discarded srcBytes ∗
            (∃ₛ tail, ⌜tail.length = outInit.length - pfx.length⌝ ∗ X86.ptsTo outPtr .full (pfx ++ tail)) ∗
            X86.ptsTo outlenPtr .full (AsmCore.leBytes64 (BitVec.ofNat 64 pfx.length)))
          (fun _ =>
            let pfx := streamEncodePrefix srcBytes
            let rem := streamEncodeRemBytes srcBytes
            X86.cpuOwn c ∗
            (∃ₛ carryAfter, ⌜rem ≠ 0 → carryAfter = streamEncodeCarry srcBytes⌝ ∗
              X86.ptsTo statePtr .full (base64StateBytes (BitVec.ofNat 32 rem) 0#32 carryAfter statePad)) ∗
            X86.ptsTo srcPtr .discarded srcBytes ∗
            (∃ₛ tail, ⌜tail.length = outInit.length - pfx.length⌝ ∗ X86.ptsTo outPtr .full (pfx ++ tail)) ∗
            X86.ptsTo outlenPtr .full (AsmCore.leBytes64 (BitVec.ofNat 64 pfx.length)))
          (readCallConvArgs base64Sysv6CC rb)
          (by
            rw [hArgsEq]
            refine wpPromotedBlock_of_bufReaches (A := x86V4Arch) (envCtx := envCtx)
              (cfg := mkCallCfg none) (ab := ab) (onExit := fun o _ => runCfg.onExit o)
              (hSysFrame := (ProofLib.X86.V4.instHasSyscallFrameX86 .erased).frame_l _ _)
              ssse3EncFn Mem2RegPlan.empty ssse3Enc_mem2reg_ok _ _ (FinalStop E) (X86.cpuOwn c)
              (blk0_reaches E ab arg5)
              (fun _ _ _ _ h => by rcases h with ⟨_, _, _, _, hEq, _⟩; cases hEq)
              (fun vals nrs m' h => by
                rcases h with ⟨_, _, carryAfter, outBuf', _, hCarry, hOutLen', hTake', rfl⟩
                refine X86.Entails.trans ?_ (X86.bupd_intro _)
                have hPfxLenLe : (streamEncodePrefix srcBytes).length ≤ outBuf'.length := by
                  rw [hOutLen', hOutInit]; exact streamEncodePrefix_length_le_encodedLen srcBytes
                have hOutSplit : outBuf' = streamEncodePrefix srcBytes ++ outBuf'.drop (streamEncodePrefix srcBytes).length := by
                  have hSp := (List.take_append_drop (streamEncodePrefix srcBytes).length outBuf').symm
                  rw [hTake'] at hSp
                  exact hSp
                have hTailLen : (outBuf'.drop (streamEncodePrefix srcBytes).length).length =
                    outInit.length - (streamEncodePrefix srcBytes).length := by
                  rw [List.length_drop, hOutLen']
                dsimp only [interpBufMem, encBufMem, interpBufCell, planKeptRes,
                  x86V4Arch, x86V4ArchWith, x86IpmLogic, E]
                change (X86.ptsTo statePtr .full (base64StateBytes (BitVec.ofNat 32 (streamEncodeRemBytes srcBytes)) 0#32 carryAfter statePad) ∗
                    X86.ptsTo srcPtr .discarded srcBytes ∗
                    X86.ptsTo outPtr .full outBuf' ∗
                    X86.ptsTo outlenPtr .full (AsmCore.leBytes64 (BitVec.ofNat 64 (streamEncodePrefix srcBytes).length)) ∗
                    X86.ptsTo (pl.atomAddr base64_table_enc_6bitAtom.id) .discarded base64_table_enc_6bitAtom.bytes ∗
                    X86.ptsTo (pl.atomAddr base64_table_enc_12bitAtom.id) .discarded base64_table_enc_12bitAtom.bytes ∗
                    X86.ptsTo (pl.atomAddr cst16_off30Atom.id) .discarded (AsmCore.leBytes128 encShufMaskLo0) ∗
                    X86.ptsTo (pl.atomAddr cst16_offc0Atom.id) .discarded (AsmCore.leBytes128 encMaskT0) ∗
                    X86.ptsTo (pl.atomAddr cst16_offb0Atom.id) .discarded (AsmCore.leBytes128 encMulHiMask) ∗
                    X86.ptsTo (pl.atomAddr cst16_off20Atom.id) .discarded (AsmCore.leBytes128 encMaskT2) ∗
                    X86.ptsTo (pl.atomAddr cst16_off100Atom.id) .discarded (AsmCore.leBytes128 encMulLoMask) ∗
                    X86.ptsTo (pl.atomAddr cst16_off70Atom.id) .discarded (AsmCore.leBytes128 encSub51) ∗
                    X86.ptsTo (pl.atomAddr cst16_off50Atom.id) .discarded (AsmCore.leBytes128 encCmp25) ∗
                    X86.ptsTo (pl.atomAddr cst16_offa0Atom.id) .discarded (AsmCore.leBytes128 encTranslateLut) ∗
                    X86.emp) ∗ X86.cpuOwn c ⊢ _
                rw [hOutSplit]
                -- Drop the 10 `.discarded` rodata cells and pack the 2 existentials
                refine X86.Entails.trans (by sep_perm : _ ⊢
                  (X86.emp ∗ X86.cpuOwn c ∗
                    X86.ptsTo statePtr .full (base64StateBytes (BitVec.ofNat 32 (streamEncodeRemBytes srcBytes)) 0#32 carryAfter statePad) ∗
                    X86.ptsTo srcPtr .discarded srcBytes ∗
                    X86.ptsTo outPtr .full (streamEncodePrefix srcBytes ++ outBuf'.drop (streamEncodePrefix srcBytes).length) ∗
                    X86.ptsTo outlenPtr .full (AsmCore.leBytes64 (BitVec.ofNat 64 (streamEncodePrefix srcBytes).length))) ∗
                  (X86.ptsTo (pl.atomAddr base64_table_enc_6bitAtom.id) .discarded base64_table_enc_6bitAtom.bytes ∗
                   X86.ptsTo (pl.atomAddr base64_table_enc_12bitAtom.id) .discarded base64_table_enc_12bitAtom.bytes ∗
                   X86.ptsTo (pl.atomAddr cst16_off30Atom.id) .discarded (AsmCore.leBytes128 encShufMaskLo0) ∗
                   X86.ptsTo (pl.atomAddr cst16_offc0Atom.id) .discarded (AsmCore.leBytes128 encMaskT0) ∗
                   X86.ptsTo (pl.atomAddr cst16_offb0Atom.id) .discarded (AsmCore.leBytes128 encMulHiMask) ∗
                   X86.ptsTo (pl.atomAddr cst16_off20Atom.id) .discarded (AsmCore.leBytes128 encMaskT2) ∗
                   X86.ptsTo (pl.atomAddr cst16_off100Atom.id) .discarded (AsmCore.leBytes128 encMulLoMask) ∗
                   X86.ptsTo (pl.atomAddr cst16_off70Atom.id) .discarded (AsmCore.leBytes128 encSub51) ∗
                   X86.ptsTo (pl.atomAddr cst16_off50Atom.id) .discarded (AsmCore.leBytes128 encCmp25) ∗
                   X86.ptsTo (pl.atomAddr cst16_offa0Atom.id) .discarded (AsmCore.leBytes128 encTranslateLut))) ?_
                refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
                refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)
                refine X86.sepConj_mono ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono ?_ X86.Entails.rfl))
                · refine X86.Entails.trans ?_ (X86.sepExists_intro _ carryAfter)
                  exact X86.pure_sepConj_intro_left hCarry X86.Entails.rfl
                · refine X86.Entails.trans ?_ (X86.sepExists_intro _ (outBuf'.drop (streamEncodePrefix srcBytes).length))
                  exact X86.pure_sepConj_intro_left hTailLen X86.Entails.rfl))
      -- Match pre-state `ctx ∗ (cpuOwn c ∗ state ∗ src ∗ out ∗ outlen ∗ emp)` to `interpBufMem ... ∗ cpuOwn c ∗ emp`
      refine X86.Entails.trans (X86.sepConj_mono_left _ hRo) ?_
      refine X86.Entails.trans ?_ hWp
      rw [hAllNil]
      dsimp only [interpBufMem, encBufMem, interpBufCell, boundedAllocas, boundedAllocasAux,
        midAllocaRes, midAllocaResAux, x86V4Arch, x86V4ArchWith, x86IpmLogic, E]
      change _ ⊢
        ((X86.ptsTo statePtr .full (base64StateBytes 0#32 0#32 0#8 statePad) ∗
          X86.ptsTo srcPtr .discarded srcBytes ∗
          X86.ptsTo outPtr .full outInit ∗
          X86.ptsTo outlenPtr .full (AsmCore.leBytes64 outlenInit) ∗
          X86.ptsTo (pl.atomAddr base64_table_enc_6bitAtom.id) .discarded base64_table_enc_6bitAtom.bytes ∗
          X86.ptsTo (pl.atomAddr base64_table_enc_12bitAtom.id) .discarded base64_table_enc_12bitAtom.bytes ∗
          X86.ptsTo (pl.atomAddr cst16_off30Atom.id) .discarded (AsmCore.leBytes128 encShufMaskLo0) ∗
          X86.ptsTo (pl.atomAddr cst16_offc0Atom.id) .discarded (AsmCore.leBytes128 encMaskT0) ∗
          X86.ptsTo (pl.atomAddr cst16_offb0Atom.id) .discarded (AsmCore.leBytes128 encMulHiMask) ∗
          X86.ptsTo (pl.atomAddr cst16_off20Atom.id) .discarded (AsmCore.leBytes128 encMaskT2) ∗
          X86.ptsTo (pl.atomAddr cst16_off100Atom.id) .discarded (AsmCore.leBytes128 encMulLoMask) ∗
          X86.ptsTo (pl.atomAddr cst16_off70Atom.id) .discarded (AsmCore.leBytes128 encSub51) ∗
          X86.ptsTo (pl.atomAddr cst16_off50Atom.id) .discarded (AsmCore.leBytes128 encCmp25) ∗
          X86.ptsTo (pl.atomAddr cst16_offa0Atom.id) .discarded (AsmCore.leBytes128 encTranslateLut) ∗
          X86.emp) ∗ X86.cpuOwn c) ∗ X86.emp
      sep_perm
    · intro pc'
      refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
      refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ ?_)))
      exact X86.sepOr_elim X86.Entails.rfl X86.Entails.rfl
  -- Step 2: Peel persistent `X86.cpuOwn c` from `streamEncodeFnSpec`'s `pre` to discharge `ctx ∗ X86.cpuOwn c` -> `ctx`.
  intro rb retAddr cap hsp hdf hcap
  refine X86.Reaches.mono_pre ?_ (hAtCpu rb retAddr cap hsp hdf hcap)
  dsimp only [fnSpec, streamEncodeFnSpec]
  have hCpuDup : X86.cpuOwn c ⊢ (X86.cpuOwn c ∗ X86.cpuOwn c) :=
    X86.Entails.of_eq (X86.pers_dup (X86.cpuOwn c))
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hCpuDup)))))))) ?_
  sep_perm

end

end CaseStudies.Base64SimdX86.Proofs.Ssse3Encode
