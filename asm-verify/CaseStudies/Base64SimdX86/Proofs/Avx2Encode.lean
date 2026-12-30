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
import CaseStudies.Base64SimdX86.Generated.Base64X86Avx2EncodeCerts
import CaseStudies.Base64SimdX86.Proofs.DataTables
import CaseStudies.Base64SimdX86.Proofs.Base64StreamBridge
import CaseStudies.Base64SimdX86.Proofs.Base64SimdPure
import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Program.Tiers

set_option autoImplicit false

namespace CaseStudies.Base64SimdX86.Proofs.Avx2Encode

open CaseStudies.Base64SimdX86.X86
open CaseStudies.Base64SimdX86.Generated.Base64X86Avx2EncodeCerts
open CaseStudies.Base64SimdX86.Proofs
open CaseStudies.Base64SimdX86.Proofs.DataTables
open CaseStudies.Base64SimdX86.Proofs.Base64SimdPure
open CaseStudies.Base64SimdX86.Proofs.Base64StreamBridge
open AtomSep (Dfrac)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering
open X86.ObjLink (CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs)
open scoped X86.SepNotation

/-! ## 1. Tier-1 `BufRawSem` & Local `@[buf_isa_raw]` Steppers for AVX2 SIMD -/

private def x86SimdBufRawSem : BufRawSem :=
  BufRawSem.ofArch x86V4Arch (mkCallCfg none)

private instance instBufRawSoundX86Simd :
    BufRawSound x86SimdBufRawSem x86V4Arch (mkCallCfg none) :=
  instBufRawSoundOfArch x86V4Arch (mkCallCfg none)

section BufIsaRawSteppers

variable {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
  {argVars : List VarId} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
  {k : List Val → RegEnv → FuncM α} {m : BufMem} {Q : α → BufMem → Prop}

@[local buf_isa_raw 11]
private theorem buf_raw_pshufb {a b : BitVec 128}
    (hIns : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : BufFuncMReaches m
      (evalPromotedOps symAddr ab tls rest
        (.v128 (X86.computePackedIntExt .pshufb a b) :: env) regs k) Q x86SimdBufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (.orig (.isaRaw 11 argVars) :: rest) env regs k)
      Q x86SimdBufRawSem :=
  buf_step_isaRaw_det1 rfl hIns (fun _ h => h) hCont

@[local buf_isa_raw 12]
private theorem buf_raw_pand {a b : BitVec 128}
    (hIns : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : BufFuncMReaches m
      (evalPromotedOps symAddr ab tls rest (.v128 (a &&& b) :: env) regs k) Q x86SimdBufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (.orig (.isaRaw 12 argVars) :: rest) env regs k)
      Q x86SimdBufRawSem :=
  buf_step_isaRaw_det1 rfl hIns (fun _ h => h) hCont

@[local buf_isa_raw 13]
private theorem buf_raw_por {a b : BitVec 128}
    (hIns : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : BufFuncMReaches m
      (evalPromotedOps symAddr ab tls rest (.v128 (a ||| b) :: env) regs k) Q x86SimdBufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (.orig (.isaRaw 13 argVars) :: rest) env regs k)
      Q x86SimdBufRawSem :=
  buf_step_isaRaw_det1 rfl hIns (fun _ h => h) hCont

@[local buf_isa_raw 28]
private theorem buf_raw_pcmpgtb {a b : BitVec 128}
    (hIns : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : BufFuncMReaches m
      (evalPromotedOps symAddr ab tls rest
        (.v128 (X86.computePackedInt (.pcmpgt .b8) a b) :: env) regs k) Q x86SimdBufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (.orig (.isaRaw 28 argVars) :: rest) env regs k)
      Q x86SimdBufRawSem :=
  buf_step_isaRaw_det1 rfl hIns (fun _ h => h) hCont

@[local buf_isa_raw 32]
private theorem buf_raw_paddb {a b : BitVec 128}
    (hIns : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : BufFuncMReaches m
      (evalPromotedOps symAddr ab tls rest
        (.v128 (X86.computePackedInt (.padd .b8) a b) :: env) regs k) Q x86SimdBufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (.orig (.isaRaw 32 argVars) :: rest) env regs k)
      Q x86SimdBufRawSem :=
  buf_step_isaRaw_det1 rfl hIns (fun _ h => h) hCont

@[local buf_isa_raw 36]
private theorem buf_raw_psubb {a b : BitVec 128}
    (hIns : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : BufFuncMReaches m
      (evalPromotedOps symAddr ab tls rest
        (.v128 (X86.computePackedInt (.psub .b8) a b) :: env) regs k) Q x86SimdBufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (.orig (.isaRaw 36 argVars) :: rest) env regs k)
      Q x86SimdBufRawSem :=
  buf_step_isaRaw_det1 rfl hIns (fun _ h => h) hCont

@[local buf_isa_raw 58]
private theorem buf_raw_psllw {a : BitVec 128} {cnt : BitVec 64}
    (hIns : envGetList env argVars = [.v128 a, .int .w64 cnt])
    (hCont : BufFuncMReaches m
      (evalPromotedOps symAddr ab tls rest
        (.v128 (X86.computeSseShift (.psll .w16) a cnt.toNat) :: env) regs k) Q x86SimdBufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (.orig (.isaRaw 58 argVars) :: rest) env regs k)
      Q x86SimdBufRawSem :=
  buf_step_isaRaw_det1 rfl hIns (fun _ h => h) hCont

@[local buf_isa_raw 111]
private theorem buf_raw_pmulhuw {a b : BitVec 128}
    (hIns : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : BufFuncMReaches m
      (evalPromotedOps symAddr ab tls rest
        (.v128 (X86.computePackedIntExt .pmulhuw a b) :: env) regs k) Q x86SimdBufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (.orig (.isaRaw 111 argVars) :: rest) env regs k)
      Q x86SimdBufRawSem :=
  buf_step_isaRaw_det1 rfl hIns (fun _ h => h) hCont

@[local buf_isa_raw 113]
private theorem buf_raw_psubusb {a b : BitVec 128}
    (hIns : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : BufFuncMReaches m
      (evalPromotedOps symAddr ab tls rest
        (.v128 (X86.computePackedIntExt .psubusb a b) :: env) regs k) Q x86SimdBufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (.orig (.isaRaw 113 argVars) :: rest) env regs k)
      Q x86SimdBufRawSem :=
  buf_step_isaRaw_det1 rfl hIns (fun _ h => h) hCont

@[local buf_isa_raw 116]
private theorem buf_raw_pblendw {a b : BitVec 128} {imm : BitVec 64}
    (hIns : envGetList env argVars = [.v128 a, .v128 b, .int .w64 imm])
    (hCont : BufFuncMReaches m
      (evalPromotedOps symAddr ab tls rest
        (.v128 (X86.computeBlendImm128 .pblendw a b (imm.truncate 8)) :: env) regs k)
      Q x86SimdBufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (.orig (.isaRaw 116 argVars) :: rest) env regs k)
      Q x86SimdBufRawSem :=
  buf_step_isaRaw_det1 rfl hIns (fun _ h => h) hCont

@[local buf_isa_raw 118]
private theorem buf_raw_broadcastb {x : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 x])
    (hCont : BufFuncMReaches m
      (evalPromotedOps symAddr ab tls rest
        (.v128 (X86.packLanes 8 (fun _ => x.truncate 8) 16 0#128) :: env) regs k)
      Q x86SimdBufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (.orig (.isaRaw 118 argVars) :: rest) env regs k)
      Q x86SimdBufRawSem :=
  buf_step_isaRaw_det1 rfl hIns (fun _ h => h) hCont

@[local buf_isa_raw 120]
private theorem buf_raw_broadcastd {x : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 x])
    (hCont : BufFuncMReaches m
      (evalPromotedOps symAddr ab tls rest
        (.v128 (X86.packLanes 32 (fun _ => x.truncate 32) 4 0#128) :: env) regs k)
      Q x86SimdBufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (.orig (.isaRaw 120 argVars) :: rest) env regs k)
      Q x86SimdBufRawSem :=
  buf_step_isaRaw_det1 rfl hIns (fun _ h => h) hCont

@[local buf_isa_raw 122]
private theorem buf_raw_vpermq {lo hi : BitVec 128} {imm : BitVec 64}
    (hIns : envGetList env argVars = [.v128 lo, .v128 hi, .int .w64 imm])
    (hCont : BufFuncMReaches m
      (evalPromotedOps symAddr ab tls rest
        (.v128 ((vpermq256 (hi ++ lo) (imm.truncate 8)).extractLsb' 128 128) ::
         .v128 ((vpermq256 (hi ++ lo) (imm.truncate 8)).extractLsb' 0 128) :: env) regs k)
      Q x86SimdBufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (.orig (.isaRaw 122 argVars) :: rest) env regs k)
      Q x86SimdBufRawSem :=
  buf_step_isaRaw_det rfl hIns (fun _ h => h) hCont

end BufIsaRawSteppers

/-! ## 2. Pure Arithmetic, SIMD Kernel, & Buffer Invariant Helpers -/

private theorem magic_div24_of_lt {x : Nat} (hx : x < 2 ^ 61) :
    evalBinOp .mulhU .w64 (BitVec.ofNat 64 x) 0xaaaaaaaaaaaaaaab#64 >>> 4 =
      BitVec.ofNat 64 (x / 24) := by
  apply BitVec.eq_of_toNat_eq
  simp only [evalBinOp, W.bits, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 0xaaaaaaaaaaaaaaab < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (x * 0xaaaaaaaaaaaaaaab) / 2 ^ 64 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : x / 24 < 2 ^ 64)]
  omega

private theorem magic_div3_of_lt {x : Nat} (hx : x < 2 ^ 61) :
    evalBinOp .mulhU .w64 (BitVec.ofNat 64 x) 0xaaaaaaaaaaaaaaab#64 >>> 1 =
      BitVec.ofNat 64 (x / 3) := by
  apply BitVec.eq_of_toNat_eq
  simp only [evalBinOp, W.bits, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 0xaaaaaaaaaaaaaaab < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (x * 0xaaaaaaaaaaaaaaab) / 2 ^ 64 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : x / 3 < 2 ^ 64)]
  omega

private theorem padd_b8_comm (a b : BitVec 128) :
    X86.computePackedInt (.padd .b8) a b = X86.computePackedInt (.padd .b8) b a := by
  unfold X86.computePackedInt
  simp only
  congr 1
  funext i
  exact BitVec.add_comm _ _

private theorem avx2_lane_eq (shufMask v : BitVec 128) :
    let s := X86.computePackedIntExt .pshufb v shufMask
    let t0 := s &&& encMaskT0
    let t1 := X86.computePackedIntExt .pmulhuw t0 encMulHiMask
    let t2 := s &&& encMaskT2
    let sh8 := X86.computeSseShift (.psll .w16) t2 (8#64).toNat
    let sh4 := X86.computeSseShift (.psll .w16) t2 (4#64).toNat
    let t3 := X86.computeBlendImm128 .pblendw sh4 sh8 ((0xaa#64).truncate 8)
    let r := t3 ||| t1
    let idx0 := X86.computePackedIntExt .psubusb r encSub51
    let mask := X86.computePackedInt (.pcmpgt .b8) r encCmp25
    let idx := X86.computePackedInt (.psub .b8) idx0 mask
    let off := X86.computePackedIntExt .pshufb encTranslateLut idx
    X86.computePackedInt (.padd .b8) off r = encTranslate128 (encReshuffle128 shufMask v) := by
  dsimp only
  have hBl : X86.computeBlendImm128 .pblendw
      (X86.computeSseShift (.psll .w16) (X86.computePackedIntExt .pshufb v shufMask &&& encMaskT2) 4)
      (X86.computeSseShift (.psll .w16) (X86.computePackedIntExt .pshufb v shufMask &&& encMaskT2) 8)
      0xaa#8 =
      X86.computePackedIntExt .pmullw (X86.computePackedIntExt .pshufb v shufMask &&& encMaskT2)
        encMulLoMask :=
    encMulLo_eq_pblendw _
  have hOr : ∀ x y : BitVec 128, x ||| y = y ||| x := BitVec.or_comm
  simp only [encTranslate128, encReshuffle128]
  rw [show (8#64).toNat = 8 from rfl, show (4#64).toNat = 4 from rfl,
      show (0xaa#64).truncate 8 = 0xaa#8 from rfl, hBl, hOr, padd_b8_comm]

private theorem avx2_lane_eq_comm (shufMask v : BitVec 128) :
    let s := X86.computePackedIntExt .pshufb v shufMask
    let t0 := s &&& encMaskT0
    let t1 := X86.computePackedIntExt .pmulhuw t0 encMulHiMask
    let t2 := s &&& encMaskT2
    let sh8 := X86.computeSseShift (.psll .w16) t2 (8#64).toNat
    let sh4 := X86.computeSseShift (.psll .w16) t2 (4#64).toNat
    let t3 := X86.computeBlendImm128 .pblendw sh4 sh8 ((0xaa#64).truncate 8)
    let r := t1 ||| t3
    let idx0 := X86.computePackedIntExt .psubusb r encSub51
    let mask := X86.computePackedInt (.pcmpgt .b8) r encCmp25
    let idx := X86.computePackedInt (.psub .b8) idx0 mask
    let off := X86.computePackedIntExt .pshufb encTranslateLut idx
    X86.computePackedInt (.padd .b8) off r = encTranslate128 (encReshuffle128 shufMask v) := by
  dsimp only
  rw [BitVec.or_comm (X86.computePackedIntExt .pmulhuw _ _)]
  exact avx2_lane_eq shufMask v

private theorem broadcast_encMaskT0 :
    X86.packLanes 32 (fun _ => (0x0fc0fc00#64).truncate 32) 4 0#128 = encMaskT0 := by
  decide

private theorem broadcast_encMulHiMask :
    X86.packLanes 32 (fun _ => (0x04000040#64).truncate 32) 4 0#128 = encMulHiMask := by
  decide

private theorem broadcast_encMaskT2 :
    X86.packLanes 32 (fun _ => (0x003f03f0#64).truncate 32) 4 0#128 = encMaskT2 := by
  decide

private theorem broadcast_encSub51 :
    X86.packLanes 8 (fun _ => (0x33#64).truncate 8) 16 0#128 = encSub51 := by
  decide

private theorem broadcast_encCmp25 :
    X86.packLanes 8 (fun _ => (0x19#64).truncate 8) 16 0#128 = encCmp25 := by
  decide

private theorem bv256_extract_lo (hi lo : BitVec 128) :
    (hi ++ lo).extractLsb' 0 128 = lo :=
  BitVec.extractLsb'_append_eq_right

private theorem bv256_extract_hi (hi lo : BitVec 128) :
    (hi ++ lo).extractLsb' 128 128 = hi :=
  BitVec.extractLsb'_append_eq_left

private theorem avx2_first_bytes_eq {src : List (BitVec 8)} (h32 : 32 ≤ src.length) :
    let lo := AsmCore.word128OfBytesLE src 0
    let hi := AsmCore.word128OfBytesLE src 16
    let p := vpermq256 (hi ++ lo) 0x94#8
    AsmCore.leBytes128 (encTranslate128 (encReshuffle128 encShufMaskLo0 (p.extractLsb' 0 128))) ++
      AsmCore.leBytes128 (encTranslate128 (encReshuffle128 encShufMaskLo4 (p.extractLsb' 128 128))) =
      Base64.encode (src.take 24) := by
  dsimp only
  have hTake : src.take 32 = src.take 16 ++ (src.drop 16).take 16 := by
    rw [show (32 : Nat) = 16 + 16 from rfl, List.take_add]
  have hv : ymmBytes (AsmCore.word128OfBytesLE src 16 ++ AsmCore.word128OfBytesLE src 0) = src.take 32 := by
    rw [ymmBytes_eq_leBytes128, bv256_extract_lo, bv256_extract_hi,
        AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, ← hTake]
  have hStep := (avx2_enc_first_vpermq94_step_slice h32 hv).1
  rw [ymmBytes_eq_leBytes128] at hStep
  dsimp only [encKernel256FirstElf] at hStep
  rw [bv256_extract_lo, bv256_extract_hi] at hStep
  exact hStep

private theorem avx2_main_bytes_eq {src : List (BitVec 8)} {off : Nat}
    (h4 : 4 ≤ off) (hoff : off + 28 ≤ src.length) :
    let lo := AsmCore.word128OfBytesLE src (off - 4)
    let hi := AsmCore.word128OfBytesLE src (off - 4 + 16)
    AsmCore.leBytes128 (encTranslate128 (encReshuffle128 encShufMaskLo4 lo)) ++
      AsmCore.leBytes128 (encTranslate128 (encReshuffle128 encShufMaskLo0 hi)) =
      Base64.encode ((src.drop off).take 24) := by
  intro lo hi
  have hTake : (src.drop (off - 4)).take 32 =
      (src.drop (off - 4)).take 16 ++ (src.drop (off - 4 + 16)).take 16 := by
    rw [show (32 : Nat) = 16 + 16 from rfl, List.take_add, List.drop_drop, Nat.add_comm]
  have hv : ymmBytes (hi ++ lo) = (src.drop (off - 4)).take 32 := by
    rw [ymmBytes_eq_leBytes128, bv256_extract_lo, bv256_extract_hi,
        AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), ← hTake]
  have hStep := (avx2_enc_step_slice h4 hoff hv).1
  rw [ymmBytes_eq_leBytes128] at hStep
  dsimp only [encKernel256] at hStep
  rw [bv256_extract_lo, bv256_extract_hi, bv256_extract_lo hi lo, bv256_extract_hi hi lo] at hStep
  exact hStep

private theorem encode_append_triplets (pfx rest : List (BitVec 8)) (h3 : pfx.length % 3 = 0) :
    Base64.encode (pfx ++ rest) = Base64.encode pfx ++ Base64.encode rest := by
  have h1 := streamEncode_final_eq_encode (pfx ++ rest)
  have hRem : streamEncodeRemBytes (pfx ++ rest) = streamEncodeRemBytes rest := by
    unfold streamEncodeRemBytes
    rw [List.length_append]
    omega
  rw [streamEncodePrefix_append_triplets pfx rest h3,
      streamEncodeCarry_append_triplets pfx rest h3,
      hRem, List.append_assoc, streamEncode_final_eq_encode rest] at h1
  exact h1.symm

private def OutInv (srcBytes outInit outBs : List (BitVec 8)) (inOff : Nat) : Prop :=
  inOff % 3 = 0 ∧
  inOff ≤ srcBytes.length ∧
  outBs.length = outInit.length ∧
  outBs.take ((inOff / 3) * 4) = Base64.encode (srcBytes.take inOff)

private theorem updateBytes_length (bs patch : List (BitVec 8)) (off : Nat)
    (h : off + patch.length ≤ bs.length) :
    (updateBytes bs off patch).length = bs.length := by
  simp only [updateBytes, List.length_append, List.length_take, List.length_drop]
  omega

private theorem updateBytes_take_eq (bs patch : List (BitVec 8)) (off : Nat)
    (h : off + patch.length ≤ bs.length) :
    (updateBytes bs off patch).take (off + patch.length) = bs.take off ++ patch := by
  simp only [updateBytes]
  rw [List.take_append_of_le_length (by simp; omega)]
  have hLen : (bs.take off ++ patch).length = off + patch.length := by simp; omega
  rw [← hLen, List.take_length]

private theorem outInv_step_chunk {srcBytes outInit outBs chunk : List (BitVec 8)}
    {inOff k : Nat} (hInv : OutInv srcBytes outInit outBs inOff)
    (hk3 : k % 3 = 0) (hin : inOff + k ≤ srcBytes.length)
    (hchunkLen : chunk.length = (k / 3) * 4)
    (hchunk : chunk = Base64.encode ((srcBytes.drop inOff).take k))
    (hbound : (inOff / 3) * 4 + chunk.length ≤ outInit.length) :
    OutInv srcBytes outInit (updateBytes outBs ((inOff / 3) * 4) chunk) (inOff + k) := by
  rcases hInv with ⟨hMod, hLe, hLen, hTake⟩
  refine ⟨by omega, hin, ?_, ?_⟩
  · rw [updateBytes_length _ _ _ (by omega), hLen]
  · have hOutOff : ((inOff + k) / 3) * 4 = (inOff / 3) * 4 + chunk.length := by omega
    rw [hOutOff, updateBytes_take_eq _ _ _ (by omega), hTake, hchunk]
    have hSplit : srcBytes.take (inOff + k) = srcBytes.take inOff ++ (srcBytes.drop inOff).take k := by
      rw [List.take_add]
    rw [hSplit, encode_append_triplets _ _ (by simp; omega)]

private theorem updateBytes_adjacent (bs p1 p2 : List (BitVec 8)) (off : Nat)
    (h : off + p1.length + p2.length ≤ bs.length) :
    updateBytes (updateBytes bs off p1) (off + p1.length) p2 =
      updateBytes bs off (p1 ++ p2) := by
  have hLen1 : (bs.take off ++ p1).length = off + p1.length := by simp; omega
  have hTake1 : ((bs.take off ++ p1) ++ bs.drop (off + p1.length)).take (off + p1.length) =
      bs.take off ++ p1 := by
    rw [List.take_append_of_le_length (by omega), ← hLen1, List.take_length]
  have hDrop1 : ((bs.take off ++ p1) ++ bs.drop (off + p1.length)).drop (off + p1.length + p2.length) =
      bs.drop (off + (p1.length + p2.length)) := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hLen1,
        show off + p1.length + p2.length - (off + p1.length) = p2.length by omega,
        List.drop_drop, Nat.add_assoc]
  simp only [updateBytes, List.length_append]
  rw [hTake1, hDrop1]
  simp only [List.append_assoc]

private theorem leBytes128_len (v : BitVec 128) : (AsmCore.leBytes128 v).length = 16 := by
  simp [AsmCore.leBytes128, AsmCore.leBytes64]

private theorem outInv_step_24 {srcBytes outInit outBs : List (BitVec 8)}
    {inOff : Nat} {lo hi : BitVec 128}
    (hInv : OutInv srcBytes outInit outBs inOff)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hoff : inOff + 28 ≤ srcBytes.length)
    (hEq : AsmCore.leBytes128 lo ++ AsmCore.leBytes128 hi = Base64.encode ((srcBytes.drop inOff).take 24)) :
    OutInv srcBytes outInit
      (updateBytes (updateBytes outBs ((inOff / 3) * 4) (AsmCore.leBytes128 lo))
        ((inOff / 3) * 4 + 16) (AsmCore.leBytes128 hi)) (inOff + 24) := by
  have hBnd : (inOff / 3) * 4 + 32 ≤ outInit.length := by
    rw [hOutLen]; exact (encode_write_bounds hInv.1).2.2.2 hoff
  have hLen := hInv.2.2.1
  have hL1 := leBytes128_len lo
  have hL2 := leBytes128_len hi
  have hUpd := updateBytes_adjacent outBs (AsmCore.leBytes128 lo) (AsmCore.leBytes128 hi)
    ((inOff / 3) * 4) (by omega)
  rw [hL1] at hUpd
  rw [hUpd]
  exact outInv_step_chunk hInv (by omega) (by omega)
    (by simp [hL1, hL2]) hEq (by simp [hL1, hL2]; omega)

private theorem outInv_step_3 {srcBytes outInit outBs : List (BitVec 8)}
    {inOff : Nat} {w0 w1 : BitVec 16}
    (hInv : OutInv srcBytes outInit outBs inOff)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hoff : inOff + 4 ≤ srcBytes.length)
    (hEq : AsmCore.leBytes16 w0 ++ AsmCore.leBytes16 w1 = Base64.encode ((srcBytes.drop inOff).take 3)) :
    OutInv srcBytes outInit
      (updateBytes (updateBytes outBs ((inOff / 3) * 4) (AsmCore.leBytes16 w0))
        ((inOff / 3) * 4 + 2) (AsmCore.leBytes16 w1)) (inOff + 3) := by
  have hBnd : (inOff / 3) * 4 + 4 ≤ outInit.length := by
    rw [hOutLen]; exact (encode_write_bounds hInv.1).1 hoff
  have hLen := hInv.2.2.1
  have hL1 : (AsmCore.leBytes16 w0).length = 2 := by simp [AsmCore.leBytes16]
  have hL2 : (AsmCore.leBytes16 w1).length = 2 := by simp [AsmCore.leBytes16]
  have hUpd := updateBytes_adjacent outBs (AsmCore.leBytes16 w0) (AsmCore.leBytes16 w1)
    ((inOff / 3) * 4) (by omega)
  rw [hL1] at hUpd
  rw [hUpd]
  exact outInv_step_chunk hInv (by omega) (by omega)
    (by simp [hL1, hL2]) hEq (by simp [hL1, hL2]; omega)

/-! ## 3. Linking Environment & Persistent `cpuOwn` Peel -/

private def avx2EncSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0  => pl.atomAddr base64_stream_encode_avx2Atom.id
  | 1  => pl.atomAddr cst32_off160Atom.id
  | 2  => pl.atomAddr cst32_off40Atom.id
  | 3  => pl.atomAddr cst32_off200Atom.id
  | 4  => pl.atomAddr cst32_off140Atom.id
  | 5  => pl.atomAddr cst32_off120Atom.id
  | 6  => pl.atomAddr cst32_off180Atom.id
  | 7  => pl.atomAddr cst32_off220Atom.id
  | 8  => pl.atomAddr cst4_off8Atom.id
  | 9  => pl.atomAddr cst4_off0Atom.id
  | 10 => pl.atomAddr cst4_off4Atom.id
  | 11 => pl.atomAddr cst32_off1c0Atom.id
  | 12 => pl.atomAddr avx2_rodata_s3Atom.id
  | 13 => pl.atomAddr avx2_rodata_s3Atom.id + 1#64
  | 14 => pl.atomAddr base64_table_enc_12bitAtom.id
  | 15 => pl.atomAddr base64_table_enc_6bitAtom.id
  | _  => 0#64

private def avx2EncProg : MidProg :=
  MidProg.empty.add 0 base64_stream_encode_avx2Cert.toMidFn

private def avx2EncEnv (pl : LinkPlacement) (ctx : X86.SepProp) [X86.SepPersistent ctx]
    (c : X86.CpuProfile) : ProofLib.X86.Program.X86EnvCtx where
  symAddr := avx2EncSymAddr pl
  calls _ _ _ := False
  callsInd _ _ _ := False
  ctx := ctx ∗ X86.cpuOwn c
  ctxPers := inferInstance
  stackOf _ := 48
  tls := none

private def checkAvx2DataRef (d : X86DataRefSite) : Bool :=
  (d.symId == 1 && d.target == .atom cst32_off160Atom.id 0 && d.effAddend == 0) ||
  (d.symId == 2 && d.target == .atom cst32_off40Atom.id 0 && d.effAddend == 0) ||
  (d.symId == 3 && d.target == .atom cst32_off200Atom.id 0 && d.effAddend == 0) ||
  (d.symId == 4 && d.target == .atom cst32_off140Atom.id 0 && d.effAddend == 0) ||
  (d.symId == 5 && d.target == .atom cst32_off120Atom.id 0 && d.effAddend == 0) ||
  (d.symId == 6 && d.target == .atom cst32_off180Atom.id 0 && d.effAddend == 0) ||
  (d.symId == 7 && d.target == .atom cst32_off220Atom.id 0 && d.effAddend == 0) ||
  (d.symId == 8 && d.target == .atom cst4_off8Atom.id 0 && d.effAddend == 0) ||
  (d.symId == 9 && d.target == .atom cst4_off0Atom.id 0 && d.effAddend == 0) ||
  (d.symId == 10 && d.target == .atom cst4_off4Atom.id 0 && d.effAddend == 0) ||
  (d.symId == 11 && d.target == .atom cst32_off1c0Atom.id 0 && d.effAddend == 0) ||
  (d.symId == 12 && d.target == .atom avx2_rodata_s3Atom.id 0 && d.effAddend == 0) ||
  (d.symId == 13 && d.target == .atom avx2_rodata_s3Atom.id 0 && d.effAddend == 1) ||
  (d.symId == 14 && d.target == .sym "base64_table_enc_12bit" false && d.effAddend == 0) ||
  (d.symId == 15 && d.target == .sym "base64_table_enc_6bit" false && d.effAddend == 0)

private theorem avx2Enc_dataRefs_checked :
    base64_stream_encode_avx2Cert.dataRefs.all checkAvx2DataRef = true := by
  decide

private theorem avx2Enc_dataRefAddrs (pl : LinkPlacement)
    (hSym12 : pl.symAddr "base64_table_enc_12bit" = pl.atomAddr base64_table_enc_12bitAtom.id)
    (hSym6 : pl.symAddr "base64_table_enc_6bit" = pl.atomAddr base64_table_enc_6bitAtom.id) :
    ∀ d ∈ base64_stream_encode_avx2Cert.dataRefs,
      pl.isUndefWeakTarget d.target = false ∧
      avx2EncSymAddr pl d.symId = pl.targetBase d.target + BitVec.ofInt 64 d.effAddend := by
  intro d hd
  have hChk : checkAvx2DataRef d = true := List.all_eq_true.mp avx2Enc_dataRefs_checked d hd
  unfold checkAvx2DataRef at hChk
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc] at hChk
  rcases hChk with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ |
    ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ |
    ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ |
    ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ <;>
  (rw [h1, h2, h3]; exact ⟨rfl, by simp [avx2EncSymAddr, AtomSep.ObjLink.LinkPlacement.targetBase, hSym12, hSym6]⟩)

private theorem avx2Enc_progLinked {runCfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {c : X86.CpuProfile}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hc : c.avx2Enabled = true)
    (hCode : ctx ⊢ CodeAtomLoaded base64_stream_encode_avx2Atom pl)
    (hSym12 : pl.symAddr "base64_table_enc_12bit" = pl.atomAddr base64_table_enc_12bitAtom.id)
    (hSym6 : pl.symAddr "base64_table_enc_6bit" = pl.atomAddr base64_table_enc_6bitAtom.id) :
    X86ProgLinked runCfg .erased avx2EncProg (avx2EncEnv pl ctx c) := by
  refine x86ProgLinked_single (fun _ _ _ _ h => False.elim h) rfl fun envCtx hSym _ _ => ?_
  have hEnvOk : X86AtomEnvOk runCfg .erased none (ctx ∗ X86.cpuOwn c) pl envCtx (fun _ => 48)
      base64_stream_encode_avx2Cert :=
    { codeLoaded := X86.Entails.trans (X86.sepConj_elim_left _ _) hCode
      noExtern := hNoExt
      calleeAddrs := by intro _ h; cases h
      calleeSound := by intro _ h; cases h
      calleeStacks := by intro _ h; cases h
      dataRefAddrs := by
        rw [hSym]
        exact avx2Enc_dataRefAddrs pl hSym12 hSym6
      cpuOk := cpuOk_of_profile (by change c.avx2Enabled = true; exact hc)
        (X86.sepConj_elim_right _ _) }
  exact base64_stream_encode_avx2LowerCert hEnvOk

private theorem avx2Enc_plan_valid :
    checkMem2Reg base64_stream_encode_avx2L2Fn Mem2RegPlan.empty = true := by
  decide

/-! ## 4. Fixed `BufMem` Layout & Cell Read/Write Helpers -/

private abbrev avx2EncPfn : PromotedFn :=
  promoteFn base64_stream_encode_avx2L2Fn Mem2RegPlan.empty

private def mkMem (pl : LinkPlacement)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes stateBs outBs outlenBs : List (BitVec 8)) : BufMem :=
  [ .init statePtr .full stateBs,                                                   -- 0
    .init srcPtr .discarded srcBytes,                                               -- 1
    .init outPtr .full outBs,                                                       -- 2
    .init outlenPtr .full outlenBs,                                                 -- 3
    .init (pl.atomAddr cst32_off160Atom.id) .discarded cst32_off160Atom.bytes,      -- 4  (sym 1)
    .init (pl.atomAddr cst32_off40Atom.id) .discarded cst32_off40Atom.bytes,        -- 5  (sym 2)
    .init (pl.atomAddr cst32_off200Atom.id) .discarded cst32_off200Atom.bytes,      -- 6  (sym 3)
    .init (pl.atomAddr cst32_off140Atom.id) .discarded cst32_off140Atom.bytes,      -- 7  (sym 4)
    .init (pl.atomAddr cst32_off120Atom.id) .discarded cst32_off120Atom.bytes,      -- 8  (sym 5)
    .init (pl.atomAddr cst32_off180Atom.id) .discarded cst32_off180Atom.bytes,      -- 9  (sym 6)
    .init (pl.atomAddr cst32_off220Atom.id) .discarded cst32_off220Atom.bytes,      -- 10 (sym 7)
    .init (pl.atomAddr cst4_off8Atom.id) .discarded cst4_off8Atom.bytes,            -- 11 (sym 8)
    .init (pl.atomAddr cst4_off0Atom.id) .discarded cst4_off0Atom.bytes,            -- 12 (sym 9)
    .init (pl.atomAddr cst4_off4Atom.id) .discarded cst4_off4Atom.bytes,            -- 13 (sym 10)
    .init (pl.atomAddr cst32_off1c0Atom.id) .discarded cst32_off1c0Atom.bytes,      -- 14 (sym 11)
    .init (pl.atomAddr avx2_rodata_s3Atom.id) .discarded avx2_rodata_s3Atom.bytes,  -- 15 (sym 12,13)
    .init (pl.atomAddr base64_table_enc_12bitAtom.id) .discarded
      base64_table_enc_12bitAtom.bytes,                                             -- 16 (sym 14)
    .init (pl.atomAddr base64_table_enc_6bitAtom.id) .discarded
      base64_table_enc_6bitAtom.bytes ]                                             -- 17 (sym 15)

private theorem mkMem_replace_out (pl : LinkPlacement)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes stateBs outBs outBs' outlenBs : List (BitVec 8)) :
    (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes stateBs outBs outlenBs).replaceAt 2
      [.init outPtr .full outBs'] =
    mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes stateBs outBs' outlenBs := rfl

private def FinalStop (pl : LinkPlacement)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes outInit statePad : List (BitVec 8)) : StepOutcome → BufMem → Prop :=
  fun out m' =>
    (∃ nrs r, out = .ret [r] nrs) ∧
    ∃ (carryAfter : BitVec 8) (outFin : List (BitVec 8)),
      (streamEncodeRemBytes srcBytes ≠ 0 → carryAfter = streamEncodeCarry srcBytes) ∧
      outFin.length = outInit.length ∧
      outFin.take (streamEncodePrefix srcBytes).length = streamEncodePrefix srcBytes ∧
      m' = mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
        (base64StateBytes (BitVec.ofNat 32 (streamEncodeRemBytes srcBytes)) 0#32 carryAfter statePad)
        outFin
        (AsmCore.leBytes64 (BitVec.ofNat 64 (streamEncodePrefix srcBytes).length))

private theorem base64StateBytes_len (b f : BitVec 32) (c : BitVec 8) {pad : List (BitVec 8)}
    (hpad : pad.length = 3) : (base64StateBytes b f c pad).length = 12 := by
  simp [base64StateBytes, AsmCore.leBytes32, hpad]

private theorem update_base64StateBytes (rem : BitVec 32) (carry : BitVec 8)
    {pad : List (BitVec 8)} (hpad : pad.length = 3) :
    updateBytes (updateBytes (base64StateBytes 0#32 0#32 0#8 pad) 0 (AsmCore.leBytes32 rem)) 8 [carry] =
      base64StateBytes rem 0#32 carry pad := by
  rcases pad with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩ <;> simp at hpad
  rfl

private theorem update_leBytes64 (a b : BitVec 64) :
    updateBytes (AsmCore.leBytes64 a) 0 (AsmCore.leBytes64 b) = AsmCore.leBytes64 b := by
  simp [updateBytes, AsmCore.leBytes64]

private theorem read_state_bytes0 (statePtr : BitVec 64) {pad : List (BitVec 8)}
    (hpad : pad.length = 3) :
    (BufCell.init statePtr .full (base64StateBytes 0#32 0#32 0#8 pad)).read statePtr .w32 =
      some (.int .w32 0#32) := by
  have hLen := base64StateBytes_len 0#32 0#32 0#8 hpad
  have h0 := BufCell.read_init_w32 statePtr .full (base64StateBytes 0#32 0#32 0#8 pad) 0 (by omega) (by omega)
  simp only [BitVec.add_zero] at h0
  rw [h0]
  rcases pad with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩ <;> simp at hpad
  simp [base64StateBytes, AsmCore.word32OfBytesLE, AsmCore.leBytes32]

private theorem read_state_carry0 (statePtr : BitVec 64) {pad : List (BitVec 8)}
    (hpad : pad.length = 3) :
    (BufCell.init statePtr .full (base64StateBytes 0#32 0#32 0#8 pad)).read (statePtr + 8#64) .w8 =
      some (.int .w8 0#8) := by
  have hLen := base64StateBytes_len 0#32 0#32 0#8 hpad
  rw [BufCell.read_init_w8 statePtr .full _ 8 (by omega) (by omega)]
  rcases pad with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩ <;> simp at hpad
  rfl

private theorem read_cst32_0 {atom : X86.ObjLink.ObjDataAtom} {pl : LinkPlacement}
    {lo hi : BitVec 128} (hLen : atom.bytes.length = 32)
    (hSplit : (AsmCore.word128OfBytesLE atom.bytes 0, AsmCore.word128OfBytesLE atom.bytes 16) = (lo, hi)) :
    (BufCell.init (pl.atomAddr atom.id) .discarded atom.bytes).read (pl.atomAddr atom.id) .w128 =
      some (.v128 lo) := by
  have h0 := BufCell.read_init_w128 (pl.atomAddr atom.id) .discarded atom.bytes 0 (by omega) (by omega)
  simp only [BitVec.add_zero] at h0
  rw [h0, (Prod.mk.inj hSplit).1]

private theorem read_cst32_16 {atom : X86.ObjLink.ObjDataAtom} {pl : LinkPlacement}
    {lo hi : BitVec 128} (hLen : atom.bytes.length = 32)
    (hSplit : (AsmCore.word128OfBytesLE atom.bytes 0, AsmCore.word128OfBytesLE atom.bytes 16) = (lo, hi)) :
    (BufCell.init (pl.atomAddr atom.id) .discarded atom.bytes).read
      (pl.atomAddr atom.id + 16#64) .w128 = some (.v128 hi) := by
  have h16 := BufCell.read_init_w128 (pl.atomAddr atom.id) .discarded atom.bytes 16 (by omega) (by omega)
  rw [h16, (Prod.mk.inj hSplit).2]

private theorem read_cst4_0 {atom : X86.ObjLink.ObjDataAtom} {pl : LinkPlacement} {w : BitVec 32}
    (hBytes : atom.bytes = AsmCore.leBytes32 w) :
    (BufCell.init (pl.atomAddr atom.id) .discarded atom.bytes).read (pl.atomAddr atom.id) .w32 =
      some (.int .w32 w) := by
  have hLen : atom.bytes.length = 4 := by rw [hBytes]; simp [AsmCore.leBytes32]
  have h0 := BufCell.read_init_w32 (pl.atomAddr atom.id) .discarded atom.bytes 0
    (by omega) (by omega)
  simp only [BitVec.add_zero] at h0
  rw [h0, hBytes]; congr 2
  exact AtomSep.Pure.word32OfBytesLE_leBytes32 w

private theorem read_s3_0 (pl : LinkPlacement) :
    (BufCell.init (pl.atomAddr avx2_rodata_s3Atom.id) .discarded avx2_rodata_s3Atom.bytes).read
      (pl.atomAddr avx2_rodata_s3Atom.id) .w8 = some (.int .w8 0x33#8) := by
  have h0 := BufCell.read_init_w8 (pl.atomAddr avx2_rodata_s3Atom.id) .discarded
    avx2_rodata_s3Atom.bytes 0 (by rw [avx2_rodata_s3_bytes]; decide)
    (by rw [avx2_rodata_s3_bytes]; decide)
  simp only [BitVec.add_zero] at h0
  rw [h0]; congr 2

private theorem read_s3_1 (pl : LinkPlacement) :
    (BufCell.init (pl.atomAddr avx2_rodata_s3Atom.id) .discarded avx2_rodata_s3Atom.bytes).read
      (pl.atomAddr avx2_rodata_s3Atom.id + 1#64) .w8 = some (.int .w8 0x19#8) := by
  have h1 := BufCell.read_init_w8 (pl.atomAddr avx2_rodata_s3Atom.id) .discarded
    avx2_rodata_s3Atom.bytes 1 (by rw [avx2_rodata_s3_bytes]; decide)
    (by rw [avx2_rodata_s3_bytes]; decide)
  rw [h1]; congr 2

private theorem read_enc12bit (pl : LinkPlacement) (addr : BitVec 64) (idx : BitVec 12)
    (hAddr : addr = pl.atomAddr base64_table_enc_12bitAtom.id + BitVec.ofNat 64 (2 * idx.toNat)) :
    (BufCell.init (pl.atomAddr base64_table_enc_12bitAtom.id) .discarded
      base64_table_enc_12bitAtom.bytes).read addr .w16 = some (.int .w16 (enc12BitTable idx)) := by
  rw [hAddr, BufCell.read_init_w16 _ _ _ (2 * idx.toNat)
      (by rw [base64_table_enc_12bitAtom_bytes_length]; omega)
      (by rw [base64_table_enc_12bitAtom_bytes_length]; have := idx.isLt; omega),
      base64_table_enc_12bit_word16]

private theorem read_enc6bit (pl : LinkPlacement) (addr : BitVec 64) (v : BitVec 6)
    (hAddr : addr = pl.atomAddr base64_table_enc_6bitAtom.id + BitVec.ofNat 64 v.toNat) :
    (BufCell.init (pl.atomAddr base64_table_enc_6bitAtom.id) .discarded
      base64_table_enc_6bitAtom.bytes).read addr .w8 = some (.int .w8 (Base64.encode6Bit v)) := by
  rw [hAddr, BufCell.read_init_w8 _ _ _ v.toNat
      (by rw [base64_table_enc_6bitAtom_bytes_length]; omega)
      (by rw [base64_table_enc_6bitAtom_bytes_length]; have := v.isLt; omega),
      base64_table_enc_6bit_byte]

private theorem read_src_w128 {srcPtr addr : BitVec 64} {srcBytes : List (BitVec 8)} (off : Nat)
    (hLen : srcBytes.length < 2 ^ 61) (hoff : off + 16 ≤ srcBytes.length)
    (hAddr : addr = srcPtr + BitVec.ofNat 64 off) :
    (BufCell.init srcPtr .discarded srcBytes).read addr .w128 =
      some (.v128 (AsmCore.word128OfBytesLE srcBytes off)) := by
  rw [hAddr]
  exact BufCell.read_init_w128 srcPtr .discarded srcBytes off (by omega) hoff

private theorem read_src_w32 {srcPtr addr : BitVec 64} {srcBytes : List (BitVec 8)} (off : Nat)
    (hLen : srcBytes.length < 2 ^ 61) (hoff : off + 4 ≤ srcBytes.length)
    (hAddr : addr = srcPtr + BitVec.ofNat 64 off) :
    (BufCell.init srcPtr .discarded srcBytes).read addr .w32 =
      some (.int .w32 (AsmCore.word32OfBytesLE srcBytes off)) := by
  rw [hAddr]
  exact BufCell.read_init_w32 srcPtr .discarded srcBytes off (by omega) hoff

private theorem read_src_w8 {srcPtr addr : BitVec 64} {srcBytes : List (BitVec 8)} (off : Nat)
    (hLen : srcBytes.length < 2 ^ 61) (hoff : off < srcBytes.length)
    (hAddr : addr = srcPtr + BitVec.ofNat 64 off) :
    (BufCell.init srcPtr .discarded srcBytes).read addr .w8 =
      some (.int .w8 (srcBytes[off]'hoff)) := by
  rw [hAddr]
  exact BufCell.read_init_w8 srcPtr .discarded srcBytes off (by omega) hoff

private theorem write_out_w128 {outPtr addr : BitVec 64} {outBs : List (BitVec 8)} (off : Nat)
    (v : BitVec 128) (hLen : outBs.length ≤ 2 ^ 64) (hoff : off + 16 ≤ outBs.length)
    (hAddr : addr = outPtr + BitVec.ofNat 64 off) :
    (BufCell.init outPtr .full outBs).write addr .w128 (.v128 v) =
      some [.init outPtr .full (updateBytes outBs off (AsmCore.leBytes128 v))] := by
  rw [hAddr]
  exact BufCell.write_init_at outPtr outBs off .w128 (.v128 v) hLen (by simp [MemW.bytes]; omega)

private theorem write_out_w16 {outPtr addr : BitVec 64} {outBs : List (BitVec 8)} (off : Nat)
    (v : BitVec 16) (hLen : outBs.length ≤ 2 ^ 64) (hoff : off + 2 ≤ outBs.length)
    (hAddr : addr = outPtr + BitVec.ofNat 64 off) :
    (BufCell.init outPtr .full outBs).write addr .w16 (.int .w16 v) =
      some [.init outPtr .full (updateBytes outBs off (AsmCore.leBytes16 v))] := by
  rw [hAddr]
  exact BufCell.write_init_at outPtr outBs off .w16 (.int .w16 v) hLen (by simp [MemW.bytes]; omega)

private theorem write_out_w8 {outPtr addr : BitVec 64} {outBs : List (BitVec 8)} (off : Nat)
    (b : BitVec 8) (hLen : outBs.length ≤ 2 ^ 64) (hoff : off < outBs.length)
    (hAddr : addr = outPtr + BitVec.ofNat 64 off) :
    (BufCell.init outPtr .full outBs).write addr .w8 (.int .w8 b) =
      some [.init outPtr .full (updateBytes outBs off [b])] := by
  rw [hAddr]
  exact BufCell.write_init_at outPtr outBs off .w8 (.int .w8 b) hLen (by simp [MemW.bytes]; omega)

/-! ## 5. Stage A: Epilogue (`BLK 41`) & Bytewise Duff's Device Tail (`BLK 32..40`) -/

private theorem outBs_length_le_pow64 {srcBytes outInit outBs : List (BitVec 8)}
    (hSrcLen : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hEq : outBs.length = outInit.length) :
    outBs.length ≤ 2 ^ 64 := by
  rw [hEq, hOutLen, Base64.encodedLen]; omega

local macro "bstep" : tactic => `(tactic| repeat (first | buf_pure | buf_isa_raw))

private theorem trunc6_of_lt (x : BitVec 8) (h : x.toNat < 64) :
    BitVec.ofNat 64 (x.truncate 6).toNat = x.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show x.toNat < 2 ^ 64 by omega)]

private theorem enc6_idx0 (b0 : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b0 >>> 2) =
      BitVec.ofNat 64 (BitVec.truncate 6 (b0 >>> 2)).toNat := by
  rw [trunc6_of_lt _ (duffEncode_idx_bounds b0 0#8 0#8).1]
  revert b0; decide

private theorem zext64_shr4 (b : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b >>> 4) = BitVec.zeroExtend 64 (b >>> 4) := by
  revert b; decide

private theorem zext64_shr6 (b : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b >>> 6) = BitVec.zeroExtend 64 (b >>> 6) := by
  revert b; decide

private theorem enc6_idx1 (b0 b1 : BitVec 8) :
    (BitVec.zeroExtend 64 (b0 <<< 4 &&& 48#8) ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b1 >>> 4)) =
      BitVec.ofNat 64 (BitVec.truncate 6 (b0 <<< 4 &&& 48#8 ||| b1 >>> 4)).toNat := by
  rw [trunc6_of_lt _ (duffEncode_idx_bounds b0 b1 0#8).2.1, zext64_shr4]
  simp [BitVec.setWidth_or]

private theorem enc6_idx2 (b1 b2 : BitVec 8) :
    (BitVec.zeroExtend 64 (b1 <<< 2 &&& 60#8) ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b2 >>> 6)) =
      BitVec.ofNat 64 (BitVec.truncate 6 (b1 <<< 2 &&& 60#8 ||| b2 >>> 6)).toNat := by
  rw [trunc6_of_lt _ (duffEncode_idx_bounds 0#8 b1 b2).2.2.1, zext64_shr6]
  simp [BitVec.setWidth_or]

private theorem enc6_idx3 (b2 : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b2 &&& 63#32) =
      BitVec.ofNat 64 (BitVec.truncate 6 (b2 &&& 63#8)).toNat := by
  rw [trunc6_of_lt _ (duffEncode_idx_bounds 0#8 0#8 b2).2.2.2]
  revert b2; decide

private theorem bvInsertBits_low8 (x : BitVec 64) (b : BitVec 8) :
    (bvInsertBits 0 8 x (b.zeroExtend 64)).truncate 8 = b := by
  have hMask8 : ∀ i (hi : i < 8), (255#8 : BitVec 8)[i]'hi = true := by decide
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp [bvInsertBits, hMask8 i hi]

private theorem blk41_ok {pl : LinkPlacement}
    {statePtr srcPtr outPtr outlenPtr : BitVec 64}
    {srcBytes outInit statePad outBs : List (BitVec 8)} {outlenInit : BitVec 64}
    {ab : AllocaId → BitVec 64} {carry64 : BitVec 64}
    (_hSrcLen : srcBytes.length < 2 ^ 61)
    (_hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3)
    (hOutBsLen : outBs.length = outInit.length)
    (hOutTake : outBs.take (streamEncodePrefix srcBytes).length = streamEncodePrefix srcBytes)
    (hCarry : streamEncodeRemBytes srcBytes ≠ 0 → carry64.truncate 8 = streamEncodeCarry srcBytes) :
    BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
      (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
      41
      [.int .w64 (BitVec.ofNat 64 (streamEncodeRemBytes srcBytes)),
       .int .w64 outPtr, .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 carry64,
       .int .w64 (outPtr + BitVec.ofNat 64 (streamEncodePrefix srcBytes).length)]
      []
      (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
        (base64StateBytes 0#32 0#32 0#8 statePad) outBs (AsmCore.leBytes64 outlenInit))
      x86SimdBufRawSem := by
  buf_enter; bstep
  buf_store 0
  · exact BufCell.write_init_zero statePtr _ .w32 _
      (by rw [base64StateBytes_len _ _ _ hPad]; omega)
      (by rw [base64StateBytes_len _ _ _ hPad]; simp only [MemW.bytes]; omega)
  bstep
  buf_store 0
  · have hL : (updateBytes (base64StateBytes 0#32 0#32 0#8 statePad) 0
        (Val.encodeLE MemW.w32 (.int .w32 ((BitVec.ofNat 64 (streamEncodeRemBytes srcBytes)).truncate 32)))).length = 12 := by
      simp only [Val.encodeLE, Val.asInt]
      rw [updateBytes_length _ _ _ (by rw [base64StateBytes_len _ _ _ hPad]; simp [AsmCore.leBytes32]),
          base64StateBytes_len _ _ _ hPad]
    exact BufCell.write_init_at statePtr _ 8 .w8 _ (by omega) (by simp only [MemW.bytes]; omega)
  bstep
  buf_store 3
  · exact BufCell.write_init_zero outlenPtr _ .w64 _
      (by simp [AsmCore.leBytes64]) (by simp [AsmCore.leBytes64, MemW.bytes])
  bstep
  refine ⟨⟨[], _, rfl⟩, carry64.truncate 8, outBs, hCarry, hOutBsLen, hOutTake, ?_⟩
  have hTrunc32 : (BitVec.ofNat 64 (streamEncodeRemBytes srcBytes)).truncate 32 =
      BitVec.ofNat 32 (streamEncodeRemBytes srcBytes) := by
    apply BitVec.eq_of_toNat_eq; simp [streamEncodeRemBytes]
  have hSub : outPtr + BitVec.ofNat 64 (streamEncodePrefix srcBytes).length - outPtr =
      BitVec.ofNat 64 (streamEncodePrefix srcBytes).length := by
    bv_omega
  simp only [mkMem, BufMem.replaceAt, List.take, List.drop, List.nil_append, List.cons_append,
    Val.encodeLE, Val.asInt, Val.as64, ↓reduceDIte, hTrunc32, hSub,
    update_base64StateBytes _ _ hPad, update_leBytes64]

private theorem streamEncodePrefix_drop_split {srcBytes : List (BitVec 8)} {inOff : Nat}
    (hLe : inOff ≤ srcBytes.length) (hMod : inOff % 3 = 0) :
    streamEncodePrefix srcBytes =
      Base64.encode (srcBytes.take inOff) ++ streamEncodePrefix (srcBytes.drop inOff) := by
  have h := streamEncodePrefix_append_triplets (srcBytes.take inOff) (srcBytes.drop inOff)
    (by simp [hLe, hMod])
  rwa [List.take_append_drop] at h

private theorem streamEncodeCarry_drop {srcBytes : List (BitVec 8)} {inOff : Nat}
    (hLe : inOff ≤ srcBytes.length) (hMod : inOff % 3 = 0) :
    streamEncodeCarry srcBytes = streamEncodeCarry (srcBytes.drop inOff) := by
  have h := streamEncodeCarry_append_triplets (srcBytes.take inOff) (srcBytes.drop inOff)
    (by simp [hLe, hMod])
  rwa [List.take_append_drop] at h

private theorem streamEncodeRemBytes_drop {srcBytes : List (BitVec 8)} {inOff : Nat}
    (hLe : inOff ≤ srcBytes.length) (hMod : inOff % 3 = 0) :
    streamEncodeRemBytes srcBytes = streamEncodeRemBytes (srcBytes.drop inOff) := by
  simp only [streamEncodeRemBytes, List.length_drop]; omega

private theorem blk32_rem0_ok {pl : LinkPlacement}
    {statePtr srcPtr outPtr outlenPtr : BitVec 64}
    {srcBytes outInit statePad outBs : List (BitVec 8)} {outlenInit : BitVec 64}
    {ab : AllocaId → BitVec 64} {inOff : Nat} {srcCur carry64 : BitVec 64}
    (hSrcLen : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3)
    (hInv : OutInv srcBytes outInit outBs inOff)
    (hRem0 : srcBytes.length - inOff = 0) :
    BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
      (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
      32
      [.int .w64 outPtr, .int .w64 0#64, .int .w64 srcCur,
       .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 carry64,
       .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4))]
      []
      (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
        (base64StateBytes 0#32 0#32 0#8 statePad) outBs (AsmCore.leBytes64 outlenInit))
      x86SimdBufRawSem := by
  have hDropNil : srcBytes.drop inOff = [] := List.drop_eq_nil_iff.mpr (by omega)
  have hPfxLen : (streamEncodePrefix srcBytes).length = (inOff / 3) * 4 := by
    rw [streamEncodePrefix_length]; have := hInv.1; have := hInv.2.1; omega
  have hRemEq : streamEncodeRemBytes srcBytes = 0 := by
    rw [streamEncodeRemBytes_drop hInv.2.1 hInv.1, hDropNil]; exact duffEncode_step0.2.1
  buf_enter; bstep
  simp only [↓reduceIte]
  buf_enter; bstep
  have hTakeFin : outBs.take (streamEncodePrefix srcBytes).length = streamEncodePrefix srcBytes := by
    rw [hPfxLen, hInv.2.2.2, streamEncodePrefix_drop_split hInv.2.1 hInv.1, hDropNil,
        duffEncode_step0.1, List.append_nil]
  have hArgs :
      [Val.int .w64 0#64, .int .w64 outPtr, .int .w64 statePtr, .int .w64 outlenPtr,
       .int .w64 carry64, .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4))] =
      [.int .w64 (BitVec.ofNat 64 (streamEncodeRemBytes srcBytes)), .int .w64 outPtr,
       .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 carry64,
       .int .w64 (outPtr + BitVec.ofNat 64 (streamEncodePrefix srcBytes).length)] := by
    rw [hRemEq, hPfxLen]
  rw [hArgs]
  exact blk41_ok hSrcLen hOutLen hPad hInv.2.2.1 hTakeFin (fun h => absurd hRemEq h)

private theorem blk37_ok {pl : LinkPlacement}
    {statePtr srcPtr outPtr outlenPtr : BitVec 64}
    {srcBytes outInit statePad outBs : List (BitVec 8)} {outlenInit : BitVec 64}
    {ab : AllocaId → BitVec 64} {inOff : Nat} {carry64 : BitVec 64}
    (hSrcLen : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3)
    (hMod : inOff % 3 = 0)
    (hRem3 : srcBytes.length - inOff = 3)
    (hOutBsLen : outBs.length = outInit.length)
    (hOutTake : outBs.take ((inOff / 3) * 4 + 2) =
      Base64.encode (srcBytes.take inOff) ++
        [Base64.encode6Bit (((srcBytes[inOff]'(by omega)) >>> 2).truncate 6),
         Base64.encode6Bit ((((srcBytes[inOff]'(by omega)) <<< 4 &&& 0x30#8) |||
           ((srcBytes[inOff + 1]'(by omega)) >>> 4)).truncate 6)])
    (hCarry : carry64.truncate 8 = ((srcBytes[inOff + 1]'(by omega)) <<< 2) &&& 0x3c#8) :
    BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
      (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
      37
      [.int .w64 outPtr, .int .w64 1#64, .int .w64 (srcPtr + BitVec.ofNat 64 (inOff + 2)),
       .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 carry64,
       .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4 + 2))]
      []
      (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
        (base64StateBytes 0#32 0#32 0#8 statePad) outBs (AsmCore.leBytes64 outlenInit))
      x86SimdBufRawSem := by
  have hOut64 := outBs_length_le_pow64 hSrcLen hOutLen hOutBsLen
  have hLt0 : inOff < srcBytes.length := by omega
  have hLt1 : inOff + 1 < srcBytes.length := by omega
  have hLt2 : inOff + 2 < srcBytes.length := by omega
  let b0 := srcBytes[inOff]'hLt0
  let b1 := srcBytes[inOff + 1]'hLt1
  let b2 := srcBytes[inOff + 2]'hLt2
  let c2 := Base64.encode6Bit ((((b1 <<< 2 &&& 0x3c#8) ||| (b2 >>> 6))).truncate 6)
  let c3 := Base64.encode6Bit ((b2 &&& 0x3f#8).truncate 6)
  have hOutBnd : (inOff / 3) * 4 + 4 ≤ outBs.length := by
    rw [hOutBsLen, hOutLen, Base64.encodedLen]; omega
  buf_enter; bstep
  buf_load 1
  · exact read_src_w8 (inOff + 2) hSrcLen hLt2 rfl
  bstep
  buf_load 17
  · exact read_enc6bit pl _ ((((b1 <<< 2 &&& 0x3c#8) ||| (b2 >>> 6))).truncate 6) (by
      rw [hCarry, avx2EncSymAddr, BitVec.add_comm]; exact congrArg (_ + ·) (enc6_idx2 b1 b2))
  bstep
  buf_store 2
  · exact write_out_w8 ((inOff / 3) * 4 + 2) c2 hOut64 (by omega) rfl
  rw [mkMem_replace_out]
  bstep
  buf_load 1
  · exact read_src_w8 (inOff + 2) hSrcLen hLt2 rfl
  bstep
  buf_load 17
  · exact read_enc6bit pl _ ((b2 &&& 0x3f#8).truncate 6) (by
      rw [avx2EncSymAddr, BitVec.add_comm]; exact congrArg (_ + ·) (enc6_idx3 b2))
  bstep
  buf_store 2
  · exact write_out_w8 ((inOff / 3) * 4 + 3) c3
      (by rw [updateBytes_length _ _ _ (by simp; omega)]; exact hOut64)
      (by rw [updateBytes_length _ _ _ (by simp; omega)]; omega)
      (by bv_omega)
  rw [mkMem_replace_out]
  bstep
  have hOutEq : updateBytes (updateBytes outBs ((inOff / 3) * 4 + 2) [c2])
      ((inOff / 3) * 4 + 3) [c3] = updateBytes outBs ((inOff / 3) * 4 + 2) [c2, c3] :=
    updateBytes_adjacent outBs [c2] [c3] ((inOff / 3) * 4 + 2) (by simp; omega)
  have hInvNext : OutInv srcBytes outInit
      (updateBytes (updateBytes outBs ((inOff / 3) * 4 + 2) [c2]) ((inOff / 3) * 4 + 3) [c3])
      (inOff + 3) := by
    rw [hOutEq]
    refine ⟨by omega, by omega, by rw [updateBytes_length _ _ _ (by simp; omega), hOutBsLen], ?_⟩
    have hIdx : ((inOff + 3) / 3) * 4 = ((inOff / 3) * 4 + 2) + [c2, c3].length := by simp; omega
    rw [hIdx, updateBytes_take_eq _ _ _ (by simp; omega), hOutTake]
    have hDrop3 : (srcBytes.drop inOff).take 3 = [b0, b1, b2] := by
      rw [List.drop_eq_getElem_cons hLt0, List.drop_eq_getElem_cons hLt1,
          List.drop_eq_getElem_cons hLt2]
      rfl
    have hTakeSplit : srcBytes.take (inOff + 3) = srcBytes.take inOff ++ [b0, b1, b2] := by
      rw [List.take_add, hDrop3]
    rw [hTakeSplit, encode_append_triplets _ _ (by simp; omega)]
    have hEnc3 : Base64.encode [b0, b1, b2] =
        [Base64.encode6Bit ((b0 >>> 2).truncate 6),
         Base64.encode6Bit ((((b0 <<< 4 &&& 0x30#8) ||| (b1 >>> 4))).truncate 6), c2, c3] := by
      have hS := streamEncode_final_eq_encode [b0, b1, b2]
      have hD := duffEncode_step3 b0 b1 b2 []
      rw [hD.2.1, duffEncode_step0.1, List.append_nil, hD.2.2.1,
          show streamEncodeRemBytes [] = 0 from rfl,
          show streamEncodeFinalSuffix 0 (streamEncodeCarry [b0, b1, b2]) = [] from rfl,
          List.append_nil] at hS
      rw [← hS]
      simp only [c2, c3, enc6BitTable_eq_encode6Bit]
    rw [hEnc3]; simp [b0, b1]
  have hPtrEq : outPtr + BitVec.ofNat 64 ((inOff / 3) * 4 + 2) + 2#64 =
      outPtr + BitVec.ofNat 64 (((inOff + 3) / 3) * 4) := by
    have : ((inOff + 3) / 3) * 4 = (inOff / 3) * 4 + 4 := by omega
    rw [this]; bv_omega
  have hDec0 : (1#64 : BitVec 64) + 0xffffffffffffffff#64 = 0#64 := rfl
  simp only [hDec0, hPtrEq]
  exact blk32_rem0_ok hSrcLen hOutLen hPad hInvNext (by omega)

private theorem blk35_ok {pl : LinkPlacement}
    {statePtr srcPtr outPtr outlenPtr : BitVec 64}
    {srcBytes outInit statePad outBs : List (BitVec 8)} {outlenInit : BitVec 64}
    {ab : AllocaId → BitVec 64} {inOff : Nat} {carry64 : BitVec 64}
    (hSrcLen : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3)
    (hMod : inOff % 3 = 0)
    (hRemLo : 2 ≤ srcBytes.length - inOff) (hRemHi : srcBytes.length - inOff ≤ 3)
    (hOutBsLen : outBs.length = outInit.length)
    (hOutTake : outBs.take ((inOff / 3) * 4 + 1) =
      Base64.encode (srcBytes.take inOff) ++
        [Base64.encode6Bit (((srcBytes[inOff]'(by omega)) >>> 2).truncate 6)])
    (hCarry : carry64.truncate 8 = ((srcBytes[inOff]'(by omega)) <<< 4) &&& 0x30#8) :
    BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
      (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
      35
      [.int .w64 outPtr, .int .w64 (BitVec.ofNat 64 (srcBytes.length - inOff - 1)),
       .int .w64 (srcPtr + BitVec.ofNat 64 (inOff + 1)),
       .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 carry64,
       .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4 + 1))]
      []
      (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
        (base64StateBytes 0#32 0#32 0#8 statePad) outBs (AsmCore.leBytes64 outlenInit))
      x86SimdBufRawSem := by
  have hOut64 := outBs_length_le_pow64 hSrcLen hOutLen hOutBsLen
  have hLt0 : inOff < srcBytes.length := by omega
  have hLt1 : inOff + 1 < srcBytes.length := by omega
  let b0 := srcBytes[inOff]'hLt0
  let b1 := srcBytes[inOff + 1]'hLt1
  let c1 := Base64.encode6Bit ((((b0 <<< 4 &&& 0x30#8) ||| (b1 >>> 4))).truncate 6)
  have hOutBnd : (inOff / 3) * 4 + 2 ≤ outBs.length := by
    rw [hOutBsLen, hOutLen, Base64.encodedLen]; omega
  buf_enter; bstep
  buf_load 1
  · exact read_src_w8 (inOff + 1) hSrcLen hLt1 rfl
  bstep
  buf_load 17
  · exact read_enc6bit pl _ ((((b0 <<< 4 &&& 0x30#8) ||| (b1 >>> 4))).truncate 6) (by
      rw [hCarry, avx2EncSymAddr, BitVec.add_comm]; exact congrArg (_ + ·) (enc6_idx1 b0 b1))
  bstep
  buf_store 2
  · exact write_out_w8 ((inOff / 3) * 4 + 1) c1 hOut64 (by omega) rfl
  rw [mkMem_replace_out]
  bstep
  buf_load 1
  · exact read_src_w8 (inOff + 1) hSrcLen hLt1 rfl
  bstep
  -- BLK 35 -> BLK 36
  buf_enter; bstep
  let outBs' := updateBytes outBs ((inOff / 3) * 4 + 1) [c1]
  have hOutLen' : outBs'.length = outInit.length := by
    rw [updateBytes_length _ _ _ (by simp; omega), hOutBsLen]
  have hOutTake' : outBs'.take ((inOff / 3) * 4 + 2) =
      Base64.encode (srcBytes.take inOff) ++ [Base64.encode6Bit ((b0 >>> 2).truncate 6), c1] := by
    have hIdx : (inOff / 3) * 4 + 2 = ((inOff / 3) * 4 + 1) + [c1].length := by simp
    dsimp only [outBs']
    rw [hIdx, updateBytes_take_eq _ _ _ (by simp; omega), hOutTake]; simp [b0]
  have hCarryNext : (bvInsertBits 0 8 (b1.zeroExtend 64) (((b1 <<< 2) &&& 0x3c#8).zeroExtend 64)).truncate 8 =
      ((b1 <<< 2) &&& 0x3c#8) :=
    bvInsertBits_low8 _ _
  have hCases : srcBytes.length - inOff = 2 ∨ srcBytes.length - inOff = 3 := by omega
  rcases hCases with h2 | h3
  · have hEq0 : BitVec.ofNat 64 (srcBytes.length - inOff - 1) + 0xffffffffffffffff#64 = 0#64 := by
      rw [h2]; rfl
    simp only [hEq0, show ((0#64 &&& 0#64) == 0#64) = true from rfl, ↓reduceIte]
    buf_enter; bstep
    have hDrop2 : srcBytes.drop inOff = [b0, b1] := by
      rw [List.drop_eq_getElem_cons hLt0, List.drop_eq_getElem_cons hLt1,
          List.drop_eq_nil_iff.mpr (by omega)]
    have hPfxLen : (streamEncodePrefix srcBytes).length = (inOff / 3) * 4 + 2 := by
      rw [streamEncodePrefix_length]; omega
    have hRem2 : streamEncodeRemBytes srcBytes = 2 := by
      rw [streamEncodeRemBytes_drop (by omega) hMod, hDrop2]; exact (duffEncode_step2 b0 b1).2.1
    have hTakeFin : outBs'.take (streamEncodePrefix srcBytes).length = streamEncodePrefix srcBytes := by
      rw [hPfxLen, hOutTake', streamEncodePrefix_drop_split (by omega) hMod, hDrop2,
          (duffEncode_step2 b0 b1).1]
      simp [c1, enc6BitTable_eq_encode6Bit]
    have hCarryFin : streamEncodeRemBytes srcBytes ≠ 0 →
        (bvInsertBits 0 8 (b1.zeroExtend 64) (((b1 <<< 2) &&& 0x3c#8).zeroExtend 64)).truncate 8 =
          streamEncodeCarry srcBytes := by
      intro _; rw [hCarryNext, streamEncodeCarry_drop (by omega) hMod, hDrop2]
      exact (duffEncode_step2 b0 b1).2.2.symm
    have hPtrEq : outPtr + BitVec.ofNat 64 ((inOff / 3) * 4 + 1) + 1#64 =
        outPtr + BitVec.ofNat 64 (streamEncodePrefix srcBytes).length := by
      rw [hPfxLen]; bv_omega
    simp only [hPtrEq]
    rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 (streamEncodeRemBytes srcBytes) by rw [hRem2]]
    exact blk41_ok hSrcLen hOutLen hPad hOutLen' hTakeFin hCarryFin
  · have hEq1 : BitVec.ofNat 64 (srcBytes.length - inOff - 1) + 0xffffffffffffffff#64 = 1#64 := by
      rw [h3]; rfl
    have hSrcEq : srcPtr + BitVec.ofNat 64 (inOff + 1) + 1#64 = srcPtr + BitVec.ofNat 64 (inOff + 2) := by
      bv_omega
    have hOutEq : outPtr + BitVec.ofNat 64 ((inOff / 3) * 4 + 1) + 1#64 =
        outPtr + BitVec.ofNat 64 ((inOff / 3) * 4 + 2) := by
      bv_omega
    simp only [hEq1, hSrcEq, hOutEq,
      show ((1#64 &&& 1#64) == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    exact blk37_ok hSrcLen hOutLen hPad hMod h3 hOutLen' hOutTake' hCarryNext

private theorem bv64_add_neg1 {n : Nat} (hLo : 1 ≤ n) (hHi : n < 2 ^ 64) :
    BitVec.ofNat 64 n + 0xffffffffffffffff#64 = BitVec.ofNat 64 (n - 1) := by
  have hSub : BitVec.ofNat 64 n = BitVec.ofNat 64 (n - 1) + 1#64 := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [hSub, BitVec.add_assoc, show (1#64 : BitVec 64) + 0xffffffffffffffff#64 = 0#64 from rfl,
      BitVec.add_zero]

private theorem bv64_and_self_ne0 {n : Nat} (hLo : 1 ≤ n) (hHi : n < 2 ^ 64) :
    (BitVec.ofNat 64 n &&& BitVec.ofNat 64 n == 0#64) = false := by
  rw [BitVec.and_self, beq_eq_false_iff_ne]; intro hEq
  have := congrArg BitVec.toNat hEq; simp at this; omega

private theorem bv64_ptr_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem blk33_ok {pl : LinkPlacement}
    {statePtr srcPtr outPtr outlenPtr : BitVec 64}
    {srcBytes outInit statePad outBs : List (BitVec 8)} {outlenInit : BitVec 64}
    {ab : AllocaId → BitVec 64} {inOff : Nat}
    (hSrcLen : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3)
    (hInv : OutInv srcBytes outInit outBs inOff)
    (hRemLo : 1 ≤ srcBytes.length - inOff) (hRemHi : srcBytes.length - inOff ≤ 3) :
    BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
      (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
      33
      [.int .w64 outPtr, .int .w64 (BitVec.ofNat 64 (srcBytes.length - inOff)),
       .int .w64 (srcPtr + BitVec.ofNat 64 inOff),
       .int .w64 statePtr, .int .w64 outlenPtr,
       .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4))]
      []
      (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
        (base64StateBytes 0#32 0#32 0#8 statePad) outBs (AsmCore.leBytes64 outlenInit))
      x86SimdBufRawSem := by
  have hOut64 := outBs_length_le_pow64 hSrcLen hOutLen hInv.2.2.1
  have hLt0 : inOff < srcBytes.length := by omega
  let b0 := srcBytes[inOff]'hLt0
  let c0 := Base64.encode6Bit ((b0 >>> 2).truncate 6)
  have hOutBnd : (inOff / 3) * 4 + 1 ≤ outBs.length := by
    rw [hInv.2.2.1, hOutLen, Base64.encodedLen]; have := hInv.1; omega
  buf_enter; bstep
  buf_load 1
  · exact read_src_w8 inOff hSrcLen hLt0 rfl
  bstep
  buf_load 17
  · exact read_enc6bit pl _ ((b0 >>> 2).truncate 6) (by
      rw [avx2EncSymAddr, BitVec.add_comm]; exact congrArg (_ + ·) (enc6_idx0 b0))
  bstep
  buf_store 2
  · exact write_out_w8 ((inOff / 3) * 4) c0 hOut64 (by omega) rfl
  rw [mkMem_replace_out]
  bstep
  buf_load 1
  · exact read_src_w8 inOff hSrcLen hLt0 rfl
  bstep
  -- BLK 33 -> BLK 34
  buf_enter; bstep
  let outBs' := updateBytes outBs ((inOff / 3) * 4) [c0]
  have hOutLen' : outBs'.length = outInit.length := by
    rw [updateBytes_length _ _ _ (by simp; omega), hInv.2.2.1]
  have hOutTake' : outBs'.take ((inOff / 3) * 4 + 1) =
      Base64.encode (srcBytes.take inOff) ++ [c0] := by
    have hIdx : (inOff / 3) * 4 + 1 = (inOff / 3) * 4 + [c0].length := by simp
    dsimp only [outBs']
    rw [hIdx, updateBytes_take_eq _ _ _ (by simp; omega), hInv.2.2.2]
  have hCarryNext : (bvInsertBits 0 8 (b0.zeroExtend 64) (((b0 <<< 4) &&& 0x30#8).zeroExtend 64)).truncate 8 =
      ((b0 <<< 4) &&& 0x30#8) :=
    bvInsertBits_low8 _ _
  have hCases : srcBytes.length - inOff = 1 ∨ 2 ≤ srcBytes.length - inOff := by omega
  rcases hCases with h1 | hGe2
  · have hEq0 : BitVec.ofNat 64 (srcBytes.length - inOff) + 0xffffffffffffffff#64 = 0#64 := by
      rw [h1]; rfl
    simp only [hEq0, show ((0#64 &&& 0#64) == 0#64) = true from rfl, ↓reduceIte]
    buf_enter; bstep
    have hDrop1 : srcBytes.drop inOff = [b0] := by
      rw [List.drop_eq_getElem_cons hLt0, List.drop_eq_nil_iff.mpr (by omega)]
    have hPfxLen : (streamEncodePrefix srcBytes).length = (inOff / 3) * 4 + 1 := by
      rw [streamEncodePrefix_length]; have := hInv.1; have := hInv.2.1; omega
    have hRem1 : streamEncodeRemBytes srcBytes = 1 := by
      rw [streamEncodeRemBytes_drop hInv.2.1 hInv.1, hDrop1]; exact (duffEncode_step1 b0).2.1
    have hTakeFin : outBs'.take (streamEncodePrefix srcBytes).length = streamEncodePrefix srcBytes := by
      rw [hPfxLen, hOutTake', streamEncodePrefix_drop_split hInv.2.1 hInv.1, hDrop1,
          (duffEncode_step1 b0).1]
      simp [c0, enc6BitTable_eq_encode6Bit]
    have hCarryFin : streamEncodeRemBytes srcBytes ≠ 0 →
        (bvInsertBits 0 8 (b0.zeroExtend 64) (((b0 <<< 4) &&& 0x30#8).zeroExtend 64)).truncate 8 =
          streamEncodeCarry srcBytes := by
      intro _; rw [hCarryNext, streamEncodeCarry_drop hInv.2.1 hInv.1, hDrop1]
      exact (duffEncode_step1 b0).2.2.symm
    have hPtrEq : outPtr + BitVec.ofNat 64 ((inOff / 3) * 4) + 1#64 =
        outPtr + BitVec.ofNat 64 (streamEncodePrefix srcBytes).length := by
      rw [hPfxLen]; bv_omega
    simp only [hPtrEq]
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 (streamEncodeRemBytes srcBytes) by rw [hRem1]]
    exact blk41_ok hSrcLen hOutLen hPad hOutLen' hTakeFin hCarryFin
  · have hRemDec := bv64_add_neg1 (n := srcBytes.length - inOff) (by omega) (by omega)
    have hNe0 := bv64_and_self_ne0 (n := srcBytes.length - inOff - 1) (by omega) (by omega)
    have hSrcEq := bv64_ptr_add srcPtr inOff 1
    have hOutEq := bv64_ptr_add outPtr ((inOff / 3) * 4) 1
    simp only [hRemDec, hNe0, Bool.false_eq_true, ↓reduceIte, hSrcEq, hOutEq]
    exact blk35_ok hSrcLen hOutLen hPad hInv.1 hGe2 hRemHi hOutLen' hOutTake' hCarryNext

private theorem blk32_ok {pl : LinkPlacement}
    {statePtr srcPtr outPtr outlenPtr : BitVec 64}
    {srcBytes outInit statePad outBs : List (BitVec 8)} {outlenInit : BitVec 64}
    {ab : AllocaId → BitVec 64} {inOff : Nat} {carry64 : BitVec 64}
    (hSrcLen : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3)
    (hInv : OutInv srcBytes outInit outBs inOff)
    (hRemLe : srcBytes.length - inOff ≤ 3) :
    BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
      (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
      32
      [.int .w64 outPtr, .int .w64 (BitVec.ofNat 64 (srcBytes.length - inOff)),
       .int .w64 (srcPtr + BitVec.ofNat 64 inOff),
       .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 carry64,
       .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4))]
      []
      (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
        (base64StateBytes 0#32 0#32 0#8 statePad) outBs (AsmCore.leBytes64 outlenInit))
      x86SimdBufRawSem := by
  by_cases h0 : srcBytes.length - inOff = 0
  · rw [h0]; exact blk32_rem0_ok hSrcLen hOutLen hPad hInv h0
  · have hNe0 : (BitVec.ofNat 64 (srcBytes.length - inOff) &&&
        BitVec.ofNat 64 (srcBytes.length - inOff) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro hEq
      have := congrArg BitVec.toNat hEq; simp at this; omega
    buf_enter; bstep
    simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
    exact blk33_ok hSrcLen hOutLen hPad hInv (by omega) hRemLe

/-! ## 6. Stage B: Scalar 32-bit `enc12Bit` Stage (`BLK 17..25, 29..31`) -/

private theorem bv64_rem_add_sub (srcPtr : BitVec 64) {n k : Nat} (hk : k ≤ n) :
    BitVec.ofNat 64 n + srcPtr - (srcPtr + BitVec.ofNat 64 k) = BitVec.ofNat 64 (n - k) := by
  have hSub : BitVec.ofNat 64 n = BitVec.ofNat 64 k + BitVec.ofNat 64 (n - k) := by
    rw [← BitVec.ofNat_add, Nat.add_sub_cancel' hk]
  rw [hSub]; bv_omega

private theorem bv64_rem_sub_add (srcPtr : BitVec 64) {n k : Nat} (hk : k ≤ n) :
    srcPtr - (srcPtr + BitVec.ofNat 64 k) + BitVec.ofNat 64 n = BitVec.ofNat 64 (n - k) := by
  have hSub : BitVec.ofNat 64 n = BitVec.ofNat 64 k + BitVec.ofNat 64 (n - k) := by
    rw [← BitVec.ofNat_add, Nat.add_sub_cancel' hk]
  rw [hSub]; bv_omega

private theorem enc12_hi_addr (pl : LinkPlacement) (be : BitVec 32) :
    BitVec.zeroExtend 64 (be >>> 20) + BitVec.zeroExtend 64 (be >>> 20) + avx2EncSymAddr pl 14 =
      pl.atomAddr base64_table_enc_12bitAtom.id + BitVec.ofNat 64 (2 * (be.extractLsb' 20 12).toNat) := by
  rw [avx2EncSymAddr, BitVec.add_comm]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hlt := be.isLt
  simp [BitVec.extractLsb']
  omega

private theorem enc12_lo_addr (pl : LinkPlacement) (be : BitVec 32) :
    BitVec.zeroExtend 64 (be >>> 7 &&& 8190#32) + avx2EncSymAddr pl 14 =
      pl.atomAddr base64_table_enc_12bitAtom.id + BitVec.ofNat 64 (2 * (be.extractLsb' 8 12).toNat) := by
  rw [avx2EncSymAddr, BitVec.add_comm]
  congr 1
  have h8190 : ∀ i < 64, (8190#32 : BitVec 32).getLsbD i = decide (1 ≤ i ∧ i ≤ 12) := by decide
  have h2 : BitVec.ofNat 64 (2 * (be.extractLsb' 8 12).toNat) =
      (be.extractLsb' 8 12).zeroExtend 64 <<< 1 := by
    apply BitVec.eq_of_toNat_eq
    have hlt := (be.extractLsb' 8 12).isLt
    simp [Nat.shiftLeft_eq]; omega
  rw [h2]
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp only [BitVec.getElem_setWidth, BitVec.getElem_shiftLeft]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
    h8190 i hi]
  by_cases h1 : 1 ≤ i <;> by_cases h12 : i ≤ 12
  · have hlt12 : i - 1 < 12 := by omega
    have hNe0 : i ≠ 0 := by omega
    have hIdx : 8 + (i - 1) = 7 + i := by omega
    simp [h1, h12, hlt12, hNe0, hIdx]
  · have hNot12 : ¬(i - 1 < 12) := by omega
    simp [h1, h12, hNot12]
  · have hEq0 : i = 0 := by omega
    simp [hEq0]
  · omega

private theorem word32OfBytesLE_take_drop {xs : List (BitVec 8)} {off : Nat}
    (hoff : off + 4 ≤ xs.length) :
    AsmCore.word32OfBytesLE ((xs.drop off).take 4) 0 = AsmCore.word32OfBytesLE xs off := by
  have h1 := AtomSep.Pure.leBytes32_word32OfBytesLE (xs := xs) (off := off) hoff
  have h2 := congrArg (fun bs => AsmCore.word32OfBytesLE bs 0) h1
  simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using h2.symm

private theorem outInv_enc12_step {srcBytes outInit outBs : List (BitVec 8)} {inOff : Nat}
    (hInv : OutInv srcBytes outInit outBs inOff)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hIn4 : inOff + 4 ≤ srcBytes.length) :
    OutInv srcBytes outInit
      (updateBytes (updateBytes outBs ((inOff / 3) * 4)
          (AsmCore.leBytes16 (enc12BitTable ((bvBswap .w32 (AsmCore.word32OfBytesLE srcBytes inOff)).extractLsb' 20 12))))
        ((inOff / 3) * 4 + 2)
          (AsmCore.leBytes16 (enc12BitTable ((bvBswap .w32 (AsmCore.word32OfBytesLE srcBytes inOff)).extractLsb' 8 12))))
      (inOff + 3) := by
  let be := bvBswap .w32 (AsmCore.word32OfBytesLE srcBytes inOff)
  have hSlice := enc12Bit_step32_slice hIn4
  have hW := word32OfBytesLE_take_drop hIn4
  have hEncEq : AsmCore.leBytes16 (enc12BitTable (be.extractLsb' 20 12)) ++
      AsmCore.leBytes16 (enc12BitTable (be.extractLsb' 8 12)) =
      Base64.encode ((srcBytes.drop inOff).take 3) := by
    have h1 := hSlice.1
    rw [hW] at h1
    have hIdx1 := (enc12Bit_idx_eq (n := 32) (by omega) be 20).2
    have hIdx2 := (enc12Bit_idx_eq (n := 32) (by omega) be 8).1
    rw [← hIdx1, ← hIdx2]
    exact h1
  exact outInv_step_3 hInv hOutLen hIn4 hEncEq

private theorem bv64_trunc8_bits (n : Nat) :
    (((BitVec.ofNat 64 n).truncate 8 &&& 1#8 == 0#8) = decide (n % 2 = 0)) ∧
    (((BitVec.ofNat 64 n).truncate 8 &&& 2#8 == 0#8) = decide ((n / 2) % 2 = 0)) ∧
    (((BitVec.ofNat 64 n).truncate 8 &&& 4#8 == 0#8) = decide ((n / 4) % 2 = 0)) := by
  have h8 : ∀ (x : BitVec 8),
      ((x &&& 1#8 == 0#8) = decide (x.toNat % 2 = 0)) ∧
      ((x &&& 2#8 == 0#8) = decide ((x.toNat / 2) % 2 = 0)) ∧
      ((x &&& 4#8 == 0#8) = decide ((x.toNat / 4) % 2 = 0)) := by decide
  have hEq : (BitVec.ofNat 64 n).truncate 8 = BitVec.ofNat 8 (n % 256) := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hEq]
  have ⟨h1, h2, h4⟩ := h8 (BitVec.ofNat 8 (n % 256))
  have hToNat : (BitVec.ofNat 8 (n % 256)).toNat = n % 256 := by simp
  rw [hToNat] at h1 h2 h4
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; congr 1; exact propext (by omega)
  · rw [h2]; congr 1; exact propext (by omega)
  · rw [h4]; congr 1; exact propext (by omega)

local macro "enc12_step" pl:ident srcBytes:ident hSrcLen:ident hOutLen:ident
    off:term "," hInv:ident "," outNext:ident "," hInvNext:ident : tactic => `(tactic| (
  have hIn4_s : ($off) + 4 ≤ ($srcBytes).length := by omega
  have hOut4_s := (encode_write_bounds ($hInv).1).1 hIn4_s
  rw [← ($hOutLen), ← ($hInv).2.2.1] at hOut4_s
  have hOut64_s := outBs_length_le_pow64 $hSrcLen $hOutLen ($hInv).2.2.1
  buf_load 1
  · exact read_src_w32 ($off) $hSrcLen hIn4_s (by simp only [bv64_ptr_add]; try (congr 2; omega))
  bstep
  buf_load 16
  · exact read_enc12bit $pl _ _ (enc12_hi_addr $pl _)
  bstep
  buf_store 2
  · exact write_out_w16 ((($off) / 3) * 4) _ hOut64_s (by omega)
      (by simp only [bv64_ptr_add]; try (congr 2; omega))
  rw [mkMem_replace_out]
  bstep
  buf_load 16
  · exact read_enc12bit $pl _ _ (enc12_lo_addr $pl _)
  bstep
  buf_store 2
  · exact write_out_w16 ((($off) / 3) * 4 + 2) _
      (by rw [updateBytes_length _ _ _ (by simp [AsmCore.leBytes16]; omega)]; exact hOut64_s)
      (by rw [updateBytes_length _ _ _ (by simp [AsmCore.leBytes16]; omega)]; omega)
      (by simp only [bv64_ptr_add]; try (congr 2; omega))
  rw [mkMem_replace_out]
  bstep
  have $hInvNext := outInv_enc12_step $hInv $hOutLen hIn4_s
  generalize hOutEq_s : updateBytes (updateBytes _ _ _) _ _ = $outNext at $hInvNext ⊢
  clear hOutEq_s hIn4_s hOut4_s hOut64_s
))

private theorem blk25_ok {pl : LinkPlacement}
    {statePtr srcPtr outPtr outlenPtr : BitVec 64}
    {srcBytes outInit statePad outBs : List (BitVec 8)} {outlenInit : BitVec 64}
    {ab : AllocaId → BitVec 64} {inOff : Nat} {carry64 : BitVec 64}
    (hSrcLen : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3)
    (hInv : OutInv srcBytes outInit outBs inOff)
    (hRemLe : srcBytes.length - inOff ≤ 3) :
    BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
      (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
      25
      [.int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
       .int .w64 (srcPtr + BitVec.ofNat 64 inOff), .int .w64 srcPtr,
       .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 carry64,
       .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4))]
      []
      (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
        (base64StateBytes 0#32 0#32 0#8 statePad) outBs (AsmCore.leBytes64 outlenInit))
      x86SimdBufRawSem := by
  buf_enter; bstep
  rw [bv64_rem_add_sub srcPtr hInv.2.1]
  exact blk32_ok hSrcLen hOutLen hPad hInv hRemLe

private theorem blk24_ok {pl : LinkPlacement}
    {statePtr srcPtr outPtr outlenPtr : BitVec 64}
    {srcBytes outInit statePad outBs : List (BitVec 8)} {outlenInit : BitVec 64}
    {ab : AllocaId → BitVec 64} {inOff : Nat} {carry64 : BitVec 64}
    (hSrcLen : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3)
    (hInv : OutInv srcBytes outInit outBs inOff)
    (hRemLo : 4 ≤ srcBytes.length - inOff) (hRemHi : srcBytes.length - inOff ≤ 6) :
    BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
      (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
      24
      [.int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
       .int .w64 (srcPtr + BitVec.ofNat 64 inOff), .int .w64 srcPtr,
       .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 carry64,
       .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4))]
      []
      (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
        (base64StateBytes 0#32 0#32 0#8 statePad) outBs (AsmCore.leBytes64 outlenInit))
      x86SimdBufRawSem := by
  have hIn4 : inOff + 4 ≤ srcBytes.length := by omega
  have hOut64 := outBs_length_le_pow64 hSrcLen hOutLen hInv.2.2.1
  have hOut4 : (inOff / 3) * 4 + 4 ≤ outBs.length := by
    rw [hInv.2.2.1, hOutLen]; exact (encode_write_bounds hInv.1).1 hIn4
  buf_enter; bstep
  buf_load 1
  · exact read_src_w32 inOff hSrcLen hIn4 rfl
  bstep
  buf_load 16
  · exact read_enc12bit pl _ _ (enc12_hi_addr pl _)
  bstep
  buf_store 2
  · exact write_out_w16 ((inOff / 3) * 4) _ hOut64 (by omega) rfl
  rw [mkMem_replace_out]
  bstep
  buf_load 16
  · exact read_enc12bit pl _ _ (enc12_lo_addr pl _)
  bstep
  buf_store 2
  · exact write_out_w16 ((inOff / 3) * 4 + 2) _
      (by rw [updateBytes_length _ _ _ (by simp [AsmCore.leBytes16]; omega)]; exact hOut64)
      (by rw [updateBytes_length _ _ _ (by simp [AsmCore.leBytes16]; omega)]; omega)
      (bv64_ptr_add outPtr ((inOff / 3) * 4) 2)
  rw [mkMem_replace_out]
  bstep
  have hInvNext := outInv_enc12_step hInv hOutLen hIn4
  have hSrcEq := bv64_ptr_add srcPtr inOff 3
  have hOutEq : outPtr + BitVec.ofNat 64 ((inOff / 3) * 4) + 4#64 =
      outPtr + BitVec.ofNat 64 (((inOff + 3) / 3) * 4) := by
    have : ((inOff + 3) / 3) * 4 = (inOff / 3) * 4 + 4 := by have := hInv.1; omega
    rw [this]; exact bv64_ptr_add outPtr ((inOff / 3) * 4) 4
  rw [hSrcEq, hOutEq]
  exact blk25_ok hSrcLen hOutLen hPad hInvNext (by omega)

private theorem blk23_ok {pl : LinkPlacement}
    {statePtr srcPtr outPtr outlenPtr : BitVec 64}
    {srcBytes outInit statePad outBs : List (BitVec 8)} {outlenInit : BitVec 64}
    {ab : AllocaId → BitVec 64} {inOff N : Nat} {carry64 : BitVec 64}
    (hSrcLen : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3)
    (hInv : OutInv srcBytes outInit outBs inOff)
    (hRemLo : 3 * (N % 2) + 1 ≤ srcBytes.length - inOff)
    (hRemHi : srcBytes.length - inOff ≤ 3 * (N % 2) + 3) :
    BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
      (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
      23
      [.int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
       .int .w64 (srcPtr + BitVec.ofNat 64 inOff), .int .w64 srcPtr,
       .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 (BitVec.ofNat 64 N),
       .int .w64 carry64, .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4))]
      []
      (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
        (base64StateBytes 0#32 0#32 0#8 statePad) outBs (AsmCore.leBytes64 outlenInit))
      x86SimdBufRawSem := by
  buf_enter; bstep
  rw [(bv64_trunc8_bits N).1]
  by_cases h0 : N % 2 = 0
  · simp only [h0, decide_true, ↓reduceIte]
    exact blk25_ok hSrcLen hOutLen hPad hInv (by omega)
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact blk24_ok hSrcLen hOutLen hPad hInv (by omega) (by omega)

private theorem blk30_ok {pl : LinkPlacement}
    {statePtr srcPtr outPtr outlenPtr : BitVec 64}
    {srcBytes outInit statePad outBs : List (BitVec 8)} {outlenInit : BitVec 64}
    {ab : AllocaId → BitVec 64} {inOff N : Nat} {carry64 : BitVec 64}
    (hSrcLen : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3)
    (hInv : OutInv srcBytes outInit outBs inOff)
    (hRemLo : 3 * (2 + N % 2) + 1 ≤ srcBytes.length - inOff)
    (hRemHi : srcBytes.length - inOff ≤ 3 * (2 + N % 2) + 3) :
    BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
      (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
      30
      [.int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
       .int .w64 (srcPtr + BitVec.ofNat 64 inOff), .int .w64 srcPtr,
       .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 (BitVec.ofNat 64 N),
       .int .w64 carry64, .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4))]
      []
      (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
        (base64StateBytes 0#32 0#32 0#8 statePad) outBs (AsmCore.leBytes64 outlenInit))
      x86SimdBufRawSem := by
  have hMod := hInv.1
  buf_enter; bstep
  enc12_step pl srcBytes hSrcLen hOutLen inOff, hInv, outBs1, hInv1
  enc12_step pl srcBytes hSrcLen hOutLen (inOff + 3), hInv1, outBs2, hInv2
  have hSrcEq := bv64_ptr_add srcPtr inOff 6
  have hOutEq : outPtr + BitVec.ofNat 64 ((inOff / 3) * 4) + 8#64 =
      outPtr + BitVec.ofNat 64 (((inOff + 6) / 3) * 4) := by
    have : ((inOff + 6) / 3) * 4 = (inOff / 3) * 4 + 8 := by omega
    rw [this]; exact bv64_ptr_add outPtr ((inOff / 3) * 4) 8
  simp only [hSrcEq, hOutEq, bne, (bv64_trunc8_bits N).1]
  by_cases h0 : N % 2 = 0
  · simp only [h0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    buf_enter; bstep
    exact blk25_ok hSrcLen hOutLen hPad hInv2 (by omega)
  · simp only [h0, decide_false, Bool.not_false, ↓reduceIte]
    exact blk24_ok hSrcLen hOutLen hPad hInv2 (by omega) (by omega)

private theorem blk22_ok {pl : LinkPlacement}
    {statePtr srcPtr outPtr outlenPtr : BitVec 64}
    {srcBytes outInit statePad outBs : List (BitVec 8)} {outlenInit : BitVec 64}
    {ab : AllocaId → BitVec 64} {inOff N : Nat} {carry64 : BitVec 64}
    (hSrcLen : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3)
    (hInv : OutInv srcBytes outInit outBs inOff)
    (hRemLo : 3 * (N % 4) + 1 ≤ srcBytes.length - inOff)
    (hRemHi : srcBytes.length - inOff ≤ 3 * (N % 4) + 3) :
    BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
      (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
      22
      [.int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
       .int .w64 (srcPtr + BitVec.ofNat 64 inOff), .int .w64 srcPtr,
       .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 (BitVec.ofNat 64 N),
       .int .w64 carry64, .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4))]
      []
      (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
        (base64StateBytes 0#32 0#32 0#8 statePad) outBs (AsmCore.leBytes64 outlenInit))
      x86SimdBufRawSem := by
  buf_enter; bstep
  simp only [bne, (bv64_trunc8_bits N).2.1]
  by_cases h0 : (N / 2) % 2 = 0
  · simp only [h0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact blk23_ok hSrcLen hOutLen hPad hInv (by omega) (by omega)
  · simp only [h0, decide_false, Bool.not_false, ↓reduceIte]
    exact blk30_ok hSrcLen hOutLen hPad hInv (by omega) (by omega)

private theorem blk29_ok {pl : LinkPlacement}
    {statePtr srcPtr outPtr outlenPtr : BitVec 64}
    {srcBytes outInit statePad outBs : List (BitVec 8)} {outlenInit : BitVec 64}
    {ab : AllocaId → BitVec 64} {inOff N : Nat} {carry64 : BitVec 64}
    (hSrcLen : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3)
    (hInv : OutInv srcBytes outInit outBs inOff)
    (hRemLo : 3 * (4 + N % 4) + 1 ≤ srcBytes.length - inOff)
    (hRemHi : srcBytes.length - inOff ≤ 3 * (4 + N % 4) + 3) :
    BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
      (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
      29
      [.int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
       .int .w64 (srcPtr + BitVec.ofNat 64 inOff), .int .w64 srcPtr,
       .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 (BitVec.ofNat 64 N),
       .int .w64 carry64, .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4))]
      []
      (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
        (base64StateBytes 0#32 0#32 0#8 statePad) outBs (AsmCore.leBytes64 outlenInit))
      x86SimdBufRawSem := by
  have hMod := hInv.1
  buf_enter; bstep
  enc12_step pl srcBytes hSrcLen hOutLen inOff, hInv, outBs1, hInv1
  enc12_step pl srcBytes hSrcLen hOutLen (inOff + 3), hInv1, outBs2, hInv2
  enc12_step pl srcBytes hSrcLen hOutLen (inOff + 6), hInv2, outBs3, hInv3
  enc12_step pl srcBytes hSrcLen hOutLen (inOff + 9), hInv3, outBs4, hInv4
  have hSrcEq := bv64_ptr_add srcPtr inOff 12
  have hOutEq : outPtr + BitVec.ofNat 64 ((inOff / 3) * 4) + 16#64 =
      outPtr + BitVec.ofNat 64 (((inOff + 12) / 3) * 4) := by
    have : ((inOff + 12) / 3) * 4 = (inOff / 3) * 4 + 16 := by omega
    rw [this]; exact bv64_ptr_add outPtr ((inOff / 3) * 4) 16
  simp only [hSrcEq, hOutEq, (bv64_trunc8_bits N).2.1]
  by_cases h0 : (N / 2) % 2 = 0
  · simp only [h0, decide_true, ↓reduceIte]
    exact blk23_ok hSrcLen hOutLen hPad hInv4 (by omega) (by omega)
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact blk30_ok hSrcLen hOutLen hPad hInv4 (by omega) (by omega)

private theorem blk21_ok {pl : LinkPlacement}
    {statePtr srcPtr outPtr outlenPtr : BitVec 64}
    {srcBytes outInit statePad outBs : List (BitVec 8)} {outlenInit : BitVec 64}
    {ab : AllocaId → BitVec 64} {inOff N : Nat} {carry64 : BitVec 64}
    (hSrcLen : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3)
    (hInv : OutInv srcBytes outInit outBs inOff)
    (hRemLo : 3 * (N % 8) + 1 ≤ srcBytes.length - inOff)
    (hRemHi : srcBytes.length - inOff ≤ 3 * (N % 8) + 3) :
    BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
      (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
      21
      [.int .w64 outPtr, .int .w64 (srcPtr + BitVec.ofNat 64 inOff), .int .w64 srcPtr,
       .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 (BitVec.ofNat 64 N),
       .int .w64 carry64, .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4)),
       .int .w64 (BitVec.ofNat 64 srcBytes.length)]
      []
      (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
        (base64StateBytes 0#32 0#32 0#8 statePad) outBs (AsmCore.leBytes64 outlenInit))
      x86SimdBufRawSem := by
  buf_enter; bstep
  simp only [bne, (bv64_trunc8_bits N).2.2]
  by_cases h0 : (N / 4) % 2 = 0
  · simp only [h0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact blk22_ok hSrcLen hOutLen hPad hInv (by omega) (by omega)
  · simp only [h0, decide_false, Bool.not_false, ↓reduceIte]
    exact blk29_ok hSrcLen hOutLen hPad hInv (by omega) (by omega)

private theorem blk20_ok {pl : LinkPlacement}
    {statePtr srcPtr outPtr outlenPtr : BitVec 64}
    {srcBytes outInit statePad : List (BitVec 8)} {outlenInit : BitVec 64}
    {ab : AllocaId → BitVec 64} {N : Nat} {carry64 : BitVec 64}
    (hSrcLen : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3)
    (k : Nat) :
    ∀ {inOff : Nat} {outBs : List (BitVec 8)},
      OutInv srcBytes outInit outBs inOff →
      24 * (k + 1) + 3 * (N % 8) + 1 ≤ srcBytes.length - inOff →
      srcBytes.length - inOff ≤ 24 * (k + 1) + 3 * (N % 8) + 3 →
      BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
        (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
        20
        [.int .w64 outPtr, .int .w64 (BitVec.ofNat 64 (k + 1)),
         .int .w64 (srcPtr + BitVec.ofNat 64 inOff), .int .w64 srcPtr,
         .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 (BitVec.ofNat 64 N),
         .int .w64 carry64, .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4)),
         .int .w64 (BitVec.ofNat 64 srcBytes.length)]
        []
        (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
          (base64StateBytes 0#32 0#32 0#8 statePad) outBs (AsmCore.leBytes64 outlenInit))
        x86SimdBufRawSem := by
  induction k with
  | zero =>
      intro inOff outBs hInv hRemLo hRemHi
      have hMod := hInv.1
      buf_enter; bstep
      enc12_step pl srcBytes hSrcLen hOutLen inOff, hInv, outBs1, hInv1
      enc12_step pl srcBytes hSrcLen hOutLen (inOff + 3), hInv1, outBs2, hInv2
      enc12_step pl srcBytes hSrcLen hOutLen (inOff + 6), hInv2, outBs3, hInv3
      enc12_step pl srcBytes hSrcLen hOutLen (inOff + 9), hInv3, outBs4, hInv4
      enc12_step pl srcBytes hSrcLen hOutLen (inOff + 12), hInv4, outBs5, hInv5
      enc12_step pl srcBytes hSrcLen hOutLen (inOff + 15), hInv5, outBs6, hInv6
      enc12_step pl srcBytes hSrcLen hOutLen (inOff + 18), hInv6, outBs7, hInv7
      enc12_step pl srcBytes hSrcLen hOutLen (inOff + 21), hInv7, outBs8, hInv8
      have hSrcEq := bv64_ptr_add srcPtr inOff 24
      have hOutEq : outPtr + BitVec.ofNat 64 ((inOff / 3) * 4) + 32#64 =
          outPtr + BitVec.ofNat 64 (((inOff + 24) / 3) * 4) := by
        have : ((inOff + 24) / 3) * 4 = (inOff / 3) * 4 + 32 := by omega
        rw [this]; exact bv64_ptr_add outPtr ((inOff / 3) * 4) 32
      have hDec0 : (1#64 : BitVec 64) + 0xffffffffffffffff#64 = 0#64 := rfl
      simp only [hSrcEq, hOutEq, hDec0, bne, show ((0#64 : BitVec 64) == 0#64) = true from rfl,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact blk21_ok hSrcLen hOutLen hPad hInv8 (by omega) (by omega)
  | succ k' ih =>
      intro inOff outBs hInv hRemLo hRemHi
      have hMod := hInv.1
      buf_enter; bstep
      enc12_step pl srcBytes hSrcLen hOutLen inOff, hInv, outBs1, hInv1
      enc12_step pl srcBytes hSrcLen hOutLen (inOff + 3), hInv1, outBs2, hInv2
      enc12_step pl srcBytes hSrcLen hOutLen (inOff + 6), hInv2, outBs3, hInv3
      enc12_step pl srcBytes hSrcLen hOutLen (inOff + 9), hInv3, outBs4, hInv4
      enc12_step pl srcBytes hSrcLen hOutLen (inOff + 12), hInv4, outBs5, hInv5
      enc12_step pl srcBytes hSrcLen hOutLen (inOff + 15), hInv5, outBs6, hInv6
      enc12_step pl srcBytes hSrcLen hOutLen (inOff + 18), hInv6, outBs7, hInv7
      enc12_step pl srcBytes hSrcLen hOutLen (inOff + 21), hInv7, outBs8, hInv8
      have hSrcEq := bv64_ptr_add srcPtr inOff 24
      have hOutEq : outPtr + BitVec.ofNat 64 ((inOff / 3) * 4) + 32#64 =
          outPtr + BitVec.ofNat 64 (((inOff + 24) / 3) * 4) := by
        have : ((inOff + 24) / 3) * 4 = (inOff / 3) * 4 + 32 := by omega
        rw [this]; exact bv64_ptr_add outPtr ((inOff / 3) * 4) 32
      have hDec := bv64_add_neg1 (n := k' + 2) (by omega) (by omega)
      have hNe0 : (BitVec.ofNat 64 (k' + 1) == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro hEq
        have := congrArg BitVec.toNat hEq; simp at this; omega
      simp only [hSrcEq, hOutEq, hDec, show k' + 2 - 1 = k' + 1 from rfl, bne, hNe0,
        Bool.not_false, ↓reduceIte]
      exact ih hInv8 (by omega) (by omega)

private theorem bv64_ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp [BitVec.ult, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem blk17_ok {pl : LinkPlacement}
    {statePtr srcPtr outPtr outlenPtr : BitVec 64}
    {srcBytes outInit statePad outBs : List (BitVec 8)} {outlenInit : BitVec 64}
    {ab : AllocaId → BitVec 64} {inOff : Nat} {carry64 : BitVec 64}
    (hSrcLen : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3)
    (hInv : OutInv srcBytes outInit outBs inOff) :
    BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
      (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
      17
      [.int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
       .int .w64 (srcPtr + BitVec.ofNat 64 inOff), .int .w64 srcPtr,
       .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 carry64,
       .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4))]
      []
      (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
        (base64StateBytes 0#32 0#32 0#8 statePad) outBs (AsmCore.leBytes64 outlenInit))
      x86SimdBufRawSem := by
  buf_enter; bstep
  rw [bv64_rem_sub_add srcPtr hInv.2.1,
      bv64_ult_ofNat (a := srcBytes.length - inOff) (b := 4) (by omega) (by omega)]
  by_cases hLt4 : srcBytes.length - inOff < 4
  · simp only [hLt4, decide_true, ↓reduceIte]
    exact blk25_ok hSrcLen hOutLen hPad hInv (by omega)
  · simp only [hLt4, decide_false, Bool.false_eq_true, ↓reduceIte]
    -- BLK 18
    buf_enter; bstep
    have hDec1 := bv64_add_neg1 (n := srcBytes.length - inOff) (by omega) (by omega)
    rw [hDec1, magic_div3_of_lt (x := srcBytes.length - inOff - 1) (by omega),
        bv64_ult_ofNat (a := srcBytes.length - inOff) (b := 25) (by omega) (by omega)]
    by_cases hLt25 : srcBytes.length - inOff < 25
    · simp only [hLt25, decide_true, ↓reduceIte]
      exact blk21_ok hSrcLen hOutLen hPad hInv (N := (srcBytes.length - inOff - 1) / 3)
        (by omega) (by omega)
    · simp only [hLt25, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- BLK 19 -> BLK 20
      buf_enter; bstep
      rw [magic_div24_of_lt (x := srcBytes.length - inOff - 1) (by omega)]
      have hK : (srcBytes.length - inOff - 1) / 24 = ((srcBytes.length - inOff - 1) / 24 - 1) + 1 := by
        omega
      rw [hK]
      exact blk20_ok hSrcLen hOutLen hPad ((srcBytes.length - inOff - 1) / 24 - 1)
        (N := (srcBytes.length - inOff - 1) / 3) hInv (by omega) (by omega)

/-! ## 7. Stage C: AVX2 256-bit SIMD Stage (`BLK 4..7, 11..16, 26..28`) -/

private theorem buf_step_assert
    {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {condVar : VarId} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {m : BufMem} {Q : α → BufMem → Prop}
    (hCond : (envGet env condVar).asBool = true)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest env regs k) Q x86SimdBufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.assert condVar) :: rest) env regs k) Q
      x86SimdBufRawSem :=
  .assert hCond hCont

private theorem bv64_add_neg4 {n : Nat} (hLo : 4 ≤ n) (hHi : n < 2 ^ 64) :
    BitVec.ofNat 64 n + 0xfffffffffffffffc#64 = BitVec.ofNat 64 (n - 4) := by
  have hSub : BitVec.ofNat 64 n = BitVec.ofNat 64 (n - 4) + 4#64 := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [hSub, BitVec.add_assoc, show (4#64 : BitVec 64) + 0xfffffffffffffffc#64 = 0#64 from rfl,
      BitVec.add_zero]

private theorem bv64_shr3_ofNat {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> 3 = BitVec.ofNat 64 (n / 8) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (show n / 8 < 2 ^ 64 by omega)]

private theorem outInv_avx2_main_step {srcBytes outInit outBs : List (BitVec 8)} {inOff : Nat}
    (hInv : OutInv srcBytes outInit outBs inOff)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (h4 : 4 ≤ inOff) (hoff : inOff + 28 ≤ srcBytes.length) :
    OutInv srcBytes outInit
      (updateBytes
        (updateBytes outBs ((inOff / 3) * 4)
          (AsmCore.leBytes128 (encTranslate128 (encReshuffle128 encShufMaskLo4
            (AsmCore.word128OfBytesLE srcBytes (inOff - 4))))))
        ((inOff / 3) * 4 + 16)
          (AsmCore.leBytes128 (encTranslate128 (encReshuffle128 encShufMaskLo0
            (AsmCore.word128OfBytesLE srcBytes (inOff - 4 + 16))))))
      (inOff + 24) :=
  outInv_step_24 hInv hOutLen hoff (avx2_main_bytes_eq h4 hoff)

local macro "avx2_store_step" srcBytes:ident hSrcLen:ident hOutLen:ident
    off:term "," hInv:ident "," outNext:ident "," hInvNext:ident : tactic => `(tactic| (
  have h4_s : 4 ≤ ($off) := by omega
  have h28_s : ($off) + 28 ≤ ($srcBytes).length := by omega
  have hOut32_s := (encode_write_bounds ($hInv).1).2.2.2 h28_s
  rw [← ($hOutLen), ← ($hInv).2.2.1] at hOut32_s
  have hOut64_s := outBs_length_le_pow64 $hSrcLen $hOutLen ($hInv).2.2.1
  buf_store 2
  · first | rw [avx2_lane_eq] | rw [avx2_lane_eq_comm]
    exact write_out_w128 ((($off) / 3) * 4) _ hOut64_s (by omega)
      (by (repeat rw [bv64_ptr_add]); try (first | rfl | (congr 2; omega)))
  rw [mkMem_replace_out]
  bstep
  buf_store 2
  · first | rw [avx2_lane_eq] | rw [avx2_lane_eq_comm]
    exact write_out_w128 ((($off) / 3) * 4 + 16) _
      (by rw [updateBytes_length _ _ _ (by rw [leBytes128_len]; omega)]; exact hOut64_s)
      (by rw [updateBytes_length _ _ _ (by rw [leBytes128_len]; omega)]; omega)
      (by (repeat rw [bv64_ptr_add]); try (first | rfl | (congr 2; omega)))
  rw [mkMem_replace_out]
  bstep
  have $hInvNext := outInv_avx2_main_step $hInv $hOutLen h4_s h28_s
  generalize hOutEq_s : updateBytes (updateBytes _ _ _) _ _ = $outNext at $hInvNext ⊢
  clear hOutEq_s h4_s h28_s hOut32_s hOut64_s
))

private theorem eval_add64_envGet {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {env : List Val} {k : Nat} {a b : BitVec 64}
    (h : envGet env k = .int .w64 a) :
    evalCorePureOp symAddr ab tls (.bin .add .w64) [envGet env k, .int .w64 b] =
      .int .w64 (a + b) := by
  rw [h]; rfl

local macro "avx2_reg_step" srcBytes:ident hSrcLen:ident hOutLen:ident
    off:term "," hInv:ident "," outNext:ident "," hInvNext:ident : tactic => `(tactic| (
  buf_load 1
  · exact read_src_w128 (($off) - 4) $hSrcLen (by omega)
      (by (repeat rw [bv64_ptr_add]); try (first | rfl | (congr 2; omega)))
  bstep
  buf_load 1
  · exact read_src_w128 (($off) - 4 + 16) $hSrcLen (by omega)
      (by (repeat rw [bv64_ptr_add]); try (first | rfl | (congr 2; omega)))
  bstep
  avx2_store_step $srcBytes $hSrcLen $hOutLen ($off), $hInv, $outNext, $hInvNext
))

local macro "avx2_reg_step_hi" srcBase:term "," outBase:term ","
    srcBytes:ident hSrcLen:ident hOutLen:ident
    off:term "," hInv:ident "," outNext:ident "," hInvNext:ident : tactic => `(tactic| (
  rw [eval_add64_envGet (a := $srcBase) rfl]
  buf_load 1
  · exact read_src_w128 (($off) - 4) $hSrcLen (by omega)
      (by (repeat rw [bv64_ptr_add]); try (first | rfl | (congr 2; omega)))
  bstep
  buf_load 1
  · exact read_src_w128 (($off) - 4 + 16) $hSrcLen (by omega)
      (by (repeat rw [bv64_ptr_add]); try (first | rfl | (congr 2; omega)))
  bstep
  rw [eval_add64_envGet (a := $outBase) rfl]
  avx2_store_step $srcBytes $hSrcLen $hOutLen ($off), $hInv, $outNext, $hInvNext
))

private theorem buf_step_condBr_args {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {env : List Val} {regs : RegEnv}
    {m : BufMem} {Q : StepOutcome → BufMem → Prop} {raw : BufRawSem}
    {cVar : VarId} {bT bF : BlockId} {tVars fVars : List VarId}
    {c : Bool} {tArgs fArgs : List Val}
    (hc : (envGet env cVar).asBool = c)
    (ht : envGetList env tVars = tArgs)
    (hf : envGetList env fVars = fArgs)
    (hCont : if c = true then Q (.jump bT tArgs regs) m else Q (.jump bF fArgs regs) m) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls [] env regs fun e r =>
        evalPromotedTerm (.condBr cVar bT tVars bF fVars) e r) Q raw := by
  simp only [evalPromotedOps, evalPromotedTerm, hc, ht, hf]
  split <;> exact BufFuncMReaches.ret (by simpa [*] using hCont)

local macro "avx2_reg_step_hi_last" srcBase:term "," outBase:term ","
    srcBytes:ident hSrcLen:ident hOutLen:ident
    off:term "," hInv:ident "," outNext:ident "," hInvNext:ident : tactic => `(tactic| (
  rw [eval_add64_envGet (a := $srcBase) rfl]
  buf_load 1
  · exact read_src_w128 (($off) - 4) $hSrcLen (by omega)
      (by (repeat rw [bv64_ptr_add]); try (first | rfl | (congr 2; omega)))
  bstep
  buf_load 1
  · exact read_src_w128 (($off) - 4 + 16) $hSrcLen (by omega)
      (by (repeat rw [bv64_ptr_add]); try (first | rfl | (congr 2; omega)))
  bstep
  rw [eval_add64_envGet (a := $outBase) rfl]
  have h4_s : 4 ≤ ($off) := by omega
  have h28_s : ($off) + 28 ≤ ($srcBytes).length := by omega
  have hOut32_s := (encode_write_bounds ($hInv).1).2.2.2 h28_s
  rw [← ($hOutLen), ← ($hInv).2.2.1] at hOut32_s
  have hOut64_s := outBs_length_le_pow64 $hSrcLen $hOutLen ($hInv).2.2.1
  buf_store 2
  · first | rw [avx2_lane_eq] | rw [avx2_lane_eq_comm]
    exact write_out_w128 ((($off) / 3) * 4) _ hOut64_s (by omega)
      (by (repeat rw [bv64_ptr_add]); try (first | rfl | (congr 2; omega)))
  rw [mkMem_replace_out]
  bstep
  buf_store 2
  · first | rw [avx2_lane_eq] | rw [avx2_lane_eq_comm]
    exact write_out_w128 ((($off) / 3) * 4 + 16) _
      (by rw [updateBytes_length _ _ _ (by rw [leBytes128_len]; omega)]; exact hOut64_s)
      (by rw [updateBytes_length _ _ _ (by rw [leBytes128_len]; omega)]; omega)
      (by (repeat rw [bv64_ptr_add]); try (first | rfl | (congr 2; omega)))
  rw [mkMem_replace_out]
  have $hInvNext := outInv_avx2_main_step $hInv $hOutLen h4_s h28_s
  generalize hOutEq_s : updateBytes (updateBytes _ _ _) _ _ = $outNext at $hInvNext ⊢
  clear hOutEq_s h4_s h28_s hOut32_s hOut64_s
))

private theorem blk16_ok {pl : LinkPlacement}
    {statePtr srcPtr outPtr outlenPtr : BitVec 64}
    {srcBytes outInit statePad outBs : List (BitVec 8)} {outlenInit : BitVec 64}
    {ab : AllocaId → BitVec 64} {inOff : Nat} {carry64 : BitVec 64}
    (hSrcLen : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3)
    (hInv : OutInv srcBytes outInit outBs inOff)
    (h4 : 4 ≤ inOff) :
    BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
      (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
      16
      [.int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
       .int .w64 (srcPtr + BitVec.ofNat 64 (inOff - 4)), .int .w64 srcPtr,
       .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 carry64,
       .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4))]
      []
      (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
        (base64StateBytes 0#32 0#32 0#8 statePad) outBs (AsmCore.leBytes64 outlenInit))
      x86SimdBufRawSem := by
  buf_enter; bstep
  have hSrcEq : srcPtr + BitVec.ofNat 64 (inOff - 4) + 4#64 = srcPtr + BitVec.ofNat 64 inOff := by
    rw [bv64_ptr_add, Nat.sub_add_cancel h4]
  rw [hSrcEq]
  exact blk17_ok hSrcLen hOutLen hPad hInv

private theorem blk15_ok {pl : LinkPlacement}
    {statePtr srcPtr outPtr outlenPtr : BitVec 64}
    {srcBytes outInit statePad outBs : List (BitVec 8)} {outlenInit : BitVec 64}
    {ab : AllocaId → BitVec 64} {inOff : Nat} {carry64 : BitVec 64}
    (hSrcLen : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3)
    (hInv : OutInv srcBytes outInit outBs inOff)
    (h4 : 4 ≤ inOff) (h28 : inOff + 28 ≤ srcBytes.length) :
    BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
      (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
      15
      [.int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
       .int .w64 (srcPtr + BitVec.ofNat 64 (inOff - 4)), .int .w64 srcPtr,
       .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 carry64,
       .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4)),
       .v128 encTranslateLut, .v128 encTranslateLut]
      []
      (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
        (base64StateBytes 0#32 0#32 0#8 statePad) outBs (AsmCore.leBytes64 outlenInit))
      x86SimdBufRawSem := by
  have hMod := hInv.1
  buf_enter; bstep
  buf_load 1
  · exact read_src_w128 (inOff - 4) hSrcLen (by omega) rfl
  bstep
  buf_load 1
  · exact read_src_w128 (inOff - 4 + 16) hSrcLen (by omega) (bv64_ptr_add srcPtr (inOff - 4) 16)
  bstep
  buf_load 14
  · exact read_cst32_0 rfl cst32_off1c0_split
  bstep
  buf_load 14
  · exact read_cst32_16 rfl cst32_off1c0_split
  bstep
  buf_load 5
  · exact read_cst32_0 rfl cst32_off40_split
  bstep
  buf_load 5
  · exact read_cst32_16 rfl cst32_off40_split
  bstep
  buf_load 6
  · exact read_cst32_0 rfl cst32_off200_split
  bstep
  buf_load 6
  · exact read_cst32_16 rfl cst32_off200_split
  bstep
  buf_load 7
  · exact read_cst32_0 rfl cst32_off140_split
  bstep
  buf_load 7
  · exact read_cst32_16 rfl cst32_off140_split
  bstep
  buf_load 8
  · exact read_cst32_0 rfl cst32_off120_split
  bstep
  buf_load 8
  · exact read_cst32_16 rfl cst32_off120_split
  bstep
  buf_load 9
  · exact read_cst32_0 rfl cst32_off180_split
  bstep
  buf_load 9
  · exact read_cst32_16 rfl cst32_off180_split
  bstep
  avx2_store_step srcBytes hSrcLen hOutLen inOff, hInv, outBs1, hInv1
  have hSrcEq : srcPtr + BitVec.ofNat 64 (inOff - 4) + 24#64 = srcPtr + BitVec.ofNat 64 (inOff + 24 - 4) := by
    rw [bv64_ptr_add]; congr 2; omega
  have hOutEq : outPtr + BitVec.ofNat 64 ((inOff / 3) * 4) + 32#64 =
      outPtr + BitVec.ofNat 64 (((inOff + 24) / 3) * 4) := by
    rw [bv64_ptr_add]; congr 2; omega
  rw [hSrcEq, hOutEq]
  exact blk16_ok hSrcLen hOutLen hPad hInv1 (by omega)

private theorem blk14_ok {pl : LinkPlacement}
    {statePtr srcPtr outPtr outlenPtr : BitVec 64}
    {srcBytes outInit statePad outBs : List (BitVec 8)} {outlenInit : BitVec 64}
    {ab : AllocaId → BitVec 64} {inOff M' : Nat} {carry64 : BitVec 64}
    (hSrcLen : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3)
    (hInv : OutInv srcBytes outInit outBs inOff)
    (h4 : 4 ≤ inOff) (hRem : inOff + 24 * (M' % 2) + 4 ≤ srcBytes.length) :
    BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
      (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
      14
      [.int .w64 (BitVec.ofNat 64 M'), .int .w64 outPtr,
       .int .w64 (BitVec.ofNat 64 srcBytes.length),
       .int .w64 (srcPtr + BitVec.ofNat 64 (inOff - 4)), .int .w64 srcPtr,
       .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 carry64,
       .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4)),
       .v128 encTranslateLut, .v128 encTranslateLut]
      []
      (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
        (base64StateBytes 0#32 0#32 0#8 statePad) outBs (AsmCore.leBytes64 outlenInit))
      x86SimdBufRawSem := by
  buf_enter; bstep
  rw [(bv64_trunc8_bits M').1]
  by_cases h0 : M' % 2 = 0
  · simp only [h0, decide_true, ↓reduceIte]
    exact blk16_ok hSrcLen hOutLen hPad hInv h4
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact blk15_ok hSrcLen hOutLen hPad hInv h4 (by omega)

private theorem blk27_ok {pl : LinkPlacement}
    {statePtr srcPtr outPtr outlenPtr : BitVec 64}
    {srcBytes outInit statePad outBs : List (BitVec 8)} {outlenInit : BitVec 64}
    {ab : AllocaId → BitVec 64} {inOff M' : Nat} {carry64 : BitVec 64}
    (hAlign1c0 : (pl.atomAddr cst32_off1c0Atom.id &&& 31#64 == 0#64) = true)
    (hSrcLen : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3)
    (hInv : OutInv srcBytes outInit outBs inOff)
    (h4 : 4 ≤ inOff) (hRem : inOff + 24 * (2 + M' % 2) + 4 ≤ srcBytes.length) :
    BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
      (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
      27
      [.int .w64 (BitVec.ofNat 64 M'), .int .w64 outPtr,
       .int .w64 (BitVec.ofNat 64 srcBytes.length),
       .int .w64 (srcPtr + BitVec.ofNat 64 (inOff - 4)), .int .w64 srcPtr,
       .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 carry64,
       .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4)),
       .v128 encTranslateLut, .v128 encTranslateLut]
      []
      (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
        (base64StateBytes 0#32 0#32 0#8 statePad) outBs (AsmCore.leBytes64 outlenInit))
      x86SimdBufRawSem := by
  have hMod := hInv.1
  buf_enter; bstep
  buf_load 1
  · exact read_src_w128 (inOff - 4) hSrcLen (by omega) rfl
  bstep
  buf_load 1
  · exact read_src_w128 (inOff - 4 + 16) hSrcLen (by omega) (bv64_ptr_add srcPtr (inOff - 4) 16)
  bstep
  refine buf_step_assert (by simpa [envGet, avx2EncSymAddr] using hAlign1c0) ?_
  bstep
  buf_load 14
  · exact read_cst32_0 rfl cst32_off1c0_split
  bstep
  buf_load 14
  · exact read_cst32_16 rfl cst32_off1c0_split
  bstep
  buf_load 11
  · exact read_cst4_0 cst4_off8_bytes
  bstep
  buf_load 12
  · exact read_cst4_0 cst4_off0_bytes
  bstep
  buf_load 13
  · exact read_cst4_0 cst4_off4_bytes
  bstep
  buf_load 15
  · exact read_s3_0 pl
  bstep
  buf_load 15
  · exact read_s3_1 pl
  bstep
  simp only [broadcast_encMaskT0, broadcast_encMulHiMask, broadcast_encMaskT2,
    broadcast_encSub51, broadcast_encCmp25]
  avx2_store_step srcBytes hSrcLen hOutLen inOff, hInv, outBs1, hInv1
  avx2_reg_step srcBytes hSrcLen hOutLen (inOff + 24), hInv1, outBs2, hInv2
  have hSrcEq : srcPtr + BitVec.ofNat 64 (inOff - 4) + 48#64 = srcPtr + BitVec.ofNat 64 (inOff + 48 - 4) := by
    rw [bv64_ptr_add]; congr 2; omega
  have hOutEq : outPtr + BitVec.ofNat 64 ((inOff / 3) * 4) + 64#64 =
      outPtr + BitVec.ofNat 64 (((inOff + 48) / 3) * 4) := by
    rw [bv64_ptr_add]; congr 2; omega
  simp only [hSrcEq, hOutEq, bne, (bv64_trunc8_bits M').1]
  by_cases h0 : M' % 2 = 0
  · simp only [h0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    buf_enter; bstep
    exact blk16_ok hSrcLen hOutLen hPad hInv2 (by omega)
  · simp only [h0, decide_false, Bool.not_false, ↓reduceIte]
    exact blk15_ok hSrcLen hOutLen hPad hInv2 (by omega) (by omega)

private theorem blk13_ok {pl : LinkPlacement}
    {statePtr srcPtr outPtr outlenPtr : BitVec 64}
    {srcBytes outInit statePad outBs : List (BitVec 8)} {outlenInit : BitVec 64}
    {ab : AllocaId → BitVec 64} {inOff M' : Nat} {carry64 : BitVec 64}
    (hAlign1c0 : (pl.atomAddr cst32_off1c0Atom.id &&& 31#64 == 0#64) = true)
    (hSrcLen : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3)
    (hInv : OutInv srcBytes outInit outBs inOff)
    (h4 : 4 ≤ inOff) (hRem : inOff + 24 * (M' % 4) + 4 ≤ srcBytes.length) :
    BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
      (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
      13
      [.int .w64 (BitVec.ofNat 64 M'), .int .w64 outPtr,
       .int .w64 (BitVec.ofNat 64 srcBytes.length),
       .int .w64 (srcPtr + BitVec.ofNat 64 (inOff - 4)), .int .w64 srcPtr,
       .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 carry64,
       .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4)),
       .v128 encTranslateLut, .v128 encTranslateLut]
      []
      (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
        (base64StateBytes 0#32 0#32 0#8 statePad) outBs (AsmCore.leBytes64 outlenInit))
      x86SimdBufRawSem := by
  buf_enter; bstep
  simp only [bne, (bv64_trunc8_bits M').2.1]
  by_cases h0 : (M' / 2) % 2 = 0
  · simp only [h0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact blk14_ok hSrcLen hOutLen hPad hInv h4 (by omega)
  · simp only [h0, decide_false, Bool.not_false, ↓reduceIte]
    exact blk27_ok hAlign1c0 hSrcLen hOutLen hPad hInv h4 (by omega)

private theorem blk26_ok {pl : LinkPlacement}
    {statePtr srcPtr outPtr outlenPtr : BitVec 64}
    {srcBytes outInit statePad outBs : List (BitVec 8)} {outlenInit : BitVec 64}
    {ab : AllocaId → BitVec 64} {inOff M' : Nat} {carry64 : BitVec 64}
    (hAlign1c0 : (pl.atomAddr cst32_off1c0Atom.id &&& 31#64 == 0#64) = true)
    (hSrcLen : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3)
    (hInv : OutInv srcBytes outInit outBs inOff)
    (h24 : 24 ≤ inOff) (hRem : inOff + 24 * (4 + M' % 4) + 4 ≤ srcBytes.length) :
    BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
      (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
      26
      [.int .w64 (BitVec.ofNat 64 M'), .int .w64 outPtr,
       .int .w64 (BitVec.ofNat 64 srcBytes.length),
       .int .w64 (srcPtr + BitVec.ofNat 64 (inOff - 4)), .int .w64 srcPtr,
       .int .w64 statePtr, .int .w64 outlenPtr,
       .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4 - 32)),
       .int .w64 carry64, .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4)),
       .v128 encTranslateLut, .v128 encTranslateLut]
      []
      (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
        (base64StateBytes 0#32 0#32 0#8 statePad) outBs (AsmCore.leBytes64 outlenInit))
      x86SimdBufRawSem := by
  have hMod := hInv.1
  buf_enter; bstep
  buf_load 1
  · exact read_src_w128 (inOff - 4) hSrcLen (by omega) rfl
  bstep
  buf_load 1
  · exact read_src_w128 (inOff - 4 + 16) hSrcLen (by omega) (bv64_ptr_add srcPtr (inOff - 4) 16)
  bstep
  refine buf_step_assert (by simpa [envGet, avx2EncSymAddr] using hAlign1c0) ?_
  bstep
  buf_load 14
  · exact read_cst32_0 rfl cst32_off1c0_split
  bstep
  buf_load 14
  · exact read_cst32_16 rfl cst32_off1c0_split
  bstep
  buf_load 11
  · exact read_cst4_0 cst4_off8_bytes
  bstep
  buf_load 12
  · exact read_cst4_0 cst4_off0_bytes
  bstep
  buf_load 13
  · exact read_cst4_0 cst4_off4_bytes
  bstep
  buf_load 15
  · exact read_s3_0 pl
  bstep
  buf_load 15
  · exact read_s3_1 pl
  bstep
  simp only [broadcast_encMaskT0, broadcast_encMulHiMask, broadcast_encMaskT2,
    broadcast_encSub51, broadcast_encCmp25]
  avx2_store_step srcBytes hSrcLen hOutLen inOff, hInv, outBs1, hInv1
  avx2_reg_step srcBytes hSrcLen hOutLen (inOff + 24), hInv1, outBs2, hInv2
  avx2_reg_step srcBytes hSrcLen hOutLen (inOff + 48), hInv2, outBs3, hInv3
  avx2_reg_step srcBytes hSrcLen hOutLen (inOff + 72), hInv3, outBs4, hInv4
  have hSrcEq : srcPtr + BitVec.ofNat 64 (inOff - 4) + 96#64 = srcPtr + BitVec.ofNat 64 (inOff + 96 - 4) := by
    rw [bv64_ptr_add]; congr 2; omega
  have hOutEq : outPtr + BitVec.ofNat 64 ((inOff / 3) * 4 - 32) + 160#64 =
      outPtr + BitVec.ofNat 64 (((inOff + 96) / 3) * 4) := by
    rw [bv64_ptr_add]; congr 2; omega
  simp only [hSrcEq, hOutEq, (bv64_trunc8_bits M').2.1]
  by_cases h0 : (M' / 2) % 2 = 0
  · simp only [h0, decide_true, ↓reduceIte]
    exact blk14_ok hSrcLen hOutLen hPad hInv4 (by omega) (by omega)
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact blk27_ok hAlign1c0 hSrcLen hOutLen hPad hInv4 (by omega) (by omega)

private theorem blk12_ok {pl : LinkPlacement}
    {statePtr srcPtr outPtr outlenPtr : BitVec 64}
    {srcBytes outInit statePad outBs : List (BitVec 8)} {outlenInit : BitVec 64}
    {ab : AllocaId → BitVec 64} {inOff M' : Nat} {carry64 : BitVec 64}
    (hAlign1c0 : (pl.atomAddr cst32_off1c0Atom.id &&& 31#64 == 0#64) = true)
    (hSrcLen : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3)
    (hInv : OutInv srcBytes outInit outBs inOff)
    (h24 : 24 ≤ inOff) (hRem : inOff + 24 * (M' % 8) + 4 ≤ srcBytes.length) :
    BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
      (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
      12
      [.int .w64 (BitVec.ofNat 64 M'), .int .w64 outPtr,
       .int .w64 (srcPtr + BitVec.ofNat 64 (inOff - 4)), .int .w64 srcPtr,
       .int .w64 statePtr, .int .w64 outlenPtr,
       .int .w64 (BitVec.ofNat 64 srcBytes.length),
       .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4 - 32)),
       .int .w64 carry64, .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4)),
       .v128 encTranslateLut, .v128 encTranslateLut]
      []
      (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
        (base64StateBytes 0#32 0#32 0#8 statePad) outBs (AsmCore.leBytes64 outlenInit))
      x86SimdBufRawSem := by
  buf_enter; bstep
  simp only [bne, (bv64_trunc8_bits M').2.2]
  by_cases h0 : (M' / 4) % 2 = 0
  · simp only [h0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact blk13_ok hAlign1c0 hSrcLen hOutLen hPad hInv (by omega) (by omega)
  · simp only [h0, decide_false, Bool.not_false, ↓reduceIte]
    exact blk26_ok hAlign1c0 hSrcLen hOutLen hPad hInv h24 (by omega)

private theorem blk11_ok {pl : LinkPlacement}
    {statePtr srcPtr outPtr outlenPtr : BitVec 64}
    {srcBytes outInit statePad outBs : List (BitVec 8)} {outlenInit : BitVec 64}
    {ab : AllocaId → BitVec 64} {M' : Nat} {carry64 : BitVec 64}
    (hAlign1c0 : (pl.atomAddr cst32_off1c0Atom.id &&& 31#64 == 0#64) = true)
    (hSrcLen : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3)
    (hInv : OutInv srcBytes outInit outBs 24)
    (hRem : 24 + 24 * (M' % 8) + 4 ≤ srcBytes.length) :
    BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
      (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
      11
      [.int .w64 (BitVec.ofNat 64 M'), .int .w64 outPtr,
       .int .w64 (srcPtr + 20#64), .int .w64 srcPtr,
       .int .w64 statePtr, .int .w64 outlenPtr,
       .int .w64 (BitVec.ofNat 64 srcBytes.length), .int .w64 carry64,
       .v128 encTranslateLut, .v128 encTranslateLut]
      []
      (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
        (base64StateBytes 0#32 0#32 0#8 statePad) outBs (AsmCore.leBytes64 outlenInit))
      x86SimdBufRawSem := by
  buf_enter; bstep
  have hArgs :
      [Val.int .w64 (BitVec.ofNat 64 M'), .int .w64 outPtr, .int .w64 (srcPtr + 20#64),
       .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr,
       .int .w64 (BitVec.ofNat 64 srcBytes.length), .int .w64 outPtr,
       .int .w64 carry64, .int .w64 (outPtr + 32#64),
       .v128 encTranslateLut, .v128 encTranslateLut] =
      [Val.int .w64 (BitVec.ofNat 64 M'), .int .w64 outPtr,
       .int .w64 (srcPtr + BitVec.ofNat 64 (24 - 4)), .int .w64 srcPtr,
       .int .w64 statePtr, .int .w64 outlenPtr,
       .int .w64 (BitVec.ofNat 64 srcBytes.length),
       .int .w64 (outPtr + BitVec.ofNat 64 ((24 / 3) * 4 - 32)),
       .int .w64 carry64, .int .w64 (outPtr + BitVec.ofNat 64 ((24 / 3) * 4)),
       .v128 encTranslateLut, .v128 encTranslateLut] := by
    simp
  rw [hArgs]
  exact blk12_ok hAlign1c0 hSrcLen hOutLen hPad hInv (by omega) hRem

private theorem blk7_ok {pl : LinkPlacement}
    {statePtr srcPtr outPtr outlenPtr : BitVec 64}
    {srcBytes outInit statePad outBs : List (BitVec 8)} {outlenInit : BitVec 64}
    {ab : AllocaId → BitVec 64} {inOff M' : Nat} {carry64 : BitVec 64}
    (hAlign1c0 : (pl.atomAddr cst32_off1c0Atom.id &&& 31#64 == 0#64) = true)
    (hSrcLen : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3)
    (hInv : OutInv srcBytes outInit outBs inOff)
    (h24 : 24 ≤ inOff) (hRem : inOff + 24 * (M' % 8) + 4 ≤ srcBytes.length) :
    BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
      (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
      7
      [.int .w64 (BitVec.ofNat 64 M'), .int .w64 outPtr,
       .int .w64 (srcPtr + BitVec.ofNat 64 (inOff - 4)), .int .w64 srcPtr,
       .int .w64 statePtr, .int .w64 outlenPtr,
       .int .w64 (BitVec.ofNat 64 srcBytes.length),
       .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4 - 32)),
       .int .w64 carry64, .v128 encTranslateLut, .v128 encTranslateLut]
      []
      (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
        (base64StateBytes 0#32 0#32 0#8 statePad) outBs (AsmCore.leBytes64 outlenInit))
      x86SimdBufRawSem := by
  have hMod := hInv.1
  buf_enter; bstep
  have hOutEq : outPtr + BitVec.ofNat 64 ((inOff / 3) * 4 - 32) + 32#64 =
      outPtr + BitVec.ofNat 64 ((inOff / 3) * 4) := by
    rw [bv64_ptr_add]; congr 2; omega
  rw [hOutEq]
  exact blk12_ok hAlign1c0 hSrcLen hOutLen hPad hInv h24 hRem

set_option maxHeartbeats 600000 in
set_option maxRecDepth 2048 in
private theorem blk6_ok {pl : LinkPlacement}
    {statePtr srcPtr outPtr outlenPtr : BitVec 64}
    {srcBytes outInit statePad : List (BitVec 8)} {outlenInit : BitVec 64}
    {ab : AllocaId → BitVec 64} {M' : Nat} {carry64 : BitVec 64}
    (hAlign1c0 : (pl.atomAddr cst32_off1c0Atom.id &&& 31#64 == 0#64) = true)
    (hSrcLen : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3)
    (k : Nat) :
    ∀ {inOff : Nat} {outBs : List (BitVec 8)},
      OutInv srcBytes outInit outBs inOff →
      24 ≤ inOff →
      inOff + 24 * (8 * (k + 1) + M' % 8) + 4 ≤ srcBytes.length →
      BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
        (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
        6
        [.int .w64 (BitVec.ofNat 64 M'), .int .w64 outPtr,
         .int .w64 (BitVec.ofNat 64 (k + 1)),
         .int .w64 (srcPtr + BitVec.ofNat 64 (inOff - 4)), .int .w64 srcPtr,
         .int .w64 statePtr, .int .w64 outlenPtr,
         .int .w64 (BitVec.ofNat 64 srcBytes.length),
         .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4 - 32)),
         .int .w64 carry64,
         .v128 encTranslateLut, .v128 encMaskT0, .v128 encMulHiMask, .v128 encMaskT2,
         .v128 encShufMaskLo4, .v128 encSub51, .v128 encCmp25,
         .v128 encTranslateLut, .v128 encMaskT0, .v128 encMulHiMask, .v128 encMaskT2,
         .v128 encShufMaskLo0, .v128 encSub51, .v128 encCmp25]
        []
        (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
          (base64StateBytes 0#32 0#32 0#8 statePad) outBs (AsmCore.leBytes64 outlenInit))
        x86SimdBufRawSem := by
  have hStep : ∀ (m : Nat) {inOff : Nat} {outBs : List (BitVec 8)},
      m < 2 ^ 61 →
      OutInv srcBytes outInit outBs inOff →
      24 ≤ inOff →
      inOff + 24 * 8 + 4 ≤ srcBytes.length →
      (∀ outBs8, OutInv srcBytes outInit outBs8 (inOff + 192) →
        if (BitVec.ofNat 64 m != 0#64) = true then
          BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
            (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
            6
            [.int .w64 (BitVec.ofNat 64 M'), .int .w64 outPtr,
             .int .w64 (BitVec.ofNat 64 m),
             .int .w64 (srcPtr + BitVec.ofNat 64 (inOff + 192 - 4)), .int .w64 srcPtr,
             .int .w64 statePtr, .int .w64 outlenPtr,
             .int .w64 (BitVec.ofNat 64 srcBytes.length),
             .int .w64 (outPtr + BitVec.ofNat 64 (((inOff + 192) / 3) * 4 - 32)),
             .int .w64 carry64,
             .v128 encTranslateLut, .v128 encMaskT0, .v128 encMulHiMask, .v128 encMaskT2,
             .v128 encShufMaskLo4, .v128 encSub51, .v128 encCmp25,
             .v128 encTranslateLut, .v128 encMaskT0, .v128 encMulHiMask, .v128 encMaskT2,
             .v128 encShufMaskLo0, .v128 encSub51, .v128 encCmp25]
            []
            (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
              (base64StateBytes 0#32 0#32 0#8 statePad) outBs8 (AsmCore.leBytes64 outlenInit))
            x86SimdBufRawSem
        else
          BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
            (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
            7
            [.int .w64 (BitVec.ofNat 64 M'), .int .w64 outPtr,
             .int .w64 (srcPtr + BitVec.ofNat 64 (inOff + 192 - 4)), .int .w64 srcPtr,
             .int .w64 statePtr, .int .w64 outlenPtr,
             .int .w64 (BitVec.ofNat 64 srcBytes.length),
             .int .w64 (outPtr + BitVec.ofNat 64 (((inOff + 192) / 3) * 4 - 32)),
             .int .w64 carry64, .v128 encTranslateLut, .v128 encTranslateLut]
            []
            (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
              (base64StateBytes 0#32 0#32 0#8 statePad) outBs8 (AsmCore.leBytes64 outlenInit))
            x86SimdBufRawSem) →
      BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
        (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
        6
        [.int .w64 (BitVec.ofNat 64 M'), .int .w64 outPtr,
         .int .w64 (BitVec.ofNat 64 (m + 1)),
         .int .w64 (srcPtr + BitVec.ofNat 64 (inOff - 4)), .int .w64 srcPtr,
         .int .w64 statePtr, .int .w64 outlenPtr,
         .int .w64 (BitVec.ofNat 64 srcBytes.length),
         .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4 - 32)),
         .int .w64 carry64,
         .v128 encTranslateLut, .v128 encMaskT0, .v128 encMulHiMask, .v128 encMaskT2,
         .v128 encShufMaskLo4, .v128 encSub51, .v128 encCmp25,
         .v128 encTranslateLut, .v128 encMaskT0, .v128 encMulHiMask, .v128 encMaskT2,
         .v128 encShufMaskLo0, .v128 encSub51, .v128 encCmp25]
        []
        (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
          (base64StateBytes 0#32 0#32 0#8 statePad) outBs (AsmCore.leBytes64 outlenInit))
        x86SimdBufRawSem := by
    intro m inOff outBs hm hInv h24 hRem hCont
    have hMod := hInv.1
    buf_enter; bstep
    avx2_reg_step srcBytes hSrcLen hOutLen inOff, hInv, outBs1, hInv1
    avx2_reg_step srcBytes hSrcLen hOutLen (inOff + 24), hInv1, outBs2, hInv2
    avx2_reg_step srcBytes hSrcLen hOutLen (inOff + 48), hInv2, outBs3, hInv3
    avx2_reg_step srcBytes hSrcLen hOutLen (inOff + 72), hInv3, outBs4, hInv4
    avx2_reg_step srcBytes hSrcLen hOutLen (inOff + 96), hInv4, outBs5, hInv5
    avx2_reg_step srcBytes hSrcLen hOutLen (inOff + 120), hInv5, outBs6, hInv6
    avx2_reg_step_hi (srcPtr + BitVec.ofNat 64 (inOff - 4)), (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4 - 32)),
      srcBytes hSrcLen hOutLen (inOff + 144), hInv6, outBs7, hInv7
    avx2_reg_step_hi_last (srcPtr + BitVec.ofNat 64 (inOff - 4)), (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4 - 32)),
      srcBytes hSrcLen hOutLen (inOff + 168), hInv7, outBs8, hInv8
    buf_pure 2
    rw [eval_add64_envGet (a := outPtr + BitVec.ofNat 64 ((inOff / 3) * 4 - 32)) rfl]
    buf_pure 2
    rw [eval_add64_envGet (a := srcPtr + BitVec.ofNat 64 (inOff - 4)) rfl]
    buf_pure 2
    rw [eval_add64_envGet (a := BitVec.ofNat 64 (m + 1)) rfl]
    rw [bv64_add_neg1 (n := m + 1) (by omega) (by omega), show m + 1 - 1 = m from rfl]
    buf_pure 2
    have hSrcEq : srcPtr + BitVec.ofNat 64 (inOff - 4) + 192#64 = srcPtr + BitVec.ofNat 64 (inOff + 192 - 4) := by
      rw [bv64_ptr_add]; congr 2; omega
    have hOutEq : outPtr + BitVec.ofNat 64 ((inOff / 3) * 4 - 32) + 256#64 =
        outPtr + BitVec.ofNat 64 (((inOff + 192) / 3) * 4 - 32) := by
      rw [bv64_ptr_add]; congr 2; omega
    have hInv8' : OutInv srcBytes outInit outBs8 (inOff + 192) := by
      rwa [show inOff + 24 + 24 + 24 + 24 + 24 + 24 + 24 + 24 = inOff + 192 by omega] at hInv8
    refine buf_step_condBr_args (c := (BitVec.ofNat 64 m != 0#64))
      (tArgs :=
        [.int .w64 (BitVec.ofNat 64 M'), .int .w64 outPtr,
         .int .w64 (BitVec.ofNat 64 m),
         .int .w64 (srcPtr + BitVec.ofNat 64 (inOff - 4) + 192#64), .int .w64 srcPtr,
         .int .w64 statePtr, .int .w64 outlenPtr,
         .int .w64 (BitVec.ofNat 64 srcBytes.length),
         .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4 - 32) + 256#64),
         .int .w64 carry64,
         .v128 encTranslateLut, .v128 encMaskT0, .v128 encMulHiMask, .v128 encMaskT2,
         .v128 encShufMaskLo4, .v128 encSub51, .v128 encCmp25,
         .v128 encTranslateLut, .v128 encMaskT0, .v128 encMulHiMask, .v128 encMaskT2,
         .v128 encShufMaskLo0, .v128 encSub51, .v128 encCmp25])
      (fArgs :=
        [.int .w64 (BitVec.ofNat 64 M'), .int .w64 outPtr,
         .int .w64 (srcPtr + BitVec.ofNat 64 (inOff - 4) + 192#64), .int .w64 srcPtr,
         .int .w64 statePtr, .int .w64 outlenPtr,
         .int .w64 (BitVec.ofNat 64 srcBytes.length),
         .int .w64 (outPtr + BitVec.ofNat 64 ((inOff / 3) * 4 - 32) + 256#64),
         .int .w64 carry64,
         .v128 encTranslateLut, .v128 encTranslateLut])
      rfl rfl rfl ?_
    dsimp only []
    rw [hSrcEq, hOutEq]
    exact hCont outBs8 hInv8'
  induction k with
  | zero =>
      intro inOff outBs hInv h24 hRem
      refine hStep 0 (by omega) hInv h24 (by omega) fun outBs8 hInv8 => ?_
      simp only [show (BitVec.ofNat 64 0 != 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      exact blk7_ok hAlign1c0 hSrcLen hOutLen hPad hInv8 (by omega) (by omega)
  | succ k' ih =>
      intro inOff outBs hInv h24 hRem
      refine hStep (k' + 1) (by omega) hInv h24 (by omega) fun outBs8 hInv8 => ?_
      have hNe0 : (BitVec.ofNat 64 (k' + 1) == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro hEq
        have := congrArg BitVec.toNat hEq; simp at this; omega
      simp only [bne, hNe0, Bool.not_false, ↓reduceIte]
      exact ih hInv8 (by omega) (by omega)

private theorem blk5_ok {pl : LinkPlacement}
    {statePtr srcPtr outPtr outlenPtr : BitVec 64}
    {srcBytes outInit statePad outBs : List (BitVec 8)} {outlenInit : BitVec 64}
    {ab : AllocaId → BitVec 64} {M' : Nat} {carry64 : BitVec 64}
    (hAlign1c0 : (pl.atomAddr cst32_off1c0Atom.id &&& 31#64 == 0#64) = true)
    (hSrcLen : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3)
    (hInv : OutInv srcBytes outInit outBs 24)
    (hGe8 : 8 ≤ M') (hRem : 24 + 24 * M' + 4 ≤ srcBytes.length) :
    BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
      (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
      5
      [.int .w64 (BitVec.ofNat 64 M'), .int .w64 outPtr,
       .int .w64 (BitVec.ofNat 64 (M' / 8)),
       .int .w64 (srcPtr + 20#64), .int .w64 srcPtr,
       .int .w64 statePtr, .int .w64 outlenPtr,
       .int .w64 (BitVec.ofNat 64 srcBytes.length), .int .w64 carry64,
       .v128 encTranslateLut, .v128 encTranslateLut]
      []
      (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
        (base64StateBytes 0#32 0#32 0#8 statePad) outBs (AsmCore.leBytes64 outlenInit))
      x86SimdBufRawSem := by
  buf_enter; bstep
  buf_load 11
  · exact read_cst4_0 cst4_off8_bytes
  bstep
  buf_load 12
  · exact read_cst4_0 cst4_off0_bytes
  bstep
  buf_load 13
  · exact read_cst4_0 cst4_off4_bytes
  bstep
  refine buf_step_assert (by simpa [envGet, avx2EncSymAddr] using hAlign1c0) ?_
  bstep
  buf_load 14
  · exact read_cst32_0 rfl cst32_off1c0_split
  bstep
  buf_load 14
  · exact read_cst32_16 rfl cst32_off1c0_split
  bstep
  buf_load 15
  · exact read_s3_0 pl
  bstep
  buf_load 15
  · exact read_s3_1 pl
  bstep
  simp only [broadcast_encMaskT0, broadcast_encMulHiMask, broadcast_encMaskT2,
    broadcast_encSub51, broadcast_encCmp25]
  have hK : M' / 8 = (M' / 8 - 1) + 1 := by omega
  have hArgs :
      [Val.int .w64 (BitVec.ofNat 64 M'), .int .w64 outPtr,
       .int .w64 (BitVec.ofNat 64 (M' / 8)), .int .w64 (srcPtr + 20#64),
       .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr,
       .int .w64 (BitVec.ofNat 64 srcBytes.length), .int .w64 outPtr, .int .w64 carry64,
       .v128 encTranslateLut, .v128 encMaskT0, .v128 encMulHiMask, .v128 encMaskT2,
       .v128 encShufMaskLo4, .v128 encSub51, .v128 encCmp25,
       .v128 encTranslateLut, .v128 encMaskT0, .v128 encMulHiMask, .v128 encMaskT2,
       .v128 encShufMaskLo0, .v128 encSub51, .v128 encCmp25] =
      [Val.int .w64 (BitVec.ofNat 64 M'), .int .w64 outPtr,
       .int .w64 (BitVec.ofNat 64 ((M' / 8 - 1) + 1)),
       .int .w64 (srcPtr + BitVec.ofNat 64 (24 - 4)),
       .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr,
       .int .w64 (BitVec.ofNat 64 srcBytes.length),
       .int .w64 (outPtr + BitVec.ofNat 64 ((24 / 3) * 4 - 32)), .int .w64 carry64,
       .v128 encTranslateLut, .v128 encMaskT0, .v128 encMulHiMask, .v128 encMaskT2,
       .v128 encShufMaskLo4, .v128 encSub51, .v128 encCmp25,
       .v128 encTranslateLut, .v128 encMaskT0, .v128 encMulHiMask, .v128 encMaskT2,
       .v128 encShufMaskLo0, .v128 encSub51, .v128 encCmp25] := by
    rw [← hK]; simp
  rw [hArgs]
  exact blk6_ok (M' := M') hAlign1c0 hSrcLen hOutLen hPad (M' / 8 - 1) hInv (by omega) (by omega)

private theorem blk4_ok {pl : LinkPlacement}
    {statePtr srcPtr outPtr outlenPtr : BitVec 64}
    {srcBytes outInit statePad : List (BitVec 8)} {outlenInit : BitVec 64}
    {ab : AllocaId → BitVec 64} {carry64 : BitVec 64}
    (hAlign1c0 : (pl.atomAddr cst32_off1c0Atom.id &&& 31#64 == 0#64) = true)
    (hAlign220 : (pl.atomAddr cst32_off220Atom.id &&& 31#64 == 0#64) = true)
    (hSrcLen : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3)
    (h32 : 32 ≤ srcBytes.length) :
    BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
      (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
      4
      [.int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
       .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 carry64]
      []
      (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
        (base64StateBytes 0#32 0#32 0#8 statePad) outInit (AsmCore.leBytes64 outlenInit))
      x86SimdBufRawSem := by
  have hInv0 : OutInv srcBytes outInit outInit 0 := ⟨by omega, by omega, rfl, by simp [Base64.encode]⟩
  have hOut32 : 32 ≤ outInit.length := by
    rw [hOutLen]; exact (encode_write_bounds (by omega : 0 % 3 = 0)).2.2.2 (by omega)
  have hOut64 := outBs_length_le_pow64 hSrcLen hOutLen rfl
  buf_enter; bstep
  buf_load 1
  · exact read_src_w128 0 hSrcLen (by omega) (by simp)
  bstep
  buf_load 1
  · exact read_src_w128 16 hSrcLen (by omega) rfl
  bstep
  buf_load 4
  · exact read_cst32_0 rfl cst32_off160_split
  bstep
  buf_load 4
  · exact read_cst32_16 rfl cst32_off160_split
  bstep
  buf_load 5
  · exact read_cst32_0 rfl cst32_off40_split
  bstep
  buf_load 5
  · exact read_cst32_16 rfl cst32_off40_split
  bstep
  buf_load 6
  · exact read_cst32_0 rfl cst32_off200_split
  bstep
  buf_load 6
  · exact read_cst32_16 rfl cst32_off200_split
  bstep
  buf_load 7
  · exact read_cst32_0 rfl cst32_off140_split
  bstep
  buf_load 7
  · exact read_cst32_16 rfl cst32_off140_split
  bstep
  buf_load 8
  · exact read_cst32_0 rfl cst32_off120_split
  bstep
  buf_load 8
  · exact read_cst32_16 rfl cst32_off120_split
  bstep
  buf_load 9
  · exact read_cst32_0 rfl cst32_off180_split
  bstep
  buf_load 9
  · exact read_cst32_16 rfl cst32_off180_split
  bstep
  refine buf_step_assert (by simpa [envGet, avx2EncSymAddr] using hAlign220) ?_
  bstep
  buf_load 10
  · exact read_cst32_0 rfl cst32_off220_split
  bstep
  buf_load 10
  · exact read_cst32_16 rfl cst32_off220_split
  bstep
  buf_store 2
  · rw [avx2_lane_eq]
    exact write_out_w128 0 _ hOut64 (by omega) (by simp)
  rw [mkMem_replace_out]
  bstep
  buf_store 2
  · rw [avx2_lane_eq]
    exact write_out_w128 16 _
      (by rw [updateBytes_length _ _ _ (by rw [leBytes128_len]; omega)]; exact hOut64)
      (by rw [updateBytes_length _ _ _ (by rw [leBytes128_len]; omega)]; omega)
      rfl
  rw [mkMem_replace_out]
  bstep
  have hInv1 : OutInv srcBytes outInit
      (updateBytes
        (updateBytes outInit 0
          (AsmCore.leBytes128 (encTranslate128 (encReshuffle128 encShufMaskLo0
            ((vpermq256 (AsmCore.word128OfBytesLE srcBytes 16 ++ AsmCore.word128OfBytesLE srcBytes 0)
              0x94#8).extractLsb' 0 128)))))
        16
          (AsmCore.leBytes128 (encTranslate128 (encReshuffle128 encShufMaskLo4
            ((vpermq256 (AsmCore.word128OfBytesLE srcBytes 16 ++ AsmCore.word128OfBytesLE srcBytes 0)
              0x94#8).extractLsb' 128 128)))))
      24 := by
    have hEq := avx2_first_bytes_eq h32
    dsimp only at hEq
    exact outInv_step_24 hInv0 hOutLen (by omega) (by simpa [List.drop_zero] using hEq)
  have hTrunc94 : (148#64 : BitVec 64).truncate 8 = 0x94#8 := rfl
  simp only [hTrunc94]
  generalize hOutEq : updateBytes (updateBytes outInit 0 _) 16 _ = outBs1 at hInv1 ⊢
  clear hOutEq
  have hMge1 : 1 ≤ (srcBytes.length - 4) / 24 := by omega
  have hSub4 := bv64_add_neg4 (n := srcBytes.length) (by omega) (by omega)
  have hDiv := magic_div24_of_lt (x := srcBytes.length - 4) (by omega)
  have hDec1 := bv64_add_neg1 (n := (srcBytes.length - 4) / 24) hMge1 (by omega)
  have hShr3 := bv64_shr3_ofNat (n := (srcBytes.length - 4) / 24 - 1) (by omega)
  rw [hSub4, hDiv, hDec1, hShr3]
  by_cases hLt8 : (srcBytes.length - 4) / 24 - 1 < 8
  · have hDiv0 : ((srcBytes.length - 4) / 24 - 1) / 8 = 0 := by omega
    simp only [hDiv0, show ((0#64 : BitVec 64) == 0#64) = true from rfl, ↓reduceIte]
    exact blk11_ok hAlign1c0 hSrcLen hOutLen hPad hInv1 (by omega)
  · have hNe0 : (BitVec.ofNat 64 (((srcBytes.length - 4) / 24 - 1) / 8) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro hEq
      have := congrArg BitVec.toNat hEq; simp at this; omega
    simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
    exact blk5_ok hAlign1c0 hSrcLen hOutLen hPad hInv1 (by omega) (by omega)

/-! ## 8. Stage D: Prologue (`BLK 0..3`) & Top-Level `FnSpecAt` Export -/

private theorem blk0_ok {pl : LinkPlacement}
    {statePtr srcPtr outPtr outlenPtr : BitVec 64}
    {srcBytes outInit statePad : List (BitVec 8)} {outlenInit : BitVec 64}
    {ab : AllocaId → BitVec 64} (arg5 : Val)
    (hAlign1c0 : (pl.atomAddr cst32_off1c0Atom.id &&& 31#64 == 0#64) = true)
    (hAlign220 : (pl.atomAddr cst32_off220Atom.id &&& 31#64 == 0#64) = true)
    (hSrcLen : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = Base64.encodedLen srcBytes.length)
    (hPad : statePad.length = 3) :
    BufReaches avx2EncPfn (avx2EncSymAddr pl) ab 0#64
      (FinalStop pl statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad)
      0
      [.int .w64 statePtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
       .int .w64 outPtr, .int .w64 outlenPtr, arg5]
      []
      (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
        (base64StateBytes 0#32 0#32 0#8 statePad) outInit (AsmCore.leBytes64 outlenInit))
      x86SimdBufRawSem := by
  buf_enter; bstep
  buf_load 0
  · exact read_state_bytes0 statePtr hPad
  bstep
  buf_load 0
  · exact read_state_carry0 statePtr hPad
  bstep
  -- BLK 0: 0 == 2 is false -> BLK 1
  simp only [Bool.false_eq_true, ↓reduceIte]
  buf_enter; bstep
  -- BLK 1: 0 == 1 is false -> BLK 2
  simp only [Bool.false_eq_true, ↓reduceIte]
  buf_enter; bstep
  -- BLK 2: 0 &&& 0 != 0 is false -> BLK 3
  simp only [Bool.false_eq_true, ↓reduceIte]
  buf_enter; bstep
  -- BLK 3: srclen < 32 -> BLK 17 else BLK 4
  rw [bv64_ult_ofNat (a := srcBytes.length) (b := 32) (by omega) (by omega)]
  by_cases hLt32 : srcBytes.length < 32
  · simp only [hLt32, decide_true, ↓reduceIte]
    have hInv0 : OutInv srcBytes outInit outInit 0 := ⟨by omega, by omega, rfl, by simp [Base64.encode]⟩
    have hArgs :
        [Val.int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
         .int .w64 srcPtr, .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr,
         .int .w64 0#64, .int .w64 outPtr] =
        [Val.int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
         .int .w64 (srcPtr + BitVec.ofNat 64 0), .int .w64 srcPtr, .int .w64 statePtr,
         .int .w64 outlenPtr, .int .w64 0#64,
         .int .w64 (outPtr + BitVec.ofNat 64 ((0 / 3) * 4))] := by
      simp
    rw [hArgs]
    exact blk17_ok hSrcLen hOutLen hPad hInv0
  · simp only [hLt32, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact blk4_ok hAlign1c0 hAlign220 hSrcLen hOutLen hPad (by omega)

private theorem roData_align32 {atom : X86.ObjLink.ObjDataAtom} {pl : LinkPlacement}
    (hAlign : atom.align = 32) :
    RODataAtomLoaded atom pl ⊢ ⌜(pl.atomAddr atom.id &&& 31#64 == 0#64) = true⌝ := by
  refine X86.Entails.trans (roDataAtomLoaded_bounds atom pl)
    (X86.pure_elim fun hBnd => X86.pure_intro ?_)
  have hMod : (pl.atomAddr atom.id).toNat % 32 = 0 := by simpa [hAlign] using hBnd.1
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 31 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 0 < 2 ^ 64 by omega),
      show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact hMod

private theorem pers_dup_extract {ctx P Q : X86.SepProp} [X86.SepPersistent ctx]
    (h : ctx ⊢ Q) : (ctx ∗ P) ⊢ (Q ∗ (ctx ∗ P)) := by
  have hDup : ctx ⊢ (ctx ∗ ctx) := X86.Entails.of_eq (X86.pers_dup ctx)
  exact X86.Entails.trans (X86.sepConj_mono_left P hDup)
    (X86.Entails.trans (by sep_perm : ((ctx ∗ ctx) ∗ P) ⊢ (ctx ∗ (ctx ∗ P)))
      (X86.sepConj_mono_left (ctx ∗ P) h))

private def mkMemTail (pl : LinkPlacement) : BufMem :=
  [ .init (pl.atomAddr cst32_off160Atom.id) .discarded cst32_off160Atom.bytes,
    .init (pl.atomAddr cst32_off40Atom.id) .discarded cst32_off40Atom.bytes,
    .init (pl.atomAddr cst32_off200Atom.id) .discarded cst32_off200Atom.bytes,
    .init (pl.atomAddr cst32_off140Atom.id) .discarded cst32_off140Atom.bytes,
    .init (pl.atomAddr cst32_off120Atom.id) .discarded cst32_off120Atom.bytes,
    .init (pl.atomAddr cst32_off180Atom.id) .discarded cst32_off180Atom.bytes,
    .init (pl.atomAddr cst32_off220Atom.id) .discarded cst32_off220Atom.bytes,
    .init (pl.atomAddr cst4_off8Atom.id) .discarded cst4_off8Atom.bytes,
    .init (pl.atomAddr cst4_off0Atom.id) .discarded cst4_off0Atom.bytes,
    .init (pl.atomAddr cst4_off4Atom.id) .discarded cst4_off4Atom.bytes,
    .init (pl.atomAddr cst32_off1c0Atom.id) .discarded cst32_off1c0Atom.bytes,
    .init (pl.atomAddr avx2_rodata_s3Atom.id) .discarded avx2_rodata_s3Atom.bytes,
    .init (pl.atomAddr base64_table_enc_12bitAtom.id) .discarded base64_table_enc_12bitAtom.bytes,
    .init (pl.atomAddr base64_table_enc_6bitAtom.id) .discarded base64_table_enc_6bitAtom.bytes ]

private theorem interpBufMem_mkMem (pl : LinkPlacement)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes stateBs outBs outlenBs : List (BitVec 8)) :
    interpBufMem x86V4Arch.logic
      (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes stateBs outBs outlenBs) =
    (X86.ptsTo statePtr .full stateBs ∗ X86.ptsTo srcPtr .discarded srcBytes ∗
     X86.ptsTo outPtr .full outBs ∗ X86.ptsTo outlenPtr .full outlenBs ∗
     interpBufMem x86V4Arch.logic (mkMemTail pl)) := rfl

private theorem pers_extract_tail {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    (hCst32_40 : ctx ⊢ RODataAtomLoaded cst32_off40Atom pl)
    (hCst32_120 : ctx ⊢ RODataAtomLoaded cst32_off120Atom pl)
    (hCst32_140 : ctx ⊢ RODataAtomLoaded cst32_off140Atom pl)
    (hCst32_160 : ctx ⊢ RODataAtomLoaded cst32_off160Atom pl)
    (hCst32_180 : ctx ⊢ RODataAtomLoaded cst32_off180Atom pl)
    (hCst32_1c0 : ctx ⊢ RODataAtomLoaded cst32_off1c0Atom pl)
    (hCst32_200 : ctx ⊢ RODataAtomLoaded cst32_off200Atom pl)
    (hCst32_220 : ctx ⊢ RODataAtomLoaded cst32_off220Atom pl)
    (hCst4_0 : ctx ⊢ RODataAtomLoaded cst4_off0Atom pl)
    (hCst4_4 : ctx ⊢ RODataAtomLoaded cst4_off4Atom pl)
    (hCst4_8 : ctx ⊢ RODataAtomLoaded cst4_off8Atom pl)
    (hRoS3 : ctx ⊢ RODataAtomLoaded avx2_rodata_s3Atom pl)
    (hTab12 : ctx ⊢ RODataAtomLoaded base64_table_enc_12bitAtom pl)
    (hTab6 : ctx ⊢ RODataAtomLoaded base64_table_enc_6bitAtom pl) :
    ctx ⊢
      (⌜(pl.atomAddr cst32_off1c0Atom.id &&& 31#64 == 0#64) = true⌝ ∗
       ⌜(pl.atomAddr cst32_off220Atom.id &&& 31#64 == 0#64) = true⌝ ∗
       interpBufMem x86V4Arch.logic (mkMemTail pl)) := by
  have step : ∀ {Q R : X86.SepProp}, (ctx ⊢ Q) → (ctx ⊢ R) → ctx ⊢ (Q ∗ R) := fun hQ hR =>
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono hQ hR)
  refine step (X86.Entails.trans hCst32_1c0 (roData_align32 rfl)) ?_
  refine step (X86.Entails.trans hCst32_220 (roData_align32 rfl)) ?_
  dsimp only [mkMemTail, interpBufMem, interpBufCell, x86V4Arch]
  refine step (X86.Entails.trans hCst32_160 (roDataAtomLoaded_noRelocs rfl rfl)) ?_
  refine step (X86.Entails.trans hCst32_40 (roDataAtomLoaded_noRelocs rfl rfl)) ?_
  refine step (X86.Entails.trans hCst32_200 (roDataAtomLoaded_noRelocs rfl rfl)) ?_
  refine step (X86.Entails.trans hCst32_140 (roDataAtomLoaded_noRelocs rfl rfl)) ?_
  refine step (X86.Entails.trans hCst32_120 (roDataAtomLoaded_noRelocs rfl rfl)) ?_
  refine step (X86.Entails.trans hCst32_180 (roDataAtomLoaded_noRelocs rfl rfl)) ?_
  refine step (X86.Entails.trans hCst32_220 (roDataAtomLoaded_noRelocs rfl rfl)) ?_
  refine step (X86.Entails.trans hCst4_8 (roDataAtomLoaded_noRelocs rfl rfl)) ?_
  refine step (X86.Entails.trans hCst4_0 (roDataAtomLoaded_noRelocs rfl rfl)) ?_
  refine step (X86.Entails.trans hCst4_4 (roDataAtomLoaded_noRelocs rfl rfl)) ?_
  refine step (X86.Entails.trans hCst32_1c0 (roDataAtomLoaded_noRelocs rfl rfl)) ?_
  refine step (X86.Entails.trans hRoS3 (roDataAtomLoaded_noRelocs rfl rfl)) ?_
  refine step (X86.Entails.trans hTab12 (base64_table_enc_12bit_ptsTo pl)) ?_
  refine step (X86.Entails.trans hTab6 (base64_table_enc_6bit_ptsTo pl)) ?_
  exact X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_emp ctx).symm) (X86.sepConj_elim_right _ _)

private instance instBufRawSoundProgArch (runCfg : X86.RunCfg) (pl : LinkPlacement)
    (ctx : X86.SepProp) [X86.SepPersistent ctx] (c : X86.CpuProfile) :
    BufRawSound x86SimdBufRawSem
      (progArch x86V4Arch .erased avx2EncProg (avx2EncEnv pl ctx c).toV4
        (avx2EncEnv pl ctx c).callCfg (fun o _ => runCfg.onExit o))
      (avx2EncEnv pl ctx c).callCfg where
  rawTable_ok := instBufRawSoundX86Simd.rawTable_ok
  rawRel_ok := instBufRawSoundX86Simd.rawRel_ok

/-- End-to-end machine-checked specification of `base64_stream_encode_avx2` over arbitrary
    `pl : LinkPlacement` whenever `c.avx2Enabled = true`. -/
public theorem base64_stream_encode_avx2_fnSpecAt
    {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (c : X86.CpuProfile)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes outInit statePad : List (BitVec 8)) (outlenInit : BitVec 64)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hc : c.avx2Enabled = true)
    (hCode : ctx ⊢ CodeAtomLoaded base64_stream_encode_avx2Atom pl)
    (hCst32_40 : ctx ⊢ RODataAtomLoaded cst32_off40Atom pl)
    (hCst32_120 : ctx ⊢ RODataAtomLoaded cst32_off120Atom pl)
    (hCst32_140 : ctx ⊢ RODataAtomLoaded cst32_off140Atom pl)
    (hCst32_160 : ctx ⊢ RODataAtomLoaded cst32_off160Atom pl)
    (hCst32_180 : ctx ⊢ RODataAtomLoaded cst32_off180Atom pl)
    (hCst32_1c0 : ctx ⊢ RODataAtomLoaded cst32_off1c0Atom pl)
    (hCst32_200 : ctx ⊢ RODataAtomLoaded cst32_off200Atom pl)
    (hCst32_220 : ctx ⊢ RODataAtomLoaded cst32_off220Atom pl)
    (hCst4_0 : ctx ⊢ RODataAtomLoaded cst4_off0Atom pl)
    (hCst4_4 : ctx ⊢ RODataAtomLoaded cst4_off4Atom pl)
    (hCst4_8 : ctx ⊢ RODataAtomLoaded cst4_off8Atom pl)
    (hRoS3 : ctx ⊢ RODataAtomLoaded avx2_rodata_s3Atom pl)
    (hTab12 : ctx ⊢ RODataAtomLoaded base64_table_enc_12bitAtom pl)
    (hTab6 : ctx ⊢ RODataAtomLoaded base64_table_enc_6bitAtom pl)
    (hSym12 : pl.symAddr "base64_table_enc_12bit" = pl.atomAddr base64_table_enc_12bitAtom.id)
    (hSym6 : pl.symAddr "base64_table_enc_6bit" = pl.atomAddr base64_table_enc_6bitAtom.id) :
    FnSpecAt runCfg (pl.atomAddr base64_stream_encode_avx2Atom.id) ctx
      (streamEncodeFnSpec c statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad outlenInit) := by
  let env := avx2EncEnv pl ctx c
  have hLinked : X86ProgLinked runCfg .erased avx2EncProg env :=
    avx2Enc_progLinked hNoExt hc hCode hSym12 hSym6
  have hTail : ctx ⊢
      (⌜(pl.atomAddr cst32_off1c0Atom.id &&& 31#64 == 0#64) = true⌝ ∗
       ⌜(pl.atomAddr cst32_off220Atom.id &&& 31#64 == 0#64) = true⌝ ∗
       interpBufMem x86V4Arch.logic (mkMemTail pl)) :=
    pers_extract_tail hCst32_40 hCst32_120 hCst32_140 hCst32_160 hCst32_180 hCst32_1c0
      hCst32_200 hCst32_220 hCst4_0 hCst4_4 hCst4_8 hRoS3 hTab12 hTab6
  let baseSpec :=
    (streamEncodeFnSpec c statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad outlenInit).spec
  let spec6 : V4CallSpec X86.SepProp :=
    { cc := ccSysv6
      pre := fun args => ⌜args.length = 6⌝ ∗ baseSpec.pre args
      post := baseSpec.post }
  have hFn6 : FnSpecAt runCfg (env.symAddr 0) env.ctx (env.mkFnSpec .erased 0 base64Sysv6CC spec6) := by
    refine fnSpec_of_wpProgCall_ctx hLinked
      (show env.callConvs.lookup ccSysv6 = some base64Sysv6CC from rfl) fun args => ?_
    refine wpProgCall_enter (A := x86V4Arch)
      (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    dsimp only [spec6, baseSpec, streamEncodeFnSpec, env, avx2EncEnv]
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_emp _)) ?_
    refine X86.Entails.trans (by sep_perm :
      ((ctx ∗ X86.cpuOwn c) ∗ (⌜args.length = 6⌝ ∗
        (⌜args.take 5 =
            [.int .w64 statePtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
             .int .w64 outPtr, .int .w64 outlenPtr] ∧
          srcBytes.length < 2 ^ 61 ∧
          outInit.length = Base64.encodedLen srcBytes.length ∧
          statePad.length = 3⌝ ∗
         X86.cpuOwn c ∗
         X86.ptsTo statePtr .full (base64StateBytes 0#32 0#32 0#8 statePad) ∗
         X86.ptsTo srcPtr .discarded srcBytes ∗
         X86.ptsTo outPtr .full outInit ∗
         X86.ptsTo outlenPtr .full (AsmCore.leBytes64 outlenInit)))) ⊢
      (⌜args.length = 6⌝ ∗
       ⌜args.take 5 =
          [.int .w64 statePtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
           .int .w64 outPtr, .int .w64 outlenPtr] ∧
        srcBytes.length < 2 ^ 61 ∧
        outInit.length = Base64.encodedLen srcBytes.length ∧
        statePad.length = 3⌝ ∗
       ctx ∗ X86.cpuOwn c ∗
       X86.ptsTo statePtr .full (base64StateBytes 0#32 0#32 0#8 statePad) ∗
       X86.ptsTo srcPtr .discarded srcBytes ∗
       X86.ptsTo outPtr .full outInit ∗
       X86.ptsTo outlenPtr .full (AsmCore.leBytes64 outlenInit))) ?_
    refine X86.pure_sepConj_elim_left fun hArgsLen => ?_
    refine X86.pure_sepConj_elim_left fun ⟨hArgs5, hSrcLen, hOutLen, hPad⟩ => ?_
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;>
      simp at hArgsLen
    simp only [List.take] at hArgs5
    injection hArgs5 with ha0 hrest1; subst ha0
    injection hrest1 with ha1 hrest2; subst ha1
    injection hrest2 with ha2 hrest3; subst ha2
    injection hrest3 with ha3 hrest4; subst ha3
    injection hrest4 with ha4 _; subst ha4
    refine X86.Entails.trans (X86.sepConj_mono_left _ hTail) ?_
    refine X86.Entails.trans (?_ :
      ((⌜(pl.atomAddr cst32_off1c0Atom.id &&& 31#64 == 0#64) = true⌝ ∗
        ⌜(pl.atomAddr cst32_off220Atom.id &&& 31#64 == 0#64) = true⌝ ∗
        interpBufMem x86V4Arch.logic (mkMemTail pl)) ∗
       (X86.cpuOwn c ∗
        X86.ptsTo statePtr .full (base64StateBytes 0#32 0#32 0#8 statePad) ∗
        X86.ptsTo srcPtr .discarded srcBytes ∗
        X86.ptsTo outPtr .full outInit ∗
        X86.ptsTo outlenPtr .full (AsmCore.leBytes64 outlenInit))) ⊢
      (⌜(pl.atomAddr cst32_off1c0Atom.id &&& 31#64 == 0#64) = true⌝ ∗
       ⌜(pl.atomAddr cst32_off220Atom.id &&& 31#64 == 0#64) = true⌝ ∗
       (interpBufMem x86V4Arch.logic
          (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
            (base64StateBytes 0#32 0#32 0#8 statePad) outInit (AsmCore.leBytes64 outlenInit)) ∗
        X86.cpuOwn c))) ?_
    · rw [interpBufMem_mkMem]; sep_perm
    refine X86.pure_sepConj_elim_left fun hAlign1c0 => ?_
    refine X86.pure_sepConj_elim_left fun hAlign220 => ?_
    have hReach := blk0_ok (statePtr := statePtr) (srcPtr := srcPtr)
      (outPtr := outPtr) (outlenPtr := outlenPtr)
      a5 hAlign1c0 hAlign220 hSrcLen hOutLen hPad (ab := ab) (outlenInit := outlenInit)
    have hProm :
        (interpBufMem x86V4Arch.logic
            (mkMem pl statePtr srcPtr outPtr outlenPtr srcBytes
              (base64StateBytes 0#32 0#32 0#8 statePad) outInit (AsmCore.leBytes64 outlenInit)) ∗
          X86.cpuOwn c) ⊢
        wpPromotedBlock
          (progArch x86V4Arch .erased avx2EncProg (avx2EncEnv pl ctx c).toV4
            (avx2EncEnv pl ctx c).callCfg (fun o _ => runCfg.onExit o))
          (avx2EncEnv pl ctx c).toV4 (avx2EncEnv pl ctx c).callCfg ab
          (fun o _ => runCfg.onExit o)
          base64_stream_encode_avx2L2Fn Mem2RegPlan.empty
          (baseSpec.post [.int .w64 statePtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
            .int .w64 outPtr, .int .w64 outlenPtr, a5])
          (baseSpec.post [.int .w64 statePtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
            .int .w64 outPtr, .int .w64 outlenPtr, a5])
          0
          [.int .w64 statePtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
           .int .w64 outPtr, .int .w64 outlenPtr, a5]
          [] := by
      refine wpPromotedBlock_of_bufReaches
        (raw := x86SimdBufRawSem)
        (progArch x86V4Arch .erased avx2EncProg (avx2EncEnv pl ctx c).toV4
          (avx2EncEnv pl ctx c).callCfg (fun o _ => runCfg.onExit o))
        (avx2EncEnv pl ctx c).toV4 (avx2EncEnv pl ctx c).callCfg ab
        (fun o _ => runCfg.onExit o)
        (x86ProgSyscallFrame runCfg avx2EncProg (avx2EncEnv pl ctx c))
        base64_stream_encode_avx2L2Fn Mem2RegPlan.empty avx2Enc_plan_valid
        _ _ _ (X86.cpuOwn c) hReach
        (fun _ _ _ _ hStop => by rcases hStop.1 with ⟨_, _, hEq⟩; cases hEq)
        (fun vals _ m' hStop => by
          rcases hStop.2 with ⟨carryAfter, outFin, hCarry, hFinLen, hFinTake, hm'⟩
          subst hm'
          dsimp only [progArch, midArch]
          rw [interpBufMem_mkMem]
          refine X86.Entails.trans ?_ (X86.bupd_intro _)
          have hKeptEmp : planKeptRes x86V4Arch.logic base64_stream_encode_avx2L2Fn.allocas
              Mem2RegPlan.empty ab = X86.emp := rfl
          rw [hKeptEmp]
          change ((X86.ptsTo statePtr .full _ ∗ X86.ptsTo srcPtr .discarded _ ∗
            X86.ptsTo outPtr .full _ ∗ X86.ptsTo outlenPtr .full _ ∗
            interpBufMem x86V4Arch.logic (mkMemTail pl)) ∗ X86.cpuOwn c) ⊢
            (X86.emp ∗ baseSpec.post _ _)
          dsimp only [baseSpec, streamEncodeFnSpec]
          rw [X86.emp_sepConj]
          have hOutSplit : outFin = streamEncodePrefix srcBytes ++ outFin.drop (streamEncodePrefix srcBytes).length := by
            simpa [hFinTake] using (List.take_append_drop (streamEncodePrefix srcBytes).length outFin).symm
          have hTailLen : (outFin.drop (streamEncodePrefix srcBytes).length).length =
              outInit.length - (streamEncodePrefix srcBytes).length := by
            rw [List.length_drop, hFinLen]
          rw [hOutSplit]
          refine X86.Entails.trans (by sep_perm :
            ((X86.ptsTo statePtr .full (base64StateBytes (BitVec.ofNat 32 (streamEncodeRemBytes srcBytes)) 0#32 carryAfter statePad) ∗
              X86.ptsTo srcPtr .discarded srcBytes ∗
              X86.ptsTo outPtr .full (streamEncodePrefix srcBytes ++ outFin.drop (streamEncodePrefix srcBytes).length) ∗
              X86.ptsTo outlenPtr .full (AsmCore.leBytes64 (BitVec.ofNat 64 (streamEncodePrefix srcBytes).length)) ∗
              interpBufMem x86V4Arch.logic (mkMemTail pl)) ∗ X86.cpuOwn c) ⊢
            ((X86.cpuOwn c ∗
              X86.ptsTo statePtr .full (base64StateBytes (BitVec.ofNat 32 (streamEncodeRemBytes srcBytes)) 0#32 carryAfter statePad) ∗
              X86.ptsTo srcPtr .discarded srcBytes ∗
              X86.ptsTo outPtr .full (streamEncodePrefix srcBytes ++ outFin.drop (streamEncodePrefix srcBytes).length) ∗
              X86.ptsTo outlenPtr .full (AsmCore.leBytes64 (BitVec.ofNat 64 (streamEncodePrefix srcBytes).length))) ∗
             interpBufMem x86V4Arch.logic (mkMemTail pl))) ?_
          refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
          refine X86.sepConj_mono_right _ ?_
          refine X86.sepConj_mono ?_ ?_
          · exact X86.Entails.trans (X86.pure_sepConj_intro_left hCarry X86.Entails.rfl)
              (X86.sepExists_intro
                (fun carryAfter =>
                  ⌜streamEncodeRemBytes srcBytes ≠ 0 → carryAfter = streamEncodeCarry srcBytes⌝ ∗
                    X86.ptsTo statePtr .full
                      (base64StateBytes (BitVec.ofNat 32 (streamEncodeRemBytes srcBytes)) 0#32 carryAfter statePad))
                carryAfter)
          · refine X86.sepConj_mono_right _ ?_
            refine X86.sepConj_mono ?_ X86.Entails.rfl
            exact X86.Entails.trans (X86.pure_sepConj_intro_left hTailLen X86.Entails.rfl)
              (X86.sepExists_intro
                (fun tail =>
                  ⌜tail.length = outInit.length - (streamEncodePrefix srcBytes).length⌝ ∗
                    X86.ptsTo outPtr .full (streamEncodePrefix srcBytes ++ tail))
                (outFin.drop (streamEncodePrefix srcBytes).length)))
    have hFnTerm := wpFnTerm_of_wpPromotedBlock_noKept
      (progArch x86V4Arch .erased avx2EncProg (avx2EncEnv pl ctx c).toV4
        (avx2EncEnv pl ctx c).callCfg (fun o _ => runCfg.onExit o))
      (avx2EncEnv pl ctx c).toV4 (avx2EncEnv pl ctx c).callCfg ab
      (fun o _ => runCfg.onExit o)
      base64_stream_encode_avx2L2Fn Mem2RegPlan.empty avx2Enc_plan_valid rfl
      _ _ _
      [.int .w64 statePtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
       .int .w64 outPtr, .int .w64 outlenPtr, a5] hProm
    exact X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_emp _).symm) hFnTerm
  -- Peel `X86.cpuOwn c` from `pre` into `env.ctx = ctx ∗ X86.cpuOwn c` and discharge `args.length = 6`
  intro rb retAddr cap hsp hdf hcap
  have hReach := hFn6 rb retAddr cap hsp hdf hcap
  dsimp only [env, avx2EncEnv, avx2EncSymAddr, X86EnvCtx.mkFnSpec, spec6, baseSpec,
    streamEncodeFnSpec] at hReach ⊢
  have hLen6 : (readCallConvArgs base64Sysv6CC rb).length = 6 := rfl
  have hDupCpu : X86.cpuOwn c ⊢ (X86.cpuOwn c ∗ X86.cpuOwn c) :=
    X86.Entails.of_eq (X86.pers_dup (X86.cpuOwn c))
  refine X86.Reaches.mono_pre ?_ hReach
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hDupCpu)))))))) ?_
  refine X86.Entails.trans (by sep_perm :
    (ctx ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
      X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗
      (⌜(readCallConvArgs base64Sysv6CC rb).take 5 =
          [.int .w64 statePtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
           .int .w64 outPtr, .int .w64 outlenPtr] ∧
        srcBytes.length < 2 ^ 61 ∧
        outInit.length = Base64.encodedLen srcBytes.length ∧
        statePad.length = 3⌝ ∗
       (X86.cpuOwn c ∗ X86.cpuOwn c) ∗
       X86.ptsTo statePtr .full (base64StateBytes 0#32 0#32 0#8 statePad) ∗
       X86.ptsTo srcPtr .discarded srcBytes ∗
       X86.ptsTo outPtr .full outInit ∗
       X86.ptsTo outlenPtr .full (AsmCore.leBytes64 outlenInit))) ⊢
    ((ctx ∗ X86.cpuOwn c) ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
      X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗
      (⌜(readCallConvArgs base64Sysv6CC rb).take 5 =
          [.int .w64 statePtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
           .int .w64 outPtr, .int .w64 outlenPtr] ∧
        srcBytes.length < 2 ^ 61 ∧
        outInit.length = Base64.encodedLen srcBytes.length ∧
        statePad.length = 3⌝ ∗
       X86.cpuOwn c ∗
       X86.ptsTo statePtr .full (base64StateBytes 0#32 0#32 0#8 statePad) ∗
       X86.ptsTo srcPtr .discarded srcBytes ∗
       X86.ptsTo outPtr .full outInit ∗
       X86.ptsTo outlenPtr .full (AsmCore.leBytes64 outlenInit)))) ?_
  exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.pure_sepConj_intro_left hLen6 X86.Entails.rfl))))))

end CaseStudies.Base64SimdX86.Proofs.Avx2Encode
