/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm -- proof-setup: allow-public-import

/-!
# Unrolled NEON Forward `NTT` Stages 1–5 (`Decaps768DecodeNtt15`)

Proves the unrolled 5-stage whole-vector Montgomery forward `NTT` block (`step_ntt15`,
`[0x06dc .. 0x14a4]`, `882` instructions = `3528` B, split at `+0x0da0` into `433` + `449`
instructions) inside the 3-iteration `ct1` loop of
`mlkem768::incremental::decapsulate_compressed_key` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeNtt15

open Lean Meta Elab Tactic
open Arm64 (leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac Entails MachineRegs Reaches SepProp SimdRegs ptsTo ptsToUninit regsOwn)
open Carbon.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open LibsignalBinary.Generated.Crypto
  (libcrux_ml_kem_cst16_off3d0Atom
   rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSshr8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (montZetaAt zetaTableAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (neonNttStage16 simdMontMul8h)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (decapsulateNeonAtom decapsulateNeonAtom_len reaches_forget_ptsTo vec16PairsFrom)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure (neonNttStage16_size hwMontMul128_eq nttStage8h_vec_pair)

private theorem ptsTo_pair128_eq (addr : BitVec 64) (a1 b1 a2 b2 : BitVec 128) (ha : a1 = a2) (hb : b1 = b2) :
    ptsTo addr .full (leBytes128 a1 ++ leBytes128 b1) ⊢ ptsTo addr .full (leBytes128 a2 ++ leBytes128 b2) := by cases ha; cases hb; exact Entails.rfl
private theorem regsOwn_eq (r1 r2 : MachineRegs) (h : r1 = r2) : regsOwn r1 ⊢ regsOwn r2 := by cases h; exact Entails.rfl
private theorem mont128_step (b1 b2 bNorm cVec cInvVec qVec : BitVec 128) (c : BitVec 16) (k : Nat) (hk : k < 128)
    (hcZ : c = montZetaAt k) (hc : cVec = dup8x16 c) (hinv : cInvVec = dup8x16 (c * 0xf301#16)) (hq : qVec = dup8x16 0x0d01#16) (hb1 : b1 = bNorm) (hb2 : b2 = bNorm) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b1 cVec) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b2 cInvVec) qVec) 1) = simdMontMul8h bNorm (dup8x16 (zetaTableAt k)) := by
  cases hb1; cases hb2; exact hwMontMul128_eq b1 cVec cInvVec qVec c k hk hcZ hc hinv hq
private theorem stage_add_step (len dVec kInit : Nat) (p s : Poly16) (hp : p.size = 256) (hs : s = (neonNttStage16 len kInit p).1)
    (hStage : (len = 128 ∧ dVec = 16) ∨ (len = 64 ∧ dVec = 8) ∨ (len = 32 ∧ dVec = 4) ∨ (len = 16 ∧ dVec = 2) ∨ (len = 8 ∧ dVec = 1))
    (blk offVec : Nat) (hblk : blk < 16 / dVec) (hoff : offVec < dVec) (hk : kInit + blk < 128) (hvLo : blk * 2 * dVec + offVec < 32) (hvHi : blk * 2 * dVec + offVec + dVec < 32)
    (x y : BitVec 128) (hx : x = PolyVec128 p ⟨blk * 2 * dVec + offVec, hvLo⟩) (hy : y = simdMontMul8h (PolyVec128 p ⟨blk * 2 * dVec + offVec + dVec, hvHi⟩) (dup8x16 (zetaTableAt (kInit + blk)))) :
    simdAdd8h x y = PolyVec128 s ⟨blk * 2 * dVec + offVec, hvLo⟩ := by cases hx; cases hy; exact (nttStage8h_vec_pair hp hs hStage blk offVec hblk hoff hk hvLo hvHi).1
private theorem stage_add_comm_step (len dVec kInit : Nat) (p s : Poly16) (hp : p.size = 256) (hs : s = (neonNttStage16 len kInit p).1)
    (hStage : (len = 128 ∧ dVec = 16) ∨ (len = 64 ∧ dVec = 8) ∨ (len = 32 ∧ dVec = 4) ∨ (len = 16 ∧ dVec = 2) ∨ (len = 8 ∧ dVec = 1))
    (blk offVec : Nat) (hblk : blk < 16 / dVec) (hoff : offVec < dVec) (hk : kInit + blk < 128) (hvLo : blk * 2 * dVec + offVec < 32) (hvHi : blk * 2 * dVec + offVec + dVec < 32)
    (x y : BitVec 128) (hx : x = simdMontMul8h (PolyVec128 p ⟨blk * 2 * dVec + offVec + dVec, hvHi⟩) (dup8x16 (zetaTableAt (kInit + blk)))) (hy : y = PolyVec128 p ⟨blk * 2 * dVec + offVec, hvLo⟩) :
    simdAdd8h x y = PolyVec128 s ⟨blk * 2 * dVec + offVec, hvLo⟩ := by cases hx; cases hy; exact (nttStage8h_vec_pair hp hs hStage blk offVec hblk hoff hk hvLo hvHi).2.1
private theorem stage_sub_step (len dVec kInit : Nat) (p s : Poly16) (hp : p.size = 256) (hs : s = (neonNttStage16 len kInit p).1)
    (hStage : (len = 128 ∧ dVec = 16) ∨ (len = 64 ∧ dVec = 8) ∨ (len = 32 ∧ dVec = 4) ∨ (len = 16 ∧ dVec = 2) ∨ (len = 8 ∧ dVec = 1))
    (blk offVec : Nat) (hblk : blk < 16 / dVec) (hoff : offVec < dVec) (hk : kInit + blk < 128) (hvLo : blk * 2 * dVec + offVec < 32) (hvHi : blk * 2 * dVec + offVec + dVec < 32)
    (x y : BitVec 128) (hx : x = PolyVec128 p ⟨blk * 2 * dVec + offVec, hvLo⟩) (hy : y = simdMontMul8h (PolyVec128 p ⟨blk * 2 * dVec + offVec + dVec, hvHi⟩) (dup8x16 (zetaTableAt (kInit + blk)))) :
    simdSub8h x y = PolyVec128 s ⟨blk * 2 * dVec + offVec + dVec, hvHi⟩ := by cases hx; cases hy; exact (nttStage8h_vec_pair hp hs hStage blk offVec hblk hoff hk hvLo hvHi).2.2
private theorem cong_bin128 (op : BitVec 128 → BitVec 128 → BitVec 128) (x y xNorm yNorm : BitVec 128) (hx : x = xNorm) (hy : y = yNorm) : op x y = op xNorm yNorm := by cases hx; cases hy; rfl
private theorem cong_sshr128 (x xNorm : BitVec 128) (sh : Nat) (hx : x = xNorm) : simdSshr8h x sh = simdSshr8h xNorm sh := by cases hx; rfl
theorem evalPure_movz32_0 (pc : BitVec 64) (rd : Arm64.Reg) (imm16 : BitVec 16) (hw : Nat) (rb : MachineRegs) (hrd : rd ≠ .sp) (hhw : hw = 0) :
    Carbon.evalPureInstr? pc (.moveWide .W32 .MOVZ rd imm16 hw) rb = some (pc + 4#64, rb.writeReg64 rd (imm16.zeroExtend 64)) := by
  have heq : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 imm16 <<< 0)) = imm16.zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend]
  subst hhw; cases rd <;> first | exact absurd rfl hrd | rfl | (
    dsimp only [Carbon.evalPureInstr?, Carbon.evalMoveWidePure, MachineRegs.writeReg, MachineRegs.writeReg32, MachineRegs.writeReg64]; rw [heq])
theorem evalPure_mov64_xzr (pc : BitVec 64) (rd rm : Arm64.Reg) (amt : Nat) (rb : MachineRegs) (hrd : rd ≠ .sp) (hamt : amt = 0) :
    Carbon.evalPureInstr? pc (.logicalShift .W64 .ORR rd .xzr rm .LSL amt) rb = some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rm)) := by
  subst hamt; cases rd <;> first | exact absurd rfl hrd | (
    dsimp only [Carbon.evalPureInstr?, Carbon.evalLogicalShiftPure, Carbon.evalLogicalPure, Carbon.applyOptPState,
      Arm64.shiftVal, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.readReg, MachineRegs.readReg64]; simp)
theorem evalMemReadAddr_ldpQ128_addr (pc : BitVec 64) (vt1 vt2 : Arm64.VReg) (base : Arm64.Reg) (imm addr : BitVec 64) (rb : MachineRegs) (haddr : rb.readReg64 base + imm = addr) :
    Carbon.evalMemReadAddr? pc (.ldpSimd .Q128 vt1 vt2 (.Offset base imm)) rb = some (addr, 32) := by subst haddr; rfl
theorem evalMemReadFinish_ldpQ128_pair (pc : BitVec 64) (vt1 vt2 : Arm64.VReg) (base : Arm64.Reg) (imm : BitVec 64) (rb : MachineRegs) (v1 v2 : BitVec 128) :
    Carbon.evalMemReadFinish? pc (.ldpSimd .Q128 vt1 vt2 (.Offset base imm)) rb (leBytes128 v1 ++ leBytes128 v2) = some (pc + 4#64, (rb.writeVReg128 vt1 v1).writeVReg128 vt2 v2) := by
  dsimp only [Carbon.evalMemReadFinish?, Carbon.decodeSimdSizedPure, Arm64.SimdMemSize.bytes, Carbon.evalAddrModePure, Carbon.applyAddrWritebackPure]
  rw [Carbon.word128OfBytesLE_append_leBytes128_zero, Carbon.word128OfBytesLE_append_leBytes128_sixteen, Carbon.word128OfBytesLE_leBytes128]
theorem pair128_length (v1 v2 : BitVec 128) : (leBytes128 v1 ++ leBytes128 v2).length = 32 := by rw [List.length_append, Carbon.length_leBytes128, Carbon.length_leBytes128]
theorem evalMemWrite_stpQ128_addr (pc : BitVec 64) (vt1 vt2 : Arm64.VReg) (base : Arm64.Reg) (imm addr : BitVec 64) (rb : MachineRegs) (v1 v2 : BitVec 128)
    (haddr : rb.readReg64 base + imm = addr) (hv1 : rb.readVReg128 vt1 = v1) (hv2 : rb.readVReg128 vt2 = v2) :
    Carbon.evalMemWrite? pc (.stpSimd .Q128 vt1 vt2 (.Offset base imm)) rb = some (addr, leBytes128 v1 ++ leBytes128 v2, pc + 4#64, rb) := by subst haddr hv1 hv2; rfl
theorem pair128_len_eq (a1 a2 b1 b2 : BitVec 128) : (leBytes128 a1 ++ leBytes128 a2).length = (leBytes128 b1 ++ leBytes128 b2).length := by rw [pair128_length, pair128_length]
theorem single128_len_eq (a b : BitVec 128) : (leBytes128 a).length = (leBytes128 b).length := by rw [Carbon.length_leBytes128, Carbon.length_leBytes128]
theorem pc_step4 (base off next : BitVec 64) (h : off + 4#64 = next) : (base + off) + 4#64 = base + next := by rw [BitVec.add_assoc, h]
theorem evalPure_simdSshr8h_1 (pc : BitVec 64) (rn rd : Arm64.VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdImmShift true false 3#4 7#3 0#5 rn rd) rb = some (pc + 4#64, rb.writeVReg128 rd (simdSshr8h (rb.readVReg128 rn) 1)) :=
  LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts.evalPure_simdSshr8h pc 3#4 7#3 rn rd rb 1 rfl rfl
theorem evalPure_simdSshr8h_11 (pc : BitVec 64) (rn rd : Arm64.VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdImmShift true false 2#4 5#3 0#5 rn rd) rb = some (pc + 4#64, rb.writeVReg128 rd (simdSshr8h (rb.readVReg128 rn) 11)) :=
  LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts.evalPure_simdSshr8h pc 2#4 5#3 rn rd rb 11 rfl rfl
theorem reaches_forget_leBytes128 {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64} {v : BitVec 128} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hpull : P ⊢ ptsTo addr .full (leBytes128 v) ∗ R) (hcont : Reaches onExit pc (ptsToUninit addr 16 ∗ R) post) : Reaches onExit pc P post := by
  refine reaches_forget_ptsTo hpull ?_; rwa [Carbon.length_leBytes128]

/-! ## 1. Pointer-Memoized `MetaM` DAG Normalizer -/

section MetaNorm

private meta def zetaKOfU16? : Nat → Option Nat
  | 0xfd0a => some 1  | 0xfe99 => some 2  | 0xfa13 => some 3  | 0x05d5 => some 4
  | 0x058e => some 5  | 0x011f => some 6  | 0x00ca => some 7  | 0xff55 => some 8
  | 0x026e => some 9  | 0x0629 => some 10 | 0x00b6 => some 11 | 0x03c2 => some 12
  | 0xfb4e => some 13 | 0xfa3e => some 14 | 0x05bc => some 15 | 0x023d => some 16
  | 0xfad3 => some 17 | 0x0108 => some 18 | 0x017f => some 19 | 0xfcc3 => some 20
  | 0x05b2 => some 21 | 0xf9be => some 22 | 0xff7e => some 23 | 0xfd57 => some 24
  | 0x03f9 => some 25 | 0x02dc => some 26 | 0x0260 => some 27 | 0xf9fa => some 28
  | 0x019b => some 29 | 0xff33 => some 30 | 0xf9dd => some 31 | _ => none

private meta structure StageEntry where
  (len dVec kInit : Nat) (pExpr hpExpr sExpr hsExpr hStage : Expr)

private meta def evalNatFast? (e : Expr) : MetaM (Option Nat) := do
  let ec := e.cleanupAnnotations
  if let some n := ec.rawNatLit? then return some n
  if ec.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := (ec.getArg! 1).cleanupAnnotations.rawNatLit? then return some n
  evalNat ec

private meta def evalDupU16? (cVec : Expr) : MetaM (Option Nat) := do
  let cc := cVec.cleanupAnnotations
  if cc.isAppOfArity ``dup8x16 1 then
    let arg := (cc.getArg! 0).cleanupAnnotations
    if arg.isAppOfArity ``BitVec.ofNat 2 then if let some n ← evalNatFast? (arg.getArg! 1) then return some (n % 65536)
    if arg.isAppOfArity ``BitVec.truncate 3 && (arg.getArg! 2).cleanupAnnotations.isAppOfArity ``BitVec.ofNat 2 then
      if let some n ← evalNatFast? ((arg.getArg! 2).cleanupAnnotations.getArg! 1) then return some (n % 65536)
    if let some bv ← Carbon.SymExecImpl.evalClosedBitVecNat? 16 arg then return some bv.toNat
  if let some bv128 ← Carbon.SymExecImpl.evalClosedBitVecNat? 128 cc then return some (bv128.toNat % 65536)
  return none

private meta def parsePolyVec128? (e : Expr) : MetaM (Option (Expr × Nat × Expr)) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``PolyVec128 2 then
    let finE := (ec.getArg! 1).cleanupAnnotations
    if finE.isAppOfArity ``Fin.mk 3 then if let some idx ← evalNatFast? (finE.getArg! 1) then return some (ec.getArg! 0, idx, finE.getArg! 1)
    let valE ← whnf (mkApp2 (mkConst ``Fin.val) (mkNatLit 32) finE)
    if let some idx ← evalNatFast? valE then return some (ec.getArg! 0, idx, finE.getArg! 1)
  return none

private meta def parseMontMulPolyVec? (e : Expr) : MetaM (Option (Expr × Nat × Nat)) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``simdMontMul8h 2 then
    let some (pE, vHi, _) ← parsePolyVec128? (ec.getArg! 0) | return none
    let zDup := (ec.getArg! 1).cleanupAnnotations
    if zDup.isAppOfArity ``dup8x16 1 && (zDup.getArg! 0).cleanupAnnotations.isAppOfArity ``zetaTableAt 1 then
      if let some k ← evalNatFast? ((zDup.getArg! 0).cleanupAnnotations.getArg! 0) then return some (pE, vHi, k)
  return none

meta def mkClosedDecideCached (dCache : IO.Ref (ExprMap Expr)) (prop : Expr) : MetaM Expr := do
  if let some prf := (← dCache.get)[prop]? then return prf
  let dec ← mkAppOptM ``decide #[some prop, none]
  let hTrue ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)) (← mkEq dec (mkConst ``Bool.true))
  let prf ← mkAppOptM ``of_decide_eq_true #[some prop, none, some hTrue]
  dCache.modify fun m => m.insert prop prf; return prf

private meta def proveDupEq (dCache : IO.Ref (ExprMap Expr)) (vec target16 : Expr) : MetaM Expr :=
  mkClosedDecideCached dCache (mkApp3 (mkConst ``Eq [Level.one]) (mkApp (mkConst ``BitVec) (mkNatLit 128)) vec (mkApp (mkConst ``dup8x16) target16))

private meta partial def normNttDag
    (cacheRef : IO.Ref (ExprMap (Expr × Expr))) (dCache : IO.Ref (ExprMap Expr))
    (stages : Array StageEntry) (e : Expr) : MetaM (Expr × Expr) := do
  let ec := e.cleanupAnnotations
  if let some res := (← cacheRef.get)[ec]? then return res
  let bv16Ty := mkApp (mkConst ``BitVec) (mkNatLit 16); let bv128Ty := mkApp (mkConst ``BitVec) (mkNatLit 128)
  let mkEq16 := fun a b => mkApp3 (mkConst ``Eq [Level.one]) bv16Ty a b
  let mkLtNat := fun a b => mkApp4 (mkConst ``LT.lt [Level.zero]) (mkConst ``Nat) (mkConst ``instLTNat) a b
  let saveAndReturn := fun (outE outPrf : Expr) => do cacheRef.modify (fun m => m.insert ec (outE, outPrf)); return (outE, outPrf)
  let finishButterfly := fun (vLo vHi : Nat) (lem : Name) (isSub : Bool) (x y hx hy : Expr) => do
    let dVec := vHi - vLo
    let some st := stages.find? (fun s => s.dVec == dVec) | throwError "no stage {dVec}"
    let blk := vLo / (2 * dVec); let offVec := vLo % (2 * dVec)
    let hblk ← mkClosedDecideCached dCache (mkLtNat (mkNatLit blk) (mkNatLit (16 / dVec)))
    let hoff ← mkClosedDecideCached dCache (mkLtNat (mkNatLit offVec) (mkNatLit dVec))
    let hk ← mkClosedDecideCached dCache (mkLtNat (mkNatLit (st.kInit + blk)) (mkNatLit 128))
    let hvLo ← mkClosedDecideCached dCache (mkLtNat (mkNatLit (blk * 2 * dVec + offVec)) (mkNatLit 32))
    let hvHi ← mkClosedDecideCached dCache (mkLtNat (mkNatLit (blk * 2 * dVec + offVec + dVec)) (mkNatLit 32))
    let outIdx := if isSub then mkApp3 (mkConst ``Fin.mk) (mkNatLit 32) (mkNatLit vHi) hvHi
                  else mkApp3 (mkConst ``Fin.mk) (mkNatLit 32) (mkNatLit vLo) hvLo
    saveAndReturn (mkApp2 (mkConst ``PolyVec128) st.sExpr outIdx) (mkAppN (mkConst lem)
      #[mkNatLit st.len, mkNatLit st.dVec, mkNatLit st.kInit, st.pExpr, st.sExpr,
        st.hpExpr, st.hsExpr, st.hStage, mkNatLit blk, mkNatLit offVec, hblk, hoff, hk, hvLo, hvHi, x, y, hx, hy])
  if let some (pE, idx, _) ← parsePolyVec128? ec then
    let hvIdx ← mkClosedDecideCached dCache (mkLtNat (mkNatLit idx) (mkNatLit 32))
    let canonPV := mkApp2 (mkConst ``PolyVec128) pE (mkApp3 (mkConst ``Fin.mk) (mkNatLit 32) (mkNatLit idx) hvIdx)
    return ← saveAndReturn canonPV (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Ty canonPV)
  if (← parseMontMulPolyVec? ec).isSome || ec.isAppOfArity ``dup8x16 1 then
    return ← saveAndReturn e (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Ty e)
  if ec.isAppOfArity ``simdSub8h 2 then
    let hi := (ec.getArg! 0).cleanupAnnotations; let lo := (ec.getArg! 1).cleanupAnnotations
    if hi.isAppOfArity ``simdSshr8h 2 && lo.isAppOfArity ``simdSshr8h 2 then
      let sqHi := (hi.getArg! 0).cleanupAnnotations; let sqLo := (lo.getArg! 0).cleanupAnnotations
      if sqHi.isAppOfArity ``simdSqdmulh8h 2 && sqLo.isAppOfArity ``simdSqdmulh8h 2 then
        let mulLo := (sqLo.getArg! 0).cleanupAnnotations
        if mulLo.isAppOfArity ``simdMul8h 2 then
          let b1 := sqHi.getArg! 0; let cVec := sqHi.getArg! 1; let b2 := mulLo.getArg! 0; let cInvVec := mulLo.getArg! 1; let qVec := sqLo.getArg! 1
          if let some cNat ← evalDupU16? cVec then
            if let some k := zetaKOfU16? cNat then
              let (bNorm, hb1) ← normNttDag cacheRef dCache stages b1; let (_, hb2) ← normNttDag cacheRef dCache stages b2
              let cLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 16) (mkNatLit cNat); let kLit := mkNatLit k
              let hk ← mkClosedDecideCached dCache (mkLtNat kLit (mkNatLit 128))
              let hcZ ← mkClosedDecideCached dCache (mkEq16 cLit (mkApp (mkConst ``montZetaAt) kLit))
              let hc ← proveDupEq dCache cVec cLit
              let cMul := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 16) (mkNatLit ((cNat * 0xf301) % 65536))
              let cMulExpr ← mkAppM ``HMul.hMul #[cLit, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 16) (mkNatLit 0xf301)]
              let hcInvEq ← proveDupEq dCache cInvVec cMul
              let hMulEq ← mkClosedDecideCached dCache
                (mkApp3 (mkConst ``Eq [Level.one]) bv128Ty (mkApp (mkConst ``dup8x16) cMul) (mkApp (mkConst ``dup8x16) cMulExpr))
              let hinv := mkApp6 (mkConst ``Eq.trans [Level.one]) bv128Ty cInvVec (mkApp (mkConst ``dup8x16) cMul) (mkApp (mkConst ``dup8x16) cMulExpr) hcInvEq hMulEq
              let hq ← proveDupEq dCache qVec (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 16) (mkNatLit 0x0d01))
              let outE := mkApp2 (mkConst ``simdMontMul8h) bNorm (mkApp (mkConst ``dup8x16) (mkApp (mkConst ``zetaTableAt) kLit))
              return ← saveAndReturn outE (mkAppN (mkConst ``mont128_step) #[b1, b2, bNorm, cVec, cInvVec, qVec, cLit, kLit, hk, hcZ, hc, hinv, hq, hb1, hb2])
    let x := ec.getArg! 0; let y := ec.getArg! 1
    let (xNorm, hx) ← normNttDag cacheRef dCache stages x; let (yNorm, hy) ← normNttDag cacheRef dCache stages y
    let some (_, vLo, _) ← parsePolyVec128? xNorm | throwError "bad sub LHS `{xNorm}`"
    let some (_, vHi, _) ← parseMontMulPolyVec? yNorm | throwError "bad sub RHS `{yNorm}`"
    return ← finishButterfly vLo vHi ``stage_sub_step true x y hx hy
  if ec.isAppOfArity ``simdAdd8h 2 then
    let x := ec.getArg! 0; let y := ec.getArg! 1
    let (xNorm, hx) ← normNttDag cacheRef dCache stages x; let (yNorm, hy) ← normNttDag cacheRef dCache stages y
    if let some (_, vLo, _) ← parsePolyVec128? xNorm then
      let some (_, vHi, _) ← parseMontMulPolyVec? yNorm | throwError "bad add RHS"
      return ← finishButterfly vLo vHi ``stage_add_step false x y hx hy
    let some (_, vHi, _) ← parseMontMulPolyVec? xNorm | throwError "bad add"
    let some (_, vLo, _) ← parsePolyVec128? yNorm | throwError "bad comm add RHS"
    return ← finishButterfly vLo vHi ``stage_add_comm_step false x y hx hy
  if ec.isAppOfArity ``simdMul8h 2 || ec.isAppOfArity ``simdSqdmulh8h 2 then
    let opC := ec.getAppFn; let x := ec.getArg! 0; let y := ec.getArg! 1
    let (xN, hx) ← normNttDag cacheRef dCache stages x; let (yN, hy) ← normNttDag cacheRef dCache stages y
    return ← saveAndReturn (mkApp2 opC xN yN) (mkAppN (mkConst ``cong_bin128) #[opC, x, y, xN, yN, hx, hy])
  if ec.isAppOfArity ``simdSshr8h 2 then
    let x := ec.getArg! 0; let sh := ec.getArg! 1; let (xN, hx) ← normNttDag cacheRef dCache stages x
    return ← saveAndReturn (mkApp2 (mkConst ``simdSshr8h) xN sh) (mkAppN (mkConst ``cong_sshr128) #[x, xN, sh, hx])
  return ← saveAndReturn e (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Ty e)

meta def parsePairPtsTo? (e : Expr) : Option (Expr × Expr × Expr) :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``ptsTo 3 then
    let dq := (ec.getArg! 1).cleanupAnnotations; let bs := (ec.getArg! 2).cleanupAnnotations
    if (dq.isConstOf ``Dfrac.full || dq.isAppOfArity ``Dfrac.own 1) && bs.isAppOfArity ``HAppend.hAppend 6 then
      let lhs := (bs.getArg! 4).cleanupAnnotations; let rhs := (bs.getArg! 5).cleanupAnnotations
      if lhs.isAppOfArity ``Arm64.leBytes128 1 && rhs.isAppOfArity ``Arm64.leBytes128 1 then
        some (ec.getArg! 0, lhs.getArg! 0, rhs.getArg! 0)
      else none
    else none
  else none

private meta partial def rewritePairTree
    (cacheRef : IO.Ref (ExprMap (Expr × Expr))) (dCache : IO.Ref (ExprMap Expr))
    (stages : Array StageEntry) (normLiveSimd : List Nat) (e : Expr) : MetaM (Expr × Expr) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``Carbon.sepConj 2 then
    let p := ec.getArg! 0; let q := ec.getArg! 1
    let (p', hp) ← rewritePairTree cacheRef dCache stages normLiveSimd p
    let (q', hq) ← rewritePairTree cacheRef dCache stages normLiveSimd q
    return (mkApp2 (mkConst ``Carbon.sepConj) p' q', mkAppN (mkConst ``Carbon.sepConj_mono) #[p, p', q, q', hp, hq])
  else if !normLiveSimd.isEmpty && ec.isAppOfArity ``Carbon.regsOwn 1 then
    let rb := (ec.getArg! 0).cleanupAnnotations
    if rb.isAppOfArity ``Carbon.MachineRegs.mk 35 && (rb.getArg! 34).cleanupAnnotations.isAppOfArity ``Carbon.SimdRegs.mk 32 then
      let f34 := rb.getAppArgs.extract 0 34; let sr := (rb.getArg! 34).cleanupAnnotations
      let mut sv := sr.getAppArgs; let mut hSr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Carbon.SimdRegs) sr
      for idx in normLiveSimd do
        let oldV := sv[idx]!; let (newV, hv) ← normNttDag cacheRef dCache stages oldV
        let curSr := mkAppN (mkConst ``Carbon.SimdRegs.mk) sv; sv := sv.set! idx newV
        let fnSr ← withLocalDeclD `_x (mkApp (mkConst ``BitVec) (mkNatLit 128)) fun xv =>
          mkLambdaFVars #[xv] (mkAppN (mkConst ``Carbon.SimdRegs.mk) (sv.set! idx xv))
        let stepSr := mkApp6 (mkConst ``congrArg [Level.one, Level.one])
          (mkApp (mkConst ``BitVec) (mkNatLit 128)) (mkConst ``Carbon.SimdRegs) oldV newV fnSr hv
        hSr := mkApp6 (mkConst ``Eq.trans [Level.one]) (mkConst ``Carbon.SimdRegs) sr curSr (mkAppN (mkConst ``Carbon.SimdRegs.mk) sv) hSr stepSr
      let finalSr := mkAppN (mkConst ``Carbon.SimdRegs.mk) sv; let finalRb := mkAppN (mkConst ``Carbon.MachineRegs.mk) (f34.push finalSr)
      let hRb := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) (mkConst ``Carbon.SimdRegs) (mkConst ``Carbon.MachineRegs) sr finalSr (mkAppN (mkConst ``Carbon.MachineRegs.mk) f34) hSr
      return (mkApp (mkConst ``Carbon.regsOwn) finalRb, mkApp3 (mkConst ``regsOwn_eq) rb finalRb hRb)
    return (e, mkApp (mkConst ``Carbon.Entails.refl) e)
  else if let some (addr, v1, v2) := parsePairPtsTo? ec then
    let (v1', h1) ← normNttDag cacheRef dCache stages v1; let (v2', h2) ← normNttDag cacheRef dCache stages v2
    let listBv8 := mkApp (mkConst ``List [Level.zero]) (mkApp (mkConst ``BitVec) (mkNatLit 8))
    let bs' := mkApp6 (mkConst ``HAppend.hAppend [Level.zero, Level.zero, Level.zero]) listBv8 listBv8 listBv8
      (mkApp2 (mkConst ``instHAppendOfAppend [Level.zero]) listBv8 (mkApp (mkConst ``List.instAppend [Level.zero]) (mkApp (mkConst ``BitVec) (mkNatLit 8))))
      (mkApp (mkConst ``Arm64.leBytes128) v1') (mkApp (mkConst ``Arm64.leBytes128) v2')
    return (mkApp3 (mkConst ``Carbon.ptsTo) addr (mkConst ``Carbon.Dfrac.full) bs', mkAppN (mkConst ``ptsTo_pair128_eq) #[addr, v1, v2, v1', v2', h1, h2])
  else return (e, mkApp (mkConst ``Carbon.Entails.refl) e)

private meta def nttNormPairs5Tac (liveSimd : List Nat)
    (p0 hp0 s1 hs1 hp1 s2 hs2 hp2 s3 hs3 hp3 s4 hs4 hp4 s5 hs5 : Name) : TacticM Unit :=
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      unless tgt.isAppOfArity ``Carbon.Reaches 4 do throwError "expected `Reaches` goal"
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let pre := tgt.getArg! 2; let post := tgt.getArg! 3
      let getLoc := fun (nm : Name) => getFVarFromUserName nm
      let dCache ← IO.mkRef ({} : ExprMap Expr)
      let mkSt := fun (len dVec kInit : Nat) (pE hpE sE hsE : Expr) => do
        let prop ← elabTerm (← `(term| ($(quote len) = 128 ∧ $(quote dVec) = 16) ∨ ($(quote len) = 64 ∧ $(quote dVec) = 8) ∨
          ($(quote len) = 32 ∧ $(quote dVec) = 4) ∨ ($(quote len) = 16 ∧ $(quote dVec) = 2) ∨ ($(quote len) = 8 ∧ $(quote dVec) = 1))) none
        Pure.pure { len, dVec, kInit, pExpr := pE, hpExpr := hpE, sExpr := sE, hsExpr := hsE, hStage := (← mkClosedDecideCached dCache prop) : StageEntry }
      let p0E ← getLoc p0; let hp0E ← getLoc hp0; let s1E ← getLoc s1; let hs1E ← getLoc hs1; let hp1E ← getLoc hp1
      let s2E ← getLoc s2; let hs2E ← getLoc hs2; let hp2E ← getLoc hp2; let s3E ← getLoc s3; let hs3E ← getLoc hs3; let hp3E ← getLoc hp3
      let s4E ← getLoc s4; let hs4E ← getLoc hs4; let hp4E ← getLoc hp4; let s5E ← getLoc s5; let hs5E ← getLoc hs5
      let stages := #[← mkSt 128 16 1 p0E hp0E s1E hs1E, ← mkSt 64 8 2 s1E hp1E s2E hs2E,
        ← mkSt 32 4 4 s2E hp2E s3E hs3E, ← mkSt 16 2 8 s3E hp3E s4E hs4E, ← mkSt 8 1 16 s4E hp4E s5E hs5E]
      let cacheRef ← IO.mkRef ({} : ExprMap (Expr × Expr))
      let (preNorm, hNorm) ← rewritePairTree cacheRef dCache stages liveSimd pre
      let mCont ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit pc preNorm post)
      g.assign (mkAppN (mkConst ``Carbon.Reaches.mono_pre) #[onExit, pc, pre, preNorm, post, hNorm, mCont])
      replaceMainGoal [mCont.mvarId!]

meta structure FastAtomFacts where
  (atomExpr bytesExpr hAtomLenSymm hAlignAtom treeE hChk : Expr)
  (atomLen : Nat) (wordLits : Array Expr) (decoded : Array (Option (Arm64.Instr × Expr × Expr)))

meta def regToExpr : Arm64.Reg → Expr
  | .gpr n => mkApp (mkConst ``Arm64.Reg.gpr) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 5) (mkNatLit n.toNat))
  | .sp => mkConst ``Arm64.Reg.sp | .xzr => mkConst ``Arm64.Reg.xzr

meta def gprIdx? : Arm64.Reg → Option Nat
  | .gpr n => if n.toNat < 31 then some n.toNat else none | .sp => some 31 | .xzr => none

meta def instrToExpr? (inst : Arm64.Instr) : Option Expr :=
  let mkB := fun (b : Bool) => if b then mkConst ``Bool.true else mkConst ``Bool.false
  let mkBv := fun (w n : Nat) => mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n)
  match inst with
  | .simdThreeSame q u sz rm opc rn rd =>
    some (mkAppN (mkConst ``Arm64.Instr.simdThreeSame) #[mkB q, mkB u, mkBv 2 sz.toNat, mkBv 5 rm.toNat, mkBv 5 opc.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat])
  | .simdImmShift q op immh immb opc rn rd =>
    some (mkAppN (mkConst ``Arm64.Instr.simdImmShift) #[mkB q, mkB op, mkBv 4 immh.toNat, mkBv 3 immb.toNat, mkBv 5 opc.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat])
  | .simdInsDup q op imm5 imm4 rn rd =>
    some (mkAppN (mkConst ``Arm64.Instr.simdInsDup) #[mkB q, mkB op, mkBv 5 imm5.toNat, mkBv 4 imm4.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat])
  | .moveWide .W32 .MOVZ rd imm16 hw =>
    some (mkAppN (mkConst ``Arm64.Instr.moveWide) #[mkConst ``Arm64.RegWidth.W32, mkConst ``Arm64.MoveWideOp.MOVZ, regToExpr rd, mkBv 16 imm16.toNat, mkNatLit hw])
  | .logicalShift .W64 .ORR rd .xzr rm .LSL amt =>
    some (mkAppN (mkConst ``Arm64.Instr.logicalShift) #[mkConst ``Arm64.RegWidth.W64, mkConst ``Arm64.LogicalOp.ORR, regToExpr rd, mkConst ``Arm64.Reg.xzr, regToExpr rm, mkConst ``Arm64.ShiftType.LSL, mkNatLit amt])
  | .ldrSimd .Q128 vt (.Offset base imm) =>
    some (mkApp3 (mkConst ``Arm64.Instr.ldrSimd) (mkConst ``Arm64.SimdMemSize.Q128) (mkBv 5 vt.toNat) (mkApp2 (mkConst ``Arm64.AddrMode.Offset) (regToExpr base) (Carbon.SymExecImpl.mkBv64OfNat imm.toNat)))
  | .strSimd .Q128 vt (.Offset base imm) =>
    some (mkApp3 (mkConst ``Arm64.Instr.strSimd) (mkConst ``Arm64.SimdMemSize.Q128) (mkBv 5 vt.toNat) (mkApp2 (mkConst ``Arm64.AddrMode.Offset) (regToExpr base) (Carbon.SymExecImpl.mkBv64OfNat imm.toNat)))
  | .ldpSimd .Q128 vt1 vt2 (.Offset base imm) =>
    some (mkApp4 (mkConst ``Arm64.Instr.ldpSimd) (mkConst ``Arm64.SimdMemSize.Q128) (mkBv 5 vt1.toNat) (mkBv 5 vt2.toNat) (mkApp2 (mkConst ``Arm64.AddrMode.Offset) (regToExpr base) (Carbon.SymExecImpl.mkBv64OfNat imm.toNat)))
  | .stpSimd .Q128 vt1 vt2 (.Offset base imm) =>
    some (mkApp4 (mkConst ``Arm64.Instr.stpSimd) (mkConst ``Arm64.SimdMemSize.Q128) (mkBv 5 vt1.toNat) (mkBv 5 vt2.toNat) (mkApp2 (mkConst ``Arm64.AddrMode.Offset) (regToExpr base) (Carbon.SymExecImpl.mkBv64OfNat imm.toNat)))
  | _ => none

private meta partial def buildWordTreeLocal (words : Array Expr) : Expr :=
  if _ : words.size ≤ 1 then
    mkApp (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.leaf)
      (if h0 : 0 < words.size then words[0] else mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit 0))
  else Id.run do
    let mut evens : Array Expr := #[]; let mut odds : Array Expr := #[]
    for i in [0 : words.size] do if i % 2 == 0 then evens := evens.push words[i]! else odds := odds.push words[i]!
    return mkApp2 (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.node) (buildWordTreeLocal evens) (buildWordTreeLocal odds)

meta def buildFastAtomFacts? (mvarId : MVarId) : MetaM (Option FastAtomFacts) :=
  mvarId.withContext do
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``Carbon.Reaches 4 do return none
    let some (plExpr, atomIdExpr, _, _) ← Carbon.SymExecImpl.parseAtomPc? (goalTy.getArg! 1) | return none
    let flat ← Carbon.flattenSepConj (goalTy.getArg! 2)
    let some (atomExpr, _, _, _, _) ←
      (try some <$> Carbon.SymExecImpl.resolveCodeAtomAndCtx flat.atoms plExpr atomIdExpr none catch _ => Pure.pure none) | return none
    let bytesExpr := mkApp (mkConst ``Carbon.ObjLink.CodeAtom.bytes) atomExpr
    let mut cur := bytesExpr
    if let .const nm _ := atomExpr.cleanupAnnotations then
      if let some v := (← getConstInfo nm).value? then
        if v.cleanupAnnotations.isAppOfArity ``subAtom 2 then
          if let .const bnm _ := (v.cleanupAnnotations.getArg! 1).cleanupAnnotations then
            if let some bv := (← getConstInfo bnm).value? then cur := bv
    let mut byteVals : Array Nat := #[]
    while true do
      unless cur.isAppOfArity ``List.cons 3 do cur ← whnf cur
      unless cur.isAppOfArity ``List.cons 3 do break
      let hd := (cur.getArg! 1).cleanupAnnotations
      let bNat ← if (hd.isAppOfArity ``OfNat.ofNat 3 || hd.isAppOfArity ``BitVec.ofNat 2) && ((hd.getArg! 1).cleanupAnnotations.rawNatLit?).isSome then
          Pure.pure ((hd.getArg! 1).cleanupAnnotations.rawNatLit?.get! % 256)
        else match ← Carbon.SymExecImpl.evalClosedBitVecNat? 8 hd with | some b => Pure.pure b.toNat | none => return none
      byteVals := byteVals.push bNat; cur := cur.getArg! 2
    let n := byteVals.size
    if n < 4 || n % 4 != 0 then return none
    let lenExpr := mkApp2 (mkConst ``List.length [Level.zero]) (mkApp (mkConst ``BitVec) (mkNatLit 8)) bytesExpr
    let hLenSymm ← mkEqSymm (← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit n)) (← mkEq lenExpr (mkNatLit n)))
    let alignProp ← mkEq (← mkAppM ``HMod.hMod #[← mkAppM ``Nat.max #[mkApp (mkConst ``Carbon.ObjLink.CodeAtom.align) atomExpr, mkNatLit 4], mkNatLit 4]) (mkNatLit 0)
    let hAlign ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 0)) alignProp
    let nWords := n / 4; let optInstrTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``Arm64.Instr)
    let mut wordLits : Array Expr := Array.mkEmpty nWords
    let mut decoded : Array (Option (Arm64.Instr × Expr × Expr)) := Array.mkEmpty nWords
    for k in [0 : nWords] do
      let wNat := byteVals[4 * k]! ||| (byteVals[4 * k + 1]! <<< 8) ||| (byteVals[4 * k + 2]! <<< 16) ||| (byteVals[4 * k + 3]! <<< 24)
      let wLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wNat)
      wordLits := wordLits.push wLit
      let decEntry ← match Arm64.decode (BitVec.ofNat 32 wNat) with
        | some inst => match instrToExpr? inst with
          | some instE =>
            let someE := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instE
            let hDecLit ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) optInstrTy someE)
              (mkApp3 (mkConst ``Eq [Level.one]) optInstrTy (mkApp (mkConst ``Arm64.decode) wLit) someE)
            Pure.pure (some (inst, instE, hDecLit))
          | none => Pure.pure none
        | none => Pure.pure none
      decoded := decoded.push decEntry
    let treeE := buildWordTreeLocal wordLits
    let hChk ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      (← mkEq (mkApp3 (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree) bytesExpr (mkNatLit 0) treeE) (mkConst ``Bool.true))
    return some ⟨atomExpr, bytesExpr, hLenSymm, hAlign, treeE, hChk, n, wordLits, decoded⟩

meta def tryStepFastNtt15? (dCache : IO.Ref (ExprMap Expr)) (hspAlignExpr? : Option Expr)
    (mvarId : MVarId) (c : FastAtomFacts) : MetaM (Option MVarId) :=
  mvarId.withContext do
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``Carbon.Reaches 4 do return none
    let onExit := goalTy.getArg! 0; let pcOrig := goalTy.getArg! 1; let P := goalTy.getArg! 2; let post := goalTy.getArg! 3
    let some (plExpr, atomIdExpr, curOff, hPcEq?) ← Carbon.SymExecImpl.parseAtomPc? pcOrig | return none
    let kWord := curOff / 4
    if curOff % 4 != 0 || curOff + 4 > c.atomLen || kWord >= c.decoded.size then return none
    let some (inst, instExpr, hDecLit) := c.decoded[kWord]! | return none
    let flat ← Carbon.flattenSepConj P
    let some (atomExpr, ctx0, hCode0, _, ctxIdxs0) ←
      (try some <$> Carbon.SymExecImpl.resolveCodeAtomAndCtx flat.atoms plExpr atomIdExpr none catch _ => Pure.pure none) | return none
    if c.atomExpr != atomExpr then return none
    let wLit := c.wordLits[kWord]!; let (regsIdx, rbExpr) ← Carbon.SymExecImpl.findRegsOwnInAtoms flat.atoms ctxIdxs0
    let rbC := rbExpr.cleanupAnnotations
    if !(rbC.isAppOfArity ``Carbon.MachineRegs.mk 35 && (rbC.getArg! 34).cleanupAnnotations.isAppOfArity ``Carbon.SimdRegs.mk 32) then return none
    let f34 := rbC.getAppArgs.extract 0 34; let svArgs := (rbC.getArg! 34).cleanupAnnotations.getAppArgs
    let baseExpr := mkApp2 (mkConst ``Carbon.ObjLink.LinkPlacement.atomAddr) plExpr (mkApp (mkConst ``Carbon.ObjLink.CodeAtom.id) atomExpr)
    let targetPc ← mkAppM ``HAdd.hAdd #[baseExpr, Carbon.SymExecImpl.mkBv64OfNat curOff]
    let hLeLit ← mkClosedDecideCached dCache (← mkAppM ``LE.le #[mkNatLit (curOff + 4), mkNatLit c.atomLen])
    let hBnd ← mkAppM ``Eq.mp #[← mkCongrArg (← mkAppM ``LE.le #[mkNatLit (curOff + 4)]) c.hAtomLenSymm, hLeLit]
    let hOffAlign ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 0)) (← mkEq (← mkAppM ``HMod.hMod #[mkNatLit curOff, mkNatLit 4]) (mkNatLit 0))
    let relocNone := mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``Carbon.ObjLink.RelocSite)
    let hNone ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkApp (mkConst ``Option [Level.zero]) (mkConst ``Carbon.ObjLink.RelocSite)) relocNone)
      (mkApp3 (mkConst ``Eq [Level.one]) (mkApp (mkConst ``Option [Level.zero]) (mkConst ``Carbon.ObjLink.RelocSite)) (mkApp2 (mkConst ``Carbon.ObjLink.relocSiteAt) (mkApp (mkConst ``Carbon.ObjLink.CodeAtom.relocs) atomExpr) (mkNatLit curOff)) relocNone)
    let hMul4 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit curOff)) (← mkEq (← mkAppM ``HMul.hMul #[mkNatLit 4, mkNatLit kWord]) (mkNatLit curOff))
    let hLookup ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkApp (mkConst ``BitVec) (mkNatLit 32)) wLit)
      (← mkEq (mkApp2 (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.lookup) c.treeE (mkNatLit kWord)) wLit)
    let hDec := mkAppN (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.decode_of_checkWordTree)
      #[c.bytesExpr, c.treeE, mkNatLit kWord, mkNatLit curOff, wLit, instExpr, c.hChk, hMul4, hBnd, hLookup, hDecLit]
    let extraArgs := #[(`hctx, hCode0), (`hoff_align, hOffAlign), (`hoff_bound, hBnd), (`hnone, hNone), (`halign_atom, c.hAlignAtom), (`hdec, hDec)]
    let mkBv := fun (w n : Nat) => mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n)
    let mkRb := fun (f : Array Expr) (s : Array Expr) => mkAppN (mkConst ``Carbon.MachineRegs.mk) (f.push (mkAppN (mkConst ``Carbon.SimdRegs.mk) s))
    let bv64Ty := mkApp (mkConst ``BitVec) (mkNatLit 64); let bv128Ty := mkApp (mkConst ``BitVec) (mkNatLit 128)
    let fastFinishRb := fun (contGoal : MVarId) (rbNorm : Expr) =>
      contGoal.withContext do
        let gTy := (← instantiateMVars (← contGoal.getType)).cleanupAnnotations
        let preR := (gTy.getArg! 2).cleanupAnnotations; let pcRaw := gTy.getArg! 1; let rest1 := (preR.getArg! 1).cleanupAnnotations
        let rbRaw := (rest1.getArg! 0).cleanupAnnotations.getArg! 0
        let curE := Carbon.SymExecImpl.mkBv64OfNat curOff; let nextE := Carbon.SymExecImpl.mkBv64OfNat (curOff + 4)
        let pcNorm ← mkAppM ``HAdd.hAdd #[baseExpr, nextE]
        let hPc ← mkExpectedTypeHint (mkAppN (mkConst ``pc_step4) #[baseExpr, curE, nextE, mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Ty nextE]) (← mkEq pcRaw pcNorm)
        let hRb ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Carbon.MachineRegs) rbNorm) (← mkEq rbRaw rbNorm)
        let newPre := mkApp2 (mkConst ``Carbon.sepConj) (preR.getArg! 0) (mkApp2 (mkConst ``Carbon.sepConj) (mkApp (mkConst ``Carbon.regsOwn) rbNorm) (rest1.getArg! 1))
        let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) (gTy.getArg! 0) pcNorm newPre (gTy.getArg! 3))
        contGoal.assign (mkAppN (mkConst ``Carbon.Reaches.congr_pc_regs_ctx) #[gTy.getArg! 0, pcRaw, pcNorm, preR.getArg! 0, rest1.getArg! 1, rbRaw, rbNorm, gTy.getArg! 3, hPc, hRb, mNext])
        return mNext.mvarId!
    let mut pureHit? : Option (Expr × Expr) := none
    match inst with
    | .simdThreeSame true false 1#2 rm 16#5 rn rd =>
      pureHit? := some (mkAppN (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.evalPure_simdAdd8h) #[targetPc, mkBv 5 rm.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr],
        mkRb f34 (svArgs.set! rd.toNat (mkApp2 (mkConst ``simdAdd8h) svArgs[rn.toNat]! svArgs[rm.toNat]!)))
    | .simdThreeSame true true 1#2 rm 16#5 rn rd =>
      pureHit? := some (mkAppN (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.evalPure_simdSub8h) #[targetPc, mkBv 5 rm.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr],
        mkRb f34 (svArgs.set! rd.toNat (mkApp2 (mkConst ``simdSub8h) svArgs[rn.toNat]! svArgs[rm.toNat]!)))
    | .simdThreeSame true false 1#2 rm 18#5 rn rd =>
      pureHit? := some (mkAppN (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.evalPure_simdMla8h) #[targetPc, mkBv 5 rm.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr],
        mkRb f34 (svArgs.set! rd.toNat (mkApp3 (mkConst ``simdMla8h) svArgs[rd.toNat]! svArgs[rn.toNat]! svArgs[rm.toNat]!)))
    | .simdThreeSame true false 1#2 rm 19#5 rn rd =>
      pureHit? := some (mkAppN (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.evalPure_simdMul8h) #[targetPc, mkBv 5 rm.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr],
        mkRb f34 (svArgs.set! rd.toNat (mkApp2 (mkConst ``simdMul8h) svArgs[rn.toNat]! svArgs[rm.toNat]!)))
    | .simdThreeSame true false 1#2 rm 22#5 rn rd =>
      let newFpsr ← mkAppM ``HOr.hOr #[f34[33]!, mkApp3 (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.sqdmulhSatFlags) (mkBv 2 1) svArgs[rn.toNat]! svArgs[rm.toNat]!]
      pureHit? := some (mkAppN (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.evalPure_simdSqdmulh8h) #[targetPc, mkBv 5 rm.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr],
        mkRb (f34.set! 33 newFpsr) (svArgs.set! rd.toNat (mkApp2 (mkConst ``simdSqdmulh8h) svArgs[rn.toNat]! svArgs[rm.toNat]!)))
    | .simdImmShift true false 3#4 7#3 0#5 rn rd =>
      pureHit? := some (mkAppN (mkConst ``evalPure_simdSshr8h_1) #[targetPc, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr],
        mkRb f34 (svArgs.set! rd.toNat (mkApp2 (mkConst ``simdSshr8h) svArgs[rn.toNat]! (mkNatLit 1))))
    | .simdImmShift true false 2#4 5#3 0#5 rn rd =>
      pureHit? := some (mkAppN (mkConst ``evalPure_simdSshr8h_11) #[targetPc, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr],
        mkRb f34 (svArgs.set! rd.toNat (mkApp2 (mkConst ``simdSshr8h) svArgs[rn.toNat]! (mkNatLit 11))))
    | .simdImmShift true op 0#4 immb opc rn rd =>
      if LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm.isModImmConstOpc op opc then
        let cLit := mkApp (mkConst ``dup8x16) (mkBv 16 ((LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm.modImmConst128 op immb opc rn).toNat % 65536))
        let opE := if op then mkConst ``Bool.true else mkConst ``Bool.false
        let hOpc ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
          (← mkEq (mkApp2 (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm.isModImmConstOpc) opE (mkBv 5 opc.toNat)) (mkConst ``Bool.true))
        let hC ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Ty cLit)
          (← mkEq (mkApp4 (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm.modImmConst128) opE (mkBv 3 immb.toNat) (mkBv 5 opc.toNat) (mkBv 5 rn.toNat)) cLit)
        pureHit? := some (mkAppN (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm.evalPure_simdModImm_const)
          #[targetPc, opE, mkBv 3 immb.toNat, mkBv 5 opc.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr, cLit, hOpc, hC], mkRb f34 (svArgs.set! rd.toNat cLit))
    | .moveWide .W32 .MOVZ rd imm16 0 =>
      if let some dstIdx := gprIdx? rd then if rd != .sp then
        let rdE := regToExpr rd; let hrd ← mkClosedDecideCached dCache (← mkAppM ``Ne #[rdE, mkConst ``Arm64.Reg.sp])
        pureHit? := some (mkAppN (mkConst ``evalPure_movz32_0) #[targetPc, rdE, mkBv 16 imm16.toNat, mkNatLit 0, rbExpr, hrd, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 0)],
          mkRb (f34.set! dstIdx (Carbon.SymExecImpl.mkBv64OfNat imm16.toNat)) svArgs)
    | .logicalShift .W64 .ORR rd .xzr rm .LSL 0 =>
      if let some dstIdx := gprIdx? rd then if rd != .sp then
        let srcVal? := if rm == .xzr then some (Carbon.SymExecImpl.mkBv64OfNat 0) else (gprIdx? rm).map (f34[·]!)
        if let some srcVal := srcVal? then
          let rdE := regToExpr rd; let hrd ← mkClosedDecideCached dCache (← mkAppM ``Ne #[rdE, mkConst ``Arm64.Reg.sp])
          pureHit? := some (mkAppN (mkConst ``evalPure_mov64_xzr) #[targetPc, rdE, regToExpr rm, mkNatLit 0, rbExpr, hrd, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 0)],
            mkRb (f34.set! dstIdx srcVal) svArgs)
    | .simdInsDup true false 2#5 1#4 rn rd =>
      if rn.toNat < 31 then
        if let some xBv ← Carbon.SymExecImpl.evalClosedBitVecNat? 64 f34[rn.toNat]! then
          pureHit? := some (mkAppN (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.evalPure_dup8h) #[targetPc, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr],
            mkRb f34 (svArgs.set! rd.toNat (mkApp (mkConst ``dup8x16) (mkBv 16 (xBv.toNat % 65536)))))
    | _ => Pure.pure ()
    if let some (hEval, rbN) := pureHit? then
      let (arrGoal, _) ← Carbon.SymExecImpl.rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post
        #[ctx0, mkApp (mkConst ``Carbon.regsOwn) rbExpr] flat.atoms (ctxIdxs0 ++ #[regsIdx])
      let contGoal ← Carbon.SymExecImpl.applyStepLemma arrGoal ``Carbon.ObjLink.step_atom_pure_noReloc (extraArgs.push (`heval, hEval))
      return some (← fastFinishRb contGoal rbN)
    let mkHSp := fun (base : Arm64.Reg) => do
      let chkProp ← mkEq (mkApp2 (mkConst ``Carbon.checkMemSPAligned) instExpr rbExpr) (mkConst ``Bool.true)
      if base == .sp then
        let some ha := hspAlignExpr? | Pure.pure none
        some <$> mkExpectedTypeHint (mkApp2 (mkConst ``Carbon.spAligned_of_mod16) rbExpr ha) chkProp
      else some <$> mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)) chkProp
    match inst with
    | .ldrSimd .Q128 vt (.Offset base imm) =>
      let some bIdx := gprIdx? base | return none
      let immE := Carbon.SymExecImpl.mkBv64OfNat imm.toNat; let baseE := regToExpr base
      let eaProbe ← mkAppM ``HAdd.hAdd #[f34[bIdx]!, immE]
      let mut ptsHit? : Option (Nat × Expr × Expr) := none
      for i in [0 : flat.atoms.size] do
        if i != regsIdx && !ctxIdxs0.contains i then
          let a := flat.atoms[i]!.cleanupAnnotations
          if a.isAppOfArity ``ptsTo 3 && (a.getArg! 2).cleanupAnnotations.isAppOfArity ``Arm64.leBytes128 1 &&
             (a.getArg! 0 == eaProbe || (← withReducible (isDefEq (a.getArg! 0) eaProbe))) then
            ptsHit? := some (i, a.getArg! 0, (a.getArg! 2).cleanupAnnotations.getArg! 0); break
      let some (ptsIdx, pAddr, oldVal) := ptsHit? | return none
      let some hSp ← mkHSp base | return none
      let hAddr ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Ty pAddr) (← mkEq (← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``Carbon.MachineRegs.readReg64) rbExpr baseE, immE]) pAddr)
      let (arrGoal, _) ← Carbon.SymExecImpl.rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post
        #[ctx0, mkApp (mkConst ``Carbon.regsOwn) rbExpr, flat.atoms[ptsIdx]!] flat.atoms (ctxIdxs0 ++ #[regsIdx, ptsIdx])
      let hAd := mkAppN (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.evalMemReadAddr_ldrQ128_addr) #[targetPc, mkBv 5 vt.toNat, baseE, immE, pAddr, rbExpr, hAddr]
      let hFin := mkAppN (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.evalMemReadFinish_ldrQ128_leBytes128) #[targetPc, mkBv 5 vt.toNat, baseE, immE, rbExpr, oldVal]
      let contGoal ← Carbon.SymExecImpl.applyStepLemma arrGoal ``Carbon.step_atom_memRead_noReloc
        (extraArgs ++ #[(`hsp, hSp), (`had, hAd), (`hlen, mkApp (mkConst ``Carbon.length_leBytes128) oldVal), (`hfin, hFin)])
      return some (← fastFinishRb contGoal (mkRb f34 (svArgs.set! vt.toNat oldVal)))
    | .strSimd .Q128 vt (.Offset base imm) =>
      let some bIdx := gprIdx? base | return none
      let immE := Carbon.SymExecImpl.mkBv64OfNat imm.toNat; let baseE := regToExpr base
      let eaProbe ← mkAppM ``HAdd.hAdd #[f34[bIdx]!, immE]
      let mut hit? : Option (Nat × Expr × Option Expr) := none
      for i in [0 : flat.atoms.size] do
        if i != regsIdx && !ctxIdxs0.contains i then
          let a := flat.atoms[i]!.cleanupAnnotations
          if a.isAppOfArity ``ptsToUninit 2 && (a.getArg! 0 == eaProbe || (← withReducible (isDefEq (a.getArg! 0) eaProbe))) then
            hit? := some (i, a.getArg! 0, none); break
          if a.isAppOfArity ``ptsTo 3 && (a.getArg! 2).cleanupAnnotations.isAppOfArity ``Arm64.leBytes128 1 &&
             (a.getArg! 0 == eaProbe || (← withReducible (isDefEq (a.getArg! 0) eaProbe))) then
            hit? := some (i, a.getArg! 0, some ((a.getArg! 2).cleanupAnnotations.getArg! 0)); break
      let some (ptsIdx, pAddr, oldVal?) := hit? | return none
      let newVal := svArgs[vt.toNat]!
      let some hSp ← mkHSp base | return none
      let hAddr ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Ty pAddr) (← mkEq (← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``Carbon.MachineRegs.readReg64) rbExpr baseE, immE]) pAddr)
      let hVal ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Ty newVal) (← mkEq (mkApp2 (mkConst ``Carbon.MachineRegs.readVReg128) rbExpr (mkBv 5 vt.toNat)) newVal)
      let (arrGoal, _) ← Carbon.SymExecImpl.rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post
        #[ctx0, mkApp (mkConst ``Carbon.regsOwn) rbExpr, flat.atoms[ptsIdx]!] flat.atoms (ctxIdxs0 ++ #[regsIdx, ptsIdx])
      let hEv := mkAppN (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.evalMemWrite_strQ128_addr) #[targetPc, mkBv 5 vt.toNat, baseE, immE, pAddr, rbExpr, newVal, hAddr, hVal]
      let contGoal ← if let some oldV := oldVal? then
          Carbon.SymExecImpl.applyStepLemma arrGoal ``Carbon.step_atom_memWrite_ptsTo_noReloc (extraArgs ++ #[(`hsp, hSp), (`heval, hEv), (`hlen, mkApp2 (mkConst ``single128_len_eq) oldV newVal)])
        else Carbon.SymExecImpl.applyStepLemma arrGoal ``Carbon.step_atom_memWrite_uninit_exact_noReloc (extraArgs ++ #[(`hsp, hSp), (`heval, hEv), (`haddr, mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Ty pAddr), (`hlen, mkApp (mkConst ``Carbon.length_leBytes128) newVal)])
      return some (← fastFinishRb contGoal rbExpr)
    | .ldpSimd .Q128 vt1 vt2 (.Offset base imm) =>
      let some bIdx := gprIdx? base | return none
      let immE := Carbon.SymExecImpl.mkBv64OfNat imm.toNat; let baseE := regToExpr base
      let eaProbe ← mkAppM ``HAdd.hAdd #[f34[bIdx]!, immE]
      let mut ptsHit? : Option (Nat × Expr × Expr × Expr) := none
      for i in [0 : flat.atoms.size] do
        if i != regsIdx && !ctxIdxs0.contains i then
          if let some (pAddr, v1, v2) := parsePairPtsTo? flat.atoms[i]! then
            if pAddr == eaProbe || (← withReducible (isDefEq pAddr eaProbe)) then ptsHit? := some (i, pAddr, v1, v2); break
      let some (ptsIdx, pAddr, oldV1, oldV2) := ptsHit? | return none
      let some hSp ← mkHSp base | return none
      let hAddr ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Ty pAddr) (← mkEq (← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``Carbon.MachineRegs.readReg64) rbExpr baseE, immE]) pAddr)
      let (arrGoal, _) ← Carbon.SymExecImpl.rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post
        #[ctx0, mkApp (mkConst ``Carbon.regsOwn) rbExpr, flat.atoms[ptsIdx]!] flat.atoms (ctxIdxs0 ++ #[regsIdx, ptsIdx])
      let hAd := mkAppN (mkConst ``evalMemReadAddr_ldpQ128_addr) #[targetPc, mkBv 5 vt1.toNat, mkBv 5 vt2.toNat, baseE, immE, pAddr, rbExpr, hAddr]
      let hFin := mkAppN (mkConst ``evalMemReadFinish_ldpQ128_pair) #[targetPc, mkBv 5 vt1.toNat, mkBv 5 vt2.toNat, baseE, immE, rbExpr, oldV1, oldV2]
      let contGoal ← Carbon.SymExecImpl.applyStepLemma arrGoal ``Carbon.step_atom_memRead_noReloc
        (extraArgs ++ #[(`hsp, hSp), (`had, hAd), (`hlen, mkApp2 (mkConst ``pair128_length) oldV1 oldV2), (`hfin, hFin)])
      return some (← fastFinishRb contGoal (mkRb f34 ((svArgs.set! vt1.toNat oldV1).set! vt2.toNat oldV2)))
    | .stpSimd .Q128 vt1 vt2 (.Offset base imm) =>
      let some bIdx := gprIdx? base | return none
      let immE := Carbon.SymExecImpl.mkBv64OfNat imm.toNat; let baseE := regToExpr base
      let eaProbe ← mkAppM ``HAdd.hAdd #[f34[bIdx]!, immE]
      let mut ptsHit? : Option (Nat × Expr × Expr × Expr) := none
      for i in [0 : flat.atoms.size] do
        if i != regsIdx && !ctxIdxs0.contains i then
          if let some (pAddr, v1, v2) := parsePairPtsTo? flat.atoms[i]! then
            if pAddr == eaProbe || (← withReducible (isDefEq pAddr eaProbe)) then ptsHit? := some (i, pAddr, v1, v2); break
      let some (ptsIdx, pAddr, oldV1, oldV2) := ptsHit? | return none
      let some hSp ← mkHSp base | return none
      let hAddr ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Ty pAddr) (← mkEq (← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``Carbon.MachineRegs.readReg64) rbExpr baseE, immE]) pAddr)
      let (arrGoal, _) ← Carbon.SymExecImpl.rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post
        #[ctx0, mkApp (mkConst ``Carbon.regsOwn) rbExpr, flat.atoms[ptsIdx]!] flat.atoms (ctxIdxs0 ++ #[regsIdx, ptsIdx])
      let nV1 := svArgs[vt1.toNat]!; let nV2 := svArgs[vt2.toNat]!
      let hV1 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Ty nV1) (← mkEq (mkApp2 (mkConst ``Carbon.MachineRegs.readVReg128) rbExpr (mkBv 5 vt1.toNat)) nV1)
      let hV2 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Ty nV2) (← mkEq (mkApp2 (mkConst ``Carbon.MachineRegs.readVReg128) rbExpr (mkBv 5 vt2.toNat)) nV2)
      let hEv := mkAppN (mkConst ``evalMemWrite_stpQ128_addr) #[targetPc, mkBv 5 vt1.toNat, mkBv 5 vt2.toNat, baseE, immE, pAddr, rbExpr, nV1, nV2, hAddr, hV1, hV2]
      let contGoal ← Carbon.SymExecImpl.applyStepLemma arrGoal ``Carbon.step_atom_memWrite_ptsTo_noReloc
        (extraArgs ++ #[(`hsp, hSp), (`heval, hEv), (`hlen, mkApp4 (mkConst ``pair128_len_eq) oldV1 oldV2 nV1 nV2)])
      return some (← fastFinishRb contGoal rbExpr)
    | _ => return none

meta def nttRunCachedTo (cached? : Option FastAtomFacts) (stopOff : Nat) (allowFallback : Bool := false) : TacticM Unit :=
  withMainContext do
    let some c := cached? | throwError "nttRunCachedTo: no cached atom facts"
    let hspAlignExpr? ← try some <$> getFVarFromUserName `hsp_align catch _ => Pure.pure none
    let dCache ← IO.mkRef ({} : ExprMap Expr); let g0 ← getMainGoal
    let gDone ← Carbon.SymExecImpl.withStepperRecDepth <| Carbon.SymExecImpl.withDeepSliceMode do
      let mut curGoal := g0
      let initBaseExpr ← curGoal.withContext do
        let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
        let some (initPl, initAtomId, _, _) ← Carbon.SymExecImpl.parseAtomPc? (goalTy.getArg! 1) | throwError "nttRunCachedTo: bad PC"
        Pure.pure (mkApp2 (mkConst ``Carbon.ObjLink.LinkPlacement.atomAddr) initPl initAtomId)
      for _ in [0 : 12] do
        if (← Carbon.BlockChunkImpl.isGoalAtAtomStopOff curGoal initBaseExpr stopOff) then break
        curGoal ← curGoal.withContext do
          let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
          let onExit := goalTy.getArg! 0; let pc0 := goalTy.getArg! 1; let P0 := goalTy.getArg! 2; let post := goalTy.getArg! 3
          let bv64Ty := mkApp (mkConst ``BitVec) (mkNatLit 64)
          let mPcNext ← mkFreshExprMVar bv64Ty; let mPNext ← mkFreshExprMVar (mkConst ``Carbon.SepProp)
          let midPost := Expr.lam `pc' bv64Ty (mkApp2 (mkConst ``Carbon.sepConj)
            (mkApp (mkConst ``Carbon.pure) (mkApp3 (mkConst ``Eq [Level.one]) bv64Ty (.bvar 0) mPcNext)) mPNext) .default
          let rawChunkTy := mkApp4 (mkConst ``Carbon.Reaches) onExit pc0 P0 midPost
          let mChunk ← mkFreshExprSyntheticOpaqueMVar rawChunkTy; let mut subGoal := mChunk.mvarId!
          for _ in [0 : 64] do
            if (← Carbon.BlockChunkImpl.isGoalAtAtomStopOff subGoal initBaseExpr stopOff) then break
            if let some g' ← tryStepFastNtt15? dCache hspAlignExpr? subGoal c then subGoal := g'
            else if allowFallback then subGoal ← Carbon.SymExecImpl.symStepCore subGoal (isAutoLoop := true)
            else subGoal.withContext do
              let sgTy := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
              let offOpt := (← Carbon.SymExecImpl.parseAtomPc? (sgTy.getArg! 1)).map (·.2.2.1)
              let decOpt := offOpt.bind (fun o => c.decoded[o / 4]?.bind (·.map (·.2)))
              throwError "nttRunCachedTo: unsupported at off={offOpt} dec={decOpt}"
          subGoal ← Carbon.SymExecImpl.finishStepCont subGoal (Carbon.SymExecImpl.mkBv64OfNat 0) 0 (normPcAndRegs := false) (reassocPre := true)
          let (pcEnd, PEnd) ← subGoal.withContext do
            let endTy := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
            let pcE := endTy.getArg! 1; let pE := endTy.getArg! 2
            let _ ← isDefEq mPcNext pcE; let _ ← isDefEq mPNext pE
            subGoal.assign (mkApp3 (mkConst ``Carbon.Reaches.refl) onExit pcE pE)
            Pure.pure (← instantiateMVars pcE, ← instantiateMVars pE)
          let chunkPrf ← instantiateMVars mChunk; let chunkTy ← instantiateMVars rawChunkTy
          let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit pcEnd PEnd post)
          curGoal.assign (mkApp (Expr.lam `_hChunk chunkTy
            (mkAppN (mkConst ``Carbon.Reaches.cut_at) #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]) .default) chunkPrf)
          Pure.pure mNext.mvarId!
      unless (← Carbon.BlockChunkImpl.isGoalAtAtomStopOff curGoal initBaseExpr stopOff) do throwError "nttRunCachedTo: did not reach {stopOff}"
      return curGoal
    replaceMainGoal [gDone]

end MetaNorm

/-! ## 2. Sub-Atom Slices & Spilled Constant Stack Predicate -/

@[expose] def ntt15Part1Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x06dc 0x06c4

@[expose] def ntt15Part1SubAtom : CodeAtom := subAtom 510 ntt15Part1Bytes

@[expose] def ntt15Part2Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x0da0 0x0704

@[expose] def ntt15Part2SubAtom : CodeAtom := subAtom 520 ntt15Part2Bytes

@[expose] def Ntt15HighSpills (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x840#64) .full (leBytes128 (dup8x16 0xbeca#16)) ∗ ptsTo (sp + 0x850#64) .full (leBytes128 (dup8x16 0x6e1f#16)) ∗
  ptsTo (sp + 0x860#64) .full (leBytes128 (dup8x16 0x011f#16)) ∗ ptsTo (sp + 0x870#64) .full (leBytes128 (dup8x16 0xcf8e#16)) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 (dup8x16 0x058e#16)) ∗ ptsTo (sp + 0x890#64) .full (leBytes128 (dup8x16 0x34d5#16)) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (dup8x16 0x05d5#16)) ∗ ptsTo (sp + 0x8b0#64) .full (leBytes128 (dup8x16 0x0313#16)) ∗
  ptsTo (sp + 0x8c0#64) .full (leBytes128 (dup8x16 0xfa13#16)) ∗ ptsTo (sp + 0x8d0#64) .full (leBytes128 (dup8x16 0x3999#16)) ∗
  ptsTo (sp + 0x8e0#64) .full (leBytes128 (dup8x16 0xfe99#16)) ∗ ptsTo (sp + 0x900#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗
  ptsTo (sp + 0x910#64) .full (leBytes128 (dup8x16 0x7b0a#16)) ∗ ptsTo (sp + 0x920#64) .full (leBytes128 (dup8x16 0xfd0a#16)) ∗
  ptsToUninit (sp + 0x930#64) 16 ∗ ptsToUninit (sp + 0x940#64) 16

@[expose] def Ntt15ConstStack (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x250#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)) ∗ Ntt15HighSpills sp

theorem cst16_off3d0_eq_leBytes128 :
    libcrux_ml_kem_cst16_off3d0Atom.bytes = leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0) := by decide

/-! ## 3. Stages 1–5 Two-Half Sub-Atom & Parent Segment Contract (`[0x06dc .. 0x14a4]`) -/

attribute [local irreducible] PolyVec128 neonNttStage16 simdMontMul8h simdAdd8h simdSub8h simdMla8h simdSshr8h simdSqdmulh8h simdMul8h

private def ntt15MidVecs (p0 s2 s3 : Poly16) (i : Fin 32) : BitVec 128 :=
  match Nat.ble (i.val + 1) 16, Nat.ble (i.val + 1) 24 with
  | true, _ => PolyVec128 s3 i | false, true => PolyVec128 s2 i | false, false => PolyVec128 p0 i

private def ntt15MidSimdInv (s2 s3 : Poly16) (sr0 sr : SimdRegs) : Prop :=
  sr.v0 = PolyVec128 s2 ⟨25, by decide⟩ ∧ sr.v1 = PolyVec128 s2 ⟨27, by decide⟩ ∧ sr.v2 = PolyVec128 s3 ⟨20, by decide⟩ ∧ sr.v3 = dup8x16 0x00ca#16 ∧
  sr.v4 = PolyVec128 s3 ⟨17, by decide⟩ ∧ sr.v5 = PolyVec128 s2 ⟨24, by decide⟩ ∧ sr.v6 = PolyVec128 s2 ⟨31, by decide⟩ ∧ sr.v7 = PolyVec128 s2 ⟨30, by decide⟩ ∧
  sr.v8 = dup8x16 0x0d01#16 ∧ sr.v9 = sr0.v9 ∧ sr.v10 = sr0.v10 ∧ sr.v11 = sr0.v11 ∧ sr.v12 = sr0.v12 ∧ sr.v13 = PolyVec128 s2 ⟨26, by decide⟩ ∧
  sr.v16 = PolyVec128 s2 ⟨17, by decide⟩ ∧ sr.v17 = PolyVec128 s2 ⟨29, by decide⟩ ∧ sr.v18 = PolyVec128 s2 ⟨28, by decide⟩ ∧
  sr.v19 = simdMontMul8h (PolyVec128 s2 ⟨22, by decide⟩) (dup8x16 (zetaTableAt 6)) ∧ sr.v20 = simdSshr8h (simdSqdmulh8h (PolyVec128 s2 ⟨23, by decide⟩) (dup8x16 0x011f#16)) 1 ∧
  sr.v21 = simdMontMul8h (PolyVec128 s2 ⟨21, by decide⟩) (dup8x16 (zetaTableAt 6)) ∧ sr.v22 = PolyVec128 s3 ⟨16, by decide⟩ ∧ sr.v26 = dup8x16 0xae55#16 ∧
  sr.v27 = simdSshr8h (simdSqdmulh8h (simdMul8h (PolyVec128 s2 ⟨23, by decide⟩) (dup8x16 0x6e1f#16)) (dup8x16 0x0d01#16)) 1 ∧
  sr.v28 = simdMul8h (PolyVec128 s2 ⟨28, by decide⟩) (dup8x16 0xbeca#16) ∧ sr.v29 = dup8x16 0xbeca#16

private theorem step_ntt15_part1 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {sp x21 x23 : BitVec 64} {p0 s1 s2 s3 s4 s5 : Poly16}
    {R : SepProp} {post : BitVec 64 → SepProp} (hp0 : p0.size = 256)
    (hs1 : s1 = (neonNttStage16 128 1 p0).1) (hs2 : s2 = (neonNttStage16 64 2 s1).1)
    (hs3 : s3 = (neonNttStage16 32 4 s2).1) (hs4 : s4 = (neonNttStage16 16 8 s3).1) (hs5 : s5 = (neonNttStage16 8 16 s4).1)
    (hsp_align : sp.toNat % 16 = 0) (hx21_align : x21.toNat % 16 = 0)
    (hsp_bnd : sp.toNat + 0x950 ≤ 2 ^ 64) (hx21_bnd : x21.toNat + 0x200 ≤ 2 ^ 64)
    (hsp : rb.sp = sp) (hx21 : rb.x21 = x21) (hx23 : rb.x23 = x23)
    (hNext : ∀ (rbM : MachineRegs),
      rbM.sp = sp → rbM.x8 = 0#64 → rbM.x9 = 0x6c6e#64 → rbM.x19 = rb.x19 → rbM.x20 = rb.x20 →
      rbM.x21 = x21 → rbM.x22 = rb.x22 → rbM.x23 = x23 → rbM.x24 = rb.x24 → rbM.x25 = rb.x25 →
      rbM.x26 = rb.x26 → rbM.x27 = rb.x27 → rbM.x28 = rb.x28 → rbM.x29 = rb.x29 →
      ntt15MidSimdInv s2 s3 rb.simd rbM.simd →
      Reaches onExit (pl.atomAddr ntt15Part1SubAtom.id + 0x06c4#64)
        (CodeAtomLoaded ntt15Part1SubAtom pl ∗ regsOwn rbM ∗
          Ntt15ConstStack sp ∗ vec16PairsFrom x21 .full (ntt15MidVecs p0 s2 s3) 0 16 ∗ R) post) :
    Reaches onExit (pl.atomAddr ntt15Part1SubAtom.id)
      (CodeAtomLoaded ntt15Part1SubAtom pl ∗ regsOwn rb ∗
        Ntt15ConstStack sp ∗ vec16PairsFrom x21 .full (PolyVec128 p0) 0 16 ∗ R) post := by
  have _ := hs5; have hp1 := hs1 ▸ neonNttStage16_size (len := 128) 1 hp0 (by decide) (by decide); have hp2 := hs2 ▸ neonNttStage16_size (len := 64) 2 hp1 (by decide) (by decide)
  have hp3 := hs3 ▸ neonNttStage16_size (len := 32) 4 hp2 (by decide) (by decide); have hp4 := hs4 ▸ neonNttStage16_size (len := 16) 8 hp3 (by decide) (by decide)
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, rx21, x22, rx23, x24, x25, x26, x27, x28, x29, x30, rsp, pst, fpsr,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hsp hx21 hx23 hNext; subst hsp hx21 hx23; dsimp only [Ntt15ConstStack, Ntt15HighSpills, vec16PairsFrom]
  run_tac (do
    let cached? ← buildFastAtomFacts? (← getMainGoal); nttRunCachedTo cached? 0x06c4
    nttNormPairs5Tac [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 29] `p0 `hp0 `s1 `hs1 `hp1 `s2 `hs2 `hp2 `s3 `hs3 `hp3 `s4 `hs4 `hp4 `s5 `hs5)
  refine reaches_forget_leBytes128 (addr := rsp + 0x930#64) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_leBytes128 (addr := rsp + 0x940#64) (by sep_frame; exact Entails.rfl) ?_
  refine (show ∀ {a b ctx rest : SepProp} {r : MachineRegs}, (let rbCur := r; Reaches onExit _ (a ∗ b ∗ (ctx ∗ regsOwn rbCur ∗ rest)) post) → Reaches onExit _ (a ∗ b ∗ (ctx ∗ regsOwn r ∗ rest)) post from fun k => k) ?_; intro rbCur
  refine Reaches.mono_pre ?_ (hNext rbCur rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  dsimp only [Ntt15ConstStack, Ntt15HighSpills, vec16PairsFrom, ntt15MidVecs, Nat.ble]; sep_perm

private theorem step_ntt15_part2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rbM : MachineRegs} {sr0 : SimdRegs} {sp x21 x23 : BitVec 64}
    {p0 s1 s2 s3 s4 s5 : Poly16} {R : SepProp} {post : BitVec 64 → SepProp} (hp0 : p0.size = 256)
    (hs1 : s1 = (neonNttStage16 128 1 p0).1) (hs2 : s2 = (neonNttStage16 64 2 s1).1)
    (hs3 : s3 = (neonNttStage16 32 4 s2).1) (hs4 : s4 = (neonNttStage16 16 8 s3).1) (hs5 : s5 = (neonNttStage16 8 16 s4).1)
    (hsp_align : sp.toNat % 16 = 0) (hx21_align : x21.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x260 ≤ 2 ^ 64) (hx21_bnd : x21.toNat + 0x200 ≤ 2 ^ 64)
    (hsp : rbM.sp = sp) (hx8 : rbM.x8 = 0#64) (hx9 : rbM.x9 = 0x6c6e#64) (hx21 : rbM.x21 = x21) (hx23 : rbM.x23 = x23)
    (hMid : ntt15MidSimdInv s2 s3 sr0 rbM.simd)
    (hNext : ∀ (rb1 : MachineRegs),
      rb1.sp = sp → rb1.x8 = 0#64 → rb1.x9 = x23 → rb1.x19 = rbM.x19 → rb1.x20 = rbM.x20 → rb1.x21 = x21 → rb1.x22 = rbM.x22 →
      rb1.x23 = x23 → rb1.x24 = rbM.x24 → rb1.x25 = rbM.x25 → rb1.x26 = rbM.x26 → rb1.x27 = rbM.x27 → rb1.x28 = rbM.x28 → rb1.x29 = rbM.x29 →
      rb1.simd.v6 = word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0 → rb1.simd.v8 = dup8x16 0x0d01#16 →
      rb1.simd.v9 = sr0.v9 → rb1.simd.v10 = sr0.v10 → rb1.simd.v11 = sr0.v11 → rb1.simd.v12 = sr0.v12 →
      Reaches onExit (pl.atomAddr ntt15Part2SubAtom.id + 0x0704#64)
        (CodeAtomLoaded ntt15Part2SubAtom pl ∗ regsOwn rb1 ∗ ptsTo (sp + 0x250#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)) ∗ vec16PairsFrom x21 .full (PolyVec128 s5) 0 16 ∗ R) post) :
    Reaches onExit (pl.atomAddr ntt15Part2SubAtom.id)
      (CodeAtomLoaded ntt15Part2SubAtom pl ∗ regsOwn rbM ∗ ptsTo (sp + 0x250#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)) ∗ vec16PairsFrom x21 .full (ntt15MidVecs p0 s2 s3) 0 16 ∗ R) post := by
  have _ := hs5; have hp1 := hs1 ▸ neonNttStage16_size (len := 128) 1 hp0 (by decide) (by decide); have hp2 := hs2 ▸ neonNttStage16_size (len := 64) 2 hp1 (by decide) (by decide)
  have hp3 := hs3 ▸ neonNttStage16_size (len := 32) 4 hp2 (by decide) (by decide); have hp4 := hs4 ▸ neonNttStage16_size (len := 16) 8 hp3 (by decide) (by decide)
  rcases rbM with ⟨x0, x1, x2, x3, x4, x5, x6, x7, rx8, rx9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, rx21, x22, rx23, x24, x25, x26, x27, x28, x29, x30, rsp, pst, fpsr,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only [MachineRegs.sp, MachineRegs.x8, MachineRegs.x9, MachineRegs.x21, MachineRegs.x23, MachineRegs.simd, ntt15MidSimdInv] at hsp hx8 hx9 hx21 hx23 hMid hNext
  rcases hMid with ⟨mv0, mv1, mv2, mv3, mv4, mv5, mv6, mv7, mv8, mv9, mv10, mv11, mv12, mv13, mv16, mv17, mv18, mv19, mv20, mv21, mv22, mv26, mv27, mv28, mv29⟩
  subst hsp hx8 hx9 hx21 hx23 mv0 mv1 mv2 mv3 mv4 mv5 mv6 mv7 mv8 mv9 mv10 mv11 mv12 mv13 mv16 mv17 mv18 mv19 mv20 mv21 mv22 mv26 mv27 mv28 mv29
  dsimp only [vec16PairsFrom, ntt15MidVecs, Nat.ble]
  run_tac (do
    let cached? ← buildFastAtomFacts? (← getMainGoal); nttRunCachedTo cached? 0x0414
    nttNormPairs5Tac [1, 3, 4, 5, 6, 16, 17, 18, 19, 20, 22, 24, 25] `p0 `hp0 `s1 `hs1 `hp1 `s2 `hs2 `hp2 `s3 `hs3 `hp3 `s4 `hs4 `hp4 `s5 `hs5
    nttRunCachedTo cached? 0x0704; nttNormPairs5Tac [] `p0 `hp0 `s1 `hs1 `hp1 `s2 `hs2 `hp2 `s3 `hs3 `hp3 `s4 `hs4 `hp4 `s5 `hs5)
  refine (show ∀ {ctx rest : SepProp} {r : MachineRegs}, (let rbCur := r; Reaches onExit _ (ctx ∗ regsOwn rbCur ∗ rest) post) → Reaches onExit _ (ctx ∗ regsOwn r ∗ rest) post from fun k => k) ?_; intro rbCur
  refine Reaches.mono_pre ?_ (hNext rbCur rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  dsimp only [vec16PairsFrom]; sep_perm

/-- Parent-atom contract `[0x06dc .. 0x14a4]` for Stages 1–5 of `ct1` forward NEON `NTT`. -/
theorem step_ntt15 {onExit : ProcessOutcome → Prop}
    {pl0 : LinkPlacement} {rb : MachineRegs} {sp x21 x23 : BitVec 64} {p0 : Poly16}
    {R : SepProp} {post : BitVec 64 → SepProp} (hp0 : p0.size = 256)
    (hsp_align : sp.toNat % 16 = 0) (hx21_align : x21.toNat % 16 = 0)
    (hsp_bnd : sp.toNat + 0x950 ≤ 2 ^ 64) (hx21_bnd : x21.toNat + 0x200 ≤ 2 ^ 64)
    (hsp : rb.sp = sp) (hx21 : rb.x21 = x21) (hx23 : rb.x23 = x23)
    (hNext : ∀ (s5 : Poly16) (rb1 : MachineRegs),
      s5.size = 256 →
      s5 = (neonNttStage16 8 16 (neonNttStage16 16 8 (neonNttStage16 32 4 (neonNttStage16 64 2 (neonNttStage16 128 1 p0).1).1).1).1).1 →
      rb1.sp = sp → rb1.x8 = 0#64 → rb1.x9 = x23 → rb1.x19 = rb.x19 → rb1.x20 = rb.x20 →
      rb1.x21 = x21 → rb1.x22 = rb.x22 → rb1.x23 = x23 → rb1.x24 = rb.x24 → rb1.x25 = rb.x25 →
      rb1.x26 = rb.x26 → rb1.x27 = rb.x27 → rb1.x28 = rb.x28 → rb1.x29 = rb.x29 →
      rb1.simd.v6 = word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0 →
      rb1.simd.v8 = dup8x16 0x0d01#16 → rb1.simd.v9 = rb.simd.v9 →
      rb1.simd.v10 = rb.simd.v10 → rb1.simd.v11 = rb.simd.v11 → rb1.simd.v12 = rb.simd.v12 →
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x14a4#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb1 ∗
          Ntt15ConstStack sp ∗ vec16PairsFrom x21 .full (PolyVec128 s5) 0 16 ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x06dc#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb ∗
        Ntt15ConstStack sp ∗ vec16PairsFrom x21 .full (PolyVec128 p0) 0 16 ∗ R) post := by
  set s1 := (neonNttStage16 128 1 p0).1 with hs1; set s2 := (neonNttStage16 64 2 s1).1 with hs2
  set s3 := (neonNttStage16 32 4 s2).1 with hs3; set s4 := (neonNttStage16 16 8 s3).1 with hs4; set s5 := (neonNttStage16 8 16 s4).1 with hs5
  have hp1 := neonNttStage16_size (len := 128) 1 hp0 (by decide) (by decide); have hp2 := neonNttStage16_size (len := 64) 2 hp1 (by decide) (by decide)
  have hp3 := neonNttStage16_size (len := 32) 4 hp2 (by decide) (by decide); have hp4 := neonNttStage16_size (len := 16) 8 hp3 (by decide) (by decide)
  have hp5 := neonNttStage16_size (len := 8) 16 hp4 (by decide) (by decide)
  have hSub1 : CodeAtomLoaded decapsulateNeonAtom pl0 ⊢ CodeAtomLoaded ntt15Part1SubAtom (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x06dc#64)) :=
    codeAtomLoaded_subslice_noRelocs (len := 0x06c4) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)
  have hSub2 : CodeAtomLoaded decapsulateNeonAtom pl0 ⊢ CodeAtomLoaded ntt15Part2SubAtom (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x0da0#64)) :=
    codeAtomLoaded_subslice_noRelocs (len := 0x0704) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)
  have hDup1 : (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb ∗ Ntt15ConstStack sp ∗ vec16PairsFrom x21 .full (PolyVec128 p0) 0 16 ∗ R) ⊢
      (CodeAtomLoaded ntt15Part1SubAtom (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x06dc#64)) ∗ regsOwn rb ∗
        Ntt15ConstStack sp ∗ vec16PairsFrom x21 .full (PolyVec128 p0) 0 16 ∗ (R ∗ CodeAtomLoaded decapsulateNeonAtom pl0)) := by
    (conv => lhs; lhs; rw [Carbon.pers_dup (CodeAtomLoaded decapsulateNeonAtom pl0)])
    exact Entails.trans (Carbon.sepConj_mono (Carbon.sepConj_mono hSub1 (Entails.refl _)) (Entails.refl _)) (by sep_perm)
  refine Reaches.mono_pre hDup1 (step_ntt15_part1 (pl := shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x06dc#64))
    hp0 hs1 hs2 hs3 hs4 hs5 hsp_align hx21_align hsp_bnd hx21_bnd hsp hx21 hx23 fun rbM m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 hMid => ?_)
  dsimp only [shiftPl]; rw [show (pl0.atomAddr decapsulateNeonAtom.id + 0x06dc#64) + 0x06c4#64 = pl0.atomAddr decapsulateNeonAtom.id + 0x0da0#64 by rw [BitVec.add_assoc]; rfl]
  have hpParent : CodeAtomLoaded decapsulateNeonAtom pl0 ⊢ CodeAtomLoaded ntt15Part2SubAtom (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x0da0#64)) ∗ CodeAtomLoaded decapsulateNeonAtom pl0 := by
    (conv => lhs; rw [Carbon.pers_dup (CodeAtomLoaded decapsulateNeonAtom pl0)]); exact Carbon.sepConj_mono hSub2 (Entails.refl _)
  have hTo2 : (CodeAtomLoaded ntt15Part1SubAtom (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x06dc#64)) ∗ regsOwn rbM ∗
        Ntt15ConstStack sp ∗ vec16PairsFrom x21 .full (ntt15MidVecs p0 s2 s3) 0 16 ∗ (R ∗ CodeAtomLoaded decapsulateNeonAtom pl0)) ⊢
      (CodeAtomLoaded ntt15Part2SubAtom (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x0da0#64)) ∗ regsOwn rbM ∗
        ptsTo (sp + 0x250#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)) ∗
        vec16PairsFrom x21 .full (ntt15MidVecs p0 s2 s3) 0 16 ∗ (Ntt15HighSpills sp ∗ R ∗ CodeAtomLoaded decapsulateNeonAtom pl0)) := by
    dsimp only [Ntt15ConstStack]
    exact Entails.trans (Carbon.sepConj_mono (Entails.refl _) <| Carbon.sepConj_mono (Entails.refl _) <|
      Carbon.sepConj_mono (Entails.refl _) <| Carbon.sepConj_mono (Entails.refl _) <| Carbon.sepConj_mono (Entails.refl _) hpParent) (by sep_perm)
  refine Reaches.mono_pre hTo2 (step_ntt15_part2 (pl := shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x0da0#64))
    hp0 hs1 hs2 hs3 hs4 hs5 hsp_align hx21_align (by omega) hx21_bnd m1 m2 m3 m6 m8 hMid fun rb1 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15 k16 k17 k18 k19 k20 => ?_)
  dsimp only [shiftPl]; rw [show (pl0.atomAddr decapsulateNeonAtom.id + 0x0da0#64) + 0x0704#64 = pl0.atomAddr decapsulateNeonAtom.id + 0x14a4#64 by rw [BitVec.add_assoc]; rfl]
  exact Reaches.mono_pre (by dsimp only [Ntt15ConstStack]; sep_perm) (hNext s5 rb1 hp5 rfl k1 k2 k3 (k4.trans m4) (k5.trans m5) k6 (k7.trans m7) k8 (k9.trans m9)
    (k10.trans m10) (k11.trans m11) (k12.trans m12) (k13.trans m13) (k14.trans m14) k15 k16 k17 k18 k19 k20)

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeNtt15
