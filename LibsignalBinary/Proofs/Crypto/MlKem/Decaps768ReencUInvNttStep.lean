/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# Memoized `InvNTT` Stages 3–7 Stepper (`Decaps768ReencUInvNttStep`)

Self-contained two-slot `ldp q`/`stp q` + memoized `MetaM` `InvNTT` DAG folder (`u_invntt37_steps`,
`u_invntt_frame`, `u_norm_uninit_lits`) for `Decaps768ReencU` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNttStep

open Lean Meta Elab Tactic
open Arm64 (Reg VReg leBytes128 word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac MachineRegs Reaches SepProp flattenSepConj ptsTo regsOwn)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded relocSiteAt)
open Carbon.SymExecImpl (
  parseAtomPc? resolveCodeAtomAndCtx evalClosedBitVecNat? evalClosedNat? mkCheckedDecideProof?
  proveCheckMemSPAligned proveSpMod16Zero? tryCanonSignedAtomPc? preReduceConcreteRegs
  findRegsOwnInAtoms mkBv64OfNat rearrangeReachesGoal applyStepLemma finishStepCont
  normGoalRegsInPlace bv64Type withStepperRecDepth withDeepSliceMode fmtHexOff)
open Carbon.BlockChunkImpl (LatchMode isGoalAtAtomStopOff latchGoalRegsIfNeeded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 ext_lane16 lane16_dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSshr8h
  lane16_simdAdd8h lane16_simdSub8h lane16_simdMul8h lane16_simdSqdmulh8h lane16_simdSshr8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (zetaTableAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (simdMontMul8h lane16_simdMontMul8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (simdBarrett8h simdBarrett8h_eq_mla)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure (st0 st1 st2 st3 st4 st5 fold_stOut)

theorem simdAdd8h_comm (a b : BitVec 128) : simdAdd8h a b = simdAdd8h b a := by
  apply ext_lane16; intro i
  rw [lane16_simdAdd8h, lane16_simdAdd8h, BitVec.add_comm]

/-! ## 1. Two-Slot `ldp q`/`stp q`, GPR Move, & Twisted Montgomery Lemmas -/

theorem bind_regs2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {rb : MachineRegs}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (P ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit pc (P ∗ regsOwn rb ∗ R) post := h rb rfl

theorem bv64_add_add (b c1 c2 cSum : BitVec 64) (h : c1 + c2 = cSum) :
    (b + c1) + c2 = b + cSum := by
  subst h; exact BitVec.add_assoc b c1 c2

private theorem trunc32_zext64_16 (x : BitVec 16) :
    (x.zeroExtend 64).truncate 32 = x.zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, show i < 64 by omega, decide_true, Bool.true_and]

theorem evalPure_movz32_shift0 (pc : BitVec 64) (rd : Reg) (imm16 : BitVec 16)
    (rb : MachineRegs) (_hrd : rd ≠ .sp) :
    Carbon.evalPureInstr? pc (.moveWide .W32 .MOVZ rd imm16 0) rb =
      some (pc + 4#64, rb.writeReg32 rd (imm16.zeroExtend 32)) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalMoveWidePure,
    Carbon.MachineRegs.writeReg, Carbon.MachineRegs.writeReg32]
  simp only [BitVec.shiftLeft_zero, trunc32_zext64_16]

theorem evalPure_movReg64 (pc : BitVec 64) (rd rm : Reg) (rb : MachineRegs)
    (_hrd : rd ≠ .sp) (_hrm : rm ≠ .sp) :
    Carbon.evalPureInstr? pc (.logicalShift .W64 .ORR rd .xzr rm .LSL 0) rb =
      some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rm)) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalLogicalShiftPure, Carbon.evalLogicalPure,
    Carbon.applyOptPState, Arm64.shiftVal, Arm64.shift64, Carbon.MachineRegs.readReg,
    Carbon.MachineRegs.readReg64, Carbon.MachineRegs.writeReg]
  simp only [Nat.zero_mod, BitVec.shiftLeft_zero, BitVec.zero_or, Bool.false_eq_true, ↓reduceIte]

theorem evalMemReadAddr_ldpQ128_addr (pc : BitVec 64) (vt1 vt2 : VReg) (base : Reg)
    (imm addr : BitVec 64) (rb : MachineRegs) (haddr : rb.readReg64 base + imm = addr) :
    Carbon.evalMemReadAddr? pc (.ldpSimd .Q128 vt1 vt2 (.Offset base imm)) rb =
      some (addr, 32) := by
  subst haddr; rfl

theorem evalMemReadFinish_ldpQ128_pair (pc : BitVec 64) (vt1 vt2 : VReg) (base : Reg)
    (imm : BitVec 64) (rb : MachineRegs) (v1 v2 : BitVec 128) :
    Carbon.evalMemReadFinish? pc (.ldpSimd .Q128 vt1 vt2 (.Offset base imm)) rb
      (leBytes128 v1 ++ leBytes128 v2) =
      some (pc + 4#64, (rb.writeVReg128 vt1 v1).writeVReg128 vt2 v2) := by
  dsimp only [Carbon.evalMemReadFinish?, Carbon.decodeSimdSizedPure, Arm64.SimdMemSize.bytes,
    Carbon.evalAddrModePure, Carbon.applyAddrWritebackPure]
  rw [Carbon.word128OfBytesLE_append_leBytes128_zero,
      Carbon.word128OfBytesLE_append_leBytes128_sixteen, Carbon.word128OfBytesLE_leBytes128]

theorem evalMemWrite_stpQ128_addr (pc : BitVec 64) (vt1 vt2 : VReg) (base : Reg)
    (imm addr : BitVec 64) (rb : MachineRegs) (v1 v2 : BitVec 128)
    (haddr : rb.readReg64 base + imm = addr)
    (hv1 : rb.readVReg128 vt1 = v1) (hv2 : rb.readVReg128 vt2 = v2) :
    Carbon.evalMemWrite? pc (.stpSimd .Q128 vt1 vt2 (.Offset base imm)) rb =
      some (addr, leBytes128 v1 ++ leBytes128 v2, pc + 4#64, rb) := by
  subst haddr hv1 hv2; rfl

theorem ptsTo_two16_eq (addr1 addr2 : BitVec 64) (dq : Dfrac) (v1 v2 : BitVec 128)
    (ha2 : addr1 + 16#64 = addr2) :
    (ptsTo addr1 dq (leBytes128 v1) ∗ ptsTo addr2 dq (leBytes128 v2)) =
      ptsTo addr1 dq (leBytes128 v1 ++ leBytes128 v2) := by
  subst ha2
  rw [Carbon.ptsTo_append (by rw [Carbon.length_leBytes128, Carbon.length_leBytes128]; decide),
      Carbon.length_leBytes128]

theorem step_atom_ldpQ128_two16 {onExit : ProcessOutcome → Prop} {ctx R : SepProp} [Carbon.SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {vt1 vt2 : VReg} {base : Reg} {imm addr1 addr2 : BitVec 64}
    {rb : MachineRegs} {dq : Dfrac} {v1 v2 : BitVec 128} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hoff_align : off % 4 = 0) (hoff_bound : off + 4 ≤ atom.bytes.length)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.ldpSimd .Q128 vt1 vt2 (.Offset base imm)))
    (hnorel : relocSiteAt atom.relocs off = none := by rfl)
    (hsp : Carbon.checkMemSPAligned (.ldpSimd .Q128 vt1 vt2 (.Offset base imm)) rb = true)
    (ha1 : rb.readReg64 base + imm = addr1) (ha2 : addr1 + 16#64 = addr2)
    (hcont : Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
      (ctx ∗ regsOwn ((rb.writeVReg128 vt1 v1).writeVReg128 vt2 v2) ∗
        ptsTo addr1 dq (leBytes128 v1) ∗ ptsTo addr2 dq (leBytes128 v2) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ ptsTo addr1 dq (leBytes128 v1) ∗ ptsTo addr2 dq (leBytes128 v2) ∗ R) post := by
  have hmerge : ∀ r : MachineRegs,
      (ctx ∗ regsOwn r ∗ ptsTo addr1 dq (leBytes128 v1) ∗ ptsTo addr2 dq (leBytes128 v2) ∗ R) =
      (ctx ∗ regsOwn r ∗ ptsTo addr1 dq (leBytes128 v1 ++ leBytes128 v2) ∗ R) := fun r => by
    rw [← Carbon.sepConj_assoc (ptsTo addr1 _ _), ptsTo_two16_eq addr1 addr2 dq v1 v2 ha2]
  rw [hmerge rb]; rw [hmerge] at hcont
  exact Carbon.step_atom_memRead_noReloc (hctx := hctx) (hoff_align := hoff_align) (hoff_bound := hoff_bound)
    (hnone := hnorel) (halign_atom := halign_atom) (hdec := hdec) (hsp := hsp)
    (had := evalMemReadAddr_ldpQ128_addr _ vt1 vt2 base imm addr1 rb ha1)
    (hlen := by rw [List.length_append, Carbon.length_leBytes128, Carbon.length_leBytes128])
    (hfin := evalMemReadFinish_ldpQ128_pair _ vt1 vt2 base imm rb v1 v2) hcont

theorem step_atom_stpQ128_two16 {onExit : ProcessOutcome → Prop} {ctx R : SepProp} [Carbon.SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {vt1 vt2 : VReg} {base : Reg} {imm addr1 addr2 : BitVec 64}
    {rb : MachineRegs} {old1 old2 v1 v2 : BitVec 128} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hoff_align : off % 4 = 0) (hoff_bound : off + 4 ≤ atom.bytes.length)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.stpSimd .Q128 vt1 vt2 (.Offset base imm)))
    (hnorel : relocSiteAt atom.relocs off = none := by rfl)
    (hsp : Carbon.checkMemSPAligned (.stpSimd .Q128 vt1 vt2 (.Offset base imm)) rb = true)
    (ha1 : rb.readReg64 base + imm = addr1) (ha2 : addr1 + 16#64 = addr2)
    (hv1 : rb.readVReg128 vt1 = v1) (hv2 : rb.readVReg128 vt2 = v2)
    (hcont : Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
      (ctx ∗ regsOwn rb ∗ ptsTo addr1 .full (leBytes128 v1) ∗ ptsTo addr2 .full (leBytes128 v2) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ ptsTo addr1 .full (leBytes128 old1) ∗ ptsTo addr2 .full (leBytes128 old2) ∗ R) post := by
  have hmerge : ∀ a b : BitVec 128,
      (ctx ∗ regsOwn rb ∗ ptsTo addr1 .full (leBytes128 a) ∗ ptsTo addr2 .full (leBytes128 b) ∗ R) =
      (ctx ∗ regsOwn rb ∗ ptsTo addr1 .full (leBytes128 a ++ leBytes128 b) ∗ R) := by
    intro a b
    rw [← Carbon.sepConj_assoc (ptsTo addr1 _ _), ptsTo_two16_eq addr1 addr2 .full a b ha2]
  rw [hmerge old1 old2]; rw [hmerge v1 v2] at hcont
  exact Carbon.step_atom_memWrite_ptsTo_noReloc (hctx := hctx) (hoff_align := hoff_align)
    (hoff_bound := hoff_bound) (hnone := hnorel) (halign_atom := halign_atom) (hdec := hdec)
    (hsp := hsp)
    (heval := evalMemWrite_stpQ128_addr _ vt1 vt2 base imm addr1 rb v1 v2 ha1 hv1 hv2)
    (hlen := by simp only [List.length_append, Carbon.length_leBytes128]) hcont

theorem step_atom_strQ128_uninit16 {onExit : ProcessOutcome → Prop} {ctx R : SepProp} [Carbon.SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {vt : VReg} {base : Reg} {imm addr : BitVec 64}
    {rb : MachineRegs} {v : BitVec 128} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hoff_align : off % 4 = 0) (hoff_bound : off + 4 ≤ atom.bytes.length)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.strSimd .Q128 vt (.Offset base imm)))
    (hnorel : relocSiteAt atom.relocs off = none := by rfl)
    (hsp : Carbon.checkMemSPAligned (.strSimd .Q128 vt (.Offset base imm)) rb = true)
    (ha : rb.readReg64 base + imm = addr) (hv : rb.readVReg128 vt = v)
    (hcont : Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
      (ctx ∗ regsOwn rb ∗ ptsTo addr .full (leBytes128 v) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ Carbon.ptsToUninit addr 16 ∗ R) post := by
  rw [← Carbon.length_leBytes128 v]
  exact Carbon.step_atom_memWrite_uninit_noReloc (hctx := hctx) (hoff_align := hoff_align)
    (hoff_bound := hoff_bound) (hnone := hnorel) (halign_atom := halign_atom) (hdec := hdec)
    (hsp := hsp)
    (heval := Ntt768SimdMoves.evalMemWrite_strQ128_addr _ vt base imm addr rb v ha hv) hcont

theorem step_atom_ldrQ128_16 {onExit : ProcessOutcome → Prop} {ctx R : SepProp} [Carbon.SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {vt : VReg} {base : Reg} {imm addr : BitVec 64}
    {rb : MachineRegs} {dq : Dfrac} {v : BitVec 128} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hoff_align : off % 4 = 0) (hoff_bound : off + 4 ≤ atom.bytes.length)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.ldrSimd .Q128 vt (.Offset base imm)))
    (hnorel : relocSiteAt atom.relocs off = none := by rfl)
    (hsp : Carbon.checkMemSPAligned (.ldrSimd .Q128 vt (.Offset base imm)) rb = true)
    (ha : rb.readReg64 base + imm = addr)
    (hcont : Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
      (ctx ∗ regsOwn (rb.writeVReg128 vt v) ∗ ptsTo addr dq (leBytes128 v) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ ptsTo addr dq (leBytes128 v) ∗ R) post :=
  Carbon.step_atom_memRead_noReloc (hctx := hctx) (hoff_align := hoff_align) (hoff_bound := hoff_bound)
    (hnone := hnorel) (halign_atom := halign_atom) (hdec := hdec) (hsp := hsp)
    (had := Ntt768SimdMoves.evalMemReadAddr_ldrQ128_addr _ vt base imm addr rb ha)
    (hlen := Carbon.length_leBytes128 v)
    (hfin := Ntt768SimdMoves.evalMemReadFinish_ldrQ128_leBytes128 _ vt base imm rb v) hcont

theorem step_atom_strQ128_16 {onExit : ProcessOutcome → Prop} {ctx R : SepProp} [Carbon.SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {vt : VReg} {base : Reg} {imm addr : BitVec 64}
    {rb : MachineRegs} {old v : BitVec 128} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hoff_align : off % 4 = 0) (hoff_bound : off + 4 ≤ atom.bytes.length)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.strSimd .Q128 vt (.Offset base imm)))
    (hnorel : relocSiteAt atom.relocs off = none := by rfl)
    (hsp : Carbon.checkMemSPAligned (.strSimd .Q128 vt (.Offset base imm)) rb = true)
    (ha : rb.readReg64 base + imm = addr) (hv : rb.readVReg128 vt = v)
    (hcont : Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
      (ctx ∗ regsOwn rb ∗ ptsTo addr .full (leBytes128 v) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ ptsTo addr .full (leBytes128 old) ∗ R) post :=
  Carbon.step_atom_memWrite_ptsTo_noReloc (hctx := hctx) (hoff_align := hoff_align)
    (hoff_bound := hoff_bound) (hnone := hnorel) (halign_atom := halign_atom) (hdec := hdec)
    (hsp := hsp)
    (heval := Ntt768SimdMoves.evalMemWrite_strQ128_addr _ vt base imm addr rb v ha hv)
    (hlen := Ntt768SimdMoves.leBytes128_len_eq old v) hcont

theorem simdTwistedMontVec_eq (v zVec : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v zVec) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h v (simdMul8h zVec (dup8x16 0xf301#16)))
        (dup8x16 0xd01#16)) 1) =
    simdMontMul8h v zVec := by
  apply ext_lane16; intro i
  simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
    lane16_dup8x16, lane16_simdMontMul8h, ← BitVec.mul_assoc]
  rfl

theorem simdTwistedMont_1441 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 0x5a1#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 0xd8a1#16)) (dup8x16 0xd01#16)) 1) =
    simdMontMul8h v (dup8x16 1441#16) := by
  have hmul : dup8x16 0xd8a1#16 = simdMul8h (dup8x16 0x5a1#16) (dup8x16 0xf301#16) := by
    apply ext_lane16; intro i; simp only [lane16_simdMul8h, lane16_dup8x16]; decide
  rw [hmul, simdTwistedMontVec_eq]

/-! ## 2. Meta Stepper & Memoized `InvNTT` DAG Folder (`u_invntt37_steps`, `u_invntt_frame`) -/

private meta partial def normUninitSpine (e : Expr) : MetaM Expr := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``Carbon.sepConj 2 then
    return mkApp2 (mkConst ``Carbon.sepConj)
      (← normUninitSpine (ec.getArg! 0)) (← normUninitSpine (ec.getArg! 1))
  else if ec.isAppOfArity ``Carbon.ptsToUninit 2 then
    let bvE := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (ec.getArg! 1)
    if let some bv ← evalClosedBitVecNat? 64 bvE then
      return mkApp2 (mkConst ``Carbon.ptsToUninit) (ec.getArg! 0) (mkRawNatLit bv.toNat)
  return e

elab "u_norm_uninit_lits" : tactic => withMainContext do
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let pre' ← normUninitSpine (tgt.getArg! 2)
    let tgt' := mkApp4 (mkConst ``Carbon.Reaches) (tgt.getArg! 0) (tgt.getArg! 1) pre' (tgt.getArg! 3)
    replaceMainGoal [← g.replaceTargetDefEq tgt']

elab "u_invntt_frame" : tactic => withMainContext do
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let lhs := tgt.getArg! 0; let rhs0 := tgt.getArg! 1
    let srcAtoms := Encaps1SampleMeta.collectAtomsI lhs
    let tgtAtoms0 := Encaps1SampleMeta.collectAtomsI rhs0
    if !tgtAtoms0.isEmpty && tgtAtoms0.back!.isMVar then
      let rMVar := tgtAtoms0.back!
      let fixed := tgtAtoms0.extract 0 (tgtAtoms0.size - 1)
      let mut usedSrc : Array Bool := Array.replicate srcAtoms.size false
      for fa in fixed do
        let mut matched := false
        for si in [:srcAtoms.size] do
          if !usedSrc[si]! && srcAtoms[si]! == fa then
            usedSrc := usedSrc.set! si true; matched := true; break
        if !matched then
          for si in [:srcAtoms.size] do
            if !usedSrc[si]! && srcAtoms[si]!.getAppFn == fa.getAppFn &&
               (← withReducible (isDefEq srcAtoms[si]! fa)) then
              usedSrc := usedSrc.set! si true; matched := true; break
      let mut rest : Array Expr := #[]
      for si in [:srcAtoms.size] do
        if !usedSrc[si]! then rest := rest.push srcAtoms[si]!
      unless (← isDefEq rMVar (Encaps1SampleMeta.mkSepChainI rest)) do
        throwError "u_invntt_frame: failed to unify frame MVar"
    let rhs ← instantiateMVars rhs0
    g.assign (← Encaps1SampleMeta.proveDirectPermI lhs rhs)
    replaceMainGoal []

private meta def bv128Type : Expr := mkApp (mkConst ``BitVec) (mkNatLit 128)

private meta def gprRegNames : Array Name := #[
  ``Arm64.Reg.x0, ``Arm64.Reg.x1, ``Arm64.Reg.x2, ``Arm64.Reg.x3, ``Arm64.Reg.x4,
  ``Arm64.Reg.x5, ``Arm64.Reg.x6, ``Arm64.Reg.x7, ``Arm64.Reg.x8, ``Arm64.Reg.x9,
  ``Arm64.Reg.x10, ``Arm64.Reg.x11, ``Arm64.Reg.x12, ``Arm64.Reg.x13, ``Arm64.Reg.x14,
  ``Arm64.Reg.x15, ``Arm64.Reg.x16, ``Arm64.Reg.x17, ``Arm64.Reg.x18, ``Arm64.Reg.x19,
  ``Arm64.Reg.x20, ``Arm64.Reg.x21, ``Arm64.Reg.x22, ``Arm64.Reg.x23, ``Arm64.Reg.x24,
  ``Arm64.Reg.x25, ``Arm64.Reg.x26, ``Arm64.Reg.x27, ``Arm64.Reg.x28, ``Arm64.Reg.x29,
  ``Arm64.Reg.x30, ``Arm64.Reg.sp]

private meta def extractGprVal (rbExpr baseReg : Expr) : MetaM Expr := do
  let rbC := rbExpr.cleanupAnnotations
  if rbC.isAppOfArity ``Carbon.MachineRegs.mk 35 then
    if let some idx := baseReg.cleanupAnnotations.constName?.bind gprRegNames.idxOf? then
      return rbC.getArg! idx
  return ← whnf (mkApp2 (mkConst ``Carbon.MachineRegs.readReg64) rbExpr baseReg)

private meta def fastAddrMatch (pAddr ea : Expr) : MetaM Bool := do
  if pAddr == ea then return true
  let (pc, ec) := (pAddr.cleanupAnnotations, ea.cleanupAnnotations)
  if pc.isAppOfArity ``HAdd.hAdd 6 && ec.isAppOfArity ``HAdd.hAdd 6 then
    if pc.getArg! 4 != ec.getArg! 4 then return false
    return ← isDefEq (pc.getArg! 5) (ec.getArg! 5)
  return ← isDefEq pAddr ea

private meta def mkCanonAddrAndProof (baseVal offBv : Expr) : MetaM (Expr × Expr) := do
  let baseC := baseVal.cleanupAnnotations
  if baseC.isAppOfArity ``HAdd.hAdd 6 then
    let (b, c1) := (baseC.getArg! 4, baseC.getArg! 5)
    if let (some v1, some v2) := (← evalClosedBitVecNat? 64 c1, ← evalClosedBitVecNat? 64 offBv) then
      let cSum := mkBv64OfNat (v1 + v2).toNat
      let hSum ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type cSum)
        (← mkEq (← mkAppM ``HAdd.hAdd #[c1, offBv]) cSum)
      return (← mkAppM ``HAdd.hAdd #[b, cSum], mkAppN (mkConst ``bv64_add_add) #[b, c1, offBv, cSum, hSum])
  if let some v2 ← evalClosedBitVecNat? 64 offBv then
    let c2 := mkBv64OfNat v2.toNat
    let canon ← mkAppM ``HAdd.hAdd #[baseVal, c2]
    let raw ← mkAppM ``HAdd.hAdd #[baseVal, offBv]
    return (canon, ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type canon) (← mkEq raw canon))
  let raw ← mkAppM ``HAdd.hAdd #[baseVal, offBv]
  return (raw, mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type raw)

private meta def fastProveSpAligned (instExpr baseReg rbExpr : Expr) : MetaM Expr := do
  if !baseReg.cleanupAnnotations.isConstOf ``Arm64.Reg.sp then
    return ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool)
        (mkApp2 (mkConst ``Carbon.checkMemSPAligned) instExpr rbExpr) (mkConst ``Bool.true))
  let rbC := rbExpr.cleanupAnnotations
  if rbC.isAppOfArity ``Carbon.MachineRegs.mk 35 then
    if let some hMod16 ← proveSpMod16Zero? (rbC.getArg! 31) then
      return ← mkExpectedTypeHint (mkApp2 (mkConst ``Carbon.spAligned_of_mod16) rbExpr hMod16)
        (← mkEq (mkApp2 (mkConst ``Carbon.checkMemSPAligned) instExpr rbExpr) (mkConst ``Bool.true))
  proveCheckMemSPAligned instExpr rbExpr

private meta def extractVtVal (rbExpr vt : Expr) : MetaM (Option Expr) := do
  let some vtBv ← evalClosedBitVecNat? 5 vt | return none
  let (vtIdx, rbC) := (vtBv.toNat, rbExpr.cleanupAnnotations)
  if rbC.isAppOfArity ``Carbon.MachineRegs.mk 35 &&
     (rbC.getArg! 34).cleanupAnnotations.isAppOfArity ``Carbon.SimdRegs.mk 32 && vtIdx < 32 then
    return some ((rbC.getArg! 34).cleanupAnnotations.getArg! vtIdx)
  return some (← withReducible (whnf (mkApp2 (mkConst ``Carbon.MachineRegs.readVReg128) rbExpr vt)))

private meta def fastNormExtraRb? (rbPrev rbRaw : Expr) : MetaM (Option (Expr × Expr)) := do
  let rbPrevC := rbPrev.cleanupAnnotations
  unless rbPrevC.isAppOfArity ``Carbon.MachineRegs.mk 35 do return none
  let srPrevC := (rbPrevC.getArg! 34).cleanupAnnotations
  unless srPrevC.isAppOfArity ``Carbon.SimdRegs.mk 32 do return none
  let f34 := rbPrevC.getAppArgs.extract 0 34
  let sv32 := srPrevC.getAppArgs
  let rbRawC := rbRaw.cleanupAnnotations
  let mkRb (f : Array Expr) (s : Array Expr) :=
    mkAppN (mkConst ``Carbon.MachineRegs.mk) (f.push (mkAppN (mkConst ``Carbon.SimdRegs.mk) s))
  let mkRefl (rbNorm : Expr) : MetaM (Option (Expr × Expr)) := do
    let h ← mkExpectedTypeHint
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Carbon.MachineRegs) rbNorm)
      (← mkEq rbRaw rbNorm)
    return some (rbNorm, h)
  if rbRawC == rbPrevC then
    return some (rbPrev, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Carbon.MachineRegs) rbPrev)
  if rbRawC.isAppOfArity ``Carbon.MachineRegs.writeVReg128 3 then
    let midC := (rbRawC.getArg! 0).cleanupAnnotations
    if midC.isAppOfArity ``Carbon.MachineRegs.writeVReg128 3 &&
       (midC.getArg! 0).cleanupAnnotations == rbPrevC then
      if let (some b1, some b2) :=
          (← evalClosedBitVecNat? 5 (midC.getArg! 1), ← evalClosedBitVecNat? 5 (rbRawC.getArg! 1)) then
        if b1.toNat < 32 && b2.toNat < 32 then
          return (← mkRefl (mkRb f34 ((sv32.set! b1.toNat (midC.getArg! 2)).set! b2.toNat (rbRawC.getArg! 2))))
  if rbRawC.isAppOfArity ``Carbon.MachineRegs.writeReg32 3 &&
     (rbRawC.getArg! 0).cleanupAnnotations == rbPrevC then
    if let some idx := (rbRawC.getArg! 1).cleanupAnnotations.constName?.bind gprRegNames.idxOf? then
      if idx < 31 then
        let zext := mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 32) (mkNatLit 64) (rbRawC.getArg! 2)
        return (← mkRefl (mkRb (f34.set! idx zext) sv32))
  if rbRawC.isAppOfArity ``Carbon.MachineRegs.writeReg64 3 &&
     (rbRawC.getArg! 0).cleanupAnnotations == rbPrevC then
    if let some idx := (rbRawC.getArg! 1).cleanupAnnotations.constName?.bind gprRegNames.idxOf? then
      if idx < 31 then
        let valC := (rbRawC.getArg! 2).cleanupAnnotations
        let valClean := match if valC.isAppOfArity ``Carbon.MachineRegs.readReg64 2 &&
            (valC.getArg! 0).cleanupAnnotations == rbPrevC then
            (valC.getArg! 1).cleanupAnnotations.constName?.bind gprRegNames.idxOf? else none with
          | some rmIdx => if rmIdx < 32 then f34[rmIdx]! else rbRawC.getArg! 2
          | none => rbRawC.getArg! 2
        return (← mkRefl (mkRb (f34.set! idx valClean) sv32))
  return none

private meta def fastFinishExtraCont (contGoal : MVarId) (baseExpr : Expr) (curOff : Nat)
    (rbPrev : Expr) : MetaM MVarId :=
  contGoal.withContext do
    let goalTy := (← instantiateMVars (← contGoal.getType)).cleanupAnnotations
    if goalTy.isAppOfArity ``Carbon.Reaches 4 then
      let (onExit, pcRaw, preRaw, post) :=
        (goalTy.getArg! 0, goalTy.getArg! 1, (goalTy.getArg! 2).cleanupAnnotations, goalTy.getArg! 3)
      if preRaw.isAppOfArity ``Carbon.sepConj 2 then
        let (ctx, rest1) := (preRaw.getArg! 0, (preRaw.getArg! 1).cleanupAnnotations)
        if rest1.isAppOfArity ``Carbon.sepConj 2 &&
           (rest1.getArg! 0).cleanupAnnotations.isAppOfArity ``Carbon.regsOwn 1 then
          let (rbRaw, rTail) := ((rest1.getArg! 0).cleanupAnnotations.getArg! 0, rest1.getArg! 1)
          if let some (pcNorm, hPc) ← tryCanonSignedAtomPc? baseExpr curOff pcRaw then
            if let some (rbNorm, hRb) ← fastNormExtraRb? rbPrev rbRaw then
              let newPre := mkApp2 (mkConst ``Carbon.sepConj) ctx
                (mkApp2 (mkConst ``Carbon.sepConj) (mkApp (mkConst ``Carbon.regsOwn) rbNorm) rTail)
              let mNext ← mkFreshExprSyntheticOpaqueMVar
                (mkApp4 (mkConst ``Carbon.Reaches) onExit pcNorm newPre post)
              contGoal.assign (mkAppN (mkConst ``Carbon.Reaches.congr_pc_regs_ctx)
                #[onExit, pcRaw, pcNorm, ctx, rTail, rbRaw, rbNorm, post, hPc, hRb, mNext])
              return mNext.mvarId!
    finishStepCont contGoal baseExpr curOff (normPcAndRegs := true)

meta def tryStepInvNttExtra? (mvarId : MVarId)
    (cached? : Option Ntt768Step.CachedAtomFacts := none) : MetaM (Option MVarId) := do
  mvarId.withContext do
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``Carbon.Reaches 4 do return none
    let (onExit, pcOrig, P, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
    let some (plExpr, atomIdExpr, curOff, hPcEq?) ← parseAtomPc? pcOrig | return none
    if curOff % 4 != 0 then return none
    let flat ← flattenSepConj P
    let some (atomExpr, ctx0, hCode0, _, ctxIdxs0) ←
      (try some <$> resolveCodeAtomAndCtx flat.atoms plExpr atomIdExpr none
       catch _ => Pure.pure none) | return none
    let relocW ← whnf (mkApp2 (mkConst ``Carbon.ObjLink.relocSiteAt)
      (mkApp (mkConst ``Carbon.ObjLink.CodeAtom.relocs) atomExpr) (mkNatLit curOff))
    unless relocW.isAppOfArity ``Option.none 1 do return none
    let kWord := curOff / 4
    let w0 := mkApp2 (mkConst ``Arm64.word32OfBytesLE)
      (mkApp (mkConst ``Carbon.ObjLink.CodeAtom.bytes) atomExpr) (mkNatLit curOff)
    let wLit ← match cached?.bind fun c => c.wordTree?.bind fun (_, _, ws) =>
        if c.atomExpr == atomExpr && kWord < ws.size then some ws[kWord]! else none with
      | some w => Pure.pure w
      | none =>
        let some wBv ← evalClosedBitVecNat? 32 w0 | return none
        Pure.pure (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wBv.toNat))
    let decW ← whnf (mkApp (mkConst ``Arm64.decode) wLit)
    unless decW.isAppOfArity ``Option.some 2 do return none
    let instExpr ← preReduceConcreteRegs (decW.getArg! 1)
    let instC := instExpr.cleanupAnnotations
    let (regsIdx, rbExpr) ← findRegsOwnInAtoms flat.atoms ctxIdxs0
    let baseExpr := mkApp2 (mkConst ``Carbon.ObjLink.LinkPlacement.atomAddr) plExpr
      (mkApp (mkConst ``Carbon.ObjLink.CodeAtom.id) atomExpr)
    let targetPc ← mkAppM ``HAdd.hAdd #[baseExpr, mkBv64OfNat curOff]
    let mkSideArgs? : MetaM (Option (Array (Name × Expr))) := do
      if let some c := cached? then
        if c.atomExpr == atomExpr && curOff + 4 ≤ c.atomLen then
          if let some hLeLit ← mkCheckedDecideProof? (← mkAppM ``LE.le #[mkNatLit (curOff + 4), mkNatLit c.atomLen]) then
            let hBnd ← mkAppM ``Eq.mp #[← mkCongrArg (← mkAppM ``LE.le #[mkNatLit (curOff + 4)]) c.hAtomLenSymm, hLeLit]
            let hOffAlign ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 0))
              (← mkEq (← mkAppM ``HMod.hMod #[mkNatLit curOff, mkNatLit 4]) (mkNatLit 0))
            if let some (treeE, hChk, wLits) := c.wordTree? then
              if kWord < wLits.size then
                let some hDecLit ← mkCheckedDecideProof? (← mkEq (mkApp (mkConst ``Arm64.decode) wLit)
                  (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr)) | return none
                let hMul4 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit curOff))
                  (← mkEq (← mkAppM ``HMul.hMul #[mkNatLit 4, mkNatLit kWord]) (mkNatLit curOff))
                let hLookup ← mkExpectedTypeHint
                  (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkApp (mkConst ``BitVec) (mkNatLit 32)) wLit)
                  (← mkEq (mkApp2 (mkConst ``Ntt768SimdMoves.WordTree.lookup) treeE (mkNatLit kWord)) wLit)
                let hDec := mkAppN (mkConst ``Ntt768SimdMoves.decode_of_checkWordTree)
                  #[c.bytesExpr, treeE, mkNatLit kWord, mkNatLit curOff, wLit, instExpr, hChk, hMul4, hBnd, hLookup, hDecLit]
                return some #[(`hctx, hCode0), (`hoff_align, hOffAlign),
                  (`hoff_bound, hBnd), (`halign_atom, c.hAlignAtom), (`hdec, hDec)]
      return none
    if instC.isAppOfArity ``Arm64.Instr.simdInsDup 6 then
      let (qE, opE) := ((instC.getArg! 0).cleanupAnnotations, (instC.getArg! 1).cleanupAnnotations)
      let (some imm5, some imm4) := (← evalClosedBitVecNat? 5 (instC.getArg! 2),
        ← evalClosedBitVecNat? 4 (instC.getArg! 3)) | return none
      if qE.isConstOf ``Bool.true && opE.isConstOf ``Bool.false &&
         imm5.toNat == 2 && imm4.toNat == 1 then
        let (rn, rd) := (instC.getArg! 4, instC.getArg! 5)
        let some baseArgs ← mkSideArgs? | return none
        let hEval := mkAppN (mkConst ``Ntt768SimdMoves.evalPure_dup8h) #[targetPc, rn, rd, rbExpr]
        let (arrGoal, _) ← rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post
          #[ctx0, mkApp (mkConst ``Carbon.regsOwn) rbExpr] flat.atoms (ctxIdxs0 ++ #[regsIdx])
        let contGoal ← applyStepLemma arrGoal ``Carbon.ObjLink.step_atom_pure_noReloc (baseArgs.push (`heval, hEval))
        return some (← fastFinishExtraCont contGoal baseExpr curOff rbExpr)
    if instC.isAppOfArity ``Arm64.Instr.moveWide 5 then
      let (w, op, rd, imm16, hw) := ((instC.getArg! 0).cleanupAnnotations, (instC.getArg! 1).cleanupAnnotations,
        (instC.getArg! 2).cleanupAnnotations, instC.getArg! 3, instC.getArg! 4)
      if w.isConstOf ``Arm64.RegWidth.W32 && op.isConstOf ``Arm64.MoveWideOp.MOVZ &&
         (← evalClosedNat? hw) == some 0 && !rd.isConstOf ``Arm64.Reg.sp then
        let some baseArgs ← mkSideArgs? | return none
        let some hrd ← mkCheckedDecideProof? (← mkAppM ``Ne #[rd, mkConst ``Arm64.Reg.sp]) | return none
        let hEval := mkAppN (mkConst ``evalPure_movz32_shift0) #[targetPc, rd, imm16, rbExpr, hrd]
        let (arrGoal, _) ← rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post
          #[ctx0, mkApp (mkConst ``Carbon.regsOwn) rbExpr] flat.atoms (ctxIdxs0 ++ #[regsIdx])
        let contGoal ← applyStepLemma arrGoal ``Carbon.ObjLink.step_atom_pure_noReloc (baseArgs.push (`heval, hEval))
        return some (← fastFinishExtraCont contGoal baseExpr curOff rbExpr)
    if instC.isAppOfArity ``Arm64.Instr.logicalShift 7 then
      let (w, op, rd, rn, rm, sh, amt) := ((instC.getArg! 0).cleanupAnnotations, (instC.getArg! 1).cleanupAnnotations,
        (instC.getArg! 2).cleanupAnnotations, (instC.getArg! 3).cleanupAnnotations,
        (instC.getArg! 4).cleanupAnnotations, (instC.getArg! 5).cleanupAnnotations, instC.getArg! 6)
      if w.isConstOf ``Arm64.RegWidth.W64 && op.isConstOf ``Arm64.LogicalOp.ORR &&
         rn.isConstOf ``Arm64.Reg.xzr && sh.isConstOf ``Arm64.ShiftType.LSL && (← evalClosedNat? amt) == some 0 &&
         !rd.isConstOf ``Arm64.Reg.sp && !rm.isConstOf ``Arm64.Reg.sp then
        let some baseArgs ← mkSideArgs? | return none
        let spC := mkConst ``Arm64.Reg.sp
        let (some hrd, some hrm) := (← mkCheckedDecideProof? (← mkAppM ``Ne #[rd, spC]),
          ← mkCheckedDecideProof? (← mkAppM ``Ne #[rm, spC])) | return none
        let hEval := mkAppN (mkConst ``evalPure_movReg64) #[targetPc, rd, rm, rbExpr, hrd, hrm]
        let (arrGoal, _) ← rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post
          #[ctx0, mkApp (mkConst ``Carbon.regsOwn) rbExpr] flat.atoms (ctxIdxs0 ++ #[regsIdx])
        let contGoal ← applyStepLemma arrGoal ``Carbon.ObjLink.step_atom_pure_noReloc (baseArgs.push (`heval, hEval))
        return some (← fastFinishExtraCont contGoal baseExpr curOff rbExpr)
    let isLdpQ := instC.isAppOfArity ``Arm64.Instr.ldpSimd 4 &&
      (instC.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.SimdMemSize.Q128 &&
      (instC.getArg! 3).cleanupAnnotations.isAppOfArity ``Arm64.AddrMode.Offset 2
    let isStpQ := instC.isAppOfArity ``Arm64.Instr.stpSimd 4 &&
      (instC.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.SimdMemSize.Q128 &&
      (instC.getArg! 3).cleanupAnnotations.isAppOfArity ``Arm64.AddrMode.Offset 2
    if isLdpQ || isStpQ then
      let (vt1, vt2, am) := (instC.getArg! 1, instC.getArg! 2, (instC.getArg! 3).cleanupAnnotations)
      let (baseReg, imm) := (am.getArg! 0, am.getArg! 1)
      let baseVal ← extractGprVal rbExpr baseReg
      let (ea1, hEa1) ← mkCanonAddrAndProof baseVal imm
      let (ea2, hEa2) ← mkCanonAddrAndProof ea1 (mkBv64OfNat 16)
      let mut hit1? : Option (Nat × Expr × Expr) := none
      let mut hit2? : Option (Nat × Expr × Expr) := none
      for i in [0 : flat.atoms.size] do
        if i != regsIdx && !ctxIdxs0.contains i then
          let a := flat.atoms[i]!.cleanupAnnotations
          if a.isAppOfArity ``Carbon.ptsTo 3 then
            let (pAddr, pDq, pBs) := (a.getArg! 0, a.getArg! 1, (a.getArg! 2).cleanupAnnotations)
            if pBs.isAppOfArity ``Arm64.leBytes128 1 && (!isStpQ || pDq.cleanupAnnotations.isConstOf ``Carbon.Dfrac.full) then
              if hit1?.isNone && (← fastAddrMatch pAddr ea1) then
                hit1? := some (i, pAddr, pDq)
              else if hit2?.isNone && (← fastAddrMatch pAddr ea2) then
                hit2? := some (i, pAddr, pDq)
      let (some (idx1, pAddr1, dq1), some (idx2, pAddr2, dq2)) := (hit1?, hit2?) | return none
      if idx1 == idx2 || (!isStpQ && dq1 != dq2) then return none
      let some extraArgs ← mkSideArgs? | return none
      let hSp ← fastProveSpAligned instExpr baseReg rbExpr
      let hA1 ← mkExpectedTypeHint hEa1
        (← mkEq (← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``Carbon.MachineRegs.readReg64) rbExpr baseReg, imm]) pAddr1)
      let hA2 ← mkExpectedTypeHint hEa2 (← mkEq (← mkAppM ``HAdd.hAdd #[pAddr1, mkBv64OfNat 16]) pAddr2)
      let (arrGoal, _) ← rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post
        #[ctx0, mkApp (mkConst ``Carbon.regsOwn) rbExpr, flat.atoms[idx1]!, flat.atoms[idx2]!]
        flat.atoms (ctxIdxs0 ++ #[regsIdx, idx1, idx2])
      let hNoRel := mkApp2 (mkConst ``Eq.refl [Level.one])
        (mkApp (mkConst ``Option [Level.zero]) (mkConst ``Carbon.ObjLink.RelocSite))
        (mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``Carbon.ObjLink.RelocSite))
      if isLdpQ then
        let contGoal ← applyStepLemma arrGoal ``step_atom_ldpQ128_two16
          (extraArgs ++ #[(`hnorel, hNoRel), (`hsp, hSp), (`ha1, hA1), (`ha2, hA2)])
        return some (← fastFinishExtraCont contGoal baseExpr curOff rbExpr)
      else
        let (some vtVal1, some vtVal2) := (← extractVtVal rbExpr vt1, ← extractVtVal rbExpr vt2) | return none
        let hV1 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Type vtVal1)
          (← mkEq (mkApp2 (mkConst ``Carbon.MachineRegs.readVReg128) rbExpr vt1) vtVal1)
        let hV2 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Type vtVal2)
          (← mkEq (mkApp2 (mkConst ``Carbon.MachineRegs.readVReg128) rbExpr vt2) vtVal2)
        let contGoal ← applyStepLemma arrGoal ``step_atom_stpQ128_two16
          (extraArgs ++ #[(`hnorel, hNoRel), (`hsp, hSp), (`ha1, hA1), (`ha2, hA2), (`hv1, hV1), (`hv2, hV2)])
        return some (← fastFinishExtraCont contGoal baseExpr curOff rbExpr)
    if instC.isAppOfArity ``Arm64.Instr.strSimd 3 &&
       (instC.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.SimdMemSize.Q128 &&
       (instC.getArg! 2).cleanupAnnotations.isAppOfArity ``Arm64.AddrMode.Offset 2 then
      let (vt, am) := (instC.getArg! 1, (instC.getArg! 2).cleanupAnnotations)
      let (baseReg, imm) := (am.getArg! 0, am.getArg! 1)
      let baseVal ← extractGprVal rbExpr baseReg
      let (ea, hEa) ← mkCanonAddrAndProof baseVal imm
      let mut uninitHit? : Option (Nat × Expr) := none
      for i in [0 : flat.atoms.size] do
        if i != regsIdx && !ctxIdxs0.contains i then
          let a := flat.atoms[i]!.cleanupAnnotations
          if a.isAppOfArity ``Carbon.ptsToUninit 2 then
            let (pAddr, pLen) := (a.getArg! 0, a.getArg! 1)
            if (pLen == mkNatLit 16 || (← isDefEq pLen (mkNatLit 16))) &&
               (← fastAddrMatch pAddr ea) then
              uninitHit? := some (i, pAddr); break
      if let some (uIdx, pAddr) := uninitHit? then
        let some extraArgs ← mkSideArgs? | return none
        let some vtVal ← extractVtVal rbExpr vt | return none
        let hNoRel := mkApp2 (mkConst ``Eq.refl [Level.one])
          (mkApp (mkConst ``Option [Level.zero]) (mkConst ``Carbon.ObjLink.RelocSite))
          (mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``Carbon.ObjLink.RelocSite))
        let hSp ← fastProveSpAligned instExpr baseReg rbExpr
        let hA ← mkExpectedTypeHint hEa
          (← mkEq (← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``Carbon.MachineRegs.readReg64) rbExpr baseReg, imm]) pAddr)
        let hV ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Type vtVal)
          (← mkEq (mkApp2 (mkConst ``Carbon.MachineRegs.readVReg128) rbExpr vt) vtVal)
        let (arrGoal, _) ← rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post
          #[ctx0, mkApp (mkConst ``Carbon.regsOwn) rbExpr, flat.atoms[uIdx]!]
          flat.atoms (ctxIdxs0 ++ #[regsIdx, uIdx])
        let contGoal ← applyStepLemma arrGoal ``step_atom_strQ128_uninit16
          (extraArgs ++ #[(`hnorel, hNoRel), (`hsp, hSp), (`ha, hA), (`hv, hV)])
        return some (← fastFinishExtraCont contGoal baseExpr curOff rbExpr)
    let isLdrQ := instC.isAppOfArity ``Arm64.Instr.ldrSimd 3 &&
      (instC.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.SimdMemSize.Q128 &&
      (instC.getArg! 2).cleanupAnnotations.isAppOfArity ``Arm64.AddrMode.Offset 2
    let isStrQ := instC.isAppOfArity ``Arm64.Instr.strSimd 3 &&
      (instC.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.SimdMemSize.Q128 &&
      (instC.getArg! 2).cleanupAnnotations.isAppOfArity ``Arm64.AddrMode.Offset 2
    if isLdrQ || isStrQ then
      let (vt, am) := (instC.getArg! 1, (instC.getArg! 2).cleanupAnnotations)
      let (baseReg, imm) := (am.getArg! 0, am.getArg! 1)
      let baseVal ← extractGprVal rbExpr baseReg
      let (ea, hEa) ← mkCanonAddrAndProof baseVal imm
      let mut ptsHit? : Option (Nat × Expr) := none
      for i in [0 : flat.atoms.size] do
        if i != regsIdx && !ctxIdxs0.contains i then
          let a := flat.atoms[i]!.cleanupAnnotations
          if a.isAppOfArity ``Carbon.ptsTo 3 then
            let (pAddr, pDq, pBs) := (a.getArg! 0, a.getArg! 1, (a.getArg! 2).cleanupAnnotations)
            if pBs.isAppOfArity ``Arm64.leBytes128 1 &&
               (!isStrQ || pDq.cleanupAnnotations.isConstOf ``Carbon.Dfrac.full) &&
               (← fastAddrMatch pAddr ea) then
              ptsHit? := some (i, pAddr); break
      if let some (pIdx, pAddr) := ptsHit? then
        let some extraArgs ← mkSideArgs? | return none
        let hNoRel := mkApp2 (mkConst ``Eq.refl [Level.one])
          (mkApp (mkConst ``Option [Level.zero]) (mkConst ``Carbon.ObjLink.RelocSite))
          (mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``Carbon.ObjLink.RelocSite))
        let hSp ← fastProveSpAligned instExpr baseReg rbExpr
        let hA ← mkExpectedTypeHint hEa
          (← mkEq (← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``Carbon.MachineRegs.readReg64) rbExpr baseReg, imm]) pAddr)
        let (arrGoal, _) ← rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post
          #[ctx0, mkApp (mkConst ``Carbon.regsOwn) rbExpr, flat.atoms[pIdx]!]
          flat.atoms (ctxIdxs0 ++ #[regsIdx, pIdx])
        if isLdrQ then
          let contGoal ← applyStepLemma arrGoal ``step_atom_ldrQ128_16
            (extraArgs ++ #[(`hnorel, hNoRel), (`hsp, hSp), (`ha, hA)])
          return some (← fastFinishExtraCont contGoal baseExpr curOff rbExpr)
        else
          let some vtVal ← extractVtVal rbExpr vt | return none
          let hV ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Type vtVal)
            (← mkEq (mkApp2 (mkConst ``Carbon.MachineRegs.readVReg128) rbExpr vt) vtVal)
          let contGoal ← applyStepLemma arrGoal ``step_atom_strQ128_16
            (extraArgs ++ #[(`hnorel, hNoRel), (`hsp, hSp), (`ha, hA), (`hv, hV)])
          return some (← fastFinishExtraCont contGoal baseExpr curOff rbExpr)
    return none

meta def stepSingleInvNttInstr (mvarId : MVarId)
    (cached? : Option Ntt768Step.CachedAtomFacts := none) : MetaM MVarId := do
  let saved ← saveState
  try
    if let some g' ← tryStepInvNttExtra? mvarId cached? then return g'
  catch _ => restoreState saved
  Ntt768Step.stepSingleNtt768Instr mvarId cached?

meta def runInvNttChunkCut (mvarId0 : MVarId) (initBaseExpr : Expr)
    (stopOff? : Option Nat) (maxSteps : Nat) (latchMode : LatchMode)
    (cached? : Option Ntt768Step.CachedAtomFacts := none) :
    MetaM (MVarId × Nat × Bool × Option Exception) := do
  let curGoal ← normGoalRegsInPlace mvarId0 (etaBareFVar := false)
  if let some stopOff := stopOff? then
    if (← isGoalAtAtomStopOff curGoal initBaseExpr stopOff) then return (curGoal, 0, true, none)
  curGoal.withContext do
    let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``Carbon.Reaches 4 do throwError "u_invntt37_steps: expected `Reaches` goal"
    let (onExit, pc0, P0, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
    let mPcNext ← mkFreshExprMVar bv64Type
    let mPNext ← mkFreshExprMVar (mkConst ``Carbon.SepProp)
    let midPost := Expr.lam `pc' bv64Type (mkApp2 (mkConst ``Carbon.sepConj)
      (mkApp (mkConst ``Carbon.pure) (mkApp3 (mkConst ``Eq [Level.one]) bv64Type (.bvar 0) mPcNext)) mPNext) .default
    let rawChunkTy := mkApp4 (mkConst ``Carbon.Reaches) onExit pc0 P0 midPost
    let savedBeforeChunk ← saveState
    let mChunk ← mkFreshExprSyntheticOpaqueMVar rawChunkTy
    let mut subGoal := mChunk.mvarId!
    let mut stepsDone := 0
    let mut reachedStop := false
    let mut lastErr? : Option Exception := none
    while stepsDone < maxSteps do
      if let some stopOff := stopOff? then
        if (← isGoalAtAtomStopOff subGoal initBaseExpr stopOff) then reachedStop := true; break
      let savedStep ← saveState
      try
        subGoal ← stepSingleInvNttInstr subGoal cached?
        stepsDone := stepsDone + 1
      catch err =>
        restoreState savedStep; lastErr? := some err; break
    if stepsDone == 0 then
      restoreState savedBeforeChunk; return (curGoal, 0, false, lastErr?)
    subGoal ← finishStepCont subGoal (mkBv64OfNat 0) 0 (normPcAndRegs := false) (reassocPre := true)
    if let some stopOff := stopOff? then
      if (← isGoalAtAtomStopOff subGoal initBaseExpr stopOff) then reachedStop := true
    let (pcEnd, PEnd) ← subGoal.withContext do
      let endTy := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
      let (pcE, pE) := (endTy.getArg! 1, endTy.getArg! 2)
      unless (← isDefEq mPcNext pcE) && (← isDefEq mPNext pE) do
        throwError "u_invntt37_steps: internal error unifying chunk boundary state"
      subGoal.assign (mkApp3 (mkConst ``Carbon.Reaches.refl) onExit pcE pE)
      Pure.pure (← instantiateMVars pcE, ← instantiateMVars pE)
    let (chunkPrf, chunkTy) := (← instantiateMVars mChunk, ← instantiateMVars rawChunkTy)
    let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit pcEnd PEnd post)
    let cutBody := mkAppN (mkConst ``Carbon.Reaches.cut_at) #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
    curGoal.assign (mkApp (Expr.lam `_hChunk chunkTy cutBody .default) chunkPrf)
    return (← latchGoalRegsIfNeeded mNext.mvarId! latchMode, stepsDone, reachedStop, lastErr?)

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNttStep
