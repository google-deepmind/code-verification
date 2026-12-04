/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# Fast `O(1)` Relocation-Free `subAtom` Stepper for `FromSeed` Binomial NTT (`FromSeedNttStep`)

Dispatches straight-line AdvSIMD (`add`, `sub`, `mla`, `mul`, `sqdmulh`, `sshr`, `movi`, `mvni`,
`dup`), GPR (`movz`, `mov`, `add`, `cmp`), and `16`-byte slot `ldr`/`str`/`ldp`/`stp` instructions
in `O(1)` via `WordTree` without `symStepCore` `simp` passes (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttStep

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac SepPersistent SepProp Entails MachineRegs Reaches regsOwn ptsTo ptsToUninit)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (polySlots128 polySlots128_eq_ptsTo vecSlotsFrom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (poly32Bytes poly32Bytes_eq_vecs128Bytes)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSshr8h
)

/-! ## 1. `32 × 16`-Byte Output Slot Bundle (`outPoly32Slots`) & `O(1)` Step Lemmas -/

@[expose] def outPoly32Slots (outBase : BitVec 64) (vecs : Fin 32 → BitVec 128) : SepProp :=
  ptsTo (outBase + 0x0#64) .full (leBytes128 (vecs 0)) ∗
  ptsTo (outBase + 0x10#64) .full (leBytes128 (vecs 1)) ∗
  ptsTo (outBase + 0x20#64) .full (leBytes128 (vecs 2)) ∗
  ptsTo (outBase + 0x30#64) .full (leBytes128 (vecs 3)) ∗
  ptsTo (outBase + 0x40#64) .full (leBytes128 (vecs 4)) ∗
  ptsTo (outBase + 0x50#64) .full (leBytes128 (vecs 5)) ∗
  ptsTo (outBase + 0x60#64) .full (leBytes128 (vecs 6)) ∗
  ptsTo (outBase + 0x70#64) .full (leBytes128 (vecs 7)) ∗
  ptsTo (outBase + 0x80#64) .full (leBytes128 (vecs 8)) ∗
  ptsTo (outBase + 0x90#64) .full (leBytes128 (vecs 9)) ∗
  ptsTo (outBase + 0xa0#64) .full (leBytes128 (vecs 10)) ∗
  ptsTo (outBase + 0xb0#64) .full (leBytes128 (vecs 11)) ∗
  ptsTo (outBase + 0xc0#64) .full (leBytes128 (vecs 12)) ∗
  ptsTo (outBase + 0xd0#64) .full (leBytes128 (vecs 13)) ∗
  ptsTo (outBase + 0xe0#64) .full (leBytes128 (vecs 14)) ∗
  ptsTo (outBase + 0xf0#64) .full (leBytes128 (vecs 15)) ∗
  ptsTo (outBase + 0x100#64) .full (leBytes128 (vecs 16)) ∗
  ptsTo (outBase + 0x110#64) .full (leBytes128 (vecs 17)) ∗
  ptsTo (outBase + 0x120#64) .full (leBytes128 (vecs 18)) ∗
  ptsTo (outBase + 0x130#64) .full (leBytes128 (vecs 19)) ∗
  ptsTo (outBase + 0x140#64) .full (leBytes128 (vecs 20)) ∗
  ptsTo (outBase + 0x150#64) .full (leBytes128 (vecs 21)) ∗
  ptsTo (outBase + 0x160#64) .full (leBytes128 (vecs 22)) ∗
  ptsTo (outBase + 0x170#64) .full (leBytes128 (vecs 23)) ∗
  ptsTo (outBase + 0x180#64) .full (leBytes128 (vecs 24)) ∗
  ptsTo (outBase + 0x190#64) .full (leBytes128 (vecs 25)) ∗
  ptsTo (outBase + 0x1a0#64) .full (leBytes128 (vecs 26)) ∗
  ptsTo (outBase + 0x1b0#64) .full (leBytes128 (vecs 27)) ∗
  ptsTo (outBase + 0x1c0#64) .full (leBytes128 (vecs 28)) ∗
  ptsTo (outBase + 0x1d0#64) .full (leBytes128 (vecs 29)) ∗
  ptsTo (outBase + 0x1e0#64) .full (leBytes128 (vecs 30)) ∗
  ptsTo (outBase + 0x1f0#64) .full (leBytes128 (vecs 31))

theorem outPoly32Slots_eq_poly32 (outBase : BitVec 64) (vecs : Fin 32 → BitVec 128) :
    outPoly32Slots outBase vecs = ptsTo outBase .full (poly32Bytes vecs) := by
  rw [poly32Bytes_eq_vecs128Bytes, ← polySlots128_eq_ptsTo]
  unfold polySlots128 outPoly32Slots
  have hf : ∀ (n : Nat) (h : n < 32), (⟨n, h⟩ : Fin 32) = Fin.ofNat 32 n := by
    intro n h; ext; simp [Nat.mod_eq_of_lt h]
  simp only [vecSlotsFrom, Nat.reduceAdd, Nat.reduceMod, hf, Fin.ofNat_eq_cast, Carbon.sepConj_emp]
  rfl

theorem pc_step4 (base off next : BitVec 64) (h : off + 4#64 = next) :
    (base + off) + 4#64 = base + next := by rw [BitVec.add_assoc, h]

theorem add_off16 (b d1 d2 : BitVec 64) (h : d1 + 16#64 = d2) :
    (b + d1) + 16#64 = b + d2 := by rw [BitVec.add_assoc, h]

theorem single128_len_eq (a b : BitVec 128) : (leBytes128 a).length = (leBytes128 b).length := by
  rw [Carbon.length_leBytes128, Carbon.length_leBytes128]

theorem evalPure_simdSshr8h_1 (pc : BitVec 64) (rn rd : Arm64.VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdImmShift true false 3#4 7#3 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdSshr8h (rb.readVReg128 rn) 1)) :=
  LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts.evalPure_simdSshr8h pc 3#4 7#3 rn rd rb 1 rfl rfl

theorem evalPure_simdSshr8h_11 (pc : BitVec 64) (rn rd : Arm64.VReg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdImmShift true false 2#4 5#3 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdSshr8h (rb.readVReg128 rn) 11)) :=
  LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts.evalPure_simdSshr8h pc 2#4 5#3 rn rd rb 11 rfl rfl

theorem evalPure_movz32_0 (pc : BitVec 64) (rd : Arm64.Reg) (imm16 : BitVec 16) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.moveWide .W32 .MOVZ rd imm16 0) rb =
      some (pc + 4#64, rb.writeReg64 rd (imm16.zeroExtend 64)) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalMoveWidePure, MachineRegs.writeReg]
  congr 3; apply BitVec.eq_of_getLsbD_eq; intro i _; simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend]

theorem evalPure_mov64_xzr (pc : BitVec 64) (rd rm : Arm64.Reg) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.logicalShift .W64 .ORR rd .xzr rm .LSL 0) rb =
      some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rm)) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalLogicalShiftPure, Carbon.evalLogicalPure,
    Carbon.applyOptPState, Arm64.shiftVal, Arm64.shift64, MachineRegs.writeReg,
    MachineRegs.readReg, MachineRegs.readReg64]; simp

theorem evalMemReadAddr_ldpQ128_addr (pc : BitVec 64) (vt1 vt2 : Arm64.VReg) (base : Arm64.Reg)
    (imm addr : BitVec 64) (rb : MachineRegs) (haddr : rb.readReg64 base + imm = addr) :
    Carbon.evalMemReadAddr? pc (.ldpSimd .Q128 vt1 vt2 (.Offset base imm)) rb = some (addr, 32) := by
  subst haddr; rfl

theorem evalMemReadFinish_ldpQ128_pair (pc : BitVec 64) (vt1 vt2 : Arm64.VReg) (base : Arm64.Reg)
    (imm : BitVec 64) (rb : MachineRegs) (v1 v2 : BitVec 128) :
    Carbon.evalMemReadFinish? pc (.ldpSimd .Q128 vt1 vt2 (.Offset base imm)) rb (leBytes128 v1 ++ leBytes128 v2) =
      some (pc + 4#64, (rb.writeVReg128 vt1 v1).writeVReg128 vt2 v2) := by
  dsimp only [Carbon.evalMemReadFinish?, Carbon.decodeSimdSizedPure, Arm64.SimdMemSize.bytes,
    Carbon.evalAddrModePure, Carbon.applyAddrWritebackPure]
  rw [Carbon.word128OfBytesLE_append_leBytes128_zero,
      Carbon.word128OfBytesLE_append_leBytes128_sixteen, Carbon.word128OfBytesLE_leBytes128]

theorem evalMemWrite_stpQ128_addr (pc : BitVec 64) (vt1 vt2 : Arm64.VReg) (base : Arm64.Reg)
    (imm addr : BitVec 64) (rb : MachineRegs) (v1 v2 : BitVec 128)
    (haddr : rb.readReg64 base + imm = addr) (hv1 : rb.readVReg128 vt1 = v1) (hv2 : rb.readVReg128 vt2 = v2) :
    Carbon.evalMemWrite? pc (.stpSimd .Q128 vt1 vt2 (.Offset base imm)) rb =
      some (addr, leBytes128 v1 ++ leBytes128 v2, pc + 4#64, rb) := by subst haddr hv1 hv2; rfl

private theorem pair128_len (v1 v2 : BitVec 128) : (leBytes128 v1 ++ leBytes128 v2).length = 32 := by
  rw [List.length_append, Carbon.length_leBytes128, Carbon.length_leBytes128]

private theorem ptsTo_two16_eq_pair {a1 a2 : BitVec 64} (ha2 : a1 + 16#64 = a2) (dq : Dfrac) (v1 v2 : BitVec 128) :
    (ptsTo a1 dq (leBytes128 v1) ∗ ptsTo a2 dq (leBytes128 v2)) = ptsTo a1 dq (leBytes128 v1 ++ leBytes128 v2) := by
  subst ha2
  rw [Carbon.ptsTo_append (by rw [Carbon.length_leBytes128, Carbon.length_leBytes128]; decide), Carbon.length_leBytes128]

theorem step_ldpQ128_two16 {onExit : ProcessOutcome → Prop} {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {vt1 vt2 : Arm64.VReg} {base : Arm64.Reg}
    {imm a1 a2 : BitVec 64} {rb : MachineRegs} {dq : Dfrac} {v1 v2 : BitVec 128} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide) (hnone : Carbon.ObjLink.relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE atom.bytes off) = some (.ldpSimd .Q128 vt1 vt2 (.Offset base imm)))
    (hsp : Carbon.checkMemSPAligned (.ldpSimd .Q128 vt1 vt2 (.Offset base imm)) rb = true)
    (haddr : rb.readReg64 base + imm = a1) (ha2 : a1 + 16#64 = a2)
    (hcont : Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
      (ctx ∗ regsOwn ((rb.writeVReg128 vt1 v1).writeVReg128 vt2 v2) ∗ ptsTo a1 dq (leBytes128 v1) ∗ ptsTo a2 dq (leBytes128 v2) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ ptsTo a1 dq (leBytes128 v1) ∗ ptsTo a2 dq (leBytes128 v2) ∗ R) post := by
  have hp := ptsTo_two16_eq_pair ha2 dq v1 v2
  rw [← Carbon.sepConj_assoc (ptsTo a1 _ _), hp]
  refine Carbon.step_atom_memRead_noReloc hctx hoff_align hoff_bound hnone halign_atom hdec hsp
    (evalMemReadAddr_ldpQ128_addr _ vt1 vt2 base imm a1 rb haddr) (pair128_len v1 v2)
    (evalMemReadFinish_ldpQ128_pair _ vt1 vt2 base imm rb v1 v2) ?_
  rwa [← hp, Carbon.sepConj_assoc (ptsTo a1 _ _)]

theorem step_stpQ128_two16 {onExit : ProcessOutcome → Prop} {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {vt1 vt2 : Arm64.VReg} {base : Arm64.Reg}
    {imm a1 a2 : BitVec 64} {rb : MachineRegs} {o1 o2 n1 n2 : BitVec 128} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide) (hnone : Carbon.ObjLink.relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE atom.bytes off) = some (.stpSimd .Q128 vt1 vt2 (.Offset base imm)))
    (hsp : Carbon.checkMemSPAligned (.stpSimd .Q128 vt1 vt2 (.Offset base imm)) rb = true)
    (haddr : rb.readReg64 base + imm = a1) (ha2 : a1 + 16#64 = a2)
    (hv1 : rb.readVReg128 vt1 = n1) (hv2 : rb.readVReg128 vt2 = n2)
    (hcont : Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
      (ctx ∗ regsOwn rb ∗ ptsTo a1 .full (leBytes128 n1) ∗ ptsTo a2 .full (leBytes128 n2) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ ptsTo a1 .full (leBytes128 o1) ∗ ptsTo a2 .full (leBytes128 o2) ∗ R) post := by
  have hpOld := ptsTo_two16_eq_pair ha2 .full o1 o2; have hpNew := ptsTo_two16_eq_pair ha2 .full n1 n2
  rw [← Carbon.sepConj_assoc (ptsTo a1 _ _), hpOld]
  refine Carbon.step_atom_memWrite_ptsTo_noReloc hctx hoff_align hoff_bound hnone halign_atom hdec hsp
    (evalMemWrite_stpQ128_addr _ vt1 vt2 base imm a1 rb n1 n2 haddr hv1 hv2) (by rw [pair128_len, pair128_len]) ?_
  rwa [← hpNew, Carbon.sepConj_assoc (ptsTo a1 _ _)]

theorem step_stpQ128_uninit2 {onExit : ProcessOutcome → Prop} {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {vt1 vt2 : Arm64.VReg} {base : Arm64.Reg}
    {imm a1 a2 : BitVec 64} {rb : MachineRegs} {n1 n2 : BitVec 128} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide) (hnone : Carbon.ObjLink.relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE atom.bytes off) = some (.stpSimd .Q128 vt1 vt2 (.Offset base imm)))
    (hsp : Carbon.checkMemSPAligned (.stpSimd .Q128 vt1 vt2 (.Offset base imm)) rb = true)
    (haddr : rb.readReg64 base + imm = a1) (ha2 : a1 + 16#64 = a2)
    (hv1 : rb.readVReg128 vt1 = n1) (hv2 : rb.readVReg128 vt2 = n2)
    (hcont : Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
      (ctx ∗ regsOwn rb ∗ ptsTo a1 .full (leBytes128 n1) ∗ ptsTo a2 .full (leBytes128 n2) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ ptsToUninit a1 16 ∗ ptsToUninit a2 16 ∗ R) post := by
  have hu : (ptsToUninit a1 16 ∗ ptsToUninit a2 16) = ptsToUninit a1 32 := by
    subst ha2; exact (Carbon.ptsToUninit_add (by decide)).symm
  have hpNew := ptsTo_two16_eq_pair ha2 .full n1 n2
  rw [← Carbon.sepConj_assoc (ptsToUninit a1 _), hu]
  refine Carbon.step_atom_memWrite_uninit_exact_noReloc hctx hoff_align hoff_bound hnone halign_atom hdec hsp
    (evalMemWrite_stpQ128_addr _ vt1 vt2 base imm a1 rb n1 n2 haddr hv1 hv2) rfl (pair128_len n1 n2) ?_
  rwa [← hpNew, Carbon.sepConj_assoc (ptsTo a1 _ _)]

/-! ## 2. `MetaM` `WordTree` Fast Stepper (`fromseed_ntt_steps`) -/

section FastMeta

open Lean Meta Elab Tactic
open Carbon.SymExecImpl (parseAtomPc? evalClosedBitVecNat? mkBv64OfNat
  mkCheckedDecideProof? resolveCodeAtomAndCtx findRegsOwnInAtoms rearrangeReachesGoal applyStepLemma)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  evalPure_simdAdd8h evalPure_simdSub8h evalPure_simdMla8h evalPure_simdMul8h sqdmulhSatFlags evalPure_simdSqdmulh8h
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm (
  isModImmConstOpc modImmConst128 evalPure_simdModImm_const
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves (
  WordTree decode_of_checkWordTree evalPure_dup8h
  evalPure_addImm64_noshift evalPure_cmpImm64_noshift
  evalMemReadAddr_ldrQ128_addr evalMemReadFinish_ldrQ128_leBytes128 evalMemWrite_strQ128_addr
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step (CachedAtomFacts buildCachedAtomFacts?)

public meta structure FastNttAtomFacts where
  base : CachedAtomFacts
  treeE : Expr
  hChk : Expr
  wordLits : Array Expr
  decoded : Array (Option (Arm64.Instr × Expr × Expr))

private meta def regToExpr : Arm64.Reg → Expr
  | .gpr r => mkApp (mkConst ``Arm64.Reg.gpr) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 5) (mkNatLit r.toNat))
  | .sp => mkConst ``Arm64.Reg.sp
  | .xzr => mkConst ``Arm64.Reg.xzr

private meta def gprIdx? : Arm64.Reg → Option Nat
  | .gpr r => if r.toNat < 31 then some r.toNat else none
  | .sp => some 31
  | .xzr => none

private meta def mkClosedDecideCached (dCache : IO.Ref (ExprMap Expr)) (prop : Expr) : MetaM Expr := do
  if let some h := (← dCache.get)[prop]? then return h
  let some h ← mkCheckedDecideProof? prop | throwError "mkClosedDecideCached failed: {prop}"
  dCache.modify (·.insert prop h); return h

private meta def instrToExpr? (inst : Arm64.Instr) : Option Expr :=
  let bE := fun (b : Bool) => if b then mkConst ``Bool.true else mkConst ``Bool.false
  let bv := fun (w n : Nat) => mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n)
  let am := fun (base : Arm64.Reg) (imm : BitVec 64) => mkApp2 (mkConst ``Arm64.AddrMode.Offset) (regToExpr base) (bv 64 imm.toNat)
  let qSz := mkConst ``Arm64.SimdMemSize.Q128
  match inst with
  | .simdThreeSame q u sz rm op rn rd =>
    some (mkAppN (mkConst ``Arm64.Instr.simdThreeSame) #[bE q, bE u, bv 2 sz.toNat, bv 5 rm.toNat, bv 5 op.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .simdImmShift q u immh immb opc rn rd =>
    some (mkAppN (mkConst ``Arm64.Instr.simdImmShift) #[bE q, bE u, bv 4 immh.toNat, bv 3 immb.toNat, bv 5 opc.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .simdInsDup q op imm5 imm4 rn rd =>
    some (mkAppN (mkConst ``Arm64.Instr.simdInsDup) #[bE q, bE op, bv 5 imm5.toNat, bv 4 imm4.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .ldrSimd .Q128 vt (.Offset base imm) => some (mkApp3 (mkConst ``Arm64.Instr.ldrSimd) qSz (bv 5 vt.toNat) (am base imm))
  | .strSimd .Q128 vt (.Offset base imm) => some (mkApp3 (mkConst ``Arm64.Instr.strSimd) qSz (bv 5 vt.toNat) (am base imm))
  | .ldpSimd .Q128 vt1 vt2 (.Offset base imm) => some (mkApp4 (mkConst ``Arm64.Instr.ldpSimd) qSz (bv 5 vt1.toNat) (bv 5 vt2.toNat) (am base imm))
  | .stpSimd .Q128 vt1 vt2 (.Offset base imm) => some (mkApp4 (mkConst ``Arm64.Instr.stpSimd) qSz (bv 5 vt1.toNat) (bv 5 vt2.toNat) (am base imm))
  | .moveWide .W32 .MOVZ rd imm16 hw =>
    some (mkAppN (mkConst ``Arm64.Instr.moveWide) #[mkConst ``Arm64.RegWidth.W32, mkConst ``Arm64.MoveWideOp.MOVZ, regToExpr rd, bv 16 imm16.toNat, mkNatLit hw])
  | .logicalShift .W64 .ORR rd rn rm .LSL amt =>
    some (mkAppN (mkConst ``Arm64.Instr.logicalShift) #[mkConst ``Arm64.RegWidth.W64, mkConst ``Arm64.LogicalOp.ORR, regToExpr rd, regToExpr rn, regToExpr rm, mkConst ``Arm64.ShiftType.LSL, mkNatLit amt])
  | .addSubImm .W64 .ADD rd rn imm12 false =>
    some (mkAppN (mkConst ``Arm64.Instr.addSubImm) #[mkConst ``Arm64.RegWidth.W64, mkConst ``Arm64.AddSubOp.ADD, regToExpr rd, regToExpr rn, bv 12 imm12.toNat, bE false])
  | .addSubImm .W64 .SUBS .xzr rn imm12 false =>
    some (mkAppN (mkConst ``Arm64.Instr.addSubImm) #[mkConst ``Arm64.RegWidth.W64, mkConst ``Arm64.AddSubOp.SUBS, mkConst ``Arm64.Reg.xzr, regToExpr rn, bv 12 imm12.toNat, bE false])
  | _ => none

public meta def buildFastNttAtomFacts? (dCache : IO.Ref (ExprMap Expr)) (mvarId : MVarId) : MetaM (Option FastNttAtomFacts) := do
  let some cb ← buildCachedAtomFacts? mvarId | return none
  let some (treeE, hChk, wordLits) := cb.wordTree? | return none
  mvarId.withContext do
    let mut decoded : Array (Option (Arm64.Instr × Expr × Expr)) := Array.mkEmpty wordLits.size
    for wLit in wordLits do
      let some wBv ← evalClosedBitVecNat? 32 wLit | return none
      match Arm64.decode wBv >>= fun i => (instrToExpr? i).map (i, ·) with
      | some (inst, instExpr) =>
        let decProp := mkApp3 (mkConst ``Eq [Level.one]) (mkApp (mkConst ``Option [Level.zero]) (mkConst ``Arm64.Instr))
          (mkApp (mkConst ``Arm64.decode) wLit) (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr)
        decoded := decoded.push (some (inst, instExpr, ← mkClosedDecideCached dCache decProp))
      | none => decoded := decoded.push none
    return some ⟨cb, treeE, hChk, wordLits, decoded⟩

private meta def mkHa2Proof? (a1 a2 : Expr) : MetaM (Option Expr) := do
  let a1c := a1.cleanupAnnotations; let a2c := a2.cleanupAnnotations
  if a1c.isAppOfArity ``HAdd.hAdd 6 && a2c.isAppOfArity ``HAdd.hAdd 6 then
    let b1 := a1c.getArg! 4; let d1 := a1c.getArg! 5; let b2 := a2c.getArg! 4; let d2 := a2c.getArg! 5
    if b1 == b2 then
      if let (some v1, some v2) := (← evalClosedBitVecNat? 64 d1, ← evalClosedBitVecNat? 64 d2) then
        if (v1.toNat + 16) % (2 ^ 64) == v2.toNat then
          let hAdd16 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkApp (mkConst ``BitVec) (mkNatLit 64)) d2)
            (← mkEq (← mkAppM ``HAdd.hAdd #[d1, mkBv64OfNat 16]) d2)
          return some (mkAppN (mkConst ``add_off16) #[b1, d1, d2, hAdd16])
  return none

private meta def findSlot16Hit? (atoms : Array Expr) (regsIdx : Nat) (ctxIdxs : Array Nat)
    (eaProbe : Expr) (allowUninit : Bool) : MetaM (Option (Nat × Expr × Option Expr)) := do
  for i in [0 : atoms.size] do
    if i != regsIdx && !ctxIdxs.contains i then
      let a := atoms[i]!.cleanupAnnotations
      if allowUninit && a.isAppOfArity ``ptsToUninit 2 &&
         (a.getArg! 0 == eaProbe || (← withReducible (isDefEq (a.getArg! 0) eaProbe))) then
        return some (i, a.getArg! 0, none)
      if a.isAppOfArity ``ptsTo 3 && (a.getArg! 2).cleanupAnnotations.isAppOfArity ``Arm64.leBytes128 1 &&
         (a.getArg! 0 == eaProbe || (← withReducible (isDefEq (a.getArg! 0) eaProbe))) then
        return some (i, a.getArg! 0, some ((a.getArg! 2).cleanupAnnotations.getArg! 0))
  return none

public meta def tryStepFastNtt? (dCache : IO.Ref (ExprMap Expr)) (hspAlignExpr? : Option Expr)
    (mvarId : MVarId) (c : FastNttAtomFacts) : MetaM (Option MVarId) :=
  mvarId.withContext do
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``Carbon.Reaches 4 do return none
    let onExit := goalTy.getArg! 0; let pcOrig := goalTy.getArg! 1; let P := goalTy.getArg! 2; let post := goalTy.getArg! 3
    let some (plExpr, atomIdExpr, curOff, hPcEq?) ← parseAtomPc? pcOrig | return none
    let kWord := curOff / 4
    if curOff % 4 != 0 || curOff + 4 > c.base.atomLen || kWord >= c.decoded.size then return none
    let some (inst, instExpr, hDecLit) := c.decoded[kWord]! | return none
    let flat ← Carbon.flattenSepConj P
    let some (atomExpr, ctx0, hCode0, _, ctxIdxs0) ←
      (try some <$> resolveCodeAtomAndCtx flat.atoms plExpr atomIdExpr none catch _ => Pure.pure none) | return none
    if c.base.atomExpr != atomExpr then return none
    let wLit := c.wordLits[kWord]!; let (regsIdx, rbExpr) ← findRegsOwnInAtoms flat.atoms ctxIdxs0
    let rbC := rbExpr.cleanupAnnotations
    unless rbC.isAppOfArity ``Carbon.MachineRegs.mk 35 do return none
    let f34 := rbC.getAppArgs.extract 0 34
    let srE := (rbC.getArg! 34).cleanupAnnotations
    let svArgs : Array Expr :=
      if srE.isAppOfArity ``Carbon.SimdRegs.mk 32 then srE.getAppArgs
      else Array.ofFn fun (i : Fin 32) => mkProj ``Carbon.SimdRegs i.val srE
    let baseExpr := mkApp2 (mkConst ``Carbon.ObjLink.LinkPlacement.atomAddr) plExpr (mkApp (mkConst ``Carbon.ObjLink.CodeAtom.id) atomExpr)
    let targetPc ← mkAppM ``HAdd.hAdd #[baseExpr, mkBv64OfNat curOff]
    let hLeLit ← mkClosedDecideCached dCache (← mkAppM ``LE.le #[mkNatLit (curOff + 4), mkNatLit c.base.atomLen])
    let hBnd ← mkAppM ``Eq.mp #[← mkCongrArg (← mkAppM ``LE.le #[mkNatLit (curOff + 4)]) c.base.hAtomLenSymm, hLeLit]
    let hOffAlign ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 0)) (← mkEq (← mkAppM ``HMod.hMod #[mkNatLit curOff, mkNatLit 4]) (mkNatLit 0))
    let relocNone := mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``Carbon.ObjLink.RelocSite)
    let hNone ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkApp (mkConst ``Option [Level.zero]) (mkConst ``Carbon.ObjLink.RelocSite)) relocNone)
      (mkApp3 (mkConst ``Eq [Level.one]) (mkApp (mkConst ``Option [Level.zero]) (mkConst ``Carbon.ObjLink.RelocSite)) (mkApp2 (mkConst ``Carbon.ObjLink.relocSiteAt) (mkApp (mkConst ``Carbon.ObjLink.CodeAtom.relocs) atomExpr) (mkNatLit curOff)) relocNone)
    let hMul4 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit curOff)) (← mkEq (← mkAppM ``HMul.hMul #[mkNatLit 4, mkNatLit kWord]) (mkNatLit curOff))
    let hLookup ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkApp (mkConst ``BitVec) (mkNatLit 32)) wLit)
      (← mkEq (mkApp2 (mkConst ``WordTree.lookup) c.treeE (mkNatLit kWord)) wLit)
    let hDec := mkAppN (mkConst ``decode_of_checkWordTree) #[c.base.bytesExpr, c.treeE, mkNatLit kWord, mkNatLit curOff, wLit, instExpr, c.hChk, hMul4, hBnd, hLookup, hDecLit]
    let extraArgs := #[(`hctx, hCode0), (`hoff_align, hOffAlign), (`hoff_bound, hBnd), (`hnone, hNone), (`halign_atom, c.base.hAlignAtom), (`hdec, hDec)]
    let mkBv := fun (w n : Nat) => mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n)
    let mkRb := fun (f : Array Expr) (s : Array Expr) => mkAppN (mkConst ``Carbon.MachineRegs.mk) (f.push (mkAppN (mkConst ``Carbon.SimdRegs.mk) s))
    let bv64Ty := mkApp (mkConst ``BitVec) (mkNatLit 64); let bv128Ty := mkApp (mkConst ``BitVec) (mkNatLit 128)
    let fastFinishRb := fun (contGoal : MVarId) (rbNorm : Expr) =>
      contGoal.withContext do
        let gTy := (← instantiateMVars (← contGoal.getType)).cleanupAnnotations
        let preR := (gTy.getArg! 2).cleanupAnnotations; let pcRaw := gTy.getArg! 1; let rest1 := (preR.getArg! 1).cleanupAnnotations
        let rbRaw := (rest1.getArg! 0).cleanupAnnotations.getArg! 0
        let curE := mkBv64OfNat curOff; let nextE := mkBv64OfNat (curOff + 4)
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
      pureHit? := some (mkAppN (mkConst ``evalPure_simdAdd8h) #[targetPc, mkBv 5 rm.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr], mkRb f34 (svArgs.set! rd.toNat (mkApp2 (mkConst ``simdAdd8h) svArgs[rn.toNat]! svArgs[rm.toNat]!)))
    | .simdThreeSame true true 1#2 rm 16#5 rn rd =>
      pureHit? := some (mkAppN (mkConst ``evalPure_simdSub8h) #[targetPc, mkBv 5 rm.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr], mkRb f34 (svArgs.set! rd.toNat (mkApp2 (mkConst ``simdSub8h) svArgs[rn.toNat]! svArgs[rm.toNat]!)))
    | .simdThreeSame true false 1#2 rm 18#5 rn rd =>
      pureHit? := some (mkAppN (mkConst ``evalPure_simdMla8h) #[targetPc, mkBv 5 rm.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr], mkRb f34 (svArgs.set! rd.toNat (mkApp3 (mkConst ``simdMla8h) svArgs[rd.toNat]! svArgs[rn.toNat]! svArgs[rm.toNat]!)))
    | .simdThreeSame true false 1#2 rm 19#5 rn rd =>
      pureHit? := some (mkAppN (mkConst ``evalPure_simdMul8h) #[targetPc, mkBv 5 rm.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr], mkRb f34 (svArgs.set! rd.toNat (mkApp2 (mkConst ``simdMul8h) svArgs[rn.toNat]! svArgs[rm.toNat]!)))
    | .simdThreeSame true false 1#2 rm 22#5 rn rd =>
      let newFpsr ← mkAppM ``HOr.hOr #[f34[33]!, mkApp3 (mkConst ``sqdmulhSatFlags) (mkBv 2 1) svArgs[rn.toNat]! svArgs[rm.toNat]!]
      pureHit? := some (mkAppN (mkConst ``evalPure_simdSqdmulh8h) #[targetPc, mkBv 5 rm.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr], mkRb (f34.set! 33 newFpsr) (svArgs.set! rd.toNat (mkApp2 (mkConst ``simdSqdmulh8h) svArgs[rn.toNat]! svArgs[rm.toNat]!)))
    | .simdImmShift true false 3#4 7#3 0#5 rn rd =>
      pureHit? := some (mkAppN (mkConst ``evalPure_simdSshr8h_1) #[targetPc, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr], mkRb f34 (svArgs.set! rd.toNat (mkApp2 (mkConst ``simdSshr8h) svArgs[rn.toNat]! (mkNatLit 1))))
    | .simdImmShift true false 2#4 5#3 0#5 rn rd =>
      pureHit? := some (mkAppN (mkConst ``evalPure_simdSshr8h_11) #[targetPc, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr], mkRb f34 (svArgs.set! rd.toNat (mkApp2 (mkConst ``simdSshr8h) svArgs[rn.toNat]! (mkNatLit 11))))
    | .simdImmShift true op 0#4 immb opc rn rd =>
      if isModImmConstOpc op opc then
        let cLit := mkApp (mkConst ``dup8x16) (mkBv 16 ((modImmConst128 op immb opc rn).toNat % 65536))
        let opE := if op then mkConst ``Bool.true else mkConst ``Bool.false
        let hOpc ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)) (← mkEq (mkApp2 (mkConst ``isModImmConstOpc) opE (mkBv 5 opc.toNat)) (mkConst ``Bool.true))
        let hC ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Ty cLit) (← mkEq (mkApp4 (mkConst ``modImmConst128) opE (mkBv 3 immb.toNat) (mkBv 5 opc.toNat) (mkBv 5 rn.toNat)) cLit)
        pureHit? := some (mkAppN (mkConst ``evalPure_simdModImm_const) #[targetPc, opE, mkBv 3 immb.toNat, mkBv 5 opc.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr, cLit, hOpc, hC], mkRb f34 (svArgs.set! rd.toNat cLit))
    | .moveWide .W32 .MOVZ rd imm16 0 =>
      if let some dstIdx := gprIdx? rd then if rd != .sp then
        pureHit? := some (mkAppN (mkConst ``evalPure_movz32_0) #[targetPc, regToExpr rd, mkBv 16 imm16.toNat, rbExpr], mkRb (f34.set! dstIdx (mkBv64OfNat imm16.toNat)) svArgs)
    | .logicalShift .W64 .ORR rd .xzr rm .LSL 0 =>
      if let some dstIdx := gprIdx? rd then if rd != .sp then
        if let some srcVal := (if rm == .xzr then some (mkBv64OfNat 0) else (gprIdx? rm).map (f34[·]!)) then
          pureHit? := some (mkAppN (mkConst ``evalPure_mov64_xzr) #[targetPc, regToExpr rd, regToExpr rm, rbExpr], mkRb (f34.set! dstIdx srcVal) svArgs)
    | .addSubImm .W64 .ADD rd rn imm12 false =>
      if let (some dstIdx, some srcIdx) := (gprIdx? rd, gprIdx? rn) then if rd != .sp then
        let imm12E := mkBv 12 imm12.toNat; let imm64E := mkBv64OfNat imm12.toNat; let rdE := regToExpr rd
        let hrd ← mkClosedDecideCached dCache (← mkAppM ``Ne #[rdE, mkConst ``Arm64.Reg.sp])
        let himm ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Ty imm64E) (← mkEq (mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 12) (mkNatLit 64) imm12E) imm64E)
        pureHit? := some (mkAppN (mkConst ``evalPure_addImm64_noshift) #[targetPc, rdE, regToExpr rn, imm12E, imm64E, rbExpr, hrd, himm], mkRb (f34.set! dstIdx (← mkAppM ``HAdd.hAdd #[f34[srcIdx]!, imm64E])) svArgs)
    | .addSubImm .W64 .SUBS .xzr rn imm12 false =>
      if let some srcIdx := gprIdx? rn then
        let imm12E := mkBv 12 imm12.toNat; let imm64E := mkBv64OfNat imm12.toNat
        let himm ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Ty imm64E) (← mkEq (mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 12) (mkNatLit 64) imm12E) imm64E)
        pureHit? := some (mkAppN (mkConst ``evalPure_cmpImm64_noshift) #[targetPc, regToExpr rn, imm12E, imm64E, rbExpr, himm], mkRb (f34.set! 32 (mkApp3 (mkConst ``Carbon.subPState) (mkNatLit 64) f34[srcIdx]! imm12E |> fun _ => mkApp3 (mkConst ``Carbon.subPState) (mkNatLit 64) f34[srcIdx]! imm64E)) svArgs)
    | .simdInsDup true false 2#5 1#4 rn rd =>
      if rn.toNat < 31 then if let some xBv ← evalClosedBitVecNat? 64 f34[rn.toNat]! then
        pureHit? := some (mkAppN (mkConst ``evalPure_dup8h) #[targetPc, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr], mkRb f34 (svArgs.set! rd.toNat (mkApp (mkConst ``dup8x16) (mkBv 16 (xBv.toNat % 65536)))))
    | _ => Pure.pure ()
    if let some (hEval, rbN) := pureHit? then
      let (arrGoal, _) ← rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post #[ctx0, mkApp (mkConst ``Carbon.regsOwn) rbExpr] flat.atoms (ctxIdxs0 ++ #[regsIdx])
      let contGoal ← applyStepLemma arrGoal ``Carbon.ObjLink.step_atom_pure_noReloc (extraArgs.push (`heval, hEval))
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
      let immE := mkBv64OfNat imm.toNat; let baseE := regToExpr base
      let some (ptsIdx, pAddr, some oldVal) ← findSlot16Hit? flat.atoms regsIdx ctxIdxs0 (← mkAppM ``HAdd.hAdd #[f34[bIdx]!, immE]) false | return none
      let some hSp ← mkHSp base | return none
      let hAddr ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Ty pAddr) (← mkEq (← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``Carbon.MachineRegs.readReg64) rbExpr baseE, immE]) pAddr)
      let (arrGoal, _) ← rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post #[ctx0, mkApp (mkConst ``Carbon.regsOwn) rbExpr, flat.atoms[ptsIdx]!] flat.atoms (ctxIdxs0 ++ #[regsIdx, ptsIdx])
      let hAd := mkAppN (mkConst ``evalMemReadAddr_ldrQ128_addr) #[targetPc, mkBv 5 vt.toNat, baseE, immE, pAddr, rbExpr, hAddr]
      let hFin := mkAppN (mkConst ``evalMemReadFinish_ldrQ128_leBytes128) #[targetPc, mkBv 5 vt.toNat, baseE, immE, rbExpr, oldVal]
      let contGoal ← applyStepLemma arrGoal ``Carbon.step_atom_memRead_noReloc (extraArgs ++ #[(`hsp, hSp), (`had, hAd), (`hlen, mkApp (mkConst ``Carbon.length_leBytes128) oldVal), (`hfin, hFin)])
      return some (← fastFinishRb contGoal (mkRb f34 (svArgs.set! vt.toNat oldVal)))
    | .strSimd .Q128 vt (.Offset base imm) =>
      let some bIdx := gprIdx? base | return none
      let immE := mkBv64OfNat imm.toNat; let baseE := regToExpr base
      let some (ptsIdx, pAddr, oldVal?) ← findSlot16Hit? flat.atoms regsIdx ctxIdxs0 (← mkAppM ``HAdd.hAdd #[f34[bIdx]!, immE]) true | return none
      let newVal := svArgs[vt.toNat]!
      let some hSp ← mkHSp base | return none
      let hAddr ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Ty pAddr) (← mkEq (← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``Carbon.MachineRegs.readReg64) rbExpr baseE, immE]) pAddr)
      let hVal ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Ty newVal) (← mkEq (mkApp2 (mkConst ``Carbon.MachineRegs.readVReg128) rbExpr (mkBv 5 vt.toNat)) newVal)
      let (arrGoal, _) ← rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post #[ctx0, mkApp (mkConst ``Carbon.regsOwn) rbExpr, flat.atoms[ptsIdx]!] flat.atoms (ctxIdxs0 ++ #[regsIdx, ptsIdx])
      let hEv := mkAppN (mkConst ``evalMemWrite_strQ128_addr) #[targetPc, mkBv 5 vt.toNat, baseE, immE, pAddr, rbExpr, newVal, hAddr, hVal]
      let contGoal ← if let some oldV := oldVal? then
          applyStepLemma arrGoal ``Carbon.step_atom_memWrite_ptsTo_noReloc (extraArgs ++ #[(`hsp, hSp), (`heval, hEv), (`hlen, mkApp2 (mkConst ``single128_len_eq) oldV newVal)])
        else applyStepLemma arrGoal ``Carbon.step_atom_memWrite_uninit_exact_noReloc (extraArgs ++ #[(`hsp, hSp), (`heval, hEv), (`haddr, mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Ty pAddr), (`hlen, mkApp (mkConst ``Carbon.length_leBytes128) newVal)])
      return some (← fastFinishRb contGoal rbExpr)
    | .ldpSimd .Q128 vt1 vt2 (.Offset base imm) =>
      let some bIdx := gprIdx? base | return none
      let immE := mkBv64OfNat imm.toNat; let baseE := regToExpr base
      let some (idx1, a1, some oldV1) ← findSlot16Hit? flat.atoms regsIdx ctxIdxs0 (← mkAppM ``HAdd.hAdd #[f34[bIdx]!, immE]) false | return none
      let some (idx2, a2, some oldV2) ← findSlot16Hit? flat.atoms regsIdx (ctxIdxs0.push idx1) (← mkAppM ``HAdd.hAdd #[f34[bIdx]!, mkBv64OfNat ((imm.toNat + 16) % (2 ^ 64))]) false | return none
      let some ha2 ← mkHa2Proof? a1 a2 | return none
      let some hSp ← mkHSp base | return none
      let hAddr ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Ty a1) (← mkEq (← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``Carbon.MachineRegs.readReg64) rbExpr baseE, immE]) a1)
      let (arrGoal, _) ← rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post #[ctx0, mkApp (mkConst ``Carbon.regsOwn) rbExpr, flat.atoms[idx1]!, flat.atoms[idx2]!] flat.atoms (ctxIdxs0 ++ #[regsIdx, idx1, idx2])
      let contGoal ← applyStepLemma arrGoal ``step_ldpQ128_two16 (extraArgs ++ #[(`hsp, hSp), (`haddr, hAddr), (`ha2, ha2)])
      return some (← fastFinishRb contGoal (mkRb f34 ((svArgs.set! vt1.toNat oldV1).set! vt2.toNat oldV2)))
    | .stpSimd .Q128 vt1 vt2 (.Offset base imm) =>
      let some bIdx := gprIdx? base | return none
      let immE := mkBv64OfNat imm.toNat; let baseE := regToExpr base
      let some (idx1, a1, old1?) ← findSlot16Hit? flat.atoms regsIdx ctxIdxs0 (← mkAppM ``HAdd.hAdd #[f34[bIdx]!, immE]) true | return none
      let some (idx2, a2, old2?) ← findSlot16Hit? flat.atoms regsIdx (ctxIdxs0.push idx1) (← mkAppM ``HAdd.hAdd #[f34[bIdx]!, mkBv64OfNat ((imm.toNat + 16) % (2 ^ 64))]) true | return none
      let some ha2 ← mkHa2Proof? a1 a2 | return none
      let some hSp ← mkHSp base | return none
      let hAddr ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Ty a1) (← mkEq (← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``Carbon.MachineRegs.readReg64) rbExpr baseE, immE]) a1)
      let nV1 := svArgs[vt1.toNat]!; let nV2 := svArgs[vt2.toNat]!
      let hV1 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Ty nV1) (← mkEq (mkApp2 (mkConst ``Carbon.MachineRegs.readVReg128) rbExpr (mkBv 5 vt1.toNat)) nV1)
      let hV2 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Ty nV2) (← mkEq (mkApp2 (mkConst ``Carbon.MachineRegs.readVReg128) rbExpr (mkBv 5 vt2.toNat)) nV2)
      let (arrGoal, _) ← rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post #[ctx0, mkApp (mkConst ``Carbon.regsOwn) rbExpr, flat.atoms[idx1]!, flat.atoms[idx2]!] flat.atoms (ctxIdxs0 ++ #[regsIdx, idx1, idx2])
      let stepLem ← match old1?, old2? with
        | some _, some _ => Pure.pure ``step_stpQ128_two16
        | none, none => Pure.pure ``step_stpQ128_uninit2
        | _, _ => return none
      let contGoal ← applyStepLemma arrGoal stepLem (extraArgs ++ #[(`hsp, hSp), (`haddr, hAddr), (`ha2, ha2), (`hv1, hV1), (`hv2, hV2)])
      return some (← fastFinishRb contGoal rbExpr)
    | _ => return none

public meta def fromseedNttRunTo (stopOff : Nat) : TacticM Unit := withMainContext do
  let mut g ← getMainGoal; let dCache ← IO.mkRef ({} : ExprMap Expr)
  let hspAlignExpr? ← g.withContext do
    let mut r? : Option Expr := none
    for ldecl in ← getLCtx do
      if !ldecl.isImplementationDetail then
        let t := (← instantiateMVars ldecl.type).cleanupAnnotations
        if t.isAppOfArity ``Eq 3 && (t.getArg! 1).cleanupAnnotations.isAppOfArity ``HMod.hMod 6 then r? := some ldecl.toExpr; break
    Pure.pure r?
  let some c ← buildFastNttAtomFacts? dCache g | throwError "fromseed_ntt_steps: could not build FastNttAtomFacts"
  let initBaseExpr ← g.withContext do
    let some (initPl, initAtomId, _, _) ← parseAtomPc? (((← instantiateMVars (← g.getType)).cleanupAnnotations).getArg! 1)
      | throwError "fromseed_ntt_steps: PC not at atomAddr"
    Pure.pure (mkApp2 (mkConst ``Carbon.ObjLink.LinkPlacement.atomAddr) initPl initAtomId)
  let mut steps := 0
  while steps < 512 do
    if (← Carbon.BlockChunkImpl.isGoalAtAtomStopOff g initBaseExpr stopOff) then break
    let some g' ← tryStepFastNtt? dCache hspAlignExpr? g c | break
    g := g'; steps := steps + 1
  unless (← Carbon.BlockChunkImpl.isGoalAtAtomStopOff g initBaseExpr stopOff) do
    g.withContext do throwError "fromseed_ntt_steps: stopped early at {((← instantiateMVars (← g.getType)).cleanupAnnotations).getArg! 1}"
  replaceMainGoal [g]

syntax (name := fromseedNttStepsTac) "fromseed_ntt_steps" "to" num : tactic

@[tactic fromseedNttStepsTac]
public meta def evalFromseedNttSteps : Tactic := fun stx =>
  match stx with
  | `(tactic| fromseed_ntt_steps to $off:num) => fromseedNttRunTo off.getNat
  | _ => throwUnsupportedSyntax

end FastMeta

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttStep
