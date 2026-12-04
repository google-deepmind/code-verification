/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Proofs.Spqr.Gf16Reduce -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.SymExec.BlockChunk
import LibsignalBinary.Proofs.Spqr.Gf16UnaccelAux

/-!
# SPQR v1.6.0 Portable `unaccelerated::mul` (`LibsignalBinary.Proofs.Spqr.Gf16Unaccel`)

Proves `0-sorry` `gf16_unaccelerated_mul_atom_ok` (`Reaches` / `AbiCallOk`) for SPQR's portable
SIMD carryless multiplication + `REDUCE_BYTES` reduction in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.Gf16Unaccel

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk SepProp SepPersistent Entails MachineRegs regsOwn Reaches)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoVerification.LibsignalSpqrV1.reduce (polyReduce)
open CryptoVerification.LibsignalSpqrV1.unaccelerated (mul polyMul)
open LibsignalBinary.Proofs.Spqr.Gf16Reduce (
  reduceBytesAtom roDataAtomLoaded_of_eq_addr dup_roData_reduceBytes
  lsr24_x9_eq ubfx16_x9_eq zext64_trunc32_xor
)
open LibsignalBinary.Proofs.Spqr.Gf16UnaccelAux (
  xtn8bVal evalPureInstr?_xtn_8b latch_v0_128 latch_regs6 x8_at_100_eq_polyMul
)
open LibsignalBinary.Generated.Spqr (
  rNvNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf13unaccelerated3mulAtom
  cst16_off130Atom cst16_off140Atom cst16_off150Atom cst16_off160Atom
  cst16_off1a0Atom cst16_off1b0Atom cst16_off1c0Atom cst16_off1d0Atom
  cst16_off1e0Atom cst16_off1f0Atom
)

abbrev gf16MulAtom := rNvNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf13unaccelerated3mulAtom

/-- `SHF_MERGE` `.rodata.cst16` aliasing invariants for `unaccelerated::mul`. -/
structure Gf16UnaccelPlacement (pl : LinkPlacement) : Prop where
  cst16_1a0_eq : pl.atomAddr cst16_off1a0Atom.id = pl.atomAddr cst16_off130Atom.id := by decide
  cst16_1c0_eq : pl.atomAddr cst16_off1c0Atom.id = pl.atomAddr cst16_off150Atom.id := by decide
  cst16_1d0_eq : pl.atomAddr cst16_off1d0Atom.id = pl.atomAddr cst16_off140Atom.id := by decide
  cst16_1e0_eq : pl.atomAddr cst16_off1e0Atom.id = pl.atomAddr cst16_off160Atom.id := by decide

/-- Persistent code and primary `.rodata` atoms for `unaccelerated::mul` & `REDUCE_BYTES`. -/
@[expose] def Gf16UnaccelCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded gf16MulAtom pl ∗
  RODataAtomLoaded cst16_off130Atom pl ∗
  RODataAtomLoaded cst16_off140Atom pl ∗
  RODataAtomLoaded cst16_off150Atom pl ∗
  RODataAtomLoaded cst16_off160Atom pl ∗
  RODataAtomLoaded cst16_off1b0Atom pl ∗
  RODataAtomLoaded cst16_off1f0Atom pl ∗
  RODataAtomLoaded reduceBytesAtom pl

instance instSepPersistentGf16UnaccelCodeCtx (pl : LinkPlacement) :
    SepPersistent (Gf16UnaccelCodeCtx pl) := by
  unfold Gf16UnaccelCodeCtx
  infer_instance

/-- AAPCS64 contract for `spqr::encoding::gf::unaccelerated::mul(a: u16, b: u16) -> u16`. -/
@[expose] def gf16UnacceleratedMulSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => ⌜True⌝
  post := fun rb rb' =>
    ⌜rb'.x0.truncate 16 =
      mul (rb.x0.truncate 16) (rb.x1.truncate 16)⌝

theorem gf16UnacceleratedMulSpec_frameX16 : gf16UnacceleratedMulSpec.FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem gf16UnacceleratedMulSpec_frameX30 : gf16UnacceleratedMulSpec.FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private def checkNoRelocInstr (atom : Carbon.ObjLink.CodeAtom) (off : Nat) (inst : Instr) : Bool :=
  (off % 4 == 0) &&
  decide (off + 4 ≤ atom.bytes.length) &&
  (Carbon.ObjLink.relocSiteAt atom.relocs off == none) &&
  (Nat.max atom.align 4 % 4 == 0) &&
  (Arm64.decode (word32OfBytesLE atom.bytes off) == some inst)

set_option maxRecDepth 16384 in
private theorem xtn_ok_80 :
    checkNoRelocInstr gf16MulAtom 80 (.simdTwoRegMisc false false 0#2 0b10010#5 1#5 1#5) = true := rfl

set_option maxRecDepth 16384 in
private theorem xtn_ok_92 :
    checkNoRelocInstr gf16MulAtom 92 (.simdTwoRegMisc false false 0#2 0b10010#5 3#5 3#5) = true := rfl

set_option maxRecDepth 16384 in
private theorem xtn_ok_96 :
    checkNoRelocInstr gf16MulAtom 96 (.simdTwoRegMisc false false 0#2 0b10010#5 0#5 0#5) = true := rfl

private theorem step_xtn_8b {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {atom : Carbon.ObjLink.CodeAtom} {pl : LinkPlacement}
    {rb : MachineRegs} {R : SepProp} {off : Nat} (rn rd : VReg)
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hok : checkNoRelocInstr atom off (.simdTwoRegMisc false false 0#2 0b10010#5 rn rd) = true)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ regsOwn (rb.writeVReg128 rd (xtn8bVal (rb.readVReg128 rn))) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ R) post := by
  simp only [checkNoRelocInstr, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  refine Carbon.ObjLink.step_atom_pure_noReloc hcode h1 h2 h3 h4
    h5 (evalPureInstr?_xtn_8b _ rn rd rb) ?_
  rw [Carbon.atomAddr_add_off_add4]
  exact hcont

/-- Atom-level `AbiCallOk` for `spqr::encoding::gf::unaccelerated::mul` (`0-sorry`). -/
theorem gf16_unaccelerated_mul_core_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded gf16MulAtom pl)
    (hro1a0 : ctx ⊢ RODataAtomLoaded cst16_off1a0Atom pl)
    (hro1b0 : ctx ⊢ RODataAtomLoaded cst16_off1b0Atom pl)
    (hro1c0 : ctx ⊢ RODataAtomLoaded cst16_off1c0Atom pl)
    (hro1d0 : ctx ⊢ RODataAtomLoaded cst16_off1d0Atom pl)
    (hro1e0 : ctx ⊢ RODataAtomLoaded cst16_off1e0Atom pl)
    (hro1f0 : ctx ⊢ RODataAtomLoaded cst16_off1f0Atom pl)
    (hroRed : ctx ⊢ RODataAtomLoaded reduceBytesAtom pl) :
    AbiCallOk onExit (pl.atomAddr gf16MulAtom.id) ctx gf16UnacceleratedMulSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [gf16UnacceleratedMulSpec]
  sym_steps to 0x50
  refine step_xtn_8b (off := 80) 1#5 1#5 hcode xtn_ok_80 ?_; norm_regs
  sym_steps to 0x5c
  refine step_xtn_8b (off := 92) 3#5 3#5 hcode xtn_ok_92 ?_; norm_regs
  refine step_xtn_8b (off := 96) 0#5 0#5 hcode xtn_ok_96 ?_; norm_regs
  refine latch_regs6 fun v0 v1 v3 v5 v6 hv0 hv1 hv3 hv5 hv6 => ?_
  sym_steps to 0xec
  refine latch_v0_128 fun qAcc hqAcc => ?_
  sym_steps to 0x100
  dsimp only at hv0 hv1 hv3 hv5 hv6 hqAcc
  rw [← hv5] at hv6
  have hx8 := x8_at_100_eq_polyMul rb.x0 rb.x1 hv0 hv1 hv3 hv5 hv6 hqAcc
  rw [hx8]
  sym_steps
  rw [lsr24_x9_eq (polyMul (rb.x0.truncate 16) (rb.x1.truncate 16))]
  refine Reaches.mono_pre (dup_roData_reduceBytes hroRed
    ((polyMul (rb.x0.truncate 16) (rb.x1.truncate 16) >>> 24).truncate 8)) ?_
  sym_steps to 0x10c
  rw [zext64_trunc32_xor]
  sym_steps
  rw [ubfx16_x9_eq]
  refine Reaches.mono_pre (dup_roData_reduceBytes hroRed
    (((polyMul (rb.x0.truncate 16) (rb.x1.truncate 16) ^^^
      BitVec.zeroExtend 32
        (CryptoVerification.LibsignalSpqrV1.reduce.reduceByteEntry
          ((polyMul (rb.x0.truncate 16) (rb.x1.truncate 16) >>> 24).truncate 8)) <<< 8) >>> 16).truncate 8)) ?_
  sym_steps
  sym_ret
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  dsimp only [mul, polyReduce]
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_xor,
    BitVec.getLsbD_shiftLeft, hk, show k < 32 by omega, show k - 8 < 32 by omega,
    decide_true, Bool.true_and]
  exact Bool.xor_comm _ _

/-- Bundled `AbiCallOk` for `spqr::encoding::gf::unaccelerated::mul` (`0-sorry`). -/
theorem gf16_unaccelerated_mul_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : Gf16UnaccelPlacement pl)
    (hctx : ctx ⊢ Gf16UnaccelCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr gf16MulAtom.id) ctx gf16UnacceleratedMulSpec := by
  have hcode : ctx ⊢ CodeAtomLoaded gf16MulAtom pl :=
    Entails.trans hctx (by unfold Gf16UnaccelCodeCtx; sep_cancel)
  have hro130 : ctx ⊢ RODataAtomLoaded cst16_off130Atom pl :=
    Entails.trans hctx (by unfold Gf16UnaccelCodeCtx; sep_cancel)
  have hro140 : ctx ⊢ RODataAtomLoaded cst16_off140Atom pl :=
    Entails.trans hctx (by unfold Gf16UnaccelCodeCtx; sep_cancel)
  have hro150 : ctx ⊢ RODataAtomLoaded cst16_off150Atom pl :=
    Entails.trans hctx (by unfold Gf16UnaccelCodeCtx; sep_cancel)
  have hro160 : ctx ⊢ RODataAtomLoaded cst16_off160Atom pl :=
    Entails.trans hctx (by unfold Gf16UnaccelCodeCtx; sep_cancel)
  have hro1b0 : ctx ⊢ RODataAtomLoaded cst16_off1b0Atom pl :=
    Entails.trans hctx (by unfold Gf16UnaccelCodeCtx; sep_cancel)
  have hro1f0 : ctx ⊢ RODataAtomLoaded cst16_off1f0Atom pl :=
    Entails.trans hctx (by unfold Gf16UnaccelCodeCtx; sep_cancel)
  have hroRed : ctx ⊢ RODataAtomLoaded reduceBytesAtom pl :=
    Entails.trans hctx (by unfold Gf16UnaccelCodeCtx; sep_cancel)
  exact gf16_unaccelerated_mul_core_ok hcode
    (Entails.trans hro130 (roDataAtomLoaded_of_eq_addr hpl.cst16_1a0_eq))
    hro1b0
    (Entails.trans hro150 (roDataAtomLoaded_of_eq_addr hpl.cst16_1c0_eq))
    (Entails.trans hro140 (roDataAtomLoaded_of_eq_addr hpl.cst16_1d0_eq))
    (Entails.trans hro160 (roDataAtomLoaded_of_eq_addr hpl.cst16_1e0_eq))
    hro1f0
    hroRed

end LibsignalBinary.Proofs.Spqr.Gf16Unaccel
