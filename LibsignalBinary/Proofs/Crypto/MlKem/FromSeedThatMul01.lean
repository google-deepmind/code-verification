/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedMulBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedStepTac -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# Track C Inner `ntt_multiply` Quarters 0 & 1 (`FromSeedThatMul01`)

Defines `nttMulSubAtom` (`+0x6708 .. +0x6840` of `generateKeypairAtom`) and `ThatConsts`, and
proves quarters `0` and `1` (`c = 0..7`) of the 16-iteration basecase multiplication loop
(`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatMul01

open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp MachineRegs Reaches regsOwn ptsTo)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedMulBase (
  polyQ0Bytes polyQ1Bytes polyQ0Bytes_eq polyQ1Bytes_eq
  zetaQ0Bytes zetaQ1Bytes nttMulZLoLit nttMulZHiLit nttMulPair_swap_step
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16 neonPolyNttMul16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 dup8x16)

@[expose] def nttMulBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x6708 0x138

@[expose] def nttMulSubAtom : CodeAtom := subAtom 4301 nttMulBytes

/-- Constant registers preserved across `+0x6708 .. +0x6840` (and the full outer `tHat` loop). -/
@[expose] def ThatConsts (sp zetaBase : BitVec 64) (rb : MachineRegs) : Prop :=
  rb.sp = sp ∧
  rb.x29 = sp + 0x7550#64 ∧
  rb.x0 = 0x1800#64 ∧
  rb.x11 = zetaBase + 134#64 ∧
  rb.x12 = sp + 0x08d0#64 ∧
  rb.x13 = 0xf301#64 ∧
  rb.x14 = 0x0d01#64 ∧
  rb.x15 = sp + 0x2730#64 ∧
  rb.x16 = 0x0549#64 ∧
  rb.x17 = 0x5049#64 ∧
  rb.x18 = 0x4ebf#64 ∧
  rb.simd.v0 = 0#128 ∧
  rb.simd.v1 = dup8x16 0x0400#16 ∧
  rb.simd.v2 = dup8x16 0xf2ff#16

theorem readReg64_gpr1 (r : MachineRegs) : r.readReg64 (.gpr 1#5) = r.x1 := rfl
theorem readReg64_gpr2 (r : MachineRegs) : r.readReg64 (.gpr 2#5) = r.x2 := rfl
theorem readReg64_gpr4 (r : MachineRegs) : r.readReg64 (.gpr 4#5) = r.x4 := rfl
theorem readReg64_gpr5 (r : MachineRegs) : r.readReg64 (.gpr 5#5) = r.x5 := rfl
theorem readReg64_gpr9 (r : MachineRegs) : r.readReg64 (.gpr 9#5) = r.x9 := rfl

theorem readReg64_zr13 (r : MachineRegs) : r.readReg64 (Arm64.Reg.fromZRBits 13#5) = r.x13 := rfl
theorem readReg64_zr14 (r : MachineRegs) : r.readReg64 (Arm64.Reg.fromZRBits 14#5) = r.x14 := rfl
theorem readReg64_zr16 (r : MachineRegs) : r.readReg64 (Arm64.Reg.fromZRBits 16#5) = r.x16 := rfl
theorem readReg64_zr17 (r : MachineRegs) : r.readReg64 (Arm64.Reg.fromZRBits 17#5) = r.x17 := rfl
theorem readReg64_zr18 (r : MachineRegs) : r.readReg64 (Arm64.Reg.fromZRBits 18#5) = r.x18 := rfl
theorem readReg64_zr20 (r : MachineRegs) : r.readReg64 (Arm64.Reg.fromZRBits 20#5) = r.x20 := rfl
theorem readReg64_zr21 (r : MachineRegs) : r.readReg64 (Arm64.Reg.fromZRBits 21#5) = r.x21 := rfl
theorem readReg64_zr22 (r : MachineRegs) : r.readReg64 (Arm64.Reg.fromZRBits 22#5) = r.x22 := rfl
theorem readReg64_zr23 (r : MachineRegs) : r.readReg64 (Arm64.Reg.fromZRBits 23#5) = r.x23 := rfl

theorem bv64_add_eq (a b : BitVec 64) : Add.add a b = a + b := rfl

theorem mono_ptsTo_bytes {onExit : ProcessOutcome → Prop} {pc ptr : BitVec 64}
    {dq : Dfrac} {bs1 bs2 : List (BitVec 8)} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hbs : bs1 = bs2)
    (hcont : Reaches onExit pc (ptsTo ptr dq bs2 ∗ Q) post)
    (hperm : P ⊢ ptsTo ptr dq bs1 ∗ Q := by sep_cancel; exact AtomSep.Entails.refl _) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  rw [hbs]; exact hcont

theorem with_goal_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {r : MachineRegs} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (h : let rb' := r; Reaches onExit pc (regsOwn rb' ∗ Q) post)
    (hperm : P ⊢ regsOwn r ∗ Q := by sep_cancel; exact AtomSep.Entails.refl _) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm h

theorem step_mul_q0 {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp zetaBase aCur bCur : BitVec 64}
    {x1v x2v x3v x4v x8v x9v x10v : BitVec 64} {a b : Poly16}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : ThatConsts sp zetaBase rb)
    (hx1 : rb.x1 = x1v) (hx2 : rb.x2 = x2v) (hx3 : rb.x3 = x3v) (hx4 : rb.x4 = x4v)
    (hx5 : rb.x5 = 0#64) (hx6 : rb.x6 = bCur - 0x1840#64) (hx7 : rb.x7 = aCur)
    (hx8 : rb.x8 = x8v) (hx9 : rb.x9 = x9v) (hx10 : rb.x10 = x10v)
    (hx19 : rb.x19 = zetaBase + 134#64)
    (hcont : ∀ rb' : MachineRegs,
      ThatConsts sp zetaBase rb' →
      rb'.x1 = x1v → rb'.x2 = x2v → rb'.x3 = x3v → rb'.x4 = x4v →
      rb'.x5 = 0x80#64 → rb'.x6 = bCur - 0x1840#64 → rb'.x7 = aCur →
      rb'.x8 = x8v → rb'.x9 = x9v → rb'.x10 = x10v →
      rb'.x19 = zetaBase + 166#64 → rb'.simd.v3 = dup8x16 0x0d01#16 →
      Reaches onExit (pl'.atomAddr nttMulSubAtom.id + 0#64)
        (CodeAtomLoaded nttMulSubAtom pl' ∗ regsOwn rb' ∗
         ptsTo (zetaBase + 0x80#64) .discarded zetaQ0Bytes ∗
         ptsTo aCur .full (polyQ0Bytes (PolyVec128 a)) ∗
         ptsTo bCur .full (polyQ0Bytes (PolyVec128 b)) ∗
         ptsTo (sp + 0x2730#64) .full (polyQ0Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗ R) post) :
    Reaches onExit (pl'.atomAddr nttMulSubAtom.id + 0#64)
      (CodeAtomLoaded nttMulSubAtom pl' ∗ regsOwn rb ∗
       ptsTo (zetaBase + 0x80#64) .discarded zetaQ0Bytes ∗
       ptsTo aCur .full (polyQ0Bytes (PolyVec128 a)) ∗
       ptsTo bCur .full (polyQ0Bytes (PolyVec128 b)) ∗
       ptsTo (sp + 0x2730#64) .full (polyQ0Bytes (fun _ => 0#128)) ∗ R) post := by
  rcases hc with ⟨hsp, hfp, hx0, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hv0, hv1, hv2⟩
  cases rb; rename_i simd; cases simd
  dsimp only at hsp hfp hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12
  dsimp only at hx13 hx14 hx15 hx16 hx17 hx18 hx19 hv0 hv1 hv2 ⊢
  cases hsp.symm; cases hx1.symm; cases hx2.symm; cases hx3.symm; cases hx4.symm
  cases hx7.symm; cases hx8.symm; cases hx9.symm; cases hx10.symm
  subst hfp hx0 hx5 hx6 hx11 hx12 hx13 hx14 hx15 hx16 hx17 hx18 hx19 hv0 hv1 hv2
  dsimp only [polyQ0Bytes, zetaQ0Bytes]
  iterate 4 (
    ntt768_chunk_steps (chunk := 16, latch := false) to 0x0b4
    simp only [readReg64_zr13, readReg64_zr14, readReg64_zr20, readReg64_zr21,
      readReg64_zr22, readReg64_zr23]
    ntt768_chunk_steps (chunk := 16, latch := true) to 0x130
    detach_let_vals
    ntt768_step
    sym_branch hbr
    swap
    · simp only [readReg64_gpr5, bv64_add_eq] at hbr; exact absurd hbr (by decide))
  refine mono_ptsTo_bytes (ptr := sp + 0x2730#64) (dq := .full)
    (bs2 := polyQ0Bytes (PolyVec128 (neonPolyNttMul16 a b))) ?_ ?_
  · subst_detached_lets
    exact polyQ0Bytes_eq (PolyVec128 (neonPolyNttMul16 a b))
      (nttMulPair_swap_step (c := 0) (by decide) (zLo := nttMulZLoLit 0) (zHi := nttMulZHiLit 0) rfl rfl a b)
      (nttMulPair_swap_step (c := 1) (by decide) (zLo := nttMulZLoLit 1) (zHi := nttMulZHiLit 1) rfl rfl a b)
      (nttMulPair_swap_step (c := 2) (by decide) (zLo := nttMulZLoLit 2) (zHi := nttMulZHiLit 2) rfl rfl a b)
      (nttMulPair_swap_step (c := 3) (by decide) (zLo := nttMulZLoLit 3) (zHi := nttMulZHiLit 3) rfl rfl a b)
  · refine with_goal_regs ?_; intro rb'
    exact Reaches.mono_pre (by sep_perm) (hcont rb'
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

theorem step_mul_q1 {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp zetaBase aCur bCur : BitVec 64}
    {x1v x2v x3v x4v x8v x9v x10v : BitVec 64} {a b : Poly16}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : ThatConsts sp zetaBase rb)
    (hx1 : rb.x1 = x1v) (hx2 : rb.x2 = x2v) (hx3 : rb.x3 = x3v) (hx4 : rb.x4 = x4v)
    (hx5 : rb.x5 = 0x80#64) (hx6 : rb.x6 = bCur - 0x1840#64) (hx7 : rb.x7 = aCur)
    (hx8 : rb.x8 = x8v) (hx9 : rb.x9 = x9v) (hx10 : rb.x10 = x10v)
    (hx19 : rb.x19 = zetaBase + 166#64)
    (hcont : ∀ rb' : MachineRegs,
      ThatConsts sp zetaBase rb' →
      rb'.x1 = x1v → rb'.x2 = x2v → rb'.x3 = x3v → rb'.x4 = x4v →
      rb'.x5 = 0x100#64 → rb'.x6 = bCur - 0x1840#64 → rb'.x7 = aCur →
      rb'.x8 = x8v → rb'.x9 = x9v → rb'.x10 = x10v →
      rb'.x19 = zetaBase + 198#64 → rb'.simd.v3 = dup8x16 0x0d01#16 →
      Reaches onExit (pl'.atomAddr nttMulSubAtom.id + 0#64)
        (CodeAtomLoaded nttMulSubAtom pl' ∗ regsOwn rb' ∗
         ptsTo (zetaBase + 0xa0#64) .discarded zetaQ1Bytes ∗
         ptsTo (aCur + 0x80#64) .full (polyQ1Bytes (PolyVec128 a)) ∗
         ptsTo (bCur + 0x80#64) .full (polyQ1Bytes (PolyVec128 b)) ∗
         ptsTo (sp + 0x27b0#64) .full (polyQ1Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗ R) post) :
    Reaches onExit (pl'.atomAddr nttMulSubAtom.id + 0#64)
      (CodeAtomLoaded nttMulSubAtom pl' ∗ regsOwn rb ∗
       ptsTo (zetaBase + 0xa0#64) .discarded zetaQ1Bytes ∗
       ptsTo (aCur + 0x80#64) .full (polyQ1Bytes (PolyVec128 a)) ∗
       ptsTo (bCur + 0x80#64) .full (polyQ1Bytes (PolyVec128 b)) ∗
       ptsTo (sp + 0x27b0#64) .full (polyQ1Bytes (fun _ => 0#128)) ∗ R) post := by
  rcases hc with ⟨hsp, hfp, hx0, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hv0, hv1, hv2⟩
  cases rb; rename_i simd; cases simd
  dsimp only at hsp hfp hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12
  dsimp only at hx13 hx14 hx15 hx16 hx17 hx18 hx19 hv0 hv1 hv2 ⊢
  cases hsp.symm; cases hx1.symm; cases hx2.symm; cases hx3.symm; cases hx4.symm
  cases hx7.symm; cases hx8.symm; cases hx9.symm; cases hx10.symm
  subst hfp hx0 hx5 hx6 hx11 hx12 hx13 hx14 hx15 hx16 hx17 hx18 hx19 hv0 hv1 hv2
  dsimp only [polyQ1Bytes, zetaQ1Bytes]
  iterate 4 (
    ntt768_chunk_steps (chunk := 16, latch := false) to 0x0b4
    simp only [readReg64_zr13, readReg64_zr14, readReg64_zr20, readReg64_zr21,
      readReg64_zr22, readReg64_zr23]
    ntt768_chunk_steps (chunk := 16, latch := true) to 0x130
    detach_let_vals
    ntt768_step
    sym_branch hbr
    swap
    · simp only [readReg64_gpr5, bv64_add_eq] at hbr; exact absurd hbr (by decide))
  refine mono_ptsTo_bytes (ptr := sp + 0x27b0#64) (dq := .full)
    (bs2 := polyQ1Bytes (PolyVec128 (neonPolyNttMul16 a b))) ?_ ?_
  · subst_detached_lets
    exact polyQ1Bytes_eq (PolyVec128 (neonPolyNttMul16 a b))
      (nttMulPair_swap_step (c := 4) (by decide) (zLo := nttMulZLoLit 4) (zHi := nttMulZHiLit 4) rfl rfl a b)
      (nttMulPair_swap_step (c := 5) (by decide) (zLo := nttMulZLoLit 5) (zHi := nttMulZHiLit 5) rfl rfl a b)
      (nttMulPair_swap_step (c := 6) (by decide) (zLo := nttMulZLoLit 6) (zHi := nttMulZHiLit 6) rfl rfl a b)
      (nttMulPair_swap_step (c := 7) (by decide) (zLo := nttMulZLoLit 7) (zHi := nttMulZHiLit 7) rfl rfl a b)
  · refine with_goal_regs ?_; intro rb'
    exact Reaches.mono_pre (by sep_perm) (hcont rb'
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatMul01
