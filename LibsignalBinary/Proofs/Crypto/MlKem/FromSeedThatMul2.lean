/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedMulBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatMul01 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedStepTac -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# Track C Inner `ntt_multiply` Quarter 2 (`FromSeedThatMul2`)

Proves quarter `2` (`c = 8..11`) of the 16-iteration basecase multiplication loop on
`nttMulSubAtom` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatMul2

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp MachineRegs Reaches regsOwn ptsTo)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedMulBase (
  polyQ2Bytes polyQ2Bytes_eq zetaQ2Bytes nttMulZLoLit nttMulZHiLit nttMulPair_swap_step
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatMul01 (
  nttMulSubAtom ThatConsts readReg64_gpr5 bv64_add_eq mono_ptsTo_bytes with_goal_regs
  readReg64_zr13 readReg64_zr14 readReg64_zr20 readReg64_zr21 readReg64_zr22 readReg64_zr23
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16 neonPolyNttMul16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 dup8x16)

theorem step_mul_q2 {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp zetaBase aCur bCur : BitVec 64}
    {x1v x2v x3v x4v x8v x9v x10v : BitVec 64} {a b : Poly16}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : ThatConsts sp zetaBase rb)
    (hx1 : rb.x1 = x1v) (hx2 : rb.x2 = x2v) (hx3 : rb.x3 = x3v) (hx4 : rb.x4 = x4v)
    (hx5 : rb.x5 = 0x100#64) (hx6 : rb.x6 = bCur - 0x1840#64) (hx7 : rb.x7 = aCur)
    (hx8 : rb.x8 = x8v) (hx9 : rb.x9 = x9v) (hx10 : rb.x10 = x10v)
    (hx19 : rb.x19 = zetaBase + 198#64)
    (hcont : ∀ rb' : MachineRegs,
      ThatConsts sp zetaBase rb' →
      rb'.x1 = x1v → rb'.x2 = x2v → rb'.x3 = x3v → rb'.x4 = x4v →
      rb'.x5 = 0x180#64 → rb'.x6 = bCur - 0x1840#64 → rb'.x7 = aCur →
      rb'.x8 = x8v → rb'.x9 = x9v → rb'.x10 = x10v →
      rb'.x19 = zetaBase + 230#64 → rb'.simd.v3 = dup8x16 0x0d01#16 →
      Reaches onExit (pl'.atomAddr nttMulSubAtom.id + 0#64)
        (CodeAtomLoaded nttMulSubAtom pl' ∗ regsOwn rb' ∗
         ptsTo (zetaBase + 0xc0#64) .discarded zetaQ2Bytes ∗
         ptsTo (aCur + 0x100#64) .full (polyQ2Bytes (PolyVec128 a)) ∗
         ptsTo (bCur + 0x100#64) .full (polyQ2Bytes (PolyVec128 b)) ∗
         ptsTo (sp + 0x2830#64) .full (polyQ2Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗ R) post) :
    Reaches onExit (pl'.atomAddr nttMulSubAtom.id + 0#64)
      (CodeAtomLoaded nttMulSubAtom pl' ∗ regsOwn rb ∗
       ptsTo (zetaBase + 0xc0#64) .discarded zetaQ2Bytes ∗
       ptsTo (aCur + 0x100#64) .full (polyQ2Bytes (PolyVec128 a)) ∗
       ptsTo (bCur + 0x100#64) .full (polyQ2Bytes (PolyVec128 b)) ∗
       ptsTo (sp + 0x2830#64) .full (polyQ2Bytes (fun _ => 0#128)) ∗ R) post := by
  rcases hc with ⟨hsp, hfp, hx0, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hv0, hv1, hv2⟩
  cases rb; rename_i simd; cases simd
  dsimp only at hsp hfp hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12
  dsimp only at hx13 hx14 hx15 hx16 hx17 hx18 hx19 hv0 hv1 hv2 ⊢
  cases hsp.symm; cases hx1.symm; cases hx2.symm; cases hx3.symm; cases hx4.symm
  cases hx7.symm; cases hx8.symm; cases hx9.symm; cases hx10.symm
  subst hfp hx0 hx5 hx6 hx11 hx12 hx13 hx14 hx15 hx16 hx17 hx18 hx19 hv0 hv1 hv2
  dsimp only [polyQ2Bytes, zetaQ2Bytes]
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
  refine mono_ptsTo_bytes (ptr := sp + 0x2830#64) (dq := .full)
    (bs2 := polyQ2Bytes (PolyVec128 (neonPolyNttMul16 a b))) ?_ ?_
  · subst_detached_lets
    exact polyQ2Bytes_eq (PolyVec128 (neonPolyNttMul16 a b))
      (nttMulPair_swap_step (c := 8) (by decide) (zLo := nttMulZLoLit 8) (zHi := nttMulZHiLit 8) rfl rfl a b)
      (nttMulPair_swap_step (c := 9) (by decide) (zLo := nttMulZLoLit 9) (zHi := nttMulZHiLit 9) rfl rfl a b)
      (nttMulPair_swap_step (c := 10) (by decide) (zLo := nttMulZLoLit 10) (zHi := nttMulZHiLit 10) rfl rfl a b)
      (nttMulPair_swap_step (c := 11) (by decide) (zLo := nttMulZLoLit 11) (zHi := nttMulZHiLit 11) rfl rfl a b)
  · refine with_goal_regs ?_; intro rb'
    exact Reaches.mono_pre (by sep_perm) (hcont rb'
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatMul2
