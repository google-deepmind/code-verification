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
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatMul01 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedStepTac -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# Track C Post-Dot `to_standard_domain + polyAdd16 + Barrett` Loop (`FromSeedThatPost`)

Proves the 16-iteration post-dot standard-domain conversion (`1353#16`), error-vector addition
(`eHat[i]`), and Barrett reduction loop (`+0x69d8 .. +0x6a5c`, `132` B = `33` instructions) on
`postDotSubAtom` via a factored 1-iteration lemma `step_post_body` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatPost

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp MachineRegs Reaches regsOwn ptsTo ptsTo_append subPState)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (poly32Bytes)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedMulBase (
  polyQ0Bytes polyQ1Bytes polyQ2Bytes polyQ3Bytes ptsTo_poly32Bytes_quarters
  polyQ0Bytes_eq polyQ1Bytes_eq polyQ2Bytes_eq polyQ3Bytes_eq
  neonToStdAddBarrett16 vecToStdAddBarrett vecToStdAddBarrett_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatMul01 (
  ThatConsts readReg64_gpr4 bv64_add_eq with_goal_regs
  readReg64_zr16 readReg64_zr17 readReg64_zr18
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 dup8x16)

attribute [local simp] readReg64_gpr4 bv64_add_eq

private theorem add_cur_zero (curAcc curX3 : BitVec 64) :
    (curAcc + 0x10#64 - curX3) + curX3 = curAcc + 0x10#64 :=
  BitVec.sub_add_cancel _ _

private theorem trunc16_0549 : (0x0549#64).truncate 16 = 0x0549#16 := rfl
private theorem trunc16_5049 : (0x5049#64).truncate 16 = 0x5049#16 := rfl
private theorem trunc16_4ebf : (0x4ebf#64).truncate 16 = 0x4ebf#16 := rfl

private theorem ptsTo_pairs8 (addr : BitVec 64) (dq : Dfrac)
    (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 128) :
    ptsTo addr dq
      (((leBytes128 v0 ++ leBytes128 v1) ++ (leBytes128 v2 ++ leBytes128 v3)) ++
       ((leBytes128 v4 ++ leBytes128 v5) ++ (leBytes128 v6 ++ leBytes128 v7))) =
    (ptsTo addr dq (leBytes128 v0 ++ leBytes128 v1) ∗
     ptsTo (addr + 0x20#64) dq (leBytes128 v2 ++ leBytes128 v3) ∗
     ptsTo (addr + 0x40#64) dq (leBytes128 v4 ++ leBytes128 v5) ∗
     ptsTo (addr + 0x60#64) dq (leBytes128 v6 ++ leBytes128 v7)) := by
  have hp : ∀ a b : BitVec 128, (leBytes128 a ++ leBytes128 b).length = 0x20 := by
    intro a b; simp
  have hh : ∀ a b c d : BitVec 128,
      ((leBytes128 a ++ leBytes128 b) ++ (leBytes128 c ++ leBytes128 d)).length = 0x40 := by
    intro a b c d; simp
  rw [ptsTo_append (bs1 := (leBytes128 v0 ++ leBytes128 v1) ++ (leBytes128 v2 ++ leBytes128 v3)) (by simp), hh,
      ptsTo_append (bs1 := leBytes128 v0 ++ leBytes128 v1) (by simp), hp,
      ptsTo_append (bs1 := leBytes128 v4 ++ leBytes128 v5) (by simp), hp]
  have ha : (addr + 0x40#64) + 0x20#64 = addr + 0x60#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha]; sep_perm

@[expose] def postDotBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x69d8 0x084

@[expose] def postDotSubAtom : CodeAtom := subAtom 4302 postDotBytes

/-- Single 2-vector body (`0x000 .. 0x080`) over opaque `(vDot0 vDot1 vE0 vE1 : BitVec 128)`. -/
private theorem step_post_body {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp zetaBase curAcc curE curX3 cnt : BitVec 64}
    {x1v x8v x9v x10v : BitVec 64} {vDot0 vDot1 vE0 vE1 : BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : ThatConsts sp zetaBase rb)
    (hx1 : rb.x1 = x1v) (hx2 : rb.x2 = curE + 0x10#64)
    (hx3 : rb.x3 = curX3) (hx4 : rb.x4 = cnt)
    (hx8 : rb.x8 = x8v) (hx9 : rb.x9 = x9v) (hx10 : rb.x10 = x10v)
    (hv3 : rb.simd.v3 = dup8x16 0x0d01#16)
    (hcur : sp + 0x08d0#64 + curX3 = curAcc + 0x10#64)
    (hcont : ∀ rb' : MachineRegs,
      ThatConsts sp zetaBase rb' →
      rb'.x1 = x1v → rb'.x2 = curE + 0x30#64 →
      rb'.x3 = curX3 + 0x20#64 → rb'.x4 = cnt - 1#64 →
      rb'.pstate = subPState cnt 1#64 →
      rb'.x8 = x8v → rb'.x9 = x9v → rb'.x10 = x10v →
      rb'.simd.v3 = dup8x16 0x0d01#16 →
      Reaches onExit (pl'.atomAddr postDotSubAtom.id + 0x080#64)
        (CodeAtomLoaded postDotSubAtom pl' ∗ regsOwn rb' ∗
         ptsTo curAcc .full
           (leBytes128 (vecToStdAddBarrett vDot0 vE0) ++
            leBytes128 (vecToStdAddBarrett vDot1 vE1)) ∗
         ptsTo curE .full (leBytes128 vE0 ++ leBytes128 vE1) ∗ R) post) :
    Reaches onExit (pl'.atomAddr postDotSubAtom.id + 0#64)
      (CodeAtomLoaded postDotSubAtom pl' ∗ regsOwn rb ∗
       ptsTo curAcc .full (leBytes128 vDot0 ++ leBytes128 vDot1) ∗
       ptsTo curE .full (leBytes128 vE0 ++ leBytes128 vE1) ∗ R) post := by
  have hx12_eq : sp + 0x08d0#64 = curAcc + 0x10#64 - curX3 := by
    rw [← hcur, BitVec.add_sub_cancel]
  rcases hc with ⟨hsp, hfp, hx0, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hv0, hv1, hv2⟩
  have hx12' : rb.x12 = curAcc + 0x10#64 - curX3 := hx12.trans hx12_eq
  cases rb; rename_i simd; cases simd
  dsimp only at hsp hfp hx0 hx1 hx2 hx3 hx4 hx8 hx9 hx10 hx11 hx12 hx12'
  dsimp only at hx13 hx14 hx15 hx16 hx17 hx18 hv0 hv1 hv2 hv3 ⊢
  cases hsp.symm; cases hx1.symm; cases hx4.symm; cases hx8.symm; cases hx9.symm; cases hx10.symm
  subst hfp hx0 hx2 hx3 hx11 hx12' hx13 hx14 hx15 hx16 hx17 hx18 hv0 hv1 hv2 hv3
  ntt768_chunk_steps (chunk := 16, latch := false) to 0x00c
  simp +zetaDelta only [bv64_add_eq, add_cur_zero,
    readReg64_zr16, readReg64_zr17, trunc16_0549, trunc16_5049]
  ntt768_chunk_steps (chunk := 16, latch := false) to 0x02c
  simp only [readReg64_zr18, trunc16_4ebf]
  ntt768_chunk_steps (chunk := 16, latch := true) to 0x07c
  detach_let_vals
  ntt768_step
  refine FromSeedThatMul01.mono_ptsTo_bytes (ptr := curAcc) (dq := .full)
    (bs2 := leBytes128 (vecToStdAddBarrett vDot0 vE0) ++
            leBytes128 (vecToStdAddBarrett vDot1 vE1)) ?_ ?_
  · subst_detached_lets; rfl
  · refine with_goal_regs ?_; intro rb'
    exact Reaches.mono_pre (by sep_perm)
      (hcont rb' ⟨rfl, rfl, rfl, rfl, hx12, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rfl (by change (curE + 0x10#64) + 0x20#64 = _; rw [BitVec.add_assoc]; rfl) rfl rfl rfl rfl rfl rfl rfl)

/-- Step one non-final iteration (`cnt` with `cnt != 1#64`, back-edge to `0x000`). -/
private theorem step_post_iter_cont {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp zetaBase curAcc curE curX3 cnt cntNext : BitVec 64}
    {x1v x8v x9v x10v : BitVec 64} {vDot0 vDot1 vE0 vE1 : BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hcnt_sub : cnt - 1#64 = cntNext)
    (hcnt_nz : (cnt != 1#64) = true)
    (hc : ThatConsts sp zetaBase rb)
    (hx1 : rb.x1 = x1v) (hx2 : rb.x2 = curE + 0x10#64)
    (hx3 : rb.x3 = curX3) (hx4 : rb.x4 = cnt)
    (hx8 : rb.x8 = x8v) (hx9 : rb.x9 = x9v) (hx10 : rb.x10 = x10v)
    (hv3 : rb.simd.v3 = dup8x16 0x0d01#16)
    (hcur : sp + 0x08d0#64 + curX3 = curAcc + 0x10#64)
    (hcont : ∀ rb' : MachineRegs,
      ThatConsts sp zetaBase rb' →
      rb'.x1 = x1v → rb'.x2 = curE + 0x30#64 →
      rb'.x3 = curX3 + 0x20#64 → rb'.x4 = cntNext →
      rb'.x8 = x8v → rb'.x9 = x9v → rb'.x10 = x10v →
      rb'.simd.v3 = dup8x16 0x0d01#16 →
      Reaches onExit (pl'.atomAddr postDotSubAtom.id + 0#64)
        (CodeAtomLoaded postDotSubAtom pl' ∗ regsOwn rb' ∗
         ptsTo curAcc .full
           (leBytes128 (vecToStdAddBarrett vDot0 vE0) ++
            leBytes128 (vecToStdAddBarrett vDot1 vE1)) ∗
         ptsTo curE .full (leBytes128 vE0 ++ leBytes128 vE1) ∗ R) post) :
    Reaches onExit (pl'.atomAddr postDotSubAtom.id + 0#64)
      (CodeAtomLoaded postDotSubAtom pl' ∗ regsOwn rb ∗
       ptsTo curAcc .full (leBytes128 vDot0 ++ leBytes128 vDot1) ∗
       ptsTo curE .full (leBytes128 vE0 ++ leBytes128 vE1) ∗ R) post := by
  refine step_post_body hc hx1 hx2 hx3 hx4 hx8 hx9 hx10 hv3 hcur
    fun rb1 hc1 h1 h2 h3 h4 hps h8 h9 h10 hv3_1 => ?_
  rcases hc1 with ⟨hsp, hfp, hx0, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hv0, hv1, hv2⟩
  cases rb1; rename_i simd1; cases simd1
  dsimp only at hsp hfp hx0 h1 h2 h3 h4 hps h8 h9 h10 hx11 hx12
  dsimp only at hx13 hx14 hx15 hx16 hx17 hx18 hv0 hv1 hv2 hv3_1 ⊢
  cases hsp.symm; cases h1.symm; cases h8.symm; cases h9.symm; cases h10.symm
  subst hfp hx0 h2 h3 h4 hps hx11 hx12 hx13 hx14 hx15 hx16 hx17 hx18 hv0 hv1 hv2 hv3_1
  sym_branch _hbr
  refine with_goal_regs ?_; intro rb'
  exact Reaches.mono_pre (by sep_perm)
    (hcont rb' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl rfl rfl hcnt_sub rfl rfl rfl rfl)

/-- Step the final iteration (`cnt = 1#64`, fallthrough to `0x084`). -/
private theorem step_post_iter_last {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp zetaBase curAcc curE curX3 : BitVec 64}
    {x1v x8v x9v x10v : BitVec 64} {vDot0 vDot1 vE0 vE1 : BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : ThatConsts sp zetaBase rb)
    (hx1 : rb.x1 = x1v) (hx2 : rb.x2 = curE + 0x10#64)
    (hx3 : rb.x3 = curX3) (hx4 : rb.x4 = 1#64)
    (hx8 : rb.x8 = x8v) (hx9 : rb.x9 = x9v) (hx10 : rb.x10 = x10v)
    (hv3 : rb.simd.v3 = dup8x16 0x0d01#16)
    (hcur : sp + 0x08d0#64 + curX3 = curAcc + 0x10#64)
    (hcont : ∀ rb' : MachineRegs,
      ThatConsts sp zetaBase rb' →
      rb'.x1 = x1v → rb'.x8 = x8v → rb'.x9 = x9v → rb'.x10 = x10v →
      Reaches onExit (pl'.atomAddr postDotSubAtom.id + 0x084#64)
        (CodeAtomLoaded postDotSubAtom pl' ∗ regsOwn rb' ∗
         ptsTo curAcc .full
           (leBytes128 (vecToStdAddBarrett vDot0 vE0) ++
            leBytes128 (vecToStdAddBarrett vDot1 vE1)) ∗
         ptsTo curE .full (leBytes128 vE0 ++ leBytes128 vE1) ∗ R) post) :
    Reaches onExit (pl'.atomAddr postDotSubAtom.id + 0#64)
      (CodeAtomLoaded postDotSubAtom pl' ∗ regsOwn rb ∗
       ptsTo curAcc .full (leBytes128 vDot0 ++ leBytes128 vDot1) ∗
       ptsTo curE .full (leBytes128 vE0 ++ leBytes128 vE1) ∗ R) post := by
  refine step_post_body hc hx1 hx2 hx3 hx4 hx8 hx9 hx10 hv3 hcur
    fun rb1 hc1 h1 h2 h3 h4 hps h8 h9 h10 hv3_1 => ?_
  rcases hc1 with ⟨hsp, hfp, hx0, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hv0, hv1, hv2⟩
  cases rb1; rename_i simd1; cases simd1
  dsimp only at hsp hfp hx0 h1 h2 h3 h4 hps h8 h9 h10 hx11 hx12
  dsimp only at hx13 hx14 hx15 hx16 hx17 hx18 hv0 hv1 hv2 hv3_1 ⊢
  cases hsp.symm; cases h1.symm; cases h8.symm; cases h9.symm; cases h10.symm
  subst hfp hx0 h2 h3 h4 hps hx11 hx12 hx13 hx14 hx15 hx16 hx17 hx18 hv0 hv1 hv2 hv3_1
  sym_branch _hbr
  refine with_goal_regs ?_; intro rb'
  exact Reaches.mono_pre (by sep_perm)
    (hcont rb' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl rfl rfl rfl)

attribute [local irreducible] PolyVec128 neonToStdAddBarrett16 vecToStdAddBarrett

/-- Step 4 non-final iterations (`128` B quarter) starting at `curAcc`, `curE`, `curX3`, `cnt0`. -/
private theorem step_post_quarter_cont {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp zetaBase curAcc curE curX3 cnt0 cnt4 : BitVec 64}
    {x1v x8v x9v x10v : BitVec 64}
    {d0 d1 d2 d3 d4 d5 d6 d7 e0 e1 e2 e3 e4 e5 e6 e7 : BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hc0 : (cnt0 != 1#64) = true)
    (hc1 : (cnt0 - 1#64 != 1#64) = true)
    (hc2 : (cnt0 - 2#64 != 1#64) = true)
    (hc3 : (cnt0 - 3#64 != 1#64) = true)
    (hc4_eq : cnt0 - 4#64 = cnt4)
    (hc : ThatConsts sp zetaBase rb)
    (hx1 : rb.x1 = x1v) (hx2 : rb.x2 = curE + 0x10#64)
    (hx3 : rb.x3 = curX3) (hx4 : rb.x4 = cnt0)
    (hx8 : rb.x8 = x8v) (hx9 : rb.x9 = x9v) (hx10 : rb.x10 = x10v)
    (hv3 : rb.simd.v3 = dup8x16 0x0d01#16)
    (hcur : sp + 0x08d0#64 + curX3 = curAcc + 0x10#64)
    (hcont : ∀ rb' : MachineRegs,
      ThatConsts sp zetaBase rb' →
      rb'.x1 = x1v → rb'.x2 = curE + 0x90#64 →
      rb'.x3 = curX3 + 0x80#64 → rb'.x4 = cnt4 →
      rb'.x8 = x8v → rb'.x9 = x9v → rb'.x10 = x10v →
      rb'.simd.v3 = dup8x16 0x0d01#16 →
      Reaches onExit (pl'.atomAddr postDotSubAtom.id + 0#64)
        (CodeAtomLoaded postDotSubAtom pl' ∗ regsOwn rb' ∗
         ptsTo curAcc .full
           (((leBytes128 (vecToStdAddBarrett d0 e0) ++ leBytes128 (vecToStdAddBarrett d1 e1)) ++
             (leBytes128 (vecToStdAddBarrett d2 e2) ++ leBytes128 (vecToStdAddBarrett d3 e3))) ++
            ((leBytes128 (vecToStdAddBarrett d4 e4) ++ leBytes128 (vecToStdAddBarrett d5 e5)) ++
             (leBytes128 (vecToStdAddBarrett d6 e6) ++ leBytes128 (vecToStdAddBarrett d7 e7)))) ∗
         ptsTo curE .full
           (((leBytes128 e0 ++ leBytes128 e1) ++ (leBytes128 e2 ++ leBytes128 e3)) ++
            ((leBytes128 e4 ++ leBytes128 e5) ++ (leBytes128 e6 ++ leBytes128 e7))) ∗ R) post) :
    Reaches onExit (pl'.atomAddr postDotSubAtom.id + 0#64)
      (CodeAtomLoaded postDotSubAtom pl' ∗ regsOwn rb ∗
       ptsTo curAcc .full
         (((leBytes128 d0 ++ leBytes128 d1) ++ (leBytes128 d2 ++ leBytes128 d3)) ++
          ((leBytes128 d4 ++ leBytes128 d5) ++ (leBytes128 d6 ++ leBytes128 d7))) ∗
       ptsTo curE .full
         (((leBytes128 e0 ++ leBytes128 e1) ++ (leBytes128 e2 ++ leBytes128 e3)) ++
          ((leBytes128 e4 ++ leBytes128 e5) ++ (leBytes128 e6 ++ leBytes128 e7))) ∗ R) post := by
  rw [ptsTo_pairs8 curAcc .full, ptsTo_pairs8 curE .full]
  have hs1 : (cnt0 - 1#64) - 1#64 = cnt0 - 2#64 := by simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hs2 : (cnt0 - 2#64) - 1#64 = cnt0 - 3#64 := by simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hs3 : (cnt0 - 3#64) - 1#64 = cnt4 := by
    rw [← hc4_eq]; simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have ha1 : sp + 0x08d0#64 + (curX3 + 0x20#64) = (curAcc + 0x20#64) + 0x10#64 := by
    rw [← BitVec.add_assoc, hcur, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have ha2 : sp + 0x08d0#64 + (curX3 + 0x40#64) = (curAcc + 0x40#64) + 0x10#64 := by
    rw [← BitVec.add_assoc, hcur, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have ha3 : sp + 0x08d0#64 + (curX3 + 0x60#64) = (curAcc + 0x60#64) + 0x10#64 := by
    rw [← BitVec.add_assoc, hcur, BitVec.add_assoc, BitVec.add_assoc]; rfl
  refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _)
    (step_post_iter_cont (curAcc := curAcc) (curE := curE) rfl hc0 hc hx1 hx2 hx3 hx4 hx8 hx9 hx10 hv3 hcur
      fun r1 c1 x1_1 x2_1 x3_1 x4_1 x8_1 x9_1 x10_1 v3_1 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _)
    (step_post_iter_cont (curAcc := curAcc + 0x20#64) (curE := curE + 0x20#64) hs1 hc1 c1 x1_1
      (by rw [x2_1, BitVec.add_assoc]; rfl) x3_1 x4_1 x8_1 x9_1 x10_1 v3_1 ha1
      fun r2 c2 x1_2 x2_2 x3_2 x4_2 x8_2 x9_2 x10_2 v3_2 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _)
    (step_post_iter_cont (curAcc := curAcc + 0x40#64) (curE := curE + 0x40#64) hs2 hc2 c2 x1_2
      (by rw [x2_2, BitVec.add_assoc, BitVec.add_assoc]; rfl)
      (by rw [x3_2, BitVec.add_assoc]; rfl) x4_2 x8_2 x9_2 x10_2 v3_2 ha2
      fun r3 c3 x1_3 x2_3 x3_3 x4_3 x8_3 x9_3 x10_3 v3_3 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _)
    (step_post_iter_cont (curAcc := curAcc + 0x60#64) (curE := curE + 0x60#64) hs3 hc3 c3 x1_3
      (by rw [x2_3, BitVec.add_assoc, BitVec.add_assoc]; rfl)
      (by rw [x3_3, BitVec.add_assoc]; rfl) x4_3 x8_3 x9_3 x10_3 v3_3 ha3
      fun r4 c4 x1_4 x2_4 x3_4 x4_4 x8_4 x9_4 x10_4 v3_4 => ?_)
  have hgoal := hcont r4 c4 x1_4
    (by rw [x2_4, BitVec.add_assoc]; rfl)
    (by rw [x3_4, BitVec.add_assoc]; rfl) x4_4 x8_4 x9_4 x10_4 v3_4
  rw [ptsTo_pairs8 curAcc .full, ptsTo_pairs8 curE .full] at hgoal
  exact Reaches.mono_pre (by sep_perm) hgoal

/-- Step the final 4 iterations (`128` B quarter `q3`, `cnt0 = 4#64`, fallthrough to `0x084`). -/
private theorem step_post_quarter_last {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp zetaBase curAcc curE curX3 : BitVec 64}
    {x1v x8v x9v x10v : BitVec 64}
    {d0 d1 d2 d3 d4 d5 d6 d7 e0 e1 e2 e3 e4 e5 e6 e7 : BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : ThatConsts sp zetaBase rb)
    (hx1 : rb.x1 = x1v) (hx2 : rb.x2 = curE + 0x10#64)
    (hx3 : rb.x3 = curX3) (hx4 : rb.x4 = 0x04#64)
    (hx8 : rb.x8 = x8v) (hx9 : rb.x9 = x9v) (hx10 : rb.x10 = x10v)
    (hv3 : rb.simd.v3 = dup8x16 0x0d01#16)
    (hcur : sp + 0x08d0#64 + curX3 = curAcc + 0x10#64)
    (hcont : ∀ rb' : MachineRegs,
      ThatConsts sp zetaBase rb' →
      rb'.x1 = x1v → rb'.x8 = x8v → rb'.x9 = x9v → rb'.x10 = x10v →
      Reaches onExit (pl'.atomAddr postDotSubAtom.id + 0x084#64)
        (CodeAtomLoaded postDotSubAtom pl' ∗ regsOwn rb' ∗
         ptsTo curAcc .full
           (((leBytes128 (vecToStdAddBarrett d0 e0) ++ leBytes128 (vecToStdAddBarrett d1 e1)) ++
             (leBytes128 (vecToStdAddBarrett d2 e2) ++ leBytes128 (vecToStdAddBarrett d3 e3))) ++
            ((leBytes128 (vecToStdAddBarrett d4 e4) ++ leBytes128 (vecToStdAddBarrett d5 e5)) ++
             (leBytes128 (vecToStdAddBarrett d6 e6) ++ leBytes128 (vecToStdAddBarrett d7 e7)))) ∗
         ptsTo curE .full
           (((leBytes128 e0 ++ leBytes128 e1) ++ (leBytes128 e2 ++ leBytes128 e3)) ++
            ((leBytes128 e4 ++ leBytes128 e5) ++ (leBytes128 e6 ++ leBytes128 e7))) ∗ R) post) :
    Reaches onExit (pl'.atomAddr postDotSubAtom.id + 0#64)
      (CodeAtomLoaded postDotSubAtom pl' ∗ regsOwn rb ∗
       ptsTo curAcc .full
         (((leBytes128 d0 ++ leBytes128 d1) ++ (leBytes128 d2 ++ leBytes128 d3)) ++
          ((leBytes128 d4 ++ leBytes128 d5) ++ (leBytes128 d6 ++ leBytes128 d7))) ∗
       ptsTo curE .full
         (((leBytes128 e0 ++ leBytes128 e1) ++ (leBytes128 e2 ++ leBytes128 e3)) ++
          ((leBytes128 e4 ++ leBytes128 e5) ++ (leBytes128 e6 ++ leBytes128 e7))) ∗ R) post := by
  rw [ptsTo_pairs8 curAcc .full, ptsTo_pairs8 curE .full]
  have ha1 : sp + 0x08d0#64 + (curX3 + 0x20#64) = (curAcc + 0x20#64) + 0x10#64 := by
    rw [← BitVec.add_assoc, hcur, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have ha2 : sp + 0x08d0#64 + (curX3 + 0x40#64) = (curAcc + 0x40#64) + 0x10#64 := by
    rw [← BitVec.add_assoc, hcur, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have ha3 : sp + 0x08d0#64 + (curX3 + 0x60#64) = (curAcc + 0x60#64) + 0x10#64 := by
    rw [← BitVec.add_assoc, hcur, BitVec.add_assoc, BitVec.add_assoc]; rfl
  refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _)
    (step_post_iter_cont (curAcc := curAcc) (curE := curE) rfl (by decide) hc hx1 hx2 hx3 hx4 hx8 hx9 hx10 hv3 hcur
      fun r1 c1 x1_1 x2_1 x3_1 x4_1 x8_1 x9_1 x10_1 v3_1 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _)
    (step_post_iter_cont (curAcc := curAcc + 0x20#64) (curE := curE + 0x20#64) rfl (by decide) c1 x1_1
      (by rw [x2_1, BitVec.add_assoc]; rfl) x3_1 x4_1 x8_1 x9_1 x10_1 v3_1 ha1
      fun r2 c2 x1_2 x2_2 x3_2 x4_2 x8_2 x9_2 x10_2 v3_2 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _)
    (step_post_iter_cont (curAcc := curAcc + 0x40#64) (curE := curE + 0x40#64) rfl (by decide) c2 x1_2
      (by rw [x2_2, BitVec.add_assoc, BitVec.add_assoc]; rfl)
      (by rw [x3_2, BitVec.add_assoc]; rfl) x4_2 x8_2 x9_2 x10_2 v3_2 ha2
      fun r3 c3 x1_3 x2_3 x3_3 x4_3 x8_3 x9_3 x10_3 v3_3 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _)
    (step_post_iter_last (curAcc := curAcc + 0x60#64) (curE := curE + 0x60#64) c3 x1_3
      (by rw [x2_3, BitVec.add_assoc, BitVec.add_assoc]; rfl)
      (by rw [x3_3, BitVec.add_assoc]; rfl) x4_3 x8_3 x9_3 x10_3 v3_3 ha3
      fun r4 c4 x1_4 x8_4 x9_4 x10_4 => ?_)
  have hgoal := hcont r4 c4 x1_4 x8_4 x9_4 x10_4
  rw [ptsTo_pairs8 curAcc .full, ptsTo_pairs8 curE .full] at hgoal
  exact Reaches.mono_pre (by sep_perm) hgoal

/-- Complete 16-iteration post-dot loop on `postDotSubAtom` (`0x000 .. 0x084`). -/
theorem step_post_dot_all {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp zetaBase accPtr ePtr : BitVec 64}
    {x1v x8v x9v x10v : BitVec 64} {dot e : Poly16}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hd : dot.size = 256)
    (hc : ThatConsts sp zetaBase rb)
    (hx1 : rb.x1 = x1v) (hx2 : rb.x2 = ePtr + 0x10#64)
    (hx3 : rb.x3 = x8v) (hx4 : rb.x4 = 0x10#64)
    (hx8 : rb.x8 = x8v) (hx9 : rb.x9 = x9v) (hx10 : rb.x10 = x10v)
    (hv3 : rb.simd.v3 = dup8x16 0x0d01#16)
    (hacc : sp + 0x08d0#64 + x8v = accPtr + 0x10#64)
    (hcont : ∀ rb' : MachineRegs,
      ThatConsts sp zetaBase rb' →
      rb'.x1 = x1v → rb'.x8 = x8v → rb'.x9 = x9v → rb'.x10 = x10v →
      Reaches onExit (pl'.atomAddr postDotSubAtom.id + 0x084#64)
        (CodeAtomLoaded postDotSubAtom pl' ∗ regsOwn rb' ∗
         ptsTo accPtr .full (poly32Bytes (PolyVec128 (neonToStdAddBarrett16 dot e))) ∗
         ptsTo ePtr .full (poly32Bytes (PolyVec128 e)) ∗ R) post) :
    Reaches onExit (pl'.atomAddr postDotSubAtom.id + 0#64)
      (CodeAtomLoaded postDotSubAtom pl' ∗ regsOwn rb ∗
       ptsTo accPtr .full (poly32Bytes (PolyVec128 dot)) ∗
       ptsTo ePtr .full (poly32Bytes (PolyVec128 e)) ∗ R) post := by
  rw [ptsTo_poly32Bytes_quarters accPtr .full (PolyVec128 dot),
      ptsTo_poly32Bytes_quarters ePtr .full (PolyVec128 e)]
  dsimp only [polyQ0Bytes, polyQ1Bytes, polyQ2Bytes, polyQ3Bytes]
  have hacc1 : sp + 0x08d0#64 + (x8v + 0x80#64) = (accPtr + 0x80#64) + 0x10#64 := by
    rw [← BitVec.add_assoc, hacc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have hacc2 : sp + 0x08d0#64 + (x8v + 0x100#64) = (accPtr + 0x100#64) + 0x10#64 := by
    rw [← BitVec.add_assoc, hacc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have hacc3 : sp + 0x08d0#64 + (x8v + 0x180#64) = (accPtr + 0x180#64) + 0x10#64 := by
    rw [← BitVec.add_assoc, hacc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _)
    (step_post_quarter_cont (curAcc := accPtr) (curE := ePtr) (cnt4 := 0x0c#64)
      (by decide) (by decide) (by decide) (by decide) rfl
      hc hx1 hx2 hx3 hx4 hx8 hx9 hx10 hv3 hacc
      fun r1 c1 x1_1 x2_1 x3_1 x4_1 x8_1 x9_1 x10_1 v3_1 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _)
    (step_post_quarter_cont (curAcc := accPtr + 0x80#64) (curE := ePtr + 0x80#64) (cnt4 := 0x08#64)
      (by decide) (by decide) (by decide) (by decide) rfl
      c1 x1_1 (by rw [x2_1, BitVec.add_assoc]; rfl) x3_1 x4_1 x8_1 x9_1 x10_1 v3_1 hacc1
      fun r2 c2 x1_2 x2_2 x3_2 x4_2 x8_2 x9_2 x10_2 v3_2 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _)
    (step_post_quarter_cont (curAcc := accPtr + 0x100#64) (curE := ePtr + 0x100#64) (cnt4 := 0x04#64)
      (by decide) (by decide) (by decide) (by decide) rfl
      c2 x1_2 (by rw [x2_2, BitVec.add_assoc, BitVec.add_assoc]; rfl)
      (by rw [x3_2, BitVec.add_assoc]; rfl) x4_2 x8_2 x9_2 x10_2 v3_2 hacc2
      fun r3 c3 x1_3 x2_3 x3_3 x4_3 x8_3 x9_3 x10_3 v3_3 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _)
    (step_post_quarter_last (curAcc := accPtr + 0x180#64) (curE := ePtr + 0x180#64)
      c3 x1_3 (by rw [x2_3, BitVec.add_assoc, BitVec.add_assoc]; rfl)
      (by rw [x3_3, BitVec.add_assoc]; rfl) x4_3 x8_3 x9_3 x10_3 v3_3 hacc3
      fun r4 c4 x1_4 x8_4 x9_4 x10_4 => ?_)
  have hq0 := polyQ0Bytes_eq (PolyVec128 (neonToStdAddBarrett16 dot e))
    (Prod.ext (vecToStdAddBarrett_eq dot e hd 0) (vecToStdAddBarrett_eq dot e hd 1))
    (Prod.ext (vecToStdAddBarrett_eq dot e hd 2) (vecToStdAddBarrett_eq dot e hd 3))
    (Prod.ext (vecToStdAddBarrett_eq dot e hd 4) (vecToStdAddBarrett_eq dot e hd 5))
    (Prod.ext (vecToStdAddBarrett_eq dot e hd 6) (vecToStdAddBarrett_eq dot e hd 7))
  have hq1 := polyQ1Bytes_eq (PolyVec128 (neonToStdAddBarrett16 dot e))
    (Prod.ext (vecToStdAddBarrett_eq dot e hd 8) (vecToStdAddBarrett_eq dot e hd 9))
    (Prod.ext (vecToStdAddBarrett_eq dot e hd 10) (vecToStdAddBarrett_eq dot e hd 11))
    (Prod.ext (vecToStdAddBarrett_eq dot e hd 12) (vecToStdAddBarrett_eq dot e hd 13))
    (Prod.ext (vecToStdAddBarrett_eq dot e hd 14) (vecToStdAddBarrett_eq dot e hd 15))
  have hq2 := polyQ2Bytes_eq (PolyVec128 (neonToStdAddBarrett16 dot e))
    (Prod.ext (vecToStdAddBarrett_eq dot e hd 16) (vecToStdAddBarrett_eq dot e hd 17))
    (Prod.ext (vecToStdAddBarrett_eq dot e hd 18) (vecToStdAddBarrett_eq dot e hd 19))
    (Prod.ext (vecToStdAddBarrett_eq dot e hd 20) (vecToStdAddBarrett_eq dot e hd 21))
    (Prod.ext (vecToStdAddBarrett_eq dot e hd 22) (vecToStdAddBarrett_eq dot e hd 23))
  have hq3 := polyQ3Bytes_eq (PolyVec128 (neonToStdAddBarrett16 dot e))
    (Prod.ext (vecToStdAddBarrett_eq dot e hd 24) (vecToStdAddBarrett_eq dot e hd 25))
    (Prod.ext (vecToStdAddBarrett_eq dot e hd 26) (vecToStdAddBarrett_eq dot e hd 27))
    (Prod.ext (vecToStdAddBarrett_eq dot e hd 28) (vecToStdAddBarrett_eq dot e hd 29))
    (Prod.ext (vecToStdAddBarrett_eq dot e hd 30) (vecToStdAddBarrett_eq dot e hd 31))
  rw [hq0, hq1, hq2, hq3]
  have hgoal := hcont r4 c4 x1_4 x8_4 x9_4 x10_4
  rw [ptsTo_poly32Bytes_quarters accPtr .full (PolyVec128 (neonToStdAddBarrett16 dot e)),
      ptsTo_poly32Bytes_quarters ePtr .full (PolyVec128 e)] at hgoal
  dsimp only [polyQ0Bytes, polyQ1Bytes, polyQ2Bytes, polyQ3Bytes] at hgoal ⊢
  exact Reaches.mono_pre (by sep_perm) hgoal

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatPost
