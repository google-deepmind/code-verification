/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1DotProdBase -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1DotProdBase
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# `encapsulate1_serialized` Phase 4a: Rank-3 NTT Dot Product (`Encaps1DotProd`)

Proves the 3-iteration `A^T[i] ◦ rHat` dot-product loop (`+0x5cb0 .. +0x6010`) of
`encapsulate1_serialized` (`LibsignalBinary`),
bridging the
16-iteration NEON `ntt_multiply` loop (`+0x5d54 .. +0x5e80`) and unrolled `polyAdd16`
(`+0x5e84 .. +0x600c`) to `Poly.NttMul.neonVecDotNtt3_spec`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1DotProd

open Arm64 (Reg leBytes16 leBytes128)
open Arm64.Obj (pageOf)
open Arm64.Process (ProcessOutcome)
open AtomSep (MachineRegs SepProp Reaches regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (libcrux_ml_kem_cst16_off1b0Atom libcrux_ml_kem_cst16_off1c0Atom)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom zetaAtom Encaps1Placement Encaps1LoadedCtx
  dup_ctx_roData vecSlotsFrom polySlots128 uninitSlots16 ptsToUninit_eq_uninitSlots16 polyBounded16_mono)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly Poly16 zeroPoly vecDotNtt neonPolyNttMul16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (zetaTableAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdSshr8h simdExt16b
  simdTrn1_8h simdTrn2_8h simdTrn1_4s simdTrn2_4s simdSmull4s simdSmlal4s)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents PolyRepresentsMontInv polyAdd16 neonVecDotNtt3_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (simdIns16 simdRev64_4s simdUzp1_4s)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1DotProdBase (
  bind_regs2 p4DotBytes ctx_p4Dot pairSlotsFrom polyPairSlots128 polySlots128_eq_pairSlots128
  vecSlotsAtSp polySlots128_eq_vecSlotsAtSp polySlots128_to_ptsToUninit zeroPoly16
  polyAdd16_zero_left zetaTableAt_ne_0x8000 ctx_zeta_quad
  nttMulPreVecs nttMulPostVecs nttMulIterVecs nttMulIterVecs_eq_polyVec128 simdAdd8h_polyVec128)

private theorem polySlots128_def (b : BitVec 64) (dq : AtomSep.Dfrac) (v : Fin 32 → BitVec 128) :
    polySlots128 b dq v = vecSlotsFrom b dq v 0 0 32 := rfl
private theorem reaches_of_entails {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post : BitVec 64 → SepProp} (hr : Reaches onExit pc P' post) (h : P ⊢ P') :
    Reaches onExit pc P post := Reaches.mono_pre h hr
private theorem neonPolyNttMul16_size (a b : Poly16) : (neonPolyNttMul16 a b).size = 256 := by
  rw [neonPolyNttMul16, Array.size_ofFn]
private def p4DotPl (pl : LinkPlacement) : LinkPlacement :=
  Ntt768SimdBase.shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x5ca8#64)
private def p4DotSub : AtomSep.ObjLink.CodeAtom := Ntt768SimdBase.subAtom 3 p4DotBytes
private theorem p4DotPl_eq (pl : LinkPlacement) :
    p4DotPl pl = Ntt768SimdBase.shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x5ca8#64) := rfl
private theorem p4DotSub_eq : p4DotSub = Ntt768SimdBase.subAtom 3 p4DotBytes := rfl
private theorem hpc_5cb0_eq (pl : LinkPlacement) :
    pl.atomAddr encapsulate1SerializedAtom.id + 0x5cb0#64 = (p4DotPl pl).atomAddr p4DotSub.id + 0x08#64 := by
  dsimp only [p4DotPl, p4DotSub, Ntt768SimdBase.shiftPl, Ntt768SimdBase.subAtom]; bv_omega
private theorem hpc_6010_eq (pl : LinkPlacement) :
    (p4DotPl pl).atomAddr p4DotSub.id + 0x368#64 = pl.atomAddr encapsulate1SerializedAtom.id + 0x6010#64 := by
  dsimp only [p4DotPl, p4DotSub, Ntt768SimdBase.shiftPl, Ntt768SimdBase.subAtom]; bv_omega
private theorem dup_ctx_p4Dot (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ Encaps1LoadedCtx pl ∗ CodeAtomLoaded p4DotSub (p4DotPl pl) := dup_ctx_roData (ctx_p4Dot pl)
private def pSlot (b : BitVec 64) (dq : AtomSep.Dfrac) (v : Fin 32 → BitVec 128) : SepProp := polySlots128 b dq v
private theorem pSlot_eq (b : BitVec 64) (dq : AtomSep.Dfrac) (v : Fin 32 → BitVec 128) : pSlot b dq v = polySlots128 b dq v := rfl
private def mulPoly (a b : Poly16) : Poly16 := neonPolyNttMul16 a b
private theorem mulPoly_eq (a b : Poly16) : mulPoly a b = neonPolyNttMul16 a b := rfl
private def addPoly (a b : Poly16) : Poly16 := polyAdd16 a b
private theorem addPoly_eq (a b : Poly16) : addPoly a b = polyAdd16 a b := rfl
private def rOwn (rb : MachineRegs) : SepProp := regsOwn rb
private theorem rOwn_eq (rb : MachineRegs) : rOwn rb = regsOwn rb := rfl
private def pUninit (b : BitVec 64) (n : Nat) : SepProp := ptsToUninit b n
private theorem pUninit_eq (b : BitVec 64) (n : Nat) : pUninit b n = ptsToUninit b n := rfl
private def cLoaded (a : AtomSep.ObjLink.CodeAtom) (pl : LinkPlacement) : SepProp := CodeAtomLoaded a pl
private theorem cLoaded_eq (a : AtomSep.ObjLink.CodeAtom) (pl : LinkPlacement) : cLoaded a pl = CodeAtomLoaded a pl := rfl
attribute [local irreducible] Encaps1LoadedCtx rOwn pUninit cLoaded pSlot p4DotPl p4DotSub mulPoly addPoly
  PolyVec128 neonPolyNttMul16 polyAdd16 zeroPoly16 Array.ofFn

/-! ## 1. Inner `ntt_multiply` Loop (`+0x5d54 .. +0x5e80`, `16` Iterations) -/

private def MulIterPreserved (rb rb' : MachineRegs) : Prop :=
  rb'.sp = rb.sp ∧ rb'.x0 = rb.x0 ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧
  rb'.x4 = rb.x4 ∧ rb'.x5 = rb.x5 ∧ rb'.x7 = rb.x7 ∧ rb'.x8 = rb.x8 ∧
  rb'.x9 = rb.x9 ∧ rb'.x10 = rb.x10 ∧ rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧
  rb'.x13 = rb.x13 ∧ rb'.x14 = rb.x14 ∧ rb'.x16 = rb.x16 ∧ rb'.x17 = rb.x17 ∧
  rb'.x18 = rb.x18 ∧ rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧
  rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x26 = rb.x26 ∧ rb'.x29 = rb.x29 ∧
  rb'.simd.v0 = rb.simd.v0 ∧ rb'.simd.v11 = rb.simd.v11 ∧ rb'.simd.v23 = rb.simd.v23

private theorem MulIterPreserved.refl (rb : MachineRegs) : MulIterPreserved rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem MulIterPreserved.trans {a b c : MachineRegs}
    (h1 : MulIterPreserved a b) (h2 : MulIterPreserved b c) : MulIterPreserved a c := by
  rcases h1 with ⟨s, x0, x1, x2, x4, x5, x7, x8, x9, x10, x11, x12, x13, x14,
    x16, x17, x18, x19, x20, x21, x23, x24, x26, x29, v0, v11, v23⟩
  rcases h2 with ⟨s', x0', x1', x2', x4', x5', x7', x8', x9', x10', x11', x12', x13', x14',
    x16', x17', x18', x19', x20', x21', x23', x24', x26', x29', v0', v11', v23'⟩
  exact ⟨s'.trans s, x0'.trans x0, x1'.trans x1, x2'.trans x2, x4'.trans x4, x5'.trans x5,
    x7'.trans x7, x8'.trans x8, x9'.trans x9, x10'.trans x10, x11'.trans x11, x12'.trans x12,
    x13'.trans x13, x14'.trans x14, x16'.trans x16, x17'.trans x17, x18'.trans x18,
    x19'.trans x19, x20'.trans x20, x21'.trans x21, x23'.trans x23, x24'.trans x24,
    x26'.trans x26, x29'.trans x29, v0'.trans v0, v11'.trans v11, v23'.trans v23⟩

private theorem step_ntt_mul_pre {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp aBase rBase : BitVec 64} {rb : MachineRegs}
    {va0 va1 vr0 vr1 : BitVec 128} {z0 z1 z2 z3 : BitVec 16}
    {m : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpl : Encaps1Placement pl)
    (hz0 : z0 ≠ 0x8000#16) (hz1 : z1 ≠ 0x8000#16)
    (hz2 : z2 ≠ 0x8000#16) (hz3 : z3 ≠ 0x8000#16)
    (hsp : rb.sp = sp) (hx10 : rb.x10 = aBase)
    (hx15 : rb.x15 = pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (134 + 8 * m))
    (hx16 : rb.x16 = 0xf301#64) (hx17 : rb.x17 = 0xd01#64)
    (hx18 : rb.x18 = sp + 0x10d0#64) (hx22 : rb.x22 = BitVec.ofNat 64 (32 * m))
    (hx23 : rb.x23 = rBase)
    (hcont : ∀ rb1 : MachineRegs,
      MulIterPreserved rb rb1 →
      rb1.x3 = (sp + 0x10d0#64) + BitVec.ofNat 64 (32 * m) →
      rb1.x15 = pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (134 + 8 * (m + 1)) →
      rb1.x22 = BitVec.ofNat 64 (32 * m) + 32#64 →
      rb1.pstate = AtomSep.subPState (BitVec.ofNat 64 (32 * m) + 32#64) 512#64 →
      let (oddLo, oddHi, evenLo, evenHi) := nttMulPreVecs va0 va1 vr0 vr1 z0 z1 z2 z3
      rb1.simd.v3 = oddLo → rb1.simd.v5 = oddHi →
      rb1.simd.v7 = evenLo → rb1.simd.v4 = evenHi →
      rb1.simd.v16 = dup8x16 0xd01#16 → rb1.simd.v18 = dup8x16 0xf301#16 →
      Reaches onExit ((p4DotPl pl).atomAddr p4DotSub.id + 0x184#64)
        (CodeAtomLoaded p4DotSub (p4DotPl pl) ∗ regsOwn rb1 ∗
          ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (128 + 8 * m)) .discarded (leBytes16 z0) ∗
          ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (130 + 8 * m)) .discarded (leBytes16 z1) ∗
          ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (132 + 8 * m)) .discarded (leBytes16 z2) ∗
          ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (134 + 8 * m)) .discarded (leBytes16 z3) ∗
          ptsTo (aBase + BitVec.ofNat 64 (32 * m)) .full (leBytes128 va0 ++ leBytes128 va1) ∗
          ptsTo (rBase + BitVec.ofNat 64 (32 * m)) .full (leBytes128 vr0) ∗
          ptsTo (rBase + BitVec.ofNat 64 (32 * m + 16)) .full (leBytes128 vr1) ∗ R) post) :
    Reaches onExit ((p4DotPl pl).atomAddr p4DotSub.id + 0xac#64)
      (CodeAtomLoaded p4DotSub (p4DotPl pl) ∗ regsOwn rb ∗
        ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (128 + 8 * m)) .discarded (leBytes16 z0) ∗
        ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (130 + 8 * m)) .discarded (leBytes16 z1) ∗
        ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (132 + 8 * m)) .discarded (leBytes16 z2) ∗
        ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (134 + 8 * m)) .discarded (leBytes16 z3) ∗
        ptsTo (aBase + BitVec.ofNat 64 (32 * m)) .full (leBytes128 va0 ++ leBytes128 va1) ∗
        ptsTo (rBase + BitVec.ofNat 64 (32 * m)) .full (leBytes128 vr0) ∗
        ptsTo (rBase + BitVec.ofNat 64 (32 * m + 16)) .full (leBytes128 vr1) ∗ R) post := by
  have hzb := hpl.zeta_bound; have hza := hpl.zeta_align
  have ha0 : BitVec.ofNat 64 (128 + 8 * m) = BitVec.ofNat 64 (134 + 8 * m + 18446744073709551610) := by bv_omega
  have ha1 : BitVec.ofNat 64 (130 + 8 * m) = BitVec.ofNat 64 (134 + 8 * m + 18446744073709551612) := by bv_omega
  have ha2 : BitVec.ofNat 64 (132 + 8 * m) = BitVec.ofNat 64 (134 + 8 * m + 18446744073709551614) := by bv_omega
  have hr1 : rBase + BitVec.ofNat 64 (32 * m + 16) = (rBase + BitVec.ofNat 64 (32 * m)) + 16#64 := by bv_omega
  cases rb; rename_i simd_init; cases simd_init
  dsimp only at hsp hx10 hx15 hx16 hx17 hx18 hx22 hx23
  rw [hsp, hx10, hx15, hx16, hx17, hx18, hx22, hx23, p4DotPl_eq, p4DotSub_eq] at hcont ⊢
  rw [ha0, ha1, ha2, hr1]
  ntt768_chunk_steps to 0xb4
  sym_branch hbr0; · exfalso; simp only [beq_iff_eq] at hbr0; apply hz0; bv_omega
  ntt768_chunk_steps to 0xc0
  sym_branch hbr2; · exfalso; simp only [beq_iff_eq] at hbr2; apply hz2; bv_omega
  ntt768_chunk_steps to 0xcc
  sym_branch hbr1; · exfalso; simp only [beq_iff_eq] at hbr1; apply hz1; bv_omega
  ntt768_chunk_steps to 0xd8
  sym_branch hbr3; · exfalso; simp only [beq_iff_eq] at hbr3; apply hz3; bv_omega
  have hr3  : ∀ r : MachineRegs, r.readReg64 (Reg.fromZRBits 3#5)  = r.x3  := fun _ => rfl
  have hr6  : ∀ r : MachineRegs, r.readReg64 (Reg.fromZRBits 6#5)  = r.x6  := fun _ => rfl
  have hr16 : ∀ r : MachineRegs, r.readReg64 (Reg.fromZRBits 16#5) = r.x16 := fun _ => rfl
  have hr17 : ∀ r : MachineRegs, r.readReg64 (Reg.fromZRBits 17#5) = r.x17 := fun _ => rfl
  have hr25 : ∀ r : MachineRegs, r.readReg64 (Reg.fromZRBits 25#5) = r.x25 := fun _ => rfl
  have hr27 : ∀ r : MachineRegs, r.readReg64 (Reg.fromZRBits 27#5) = r.x27 := fun _ => rfl
  have hr28 : ∀ r : MachineRegs, r.readReg64 (Reg.fromZRBits 28#5) = r.x28 := fun _ => rfl
  have hr30 : ∀ r : MachineRegs, r.readReg64 (Reg.fromZRBits 30#5) = r.x30 := fun _ => rfl
  have hrx22 : ∀ r : MachineRegs, r.readReg64 .x22 = r.x22 := fun _ => rfl
  ntt768_chunk_steps (latch := false) to 0x104
  try simp only [hr16]; try simp only [hr17]; try simp only [hr25]; try simp only [hr30]
  ntt768_chunk_steps (latch := false) to 0x13c
  try simp only [hr3]; try simp only [hr6]; try simp only [hr27]; try simp only [hr28]
  ntt768_chunk_steps (latch := false) to 0x164
  try simp only [hr3]; try simp only [hr6]; try simp only [hrx22]
  ntt768_chunk_steps (latch := false) to 0x184
  rw [← ha0, ← ha1, ← ha2, ← hr1]
  have hp2 : ∀ x : BitVec 32, (x.zeroExtend 64).truncate 16 = x.truncate 16 := fun _ => by bv_omega
  have hp3 : ∀ z : BitVec 16, (z.zeroExtend 64).truncate 32 = z.zeroExtend 32 := fun _ => by bv_omega
  have hp4 : ∀ z : BitVec 16, (z.zeroExtend 64).truncate 16 = z := fun _ => by bv_omega
  have hp6 : ∀ z : BitVec 16, (z.zeroExtend 32).zeroExtend 128 = z.zeroExtend 128 := fun _ => by bv_omega
  have hp7 : ∀ z : BitVec 16, (0#32 - z.zeroExtend 32).truncate 16 = -z := fun _ => by bv_omega
  have hc18 : (0xf301#64 : BitVec 64).truncate 16 = 0xf301#16 := rfl
  have hc16 : (0xd01#64 : BitVec 64).truncate 16 = 0xd01#16 := rfl
  have hc0 : (0#64 : BitVec 64).truncate 32 = 0#32 := rfl
  dsimp only [nttMulPreVecs] at hcont
  refine Reaches.mono_pre (by sep_frame)
    (hcont _ (by dsimp only [MulIterPreserved]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      rfl (congrArg (fun k => pl.atomAddr zetaAtom.id + BitVec.ofNat 64 k)
        (show 134 + 8 * m + 8 = 134 + 8 * (m + 1) by omega)) rfl rfl rfl rfl ?_ ?_
      (by dsimp only; rw [hc16]) (by dsimp only; rw [hc18]))
  all_goals dsimp only; repeat (first | rw [hc0] | rw [hp2] | rw [hp3] | rw [hp4] | rw [hp6] | rw [hp7] | rw [hc18] | rw [hc16])

private theorem step_ntt_mul_post {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp : BitVec 64} {rb1 : MachineRegs}
    {oddLo oddHi evenLo evenHi old0 old1 : BitVec 128}
    {m : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hm : m < 16) (hsp : rb1.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hx3 : rb1.x3 = (sp + 0x10d0#64) + BitVec.ofNat 64 (32 * m))
    (hx22 : rb1.x22 = BitVec.ofNat 64 (32 * m) + 32#64)
    (hps : rb1.pstate = AtomSep.subPState (BitVec.ofNat 64 (32 * m) + 32#64) 512#64)
    (hv3 : rb1.simd.v3 = oddLo) (hv5 : rb1.simd.v5 = oddHi)
    (hv7 : rb1.simd.v7 = evenLo) (hv4 : rb1.simd.v4 = evenHi)
    (hv16 : rb1.simd.v16 = dup8x16 0xd01#16) (hv18 : rb1.simd.v18 = dup8x16 0xf301#16)
    (hcont : ∀ rb' : MachineRegs,
      MulIterPreserved rb1 rb' → rb'.x15 = rb1.x15 →
      rb'.x22 = BitVec.ofNat 64 (32 * (m + 1)) →
      rb'.simd.v16 = dup8x16 0xd01#16 → rb'.simd.v18 = dup8x16 0xf301#16 →
      let (out0, out1) := nttMulPostVecs oddLo oddHi evenLo evenHi
      Reaches onExit ((p4DotPl pl).atomAddr p4DotSub.id + BitVec.ofNat 64 (if m = 15 then 0x1dc else 0xac))
        (CodeAtomLoaded p4DotSub (p4DotPl pl) ∗ regsOwn rb' ∗
          ptsTo ((sp + 0x10d0#64) + BitVec.ofNat 64 (32 * m)) .full (leBytes128 out0 ++ leBytes128 out1) ∗ R) post) :
    Reaches onExit ((p4DotPl pl).atomAddr p4DotSub.id + 0x184#64)
      (CodeAtomLoaded p4DotSub (p4DotPl pl) ∗ regsOwn rb1 ∗
        ptsTo ((sp + 0x10d0#64) + BitVec.ofNat 64 (32 * m)) .full (leBytes128 old0 ++ leBytes128 old1) ∗ R) post := by
  have hsp_assoc : (sp + 0x10d0#64) + BitVec.ofNat 64 (32 * m) = sp + BitVec.ofNat 64 (4304 + 32 * m) := by bv_omega
  cases rb1; rename_i simd1; cases simd1
  dsimp only at hsp hx3 hx22 hps hv3 hv5 hv7 hv4 hv16 hv18
  rw [hsp, hx3, hx22, hps, hv3, hv5, hv7, hv4, hv16, hv18, p4DotPl_eq, p4DotSub_eq] at hcont ⊢
  rw [hsp_assoc]; ntt768_chunk_steps (latch := false) to 0x1d8; rw [← hsp_assoc]
  dsimp only [nttMulPostVecs] at hcont
  sym_branch hbrLoop
  · have hm15 : m ≠ 15 := by intro heq; subst heq; cases hbrLoop
    rw [show (if m = 15 then (0x1dc : Nat) else 0xac) = 0xac by simp [hm15]] at hcont
    refine Reaches.mono_pre (by sep_frame) (hcont _ ?_ rfl (by dsimp only; bv_omega) rfl rfl)
    dsimp only [MulIterPreserved]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hm15 : m = 15 := by
      by_contra hne
      have htr : (BitVec.ofNat 64 (32 * m) + 32#64 != 512#64) = true :=
        bne_iff_ne.mpr (by intro heq; have := congrArg BitVec.toNat heq; bv_omega)
      rw [htr] at hbrLoop; cases hbrLoop
    rw [show (if m = 15 then (0x1dc : Nat) else 0xac) = 0x1dc by simp [hm15]] at hcont
    refine Reaches.mono_pre (by sep_frame) (hcont _ ?_ rfl (by dsimp only; bv_omega) rfl rfl)
    dsimp only [MulIterPreserved]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_ntt_mul_loop {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp aBase rBase : BitVec 64} {rb : MachineRegs}
    {lhs rhs : Poly16} {oldVecs : Fin 32 → BitVec 128}
    {m rem : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpl : Encaps1Placement pl) (hm_rem : m + rem = 16)
    (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0) (hx10 : rb.x10 = aBase)
    (hx15 : rb.x15 = pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (134 + 8 * m))
    (hx16 : rb.x16 = 0xf301#64) (hx17 : rb.x17 = 0xd01#64)
    (hx18 : rb.x18 = sp + 0x10d0#64) (hx22 : rb.x22 = BitVec.ofNat 64 (32 * m))
    (hx23 : rb.x23 = rBase)
    (hv_init : 0 < m → rb.simd.v16 = dup8x16 0xd01#16 ∧ rb.simd.v18 = dup8x16 0xf301#16)
    (hcont : ∀ rb' : MachineRegs,
      MulIterPreserved rb rb' →
      rb'.simd.v16 = dup8x16 0xd01#16 → rb'.simd.v18 = dup8x16 0xf301#16 →
      Reaches onExit ((p4DotPl pl).atomAddr p4DotSub.id + 0x1dc#64)
        (CodeAtomLoaded p4DotSub (p4DotPl pl) ∗ Encaps1LoadedCtx pl ∗ regsOwn rb' ∗
          pairSlotsFrom aBase .full (PolyVec128 lhs) (32 * m) m rem ∗
          vecSlotsFrom rBase .full (PolyVec128 rhs) (32 * m) (2 * m) (2 * rem) ∗
          pairSlotsFrom (sp + 0x10d0#64) .full (PolyVec128 (neonPolyNttMul16 lhs rhs)) (32 * m) m rem ∗
          R) post) :
    Reaches onExit ((p4DotPl pl).atomAddr p4DotSub.id + BitVec.ofNat 64 (if m = 16 then 0x1dc else 0xac))
      (CodeAtomLoaded p4DotSub (p4DotPl pl) ∗ Encaps1LoadedCtx pl ∗ regsOwn rb ∗
        pairSlotsFrom aBase .full (PolyVec128 lhs) (32 * m) m rem ∗
        vecSlotsFrom rBase .full (PolyVec128 rhs) (32 * m) (2 * m) (2 * rem) ∗
        pairSlotsFrom (sp + 0x10d0#64) .full oldVecs (32 * m) m rem ∗ R) post := by
  induction rem generalizing m rb R with
  | zero =>
    have hm16 : m = 16 := by omega
    subst hm16
    obtain ⟨hv16, hv18⟩ := hv_init (by decide)
    simpa only [↓reduceIte, Nat.mul_zero, pairSlotsFrom, vecSlotsFrom] using
      hcont rb (MulIterPreserved.refl rb) hv16 hv18
  | succ rem' ih =>
    have hm_lt : m < 16 := by omega
    have hm_ne16 : m ≠ 16 := by omega
    have hmul2 : 2 * (rem' + 1) = 2 * rem' + 2 := by omega
    have h32 : 32 * m + 32 = 32 * (m + 1) := by omega
    have hk2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    have hmod0 : (⟨(2 * m) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * m, by omega⟩ := by
      ext; exact Nat.mod_eq_of_lt (by omega)
    have hmod1 : (⟨(2 * m + 1) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * m + 1, by omega⟩ := by
      ext; exact Nat.mod_eq_of_lt (by omega)
    simp only [hm_ne16, ↓reduceIte, pairSlotsFrom, hmul2, vecSlotsFrom, hmod0, hmod1, h32, hk2]
    have hzeta := dup_ctx_roData (ctx_zeta_quad pl hm_lt)
    refine Reaches.mono_pre ?_
      (step_ntt_mul_pre
        (va0 := PolyVec128 lhs ⟨2 * m, by omega⟩) (va1 := PolyVec128 lhs ⟨2 * m + 1, by omega⟩)
        (vr0 := PolyVec128 rhs ⟨2 * m, by omega⟩) (vr1 := PolyVec128 rhs ⟨2 * m + 1, by omega⟩)
        (z0 := zetaTableAt (64 + 4 * m)) (z1 := zetaTableAt (64 + 4 * m + 1))
        (z2 := zetaTableAt (64 + 4 * m + 2)) (z3 := zetaTableAt (64 + 4 * m + 3))
        (R := ptsTo ((sp + 0x10d0#64) + BitVec.ofNat 64 (32 * m)) .full
            (leBytes128 (oldVecs ⟨2 * m, by omega⟩) ++ leBytes128 (oldVecs ⟨2 * m + 1, by omega⟩)) ∗
          Encaps1LoadedCtx pl ∗
          pairSlotsFrom aBase .full (PolyVec128 lhs) (32 * (m + 1)) (m + 1) rem' ∗
          vecSlotsFrom rBase .full (PolyVec128 rhs) (32 * (m + 1)) (2 * (m + 1)) (2 * rem') ∗
          pairSlotsFrom (sp + 0x10d0#64) .full oldVecs (32 * (m + 1)) (m + 1) rem' ∗ R)
        hpl
        (zetaTableAt_ne_0x8000 (idx := 64 + 4 * m) (by omega))
        (zetaTableAt_ne_0x8000 (idx := 64 + 4 * m + 1) (by omega))
        (zetaTableAt_ne_0x8000 (idx := 64 + 4 * m + 2) (by omega))
        (zetaTableAt_ne_0x8000 (idx := 64 + 4 * m + 3) (by omega))
        hsp hx10 hx15 hx16 hx17 hx18 hx22 hx23
        (fun rb_m hpres_a hx3_m hx15_m hx22_m hps_m hv3 hv5 hv7 hv4 hv16_m hv18_m => ?_))
    · exact (AtomSep.sepConj_mono (.refl _) (AtomSep.sepConj_mono hzeta (.refl _))).trans (by sep_frame)
    · refine Reaches.mono_pre (by sep_frame)
        (step_ntt_mul_post
          (old0 := oldVecs ⟨2 * m, by omega⟩) (old1 := oldVecs ⟨2 * m + 1, by omega⟩)
          (R := ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (128 + 8 * m)) .discarded
              (leBytes16 (zetaTableAt (64 + 4 * m))) ∗
            ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (130 + 8 * m)) .discarded
              (leBytes16 (zetaTableAt (64 + 4 * m + 1))) ∗
            ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (132 + 8 * m)) .discarded
              (leBytes16 (zetaTableAt (64 + 4 * m + 2))) ∗
            ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (134 + 8 * m)) .discarded
              (leBytes16 (zetaTableAt (64 + 4 * m + 3))) ∗
            ptsTo (aBase + BitVec.ofNat 64 (32 * m)) .full
              (leBytes128 (PolyVec128 lhs ⟨2 * m, by omega⟩) ++
               leBytes128 (PolyVec128 lhs ⟨2 * m + 1, by omega⟩)) ∗
            ptsTo (rBase + BitVec.ofNat 64 (32 * m)) .full
              (leBytes128 (PolyVec128 rhs ⟨2 * m, by omega⟩)) ∗
            ptsTo (rBase + BitVec.ofNat 64 (32 * m + 16)) .full
              (leBytes128 (PolyVec128 rhs ⟨2 * m + 1, by omega⟩)) ∗
            Encaps1LoadedCtx pl ∗
            pairSlotsFrom aBase .full (PolyVec128 lhs) (32 * (m + 1)) (m + 1) rem' ∗
            vecSlotsFrom rBase .full (PolyVec128 rhs) (32 * (m + 1)) (2 * (m + 1)) (2 * rem') ∗
            pairSlotsFrom (sp + 0x10d0#64) .full oldVecs (32 * (m + 1)) (m + 1) rem' ∗ R)
          hm_lt (hpres_a.1.trans hsp) hsp_al hx3_m hx22_m hps_m hv3 hv5 hv7 hv4 hv16_m hv18_m
          (fun rb1 hpres_b hx15_b hx22' hv16' hv18' => ?_))
      have hpres1 := hpres_a.trans hpres_b
      have hx15' := hx15_b.trans hx15_m
      change Reaches _ _
        (CodeAtomLoaded _ _ ∗ regsOwn rb1 ∗
          ptsTo ((sp + 0x10d0#64) + BitVec.ofNat 64 (32 * m)) .full
            (leBytes128 (nttMulIterVecs _ _ _ _ _ _ _ _).1 ++
             leBytes128 (nttMulIterVecs _ _ _ _ _ _ _ _).2) ∗ _) post
      rw [nttMulIterVecs_eq_polyVec128 lhs rhs hm_lt]; dsimp only
      have hoff_eq : (if m = 15 then (0x1dc : Nat) else 0xac) = if m + 1 = 16 then 0x1dc else 0xac := by
        by_cases h15 : m = 15 <;> simp [h15, show (m + 1 = 16) ↔ m = 15 by omega]
      rw [hoff_eq]
      rcases hpres1 with ⟨hsp1, _, _, _, _, _, _, _, _, hx10_1, _, _, _, _, hx16_1, hx17_1, hx18_1,
        _, _, _, hx23_1, _⟩
      refine Reaches.mono_pre (by sep_frame)
        (ih (R := ptsTo (aBase + BitVec.ofNat 64 (32 * m)) .full
            (leBytes128 (PolyVec128 lhs ⟨2 * m, by omega⟩) ++
             leBytes128 (PolyVec128 lhs ⟨2 * m + 1, by omega⟩)) ∗
          ptsTo (rBase + BitVec.ofNat 64 (32 * m)) .full
            (leBytes128 (PolyVec128 rhs ⟨2 * m, by omega⟩)) ∗
          ptsTo (rBase + BitVec.ofNat 64 (32 * m + 16)) .full
            (leBytes128 (PolyVec128 rhs ⟨2 * m + 1, by omega⟩)) ∗
          ptsTo ((sp + 0x10d0#64) + BitVec.ofNat 64 (32 * m)) .full
            (leBytes128 (PolyVec128 (neonPolyNttMul16 lhs rhs) ⟨2 * m, by omega⟩) ++
             leBytes128 (PolyVec128 (neonPolyNttMul16 lhs rhs) ⟨2 * m + 1, by omega⟩)) ∗ R)
          (by omega) (hsp1.trans hsp) (hx10_1.trans hx10) hx15'
          (hx16_1.trans hx16) (hx17_1.trans hx17) (hx18_1.trans hx18)
          hx22' (hx23_1.trans hx23) (fun _ => ⟨hv16', hv18'⟩)
          (fun rb' hpres2 hv16'' hv18'' => ?_))
      refine Reaches.mono_pre ?_ (hcont rb' ((hpres_a.trans hpres_b).trans hpres2) hv16'' hv18'')
      simp only [pairSlotsFrom, hmul2, vecSlotsFrom, hmod0, hmod1, h32, hk2]
      sep_frame

/-! ## 2. Inner `j < 3` Dot-Product Iteration (`+0x5cc4 .. +0x600c`) & `step_p4_dotprod_row` -/

private def DotIterPreserved (rb rb' : MachineRegs) : Prop :=
  rb'.sp = rb.sp ∧ rb'.x0 = rb.x0 ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧
  rb'.x4 = rb.x4 ∧ rb'.x5 = rb.x5 ∧ rb'.x7 = rb.x7 ∧ rb'.x8 = rb.x8 ∧
  rb'.x9 = rb.x9 ∧ rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧ rb'.x13 = rb.x13 ∧
  rb'.x14 = rb.x14 ∧ rb'.x16 = rb.x16 ∧ rb'.x17 = rb.x17 ∧ rb'.x18 = rb.x18 ∧
  rb'.x19 = rb.x19 ∧ rb'.x21 = rb.x21 ∧ rb'.x24 = rb.x24 ∧ rb'.x26 = rb.x26 ∧
  rb'.x29 = rb.x29 ∧
  rb'.simd.v0 = rb.simd.v0 ∧ rb'.simd.v11 = rb.simd.v11 ∧ rb'.simd.v23 = rb.simd.v23

private theorem DotIterPreserved.trans {a b c : MachineRegs}
    (h1 : DotIterPreserved a b) (h2 : DotIterPreserved b c) : DotIterPreserved a c := by
  rcases h1 with ⟨s, x0, x1, x2, x4, x5, x7, x8, x9, x11, x12, x13, x14,
    x16, x17, x18, x19, x21, x24, x26, x29, v0, v11, v23⟩
  rcases h2 with ⟨s', x0', x1', x2', x4', x5', x7', x8', x9', x11', x12', x13', x14',
    x16', x17', x18', x19', x21', x24', x26', x29', v0', v11', v23'⟩
  exact ⟨s'.trans s, x0'.trans x0, x1'.trans x1, x2'.trans x2, x4'.trans x4, x5'.trans x5,
    x7'.trans x7, x8'.trans x8, x9'.trans x9, x11'.trans x11, x12'.trans x12, x13'.trans x13,
    x14'.trans x14, x16'.trans x16, x17'.trans x17, x18'.trans x18, x19'.trans x19,
    x21'.trans x21, x24'.trans x24, x26'.trans x26, x29'.trans x29,
    v0'.trans v0, v11'.trans v11, v23'.trans v23⟩

set_option maxRecDepth 262144 in
private theorem step_dot_zero_init {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp rBase : BitVec 64} {rb : MachineRegs}
    {j : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0) (hx14 : rb.x14 = sp + 0x30c0#64)
    (hx20 : rb.x20 = BitVec.ofNat 64 (0x200 * j))
    (hx24 : rb.x24 = pl.atomAddr zetaAtom.id + 134#64) (hv0 : rb.simd.v0 = 0#128)
    (hrBase : (sp + 0x30c0#64) + BitVec.ofNat 64 (0x200 * j) = rBase)
    (hcont : ∀ rb1 : MachineRegs,
      DotIterPreserved rb rb1 → rb1.x10 = rb.x10 →
      rb1.x15 = pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (134 + 8 * 0) →
      rb1.x20 = BitVec.ofNat 64 (0x200 * j) + 0x200#64 →
      rb1.x22 = BitVec.ofNat 64 (32 * 0) → rb1.x23 = rBase →
      Reaches onExit ((p4DotPl pl).atomAddr p4DotSub.id + 0xac#64)
        (CodeAtomLoaded p4DotSub (p4DotPl pl) ∗
          regsOwn rb1 ∗ pairSlotsFrom (sp + 0x10d0#64) .full (fun _ => 0#128) 0 0 16 ∗ R) post) :
    Reaches onExit ((p4DotPl pl).atomAddr p4DotSub.id + 0x1c#64)
      (CodeAtomLoaded p4DotSub (p4DotPl pl) ∗
        regsOwn rb ∗ ptsToUninit (sp + 0x10d0#64) 512 ∗ R) post := by
  cases rb; rename_i simd_init; cases simd_init
  dsimp only at hsp hx14 hx20 hx24 hv0
  rw [hsp, hx14, hx20, hx24, hv0, p4DotPl_eq, p4DotSub_eq] at hcont ⊢
  rw [show (512 : Nat) = 16 * 32 from rfl, ptsToUninit_eq_uninitSlots16 sp 0x10d0 32 (by decide)]
  dsimp only [uninitSlots16, Nat.reduceAdd]
  ntt768_chunk_steps (latch := false) to 0xac
  apply bind_regs2; intro rb1 hrb1
  refine Reaches.mono_pre ?_ (hcont rb1 ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [show pairSlotsFrom (sp + 0x10d0#64) .full (fun _ => 0#128) 0 0 16 =
          polySlots128 (sp + 0x10d0#64) .full (fun _ => 0#128) from (polySlots128_eq_pairSlots128 _ _ _).symm,
        polySlots128_eq_vecSlotsAtSp sp 0x10d0]
    dsimp only [vecSlotsAtSp, Nat.reduceAdd]; sep_frame
  · subst hrb1; dsimp only [DotIterPreserved]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · subst hrb1; rfl
  · subst hrb1; rfl
  · subst hrb1; rfl
  · subst hrb1; rfl
  · subst hrb1; dsimp only [MachineRegs.readReg64, MachineRegs.readGpr, BitVec.toNat_ofNat, Nat.reduceMod]; exact hrBase

private theorem pairSlotsFrom_add (base : BitVec 64) (dq : AtomSep.Dfrac)
    (vecs : Fin 32 → BitVec 128) (off k a b : Nat) :
    pairSlotsFrom base dq vecs off k (a + b) =
      pairSlotsFrom base dq vecs off k a ∗ pairSlotsFrom base dq vecs (off + 32 * a) (k + a) b := by
  induction a generalizing off k with
  | zero => simp [pairSlotsFrom]
  | succ a' ih =>
    rw [Nat.succ_add, pairSlotsFrom, pairSlotsFrom, ih (off + 32) (k + 1), AtomSep.sepConj_assoc]
    simp only [show off + 32 + 32 * a' = off + 32 * (a' + 1) by omega,
               show k + 1 + a' = k + (a' + 1) by omega]

private theorem vecSlotsAtSp_add (sp : BitVec 64) (dq : AtomSep.Dfrac)
    (vecs : Fin 32 → BitVec 128) (off k a b : Nat) :
    vecSlotsAtSp sp dq vecs off k (a + b) =
      vecSlotsAtSp sp dq vecs off k a ∗ vecSlotsAtSp sp dq vecs (off + 16 * a) (k + a) b := by
  induction a generalizing off k with
  | zero => simp [vecSlotsAtSp]
  | succ a' ih =>
    rw [Nat.succ_add, vecSlotsAtSp, vecSlotsAtSp, ih (off + 16) (k + 1), AtomSep.sepConj_assoc]
    simp only [show off + 16 + 16 * a' = off + 16 * (a' + 1) by omega,
               show k + 1 + a' = k + (a' + 1) by omega]

set_option maxRecDepth 262144 in
private theorem step_polyAdd16_unrolled {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp uAddr aBase : BitVec 64} {rb2 : MachineRegs}
    {uVecs pVecs : Fin 32 → BitVec 128} {j : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hj : j < 3) (hsp : rb2.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hx7 : rb2.x7 = uAddr) (hx10 : rb2.x10 = aBase)
    (hx20 : rb2.x20 = BitVec.ofNat 64 (0x200 * j) + 0x200#64)
    (hv16 : rb2.simd.v16 = dup8x16 0xd01#16) (hv18 : rb2.simd.v18 = dup8x16 0xf301#16)
    (hcont : ∀ rb' : MachineRegs,
      DotIterPreserved rb2 rb' → rb'.x10 = aBase + 0x200#64 →
      rb'.x20 = BitVec.ofNat 64 (0x200 * (j + 1)) →
      rb'.simd.v16 = dup8x16 0xd01#16 → rb'.simd.v18 = dup8x16 0xf301#16 →
      Reaches onExit ((p4DotPl pl).atomAddr p4DotSub.id + BitVec.ofNat 64 (if j = 2 then 0x368 else 0x1c))
        (CodeAtomLoaded p4DotSub (p4DotPl pl) ∗
          regsOwn rb' ∗ ptsToUninit (sp + 0x10d0#64) 512 ∗
          polySlots128 uAddr .full (fun k => simdAdd8h (pVecs k) (uVecs k)) ∗ R) post) :
    Reaches onExit ((p4DotPl pl).atomAddr p4DotSub.id + 0x1dc#64)
      (CodeAtomLoaded p4DotSub (p4DotPl pl) ∗
        regsOwn rb2 ∗ pairSlotsFrom (sp + 0x10d0#64) .full pVecs 0 0 16 ∗
        polySlots128 uAddr .full uVecs ∗ R) post := by
  cases rb2; rename_i simd2; cases simd2
  dsimp only at hsp hx7 hx10 hx20 hv16 hv18
  rw [hsp, hx7, hx10, hx20, hv16, hv18, p4DotPl_eq, p4DotSub_eq] at hcont ⊢
  rw [show pairSlotsFrom (sp + 0x10d0#64) .full pVecs 0 0 16 =
        polySlots128 (sp + 0x10d0#64) .full pVecs from (polySlots128_eq_pairSlots128 _ _ _).symm,
      polySlots128_eq_vecSlotsAtSp sp 0x10d0, polySlots128_eq_pairSlots128 uAddr, polyPairSlots128,
      show vecSlotsAtSp sp .full pVecs 0x10d0 0 32 =
        vecSlotsAtSp sp .full pVecs 0x10d0 0 (15 + (13 + (2 + 2))) from rfl,
      vecSlotsAtSp_add, vecSlotsAtSp_add, vecSlotsAtSp_add,
      show pairSlotsFrom uAddr .full uVecs 0 0 16 =
        pairSlotsFrom uAddr .full uVecs 0 0 (7 + (7 + 2)) from rfl,
      pairSlotsFrom_add, pairSlotsFrom_add]
  dsimp only [Nat.reduceAdd, Nat.reduceMul]
  set spHi1 := vecSlotsAtSp sp .full pVecs 0x11c0 15 13
  set spHi2 := vecSlotsAtSp sp .full pVecs 0x12b0 30 2
  set uHi1 := pairSlotsFrom uAddr .full uVecs 0xe0 7 7
  dsimp only [pairSlotsFrom, vecSlotsAtSp, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod]
  ntt768_chunk_steps (latch := false) to 0x240
  ntt768_chunk_steps (latch := false) to 0x298
  apply bind_regs2; intro rbm hrbm
  set spLo := vecSlotsAtSp sp .full pVecs 0x10d0 0 15
  set uLo := pairSlotsFrom uAddr .full (fun k => simdAdd8h (pVecs k) (uVecs k)) 0 0 6
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded (Ntt768SimdBase.subAtom 3 p4DotBytes)
        (Ntt768SimdBase.shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x5ca8#64)) ∗
      regsOwn rbm ∗ spLo ∗ spHi1 ∗ vecSlotsAtSp sp .full pVecs 0x1290 28 2 ∗ spHi2 ∗
      uLo ∗ pairSlotsFrom uAddr .full uVecs 0xc0 6 1 ∗ uHi1 ∗
      pairSlotsFrom uAddr .full uVecs 0x1c0 14 2 ∗ R)
    (by dsimp only [spLo, uLo, pairSlotsFrom, vecSlotsAtSp, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod]; sep_frame) ?_
  subst hrbm
  dsimp only [spHi1, spHi2, uHi1, pairSlotsFrom, vecSlotsAtSp, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod]
  ntt768_chunk_steps (latch := false) to 0x300
  ntt768_chunk_steps (latch := false) to 0x364
  apply bind_regs2; intro rb3 hrb3
  have hbupd := (AtomSep.sepConj_mono (polySlots128_to_ptsToUninit (sp + 0x10d0#64) pVecs)
    (AtomSep.Entails.refl (CodeAtomLoaded (Ntt768SimdBase.subAtom 3 p4DotBytes)
        (Ntt768SimdBase.shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x5ca8#64)) ∗
      regsOwn rb3 ∗ polySlots128 uAddr .full (fun k => simdAdd8h (pVecs k) (uVecs k)) ∗ R))).trans
    (AtomSep.bupd_frame_r _ _)
  refine Reaches.mono_pre ?_ (Reaches.bupd_left hbupd ?_)
  · rw [polySlots128_eq_vecSlotsAtSp sp 0x10d0,
        show vecSlotsAtSp sp .full pVecs 0x10d0 0 32 = vecSlotsAtSp sp .full pVecs 0x10d0 0 (15 + 17) from rfl,
        vecSlotsAtSp_add, polySlots128_eq_pairSlots128 uAddr, polyPairSlots128,
        show pairSlotsFrom uAddr .full (fun k => simdAdd8h (pVecs k) (uVecs k)) 0 0 16 =
          pairSlotsFrom uAddr .full (fun k => simdAdd8h (pVecs k) (uVecs k)) 0 0 (6 + 10) from rfl,
        pairSlotsFrom_add]
    dsimp only [spLo, uLo, pairSlotsFrom, vecSlotsAtSp, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod]; sep_frame
  · refine Reaches.mono_pre (by sep_frame) (show Reaches _ _
      (CodeAtomLoaded (Ntt768SimdBase.subAtom 3 p4DotBytes)
        (Ntt768SimdBase.shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x5ca8#64)) ∗
        regsOwn rb3 ∗ ptsToUninit (sp + 0x10d0#64) 512 ∗
        polySlots128 uAddr .full (fun k => simdAdd8h (pVecs k) (uVecs k)) ∗ R) post from ?_)
    subst hrb3; sym_branch hbrJ
    · dsimp only [MachineRegs.readReg64, MachineRegs.readGpr, BitVec.toNat_ofNat, Nat.reduceMod] at hbrJ
      have hj2 : j ≠ 2 := by intro heq; subst heq; cases hbrJ
      simp only [hj2, ↓reduceIte] at hcont
      apply bind_regs2; intro rb4 hrb4
      refine Reaches.mono_pre (by sep_frame) (hcont rb4 ?_ ?_ ?_ ?_ ?_)
      · subst hrb4; dsimp only [DotIterPreserved]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · subst hrb4; rfl
      · subst hrb4; dsimp only [MachineRegs.readReg64, MachineRegs.readGpr, BitVec.toNat_ofNat, Nat.reduceMod]
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl
      · subst hrb4; rfl
      · subst hrb4; rfl
    · dsimp only [MachineRegs.readReg64, MachineRegs.readGpr, BitVec.toNat_ofNat, Nat.reduceMod] at hbrJ
      have hj2 : j = 2 := by
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · cases hbrJ
        · cases hbrJ
        · rfl
      simp only [hj2, ↓reduceIte] at hcont
      apply bind_regs2; intro rb4 hrb4
      refine Reaches.mono_pre (by sep_frame) (hcont rb4 ?_ ?_ ?_ ?_ ?_)
      · subst hrb4; dsimp only [DotIterPreserved]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · subst hrb4; rfl
      · subst hrb4; subst hj2; rfl
      · subst hrb4; rfl
      · subst hrb4; rfl

private theorem step_dot_j_iter {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp uAddr aBase rBase : BitVec 64} {rb : MachineRegs}
    {acc a_ij r_j : Poly16} {j : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpl : Encaps1Placement pl) (hj : j < 3)
    (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hx7 : rb.x7 = uAddr) (hx10 : rb.x10 = aBase) (hx14 : rb.x14 = sp + 0x30c0#64)
    (hx16 : rb.x16 = 0xf301#64) (hx17 : rb.x17 = 0xd01#64) (hx18 : rb.x18 = sp + 0x10d0#64)
    (hx20 : rb.x20 = BitVec.ofNat 64 (0x200 * j))
    (hx24 : rb.x24 = pl.atomAddr zetaAtom.id + 134#64) (hv0 : rb.simd.v0 = 0#128)
    (hrBase : (sp + 0x30c0#64) + BitVec.ofNat 64 (0x200 * j) = rBase)
    (hcont : ∀ rb' : MachineRegs,
      DotIterPreserved rb rb' → rb'.x10 = aBase + 0x200#64 →
      rb'.x20 = BitVec.ofNat 64 (0x200 * (j + 1)) →
      rb'.simd.v16 = dup8x16 0xd01#16 → rb'.simd.v18 = dup8x16 0xf301#16 →
      Reaches onExit ((p4DotPl pl).atomAddr p4DotSub.id + BitVec.ofNat 64 (if j = 2 then 0x368 else 0x1c))
        (cLoaded p4DotSub (p4DotPl pl) ∗ Encaps1LoadedCtx pl ∗ rOwn rb' ∗
          pUninit (sp + 0x10d0#64) 512 ∗
          pSlot uAddr .full (PolyVec128 (addPoly acc (mulPoly a_ij r_j))) ∗
          pSlot aBase .full (PolyVec128 a_ij) ∗
          pSlot rBase .full (PolyVec128 r_j) ∗ R) post) :
    Reaches onExit ((p4DotPl pl).atomAddr p4DotSub.id + 0x1c#64)
      (cLoaded p4DotSub (p4DotPl pl) ∗ Encaps1LoadedCtx pl ∗ rOwn rb ∗
        pUninit (sp + 0x10d0#64) 512 ∗
        pSlot uAddr .full (PolyVec128 acc) ∗
        pSlot aBase .full (PolyVec128 a_ij) ∗
        pSlot rBase .full (PolyVec128 r_j) ∗ R) post := by
  simp only [cLoaded_eq, rOwn_eq, pUninit_eq, pSlot_eq, mulPoly_eq, addPoly_eq] at hcont ⊢
  refine reaches_of_entails
    (step_dot_zero_init (pl := pl) (sp := sp) (rBase := rBase) (rb := rb) (j := j)
      (R := Encaps1LoadedCtx pl ∗ polySlots128 uAddr .full (PolyVec128 acc) ∗
            polySlots128 aBase .full (PolyVec128 a_ij) ∗
            polySlots128 rBase .full (PolyVec128 r_j) ∗ R)
      hsp hsp_al hx14 hx20 hx24 hv0 hrBase
      (fun rb1 hp1 hx10_1 hx15_1 hx20_1 hx22_1 hx23_1 => ?_)) (by sep_frame)
  refine Reaches.mono_pre ?_
    (step_ntt_mul_loop (sp := sp) (aBase := aBase) (rBase := rBase) (rb := rb1)
      (lhs := a_ij) (rhs := r_j) (oldVecs := fun _ => 0#128) (m := 0) (rem := 16)
      (R := polySlots128 uAddr .full (PolyVec128 acc) ∗ R)
      hpl rfl (hp1.1.trans hsp) hsp_al (hx10_1.trans hx10) hx15_1
      (hp1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx16)
      (hp1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx17)
      (hp1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx18)
      hx22_1 hx23_1 (fun h => by omega)
      (fun rb2 hpres_mul hv16_2 hv18_2 => ?_))
  · dsimp only [Nat.mul_zero]
    rw [show pairSlotsFrom aBase .full (PolyVec128 a_ij) 0 0 16 =
          polySlots128 aBase .full (PolyVec128 a_ij) from (polySlots128_eq_pairSlots128 aBase _ _).symm,
        ← polySlots128_def rBase .full (PolyVec128 r_j)]
    sep_frame
  · dsimp only [Nat.mul_zero]
    rw [show pairSlotsFrom aBase .full (PolyVec128 a_ij) 0 0 16 =
          polySlots128 aBase .full (PolyVec128 a_ij) from (polySlots128_eq_pairSlots128 aBase _ _).symm,
        ← polySlots128_def rBase .full (PolyVec128 r_j)]
    have hp12 : DotIterPreserved rb rb2 := by
      rcases hp1 with ⟨s, x0, x1, x2, x4, x5, x7, x8, x9, x11, x12, x13, x14,
        x16, x17, x18, x19, x21, x24, x26, x29, v0, v11, v23⟩
      rcases hpres_mul with ⟨s', x0', x1', x2', x4', x5', x7', x8', x9', _, x11', x12', x13', x14',
        x16', x17', x18', x19', _, x21', _, x24', x26', x29', v0', v11', v23'⟩
      exact ⟨s'.trans s, x0'.trans x0, x1'.trans x1, x2'.trans x2, x4'.trans x4, x5'.trans x5,
        x7'.trans x7, x8'.trans x8, x9'.trans x9, x11'.trans x11, x12'.trans x12, x13'.trans x13,
        x14'.trans x14, x16'.trans x16, x17'.trans x17, x18'.trans x18, x19'.trans x19,
        x21'.trans x21, x24'.trans x24, x26'.trans x26, x29'.trans x29,
        v0'.trans v0, v11'.trans v11, v23'.trans v23⟩
    refine reaches_of_entails
      (step_polyAdd16_unrolled (pl := pl) (sp := sp) (uAddr := uAddr) (aBase := aBase) (rb2 := rb2)
        (uVecs := PolyVec128 acc) (pVecs := PolyVec128 (neonPolyNttMul16 a_ij r_j)) (j := j)
        (R := Encaps1LoadedCtx pl ∗ polySlots128 aBase .full (PolyVec128 a_ij) ∗
              polySlots128 rBase .full (PolyVec128 r_j) ∗ R)
        hj (hp12.1.trans hsp) hsp_al (hp12.2.2.2.2.2.2.1.trans hx7)
        (hpres_mul.2.2.2.2.2.2.2.2.2.1.trans (hx10_1.trans hx10))
        (hpres_mul.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx20_1) hv16_2 hv18_2
        (fun rb' hp3 hx10' hx20' hv16' hv18' => ?_)) (by sep_frame)
    rw [funext (simdAdd8h_polyVec128 acc (neonPolyNttMul16 a_ij r_j))]
    exact reaches_of_entails (hcont rb' (hp12.trans hp3) hx10' hx20' hv16' hv18') (by sep_frame)

private theorem step_dot_row_hdr {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp uAddr a0Addr : BitVec 64} {rb : MachineRegs}
    {i : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hi : i < 3) (hsp : rb.sp = sp)
    (hx8 : rb.x8 = BitVec.ofNat 64 (0x600 * i)) (hx13 : rb.x13 = BitVec.ofNat 64 i)
    (hx19 : rb.x19 = sp + 0x8b0#64) (hx21 : rb.x21 = a0Addr)
    (huAddr : (sp + 0x8b0#64) + (BitVec.ofNat 64 i <<< 9) = uAddr)
    (hcont : ∀ rbh : MachineRegs,
      rbh.sp = sp → rbh.x0 = rb.x0 → rbh.x1 = rb.x1 → rbh.x2 = rb.x2 →
      rbh.x4 = rb.x4 → rbh.x5 = rb.x5 → rbh.x7 = uAddr →
      rbh.x8 = BitVec.ofNat 64 (0x600 * (i + 1)) → rbh.x9 = rb.x9 →
      rbh.x10 = a0Addr → rbh.x11 = rb.x11 → rbh.x12 = rb.x12 →
      rbh.x13 = BitVec.ofNat 64 (i + 1) → rbh.x14 = rb.x14 →
      rbh.x16 = rb.x16 → rbh.x17 = rb.x17 → rbh.x18 = rb.x18 →
      rbh.x19 = sp + 0x8b0#64 → rbh.x20 = 0#64 → rbh.x21 = a0Addr →
      rbh.x24 = rb.x24 → rbh.x26 = rb.x26 → rbh.x29 = rb.x29 →
      rbh.simd.v0 = rb.simd.v0 → rbh.simd.v11 = rb.simd.v11 → rbh.simd.v23 = rb.simd.v23 →
      Reaches onExit ((p4DotPl pl).atomAddr p4DotSub.id + 0x1c#64)
        (cLoaded p4DotSub (p4DotPl pl) ∗ rOwn rbh ∗ R) post) :
    Reaches onExit ((p4DotPl pl).atomAddr p4DotSub.id + 0x08#64)
      (cLoaded p4DotSub (p4DotPl pl) ∗ rOwn rb ∗ R) post := by
  simp only [cLoaded_eq, rOwn_eq] at hcont ⊢
  cases rb; rename_i simd0; cases simd0
  dsimp only at hsp hx8 hx13 hx19 hx21
  rw [hsp, hx8, hx13, hx19, hx21, p4DotPl_eq, p4DotSub_eq] at hcont ⊢
  ntt768_chunk_steps (latch := false) to 0x1c
  apply bind_regs2; intro rbh hrbh; subst hrbh
  exact hcont _ rfl rfl rfl rfl rfl rfl huAddr
    (by dsimp only; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl)
    rfl rfl rfl rfl
    (by dsimp only; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

local elab "direct_perm" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let tgt := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations
    g.assign (← Encaps1SampleMeta.proveDirectPermI (tgt.getArg! 0) (tgt.getArg! 1))
    Lean.Elab.Tactic.replaceMainGoal []

/-- Step outer row `i < 3` of the Phase 4 dot-product (`+0x5cb0 .. +0x6010`), accumulating
`dot = (a0 ◦ r0 + a1 ◦ r1) + a2 ◦ r2` into `uAddr = sp + (0x8b0 + 0x200 * i)` and discharging
`PolyBounded16 6528 dot ∧ PolyRepresentsMontInv dot (vecDotNtt 3 aRow rHat)`. -/
theorem step_p4_dotprod_row {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp uAddr a0Addr a1Addr a2Addr : BitVec 64} {rb : MachineRegs}
    {a0 a1 a2 r0 r1 r2 : Poly16} {aRow rHat : Array Poly}
    {i : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpl : Encaps1Placement pl) (hi : i < 3) (hsp_al : sp.toNat % 16 = 0) (hrb_sp : rb.sp = sp)
    (hrb_x0 : rb.x0 = pageOf (pl.atomAddr libcrux_ml_kem_cst16_off1b0Atom.id)) (hrb_x1 : rb.x1 = 0x4ebf#64)
    (hrb_x2 : rb.x2 = pageOf (pl.atomAddr libcrux_ml_kem_cst16_off1c0Atom.id))
    (hrb_x4 : rb.x4 = 0x5a1#64) (hrb_x5 : rb.x5 = 0xd8a1#64)
    (hrb_x8 : rb.x8 = BitVec.ofNat 64 (0x600 * i)) (hrb_x9 : rb.x9 = sp + BitVec.ofNat 64 (0x8c0 + 0x200 * i))
    (hrb_x11 : rb.x11 = sp + BitVec.ofNat 64 (0x36d0 + 0x200 * i))
    (hrb_x12 : rb.x12 = BitVec.ofNat 64 (0x10 + 0x200 * i))
    (hrb_x13 : rb.x13 = BitVec.ofNat 64 i) (hrb_x14 : rb.x14 = sp + 0x30c0#64)
    (hrb_x16 : rb.x16 = 0xf301#64) (hrb_x17 : rb.x17 = 0xd01#64)
    (hrb_x18 : rb.x18 = sp + 0x10d0#64) (hrb_x19 : rb.x19 = sp + 0x8b0#64)
    (hrb_x21 : rb.x21 = a0Addr) (hrb_x24 : rb.x24 = pl.atomAddr zetaAtom.id + 134#64)
    (hrb_x26 : rb.x26 = pl.atomAddr zetaAtom.id) (hrb_x29 : rb.x29 = sp + 0x4240#64)
    (hrb_v0 : rb.simd.v0 = 0#128) (hrb_v11 : rb.simd.v11 = dup8x16 1024#16)
    (hrb_v23 : rb.simd.v23 = dup8x16 0xf2ff#16)
    (huAddr : (sp + 0x8b0#64) + (BitVec.ofNat 64 i <<< 9) = uAddr)
    (ha1Addr : a0Addr + 0x200#64 = a1Addr) (ha2Addr : a1Addr + 0x200#64 = a2Addr)
    (ha0_b : PolyBounded16 4095 a0) (ha1_b : PolyBounded16 4095 a1) (ha2_b : PolyBounded16 4095 a2)
    (hr0_b : PolyBounded16 1664 r0) (hr1_b : PolyBounded16 1664 r1) (hr2_b : PolyBounded16 1664 r2)
    (ha0_r : PolyRepresents a0 (aRow.getD 0 zeroPoly)) (ha1_r : PolyRepresents a1 (aRow.getD 1 zeroPoly))
    (ha2_r : PolyRepresents a2 (aRow.getD 2 zeroPoly)) (hr0_r : PolyRepresents r0 (rHat.getD 0 zeroPoly))
    (hr1_r : PolyRepresents r1 (rHat.getD 1 zeroPoly)) (hr2_r : PolyRepresents r2 (rHat.getD 2 zeroPoly))
    (hcont : ∀ (rb' : MachineRegs) (dot : Poly16),
      PolyBounded16 6528 dot → PolyRepresentsMontInv dot (vecDotNtt 3 aRow rHat) →
      rb'.sp = sp → rb'.x0 = pageOf (pl.atomAddr libcrux_ml_kem_cst16_off1b0Atom.id) →
      rb'.x1 = 0x4ebf#64 → rb'.x2 = pageOf (pl.atomAddr libcrux_ml_kem_cst16_off1c0Atom.id) →
      rb'.x4 = 0x5a1#64 → rb'.x5 = 0xd8a1#64 → rb'.x7 = uAddr →
      rb'.x8 = BitVec.ofNat 64 (0x600 * (i + 1)) → rb'.x9 = sp + BitVec.ofNat 64 (0x8c0 + 0x200 * i) →
      rb'.x11 = sp + BitVec.ofNat 64 (0x36d0 + 0x200 * i) →
      rb'.x12 = BitVec.ofNat 64 (0x10 + 0x200 * i) →
      rb'.x13 = BitVec.ofNat 64 (i + 1) → rb'.x14 = sp + 0x30c0#64 →
      rb'.x16 = 0xf301#64 → rb'.x17 = 0xd01#64 → rb'.x18 = sp + 0x10d0#64 → rb'.x19 = sp + 0x8b0#64 →
      rb'.x21 = a0Addr → rb'.x24 = pl.atomAddr zetaAtom.id + 134#64 →
      rb'.x26 = pl.atomAddr zetaAtom.id → rb'.x29 = sp + 0x4240#64 →
      rb'.simd.v0 = 0#128 → rb'.simd.v11 = dup8x16 1024#16 →
      rb'.simd.v16 = dup8x16 0xd01#16 → rb'.simd.v18 = dup8x16 0xf301#16 → rb'.simd.v23 = dup8x16 0xf2ff#16 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x6010#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ ptsToUninit (sp + 0x10d0#64) 512 ∗
          polySlots128 uAddr .full (PolyVec128 dot) ∗
          polySlots128 a0Addr .full (PolyVec128 a0) ∗ polySlots128 a1Addr .full (PolyVec128 a1) ∗
          polySlots128 a2Addr .full (PolyVec128 a2) ∗ polySlots128 (sp + 0x30c0#64) .full (PolyVec128 r0) ∗
          polySlots128 (sp + 0x32c0#64) .full (PolyVec128 r1) ∗
          polySlots128 (sp + 0x34c0#64) .full (PolyVec128 r2) ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x5cb0#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ ptsToUninit (sp + 0x10d0#64) 512 ∗
        polySlots128 uAddr .full (PolyVec128 zeroPoly16) ∗
        polySlots128 a0Addr .full (PolyVec128 a0) ∗ polySlots128 a1Addr .full (PolyVec128 a1) ∗
        polySlots128 a2Addr .full (PolyVec128 a2) ∗ polySlots128 (sp + 0x30c0#64) .full (PolyVec128 r0) ∗
        polySlots128 (sp + 0x32c0#64) .full (PolyVec128 r1) ∗
        polySlots128 (sp + 0x34c0#64) .full (PolyVec128 r2) ∗ R) post := by
  rw [hpc_5cb0_eq pl, ← rOwn_eq rb, ← pUninit_eq (sp + 0x10d0#64) 512,
      ← pSlot_eq uAddr, ← pSlot_eq a0Addr, ← pSlot_eq a1Addr, ← pSlot_eq a2Addr,
      ← pSlot_eq (sp + 0x30c0#64), ← pSlot_eq (sp + 0x32c0#64), ← pSlot_eq (sp + 0x34c0#64)]
  have hdup : Encaps1LoadedCtx pl ⊢ Encaps1LoadedCtx pl ∗ cLoaded p4DotSub (p4DotPl pl) := by
    rw [cLoaded_eq]; exact dup_ctx_p4Dot pl
  refine reaches_of_entails
    (step_dot_row_hdr (pl := pl) hi hrb_sp hrb_x8 hrb_x13 hrb_x19 hrb_x21 huAddr
      (R := Encaps1LoadedCtx pl ∗ pUninit (sp + 0x10d0#64) 512 ∗
        pSlot uAddr .full (PolyVec128 zeroPoly16) ∗
        pSlot a0Addr .full (PolyVec128 a0) ∗ pSlot a1Addr .full (PolyVec128 a1) ∗
        pSlot a2Addr .full (PolyVec128 a2) ∗ pSlot (sp + 0x30c0#64) .full (PolyVec128 r0) ∗
        pSlot (sp + 0x32c0#64) .full (PolyVec128 r1) ∗
        pSlot (sp + 0x34c0#64) .full (PolyVec128 r2) ∗ R)
      (fun rbh hsp_h hx0_h hx1_h hx2_h hx4_h hx5_h hx7_h hx8_h hx9_h hx10_h hx11_h hx12_h
        hx13_h hx14_h hx16_h hx17_h hx18_h hx19_h hx20_h hx21_h hx24_h hx26_h hx29_h
        hv0_h hv11_h hv23_h => ?_))
      ((AtomSep.sepConj_mono hdup (.refl _)).trans (by direct_perm))
  have hx14_h' := hx14_h.trans hrb_x14; have hx16_h' := hx16_h.trans hrb_x16
  have hx17_h' := hx17_h.trans hrb_x17; have hx18_h' := hx18_h.trans hrb_x18
  have hx24_h' := hx24_h.trans hrb_x24; have hv0_h' := hv0_h.trans hrb_v0
  refine reaches_of_entails
    (step_dot_j_iter (pl := pl) (sp := sp) (rb := rbh) (uAddr := uAddr) (aBase := a0Addr) (rBase := sp + 0x30c0#64)
      (acc := zeroPoly16) (a_ij := a0) (r_j := r0) (j := 0)
      (R := pSlot a1Addr .full (PolyVec128 a1) ∗ pSlot a2Addr .full (PolyVec128 a2) ∗
            pSlot (sp + 0x32c0#64) .full (PolyVec128 r1) ∗
            pSlot (sp + 0x34c0#64) .full (PolyVec128 r2) ∗ R)
      hpl (by decide) hsp_h hsp_al hx7_h hx10_h hx14_h' hx16_h' hx17_h' hx18_h'
      hx20_h hx24_h' hv0_h' (BitVec.add_zero _) (fun rb0 hp0 hx10_0 hx20_0 _ _ => ?_)) (by direct_perm)
  rw [show (if (0 : Nat) = 2 then (0x368 : Nat) else 0x1c) = 0x1c from rfl]
  have hz_add : addPoly zeroPoly16 (mulPoly a0 r0) = mulPoly a0 r0 := by
    rw [addPoly_eq, mulPoly_eq]; exact polyAdd16_zero_left (neonPolyNttMul16_size a0 r0)
  rw [hz_add]
  refine reaches_of_entails
    (step_dot_j_iter (pl := pl) (sp := sp) (rb := rb0) (uAddr := uAddr) (aBase := a1Addr) (rBase := sp + 0x32c0#64)
      (acc := mulPoly a0 r0) (a_ij := a1) (r_j := r1) (j := 1)
      (R := pSlot a0Addr .full (PolyVec128 a0) ∗ pSlot a2Addr .full (PolyVec128 a2) ∗
            pSlot (sp + 0x30c0#64) .full (PolyVec128 r0) ∗
            pSlot (sp + 0x34c0#64) .full (PolyVec128 r2) ∗ R)
      hpl (by decide) (hp0.1.trans hsp_h) hsp_al (hp0.2.2.2.2.2.2.1.trans hx7_h) (hx10_0.trans ha1Addr)
      (hp0.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx14_h') (hp0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx16_h')
      (hp0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx17_h') (hp0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx18_h')
      hx20_0 (hp0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx24_h')
      (hp0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hv0_h')
      (by change (sp + 0x30c0#64) + 0x200#64 = sp + 0x32c0#64; rw [BitVec.add_assoc]; rfl)
      (fun rb1 hp1 hx10_1 hx20_1 _ _ => ?_)) (by direct_perm)
  rw [show (if (1 : Nat) = 2 then (0x368 : Nat) else 0x1c) = 0x1c from rfl]
  have hp01 := hp0.trans hp1
  refine reaches_of_entails
    (step_dot_j_iter (pl := pl) (sp := sp) (rb := rb1) (uAddr := uAddr) (aBase := a2Addr) (rBase := sp + 0x34c0#64)
      (acc := addPoly (mulPoly a0 r0) (mulPoly a1 r1)) (a_ij := a2) (r_j := r2) (j := 2)
      (R := pSlot a0Addr .full (PolyVec128 a0) ∗ pSlot a1Addr .full (PolyVec128 a1) ∗
            pSlot (sp + 0x30c0#64) .full (PolyVec128 r0) ∗
            pSlot (sp + 0x32c0#64) .full (PolyVec128 r1) ∗ R)
      hpl (by decide) (hp01.1.trans hsp_h) hsp_al (hp01.2.2.2.2.2.2.1.trans hx7_h) (hx10_1.trans ha2Addr)
      (hp01.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx14_h') (hp01.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx16_h')
      (hp01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx17_h') (hp01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx18_h')
      hx20_1 (hp01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx24_h')
      (hp01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hv0_h')
      (by change (sp + 0x30c0#64) + 0x400#64 = sp + 0x34c0#64; rw [BitVec.add_assoc]; rfl)
      (fun rb2 hp2 _ _ hv16_2 hv18_2 => ?_)) (by direct_perm)
  rw [show (if (2 : Nat) = 2 then (0x368 : Nat) else 0x1c) = 0x368 from rfl]
  rcases hp01.trans hp2 with ⟨s, x0, x1, x2, x4, x5, x7, x8, x9, x11, x12, x13, x14,
    x16, x17, x18, x19, x21, x24, x26, x29, v0, v11, v23⟩
  obtain ⟨hdot_b, hdot_r⟩ := neonVecDotNtt3_spec ha0_b ha1_b ha2_b
    (polyBounded16_mono (by decide) hr0_b) (polyBounded16_mono (by decide) hr1_b)
    (polyBounded16_mono (by decide) hr2_b) ha0_r ha1_r ha2_r hr0_r hr1_r hr2_r
  rw [hpc_6010_eq pl]
  generalize hdot_def :
    polyAdd16 (polyAdd16 (neonPolyNttMul16 a0 r0) (neonPolyNttMul16 a1 r1)) (neonPolyNttMul16 a2 r2) = dot
    at hdot_b hdot_r
  have hdot_eq : addPoly (addPoly (mulPoly a0 r0) (mulPoly a1 r1)) (mulPoly a2 r2) = dot := by
    rw [addPoly_eq, addPoly_eq, mulPoly_eq, mulPoly_eq, mulPoly_eq, hdot_def]
  rw [hdot_eq]
  refine reaches_of_entails
    (P' := Encaps1LoadedCtx pl ∗ rOwn rb2 ∗ pUninit (sp + 0x10d0#64) 512 ∗
      pSlot uAddr .full (PolyVec128 dot) ∗ pSlot a0Addr .full (PolyVec128 a0) ∗
      pSlot a1Addr .full (PolyVec128 a1) ∗ pSlot a2Addr .full (PolyVec128 a2) ∗
      pSlot (sp + 0x30c0#64) .full (PolyVec128 r0) ∗ pSlot (sp + 0x32c0#64) .full (PolyVec128 r1) ∗
      pSlot (sp + 0x34c0#64) .full (PolyVec128 r2) ∗ R)
    ?_ ((AtomSep.sepConj_elim_right _ _).trans (by direct_perm))
  rw [rOwn_eq, pUninit_eq, pSlot_eq uAddr, pSlot_eq a0Addr, pSlot_eq a1Addr, pSlot_eq a2Addr,
      pSlot_eq (sp + 0x30c0#64), pSlot_eq (sp + 0x32c0#64), pSlot_eq (sp + 0x34c0#64)]
  exact hcont rb2 dot hdot_b hdot_r (s.trans hsp_h) (x0.trans (hx0_h.trans hrb_x0))
      (x1.trans (hx1_h.trans hrb_x1)) (x2.trans (hx2_h.trans hrb_x2))
      (x4.trans (hx4_h.trans hrb_x4)) (x5.trans (hx5_h.trans hrb_x5))
      (x7.trans hx7_h) (x8.trans hx8_h) (x9.trans (hx9_h.trans hrb_x9))
      (x11.trans (hx11_h.trans hrb_x11)) (x12.trans (hx12_h.trans hrb_x12))
      (x13.trans hx13_h) (x14.trans hx14_h') (x16.trans hx16_h') (x17.trans hx17_h')
      (x18.trans hx18_h') (x19.trans hx19_h) (x21.trans hx21_h)
      (x24.trans hx24_h') (x26.trans (hx26_h.trans hrb_x26)) (x29.trans (hx29_h.trans hrb_x29))
      (v0.trans hv0_h') (v11.trans (hv11_h.trans hrb_v11)) hv16_2 hv18_2 (v23.trans (hv23_h.trans hrb_v23))

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1DotProd
