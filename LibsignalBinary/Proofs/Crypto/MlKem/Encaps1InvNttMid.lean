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
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttStep -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1DotProdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttStep -- proof-setup: allow-public-import

/-!
# `encapsulate1_serialized` Phase 4b Layers 1–2 `InvNTT` (`Encaps1InvNttMid`)

Proves the 16-iteration Layer 1 (`+0x6010 .. +0x6084`) and Layer 2 (`+0x6084 .. +0x60e8`)
`InvNTT` loops (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttMid

/-! ## 1. Layer 1 (`+0x6010 .. +0x6084`) & Layer 2 (`+0x6084 .. +0x60e8`) `InvNTT` Loops -/

open Arm64 (leBytes32 leBytes64 leBytes128)
open Arm64.Obj (pageOf)
open Arm64.Process (ProcessOutcome)
open AtomSep (MachineRegs SepProp Reaches regsOwn ptsTo)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (libcrux_ml_kem_cst16_off1b0Atom libcrux_ml_kem_cst16_off1c0Atom)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom zetaAtom Encaps1LoadedCtx dup_ctx_roData vecSlotsFrom polySlots128)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1DotProdBase (bind_regs2)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl simdZip1_2d simdZip2_2d simdIns64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16 neonInvNttStage16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (zetaTableAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane64 pack8x16 pack2x64 dup8x16 PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSshr8h simdTbl16b simdTrn1_4s simdTrn2_4s)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (simdMontMul8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  simdBarrett8h simdBarrett8h_eq_mla invNttLayer2VecPair invNttLayer4VecPair)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase (
  reaches_of_entails p4L1PreBytes p4L1BodyBytes p4L2BodyBytes ctx_p4L1Pre ctx_p4L1Body ctx_p4L2Body
  cst1b0Val cst1c0Val step_ldr_cst1b0 step_ldr_cst1c0 zetaQuad64 zetaPair32 ctx_zeta_d64 ctx_zeta_s32
  simdAdd8h_comm simdTwistedMontVec_eq tbl_cst1b0_eq tbl_cst1c0_eq zip1_2d_eq_pack zip2_2d_eq_pack
  ins64_1_0_eq_pack neonInvNttStage16_size invNttLayer2VecPair_eq_polyVec128 invNttLayer4VecPair_eq_polyVec128)
local macro "frame_refl" : tactic => `(tactic| (sep_cancel; exact AtomSep.Entails.refl _))
/-- Outer/loop-invariant registers preserved across `InvNTT` Layers 1 and 2 (`+0x6010 .. +0x60e8`). -/
@[expose] def L1L2Preserved (rb rb' : MachineRegs) : Prop :=
  rb'.sp = rb.sp ∧ rb'.x0 = rb.x0 ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x4 = rb.x4 ∧ rb'.x5 = rb.x5 ∧
  rb'.x7 = rb.x7 ∧ rb'.x8 = rb.x8 ∧ rb'.x9 = rb.x9 ∧ rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧ rb'.x13 = rb.x13 ∧
  rb'.x14 = rb.x14 ∧ rb'.x16 = rb.x16 ∧ rb'.x17 = rb.x17 ∧ rb'.x18 = rb.x18 ∧ rb'.x19 = rb.x19 ∧
  rb'.x21 = rb.x21 ∧ rb'.x24 = rb.x24 ∧ rb'.x26 = rb.x26 ∧ rb'.x29 = rb.x29 ∧ rb'.simd.v0 = rb.simd.v0 ∧
  rb'.simd.v11 = rb.simd.v11 ∧ rb'.simd.v16 = rb.simd.v16 ∧ rb'.simd.v18 = rb.simd.v18 ∧ rb'.simd.v23 = rb.simd.v23
theorem L1L2Preserved.refl (rb : MachineRegs) : L1L2Preserved rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem L1L2Preserved.trans {a b c : MachineRegs} (h1 : L1L2Preserved a b) (h2 : L1L2Preserved b c) : L1L2Preserved a c := by
  rcases h1 with ⟨s, x0, x1, x2, x4, x5, x7, x8, x9, x11, x12, x13, x14, x16, x17, x18, x19, x21, x24, x26, x29, v0, v11, v16, v18, v23⟩
  rcases h2 with ⟨s', x0', x1', x2', x4', x5', x7', x8', x9', x11', x12', x13', x14', x16', x17', x18', x19', x21', x24', x26', x29', v0', v11', v16', v18', v23'⟩
  exact ⟨s'.trans s, x0'.trans x0, x1'.trans x1, x2'.trans x2, x4'.trans x4, x5'.trans x5, x7'.trans x7,
    x8'.trans x8, x9'.trans x9, x11'.trans x11, x12'.trans x12, x13'.trans x13, x14'.trans x14, x16'.trans x16,
    x17'.trans x17, x18'.trans x18, x19'.trans x19, x21'.trans x21, x24'.trans x24, x26'.trans x26, x29'.trans x29,
    v0'.trans v0, v11'.trans v11, v16'.trans v16, v18'.trans v18, v23'.trans v23⟩

private def hwL1Out (vLo vHi : BitVec 128) (m : Nat) : BitVec 128 × BitVec 128 :=
  let zTbl := simdTbl16b ((zetaQuad64 m).zeroExtend 128) cst1b0Val
  let (a, b) := (simdTrn1_4s vLo vHi, simdTrn2_4s vLo vHi)
  let (sum, diff) := (simdAdd8h b a, simdSub8h b a)
  let aBar := simdMla8h sum
    (simdSshr8h (simdAdd8h (simdSqdmulh8h sum (dup8x16 20159#16)) (dup8x16 1024#16)) 11) (dup8x16 0xf2ff#16)
  let bMont := simdSub8h (simdSshr8h (simdSqdmulh8h diff zTbl) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h diff (simdMul8h zTbl (dup8x16 0xf301#16))) (dup8x16 0xd01#16)) 1)
  (simdTrn1_4s aBar bMont, simdTrn2_4s aBar bMont)

private theorem hwL1Out_eq (vLo vHi : BitVec 128) {m : Nat} (hm : m < 16) :
    hwL1Out vLo vHi m = invNttLayer2VecPair vLo vHi (127 - 4 * m) := by
  unfold hwL1Out zetaQuad64 invNttLayer2VecPair; dsimp only
  rw [simdAdd8h_comm (simdTrn2_4s vLo vHi) (simdTrn1_4s vLo vHi),
      simdBarrett8h_eq_mla, simdTwistedMontVec_eq, tbl_cst1b0_eq,
      show 127 - 4 * m - 2 = 125 - 4 * m by omega, show 127 - 4 * m - 1 = 126 - 4 * m by omega,
      show 127 - 4 * m - 3 = 124 - 4 * m by omega]

private def hwL2Out (vLo vHi : BitVec 128) (m : Nat) : BitVec 128 × BitVec 128 :=
  let zTbl := simdTbl16b ((zetaPair32 m).zeroExtend 128) cst1c0Val
  let (a, b) := (simdZip1_2d vLo vHi, simdZip2_2d vLo vHi)
  let (sum, diff) := (simdAdd8h b a, simdSub8h b a)
  let bMont := simdSub8h (simdSshr8h (simdSqdmulh8h diff zTbl) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h diff (simdMul8h zTbl (dup8x16 0xf301#16))) (dup8x16 0xd01#16)) 1)
  (simdIns64 sum 1 (lane64 bMont 0), simdZip2_2d sum bMont)

private theorem hwL2Out_eq (vLo vHi : BitVec 128) {m : Nat} (hm : m < 16) :
    hwL2Out vLo vHi m = invNttLayer4VecPair vLo vHi (63 - 2 * m) := by
  unfold hwL2Out zetaPair32 invNttLayer4VecPair; dsimp only
  rw [simdAdd8h_comm (simdZip2_2d vLo vHi) (simdZip1_2d vLo vHi),
      simdTwistedMontVec_eq, tbl_cst1c0_eq, ins64_1_0_eq_pack,
      zip1_2d_eq_pack, zip2_2d_eq_pack, zip2_2d_eq_pack, show 63 - 2 * m - 1 = 62 - 2 * m by omega]

private theorem l1_x15_sub {m : Nat} (hm : m < 16) :
    BitVec.ofNat 64 (248 - 8 * m) - 8#64 = BitVec.ofNat 64 (248 - 8 * (m + 1)) := by revert m hm; decide
private theorem l1_b_ne_lt15 {m : Nat} (hm : m < 16) (hm15 : m ≠ 15) :
    (BitVec.ofNat 64 (248 - 8 * (m + 1)) != 120#64) = true := by revert m hm hm15; decide
private theorem l2_x15_sub {m : Nat} (hm : m < 16) :
    BitVec.ofNat 64 (124 - 4 * m) - 4#64 = BitVec.ofNat 64 (124 - 4 * (m + 1)) := by revert m hm; decide
private theorem l2_b_ne_lt15 {m : Nat} (hm : m < 16) (hm15 : m ≠ 15) :
    (BitVec.ofNat 64 (124 - 4 * (m + 1)) != 60#64) = true := by revert m hm hm15; decide

private theorem step_l1_setup {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : ∀ rb1 : MachineRegs, L1L2Preserved rb rb1 → rb1.x10 = rb.x9 → rb1.x15 = 248#64 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x6018#64) (Encaps1LoadedCtx pl ∗ regsOwn rb1 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x6010#64) (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  have hdup : Encaps1LoadedCtx pl ∗ regsOwn rb ∗ R ⊢
      CodeAtomLoaded (subAtom 10 p4L1PreBytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6010#64)) ∗
        regsOwn rb ∗ Encaps1LoadedCtx pl ∗ R :=
    (AtomSep.sepConj_mono (dup_ctx_roData (ctx_p4L1Pre pl)) (.refl _)).trans (by sep_perm)
  refine Reaches.mono_pre hdup ?_
  cases rb; rename_i simd_i; cases simd_i
  rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x6010#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6010#64)).atomAddr (subAtom 10 p4L1PreBytes).id from rfl]
  invntt_chunk_steps (latch := false) to 0x08
  rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6010#64)).atomAddr (subAtom 10 p4L1PreBytes).id + 0x08#64 =
    pl.atomAddr encapsulate1SerializedAtom.id + 0x6018#64 by
      change (pl.atomAddr encapsulate1SerializedAtom.id + 0x6010#64) + 0x08#64 = _; rw [BitVec.add_assoc]; rfl]
  apply bind_regs2; intro rb1 hrb1
  exact Reaches.mono_pre ((AtomSep.sepConj_elim_right _ _).trans (by sep_perm))
    (hcont rb1 (by subst hrb1; dsimp only [L1L2Preserved]; (repeat refine ⟨rfl, ?_⟩); rfl) (by subst hrb1; rfl) (by subst hrb1; rfl))

private theorem step_ldr_zeta_d64 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {m : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hm : m < 16) (hx26 : rb.x26 = pl.atomAddr zetaAtom.id) (hx15 : rb.x15 = BitVec.ofNat 64 (248 - 8 * m))
    (hcont : Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x601c#64)
      (Encaps1LoadedCtx pl ∗ regsOwn (rb.writeVReg128 1#5 ((zetaQuad64 m).zeroExtend 128)) ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x6018#64) (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  have hdup : Encaps1LoadedCtx pl ∗ regsOwn rb ∗ R ⊢
      CodeAtomLoaded (subAtom 10 p4L1PreBytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6010#64)) ∗
      regsOwn rb ∗ ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (248 - 8 * m)) .discarded (leBytes64 (zetaQuad64 m)) ∗
      Encaps1LoadedCtx pl ∗ R := by
    have hctx : Encaps1LoadedCtx pl ⊢ Encaps1LoadedCtx pl ∗
        CodeAtomLoaded (subAtom 10 p4L1PreBytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6010#64)) ∗
        ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (248 - 8 * m)) .discarded (leBytes64 (zetaQuad64 m)) :=
      (dup_ctx_roData (ctx_p4L1Pre pl)).trans <| (AtomSep.sepConj_mono (dup_ctx_roData (ctx_zeta_d64 pl hm)) (.refl _)).trans (by sep_perm)
    exact (AtomSep.sepConj_mono hctx (.refl _)).trans (by sep_perm)
  refine Reaches.mono_pre hdup ?_
  cases rb; rename_i simd_i; cases simd_i; dsimp only at hx26 hx15; subst hx26 hx15
  rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x6018#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6010#64)).atomAddr (subAtom 10 p4L1PreBytes).id + 0x08#64 by
      change _ = (pl.atomAddr encapsulate1SerializedAtom.id + 0x6010#64) + 0x08#64; rw [BitVec.add_assoc]; rfl]
  sym_step
  rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6010#64)).atomAddr (subAtom 10 p4L1PreBytes).id + 0x0c#64 =
    pl.atomAddr encapsulate1SerializedAtom.id + 0x601c#64 by
      change (pl.atomAddr encapsulate1SerializedAtom.id + 0x6010#64) + 0x0c#64 = _; rw [BitVec.add_assoc]; rfl]
  exact Reaches.mono_pre (by sep_cancel) hcont

private theorem step_l1_body {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {slotAddr : BitVec 64} {rb : MachineRegs}
    {vLo vHi : BitVec 128} {m : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hm : m < 16) (hx1 : rb.x1 = 0x4ebf#64) (hx10 : rb.x10 = slotAddr + 0x10#64)
    (hx15 : rb.x15 = BitVec.ofNat 64 (248 - 8 * m))
    (hv1 : rb.simd.v1 = (zetaQuad64 m).zeroExtend 128) (hv3 : rb.simd.v3 = cst1b0Val)
    (hv11 : rb.simd.v11 = dup8x16 1024#16) (hv16 : rb.simd.v16 = dup8x16 0xd01#16)
    (hv18 : rb.simd.v18 = dup8x16 0xf301#16) (hv23 : rb.simd.v23 = dup8x16 0xf2ff#16)
    (hcont : ∀ rb1 : MachineRegs, L1L2Preserved rb rb1 → rb1.x10 = slotAddr + 0x30#64 →
      rb1.x15 = BitVec.ofNat 64 (248 - 8 * (m + 1)) → rb1.simd.v17 = dup8x16 20159#16 →
      let (out0, out1) := invNttLayer2VecPair vLo vHi (127 - 4 * m)
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + (if m = 15 then 0x6084#64 else 0x6018#64))
        (Encaps1LoadedCtx pl ∗ regsOwn rb1 ∗
          ptsTo slotAddr .full (leBytes128 out0) ∗ ptsTo (slotAddr + 16#64) .full (leBytes128 out1) ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x6020#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo slotAddr .full (leBytes128 vLo) ∗ ptsTo (slotAddr + 16#64) .full (leBytes128 vHi) ∗ R) post := by
  rw [show ptsTo slotAddr .full (leBytes128 vLo) = ptsTo (slotAddr + 0#64) .full (leBytes128 vLo) by rw [BitVec.add_zero]]
  have hdup : Encaps1LoadedCtx pl ∗ regsOwn rb ∗ ptsTo (slotAddr + 0#64) .full (leBytes128 vLo) ∗
      ptsTo (slotAddr + 16#64) .full (leBytes128 vHi) ∗ R ⊢
      CodeAtomLoaded (subAtom 11 p4L1BodyBytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6020#64)) ∗
        regsOwn rb ∗ ptsTo (slotAddr + 0#64) .full (leBytes128 vLo) ∗
        ptsTo (slotAddr + 16#64) .full (leBytes128 vHi) ∗ Encaps1LoadedCtx pl ∗ R :=
    (AtomSep.sepConj_mono (dup_ctx_roData (ctx_p4L1Body pl)) (.refl _)).trans (by sep_perm)
  refine Reaches.mono_pre hdup ?_
  cases rb; rename_i simd_i; cases simd_i
  dsimp only at hx1 hx10 hx15 hv1 hv3 hv11 hv16 hv18 hv23; subst hx1 hx10 hx15 hv1 hv3 hv11 hv16 hv18 hv23
  rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x6020#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6020#64)).atomAddr (subAtom 11 p4L1BodyBytes).id from rfl]
  invntt_chunk_steps (latch := false) to 0x60
  have hx15_sub := l1_x15_sub hm
  have hx10_add : (slotAddr + 0x10#64) + 0x20#64 = slotAddr + 0x30#64 := by rw [BitVec.add_assoc]; rfl
  change Reaches _ _ (_ ∗ _ ∗ ptsTo (slotAddr + 0#64) .full (leBytes128 (hwL1Out vLo vHi m).1) ∗
    ptsTo (slotAddr + 16#64) .full (leBytes128 (hwL1Out vLo vHi m).2) ∗ _) post
  rw [hwL1Out_eq vLo vHi hm, BitVec.add_zero slotAddr]
  sym_branch hbr <;> change (BitVec.ofNat 64 (248 - 8 * m) - 8#64 != 120#64) = _ at hbr
  · by_cases hm15 : m = 15
    · subst hm15; exfalso; exact absurd hbr (by decide)
    · simp only [hm15, ↓reduceIte] at hcont
      rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6020#64)).atomAddr (subAtom 11 p4L1BodyBytes).id - 0x08#64 =
        pl.atomAddr encapsulate1SerializedAtom.id + 0x6018#64 by
          change (pl.atomAddr encapsulate1SerializedAtom.id + 0x6020#64) - 0x08#64 = _; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
      apply bind_regs2; intro rb1 hrb1
      exact Reaches.mono_pre ((AtomSep.sepConj_elim_right _ _).trans (by sep_perm))
        (hcont rb1 (by subst hrb1; dsimp only [L1L2Preserved]; (repeat refine ⟨rfl, ?_⟩); rfl) (by subst hrb1; exact hx10_add) (by subst hrb1; exact hx15_sub) (by subst hrb1; rfl))
  · by_cases hm15 : m = 15
    · subst hm15; simp only [↓reduceIte] at hcont
      rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6020#64)).atomAddr (subAtom 11 p4L1BodyBytes).id + 0x64#64 =
        pl.atomAddr encapsulate1SerializedAtom.id + 0x6084#64 by
          change (pl.atomAddr encapsulate1SerializedAtom.id + 0x6020#64) + 0x64#64 = _; rw [BitVec.add_assoc]; rfl]
      apply bind_regs2; intro rb1 hrb1
      exact Reaches.mono_pre ((AtomSep.sepConj_elim_right _ _).trans (by sep_perm))
        (hcont rb1 (by subst hrb1; dsimp only [L1L2Preserved]; (repeat refine ⟨rfl, ?_⟩); rfl) (by subst hrb1; exact hx10_add) (by subst hrb1; exact hx15_sub) (by subst hrb1; rfl))
    · exfalso; rw [hx15_sub, l1_b_ne_lt15 hm hm15] at hbr; cases hbr

private theorem step_l1_loop {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {uAddr : BitVec 64} {dot : Poly16} (hdot : dot.size = 256) (rem : Nat) :
    ∀ {m : Nat} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
      m + rem = 16 → rb.x0 = pageOf (pl.atomAddr libcrux_ml_kem_cst16_off1b0Atom.id) → rb.x1 = 0x4ebf#64 →
      rb.x10 = (uAddr + BitVec.ofNat 64 (32 * m)) + 0x10#64 → rb.x15 = BitVec.ofNat 64 (248 - 8 * m) →
      rb.x26 = pl.atomAddr zetaAtom.id → rb.simd.v11 = dup8x16 1024#16 → rb.simd.v16 = dup8x16 0xd01#16 →
      rb.simd.v18 = dup8x16 0xf301#16 → rb.simd.v23 = dup8x16 0xf2ff#16 → (m > 0 → rb.simd.v17 = dup8x16 20159#16) →
      (∀ rb' : MachineRegs, L1L2Preserved rb rb' → rb'.simd.v17 = dup8x16 20159#16 →
        Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x6084#64)
          (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗
            vecSlotsFrom uAddr .full (PolyVec128 (neonInvNttStage16 2 127 true dot).1) (32 * m) (2 * m) (2 * rem) ∗ R) post) →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + (if m = 16 then 0x6084#64 else 0x6018#64))
        (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ vecSlotsFrom uAddr .full (PolyVec128 dot) (32 * m) (2 * m) (2 * rem) ∗ R) post := by
  induction rem with
  | zero =>
    intro m rb R post hm _ _ _ _ _ _ _ _ _ hv17 hcont
    have hm16 : m = 16 := by omega
    subst hm16; simp only [↓reduceIte, vecSlotsFrom]
    exact hcont rb (L1L2Preserved.refl rb) (hv17 (by decide))
  | succ rem' ih =>
    intro m rb R post hm hx0 hx1 hx10 hx15 hx26 hv11 hv16 hv18 hv23 _ hcont
    have hm_lt : m < 16 := by omega
    have hm_ne16 : m ≠ 16 := by omega
    have hmul2 : 2 * (rem' + 1) = 2 * rem' + 1 + 1 := by omega
    have h32 : 32 * m + 16 + 16 = 32 * (m + 1) := by omega
    have hk2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    have hmod0 : (⟨(2 * m) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * m, by omega⟩ := by ext; exact Nat.mod_eq_of_lt (by omega)
    have hmod1 : (⟨(2 * m + 1) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * m + 1, by omega⟩ := by ext; exact Nat.mod_eq_of_lt (by omega)
    simp only [hm_ne16, ↓reduceIte, hmul2, vecSlotsFrom, hmod0, hmod1, h32, hk2]
    refine reaches_of_entails (step_ldr_zeta_d64 (rb := rb) hm_lt hx26 hx15 ?_) (by frame_refl)
    refine reaches_of_entails (step_ldr_cst1b0 (rb := rb.writeVReg128 1#5 ((zetaQuad64 m).zeroExtend 128)) hx0 ?_) (by frame_refl)
    have hsl1 : uAddr + BitVec.ofNat 64 (32 * m + 16) = (uAddr + BitVec.ofNat 64 (32 * m)) + 16#64 := by bv_omega
    rw [hsl1]
    refine reaches_of_entails
      (step_l1_body (rb := (rb.writeVReg128 1#5 ((zetaQuad64 m).zeroExtend 128)).writeVReg128 3#5 cst1b0Val)
        (slotAddr := uAddr + BitVec.ofNat 64 (32 * m))
        (vLo := PolyVec128 dot ⟨2 * m, by omega⟩) (vHi := PolyVec128 dot ⟨2 * m + 1, by omega⟩)
        hm_lt hx1 hx10 hx15 rfl rfl hv11 hv16 hv18 hv23 (fun rb1 hp1 hx10_1 hx15_1 hv17_1 => ?_)) (by frame_refl)
    have hp1' : L1L2Preserved rb rb1 := (L1L2Preserved.refl rb).trans hp1
    change Reaches _ _ (Encaps1LoadedCtx pl ∗ regsOwn rb1 ∗
      ptsTo _ .full (leBytes128 (invNttLayer2VecPair _ _ _).1) ∗ ptsTo _ .full (leBytes128 (invNttLayer2VecPair _ _ _).2) ∗ _) post
    rw [invNttLayer2VecPair_eq_polyVec128 hdot hm_lt, ← hsl1]
    have hoff_eq : (if m = 15 then (0x6084#64 : BitVec 64) else 0x6018#64) = if m + 1 = 16 then 0x6084#64 else 0x6018#64 := by
      by_cases h15 : m = 15 <;> simp [h15, show (m + 1 = 16) ↔ m = 15 by omega]
    rw [hoff_eq]
    have hx10_next : (uAddr + BitVec.ofNat 64 (32 * m)) + 0x30#64 = (uAddr + BitVec.ofNat 64 (32 * (m + 1))) + 0x10#64 := by bv_omega
    refine reaches_of_entails
      (ih (m := m + 1) (rb := rb1) (by omega)
        (hp1'.2.1.trans hx0) (hp1'.2.2.1.trans hx1) (hx10_1.trans hx10_next) hx15_1
        (hp1'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx26)
        (hp1'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hv11)
        (hp1'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hv16)
        (hp1'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hv18)
        (hp1'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hv23)
        (fun _ => hv17_1) (fun rb' hp2 hv17' => ?_)) (by frame_refl)
    refine Reaches.mono_pre ?_ (hcont rb' (hp1'.trans hp2) hv17')
    simp only [hmul2, vecSlotsFrom, hmod0, hmod1, h32, hk2]; sep_cancel

private theorem step_l2_setup {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : ∀ rb1 : MachineRegs, L1L2Preserved rb rb1 → rb1.simd.v17 = rb.simd.v17 → rb1.x10 = rb.x9 → rb1.x15 = 124#64 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x608c#64) (Encaps1LoadedCtx pl ∗ regsOwn rb1 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x6084#64) (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  have hdup : Encaps1LoadedCtx pl ∗ regsOwn rb ∗ R ⊢
      CodeAtomLoaded (subAtom 11 p4L1BodyBytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6020#64)) ∗
        regsOwn rb ∗ Encaps1LoadedCtx pl ∗ R :=
    (AtomSep.sepConj_mono (dup_ctx_roData (ctx_p4L1Body pl)) (.refl _)).trans (by sep_perm)
  refine Reaches.mono_pre hdup ?_
  cases rb; rename_i simd_i; cases simd_i
  rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x6084#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6020#64)).atomAddr (subAtom 11 p4L1BodyBytes).id + 0x64#64 by
      change _ = (pl.atomAddr encapsulate1SerializedAtom.id + 0x6020#64) + 0x64#64; rw [BitVec.add_assoc]; rfl]
  invntt_chunk_steps (latch := false) to 0x6c
  rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6020#64)).atomAddr (subAtom 11 p4L1BodyBytes).id + 0x6c#64 =
    pl.atomAddr encapsulate1SerializedAtom.id + 0x608c#64 by
      change (pl.atomAddr encapsulate1SerializedAtom.id + 0x6020#64) + 0x6c#64 = _; rw [BitVec.add_assoc]; rfl]
  apply bind_regs2; intro rb1 hrb1
  exact Reaches.mono_pre ((AtomSep.sepConj_elim_right _ _).trans (by sep_perm))
    (hcont rb1 (by subst hrb1; dsimp only [L1L2Preserved]; (repeat refine ⟨rfl, ?_⟩); rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl))

private theorem step_ldr_zeta_s32 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {m : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hm : m < 16) (hx26 : rb.x26 = pl.atomAddr zetaAtom.id) (hx15 : rb.x15 = BitVec.ofNat 64 (124 - 4 * m))
    (hcont : Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x6090#64)
      (Encaps1LoadedCtx pl ∗ regsOwn (rb.writeVReg128 1#5 ((zetaPair32 m).zeroExtend 128)) ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x608c#64) (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  have hdup : Encaps1LoadedCtx pl ∗ regsOwn rb ∗ R ⊢
      CodeAtomLoaded (subAtom 11 p4L1BodyBytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6020#64)) ∗
      regsOwn rb ∗ ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (124 - 4 * m)) .discarded (leBytes32 (zetaPair32 m)) ∗
      Encaps1LoadedCtx pl ∗ R := by
    have hctx : Encaps1LoadedCtx pl ⊢ Encaps1LoadedCtx pl ∗
        CodeAtomLoaded (subAtom 11 p4L1BodyBytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6020#64)) ∗
        ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (124 - 4 * m)) .discarded (leBytes32 (zetaPair32 m)) :=
      (dup_ctx_roData (ctx_p4L1Body pl)).trans <| (AtomSep.sepConj_mono (dup_ctx_roData (ctx_zeta_s32 pl hm)) (.refl _)).trans (by sep_perm)
    exact (AtomSep.sepConj_mono hctx (.refl _)).trans (by sep_perm)
  refine Reaches.mono_pre hdup ?_
  cases rb; rename_i simd_i; cases simd_i; dsimp only at hx26 hx15; subst hx26 hx15
  rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x608c#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6020#64)).atomAddr (subAtom 11 p4L1BodyBytes).id + 0x6c#64 by
      change _ = (pl.atomAddr encapsulate1SerializedAtom.id + 0x6020#64) + 0x6c#64; rw [BitVec.add_assoc]; rfl]
  sym_step
  rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6020#64)).atomAddr (subAtom 11 p4L1BodyBytes).id + 0x70#64 =
    pl.atomAddr encapsulate1SerializedAtom.id + 0x6090#64 by
      change (pl.atomAddr encapsulate1SerializedAtom.id + 0x6020#64) + 0x70#64 = _; rw [BitVec.add_assoc]; rfl]
  exact Reaches.mono_pre (by sep_cancel) hcont

private theorem step_l2_body {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {slotAddr : BitVec 64} {rb : MachineRegs}
    {vLo vHi : BitVec 128} {m : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hm : m < 16) (hx10 : rb.x10 = slotAddr + 0x10#64) (hx15 : rb.x15 = BitVec.ofNat 64 (124 - 4 * m))
    (hv1 : rb.simd.v1 = (zetaPair32 m).zeroExtend 128) (hv3 : rb.simd.v3 = cst1c0Val)
    (hv16 : rb.simd.v16 = dup8x16 0xd01#16) (hv18 : rb.simd.v18 = dup8x16 0xf301#16)
    (hcont : ∀ rb1 : MachineRegs, L1L2Preserved rb rb1 → rb1.simd.v17 = rb.simd.v17 → rb1.x10 = slotAddr + 0x30#64 →
      rb1.x15 = BitVec.ofNat 64 (124 - 4 * (m + 1)) →
      let (out0, out1) := invNttLayer4VecPair vLo vHi (63 - 2 * m)
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + (if m = 15 then 0x60e8#64 else 0x608c#64))
        (Encaps1LoadedCtx pl ∗ regsOwn rb1 ∗
          ptsTo slotAddr .full (leBytes128 out0) ∗ ptsTo (slotAddr + 16#64) .full (leBytes128 out1) ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x6094#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo slotAddr .full (leBytes128 vLo) ∗ ptsTo (slotAddr + 16#64) .full (leBytes128 vHi) ∗ R) post := by
  rw [show ptsTo slotAddr .full (leBytes128 vLo) = ptsTo (slotAddr + 0#64) .full (leBytes128 vLo) by rw [BitVec.add_zero]]
  have hdup : Encaps1LoadedCtx pl ∗ regsOwn rb ∗ ptsTo (slotAddr + 0#64) .full (leBytes128 vLo) ∗
      ptsTo (slotAddr + 16#64) .full (leBytes128 vHi) ∗ R ⊢
      CodeAtomLoaded (subAtom 12 p4L2BodyBytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6094#64)) ∗
        regsOwn rb ∗ ptsTo (slotAddr + 0#64) .full (leBytes128 vLo) ∗
        ptsTo (slotAddr + 16#64) .full (leBytes128 vHi) ∗ Encaps1LoadedCtx pl ∗ R :=
    (AtomSep.sepConj_mono (dup_ctx_roData (ctx_p4L2Body pl)) (.refl _)).trans (by sep_perm)
  refine Reaches.mono_pre hdup ?_
  cases rb; rename_i simd_i; cases simd_i
  dsimp only at hx10 hx15 hv1 hv3 hv16 hv18; subst hx10 hx15 hv1 hv3 hv16 hv18
  rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x6094#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6094#64)).atomAddr (subAtom 12 p4L2BodyBytes).id from rfl]
  invntt_chunk_steps (latch := false) to 0x50
  have hx15_sub := l2_x15_sub hm
  have hx10_add : (slotAddr + 0x10#64) + 0x20#64 = slotAddr + 0x30#64 := by rw [BitVec.add_assoc]; rfl
  change Reaches _ _ (_ ∗ _ ∗ ptsTo (slotAddr + 0#64) .full (leBytes128 (hwL2Out vLo vHi m).1) ∗
    ptsTo (slotAddr + 16#64) .full (leBytes128 (hwL2Out vLo vHi m).2) ∗ _) post
  rw [hwL2Out_eq vLo vHi hm, BitVec.add_zero slotAddr]
  sym_branch hbr <;> change (BitVec.ofNat 64 (124 - 4 * m) - 4#64 != 60#64) = _ at hbr
  · by_cases hm15 : m = 15
    · subst hm15; exfalso; exact absurd hbr (by decide)
    · simp only [hm15, ↓reduceIte] at hcont
      rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6094#64)).atomAddr (subAtom 12 p4L2BodyBytes).id - 0x08#64 =
        pl.atomAddr encapsulate1SerializedAtom.id + 0x608c#64 by
          change (pl.atomAddr encapsulate1SerializedAtom.id + 0x6094#64) - 0x08#64 = _; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
      apply bind_regs2; intro rb1 hrb1
      exact Reaches.mono_pre ((AtomSep.sepConj_elim_right _ _).trans (by sep_perm))
        (hcont rb1 (by subst hrb1; dsimp only [L1L2Preserved]; (repeat refine ⟨rfl, ?_⟩); rfl) (by subst hrb1; rfl) (by subst hrb1; exact hx10_add) (by subst hrb1; exact hx15_sub))
  · by_cases hm15 : m = 15
    · subst hm15; simp only [↓reduceIte] at hcont
      rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6094#64)).atomAddr (subAtom 12 p4L2BodyBytes).id + 0x54#64 =
        pl.atomAddr encapsulate1SerializedAtom.id + 0x60e8#64 by
          change (pl.atomAddr encapsulate1SerializedAtom.id + 0x6094#64) + 0x54#64 = _; rw [BitVec.add_assoc]; rfl]
      apply bind_regs2; intro rb1 hrb1
      exact Reaches.mono_pre ((AtomSep.sepConj_elim_right _ _).trans (by sep_perm))
        (hcont rb1 (by subst hrb1; dsimp only [L1L2Preserved]; (repeat refine ⟨rfl, ?_⟩); rfl) (by subst hrb1; rfl) (by subst hrb1; exact hx10_add) (by subst hrb1; exact hx15_sub))
    · exfalso; rw [hx15_sub, l2_b_ne_lt15 hm hm15] at hbr; cases hbr

private theorem step_l2_loop {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {uAddr : BitVec 64} {p1 : Poly16} (hp1 : p1.size = 256) (rem : Nat) :
    ∀ {m : Nat} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
      m + rem = 16 → rb.x2 = pageOf (pl.atomAddr libcrux_ml_kem_cst16_off1c0Atom.id) →
      rb.x10 = (uAddr + BitVec.ofNat 64 (32 * m)) + 0x10#64 → rb.x15 = BitVec.ofNat 64 (124 - 4 * m) →
      rb.x26 = pl.atomAddr zetaAtom.id → rb.simd.v16 = dup8x16 0xd01#16 → rb.simd.v18 = dup8x16 0xf301#16 →
      (∀ rb' : MachineRegs, L1L2Preserved rb rb' → rb'.simd.v17 = rb.simd.v17 →
        Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x60e8#64)
          (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗
            vecSlotsFrom uAddr .full (PolyVec128 (neonInvNttStage16 4 63 false p1).1) (32 * m) (2 * m) (2 * rem) ∗ R) post) →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + (if m = 16 then 0x60e8#64 else 0x608c#64))
        (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ vecSlotsFrom uAddr .full (PolyVec128 p1) (32 * m) (2 * m) (2 * rem) ∗ R) post := by
  induction rem with
  | zero =>
    intro m rb R post hm _ _ _ _ _ _ hcont
    have hm16 : m = 16 := by omega
    subst hm16; simp only [↓reduceIte, vecSlotsFrom]
    exact hcont rb (L1L2Preserved.refl rb) rfl
  | succ rem' ih =>
    intro m rb R post hm hx2 hx10 hx15 hx26 hv16 hv18 hcont
    have hm_lt : m < 16 := by omega
    have hm_ne16 : m ≠ 16 := by omega
    have hmul2 : 2 * (rem' + 1) = 2 * rem' + 1 + 1 := by omega
    have h32 : 32 * m + 16 + 16 = 32 * (m + 1) := by omega
    have hk2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    have hmod0 : (⟨(2 * m) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * m, by omega⟩ := by ext; exact Nat.mod_eq_of_lt (by omega)
    have hmod1 : (⟨(2 * m + 1) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * m + 1, by omega⟩ := by ext; exact Nat.mod_eq_of_lt (by omega)
    simp only [hm_ne16, ↓reduceIte, hmul2, vecSlotsFrom, hmod0, hmod1, h32, hk2]
    refine reaches_of_entails (step_ldr_zeta_s32 (rb := rb) hm_lt hx26 hx15 ?_) (by frame_refl)
    refine reaches_of_entails (step_ldr_cst1c0 (rb := rb.writeVReg128 1#5 ((zetaPair32 m).zeroExtend 128)) hx2 ?_) (by frame_refl)
    have hsl1 : uAddr + BitVec.ofNat 64 (32 * m + 16) = (uAddr + BitVec.ofNat 64 (32 * m)) + 16#64 := by bv_omega
    rw [hsl1]
    refine reaches_of_entails
      (step_l2_body (rb := (rb.writeVReg128 1#5 ((zetaPair32 m).zeroExtend 128)).writeVReg128 3#5 cst1c0Val)
        (slotAddr := uAddr + BitVec.ofNat 64 (32 * m))
        (vLo := PolyVec128 p1 ⟨2 * m, by omega⟩) (vHi := PolyVec128 p1 ⟨2 * m + 1, by omega⟩)
        hm_lt hx10 hx15 rfl rfl hv16 hv18 (fun rb1 hpr1 hv17_1 hx10_1 hx15_1 => ?_)) (by frame_refl)
    have hpr1' : L1L2Preserved rb rb1 := (L1L2Preserved.refl rb).trans hpr1
    change Reaches _ _ (Encaps1LoadedCtx pl ∗ regsOwn rb1 ∗
      ptsTo _ .full (leBytes128 (invNttLayer4VecPair _ _ _).1) ∗ ptsTo _ .full (leBytes128 (invNttLayer4VecPair _ _ _).2) ∗ _) post
    rw [invNttLayer4VecPair_eq_polyVec128 hp1 hm_lt, ← hsl1]
    have hoff_eq : (if m = 15 then (0x60e8#64 : BitVec 64) else 0x608c#64) = if m + 1 = 16 then 0x60e8#64 else 0x608c#64 := by
      by_cases h15 : m = 15 <;> simp [h15, show (m + 1 = 16) ↔ m = 15 by omega]
    rw [hoff_eq]
    have hx10_next : (uAddr + BitVec.ofNat 64 (32 * m)) + 0x30#64 = (uAddr + BitVec.ofNat 64 (32 * (m + 1))) + 0x10#64 := by bv_omega
    refine reaches_of_entails
      (ih (m := m + 1) (rb := rb1) (by omega)
        (hpr1'.2.2.2.1.trans hx2) (hx10_1.trans hx10_next) hx15_1
        (hpr1'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx26)
        (hpr1'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hv16)
        (hpr1'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hv18)
        (fun rb' hpr2 hv17' => ?_)) (by frame_refl)
    refine Reaches.mono_pre ?_ (hcont rb' (hpr1'.trans hpr2) (hv17'.trans hv17_1))
    simp only [hmul2, vecSlotsFrom, hmod0, hmod1, h32, hk2]; sep_cancel

/-- Composed 16-iteration NEON `InvNTT` Layers 1 and 2 (`+0x6010 .. +0x60e8`). -/
theorem step_p4_invntt_l1_l2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {uAddr : BitVec 64} {rb : MachineRegs} {dot : Poly16}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hdot : dot.size = 256) (hx0 : rb.x0 = pageOf (pl.atomAddr libcrux_ml_kem_cst16_off1b0Atom.id))
    (hx1 : rb.x1 = 0x4ebf#64) (hx2 : rb.x2 = pageOf (pl.atomAddr libcrux_ml_kem_cst16_off1c0Atom.id))
    (hx9 : rb.x9 = uAddr + 0x10#64) (hx26 : rb.x26 = pl.atomAddr zetaAtom.id)
    (hv11 : rb.simd.v11 = dup8x16 1024#16) (hv16 : rb.simd.v16 = dup8x16 0xd01#16)
    (hv18 : rb.simd.v18 = dup8x16 0xf301#16) (hv23 : rb.simd.v23 = dup8x16 0xf2ff#16)
    (hcont : ∀ rb' : MachineRegs, L1L2Preserved rb rb' → rb'.simd.v17 = dup8x16 20159#16 →
      let p1 := (neonInvNttStage16 2 127 true dot).1; let p2 := (neonInvNttStage16 4 63 false p1).1
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x60e8#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ polySlots128 uAddr .full (PolyVec128 p2) ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x6010#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ polySlots128 uAddr .full (PolyVec128 dot) ∗ R) post := by
  have hp1_sz : (neonInvNttStage16 2 127 true dot).1.size = 256 :=
    neonInvNttStage16_size 2 127 true hdot (by decide) ⟨64, rfl⟩
  change Reaches _ _ (Encaps1LoadedCtx pl ∗ regsOwn rb ∗
    vecSlotsFrom uAddr .full (PolyVec128 dot) (32 * 0) (2 * 0) (2 * 16) ∗ R) post
  refine reaches_of_entails (step_l1_setup (fun rb0 hp0 hx10_0 hx15_0 => ?_)) (by frame_refl)
  have hx10_init0 : rb.x9 = (uAddr + BitVec.ofNat 64 (32 * 0)) + 0x10#64 := by rw [hx9]; simp
  refine reaches_of_entails
    (step_l1_loop hdot 16 (m := 0) (rb := rb0) rfl
      (hp0.2.1.trans hx0) (hp0.2.2.1.trans hx1) (hx10_0.trans hx10_init0) hx15_0
      (hp0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx26)
      (hp0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hv11)
      (hp0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hv16)
      (hp0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hv18)
      (hp0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hv23)
      (fun h => absurd h (by decide)) (fun rb1 hp1 hv17_1 => ?_)) (by frame_refl)
  have hp01 := hp0.trans hp1
  refine reaches_of_entails (step_l2_setup (fun rb2 hp2 hv17_2 hx10_2 hx15_2 => ?_)) (by frame_refl)
  have hp012 := hp01.trans hp2
  have hx10_init2 : rb2.x10 = (uAddr + BitVec.ofNat 64 (32 * 0)) + 0x10#64 :=
    hx10_2.trans (hp01.2.2.2.2.2.2.2.2.1.trans hx10_init0)
  refine reaches_of_entails
    (step_l2_loop hp1_sz 16 (m := 0) (rb := rb2) rfl
      (hp012.2.2.2.1.trans hx2) hx10_init2 hx15_2
      (hp012.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx26)
      (hp012.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hv16)
      (hp012.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hv18)
      (fun rb' hp3 hv17_3 => ?_)) (by frame_refl)
  exact Reaches.mono_pre (by change _ ⊢ Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ vecSlotsFrom uAddr .full _ (32 * 0) (2 * 0) (2 * 16) ∗ R; sep_cancel)
    (hcont rb' (hp012.trans hp3) (hv17_3.trans (hv17_2.trans hv17_1)))
end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttMid
