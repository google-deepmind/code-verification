/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttLoops -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttStep -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# Per-Row NEON `InvNTT` Stages 1 & 2 (`+0x9e54 .. +0x9f28`) (`Decaps768ReencUInvNtt12`)

Proves Stage 1 (`+0x9e54..+0x9ec4`) and Stage 2 (`+0x9ec4..+0x9f28`) of the per-row `ReencU`
inverse NTT (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNtt12

open Lean Meta Elab Tactic
open Arm64 (leBytes128 word32OfBytesLE word64OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac Entails MachineRegs Reaches SepProp ptsTo regsOwn)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.SymExecImpl (
  parseAtomPc? normGoalRegsInPlace withStepperRecDepth withDeepSliceMode)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
  libcrux_ml_kem_cst16_off400Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16 neonInvNttStage16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom decapsulateNeonAtom_len zetasAtom Decaps768LoadedCtx
  reaches_with_subCtx vec32SlotsFrom)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure (
  hwZetaTblLayer2 hwInvNttLayer2Pair polyVec128_invNttStage2
  hwZetaTblLayer4 hwInvNttLayer4Pair polyVec128_invNttStage4)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttLoops (stage1Mask16 stage2Mask7)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase (ctx_decapsNeon ctx_zetas)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttStep (runInvNttChunkCut)

theorem bind_regs1 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {rb : MachineRegs}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (regsOwn rb' ∗ R) post) :
    Reaches onExit pc (regsOwn rb ∗ R) post := h rb rfl

private theorem zetas_len : zetasAtom.bytes.length = 256 := rfl

private theorem roData_zetas_slice (pl0 : LinkPlacement) {off len : Nat} (hbnd : off + len ≤ 256) :
    AtomSep.ObjLink.RODataAtomLoaded zetasAtom pl0 ⊢
      ptsTo (pl0.atomAddr zetasAtom.id + BitVec.ofNat 64 off) .discarded
        (AtomSep.Pure.readSlice zetasAtom.bytes off len) :=
  have hsize : zetasAtom.size = 256 := rfl
  AtomSep.ObjLink.roDataAtomLoaded_extract_slice (atom := zetasAtom) (pl := pl0)
    (off := off) (len := len) (by omega) rfl rfl

/-! ## 1. Non-Folding Chunk Stepper (`u_raw_steps`) & Stage 1–2 Sub-Atom -/

meta def uRawStepsCore (mvarId0 : MVarId) (stopOff : Nat) : MetaM MVarId :=
  withStepperRecDepth <| withDeepSliceMode do
    let curGoal ← normGoalRegsInPlace mvarId0 (etaBareFVar := false)
    let cached? ← Ntt768Step.buildCachedAtomFacts? curGoal
    let initBaseExpr ← curGoal.withContext do
      let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
      let some (initPl, initAtomId, _, _) ← parseAtomPc? (goalTy.getArg! 1)
        | throwError "u_raw_steps: PC is not at `pl.atomAddr <id> [+ <off>]`"
      Pure.pure (mkApp2 (mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) initPl initAtomId)
    let (nextGoal, _, reachedStop, err?) ←
      runInvNttChunkCut curGoal initBaseExpr (some stopOff) 64 .never cached?
    unless reachedStop do
      if let some err := err? then throw err
      throwError "u_raw_steps: stopped before target offset"
    return nextGoal

elab "u_raw_steps" "to" off:num : tactic => withMainContext do
  replaceMainGoal [← uRawStepsCore (← getMainGoal) off.getNat]

private theorem reaches_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post : BitVec 64 → SepProp}
    (hstep : Reaches onExit pc P' post) (hframe : P ⊢ P') :
    Reaches onExit pc P post :=
  Reaches.mono_pre hframe hstep

private theorem cst400_eq : libcrux_ml_kem_cst16_off400Atom.bytes = leBytes128 stage2Mask7 := by decide

private def uL12Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x9e54 0x00d4

private theorem cal_uL12 (pl : LinkPlacement) :
    Decaps768LoadedCtx pl ⊢
      CodeAtomLoaded (subAtom 630 uL12Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64)) :=
  (ctx_decapsNeon pl).trans
    (codeAtomLoaded_subslice_noRelocs (idx := 630) (start := 0x9e54) (len := 0x00d4)
      rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))

/-! ## 2. Stage 1 (`+0x9e54 .. +0x9ec4`) & Stage 2 (`+0x9ec4 .. +0x9f28`) -/

@[expose] def UL12Preserved (rb rb' : MachineRegs) : Prop :=
  rb'.sp = rb.sp ∧ rb'.x1 = rb.x1 ∧ rb'.x8 = rb.x8 ∧ rb'.x10 = rb.x10 ∧
  rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧ rb'.x14 = rb.x14 ∧ rb'.x15 = rb.x15 ∧
  rb'.x16 = rb.x16 ∧ rb'.x17 = rb.x17 ∧ rb'.x18 = rb.x18 ∧ rb'.x19 = rb.x19 ∧
  rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧
  rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧
  rb'.simd.v0 = rb.simd.v0 ∧ rb'.simd.v11 = rb.simd.v11 ∧ rb'.simd.v16 = rb.simd.v16 ∧
  rb'.simd.v18 = rb.simd.v18 ∧ rb'.simd.v22 = rb.simd.v22 ∧ rb'.simd.v23 = rb.simd.v23

theorem UL12Preserved.refl (rb : MachineRegs) : UL12Preserved rb rb := by
  dsimp only [UL12Preserved]; ((repeat refine ⟨rfl, ?_⟩); rfl)

theorem UL12Preserved.trans {a b c : MachineRegs} (h1 : UL12Preserved a b) (h2 : UL12Preserved b c) :
    UL12Preserved a c := by
  rcases h1 with ⟨s, x1, x8, x10, x11, x12, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x28, x29, v0, v11, v16, v18, v22, v23⟩
  rcases h2 with ⟨s', x1', x8', x10', x11', x12', x14', x15', x16', x17', x18', x19', x20', x21', x22', x23', x24', x25', x26', x28', x29', v0', v11', v16', v18', v22', v23'⟩
  exact ⟨s'.trans s, x1'.trans x1, x8'.trans x8, x10'.trans x10, x11'.trans x11, x12'.trans x12,
    x14'.trans x14, x15'.trans x15, x16'.trans x16, x17'.trans x17, x18'.trans x18, x19'.trans x19,
    x20'.trans x20, x21'.trans x21, x22'.trans x22, x23'.trans x23, x24'.trans x24, x25'.trans x25,
    x26'.trans x26, x28'.trans x28, x29'.trans x29,
    v0'.trans v0, v11'.trans v11, v16'.trans v16, v18'.trans v18, v22'.trans v22, v23'.trans v23⟩

private theorem l1_x13_sub {m : Nat} (hm : m < 16) :
    BitVec.ofNat 64 (248 - 8 * m) - 8#64 = BitVec.ofNat 64 (248 - 8 * (m + 1)) := by revert m hm; decide
private theorem l1_b_ne_lt15 {m : Nat} (hm : m < 16) (hm15 : m ≠ 15) :
    (BitVec.ofNat 64 (248 - 8 * (m + 1)) != 120#64) = true := by revert m hm hm15; decide
private theorem l2_x13_sub {m : Nat} (hm : m < 16) :
    BitVec.ofNat 64 (124 - 4 * m) - 4#64 = BitVec.ofNat 64 (124 - 4 * (m + 1)) := by revert m hm; decide
private theorem l2_b_ne_lt15 {m : Nat} (hm : m < 16) (hm15 : m ≠ 15) :
    (BitVec.ofNat 64 (124 - 4 * (m + 1)) != 60#64) = true := by revert m hm hm15; decide

private theorem ctx_zeta_d64 (pl : LinkPlacement) {m : Nat} (hm : m < 16) :
    Decaps768LoadedCtx pl ⊢
      CodeAtomLoaded (subAtom 630 uL12Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64)) ∗
      ptsTo (pl.atomAddr zetasAtom.id + BitVec.ofNat 64 (248 - 8 * m)) .discarded
        (AtomSep.Pure.readSlice zetasAtom.bytes (248 - 8 * m) 8) := by
  conv => lhs; rw [AtomSep.pers_dup (Decaps768LoadedCtx pl)]
  exact AtomSep.sepConj_mono (cal_uL12 pl) ((ctx_zetas pl).trans (roData_zetas_slice pl (by omega)))

private theorem ctx_zeta_s32 (pl : LinkPlacement) {m : Nat} (hm : m < 16) :
    Decaps768LoadedCtx pl ⊢
      CodeAtomLoaded (subAtom 630 uL12Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64)) ∗
      ptsTo (pl.atomAddr zetasAtom.id + BitVec.ofNat 64 (124 - 4 * m)) .discarded
        (AtomSep.Pure.readSlice zetasAtom.bytes (124 - 4 * m) 4) := by
  conv => lhs; rw [AtomSep.pers_dup (Decaps768LoadedCtx pl)]
  exact AtomSep.sepConj_mono (cal_uL12 pl) ((ctx_zetas pl).trans (roData_zetas_slice pl (by omega)))

theorem step_u_l1_setup {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : ∀ rb1 : MachineRegs, UL12Preserved rb rb1 → rb1.x9 = rb.x8 → rb1.x13 = 248#64 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x9e5c#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rb1 ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  refine reaches_with_subCtx (cal_uL12 pl) ?_
  cases rb; rename_i simd_i; cases simd_i
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64 =
    (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64)).atomAddr (subAtom 630 uL12Bytes).id from rfl]
  u_raw_steps to 0x08
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64)).atomAddr (subAtom 630 uL12Bytes).id + 0x08#64 =
    pl.atomAddr decapsulateNeonAtom.id + 0x9e5c#64 by
      change (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64) + 0x08#64 = _; rw [BitVec.add_assoc]; rfl]
  apply bind_regs1; intro rb1 hrb1
  exact Reaches.mono_pre (by invntt_frame)
    (hcont rb1 (by subst hrb1; exact UL12Preserved.refl _) (by subst hrb1; rfl) (by subst hrb1; rfl))

private theorem step_u_ldr_zeta_d64 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {m : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hm : m < 16) (hx22 : rb.x22 = pl.atomAddr zetasAtom.id) (hx13 : rb.x13 = BitVec.ofNat 64 (248 - 8 * m))
    (hcont : Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x9e60#64)
      (Decaps768LoadedCtx pl ∗
        regsOwn (rb.writeVReg128 1#5 ((word64OfBytesLE (AtomSep.Pure.readSlice zetasAtom.bytes (248 - 8 * m) 8) 0).zeroExtend 128)) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x9e5c#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  have hlen8 : (AtomSep.Pure.readSlice zetasAtom.bytes (248 - 8 * m) 8).length = 8 :=
    AtomSep.Pure.readSlice_length (by rw [zetas_len]; omega)
  refine reaches_with_subCtx (ctx_zeta_d64 pl hm) ?_
  rw [AtomSep.sepConj_assoc (CodeAtomLoaded _ _)]
  generalize hzBase : pl.atomAddr zetasAtom.id = zBase at hx22 hcont ⊢
  cases rb; rename_i simd_i; cases simd_i; dsimp only at hx22 hx13; subst hx22 hx13
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x9e5c#64 =
    (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64)).atomAddr (subAtom 630 uL12Bytes).id + 0x08#64 by
      change _ = (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64) + 0x08#64; rw [BitVec.add_assoc]; rfl]
  sym_step
  rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64)).atomAddr (subAtom 630 uL12Bytes).id + 0x0c#64 =
    pl.atomAddr decapsulateNeonAtom.id + 0x9e60#64 by
      change (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64) + 0x0c#64 = _; rw [BitVec.add_assoc]; rfl]
  exact Reaches.mono_pre (by sep_cancel) hcont

private theorem step_u_l1_body {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {slotAddr : BitVec 64} {rb : MachineRegs}
    {vLo vHi : BitVec 128} {m : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hm : m < 16) (hx9 : rb.x9 = slotAddr + 0x10#64) (hx13 : rb.x13 = BitVec.ofNat 64 (248 - 8 * m))
    (hx18 : rb.x18 = 0x4ebf#64)
    (hv1 : rb.simd.v1 = (word64OfBytesLE (AtomSep.Pure.readSlice zetasAtom.bytes (248 - 8 * m) 8) 0).zeroExtend 128)
    (hv11 : rb.simd.v11 = dup8x16 1024#16) (hv16 : rb.simd.v16 = dup8x16 0xd01#16)
    (hv18 : rb.simd.v18 = dup8x16 0xf301#16) (hv22 : rb.simd.v22 = stage1Mask16)
    (hv23 : rb.simd.v23 = dup8x16 0xf2ff#16)
    (hcont : ∀ rb1 : MachineRegs, UL12Preserved rb rb1 → rb1.x9 = slotAddr + 0x30#64 →
      rb1.x13 = BitVec.ofNat 64 (248 - 8 * (m + 1)) → rb1.simd.v17 = dup8x16 20159#16 →
      let (out0, out1) := hwInvNttLayer2Pair vLo vHi (hwZetaTblLayer2 m)
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + (if m = 15 then 0x9ec4#64 else 0x9e5c#64))
        (Decaps768LoadedCtx pl ∗ regsOwn rb1 ∗
          ptsTo slotAddr .full (leBytes128 out0) ∗ ptsTo (slotAddr + 16#64) .full (leBytes128 out1) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x9e60#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo slotAddr .full (leBytes128 vLo) ∗ ptsTo (slotAddr + 16#64) .full (leBytes128 vHi) ∗ R) post := by
  rw [show ptsTo slotAddr .full (leBytes128 vLo) = ptsTo (slotAddr + 0#64) .full (leBytes128 vLo) by rw [BitVec.add_zero]]
  refine reaches_with_subCtx (cal_uL12 pl) ?_
  cases rb; rename_i simd_i; cases simd_i
  dsimp only at hx9 hx13 hx18 hv1 hv11 hv16 hv18 hv22 hv23
  subst hx9 hx13 hx18 hv1 hv11 hv16 hv18 hv22 hv23
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x9e60#64 =
    (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64)).atomAddr (subAtom 630 uL12Bytes).id + 0x0c#64 by
      change _ = (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64) + 0x0c#64; rw [BitVec.add_assoc]; rfl]
  u_raw_steps to 0x6c
  have hx13_sub := l1_x13_sub hm
  have hx9_add : (slotAddr + 0x10#64) + 0x20#64 = slotAddr + 0x30#64 := by rw [BitVec.add_assoc]; rfl
  change Reaches _ _ (_ ∗ _ ∗
    ptsTo (slotAddr + 0#64) .full (leBytes128 (hwInvNttLayer2Pair vLo vHi (hwZetaTblLayer2 m)).1) ∗
    ptsTo (slotAddr + 16#64) .full (leBytes128 (hwInvNttLayer2Pair vLo vHi (hwZetaTblLayer2 m)).2) ∗ _) post
  rw [BitVec.add_zero slotAddr]
  sym_branch hbr <;> change (BitVec.ofNat 64 (248 - 8 * m) - 8#64 != 120#64) = _ at hbr
  · by_cases hm15 : m = 15
    · subst hm15; exfalso; exact absurd hbr (by decide)
    · simp only [hm15, ↓reduceIte] at hcont
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64)).atomAddr (subAtom 630 uL12Bytes).id + 0x08#64 =
        pl.atomAddr decapsulateNeonAtom.id + 0x9e5c#64 by
          change (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64) + 0x08#64 = _; rw [BitVec.add_assoc]; rfl]
      apply bind_regs1; intro rb1 hrb1
      exact Reaches.mono_pre (by invntt_frame)
        (hcont rb1 (by subst hrb1; exact UL12Preserved.refl _)
          (by subst hrb1; exact hx9_add) (by subst hrb1; exact hx13_sub) (by subst hrb1; rfl))
  · by_cases hm15 : m = 15
    · subst hm15; simp only [↓reduceIte] at hcont
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64)).atomAddr (subAtom 630 uL12Bytes).id + 0x70#64 =
        pl.atomAddr decapsulateNeonAtom.id + 0x9ec4#64 by
          change (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64) + 0x70#64 = _; rw [BitVec.add_assoc]; rfl]
      apply bind_regs1; intro rb1 hrb1
      exact Reaches.mono_pre (by invntt_frame)
        (hcont rb1 (by subst hrb1; exact UL12Preserved.refl _)
          (by subst hrb1; exact hx9_add) (by subst hrb1; exact hx13_sub) (by subst hrb1; rfl))
    · exfalso; rw [hx13_sub, l1_b_ne_lt15 hm hm15] at hbr; cases hbr

section L12LoopsIrred
attribute [local irreducible] PolyVec128 neonInvNttStage16

theorem step_u_l1_loop {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {uAddr : BitVec 64} {dot : Poly16} (hdot : dot.size = 256) (rem : Nat) :
    ∀ {m : Nat} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
      m + rem = 16 →
      rb.x9 = (uAddr + BitVec.ofNat 64 (32 * m)) + 0x10#64 →
      rb.x13 = BitVec.ofNat 64 (248 - 8 * m) →
      rb.x18 = 0x4ebf#64 →
      rb.x22 = pl.atomAddr zetasAtom.id →
      rb.simd.v11 = dup8x16 1024#16 → rb.simd.v16 = dup8x16 0xd01#16 →
      rb.simd.v18 = dup8x16 0xf301#16 → rb.simd.v22 = stage1Mask16 → rb.simd.v23 = dup8x16 0xf2ff#16 →
      (m > 0 → rb.simd.v17 = dup8x16 20159#16) →
      (∀ rb' : MachineRegs, UL12Preserved rb rb' → rb'.simd.v17 = dup8x16 20159#16 →
        Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x9ec4#64)
          (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗
            vec32SlotsFrom uAddr .full (PolyVec128 (neonInvNttStage16 2 127 true dot).1) (2 * m) (2 * rem) ∗ R) post) →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + (if m = 16 then 0x9ec4#64 else 0x9e5c#64))
        (Decaps768LoadedCtx pl ∗ regsOwn rb ∗
          vec32SlotsFrom uAddr .full (PolyVec128 dot) (2 * m) (2 * rem) ∗ R) post := by
  induction rem with
  | zero =>
    intro m rb R post hm _ _ _ _ _ _ _ _ _ hv17 hcont
    have hm16 : m = 16 := by omega
    subst hm16; simp only [↓reduceIte, vec32SlotsFrom]
    exact hcont rb (UL12Preserved.refl rb) (hv17 (by decide))
  | succ rem' ih =>
    intro m rb R post hm hx9 hx13 hx18 hx22 hv11 hv16 hv18 hv22 hv23 _ hcont
    have hm_lt : m < 16 := by omega
    have hm_ne16 : m ≠ 16 := by omega
    have hmul2 : 2 * (rem' + 1) = (2 * rem' + 1) + 1 := by omega
    have hk2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    have hmod0 : (⟨(2 * m) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * m, by omega⟩ := by
      ext; exact Nat.mod_eq_of_lt (by omega)
    have hmod1 : (⟨(2 * m + 1) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * m + 1, by omega⟩ := by
      ext; exact Nat.mod_eq_of_lt (by omega)
    have ha0 : 16 * (2 * m) = 32 * m := by omega
    have ha1 : uAddr + BitVec.ofNat 64 (16 * (2 * m + 1)) = (uAddr + BitVec.ofNat 64 (32 * m)) + 16#64 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    simp only [hm_ne16, ↓reduceIte, hmul2, vec32SlotsFrom, hmod0, hmod1, ha0, ha1, hk2]
    refine reaches_frame (step_u_ldr_zeta_d64 (rb := rb) hm_lt hx22 hx13 ?_) (by invntt_frame)
    refine reaches_frame
      (step_u_l1_body (rb := rb.writeVReg128 1#5 ((word64OfBytesLE (AtomSep.Pure.readSlice zetasAtom.bytes (248 - 8 * m) 8) 0).zeroExtend 128))
        (slotAddr := uAddr + BitVec.ofNat 64 (32 * m))
        (vLo := PolyVec128 dot ⟨2 * m, by omega⟩) (vHi := PolyVec128 dot ⟨2 * m + 1, by omega⟩)
        hm_lt (by cases rb; exact hx9) (by cases rb; exact hx13) (by cases rb; exact hx18)
        (by rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_⟩⟩; rfl)
        (by rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_⟩⟩; exact hv11)
        (by rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_⟩⟩; exact hv16)
        (by rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_⟩⟩; exact hv18)
        (by rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_⟩⟩; exact hv22)
        (by rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_⟩⟩; exact hv23)
        (fun rb1 hp1 hx9_1 hx13_1 hv17_1 => ?_))
      (by invntt_frame)
    have hp1' : UL12Preserved rb rb1 :=
      (by rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_⟩⟩
          dsimp only [UL12Preserved, MachineRegs.writeVReg128]; ((repeat refine ⟨rfl, ?_⟩); rfl) :
        UL12Preserved rb (rb.writeVReg128 1#5 _)).trans hp1
    have hpPair := polyVec128_invNttStage2 hdot hm_lt
    have hpLo : (hwInvNttLayer2Pair (PolyVec128 dot ⟨2 * m, by omega⟩) (PolyVec128 dot ⟨2 * m + 1, by omega⟩)
        (hwZetaTblLayer2 m)).1 = PolyVec128 (neonInvNttStage16 2 127 true dot).1 ⟨2 * m, by omega⟩ :=
      (congrArg Prod.fst hpPair).symm
    have hpHi : (hwInvNttLayer2Pair (PolyVec128 dot ⟨2 * m, by omega⟩) (PolyVec128 dot ⟨2 * m + 1, by omega⟩)
        (hwZetaTblLayer2 m)).2 = PolyVec128 (neonInvNttStage16 2 127 true dot).1 ⟨2 * m + 1, by omega⟩ :=
      (congrArg Prod.snd hpPair).symm
    dsimp only; rw [hpLo, hpHi]
    have hoff_eq : (if m = 15 then (0x9ec4#64 : BitVec 64) else 0x9e5c#64) =
        if m + 1 = 16 then 0x9ec4#64 else 0x9e5c#64 := by
      by_cases h15 : m = 15 <;> simp [h15, show (m + 1 = 16) ↔ m = 15 by omega]
    rw [hoff_eq]
    have hx9_next : (uAddr + BitVec.ofNat 64 (32 * m)) + 0x30#64 =
        (uAddr + BitVec.ofNat 64 (32 * (m + 1))) + 0x10#64 := by
      simp only [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine reaches_frame
      (ih (m := m + 1) (rb := rb1) (by omega)
        (hx9_1.trans hx9_next) hx13_1
        (hp1'.2.2.2.2.2.2.2.2.2.2.1.trans hx18)
        (hp1'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx22)
        (hp1'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hv11)
        (hp1'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hv16)
        (hp1'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hv18)
        (hp1'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hv22)
        (hp1'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hv23)
        (fun _ => hv17_1) (fun rb' hp2 hv17' => ?_))
      (by invntt_frame)
    refine Reaches.mono_pre ?_ (hcont rb' (hp1'.trans hp2) hv17')
    simp only [hmul2, vec32SlotsFrom, hmod0, hmod1, ha0, ha1, hk2]
    invntt_frame

theorem step_u_l2_setup {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp : BitVec 64} {dq90 : Dfrac} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hcont : ∀ rb1 : MachineRegs, UL12Preserved rb rb1 → rb1.simd.v17 = rb.simd.v17 →
      rb1.simd.v2 = stage2Mask7 → rb1.x9 = rb.x8 → rb1.x13 = 124#64 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x9ed0#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rb1 ∗
          ptsTo (sp + 0x90#64) dq90 libcrux_ml_kem_cst16_off400Atom.bytes ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x9ec4#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo (sp + 0x90#64) dq90 libcrux_ml_kem_cst16_off400Atom.bytes ∗ R) post := by
  rw [cst400_eq]
  refine reaches_with_subCtx (cal_uL12 pl) ?_
  cases rb; rename_i simd_i; cases simd_i; dsimp only at hsp; subst hsp
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x9ec4#64 =
    (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64)).atomAddr (subAtom 630 uL12Bytes).id + 0x70#64 by
      change _ = (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64) + 0x70#64; rw [BitVec.add_assoc]; rfl]
  u_raw_steps to 0x7c
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64)).atomAddr (subAtom 630 uL12Bytes).id + 0x7c#64 =
    pl.atomAddr decapsulateNeonAtom.id + 0x9ed0#64 by
      change (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64) + 0x7c#64 = _; rw [BitVec.add_assoc]; rfl]
  apply bind_regs1; intro rb1 hrb1
  have hc400 := cst400_eq
  refine Reaches.mono_pre ?_
    (hcont rb1 (by subst hrb1; exact UL12Preserved.refl _) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl))
  rw [hc400]; invntt_frame

private theorem step_u_ldr_zeta_s32 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {m : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hm : m < 16) (hx22 : rb.x22 = pl.atomAddr zetasAtom.id) (hx13 : rb.x13 = BitVec.ofNat 64 (124 - 4 * m))
    (hcont : Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x9ed4#64)
      (Decaps768LoadedCtx pl ∗
        regsOwn (rb.writeVReg128 1#5 ((word32OfBytesLE (AtomSep.Pure.readSlice zetasAtom.bytes (124 - 4 * m) 4) 0).zeroExtend 128)) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x9ed0#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  have hlen4 : (AtomSep.Pure.readSlice zetasAtom.bytes (124 - 4 * m) 4).length = 4 :=
    AtomSep.Pure.readSlice_length (by rw [zetas_len]; omega)
  refine reaches_with_subCtx (ctx_zeta_s32 pl hm) ?_
  rw [AtomSep.sepConj_assoc (CodeAtomLoaded _ _)]
  generalize hzBase : pl.atomAddr zetasAtom.id = zBase at hx22 hcont ⊢
  cases rb; rename_i simd_i; cases simd_i; dsimp only at hx22 hx13; subst hx22 hx13
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x9ed0#64 =
    (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64)).atomAddr (subAtom 630 uL12Bytes).id + 0x7c#64 by
      change _ = (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64) + 0x7c#64; rw [BitVec.add_assoc]; rfl]
  sym_step
  rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64)).atomAddr (subAtom 630 uL12Bytes).id + 0x80#64 =
    pl.atomAddr decapsulateNeonAtom.id + 0x9ed4#64 by
      change (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64) + 0x80#64 = _; rw [BitVec.add_assoc]; rfl]
  exact Reaches.mono_pre (by sep_cancel) hcont

private theorem step_u_l2_body {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {slotAddr : BitVec 64} {rb : MachineRegs}
    {vLo vHi : BitVec 128} {m : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hm : m < 16) (hx9 : rb.x9 = slotAddr + 0x10#64) (hx13 : rb.x13 = BitVec.ofNat 64 (124 - 4 * m))
    (hv1 : rb.simd.v1 = (word32OfBytesLE (AtomSep.Pure.readSlice zetasAtom.bytes (124 - 4 * m) 4) 0).zeroExtend 128)
    (hv2 : rb.simd.v2 = stage2Mask7)
    (hv16 : rb.simd.v16 = dup8x16 0xd01#16) (hv18 : rb.simd.v18 = dup8x16 0xf301#16)
    (hcont : ∀ rb1 : MachineRegs, UL12Preserved rb rb1 → rb1.simd.v17 = rb.simd.v17 → rb1.simd.v2 = stage2Mask7 →
      rb1.x9 = slotAddr + 0x30#64 → rb1.x13 = BitVec.ofNat 64 (124 - 4 * (m + 1)) →
      let (out0, out1) := hwInvNttLayer4Pair vLo vHi (hwZetaTblLayer4 m)
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + (if m = 15 then 0x9f28#64 else 0x9ed0#64))
        (Decaps768LoadedCtx pl ∗ regsOwn rb1 ∗
          ptsTo slotAddr .full (leBytes128 out0) ∗ ptsTo (slotAddr + 16#64) .full (leBytes128 out1) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x9ed4#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo slotAddr .full (leBytes128 vLo) ∗ ptsTo (slotAddr + 16#64) .full (leBytes128 vHi) ∗ R) post := by
  rw [show ptsTo slotAddr .full (leBytes128 vLo) = ptsTo (slotAddr + 0#64) .full (leBytes128 vLo) by rw [BitVec.add_zero]]
  refine reaches_with_subCtx (cal_uL12 pl) ?_
  cases rb; rename_i simd_i; cases simd_i
  dsimp only at hx9 hx13 hv1 hv2 hv16 hv18; subst hx9 hx13 hv1 hv2 hv16 hv18
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x9ed4#64 =
    (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64)).atomAddr (subAtom 630 uL12Bytes).id + 0x80#64 by
      change _ = (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64) + 0x80#64; rw [BitVec.add_assoc]; rfl]
  u_raw_steps to 0xd0
  have hx13_sub := l2_x13_sub hm
  have hx9_add : (slotAddr + 0x10#64) + 0x20#64 = slotAddr + 0x30#64 := by rw [BitVec.add_assoc]; rfl
  change Reaches _ _ (_ ∗ _ ∗
    ptsTo (slotAddr + 0#64) .full (leBytes128 (hwInvNttLayer4Pair vLo vHi (hwZetaTblLayer4 m)).1) ∗
    ptsTo (slotAddr + 16#64) .full (leBytes128 (hwInvNttLayer4Pair vLo vHi (hwZetaTblLayer4 m)).2) ∗ _) post
  rw [BitVec.add_zero slotAddr]
  sym_branch hbr <;> change (BitVec.ofNat 64 (124 - 4 * m) - 4#64 != 60#64) = _ at hbr
  · by_cases hm15 : m = 15
    · subst hm15; exfalso; exact absurd hbr (by decide)
    · simp only [hm15, ↓reduceIte] at hcont
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64)).atomAddr (subAtom 630 uL12Bytes).id + 0x7c#64 =
        pl.atomAddr decapsulateNeonAtom.id + 0x9ed0#64 by
          change (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64) + 0x7c#64 = _; rw [BitVec.add_assoc]; rfl]
      apply bind_regs1; intro rb1 hrb1
      exact Reaches.mono_pre (by invntt_frame)
        (hcont rb1 (by subst hrb1; exact UL12Preserved.refl _) (by subst hrb1; rfl) (by subst hrb1; rfl)
          (by subst hrb1; exact hx9_add) (by subst hrb1; exact hx13_sub))
  · by_cases hm15 : m = 15
    · subst hm15; simp only [↓reduceIte] at hcont
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64)).atomAddr (subAtom 630 uL12Bytes).id + 0xd4#64 =
        pl.atomAddr decapsulateNeonAtom.id + 0x9f28#64 by
          change (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64) + 0xd4#64 = _; rw [BitVec.add_assoc]; rfl]
      apply bind_regs1; intro rb1 hrb1
      exact Reaches.mono_pre (by invntt_frame)
        (hcont rb1 (by subst hrb1; exact UL12Preserved.refl _) (by subst hrb1; rfl) (by subst hrb1; rfl)
          (by subst hrb1; exact hx9_add) (by subst hrb1; exact hx13_sub))
    · exfalso; rw [hx13_sub, l2_b_ne_lt15 hm hm15] at hbr; cases hbr

theorem step_u_l2_loop {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {uAddr : BitVec 64} {p1 : Poly16} (hp1 : p1.size = 256) (rem : Nat) :
    ∀ {m : Nat} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
      m + rem = 16 →
      rb.x9 = (uAddr + BitVec.ofNat 64 (32 * m)) + 0x10#64 →
      rb.x13 = BitVec.ofNat 64 (124 - 4 * m) →
      rb.x22 = pl.atomAddr zetasAtom.id →
      rb.simd.v2 = stage2Mask7 → rb.simd.v16 = dup8x16 0xd01#16 → rb.simd.v18 = dup8x16 0xf301#16 →
      (∀ rb' : MachineRegs, UL12Preserved rb rb' → rb'.simd.v17 = rb.simd.v17 →
        Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x9f28#64)
          (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗
            vec32SlotsFrom uAddr .full (PolyVec128 (neonInvNttStage16 4 63 false p1).1) (2 * m) (2 * rem) ∗ R) post) →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + (if m = 16 then 0x9f28#64 else 0x9ed0#64))
        (Decaps768LoadedCtx pl ∗ regsOwn rb ∗
          vec32SlotsFrom uAddr .full (PolyVec128 p1) (2 * m) (2 * rem) ∗ R) post := by
  induction rem with
  | zero =>
    intro m rb R post hm _ _ _ _ _ _ hcont
    have hm16 : m = 16 := by omega
    subst hm16; simp only [↓reduceIte, vec32SlotsFrom]
    exact hcont rb (UL12Preserved.refl rb) rfl
  | succ rem' ih =>
    intro m rb R post hm hx9 hx13 hx22 hv2 hv16 hv18 hcont
    have hm_lt : m < 16 := by omega
    have hm_ne16 : m ≠ 16 := by omega
    have hmul2 : 2 * (rem' + 1) = (2 * rem' + 1) + 1 := by omega
    have hk2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    have hmod0 : (⟨(2 * m) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * m, by omega⟩ := by
      ext; exact Nat.mod_eq_of_lt (by omega)
    have hmod1 : (⟨(2 * m + 1) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * m + 1, by omega⟩ := by
      ext; exact Nat.mod_eq_of_lt (by omega)
    have ha0 : 16 * (2 * m) = 32 * m := by omega
    have ha1 : uAddr + BitVec.ofNat 64 (16 * (2 * m + 1)) = (uAddr + BitVec.ofNat 64 (32 * m)) + 16#64 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    simp only [hm_ne16, ↓reduceIte, hmul2, vec32SlotsFrom, hmod0, hmod1, ha0, ha1, hk2]
    refine reaches_frame (step_u_ldr_zeta_s32 (rb := rb) hm_lt hx22 hx13 ?_) (by invntt_frame)
    refine reaches_frame
      (step_u_l2_body (rb := rb.writeVReg128 1#5 ((word32OfBytesLE (AtomSep.Pure.readSlice zetasAtom.bytes (124 - 4 * m) 4) 0).zeroExtend 128))
        (slotAddr := uAddr + BitVec.ofNat 64 (32 * m))
        (vLo := PolyVec128 p1 ⟨2 * m, by omega⟩) (vHi := PolyVec128 p1 ⟨2 * m + 1, by omega⟩)
        hm_lt (by cases rb; exact hx9) (by cases rb; exact hx13)
        (by rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_⟩⟩; rfl)
        (by rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_⟩⟩; exact hv2)
        (by rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_⟩⟩; exact hv16)
        (by rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_⟩⟩; exact hv18)
        (fun rb1 hpres1 hv17_1 hv2_1 hx9_1 hx13_1 => ?_))
      (by invntt_frame)
    have hp1' : UL12Preserved rb rb1 :=
      (by rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_⟩⟩
          dsimp only [UL12Preserved, MachineRegs.writeVReg128]; ((repeat refine ⟨rfl, ?_⟩); rfl) :
        UL12Preserved rb (rb.writeVReg128 1#5 _)).trans hpres1
    have hv17_0 : (rb.writeVReg128 1#5 ((word32OfBytesLE (AtomSep.Pure.readSlice zetasAtom.bytes (124 - 4 * m) 4) 0).zeroExtend 128)).simd.v17 = rb.simd.v17 := by
      rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_⟩⟩; rfl
    have hpPair := polyVec128_invNttStage4 hp1 hm_lt
    have hpLo : (hwInvNttLayer4Pair (PolyVec128 p1 ⟨2 * m, by omega⟩) (PolyVec128 p1 ⟨2 * m + 1, by omega⟩)
        (hwZetaTblLayer4 m)).1 = PolyVec128 (neonInvNttStage16 4 63 false p1).1 ⟨2 * m, by omega⟩ :=
      (congrArg Prod.fst hpPair).symm
    have hpHi : (hwInvNttLayer4Pair (PolyVec128 p1 ⟨2 * m, by omega⟩) (PolyVec128 p1 ⟨2 * m + 1, by omega⟩)
        (hwZetaTblLayer4 m)).2 = PolyVec128 (neonInvNttStage16 4 63 false p1).1 ⟨2 * m + 1, by omega⟩ :=
      (congrArg Prod.snd hpPair).symm
    dsimp only; rw [hpLo, hpHi]
    have hoff_eq : (if m = 15 then (0x9f28#64 : BitVec 64) else 0x9ed0#64) =
        if m + 1 = 16 then 0x9f28#64 else 0x9ed0#64 := by
      by_cases h15 : m = 15 <;> simp [h15, show (m + 1 = 16) ↔ m = 15 by omega]
    rw [hoff_eq]
    have hx9_next : (uAddr + BitVec.ofNat 64 (32 * m)) + 0x30#64 =
        (uAddr + BitVec.ofNat 64 (32 * (m + 1))) + 0x10#64 := by
      simp only [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine reaches_frame
      (ih (m := m + 1) (rb := rb1) (by omega)
        (hx9_1.trans hx9_next) hx13_1
        (hp1'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx22)
        hv2_1
        (hp1'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hv16)
        (hp1'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hv18)
        (fun rb' hp2 hv17_2 => ?_))
      (by invntt_frame)
    refine Reaches.mono_pre ?_ (hcont rb' (hp1'.trans hp2) (hv17_2.trans (hv17_1.trans hv17_0)))
    simp only [hmul2, vec32SlotsFrom, hmod0, hmod1, ha0, ha1, hk2]
    invntt_frame

end L12LoopsIrred

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNtt12
