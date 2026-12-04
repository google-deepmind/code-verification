/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps
import LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeSelect
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDec
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Decode
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Keccak67
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUSer
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNtt
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttInit
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttSponge
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttUnpack
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768Aux
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDec
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDecTriples
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Keccak67
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttInit
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttSponge
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttUnpack
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase

/-!
# ML-KEM-768 `decapsulate_compressed_key` `SampleNTT` Divergence (`SampleNttDivInc768Decaps`)

Proves `Carbon.ExecAt.stop_diverge_loop` non-termination at `pl.symAddr mlkemDecapsSym`
(`step_decaps_diverge_execAt_of_onStop`) for [LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768Decaps

open Arm64 (State Steps Program leBytes64)
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac Entails ExecAt MachineRegs Reaches Reaches_ptsTo_va_bound SepNoStop SepProp
  StackBelow affine_elim emp pers_dup ptsTo ptsToUninit pure_sepConj_intro_left regsOwn
  sepConj_assoc sepConj_elim_right sepConj_mono_left sepConj_mono_right sepExists_intro stopAllowed)
open Carbon.ExecAt (stop_diverge_loop)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.MLKEM (Mlkem768DecapsTerminates)
open LibsignalBinary.Proofs.Crypto.Spec (mlkemDecapsSym)
open LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps (ConstantTimeOpsCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeSelect (IsNonZeroCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon (keccak_neon_holds)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (decapsulateWrapperAtom decapsulateNeonAtom zetasAtom
  Decaps768Placement Decaps768LoadedCtx Decaps768RodataCtx Decaps768Rodata8Ctx Decaps768RodataMisc16Ctx
  Decaps768RodataCbdCtx decapsulateNeonAtom_len poly16ToBytes poly16ToBytes_length)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure (decapsCtx_neonCode)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Decode (DecapsDecodeSpills DecapsDecodeUninit step_decaps_decode)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDec (step_cpaDec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUSer (decapsUninitSizes decaps_uninit_eq_sizes reaches_frame)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Keccak67 (dec6Regs dec6EntryStack dec6ExitStack step_dec6_loop dec7Regs dec7EntryStack dec7ExitStack step_dec7_loop)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttInit (add_eq_hadd readReg64_gpr9 readReg64_gpr10 readReg64_gpr11 hx23_norm1 reaches_of_entails step_clamp_c0_tail step_rej_chunks_ed_aligned step_sample_init)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttSponge (decapsSampleConstSlots decapsOuterRegs decaps_ctx_rc step_sample_sponge6)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttUnpack (sampleRefillRegs sampleRefillStack)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNtt (step_sample_setup step_row_copy)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase (sAbs keccakF1600_permuteN)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs (csel_clampSampled clamp_lt256_of_blo clamp_eq256_of_not_blo clamp_eq256_of_bhs clamp_lt256_of_not_bhs)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase (uninit_split_at)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768Aux (RowTerm3 exists_first_div_idx3 rowTerm3_witnesses false_of_not_rowTerm3_clamped256 IncLoopMid reaches_cut_incLoopMid reaches_back_incLoopMid bv_add_ne_of_ne rate_eq_shake128BlockAt rej_refill_raw_inv step_atom_jump26_enter)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDecTriples (rejEncDecSubAtom codeAtomLoaded_rejDec_extra rejEncDecRegs)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (packHalfwordsLE rejChunksFoldPure clampSampled RejSlotRawInv RejSlotClampedInv shake128BlockAt_length extra_lt_of_lt256)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (keccakF1600 keccakPermuteN shake128BlockAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (shake128FirstBlocks parseRej12Candidates Shake128MatrixTerminates)

local macro "drop_frame" : tactic => `(tactic| (sep_cancel; try exact affine_elim _))

private instance (pl : LinkPlacement) : SepNoStop (ConstantTimeOpsCtx pl) := by unfold ConstantTimeOpsCtx IsNonZeroCtx; infer_instance
private instance (pl : LinkPlacement) : SepNoStop (Decaps768RodataCtx pl) := by
  unfold Decaps768RodataCtx Decaps768Rodata8Ctx Decaps768RodataMisc16Ctx Decaps768RodataCbdCtx; infer_instance
instance instSepNoStopDecaps768LoadedCtx (pl : LinkPlacement) : SepNoStop (Decaps768LoadedCtx pl) := by unfold Decaps768LoadedCtx; infer_instance

/-! ## 1. `Decaps768` Refill Cut (`+0x6380 -> +0x63e0 -> +0x4060 ∨ +0x6380`) & Loop Invariant -/

private theorem refill_entails_of_eq {P Q : SepProp} (h : P = Q) : P ⊢ Q := h ▸ Entails.refl P

private meta partial def unfocusInTree (rFVarId : Lean.FVarId) (rChain hLeaf : Lean.Expr) (e : Lean.Expr) :
    Lean.Meta.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let ec := e.cleanupAnnotations
  if ec.isFVar && ec.fvarId! == rFVarId then return some (rChain, hLeaf)
  else if ec.isAppOfArity ``Carbon.sepConj 2 then
    let l := ec.getArg! 0; let r := ec.getArg! 1
    if let some (r', hr) ← unfocusInTree rFVarId rChain hLeaf r then
      return some (Lean.mkApp2 (Lean.mkConst ``Carbon.sepConj) l r', Lean.mkAppN (Lean.mkConst ``sepConj_mono_right) #[l, r, r', hr])
    else if let some (l', hl) ← unfocusInTree rFVarId rChain hLeaf l then
      return some (Lean.mkApp2 (Lean.mkConst ``Carbon.sepConj) l' r, Lean.mkAppN (Lean.mkConst ``sepConj_mono_left) #[l, l', r, hl])
    else return none
  else return none

local elab "refill_unfocus" ppSpace hId:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let some hDecl := (← Lean.getLCtx).findFromUserName? hId.getId | Lean.throwError "unknown {hId}"
    let some (_, lhs, rhs) := (← Lean.instantiateMVars hDecl.type).cleanupAnnotations.eq? | Lean.throwError "not eq"
    let lhsC := lhs.cleanupAnnotations; let rFVarId := lhsC.fvarId!
    let tgt := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations
    let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
    let hLeaf := Lean.mkApp3 (Lean.mkConst ``refill_entails_of_eq) lhsC rhs hDecl.toExpr
    let some (pre', hEnt) ← unfocusInTree rFVarId rhs hLeaf preActual | Lean.throwError "not found"
    let mSub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (Lean.mkApp4 (Lean.mkConst ``Reaches) onExit pc pre' post)
    g.assign (Lean.mkAppN (Lean.mkConst ``Reaches.mono_pre) #[onExit, pc, preActual, pre', post, hEnt, mSub])
    Lean.Elab.Tactic.replaceMainGoal [← mSub.mvarId!.tryClearMany #[hDecl.fvarId, rFVarId]]

private def b6Bytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x6380 0x60
private def b7aBytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x66f8 0xb4
private def b7bBytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x67ac 0xb4
private def uRefBytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x6b8c 0x128
private def rejRefHdrBytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x6cb4 0x30
private def clampRefBytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x6fe8 0xd0

private theorem cal_b6 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 358 b6Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6380#64)) := (decapsCtx_neonCode pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 358) (start := 0x6380) (len := 0x60) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))
private theorem cal_b7a (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 359 b7aBytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x66f8#64)) := (decapsCtx_neonCode pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 359) (start := 0x66f8) (len := 0xb4) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))
private theorem cal_b7b (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 360 b7bBytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x67ac#64)) := (decapsCtx_neonCode pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 360) (start := 0x67ac) (len := 0xb4) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))
private theorem cal_uref (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 361 uRefBytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6b8c#64)) := (decapsCtx_neonCode pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 361) (start := 0x6b8c) (len := 0x128) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))
private theorem cal_rej_ref_hdr (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 362 rejRefHdrBytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6cb4#64)) := (decapsCtx_neonCode pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 362) (start := 0x6cb4) (len := 0x30) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))
private theorem cal_clamp_ref (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 363 clampRefBytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6fe8#64)) := (decapsCtx_neonCode pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 363) (start := 0x6fe8) (len := 0xd0) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))

private theorem dec_rej_go (pl : LinkPlacement) : (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6cb4#64)).atomAddr (subAtom 362 rejRefHdrBytes).id + 0x40#64 = (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6ce4#64)).atomAddr rejEncDecSubAtom.id + 0x10#64 := by
  change (pl.atomAddr decapsulateNeonAtom.id + 0x6cb4#64) + 0x40#64 = (pl.atomAddr decapsulateNeonAtom.id + 0x6ce4#64) + 0x10#64; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
private theorem dec_rej_ret (pl : LinkPlacement) : (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6ce4#64)).atomAddr rejEncDecSubAtom.id - 0x2c#64 = (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6cb4#64)).atomAddr (subAtom 362 rejRefHdrBytes).id + 0x4#64 := by
  change (pl.atomAddr decapsulateNeonAtom.id + 0x6ce4#64) - 0x2c#64 = (pl.atomAddr decapsulateNeonAtom.id + 0x6cb4#64) + 0x4#64; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]; rfl
private theorem off_4b68 (sp : BitVec 64) : (sp + 0x4b60#64) + (1#64 <<< 3) = sp + 0x4b68#64 := by change (sp + 0x4b60#64) + 8#64 = _; rw [BitVec.add_assoc]; rfl
private theorem off_4b70 (sp : BitVec 64) : (sp + 0x4b60#64) + (2#64 <<< 3) = sp + 0x4b70#64 := by change (sp + 0x4b60#64) + 16#64 = _; rw [BitVec.add_assoc]; rfl
private theorem dec_end (pl : LinkPlacement) (idx s l t : Nat) (bs : List (BitVec 8)) (h : BitVec.ofNat 64 s + BitVec.ofNat 64 l = BitVec.ofNat 64 t := by decide) :
    (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 s)).atomAddr (subAtom idx bs).id + BitVec.ofNat 64 l = pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 t := by
  change (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 s) + BitVec.ofNat 64 l = _; rw [BitVec.add_assoc, h]
private theorem dec_sub (pl : LinkPlacement) (idx s d t : Nat) (bs : List (BitVec 8)) (h : BitVec.ofNat 64 s - BitVec.ofNat 64 d = BitVec.ofNat 64 t := by decide) :
    (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 s)).atomAddr (subAtom idx bs).id - BitVec.ofNat 64 d = pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 t := by
  change (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 s) - BitVec.ofNat 64 d = _; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, h]

private abbrev DecapsRefillPre (pl : LinkPlacement) (rbRef : MachineRegs) (sp : BitVec 64) (r extra c0 c1 c2 : Nat)
    (rho : List (BitVec 8)) (hws0 hws1 hws2 : List (BitVec 16)) (Q : SepProp) : SepProp :=
  let sA := keccakPermuteN (extra + 2) (sAbs rho r 0); let sB := keccakPermuteN (extra + 2) (sAbs rho r 1); let sC := keccakPermuteN (extra + 2) (sAbs rho r 2)
  Decaps768LoadedCtx pl ∗ regsOwn (sampleRefillRegs rbRef pl sp r sA sB sC) ∗ decapsSampleConstSlots sp rho ∗
    sampleRefillStack sp sA sB sC ∗ ptsToUninit (sp + 0x260#64) 0x250 ∗ ptsToUninit (sp + 0x770#64) 0x10 ∗ ptsToUninit (sp + 0x790#64) 0x10 ∗
    ptsToUninit (sp + 0x7b0#64) 0x10 ∗ ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE hws0) ∗ ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE hws1) ∗
    ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE hws2) ∗ ptsTo (sp + 0x4b60#64) .full (leBytes64 (BitVec.ofNat 64 c0)) ∗
    ptsTo (sp + 0x4b68#64) .full (leBytes64 (BitVec.ofNat 64 c1)) ∗ ptsTo (sp + 0x4b70#64) .full (leBytes64 (BitVec.ofNat 64 c2)) ∗
    ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ Q

private abbrev DecapsRowDoneCont (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (sp : BitVec 64)
    (r : Nat) (rho : List (BitVec 8)) (Q : SepProp) (post : BitVec 64 → SepProp) : Prop :=
  ∀ (rbDone : MachineRegs) (extraDone : Nat) (hws0' hws1' hws2' : List (BitVec 16)),
    rbDone.sp = sp → rbDone.x8 = BitVec.ofNat 64 (r + 1) → rbDone.x19 = 544#64 → rbDone.x20 = BitVec.ofNat 64 r →
    rbDone.x21 = pl.atomAddr keccakRcAtom.id → rbDone.x22 = pl.atomAddr zetasAtom.id → rbDone.x23 = (sp + 0x5160#64) + 11#64 →
    rbDone.x24 = sp + 0x16b0#64 → rbDone.x25 = sp + 0x5268#64 → rbDone.x26 = 256#64 → rbDone.x27 = sp + 0x4b60#64 →
    rbDone.x28 = sp + 0x5160#64 → rbDone.x29 = sp + 0x6500#64 →
    RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (extraDone + 3))) 256 hws0' →
    RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (extraDone + 3))) 256 hws1' →
    RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (extraDone + 3))) 256 hws2' →
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x4060#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rbDone ∗ decapsSampleConstSlots sp rho ∗ ptsToUninit (sp + 0x260#64) 0x6f0 ∗
        ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE hws0') ∗ ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE hws1') ∗
        ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE hws2') ∗ ptsTo (sp + 0x4b60#64) .full (leBytes64 256#64) ∗
        ptsTo (sp + 0x4b68#64) .full (leBytes64 256#64) ∗ ptsTo (sp + 0x4b70#64) .full (leBytes64 256#64) ∗
        ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ Q) post

local macro "decaps_match_next" pl:term:max sp:term:max rho:term:max r:term:max extra:term:max
    hws0:term:max hws1:term:max hws2:term:max raw0:term:max raw1:term:max raw2:term:max Q:term:max
    hnext:term:max hlt:term:max hcl0:term:max hcl1:term:max hcl2:term:max : tactic =>
  `(tactic| (
    sponge_match_exit $sp sampleRefillStack (fun rbE =>
      Decaps768LoadedCtx $pl ∗ regsOwn (sampleRefillRegs rbE $pl $sp $r (keccakPermuteN ($extra + 3) (sAbs $rho $r 0)) (keccakPermuteN ($extra + 3) (sAbs $rho $r 1)) (keccakPermuteN ($extra + 3) (sAbs $rho $r 2))) ∗
        decapsSampleConstSlots $sp $rho ∗ sampleRefillStack $sp (keccakPermuteN ($extra + 3) (sAbs $rho $r 0)) (keccakPermuteN ($extra + 3) (sAbs $rho $r 1)) (keccakPermuteN ($extra + 3) (sAbs $rho $r 2)) ∗
        ptsToUninit ($sp + 0x260#64) 0x250 ∗ ptsToUninit ($sp + 0x770#64) 0x10 ∗ ptsToUninit ($sp + 0x790#64) 0x10 ∗ ptsToUninit ($sp + 0x7b0#64) 0x10 ∗
        ptsTo ($sp + 0x16b0#64) .full (packHalfwordsLE $hws0) ∗ ptsTo ($sp + 0x18d0#64) .full (packHalfwordsLE $hws1) ∗ ptsTo ($sp + 0x1af0#64) .full (packHalfwordsLE $hws2) ∗
        ptsTo ($sp + 0x4b60#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled $raw0))) ∗ ptsTo ($sp + 0x4b68#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled $raw1))) ∗
        ptsTo ($sp + 0x4b70#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled $raw2))) ∗ ptsToUninit ($sp + 0x5160#64) 0x1f8 ∗ ptsToUninit ($sp + 0x5800#64) 0x5e8 ∗ $Q);
    exact $hnext _ _ _ _ $hws0 $hws1 $hws2 $hlt $hcl0 $hcl1 $hcl2))

set_option maxHeartbeats 800000 in
attribute [local irreducible] dualLane keccakF1600 sAbs keccakPermuteN in
private theorem decaps_refill_cut {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rbRef : MachineRegs) {sp : BitVec 64} {r extra c0 c1 c2 : Nat}
    {rho : List (BitVec 8)} {hws0 hws1 hws2 : List (BitVec 16)} {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hcl0_in : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3))) c0 hws0)
    (hcl1_in : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3))) c1 hws1)
    (hcl2_in : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3))) c2 hws2)
    (hcut : ∀ P_mid : SepProp,
      (∀ (post' : BitVec 64 → SepProp), DecapsRowDoneCont onExit pl sp r rho Q post' →
        (∀ (rbNext : MachineRegs) (c0' c1' c2' : Nat) (hws0' hws1' hws2' : List (BitVec 16)),
          (c0' < 256 ∨ c1' < 256 ∨ c2' < 256) →
          RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 4))) c0' hws0' →
          RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 4))) c1' hws1' →
          RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 4))) c2' hws2' →
          Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x6380#64)
            (DecapsRefillPre pl rbNext sp r (extra + 1) c0' c1' c2' rho hws0' hws1' hws2' Q) post') →
        Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x63e0#64) P_mid post') →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x63e0#64) P_mid post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x6380#64)
      (DecapsRefillPre pl rbRef sp r extra c0 c1 c2 rho hws0 hws1 hws2 Q) post := by
  dsimp only [DecapsRefillPre, sampleRefillRegs, sampleRefillStack]; keccak_open_scratches
  decaps_with_sub (decaps_ctx_rc pl); decaps_with_sub (decapsCtx_neonCode pl); decaps_with_sub (cal_b6 pl)
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x6380#64 = (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6380#64)).atomAddr (subAtom 358 b6Bytes).id from rfl]
  sponge_focus_offs_ext sp [0x4d0, 0x510, 0x520, 0x560, 0x570, 0x610, 0x620, 0x6b0, 0x6c0, 0x750, 0x780, 0x870, 0x8f0, 0x940]
  intro R_b6 hR_b6; ntt768_chunk_steps (latch := false) to 0x60
  refine Reaches.mono_pre (sepConj_elim_right _ _) ?_; refill_unfocus hR_b6
  rw [dec_end pl 358 0x6380 0x60 0x63e0 b6Bytes]; refine hcut _ fun post' hdone hnext => ?_
  decaps_sponge_step_loop step_dec6_loop dec6Regs dec6EntryStack pl sp (keccakPermuteN (extra + 2) (sAbs rho r 0)) (keccakPermuteN (extra + 2) (sAbs rho r 1)) hsp
  · intro rbS6; dsimp only [dec6Regs, dec6ExitStack]; keccak_open_scratches; decaps_with_sub (cal_b7a pl)
    rw [show pl.atomAddr decapsulateNeonAtom.id + 0x66f8#64 = (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x66f8#64)).atomAddr (subAtom 359 b7aBytes).id from rfl]
    sponge_focus_offs_ext sp [0x4d0, 0x4e0, 0x4f0, 0x500, 0x510, 0x520, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x600, 0x610, 0x620, 0x650, 0x660, 0x750, 0x760, 0x780, 0x7a0, 0x7c0, 0x7d0, 0x7e0, 0x7f0, 0x800, 0x820, 0x830, 0x860, 0x8a0, 0x8c0, 0x8e0, 0x8f0, 0x900, 0x940]
    intro R_b7a hR_b7a; ntt768_chunk_steps (latch := false) to 0xb4; refine Reaches.mono_pre (sepConj_elim_right _ _) ?_; refill_unfocus hR_b7a
    rw [dec_end pl 359 0x66f8 0xb4 0x67ac b7aBytes]; decaps_with_sub (cal_b7b pl)
    rw [show pl.atomAddr decapsulateNeonAtom.id + 0x67ac#64 = (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x67ac#64)).atomAddr (subAtom 360 b7bBytes).id from rfl]
    sponge_focus_offs_ext sp [0x4b0, 0x4c0, 0x530, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x630, 0x640, 0x670, 0x680, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x710, 0x720, 0x730, 0x740, 0x810, 0x840, 0x880, 0x890, 0x8b0, 0x8d0, 0x910]
    intro R_b7b hR_b7b; ntt768_chunk_steps (latch := false) to 0xb4; refine Reaches.mono_pre (sepConj_elim_right _ _) ?_; refill_unfocus hR_b7b
    rw [dec_end pl 360 0x67ac 0xb4 0x6860 b7bBytes]
    decaps_sponge_step_loop step_dec7_loop dec7Regs dec7EntryStack pl sp (keccakPermuteN (extra + 2) (sAbs rho r 2)) (keccakPermuteN (extra + 2) (sAbs rho r 2)) hsp
    · intro rbS7; dsimp only [dec7Regs, dec7ExitStack]
      refine Reaches.mono_pre (sepConj_elim_right _ _) (Reaches.mono_pre (sepConj_elim_right _ _) ?_)
      keccak_open_scratches; decaps_split_uninit_5160 sp; decaps_with_sub (cal_uref pl)
      rw [show pl.atomAddr decapsulateNeonAtom.id + 0x6b8c#64 = (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6b8c#64)).atomAddr (subAtom 361 uRefBytes).id from rfl]
      sponge_focus_offs_ext sp [0x4b0, 0x4c0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x630, 0x640, 0x650, 0x660, 0x670, 0x680, 0x6e0, 0x6f0, 0x700, 0x710, 0x720, 0x730, 0x7c0, 0x7d0, 0x820, 0x850, 0x870, 0x930, 0x5160, 0x5170, 0x5180, 0x5190, 0x51a0, 0x51b0, 0x51c0, 0x51d0, 0x51e0, 0x51f0, 0x5200, 0x5208, 0x5218, 0x5228, 0x5238, 0x5248, 0x5258, 0x5268, 0x5288, 0x52a8, 0x52b0, 0x52c0, 0x52d0, 0x52e0, 0x52f0, 0x5300, 0x5310, 0x5320, 0x5330, 0x5340, 0x5350]
      intro R_ur hR_ur; ntt768_chunk_steps (latch := false) to 0x128; refine Reaches.mono_pre (sepConj_elim_right _ _) ?_; refill_unfocus hR_ur
      rw [dec_end pl 361 0x6b8c 0x128 0x6cb4 uRefBytes]
      sponge_norm_rate_stores_arr sp 0x5160 0x5358
      sponge_fold_rate168_arr sp 0x5160 (keccakF1600 (keccakPermuteN (extra + 2) (sAbs rho r 0)))
      sponge_fold_rate168_arr sp 0x5208 (keccakF1600 (keccakPermuteN (extra + 2) (sAbs rho r 1)))
      sponge_fold_rate168_arr sp 0x52b0 (keccakF1600 (keccakPermuteN (extra + 2) (sAbs rho r 2)))
      rw [rate_eq_shake128BlockAt rho r 0 extra, rate_eq_shake128BlockAt rho r 1 extra, rate_eq_shake128BlockAt rho r 2 extra]
      decaps_focus_with_ctx sp [0x16b0, 0x18d0, 0x1af0, 0x4b60, 0x4b68, 0x4b70, 0x5160, 0x5208, 0x52b0]
      intro R_rej hR_rej; decaps_with_sub (cal_rej_ref_hdr pl)
      rw [show pl.atomAddr decapsulateNeonAtom.id + 0x6cb4#64 = (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6cb4#64)).atomAddr (subAtom 362 rejRefHdrBytes).id from rfl]
      sponge_focus_offs_ext sp [0x4b60]; intro R_rr0 hR_rr0; ntt768_chunk_steps to 0x2c; sym_step
      refine Reaches.mono_pre (sepConj_elim_right _ _) ?_; subst hR_rr0; rw [dec_rej_go pl]
      decaps_with_sub ((decapsCtx_neonCode pl).trans (codeAtomLoaded_rejDec_extra pl)); grab_regs_own rbRej0
      refine reaches_of_entails (step_rej_chunks_ed_aligned (pl := shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6ce4#64))
        (dq := .full) (slotPtr := sp + 0x16b0#64) (bufPtr := sp + 0x5160#64) (sampled := c0) (hws := hws0)
        (buf := shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3)) rbRej0 6 (by dsimp only [rbRej0]) (by dsimp only [rbRej0])
        (by dsimp only [rbRej0]; bv_omega) (by dsimp only [rbRej0]; rfl) (Nat.le_trans hcl0_in.sampled_le_256 (by decide)) (by decide) hcl0_in.1.1
        (by rw [shake128BlockAt_length]) (by rw [shake128BlockAt_length]; decide) fun _ _ _ _ _ _ => ?_) (by sep_cancel; exact Entails.refl _)
      dsimp only [rejEncDecRegs, rbRej0]; repeat rw [add_eq_hadd]; repeat rw [BitVec.add_assoc]; try dsimp only [BitVec.reduceAdd]
      have hraw0_inv := rej_refill_raw_inv hcl0_in
      generalize rejChunksFoldPure (shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3)) 7 c0 hws0 = res0 at hraw0_inv ⊢
      rcases res0 with ⟨raw0, hws0'⟩; dsimp only at hraw0_inv ⊢
      have hraw0_le : raw0 ≤ 271 := by rcases hraw0_inv.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
      decaps_with_sub (cal_rej_ref_hdr pl); rw [dec_rej_ret pl]
      sponge_focus_offs_ext sp [0x4b60, 0x4b68]; intro R_rr1 hR_rr1; ntt768_chunk_steps to 0x10; sym_branch hbr_c1
      · exfalso; change (1#64 == 3#64) = true at hbr_c1; exact absurd hbr_c1 (by decide)
      · try rw [← off_4b68 sp]; ntt768_chunk_steps to 0x2c; try rw [off_4b68 sp]; sym_step
        refine Reaches.mono_pre (sepConj_elim_right _ _) ?_; subst hR_rr1; rw [dec_rej_go pl]
        repeat rw [add_eq_hadd]; repeat rw [BitVec.add_assoc]; try dsimp only [BitVec.reduceAdd]; grab_regs_own rbRej1
        refine reaches_of_entails (step_rej_chunks_ed_aligned (pl := shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6ce4#64))
          (dq := .full) (slotPtr := sp + 0x18d0#64) (bufPtr := sp + 0x5208#64) (sampled := c1) (hws := hws1)
          (buf := shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3)) rbRej1 6 (by dsimp only [rbRej1]) (by dsimp only [rbRej1])
          (by dsimp only [rbRej1]; bv_omega) (by dsimp only [rbRej1]; rfl) (Nat.le_trans hcl1_in.sampled_le_256 (by decide)) (by decide) hcl1_in.1.1
          (by rw [shake128BlockAt_length]) (by rw [shake128BlockAt_length]; decide) fun _ _ _ _ _ _ => ?_) (by sep_cancel; exact Entails.refl _)
        dsimp only [rejEncDecRegs, rbRej1]; repeat rw [BitVec.add_assoc]
        have hraw1_inv := rej_refill_raw_inv hcl1_in
        generalize rejChunksFoldPure (shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3)) 7 c1 hws1 = res1 at hraw1_inv ⊢
        rcases res1 with ⟨raw1, hws1'⟩; dsimp only at hraw1_inv ⊢
        have hraw1_le : raw1 ≤ 271 := by rcases hraw1_inv.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
        decaps_with_sub (cal_rej_ref_hdr pl); rw [dec_rej_ret pl]
        sponge_focus_offs_ext sp [0x4b68, 0x4b70]; intro R_rr2 hR_rr2
        try rw [← off_4b68 sp]; ntt768_chunk_steps to 0x10; try rw [off_4b68 sp]; sym_branch hbr_c2
        · exfalso; change (2#64 == 3#64) = true at hbr_c2; exact absurd hbr_c2 (by decide)
        · try rw [← off_4b70 sp]; ntt768_chunk_steps to 0x2c; try rw [off_4b70 sp]; sym_step
          refine Reaches.mono_pre (sepConj_elim_right _ _) ?_; subst hR_rr2; rw [dec_rej_go pl]
          repeat rw [add_eq_hadd]; repeat rw [BitVec.add_assoc]; try dsimp only [BitVec.reduceAdd]; grab_regs_own rbRej2
          refine reaches_of_entails (step_rej_chunks_ed_aligned (pl := shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6ce4#64))
            (dq := .full) (slotPtr := sp + 0x1af0#64) (bufPtr := sp + 0x52b0#64) (sampled := c2) (hws := hws2)
            (buf := shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3)) rbRej2 6 (by dsimp only [rbRej2]) (by dsimp only [rbRej2]; bv_omega)
            (by dsimp only [rbRej2]; bv_omega) (by dsimp only [rbRej2]; rfl) (Nat.le_trans hcl2_in.sampled_le_256 (by decide)) (by decide) hcl2_in.1.1
            (by rw [shake128BlockAt_length]) (by rw [shake128BlockAt_length]; decide) fun _ _ _ _ _ _ => ?_) (by sep_cancel; exact Entails.refl _)
          dsimp only [rejEncDecRegs, rbRej2]; repeat rw [BitVec.add_assoc]
          have hraw2_inv := rej_refill_raw_inv hcl2_in
          generalize rejChunksFoldPure (shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3)) 7 c2 hws2 = res2 at hraw2_inv ⊢
          rcases res2 with ⟨raw2, hws2'⟩; dsimp only at hraw2_inv ⊢
          have hraw2_le : raw2 ≤ 271 := by rcases hraw2_inv.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
          decaps_with_sub (cal_rej_ref_hdr pl); rw [dec_rej_ret pl]
          sponge_focus_offs_ext sp [0x4b70]; intro R_rr3 hR_rr3
          try rw [← off_4b70 sp]; ntt768_chunk_steps to 0x10; try rw [off_4b70 sp]; sym_branch hbr_c3
          · refine Reaches.mono_pre (sepConj_elim_right _ _) ?_; subst hR_rr3; sponge_drop_rej_sub; subst hR_rej
            rw [dec_end pl 362 0x6cb4 0x334 0x6fe8 rejRefHdrBytes]
            sponge_norm_uninit_lits; sponge_free_range sp 0x5160 0x5358
            have hcl0 := RejSlotRawInv.clamp hraw0_inv
            have hcl1 := RejSlotRawInv.clamp hraw1_inv
            have hcl2 := RejSlotRawInv.clamp hraw2_inv
            decaps_with_sub (cal_clamp_ref pl)
            rw [show pl.atomAddr decapsulateNeonAtom.id + 0x6fe8#64 = (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6fe8#64)).atomAddr (subAtom 363 clampRefBytes).id from rfl]
            sponge_focus_offs_ext sp [0x4e0, 0x4f0, 0x500, 0x530, 0x540, 0x550, 0x580, 0x590, 0x5a0, 0x690, 0x6a0, 0x6d0, 0x740, 0x760, 0x7a0, 0x7e0, 0x7f0, 0x800, 0x810, 0x830, 0x840, 0x880, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x8e0, 0x900, 0x910, 0x940, 0x4b60, 0x4b68, 0x4b70]
            intro R_clr hR_clr
            ntt768_chunk_steps (latch := false) to 0x28; repeat rw [readReg64_gpr9]; rw [csel_clampSampled hraw0_le]
            ntt768_chunk_steps (latch := false) to 0x38; repeat rw [readReg64_gpr10]; rw [csel_clampSampled hraw1_le]
            ntt768_chunk_steps (latch := false) to 0x68; ntt768_chunk_steps (latch := false) to 0x98; ntt768_chunk_steps (latch := false) to 0xac
            repeat rw [readReg64_gpr11]; rw [csel_clampSampled hraw2_le]; ntt768_chunk_steps (latch := false) to 0xc0
            sym_branch hbr_cl2 <;> repeat rw [readReg64_gpr11] at hbr_cl2
            · refine Reaches.mono_pre (sepConj_elim_right _ _) ?_; subst hR_clr
              rw [dec_sub pl 363 0x6fe8 0xc68 0x6380 clampRefBytes, keccakF1600_permuteN, keccakF1600_permuteN, keccakF1600_permuteN, show (extra + 2) + 1 = extra + 3 from rfl, hx23_norm1 sp]
              decaps_match_next pl sp rho r extra hws0' hws1' hws2' raw0 raw1 raw2 Q hnext (Or.inr (Or.inr (clamp_lt256_of_blo hraw2_le hbr_cl2))) hcl0 hcl1 hcl2
            · have hc2_eq := clamp_eq256_of_not_blo hraw2_le hbr_cl2
              ntt768_chunk_steps (latch := false) to 0xc8
              sym_branch hbr_cl1 <;> repeat rw [readReg64_gpr10] at hbr_cl1
              · have hc1_eq := clamp_eq256_of_bhs hraw1_le hbr_cl1
                refine Reaches.mono_pre (sepConj_elim_right _ _) ?_; subst hR_clr
                rw [dec_sub pl 363 0x6fe8 0xc70 0x6378 clampRefBytes, keccakF1600_permuteN, keccakF1600_permuteN, keccakF1600_permuteN, show (extra + 2) + 1 = extra + 3 from rfl]
                decaps_focus_with_ctx sp []; intro R_tl hR_tl; rw [hx23_norm1 sp]; grab_regs_own rbTail
                refine reaches_of_entails
                  (step_clamp_c0_tail (Q := R_tl) rbTail hraw0_le rfl (fun pst' hc0_eq => ?_) (fun _ hc0_lt => ?_)) (by sponge_perm)
                · subst hR_tl; rw [hc0_eq] at hcl0 ⊢; rw [hc1_eq] at hcl1 ⊢; rw [hc2_eq] at hcl2 ⊢
                  sponge_norm_uninit_lits; sponge_free_range sp 0x260 0x950
                  exact Reaches.mono_pre (by sponge_perm)
                    (hdone { rbTail with pstate := pst' } (extra + 1) hws0' hws1' hws2' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcl0 hcl1 hcl2)
                · subst hR_tl; dsimp only [rbTail]
                  decaps_match_next pl sp rho r extra hws0' hws1' hws2' raw0 raw1 raw2 Q hnext (Or.inl hc0_lt) hcl0 hcl1 hcl2
              · have hc1_lt := clamp_lt256_of_not_bhs hraw1_le hbr_cl1
                sym_step; refine Reaches.mono_pre (sepConj_elim_right _ _) ?_; subst hR_clr
                rw [dec_sub pl 363 0x6fe8 0xc68 0x6380 clampRefBytes, keccakF1600_permuteN, keccakF1600_permuteN, keccakF1600_permuteN, show (extra + 2) + 1 = extra + 3 from rfl, hx23_norm1 sp]
                decaps_match_next pl sp rho r extra hws0' hws1' hws2' raw0 raw1 raw2 Q hnext (Or.inr (Or.inl hc1_lt)) hcl0 hcl1 hcl2
          · exfalso; change (3#64 == 3#64) = false at hbr_c3; exact absurd hbr_c3 (by decide)

private def DecapsLoopInv (pl : LinkPlacement) (sp : BitVec 64) (rho : List (BitVec 8)) (Q : SepProp) (r extra : Nat) : SepProp :=
  ∃ₛ (rbRef : MachineRegs) (c0 c1 c2 : Nat) (hws0 hws1 hws2 : List (BitVec 16)),
    ⌜RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3))) c0 hws0 ∧
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3))) c1 hws1 ∧
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3))) c2 hws2⌝ ∗
    DecapsRefillPre pl rbRef sp r extra c0 c1 c2 rho hws0 hws1 hws2 Q

private theorem pack_decapsLoopInv {pl : LinkPlacement} {sp : BitVec 64} {r extra c0 c1 c2 : Nat}
    {rho : List (BitVec 8)} {Q : SepProp} {rbRef : MachineRegs} {hws0 hws1 hws2 : List (BitVec 16)}
    (hcl0 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3))) c0 hws0)
    (hcl1 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3))) c1 hws1)
    (hcl2 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3))) c2 hws2) :
    Reaches (fun _ => False) (pl.atomAddr decapsulateNeonAtom.id + 0x6380#64) (DecapsRefillPre pl rbRef sp r extra c0 c1 c2 rho hws0 hws1 hws2 Q)
      (fun pc => ⌜pc = pl.atomAddr decapsulateNeonAtom.id + 0x6380#64⌝ ∗ DecapsLoopInv pl sp rho Q r extra) := by
  refine Reaches.mono_pre (pure_sepConj_intro_left rfl ?_)
    (Reaches.refl_post (fun _ => False) (pl.atomAddr decapsulateNeonAtom.id + 0x6380#64)
      (fun pc => ⌜pc = pl.atomAddr decapsulateNeonAtom.id + 0x6380#64⌝ ∗ DecapsLoopInv pl sp rho Q r extra))
  unfold DecapsLoopInv
  refine Entails.trans ?_ (sepExists_intro _ rbRef); refine Entails.trans ?_ (sepExists_intro _ c0)
  refine Entails.trans ?_ (sepExists_intro _ c1); refine Entails.trans ?_ (sepExists_intro _ c2)
  refine Entails.trans ?_ (sepExists_intro _ hws0); refine Entails.trans ?_ (sepExists_intro _ hws1)
  refine Entails.trans ?_ (sepExists_intro _ hws2); exact pure_sepConj_intro_left ⟨hcl0, hcl1, hcl2⟩ Entails.rfl

private theorem decaps_loop_mid {pl : LinkPlacement} {sp : BitVec 64} {r : Nat}
    {rho : List (BitVec 8)} {Q : SepProp} (hsp : sp.toNat % 16 = 0) (hdiv : ¬ RowTerm3 rho r) (extra : Nat) :
    Reaches (fun _ => False) (pl.atomAddr decapsulateNeonAtom.id + 0x6380#64) (DecapsLoopInv pl sp rho Q r extra)
      (fun pc => ⌜pc = pl.atomAddr decapsulateNeonAtom.id + 0x63e0#64⌝ ∗
        IncLoopMid (pl.atomAddr decapsulateNeonAtom.id + 0x63e0#64) (pl.atomAddr decapsulateNeonAtom.id + 0x6380#64) (DecapsLoopInv pl sp rho Q r (extra + 1))) := by
  conv in DecapsLoopInv pl sp rho Q r extra => unfold DecapsLoopInv
  refine Reaches.exists_left fun rbRef => Reaches.exists_left fun c0 => Reaches.exists_left fun c1 =>
    Reaches.exists_left fun c2 => Reaches.exists_left fun hws0 => Reaches.exists_left fun hws1 =>
    Reaches.exists_left fun hws2 => Reaches.pure_left fun ⟨hcl0, hcl1, hcl2⟩ => ?_
  exact decaps_refill_cut rbRef hsp hcl0 hcl1 hcl2 fun _ hrest => reaches_cut_incLoopMid (hrest _
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc0 hc1 hc2 => False.elim (false_of_not_rowTerm3_clamped256 hdiv hc0 hc1 hc2))
    fun _ _ _ _ _ _ _ _ hc0 hc1 hc2 => pack_decapsLoopInv hc0 hc1 hc2)

private theorem decaps_refill_fuel_row {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fuel maxWit : Nat) (rbRef : MachineRegs) {sp : BitVec 64} {r extra c0 c1 c2 : Nat}
    {rho : List (BitVec 8)} {hws0 hws1 hws2 : List (BitVec 16)} {Q : SepProp} {post : BitVec 64 → SepProp} (hsp : sp.toNat % 16 = 0)
    (hw0 : ∃ w0 ≤ maxWit, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (w0 + 3))).length)
    (hw1 : ∃ w1 ≤ maxWit, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (w1 + 3))).length)
    (hw2 : ∃ w2 ≤ maxWit, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (w2 + 3))).length)
    (hfuel : maxWit + 1 - extra ≤ fuel) (hlt : c0 < 256 ∨ c1 < 256 ∨ c2 < 256)
    (hcl0 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3))) c0 hws0)
    (hcl1 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3))) c1 hws1)
    (hcl2 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3))) c2 hws2)
    (hdone : DecapsRowDoneCont onExit pl sp r rho Q post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x6380#64) (DecapsRefillPre pl rbRef sp r extra c0 c1 c2 rho hws0 hws1 hws2 Q) post := by
  have hex_lt : extra < maxWit := by
    rcases hlt with hc0 | hc1 | hc2
    · rcases hw0 with ⟨w0, hw0_le, hw0_ge⟩; exact Nat.lt_of_lt_of_le (extra_lt_of_lt256 (hcl0.lt256_iff.mp hc0) hw0_ge) hw0_le
    · rcases hw1 with ⟨w1, hw1_le, hw1_ge⟩; exact Nat.lt_of_lt_of_le (extra_lt_of_lt256 (hcl1.lt256_iff.mp hc1) hw1_ge) hw1_le
    · rcases hw2 with ⟨w2, hw2_le, hw2_ge⟩; exact Nat.lt_of_lt_of_le (extra_lt_of_lt256 (hcl2.lt256_iff.mp hc2) hw2_ge) hw2_le
  cases fuel with
  | zero => omega
  | succ f =>
    exact decaps_refill_cut rbRef hsp hcl0 hcl1 hcl2 fun _ hrest => hrest post hdone fun rbNext c0' c1' c2' hws0' hws1' hws2' hlt' hcl0' hcl1' hcl2' =>
      decaps_refill_fuel_row f maxWit rbNext hsp hw0 hw1 hw2 (by omega) hlt' hcl0' hcl1' hcl2' hdone

/-! ## 2. Terminating Prefix Rows (`r < 2`), Entry (`mlkemDecapsSym -> +0x42f4`), & `stop_diverge_loop` -/

set_option maxHeartbeats 1600000 in
attribute [local irreducible] PolyVec128 dualLane keccakF1600 sAbs in
private theorem step_decaps_term_row_lt2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (rbP : MachineRegs) {sp rowBase : BitVec 64} {r : Nat}
    {rho : List (BitVec 8)} {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hr : r < 2) (hrho : rho.length = 32) (hterm : RowTerm3 rho r)
    (hrowBase : rowBase = sp + BitVec.ofNat 64 (0x34d0 + 0x600 * r))
    (hcont : ∀ rbNext : MachineRegs, Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x42f4#64)
      (Decaps768LoadedCtx pl ∗ regsOwn (decapsOuterRegs rbNext pl sp (BitVec.ofNat 64 (r + 1))) ∗
        decapsSampleConstSlots sp rho ∗ ptsToUninit (sp + 0x260#64) 0x6f0 ∗ ptsToUninit (sp + 0x16b0#64) 0x660 ∗
        ptsToUninit (sp + 0x4b60#64) 0x18 ∗ ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ Q) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x42f4#64)
      (Decaps768LoadedCtx pl ∗ regsOwn (decapsOuterRegs rbP pl sp (BitVec.ofNat 64 r)) ∗
        decapsSampleConstSlots sp rho ∗ ptsToUninit (sp + 0x260#64) 0x6f0 ∗ ptsToUninit (sp + 0x16b0#64) 0x660 ∗
        ptsToUninit (sp + 0x4b60#64) 0x18 ∗ ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ ptsToUninit (sp + 0x5800#64) 0x5e8 ∗
        ptsToUninit rowBase 0x600 ∗ Q) post := by
  obtain ⟨maxWit, hw0, hw1, hw2⟩ := rowTerm3_witnesses hterm
  have hdone : DecapsRowDoneCont onExit pl sp r rho (ptsToUninit rowBase 0x600 ∗ Q) post := by
    intro rbDone exD hws0 hws1 hws2 hspD hx8D hx19D hx20D hx21D hx22D hx23D hx24D hx25D hx26D hx27D hx28D hx29D hc0 hc1 hc2
    exact Reaches.mono_pre (by drop_frame)
      (step_row_copy (rowBase := rowBase) (r := r) (extra := exD)
        (Q := ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ Q)
        hsp hsp_bnd (by omega) hrho hrowBase hspD hx8D hx19D hx20D hx21D hx22D hx23D hx24D hx25D hx26D hx27D hx28D hx29D hc0 hc1 hc2
        (fun _ _ _ _ rbNext _ _ _ _ _ _ => Reaches.mono_pre (by drop_frame) (hcont rbNext))
        (fun h2 => absurd h2 (by omega)))
  refine Reaches.mono_pre (by sep_perm)
    (step_sample_sponge6 (Q := ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ (ptsToUninit rowBase 0x600 ∗ Q))
      hpl rbP hsp hsp_bnd (by omega) hrho fun rbEnd =>
      step_sample_init (Q := ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ (ptsToUninit rowBase 0x600 ∗ Q))
        rbEnd hsp hsp_bnd (by omega)
        (fun rbD hws0 hws1 hws2 hsp' hx8 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hc0 hc1 hc2 =>
          Reaches.mono_pre (by sep_perm)
            (hdone rbD 0 hws0 hws1 hws2 hsp' hx8 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hc0 hc1 hc2))
        fun rbRef c0 c1 c2 hws0 hws1 hws2 hlt hcl0 hcl1 hcl2 =>
          Reaches.mono_pre (by dsimp only [DecapsRefillPre, keccakPermuteN]; sep_perm)
            (decaps_refill_fuel_row (maxWit + 1) maxWit rbRef (extra := 0) hsp hw0 hw1 hw2 (by omega) hlt hcl0 hcl1 hcl2 hdone))

attribute [local irreducible] dualLane keccakF1600 sAbs in
private theorem step_decaps_div_row_enter {pl : LinkPlacement} (hpl : Decaps768Placement pl)
    (rbP : MachineRegs) {sp : BitVec 64} {r : Nat} {rho : List (BitVec 8)} {Q : SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hr : r < 3) (hrho : rho.length = 32) (hdiv : ¬ RowTerm3 rho r) :
    Reaches (fun _ => False) (pl.atomAddr decapsulateNeonAtom.id + 0x42f4#64)
      (Decaps768LoadedCtx pl ∗ regsOwn (decapsOuterRegs rbP pl sp (BitVec.ofNat 64 r)) ∗
        decapsSampleConstSlots sp rho ∗ ptsToUninit (sp + 0x260#64) 0x6f0 ∗ ptsToUninit (sp + 0x16b0#64) 0x660 ∗
        ptsToUninit (sp + 0x4b60#64) 0x18 ∗ ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ Q)
      (fun pc => ⌜pc = pl.atomAddr decapsulateNeonAtom.id + 0x6380#64⌝ ∗ DecapsLoopInv pl sp rho emp r 0) := by
  refine Reaches.mono_pre (by drop_frame)
    (step_sample_sponge6 (Q := ptsToUninit (sp + 0x5160#64) 0x1f8) hpl rbP hsp hsp_bnd hr hrho fun rbEnd =>
      step_sample_init (Q := ptsToUninit (sp + 0x5160#64) 0x1f8) rbEnd hsp hsp_bnd hr
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc0 hc1 hc2 => False.elim (false_of_not_rowTerm3_clamped256 hdiv hc0 hc1 hc2))
        fun rbRef c0 c1 c2 hws0 hws1 hws2 _ hcl0 hcl1 hcl2 =>
          Reaches.mono_pre (by dsimp only [DecapsRefillPre, keccakPermuteN]; drop_frame)
            (pack_decapsLoopInv (rbRef := rbRef) (Q := emp) hcl0 hcl1 hcl2))

set_option maxHeartbeats 800000 in
attribute [local irreducible] poly16ToBytes in
private theorem step_decaps_to_42f4 {pl : LinkPlacement} (hpl : Decaps768Placement pl)
    {rb0 : MachineRegs} {stackNeed : Nat} {dqDk dqCt1 dqCt2 : Dfrac}
    {dkVec : List.Vector (BitVec 8) 2400} {ct1Bs ct2Bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hstack : 27088 ≤ stackNeed)
    (hct1 : ct1Bs.length = 960) (hct2 : ct2Bs.length = 128)
    (hcont : ∀ rbP : MachineRegs,
      let sp := rb0.sp - 25952#64
      let rho := (dkVec.toList.drop 2304).take 32
      sp.toNat % 16 = 0 → sp.toNat + 0x6560 ≤ 2 ^ 64 →
      Reaches (fun _ => False) (pl.atomAddr decapsulateNeonAtom.id + 0x42f4#64)
        (Decaps768LoadedCtx pl ∗ regsOwn (decapsOuterRegs rbP pl sp 0#64) ∗
          decapsSampleConstSlots sp rho ∗ ptsToUninit (sp + 0x260#64) 0x6f0 ∗ ptsToUninit (sp + 0x16b0#64) 0x660 ∗
          ptsToUninit (sp + 0x4b60#64) 0x18 ∗ ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ ptsToUninit (sp + 0x5800#64) 0x5e8 ∗
          ptsToUninit (sp + 0x34d0#64) 0x600 ∗ ptsToUninit (sp + 0x3ad0#64) 0x600) post) :
    Reaches (fun _ => False) (pl.symAddr mlkemDecapsSym)
      (Decaps768LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗
        ptsTo rb0.x0 dqDk dkVec.toList ∗ ptsTo rb0.x1 dqCt1 ct1Bs ∗ ptsTo rb0.x2 dqCt2 ct2Bs) post := by
  change Reaches _ (pl.symAddr Decaps768Defs.mlkemDecapsSym) _ _
  rw [hpl.sym_decaps]
  have hdk_len : dkVec.toList.length = 2400 := dkVec.toList_length
  have hne_dk : dkVec.toList ≠ [] := by intro h; simp [h] at hdk_len
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ptsTo rb0.x0 dqDk dkVec.toList ∗
    (Decaps768LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗ ptsTo rb0.x1 dqCt1 ct1Bs ∗ ptsTo rb0.x2 dqCt2 ct2Bs)) ?_
  refine Reaches_ptsTo_va_bound hne_dk fun hdk_va => ?_
  have hdk_bnd : rb0.x0.toNat + 2400 ≤ 2 ^ 64 := Nat.le_trans (hdk_len ▸ hdk_va) (by decide)
  have hcode_w : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded decapsulateWrapperAtom pl := by
    dsimp only [Decaps768LoadedCtx]; sep_cancel
  have hdup_w :
      (ptsTo rb0.x0 dqDk dkVec.toList ∗ (Decaps768LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗ ptsTo rb0.x1 dqCt1 ct1Bs ∗ ptsTo rb0.x2 dqCt2 ct2Bs)) ⊢
      (CodeAtomLoaded decapsulateWrapperAtom pl ∗ Decaps768LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗
        ptsTo rb0.x0 dqDk dkVec.toList ∗ ptsTo rb0.x1 dqCt1 ct1Bs ∗ ptsTo rb0.x2 dqCt2 ct2Bs) := by
    refine Entails.trans (by sep_perm : _ ⊢ Decaps768LoadedCtx pl ∗
      (regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗ ptsTo rb0.x0 dqDk dkVec.toList ∗ ptsTo rb0.x1 dqCt1 ct1Bs ∗ ptsTo rb0.x2 dqCt2 ct2Bs)) ?_
    conv_lhs => rw [pers_dup (Decaps768LoadedCtx pl)]
    rw [sepConj_assoc]
    exact sepConj_mono_left _ hcode_w
  refine Reaches.mono_pre hdup_w ?_
  sym_steps 4
  refine Reaches.mono_pre (by drop_frame : _ ⊢ Decaps768LoadedCtx pl ∗ regsOwn _ ∗
    (StackBelow rb0.sp stackNeed ∗ ptsTo rb0.x0 dqDk dkVec.toList ∗ ptsTo rb0.x1 dqCt1 ct1Bs ∗ ptsTo rb0.x2 dqCt2 ct2Bs)) ?_
  refine step_atom_jump26_enter hcode_w
    (r := { offset := 0x10, kind := .jump26, target := .atom decapsulateNeonAtom.id 0, addend := 0 })
    (by decide) rfl rfl rfl hpl.ven_wrapper (by decide) (by decide) ?_
  simp only [LinkPlacement.targetBase, BitVec.add_zero]
  let rbW : MachineRegs := { rb0 with x0 := rb0.x8, x1 := rb0.x0, x2 := rb0.x1, x3 := rb0.x2 }
  refine reaches_frame
    (step_decaps_decode hpl rbW (sretPtr := rb0.x8) (dkPtr := rb0.x0) (ct1Ptr := rb0.x1) (ct2Ptr := rb0.x2)
      (cap := stackNeed) (dqDk := dqDk) (dqCt1 := dqCt1) (dqCt2 := dqCt2)
      hsp0 (by omega) hdk_len hct1 hct2 rfl rfl rfl rfl
      fun sp s0 s1 s2 u0 u1 u2 vPoly rb1 hsp_sub _ hsp_al hsp_hi
        hs0_b hs0_r hs1_b hs1_r hs2_b hs2_r hu0_b hu0_r hu1_b hu1_r hu2_b hu2_r hv_b hv_r
        r1_sp r1_22 r1_25 r1_28 r1_29 => ?_)
    (by sep_cancel; exact Entails.rfl)
  dsimp only [rbW] at hsp_sub
  subst hsp_sub
  dsimp only [DecapsDecodeSpills, DecapsDecodeUninit]
  refine reaches_frame
    (step_cpaDec hpl (keccak_neon_holds hpl.toKeccakNeonPlacement) rb1 (sp := rb0.sp - 25952#64) (dkPtr := rb0.x0)
      (cap := stackNeed - 25952) (dqDk := dqDk) s0 s1 s2 u0 u1 u2 vPoly
      (by omega) hdk_len hct1 hct2 hsp_al hsp_hi r1_sp r1_29
      hs0_b hs0_r hs1_b hs1_r hs2_b hs2_r hu0_b hu0_r hu1_b hu1_r hu2_b hu2_r hv_b hv_r
      fun _ _ _ rb2 _ _ _ _ _ _ _ r2_sp r2_22 r2_24 r2_25 _ _ r2_28 r2_29 => ?_)
    (by sep_cancel; exact Entails.rfl)
  let sp := rb0.sp - 25952#64
  have hm260_pre : (ptsToUninit (sp + 0x260#64) 0x590 ∗ ptsToUninit (sp + 0x7f0#64) 0x30) = ptsToUninit (sp + 0x260#64) 0x5c0 := by
    rw [decaps_uninit_eq_sizes sp 0x260 0x5c0 [0x590, 0x30] rfl]; dsimp only [decapsUninitSizes, Nat.reduceAdd]
  have hp16b0 : ptsToUninit (sp + 0x16b0#64) 0x1820 = (ptsToUninit (sp + 0x16b0#64) 0x660 ∗ ptsToUninit (sp + 0x1d10#64) 0x11c0) :=
    uninit_split_at sp 0x16b0 0x660 0x11c0 (by decide)
  have hp34d0 : ptsToUninit (sp + 0x34d0#64) 0x1200 =
      (ptsToUninit (sp + 0x34d0#64) 0x600 ∗ ptsToUninit (sp + 0x3ad0#64) 0x600 ∗ ptsToUninit (sp + 0x40d0#64) 0x600) := by
    rw [uninit_split_at sp 0x34d0 0x600 0xc00 (by decide), uninit_split_at sp 0x3ad0 0x600 0x600 (by decide)]
  have hp46f0 : ptsToUninit (sp + 0x46f0#64) 0x1710 =
      (ptsToUninit (sp + 0x46f0#64) 0x470 ∗ ptsToUninit (sp + 0x4b60#64) 0x18 ∗ ptsToUninit (sp + 0x4b78#64) 0x5e8 ∗
       ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ ptsToUninit (sp + 0x5358#64) 0x4a8 ∗ ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ ptsToUninit (sp + 0x5de8#64) 0x18) := by
    rw [uninit_split_at sp 0x46f0 0x470 0x12a0 (by decide), uninit_split_at sp 0x4b60 0x18 0x1288 (by decide),
        uninit_split_at sp 0x4b78 0x5e8 0xca0 (by decide), uninit_split_at sp 0x5160 0x1f8 0xaa8 (by decide),
        uninit_split_at sp 0x5358 0x4a8 0x600 (by decide), uninit_split_at sp 0x5800 0x5e8 0x18 (by decide)]
  exact reaches_frame
    (step_sample_setup (dqDk := dqDk) (dkBs := dkVec.toList) (rho := (dkVec.toList.drop 2304).take 32)
      (Q := ptsToUninit (sp + 0x16b0#64) 0x660 ∗ ptsToUninit (sp + 0x4b60#64) 0x18 ∗
        ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ ptsToUninit (sp + 0x5800#64) 0x5e8 ∗
        ptsToUninit (sp + 0x34d0#64) 0x600 ∗ ptsToUninit (sp + 0x3ad0#64) 0x600)
      hpl hdk_len hdk_bnd rfl hsp_al hsp_hi r2_sp (r2_22.trans r1_22) r2_24 (r2_25.trans r1_25) (r2_28.trans r1_28) r2_29
      fun rbP => Reaches.mono_pre (by drop_frame) (hcont rbP hsp_al hsp_hi))
    (by sep_rw [hm260_pre]; rw [hp16b0, hp34d0, hp46f0]; drop_frame)

private theorem step_decaps_to_hdr {pl : LinkPlacement} (hpl : Decaps768Placement pl)
    {rb0 : MachineRegs} {stackNeed : Nat} {dqDk dqCt1 dqCt2 : Dfrac}
    {dkVec : List.Vector (BitVec 8) 2400} {ct1Bs ct2Bs : List (BitVec 8)}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hstack : 27088 ≤ stackNeed)
    (hct1 : ct1Bs.length = 960) (hct2 : ct2Bs.length = 128) (hdiv : ¬ Mlkem768DecapsTerminates dkVec) :
    let rho := (dkVec.toList.drop 2304).take 32
    ∃ (sp : BitVec 64) (r : Nat), sp.toNat % 16 = 0 ∧ ¬ RowTerm3 rho r ∧
      Reaches (fun _ => False) (pl.symAddr mlkemDecapsSym)
        (Decaps768LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗
          ptsTo rb0.x0 dqDk dkVec.toList ∗ ptsTo rb0.x1 dqCt1 ct1Bs ∗ ptsTo rb0.x2 dqCt2 ct2Bs)
        (fun pc => ⌜pc = pl.atomAddr decapsulateNeonAtom.id + 0x6380#64⌝ ∗ DecapsLoopInv pl sp rho emp r 0) := by
  let rho := (dkVec.toList.drop 2304).take 32
  have hrho : rho.length = 32 := by
    dsimp only [rho]; rw [List.length_take, List.length_drop, dkVec.toList_length]; decide
  have hmat_div : ¬ Shake128MatrixTerminates rho 3 := hdiv
  let sp := rb0.sp - 25952#64
  rcases exists_first_div_idx3 hrho hmat_div with hr0 | ⟨ht0, hr1⟩ | ⟨ht0, ht1, hr2⟩
  · refine ⟨sp, 0, ?_, hr0, step_decaps_to_42f4 hpl hsp0 hstack hct1 hct2 fun rbP h16 hbnd =>
      step_decaps_div_row_enter hpl rbP h16 hbnd (by decide) hrho hr0⟩
    exact SampleNttDivInc768Aux.bv64_sub_mod16 hsp0
  · refine ⟨sp, 1, SampleNttDivInc768Aux.bv64_sub_mod16 hsp0, hr1, step_decaps_to_42f4 hpl hsp0 hstack hct1 hct2 fun rbP h16 hbnd => ?_⟩
    exact reaches_of_entails
      (step_decaps_term_row_lt2 (r := 0) (rowBase := sp + 0x34d0#64) (Q := emp) hpl rbP h16 hbnd (by decide) hrho ht0 rfl fun rb1 =>
        step_decaps_div_row_enter hpl rb1 h16 hbnd (by decide) hrho hr1 (Q := emp)) (by drop_frame)
  · refine ⟨sp, 2, SampleNttDivInc768Aux.bv64_sub_mod16 hsp0, hr2, step_decaps_to_42f4 hpl hsp0 hstack hct1 hct2 fun rbP h16 hbnd => ?_⟩
    exact reaches_of_entails
      (step_decaps_term_row_lt2 (r := 0) (rowBase := sp + 0x34d0#64) (Q := ptsToUninit (sp + 0x3ad0#64) 0x600)
        hpl rbP h16 hbnd (by decide) hrho ht0 rfl fun rb1 => reaches_of_entails
          (step_decaps_term_row_lt2 (r := 1) (rowBase := sp + 0x3ad0#64) (Q := emp) hpl rb1 h16 hbnd (by decide) hrho ht1 rfl fun rb2 =>
            step_decaps_div_row_enter hpl rb2 h16 hbnd (by decide) hrho hr2 (Q := emp)) (by drop_frame)) (by drop_frame)

theorem step_decaps_diverge_execAt_of_onStop {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pl : LinkPlacement} (hpl : Decaps768Placement pl) {rb : MachineRegs} {stackNeed : Nat}
    {dqDk dqCt1 dqCt2 : Dfrac} {dkVec : List.Vector (BitVec 8) 2400} {ct1Bs ct2Bs : List (BitVec 8)}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 27088 ≤ stackNeed)
    (hct1 : ct1Bs.length = 960) (hct2 : ct2Bs.length = 128) (hdiv : ¬ Mlkem768DecapsTerminates dkVec)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pl.symAddr mlkemDecapsSym → MachineRegs.ofState u = rb →
      u.mem.readBytes rb.x0 2400 = dkVec.toList → (∀ sf, Steps Program.pureMem u sf → sf.status = .Running) → onStop u) :
    (stopAllowed onStop ∗
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsTo rb.x0 dqDk dkVec.toList ∗ ptsTo rb.x1 dqCt1 ct1Bs ∗ ptsTo rb.x2 dqCt2 ct2Bs)) ⊢
      ExecAt onExit (pl.symAddr mlkemDecapsSym) := by
  obtain ⟨sp, row, hsp16, hrow_div, hEntry⟩ := step_decaps_to_hdr hpl hsp hstack hct1 hct2 hdiv
  let pc_hdr := pl.atomAddr decapsulateNeonAtom.id + 0x6380#64
  let pc_mid := pl.atomAddr decapsulateNeonAtom.id + 0x63e0#64
  let rho := (dkVec.toList.drop 2304).take 32
  exact stop_diverge_loop (pc_hdr := pc_hdr) (pc_mid := fun _ => pc_mid)
    (Inv := fun r => DecapsLoopInv pl sp rho emp row r)
    (Mid := fun r => IncLoopMid pc_mid pc_hdr (DecapsLoopInv pl sp rho emp row (r + 1)))
    (rb := rb) (ptr := rb.x0) (dq := dqDk) (bs := dkVec.toList)
    (by sep_frame) hEntry (fun r => decaps_loop_mid hsp16 hrow_div r) (fun _ => reaches_back_incLoopMid)
    (fun _ => bv_add_ne_of_ne _ 0x63e0#64 0x6380#64 (by decide))
    (fun u hrun hpc hrb hbs hdiv_u => hstop u hrun hpc hrb (by rwa [dkVec.toList_length] at hbs) hdiv_u)

end LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768Decaps
