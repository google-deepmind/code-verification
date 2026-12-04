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
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak67
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleInit
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleRowCopy
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleSponge
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttExtract
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.PolyNeon
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768Aux
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDec
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDecTriples
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak67
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleInit
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleUnpack
meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttExtract
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase

/-!
# ML-KEM-768 `encapsulate1` `SampleNTT` Divergence (`SampleNttDivInc768Encaps`)

Proves `Carbon.ExecAt.stop_diverge_loop` non-termination at `pl.symAddr mlkemEncaps1Sym`
(`step_encaps1_diverge_execAt_of_onStop`) for [LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768Encaps

open Arm64 (ConditionHolds PState State Steps Program leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac Entails ExecAt MachineRegs Reaches Reaches_ptsTo_va_bound SepNoStop SepProp
  StackBelow affine_elim emp pers_dup ptsTo ptsToUninit ptsToUninit_add ptsTo_append
  pure_sepConj_elim_left pure_sepConj_intro_left regsOwn sepConj_assoc sepConj_elim_right sepConj_emp
  sepConj_mono_left sepConj_mono_right sepExists_intro stackBelow_alloc stackBelow_shrink stopAllowed subPState)
open Carbon.ExecAt (stop_diverge_loop)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open Carbon.Pure (writeSlice)
open CryptoGames.MLKEM (Shake128MatrixTerminates Mlkem768Encaps1Terminates parseRej12Candidates shake128FirstBlocks bytesToPoly16)
open CryptoGames.SHA3 (sha3_512List)
open LibsignalBinary.Proofs.Crypto.Spec (mlkemEncaps1Sym)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon (keccak_neon_holds)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.PolyNeon (EncapsStateToBytesCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (encapsulate1Atom encapsulate1SerializedAtom
  Encaps1Placement Encaps1LoadedCtx Encaps1RoDataCtx Encaps1SampleRoCtx Encaps1CbdRoCtxA Encaps1CbdRoCtxB Encaps1InvRoCtx polySlots128 ctx_encaps1 ctx_ser)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak67 (e16Regs e16EntryStack e16ExitStack step_e16_loop e17Regs e17EntryStack e17ExitStack step_e17_loop)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue (sampleNttConstSlots sampleNttOuterRegs step_ser_prologue)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase (sAbs keccakF1600_permuteN ctx_rc)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs (sampleRefillRegs csel_clampSampled clamp_lt256_of_blo clamp_eq256_of_not_blo clamp_eq256_of_bhs clamp_lt256_of_not_bhs)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleInit (sampleRefillStack2 step_clamp_c0_tail step_sample_init)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleRowCopy (spSlots16 ptsTo_packHalfwordsLE_eq_spSlots16 ptsTo_zero_1536_eq_vecSlots vecSlotsFrom_eq_polySlots128_off step_copy_hdr step_copy_col0 step_copy_col1 step_copy_col2)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleSponge (step_sample_sponge6)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase (uninit_split_at)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttExtract (add_eq_hadd readReg64_gpr9 readReg64_gpr10 reaches_of_entails)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (stackBelow_sp_bound)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768Aux (RowTerm3 exists_first_div_idx3 rowTerm3_witnesses false_of_not_rowTerm3_clamped256 IncLoopMid reaches_cut_incLoopMid reaches_back_incLoopMid bv_add_ne_of_ne bv64_sub_mod16 sp_toNat_sub_bnd reaches_demote_ptsTo rate_eq_shake128BlockAt rej_refill_raw_inv step_atom_call26_enter writeSlice_len_of_eq trunc8_zext_getD0 wrap_shuffle_take32)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDec (step_rej_chunks_ed)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDecTriples (rejEncDecSubAtom codeAtomLoaded_rejE1_extra rejEncDecRegs)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (packHalfwordsLE packHalfwordsLE_length rejChunksFoldPure clampSampled RejSlotRawInv RejSlotClampedInv shake128BlockAt_length extra_lt_of_lt256)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (keccakF1600 keccakPermuteN shake128BlockAt)

local macro "drop_frame" : tactic => `(tactic| (sep_cancel; try exact affine_elim _))

private instance (pl : LinkPlacement) : SepNoStop (EncapsStateToBytesCtx pl) := by unfold EncapsStateToBytesCtx; infer_instance
private instance (pl : LinkPlacement) : SepNoStop (Encaps1RoDataCtx pl) := by
  unfold Encaps1RoDataCtx Encaps1SampleRoCtx Encaps1CbdRoCtxA Encaps1CbdRoCtxB Encaps1InvRoCtx; infer_instance
instance instSepNoStopEncaps1LoadedCtx (pl : LinkPlacement) : SepNoStop (Encaps1LoadedCtx pl) := by unfold Encaps1LoadedCtx; infer_instance

/-! ## 1. `Encaps1` Refill Cut (`+0x2580 -> +0x25e0 -> +0x026c ∨ +0x2580`) & Loop Invariant -/

private theorem e1_entails_of_eq {P Q : SepProp} (h : P = Q) : P ⊢ Q := h ▸ Entails.refl P
private meta partial def unfocusE1 (rFVarId : Lean.FVarId) (rChain hLeaf : Lean.Expr) (e : Lean.Expr) :
    Lean.Meta.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let ec := e.cleanupAnnotations
  if ec.isFVar && ec.fvarId! == rFVarId then return some (rChain, hLeaf)
  else if ec.isAppOfArity ``Carbon.sepConj 2 then
    let l := ec.getArg! 0; let r := ec.getArg! 1
    if let some (r', hr) ← unfocusE1 rFVarId rChain hLeaf r then
      return some (Lean.mkApp2 (Lean.mkConst ``Carbon.sepConj) l r', Lean.mkAppN (Lean.mkConst ``sepConj_mono_right) #[l, r, r', hr])
    else if let some (l', hl) ← unfocusE1 rFVarId rChain hLeaf l then
      return some (Lean.mkApp2 (Lean.mkConst ``Carbon.sepConj) l' r, Lean.mkAppN (Lean.mkConst ``sepConj_mono_left) #[l, l', r, hl])
    else return none
  else return none
local elab "e1_unfocus" ppSpace hId:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let some hDecl := (← Lean.getLCtx).findFromUserName? hId.getId | Lean.throwError "unknown {hId}"
    let some (_, lhs, rhs) := (← Lean.instantiateMVars hDecl.type).cleanupAnnotations.eq? | Lean.throwError "not eq"
    let lhsC := lhs.cleanupAnnotations; let rFVarId := lhsC.fvarId!
    let tgt := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations
    let hLeaf := Lean.mkApp3 (Lean.mkConst ``e1_entails_of_eq) lhsC rhs hDecl.toExpr
    let some (pre', hEnt) ← unfocusE1 rFVarId rhs hLeaf (tgt.getArg! 2) | Lean.throwError "not found"
    let mSub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (Lean.mkApp4 (Lean.mkConst ``Reaches) (tgt.getArg! 0) (tgt.getArg! 1) pre' (tgt.getArg! 3))
    g.assign (Lean.mkAppN (Lean.mkConst ``Reaches.mono_pre) #[tgt.getArg! 0, tgt.getArg! 1, tgt.getArg! 2, pre', tgt.getArg! 3, hEnt, mSub])
    Lean.Elab.Tactic.replaceMainGoal [← mSub.mvarId!.tryClearMany #[hDecl.fvarId, rFVarId]]

private theorem readReg64_gpr11 (r : MachineRegs) : r.readReg64 (.gpr 11#5) = r.x11 := rfl
private theorem hx26_norm1 (sp : BitVec 64) : sp + BitVec.ofNat 64 14027 = (sp + 0x36c0#64) + 11#64 := by rw [BitVec.add_assoc]; rfl
private theorem parent_len_ser : encapsulate1SerializedAtom.bytes.length = 31732 := rfl

private def b6E1Bytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x2580 0x60
private def b7aE1Bytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x2904 0xbc
private def b7bE1Bytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x29c0 0xb4
private def uRefE1Bytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x2d78 0x10c
private def rejHdrE1Bytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x2e84 0x30
private def clampRefE1Bytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x31b8 0xc8

private theorem cal_b6_e1 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 258 b6E1Bytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64)) := (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 258) (start := 0x2580) (len := 0x60) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))
private theorem cal_b7a_e1 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 259 b7aE1Bytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2904#64)) := (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 259) (start := 0x2904) (len := 0xbc) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))
private theorem cal_b7b_e1 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 260 b7bE1Bytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x29c0#64)) := (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 260) (start := 0x29c0) (len := 0xb4) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))
private theorem cal_uref_e1 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 261 uRefE1Bytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2d78#64)) := (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 261) (start := 0x2d78) (len := 0x10c) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))
private theorem cal_rej_e1 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 262 rejHdrE1Bytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64)) := (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 262) (start := 0x2e84) (len := 0x30) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))
private theorem cal_clamp_e1 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 263 clampRefE1Bytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x31b8#64)) := (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 263) (start := 0x31b8) (len := 0xc8) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))

private theorem step_rej_e1_aligned {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (rb : MachineRegs)
    {dq : Dfrac} {slotPtr bufPtr : BitVec 64} (rem sampled : Nat) {hws : List (BitVec 16)} {buf : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp} (hx12 : rb.x12 = BitVec.ofNat 64 sampled) (hx13 : rb.x13 = slotPtr)
    (hx14 : rb.x14 = bufPtr + 11#64) (hx15 : rb.x15 = BitVec.ofNat 64 (rem + 1)) (hs_le : sampled ≤ 271)
    (hrem : rem < 21) (hhws : hws.length = 272) (hbuf : 24 * (rem + 1) ≤ buf.length) (hbuf64 : buf.length ≤ 2 ^ 64)
    (hnext : ∀ (wbase' acc' x0' x1' x18' : BitVec 64) (pst' : PState),
      let res := rejChunksFoldPure buf (rem + 1) sampled hws
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id - 0x2c#64) (CodeAtomLoaded rejEncDecSubAtom pl ∗
        regsOwn (rejEncDecRegs rb (BitVec.ofNat 64 res.1) slotPtr ((bufPtr + BitVec.ofNat 64 (24 * (rem + 1))) + 11#64) 0#64 wbase' acc' x0' x1' x18' pst') ∗
        ptsTo bufPtr dq buf ∗ ptsTo slotPtr .full (packHalfwordsLE res.2) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x10#64)
      (CodeAtomLoaded rejEncDecSubAtom pl ∗ regsOwn rb ∗ ptsTo bufPtr dq buf ∗ ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  have hrb : rb = rejEncDecRegs rb (BitVec.ofNat 64 sampled) slotPtr (bufPtr + 11#64) (BitVec.ofNat 64 (rem + 1)) rb.x16 rb.x17 rb.x0 rb.x1 rb.x18 rb.pstate := by cases rb; simp_all [rejEncDecRegs]
  refine Reaches.mono_pre ?_
    (step_rej_chunks_ed (x16 := rb.x16) (x17 := rb.x17) (x0 := rb.x0) (x1 := rb.x1) (x18 := rb.x18) (pst := rb.pstate) rb rem hs_le hrem hhws hbuf hbuf64 hnext)
  conv => lhs; rw [hrb]
  exact Entails.refl _

private theorem e1_rej_go (pl : LinkPlacement) : (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64)).atomAddr (subAtom 262 rejHdrE1Bytes).id + 0x40#64 = (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64)).atomAddr rejEncDecSubAtom.id + 0x10#64 := by
  change (pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64) + 0x40#64 = (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64) + 0x10#64; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
private theorem e1_rej_ret (pl : LinkPlacement) : (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64)).atomAddr rejEncDecSubAtom.id - 0x2c#64 = (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64)).atomAddr (subAtom 262 rejHdrE1Bytes).id + 0x4#64 := by
  change (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64) - 0x2c#64 = (pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64) + 0x4#64; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]; rfl
private theorem off_30c8 (sp : BitVec 64) : (sp + 0x30c0#64) + (1#64 <<< 3) = sp + 0x30c8#64 := by change (sp + 0x30c0#64) + 8#64 = _; rw [BitVec.add_assoc]; rfl
private theorem off_30d0 (sp : BitVec 64) : (sp + 0x30c0#64) + (2#64 <<< 3) = sp + 0x30d0#64 := by change (sp + 0x30c0#64) + 16#64 = _; rw [BitVec.add_assoc]; rfl
private theorem e1_end (pl : LinkPlacement) (idx s l t : Nat) (bs : List (BitVec 8)) (h : BitVec.ofNat 64 s + BitVec.ofNat 64 l = BitVec.ofNat 64 t := by decide) :
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 s)).atomAddr (subAtom idx bs).id + BitVec.ofNat 64 l = pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 t := by
  change (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 s) + BitVec.ofNat 64 l = _; rw [BitVec.add_assoc, h]
private theorem e1_sub (pl : LinkPlacement) (idx s d t : Nat) (bs : List (BitVec 8)) (h : BitVec.ofNat 64 s - BitVec.ofNat 64 d = BitVec.ofNat 64 t := by decide) :
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 s)).atomAddr (subAtom idx bs).id - BitVec.ofNat 64 d = pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 t := by
  change (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 s) - BitVec.ofNat 64 d = _; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, h]

private abbrev E1RefillPre (pl : LinkPlacement) (rbRef : MachineRegs) (sp : BitVec 64) (capSub r extra c0 c1 c2 : Nat)
    (seed : List (BitVec 8)) (hws0 hws1 hws2 : List (BitVec 16)) (Q : SepProp) : SepProp :=
  let sA := keccakPermuteN (extra + 2) (sAbs seed r 0); let sB := keccakPermuteN (extra + 2) (sAbs seed r 1); let sC := keccakPermuteN (extra + 2) (sAbs seed r 2)
  Encaps1LoadedCtx pl ∗ regsOwn (sampleRefillRegs rbRef pl sp r sA sB sC) ∗ StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗
    sampleRefillStack2 sp sA sB sC ∗ ptsToUninit (sp + 0x1a0#64) 0x250 ∗ ptsToUninit (sp + 0x4b0#64) 0x30 ∗ ptsToUninit (sp + 0x6e0#64) 0x10 ∗
    ptsToUninit (sp + 0x700#64) 0x10 ∗ ptsToUninit (sp + 0x8b0#64) 0x820 ∗ ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE hws0) ∗
    ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE hws1) ∗ ptsTo (sp + 0x1510#64) .full (packHalfwordsLE hws2) ∗ ptsToUninit (sp + 0x1730#64) 0x360 ∗
    ptsTo (sp + 0x30c0#64) .full (leBytes64 (BitVec.ofNat 64 c0)) ∗ ptsTo (sp + 0x30c8#64) .full (leBytes64 (BitVec.ofNat 64 c1)) ∗
    ptsTo (sp + 0x30d0#64) .full (leBytes64 (BitVec.ofNat 64 c2)) ∗ ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗ Q

private abbrev E1RowDoneCont (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (sp : BitVec 64)
    (capSub r : Nat) (seed : List (BitVec 8)) (Q : SepProp) (post : BitVec 64 → SepProp) : Prop :=
  ∀ (rbDone : MachineRegs) (extraDone : Nat) (hws0' hws1' hws2' : List (BitVec 16)),
    rbDone.sp = sp → rbDone.x8 = BitVec.ofNat 64 (r + 1) → rbDone.x19 = pl.atomAddr keccakRcAtom.id →
    rbDone.x20 = sp + 0x10d0#64 → rbDone.x21 = sp + 0x30c0#64 → rbDone.x22 = BitVec.ofNat 64 r → rbDone.x23 = sp + 0x9b8#64 →
    rbDone.x24 = 544#64 → rbDone.x25 = sp + 0x37c8#64 → rbDone.x26 = (sp + 0x36c0#64) + 11#64 → rbDone.x27 = 256#64 →
    rbDone.x28 = sp + 0x36c0#64 → rbDone.x29 = sp + 0x4240#64 →
    RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) (extraDone + 3))) 256 hws0' →
    RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) (extraDone + 3))) 256 hws1' →
    RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) (extraDone + 3))) 256 hws2' →
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x26c#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rbDone ∗ StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗ ptsToUninit (sp + 0x1a0#64) 0xf30 ∗
        ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE hws0') ∗ ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE hws1') ∗
        ptsTo (sp + 0x1510#64) .full (packHalfwordsLE hws2') ∗ ptsToUninit (sp + 0x1730#64) 0x360 ∗ ptsTo (sp + 0x30c0#64) .full (leBytes64 256#64) ∗
        ptsTo (sp + 0x30c8#64) .full (leBytes64 256#64) ∗ ptsTo (sp + 0x30d0#64) .full (leBytes64 256#64) ∗ ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗ Q) post

local macro "e1_match_next" pl:term:max sp:term:max capSub:term:max seed:term:max r:term:max extra:term:max
    hws0:term:max hws1:term:max hws2:term:max raw0:term:max raw1:term:max raw2:term:max Q:term:max
    hnext:term:max hlt:term:max hcl0:term:max hcl1:term:max hcl2:term:max : tactic =>
  `(tactic| (
    sponge_match_exit $sp sampleRefillStack2 (fun rbE =>
      Encaps1LoadedCtx $pl ∗ regsOwn (sampleRefillRegs rbE $pl $sp $r (keccakPermuteN ($extra + 3) (sAbs $seed $r 0)) (keccakPermuteN ($extra + 3) (sAbs $seed $r 1)) (keccakPermuteN ($extra + 3) (sAbs $seed $r 2))) ∗
        StackBelow $sp $capSub ∗ sampleNttConstSlots $sp $seed ∗ sampleRefillStack2 $sp (keccakPermuteN ($extra + 3) (sAbs $seed $r 0)) (keccakPermuteN ($extra + 3) (sAbs $seed $r 1)) (keccakPermuteN ($extra + 3) (sAbs $seed $r 2)) ∗
        ptsToUninit ($sp + 0x1a0#64) 0x250 ∗ ptsToUninit ($sp + 0x4b0#64) 0x30 ∗ ptsToUninit ($sp + 0x6e0#64) 0x10 ∗ ptsToUninit ($sp + 0x700#64) 0x10 ∗
        ptsToUninit ($sp + 0x8b0#64) 0x820 ∗ ptsTo ($sp + 0x10d0#64) .full (packHalfwordsLE $hws0) ∗ ptsTo ($sp + 0x12f0#64) .full (packHalfwordsLE $hws1) ∗ ptsTo ($sp + 0x1510#64) .full (packHalfwordsLE $hws2) ∗
        ptsToUninit ($sp + 0x1730#64) 0x360 ∗ ptsTo ($sp + 0x30c0#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled $raw0))) ∗
        ptsTo ($sp + 0x30c8#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled $raw1))) ∗ ptsTo ($sp + 0x30d0#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled $raw2))) ∗ ptsToUninit ($sp + 0x36c0#64) 0x1f8 ∗ $Q);
    exact $hnext _ _ _ _ $hws0 $hws1 $hws2 $hlt $hcl0 $hcl1 $hcl2))

set_option maxHeartbeats 1200000 in
attribute [local irreducible] dualLane keccakF1600 sAbs keccakPermuteN in
private theorem encaps1_refill_cut {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rbRef : MachineRegs) {sp : BitVec 64} {capSub r extra c0 c1 c2 : Nat}
    {seed : List (BitVec 8)} {hws0 hws1 hws2 : List (BitVec 16)} {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hcl0_in : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3))) c0 hws0)
    (hcl1_in : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3))) c1 hws1)
    (hcl2_in : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3))) c2 hws2)
    (hcut : ∀ P_mid : SepProp,
      (∀ (post' : BitVec 64 → SepProp), E1RowDoneCont onExit pl sp capSub r seed Q post' →
        (∀ (rbNext : MachineRegs) (c0' c1' c2' : Nat) (hws0' hws1' hws2' : List (BitVec 16)),
          (c0' < 256 ∨ c1' < 256 ∨ c2' < 256) →
          RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) (extra + 4))) c0' hws0' →
          RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) (extra + 4))) c1' hws1' →
          RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) (extra + 4))) c2' hws2' →
          Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64)
            (E1RefillPre pl rbNext sp capSub r (extra + 1) c0' c1' c2' seed hws0' hws1' hws2' Q) post') →
        Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x25e0#64) P_mid post') →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x25e0#64) P_mid post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64)
      (E1RefillPre pl rbRef sp capSub r extra c0 c1 c2 seed hws0 hws1 hws2 Q) post := by
  dsimp only [E1RefillPre, sampleRefillRegs, sampleRefillStack2]; keccak_open_scratches
  sponge_with_sub (ctx_rc pl); sponge_with_sub (ctx_ser pl); sponge_with_sub (cal_b6_e1 pl)
  rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64 = (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64)).atomAddr (subAtom 258 b6E1Bytes).id from rfl]
  sponge_focus_offs_ext sp [0x3f0, 0x460, 0x470, 0x480, 0x4a0, 0x670, 0x680, 0x720, 0x740, 0x7c0, 0x7f0, 0x800, 0x850, 0x890]
  intro R_b6 hR_b6; ntt768_chunk_steps to 0x60
  refine Reaches.mono_pre (sepConj_elim_right _ _) ?_; e1_unfocus hR_b6
  rw [e1_end pl 258 0x2580 0x60 0x25e0 b6E1Bytes]; refine hcut _ fun post' hdone hnext => ?_
  sponge_step_loop step_e16_loop e16Regs e16EntryStack pl sp (keccakPermuteN (extra + 2) (sAbs seed r 0)) (keccakPermuteN (extra + 2) (sAbs seed r 1)) hsp
  · intro rbS6; dsimp only [e16Regs, e16ExitStack]; keccak_open_scratches; sponge_with_sub (cal_b7a_e1 pl)
    rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x2904#64 = (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2904#64)).atomAddr (subAtom 259 b7aE1Bytes).id from rfl]
    sponge_focus_offs_ext sp [0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x480, 0x490, 0x4a0, 0x560, 0x570, 0x580, 0x5b0, 0x650, 0x690, 0x6a0, 0x6d0, 0x6f0, 0x710, 0x720, 0x730, 0x750, 0x760, 0x770, 0x780, 0x7a0, 0x7b0, 0x7c0, 0x7d0, 0x7e0, 0x7f0, 0x800, 0x840, 0x850, 0x860, 0x870, 0x890]
    intro R_b7a hR_b7a; ntt768_chunk_steps to 0xbc; refine Reaches.mono_pre (sepConj_elim_right _ _) ?_; e1_unfocus hR_b7a
    rw [e1_end pl 259 0x2904 0xbc 0x29c0 b7aE1Bytes]; sponge_with_sub (cal_b7b_e1 pl)
    rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x29c0#64 = (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x29c0#64)).atomAddr (subAtom 260 b7bE1Bytes).id from rfl]
    sponge_focus_offs_ext sp [0x3f0, 0x470, 0x4e0, 0x4f0, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x590, 0x5a0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x660, 0x670, 0x680, 0x6b0, 0x6c0, 0x740, 0x790, 0x810, 0x820, 0x830]
    intro R_b7b hR_b7b; ntt768_chunk_steps to 0xb4; refine Reaches.mono_pre (sepConj_elim_right _ _) ?_; e1_unfocus hR_b7b
    rw [e1_end pl 260 0x29c0 0xb4 0x2a74 b7bE1Bytes]
    sponge_step_loop step_e17_loop e17Regs e17EntryStack pl sp (keccakPermuteN (extra + 2) (sAbs seed r 2)) (keccakPermuteN (extra + 2) (sAbs seed r 2)) hsp
    · intro rbS7; dsimp only [e17Regs, e17ExitStack]
      refine Reaches.mono_pre (sepConj_elim_right _ _) (Reaches.mono_pre (sepConj_elim_right _ _) ?_)
      keccak_open_scratches; init_split_uninit_36c0 sp; sponge_with_sub (cal_uref_e1 pl)
      rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x2d78#64 = (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2d78#64)).atomAddr (subAtom 261 uRefE1Bytes).id from rfl]
      sponge_focus_offs_ext sp [0x4e0, 0x4f0, 0x500, 0x510, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5c0, 0x5e0, 0x5f0, 0x600, 0x610, 0x630, 0x640, 0x660, 0x6f0, 0x710, 0x730, 0x36c0, 0x36d0, 0x36e0, 0x36f0, 0x3700, 0x3710, 0x3720, 0x3730, 0x3740, 0x3750, 0x3760, 0x3768, 0x3778, 0x3788, 0x3798, 0x37a8, 0x37b8, 0x37c8, 0x37d8, 0x37e8, 0x37f8, 0x3808, 0x3810, 0x3820, 0x3830, 0x3840, 0x3850, 0x3860, 0x3870, 0x3880, 0x3890, 0x38a0, 0x38b0]
      intro R_ur hR_ur; ntt768_chunk_steps to 0x10c; refine Reaches.mono_pre (sepConj_elim_right _ _) ?_; e1_unfocus hR_ur
      rw [e1_end pl 261 0x2d78 0x10c 0x2e84 uRefE1Bytes]
      sponge_norm_rate_stores_arr sp 0x36c0 0x38b8
      sponge_fold_rate168_arr sp 0x36c0 (keccakF1600 (keccakPermuteN (extra + 2) (sAbs seed r 0)))
      sponge_fold_rate168_arr sp 0x3768 (keccakF1600 (keccakPermuteN (extra + 2) (sAbs seed r 1)))
      sponge_fold_rate168_arr sp 0x3810 (keccakF1600 (keccakPermuteN (extra + 2) (sAbs seed r 2)))
      rw [rate_eq_shake128BlockAt seed r 0 extra, rate_eq_shake128BlockAt seed r 1 extra, rate_eq_shake128BlockAt seed r 2 extra]
      sponge_focus_with_ctx sp [0x36c0, 0x3768, 0x3810, 0x10d0, 0x12f0, 0x1510, 0x30c0, 0x30c8, 0x30d0]
      intro R_rej hR_rej; sponge_with_sub (cal_rej_e1 pl)
      rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64 = (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64)).atomAddr (subAtom 262 rejHdrE1Bytes).id from rfl]
      sponge_focus_offs_ext sp [0x30c0]; intro R_rr0 hR_rr0; ntt768_chunk_steps to 0x2c; sym_step
      refine Reaches.mono_pre (sepConj_elim_right _ _) ?_; subst hR_rr0; rw [e1_rej_go pl]
      sponge_with_sub ((ctx_ser pl).trans (codeAtomLoaded_rejE1_extra pl)); grab_regs_own rbRej0
      refine reaches_of_entails (step_rej_e1_aligned (pl := shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64))
        (dq := .full) (slotPtr := sp + 0x10d0#64) (bufPtr := sp + 0x36c0#64) (sampled := c0) (hws := hws0)
        (buf := shake128BlockAt (seed ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3)) rbRej0 6 (by dsimp only [rbRej0]) (by dsimp only [rbRej0])
        (by dsimp only [rbRej0]; bv_omega) (by dsimp only [rbRej0]; rfl) (Nat.le_trans hcl0_in.sampled_le_256 (by decide)) (by decide) hcl0_in.1.1
        (by rw [shake128BlockAt_length]) (by rw [shake128BlockAt_length]; decide) fun _ _ _ _ _ _ => ?_) (by sep_cancel; exact Entails.refl _)
      dsimp only [rejEncDecRegs, rbRej0]; repeat rw [add_eq_hadd]; repeat rw [BitVec.add_assoc]; try dsimp only [BitVec.reduceAdd]
      have hraw0_inv := rej_refill_raw_inv hcl0_in
      generalize rejChunksFoldPure (shake128BlockAt (seed ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3)) 7 c0 hws0 = res0 at hraw0_inv ⊢
      rcases res0 with ⟨raw0, hws0'⟩; dsimp only at hraw0_inv ⊢
      have hraw0_le : raw0 ≤ 271 := by rcases hraw0_inv.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
      sponge_with_sub (cal_rej_e1 pl); rw [e1_rej_ret pl]
      sponge_focus_offs_ext sp [0x30c0, 0x30c8]; intro R_rr1 hR_rr1; ntt768_chunk_steps to 0x10; sym_branch hbr_c1
      · exfalso; change (1#64 == 3#64) = true at hbr_c1; exact absurd hbr_c1 (by decide)
      · try rw [← off_30c8 sp]; ntt768_chunk_steps to 0x2c; try rw [off_30c8 sp]; sym_step
        refine Reaches.mono_pre (sepConj_elim_right _ _) ?_; subst hR_rr1; rw [e1_rej_go pl]
        repeat rw [add_eq_hadd]; repeat rw [BitVec.add_assoc]; try dsimp only [BitVec.reduceAdd]; grab_regs_own rbRej1
        refine reaches_of_entails (step_rej_e1_aligned (pl := shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64))
          (dq := .full) (slotPtr := sp + 0x12f0#64) (bufPtr := sp + 0x3768#64) (sampled := c1) (hws := hws1)
          (buf := shake128BlockAt (seed ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3)) rbRej1 6 (by dsimp only [rbRej1]) (by dsimp only [rbRej1])
          (by dsimp only [rbRej1]; bv_omega) (by dsimp only [rbRej1]; rfl) (Nat.le_trans hcl1_in.sampled_le_256 (by decide)) (by decide) hcl1_in.1.1
          (by rw [shake128BlockAt_length]) (by rw [shake128BlockAt_length]; decide) fun _ _ _ _ _ _ => ?_) (by sep_cancel; exact Entails.refl _)
        dsimp only [rejEncDecRegs, rbRej1]; repeat rw [BitVec.add_assoc]
        have hraw1_inv := rej_refill_raw_inv hcl1_in
        generalize rejChunksFoldPure (shake128BlockAt (seed ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3)) 7 c1 hws1 = res1 at hraw1_inv ⊢
        rcases res1 with ⟨raw1, hws1'⟩; dsimp only at hraw1_inv ⊢
        have hraw1_le : raw1 ≤ 271 := by rcases hraw1_inv.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
        sponge_with_sub (cal_rej_e1 pl); rw [e1_rej_ret pl]
        sponge_focus_offs_ext sp [0x30c8, 0x30d0]; intro R_rr2 hR_rr2
        try rw [← off_30c8 sp]; ntt768_chunk_steps to 0x10; try rw [off_30c8 sp]; sym_branch hbr_c2
        · exfalso; change (2#64 == 3#64) = true at hbr_c2; exact absurd hbr_c2 (by decide)
        · try rw [← off_30d0 sp]; ntt768_chunk_steps to 0x2c; try rw [off_30d0 sp]; sym_step
          refine Reaches.mono_pre (sepConj_elim_right _ _) ?_; subst hR_rr2; rw [e1_rej_go pl]
          repeat rw [add_eq_hadd]; repeat rw [BitVec.add_assoc]; try dsimp only [BitVec.reduceAdd]; grab_regs_own rbRej2
          refine reaches_of_entails (step_rej_e1_aligned (pl := shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64))
            (dq := .full) (slotPtr := sp + 0x1510#64) (bufPtr := sp + 0x3810#64) (sampled := c2) (hws := hws2)
            (buf := shake128BlockAt (seed ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3)) rbRej2 6 (by dsimp only [rbRej2]) (by dsimp only [rbRej2]; bv_omega)
            (by dsimp only [rbRej2]; bv_omega) (by dsimp only [rbRej2]; rfl) (Nat.le_trans hcl2_in.sampled_le_256 (by decide)) (by decide) hcl2_in.1.1
            (by rw [shake128BlockAt_length]) (by rw [shake128BlockAt_length]; decide) fun _ _ _ _ _ _ => ?_) (by sep_cancel; exact Entails.refl _)
          dsimp only [rejEncDecRegs, rbRej2]; repeat rw [BitVec.add_assoc]
          have hraw2_inv := rej_refill_raw_inv hcl2_in
          generalize rejChunksFoldPure (shake128BlockAt (seed ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3)) 7 c2 hws2 = res2 at hraw2_inv ⊢
          rcases res2 with ⟨raw2, hws2'⟩; dsimp only at hraw2_inv ⊢
          have hraw2_le : raw2 ≤ 271 := by rcases hraw2_inv.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
          sponge_with_sub (cal_rej_e1 pl); rw [e1_rej_ret pl]
          sponge_focus_offs_ext sp [0x30d0]; intro R_rr3 hR_rr3
          try rw [← off_30d0 sp]; ntt768_chunk_steps to 0x10; try rw [off_30d0 sp]; sym_branch hbr_c3
          · refine Reaches.mono_pre (sepConj_elim_right _ _) ?_; subst hR_rr3; sponge_drop_rej_sub; subst hR_rej
            rw [e1_end pl 262 0x2e84 0x334 0x31b8 rejHdrE1Bytes]
            sponge_norm_uninit_lits; sponge_free_range sp 0x36c0 0x38b8
            have hcl0 := RejSlotRawInv.clamp hraw0_inv
            have hcl1 := RejSlotRawInv.clamp hraw1_inv
            have hcl2 := RejSlotRawInv.clamp hraw2_inv
            sponge_with_sub (cal_clamp_e1 pl)
            rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x31b8#64 = (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x31b8#64)).atomAddr (subAtom 263 clampRefE1Bytes).id from rfl]
            sponge_focus_offs_ext sp [0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x490, 0x520, 0x5b0, 0x5d0, 0x620, 0x650, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x750, 0x760, 0x770, 0x780, 0x790, 0x7a0, 0x7b0, 0x810, 0x820, 0x830, 0x840, 0x850, 0x860, 0x870, 0x890, 0x30c0, 0x30c8, 0x30d0]
            intro R_clr hR_clr
            ntt768_chunk_steps (latch := false) to 0x18; ntt768_chunk_steps (latch := false) to 0x38
            repeat rw [readReg64_gpr9]; repeat rw [readReg64_gpr10]; rw [csel_clampSampled hraw0_le, csel_clampSampled hraw1_le]
            ntt768_chunk_steps (latch := false) to 0x60; ntt768_chunk_steps (latch := false) to 0x80
            ntt768_chunk_steps (latch := false) to 0x9c; ntt768_chunk_steps (latch := false) to 0xa4
            repeat rw [readReg64_gpr11]; rw [csel_clampSampled hraw2_le]; ntt768_chunk_steps (latch := false) to 0xb8
            sym_branch hbr_cl2 <;> repeat rw [readReg64_gpr11] at hbr_cl2
            · refine Reaches.mono_pre (sepConj_elim_right _ _) ?_; subst hR_clr
              rw [e1_sub pl 263 0x31b8 0xc38 0x2580 clampRefE1Bytes, keccakF1600_permuteN, keccakF1600_permuteN, keccakF1600_permuteN, show (extra + 2) + 1 = extra + 3 from rfl, hx26_norm1 sp]
              e1_match_next pl sp capSub seed r extra hws0' hws1' hws2' raw0 raw1 raw2 Q hnext (Or.inr (Or.inr (clamp_lt256_of_blo hraw2_le hbr_cl2))) hcl0 hcl1 hcl2
            · have hc2_eq := clamp_eq256_of_not_blo hraw2_le hbr_cl2
              ntt768_chunk_steps (latch := false) to 0xc0
              sym_branch hbr_cl1 <;> repeat rw [readReg64_gpr10] at hbr_cl1
              · have hc1_eq := clamp_eq256_of_bhs hraw1_le hbr_cl1
                refine Reaches.mono_pre (sepConj_elim_right _ _) ?_; subst hR_clr
                rw [e1_sub pl 263 0x31b8 0xc40 0x2578 clampRefE1Bytes, keccakF1600_permuteN, keccakF1600_permuteN, keccakF1600_permuteN, show (extra + 2) + 1 = extra + 3 from rfl]
                sponge_focus_with_ctx sp []; intro R_tl hR_tl; rw [hx26_norm1 sp]; grab_regs_own rbTail
                refine reaches_of_entails
                  (step_clamp_c0_tail (Q := R_tl) rbTail hraw0_le rfl (fun pst' hc0_eq => ?_) (fun _ hc0_lt => ?_)) (by sponge_perm)
                · subst hR_tl; rw [hc0_eq] at hcl0 ⊢; rw [hc1_eq] at hcl1 ⊢; rw [hc2_eq] at hcl2 ⊢
                  sponge_norm_uninit_lits; sponge_free_range sp 0x1a0 0x10d0
                  exact Reaches.mono_pre (by sponge_perm)
                    (hdone { rbTail with pstate := pst' } (extra + 1) hws0' hws1' hws2' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcl0 hcl1 hcl2)
                · subst hR_tl; dsimp only [rbTail]
                  e1_match_next pl sp capSub seed r extra hws0' hws1' hws2' raw0 raw1 raw2 Q hnext (Or.inl hc0_lt) hcl0 hcl1 hcl2
              · have hc1_lt := clamp_lt256_of_not_bhs hraw1_le hbr_cl1
                sym_step; refine Reaches.mono_pre (sepConj_elim_right _ _) ?_; subst hR_clr
                rw [e1_sub pl 263 0x31b8 0xc38 0x2580 clampRefE1Bytes, keccakF1600_permuteN, keccakF1600_permuteN, keccakF1600_permuteN, show (extra + 2) + 1 = extra + 3 from rfl, hx26_norm1 sp]
                e1_match_next pl sp capSub seed r extra hws0' hws1' hws2' raw0 raw1 raw2 Q hnext (Or.inr (Or.inl hc1_lt)) hcl0 hcl1 hcl2
          · exfalso; change (3#64 == 3#64) = false at hbr_c3; exact absurd hbr_c3 (by decide)

private def Encaps1LoopInv (pl : LinkPlacement) (sp : BitVec 64) (capSub : Nat) (seed : List (BitVec 8)) (Q : SepProp) (r extra : Nat) : SepProp :=
  ∃ₛ (rbRef : MachineRegs) (c0 c1 c2 : Nat) (hws0 hws1 hws2 : List (BitVec 16)),
    ⌜RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3))) c0 hws0 ∧
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3))) c1 hws1 ∧
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3))) c2 hws2⌝ ∗
    E1RefillPre pl rbRef sp capSub r extra c0 c1 c2 seed hws0 hws1 hws2 Q

private theorem pack_encaps1LoopInv {pl : LinkPlacement} {sp : BitVec 64} {capSub r extra c0 c1 c2 : Nat}
    {seed : List (BitVec 8)} {Q : SepProp} {rbRef : MachineRegs} {hws0 hws1 hws2 : List (BitVec 16)}
    (hcl0 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3))) c0 hws0)
    (hcl1 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3))) c1 hws1)
    (hcl2 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3))) c2 hws2) :
    Reaches (fun _ => False) (pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64) (E1RefillPre pl rbRef sp capSub r extra c0 c1 c2 seed hws0 hws1 hws2 Q)
      (fun pc => ⌜pc = pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64⌝ ∗ Encaps1LoopInv pl sp capSub seed Q r extra) := by
  refine Reaches.mono_pre (pure_sepConj_intro_left rfl ?_)
    (Reaches.refl_post (fun _ => False) (pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64)
      (fun pc => ⌜pc = pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64⌝ ∗ Encaps1LoopInv pl sp capSub seed Q r extra))
  unfold Encaps1LoopInv
  refine Entails.trans ?_ (sepExists_intro _ rbRef); refine Entails.trans ?_ (sepExists_intro _ c0)
  refine Entails.trans ?_ (sepExists_intro _ c1); refine Entails.trans ?_ (sepExists_intro _ c2)
  refine Entails.trans ?_ (sepExists_intro _ hws0); refine Entails.trans ?_ (sepExists_intro _ hws1)
  refine Entails.trans ?_ (sepExists_intro _ hws2); exact pure_sepConj_intro_left ⟨hcl0, hcl1, hcl2⟩ Entails.rfl

private theorem encaps1_loop_mid {pl : LinkPlacement} {sp : BitVec 64} {capSub r : Nat}
    {seed : List (BitVec 8)} {Q : SepProp} (hsp : sp.toNat % 16 = 0) (hdiv : ¬ RowTerm3 seed r) (extra : Nat) :
    Reaches (fun _ => False) (pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64) (Encaps1LoopInv pl sp capSub seed Q r extra)
      (fun pc => ⌜pc = pl.atomAddr encapsulate1SerializedAtom.id + 0x25e0#64⌝ ∗
        IncLoopMid (pl.atomAddr encapsulate1SerializedAtom.id + 0x25e0#64) (pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64) (Encaps1LoopInv pl sp capSub seed Q r (extra + 1))) := by
  conv in Encaps1LoopInv pl sp capSub seed Q r extra => unfold Encaps1LoopInv
  refine Reaches.exists_left fun rbRef => Reaches.exists_left fun c0 => Reaches.exists_left fun c1 =>
    Reaches.exists_left fun c2 => Reaches.exists_left fun hws0 => Reaches.exists_left fun hws1 =>
    Reaches.exists_left fun hws2 => Reaches.pure_left fun ⟨hcl0, hcl1, hcl2⟩ => ?_
  exact encaps1_refill_cut rbRef hsp hcl0 hcl1 hcl2 fun _ hrest => reaches_cut_incLoopMid (hrest _
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc0 hc1 hc2 => False.elim (false_of_not_rowTerm3_clamped256 hdiv hc0 hc1 hc2))
    fun _ _ _ _ _ _ _ _ hc0 hc1 hc2 => pack_encaps1LoopInv hc0 hc1 hc2)

private theorem encaps1_refill_fuel_row {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fuel maxWit : Nat) (rbRef : MachineRegs) {sp : BitVec 64} {capSub r extra c0 c1 c2 : Nat}
    {seed : List (BitVec 8)} {hws0 hws1 hws2 : List (BitVec 16)} {Q : SepProp} {post : BitVec 64 → SepProp} (hsp : sp.toNat % 16 = 0)
    (hw0 : ∃ w0 ≤ maxWit, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) (w0 + 3))).length)
    (hw1 : ∃ w1 ≤ maxWit, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) (w1 + 3))).length)
    (hw2 : ∃ w2 ≤ maxWit, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) (w2 + 3))).length)
    (hfuel : maxWit + 1 - extra ≤ fuel) (hlt : c0 < 256 ∨ c1 < 256 ∨ c2 < 256)
    (hcl0 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3))) c0 hws0)
    (hcl1 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3))) c1 hws1)
    (hcl2 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3))) c2 hws2)
    (hdone : E1RowDoneCont onExit pl sp capSub r seed Q post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64) (E1RefillPre pl rbRef sp capSub r extra c0 c1 c2 seed hws0 hws1 hws2 Q) post := by
  have hex_lt : extra < maxWit := by
    rcases hlt with hc0 | hc1 | hc2
    · rcases hw0 with ⟨w0, hw0_le, hw0_ge⟩; exact Nat.lt_of_lt_of_le (extra_lt_of_lt256 (hcl0.lt256_iff.mp hc0) hw0_ge) hw0_le
    · rcases hw1 with ⟨w1, hw1_le, hw1_ge⟩; exact Nat.lt_of_lt_of_le (extra_lt_of_lt256 (hcl1.lt256_iff.mp hc1) hw1_ge) hw1_le
    · rcases hw2 with ⟨w2, hw2_le, hw2_ge⟩; exact Nat.lt_of_lt_of_le (extra_lt_of_lt256 (hcl2.lt256_iff.mp hc2) hw2_ge) hw2_le
  cases fuel with
  | zero => omega
  | succ f =>
    exact encaps1_refill_cut rbRef hsp hcl0 hcl1 hcl2 fun _ hrest => hrest post hdone fun rbNext c0' c1' c2' hws0' hws1' hws2' hlt' hcl0' hcl1' hcl2' =>
      encaps1_refill_fuel_row f maxWit rbNext hsp hw0 hw1 hw2 (by omega) hlt' hcl0' hcl1' hcl2' hdone

/-! ## 2. Terminating Prefix Rows (`r < 2`), Prologue, & `stop_diverge_loop` -/

set_option maxHeartbeats 1600000 in
attribute [local irreducible] PolyVec128 polySlots128 dualLane keccakF1600 sAbs in
private theorem step_encaps1_term_row_lt2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (hpl : Encaps1Placement pl)
    (rbP : MachineRegs) {sp rowBase : BitVec 64} {capSub r : Nat} {seed : List (BitVec 8)} {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64) (hr : r < 2) (hseed : seed.length = 32)
    (hterm : RowTerm3 seed r) (hrowBase : rowBase = sp + BitVec.ofNat 64 (0x1ad0 + 0x600 * r))
    (hcont : ∀ rbNext : MachineRegs, Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x504#64)
      (Encaps1LoadedCtx pl ∗ regsOwn (sampleNttOuterRegs rbNext pl sp (BitVec.ofNat 64 (r + 1))) ∗ StackBelow sp capSub ∗
        sampleNttConstSlots sp seed ∗ ptsToUninit (sp + 0x1a0#64) 0x18f0 ∗ ptsToUninit (sp + 0x30c0#64) 0x18 ∗ ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗ Q) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x504#64)
      (Encaps1LoadedCtx pl ∗ regsOwn (sampleNttOuterRegs rbP pl sp (BitVec.ofNat 64 r)) ∗ StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗
        ptsToUninit (sp + 0x1a0#64) 0x18f0 ∗ ptsToUninit (sp + 0x30c0#64) 0x18 ∗ ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗ ptsTo rowBase .full (List.replicate 1536 0#8) ∗ Q) post := by
  obtain ⟨maxWit, hw0, hw1, hw2⟩ := rowTerm3_witnesses hterm
  have hdone : E1RowDoneCont onExit pl sp capSub r seed (ptsTo rowBase .full (List.replicate 1536 0#8) ∗ Q) post := by
    intro rbDone _ hws0 hws1 hws2 hspD hx8D hx19D hx20D hx21D hx22D hx23D hx24D hx25D hx26D hx27D hx28D hx29D hcl0 hcl1 hcl2
    let a0 := bytesToPoly16 ((packHalfwordsLE hws0).take 512)
    let a1 := bytesToPoly16 ((packHalfwordsLE hws1).take 512)
    let a2 := bytesToPoly16 ((packHalfwordsLE hws2).take 512)
    have hs0 : ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE hws0) = (spSlots16 sp (PolyVec128 a0) 0x10d0 0 32 ∗ ptsTo (sp + BitVec.ofNat 64 (0x10d0 + 512)) .full ((packHalfwordsLE hws0).drop 512)) := ptsTo_packHalfwordsLE_eq_spSlots16 sp 0x10d0 hcl0.1.1
    have hs1 : ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE hws1) = (spSlots16 sp (PolyVec128 a1) 0x12f0 0 32 ∗ ptsTo (sp + BitVec.ofNat 64 (0x12f0 + 512)) .full ((packHalfwordsLE hws1).drop 512)) := ptsTo_packHalfwordsLE_eq_spSlots16 sp 0x12f0 hcl1.1.1
    have hs2 : ptsTo (sp + 0x1510#64) .full (packHalfwordsLE hws2) = (spSlots16 sp (PolyVec128 a2) 0x1510 0 32 ∗ ptsTo (sp + BitVec.ofNat 64 (0x1510 + 512)) .full ((packHalfwordsLE hws2).drop 512)) := ptsTo_packHalfwordsLE_eq_spSlots16 sp 0x1510 hcl2.1.1
    have hs0_u : spSlots16 sp (PolyVec128 a0) 0x10d0 0 32 = (ptsTo (sp + 0x10d0#64) .full (leBytes128 (PolyVec128 a0 0)) ∗ ptsTo (sp + 0x10e0#64) .full (leBytes128 (PolyVec128 a0 1)) ∗ spSlots16 sp (PolyVec128 a0) 0x10f0 2 30) := by dsimp only [spSlots16, Nat.reduceAdd, Nat.reduceMod]; rfl
    rw [hs0, hs0_u, hs1, hs2, ptsTo_zero_1536_eq_vecSlots rowBase]
    refine reaches_of_entails (step_copy_hdr (by omega) hsp hrowBase hspD hx8D hx22D fun rb1 hs_1 hx8_1 hx9_1 hx19_1 hx20_1 hx21_1 hx23_1 hx24_1 hx25_1 hx26_1 hx27_1 hx28_1 hx29_1 hpst_1 hv0_1 hv1_1 => ?_) (by invntt_frame)
    refine reaches_of_entails (step_copy_col0 hsp hs_1 hx9_1 hv0_1 hv1_1 fun rb2 hs_2 hx8_2 hx9_2 hx19_2 hx20_2 hx21_2 hx23_2 hx24_2 hx25_2 hx26_2 hx27_2 hx28_2 hx29_2 hpst_2 => ?_) (by invntt_frame)
    refine reaches_of_entails (step_copy_col1 hsp hs_2 hx9_2 fun rb3 hs_3 hx8_3 hx9_3 hx19_3 hx20_3 hx21_3 hx23_3 hx24_3 hx25_3 hx26_3 hx27_3 hx28_3 hx29_3 hpst_3 => ?_) (by invntt_frame)
    refine reaches_of_entails (step_copy_col2 (by omega) hsp hs_3 (hx8_3.trans (hx8_2.trans hx8_1)) hx9_3
      (hx19_3.trans (hx19_2.trans (hx19_1.trans hx19D))) (hx20_3.trans (hx20_2.trans (hx20_1.trans hx20D)))
      (hx21_3.trans (hx21_2.trans (hx21_1.trans hx21D))) (hx23_3.trans (hx23_2.trans (hx23_1.trans hx23D)))
      (hx24_3.trans (hx24_2.trans (hx24_1.trans hx24D))) (hx25_3.trans (hx25_2.trans (hx25_1.trans hx25D)))
      (hx26_3.trans (hx26_2.trans (hx26_1.trans hx26D))) (hx27_3.trans (hx27_2.trans (hx27_1.trans hx27D)))
      (hx28_3.trans (hx28_2.trans (hx28_1.trans hx28D))) (hx29_3.trans (hx29_2.trans (hx29_1.trans hx29D)))
      (hpst_3.trans (hpst_2.trans hpst_1)) fun rb4 hrb4 => ?_) (by invntt_frame)
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), vecSlotsFrom_eq_polySlots128_off rowBase (PolyVec128 a0) 0,
        vecSlotsFrom_eq_polySlots128_off rowBase (PolyVec128 a1) 0x200, vecSlotsFrom_eq_polySlots128_off rowBase (PolyVec128 a2) 0x400, BitVec.add_zero]
    have hs0_back : (ptsTo (sp + 0x10d0#64) .full (leBytes128 (PolyVec128 a0 0)) ∗ ptsTo (sp + 0x10e0#64) .full (leBytes128 (PolyVec128 a0 1)) ∗
        spSlots16 sp (PolyVec128 a0) 0x10f0 2 30 ∗ ptsTo (sp + BitVec.ofNat 64 (0x10d0 + 512)) .full ((packHalfwordsLE hws0).drop 512)) = ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE hws0) := by
      let d0 := ptsTo (sp + BitVec.ofNat 64 (0x10d0 + 512)) .full ((packHalfwordsLE hws0).drop 512)
      change (ptsTo (sp + 0x10d0#64) .full _ ∗ (ptsTo (sp + 0x10e0#64) .full _ ∗ (spSlots16 _ _ _ _ _ ∗ d0))) = _; rw [← sepConj_assoc _ _ d0, ← sepConj_assoc _ _ d0, ← hs0_u, ← hs0]
    let P_demote := ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE hws0) ∗ (ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE hws1) ∗
      (ptsTo (sp + 0x1510#64) .full (packHalfwordsLE hws2) ∗ (ptsTo (sp + 0x30c0#64) .full (leBytes64 256#64) ∗
      (ptsTo (sp + 0x30c8#64) .full (leBytes64 256#64) ∗ (ptsTo (sp + 0x30d0#64) .full (leBytes64 256#64) ∗
      (Encaps1LoadedCtx pl ∗ regsOwn rb4 ∗ StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗ ptsToUninit (sp + 0x1a0#64) 0xf30 ∗
        ptsToUninit (sp + 0x1730#64) 0x360 ∗ ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗ Q))))))
    refine Reaches.mono_pre (P' := (polySlots128 rowBase .full (PolyVec128 a0) ∗ polySlots128 (rowBase + 0x200#64) .full (PolyVec128 a1) ∗
        polySlots128 (rowBase + 0x400#64) .full (PolyVec128 a2)) ∗ P_demote)
      (by dsimp only [P_demote]; rw [← hs0_back, ← hs1.symm, ← hs2.symm]; invntt_frame) ?_
    refine Reaches.mono_pre (P' := P_demote) (sepConj_elim_right _ _) ?_; dsimp only [P_demote]
    have demote1 : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat} {R : SepProp}, bs.length = n →
        Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x504#64) (R ∗ ptsToUninit a n) post →
        Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x504#64) (ptsTo a .full bs ∗ R) post :=
      fun hlen h => reaches_demote_ptsTo hlen (Reaches.mono_pre (by rw [Carbon.sepConj_comm]; exact Entails.rfl) h)
    refine demote1 (by rw [packHalfwordsLE_length, hcl0.1.1] : (packHalfwordsLE hws0).length = 544) ?_; simp only [sepConj_assoc]
    refine demote1 (by rw [packHalfwordsLE_length, hcl1.1.1] : (packHalfwordsLE hws1).length = 544) ?_; simp only [sepConj_assoc]
    refine demote1 (by rw [packHalfwordsLE_length, hcl2.1.1] : (packHalfwordsLE hws2).length = 544) ?_; simp only [sepConj_assoc]
    refine demote1 (Carbon.Pure.leBytes64_length 256#64) ?_; simp only [sepConj_assoc]
    refine demote1 (Carbon.Pure.leBytes64_length 256#64) ?_; simp only [sepConj_assoc]
    refine demote1 (Carbon.Pure.leBytes64_length 256#64) ?_; simp only [sepConj_assoc]
    have hm1a0 : ptsToUninit (sp + 0x1a0#64) 0x18f0 = (ptsToUninit (sp + 0x1a0#64) 0xf30 ∗ ptsToUninit (sp + 0x10d0#64) 544 ∗ ptsToUninit (sp + 0x12f0#64) 544 ∗ ptsToUninit (sp + 0x1510#64) 544 ∗ ptsToUninit (sp + 0x1730#64) 0x360) := by
      rw [uninit_split_at sp 0x1a0 0xf30 0x9c0, uninit_split_at sp 0x10d0 544 0x7a0, uninit_split_at sp 0x12f0 544 0x580, uninit_split_at sp 0x1510 544 0x360]
    have hm30c0 : ptsToUninit (sp + 0x30c0#64) 0x18 = (ptsToUninit (sp + 0x30c0#64) 8 ∗ ptsToUninit (sp + 0x30c8#64) 8 ∗ ptsToUninit (sp + 0x30d0#64) 8) := by
      rw [uninit_split_at sp 0x30c0 8 16, uninit_split_at sp 0x30c8 8 8]
    have hc4 := hcont rb4
    rw [← hrb4, hm1a0, hm30c0] at hc4
    exact Reaches.mono_pre (by drop_frame) hc4
  refine Reaches.mono_pre (by sponge_perm)
    (step_sample_sponge6 (capSub := capSub) (Q := ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗ (ptsTo rowBase .full (List.replicate 1536 0#8) ∗ Q))
      hpl rbP hsp hsp_bnd (by omega) hseed fun rbEnd =>
      step_sample_init (Q := ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗ (ptsTo rowBase .full (List.replicate 1536 0#8) ∗ Q))
        rbEnd hsp hsp_bnd (by omega) (fun rbD hws0 hws1 hws2 => hdone rbD 0 hws0 hws1 hws2)
        fun rbRef c0 c1 c2 hws0 hws1 hws2 hlt hcl0 hcl1 hcl2 =>
          Reaches.mono_pre (by dsimp only [E1RefillPre, keccakPermuteN]; sponge_perm)
            (encaps1_refill_fuel_row (maxWit + 1) maxWit rbRef (extra := 0) hsp hw0 hw1 hw2 (by omega) hlt hcl0 hcl1 hcl2 hdone))

attribute [local irreducible] dualLane keccakF1600 sAbs in
private theorem step_encaps1_div_row_enter {pl : LinkPlacement} (hpl : Encaps1Placement pl)
    (rbP : MachineRegs) {sp : BitVec 64} {capSub r : Nat} {seed : List (BitVec 8)} {Q : SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64)
    (hr : r < 3) (hseed : seed.length = 32) (hdiv : ¬ RowTerm3 seed r) :
    Reaches (fun _ => False) (pl.atomAddr encapsulate1SerializedAtom.id + 0x504#64)
      (Encaps1LoadedCtx pl ∗ regsOwn (sampleNttOuterRegs rbP pl sp (BitVec.ofNat 64 r)) ∗
        StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗ ptsToUninit (sp + 0x1a0#64) 0x18f0 ∗
        ptsToUninit (sp + 0x30c0#64) 0x18 ∗ ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗ Q)
      (fun pc => ⌜pc = pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64⌝ ∗ Encaps1LoopInv pl sp capSub seed emp r 0) := by
  refine Reaches.mono_pre (by drop_frame)
    (step_sample_sponge6 (capSub := capSub) (Q := ptsToUninit (sp + 0x36c0#64) 0x1f8) hpl rbP hsp hsp_bnd hr hseed fun rbEnd =>
      step_sample_init (Q := ptsToUninit (sp + 0x36c0#64) 0x1f8) rbEnd hsp hsp_bnd hr
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc0 hc1 hc2 => False.elim (false_of_not_rowTerm3_clamped256 hdiv hc0 hc1 hc2))
        fun rbRef c0 c1 c2 hws0 hws1 hws2 _ hcl0 hcl1 hcl2 =>
          Reaches.mono_pre (by dsimp only [E1RefillPre, keccakPermuteN]; drop_frame)
            (pack_encaps1LoopInv (rbRef := rbRef) (capSub := capSub) (Q := emp) hcl0 hcl1 hcl2))

local elab "e1_ws_len" nStx:num : tactic => Lean.Elab.Tactic.withMainContext do
  let nExpr := Lean.mkNatLit nStx.getNat; let g ← Lean.Elab.Tactic.getMainGoal
  let ws := ((((← Lean.instantiateMVars (← g.getType)).getArg! 2).getArg! 1).getArg! 1).getArg! 0 |>.getArg! 2
  let bs := ws.getArg! 0; let off := ws.getArg! 1; let patch := ws.getArg! 2
  let expectedPrevTy ← Lean.Meta.mkEq (← Lean.Meta.mkAppM ``List.length #[bs]) nExpr
  let mut hprev? : Option Lean.Expr := none; let mut prevFVar? : Option Lean.FVarId := none
  for decl in (← Lean.getLCtx) do
    if !decl.isImplementationDetail && (← Lean.instantiateMVars decl.type) == expectedPrevTy then
      hprev? := some decl.toExpr
      if decl.userName.eraseMacroScopes == `hws_len then prevFVar? := some decl.fvarId
  let some hprev := hprev? | Lean.Meta.throwTacticEx `e1_ws_len g m!"missing length hyp"
  let hwMVar ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar
    (← Lean.Meta.mkAppM ``LE.le #[← Lean.Meta.mkAppM ``HAdd.hAdd #[off, ← Lean.Meta.mkAppM ``List.length #[patch]], nExpr])
  let _ ← Lean.Elab.Tactic.run hwMVar.mvarId! do
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      simp (config := { failIfUnchanged := false }) only [
        Carbon.Pure.leBytes128_length, Carbon.Pure.leBytes64_length, Carbon.Pure.leBytes32_length,
        List.length_append, List.length_cons, List.length_nil] <;> decide))
  let prf := Lean.mkApp6 (Lean.mkConst ``writeSlice_len_of_eq) bs patch off nExpr hprev (← Lean.instantiateMVars hwMVar)
  let newTy ← Lean.Meta.mkEq (← Lean.Meta.mkAppM ``List.length #[ws]) nExpr
  let (_, g') ← (← g.assert `hws_len newTy prf).intro1P
  Lean.Elab.Tactic.replaceMainGoal [← match prevFVar? with | some fid => g'.tryClear fid | none => Pure.pure g']

private theorem split_uninit_2cd0_sample (sp : BitVec 64) : ptsToUninit (sp + 0x2cd0#64) 0x1530 =
    (ptsToUninit (sp + 0x2cd0#64) 0x3f0 ∗ ptsToUninit (sp + 0x30c0#64) 0x18 ∗ ptsToUninit (sp + 0x30d8#64) 0x5e8 ∗ ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗ ptsToUninit (sp + 0x38b8#64) 0x948) := by
  rw [uninit_split_at sp 0x2cd0 0x3f0 0x1140, uninit_split_at sp 0x30c0 0x18 0x1128, uninit_split_at sp 0x30d8 0x5e8 0xb40, uninit_split_at sp 0x36c0 0x1f8 0x948]
private theorem split_zeros_4608 (sp : BitVec 64) : ptsTo (sp + 0x1ad0#64) .full (List.replicate 4608 0#8) =
    (ptsTo (sp + 0x1ad0#64) .full (List.replicate 1536 0#8) ∗ ptsTo (sp + 0x20d0#64) .full (List.replicate 1536 0#8) ∗ ptsTo (sp + 0x26d0#64) .full (List.replicate 1536 0#8)) := by
  have hz : List.replicate 4608 (0#8 : BitVec 8) = List.replicate 1536 0#8 ++ (List.replicate 1536 0#8 ++ List.replicate 1536 0#8) := by
    rw [List.replicate_append_replicate, List.replicate_append_replicate]
  rw [hz, ptsTo_append (by simp only [List.length_append, List.length_replicate]; decide), ptsTo_append (by simp only [List.length_replicate]; decide)]
  simp only [List.length_replicate]
  rw [show (sp + 0x1ad0#64) + BitVec.ofNat 64 1536 = sp + 0x20d0#64 by rw [BitVec.add_assoc]; rfl,
      show (sp + 0x20d0#64) + BitVec.ofNat 64 1536 = sp + 0x26d0#64 by rw [BitVec.add_assoc]; rfl]

set_option maxHeartbeats 800000 in
attribute [local irreducible] Carbon.Pure.writeSlice sha3_512List in
private theorem step_encaps1_to_0504 {pl : LinkPlacement} (hpl : Encaps1Placement pl)
    {rb0 : MachineRegs} {stackNeed : Nat} {dqHdr dqRand : Dfrac} {hdr rand : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hstack : 18336 ≤ stackNeed) (hx1 : hdr.length = rb0.x1.toNat)
    (hx6 : 32 ≤ rb0.x6.toNat) (hrand : rand.length = 32) (hge64 : 64 ≤ hdr.length)
    (hcont : ∀ (rbP : MachineRegs), let sp := (rb0.sp - 0x90#64) - 17056#64
      sp.toNat % 16 = 0 → sp.toNat + 17056 ≤ 2 ^ 64 → Reaches (fun _ => False) (pl.atomAddr encapsulate1SerializedAtom.id + 0x504#64)
        (Encaps1LoadedCtx pl ∗ regsOwn (sampleNttOuterRegs rbP pl sp 0#64) ∗ StackBelow sp 1136 ∗ sampleNttConstSlots sp (hdr.take 32) ∗
          ptsToUninit (sp + 0x1a0#64) 0x18f0 ∗ ptsToUninit (sp + 0x30c0#64) 0x18 ∗ ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗
          ptsTo (sp + 0x1ad0#64) .full (List.replicate 1536 0#8) ∗ ptsTo (sp + 0x20d0#64) .full (List.replicate 1536 0#8)) post) :
    Reaches (fun _ => False) (pl.symAddr mlkemEncaps1Sym)
      (Encaps1LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗ ptsTo rb0.x0 dqHdr hdr ∗ ptsTo rb0.x2 dqRand rand) post := by
  rw [hpl.sym_encaps1]
  have hne_hdr : hdr ≠ [] := by intro h; simp [h] at hge64
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ptsTo rb0.x0 dqHdr hdr ∗ (Encaps1LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗ ptsTo rb0.x2 dqRand rand)) ?_
  refine Reaches_ptsTo_va_bound hne_hdr fun hhdr_va => ?_
  have hhdr_bnd : rb0.x0.toNat + hdr.length ≤ 2 ^ 64 := Nat.le_trans hhdr_va (by decide)
  have hhdr64_bnd : rb0.x0.toNat + 64 ≤ 2 ^ 64 := by omega
  set hdr64 := hdr.take 64
  have hhdr64_len : hdr64.length = 64 := List.length_take_of_le hge64
  have hhdr_split : ptsTo rb0.x0 dqHdr hdr = (ptsTo rb0.x0 dqHdr hdr64 ∗ ptsTo (rb0.x0 + 64#64) dqHdr (hdr.drop 64)) := by
    conv_lhs => rw [← List.take_append_drop 64 hdr]
    rw [ptsTo_append (by rw [← List.length_append, List.take_append_drop]; omega), hhdr64_len]
  have hdup : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded encapsulate1Atom pl ∗ Encaps1LoadedCtx pl := by
    conv_lhs => rw [pers_dup (Encaps1LoadedCtx pl)]
    exact sepConj_mono_left _ (ctx_encaps1 pl)
  refine Reaches.mono_pre (P' := ⌜18336 ≤ rb0.sp.toNat⌝ ∗ (ptsToUninit (rb0.sp - 0x90#64) 128 ∗ ptsToUninit ((rb0.sp - 0x90#64) + 0x80#64) 16 ∗
      CodeAtomLoaded encapsulate1Atom pl ∗ regsOwn rb0 ∗ ptsTo rb0.x0 dqHdr hdr64 ∗ StackBelow (rb0.sp - 0x90#64) 18192 ∗ Encaps1LoadedCtx pl ∗ ptsTo rb0.x2 dqRand rand))
    (by
      rw [hhdr_split]; sep_rw [stackBelow_shrink hstack]
      refine Entails.trans (by drop_frame : _ ⊢ StackBelow rb0.sp 18336 ∗ (Encaps1LoadedCtx pl ∗ regsOwn rb0 ∗ ptsTo rb0.x0 dqHdr hdr64 ∗ ptsTo rb0.x2 dqRand rand)) ?_
      refine Entails.trans (sepConj_mono_left _ (stackBelow_sp_bound rb0.sp 18336)) ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hcap => pure_sepConj_intro_left hcap ?_
      refine Entails.trans (sepConj_mono_left _ (stackBelow_alloc (sp := rb0.sp) (by decide : 144 ≤ 18336))) ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
      rw [show rb0.sp - BitVec.ofNat 64 144 = rb0.sp - 0x90#64 from rfl, show (144 : Nat) = 128 + 16 from rfl, ptsToUninit_add (by decide)]
      exact Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hdup)) (by drop_frame))
    (Reaches.pure_left fun hsp0_cap => ?_)
  let spSub := rb0.sp - 0x90#64
  have hspSub16 : spSub.toNat % 16 = 0 := bv64_sub_mod16 hsp0
  have hspSub_bnd : spSub.toNat + 144 ≤ 2 ^ 64 := sp_toNat_sub_bnd hsp0_cap (n := 144) (by decide)
  have hspSub128_bnd : spSub.toNat + 128 ≤ 2 ^ 64 := by omega
  refine Reaches.materialize_uninit spSub 128 fun stk0 hws_len => ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ptsToUninit (spSub + 0x80#64) 16 ∗ (CodeAtomLoaded encapsulate1Atom pl ∗ regsOwn rb0 ∗ ptsTo spSub .full stk0 ∗ ptsTo rb0.x0 dqHdr hdr64 ∗ StackBelow spSub 18192 ∗ Encaps1LoadedCtx pl ∗ ptsTo rb0.x2 dqRand rand)) ?_
  refine Reaches.materialize_uninit (spSub + 0x80#64) 16 fun save0 hsave0_len => ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢ CodeAtomLoaded encapsulate1Atom pl ∗ regsOwn rb0 ∗ ptsTo spSub .full stk0 ∗ ptsTo (spSub + 0x80#64) .full save0 ∗ ptsTo rb0.x0 dqHdr hdr64 ∗ StackBelow spSub 18192 ∗ Encaps1LoadedCtx pl ∗ ptsTo rb0.x2 dqRand rand) ?_
  have hcond : ConditionHolds .HI (subPState rb0.x1 0x3f#64) = true := by
    rw [Carbon.conditionHolds_HI_subPState, decide_eq_true_iff, BitVec.lt_def, show (0x3f#64 : BitVec 64).toNat = 63 from rfl, ← hx1]; omega
  dsimp only [spSub] at hspSub16 hspSub_bnd hspSub128_bnd ⊢
  rcases rb0 with ⟨x0_0, x1_0, x2_0, x3_0, x4_0, x5_0, x6_0, x7_0, x8_0, x9_0, x10_0, x11_0, x12_0, x13_0, x14_0, x15_0, x16_0, x17_0, x18_0, x19_0, x20_0, x21_0, x22_0, x23_0, x24_0, x25_0, x26_0, x27_0, x28_0, x29_0, x30_0, sp0, pstate0, fpsr0, simd0⟩; cases simd0
  dsimp only at hx1 hx6 hcond hsp0 hsp0_cap hspSub16 hspSub_bnd hspSub128_bnd hhdr64_bnd hcont ⊢
  have hstk0_len : stk0.length = 128 := hws_len
  sym_step; sym_branch hcond
  sym_steps to 0x34; e1_ws_len 128; sym_steps to 0x40; e1_ws_len 128
  sym_steps to 0x44; e1_ws_len 128; sym_steps to 0x48; e1_ws_len 128
  sym_steps to 0x50; e1_ws_len 128; sym_steps to 0x54; e1_ws_len 128
  sym_steps to 0x5c; e1_ws_len 128; sym_steps to 0x60; e1_ws_len 128
  obtain ⟨hstkF_len, hstkF_take32⟩ := wrap_shuffle_take32 hdr64 stk0 hhdr64_len hstk0_len
    (congrArg (· :: []) (trunc8_zext_getD0 (by omega : 1 ≤ hdr64.length)))
  generalize writeSlice _ 1 _ = stkF at hstkF_len hstkF_take32 ⊢
  have hstkF64_len : (stkF.take 64).length = 64 := List.length_take_of_le (by omega)
  have hstkF_split : ptsTo (sp0 - 0x90#64) .full stkF =
      (ptsTo (sp0 - 0x90#64) .full (stkF.take 64) ∗ ptsTo ((sp0 - 0x90#64) + 64#64) .full (stkF.drop 64)) := by
    conv_lhs => rw [← List.take_append_drop 64 stkF]
    rw [ptsTo_append (by simp [hstkF_len]), hstkF64_len]
  rw [hstkF_split]
  refine Reaches.mono_pre (by drop_frame : _ ⊢ Encaps1LoadedCtx pl ∗ regsOwn _ ∗
    (StackBelow (sp0 - 0x90#64) 18192 ∗ ptsTo (sp0 - 0x90#64) .full (stkF.take 64) ∗ ptsTo _ dqRand rand)) ?_
  refine step_atom_call26_enter (ctx_encaps1 pl)
    (r := { offset := 0x60, kind := .call26, target := .atom encapsulate1SerializedAtom.id 0, addend := 0 })
    (by decide) rfl rfl rfl hpl.ven_wrap_ser (by decide) (by decide) ?_
  simp only [LinkPlacement.targetBase, BitVec.add_zero]
  refine FromSeedSubBase.bind_regs fun rb1 hrb1 => ?_
  have hrb1_sp : rb1.sp = sp0 - 0x90#64 := by subst hrb1; rfl
  have hrb1_x1 : rb1.x1 = sp0 - 0x90#64 := by subst hrb1; rfl
  have hrb1_x2 : rb1.x2 = x2_0 := by subst hrb1; rfl
  have hrb1_x6 : 32 ≤ rb1.x6.toNat := by subst hrb1; exact hx6
  refine Reaches.mono_pre (by rw [hrb1_sp, hrb1_x1, hrb1_x2, sepConj_emp]; sep_perm : _ ⊢
    Encaps1LoadedCtx pl ∗ regsOwn rb1 ∗ StackBelow rb1.sp 18192 ∗ ptsTo rb1.x1 .full (stkF.take 64) ∗ ptsTo rb1.x2 dqRand rand ∗ emp) ?_
  refine step_ser_prologue hpl (keccak_neon_holds hpl.toKeccak) rb1
    (cap := 18192) (hdr64 := stkF.take 64) (randBytes := rand) (R := emp)
    (hrb1_sp ▸ hspSub16) (Nat.le_refl _) hrb1_x6 hstkF64_len hrand fun sp hsp_def _ hsp_al hsp_bnd rbP => ?_
  have hsp_eq : sp = (sp0 - 0x90#64) - 17056#64 := by rw [← hsp_def, hrb1_sp]
  subst hsp_eq
  have htake32_eq : (stkF.take 64).take 32 = hdr.take 32 := by
    rw [List.take_take, Nat.min_eq_left (by decide), hstkF_take32]; dsimp only [hdr64]; rw [List.take_take, Nat.min_eq_left (by decide)]
  rw [htake32_eq, split_zeros_4608, split_uninit_2cd0_sample]
  exact Reaches.mono_pre (by drop_frame) (hcont rbP hsp_al hsp_bnd)

private theorem step_encaps1_to_hdr {pl : LinkPlacement} (hpl : Encaps1Placement pl)
    {rb0 : MachineRegs} {stackNeed : Nat} {dqHdr dqRand : Dfrac} {hdr rand : List (BitVec 8)}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hstack : 18336 ≤ stackNeed) (hx1 : hdr.length = rb0.x1.toNat)
    (hx6 : 32 ≤ rb0.x6.toNat) (hrand : rand.length = 32) (hdiv : ¬ Mlkem768Encaps1Terminates hdr) :
    ∃ (sp : BitVec 64) (r : Nat), sp.toNat % 16 = 0 ∧ ¬ RowTerm3 (hdr.take 32) r ∧
      Reaches (fun _ => False) (pl.symAddr mlkemEncaps1Sym)
        (Encaps1LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗ ptsTo rb0.x0 dqHdr hdr ∗ ptsTo rb0.x2 dqRand rand)
        (fun pc => ⌜pc = pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64⌝ ∗ Encaps1LoopInv pl sp 1136 (hdr.take 32) emp r 0) := by
  have hge64 : 64 ≤ hdr.length := by by_contra hlt; exact hdiv (Or.inl (Nat.lt_of_not_le hlt))
  have hmat_div : ¬ Shake128MatrixTerminates (hdr.take 32) 3 := fun hm => hdiv (Or.inr hm)
  have hseed : (hdr.take 32).length = 32 := List.length_take_of_le (by omega)
  let sp := (rb0.sp - 0x90#64) - 17056#64
  have hsp16 : sp.toNat % 16 = 0 := bv64_sub_mod16 (bv64_sub_mod16 hsp0)
  rcases exists_first_div_idx3 hseed hmat_div with hr0 | ⟨ht0, hr1⟩ | ⟨ht0, ht1, hr2⟩
  · exact ⟨sp, 0, hsp16, hr0, step_encaps1_to_0504 hpl hsp0 hstack hx1 hx6 hrand hge64 fun rbP h16 hbnd =>
      step_encaps1_div_row_enter hpl rbP h16 hbnd (by decide) hseed hr0⟩
  · refine ⟨sp, 1, hsp16, hr1, step_encaps1_to_0504 hpl hsp0 hstack hx1 hx6 hrand hge64 fun rbP h16 hbnd => ?_⟩
    exact reaches_of_entails (step_encaps1_term_row_lt2 (r := 0) (rowBase := sp + 0x1ad0#64) (Q := emp) hpl rbP h16 hbnd (by decide) hseed ht0 rfl fun rb1 =>
      step_encaps1_div_row_enter hpl rb1 h16 hbnd (by decide) hseed hr1 (Q := emp)) (by drop_frame)
  · refine ⟨sp, 2, hsp16, hr2, step_encaps1_to_0504 hpl hsp0 hstack hx1 hx6 hrand hge64 fun rbP h16 hbnd => ?_⟩
    exact reaches_of_entails (step_encaps1_term_row_lt2 (r := 0) (rowBase := sp + 0x1ad0#64) (Q := ptsTo (sp + 0x20d0#64) .full (List.replicate 1536 0#8))
      hpl rbP h16 hbnd (by decide) hseed ht0 rfl fun rb1 => reaches_of_entails
        (step_encaps1_term_row_lt2 (r := 1) (rowBase := sp + 0x20d0#64) (Q := emp) hpl rb1 h16 hbnd (by decide) hseed ht1 rfl fun rb2 =>
          step_encaps1_div_row_enter hpl rb2 h16 hbnd (by decide) hseed hr2 (Q := emp)) (by drop_frame)) (by drop_frame)

theorem step_encaps1_diverge_execAt_of_onStop {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pl : LinkPlacement} (hpl : Encaps1Placement pl) {rb : MachineRegs} {stackNeed : Nat}
    {dqHdr dqRand : Dfrac} {hdr rand : List (BitVec 8)} (hsp : rb.sp.toNat % 16 = 0) (hstack : 18336 ≤ stackNeed)
    (hx1 : hdr.length = rb.x1.toNat) (hx6 : 32 ≤ rb.x6.toNat) (hrand : rand.length = 32) (hdiv : ¬ Mlkem768Encaps1Terminates hdr)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pl.symAddr mlkemEncaps1Sym → MachineRegs.ofState u = rb →
      u.mem.readBytes rb.x0 hdr.length = hdr → (∀ sf, Steps Program.pureMem u sf → sf.status = .Running) → onStop u) :
    (stopAllowed onStop ∗ (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqHdr hdr ∗ ptsTo rb.x2 dqRand rand)) ⊢
      ExecAt onExit (pl.symAddr mlkemEncaps1Sym) := by
  obtain ⟨sp, row, hsp16, hrow_div, hEntry⟩ := step_encaps1_to_hdr hpl hsp hstack hx1 hx6 hrand hdiv
  let pc_hdr := pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64
  let pc_mid := pl.atomAddr encapsulate1SerializedAtom.id + 0x25e0#64
  exact stop_diverge_loop (pc_hdr := pc_hdr) (pc_mid := fun _ => pc_mid)
    (Inv := fun r => Encaps1LoopInv pl sp 1136 (hdr.take 32) emp row r)
    (Mid := fun r => IncLoopMid pc_mid pc_hdr (Encaps1LoopInv pl sp 1136 (hdr.take 32) emp row (r + 1)))
    (rb := rb) (ptr := rb.x0) (dq := dqHdr) (bs := hdr)
    (by sep_frame) hEntry (fun r => encaps1_loop_mid hsp16 hrow_div r) (fun _ => reaches_back_incLoopMid)
    (fun _ => bv_add_ne_of_ne _ 0x25e0#64 0x2580#64 (by decide)) hstop

end LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768Encaps
