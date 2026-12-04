/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttSponge -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttUnpack -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Keccak67
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttInit
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDec
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDecTriples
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
# `Decaps768` `SampleNTT` Extra-Block Refill Loop `DEC#6..DEC#7` & Row Termination (`Decaps768SampleNttRefill`)

Proves one refill iteration (`+0x6380 -> +0x4060 ∨ +0x6380`), bounded-fuel induction under
`Shake128MatrixTerminates rho 3`, and the complete per-row sponge+init+refill step
`step_sample_row_to_4060` (`+0x42f4 -> +0x4060`) (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttRefill

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open Carbon (MachineRegs SepProp Reaches regsOwn ptsTo ptsToUninit)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure (decapsCtx_neonCode)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom zetasAtom Decaps768Placement Decaps768LoadedCtx decapsulateNeonAtom_len
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Keccak67 (
  dec6Regs dec6EntryStack dec6ExitStack step_dec6_loop
  dec7Regs dec7EntryStack dec7ExitStack step_dec7_loop
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttInit (
  add_eq_hadd readReg64_gpr9 readReg64_gpr10 readReg64_gpr11 hx23_norm1
  reaches_of_entails step_clamp_c0_tail step_rej_chunks_ed_aligned step_sample_init
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttSponge (
  decapsSampleConstSlots decapsOuterRegs decaps_ctx_rc step_sample_sponge6
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttUnpack (sampleRefillRegs sampleRefillStack)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase (sAbs keccakF1600_permuteN)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs (
  csel_clampSampled clamp_lt256_of_blo clamp_eq256_of_not_blo
  clamp_eq256_of_bhs clamp_lt256_of_not_bhs
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDecTriples (
  rejEncDecSubAtom codeAtomLoaded_rejDec_extra rejEncDecRegs
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  packHalfwordsLE rejChunksFoldPure clampSampled RejSlotRawInv RejSlotClampedInv
  shake128BlockAt_length parseRej12Candidates_shake128FirstBlocks_succ
  Shake128MatrixTerminates_seed_len32 extra_lt_of_lt256
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  keccakF1600 keccakExtractRate keccakPermuteN shake128BlockAt
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (
  shake128FirstBlocks parseRej12Candidates Shake128MatrixTerminates
)

private theorem refill_entails_of_eq {P Q : SepProp} (h : P = Q) : P ⊢ Q :=
  h ▸ Carbon.Entails.refl P

private meta partial def unfocusInTree (rFVarId : Lean.FVarId) (rChain hLeaf : Lean.Expr) (e : Lean.Expr) :
    Lean.Meta.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let ec := e.cleanupAnnotations
  if ec.isFVar && ec.fvarId! == rFVarId then return some (rChain, hLeaf)
  else if ec.isAppOfArity ``Carbon.sepConj 2 then
    let l := ec.getArg! 0; let r := ec.getArg! 1
    if let some (r', hr) ← unfocusInTree rFVarId rChain hLeaf r then
      return some (Lean.mkApp2 (Lean.mkConst ``Carbon.sepConj) l r',
        Lean.mkAppN (Lean.mkConst ``Carbon.sepConj_mono_right) #[l, r, r', hr])
    else if let some (l', hl) ← unfocusInTree rFVarId rChain hLeaf l then
      return some (Lean.mkApp2 (Lean.mkConst ``Carbon.sepConj) l' r,
        Lean.mkAppN (Lean.mkConst ``Carbon.sepConj_mono_left) #[l, l', r, hl])
    else return none
  else return none

local elab "refill_unfocus" ppSpace hId:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let some hDecl := (← Lean.getLCtx).findFromUserName? hId.getId | Lean.throwError "unknown {hId}"
    let some (_, lhs, rhs) := (← Lean.instantiateMVars hDecl.type).cleanupAnnotations.eq? | Lean.throwError "not eq"
    let lhsC := lhs.cleanupAnnotations
    let rFVarId := lhsC.fvarId!
    let tgt := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations
    let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
    let hLeaf := Lean.mkApp3 (Lean.mkConst ``refill_entails_of_eq) lhsC rhs hDecl.toExpr
    let some (pre', hEnt) ← unfocusInTree rFVarId rhs hLeaf preActual | Lean.throwError "not found"
    let mSub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (Lean.mkApp4 (Lean.mkConst ``Carbon.Reaches) onExit pc pre' post)
    g.assign (Lean.mkAppN (Lean.mkConst ``Carbon.Reaches.mono_pre) #[onExit, pc, preActual, pre', post, hEnt, mSub])
    Lean.Elab.Tactic.replaceMainGoal [← mSub.mvarId!.tryClearMany #[hDecl.fvarId, rFVarId]]

/-! ## 1. Relocation-Free Sub-Atoms (`+0x6380 .. +0x70b8`) -/

private def b6Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x6380 0x60
private def b7aBytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x66f8 0xb4
private def b7bBytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x67ac 0xb4
private def uRefBytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x6b8c 0x128
private def rejRefHdrBytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x6cb4 0x30
private def clampRefBytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x6fe8 0xd0

private theorem cal_b6 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 358 b6Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6380#64)) :=
  (decapsCtx_neonCode pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 358) (start := 0x6380) (len := 0x60) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))
private theorem cal_b7a (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 359 b7aBytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x66f8#64)) :=
  (decapsCtx_neonCode pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 359) (start := 0x66f8) (len := 0xb4) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))
private theorem cal_b7b (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 360 b7bBytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x67ac#64)) :=
  (decapsCtx_neonCode pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 360) (start := 0x67ac) (len := 0xb4) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))
private theorem cal_uref (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 361 uRefBytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6b8c#64)) :=
  (decapsCtx_neonCode pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 361) (start := 0x6b8c) (len := 0x128) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))
private theorem cal_rej_ref_hdr (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 362 rejRefHdrBytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6cb4#64)) :=
  (decapsCtx_neonCode pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 362) (start := 0x6cb4) (len := 0x30) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))
private theorem cal_clamp_ref (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 363 clampRefBytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6fe8#64)) :=
  (decapsCtx_neonCode pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 363) (start := 0x6fe8) (len := 0xd0) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))

private theorem rate_eq_shake128BlockAt (rho : List (BitVec 8)) (r c extra : Nat) :
    keccakExtractRate 21 (keccakF1600 (keccakPermuteN (extra + 2) (sAbs rho r c))) =
      shake128BlockAt (rho ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 c]) (extra + 3) := by
  rw [keccakF1600_permuteN]; rfl

/-! ## 2. Single Refill Iteration (`step_sample_refill_one`, `+0x6380 -> +0x4060 ∨ +0x6380`) -/

attribute [local irreducible] dualLane keccakF1600 sAbs keccakPermuteN in
/-- Steps one refill iteration (`DEC#6`, `DEC#7`, 3-block unpack, 3-col `rej_uniform` on `7` chunks,
    and `ClampRefill`), advancing `extra -> extra + 1` or exiting to `+0x4060` when all 3 counts reach `256`. -/
theorem step_sample_refill_one {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rbRef : MachineRegs) {sp : BitVec 64} {r extra c0 c1 c2 : Nat}
    {rho : List (BitVec 8)} {hws0 hws1 hws2 : List (BitVec 16)}
    {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hcl0_in : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3))) c0 hws0)
    (hcl1_in : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3))) c1 hws1)
    (hcl2_in : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3))) c2 hws2)
    (hdone : ∀ (rbDone : MachineRegs) (extraDone : Nat) (hws0' hws1' hws2' : List (BitVec 16)),
      rbDone.sp = sp → rbDone.x8 = BitVec.ofNat 64 (r + 1) →
      rbDone.x19 = 544#64 → rbDone.x20 = BitVec.ofNat 64 r →
      rbDone.x21 = pl.atomAddr keccakRcAtom.id → rbDone.x22 = pl.atomAddr zetasAtom.id →
      rbDone.x23 = (sp + 0x5160#64) + 11#64 → rbDone.x24 = sp + 0x16b0#64 →
      rbDone.x25 = sp + 0x5268#64 → rbDone.x26 = 256#64 →
      rbDone.x27 = sp + 0x4b60#64 → rbDone.x28 = sp + 0x5160#64 → rbDone.x29 = sp + 0x6500#64 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (extraDone + 3))) 256 hws0' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (extraDone + 3))) 256 hws1' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (extraDone + 3))) 256 hws2' →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x4060#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rbDone ∗ decapsSampleConstSlots sp rho ∗
          ptsToUninit (sp + 0x260#64) 0x6f0 ∗
          ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE hws0') ∗
          ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE hws1') ∗
          ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE hws2') ∗
          ptsTo (sp + 0x4b60#64) .full (leBytes64 256#64) ∗
          ptsTo (sp + 0x4b68#64) .full (leBytes64 256#64) ∗
          ptsTo (sp + 0x4b70#64) .full (leBytes64 256#64) ∗
          ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ Q) post)
    (hnext : ∀ (rbNext : MachineRegs) (c0' c1' c2' : Nat) (hws0' hws1' hws2' : List (BitVec 16)),
      let sA' := keccakPermuteN (extra + 3) (sAbs rho r 0)
      let sB' := keccakPermuteN (extra + 3) (sAbs rho r 1)
      let sC' := keccakPermuteN (extra + 3) (sAbs rho r 2)
      (c0' < 256 ∨ c1' < 256 ∨ c2' < 256) →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 4))) c0' hws0' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 4))) c1' hws1' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 4))) c2' hws2' →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x6380#64)
        (Decaps768LoadedCtx pl ∗ regsOwn (sampleRefillRegs rbNext pl sp r sA' sB' sC') ∗
          decapsSampleConstSlots sp rho ∗ sampleRefillStack sp sA' sB' sC' ∗
          ptsToUninit (sp + 0x260#64) 0x250 ∗
          ptsToUninit (sp + 0x770#64) 0x10 ∗ ptsToUninit (sp + 0x790#64) 0x10 ∗ ptsToUninit (sp + 0x7b0#64) 0x10 ∗
          ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE hws0') ∗
          ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE hws1') ∗
          ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE hws2') ∗
          ptsTo (sp + 0x4b60#64) .full (leBytes64 (BitVec.ofNat 64 c0')) ∗
          ptsTo (sp + 0x4b68#64) .full (leBytes64 (BitVec.ofNat 64 c1')) ∗
          ptsTo (sp + 0x4b70#64) .full (leBytes64 (BitVec.ofNat 64 c2')) ∗
          ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ Q) post) :
    let sA := keccakPermuteN (extra + 2) (sAbs rho r 0)
    let sB := keccakPermuteN (extra + 2) (sAbs rho r 1)
    let sC := keccakPermuteN (extra + 2) (sAbs rho r 2)
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x6380#64)
      (Decaps768LoadedCtx pl ∗ regsOwn (sampleRefillRegs rbRef pl sp r sA sB sC) ∗
        decapsSampleConstSlots sp rho ∗ sampleRefillStack sp sA sB sC ∗
        ptsToUninit (sp + 0x260#64) 0x250 ∗
        ptsToUninit (sp + 0x770#64) 0x10 ∗ ptsToUninit (sp + 0x790#64) 0x10 ∗ ptsToUninit (sp + 0x7b0#64) 0x10 ∗
        ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE hws0) ∗
        ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE hws1) ∗
        ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE hws2) ∗
        ptsTo (sp + 0x4b60#64) .full (leBytes64 (BitVec.ofNat 64 c0)) ∗
        ptsTo (sp + 0x4b68#64) .full (leBytes64 (BitVec.ofNat 64 c1)) ∗
        ptsTo (sp + 0x4b70#64) .full (leBytes64 (BitVec.ofNat 64 c2)) ∗
        ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ Q) post := by
  dsimp only [sampleRefillRegs, sampleRefillStack]
  keccak_open_scratches
  decaps_with_sub (decaps_ctx_rc pl)
  decaps_with_sub (decapsCtx_neonCode pl)
  -- 1. B6 (`+0x6380 .. +0x63e0`) + DEC#6 (`+0x63e0 -> +0x66f8`)
  decaps_with_sub (cal_b6 pl)
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x6380#64 =
    (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6380#64)).atomAddr (subAtom 358 b6Bytes).id from rfl]
  sponge_focus_offs_ext sp [0x4d0, 0x510, 0x520, 0x560, 0x570, 0x610, 0x620, 0x6b0, 0x6c0, 0x750, 0x780, 0x870, 0x8f0, 0x940]
  intro R_b6 hR_b6
  ntt768_chunk_steps (latch := false) to 0x60
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
  refill_unfocus hR_b6
  rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6380#64)).atomAddr (subAtom 358 b6Bytes).id + 0x60#64 =
    pl.atomAddr decapsulateNeonAtom.id + 0x63e0#64 by
      change (pl.atomAddr decapsulateNeonAtom.id + 0x6380#64) + 0x60#64 = _; rw [BitVec.add_assoc]; rfl]
  decaps_sponge_step_loop step_dec6_loop dec6Regs dec6EntryStack pl sp
    (keccakPermuteN (extra + 2) (sAbs rho r 0))
    (keccakPermuteN (extra + 2) (sAbs rho r 1)) hsp
  · intro rbS6
    dsimp only [dec6Regs, dec6ExitStack]; keccak_open_scratches
    -- 2. B7a (`+0x66f8 .. +0x67ac`) + B7b (`+0x67ac .. +0x6860`) + DEC#7 (`+0x6860 -> +0x6b8c`)
    decaps_with_sub (cal_b7a pl)
    rw [show pl.atomAddr decapsulateNeonAtom.id + 0x66f8#64 =
      (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x66f8#64)).atomAddr (subAtom 359 b7aBytes).id from rfl]
    sponge_focus_offs_ext sp [0x4d0, 0x4e0, 0x4f0, 0x500, 0x510, 0x520, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x600, 0x610, 0x620, 0x650, 0x660, 0x750, 0x760, 0x780, 0x7a0, 0x7c0, 0x7d0, 0x7e0, 0x7f0, 0x800, 0x820, 0x830, 0x860, 0x8a0, 0x8c0, 0x8e0, 0x8f0, 0x900, 0x940]
    intro R_b7a hR_b7a
    ntt768_chunk_steps (latch := false) to 0xb4
    refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
    refill_unfocus hR_b7a
    rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x66f8#64)).atomAddr (subAtom 359 b7aBytes).id + 0xb4#64 =
      pl.atomAddr decapsulateNeonAtom.id + 0x67ac#64 by
        change (pl.atomAddr decapsulateNeonAtom.id + 0x66f8#64) + 0xb4#64 = _; rw [BitVec.add_assoc]; rfl]
    decaps_with_sub (cal_b7b pl)
    rw [show pl.atomAddr decapsulateNeonAtom.id + 0x67ac#64 =
      (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x67ac#64)).atomAddr (subAtom 360 b7bBytes).id from rfl]
    sponge_focus_offs_ext sp [0x4b0, 0x4c0, 0x530, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x630, 0x640, 0x670, 0x680, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x710, 0x720, 0x730, 0x740, 0x810, 0x840, 0x880, 0x890, 0x8b0, 0x8d0, 0x910]
    intro R_b7b hR_b7b
    ntt768_chunk_steps (latch := false) to 0xb4
    refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
    refill_unfocus hR_b7b
    rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x67ac#64)).atomAddr (subAtom 360 b7bBytes).id + 0xb4#64 =
      pl.atomAddr decapsulateNeonAtom.id + 0x6860#64 by
        change (pl.atomAddr decapsulateNeonAtom.id + 0x67ac#64) + 0xb4#64 = _; rw [BitVec.add_assoc]; rfl]
    decaps_sponge_step_loop step_dec7_loop dec7Regs dec7EntryStack pl sp
      (keccakPermuteN (extra + 2) (sAbs rho r 2))
      (keccakPermuteN (extra + 2) (sAbs rho r 2)) hsp
    · intro rbS7
      dsimp only [dec7Regs, dec7ExitStack]
      refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
      refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
      keccak_open_scratches
      decaps_split_uninit_5160 sp
      -- 3. UnpackRefill (`+0x6b8c .. +0x6cb4`)
      decaps_with_sub (cal_uref pl)
      rw [show pl.atomAddr decapsulateNeonAtom.id + 0x6b8c#64 =
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6b8c#64)).atomAddr (subAtom 361 uRefBytes).id from rfl]
      sponge_focus_offs_ext sp [0x4b0, 0x4c0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x630, 0x640, 0x650, 0x660, 0x670, 0x680, 0x6e0, 0x6f0, 0x700, 0x710, 0x720, 0x730, 0x7c0, 0x7d0, 0x820, 0x850, 0x870, 0x930, 0x5160, 0x5170, 0x5180, 0x5190, 0x51a0, 0x51b0, 0x51c0, 0x51d0, 0x51e0, 0x51f0, 0x5200, 0x5208, 0x5218, 0x5228, 0x5238, 0x5248, 0x5258, 0x5268, 0x5288, 0x52a8, 0x52b0, 0x52c0, 0x52d0, 0x52e0, 0x52f0, 0x5300, 0x5310, 0x5320, 0x5330, 0x5340, 0x5350]
      intro R_ur hR_ur
      ntt768_chunk_steps (latch := false) to 0x128
      refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
      refill_unfocus hR_ur
      rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6b8c#64)).atomAddr (subAtom 361 uRefBytes).id + 0x128#64 =
        pl.atomAddr decapsulateNeonAtom.id + 0x6cb4#64 by
          change (pl.atomAddr decapsulateNeonAtom.id + 0x6b8c#64) + 0x128#64 = _; rw [BitVec.add_assoc]; rfl]
      sponge_norm_rate_stores_arr sp 0x5160 0x5358
      sponge_fold_rate168_arr sp 0x5160 (keccakF1600 (keccakPermuteN (extra + 2) (sAbs rho r 0)))
      sponge_fold_rate168_arr sp 0x5208 (keccakF1600 (keccakPermuteN (extra + 2) (sAbs rho r 1)))
      sponge_fold_rate168_arr sp 0x52b0 (keccakF1600 (keccakPermuteN (extra + 2) (sAbs rho r 2)))
      rw [rate_eq_shake128BlockAt rho r 0 extra,
          rate_eq_shake128BlockAt rho r 1 extra,
          rate_eq_shake128BlockAt rho r 2 extra]
      -- 4. 3-column refill `rej_uniform` (`+0x6cb4 .. +0x6fe8`, `rem = 6` -> `7` chunks = `168` B)
      decaps_focus_with_ctx sp [0x16b0, 0x18d0, 0x1af0, 0x4b60, 0x4b68, 0x4b70, 0x5160, 0x5208, 0x52b0]
      intro R_rej hR_rej
      -- Col 0 (`+0x6cb4 -> +0x6cc8 -> +0x6cf4`)
      decaps_with_sub (cal_rej_ref_hdr pl)
      rw [show pl.atomAddr decapsulateNeonAtom.id + 0x6cb4#64 =
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6cb4#64)).atomAddr (subAtom 362 rejRefHdrBytes).id from rfl]
      sponge_focus_offs_ext sp [0x4b60]
      intro R_rr0 hR_rr0
      ntt768_chunk_steps to 0x2c
      sym_step
      refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
      subst hR_rr0
      rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6cb4#64)).atomAddr (subAtom 362 rejRefHdrBytes).id + 0x40#64 =
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6ce4#64)).atomAddr rejEncDecSubAtom.id + 0x10#64 by
          change (pl.atomAddr decapsulateNeonAtom.id + 0x6cb4#64) + 0x40#64 =
            (pl.atomAddr decapsulateNeonAtom.id + 0x6ce4#64) + 0x10#64
          rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
      have hc0_le271 : c0 ≤ 271 := Nat.le_trans hcl0_in.sampled_le_256 (by decide)
      have hcal_rej : Decaps768LoadedCtx pl ⊢
          CodeAtomLoaded rejEncDecSubAtom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6ce4#64)) :=
        (decapsCtx_neonCode pl).trans (codeAtomLoaded_rejDec_extra pl)
      decaps_with_sub hcal_rej
      grab_regs_own rbRej0
      refine reaches_of_entails
        (step_rej_chunks_ed_aligned (pl := shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6ce4#64))
          (dq := .full) (slotPtr := sp + 0x16b0#64) (bufPtr := sp + 0x5160#64)
          (sampled := c0) (hws := hws0)
          (buf := shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3))
          rbRej0 6 (by dsimp only [rbRej0]) (by dsimp only [rbRej0])
          (by dsimp only [rbRej0]; bv_omega) (by dsimp only [rbRej0]; rfl)
          hc0_le271 (by decide) hcl0_in.1.1
          (by rw [shake128BlockAt_length]) (by rw [shake128BlockAt_length]; decide)
          fun wb0 ac0 t00 t01 t02 pst0 => ?_) (by sep_cancel; exact Carbon.Entails.refl _)
      dsimp only [rejEncDecRegs, rbRej0]; repeat rw [add_eq_hadd]
      repeat rw [BitVec.add_assoc]; try dsimp only [BitVec.reduceAdd]
      have hraw0_inv : RejSlotRawInv
          (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 4)))
          (rejChunksFoldPure (shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3)) 7 c0 hws0).1
          (rejChunksFoldPure (shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3)) 7 c0 hws0).2 := by
        have hst := RejSlotRawInv.step_chunks hcl0_in.1
          (shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3)) 7
          (by rw [shake128BlockAt_length])
        rw [List.take_of_length_le (by rw [shake128BlockAt_length]),
            ← parseRej12Candidates_shake128FirstBlocks_succ] at hst
        exact hst
      generalize hres0 : rejChunksFoldPure (shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3)) 7 c0 hws0 = res0 at hraw0_inv ⊢
      rcases res0 with ⟨raw0, hws0'⟩
      dsimp only at hraw0_inv ⊢
      have hraw0_le : raw0 ≤ 271 := by rcases hraw0_inv.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
      -- Col 0 -> Col 1 (`+0x6cb8 .. +0x6cf4`)
      decaps_with_sub (cal_rej_ref_hdr pl)
      rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6ce4#64)).atomAddr rejEncDecSubAtom.id - 0x2c#64 =
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6cb4#64)).atomAddr (subAtom 362 rejRefHdrBytes).id + 0x4#64 by
          change (pl.atomAddr decapsulateNeonAtom.id + 0x6ce4#64) - 0x2c#64 =
            (pl.atomAddr decapsulateNeonAtom.id + 0x6cb4#64) + 0x4#64
          rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]; rfl]
      sponge_focus_offs_ext sp [0x4b60, 0x4b68]
      intro R_rr1 hR_rr1
      ntt768_chunk_steps to 0x10
      sym_branch hbr_c1
      · exfalso; change (1#64 == 3#64) = true at hbr_c1; exact absurd hbr_c1 (by decide)
      · try rw [← show (sp + 0x4b60#64) + (1#64 <<< 3) = sp + 0x4b68#64 by
          change (sp + 0x4b60#64) + 8#64 = sp + 0x4b68#64; rw [BitVec.add_assoc]; rfl]
        ntt768_chunk_steps to 0x2c
        try rw [show (sp + 0x4b60#64) + (1#64 <<< 3) = sp + 0x4b68#64 by
          change (sp + 0x4b60#64) + 8#64 = sp + 0x4b68#64; rw [BitVec.add_assoc]; rfl]
        sym_step
        refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
        subst hR_rr1
        rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6cb4#64)).atomAddr (subAtom 362 rejRefHdrBytes).id + 0x40#64 =
          (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6ce4#64)).atomAddr rejEncDecSubAtom.id + 0x10#64 by
            change (pl.atomAddr decapsulateNeonAtom.id + 0x6cb4#64) + 0x40#64 =
              (pl.atomAddr decapsulateNeonAtom.id + 0x6ce4#64) + 0x10#64
            rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
        have hc1_le271 : c1 ≤ 271 := Nat.le_trans hcl1_in.sampled_le_256 (by decide)
        repeat rw [add_eq_hadd]; repeat rw [BitVec.add_assoc]; try dsimp only [BitVec.reduceAdd]
        grab_regs_own rbRej1
        refine reaches_of_entails
          (step_rej_chunks_ed_aligned (pl := shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6ce4#64))
            (dq := .full) (slotPtr := sp + 0x18d0#64) (bufPtr := sp + 0x5208#64)
            (sampled := c1) (hws := hws1)
            (buf := shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3))
            rbRej1 6 (by dsimp only [rbRej1]) (by dsimp only [rbRej1])
            (by dsimp only [rbRej1]; bv_omega) (by dsimp only [rbRej1]; rfl)
            hc1_le271 (by decide) hcl1_in.1.1
            (by rw [shake128BlockAt_length]) (by rw [shake128BlockAt_length]; decide)
            fun wb1 ac1 t10 t11 t12 pst1 => ?_) (by sep_cancel; exact Carbon.Entails.refl _)
        dsimp only [rejEncDecRegs, rbRej1]
        repeat rw [BitVec.add_assoc]
        have hraw1_inv : RejSlotRawInv
            (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 4)))
            (rejChunksFoldPure (shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3)) 7 c1 hws1).1
            (rejChunksFoldPure (shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3)) 7 c1 hws1).2 := by
          have hst := RejSlotRawInv.step_chunks hcl1_in.1
            (shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3)) 7
            (by rw [shake128BlockAt_length])
          rw [List.take_of_length_le (by rw [shake128BlockAt_length]),
              ← parseRej12Candidates_shake128FirstBlocks_succ] at hst
          exact hst
        generalize hres1 : rejChunksFoldPure (shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3)) 7 c1 hws1 = res1 at hraw1_inv ⊢
        rcases res1 with ⟨raw1, hws1'⟩
        dsimp only at hraw1_inv ⊢
        have hraw1_le : raw1 ≤ 271 := by rcases hraw1_inv.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
        -- Col 1 -> Col 2 (`+0x6cb8 .. +0x6cf4`)
        decaps_with_sub (cal_rej_ref_hdr pl)
        rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6ce4#64)).atomAddr rejEncDecSubAtom.id - 0x2c#64 =
          (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6cb4#64)).atomAddr (subAtom 362 rejRefHdrBytes).id + 0x4#64 by
            change (pl.atomAddr decapsulateNeonAtom.id + 0x6ce4#64) - 0x2c#64 =
              (pl.atomAddr decapsulateNeonAtom.id + 0x6cb4#64) + 0x4#64
            rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]; rfl]
        sponge_focus_offs_ext sp [0x4b68, 0x4b70]
        intro R_rr2 hR_rr2
        try rw [← show (sp + 0x4b60#64) + (1#64 <<< 3) = sp + 0x4b68#64 by
          change (sp + 0x4b60#64) + 8#64 = sp + 0x4b68#64; rw [BitVec.add_assoc]; rfl]
        ntt768_chunk_steps to 0x10
        try rw [show (sp + 0x4b60#64) + (1#64 <<< 3) = sp + 0x4b68#64 by
          change (sp + 0x4b60#64) + 8#64 = sp + 0x4b68#64; rw [BitVec.add_assoc]; rfl]
        sym_branch hbr_c2
        · exfalso; change (2#64 == 3#64) = true at hbr_c2; exact absurd hbr_c2 (by decide)
        · try rw [← show (sp + 0x4b60#64) + (2#64 <<< 3) = sp + 0x4b70#64 by
            change (sp + 0x4b60#64) + 16#64 = sp + 0x4b70#64; rw [BitVec.add_assoc]; rfl]
          ntt768_chunk_steps to 0x2c
          try rw [show (sp + 0x4b60#64) + (2#64 <<< 3) = sp + 0x4b70#64 by
            change (sp + 0x4b60#64) + 16#64 = sp + 0x4b70#64; rw [BitVec.add_assoc]; rfl]
          sym_step
          refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
          subst hR_rr2
          rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6cb4#64)).atomAddr (subAtom 362 rejRefHdrBytes).id + 0x40#64 =
            (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6ce4#64)).atomAddr rejEncDecSubAtom.id + 0x10#64 by
              change (pl.atomAddr decapsulateNeonAtom.id + 0x6cb4#64) + 0x40#64 =
                (pl.atomAddr decapsulateNeonAtom.id + 0x6ce4#64) + 0x10#64
              rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
          have hc2_le271 : c2 ≤ 271 := Nat.le_trans hcl2_in.sampled_le_256 (by decide)
          repeat rw [add_eq_hadd]; repeat rw [BitVec.add_assoc]; try dsimp only [BitVec.reduceAdd]
          grab_regs_own rbRej2
          refine reaches_of_entails
            (step_rej_chunks_ed_aligned (pl := shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6ce4#64))
              (dq := .full) (slotPtr := sp + 0x1af0#64) (bufPtr := sp + 0x52b0#64)
              (sampled := c2) (hws := hws2)
              (buf := shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3))
              rbRej2 6 (by dsimp only [rbRej2]) (by dsimp only [rbRej2])
              (by dsimp only [rbRej2]; bv_omega) (by dsimp only [rbRej2]; rfl)
              hc2_le271 (by decide) hcl2_in.1.1
              (by rw [shake128BlockAt_length]) (by rw [shake128BlockAt_length]; decide)
              fun wb2 ac2 t20 t21 t22 pst2 => ?_) (by sep_cancel; exact Carbon.Entails.refl _)
          dsimp only [rejEncDecRegs, rbRej2]
          repeat rw [BitVec.add_assoc]
          have hraw2_inv : RejSlotRawInv
              (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 4)))
              (rejChunksFoldPure (shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3)) 7 c2 hws2).1
              (rejChunksFoldPure (shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3)) 7 c2 hws2).2 := by
            have hst := RejSlotRawInv.step_chunks hcl2_in.1
              (shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3)) 7
              (by rw [shake128BlockAt_length])
            rw [List.take_of_length_le (by rw [shake128BlockAt_length]),
                ← parseRej12Candidates_shake128FirstBlocks_succ] at hst
            exact hst
          generalize hres2 : rejChunksFoldPure (shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3)) 7 c2 hws2 = res2 at hraw2_inv ⊢
          rcases res2 with ⟨raw2, hws2'⟩
          dsimp only at hraw2_inv ⊢
          have hraw2_le : raw2 ≤ 271 := by rcases hraw2_inv.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
          -- Col 2 exit (`+0x6cb8 -> +0x6fe8`)
          decaps_with_sub (cal_rej_ref_hdr pl)
          rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6ce4#64)).atomAddr rejEncDecSubAtom.id - 0x2c#64 =
            (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6cb4#64)).atomAddr (subAtom 362 rejRefHdrBytes).id + 0x4#64 by
              change (pl.atomAddr decapsulateNeonAtom.id + 0x6ce4#64) - 0x2c#64 =
                (pl.atomAddr decapsulateNeonAtom.id + 0x6cb4#64) + 0x4#64
              rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]; rfl]
          sponge_focus_offs_ext sp [0x4b70]
          intro R_rr3 hR_rr3
          try rw [← show (sp + 0x4b60#64) + (2#64 <<< 3) = sp + 0x4b70#64 by
            change (sp + 0x4b60#64) + 16#64 = sp + 0x4b70#64; rw [BitVec.add_assoc]; rfl]
          ntt768_chunk_steps to 0x10
          try rw [show (sp + 0x4b60#64) + (2#64 <<< 3) = sp + 0x4b70#64 by
            change (sp + 0x4b60#64) + 16#64 = sp + 0x4b70#64; rw [BitVec.add_assoc]; rfl]
          sym_branch hbr_c3
          · refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
            subst hR_rr3
            sponge_drop_rej_sub
            subst hR_rej
            rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6cb4#64)).atomAddr (subAtom 362 rejRefHdrBytes).id + 0x334#64 =
              pl.atomAddr decapsulateNeonAtom.id + 0x6fe8#64 by
                change (pl.atomAddr decapsulateNeonAtom.id + 0x6cb4#64) + 0x334#64 = _; rw [BitVec.add_assoc]; rfl]
            sponge_norm_uninit_lits; sponge_free_range sp 0x5160 0x5358
            have hcl0 := RejSlotRawInv.clamp hraw0_inv
            have hcl1 := RejSlotRawInv.clamp hraw1_inv
            have hcl2 := RejSlotRawInv.clamp hraw2_inv
            -- 5. ClampRefill (`+0x6fe8 .. +0x70b8`)
            decaps_with_sub (cal_clamp_ref pl)
            rw [show pl.atomAddr decapsulateNeonAtom.id + 0x6fe8#64 =
              (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6fe8#64)).atomAddr (subAtom 363 clampRefBytes).id from rfl]
            sponge_focus_offs_ext sp [0x4e0, 0x4f0, 0x500, 0x530, 0x540, 0x550, 0x580, 0x590, 0x5a0, 0x690, 0x6a0, 0x6d0, 0x740, 0x760, 0x7a0, 0x7e0, 0x7f0, 0x800, 0x810, 0x830, 0x840, 0x880, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x8e0, 0x900, 0x910, 0x940, 0x4b60, 0x4b68, 0x4b70]
            intro R_clr hR_clr
            ntt768_chunk_steps (latch := false) to 0x28
            repeat rw [readReg64_gpr9]; rw [csel_clampSampled hraw0_le]
            ntt768_chunk_steps (latch := false) to 0x38
            repeat rw [readReg64_gpr10]; rw [csel_clampSampled hraw1_le]
            ntt768_chunk_steps (latch := false) to 0x68; ntt768_chunk_steps (latch := false) to 0x98
            ntt768_chunk_steps (latch := false) to 0xac
            repeat rw [readReg64_gpr11]; rw [csel_clampSampled hraw2_le]
            ntt768_chunk_steps (latch := false) to 0xc0
            sym_branch hbr_cl2 <;> repeat rw [readReg64_gpr11] at hbr_cl2
            · -- `raw2 < 256` -> `b.lo +0x6380` (`-0xc68`)
              refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
              subst hR_clr
              rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6fe8#64)).atomAddr (subAtom 363 clampRefBytes).id - 0xc68#64 =
                pl.atomAddr decapsulateNeonAtom.id + 0x6380#64 by
                  change (pl.atomAddr decapsulateNeonAtom.id + 0x6fe8#64) - 0xc68#64 = _
                  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
              rw [keccakF1600_permuteN, keccakF1600_permuteN, keccakF1600_permuteN, show (extra + 2) + 1 = extra + 3 from rfl]
              have hc2_lt := clamp_lt256_of_blo hraw2_le hbr_cl2
              rw [hx23_norm1 sp]
              sponge_match_exit sp sampleRefillStack (fun rbE =>
                Decaps768LoadedCtx pl ∗
                  regsOwn (sampleRefillRegs rbE pl sp r
                    (keccakPermuteN (extra + 3) (sAbs rho r 0))
                    (keccakPermuteN (extra + 3) (sAbs rho r 1))
                    (keccakPermuteN (extra + 3) (sAbs rho r 2))) ∗
                  decapsSampleConstSlots sp rho ∗
                  sampleRefillStack sp
                    (keccakPermuteN (extra + 3) (sAbs rho r 0))
                    (keccakPermuteN (extra + 3) (sAbs rho r 1))
                    (keccakPermuteN (extra + 3) (sAbs rho r 2)) ∗
                  ptsToUninit (sp + 0x260#64) 0x250 ∗
                  ptsToUninit (sp + 0x770#64) 0x10 ∗ ptsToUninit (sp + 0x790#64) 0x10 ∗ ptsToUninit (sp + 0x7b0#64) 0x10 ∗
                  ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE hws0') ∗
                  ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE hws1') ∗
                  ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE hws2') ∗
                  ptsTo (sp + 0x4b60#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw0))) ∗
                  ptsTo (sp + 0x4b68#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw1))) ∗
                  ptsTo (sp + 0x4b70#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw2))) ∗
                  ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ Q)
              exact hnext _ _ _ _ hws0' hws1' hws2' (Or.inr (Or.inr hc2_lt)) hcl0 hcl1 hcl2
            · -- `raw2 ≥ 256` -> `+0x70ac: cmp x10, #0x100; +0x70b0: b.hs +0x6378`
              have hc2_eq := clamp_eq256_of_not_blo hraw2_le hbr_cl2
              ntt768_chunk_steps (latch := false) to 0xc8
              sym_branch hbr_cl1 <;> repeat rw [readReg64_gpr10] at hbr_cl1
              · -- `raw1 ≥ 256` -> `b.hs +0x6378` (`-0xc70`)
                have hc1_eq := clamp_eq256_of_bhs hraw1_le hbr_cl1
                refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
                subst hR_clr
                rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6fe8#64)).atomAddr (subAtom 363 clampRefBytes).id - 0xc70#64 =
                  pl.atomAddr decapsulateNeonAtom.id + 0x6378#64 by
                    change (pl.atomAddr decapsulateNeonAtom.id + 0x6fe8#64) - 0xc70#64 = _
                    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
                rw [keccakF1600_permuteN, keccakF1600_permuteN, keccakF1600_permuteN, show (extra + 2) + 1 = extra + 3 from rfl]
                decaps_focus_with_ctx sp []
                intro R_tl hR_tl
                rw [hx23_norm1 sp]
                grab_regs_own rbTail
                refine reaches_of_entails
                  (step_clamp_c0_tail (Q := R_tl) rbTail hraw0_le rfl
                    (fun pst' hc0_eq => ?_)
                    (fun pst' hc0_lt => ?_)) (by sponge_perm)
                · subst hR_tl
                  rw [hc0_eq] at hcl0 ⊢; rw [hc1_eq] at hcl1 ⊢; rw [hc2_eq] at hcl2 ⊢
                  sponge_norm_uninit_lits; sponge_free_range sp 0x260 0x950
                  refine Reaches.mono_pre (by sponge_perm)
                    (hdone { rbTail with pstate := pst' } (extra + 1) hws0' hws1' hws2' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcl0 hcl1 hcl2)
                · subst hR_tl
                  dsimp only [rbTail]
                  sponge_match_exit sp sampleRefillStack (fun rbE =>
                    Decaps768LoadedCtx pl ∗
                      regsOwn (sampleRefillRegs rbE pl sp r
                        (keccakPermuteN (extra + 3) (sAbs rho r 0))
                        (keccakPermuteN (extra + 3) (sAbs rho r 1))
                        (keccakPermuteN (extra + 3) (sAbs rho r 2))) ∗
                      decapsSampleConstSlots sp rho ∗
                      sampleRefillStack sp
                        (keccakPermuteN (extra + 3) (sAbs rho r 0))
                        (keccakPermuteN (extra + 3) (sAbs rho r 1))
                        (keccakPermuteN (extra + 3) (sAbs rho r 2)) ∗
                      ptsToUninit (sp + 0x260#64) 0x250 ∗
                      ptsToUninit (sp + 0x770#64) 0x10 ∗ ptsToUninit (sp + 0x790#64) 0x10 ∗ ptsToUninit (sp + 0x7b0#64) 0x10 ∗
                      ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE hws0') ∗
                      ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE hws1') ∗
                      ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE hws2') ∗
                      ptsTo (sp + 0x4b60#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw0))) ∗
                      ptsTo (sp + 0x4b68#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw1))) ∗
                      ptsTo (sp + 0x4b70#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw2))) ∗
                      ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ Q)
                  exact hnext _ _ _ _ hws0' hws1' hws2' (Or.inl hc0_lt) hcl0 hcl1 hcl2
              · -- `raw1 < 256` -> `+0x70b4: b +0x6380` (`-0xc68`)
                have hc1_lt := clamp_lt256_of_not_bhs hraw1_le hbr_cl1
                sym_step
                refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
                subst hR_clr
                rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6fe8#64)).atomAddr (subAtom 363 clampRefBytes).id - 0xc68#64 =
                  pl.atomAddr decapsulateNeonAtom.id + 0x6380#64 by
                    change (pl.atomAddr decapsulateNeonAtom.id + 0x6fe8#64) - 0xc68#64 = _
                    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
                rw [keccakF1600_permuteN, keccakF1600_permuteN, keccakF1600_permuteN, show (extra + 2) + 1 = extra + 3 from rfl]
                rw [hx23_norm1 sp]
                sponge_match_exit sp sampleRefillStack (fun rbE =>
                  Decaps768LoadedCtx pl ∗
                    regsOwn (sampleRefillRegs rbE pl sp r
                      (keccakPermuteN (extra + 3) (sAbs rho r 0))
                      (keccakPermuteN (extra + 3) (sAbs rho r 1))
                      (keccakPermuteN (extra + 3) (sAbs rho r 2))) ∗
                    decapsSampleConstSlots sp rho ∗
                    sampleRefillStack sp
                      (keccakPermuteN (extra + 3) (sAbs rho r 0))
                      (keccakPermuteN (extra + 3) (sAbs rho r 1))
                      (keccakPermuteN (extra + 3) (sAbs rho r 2)) ∗
                    ptsToUninit (sp + 0x260#64) 0x250 ∗
                    ptsToUninit (sp + 0x770#64) 0x10 ∗ ptsToUninit (sp + 0x790#64) 0x10 ∗ ptsToUninit (sp + 0x7b0#64) 0x10 ∗
                    ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE hws0') ∗
                    ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE hws1') ∗
                    ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE hws2') ∗
                    ptsTo (sp + 0x4b60#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw0))) ∗
                    ptsTo (sp + 0x4b68#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw1))) ∗
                    ptsTo (sp + 0x4b70#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw2))) ∗
                    ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ Q)
                exact hnext _ _ _ _ hws0' hws1' hws2' (Or.inr (Or.inl hc1_lt)) hcl0 hcl1 hcl2
          · exfalso; change (3#64 == 3#64) = false at hbr_c3; exact absurd hbr_c3 (by decide)

/-! ## 3. Bounded-Fuel Refill Induction & Full Row Step (`+0x42f4 -> +0x4060`) -/

private theorem step_sample_refill_fuel {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fuel maxWit : Nat) (rbRef : MachineRegs) {sp : BitVec 64} {r extra c0 c1 c2 : Nat}
    {rho : List (BitVec 8)} {hws0 hws1 hws2 : List (BitVec 16)}
    {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hw0 : ∃ w0 ≤ maxWit, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (w0 + 3))).length)
    (hw1 : ∃ w1 ≤ maxWit, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (w1 + 3))).length)
    (hw2 : ∃ w2 ≤ maxWit, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (w2 + 3))).length)
    (hfuel : maxWit + 1 - extra ≤ fuel)
    (hlt : c0 < 256 ∨ c1 < 256 ∨ c2 < 256)
    (hcl0 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3))) c0 hws0)
    (hcl1 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3))) c1 hws1)
    (hcl2 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3))) c2 hws2)
    (hdone : ∀ (rbDone : MachineRegs) (extraDone : Nat) (hws0' hws1' hws2' : List (BitVec 16)),
      rbDone.sp = sp → rbDone.x8 = BitVec.ofNat 64 (r + 1) →
      rbDone.x19 = 544#64 → rbDone.x20 = BitVec.ofNat 64 r →
      rbDone.x21 = pl.atomAddr keccakRcAtom.id → rbDone.x22 = pl.atomAddr zetasAtom.id →
      rbDone.x23 = (sp + 0x5160#64) + 11#64 → rbDone.x24 = sp + 0x16b0#64 →
      rbDone.x25 = sp + 0x5268#64 → rbDone.x26 = 256#64 →
      rbDone.x27 = sp + 0x4b60#64 → rbDone.x28 = sp + 0x5160#64 → rbDone.x29 = sp + 0x6500#64 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (extraDone + 3))) 256 hws0' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (extraDone + 3))) 256 hws1' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (extraDone + 3))) 256 hws2' →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x4060#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rbDone ∗ decapsSampleConstSlots sp rho ∗
          ptsToUninit (sp + 0x260#64) 0x6f0 ∗
          ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE hws0') ∗
          ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE hws1') ∗
          ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE hws2') ∗
          ptsTo (sp + 0x4b60#64) .full (leBytes64 256#64) ∗
          ptsTo (sp + 0x4b68#64) .full (leBytes64 256#64) ∗
          ptsTo (sp + 0x4b70#64) .full (leBytes64 256#64) ∗
          ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ Q) post) :
    let sA := keccakPermuteN (extra + 2) (sAbs rho r 0)
    let sB := keccakPermuteN (extra + 2) (sAbs rho r 1)
    let sC := keccakPermuteN (extra + 2) (sAbs rho r 2)
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x6380#64)
      (Decaps768LoadedCtx pl ∗ regsOwn (sampleRefillRegs rbRef pl sp r sA sB sC) ∗
        decapsSampleConstSlots sp rho ∗ sampleRefillStack sp sA sB sC ∗
        ptsToUninit (sp + 0x260#64) 0x250 ∗
        ptsToUninit (sp + 0x770#64) 0x10 ∗ ptsToUninit (sp + 0x790#64) 0x10 ∗ ptsToUninit (sp + 0x7b0#64) 0x10 ∗
        ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE hws0) ∗
        ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE hws1) ∗
        ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE hws2) ∗
        ptsTo (sp + 0x4b60#64) .full (leBytes64 (BitVec.ofNat 64 c0)) ∗
        ptsTo (sp + 0x4b68#64) .full (leBytes64 (BitVec.ofNat 64 c1)) ∗
        ptsTo (sp + 0x4b70#64) .full (leBytes64 (BitVec.ofNat 64 c2)) ∗
        ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ Q) post := by
  have hex_lt : extra < maxWit := by
    rcases hlt with hc0 | hc1 | hc2
    · rcases hw0 with ⟨w0, hw0_le, hw0_ge⟩
      exact Nat.lt_of_lt_of_le (extra_lt_of_lt256 (hcl0.lt256_iff.mp hc0) hw0_ge) hw0_le
    · rcases hw1 with ⟨w1, hw1_le, hw1_ge⟩
      exact Nat.lt_of_lt_of_le (extra_lt_of_lt256 (hcl1.lt256_iff.mp hc1) hw1_ge) hw1_le
    · rcases hw2 with ⟨w2, hw2_le, hw2_ge⟩
      exact Nat.lt_of_lt_of_le (extra_lt_of_lt256 (hcl2.lt256_iff.mp hc2) hw2_ge) hw2_le
  induction fuel generalizing extra c0 c1 c2 hws0 hws1 hws2 rbRef with
  | zero => omega
  | succ f ih =>
    exact step_sample_refill_one rbRef hsp hcl0 hcl1 hcl2 hdone
      fun rbNext c0' c1' c2' hws0' hws1' hws2' hlt' hcl0' hcl1' hcl2' =>
        ih rbNext (extra := extra + 1) (by omega) hlt' hcl0' hcl1' hcl2' (by
          rcases hlt' with hc0' | hc1' | hc2'
          · rcases hw0 with ⟨w0, hw0_le, hw0_ge⟩
            exact Nat.lt_of_lt_of_le (extra_lt_of_lt256 (hcl0'.lt256_iff.mp hc0') hw0_ge) hw0_le
          · rcases hw1 with ⟨w1, hw1_le, hw1_ge⟩
            exact Nat.lt_of_lt_of_le (extra_lt_of_lt256 (hcl1'.lt256_iff.mp hc1') hw1_ge) hw1_le
          · rcases hw2 with ⟨w2, hw2_le, hw2_ge⟩
            exact Nat.lt_of_lt_of_le (extra_lt_of_lt256 (hcl2'.lt256_iff.mp hc2') hw2_ge) hw2_le)

/-- Complete per-row sponge + initial `rej_uniform` + terminating refill loop (`+0x42f4 -> +0x4060`)
    under `Shake128MatrixTerminates rho 3`. -/
theorem step_sample_row_to_4060 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (rbP : MachineRegs) {sp : BitVec 64} {r : Nat}
    {rho : List (BitVec 8)} {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hr : r < 3) (hrho : rho.length = 32) (hterm : Shake128MatrixTerminates rho 3)
    (hdone : ∀ (rbDone : MachineRegs) (extraDone : Nat) (hws0 hws1 hws2 : List (BitVec 16)),
      rbDone.sp = sp → rbDone.x8 = BitVec.ofNat 64 (r + 1) →
      rbDone.x19 = 544#64 → rbDone.x20 = BitVec.ofNat 64 r →
      rbDone.x21 = pl.atomAddr keccakRcAtom.id → rbDone.x22 = pl.atomAddr zetasAtom.id →
      rbDone.x23 = (sp + 0x5160#64) + 11#64 → rbDone.x24 = sp + 0x16b0#64 →
      rbDone.x25 = sp + 0x5268#64 → rbDone.x26 = 256#64 →
      rbDone.x27 = sp + 0x4b60#64 → rbDone.x28 = sp + 0x5160#64 → rbDone.x29 = sp + 0x6500#64 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (extraDone + 3))) 256 hws0 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (extraDone + 3))) 256 hws1 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (extraDone + 3))) 256 hws2 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x4060#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rbDone ∗ decapsSampleConstSlots sp rho ∗
          ptsToUninit (sp + 0x260#64) 0x6f0 ∗
          ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE hws0) ∗
          ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE hws1) ∗
          ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE hws2) ∗
          ptsTo (sp + 0x4b60#64) .full (leBytes64 256#64) ∗
          ptsTo (sp + 0x4b68#64) .full (leBytes64 256#64) ∗
          ptsTo (sp + 0x4b70#64) .full (leBytes64 256#64) ∗
          ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ Q) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x42f4#64)
      (Decaps768LoadedCtx pl ∗ regsOwn (decapsOuterRegs rbP pl sp (BitVec.ofNat 64 r)) ∗
        decapsSampleConstSlots sp rho ∗ ptsToUninit (sp + 0x260#64) 0x6f0 ∗
        ptsToUninit (sp + 0x16b0#64) 0x660 ∗ ptsToUninit (sp + 0x4b60#64) 0x18 ∗
        ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ Q) post := by
  refine Reaches.mono_pre (by sep_perm)
    (step_sample_sponge6 (Q := ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ Q)
      hpl rbP hsp hsp_bnd hr hrho fun rbEnd => ?_)
  exact step_sample_init (Q := ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ Q)
    rbEnd hsp hsp_bnd hr
    (fun rbDone hws0 hws1 hws2 hsp' hx8 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hc0 hc1 hc2 =>
      Reaches.mono_pre (by sep_perm)
        (hdone rbDone 0 hws0 hws1 hws2 hsp' hx8 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hc0 hc1 hc2))
    fun rbRef c0 c1 c2 hws0 hws1 hws2 hlt hcl0 hcl1 hcl2 => by
      rcases Shake128MatrixTerminates_seed_len32 hterm hrho hr (by decide : 0 < 3) with ⟨w0, hw0⟩
      rcases Shake128MatrixTerminates_seed_len32 hterm hrho hr (by decide : 1 < 3) with ⟨w1, hw1⟩
      rcases Shake128MatrixTerminates_seed_len32 hterm hrho hr (by decide : 2 < 3) with ⟨w2, hw2⟩
      let maxWit := max w0 (max w1 w2)
      exact Reaches.mono_pre (by sep_perm)
        (step_sample_refill_fuel (maxWit + 1) maxWit rbRef hsp
          ⟨w0, by omega, hw0⟩ ⟨w1, by omega, hw1⟩ ⟨w2, by omega, hw2⟩
          (by omega) hlt hcl0 hcl1 hcl2 hdone)

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttRefill
