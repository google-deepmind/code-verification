/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleSponge
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleInit
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak67
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDecTriples
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDec
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleInit
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleUnpack
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak67
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase

/-!
# `SampleNTT` Extra-Block Refill Loop `E1#6..7` & Termination (`Encaps1SampleRefill`)

Proves one refill iteration (`+0x2580 -> +0x026c ∨ +0x2580`), bounded-fuel termination under
`Shake128MatrixTerminates seed 3`, and the complete per-row sponge+init+refill step
`step_sample_row_to_026c` (`+0x0504 -> +0x026c`) (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleRefill

private theorem entails_of_eq {P Q : Carbon.SepProp} (h : P = Q) : P ⊢ Q :=
  h ▸ Carbon.Entails.refl P

meta partial def unfocusInTree (rFVarId : Lean.FVarId) (rChain hLeaf : Lean.Expr) (e : Lean.Expr) :
    Lean.Meta.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let ec := e.cleanupAnnotations
  if ec.isFVar && ec.fvarId! == rFVarId then
    return some (rChain, hLeaf)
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

elab "sponge_unfocus" ppSpace hId:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let lctx ← Lean.getLCtx
    let some hDecl := lctx.findFromUserName? hId.getId
      | Lean.throwError "sponge_unfocus: unknown hypothesis {hId}"
    let hTy := (← Lean.instantiateMVars hDecl.type).cleanupAnnotations
    let some (_, lhs, rhs) := hTy.eq?
      | Lean.throwError "sponge_unfocus: expected equality, got {hTy}"
    let lhsC := lhs.cleanupAnnotations
    if !lhsC.isFVar then Lean.throwError "sponge_unfocus: LHS must be an fvar, got {lhsC}"
    let rFVarId := lhsC.fvarId!
    let tgt := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations
    let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1
    let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
    let hLeaf := Lean.mkApp3 (Lean.mkConst ``entails_of_eq) lhsC rhs hDecl.toExpr
    let some (pre', hEnt) ← unfocusInTree rFVarId rhs hLeaf preActual
      | Lean.throwError "sponge_unfocus: {lhsC} not found in precondition"
    let mSub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar
      (Lean.mkApp4 (Lean.mkConst ``Carbon.Reaches) onExit pc pre' post)
    g.assign (Lean.mkAppN (Lean.mkConst ``Carbon.Reaches.mono_pre)
      #[onExit, pc, preActual, pre', post, hEnt, mSub])
    let mSubId ← mSub.mvarId!.tryClearMany #[hDecl.fvarId, rFVarId]
    Lean.Elab.Tactic.replaceMainGoal [mSubId]

open Arm64 (leBytes64 PState)
open Arm64.Process (ProcessOutcome)
open Carbon (
  MachineRegs SepProp Entails Reaches StackBelow regsOwn ptsTo ptsToUninit ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom Encaps1Placement Encaps1LoadedCtx ctx_ser
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue (
  sampleNttConstSlots sampleNttOuterRegs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase (
  sAbs keccakF1600_permuteN ctx_rc
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleSponge (step_sample_sponge6)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs (
  sampleRefillRegs
  csel_clampSampled clamp_lt256_of_blo clamp_eq256_of_not_blo
  clamp_eq256_of_bhs clamp_lt256_of_not_bhs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleInit (
  sampleRefillStack2 step_clamp_c0_tail step_sample_init
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak67 (
  e16Regs e16EntryStack e16ExitStack step_e16_loop
  e17Regs e17EntryStack e17ExitStack step_e17_loop
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDecTriples (
  rejEncDecSubAtom codeAtomLoaded_rejE1_extra rejEncDecRegs
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDec (step_rej_chunks_ed)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  keccakF1600 keccakExtractRate keccakPermuteN shake128BlockAt
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (
  shake128FirstBlocks parseRej12Candidates Shake128MatrixTerminates
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  packHalfwordsLE rejChunksFoldPure clampSampled RejSlotRawInv RejSlotClampedInv
  shake128BlockAt_length parseRej12Candidates_shake128FirstBlocks_succ
  Shake128MatrixTerminates_seed_len32 extra_lt_of_lt256
)

/-! ## 1. Relocation-Free Sub-Atoms (`+0x2580 .. +0x3280`) -/

private theorem reaches_of_entails {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post : BitVec 64 → SepProp} (hr : Reaches onExit pc P' post) (h : P ⊢ P') :
    Reaches onExit pc P post := Reaches.mono_pre h hr

private theorem add_eq_hadd (a b : BitVec 64) : Add.add a b = a + b := rfl
private theorem readReg64_gpr9 (r : MachineRegs) : r.readReg64 (.gpr 9#5) = r.x9 := rfl
private theorem readReg64_gpr10 (r : MachineRegs) : r.readReg64 (.gpr 10#5) = r.x10 := rfl
private theorem readReg64_gpr11 (r : MachineRegs) : r.readReg64 (.gpr 11#5) = r.x11 := rfl
private theorem hx26_norm1 (sp : BitVec 64) : sp + BitVec.ofNat 64 14027 = (sp + 0x36c0#64) + 11#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem parent_len_ser : encapsulate1SerializedAtom.bytes.length = 31732 := rfl

private def b6Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x2580 0x60
private def b7aBytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x2904 0xbc
private def b7bBytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x29c0 0xb4
private def uRefBytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x2d78 0x10c
private def rejRefHdrBytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x2e84 0x30
private def clampRefBytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x31b8 0xc8

private theorem cal_b6 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 258 b6Bytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 258) (start := 0x2580) (len := 0x60) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))
private theorem cal_b7a (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 259 b7aBytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2904#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 259) (start := 0x2904) (len := 0xbc) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))
private theorem cal_b7b (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 260 b7bBytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x29c0#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 260) (start := 0x29c0) (len := 0xb4) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))
private theorem cal_uref (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 261 uRefBytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2d78#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 261) (start := 0x2d78) (len := 0x10c) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))
private theorem cal_rej_ref_hdr (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 262 rejRefHdrBytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 262) (start := 0x2e84) (len := 0x30) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))
private theorem cal_clamp_ref (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 263 clampRefBytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x31b8#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 263) (start := 0x31b8) (len := 0xc8) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))

private theorem rate_eq_shake128BlockAt (seed : List (BitVec 8)) (r c extra : Nat) :
    keccakExtractRate 21 (keccakF1600 (keccakPermuteN (extra + 2) (sAbs seed r c))) =
      shake128BlockAt (seed ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 c]) (extra + 3) := by
  rw [keccakF1600_permuteN]; rfl

private theorem step_rej_chunks_ed_aligned {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {dq : Carbon.Dfrac} {slotPtr bufPtr : BitVec 64}
    (rem : Nat) {sampled : Nat} {hws : List (BitVec 16)} {buf : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hx12 : rb.x12 = BitVec.ofNat 64 sampled) (hx13 : rb.x13 = slotPtr)
    (hx14 : rb.x14 = bufPtr + 11#64) (hx15 : rb.x15 = BitVec.ofNat 64 (rem + 1))
    (hs_le : sampled ≤ 271) (hrem : rem < 21) (hhws : hws.length = 272)
    (hbuf : 24 * (rem + 1) ≤ buf.length) (hbuf64 : buf.length ≤ 2 ^ 64)
    (hnext : ∀ (wbase' acc' x0' x1' x18' : BitVec 64) (pst' : PState),
      let res := rejChunksFoldPure buf (rem + 1) sampled hws
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id - 0x2c#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb (BitVec.ofNat 64 res.1) slotPtr
            ((bufPtr + BitVec.ofNat 64 (24 * (rem + 1))) + 11#64)
            0#64 wbase' acc' x0' x1' x18' pst') ∗
          ptsTo bufPtr dq buf ∗ ptsTo slotPtr .full (packHalfwordsLE res.2) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x10#64)
      (CodeAtomLoaded rejEncDecSubAtom pl ∗ regsOwn rb ∗
        ptsTo bufPtr dq buf ∗ ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  have hrb : rb = rejEncDecRegs rb (BitVec.ofNat 64 sampled) slotPtr (bufPtr + 11#64)
      (BitVec.ofNat 64 (rem + 1)) rb.x16 rb.x17 rb.x0 rb.x1 rb.x18 rb.pstate := by
    cases rb; simp_all [rejEncDecRegs]
  refine Reaches.mono_pre ?_
    (step_rej_chunks_ed (x16 := rb.x16) (x17 := rb.x17) (x0 := rb.x0) (x1 := rb.x1)
      (x18 := rb.x18) (pst := rb.pstate) rb rem hs_le hrem hhws hbuf hbuf64 hnext)
  conv => lhs; rw [hrb]
  exact Carbon.Entails.refl _

/-! ## 2. Single Refill Iteration (`step_sample_refill_one`, `+0x2580 -> +0x026c ∨ +0x2580`) -/

attribute [local irreducible] dualLane keccakF1600 sAbs keccakPermuteN in
/-- Steps one refill iteration (`E1#6`, `E1#7`, 3-block unpack, 3-col `rej_uniform` on `7` chunks,
    and `ClampRefill`), advancing `extra -> extra + 1` or exiting to `+0x026c` when all 3 counts reach `256`. -/
private theorem step_sample_refill_one {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rbRef : MachineRegs) {sp : BitVec 64} {capSub r extra c0 c1 c2 : Nat}
    {seed : List (BitVec 8)} {hws0 hws1 hws2 : List (BitVec 16)}
    {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hcl0_in : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3))) c0 hws0)
    (hcl1_in : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3))) c1 hws1)
    (hcl2_in : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3))) c2 hws2)
    (hdone : ∀ (rbDone : MachineRegs) (extraDone : Nat) (hws0' hws1' hws2' : List (BitVec 16)),
      rbDone.sp = sp → rbDone.x8 = BitVec.ofNat 64 (r + 1) →
      rbDone.x19 = pl.atomAddr keccakRcAtom.id → rbDone.x20 = sp + 0x10d0#64 →
      rbDone.x21 = sp + 0x30c0#64 → rbDone.x22 = BitVec.ofNat 64 r →
      rbDone.x23 = sp + 0x9b8#64 → rbDone.x24 = 544#64 →
      rbDone.x25 = sp + 0x37c8#64 → rbDone.x26 = (sp + 0x36c0#64) + 11#64 →
      rbDone.x27 = 256#64 → rbDone.x28 = sp + 0x36c0#64 → rbDone.x29 = sp + 0x4240#64 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) (extraDone + 3))) 256 hws0' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) (extraDone + 3))) 256 hws1' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) (extraDone + 3))) 256 hws2' →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x26c#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rbDone ∗ StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗
          ptsToUninit (sp + 0x1a0#64) 0xf30 ∗
          ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE hws0') ∗
          ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE hws1') ∗
          ptsTo (sp + 0x1510#64) .full (packHalfwordsLE hws2') ∗
          ptsToUninit (sp + 0x1730#64) 0x360 ∗
          ptsTo (sp + 0x30c0#64) .full (leBytes64 256#64) ∗
          ptsTo (sp + 0x30c8#64) .full (leBytes64 256#64) ∗
          ptsTo (sp + 0x30d0#64) .full (leBytes64 256#64) ∗
          ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗ Q) post)
    (hnext : ∀ (rbNext : MachineRegs) (c0' c1' c2' : Nat) (hws0' hws1' hws2' : List (BitVec 16)),
      let sA' := keccakPermuteN (extra + 3) (sAbs seed r 0)
      let sB' := keccakPermuteN (extra + 3) (sAbs seed r 1)
      let sC' := keccakPermuteN (extra + 3) (sAbs seed r 2)
      (c0' < 256 ∨ c1' < 256 ∨ c2' < 256) →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) (extra + 4))) c0' hws0' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) (extra + 4))) c1' hws1' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) (extra + 4))) c2' hws2' →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64)
        (Encaps1LoadedCtx pl ∗ regsOwn (sampleRefillRegs rbNext pl sp r sA' sB' sC') ∗
          StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗
          sampleRefillStack2 sp sA' sB' sC' ∗
          ptsToUninit (sp + 0x1a0#64) 0x250 ∗ ptsToUninit (sp + 0x4b0#64) 0x30 ∗
          ptsToUninit (sp + 0x6e0#64) 0x10 ∗ ptsToUninit (sp + 0x700#64) 0x10 ∗
          ptsToUninit (sp + 0x8b0#64) 0x820 ∗
          ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE hws0') ∗
          ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE hws1') ∗
          ptsTo (sp + 0x1510#64) .full (packHalfwordsLE hws2') ∗
          ptsToUninit (sp + 0x1730#64) 0x360 ∗
          ptsTo (sp + 0x30c0#64) .full (leBytes64 (BitVec.ofNat 64 c0')) ∗
          ptsTo (sp + 0x30c8#64) .full (leBytes64 (BitVec.ofNat 64 c1')) ∗
          ptsTo (sp + 0x30d0#64) .full (leBytes64 (BitVec.ofNat 64 c2')) ∗
          ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗ Q) post) :
    let sA := keccakPermuteN (extra + 2) (sAbs seed r 0)
    let sB := keccakPermuteN (extra + 2) (sAbs seed r 1)
    let sC := keccakPermuteN (extra + 2) (sAbs seed r 2)
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64)
      (Encaps1LoadedCtx pl ∗ regsOwn (sampleRefillRegs rbRef pl sp r sA sB sC) ∗
        StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗
        sampleRefillStack2 sp sA sB sC ∗
        ptsToUninit (sp + 0x1a0#64) 0x250 ∗ ptsToUninit (sp + 0x4b0#64) 0x30 ∗
        ptsToUninit (sp + 0x6e0#64) 0x10 ∗ ptsToUninit (sp + 0x700#64) 0x10 ∗
        ptsToUninit (sp + 0x8b0#64) 0x820 ∗
        ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE hws0) ∗
        ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE hws1) ∗
        ptsTo (sp + 0x1510#64) .full (packHalfwordsLE hws2) ∗
        ptsToUninit (sp + 0x1730#64) 0x360 ∗
        ptsTo (sp + 0x30c0#64) .full (leBytes64 (BitVec.ofNat 64 c0)) ∗
        ptsTo (sp + 0x30c8#64) .full (leBytes64 (BitVec.ofNat 64 c1)) ∗
        ptsTo (sp + 0x30d0#64) .full (leBytes64 (BitVec.ofNat 64 c2)) ∗
        ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗ Q) post := by
  dsimp only [sampleRefillRegs, sampleRefillStack2]
  keccak_open_scratches
  sponge_with_sub (ctx_rc pl)
  sponge_with_sub (ctx_ser pl)
  -- 1. B6 (`+0x2580 .. +0x25e0`) + E1#6 (`+0x25e0 -> +0x2904`)
  sponge_with_sub (cal_b6 pl)
  rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64)).atomAddr (subAtom 258 b6Bytes).id from rfl]
  sponge_focus_offs_ext sp [0x3f0, 0x460, 0x470, 0x480, 0x4a0, 0x670, 0x680, 0x720, 0x740, 0x7c0, 0x7f0, 0x800, 0x850, 0x890]
  intro R_b6 hR_b6
  ntt768_chunk_steps to 0x60
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
  sponge_unfocus hR_b6
  rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64)).atomAddr (subAtom 258 b6Bytes).id + 0x60#64 =
    pl.atomAddr encapsulate1SerializedAtom.id + 0x25e0#64 by
      change (pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64) + 0x60#64 = _; rw [BitVec.add_assoc]; rfl]
  sponge_step_loop step_e16_loop e16Regs e16EntryStack pl sp
    (keccakPermuteN (extra + 2) (sAbs seed r 0))
    (keccakPermuteN (extra + 2) (sAbs seed r 1)) hsp
  · intro rbS6
    dsimp only [e16Regs, e16ExitStack]; keccak_open_scratches
    -- 2. B7a (`+0x2904 .. +0x29c0`) + B7b (`+0x29c0 .. +0x2a74`) + E1#7 (`+0x2a74 -> +0x2d78`)
    sponge_with_sub (cal_b7a pl)
    rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x2904#64 =
      (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2904#64)).atomAddr (subAtom 259 b7aBytes).id from rfl]
    sponge_focus_offs_ext sp [0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x480, 0x490, 0x4a0, 0x560, 0x570, 0x580, 0x5b0, 0x650, 0x690, 0x6a0, 0x6d0, 0x6f0, 0x710, 0x720, 0x730, 0x750, 0x760, 0x770, 0x780, 0x7a0, 0x7b0, 0x7c0, 0x7d0, 0x7e0, 0x7f0, 0x800, 0x840, 0x850, 0x860, 0x870, 0x890]
    intro R_b7a hR_b7a
    ntt768_chunk_steps to 0xbc
    refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
    sponge_unfocus hR_b7a
    rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2904#64)).atomAddr (subAtom 259 b7aBytes).id + 0xbc#64 =
      pl.atomAddr encapsulate1SerializedAtom.id + 0x29c0#64 by
        change (pl.atomAddr encapsulate1SerializedAtom.id + 0x2904#64) + 0xbc#64 = _; rw [BitVec.add_assoc]; rfl]
    sponge_with_sub (cal_b7b pl)
    rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x29c0#64 =
      (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x29c0#64)).atomAddr (subAtom 260 b7bBytes).id from rfl]
    sponge_focus_offs_ext sp [0x3f0, 0x470, 0x4e0, 0x4f0, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x590, 0x5a0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x660, 0x670, 0x680, 0x6b0, 0x6c0, 0x740, 0x790, 0x810, 0x820, 0x830]
    intro R_b7b hR_b7b
    ntt768_chunk_steps to 0xb4
    refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
    sponge_unfocus hR_b7b
    rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x29c0#64)).atomAddr (subAtom 260 b7bBytes).id + 0xb4#64 =
      pl.atomAddr encapsulate1SerializedAtom.id + 0x2a74#64 by
        change (pl.atomAddr encapsulate1SerializedAtom.id + 0x29c0#64) + 0xb4#64 = _; rw [BitVec.add_assoc]; rfl]
    sponge_step_loop step_e17_loop e17Regs e17EntryStack pl sp
      (keccakPermuteN (extra + 2) (sAbs seed r 2))
      (keccakPermuteN (extra + 2) (sAbs seed r 2)) hsp
    · intro rbS7
      dsimp only [e17Regs, e17ExitStack]
      -- Drop `CodeAtomLoaded encapsulate1SerializedAtom pl` & `RODataAtomLoaded keccakRcAtom pl` at head
      refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
      refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
      keccak_open_scratches
      init_split_uninit_36c0 sp
      -- 3. UnpackRefill (`+0x2d78 .. +0x2e84`)
      sponge_with_sub (cal_uref pl)
      rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x2d78#64 =
        (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2d78#64)).atomAddr (subAtom 261 uRefBytes).id from rfl]
      sponge_focus_offs_ext sp [0x4e0, 0x4f0, 0x500, 0x510, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5c0, 0x5e0, 0x5f0, 0x600, 0x610, 0x630, 0x640, 0x660, 0x6f0, 0x710, 0x730, 0x36c0, 0x36d0, 0x36e0, 0x36f0, 0x3700, 0x3710, 0x3720, 0x3730, 0x3740, 0x3750, 0x3760, 0x3768, 0x3778, 0x3788, 0x3798, 0x37a8, 0x37b8, 0x37c8, 0x37d8, 0x37e8, 0x37f8, 0x3808, 0x3810, 0x3820, 0x3830, 0x3840, 0x3850, 0x3860, 0x3870, 0x3880, 0x3890, 0x38a0, 0x38b0]
      intro R_ur hR_ur
      ntt768_chunk_steps to 0x10c
      refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
      sponge_unfocus hR_ur
      rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2d78#64)).atomAddr (subAtom 261 uRefBytes).id + 0x10c#64 =
        pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64 by
          change (pl.atomAddr encapsulate1SerializedAtom.id + 0x2d78#64) + 0x10c#64 = _; rw [BitVec.add_assoc]; rfl]
      sponge_norm_rate_stores_arr sp 0x36c0 0x38b8
      sponge_fold_rate168_arr sp 0x36c0 (keccakF1600 (keccakPermuteN (extra + 2) (sAbs seed r 0)))
      sponge_fold_rate168_arr sp 0x3768 (keccakF1600 (keccakPermuteN (extra + 2) (sAbs seed r 1)))
      sponge_fold_rate168_arr sp 0x3810 (keccakF1600 (keccakPermuteN (extra + 2) (sAbs seed r 2)))
      rw [rate_eq_shake128BlockAt seed r 0 extra,
          rate_eq_shake128BlockAt seed r 1 extra,
          rate_eq_shake128BlockAt seed r 2 extra]
      -- 4. 3-column refill `rej_uniform` (`+0x2e84 .. +0x31b8`, `rem = 6` -> `7` chunks = `168` B)
      sponge_focus_with_ctx sp [0x36c0, 0x3768, 0x3810, 0x10d0, 0x12f0, 0x1510, 0x30c0, 0x30c8, 0x30d0]
      intro R_rej hR_rej
      -- Col 0 (`+0x2e84 -> +0x2e98 -> +0x2ec4`)
      sponge_with_sub (cal_rej_ref_hdr pl)
      rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64 =
        (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64)).atomAddr (subAtom 262 rejRefHdrBytes).id from rfl]
      sponge_focus_offs_ext sp [0x30c0]
      intro R_rr0 hR_rr0
      ntt768_chunk_steps to 0x2c
      sym_step
      refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
      subst hR_rr0
      rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64)).atomAddr (subAtom 262 rejRefHdrBytes).id + 0x40#64 =
        (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64)).atomAddr rejEncDecSubAtom.id + 0x10#64 by
          change (pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64) + 0x40#64 =
            (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64) + 0x10#64
          rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
      have hc0_le271 : c0 ≤ 271 := Nat.le_trans hcl0_in.sampled_le_256 (by decide)
      have hcal_rej : Encaps1LoadedCtx pl ⊢
          CodeAtomLoaded rejEncDecSubAtom (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64)) :=
        (ctx_ser pl).trans (codeAtomLoaded_rejE1_extra pl)
      sponge_with_sub hcal_rej
      grab_regs_own rbRej0
      refine reaches_of_entails
        (step_rej_chunks_ed_aligned (pl := shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64))
          (dq := .full) (slotPtr := sp + 0x10d0#64) (bufPtr := sp + 0x36c0#64)
          (sampled := c0) (hws := hws0)
          (buf := shake128BlockAt (seed ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3))
          rbRej0 6 (by dsimp only [rbRej0]) (by dsimp only [rbRej0])
          (by dsimp only [rbRej0]; bv_omega) (by dsimp only [rbRej0]; rfl)
          hc0_le271 (by decide) hcl0_in.1.1
          (by rw [shake128BlockAt_length]) (by rw [shake128BlockAt_length]; decide)
          fun wb0 ac0 t00 t01 t02 pst0 => ?_) (by sep_cancel; exact Carbon.Entails.refl _)
      dsimp only [rejEncDecRegs, rbRej0]; repeat rw [add_eq_hadd]
      repeat rw [BitVec.add_assoc]; dsimp only [BitVec.reduceAdd]
      have hraw0_inv : RejSlotRawInv
          (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) (extra + 4)))
          (rejChunksFoldPure (shake128BlockAt (seed ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3)) 7 c0 hws0).1
          (rejChunksFoldPure (shake128BlockAt (seed ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3)) 7 c0 hws0).2 := by
        have hst := RejSlotRawInv.step_chunks hcl0_in.1
          (shake128BlockAt (seed ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3)) 7
          (by rw [shake128BlockAt_length])
        rw [List.take_of_length_le (by rw [shake128BlockAt_length]),
            ← parseRej12Candidates_shake128FirstBlocks_succ] at hst
        exact hst
      generalize hres0 : rejChunksFoldPure (shake128BlockAt (seed ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3)) 7 c0 hws0 = res0 at hraw0_inv ⊢
      rcases res0 with ⟨raw0, hws0'⟩
      dsimp only at hraw0_inv ⊢
      have hraw0_le : raw0 ≤ 271 := by rcases hraw0_inv.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
      -- Col 0 -> Col 1 (`+0x2e88 .. +0x2ec4`)
      sponge_with_sub (cal_rej_ref_hdr pl)
      rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64)).atomAddr rejEncDecSubAtom.id - 0x2c#64 =
        (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64)).atomAddr (subAtom 262 rejRefHdrBytes).id + 0x4#64 by
          change (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64) - 0x2c#64 =
            (pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64) + 0x4#64
          rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]; rfl]
      sponge_focus_offs_ext sp [0x30c0, 0x30c8]
      intro R_rr1 hR_rr1
      ntt768_chunk_steps to 0x10
      sym_branch hbr_c1
      · exfalso; change (1#64 == 3#64) = true at hbr_c1; exact absurd hbr_c1 (by decide)
      · try rw [← show (sp + 0x30c0#64) + (1#64 <<< 3) = sp + 0x30c8#64 by
          change (sp + 0x30c0#64) + 8#64 = sp + 0x30c8#64; rw [BitVec.add_assoc]; rfl]
        ntt768_chunk_steps to 0x2c
        try rw [show (sp + 0x30c0#64) + (1#64 <<< 3) = sp + 0x30c8#64 by
          change (sp + 0x30c0#64) + 8#64 = sp + 0x30c8#64; rw [BitVec.add_assoc]; rfl]
        sym_step
        refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
        subst hR_rr1
        rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64)).atomAddr (subAtom 262 rejRefHdrBytes).id + 0x40#64 =
          (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64)).atomAddr rejEncDecSubAtom.id + 0x10#64 by
            change (pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64) + 0x40#64 =
              (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64) + 0x10#64
            rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
        have hc1_le271 : c1 ≤ 271 := Nat.le_trans hcl1_in.sampled_le_256 (by decide)
        repeat rw [add_eq_hadd]; repeat rw [BitVec.add_assoc]; try dsimp only [BitVec.reduceAdd]
        grab_regs_own rbRej1
        refine reaches_of_entails
          (step_rej_chunks_ed_aligned (pl := shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64))
            (dq := .full) (slotPtr := sp + 0x12f0#64) (bufPtr := sp + 0x3768#64)
            (sampled := c1) (hws := hws1)
            (buf := shake128BlockAt (seed ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3))
            rbRej1 6 (by dsimp only [rbRej1]) (by dsimp only [rbRej1])
            (by dsimp only [rbRej1]; bv_omega) (by dsimp only [rbRej1]; rfl)
            hc1_le271 (by decide) hcl1_in.1.1
            (by rw [shake128BlockAt_length]) (by rw [shake128BlockAt_length]; decide)
            fun wb1 ac1 t10 t11 t12 pst1 => ?_) (by sep_cancel; exact Carbon.Entails.refl _)
        dsimp only [rejEncDecRegs, rbRej1]
        repeat rw [BitVec.add_assoc]
        have hraw1_inv : RejSlotRawInv
            (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) (extra + 4)))
            (rejChunksFoldPure (shake128BlockAt (seed ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3)) 7 c1 hws1).1
            (rejChunksFoldPure (shake128BlockAt (seed ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3)) 7 c1 hws1).2 := by
          have hst := RejSlotRawInv.step_chunks hcl1_in.1
            (shake128BlockAt (seed ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3)) 7
            (by rw [shake128BlockAt_length])
          rw [List.take_of_length_le (by rw [shake128BlockAt_length]),
              ← parseRej12Candidates_shake128FirstBlocks_succ] at hst
          exact hst
        generalize hres1 : rejChunksFoldPure (shake128BlockAt (seed ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3)) 7 c1 hws1 = res1 at hraw1_inv ⊢
        rcases res1 with ⟨raw1, hws1'⟩
        dsimp only at hraw1_inv ⊢
        have hraw1_le : raw1 ≤ 271 := by rcases hraw1_inv.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
        -- Col 1 -> Col 2 (`+0x2e88 .. +0x2ec4`)
        sponge_with_sub (cal_rej_ref_hdr pl)
        rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64)).atomAddr rejEncDecSubAtom.id - 0x2c#64 =
          (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64)).atomAddr (subAtom 262 rejRefHdrBytes).id + 0x4#64 by
            change (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64) - 0x2c#64 =
              (pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64) + 0x4#64
            rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]; rfl]
        sponge_focus_offs_ext sp [0x30c8, 0x30d0]
        intro R_rr2 hR_rr2
        try rw [← show (sp + 0x30c0#64) + (1#64 <<< 3) = sp + 0x30c8#64 by
          change (sp + 0x30c0#64) + 8#64 = sp + 0x30c8#64; rw [BitVec.add_assoc]; rfl]
        ntt768_chunk_steps to 0x10
        try rw [show (sp + 0x30c0#64) + (1#64 <<< 3) = sp + 0x30c8#64 by
          change (sp + 0x30c0#64) + 8#64 = sp + 0x30c8#64; rw [BitVec.add_assoc]; rfl]
        sym_branch hbr_c2
        · exfalso; change (2#64 == 3#64) = true at hbr_c2; exact absurd hbr_c2 (by decide)
        · try rw [← show (sp + 0x30c0#64) + (2#64 <<< 3) = sp + 0x30d0#64 by
            change (sp + 0x30c0#64) + 16#64 = sp + 0x30d0#64; rw [BitVec.add_assoc]; rfl]
          ntt768_chunk_steps to 0x2c
          try rw [show (sp + 0x30c0#64) + (2#64 <<< 3) = sp + 0x30d0#64 by
            change (sp + 0x30c0#64) + 16#64 = sp + 0x30d0#64; rw [BitVec.add_assoc]; rfl]
          sym_step
          refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
          subst hR_rr2
          rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64)).atomAddr (subAtom 262 rejRefHdrBytes).id + 0x40#64 =
            (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64)).atomAddr rejEncDecSubAtom.id + 0x10#64 by
              change (pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64) + 0x40#64 =
                (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64) + 0x10#64
              rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
          have hc2_le271 : c2 ≤ 271 := Nat.le_trans hcl2_in.sampled_le_256 (by decide)
          repeat rw [add_eq_hadd]; repeat rw [BitVec.add_assoc]; try dsimp only [BitVec.reduceAdd]
          grab_regs_own rbRej2
          refine reaches_of_entails
            (step_rej_chunks_ed_aligned (pl := shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64))
              (dq := .full) (slotPtr := sp + 0x1510#64) (bufPtr := sp + 0x3810#64)
              (sampled := c2) (hws := hws2)
              (buf := shake128BlockAt (seed ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3))
              rbRej2 6 (by dsimp only [rbRej2]) (by dsimp only [rbRej2])
              (by dsimp only [rbRej2]; bv_omega) (by dsimp only [rbRej2]; rfl)
              hc2_le271 (by decide) hcl2_in.1.1
              (by rw [shake128BlockAt_length]) (by rw [shake128BlockAt_length]; decide)
              fun wb2 ac2 t20 t21 t22 pst2 => ?_) (by sep_cancel; exact Carbon.Entails.refl _)
          dsimp only [rejEncDecRegs, rbRej2]
          repeat rw [BitVec.add_assoc]
          have hraw2_inv : RejSlotRawInv
              (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) (extra + 4)))
              (rejChunksFoldPure (shake128BlockAt (seed ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3)) 7 c2 hws2).1
              (rejChunksFoldPure (shake128BlockAt (seed ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3)) 7 c2 hws2).2 := by
            have hst := RejSlotRawInv.step_chunks hcl2_in.1
              (shake128BlockAt (seed ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3)) 7
              (by rw [shake128BlockAt_length])
            rw [List.take_of_length_le (by rw [shake128BlockAt_length]),
                ← parseRej12Candidates_shake128FirstBlocks_succ] at hst
            exact hst
          generalize hres2 : rejChunksFoldPure (shake128BlockAt (seed ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3)) 7 c2 hws2 = res2 at hraw2_inv ⊢
          rcases res2 with ⟨raw2, hws2'⟩
          dsimp only at hraw2_inv ⊢
          have hraw2_le : raw2 ≤ 271 := by rcases hraw2_inv.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
          -- Col 2 exit (`+0x2e88 -> +0x31b8`)
          sponge_with_sub (cal_rej_ref_hdr pl)
          rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64)).atomAddr rejEncDecSubAtom.id - 0x2c#64 =
            (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64)).atomAddr (subAtom 262 rejRefHdrBytes).id + 0x4#64 by
              change (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64) - 0x2c#64 =
                (pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64) + 0x4#64
              rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]; rfl]
          sponge_focus_offs_ext sp [0x30d0]
          intro R_rr3 hR_rr3
          try rw [← show (sp + 0x30c0#64) + (2#64 <<< 3) = sp + 0x30d0#64 by
            change (sp + 0x30c0#64) + 16#64 = sp + 0x30d0#64; rw [BitVec.add_assoc]; rfl]
          ntt768_chunk_steps to 0x10
          try rw [show (sp + 0x30c0#64) + (2#64 <<< 3) = sp + 0x30d0#64 by
            change (sp + 0x30c0#64) + 16#64 = sp + 0x30d0#64; rw [BitVec.add_assoc]; rfl]
          sym_branch hbr_c3
          · refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
            subst hR_rr3
            -- Drop `CodeAtomLoaded rejEncDecSubAtom`
            sponge_drop_rej_sub
            subst hR_rej
            rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64)).atomAddr (subAtom 262 rejRefHdrBytes).id + 0x334#64 =
              pl.atomAddr encapsulate1SerializedAtom.id + 0x31b8#64 by
                change (pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64) + 0x334#64 = _; rw [BitVec.add_assoc]; rfl]
            sponge_norm_uninit_lits; sponge_free_range sp 0x36c0 0x38b8
            have hcl0 := RejSlotRawInv.clamp hraw0_inv
            have hcl1 := RejSlotRawInv.clamp hraw1_inv
            have hcl2 := RejSlotRawInv.clamp hraw2_inv
            -- 5. ClampRefill (`+0x31b8 .. +0x3280`)
            sponge_with_sub (cal_clamp_ref pl)
            rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x31b8#64 =
              (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x31b8#64)).atomAddr (subAtom 263 clampRefBytes).id from rfl]
            sponge_focus_offs_ext sp [0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x490, 0x520, 0x5b0, 0x5d0, 0x620, 0x650, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x750, 0x760, 0x770, 0x780, 0x790, 0x7a0, 0x7b0, 0x810, 0x820, 0x830, 0x840, 0x850, 0x860, 0x870, 0x890, 0x30c0, 0x30c8, 0x30d0]
            intro R_clr hR_clr
            ntt768_chunk_steps (latch := false) to 0x18; ntt768_chunk_steps (latch := false) to 0x38
            repeat rw [readReg64_gpr9]; repeat rw [readReg64_gpr10]
            rw [csel_clampSampled hraw0_le, csel_clampSampled hraw1_le]
            ntt768_chunk_steps (latch := false) to 0x60; ntt768_chunk_steps (latch := false) to 0x80
            ntt768_chunk_steps (latch := false) to 0x9c; ntt768_chunk_steps (latch := false) to 0xa4
            repeat rw [readReg64_gpr11]
            rw [csel_clampSampled hraw2_le]
            ntt768_chunk_steps (latch := false) to 0xb8
            sym_branch hbr_cl2 <;> repeat rw [readReg64_gpr11] at hbr_cl2
            · -- `raw2 < 256` -> `b.lo 0x2580` (`-0xc38`)
              refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
              subst hR_clr
              rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x31b8#64)).atomAddr (subAtom 263 clampRefBytes).id - 0xc38#64 =
                pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64 by
                  change (pl.atomAddr encapsulate1SerializedAtom.id + 0x31b8#64) - 0xc38#64 = _
                  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
              rw [keccakF1600_permuteN, keccakF1600_permuteN, keccakF1600_permuteN, show (extra + 2) + 1 = extra + 3 from rfl]
              have hc2_lt := clamp_lt256_of_blo hraw2_le hbr_cl2
              rw [hx26_norm1 sp]
              sponge_match_exit sp sampleRefillStack2 (fun rbE =>
                Encaps1LoadedCtx pl ∗
                  regsOwn (sampleRefillRegs rbE pl sp r
                    (keccakPermuteN (extra + 3) (sAbs seed r 0))
                    (keccakPermuteN (extra + 3) (sAbs seed r 1))
                    (keccakPermuteN (extra + 3) (sAbs seed r 2))) ∗
                  StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗
                  sampleRefillStack2 sp
                    (keccakPermuteN (extra + 3) (sAbs seed r 0))
                    (keccakPermuteN (extra + 3) (sAbs seed r 1))
                    (keccakPermuteN (extra + 3) (sAbs seed r 2)) ∗
                  ptsToUninit (sp + 0x1a0#64) 0x250 ∗ ptsToUninit (sp + 0x4b0#64) 0x30 ∗
                  ptsToUninit (sp + 0x6e0#64) 0x10 ∗ ptsToUninit (sp + 0x700#64) 0x10 ∗
                  ptsToUninit (sp + 0x8b0#64) 0x820 ∗
                  ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE hws0') ∗
                  ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE hws1') ∗
                  ptsTo (sp + 0x1510#64) .full (packHalfwordsLE hws2') ∗
                  ptsToUninit (sp + 0x1730#64) 0x360 ∗
                  ptsTo (sp + 0x30c0#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw0))) ∗
                  ptsTo (sp + 0x30c8#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw1))) ∗
                  ptsTo (sp + 0x30d0#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw2))) ∗
                  ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗ Q)
              exact hnext _ _ _ _ hws0' hws1' hws2' (Or.inr (Or.inr hc2_lt)) hcl0 hcl1 hcl2
            · -- `raw2 ≥ 256` -> `+0x3274: cmp x10, #0x100; +0x3278: b.hs 0x2578`
              have hc2_eq := clamp_eq256_of_not_blo hraw2_le hbr_cl2
              ntt768_chunk_steps (latch := false) to 0xc0
              sym_branch hbr_cl1 <;> repeat rw [readReg64_gpr10] at hbr_cl1
              · -- `raw1 ≥ 256` -> `b.hs 0x2578` (`-0xc40`)
                have hc1_eq := clamp_eq256_of_bhs hraw1_le hbr_cl1
                refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
                subst hR_clr
                rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x31b8#64)).atomAddr (subAtom 263 clampRefBytes).id - 0xc40#64 =
                  pl.atomAddr encapsulate1SerializedAtom.id + 0x2578#64 by
                    change (pl.atomAddr encapsulate1SerializedAtom.id + 0x31b8#64) - 0xc40#64 = _
                    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
                rw [keccakF1600_permuteN, keccakF1600_permuteN, keccakF1600_permuteN, show (extra + 2) + 1 = extra + 3 from rfl]
                sponge_focus_with_ctx sp []
                intro R_tl hR_tl
                rw [hx26_norm1 sp]
                grab_regs_own rbTail
                refine reaches_of_entails
                  (step_clamp_c0_tail (Q := R_tl) rbTail hraw0_le rfl
                    (fun pst' hc0_eq => ?_)
                    (fun pst' hc0_lt => ?_)) (by sponge_perm)
                · subst hR_tl
                  rw [hc0_eq] at hcl0 ⊢; rw [hc1_eq] at hcl1 ⊢; rw [hc2_eq] at hcl2 ⊢
                  have hhws0' : hws0'.length = 272 := hcl0.1.1
                  have hhws1' : hws1'.length = 272 := hcl1.1.1
                  have hhws2' : hws2'.length = 272 := hcl2.1.1
                  sponge_norm_uninit_lits; sponge_free_range sp 0x1a0 0x10d0
                  refine Reaches.mono_pre (by sponge_perm)
                    (hdone { rbTail with pstate := pst' } (extra + 1) hws0' hws1' hws2' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcl0 hcl1 hcl2)
                · subst hR_tl
                  dsimp only [rbTail]
                  sponge_match_exit sp sampleRefillStack2 (fun rbE =>
                    Encaps1LoadedCtx pl ∗
                      regsOwn (sampleRefillRegs rbE pl sp r
                        (keccakPermuteN (extra + 3) (sAbs seed r 0))
                        (keccakPermuteN (extra + 3) (sAbs seed r 1))
                        (keccakPermuteN (extra + 3) (sAbs seed r 2))) ∗
                      StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗
                      sampleRefillStack2 sp
                        (keccakPermuteN (extra + 3) (sAbs seed r 0))
                        (keccakPermuteN (extra + 3) (sAbs seed r 1))
                        (keccakPermuteN (extra + 3) (sAbs seed r 2)) ∗
                      ptsToUninit (sp + 0x1a0#64) 0x250 ∗ ptsToUninit (sp + 0x4b0#64) 0x30 ∗
                      ptsToUninit (sp + 0x6e0#64) 0x10 ∗ ptsToUninit (sp + 0x700#64) 0x10 ∗
                      ptsToUninit (sp + 0x8b0#64) 0x820 ∗
                      ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE hws0') ∗
                      ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE hws1') ∗
                      ptsTo (sp + 0x1510#64) .full (packHalfwordsLE hws2') ∗
                      ptsToUninit (sp + 0x1730#64) 0x360 ∗
                      ptsTo (sp + 0x30c0#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw0))) ∗
                      ptsTo (sp + 0x30c8#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw1))) ∗
                      ptsTo (sp + 0x30d0#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw2))) ∗
                      ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗ Q)
                  exact hnext _ _ _ _ hws0' hws1' hws2' (Or.inl hc0_lt) hcl0 hcl1 hcl2
              · -- `raw1 < 256` -> `+0x327c: b 0x2580` (`-0xc38`)
                have hc1_lt := clamp_lt256_of_not_bhs hraw1_le hbr_cl1
                sym_step
                refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
                subst hR_clr
                rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x31b8#64)).atomAddr (subAtom 263 clampRefBytes).id - 0xc38#64 =
                  pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64 by
                    change (pl.atomAddr encapsulate1SerializedAtom.id + 0x31b8#64) - 0xc38#64 = _
                    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
                rw [keccakF1600_permuteN, keccakF1600_permuteN, keccakF1600_permuteN, show (extra + 2) + 1 = extra + 3 from rfl]
                rw [hx26_norm1 sp]
                sponge_match_exit sp sampleRefillStack2 (fun rbE =>
                  Encaps1LoadedCtx pl ∗
                    regsOwn (sampleRefillRegs rbE pl sp r
                      (keccakPermuteN (extra + 3) (sAbs seed r 0))
                      (keccakPermuteN (extra + 3) (sAbs seed r 1))
                      (keccakPermuteN (extra + 3) (sAbs seed r 2))) ∗
                    StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗
                    sampleRefillStack2 sp
                      (keccakPermuteN (extra + 3) (sAbs seed r 0))
                      (keccakPermuteN (extra + 3) (sAbs seed r 1))
                      (keccakPermuteN (extra + 3) (sAbs seed r 2)) ∗
                    ptsToUninit (sp + 0x1a0#64) 0x250 ∗ ptsToUninit (sp + 0x4b0#64) 0x30 ∗
                    ptsToUninit (sp + 0x6e0#64) 0x10 ∗ ptsToUninit (sp + 0x700#64) 0x10 ∗
                    ptsToUninit (sp + 0x8b0#64) 0x820 ∗
                    ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE hws0') ∗
                    ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE hws1') ∗
                    ptsTo (sp + 0x1510#64) .full (packHalfwordsLE hws2') ∗
                    ptsToUninit (sp + 0x1730#64) 0x360 ∗
                    ptsTo (sp + 0x30c0#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw0))) ∗
                    ptsTo (sp + 0x30c8#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw1))) ∗
                    ptsTo (sp + 0x30d0#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw2))) ∗
                    ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗ Q)
                exact hnext _ _ _ _ hws0' hws1' hws2' (Or.inr (Or.inl hc1_lt)) hcl0 hcl1 hcl2
          · exfalso; change (3#64 == 3#64) = false at hbr_c3; exact absurd hbr_c3 (by decide)

/-! ## 3. Bounded-Fuel Refill Induction & Full Row Step (`+0x0504 -> +0x026c`) -/

private theorem step_sample_refill_fuel {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fuel maxWit : Nat) (rbRef : MachineRegs) {sp : BitVec 64} {capSub r extra c0 c1 c2 : Nat}
    {seed : List (BitVec 8)} {hws0 hws1 hws2 : List (BitVec 16)}
    {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hw0 : ∃ w0 ≤ maxWit, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) (w0 + 3))).length)
    (hw1 : ∃ w1 ≤ maxWit, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) (w1 + 3))).length)
    (hw2 : ∃ w2 ≤ maxWit, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) (w2 + 3))).length)
    (hfuel : maxWit + 1 - extra ≤ fuel)
    (hlt : c0 < 256 ∨ c1 < 256 ∨ c2 < 256)
    (hcl0 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3))) c0 hws0)
    (hcl1 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3))) c1 hws1)
    (hcl2 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3))) c2 hws2)
    (hdone : ∀ (rbDone : MachineRegs) (extraDone : Nat) (hws0' hws1' hws2' : List (BitVec 16)),
      rbDone.sp = sp → rbDone.x8 = BitVec.ofNat 64 (r + 1) →
      rbDone.x19 = pl.atomAddr keccakRcAtom.id → rbDone.x20 = sp + 0x10d0#64 →
      rbDone.x21 = sp + 0x30c0#64 → rbDone.x22 = BitVec.ofNat 64 r →
      rbDone.x23 = sp + 0x9b8#64 → rbDone.x24 = 544#64 →
      rbDone.x25 = sp + 0x37c8#64 → rbDone.x26 = (sp + 0x36c0#64) + 11#64 →
      rbDone.x27 = 256#64 → rbDone.x28 = sp + 0x36c0#64 → rbDone.x29 = sp + 0x4240#64 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) (extraDone + 3))) 256 hws0' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) (extraDone + 3))) 256 hws1' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) (extraDone + 3))) 256 hws2' →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x26c#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rbDone ∗ StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗
          ptsToUninit (sp + 0x1a0#64) 0xf30 ∗
          ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE hws0') ∗
          ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE hws1') ∗
          ptsTo (sp + 0x1510#64) .full (packHalfwordsLE hws2') ∗
          ptsToUninit (sp + 0x1730#64) 0x360 ∗
          ptsTo (sp + 0x30c0#64) .full (leBytes64 256#64) ∗
          ptsTo (sp + 0x30c8#64) .full (leBytes64 256#64) ∗
          ptsTo (sp + 0x30d0#64) .full (leBytes64 256#64) ∗
          ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗ Q) post) :
    let sA := keccakPermuteN (extra + 2) (sAbs seed r 0)
    let sB := keccakPermuteN (extra + 2) (sAbs seed r 1)
    let sC := keccakPermuteN (extra + 2) (sAbs seed r 2)
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64)
      (Encaps1LoadedCtx pl ∗ regsOwn (sampleRefillRegs rbRef pl sp r sA sB sC) ∗
        StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗
        sampleRefillStack2 sp sA sB sC ∗
        ptsToUninit (sp + 0x1a0#64) 0x250 ∗ ptsToUninit (sp + 0x4b0#64) 0x30 ∗
        ptsToUninit (sp + 0x6e0#64) 0x10 ∗ ptsToUninit (sp + 0x700#64) 0x10 ∗
        ptsToUninit (sp + 0x8b0#64) 0x820 ∗
        ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE hws0) ∗
        ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE hws1) ∗
        ptsTo (sp + 0x1510#64) .full (packHalfwordsLE hws2) ∗
        ptsToUninit (sp + 0x1730#64) 0x360 ∗
        ptsTo (sp + 0x30c0#64) .full (leBytes64 (BitVec.ofNat 64 c0)) ∗
        ptsTo (sp + 0x30c8#64) .full (leBytes64 (BitVec.ofNat 64 c1)) ∗
        ptsTo (sp + 0x30d0#64) .full (leBytes64 (BitVec.ofNat 64 c2)) ∗
        ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗ Q) post := by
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

private theorem keccakF1600_twice_eq_permuteN2 (s : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak.KeccakState) :
    keccakF1600 (keccakF1600 s) = keccakPermuteN (0 + 2) s := rfl

attribute [local irreducible] dualLane keccakF1600 sAbs keccakPermuteN in
/-- Complete per-row sponge + initial `rej_uniform` + terminating refill loop (`+0x0504 -> +0x026c`)
    under `Shake128MatrixTerminates seed 3`. -/
theorem step_sample_row_to_026c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Encaps1Placement pl) (rbP : MachineRegs) {sp : BitVec 64} {capSub r : Nat}
    {seed : List (BitVec 8)} {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64)
    (hr : r < 3) (hseed : seed.length = 32) (hterm : Shake128MatrixTerminates seed 3)
    (hdone : ∀ (rbDone : MachineRegs) (extraDone : Nat) (hws0 hws1 hws2 : List (BitVec 16)),
      rbDone.sp = sp → rbDone.x8 = BitVec.ofNat 64 (r + 1) →
      rbDone.x19 = pl.atomAddr keccakRcAtom.id → rbDone.x20 = sp + 0x10d0#64 →
      rbDone.x21 = sp + 0x30c0#64 → rbDone.x22 = BitVec.ofNat 64 r →
      rbDone.x23 = sp + 0x9b8#64 → rbDone.x24 = 544#64 →
      rbDone.x25 = sp + 0x37c8#64 → rbDone.x26 = (sp + 0x36c0#64) + 11#64 →
      rbDone.x27 = 256#64 → rbDone.x28 = sp + 0x36c0#64 → rbDone.x29 = sp + 0x4240#64 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) (extraDone + 3))) 256 hws0 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) (extraDone + 3))) 256 hws1 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) (extraDone + 3))) 256 hws2 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x26c#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rbDone ∗ StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗
          ptsToUninit (sp + 0x1a0#64) 0xf30 ∗
          ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE hws0) ∗
          ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE hws1) ∗
          ptsTo (sp + 0x1510#64) .full (packHalfwordsLE hws2) ∗
          ptsToUninit (sp + 0x1730#64) 0x360 ∗
          ptsTo (sp + 0x30c0#64) .full (leBytes64 256#64) ∗
          ptsTo (sp + 0x30c8#64) .full (leBytes64 256#64) ∗
          ptsTo (sp + 0x30d0#64) .full (leBytes64 256#64) ∗
          ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗ Q) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x504#64)
      (Encaps1LoadedCtx pl ∗ regsOwn (sampleNttOuterRegs rbP pl sp (BitVec.ofNat 64 r)) ∗
        StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗ ptsToUninit (sp + 0x1a0#64) 0x18f0 ∗
        ptsToUninit (sp + 0x30c0#64) 0x18 ∗ ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗ Q) post := by
  refine Reaches.mono_pre (by sponge_perm)
    (step_sample_sponge6 (capSub := capSub) (Q := ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗ Q)
      hpl rbP hsp hsp_bnd hr hseed fun rbEnd => ?_)
  exact step_sample_init (Q := ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗ Q)
    rbEnd hsp hsp_bnd hr
    (fun rbDone hws0 hws1 hws2 hsp' hx8 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hc0 hc1 hc2 =>
      hdone rbDone 0 hws0 hws1 hws2 hsp' hx8 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hc0 hc1 hc2)
    fun rbRef c0 c1 c2 hws0 hws1 hws2 hlt hcl0 hcl1 hcl2 => by
      rw [keccakF1600_twice_eq_permuteN2, keccakF1600_twice_eq_permuteN2, keccakF1600_twice_eq_permuteN2]
      rcases Shake128MatrixTerminates_seed_len32 hterm hseed hr (by decide : 0 < 3) with ⟨w0, hw0⟩
      rcases Shake128MatrixTerminates_seed_len32 hterm hseed hr (by decide : 1 < 3) with ⟨w1, hw1⟩
      rcases Shake128MatrixTerminates_seed_len32 hterm hseed hr (by decide : 2 < 3) with ⟨w2, hw2⟩
      let maxWit := max w0 (max w1 w2)
      exact step_sample_refill_fuel (maxWit + 1) maxWit rbRef (extra := 0) hsp
        ⟨w0, by omega, hw0⟩ ⟨w1, by omega, hw1⟩ ⟨w2, by omega, hw2⟩
        (by omega) hlt hcl0 hcl1 hcl2 hdone

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleRefill
