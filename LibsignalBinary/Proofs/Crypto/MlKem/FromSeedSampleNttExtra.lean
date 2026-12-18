/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKeccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttAbsorb -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttExtract -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpMatch
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejKp
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKeccak
meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpMatch
meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttExtract
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase

/-!
# `FromSeed` `SampleNTT` Initial & Extra-Block `rej_uniform`, `KP#6..KP#7`, & Column Termination (`FromSeedSampleNttExtra`)

Proves `step_kp_clamp_c0_tail`, `step_kp_sample_init` (`+0x198c -> +0x3068 ∨ +0x2320`),
`step_kp_refill_one` (`+0x2320 -> +0x3068 ∨ +0x2320`), bounded-fuel induction under
`Shake128MatrixTerminates rho 3`, and the complete per-column sponge+init+refill step
`step_kp_col_to_3068` (`+0x02d0 -> +0x3068`) (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttExtra

private theorem kpe_fast_word32_eq {xs : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off xs) = w) :
    AsmCore.word32OfBytesLE xs off = w := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]; exact h

private theorem kpe_fast_len_eq {xs : List (BitVec 8)} {n : Nat}
    (h : AtomSep.Process.fastLenBytes xs = n) :
    xs.length = n := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; exact h

private meta def evalNatFast? (e : Lean.Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  match ec with
  | .lit (.natVal n) => some n
  | _ =>
    if ec.isAppOfArity ``OfNat.ofNat 3 then
      match (ec.getArg! 1).cleanupAnnotations with
      | .lit (.natVal n) => some n
      | _ => none
    else none

private meta def evalBv32Fast? (e : Lean.Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``BitVec.ofNat 2 then
    if evalNatFast? (ec.getArg! 0) == some 32 then evalNatFast? (ec.getArg! 1) else none
  else if ec.isAppOfArity ``OfNat.ofNat 3 then evalNatFast? (ec.getArg! 1)
  else none

private meta partial def rewriteFastStepProof (e : Lean.Expr) :
    Lean.MonadCacheT Lean.ExprStructEq Lean.Expr Lean.MetaM Lean.Expr :=
  Lean.checkCache (⟨e⟩ : Lean.ExprStructEq) fun _ => do
    if e.isAppOfArity ``id 2 then
      let ty := (e.getArg! 0).cleanupAnnotations
      if let some (eqTy, lhs, rhs) := ty.eq? then
        let lhsC := lhs.cleanupAnnotations
        if lhsC.isAppOfArity ``Arm64.decode 1 then
          let wArg := lhsC.getArg! 0
          if let some wNat := evalBv32Fast? wArg then
            let rhsC := rhs.cleanupAnnotations
            if rhsC.isAppOfArity ``Option.some 2 then
              if let some prf ← LibsignalBinary.Proofs.Crypto.MlKem.SimdStep.mkFastDecodeProofCore?
                  wNat.toUInt32 wArg (rhsC.getArg! 1) then
                return prf
        else if lhsC.isAppOfArity ``AsmCore.word32OfBytesLE 2 then
          let bsExpr := lhsC.getArg! 0; let offExpr := lhsC.getArg! 1
          if !bsExpr.hasLooseBVars && !bsExpr.hasFVar && !offExpr.hasLooseBVars && !rhs.hasLooseBVars &&
             (evalNatFast? offExpr).isSome then
            let bv32Ty := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 32)
            let hFast ← Lean.Meta.mkExpectedTypeHint
              (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) bv32Ty rhs)
              (← Lean.Meta.mkEq (Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.headWord4)
                (Lean.mkApp2 (Lean.mkConst ``AtomSep.Process.fastDropBytes) offExpr bsExpr)) rhs)
            return Lean.mkAppN (Lean.mkConst ``kpe_fast_word32_eq) #[bsExpr, offExpr, rhs, hFast]
        else if eqTy.cleanupAnnotations.isConstOf ``Nat && lhsC.isAppOfArity ``List.length 2 then
          let elemTy := (lhsC.getArg! 0).cleanupAnnotations
          let bsExpr := lhsC.getArg! 1
          if elemTy.isAppOfArity ``BitVec 1 && evalNatFast? (elemTy.getArg! 0) == some 8 &&
             !bsExpr.hasLooseBVars && !bsExpr.hasFVar && !rhs.hasLooseBVars then
            if let some nVal := evalNatFast? rhs then
              if nVal > 16 then
                let hFast ← Lean.Meta.mkExpectedTypeHint
                  (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) rhs)
                  (← Lean.Meta.mkEq (Lean.mkApp (Lean.mkConst ``AtomSep.Process.fastLenBytes) bsExpr) rhs)
                return Lean.mkAppN (Lean.mkConst ``kpe_fast_len_eq) #[bsExpr, rhs, hFast]
    match e with
    | .app f a => return e.updateApp! (← rewriteFastStepProof f) (← rewriteFastStepProof a)
    | .lam _ t b _ => return e.updateLambdaE! t (← rewriteFastStepProof b)
    | .letE _ t v b _ => return e.updateLetE! t (← rewriteFastStepProof v) (← rewriteFastStepProof b)
    | .mdata _ b => return e.updateMData! (← rewriteFastStepProof b)
    | _ => return e

local syntax (name := kpeFastNttNoLatchTac) "fast_ntt768_nolatch " "to " num : tactic
local syntax (name := kpeFastNttToTac) "fast_ntt768_to " num : tactic
local syntax (name := kpeFastSymStepTac) "fast_sym_step" : tactic
local syntax (name := kpeFastSymBranchTac) "fast_sym_branch " ident : tactic

@[local tactic kpeFastNttNoLatchTac]
private meta def elabKpeFastNttNoLatch : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_ntt768_nolatch to $stopStx:num) => Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let mSeg ← g.withContext do Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
    let gRem ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.ntt768ChunkStepsCore
      mSeg.mvarId! (chunkSize := 64) (stopOff? := some stopStx.getNat) (latchMode := .never)
    g.withContext do
      g.assign (← (rewriteFastStepProof (← Lean.instantiateMVars mSeg)).run)
    Lean.Elab.Tactic.replaceMainGoal [gRem]
  | _ => Lean.Elab.throwUnsupportedSyntax

@[local tactic kpeFastNttToTac]
private meta def elabKpeFastNttTo : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_ntt768_to $stopStx:num) => Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let mSeg ← g.withContext do Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
    let gRem ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.ntt768ChunkStepsCore
      mSeg.mvarId! (chunkSize := 64) (stopOff? := some stopStx.getNat) (latchMode := .auto)
    g.withContext do
      g.assign (← (rewriteFastStepProof (← Lean.instantiateMVars mSeg)).run)
    Lean.Elab.Tactic.replaceMainGoal [gRem]
  | _ => Lean.Elab.throwUnsupportedSyntax

@[local tactic kpeFastSymStepTac]
private meta def elabKpeFastSymStep : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_sym_step) => Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let mSeg ← g.withContext do Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
    Lean.Elab.Tactic.setGoals [mSeg.mvarId!]
    Lean.Elab.Tactic.evalTactic (← `(tactic| sym_step))
    let rem ← Lean.Elab.Tactic.getGoals
    g.withContext do
      g.assign (← (rewriteFastStepProof (← Lean.instantiateMVars mSeg)).run)
    Lean.Elab.Tactic.setGoals rem
  | _ => Lean.Elab.throwUnsupportedSyntax

@[local tactic kpeFastSymBranchTac]
private meta def elabKpeFastSymBranch : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_sym_branch $h:ident) => Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let mSeg ← g.withContext do Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
    Lean.Elab.Tactic.setGoals [mSeg.mvarId!]
    Lean.Elab.Tactic.evalTactic (← `(tactic| sym_branch $h))
    let rem ← Lean.Elab.Tactic.getGoals
    g.withContext do
      g.assign (← (rewriteFastStepProof (← Lean.instantiateMVars mSeg)).run)
    Lean.Elab.Tactic.setGoals rem
  | _ => Lean.Elab.throwUnsupportedSyntax

public section

open Arm64 (PState leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (MachineRegs SepProp StackBelow Reaches regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase (sAbs keccakF1600_permuteN)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs (
  csel_clampSampled clamp_lt256_of_blo clamp_eq256_of_not_blo
  clamp_eq256_of_bhs clamp_lt256_of_not_bhs clamp_eq256_of_bhi clamp_lt256_of_not_bhi
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  generateKeypairAtom FromSeedPlacement FromSeedLoadedCtx ctx_genKp ctx_keccakRc
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKeccak (kp5Regs)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKeccak (
  kp6Regs kp6EntryStack kp6ExitStack step_kp6_loop
  kp7Regs kp7EntryStack kp7ExitStack step_kp7_loop
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttAbsorb (
  kpS0 kpMidGprRegs kpPostAbsorbStack step_kp_absorb
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase (
  kpOuterRegs kpConstLowSlots kpConstHighSlots uninit_split_at
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttExtract (
  unpackInitRegs kpRefillRegs unpackInitStack kpRefillStack
  add_eq_hadd readReg64_gpr8 readReg64_gpr9 readReg64_gpr10
  reaches_of_entails shift_end step_kp_unpack_init step_rej_chunks_kp_aligned
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (generateKeypairAtom_len)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs (keccakAbsorb_shake128_seed34)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejKp (
  rejKpSubAtom codeAtomLoaded_rejKp_init codeAtomLoaded_rejKp_extra rejKpRegs
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  packHalfwordsLE rejChunksFoldPure clampSampled RejSlotRawInv RejSlotClampedInv
  rejSlotClampedInv_init shake128FirstBlocks_length shake128BlockAt_length
  parseRej12Candidates_shake128FirstBlocks_succ Shake128MatrixTerminates_seed_len32 extra_lt_of_lt256
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  keccakF1600 keccakExtractRate keccakPermuteN shake128BlockAt
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (
  shake128FirstBlocks parseRej12Candidates Shake128MatrixTerminates
)

/-! ## 1. Relocation-Free Sub-Atoms (`+0x1f80 .. +0x3068`) & Pure Bridges -/

private def rejInitHdrBytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x1f80 0x2c
private def clampInitBytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x22b0 0x70
private def glue6Bytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x2320 0x5c
private def glue7aBytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x2698 0xb4
private def glue7bBytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x274c 0xb8
private def uRefBytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x2b28 0x144
private def rejRefHdrBytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x2c6c 0x2c
private def clampRefBytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x2f9c 0xcc

private noncomputable def checkSlicesKpExtra (xs : List (BitVec 8)) (pos : Nat) :
    List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, target) :: rest =>
    let xs' := AtomSep.Process.fastDropBytes (start - pos) xs
    (AtomSep.Process.fastMatchBytes target xs').isSome && checkSlicesKpExtra xs' start rest

private def SlicesMatchKpExtra (orig : List (BitVec 8)) : List (Nat × List (BitVec 8)) → Prop
  | [] => True
  | (start, target) :: rest =>
    target = (orig.drop start).take target.length ∧ SlicesMatchKpExtra orig rest

private def slicesSortedKpExtra (pos : Nat) : List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, _) :: rest => decide (pos ≤ start) && slicesSortedKpExtra start rest

private theorem checkSlicesKpExtra_sound :
    ∀ (orig : List (BitVec 8)) (pos : Nat) (slices : List (Nat × List (BitVec 8))),
      slicesSortedKpExtra pos slices = true →
      checkSlicesKpExtra (orig.drop pos) pos slices = true →
      SlicesMatchKpExtra orig slices
  | _, _, [], _, _ => trivial
  | orig, pos, (start, target) :: rest, hsort, hchk => by
    simp only [slicesSortedKpExtra, Bool.and_eq_true, decide_eq_true_eq] at hsort
    simp only [checkSlicesKpExtra, Bool.and_eq_true] at hchk
    have hdrop : AtomSep.Process.fastDropBytes (start - pos) (orig.drop pos) = orig.drop start := by
      rw [AtomSep.Process.fastDropBytes_eq_drop, List.drop_drop, Nat.add_sub_cancel' hsort.1]
    refine ⟨?_, ?_⟩
    · have h1 := hchk.1
      rw [hdrop] at h1
      cases hm : AtomSep.Process.fastMatchBytes target (orig.drop start) with
      | none => simp [hm] at h1
      | some rem =>
        have hs := AtomSep.Process.fastMatchBytes_sound target hm
        rw [hs, List.take_left]
    · exact checkSlicesKpExtra_sound orig start rest hsort.2 (hdrop ▸ hchk.2)

private theorem slice_eq_of_len_kp {orig target : List (BitVec 8)} {start len : Nat}
    (hm : target = (orig.drop start).take target.length)
    (hl : AtomSep.Process.fastLenBytes target = len := by rfl) :
    target = (orig.drop start).take len := by
  rw [AtomSep.Process.fastLenBytes_eq_length] at hl; exact hl ▸ hm

set_option maxRecDepth 8000 in
private theorem kpExtra_all_slices : SlicesMatchKpExtra generateKeypairAtom.bytes
    [(0x1f80, rejInitHdrBytes), (0x22b0, clampInitBytes), (0x2320, glue6Bytes),
     (0x2698, glue7aBytes), (0x274c, glue7bBytes), (0x2b28, uRefBytes),
     (0x2c6c, rejRefHdrBytes), (0x2f9c, clampRefBytes)] :=
  checkSlicesKpExtra_sound generateKeypairAtom.bytes 0 _ (by decide) rfl

private theorem kpExtra_norel_win :
    generateKeypairAtom.relocs.all (fun r => decide (r.offset < 0x1f80 ∨ 0x3068 ≤ r.offset)) = true := by
  decide

private theorem kpExtra_norel {start len : Nat}
    (hge : 0x1f80 ≤ start := by decide) (hle : start + len ≤ 0x3068 := by decide) :
    generateKeypairAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by
  have hwin := List.all_eq_true.mp kpExtra_norel_win
  rw [List.all_eq_true]
  intro r hr
  have h := of_decide_eq_true (hwin r hr)
  exact decide_eq_true (by omega)

private theorem cal_rej_hdr (pl : LinkPlacement) : FromSeedLoadedCtx pl ⊢ CodeAtomLoaded (subAtom 376 rejInitHdrBytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x1f80#64)) := (ctx_genKp pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 376) (start := 0x1f80) (len := 0x2c) (slice_eq_of_len_kp kpExtra_all_slices.1) (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) kpExtra_norel)
private theorem cal_clamp_init (pl : LinkPlacement) : FromSeedLoadedCtx pl ⊢ CodeAtomLoaded (subAtom 377 clampInitBytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x22b0#64)) := (ctx_genKp pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 377) (start := 0x22b0) (len := 0x70) (slice_eq_of_len_kp kpExtra_all_slices.2.1) (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) kpExtra_norel)
private theorem cal_glue6 (pl : LinkPlacement) : FromSeedLoadedCtx pl ⊢ CodeAtomLoaded (subAtom 378 glue6Bytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x2320#64)) := (ctx_genKp pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 378) (start := 0x2320) (len := 0x5c) (slice_eq_of_len_kp kpExtra_all_slices.2.2.1) (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) kpExtra_norel)
private theorem cal_glue7a (pl : LinkPlacement) : FromSeedLoadedCtx pl ⊢ CodeAtomLoaded (subAtom 379 glue7aBytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x2698#64)) := (ctx_genKp pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 379) (start := 0x2698) (len := 0xb4) (slice_eq_of_len_kp kpExtra_all_slices.2.2.2.1) (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) kpExtra_norel)
private theorem cal_glue7b (pl : LinkPlacement) : FromSeedLoadedCtx pl ⊢ CodeAtomLoaded (subAtom 380 glue7bBytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x274c#64)) := (ctx_genKp pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 380) (start := 0x274c) (len := 0xb8) (slice_eq_of_len_kp kpExtra_all_slices.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) kpExtra_norel)
private theorem cal_uref (pl : LinkPlacement) : FromSeedLoadedCtx pl ⊢ CodeAtomLoaded (subAtom 381 uRefBytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x2b28#64)) := (ctx_genKp pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 381) (start := 0x2b28) (len := 0x144) (slice_eq_of_len_kp kpExtra_all_slices.2.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) kpExtra_norel)
private theorem cal_rej_ref_hdr (pl : LinkPlacement) : FromSeedLoadedCtx pl ⊢ CodeAtomLoaded (subAtom 382 rejRefHdrBytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x2c6c#64)) := (ctx_genKp pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 382) (start := 0x2c6c) (len := 0x2c) (slice_eq_of_len_kp kpExtra_all_slices.2.2.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) kpExtra_norel)
private theorem cal_clamp_ref (pl : LinkPlacement) : FromSeedLoadedCtx pl ⊢ CodeAtomLoaded (subAtom 383 clampRefBytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x2f9c#64)) := (ctx_genKp pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 383) (start := 0x2f9c) (len := 0xcc) (slice_eq_of_len_kp kpExtra_all_slices.2.2.2.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) kpExtra_norel)

private theorem rate_eq_shake128BlockAt (rho : List (BitVec 8)) (c r extra : Nat) :
    keccakExtractRate 21 (keccakF1600 (keccakPermuteN (extra + 2) (sAbs rho c r))) =
      shake128BlockAt (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r]) (extra + 3) := by
  rw [keccakF1600_permuteN]; rfl

private theorem kpS3_eq_permute2 {rho : List (BitVec 8)} (hrho : rho.length = 32) (c r : Nat) :
    keccakF1600 (keccakF1600 (keccakF1600 (kpS0 rho c r))) = keccakPermuteN (0 + 2) (sAbs rho c r) := by
  dsimp only [kpS0, sAbs]; rw [keccakAbsorb_shake128_seed34 hrho]; rfl

private theorem rej_init_raw_inv (buf : List (BitVec 8)) (h : buf.length = 504) :
    RejSlotRawInv (parseRej12Candidates buf)
      (rejChunksFoldPure buf 21 0 (List.replicate 272 0#16)).1
      (rejChunksFoldPure buf 21 0 (List.replicate 272 0#16)).2 := by
  have hst := RejSlotRawInv.step_chunks rejSlotClampedInv_init.1 buf 21 (by omega)
  rw [List.nil_append, List.take_of_length_le (by omega)] at hst; exact hst

private theorem rej_refill_raw_inv {seed : List (BitVec 8)} {extra c_in : Nat} {hws : List (BitVec 16)}
    (hcl : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks seed (extra + 3))) c_in hws) :
    RejSlotRawInv (parseRej12Candidates (shake128FirstBlocks seed (extra + 4)))
      (rejChunksFoldPure (shake128BlockAt seed (extra + 3)) 7 c_in hws).1
      (rejChunksFoldPure (shake128BlockAt seed (extra + 3)) 7 c_in hws).2 := by
  have hst := RejSlotRawInv.step_chunks hcl.1 (shake128BlockAt seed (extra + 3)) 7 (by rw [shake128BlockAt_length])
  rw [List.take_of_length_le (by rw [shake128BlockAt_length]), ← parseRej12Candidates_shake128FirstBlocks_succ] at hst
  exact hst

private theorem off_7198 (sp : BitVec 64) : (sp + 0x7190#64) + (1#64 <<< 3) = sp + 0x7198#64 := by
  change (sp + 0x7190#64) + 8#64 = sp + 0x7198#64; rw [BitVec.add_assoc]; rfl
private theorem off_71a0 (sp : BitVec 64) : (sp + 0x7190#64) + (2#64 <<< 3) = sp + 0x71a0#64 := by
  change (sp + 0x7190#64) + 16#64 = sp + 0x71a0#64; rw [BitVec.add_assoc]; rfl
private theorem hx19_norm1 (sp : BitVec 64) : sp + BitVec.ofNat 64 27899 = (sp + 0x6cf0#64) + 11#64 := by
  rw [BitVec.add_assoc]; rfl
private theorem shift_sub (pl : LinkPlacement) (idx s d t : Nat) (bs : List (BitVec 8))
    (h : BitVec.ofNat 64 s - BitVec.ofNat 64 d = BitVec.ofNat 64 t := by rfl) :
    (shiftPl pl (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 s)).atomAddr (subAtom idx bs).id -
      BitVec.ofNat 64 d = pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 t := by
  change (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 s) - BitVec.ofNat 64 d = _
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, h]
private theorem rej_init_go (pl : LinkPlacement) :
    (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x1f80#64)).atomAddr (subAtom 376 rejInitHdrBytes).id + 0x3c#64 =
      (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x1fac#64)).atomAddr rejKpSubAtom.id + 0x10#64 := by
  change (pl.atomAddr generateKeypairAtom.id + 0x1f80#64) + 0x3c#64 = (pl.atomAddr generateKeypairAtom.id + 0x1fac#64) + 0x10#64
  rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
private theorem rej_init_ret (pl : LinkPlacement) :
    (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x1fac#64)).atomAddr rejKpSubAtom.id - 0x2c#64 =
      (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x1f80#64)).atomAddr (subAtom 376 rejInitHdrBytes).id := by
  change (pl.atomAddr generateKeypairAtom.id + 0x1fac#64) - 0x2c#64 = pl.atomAddr generateKeypairAtom.id + 0x1f80#64
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
private theorem rej_ref_go (pl : LinkPlacement) :
    (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x2c6c#64)).atomAddr (subAtom 382 rejRefHdrBytes).id + 0x3c#64 =
      (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x2c98#64)).atomAddr rejKpSubAtom.id + 0x10#64 := by
  change (pl.atomAddr generateKeypairAtom.id + 0x2c6c#64) + 0x3c#64 = (pl.atomAddr generateKeypairAtom.id + 0x2c98#64) + 0x10#64
  rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
private theorem rej_ref_ret (pl : LinkPlacement) :
    (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x2c98#64)).atomAddr rejKpSubAtom.id - 0x2c#64 =
      (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x2c6c#64)).atomAddr (subAtom 382 rejRefHdrBytes).id := by
  change (pl.atomAddr generateKeypairAtom.id + 0x2c98#64) - 0x2c#64 = pl.atomAddr generateKeypairAtom.id + 0x2c6c#64
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

/-! ## 2. Shared `+0x2318` Tail Branch & Initial `rej_uniform` (`step_kp_sample_init`) -/

theorem step_kp_clamp_c0_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {raw0 : Nat} {Q : SepProp} {post : BitVec 64 → SepProp}
    (hraw0 : raw0 ≤ 271) (hx8 : rb.x8 = BitVec.ofNat 64 raw0)
    (hall256 : ∀ pst' : PState, clampSampled raw0 = 256 →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x3068#64)
        (FromSeedLoadedCtx pl ∗ regsOwn { rb with pstate := pst' } ∗ Q) post)
    (hlt256 : ∀ pst' : PState, clampSampled raw0 < 256 →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x2320#64)
        (FromSeedLoadedCtx pl ∗ regsOwn { rb with pstate := pst' } ∗ Q) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x2318#64)
      (FromSeedLoadedCtx pl ∗ regsOwn rb ∗ Q) post := by
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pst, fpsr, ⟨⟩⟩
  dsimp only at hx8 ⊢; subst hx8; kp_with_sub (cal_clamp_init pl)
  rw [show pl.atomAddr generateKeypairAtom.id + 0x2318#64 =
    (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x22b0#64)).atomAddr (subAtom 377 clampInitBytes).id + 0x68#64 by
      change _ = (pl.atomAddr generateKeypairAtom.id + 0x22b0#64) + 0x68#64; rw [BitVec.add_assoc]; rfl]
  kp_focus_offs_ext sp []; intro R_bg hR_bg
  fast_ntt768_nolatch to 0x6c
  sym_branch hbr <;> try simp only [readReg64_gpr8] at hbr
  · refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_bg
    rw [shift_end pl 377 0x22b0 0xdb8 0x3068 clampInitBytes rfl]; grab_regs_own rbP
    exact Reaches.mono_pre (by subst rbP; kp_perm_fast) (hall256 rbP.pstate (clamp_eq256_of_bhi hraw0 hbr))
  · refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_bg
    rw [shift_end pl 377 0x22b0 0x70 0x2320 clampInitBytes rfl]; grab_regs_own rbP
    exact Reaches.mono_pre (by subst rbP; kp_perm_fast) (hlt256 rbP.pstate (clamp_lt256_of_not_bhi hraw0 hbr))

set_option maxHeartbeats 800000 in
attribute [local irreducible] dualLane keccakF1600 kpS0 in
theorem step_kp_sample_init {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb5 rbS5 : MachineRegs) {sp : BitVec 64} {c : Nat} {rho : List (BitVec 8)}
    {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (hc : c < 3) (hrho : rho.length = 32) (hrb5 : rb5 = kpMidGprRegs rb5 pl sp c)
    (hdone : ∀ (rbDone : MachineRegs) (hws0 hws1 hws2 : List (BitVec 16)),
      rbDone.sp = sp → rbDone.x1 = BitVec.ofNat 64 (c + 1) →
      rbDone.x19 = (sp + 0x6cf0#64) + 11#64 → rbDone.x20 = sp + 0x6df8#64 →
      rbDone.x21 = sp + 0x7190#64 → rbDone.x22 = BitVec.ofNat 64 c →
      rbDone.x23 = 544#64 → rbDone.x24 = sp + 0x4410#64 → rbDone.x25 = 256#64 →
      rbDone.x26 = sp + 0x2110#64 → rbDone.x27 = sp + 0x6cf0#64 →
      rbDone.x28 = pl.atomAddr keccakRcAtom.id → rbDone.x29 = sp + 0x7550#64 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 0#8]) 3)) 256 hws0 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 1#8]) 3)) 256 hws1 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 2#8]) 3)) 256 hws2 →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x3068#64)
        (FromSeedLoadedCtx pl ∗ regsOwn rbDone ∗ kpConstLowSlots sp ∗ kpConstHighSlots sp rho ∗
          ptsToUninit (sp + 0x0b0#64) 0x0d0 ∗ ptsToUninit (sp + 0x1d0#64) 0x700 ∗
          ptsTo (sp + 0x4410#64) .full (packHalfwordsLE hws0) ∗ ptsTo (sp + 0x4630#64) .full (packHalfwordsLE hws1) ∗
          ptsTo (sp + 0x4850#64) .full (packHalfwordsLE hws2) ∗ ptsTo (sp + 0x7190#64) .full (leBytes64 256#64) ∗
          ptsTo (sp + 0x7198#64) .full (leBytes64 256#64) ∗ ptsTo (sp + 0x71a0#64) .full (leBytes64 256#64) ∗
          ptsToUninit (sp + 0x2730#64) 0x5e8 ∗ Q) post)
    (hrefill : ∀ (rbRef : MachineRegs) (c0 c1 c2 : Nat) (hws0 hws1 hws2 : List (BitVec 16)),
      let sA3 := keccakF1600 (keccakF1600 (keccakF1600 (kpS0 rho c 0)))
      let sB3 := keccakF1600 (keccakF1600 (keccakF1600 (kpS0 rho c 1)))
      let sC3 := keccakF1600 (keccakF1600 (keccakF1600 (kpS0 rho c 2)))
      (c0 < 256 ∨ c1 < 256 ∨ c2 < 256) →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 0#8]) 3)) c0 hws0 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 1#8]) 3)) c1 hws1 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 2#8]) 3)) c2 hws2 →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x2320#64)
        (FromSeedLoadedCtx pl ∗ regsOwn (kpRefillRegs rbRef pl sp c sA3 sB3 sC3) ∗
          kpConstLowSlots sp ∗ kpConstHighSlots sp rho ∗ kpRefillStack sp sA3 sB3 sC3 ∗
          ptsToUninit (sp + 0x0b0#64) 0x0d0 ∗ ptsToUninit (sp + 0x1d0#64) 0x260 ∗
          ptsTo (sp + 0x4410#64) .full (packHalfwordsLE hws0) ∗ ptsTo (sp + 0x4630#64) .full (packHalfwordsLE hws1) ∗
          ptsTo (sp + 0x4850#64) .full (packHalfwordsLE hws2) ∗
          ptsTo (sp + 0x7190#64) .full (leBytes64 (BitVec.ofNat 64 c0)) ∗
          ptsTo (sp + 0x7198#64) .full (leBytes64 (BitVec.ofNat 64 c1)) ∗
          ptsTo (sp + 0x71a0#64) .full (leBytes64 (BitVec.ofNat 64 c2)) ∗
          ptsToUninit (sp + 0x2730#64) 0x5e8 ∗ Q) post) :
    let sA1 := keccakF1600 (kpS0 rho c 0); let sB1 := keccakF1600 (kpS0 rho c 1); let sC1 := keccakF1600 (kpS0 rho c 2)
    let sA2 := keccakF1600 sA1; let sB2 := keccakF1600 sB1; let sC2 := keccakF1600 sC1
    let sA3 := keccakF1600 sA2; let sB3 := keccakF1600 sB2; let sC3 := keccakF1600 sC2
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x198c#64)
      (FromSeedLoadedCtx pl ∗ regsOwn (kp5Regs rb5 rbS5 sp (pl.atomAddr keccakRcAtom.id) 0xc0#64 sC3 sC3) ∗
        kpConstLowSlots sp ∗ kpConstHighSlots sp rho ∗ kpPostAbsorbStack sp sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 ∗
        ptsTo (sp + 0x4410#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsTo (sp + 0x4630#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsTo (sp + 0x4850#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsTo (sp + 0x7190#64) .full (leBytes64 0#64) ∗ ptsTo (sp + 0x7198#64) .full (leBytes64 0#64) ∗
        ptsTo (sp + 0x71a0#64) .full (leBytes64 0#64) ∗ ptsToUninit (sp + 0x2730#64) 0x5e8 ∗ Q) post := by
  refine Reaches.mono_pre (by kp_perm_fast)
    (step_kp_unpack_init (sp := sp) (c := c) (rho := rho)
      (R_rem := ptsTo (sp + 0x4410#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsTo (sp + 0x4630#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsTo (sp + 0x4850#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsTo (sp + 0x7190#64) .full (leBytes64 0#64) ∗ ptsTo (sp + 0x7198#64) .full (leBytes64 0#64) ∗
        ptsTo (sp + 0x71a0#64) .full (leBytes64 0#64) ∗ Q)
      rb5 rbS5 hsp hsp_bnd hc hrho hrb5 fun rbU => ?_)
  dsimp only [unpackInitRegs, unpackInitStack]; keccak_open_scratches
  kp_focus_with_ctx sp [0x4410, 0x4630, 0x4850, 0x7190, 0x7198, 0x71a0, 0x2730, 0x2928, 0x2b20]
  intro R_rej hR_rej; kp_with_sub (cal_rej_hdr pl)
  rw [show pl.atomAddr generateKeypairAtom.id + 0x1f90#64 =
    (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x1f80#64)).atomAddr (subAtom 376 rejInitHdrBytes).id + 0x10#64 by
      change _ = (pl.atomAddr generateKeypairAtom.id + 0x1f80#64) + 0x10#64; rw [BitVec.add_assoc]; rfl]
  kp_focus_offs_ext sp [0x7190]; intro R_rh0 hR_rh0; fast_ntt768_to 0x28; sym_step
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_rh0; rw [rej_init_go pl]
  have hcal_rej : FromSeedLoadedCtx pl ⊢ CodeAtomLoaded rejKpSubAtom (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x1fac#64)) :=
    (ctx_genKp pl).trans (codeAtomLoaded_rejKp_init pl)
  kp_with_sub hcal_rej; grab_regs_own rbRej0
  refine reaches_of_entails
    (step_rej_chunks_kp_aligned (pl := shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x1fac#64))
      (dq := .full) (slotPtr := sp + 0x4410#64) (bufPtr := sp + 0x2730#64)
      (sampled := 0) (hws := List.replicate 272 0#16) (buf := shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 0#8]) 3)
      rbRej0 20 (by dsimp only [rbRej0]) (by dsimp only [rbRej0])
      (by dsimp only [rbRej0]; bv_omega) (by dsimp only [rbRej0]; rfl) (by decide) (by decide) (List.length_replicate ..)
      (by rw [shake128FirstBlocks_length]) (by rw [shake128FirstBlocks_length]; decide)
      fun wb0 ac0 t00 t01 t02 pst0 => ?_) (by sep_cancel; exact AtomSep.Entails.refl _)
  dsimp only [rejKpRegs, rbRej0]; repeat rw [add_eq_hadd]; repeat rw [BitVec.add_assoc]; try dsimp only [BitVec.reduceAdd]
  have hraw0_inv := rej_init_raw_inv (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 0#8]) 3) (shake128FirstBlocks_length _ 3)
  generalize hres0 : rejChunksFoldPure (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 0#8]) 3) 21 0 (List.replicate 272 0#16) = res0 at hraw0_inv ⊢
  rcases res0 with ⟨raw0, hws0⟩; dsimp only at hraw0_inv ⊢
  have hraw0_le : raw0 ≤ 271 := by rcases hraw0_inv.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
  kp_with_sub (cal_rej_hdr pl); rw [rej_init_ret pl]
  kp_focus_offs_ext sp [0x7190, 0x7198]; intro R_rh1 hR_rh1; fast_ntt768_to 0x0c; sym_branch hbr_r1
  · exfalso; change (1#64 == 3#64) = true at hbr_r1; exact absurd hbr_r1 (by decide)
  · try rw [← off_7198 sp]; fast_ntt768_to 0x28; try rw [off_7198 sp]
    sym_step; refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_rh1; rw [rej_init_go pl]
    repeat rw [add_eq_hadd]; repeat rw [BitVec.add_assoc]; try dsimp only [BitVec.reduceAdd]; grab_regs_own rbRej1
    refine reaches_of_entails
      (step_rej_chunks_kp_aligned (pl := shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x1fac#64))
        (dq := .full) (slotPtr := sp + 0x4630#64) (bufPtr := sp + 0x2928#64)
        (sampled := 0) (hws := List.replicate 272 0#16) (buf := shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 1#8]) 3)
        rbRej1 20 (by dsimp only [rbRej1]) (by dsimp only [rbRej1])
        (by dsimp only [rbRej1]; bv_omega) (by dsimp only [rbRej1]; rfl) (by decide) (by decide) (List.length_replicate ..)
        (by rw [shake128FirstBlocks_length]) (by rw [shake128FirstBlocks_length]; decide)
        fun wb1 ac1 t10 t11 t12 pst1 => ?_) (by sep_cancel; exact AtomSep.Entails.refl _)
    dsimp only [rejKpRegs, rbRej1]; repeat rw [BitVec.add_assoc]
    have hraw1_inv := rej_init_raw_inv (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 1#8]) 3) (shake128FirstBlocks_length _ 3)
    generalize hres1 : rejChunksFoldPure (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 1#8]) 3) 21 0 (List.replicate 272 0#16) = res1 at hraw1_inv ⊢
    rcases res1 with ⟨raw1, hws1⟩; dsimp only at hraw1_inv ⊢
    have hraw1_le : raw1 ≤ 271 := by rcases hraw1_inv.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
    kp_with_sub (cal_rej_hdr pl); rw [rej_init_ret pl]
    kp_focus_offs_ext sp [0x7198, 0x71a0]; intro R_rh2 hR_rh2
    try rw [← off_7198 sp]; fast_ntt768_to 0x0c; try rw [off_7198 sp]; sym_branch hbr_r2
    · exfalso; change (2#64 == 3#64) = true at hbr_r2; exact absurd hbr_r2 (by decide)
    · try rw [← off_71a0 sp]; fast_ntt768_to 0x28; try rw [off_71a0 sp]
      sym_step; refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_rh2; rw [rej_init_go pl]
      repeat rw [add_eq_hadd]; repeat rw [BitVec.add_assoc]; try dsimp only [BitVec.reduceAdd]; grab_regs_own rbRej2
      refine reaches_of_entails
        (step_rej_chunks_kp_aligned (pl := shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x1fac#64))
          (dq := .full) (slotPtr := sp + 0x4850#64) (bufPtr := sp + 0x2b20#64)
          (sampled := 0) (hws := List.replicate 272 0#16) (buf := shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 2#8]) 3)
          rbRej2 20 (by dsimp only [rbRej2]) (by dsimp only [rbRej2])
          (by dsimp only [rbRej2]; bv_omega) (by dsimp only [rbRej2]; rfl) (by decide) (by decide) (List.length_replicate ..)
          (by rw [shake128FirstBlocks_length]) (by rw [shake128FirstBlocks_length]; decide)
          fun wb2 ac2 t20 t21 t22 pst2 => ?_) (by sep_cancel; exact AtomSep.Entails.refl _)
      dsimp only [rejKpRegs, rbRej2]; repeat rw [BitVec.add_assoc]
      have hraw2_inv := rej_init_raw_inv (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 2#8]) 3) (shake128FirstBlocks_length _ 3)
      generalize hres2 : rejChunksFoldPure (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 2#8]) 3) 21 0 (List.replicate 272 0#16) = res2 at hraw2_inv ⊢
      rcases res2 with ⟨raw2, hws2⟩; dsimp only at hraw2_inv ⊢
      have hraw2_le : raw2 ≤ 271 := by rcases hraw2_inv.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
      kp_with_sub (cal_rej_hdr pl); rw [rej_init_ret pl]
      kp_focus_offs_ext sp [0x71a0]; intro R_rh3 hR_rh3
      try rw [← off_71a0 sp]; fast_ntt768_to 0x0c; try rw [off_71a0 sp]; sym_branch hbr_r3
      · refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_rh3; sponge_drop_rej_kp_sub; subst hR_rej
        rw [shift_end pl 376 0x1f80 0x330 0x22b0 rejInitHdrBytes rfl]
        sponge_norm_uninit_lits; kp_free_range sp 0x2730 0x2d18; rw [hx19_norm1 sp]
        have hcl0 := RejSlotRawInv.clamp hraw0_inv
        have hcl1 := RejSlotRawInv.clamp hraw1_inv
        have hcl2 := RejSlotRawInv.clamp hraw2_inv
        kp_with_sub (cal_clamp_init pl)
        rw [show pl.atomAddr generateKeypairAtom.id + 0x22b0#64 =
          (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x22b0#64)).atomAddr (subAtom 377 clampInitBytes).id from rfl]
        kp_focus_offs_ext sp [0x4e0, 0x750, 0x840, 0x850, 0x880, 0x890, 0x7190, 0x7198, 0x71a0]; intro R_cl hR_cl
        fast_ntt768_nolatch to 0x24; repeat rw [readReg64_gpr8]; rw [csel_clampSampled hraw0_le]
        fast_ntt768_nolatch to 0x2c; repeat rw [readReg64_gpr9]; rw [csel_clampSampled hraw1_le]
        fast_ntt768_nolatch to 0x38; repeat rw [readReg64_gpr10]; rw [csel_clampSampled hraw2_le]
        fast_ntt768_nolatch to 0x44
        let sA3 := keccakF1600 (keccakF1600 (keccakF1600 (kpS0 rho c 0)))
        let sB3 := keccakF1600 (keccakF1600 (keccakF1600 (kpS0 rho c 1)))
        let sC3 := keccakF1600 (keccakF1600 (keccakF1600 (kpS0 rho c 2)))
        sym_branch hbr_cl2 <;> repeat rw [readReg64_gpr10] at hbr_cl2
        · fast_ntt768_nolatch to 0x64; sym_step
          refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_cl
          rw [shift_end pl 377 0x22b0 0x70 0x2320 clampInitBytes rfl]
          have hc2_lt := clamp_lt256_of_blo hraw2_le hbr_cl2
          kp_match_exit sp kpRefillStack (fun rbE =>
            FromSeedLoadedCtx pl ∗ regsOwn (kpRefillRegs rbE pl sp c sA3 sB3 sC3) ∗ kpConstLowSlots sp ∗ kpConstHighSlots sp rho ∗
              kpRefillStack sp sA3 sB3 sC3 ∗ ptsToUninit (sp + 0x0b0#64) 0x0d0 ∗ ptsToUninit (sp + 0x1d0#64) 0x260 ∗
              ptsTo (sp + 0x4410#64) .full (packHalfwordsLE hws0) ∗ ptsTo (sp + 0x4630#64) .full (packHalfwordsLE hws1) ∗
              ptsTo (sp + 0x4850#64) .full (packHalfwordsLE hws2) ∗
              ptsTo (sp + 0x7190#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw0))) ∗
              ptsTo (sp + 0x7198#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw1))) ∗
              ptsTo (sp + 0x71a0#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw2))) ∗ ptsToUninit (sp + 0x2730#64) 0x5e8 ∗ Q)
          exact hrefill _ _ _ _ hws0 hws1 hws2 (Or.inr (Or.inr hc2_lt)) hcl0 hcl1 hcl2
        · have hc2_eq := clamp_eq256_of_not_blo hraw2_le hbr_cl2; fast_ntt768_nolatch to 0x54
          sym_branch hbr_cl1 <;> repeat rw [readReg64_gpr9] at hbr_cl1
          · have hc1_eq := clamp_eq256_of_bhs hraw1_le hbr_cl1
            refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_cl
            rw [shift_end pl 377 0x22b0 0x68 0x2318 clampInitBytes rfl]
            kp_focus_with_ctx sp []; intro R_tl hR_tl; grab_regs_own rbTail
            refine reaches_of_entails
              (step_kp_clamp_c0_tail (Q := R_tl) rbTail hraw0_le rfl (fun pst' hc0_eq => ?_) (fun pst' hc0_lt => ?_))
              (by kp_perm_fast)
            · subst hR_tl; rw [hc0_eq] at hcl0 ⊢; rw [hc1_eq] at hcl1 ⊢; rw [hc2_eq] at hcl2 ⊢
              sponge_norm_uninit_lits; kp_free_range sp 0x1d0 0x8d0
              exact Reaches.mono_pre (by kp_perm_fast)
                (hdone { rbTail with pstate := pst' } hws0 hws1 hws2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcl0 hcl1 hcl2)
            · subst hR_tl; dsimp +zetaDelta only []
              kp_match_exit sp kpRefillStack (fun rbE =>
                FromSeedLoadedCtx pl ∗ regsOwn (kpRefillRegs rbE pl sp c sA3 sB3 sC3) ∗ kpConstLowSlots sp ∗ kpConstHighSlots sp rho ∗
                  kpRefillStack sp sA3 sB3 sC3 ∗ ptsToUninit (sp + 0x0b0#64) 0x0d0 ∗ ptsToUninit (sp + 0x1d0#64) 0x260 ∗
                  ptsTo (sp + 0x4410#64) .full (packHalfwordsLE hws0) ∗ ptsTo (sp + 0x4630#64) .full (packHalfwordsLE hws1) ∗
                  ptsTo (sp + 0x4850#64) .full (packHalfwordsLE hws2) ∗
                  ptsTo (sp + 0x7190#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw0))) ∗
                  ptsTo (sp + 0x7198#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw1))) ∗
                  ptsTo (sp + 0x71a0#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw2))) ∗ ptsToUninit (sp + 0x2730#64) 0x5e8 ∗ Q)
              exact hrefill _ _ _ _ hws0 hws1 hws2 (Or.inl hc0_lt) hcl0 hcl1 hcl2
          · have hc1_lt := clamp_lt256_of_not_bhs hraw1_le hbr_cl1; sym_step
            refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_cl
            rw [shift_end pl 377 0x22b0 0x70 0x2320 clampInitBytes rfl]
            kp_match_exit sp kpRefillStack (fun rbE =>
              FromSeedLoadedCtx pl ∗ regsOwn (kpRefillRegs rbE pl sp c sA3 sB3 sC3) ∗ kpConstLowSlots sp ∗ kpConstHighSlots sp rho ∗
                kpRefillStack sp sA3 sB3 sC3 ∗ ptsToUninit (sp + 0x0b0#64) 0x0d0 ∗ ptsToUninit (sp + 0x1d0#64) 0x260 ∗
                ptsTo (sp + 0x4410#64) .full (packHalfwordsLE hws0) ∗ ptsTo (sp + 0x4630#64) .full (packHalfwordsLE hws1) ∗
                ptsTo (sp + 0x4850#64) .full (packHalfwordsLE hws2) ∗
                ptsTo (sp + 0x7190#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw0))) ∗
                ptsTo (sp + 0x7198#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw1))) ∗
                ptsTo (sp + 0x71a0#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw2))) ∗ ptsToUninit (sp + 0x2730#64) 0x5e8 ∗ Q)
            exact hrefill _ _ _ _ hws0 hws1 hws2 (Or.inr (Or.inl hc1_lt)) hcl0 hcl1 hcl2
      · exfalso; change (3#64 == 3#64) = false at hbr_r3; exact absurd hbr_r3 (by decide)

abbrev KpRefillPre (pl : LinkPlacement) (rbRef : MachineRegs) (sp : BitVec 64) (c extra c0 c1 c2 : Nat)
    (rho : List (BitVec 8)) (hws0 hws1 hws2 : List (BitVec 16)) (Q : SepProp) : SepProp :=
  let sA := keccakPermuteN (extra + 2) (sAbs rho c 0); let sB := keccakPermuteN (extra + 2) (sAbs rho c 1); let sC := keccakPermuteN (extra + 2) (sAbs rho c 2)
  FromSeedLoadedCtx pl ∗ regsOwn (kpRefillRegs rbRef pl sp c sA sB sC) ∗ kpConstLowSlots sp ∗ kpConstHighSlots sp rho ∗
    kpRefillStack sp sA sB sC ∗ ptsToUninit (sp + 0x0b0#64) 0x0d0 ∗ ptsToUninit (sp + 0x1d0#64) 0x260 ∗
    ptsTo (sp + 0x4410#64) .full (packHalfwordsLE hws0) ∗ ptsTo (sp + 0x4630#64) .full (packHalfwordsLE hws1) ∗
    ptsTo (sp + 0x4850#64) .full (packHalfwordsLE hws2) ∗ ptsTo (sp + 0x7190#64) .full (leBytes64 (BitVec.ofNat 64 c0)) ∗
    ptsTo (sp + 0x7198#64) .full (leBytes64 (BitVec.ofNat 64 c1)) ∗ ptsTo (sp + 0x71a0#64) .full (leBytes64 (BitVec.ofNat 64 c2)) ∗
    ptsToUninit (sp + 0x2730#64) 0x5e8 ∗ ptsToUninit (sp + 0x6cf0#64) 0x1f8 ∗ Q

abbrev KpColDoneCont (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (sp : BitVec 64)
    (c : Nat) (rho : List (BitVec 8)) (Q : SepProp) (post : BitVec 64 → SepProp) : Prop :=
  ∀ (rbDone : MachineRegs) (extraDone : Nat) (hws0' hws1' hws2' : List (BitVec 16)),
    rbDone.sp = sp → rbDone.x1 = BitVec.ofNat 64 (c + 1) → rbDone.x19 = (sp + 0x6cf0#64) + 11#64 →
    rbDone.x20 = sp + 0x6df8#64 → rbDone.x21 = sp + 0x7190#64 → rbDone.x22 = BitVec.ofNat 64 c →
    rbDone.x23 = 544#64 → rbDone.x24 = sp + 0x4410#64 → rbDone.x25 = 256#64 → rbDone.x26 = sp + 0x2110#64 →
    rbDone.x27 = sp + 0x6cf0#64 → rbDone.x28 = pl.atomAddr keccakRcAtom.id → rbDone.x29 = sp + 0x7550#64 →
    RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 0#8]) (extraDone + 3))) 256 hws0' →
    RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 1#8]) (extraDone + 3))) 256 hws1' →
    RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 2#8]) (extraDone + 3))) 256 hws2' →
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x3068#64)
      (FromSeedLoadedCtx pl ∗ regsOwn rbDone ∗ kpConstLowSlots sp ∗ kpConstHighSlots sp rho ∗
        ptsToUninit (sp + 0x0b0#64) 0x0d0 ∗ ptsToUninit (sp + 0x1d0#64) 0x700 ∗
        ptsTo (sp + 0x4410#64) .full (packHalfwordsLE hws0') ∗ ptsTo (sp + 0x4630#64) .full (packHalfwordsLE hws1') ∗
        ptsTo (sp + 0x4850#64) .full (packHalfwordsLE hws2') ∗ ptsTo (sp + 0x7190#64) .full (leBytes64 256#64) ∗
        ptsTo (sp + 0x7198#64) .full (leBytes64 256#64) ∗ ptsTo (sp + 0x71a0#64) .full (leBytes64 256#64) ∗
        ptsToUninit (sp + 0x2730#64) 0x5e8 ∗ ptsToUninit (sp + 0x6cf0#64) 0x1f8 ∗ Q) post

/-! ## 3. Single Refill Iteration & Cut (`step_kp_refill_cut`, `+0x2320 -> +0x3068 ∨ +0x2320`) -/

set_option maxHeartbeats 800000 in
attribute [local irreducible] dualLane keccakF1600 sAbs keccakPermuteN in
theorem step_kp_refill_cut {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rbRef : MachineRegs) {sp : BitVec 64} {c extra c0 c1 c2 : Nat}
    {rho : List (BitVec 8)} {hws0 hws1 hws2 : List (BitVec 16)}
    {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hcl0_in : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 0#8]) (extra + 3))) c0 hws0)
    (hcl1_in : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 1#8]) (extra + 3))) c1 hws1)
    (hcl2_in : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 2#8]) (extra + 3))) c2 hws2)
    (hcut : ∀ P_mid : SepProp,
      (∀ (post' : BitVec 64 → SepProp), KpColDoneCont onExit pl sp c rho Q post' →
        (∀ (rbNext : MachineRegs) (c0' c1' c2' : Nat) (hws0' hws1' hws2' : List (BitVec 16)),
          (c0' < 256 ∨ c1' < 256 ∨ c2' < 256) →
          RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 0#8]) (extra + 4))) c0' hws0' →
          RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 1#8]) (extra + 4))) c1' hws1' →
          RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 2#8]) (extra + 4))) c2' hws2' →
          Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x2320#64)
            (KpRefillPre pl rbNext sp c (extra + 1) c0' c1' c2' rho hws0' hws1' hws2' Q) post') →
        Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x237c#64) P_mid post') →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x237c#64) P_mid post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x2320#64)
      (KpRefillPre pl rbRef sp c extra c0 c1 c2 rho hws0 hws1 hws2 Q) post := by
  dsimp only [KpRefillPre]
  dsimp only [kpRefillRegs, kpRefillStack]
  keccak_open_scratches; keccak_open_scratches
  kp_with_sub (ctx_keccakRc pl); kp_with_sub (ctx_genKp pl)
  kp_with_sub (cal_glue6 pl)
  rw [show pl.atomAddr generateKeypairAtom.id + 0x2320#64 =
    (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x2320#64)).atomAddr (subAtom 378 glue6Bytes).id from rfl]
  kp_focus_offs_ext sp [0x430, 0x450, 0x4b0, 0x4c0, 0x5a0, 0x5f0, 0x600, 0x620, 0x6c0, 0x6e0, 0x710, 0x7a0, 0x840, 0x880, 0x8c0]
  intro R_g6 hR_g6; fast_ntt768_nolatch to 0x5c
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; sponge_unfocus hR_g6
  rw [shift_end pl 378 0x2320 0x5c 0x237c glue6Bytes rfl]
  refine hcut _ fun post' hdone hnext => ?_
  kp_prep_fast kp6EntryStack (fun rbS =>
    CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded keccakRcAtom pl ∗
    regsOwn (kp6Regs rbS rbS sp (pl.atomAddr keccakRcAtom.id) 0#64
      (keccakPermuteN (extra + 2) (sAbs rho c 0)) (keccakPermuteN (extra + 2) (sAbs rho c 1))) ∗
    kp6EntryStack sp (keccakPermuteN (extra + 2) (sAbs rho c 0)) (keccakPermuteN (extra + 2) (sAbs rho c 1)))
  rotate_right 1
  · refine step_kp6_loop _ _ _ _ hsp fun rbS6 => ?_
    rcases rbS6 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩
    dsimp only [kp6Regs, kp6ExitStack]; keccak_open_scratches
    kp_with_sub (cal_glue7a pl)
    rw [show pl.atomAddr generateKeypairAtom.id + 0x2698#64 =
      (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x2698#64)).atomAddr (subAtom 379 glue7aBytes).id from rfl]
    kp_focus_offs_ext sp [0x440, 0x450, 0x460, 0x470, 0x480, 0x490, 0x4a0, 0x4c0, 0x4d0, 0x4e0, 0x580, 0x590, 0x5b0, 0x5f0, 0x620, 0x680, 0x690, 0x6a0, 0x6e0, 0x6f0, 0x720, 0x740, 0x760, 0x780, 0x7b0, 0x7c0, 0x7d0, 0x7e0, 0x7f0, 0x830, 0x840, 0x850, 0x870, 0x880, 0x890, 0x8c0]
    intro R_g7a hR_g7a; fast_ntt768_nolatch to 0xb4
    refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; sponge_unfocus hR_g7a
    rw [shift_end pl 379 0x2698 0xb4 0x274c glue7aBytes rfl]
    kp_with_sub (cal_glue7b pl)
    rw [show pl.atomAddr generateKeypairAtom.id + 0x274c#64 =
      (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x274c#64)).atomAddr (subAtom 380 glue7bBytes).id from rfl]
    kp_focus_offs_ext sp [0x430, 0x4b0, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x5a0, 0x5c0, 0x5d0, 0x5e0, 0x600, 0x610, 0x630, 0x640, 0x650, 0x660, 0x670, 0x6b0, 0x6c0, 0x6d0, 0x700, 0x710, 0x750, 0x770, 0x790, 0x7a0, 0x800, 0x810, 0x820]
    intro R_g7b hR_g7b; fast_ntt768_nolatch to 0xb8
    refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; sponge_unfocus hR_g7b
    rw [shift_end pl 380 0x274c 0xb8 0x2804 glue7bBytes rfl]
    kp_prep_fast kp7EntryStack (fun rbS =>
      CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded keccakRcAtom pl ∗
      regsOwn (kp7Regs rbS rbS sp (pl.atomAddr keccakRcAtom.id) 0#64
        (keccakPermuteN (extra + 2) (sAbs rho c 2)) (keccakPermuteN (extra + 2) (sAbs rho c 2))) ∗
      kp7EntryStack sp (keccakPermuteN (extra + 2) (sAbs rho c 2)) (keccakPermuteN (extra + 2) (sAbs rho c 2)))
    rotate_right 1
    · refine step_kp7_loop _ _ _ _ hsp fun rbS7 => ?_
      rcases rbS7 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩
      dsimp only [kp7Regs, kp7ExitStack]
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      keccak_open_scratches; kp_split_uninit_6cf0 sp
      kp_with_sub (cal_uref pl)
      rw [show pl.atomAddr generateKeypairAtom.id + 0x2b28#64 =
        (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x2b28#64)).atomAddr (subAtom 381 uRefBytes).id from rfl]
      kp_focus_offs_ext sp [0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x630, 0x640, 0x650, 0x660, 0x670, 0x680, 0x690, 0x6b0, 0x700, 0x740, 0x860, 0x8b0, 0x6cf0, 0x6d00, 0x6d10, 0x6d20, 0x6d30, 0x6d40, 0x6d50, 0x6d60, 0x6d70, 0x6d80, 0x6d90, 0x6d98, 0x6da8, 0x6db8, 0x6dc8, 0x6dd8, 0x6de8, 0x6df8, 0x6e18, 0x6e38, 0x6e40, 0x6e50, 0x6e60, 0x6e70, 0x6e80, 0x6e90, 0x6ea0, 0x6eb0, 0x6ec0, 0x6ed0, 0x6ee0]
      intro R_ur hR_ur; fast_ntt768_nolatch to 0x140; sym_step
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; sponge_unfocus hR_ur
      rw [shift_end pl 381 0x2b28 0x154 0x2c7c uRefBytes rfl]
      sponge_norm_rate_stores_arr sp 0x6cf0 0x6ee8
      sponge_fold_rate168_arr sp 0x6cf0 (keccakF1600 (keccakPermuteN (extra + 2) (sAbs rho c 0)))
      sponge_fold_rate168_arr sp 0x6d98 (keccakF1600 (keccakPermuteN (extra + 2) (sAbs rho c 1)))
      sponge_fold_rate168_arr sp 0x6e40 (keccakF1600 (keccakPermuteN (extra + 2) (sAbs rho c 2)))
      rw [rate_eq_shake128BlockAt rho c 0 extra, rate_eq_shake128BlockAt rho c 1 extra, rate_eq_shake128BlockAt rho c 2 extra]
      kp_focus_with_ctx sp [0x4410, 0x4630, 0x4850, 0x7190, 0x7198, 0x71a0, 0x6cf0, 0x6d98, 0x6e40]
      intro R_rej hR_rej; kp_with_sub (cal_rej_ref_hdr pl)
      rw [show pl.atomAddr generateKeypairAtom.id + 0x2c7c#64 =
        (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x2c6c#64)).atomAddr (subAtom 382 rejRefHdrBytes).id + 0x10#64 by
          change _ = (pl.atomAddr generateKeypairAtom.id + 0x2c6c#64) + 0x10#64; rw [BitVec.add_assoc]; rfl]
      kp_focus_offs_ext sp [0x7190]; intro R_rr0 hR_rr0; fast_ntt768_to 0x28; sym_step
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_rr0; rw [rej_ref_go pl]
      have hc0_le271 : c0 ≤ 271 := Nat.le_trans hcl0_in.sampled_le_256 (by decide)
      have hcal_rej : FromSeedLoadedCtx pl ⊢ CodeAtomLoaded rejKpSubAtom (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x2c98#64)) :=
        (ctx_genKp pl).trans (codeAtomLoaded_rejKp_extra pl)
      kp_with_sub hcal_rej; grab_regs_own rbRej0
      refine reaches_of_entails
        (step_rej_chunks_kp_aligned (pl := shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x2c98#64))
          (dq := .full) (slotPtr := sp + 0x4410#64) (bufPtr := sp + 0x6cf0#64)
          (sampled := c0) (hws := hws0) (buf := shake128BlockAt (rho ++ [BitVec.ofNat 8 c, 0#8]) (extra + 3))
          rbRej0 6 (by dsimp only [rbRej0]) (by dsimp only [rbRej0])
          (by dsimp only [rbRej0]; bv_omega) (by dsimp only [rbRej0]; rfl) hc0_le271 (by decide) hcl0_in.1.1
          (by rw [shake128BlockAt_length]) (by rw [shake128BlockAt_length]; decide)
          fun wb0 ac0 t00 t01 t02 pst0 => ?_) (by sep_cancel; exact AtomSep.Entails.refl _)
      dsimp only [rejKpRegs, rbRej0]; repeat rw [add_eq_hadd]; repeat rw [BitVec.add_assoc]; try dsimp only [BitVec.reduceAdd]
      have hraw0_inv := rej_refill_raw_inv hcl0_in
      generalize hres0 : rejChunksFoldPure (shake128BlockAt (rho ++ [BitVec.ofNat 8 c, 0#8]) (extra + 3)) 7 c0 hws0 = res0 at hraw0_inv ⊢
      rcases res0 with ⟨raw0, hws0'⟩; dsimp only at hraw0_inv ⊢
      have hraw0_le : raw0 ≤ 271 := by rcases hraw0_inv.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
      kp_with_sub (cal_rej_ref_hdr pl); rw [rej_ref_ret pl]
      kp_focus_offs_ext sp [0x7190, 0x7198]; intro R_rr1 hR_rr1; fast_ntt768_to 0x0c; sym_branch hbr_c1
      · exfalso; change (1#64 == 3#64) = true at hbr_c1; exact absurd hbr_c1 (by decide)
      · try rw [← off_7198 sp]; fast_ntt768_to 0x28; try rw [off_7198 sp]
        sym_step; refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_rr1; rw [rej_ref_go pl]
        have hc1_le271 : c1 ≤ 271 := Nat.le_trans hcl1_in.sampled_le_256 (by decide)
        repeat rw [add_eq_hadd]; repeat rw [BitVec.add_assoc]; try dsimp only [BitVec.reduceAdd]; grab_regs_own rbRej1
        refine reaches_of_entails
          (step_rej_chunks_kp_aligned (pl := shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x2c98#64))
            (dq := .full) (slotPtr := sp + 0x4630#64) (bufPtr := sp + 0x6d98#64)
            (sampled := c1) (hws := hws1) (buf := shake128BlockAt (rho ++ [BitVec.ofNat 8 c, 1#8]) (extra + 3))
            rbRej1 6 (by dsimp only [rbRej1]) (by dsimp only [rbRej1])
            (by dsimp only [rbRej1]; bv_omega) (by dsimp only [rbRej1]; rfl) hc1_le271 (by decide) hcl1_in.1.1
            (by rw [shake128BlockAt_length]) (by rw [shake128BlockAt_length]; decide)
            fun wb1 ac1 t10 t11 t12 pst1 => ?_) (by sep_cancel; exact AtomSep.Entails.refl _)
        dsimp only [rejKpRegs, rbRej1]; repeat rw [BitVec.add_assoc]
        have hraw1_inv := rej_refill_raw_inv hcl1_in
        generalize hres1 : rejChunksFoldPure (shake128BlockAt (rho ++ [BitVec.ofNat 8 c, 1#8]) (extra + 3)) 7 c1 hws1 = res1 at hraw1_inv ⊢
        rcases res1 with ⟨raw1, hws1'⟩; dsimp only at hraw1_inv ⊢
        have hraw1_le : raw1 ≤ 271 := by rcases hraw1_inv.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
        kp_with_sub (cal_rej_ref_hdr pl); rw [rej_ref_ret pl]
        kp_focus_offs_ext sp [0x7198, 0x71a0]; intro R_rr2 hR_rr2
        try rw [← off_7198 sp]; fast_ntt768_to 0x0c; try rw [off_7198 sp]; sym_branch hbr_c2
        · exfalso; change (2#64 == 3#64) = true at hbr_c2; exact absurd hbr_c2 (by decide)
        · try rw [← off_71a0 sp]; fast_ntt768_to 0x28; try rw [off_71a0 sp]
          sym_step; refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_rr2; rw [rej_ref_go pl]
          have hc2_le271 : c2 ≤ 271 := Nat.le_trans hcl2_in.sampled_le_256 (by decide)
          repeat rw [add_eq_hadd]; repeat rw [BitVec.add_assoc]; try dsimp only [BitVec.reduceAdd]; grab_regs_own rbRej2
          refine reaches_of_entails
            (step_rej_chunks_kp_aligned (pl := shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x2c98#64))
              (dq := .full) (slotPtr := sp + 0x4850#64) (bufPtr := sp + 0x6e40#64)
              (sampled := c2) (hws := hws2) (buf := shake128BlockAt (rho ++ [BitVec.ofNat 8 c, 2#8]) (extra + 3))
              rbRej2 6 (by dsimp only [rbRej2]) (by dsimp only [rbRej2]; bv_omega)
              (by dsimp only [rbRej2]; bv_omega) (by dsimp only [rbRej2]; rfl) hc2_le271 (by decide) hcl2_in.1.1
              (by rw [shake128BlockAt_length]) (by rw [shake128BlockAt_length]; decide)
              fun wb2 ac2 t20 t21 t22 pst2 => ?_) (by sep_cancel; exact AtomSep.Entails.refl _)
          dsimp only [rejKpRegs, rbRej2]; repeat rw [BitVec.add_assoc]
          have hraw2_inv := rej_refill_raw_inv hcl2_in
          generalize hres2 : rejChunksFoldPure (shake128BlockAt (rho ++ [BitVec.ofNat 8 c, 2#8]) (extra + 3)) 7 c2 hws2 = res2 at hraw2_inv ⊢
          rcases res2 with ⟨raw2, hws2'⟩; dsimp only at hraw2_inv ⊢
          have hraw2_le : raw2 ≤ 271 := by rcases hraw2_inv.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
          kp_with_sub (cal_rej_ref_hdr pl); rw [rej_ref_ret pl]
          kp_focus_offs_ext sp [0x71a0]; intro R_rr3 hR_rr3
          try rw [← off_71a0 sp]; fast_ntt768_to 0x0c; try rw [off_71a0 sp]; sym_branch hbr_c3
          · refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_rr3; sponge_drop_rej_kp_sub; subst hR_rej
            rw [shift_end pl 382 0x2c6c 0x330 0x2f9c rejRefHdrBytes rfl]
            sponge_norm_uninit_lits; kp_free_range sp 0x6cf0 0x6ee8; rw [hx19_norm1 sp]
            have hcl0 := RejSlotRawInv.clamp hraw0_inv
            have hcl1 := RejSlotRawInv.clamp hraw1_inv
            have hcl2 := RejSlotRawInv.clamp hraw2_inv
            kp_with_sub (cal_clamp_ref pl)
            rw [show pl.atomAddr generateKeypairAtom.id + 0x2f9c#64 =
              (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x2f9c#64)).atomAddr (subAtom 383 clampRefBytes).id from rfl]
            kp_focus_offs_ext sp [0x440, 0x460, 0x470, 0x480, 0x490, 0x4a0, 0x4d0, 0x4e0, 0x610, 0x6a0, 0x6d0, 0x6f0, 0x720, 0x750, 0x760, 0x770, 0x780, 0x790, 0x7b0, 0x7c0, 0x7d0, 0x7e0, 0x800, 0x810, 0x820, 0x830, 0x850, 0x870, 0x880, 0x890, 0x8c0, 0x7190, 0x7198, 0x71a0]
            intro R_clr hR_clr
            fast_ntt768_nolatch to 0x28; repeat rw [readReg64_gpr8]; rw [csel_clampSampled hraw0_le]
            fast_ntt768_nolatch to 0x38; repeat rw [readReg64_gpr9]; rw [csel_clampSampled hraw1_le]
            fast_ntt768_nolatch to 0x68; fast_ntt768_nolatch to 0xac
            repeat rw [readReg64_gpr10]; rw [csel_clampSampled hraw2_le]
            fast_ntt768_nolatch to 0xbc
            sym_branch hbr_cl2 <;> repeat rw [readReg64_gpr10] at hbr_cl2
            · refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_clr
              rw [shift_sub pl 383 0x2f9c 0xc7c 0x2320 clampRefBytes]
              rw [keccakF1600_permuteN, keccakF1600_permuteN, keccakF1600_permuteN, show (extra + 2) + 1 = extra + 3 from rfl]
              have hc2_lt := clamp_lt256_of_blo hraw2_le hbr_cl2
              kp_match_exit sp kpRefillStack (fun rbE =>
                FromSeedLoadedCtx pl ∗ regsOwn (kpRefillRegs rbE pl sp c (keccakPermuteN (extra + 3) (sAbs rho c 0)) (keccakPermuteN (extra + 3) (sAbs rho c 1)) (keccakPermuteN (extra + 3) (sAbs rho c 2))) ∗
                  kpConstLowSlots sp ∗ kpConstHighSlots sp rho ∗ kpRefillStack sp (keccakPermuteN (extra + 3) (sAbs rho c 0)) (keccakPermuteN (extra + 3) (sAbs rho c 1)) (keccakPermuteN (extra + 3) (sAbs rho c 2)) ∗
                  ptsToUninit (sp + 0x0b0#64) 0x0d0 ∗ ptsToUninit (sp + 0x1d0#64) 0x260 ∗ ptsTo (sp + 0x4410#64) .full (packHalfwordsLE hws0') ∗ ptsTo (sp + 0x4630#64) .full (packHalfwordsLE hws1') ∗ ptsTo (sp + 0x4850#64) .full (packHalfwordsLE hws2') ∗
                  ptsTo (sp + 0x7190#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw0))) ∗ ptsTo (sp + 0x7198#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw1))) ∗ ptsTo (sp + 0x71a0#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw2))) ∗ ptsToUninit (sp + 0x2730#64) 0x5e8 ∗ ptsToUninit (sp + 0x6cf0#64) 0x1f8 ∗ Q)
              exact hnext _ _ _ _ hws0' hws1' hws2' (Or.inr (Or.inr hc2_lt)) hcl0 hcl1 hcl2
            · have hc2_eq := clamp_eq256_of_not_blo hraw2_le hbr_cl2; fast_ntt768_nolatch to 0xc4
              sym_branch hbr_cl1 <;> repeat rw [readReg64_gpr9] at hbr_cl1
              · have hc1_eq := clamp_eq256_of_bhs hraw1_le hbr_cl1
                refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_clr
                rw [shift_sub pl 383 0x2f9c 0xc84 0x2318 clampRefBytes]
                rw [keccakF1600_permuteN, keccakF1600_permuteN, keccakF1600_permuteN, show (extra + 2) + 1 = extra + 3 from rfl]
                kp_focus_with_ctx sp []; intro R_tl hR_tl; grab_regs_own rbTail
                refine reaches_of_entails
                  (step_kp_clamp_c0_tail (Q := R_tl) rbTail hraw0_le rfl (fun pst' hc0_eq => ?_) (fun pst' hc0_lt => ?_))
                  (by kp_perm_fast)
                · subst hR_tl; rw [hc0_eq] at hcl0 ⊢; rw [hc1_eq] at hcl1 ⊢; rw [hc2_eq] at hcl2 ⊢
                  sponge_norm_uninit_lits; kp_free_range sp 0x1d0 0x8d0
                  exact Reaches.mono_pre (by kp_perm_fast)
                    (hdone { rbTail with pstate := pst' } (extra + 1) hws0' hws1' hws2' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcl0 hcl1 hcl2)
                · subst hR_tl; dsimp only [rbTail]
                  kp_match_exit sp kpRefillStack (fun rbE =>
                    FromSeedLoadedCtx pl ∗ regsOwn (kpRefillRegs rbE pl sp c (keccakPermuteN (extra + 3) (sAbs rho c 0)) (keccakPermuteN (extra + 3) (sAbs rho c 1)) (keccakPermuteN (extra + 3) (sAbs rho c 2))) ∗
                      kpConstLowSlots sp ∗ kpConstHighSlots sp rho ∗ kpRefillStack sp (keccakPermuteN (extra + 3) (sAbs rho c 0)) (keccakPermuteN (extra + 3) (sAbs rho c 1)) (keccakPermuteN (extra + 3) (sAbs rho c 2)) ∗
                      ptsToUninit (sp + 0x0b0#64) 0x0d0 ∗ ptsToUninit (sp + 0x1d0#64) 0x260 ∗ ptsTo (sp + 0x4410#64) .full (packHalfwordsLE hws0') ∗ ptsTo (sp + 0x4630#64) .full (packHalfwordsLE hws1') ∗ ptsTo (sp + 0x4850#64) .full (packHalfwordsLE hws2') ∗
                      ptsTo (sp + 0x7190#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw0))) ∗ ptsTo (sp + 0x7198#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw1))) ∗ ptsTo (sp + 0x71a0#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw2))) ∗ ptsToUninit (sp + 0x2730#64) 0x5e8 ∗ ptsToUninit (sp + 0x6cf0#64) 0x1f8 ∗ Q)
                  exact hnext _ _ _ _ hws0' hws1' hws2' (Or.inl hc0_lt) hcl0 hcl1 hcl2
              · have hc1_lt := clamp_lt256_of_not_bhs hraw1_le hbr_cl1; sym_step
                refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_clr
                rw [shift_sub pl 383 0x2f9c 0xc7c 0x2320 clampRefBytes]
                rw [keccakF1600_permuteN, keccakF1600_permuteN, keccakF1600_permuteN, show (extra + 2) + 1 = extra + 3 from rfl]
                kp_match_exit sp kpRefillStack (fun rbE =>
                  FromSeedLoadedCtx pl ∗ regsOwn (kpRefillRegs rbE pl sp c (keccakPermuteN (extra + 3) (sAbs rho c 0)) (keccakPermuteN (extra + 3) (sAbs rho c 1)) (keccakPermuteN (extra + 3) (sAbs rho c 2))) ∗
                    kpConstLowSlots sp ∗ kpConstHighSlots sp rho ∗ kpRefillStack sp (keccakPermuteN (extra + 3) (sAbs rho c 0)) (keccakPermuteN (extra + 3) (sAbs rho c 1)) (keccakPermuteN (extra + 3) (sAbs rho c 2)) ∗
                    ptsToUninit (sp + 0x0b0#64) 0x0d0 ∗ ptsToUninit (sp + 0x1d0#64) 0x260 ∗ ptsTo (sp + 0x4410#64) .full (packHalfwordsLE hws0') ∗ ptsTo (sp + 0x4630#64) .full (packHalfwordsLE hws1') ∗ ptsTo (sp + 0x4850#64) .full (packHalfwordsLE hws2') ∗
                    ptsTo (sp + 0x7190#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw0))) ∗ ptsTo (sp + 0x7198#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw1))) ∗ ptsTo (sp + 0x71a0#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw2))) ∗ ptsToUninit (sp + 0x2730#64) 0x5e8 ∗ ptsToUninit (sp + 0x6cf0#64) 0x1f8 ∗ Q)
                exact hnext _ _ _ _ hws0' hws1' hws2' (Or.inr (Or.inl hc1_lt)) hcl0 hcl1 hcl2
          · exfalso; change (3#64 == 3#64) = false at hbr_c3; exact absurd hbr_c3 (by decide)
    all_goals rfl
  all_goals rfl

theorem step_kp_refill_one {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rbRef : MachineRegs) {sp : BitVec 64} {c extra c0 c1 c2 : Nat}
    {rho : List (BitVec 8)} {hws0 hws1 hws2 : List (BitVec 16)}
    {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hcl0_in : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 0#8]) (extra + 3))) c0 hws0)
    (hcl1_in : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 1#8]) (extra + 3))) c1 hws1)
    (hcl2_in : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 2#8]) (extra + 3))) c2 hws2)
    (hdone : KpColDoneCont onExit pl sp c rho Q post)
    (hnext : ∀ (rbNext : MachineRegs) (c0' c1' c2' : Nat) (hws0' hws1' hws2' : List (BitVec 16)),
      (c0' < 256 ∨ c1' < 256 ∨ c2' < 256) →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 0#8]) (extra + 4))) c0' hws0' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 1#8]) (extra + 4))) c1' hws1' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 2#8]) (extra + 4))) c2' hws2' →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x2320#64)
        (KpRefillPre pl rbNext sp c (extra + 1) c0' c1' c2' rho hws0' hws1' hws2' Q) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x2320#64)
      (KpRefillPre pl rbRef sp c extra c0 c1 c2 rho hws0 hws1 hws2 Q) post :=
  step_kp_refill_cut rbRef hsp hcl0_in hcl1_in hcl2_in fun _ hrest => hrest post hdone hnext

/-! ## 4. Bounded-Fuel Refill Induction & Full Column Step (`+0x02d0 -> +0x3068`) -/

private theorem step_kp_refill_fuel {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fuel maxWit : Nat) (rbRef : MachineRegs) {sp : BitVec 64} {c extra c0 c1 c2 : Nat}
    {rho : List (BitVec 8)} {hws0 hws1 hws2 : List (BitVec 16)}
    {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hw0 : ∃ w0 ≤ maxWit, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 0#8]) (w0 + 3))).length)
    (hw1 : ∃ w1 ≤ maxWit, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 1#8]) (w1 + 3))).length)
    (hw2 : ∃ w2 ≤ maxWit, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 2#8]) (w2 + 3))).length)
    (hfuel : maxWit + 1 - extra ≤ fuel) (hlt : c0 < 256 ∨ c1 < 256 ∨ c2 < 256)
    (hcl0 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 0#8]) (extra + 3))) c0 hws0)
    (hcl1 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 1#8]) (extra + 3))) c1 hws1)
    (hcl2 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 2#8]) (extra + 3))) c2 hws2)
    (hdone : ∀ (rbDone : MachineRegs) (extraDone : Nat) (hws0' hws1' hws2' : List (BitVec 16)),
      rbDone.sp = sp → rbDone.x1 = BitVec.ofNat 64 (c + 1) →
      rbDone.x19 = (sp + 0x6cf0#64) + 11#64 → rbDone.x20 = sp + 0x6df8#64 →
      rbDone.x21 = sp + 0x7190#64 → rbDone.x22 = BitVec.ofNat 64 c →
      rbDone.x23 = 544#64 → rbDone.x24 = sp + 0x4410#64 → rbDone.x25 = 256#64 →
      rbDone.x26 = sp + 0x2110#64 → rbDone.x27 = sp + 0x6cf0#64 →
      rbDone.x28 = pl.atomAddr keccakRcAtom.id → rbDone.x29 = sp + 0x7550#64 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 0#8]) (extraDone + 3))) 256 hws0' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 1#8]) (extraDone + 3))) 256 hws1' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 2#8]) (extraDone + 3))) 256 hws2' →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x3068#64)
        (FromSeedLoadedCtx pl ∗ regsOwn rbDone ∗ kpConstLowSlots sp ∗ kpConstHighSlots sp rho ∗
          ptsToUninit (sp + 0x0b0#64) 0x0d0 ∗ ptsToUninit (sp + 0x1d0#64) 0x700 ∗
          ptsTo (sp + 0x4410#64) .full (packHalfwordsLE hws0') ∗ ptsTo (sp + 0x4630#64) .full (packHalfwordsLE hws1') ∗
          ptsTo (sp + 0x4850#64) .full (packHalfwordsLE hws2') ∗ ptsTo (sp + 0x7190#64) .full (leBytes64 256#64) ∗
          ptsTo (sp + 0x7198#64) .full (leBytes64 256#64) ∗ ptsTo (sp + 0x71a0#64) .full (leBytes64 256#64) ∗
          ptsToUninit (sp + 0x2730#64) 0x5e8 ∗ ptsToUninit (sp + 0x6cf0#64) 0x1f8 ∗ Q) post) :
    let sA := keccakPermuteN (extra + 2) (sAbs rho c 0)
    let sB := keccakPermuteN (extra + 2) (sAbs rho c 1)
    let sC := keccakPermuteN (extra + 2) (sAbs rho c 2)
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x2320#64)
      (FromSeedLoadedCtx pl ∗ regsOwn (kpRefillRegs rbRef pl sp c sA sB sC) ∗
        kpConstLowSlots sp ∗ kpConstHighSlots sp rho ∗ kpRefillStack sp sA sB sC ∗
        ptsToUninit (sp + 0x0b0#64) 0x0d0 ∗ ptsToUninit (sp + 0x1d0#64) 0x260 ∗
        ptsTo (sp + 0x4410#64) .full (packHalfwordsLE hws0) ∗ ptsTo (sp + 0x4630#64) .full (packHalfwordsLE hws1) ∗
        ptsTo (sp + 0x4850#64) .full (packHalfwordsLE hws2) ∗
        ptsTo (sp + 0x7190#64) .full (leBytes64 (BitVec.ofNat 64 c0)) ∗
        ptsTo (sp + 0x7198#64) .full (leBytes64 (BitVec.ofNat 64 c1)) ∗
        ptsTo (sp + 0x71a0#64) .full (leBytes64 (BitVec.ofNat 64 c2)) ∗
        ptsToUninit (sp + 0x2730#64) 0x5e8 ∗ ptsToUninit (sp + 0x6cf0#64) 0x1f8 ∗ Q) post := by
  have hex_lt : extra < maxWit := by
    rcases hlt with hc0 | hc1 | hc2
    · rcases hw0 with ⟨w0, hw0_le, hw0_ge⟩; exact Nat.lt_of_lt_of_le (extra_lt_of_lt256 (hcl0.lt256_iff.mp hc0) hw0_ge) hw0_le
    · rcases hw1 with ⟨w1, hw1_le, hw1_ge⟩; exact Nat.lt_of_lt_of_le (extra_lt_of_lt256 (hcl1.lt256_iff.mp hc1) hw1_ge) hw1_le
    · rcases hw2 with ⟨w2, hw2_le, hw2_ge⟩; exact Nat.lt_of_lt_of_le (extra_lt_of_lt256 (hcl2.lt256_iff.mp hc2) hw2_ge) hw2_le
  induction fuel generalizing extra c0 c1 c2 hws0 hws1 hws2 rbRef with
  | zero => omega
  | succ f ih =>
    exact step_kp_refill_one rbRef hsp hcl0 hcl1 hcl2 hdone
      fun rbNext c0' c1' c2' hws0' hws1' hws2' hlt' hcl0' hcl1' hcl2' =>
        ih rbNext (extra := extra + 1) (by omega) hlt' hcl0' hcl1' hcl2' (by
          rcases hlt' with hc0' | hc1' | hc2'
          · rcases hw0 with ⟨w0, hw0_le, hw0_ge⟩; exact Nat.lt_of_lt_of_le (extra_lt_of_lt256 (hcl0'.lt256_iff.mp hc0') hw0_ge) hw0_le
          · rcases hw1 with ⟨w1, hw1_le, hw1_ge⟩; exact Nat.lt_of_lt_of_le (extra_lt_of_lt256 (hcl1'.lt256_iff.mp hc1') hw1_ge) hw1_le
          · rcases hw2 with ⟨w2, hw2_le, hw2_ge⟩; exact Nat.lt_of_lt_of_le (extra_lt_of_lt256 (hcl2'.lt256_iff.mp hc2') hw2_ge) hw2_le)

/-- Complete per-column sponge + initial `rej_uniform` + terminating refill loop (`+0x02d0 -> +0x3068`)
    under `Shake128MatrixTerminates rho 3`. -/
theorem step_kp_col_to_3068 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) (rbP : MachineRegs) {sp : BitVec 64} {remCap c : Nat}
    {rho : List (BitVec 8)} {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (hc : c < 3) (hrho : rho.length = 32) (hterm : Shake128MatrixTerminates rho 3)
    (hdone : ∀ (rbDone : MachineRegs) (extraDone : Nat) (hws0 hws1 hws2 : List (BitVec 16)),
      rbDone.sp = sp → rbDone.x1 = BitVec.ofNat 64 (c + 1) →
      rbDone.x19 = (sp + 0x6cf0#64) + 11#64 → rbDone.x20 = sp + 0x6df8#64 →
      rbDone.x21 = sp + 0x7190#64 → rbDone.x22 = BitVec.ofNat 64 c →
      rbDone.x23 = 544#64 → rbDone.x24 = sp + 0x4410#64 → rbDone.x25 = 256#64 →
      rbDone.x26 = sp + 0x2110#64 → rbDone.x27 = sp + 0x6cf0#64 →
      rbDone.x28 = pl.atomAddr keccakRcAtom.id → rbDone.x29 = sp + 0x7550#64 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 0#8]) (extraDone + 3))) 256 hws0 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 1#8]) (extraDone + 3))) 256 hws1 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 2#8]) (extraDone + 3))) 256 hws2 →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x3068#64)
        (FromSeedLoadedCtx pl ∗ regsOwn rbDone ∗ StackBelow sp remCap ∗
          kpConstLowSlots sp ∗ kpConstHighSlots sp rho ∗
          ptsToUninit (sp + 0x0b0#64) 0x0d0 ∗ ptsToUninit (sp + 0x1d0#64) 0x700 ∗
          ptsTo (sp + 0x4410#64) .full (packHalfwordsLE hws0) ∗ ptsTo (sp + 0x4630#64) .full (packHalfwordsLE hws1) ∗
          ptsTo (sp + 0x4850#64) .full (packHalfwordsLE hws2) ∗ ptsTo (sp + 0x7190#64) .full (leBytes64 256#64) ∗
          ptsTo (sp + 0x7198#64) .full (leBytes64 256#64) ∗ ptsTo (sp + 0x71a0#64) .full (leBytes64 256#64) ∗
          ptsToUninit (sp + 0x2730#64) 0x5e8 ∗ ptsToUninit (sp + 0x6cf0#64) 0x1f8 ∗ Q) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x02d0#64)
      (FromSeedLoadedCtx pl ∗ regsOwn (kpOuterRegs rbP pl sp (BitVec.ofNat 64 c)) ∗
        StackBelow sp remCap ∗ kpConstLowSlots sp ∗ kpConstHighSlots sp rho ∗
        ptsToUninit (sp + 0x0b0#64) 0x0d0 ∗ ptsToUninit (sp + 0x1d0#64) 0x700 ∗
        ptsToUninit (sp + 0x2730#64) 0x5e8 ∗ ptsToUninit (sp + 0x4410#64) 1632 ∗
        ptsToUninit (sp + 0x6cf0#64) 0x1f8 ∗ ptsToUninit (sp + 0x7190#64) 16 ∗
        ptsToUninit (sp + 0x71a0#64) 8 ∗ Q) post := by
  have hm2730 : ptsToUninit (sp + 0x2730#64) 0x5e8 =
      (ptsToUninit (sp + 0x2730#64) 0x518 ∗ ptsToUninit (sp + 0x2c48#64) 0x0d0) :=
    uninit_split_at sp 0x2730 0x518 0x0d0
  sep_rw [hm2730]
  refine Reaches.mono_pre (by kp_perm_fast)
    (step_kp_absorb (Rest := ptsToUninit (sp + 0x2730#64) 0x518 ∗ ptsToUninit (sp + 0x6cf0#64) 0x1f8 ∗ Q)
      hpl hsp hsp_bnd hc fun rb5 rbS5 hrb5 => ?_)
  kp_pull_fast (ptsToUninit (sp + 0x2730#64) 0x518 ∗ ptsToUninit (sp + 0x2c48#64) 0x0d0)
  rw [← hm2730]
  refine Reaches.mono_pre (by kp_perm_fast)
    (step_kp_sample_init (Q := StackBelow sp remCap ∗ ptsToUninit (sp + 0x6cf0#64) 0x1f8 ∗ Q)
      rb5 rbS5 hsp hsp_bnd hc hrho hrb5
      (fun rbDone hws0 hws1 hws2 hsp' hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hc0 hc1 hc2 =>
        Reaches.mono_pre (by kp_perm_fast)
          (hdone rbDone 0 hws0 hws1 hws2 hsp' hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hc0 hc1 hc2))
      fun rbRef c0 c1 c2 hws0 hws1 hws2 hlt hcl0 hcl1 hcl2 => ?_)
  rw [kpS3_eq_permute2 hrho c 0, kpS3_eq_permute2 hrho c 1, kpS3_eq_permute2 hrho c 2]
  rcases Shake128MatrixTerminates_seed_len32 hterm hrho hc (by decide : 0 < 3) with ⟨w0, hw0⟩
  rcases Shake128MatrixTerminates_seed_len32 hterm hrho hc (by decide : 1 < 3) with ⟨w1, hw1⟩
  rcases Shake128MatrixTerminates_seed_len32 hterm hrho hc (by decide : 2 < 3) with ⟨w2, hw2⟩
  let maxWit := max w0 (max w1 w2)
  exact Reaches.mono_pre (by kp_perm_fast)
    (step_kp_refill_fuel (Q := StackBelow sp remCap ∗ Q) (maxWit + 1) maxWit rbRef hsp
      ⟨w0, by omega, hw0⟩ ⟨w1, by omega, hw1⟩ ⟨w2, by omega, hw2⟩
      (by omega) hlt hcl0 hcl1 hcl2 fun rbDone extraDone hws0' hws1' hws2'
        hsp' hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hc0' hc1' hc2' =>
      Reaches.mono_pre (by kp_perm_fast)
        (hdone rbDone extraDone hws0' hws1' hws2' hsp' hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hc0' hc1' hc2'))

end

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttExtra
