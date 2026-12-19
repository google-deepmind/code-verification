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
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleInit -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleSponge
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDec
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleInit
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleUnpack
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep

/-!
# `SampleNTT` Extra-Block Refill Loop `E1#6..7` & Termination (`Encaps1SampleRefill`)

Proves one refill iteration (`+0x2580 -> +0x026c ∨ +0x2580`), bounded-fuel termination under
`Shake128MatrixTerminates seed 3`, and the complete per-row sponge+init+refill step
`step_sample_row_to_026c` (`+0x0504 -> +0x026c`) (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleRefill

open LibsignalBinary.Proofs.Crypto.MlKem.AutoSampleRateMeta (step_rej_chunks_ed_aligned)

open Arm64 (leBytes64 PState)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  MachineRegs SepProp Entails Reaches StackBelow regsOwn ptsTo ptsToUninit ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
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
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak (
  e16Regs e16EntryStack e16ExitStack step_e16_loop
  e17Regs e17EntryStack e17ExitStack step_e17_loop
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDec (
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

private theorem parent_len_ser : encapsulate1SerializedAtom.bytes.length = 31732 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl

private theorem e1r_fast_word32_eq {xs : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off xs) = w) :
    AsmCore.word32OfBytesLE xs off = w := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]; exact h

private theorem e1r_fast_len_eq {xs : List (BitVec 8)} {n : Nat}
    (h : AtomSep.Process.fastLenBytes xs = n) :
    xs.length = n := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; exact h

private meta def e1rEvalNatFast? (e : Lean.Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  match ec with
  | .lit (.natVal n) => some n
  | _ =>
    if ec.isAppOfArity ``OfNat.ofNat 3 then
      match (ec.getArg! 1).cleanupAnnotations with
      | .lit (.natVal n) => some n
      | _ => none
    else none

private meta def e1rEvalBv32Fast? (e : Lean.Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``BitVec.ofNat 2 then
    if e1rEvalNatFast? (ec.getArg! 0) == some 32 then e1rEvalNatFast? (ec.getArg! 1) else none
  else if ec.isAppOfArity ``OfNat.ofNat 3 then e1rEvalNatFast? (ec.getArg! 1)
  else none

private meta partial def e1rRewriteFastStepProof (e : Lean.Expr) :
    Lean.MonadCacheT Lean.ExprStructEq Lean.Expr Lean.MetaM Lean.Expr :=
  Lean.checkCache (⟨e⟩ : Lean.ExprStructEq) fun _ => do
    if e.isAppOfArity ``id 2 then
      let ty := (e.getArg! 0).cleanupAnnotations
      if let some (eqTy, lhs, rhs) := ty.eq? then
        let lhsC := lhs.cleanupAnnotations
        if lhsC.isAppOfArity ``Arm64.decode 1 then
          let wArg := lhsC.getArg! 0
          if let some wNat := e1rEvalBv32Fast? wArg then
            let rhsC := rhs.cleanupAnnotations
            if rhsC.isAppOfArity ``Option.some 2 then
              if let some prf ← LibsignalBinary.Proofs.Crypto.MlKem.SimdStep.mkFastDecodeProofCore?
                  wNat.toUInt32 wArg (rhsC.getArg! 1) then
                return prf
        else if lhsC.isAppOfArity ``AsmCore.word32OfBytesLE 2 then
          let bsExpr := lhsC.getArg! 0; let offExpr := lhsC.getArg! 1
          if !bsExpr.hasLooseBVars && !bsExpr.hasFVar && !offExpr.hasLooseBVars && !rhs.hasLooseBVars &&
             (e1rEvalNatFast? offExpr).isSome then
            let bv32Ty := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 32)
            let hFast ← Lean.Meta.mkExpectedTypeHint
              (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) bv32Ty rhs)
              (← Lean.Meta.mkEq (Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.headWord4)
                (Lean.mkApp2 (Lean.mkConst ``AtomSep.Process.fastDropBytes) offExpr bsExpr)) rhs)
            return Lean.mkAppN (Lean.mkConst ``e1r_fast_word32_eq) #[bsExpr, offExpr, rhs, hFast]
        else if eqTy.cleanupAnnotations.isConstOf ``Nat && lhsC.isAppOfArity ``List.length 2 then
          let elemTy := (lhsC.getArg! 0).cleanupAnnotations
          let bsExpr := lhsC.getArg! 1
          if elemTy.isAppOfArity ``BitVec 1 && e1rEvalNatFast? (elemTy.getArg! 0) == some 8 &&
             !bsExpr.hasLooseBVars && !bsExpr.hasFVar && !rhs.hasLooseBVars then
            if let some nVal := e1rEvalNatFast? rhs then
              if nVal > 16 then
                let hFast ← Lean.Meta.mkExpectedTypeHint
                  (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) rhs)
                  (← Lean.Meta.mkEq (Lean.mkApp (Lean.mkConst ``AtomSep.Process.fastLenBytes) bsExpr) rhs)
                return Lean.mkAppN (Lean.mkConst ``e1r_fast_len_eq) #[bsExpr, rhs, hFast]
    match e with
    | .app f a => return e.updateApp! (← e1rRewriteFastStepProof f) (← e1rRewriteFastStepProof a)
    | .lam _ t b _ => return e.updateLambdaE! t (← e1rRewriteFastStepProof b)
    | .letE _ t v b _ => return e.updateLetE! t (← e1rRewriteFastStepProof v) (← e1rRewriteFastStepProof b)
    | .mdata _ b => return e.updateMData! (← e1rRewriteFastStepProof b)
    | _ => return e

local syntax (name := e1rFastNttTac) "e1r_fast_ntt768_to " num : tactic
local syntax (name := e1rFastNttNoLatchTac) "e1r_fast_ntt768_nl_to " num : tactic

@[local tactic e1rFastNttTac]
private meta def elabE1rFastNtt : Lean.Elab.Tactic.Tactic
  | `(tactic| e1r_fast_ntt768_to $stopStx:num) => Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let mSeg ← g.withContext do Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
    let gRem ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.ntt768ChunkStepsCore
      mSeg.mvarId! (chunkSize := 64) (stopOff? := some stopStx.getNat) (latchMode := .auto)
    g.withContext do
      g.assign (← (e1rRewriteFastStepProof (← Lean.instantiateMVars mSeg)).run)
    Lean.Elab.Tactic.replaceMainGoal [gRem]
  | _ => Lean.Elab.throwUnsupportedSyntax

@[local tactic e1rFastNttNoLatchTac]
private meta def elabE1rFastNttNl : Lean.Elab.Tactic.Tactic
  | `(tactic| e1r_fast_ntt768_nl_to $stopStx:num) => Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let mSeg ← g.withContext do Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
    let gRem ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.ntt768ChunkStepsCore
      mSeg.mvarId! (chunkSize := 64) (stopOff? := some stopStx.getNat) (latchMode := .never)
    g.withContext do
      g.assign (← (e1rRewriteFastStepProof (← Lean.instantiateMVars mSeg)).run)
    Lean.Elab.Tactic.replaceMainGoal [gRem]
  | _ => Lean.Elab.throwUnsupportedSyntax

private noncomputable def checkSlicesE1Ref (xs : List (BitVec 8)) (pos : Nat) :
    List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, target) :: rest =>
    let xs' := AtomSep.Process.fastDropBytes (start - pos) xs
    (AtomSep.Process.fastMatchBytes target xs').isSome && checkSlicesE1Ref xs' start rest

private def SlicesMatchE1Ref (orig : List (BitVec 8)) : List (Nat × List (BitVec 8)) → Prop
  | [] => True
  | (start, target) :: rest =>
    target = (orig.drop start).take target.length ∧ SlicesMatchE1Ref orig rest

private def slicesSortedE1Ref (pos : Nat) : List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, _) :: rest => decide (pos ≤ start) && slicesSortedE1Ref start rest

private theorem checkSlicesE1Ref_sound :
    ∀ (orig : List (BitVec 8)) (pos : Nat) (slices : List (Nat × List (BitVec 8))),
      slicesSortedE1Ref pos slices = true →
      checkSlicesE1Ref (orig.drop pos) pos slices = true →
      SlicesMatchE1Ref orig slices
  | _, _, [], _, _ => trivial
  | orig, pos, (start, target) :: rest, hsort, hchk => by
    simp only [slicesSortedE1Ref, Bool.and_eq_true, decide_eq_true_eq] at hsort
    simp only [checkSlicesE1Ref, Bool.and_eq_true] at hchk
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
    · exact checkSlicesE1Ref_sound orig start rest hsort.2 (hdrop ▸ hchk.2)

private theorem slice_eq_of_len_e1ref {orig target : List (BitVec 8)} {start len : Nat}
    (hm : target = (orig.drop start).take target.length)
    (hl : AtomSep.Process.fastLenBytes target = len := by rfl) :
    target = (orig.drop start).take len := by
  rw [AtomSep.Process.fastLenBytes_eq_length] at hl; exact hl ▸ hm

private theorem refill_norel_win :
    encapsulate1SerializedAtom.relocs.all (fun r => decide (r.offset < 0x2580 ∨ 0x3280 ≤ r.offset)) = true := by
  decide

private theorem refill_norel {start len : Nat}
    (hge : 0x2580 ≤ start := by decide) (hle : start + len ≤ 0x3280 := by decide) :
    encapsulate1SerializedAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by
  have hwin := List.all_eq_true.mp refill_norel_win
  rw [List.all_eq_true]
  intro r hr
  have h := of_decide_eq_true (hwin r hr)
  exact decide_eq_true (by omega)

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

set_option maxRecDepth 8000 in
private theorem e1ref_all_slices : SlicesMatchE1Ref encapsulate1SerializedAtom.bytes
    [(0x2580, b6Bytes), (0x2904, b7aBytes), (0x29c0, b7bBytes),
     (0x2d78, uRefBytes), (0x2e84, rejRefHdrBytes), (0x31b8, clampRefBytes)] :=
  checkSlicesE1Ref_sound encapsulate1SerializedAtom.bytes 0 _ (by decide) rfl

private theorem cal_b6 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 258 b6Bytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 258) (start := 0x2580) (len := 0x60) (slice_eq_of_len_e1ref e1ref_all_slices.1) (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) refill_norel)
private theorem cal_b7a (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 259 b7aBytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2904#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 259) (start := 0x2904) (len := 0xbc) (slice_eq_of_len_e1ref e1ref_all_slices.2.1) (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) refill_norel)
private theorem cal_b7b (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 260 b7bBytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x29c0#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 260) (start := 0x29c0) (len := 0xb4) (slice_eq_of_len_e1ref e1ref_all_slices.2.2.1) (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) refill_norel)
private theorem cal_uref (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 261 uRefBytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2d78#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 261) (start := 0x2d78) (len := 0x10c) (slice_eq_of_len_e1ref e1ref_all_slices.2.2.2.1) (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) refill_norel)
private theorem cal_rej_ref_hdr (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 262 rejRefHdrBytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 262) (start := 0x2e84) (len := 0x30) (slice_eq_of_len_e1ref e1ref_all_slices.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) refill_norel)
private theorem cal_clamp_ref (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 263 clampRefBytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x31b8#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 263) (start := 0x31b8) (len := 0xc8) (slice_eq_of_len_e1ref e1ref_all_slices.2.2.2.2.2.1) (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) refill_norel)

private theorem rate_eq_shake128BlockAt (seed : List (BitVec 8)) (r c extra : Nat) :
    keccakExtractRate 21 (keccakF1600 (keccakPermuteN (extra + 2) (sAbs seed r c))) =
      shake128BlockAt (seed ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 c]) (extra + 3) := by
  rw [keccakF1600_permuteN]; rfl

private theorem rej_refill_raw_inv {seed : List (BitVec 8)} {extra c_in : Nat} {hws : List (BitVec 16)}
    (hcl : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks seed (extra + 3))) c_in hws) :
    RejSlotRawInv (parseRej12Candidates (shake128FirstBlocks seed (extra + 4)))
      (rejChunksFoldPure (shake128BlockAt seed (extra + 3)) 7 c_in hws).1
      (rejChunksFoldPure (shake128BlockAt seed (extra + 3)) 7 c_in hws).2 := by
  have hst := RejSlotRawInv.step_chunks hcl.1 (shake128BlockAt seed (extra + 3)) 7 (by rw [shake128BlockAt_length])
  rw [List.take_of_length_le (by rw [shake128BlockAt_length]), ← parseRej12Candidates_shake128FirstBlocks_succ] at hst; exact hst

/-! ## 2. Single Refill Iteration & Cut (`step_sample_refill_cut`, `+0x2580 -> +0x026c ∨ +0x2580`) -/

private theorem e1_rej_go (pl : LinkPlacement) : (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64)).atomAddr (subAtom 262 rejRefHdrBytes).id + 0x40#64 = (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64)).atomAddr rejEncDecSubAtom.id + 0x10#64 := by
  change (pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64) + 0x40#64 = (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64) + 0x10#64; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
private theorem e1_rej_ret (pl : LinkPlacement) : (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64)).atomAddr rejEncDecSubAtom.id - 0x2c#64 = (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64)).atomAddr (subAtom 262 rejRefHdrBytes).id + 0x4#64 := by
  change (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64) - 0x2c#64 = (pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64) + 0x4#64; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]; rfl
private theorem off_30c8 (sp : BitVec 64) : (sp + 0x30c0#64) + (1#64 <<< 3) = sp + 0x30c8#64 := by change (sp + 0x30c0#64) + 8#64 = _; rw [BitVec.add_assoc]; rfl
private theorem off_30d0 (sp : BitVec 64) : (sp + 0x30c0#64) + (2#64 <<< 3) = sp + 0x30d0#64 := by change (sp + 0x30c0#64) + 16#64 = _; rw [BitVec.add_assoc]; rfl
private theorem e1_end (pl : LinkPlacement) (idx s l t : Nat) (bs : List (BitVec 8)) (h : BitVec.ofNat 64 s + BitVec.ofNat 64 l = BitVec.ofNat 64 t := by decide) :
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 s)).atomAddr (subAtom idx bs).id + BitVec.ofNat 64 l = pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 t := by
  change (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 s) + BitVec.ofNat 64 l = _; rw [BitVec.add_assoc, h]
private theorem e1_sub (pl : LinkPlacement) (idx s d t : Nat) (bs : List (BitVec 8)) (h : BitVec.ofNat 64 s - BitVec.ofNat 64 d = BitVec.ofNat 64 t := by decide) :
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 s)).atomAddr (subAtom idx bs).id - BitVec.ofNat 64 d = pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 t := by
  change (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 s) - BitVec.ofNat 64 d = _; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, h]

abbrev E1RefillPre (pl : LinkPlacement) (rbRef : MachineRegs) (sp : BitVec 64) (capSub r extra c0 c1 c2 : Nat)
    (seed : List (BitVec 8)) (hws0 hws1 hws2 : List (BitVec 16)) (Q : SepProp) : SepProp :=
  let sA := keccakPermuteN (extra + 2) (sAbs seed r 0); let sB := keccakPermuteN (extra + 2) (sAbs seed r 1); let sC := keccakPermuteN (extra + 2) (sAbs seed r 2)
  Encaps1LoadedCtx pl ∗ regsOwn (sampleRefillRegs rbRef pl sp r sA sB sC) ∗ StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗
    sampleRefillStack2 sp sA sB sC ∗ ptsToUninit (sp + 0x1a0#64) 0x250 ∗ ptsToUninit (sp + 0x4b0#64) 0x30 ∗ ptsToUninit (sp + 0x6e0#64) 0x10 ∗
    ptsToUninit (sp + 0x700#64) 0x10 ∗ ptsToUninit (sp + 0x8b0#64) 0x820 ∗ ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE hws0) ∗
    ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE hws1) ∗ ptsTo (sp + 0x1510#64) .full (packHalfwordsLE hws2) ∗ ptsToUninit (sp + 0x1730#64) 0x360 ∗
    ptsTo (sp + 0x30c0#64) .full (leBytes64 (BitVec.ofNat 64 c0)) ∗ ptsTo (sp + 0x30c8#64) .full (leBytes64 (BitVec.ofNat 64 c1)) ∗
    ptsTo (sp + 0x30d0#64) .full (leBytes64 (BitVec.ofNat 64 c2)) ∗ ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗ Q

abbrev E1RowDoneCont (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (sp : BitVec 64)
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
set_option maxRecDepth 262144 in
attribute [local irreducible] dualLane keccakF1600 sAbs keccakPermuteN in
theorem step_sample_refill_cut {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
  sponge_with_sub (ctx_rc pl); sponge_with_sub (ctx_ser pl); sponge_with_sub (cal_b6 pl)
  rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64 = (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64)).atomAddr (subAtom 258 b6Bytes).id from rfl]
  sponge_focus_offs_ext sp [0x3f0, 0x460, 0x470, 0x480, 0x4a0, 0x670, 0x680, 0x720, 0x740, 0x7c0, 0x7f0, 0x800, 0x850, 0x890]
  intro R_b6 hR_b6; e1r_fast_ntt768_to 0x60
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; sponge_unfocus hR_b6
  rw [e1_end pl 258 0x2580 0x60 0x25e0 b6Bytes]; refine hcut _ fun post' hdone hnext => ?_
  sponge_step_loop step_e16_loop e16Regs e16EntryStack pl sp (keccakPermuteN (extra + 2) (sAbs seed r 0)) (keccakPermuteN (extra + 2) (sAbs seed r 1)) hsp
  · intro rbS6; dsimp only [e16Regs, e16ExitStack]; keccak_open_scratches; sponge_with_sub (cal_b7a pl)
    rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x2904#64 = (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2904#64)).atomAddr (subAtom 259 b7aBytes).id from rfl]
    sponge_focus_offs_ext sp [0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x480, 0x490, 0x4a0, 0x560, 0x570, 0x580, 0x5b0, 0x650, 0x690, 0x6a0, 0x6d0, 0x6f0, 0x710, 0x720, 0x730, 0x750, 0x760, 0x770, 0x780, 0x7a0, 0x7b0, 0x7c0, 0x7d0, 0x7e0, 0x7f0, 0x800, 0x840, 0x850, 0x860, 0x870, 0x890]
    intro R_b7a hR_b7a; e1r_fast_ntt768_to 0xbc; refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; sponge_unfocus hR_b7a
    rw [e1_end pl 259 0x2904 0xbc 0x29c0 b7aBytes]; sponge_with_sub (cal_b7b pl)
    rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x29c0#64 = (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x29c0#64)).atomAddr (subAtom 260 b7bBytes).id from rfl]
    sponge_focus_offs_ext sp [0x3f0, 0x470, 0x4e0, 0x4f0, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x590, 0x5a0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x660, 0x670, 0x680, 0x6b0, 0x6c0, 0x740, 0x790, 0x810, 0x820, 0x830]
    intro R_b7b hR_b7b; e1r_fast_ntt768_to 0xb4; refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; sponge_unfocus hR_b7b
    rw [e1_end pl 260 0x29c0 0xb4 0x2a74 b7bBytes]
    sponge_step_loop step_e17_loop e17Regs e17EntryStack pl sp (keccakPermuteN (extra + 2) (sAbs seed r 2)) (keccakPermuteN (extra + 2) (sAbs seed r 2)) hsp
    · intro rbS7; dsimp only [e17Regs, e17ExitStack]
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) (Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_)
      keccak_open_scratches; init_split_uninit_36c0 sp; sponge_with_sub (cal_uref pl)
      rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x2d78#64 = (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2d78#64)).atomAddr (subAtom 261 uRefBytes).id from rfl]
      sponge_focus_offs_ext sp [0x4e0, 0x4f0, 0x500, 0x510, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5c0, 0x5e0, 0x5f0, 0x600, 0x610, 0x630, 0x640, 0x660, 0x6f0, 0x710, 0x730, 0x36c0, 0x36d0, 0x36e0, 0x36f0, 0x3700, 0x3710, 0x3720, 0x3730, 0x3740, 0x3750, 0x3760, 0x3768, 0x3778, 0x3788, 0x3798, 0x37a8, 0x37b8, 0x37c8, 0x37d8, 0x37e8, 0x37f8, 0x3808, 0x3810, 0x3820, 0x3830, 0x3840, 0x3850, 0x3860, 0x3870, 0x3880, 0x3890, 0x38a0, 0x38b0]
      intro R_ur hR_ur; e1r_fast_ntt768_to 0x10c; refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; sponge_unfocus hR_ur
      rw [e1_end pl 261 0x2d78 0x10c 0x2e84 uRefBytes]
      sponge_norm_rate_stores_arr sp 0x36c0 0x38b8
      sponge_fold_rate168_arr sp 0x36c0 (keccakF1600 (keccakPermuteN (extra + 2) (sAbs seed r 0)))
      sponge_fold_rate168_arr sp 0x3768 (keccakF1600 (keccakPermuteN (extra + 2) (sAbs seed r 1)))
      sponge_fold_rate168_arr sp 0x3810 (keccakF1600 (keccakPermuteN (extra + 2) (sAbs seed r 2)))
      rw [rate_eq_shake128BlockAt seed r 0 extra, rate_eq_shake128BlockAt seed r 1 extra, rate_eq_shake128BlockAt seed r 2 extra]
      sponge_focus_with_ctx sp [0x36c0, 0x3768, 0x3810, 0x10d0, 0x12f0, 0x1510, 0x30c0, 0x30c8, 0x30d0]
      intro R_rej hR_rej; sponge_with_sub (cal_rej_ref_hdr pl)
      rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64 = (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2e84#64)).atomAddr (subAtom 262 rejRefHdrBytes).id from rfl]
      sponge_focus_offs_ext sp [0x30c0]; intro R_rr0 hR_rr0; e1r_fast_ntt768_to 0x2c; sym_step
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_rr0; rw [e1_rej_go pl]
      sponge_with_sub ((ctx_ser pl).trans (codeAtomLoaded_rejE1_extra pl)); grab_regs_own rbRej0
      refine reaches_of_entails (step_rej_chunks_ed_aligned (pl := shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64))
        (dq := .full) (slotPtr := sp + 0x10d0#64) (bufPtr := sp + 0x36c0#64) (sampled := c0) (hws := hws0)
        (buf := shake128BlockAt (seed ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3)) rbRej0 6 (by dsimp only [rbRej0]) (by dsimp only [rbRej0])
        (by dsimp only [rbRej0]; bv_omega) (by dsimp only [rbRej0]; rfl) (Nat.le_trans hcl0_in.sampled_le_256 (by decide)) (by decide) hcl0_in.1.1
        (by rw [shake128BlockAt_length]) (by rw [shake128BlockAt_length]; decide) fun _ _ _ _ _ _ => ?_) (by sep_cancel; exact AtomSep.Entails.refl _)
      dsimp only [rejEncDecRegs, rbRej0]; repeat rw [add_eq_hadd]; repeat rw [BitVec.add_assoc]; try dsimp only [BitVec.reduceAdd]
      have hraw0_inv := rej_refill_raw_inv hcl0_in
      generalize rejChunksFoldPure (shake128BlockAt (seed ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3)) 7 c0 hws0 = res0 at hraw0_inv ⊢
      rcases res0 with ⟨raw0, hws0'⟩; dsimp only at hraw0_inv ⊢
      have hraw0_le : raw0 ≤ 271 := by rcases hraw0_inv.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
      sponge_with_sub (cal_rej_ref_hdr pl); rw [e1_rej_ret pl]
      sponge_focus_offs_ext sp [0x30c0, 0x30c8]; intro R_rr1 hR_rr1; e1r_fast_ntt768_to 0x10; sym_branch hbr_c1
      · exfalso; change (1#64 == 3#64) = true at hbr_c1; exact absurd hbr_c1 (by decide)
      · rw [← off_30c8 sp]; e1r_fast_ntt768_to 0x2c; rw [off_30c8 sp]; sym_step
        refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_rr1; rw [e1_rej_go pl]
        repeat rw [add_eq_hadd]; repeat rw [BitVec.add_assoc]; dsimp only [BitVec.reduceAdd]; grab_regs_own rbRej1
        refine reaches_of_entails (step_rej_chunks_ed_aligned (pl := shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64))
          (dq := .full) (slotPtr := sp + 0x12f0#64) (bufPtr := sp + 0x3768#64) (sampled := c1) (hws := hws1)
          (buf := shake128BlockAt (seed ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3)) rbRej1 6 (by dsimp only [rbRej1]) (by dsimp only [rbRej1])
          (by dsimp only [rbRej1]; bv_omega) (by dsimp only [rbRej1]; rfl) (Nat.le_trans hcl1_in.sampled_le_256 (by decide)) (by decide) hcl1_in.1.1
          (by rw [shake128BlockAt_length]) (by rw [shake128BlockAt_length]; decide) fun _ _ _ _ _ _ => ?_) (by sep_cancel; exact AtomSep.Entails.refl _)
        dsimp only [rejEncDecRegs, rbRej1]; repeat rw [BitVec.add_assoc]
        have hraw1_inv := rej_refill_raw_inv hcl1_in
        generalize rejChunksFoldPure (shake128BlockAt (seed ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3)) 7 c1 hws1 = res1 at hraw1_inv ⊢
        rcases res1 with ⟨raw1, hws1'⟩; dsimp only at hraw1_inv ⊢
        have hraw1_le : raw1 ≤ 271 := by rcases hraw1_inv.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
        sponge_with_sub (cal_rej_ref_hdr pl); rw [e1_rej_ret pl]
        sponge_focus_offs_ext sp [0x30c8, 0x30d0]; intro R_rr2 hR_rr2
        rw [← off_30c8 sp]; e1r_fast_ntt768_to 0x10; rw [off_30c8 sp]; sym_branch hbr_c2
        · exfalso; change (2#64 == 3#64) = true at hbr_c2; exact absurd hbr_c2 (by decide)
        · rw [← off_30d0 sp]; e1r_fast_ntt768_to 0x2c; rw [off_30d0 sp]; sym_step
          refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_rr2; rw [e1_rej_go pl]
          repeat rw [add_eq_hadd]; repeat rw [BitVec.add_assoc]; try dsimp only [BitVec.reduceAdd]; grab_regs_own rbRej2
          refine reaches_of_entails (step_rej_chunks_ed_aligned (pl := shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64))
            (dq := .full) (slotPtr := sp + 0x1510#64) (bufPtr := sp + 0x3810#64) (sampled := c2) (hws := hws2)
            (buf := shake128BlockAt (seed ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3)) rbRej2 6 (by dsimp only [rbRej2]) (by dsimp only [rbRej2]; bv_omega)
            (by dsimp only [rbRej2]; bv_omega) (by dsimp only [rbRej2]; rfl) (Nat.le_trans hcl2_in.sampled_le_256 (by decide)) (by decide) hcl2_in.1.1
            (by rw [shake128BlockAt_length]) (by rw [shake128BlockAt_length]; decide) fun _ _ _ _ _ _ => ?_) (by sep_cancel; exact AtomSep.Entails.refl _)
          dsimp only [rejEncDecRegs, rbRej2]; repeat rw [BitVec.add_assoc]
          have hraw2_inv := rej_refill_raw_inv hcl2_in
          generalize rejChunksFoldPure (shake128BlockAt (seed ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3)) 7 c2 hws2 = res2 at hraw2_inv ⊢
          rcases res2 with ⟨raw2, hws2'⟩; dsimp only at hraw2_inv ⊢
          have hraw2_le : raw2 ≤ 271 := by rcases hraw2_inv.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
          sponge_with_sub (cal_rej_ref_hdr pl); rw [e1_rej_ret pl]
          sponge_focus_offs_ext sp [0x30d0]; intro R_rr3 hR_rr3
          rw [← off_30d0 sp]; e1r_fast_ntt768_to 0x10; rw [off_30d0 sp]; sym_branch hbr_c3
          · refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_rr3; sponge_drop_rej_sub; subst hR_rej
            rw [e1_end pl 262 0x2e84 0x334 0x31b8 rejRefHdrBytes]
            sponge_norm_uninit_lits; sponge_free_range sp 0x36c0 0x38b8
            have hcl0 := RejSlotRawInv.clamp hraw0_inv
            have hcl1 := RejSlotRawInv.clamp hraw1_inv
            have hcl2 := RejSlotRawInv.clamp hraw2_inv
            sponge_with_sub (cal_clamp_ref pl)
            rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x31b8#64 = (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x31b8#64)).atomAddr (subAtom 263 clampRefBytes).id from rfl]
            sponge_focus_offs_ext sp [0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x490, 0x520, 0x5b0, 0x5d0, 0x620, 0x650, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x750, 0x760, 0x770, 0x780, 0x790, 0x7a0, 0x7b0, 0x810, 0x820, 0x830, 0x840, 0x850, 0x860, 0x870, 0x890, 0x30c0, 0x30c8, 0x30d0]
            intro R_clr hR_clr
            e1r_fast_ntt768_nl_to 0x18; e1r_fast_ntt768_nl_to 0x38
            repeat rw [readReg64_gpr9]; repeat rw [readReg64_gpr10]; rw [csel_clampSampled hraw0_le, csel_clampSampled hraw1_le]
            e1r_fast_ntt768_nl_to 0x60; e1r_fast_ntt768_nl_to 0x80
            e1r_fast_ntt768_nl_to 0x9c; e1r_fast_ntt768_nl_to 0xa4
            repeat rw [readReg64_gpr11]; rw [csel_clampSampled hraw2_le]; e1r_fast_ntt768_nl_to 0xb8
            sym_branch hbr_cl2 <;> repeat rw [readReg64_gpr11] at hbr_cl2
            · refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_clr
              rw [e1_sub pl 263 0x31b8 0xc38 0x2580 clampRefBytes, keccakF1600_permuteN, keccakF1600_permuteN, keccakF1600_permuteN, show (extra + 2) + 1 = extra + 3 from rfl, hx26_norm1 sp]
              e1_match_next pl sp capSub seed r extra hws0' hws1' hws2' raw0 raw1 raw2 Q hnext (Or.inr (Or.inr (clamp_lt256_of_blo hraw2_le hbr_cl2))) hcl0 hcl1 hcl2
            · have hc2_eq := clamp_eq256_of_not_blo hraw2_le hbr_cl2
              e1r_fast_ntt768_nl_to 0xc0
              sym_branch hbr_cl1 <;> repeat rw [readReg64_gpr10] at hbr_cl1
              · have hc1_eq := clamp_eq256_of_bhs hraw1_le hbr_cl1
                refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_clr
                rw [e1_sub pl 263 0x31b8 0xc40 0x2578 clampRefBytes, keccakF1600_permuteN, keccakF1600_permuteN, keccakF1600_permuteN, show (extra + 2) + 1 = extra + 3 from rfl]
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
                sym_step; refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_clr
                rw [e1_sub pl 263 0x31b8 0xc38 0x2580 clampRefBytes, keccakF1600_permuteN, keccakF1600_permuteN, keccakF1600_permuteN, show (extra + 2) + 1 = extra + 3 from rfl, hx26_norm1 sp]
                e1_match_next pl sp capSub seed r extra hws0' hws1' hws2' raw0 raw1 raw2 Q hnext (Or.inr (Or.inl hc1_lt)) hcl0 hcl1 hcl2
          · exfalso; change (3#64 == 3#64) = false at hbr_c3; exact absurd hbr_c3 (by decide)

private theorem step_sample_refill_one {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rbRef : MachineRegs) {sp : BitVec 64} {capSub r extra c0 c1 c2 : Nat}
    {seed : List (BitVec 8)} {hws0 hws1 hws2 : List (BitVec 16)}
    {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hcl0_in : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3))) c0 hws0)
    (hcl1_in : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3))) c1 hws1)
    (hcl2_in : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3))) c2 hws2)
    (hdone : E1RowDoneCont onExit pl sp capSub r seed Q post)
    (hnext : ∀ (rbNext : MachineRegs) (c0' c1' c2' : Nat) (hws0' hws1' hws2' : List (BitVec 16)),
      (c0' < 256 ∨ c1' < 256 ∨ c2' < 256) →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) (extra + 4))) c0' hws0' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) (extra + 4))) c1' hws1' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) (extra + 4))) c2' hws2' →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64)
        (E1RefillPre pl rbNext sp capSub r (extra + 1) c0' c1' c2' seed hws0' hws1' hws2' Q) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64)
      (E1RefillPre pl rbRef sp capSub r extra c0 c1 c2 seed hws0 hws1 hws2 Q) post :=
  step_sample_refill_cut rbRef hsp hcl0_in hcl1_in hcl2_in fun _ hrest => hrest post hdone hnext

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

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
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
