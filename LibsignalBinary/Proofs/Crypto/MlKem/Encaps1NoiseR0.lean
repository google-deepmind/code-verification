/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs

/-!
# Phase 2 `rHat` PRF & `.rodata` Spill Setup (`Encaps1NoiseR0`)

Proves `step_ser_p2_rodata` (`+0x33f0 .. +0x3638`) and `step_ser_p2_setup` (`+0x3280 .. +0x3638`)
on `encapsulate1SerializedAtom` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0

private meta def evalR0Nat? (e : Lean.Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  match ec with
  | .lit (.natVal n) => some n
  | _ =>
    if ec.isAppOfArity ``OfNat.ofNat 3 then
      match (ec.getArg! 1).cleanupAnnotations with
      | .lit (.natVal n) => some n
      | _ => none
    else none

private meta def evalR0Bv32? (e : Lean.Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``BitVec.ofNat 2 then
    if evalR0Nat? (ec.getArg! 0) == some 32 then evalR0Nat? (ec.getArg! 1) else none
  else if ec.isAppOfArity ``OfNat.ofNat 3 then
    evalR0Nat? (ec.getArg! 1)
  else none

private theorem r0_fast_word32_eq {xs : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off xs) = w) :
    AsmCore.word32OfBytesLE xs off = w := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]; exact h

private theorem r0_fast_len_eq {xs : List (BitVec 8)} {n : Nat}
    (h : AtomSep.Process.fastLenBytes xs = n) :
    xs.length = n := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; exact h

private meta partial def rewriteR0StepProof (e : Lean.Expr) :
    Lean.MonadCacheT Lean.ExprStructEq Lean.Expr Lean.MetaM Lean.Expr :=
  Lean.checkCache (⟨e⟩ : Lean.ExprStructEq) fun _ => do
    if e.isAppOfArity ``id 2 then
      let ty := (e.getArg! 0).cleanupAnnotations
      if let some (eqTy, lhs, rhs) := ty.eq? then
        let lhsC := lhs.cleanupAnnotations
        if lhsC.isAppOfArity ``AsmCore.word32OfBytesLE 2 then
          let bsArg := lhsC.getArg! 0
          let offExpr := lhsC.getArg! 1
          if !bsArg.hasLooseBVars && !bsArg.hasFVar && !offExpr.hasLooseBVars && !rhs.hasLooseBVars &&
             (evalR0Nat? offExpr).isSome then
            let bv32Ty := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 32)
            let hFast ← Lean.Meta.mkExpectedTypeHint
              (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) bv32Ty rhs)
              (← Lean.Meta.mkEq (Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.headWord4)
                (Lean.mkApp2 (Lean.mkConst ``AtomSep.Process.fastDropBytes) offExpr bsArg)) rhs)
            return Lean.mkAppN (Lean.mkConst ``r0_fast_word32_eq) #[bsArg, offExpr, rhs, hFast]
        else if lhsC.isAppOfArity ``List.length 2 then
          let bsArg := lhsC.getArg! 1
          if !bsArg.hasLooseBVars && !bsArg.hasFVar && !rhs.hasLooseBVars &&
             (evalR0Nat? rhs).isSome then
            let hFast ← Lean.Meta.mkExpectedTypeHint
              (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) rhs)
              (← Lean.Meta.mkEq (Lean.mkApp (Lean.mkConst ``AtomSep.Process.fastLenBytes) bsArg) rhs)
            return Lean.mkAppN (Lean.mkConst ``r0_fast_len_eq) #[bsArg, rhs, hFast]
        else if lhsC.isAppOfArity ``Arm64.decode 1 then
          let wArg := lhsC.getArg! 0
          if let some wNat := evalR0Bv32? wArg then
            let rhsC := rhs.cleanupAnnotations
            if rhsC.isAppOfArity ``Option.some 2 then
              let instExpr := rhsC.getArg! 1
              return ← AtomSep.SymExecImpl.mkFastDecodeProof
                (some (BitVec.ofNat 32 wNat)) wArg instExpr
        else if eqTy.cleanupAnnotations.isConstOf ``AtomSep.MachineRegs then
          if !lhs.hasLooseBVars && !rhs.hasLooseBVars then
            if let some prf ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.mkFastWriteRbEq? lhs rhs then
              return prf
    match e with
    | .app f a =>
      let f' ← rewriteR0StepProof f
      let a' ← rewriteR0StepProof a
      return e.updateApp! f' a'
    | .lam _ t b _ =>
      let b' ← rewriteR0StepProof b
      return e.updateLambdaE! t b'
    | .letE _ t v b _ =>
      let v' ← rewriteR0StepProof v
      let b' ← rewriteR0StepProof b
      return e.updateLetE! t v' b'
    | .mdata _ b =>
      let b' ← rewriteR0StepProof b
      return e.updateMData! b'
    | _ => return e

local syntax (name := fastR0Ntt768To) "fast_r0_ntt768_to " num : tactic
local syntax (name := fastR0SymBlockTo) "fast_r0_sym_block_to " num : tactic

@[local tactic fastR0Ntt768To]
private meta def elabFastR0Ntt768To : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_r0_ntt768_to $stopTok:num) => do
    let g ← Lean.Elab.Tactic.getMainGoal
    let mSeg ← g.withContext do
      Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
    let rem ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.ntt768ChunkStepsCore
      mSeg.mvarId! (chunkSize := 64) (maxChunks := 256) (stopOff? := some stopTok.getNat)
      (latchMode := .never)
    g.withContext do
      let prf ← Lean.instantiateMVars mSeg
      let prfFast ← (rewriteR0StepProof prf).run
      g.assign prfFast
    Lean.Elab.Tactic.setGoals [rem]
  | _ => Lean.Elab.throwUnsupportedSyntax

@[local tactic fastR0SymBlockTo]
private meta def elabFastR0SymBlockTo : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_r0_sym_block_to $stopTok:num) => do
    let g ← Lean.Elab.Tactic.getMainGoal
    let mSeg ← g.withContext do
      Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
    Lean.Elab.Tactic.setGoals [mSeg.mvarId!]
    Lean.Elab.Tactic.evalTactic (← `(tactic| sym_block to $stopTok))
    let remaining ← Lean.Elab.Tactic.getGoals
    g.withContext do
      let prf ← Lean.instantiateMVars mSeg
      let prfFast ← (rewriteR0StepProof prf).run
      g.assign prfFast
    Lean.Elab.Tactic.setGoals remaining
  | _ => Lean.Elab.throwUnsupportedSyntax

public section

open Arm64 (leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  MachineRegs SepProp Dfrac Entails Reaches AbiCallOk StackBelow regsOwn ptsTo ptsToUninit
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (memset_uninit_sym_ok)
open LibsignalBinary.Generated.Crypto (
  libcrux_ml_kem_cst16_off30Atom libcrux_ml_kem_cst16_off40Atom libcrux_ml_kem_cst16_off50Atom
  libcrux_ml_kem_cst16_off60Atom libcrux_ml_kem_cst16_off70Atom libcrux_ml_kem_cst16_off80Atom
  libcrux_ml_kem_cst16_off90Atom libcrux_ml_kem_cst16_offa0Atom libcrux_ml_kem_cst16_offb0Atom
  libcrux_ml_kem_cst16_offc0Atom libcrux_ml_kem_cst16_offd0Atom libcrux_ml_kem_cst16_offe0Atom
  libcrux_ml_kem_cst16_offf0Atom libcrux_ml_kem_cst16_off100Atom libcrux_ml_kem_cst16_off110Atom
  libcrux_ml_kem_cst16_off120Atom libcrux_ml_kem_cst16_off130Atom libcrux_ml_kem_cst16_off140Atom
  libcrux_ml_kem_cst16_off150Atom libcrux_ml_kem_cst16_off160Atom libcrux_ml_kem_cst16_off170Atom
  libcrux_ml_kem_cst16_off180Atom libcrux_ml_kem_cst16_off190Atom libcrux_ml_kem_cst16_off1a0Atom
  libcrux_ml_kem_cst16_off60AtomId libcrux_ml_kem_cst16_off70AtomId libcrux_ml_kem_cst16_off80AtomId
  libcrux_ml_kem_cst16_off90AtomId libcrux_ml_kem_cst16_offa0AtomId libcrux_ml_kem_cst16_offb0AtomId
  libcrux_ml_kem_cst16_offc0AtomId libcrux_ml_kem_cst16_offd0AtomId libcrux_ml_kem_cst16_offe0AtomId
  libcrux_ml_kem_cst16_offf0AtomId libcrux_ml_kem_cst16_off100AtomId
  libcrux_ml_kem_cst16_off110AtomId libcrux_ml_kem_cst16_off120AtomId
  libcrux_ml_kem_cst16_off130AtomId libcrux_ml_kem_cst16_off140AtomId
  libcrux_ml_kem_cst16_off150AtomId libcrux_ml_kem_cst16_off160AtomId
  libcrux_ml_kem_cst16_off170AtomId libcrux_ml_kem_cst16_off180AtomId
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom Encaps1Placement Encaps1LoadedCtx Encaps1CbdRoCtxA Encaps1CbdRoCtxB
  ctx_memset ctx_keccak dup_ctx_roData uninitSlots16 ptsToUninit_eq_uninitSlots16 cbd2CstSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0Base (
  p2OuterRegs coins_pair_sp coins_msg33_sp slicePair_sp oct_128_ptsTo forget_ptsTo_at rw_sep_at
  sp_uninit_split subRelId subAtomRel shiftPlSub enter_subAtomRel exit_subAtomRel cbdRo_shiftPlSub
  p2SetupBytes p2SetupRelocs p2RodataBytes p2RodataRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_136_1fAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (KeccakNeonContracts keccakSlicePairBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (simdShl4s)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm (lane8_pack16x8)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step (ntt768ChunkStepsTac)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane8 lane32 fin4_cases ext_lane32)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdTbl16b)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (shake256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (shake256List_length)

/-! ## Phase 2 Setup (`+0x3280 .. +0x3638`) -/

private theorem word128_rep128_zero {k : Nat} (hk : k + 16 ≤ 128) :
    word128OfBytesLE (List.replicate 128 0#8) k = 0#128 := by
  have h : leBytes128 (word128OfBytesLE (List.replicate 128 0#8) k) = leBytes128 0#128 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp; omega), List.drop_replicate,
        List.take_replicate, Nat.min_eq_left (by omega)]
    rfl
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128] using
    congrArg (fun bs => word128OfBytesLE bs 0) h

private theorem leBytes128_word128_exact {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, ← h, List.take_length]

private noncomputable def checkSlices (xs : List (BitVec 8)) (pos : Nat) :
    List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, target) :: rest =>
    let xs' := AtomSep.Process.fastDropBytes (start - pos) xs
    (AtomSep.Process.fastMatchBytes target xs').isSome && checkSlices xs' start rest

private def SlicesMatch (orig : List (BitVec 8)) : List (Nat × List (BitVec 8)) → Prop
  | [] => True
  | (start, target) :: rest =>
    target = (orig.drop start).take target.length ∧ SlicesMatch orig rest

private def slicesSorted (pos : Nat) : List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, _) :: rest => decide (pos ≤ start) && slicesSorted start rest

private theorem checkSlices_sound :
    ∀ (orig : List (BitVec 8)) (pos : Nat) (slices : List (Nat × List (BitVec 8))),
      slicesSorted pos slices = true →
      checkSlices (orig.drop pos) pos slices = true →
      SlicesMatch orig slices
  | _, _, [], _, _ => trivial
  | orig, pos, (start, target) :: rest, hsort, hchk => by
    simp only [slicesSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
    simp only [checkSlices, Bool.and_eq_true] at hchk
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
    · exact checkSlices_sound orig start rest hsort.2 (hdrop ▸ hchk.2)

private theorem slice_eq_of_len {orig target : List (BitVec 8)} {start len : Nat}
    (hm : target = (orig.drop start).take target.length)
    (hl : AtomSep.Process.fastLenBytes target = len := by rfl) :
    target = (orig.drop start).take len := by
  have hlen : target.length = len := by rw [← AtomSep.Process.fastLenBytes_eq_length]; exact hl
  exact hlen ▸ hm

set_option maxRecDepth 8000 in
private theorem ser_len : encapsulate1SerializedAtom.bytes.length = 31732 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl

set_option maxRecDepth 8000 in
private theorem hP2Slices : SlicesMatch encapsulate1SerializedAtom.bytes
    [(0x3280, p2SetupBytes), (0x33f0, p2RodataBytes)] :=
  checkSlices_sound encapsulate1SerializedAtom.bytes 0 _ (by decide) rfl

theorem forget_zero8_sp {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (sp : BitVec 64) (off : Nat) {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ptsToUninit (sp + BitVec.ofNat 64 off) 128 ∗ R) post)
    (hp : P ⊢
      (ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 16)) .full (leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 32)) .full (leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 48)) .full (leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 64)) .full (leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 80)) .full (leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 96)) .full (leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 112)) .full (leBytes128 0#128)) ∗ R := by
      sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post := by
  have ho := (oct_128_ptsTo sp off .full (bs := List.replicate 128 0#8) (by simp)).symm
  rw [word128_rep128_zero (k := 0) (by decide), word128_rep128_zero (k := 16) (by decide),
      word128_rep128_zero (k := 32) (by decide), word128_rep128_zero (k := 48) (by decide),
      word128_rep128_zero (k := 64) (by decide), word128_rep128_zero (k := 80) (by decide),
      word128_rep128_zero (k := 96) (by decide), word128_rep128_zero (k := 112) (by decide)] at ho
  refine rw_sep_at ho ?_ hp
  refine forget_ptsTo_at (addr := sp + BitVec.ofNat 64 off) (bs := List.replicate 128 0#8) ?_
  simpa using hcont

theorem bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R1 : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (hp : P ⊢ regsOwn r ∗ R1 := by sep_cancel; exact Entails.refl _)
    (hc : ∀ rb', rb' = r → Reaches onExit pc (regsOwn rb' ∗ R1) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hp (hc r rfl)

private theorem split_uninit_0x5a0 (sp : BitVec 64) :
    ptsToUninit (sp + 0x5a0#64) 0xd30 =
      (ptsToUninit (sp + 0x5a0#64) 16 ∗ ptsToUninit (sp + 0x5b0#64) 16 ∗
       ptsToUninit (sp + 0x5c0#64) 0x190 ∗ uninitSlots16 sp 0x750 22 ∗
       ptsToUninit (sp + 0x8b0#64) 8 ∗ ptsToUninit (sp + 0x8b8#64) 8 ∗
       ptsToUninit (sp + 0x8c0#64) 8 ∗ ptsToUninit (sp + 0x8c8#64) 8 ∗
       uninitSlots16 sp 0x8d0 22 ∗ ptsToUninit (sp + 0xa30#64) 0x6a0 ∗
       ptsToUninit (sp + 0x10d0#64) 8 ∗ ptsToUninit (sp + 0x10d8#64) 8 ∗
       ptsToUninit (sp + 0x10e0#64) 8 ∗ ptsToUninit (sp + 0x10e8#64) 8 ∗
       ptsToUninit (sp + 0x10f0#64) 96 ∗ ptsToUninit (sp + 0x1150#64) 0x180) := by
  rw [show (0xd30 : Nat) = 16 + 0xd20 from rfl, sp_uninit_split sp 0x5a0 16 0xd20,
      show (0xd20 : Nat) = 16 + 0xd10 from rfl, sp_uninit_split sp 0x5b0 16 0xd10,
      show (0xd10 : Nat) = 0x190 + 0xb80 from rfl, sp_uninit_split sp 0x5c0 0x190 0xb80,
      show (0xb80 : Nat) = 352 + 0xa20 from rfl, sp_uninit_split sp 0x750 352 0xa20,
      show (352 : Nat) = 16 * 22 from rfl, ptsToUninit_eq_uninitSlots16 sp 0x750 22 (by decide),
      show (0xa20 : Nat) = 8 + 0xa18 from rfl, sp_uninit_split sp 0x8b0 8 0xa18,
      show (0xa18 : Nat) = 8 + 0xa10 from rfl, sp_uninit_split sp 0x8b8 8 0xa10,
      show (0xa10 : Nat) = 8 + 0xa08 from rfl, sp_uninit_split sp 0x8c0 8 0xa08,
      show (0xa08 : Nat) = 8 + 0xa00 from rfl, sp_uninit_split sp 0x8c8 8 0xa00,
      show (0xa00 : Nat) = 352 + 0x8a0 from rfl, sp_uninit_split sp 0x8d0 352 0x8a0,
      show (352 : Nat) = 16 * 22 from rfl, ptsToUninit_eq_uninitSlots16 sp 0x8d0 22 (by decide),
      show (0x8a0 : Nat) = 0x6a0 + 0x200 from rfl, sp_uninit_split sp 0xa30 0x6a0 0x200,
      show (0x200 : Nat) = 8 + 0x1f8 from rfl, sp_uninit_split sp 0x10d0 8 0x1f8,
      show (0x1f8 : Nat) = 8 + 0x1f0 from rfl, sp_uninit_split sp 0x10d8 8 0x1f0,
      show (0x1f0 : Nat) = 8 + 0x1e8 from rfl, sp_uninit_split sp 0x10e0 8 0x1e8,
      show (0x1e8 : Nat) = 8 + 0x1e0 from rfl, sp_uninit_split sp 0x10e8 8 0x1e0,
      show (0x1e0 : Nat) = 96 + 0x180 from rfl, sp_uninit_split sp 0x10f0 96 0x180]

private theorem split_uninit_0x2cd0 (sp : BitVec 64) :
    ptsToUninit (sp + 0x2cd0#64) 0x1530 =
      (ptsToUninit (sp + 0x2cd0#64) 960 ∗ ptsToUninit (sp + 0x3090#64) 16 ∗
       ptsToUninit (sp + 0x30a0#64) 16 ∗ ptsToUninit (sp + 0x30b0#64) 1 ∗
       ptsToUninit (sp + 0x30b1#64) 15 ∗ ptsToUninit (sp + 0x30c0#64) 1536 ∗
       uninitSlots16 sp 0x36c0 8 ∗ ptsToUninit (sp + 0x3740#64) 0x620 ∗
       uninitSlots16 sp 0x3d60 8 ∗ ptsToUninit (sp + 0x3de0#64) 0x190 ∗
       ptsToUninit (sp + 0x3f70#64) 16 ∗ ptsToUninit (sp + 0x3f80#64) 16 ∗
       ptsToUninit (sp + 0x3f90#64) 1 ∗ ptsToUninit (sp + 0x3f91#64) 16 ∗
       ptsToUninit (sp + 0x3fa1#64) 16 ∗ ptsToUninit (sp + 0x3fb1#64) 1 ∗
       ptsToUninit (sp + 0x3fb2#64) 16 ∗ ptsToUninit (sp + 0x3fc2#64) 16 ∗
       ptsToUninit (sp + 0x3fd2#64) 1 ∗ ptsToUninit (sp + 0x3fd3#64) 0xdd ∗
       uninitSlots16 sp 0x40b0 8 ∗ ptsToUninit (sp + 0x4130#64) 0xc8 ∗
       ptsToUninit (sp + 0x41f8#64) 8) := by
  rw [show (0x1530 : Nat) = 960 + 0x1170 from rfl, sp_uninit_split sp 0x2cd0 960 0x1170,
      show (0x1170 : Nat) = 16 + 0x1160 from rfl, sp_uninit_split sp 0x3090 16 0x1160,
      show (0x1160 : Nat) = 16 + 0x1150 from rfl, sp_uninit_split sp 0x30a0 16 0x1150,
      show (0x1150 : Nat) = 1 + 0x114f from rfl, sp_uninit_split sp 0x30b0 1 0x114f,
      show (0x114f : Nat) = 15 + 0x1140 from rfl, sp_uninit_split sp 0x30b1 15 0x1140,
      show (0x1140 : Nat) = 1536 + 0xb40 from rfl, sp_uninit_split sp 0x30c0 1536 0xb40,
      show (0xb40 : Nat) = 128 + 0xac0 from rfl, sp_uninit_split sp 0x36c0 128 0xac0,
      show (128 : Nat) = 16 * 8 from rfl, ptsToUninit_eq_uninitSlots16 sp 0x36c0 8 (by decide),
      show (0xac0 : Nat) = 0x620 + 0x4a0 from rfl, sp_uninit_split sp 0x3740 0x620 0x4a0,
      show (0x4a0 : Nat) = 128 + 0x420 from rfl, sp_uninit_split sp 0x3d60 128 0x420,
      show (128 : Nat) = 16 * 8 from rfl, ptsToUninit_eq_uninitSlots16 sp 0x3d60 8 (by decide),
      show (0x420 : Nat) = 0x190 + 0x290 from rfl, sp_uninit_split sp 0x3de0 0x190 0x290,
      show (0x290 : Nat) = 16 + 0x280 from rfl, sp_uninit_split sp 0x3f70 16 0x280,
      show (0x280 : Nat) = 16 + 0x270 from rfl, sp_uninit_split sp 0x3f80 16 0x270,
      show (0x270 : Nat) = 1 + 0x26f from rfl, sp_uninit_split sp 0x3f90 1 0x26f,
      show (0x26f : Nat) = 16 + 0x25f from rfl, sp_uninit_split sp 0x3f91 16 0x25f,
      show (0x25f : Nat) = 16 + 0x24f from rfl, sp_uninit_split sp 0x3fa1 16 0x24f,
      show (0x24f : Nat) = 1 + 0x24e from rfl, sp_uninit_split sp 0x3fb1 1 0x24e,
      show (0x24e : Nat) = 16 + 0x23e from rfl, sp_uninit_split sp 0x3fb2 16 0x23e,
      show (0x23e : Nat) = 16 + 0x22e from rfl, sp_uninit_split sp 0x3fc2 16 0x22e,
      show (0x22e : Nat) = 1 + 0x22d from rfl, sp_uninit_split sp 0x3fd2 1 0x22d,
      show (0x22d : Nat) = 0xdd + 0x150 from rfl, sp_uninit_split sp 0x3fd3 0xdd 0x150,
      show (0x150 : Nat) = 128 + 0xd0 from rfl, sp_uninit_split sp 0x40b0 128 0xd0,
      show (128 : Nat) = 16 * 8 from rfl, ptsToUninit_eq_uninitSlots16 sp 0x40b0 8 (by decide),
      show (0xd0 : Nat) = 0xc8 + 8 from rfl, sp_uninit_split sp 0x4130 0xc8 8]

attribute [local irreducible] shake256List keccakSlicePairBytes

private def p2RoMidRegs (rb : MachineRegs) (plR : LinkPlacement) (sp : BitVec 64)
    (prf0 prf2 : List (BitVec 8)) : MachineRegs :=
  { rb with
    x0 := Arm64.Obj.pageOf (plR.atomAddr libcrux_ml_kem_cst16_offc0AtomId)
    x2 := Arm64.Obj.pageOf (plR.atomAddr libcrux_ml_kem_cst16_offd0AtomId)
    x3 := Arm64.Obj.pageOf (plR.atomAddr libcrux_ml_kem_cst16_offe0AtomId)
    x4 := Arm64.Obj.pageOf (plR.atomAddr libcrux_ml_kem_cst16_offf0AtomId)
    x5 := Arm64.Obj.pageOf (plR.atomAddr libcrux_ml_kem_cst16_off100AtomId)
    x6 := Arm64.Obj.pageOf (plR.atomAddr libcrux_ml_kem_cst16_off110AtomId)
    x7 := Arm64.Obj.pageOf (plR.atomAddr libcrux_ml_kem_cst16_off120AtomId)
    x8 := (sp + 0x30c0#64) + 0x10#64
    x9 := Arm64.Obj.pageOf (plR.atomAddr libcrux_ml_kem_cst16_off160AtomId)
    x10 := Arm64.Obj.pageOf (plR.atomAddr libcrux_ml_kem_cst16_off170AtomId)
    x11 := Arm64.Obj.pageOf (plR.atomAddr libcrux_ml_kem_cst16_off180AtomId)
    x12 := Arm64.Obj.pageOf (plR.atomAddr libcrux_ml_kem_cst16_off60AtomId)
    x13 := Arm64.Obj.pageOf (plR.atomAddr libcrux_ml_kem_cst16_off70AtomId)
    x14 := Arm64.Obj.pageOf (plR.atomAddr libcrux_ml_kem_cst16_off80AtomId)
    x15 := Arm64.Obj.pageOf (plR.atomAddr libcrux_ml_kem_cst16_off90AtomId)
    x16 := Arm64.Obj.pageOf (plR.atomAddr libcrux_ml_kem_cst16_offa0AtomId)
    x18 := Arm64.Obj.pageOf (plR.atomAddr libcrux_ml_kem_cst16_offb0AtomId)
    x19 := Arm64.Obj.pageOf (plR.atomAddr libcrux_ml_kem_cst16_off130AtomId), x20 := sp + 0x10d0#64
    x21 := Arm64.Obj.pageOf (plR.atomAddr libcrux_ml_kem_cst16_off140AtomId)
    x22 := Arm64.Obj.pageOf (plR.atomAddr libcrux_ml_kem_cst16_off150AtomId)
    x29 := sp + 0x4240#64, sp := sp
    simd := { rb.simd with
      v0 := word128OfBytesLE libcrux_ml_kem_cst16_offc0Atom.bytes 0
      v1 := word128OfBytesLE prf0 48, v2 := word128OfBytesLE prf2 64
      v3 := word128OfBytesLE prf2 48, v4 := word128OfBytesLE prf2 16
      v8 := word128OfBytesLE libcrux_ml_kem_cst16_off30Atom.bytes 0
      v9 := word128OfBytesLE libcrux_ml_kem_cst16_off40Atom.bytes 0
      v10 := word128OfBytesLE libcrux_ml_kem_cst16_off50Atom.bytes 0
      v11 := word128OfBytesLE libcrux_ml_kem_cst16_off60Atom.bytes 0 } }

private theorem step_ser_p2_rodata_a {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {prf0 prf1 prf2 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp} (hsp_align : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp) (hrb_x20 : rb.x20 = sp + 0x10d0#64)
    (hrb_x22 : rb.x22 = sp + 0x30c0#64) (hrb_x29 : rb.x29 = sp + 0x4240#64)
    (hprf0 : prf0.length = 128) (hprf1 : prf1.length = 128)
    (hcont : ∀ rbMid : MachineRegs,
      rbMid = p2RoMidRegs rb (shiftPlSub pl (subRelId 218) encapsulate1SerializedAtom.id 0x33f0)
        sp prf0 prf2 →
      Reaches onExit
        ((shiftPlSub pl (subRelId 218) encapsulate1SerializedAtom.id 0x33f0).atomAddr
          (subAtomRel 218 p2RodataBytes p2RodataRelocs).id + 0x11c#64)
        (CodeAtomLoaded (subAtomRel 218 p2RodataBytes p2RodataRelocs)
            (shiftPlSub pl (subRelId 218) encapsulate1SerializedAtom.id 0x33f0) ∗ regsOwn rbMid ∗
          ptsTo (sp + 0x840#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off70Atom.bytes 0)) ∗
          ptsTo (sp + 0x8b0#64) .full prf0 ∗ ptsTo (sp + 0x930#64) .full prf1 ∗
          ptsTo (sp + 0x9b0#64) .full (leBytes128 (word128OfBytesLE prf2 0)) ∗
          ptsTo (sp + 0x9d0#64) .full (leBytes128 (word128OfBytesLE prf2 32)) ∗
          ptsTo (sp + 0xa10#64) .full (leBytes128 (word128OfBytesLE prf2 96)) ∗
          ptsToUninit (sp + 0x40b0#64) 128 ∗ ptsToUninit (sp + 0x3d60#64) 128 ∗
          ptsTo (sp + 0x36c0#64) .full (leBytes128 (word128OfBytesLE prf2 0)) ∗
          ptsTo (sp + 0x36d0#64) .full (leBytes128 (word128OfBytesLE prf2 16)) ∗
          ptsTo (sp + 0x36e0#64) .full (leBytes128 (word128OfBytesLE prf2 32)) ∗
          ptsTo (sp + 0x36f0#64) .full (leBytes128 (word128OfBytesLE prf2 48)) ∗
          ptsTo (sp + 0x3700#64) .full (leBytes128 (word128OfBytesLE prf2 64)) ∗
          ptsTo (sp + 0x3720#64) .full (leBytes128 (word128OfBytesLE prf2 96)) ∗ R) post) :
    let plR := shiftPlSub pl (subRelId 218) encapsulate1SerializedAtom.id 0x33f0
    Reaches onExit (plR.atomAddr (subAtomRel 218 p2RodataBytes p2RodataRelocs).id)
      (CodeAtomLoaded (subAtomRel 218 p2RodataBytes p2RodataRelocs) plR ∗
        AtomSep.RODataAtomLoaded libcrux_ml_kem_cst16_off30Atom plR ∗
        AtomSep.RODataAtomLoaded libcrux_ml_kem_cst16_off40Atom plR ∗
        AtomSep.RODataAtomLoaded libcrux_ml_kem_cst16_off50Atom plR ∗
        AtomSep.RODataAtomLoaded libcrux_ml_kem_cst16_off60Atom plR ∗
        AtomSep.RODataAtomLoaded libcrux_ml_kem_cst16_off70Atom plR ∗
        AtomSep.RODataAtomLoaded libcrux_ml_kem_cst16_offc0Atom plR ∗
        regsOwn rb ∗ ptsToUninit (sp + 0x840#64) 16 ∗
        ptsToUninit (sp + 0x8b0#64) 16 ∗ ptsToUninit (sp + 0x8c0#64) 16 ∗
        ptsToUninit (sp + 0x8d0#64) 16 ∗ ptsToUninit (sp + 0x8e0#64) 16 ∗
        ptsToUninit (sp + 0x8f0#64) 16 ∗ ptsToUninit (sp + 0x900#64) 16 ∗
        ptsToUninit (sp + 0x910#64) 16 ∗ ptsToUninit (sp + 0x920#64) 16 ∗
        ptsToUninit (sp + 0x930#64) 16 ∗ ptsToUninit (sp + 0x940#64) 16 ∗
        ptsToUninit (sp + 0x950#64) 16 ∗ ptsToUninit (sp + 0x960#64) 16 ∗
        ptsToUninit (sp + 0x970#64) 16 ∗ ptsToUninit (sp + 0x980#64) 16 ∗
        ptsToUninit (sp + 0x990#64) 16 ∗ ptsToUninit (sp + 0x9a0#64) 16 ∗
        ptsToUninit (sp + 0x9b0#64) 16 ∗ ptsToUninit (sp + 0x9d0#64) 16 ∗
        ptsToUninit (sp + 0xa10#64) 16 ∗
        ptsTo (sp + 0x40b0#64) .full prf0 ∗ ptsTo (sp + 0x3d60#64) .full prf1 ∗
        ptsTo (sp + 0x36c0#64) .full (leBytes128 (word128OfBytesLE prf2 0)) ∗
        ptsTo (sp + 0x36d0#64) .full (leBytes128 (word128OfBytesLE prf2 16)) ∗
        ptsTo (sp + 0x36e0#64) .full (leBytes128 (word128OfBytesLE prf2 32)) ∗
        ptsTo (sp + 0x36f0#64) .full (leBytes128 (word128OfBytesLE prf2 48)) ∗
        ptsTo (sp + 0x3700#64) .full (leBytes128 (word128OfBytesLE prf2 64)) ∗
        ptsTo (sp + 0x3720#64) .full (leBytes128 (word128OfBytesLE prf2 96)) ∗ R) post := by
  intro plR
  have hrb_eq : rb =
      { rb with sp := sp, x20 := sp + 0x10d0#64, x22 := sp + 0x30c0#64, x29 := sp + 0x4240#64 } := by
    cases rb; simp_all
  conv => arg 3; rw [hrb_eq]
  rw [oct_128_ptsTo sp 0x40b0 .full hprf0, oct_128_ptsTo sp 0x3d60 .full hprf1]
  fast_r0_ntt768_to 0x11c
  refine rw_sep_at (oct_128_ptsTo sp 0x8b0 .full hprf0).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x930 .full hprf1).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x40b0 .full hprf0).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x3d60 .full hprf1).symm ?_
  refine forget_ptsTo_at (addr := sp + 0x40b0#64) (bs := prf0) ?_
  refine forget_ptsTo_at (addr := sp + 0x3d60#64) (bs := prf1) ?_
  rw [hprf0, hprf1]
  refine bind_regs (by sep_cancel; exact Entails.refl _) fun rbMid hrMid => ?_
  refine Reaches.mono_pre (by sep_cancel) (hcont rbMid ?_)
  rw [hrMid, hrb_eq]
  dsimp only [p2RoMidRegs, AtomSep.ObjLink.LinkPlacement.resolveTarget,
    AtomSep.ObjLink.LinkPlacement.targetBase]
  rfl

private theorem step_ser_p2_rodata_b {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {prf0 prf2 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_align : sp.toNat % 16 = 0) (hprf2 : prf2.length = 128)
    (hcont : ∀ rbS : MachineRegs,
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x3638#64)
        (regsOwn (p2OuterRegs rbS pl sp 0) ∗
          ptsTo (sp + 0x5a0#64) .full libcrux_ml_kem_cst16_off1a0Atom.bytes ∗
          ptsTo (sp + 0x5b0#64) .full libcrux_ml_kem_cst16_off190Atom.bytes ∗
          cbd2CstSlots sp ∗ ptsTo (sp + 0x9b0#64) .full prf2 ∗
          ptsToUninit (sp + 0x36c0#64) 128 ∗ R) post) :
    let plR := shiftPlSub pl (subRelId 218) encapsulate1SerializedAtom.id 0x33f0
    Reaches onExit (plR.atomAddr (subAtomRel 218 p2RodataBytes p2RodataRelocs).id + 0x11c#64)
      (CodeAtomLoaded (subAtomRel 218 p2RodataBytes p2RodataRelocs) plR ∗ Encaps1CbdRoCtxB plR ∗
        AtomSep.RODataAtomLoaded libcrux_ml_kem_cst16_off80Atom plR ∗
        AtomSep.RODataAtomLoaded libcrux_ml_kem_cst16_off90Atom plR ∗
        AtomSep.RODataAtomLoaded libcrux_ml_kem_cst16_offa0Atom plR ∗
        AtomSep.RODataAtomLoaded libcrux_ml_kem_cst16_offb0Atom plR ∗
        AtomSep.RODataAtomLoaded libcrux_ml_kem_cst16_offd0Atom plR ∗
        AtomSep.RODataAtomLoaded libcrux_ml_kem_cst16_offe0Atom plR ∗
        AtomSep.RODataAtomLoaded libcrux_ml_kem_cst16_offf0Atom plR ∗
        regsOwn (p2RoMidRegs rb plR sp prf0 prf2) ∗
        ptsToUninit (sp + 0x5a0#64) 16 ∗ ptsToUninit (sp + 0x5b0#64) 16 ∗
        uninitSlots16 sp 0x750 15 ∗
        ptsTo (sp + 0x840#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off70Atom.bytes 0)) ∗
        uninitSlots16 sp 0x850 6 ∗
        ptsTo (sp + 0x9b0#64) .full (leBytes128 (word128OfBytesLE prf2 0)) ∗
        ptsToUninit (sp + 0x9c0#64) 16 ∗
        ptsTo (sp + 0x9d0#64) .full (leBytes128 (word128OfBytesLE prf2 32)) ∗
        uninitSlots16 sp 0x9e0 3 ∗
        ptsTo (sp + 0xa10#64) .full (leBytes128 (word128OfBytesLE prf2 96)) ∗
        ptsToUninit (sp + 0xa20#64) 16 ∗
        ptsTo (sp + 0x36c0#64) .full (leBytes128 (word128OfBytesLE prf2 0)) ∗
        ptsTo (sp + 0x36d0#64) .full (leBytes128 (word128OfBytesLE prf2 16)) ∗
        ptsTo (sp + 0x36e0#64) .full (leBytes128 (word128OfBytesLE prf2 32)) ∗
        ptsTo (sp + 0x36f0#64) .full (leBytes128 (word128OfBytesLE prf2 48)) ∗
        ptsTo (sp + 0x3700#64) .full (leBytes128 (word128OfBytesLE prf2 64)) ∗
        ptsTo (sp + 0x3710#64) .full (leBytes128 (word128OfBytesLE prf2 80)) ∗
        ptsTo (sp + 0x3720#64) .full (leBytes128 (word128OfBytesLE prf2 96)) ∗
        ptsTo (sp + 0x3730#64) .full (leBytes128 (word128OfBytesLE prf2 112)) ∗ R) post := by
  intro plR; dsimp only [p2RoMidRegs, uninitSlots16, Encaps1CbdRoCtxB]
  fast_r0_ntt768_to 0x248
  refine exit_subAtomRel 218 0x33f0 0x248 0x3638 p2RodataBytes p2RodataRelocs rfl ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x9b0 .full hprf2).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x36c0 .full hprf2).symm ?_
  refine forget_ptsTo_at (addr := sp + 0x36c0#64) (bs := prf2) ?_
  rw [hprf2]; refine bind_regs (by sep_cancel; exact Entails.refl _) fun rbEnd hrEnd => ?_
  have hrOut : rbEnd = p2OuterRegs rbEnd pl sp 0 := by
    rw [hrEnd]; dsimp only [p2OuterRegs, plR, shiftPlSub]
    simp only [Nat.mul_zero, BitVec.add_zero, BitVec.add_assoc]; rfl
  have hro (atom : AtomSep.ObjLink.ObjDataAtom) (hlen : atom.bytes.length = 16 := by rfl) :
      leBytes128 (word128OfBytesLE atom.bytes 0) = atom.bytes :=
    leBytes128_word128_exact hlen
  refine Reaches.mono_pre ?_ (hcont rbEnd)
  rw [← hrOut]; unfold cbd2CstSlots
  rw [hro libcrux_ml_kem_cst16_off30Atom, hro libcrux_ml_kem_cst16_off40Atom,
      hro libcrux_ml_kem_cst16_off50Atom, hro libcrux_ml_kem_cst16_off60Atom,
      hro libcrux_ml_kem_cst16_off70Atom, hro libcrux_ml_kem_cst16_off80Atom,
      hro libcrux_ml_kem_cst16_off90Atom, hro libcrux_ml_kem_cst16_offa0Atom,
      hro libcrux_ml_kem_cst16_offb0Atom, hro libcrux_ml_kem_cst16_offc0Atom,
      hro libcrux_ml_kem_cst16_offd0Atom, hro libcrux_ml_kem_cst16_offe0Atom,
      hro libcrux_ml_kem_cst16_offf0Atom, hro libcrux_ml_kem_cst16_off100Atom,
      hro libcrux_ml_kem_cst16_off110Atom, hro libcrux_ml_kem_cst16_off120Atom,
      hro libcrux_ml_kem_cst16_off130Atom, hro libcrux_ml_kem_cst16_off140Atom,
      hro libcrux_ml_kem_cst16_off150Atom, hro libcrux_ml_kem_cst16_off160Atom,
      hro libcrux_ml_kem_cst16_off170Atom, hro libcrux_ml_kem_cst16_off180Atom,
      hro libcrux_ml_kem_cst16_off190Atom, hro libcrux_ml_kem_cst16_off1a0Atom]
  sep_cancel

/-- Second half of Phase 2 setup (`+0x33f0 .. +0x3638`): copies opaque 128-B buffers `prf0..2`,
spills `.rodata` `cst16_off30..1a0`, and initializes outer-loop scalar registers. -/
theorem step_ser_p2_rodata {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {prf0 prf1 prf2 descBs : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp} (hsp_align : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp) (hrb_x20 : rb.x20 = sp + 0x10d0#64)
    (hrb_x22 : rb.x22 = sp + 0x30c0#64) (hrb_x29 : rb.x29 = sp + 0x4240#64)
    (hdesc : descBs.length = 32)
    (hprf0 : prf0.length = 128) (hprf1 : prf1.length = 128) (hprf2 : prf2.length = 128)
    (hcont : ∀ rbS : MachineRegs,
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x3638#64)
        (Encaps1LoadedCtx pl ∗ regsOwn (p2OuterRegs rbS pl sp 0) ∗
          ptsTo (sp + 0x5a0#64) .full libcrux_ml_kem_cst16_off1a0Atom.bytes ∗
          ptsTo (sp + 0x5b0#64) .full libcrux_ml_kem_cst16_off190Atom.bytes ∗ cbd2CstSlots sp ∗
          ptsTo (sp + 0x8b0#64) .full prf0 ∗ ptsTo (sp + 0x930#64) .full prf1 ∗
          ptsTo (sp + 0x9b0#64) .full prf2 ∗ ptsToUninit (sp + 0x36c0#64) 128 ∗
          ptsToUninit (sp + 0x3d60#64) 128 ∗ ptsToUninit (sp + 0x40b0#64) 128 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x33f0#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗
        ptsToUninit (sp + 0x5a0#64) 16 ∗ ptsToUninit (sp + 0x5b0#64) 16 ∗
        uninitSlots16 sp 0x750 22 ∗ ptsTo (sp + 0x8b0#64) .full descBs ∗
        uninitSlots16 sp 0x8d0 22 ∗ ptsTo (sp + 0x36c0#64) .full prf2 ∗
        ptsTo (sp + 0x3d60#64) .full prf1 ∗ ptsTo (sp + 0x40b0#64) .full prf0 ∗ R) post := by
  obtain ⟨hRoA, hRoB⟩ := cbdRo_shiftPlSub pl 218 0x33f0
  have hDupRo : Encaps1LoadedCtx pl ⊢
      Encaps1LoadedCtx pl ∗
      Encaps1CbdRoCtxB (shiftPlSub pl (subRelId 218) encapsulate1SerializedAtom.id 0x33f0) ∗
      Encaps1CbdRoCtxA (shiftPlSub pl (subRelId 218) encapsulate1SerializedAtom.id 0x33f0) := by
    refine ((dup_ctx_roData hRoA).trans (AtomSep.sepConj_mono_left _ (dup_ctx_roData hRoB))).trans ?_
    simp only [AtomSep.sepConj_assoc]; exact Entails.refl _
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ hDupRo) ?_
  simp only [AtomSep.sepConj_assoc]
  refine enter_subAtomRel 218 0x33f0 0x248 p2RodataBytes p2RodataRelocs
    (hbs := slice_eq_of_len hP2Slices.2.1) (hbnd := by rw [ser_len]; omega) ?_
  refine forget_ptsTo_at (addr := sp + 0x8b0#64) (bs := descBs) ?_
  rw [hdesc, show (32 : Nat) = 16 + 16 from rfl, sp_uninit_split sp 0x8b0 16 16,
      oct_128_ptsTo sp 0x36c0 .full hprf2]
  dsimp only [uninitSlots16, Encaps1CbdRoCtxA]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_ser_p2_rodata_a rb hsp_align hrb_sp hrb_x20 hrb_x22 hrb_x29 hprf0 hprf1
      fun rbMid hrMid => ?_)
  rw [hrMid]
  refine Reaches.mono_pre (by dsimp only [uninitSlots16]; sep_cancel; exact Entails.refl _)
    (step_ser_p2_rodata_b rb hsp_align hprf2 fun rbS => ?_)
  exact Reaches.mono_pre (by sep_cancel) (hcont rbS)

private theorem step_ser_p2_memset {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Encaps1Placement pl) (rb : MachineRegs) {sp : BitVec 64} {remCap : Nat}
    {dqCoins : Dfrac} {coins : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64) (hcap : 1136 ≤ remCap)
    (hrb_sp : rb.sp = sp) (hrb_x29 : rb.x29 = sp + 0x4240#64) (hcoins : coins.length = 32)
    (hcont : ∀ rbM : MachineRegs,
      rbM.sp = sp → rbM.x22 = sp + 0x30c0#64 → rbM.x29 = sp + 0x4240#64 →
      Reaches onExit
        ((shiftPlSub pl (subRelId 217) encapsulate1SerializedAtom.id 0x3280).atomAddr
          (subAtomRel 217 p2SetupBytes p2SetupRelocs).id + 0x50#64)
        (CodeAtomLoaded (subAtomRel 217 p2SetupBytes p2SetupRelocs)
            (shiftPlSub pl (subRelId 217) encapsulate1SerializedAtom.id 0x3280) ∗
          Encaps1LoadedCtx pl ∗ regsOwn rbM ∗ StackBelow sp remCap ∗
          ptsTo (sp + 0x1ab0#64) dqCoins coins ∗
          ptsTo (sp + 0x2cd0#64) .full (List.replicate 960 0#8) ∗
          ptsTo (sp + 0x3090#64) .full (leBytes128 (word128OfBytesLE coins 0)) ∗
          ptsTo (sp + 0x30a0#64) .full (leBytes128 (word128OfBytesLE coins 16)) ∗
          ptsTo (sp + 0x30b0#64) .full [0#8] ∗
          ptsTo (sp + 0x30c0#64) .full (List.replicate 1536 0#8) ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x3280#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp remCap ∗
        ptsTo (sp + 0x1ab0#64) dqCoins coins ∗ ptsToUninit (sp + 0x2cd0#64) 960 ∗
        ptsToUninit (sp + 0x3090#64) 16 ∗ ptsToUninit (sp + 0x30a0#64) 16 ∗
        ptsToUninit (sp + 0x30b0#64) 1 ∗ ptsToUninit (sp + 0x30c0#64) 1536 ∗ R) post := by
  rw [show rb = { rb with sp := sp, x29 := sp + 0x4240#64 } by cases rb; simp_all]
  refine enter_subAtomRel 217 0x3280 0x170 p2SetupBytes p2SetupRelocs
    (hbs := slice_eq_of_len hP2Slices.1) (hbnd := by rw [ser_len]; omega) ?_
  fast_r0_sym_block_to 0x10
  have hven_10 : (shiftPlSub pl (subRelId 217) encapsulate1SerializedAtom.id 0x3280).veneerAt
      (subAtomRel 217 p2SetupBytes p2SetupRelocs).id 0x10 = none := hpl.ven_3290
  have hcall_memset := AbiCallOk.mono_ctx (ctx_memset pl)
    (memset_uninit_sym_ok (onExit := onExit) hpl.sym_memset)
  rw [show pl.symAddr "memset" =
      (shiftPlSub pl (subRelId 217) encapsulate1SerializedAtom.id 0x3280).symAddr "memset"
    from rfl] at hcall_memset
  sym_call hcall_memset; fast_r0_sym_block_to 0x4c
  have hven_4c : (shiftPlSub pl (subRelId 217) encapsulate1SerializedAtom.id 0x3280).veneerAt
      (subAtomRel 217 p2SetupBytes p2SetupRelocs).id 0x4c = none := hpl.ven_32cc
  sym_call hcall_memset
  refine bind_regs (by sep_cancel; exact Entails.refl _) fun rbM hrM => ?_
  exact Reaches.mono_pre (by sep_cancel)
    (hcont rbM (by rw [hrM]) (by rw [hrM]) (by rw [hrM]))

private theorem step_ser_p2_prf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Encaps1Placement pl) (hk : KeccakNeonContracts pl)
    (rb : MachineRegs) {sp : BitVec 64} {remCap : Nat}
    {coins : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64) (hcap : 1136 ≤ remCap)
    (hrb_sp : rb.sp = sp) (hrb_x22 : rb.x22 = sp + 0x30c0#64)
    (hrb_x29 : rb.x29 = sp + 0x4240#64) (hcoins : coins.length = 32)
    (hcont : ∀ rbK : MachineRegs,
      rbK.sp = sp → rbK.x20 = sp + 0x10d0#64 →
      rbK.x22 = sp + 0x30c0#64 → rbK.x29 = sp + 0x4240#64 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x33f0#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rbK ∗ StackBelow sp remCap ∗
          ptsTo (sp + 0x8b0#64) .full
            (keccakSlicePairBytes (sp + 0x3fb2#64) (coins.length + 1)
              (sp + 0x3fb2#64) (coins.length + 1)) ∗
          ptsTo (sp + 0x10d0#64) .full (shake256List 128 (coins ++ [2#8])) ∗
          ptsTo (sp + 0x3090#64) .full coins ∗
          ptsTo (sp + 0x36c0#64) .full (shake256List 128 (coins ++ [2#8])) ∗
          ptsTo (sp + 0x3d60#64) .full (shake256List 128 (coins ++ [1#8])) ∗
          ptsTo (sp + 0x3f70#64) .full (coins ++ [0#8]) ∗
          ptsTo (sp + 0x3f91#64) .full (coins ++ [1#8]) ∗
          ptsTo (sp + 0x3fb2#64) .full (coins ++ [2#8]) ∗
          ptsTo (sp + 0x40b0#64) .full (shake256List 128 (coins ++ [0#8])) ∗ R) post) :
    Reaches onExit
      ((shiftPlSub pl (subRelId 217) encapsulate1SerializedAtom.id 0x3280).atomAddr
        (subAtomRel 217 p2SetupBytes p2SetupRelocs).id + 0x50#64)
      (CodeAtomLoaded (subAtomRel 217 p2SetupBytes p2SetupRelocs)
          (shiftPlSub pl (subRelId 217) encapsulate1SerializedAtom.id 0x3280) ∗
        Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp remCap ∗
        ptsToUninit (sp + 0x8b0#64) 8 ∗ ptsToUninit (sp + 0x8b8#64) 8 ∗
        ptsToUninit (sp + 0x8c0#64) 8 ∗ ptsToUninit (sp + 0x8c8#64) 8 ∗
        ptsToUninit (sp + 0x10d0#64) 8 ∗ ptsToUninit (sp + 0x10d8#64) 8 ∗
        ptsToUninit (sp + 0x10e0#64) 8 ∗ ptsToUninit (sp + 0x10e8#64) 8 ∗
        ptsToUninit (sp + 0x10f0#64) 96 ∗
        ptsTo (sp + 0x3090#64) .full (leBytes128 (word128OfBytesLE coins 0)) ∗
        ptsTo (sp + 0x30a0#64) .full (leBytes128 (word128OfBytesLE coins 16)) ∗
        uninitSlots16 sp 0x36c0 8 ∗ uninitSlots16 sp 0x3d60 8 ∗
        ptsToUninit (sp + 0x3f70#64) 16 ∗ ptsToUninit (sp + 0x3f80#64) 16 ∗
        ptsToUninit (sp + 0x3f90#64) 1 ∗ ptsToUninit (sp + 0x3f91#64) 16 ∗
        ptsToUninit (sp + 0x3fa1#64) 16 ∗ ptsToUninit (sp + 0x3fb1#64) 1 ∗
        ptsToUninit (sp + 0x3fb2#64) 16 ∗ ptsToUninit (sp + 0x3fc2#64) 16 ∗
        ptsToUninit (sp + 0x3fd2#64) 1 ∗ uninitSlots16 sp 0x40b0 8 ∗ R) post := by
  have hm0 : (coins ++ [0#8]).length = 33 := by simp [hcoins]
  have hm1 : (coins ++ [1#8]).length = 33 := by simp [hcoins]
  have hm2 : (coins ++ [2#8]).length = 33 := by simp [hcoins]
  have hp0_bnd : (sp + 0x3f70#64).toNat + (coins ++ [0#8]).length ≤ 2 ^ 64 := by rw [hm0]; bv_omega
  have hp1_bnd : (sp + 0x3f91#64).toNat + (coins ++ [1#8]).length ≤ 2 ^ 64 := by rw [hm1]; bv_omega
  have hp2_bnd : (sp + 0x3fb2#64).toNat + (coins ++ [2#8]).length ≤ 2 ^ 64 := by rw [hm2]; bv_omega
  rw [show rb = { rb with sp := sp, x22 := sp + 0x30c0#64, x29 := sp + 0x4240#64 } by
        cases rb; simp_all]
  dsimp only [uninitSlots16]; fast_r0_sym_block_to 0x13c
  have hven_13c : (shiftPlSub pl (subRelId 217) encapsulate1SerializedAtom.id 0x3280).veneerAt
      (subAtomRel 217 p2SetupBytes p2SetupRelocs).id 0x13c = none := hpl.ven_33bc
  refine forget_zero8_sp sp 0x40b0 ?_; refine forget_zero8_sp sp 0x3d60 ?_
  refine forget_zero8_sp sp 0x36c0 ?_
  refine rw_sep_at (coins_msg33_sp sp 0x3f70 0#8 hcoins) ?_
  refine rw_sep_at (coins_msg33_sp sp 0x3f91 1#8 hcoins) ?_
  refine rw_sep_at (coins_msg33_sp sp 0x3fb2 2#8 hcoins) ?_
  refine rw_sep_at (slicePair_sp sp 0x10d0 (sp + 0x3f70#64) (sp + 0x3f91#64) hcoins) ?_
  have hcall_k01 := AbiCallOk.mono_ctx (ctx_keccak pl)
    (hk.keccak2_136_1f_ok onExit 128 .full .full .full
      (sp + 0x3f70#64) (sp + 0x3f91#64) (coins ++ [0#8]) (coins ++ [1#8]))
  rw [show pl.atomAddr keccak2_136_1fAtom.id =
      (shiftPlSub pl (subRelId 217) encapsulate1SerializedAtom.id 0x3280).atomAddr
        keccak2_136_1fAtom.id from rfl] at hcall_k01
  sym_call hcall_k01
  generalize shake256List 128 (coins ++ [0#8]) = prf0 at hcont ⊢
  generalize shake256List 128 (coins ++ [1#8]) = prf1 at hcont ⊢
  fast_r0_sym_block_to 0x16c
  have hven_16c : (shiftPlSub pl (subRelId 217) encapsulate1SerializedAtom.id 0x3280).veneerAt
      (subAtomRel 217 p2SetupBytes p2SetupRelocs).id 0x16c = none := hpl.ven_33ec
  refine rw_sep_at (slicePair_sp sp 0x8b0 (sp + 0x3fb2#64) (sp + 0x3fb2#64) hcoins) ?_
  refine forget_ptsTo_at (addr := sp + 0x10d0#64)
    (bs := keccakSlicePairBytes (sp + 0x3f70#64) (coins.length + 1)
      (sp + 0x3f91#64) (coins.length + 1)) ?_
  rw [KeccakNeonSpec.keccakSlicePairBytes_length]
  refine rw_sep_at (sp_uninit_split sp 0x10d0 32 96).symm ?_
  have hcall_k2 := AbiCallOk.mono_ctx (ctx_keccak pl)
    (hk.keccak2_136_1f_single_ok onExit 128 .full .full (sp + 0x3fb2#64) (coins ++ [2#8]))
  rw [show pl.atomAddr keccak2_136_1fAtom.id =
      (shiftPlSub pl (subRelId 217) encapsulate1SerializedAtom.id 0x3280).atomAddr
        keccak2_136_1fAtom.id from rfl] at hcall_k2
  sym_call hcall_k2
  generalize shake256List 128 (coins ++ [2#8]) = prf2 at hcont ⊢
  generalize keccakSlicePairBytes (sp + 0x3fb2#64) (coins.length + 1)
    (sp + 0x3fb2#64) (coins.length + 1) = descBs at hcont ⊢
  refine exit_subAtomRel 217 0x3280 0x170 0x33f0 p2SetupBytes p2SetupRelocs rfl ?_
  refine rw_sep_at (coins_pair_sp sp 0x3090 .full hcoins).symm ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) fun rbK hrK => ?_
  exact Reaches.mono_pre (by sep_cancel)
    (hcont rbK (by rw [hrK]) (by rw [hrK]) (by rw [hrK]) (by rw [hrK]))

section P2Setup

attribute [local irreducible] uninitSlots16

/-- Phase 2 setup (`+0x3280 .. +0x3638`): zeroes `ct1` (`960` B) and `rHat` (`1,536` B), copies
`coins` to `sp + 0x3090`, runs `2 × keccak2_136_1f` (`SHAKE-256` on `coins || [0..2]`), copies
the `3 × 128` PRF bytes to `sp + 0x8b0 .. sp + 0xa30`, spills `.rodata` `cst16_off30..1a0`, and
initializes outer-loop scalar registers at `+0x3638`. -/
theorem step_ser_p2_setup {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Encaps1Placement pl) (hk : KeccakNeonContracts pl)
    (rb : MachineRegs) {sp : BitVec 64} {remCap : Nat} {dqCoins : Dfrac}
    {coins : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64) (hcap : 1136 ≤ remCap)
    (hrb_sp : rb.sp = sp) (hrb_x29 : rb.x29 = sp + 0x4240#64) (hcoins : coins.length = 32)
    (hcont : ∀ rbS : MachineRegs,
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x3638#64)
        (Encaps1LoadedCtx pl ∗ regsOwn (p2OuterRegs rbS pl sp 0) ∗ StackBelow sp remCap ∗
          ptsTo (sp + 0x5a0#64) .full libcrux_ml_kem_cst16_off1a0Atom.bytes ∗
          ptsTo (sp + 0x5b0#64) .full libcrux_ml_kem_cst16_off190Atom.bytes ∗
          ptsToUninit (sp + 0x5c0#64) 0x190 ∗ cbd2CstSlots sp ∗
          ptsTo (sp + 0x8b0#64) .full (shake256List 128 (coins ++ [0#8])) ∗
          ptsTo (sp + 0x930#64) .full (shake256List 128 (coins ++ [1#8])) ∗
          ptsTo (sp + 0x9b0#64) .full (shake256List 128 (coins ++ [2#8])) ∗
          ptsToUninit (sp + 0xa30#64) 0x6a0 ∗ ptsToUninit (sp + 0x10d0#64) 0x200 ∗
          ptsTo (sp + 0x1ab0#64) dqCoins coins ∗
          ptsTo (sp + 0x2cd0#64) .full (List.replicate 960 0#8) ∗
          ptsTo (sp + 0x3090#64) .full coins ∗ ptsToUninit (sp + 0x30b0#64) 16 ∗
          ptsToUninit (sp + 0x30c0#64) 0x200 ∗ ptsToUninit (sp + 0x32c0#64) 0x200 ∗
          ptsToUninit (sp + 0x34c0#64) 0x200 ∗ ptsToUninit (sp + 0x36c0#64) 0xb38 ∗
          ptsToUninit (sp + 0x41f8#64) 8 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x3280#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp remCap ∗
        ptsToUninit (sp + 0x5a0#64) 0xd30 ∗ ptsTo (sp + 0x1ab0#64) dqCoins coins ∗
        ptsToUninit (sp + 0x2cd0#64) 0x1530 ∗ R) post := by
  have hprf0_len : (shake256List 128 (coins ++ [0#8])).length = 128 := shake256List_length 128 _
  have hprf1_len : (shake256List 128 (coins ++ [1#8])).length = 128 := shake256List_length 128 _
  have hprf2_len : (shake256List 128 (coins ++ [2#8])).length = 128 := shake256List_length 128 _
  have hm0 : (coins ++ [0#8]).length = 33 := by simp [hcoins]
  have hm1 : (coins ++ [1#8]).length = 33 := by simp [hcoins]
  have hm2 : (coins ++ [2#8]).length = 33 := by simp [hcoins]
  rw [split_uninit_0x5a0 sp, split_uninit_0x2cd0 sp]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_ser_p2_memset hpl rb hsp_align hsp_bnd hcap hrb_sp hrb_x29 hcoins
      fun rbM hspM hx22M hx29M => ?_)
  generalize hz960 : List.replicate 960 0#8 = z960 at hcont ⊢
  generalize hz1536 : List.replicate 1536 0#8 = z1536 at ⊢
  have hz1536_len : z1536.length = 1536 := by rw [← hz1536, List.length_replicate]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_ser_p2_prf hpl hk rbM hsp_align hsp_bnd hcap hspM hx22M hx29M hcoins
      fun rbK hspK hx20K hx22K hx29K => ?_)
  generalize shake256List 128 (coins ++ [0#8]) = prf0 at hprf0_len hcont ⊢
  generalize shake256List 128 (coins ++ [1#8]) = prf1 at hprf1_len hcont ⊢
  generalize shake256List 128 (coins ++ [2#8]) = prf2 at hprf2_len hcont ⊢
  refine forget_ptsTo_at (addr := sp + 0x10d0#64) (bs := prf2) ?_
  refine forget_ptsTo_at (addr := sp + 0x30b0#64) (bs := [0#8]) ?_
  refine forget_ptsTo_at (addr := sp + 0x30c0#64) (bs := z1536) ?_
  refine forget_ptsTo_at (addr := sp + 0x3f70#64) (bs := coins ++ [0#8]) ?_
  refine forget_ptsTo_at (addr := sp + 0x3f91#64) (bs := coins ++ [1#8]) ?_
  refine forget_ptsTo_at (addr := sp + 0x3fb2#64) (bs := coins ++ [2#8]) ?_
  rw [hprf2_len, hm0, hm1, hm2, List.length_singleton, hz1536_len]
  refine rw_sep_at (sp_uninit_split sp 0x10d0 128 0x180).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x30b0 1 15).symm ?_
  refine rw_sep_at (show ptsToUninit (sp + 0x30c0#64) 1536 =
      (ptsToUninit (sp + 0x30c0#64) 0x200 ∗ ptsToUninit (sp + 0x32c0#64) 0x200 ∗
       ptsToUninit (sp + 0x34c0#64) 0x200) by
    rw [show (1536 : Nat) = 0x200 + 0x400 from rfl, sp_uninit_split sp 0x30c0 0x200 0x400,
        show (0x400 : Nat) = 0x200 + 0x200 from rfl, sp_uninit_split sp 0x32c0 0x200 0x200]) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_ser_p2_rodata rbK hsp_align hspK hx20K hx22K hx29K
      (KeccakNeonSpec.keccakSlicePairBytes_length _ _ _ _)
      hprf0_len hprf1_len hprf2_len fun rbS => ?_)
  refine rw_sep_at (sp_uninit_split sp 0x36c0 128 0x620).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x36c0 0x6a0 128).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x36c0 0x720 0x190).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x36c0 0x8b0 33).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x36c0 0x8d1 33).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x36c0 0x8f2 33).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x36c0 0x913 0xdd).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x36c0 0x9f0 128).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x36c0 0xa70 0xc8).symm ?_
  exact Reaches.mono_pre (by sep_cancel) (hcont rbS)

end P2Setup

private theorem foldl_or_lanes8 (f : Nat → BitVec 8) :
    ∀ (n k : Nat), k < 128 →
      ((List.range n).foldl (fun acc j => acc ||| ((f j).zeroExtend 128 <<< (8 * j))) 0#128).getLsbD k =
        if k / 8 < n then (f (k / 8)).getLsbD (k % 8) else false := by
  intro n; induction n with
  | zero => intros; simp
  | succ n ih =>
    intro k hk; rw [List.range_succ, List.foldl_append]
    simp only [List.foldl, BitVec.getLsbD_or, ih k hk, BitVec.getLsbD_shiftLeft,
      BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
    by_cases hkn : k / 8 = n
    · have hle : ¬8 * n > k := by omega
      have hlt : k / 8 < n + 1 := by omega
      have hnlt : ¬k / 8 < n := by omega
      have hsub : k - 8 * n = k % 8 := by omega
      have hm128 : k % 8 < 128 := by omega
      simp [hle, hk, hkn, hsub, hm128]
    · by_cases hlt : k / 8 < n
      · have hlt1 : k / 8 < n + 1 := by omega
        have hgt : 8 * n > k := by omega
        simp [hlt, hlt1, hgt]
      · have hn1 : ¬k / 8 < n + 1 := by omega
        have hge8 : 8 ≤ k - 8 * n := by omega
        simp [hlt, hn1, BitVec.getLsbD_of_ge _ _ hge8]

private theorem getSimdLane8_eq (v : BitVec 128) (j : Nat) (hj : j < 16) :
    Arm64.getSimdLane v 8 j = (lane8 v ⟨j, hj⟩).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have hm : ((1#128 <<< 8) - 1#128).getLsbD b = decide (b < 8) := by
    have : ((1#128 <<< 8) - 1#128) = 0xff#128 := by decide
    rw [this]; revert hb; revert b; decide
  simp only [Arm64.getSimdLane, lane8, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hb,
    decide_true, Bool.true_and, hm]
  by_cases hb8 : b < 8 <;> simp [hb8, Nat.mul_comm j 8]

private theorem lane8_deinterleave4 (c0 c1 c2 c3 : BitVec 128) (r : Nat) (hr : r < 4) (e : Fin 16) :
    lane8 (Arm64.simdDeinterleaveReg true 0#2 4 r c0 c1 c2 c3) e =
      let ch := match e.val / 4 with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3
      lane8 ch ⟨4 * (e.val % 4) + r, by omega⟩ := by
  have hf : Arm64.simdDeinterleaveReg true 0#2 4 r c0 c1 c2 c3 =
      (List.range 16).foldl (fun acc j =>
        acc ||| ((lane8 (match (j * 4 + r) / 16 with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3)
          ⟨(j * 4 + r) % 16, by omega⟩).zeroExtend 128 <<< (8 * j))) 0#128 := by
    change (List.range 16).foldl (fun acc j =>
      let idx := j * 4 + r
      let ch := match idx / 16 with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3
      acc ||| (Arm64.getSimdLane ch 8 (idx % 16) <<< (j * 8))) 0#128 = _
    congr 1; funext acc j; dsimp only
    rw [getSimdLane8_eq _ _ (by omega), Nat.mul_comm j 8]
  rw [hf]; apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [lane8, BitVec.getLsbD_extractLsb', foldl_or_lanes8 _ 16 (8 * e.val + b) (by omega)]
  have hdiv : (8 * e.val + b) / 8 = e.val := by omega
  have hmod : (8 * e.val + b) % 8 = b := by omega
  have hq : (e.val * 4 + r) / 16 = e.val / 4 := by omega
  have hr_mod : (e.val * 4 + r) % 16 = 4 * (e.val % 4) + r := by omega
  simp only [hb, decide_true, Bool.true_and, hdiv, e.isLt, ↓reduceIte, hmod, hq, hr_mod]

private theorem lane32_eq_bytes4 (v : BitVec 128) (m : Fin 4) :
    lane32 v m =
      lane8 v ⟨4 * m.val + 3, by omega⟩ ++ lane8 v ⟨4 * m.val + 2, by omega⟩ ++
      lane8 v ⟨4 * m.val + 1, by omega⟩ ++ lane8 v ⟨4 * m.val, by omega⟩ := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [lane32, lane8, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.sub_sub, hk,
    decide_true, Bool.true_and]
  by_cases h8 : k < 8
  · simp [h8]; congr 1; omega
  · by_cases h16 : k < 16
    · have hk8 : k - 8 < 8 := by omega
      simp [h8, hk8]; congr 1; omega
    · by_cases h24 : k < 24
      · have hk8 : ¬k - 8 < 8 := by omega
        have hk16 : k - 16 < 8 := by omega
        simp [h8, hk8, hk16]; congr 1; omega
      · have hk8 : ¬k - 8 < 8 := by omega
        have hk16 : ¬k - 16 < 8 := by omega
        have hk24 : k - 24 < 8 := by omega
        simp [h8, hk8, hk16, hk24]; congr 1; omega

private theorem pack_bytes4_or (b3 b2 b1 b0 : BitVec 8) :
    (((0#8 ++ 0#8 ++ 0#8 ++ b1) <<< 8) ||| (0#8 ++ 0#8 ++ 0#8 ++ b0)) |||
      (((0#8 ++ 0#8 ++ 0#8 ++ b2) <<< 16) ||| ((0#8 ++ 0#8 ++ 0#8 ++ b3) <<< 24)) =
      b3 ++ b2 ++ b1 ++ b0 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hk32 : k < 32 := hk
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append,
    BitVec.getLsbD_zero, Nat.sub_sub, hk32, decide_true, Bool.true_and]
  by_cases h8 : k < 8
  · have h16 : 16 > k := by omega
    have h24 : 24 > k := by omega
    simp [h8, h16, h24, BitVec.getLsbD_eq_getElem]
  · by_cases h16 : k < 16
    · have hs8 : k - 8 < 8 := by omega
      simp [h8, hs8, show 16 > k by omega, show 24 > k by omega, BitVec.getLsbD_eq_getElem]
    · by_cases h24 : k < 24
      · have hk16 : ¬16 > k := by omega
        have hs8 : ¬k - 8 < 8 := by omega
        have hs16 : k - 16 < 8 := by omega
        simp [h8, hk16, hs8, hs16, show 24 > k by omega, BitVec.getLsbD_eq_getElem]
      · have hk16 : ¬16 > k := by omega
        have hk24 : ¬24 > k := by omega
        have hs8 : ¬k - 8 < 8 := by omega
        have hs16 : ¬k - 16 < 8 := by omega
        have hs24 : k - 24 < 8 := by omega
        simp [h8, hk16, hk24, hs8, hs16, hs24, BitVec.getLsbD_eq_getElem]

theorem stageA_repack (c0 c1 c2 c3 : BitVec 128) :
    let d0 := Arm64.simdDeinterleaveReg true 0#2 4 0 c0 c1 c2 c3
    let d1 := Arm64.simdDeinterleaveReg true 0#2 4 1 c0 c1 c2 c3
    let d2 := Arm64.simdDeinterleaveReg true 0#2 4 2 c0 c1 c2 c3
    let d3 := Arm64.simdDeinterleaveReg true 0#2 4 3 c0 c1 c2 c3
    let m0 := 0xffffff03ffffff02ffffff01ffffff00#128
    let m1 := 0xffffff07ffffff06ffffff05ffffff04#128
    let m2 := 0xffffff0bffffff0affffff09ffffff08#128
    let m3 := 0xffffff0fffffff0effffff0dffffff0c#128
    (((simdShl4s (simdTbl16b d1 m0) 8 ||| simdTbl16b d0 m0) |||
       (simdShl4s (simdTbl16b d2 m0) 16 ||| simdShl4s (simdTbl16b d3 m0) 24)) = c0) ∧
    (((simdShl4s (simdTbl16b d1 m1) 8 ||| simdTbl16b d0 m1) |||
       (simdShl4s (simdTbl16b d2 m1) 16 ||| simdShl4s (simdTbl16b d3 m1) 24)) = c1) ∧
    (((simdShl4s (simdTbl16b d1 m2) 8 ||| simdTbl16b d0 m2) |||
       (simdShl4s (simdTbl16b d2 m2) 16 ||| simdShl4s (simdTbl16b d3 m2) 24)) = c2) ∧
    (((simdShl4s (simdTbl16b d1 m3) 8 ||| simdTbl16b d0 m3) |||
       (simdShl4s (simdTbl16b d2 m3) 16 ||| simdShl4s (simdTbl16b d3 m3) 24)) = c3) := by
  intro d0 d1 d2 d3 m0 m1 m2 m3
  have hor32 (a b : BitVec 128) (m : Fin 4) : lane32 (a ||| b) m = lane32 a m ||| lane32 b m := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [lane32, hk]
  have hmask (mask : BitVec 128) (base : Nat) (hbase : base + 4 ≤ 16)
      (hm : ∀ m : Fin 4, (lane8 mask ⟨4 * m.val, by omega⟩).toNat = base + m.val ∧
        16 ≤ (lane8 mask ⟨4 * m.val + 1, by omega⟩).toNat ∧
        16 ≤ (lane8 mask ⟨4 * m.val + 2, by omega⟩).toNat ∧
        16 ≤ (lane8 mask ⟨4 * m.val + 3, by omega⟩).toNat)
      (d : BitVec 128) (m : Fin 4) :
      lane32 (simdTbl16b d mask) m = 0#8 ++ 0#8 ++ 0#8 ++ lane8 d ⟨base + m.val, by omega⟩ := by
    rw [lane32_eq_bytes4]; simp only [simdTbl16b, lane8_pack16x8]
    obtain ⟨h0, h1, h2, h3⟩ := hm m
    split_ifs <;> try omega
    congr 2; ext; exact h0
  have hm0 := hmask m0 0 (by decide) (by decide)
  have hm1 := hmask m1 4 (by decide) (by decide)
  have hm2 := hmask m2 8 (by decide) (by decide)
  have hm3 := hmask m3 12 (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    apply ext_lane32; refine fin4_cases ?_ ?_ ?_ ?_ <;> (
      simp only [hor32, Ntt768SimdBase.lane32_simdShl4s, hm0, hm1, hm2, hm3, pack_bytes4_or]
      dsimp only [d0, d1, d2, d3]
      rw [lane8_deinterleave4 c0 c1 c2 c3 3 (by decide),
          lane8_deinterleave4 c0 c1 c2 c3 2 (by decide),
          lane8_deinterleave4 c0 c1 c2 c3 1 (by decide),
          lane8_deinterleave4 c0 c1 c2 c3 0 (by decide),
          lane32_eq_bytes4]
      rfl))

end

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0
