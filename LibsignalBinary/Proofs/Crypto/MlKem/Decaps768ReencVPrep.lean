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
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep -- proof-setup: allow-public-import
meta import Lean
meta import ProofLib
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Decode1
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVPure

/-!
# `ReencV` Preparation Block `[0xb814 .. 0xbc84]` (`Decaps768ReencVPrep`)

Copies the spilled `e2` polynomial (`32 × 16` B) from `sp + 0x590 .. 0x7b0` into
`sp + 0x6000 .. 0x6200` and computes `Decompress_1(m')` (`PolyBounded16 3328`) from the spilled
`m'` bytes at `sp + 0x08 .. 0x88`, writing vectors `0..27` to `sp + 0x4b60 .. 0x4d20` and holding
vectors `28..31` in `v3, v4, v1, v2` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVPrep

private meta def evalVPrepNat? (e : Lean.Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  match ec with
  | .lit (.natVal n) => some n
  | _ =>
    if ec.isAppOfArity ``OfNat.ofNat 3 then
      match (ec.getArg! 1).cleanupAnnotations with
      | .lit (.natVal n) => some n
      | _ => none
    else none

private meta def evalVPrepBv32? (e : Lean.Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``BitVec.ofNat 2 then
    if evalVPrepNat? (ec.getArg! 0) == some 32 then evalVPrepNat? (ec.getArg! 1) else none
  else if ec.isAppOfArity ``OfNat.ofNat 3 then
    evalVPrepNat? (ec.getArg! 1)
  else none

private theorem vprep_fast_word32_eq {xs : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off xs) = w) :
    AsmCore.word32OfBytesLE xs off = w := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]; exact h

private theorem vprep_fast_len_eq {xs : List (BitVec 8)} {n : Nat}
    (h : AtomSep.Process.fastLenBytes xs = n) :
    xs.length = n := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; exact h

private meta partial def rewriteVPrepStepProof (e : Lean.Expr) :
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
             (evalVPrepNat? offExpr).isSome then
            let bv32Ty := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 32)
            let hFast ← Lean.Meta.mkExpectedTypeHint
              (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) bv32Ty rhs)
              (← Lean.Meta.mkEq (Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.headWord4)
                (Lean.mkApp2 (Lean.mkConst ``AtomSep.Process.fastDropBytes) offExpr bsArg)) rhs)
            return Lean.mkAppN (Lean.mkConst ``vprep_fast_word32_eq) #[bsArg, offExpr, rhs, hFast]
        else if lhsC.isAppOfArity ``List.length 2 then
          let bsArg := lhsC.getArg! 1
          if !bsArg.hasLooseBVars && !bsArg.hasFVar && !rhs.hasLooseBVars &&
             (evalVPrepNat? rhs).isSome then
            let hFast ← Lean.Meta.mkExpectedTypeHint
              (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) rhs)
              (← Lean.Meta.mkEq (Lean.mkApp (Lean.mkConst ``AtomSep.Process.fastLenBytes) bsArg) rhs)
            return Lean.mkAppN (Lean.mkConst ``vprep_fast_len_eq) #[bsArg, rhs, hFast]
        else if lhsC.isAppOfArity ``Arm64.decode 1 then
          let wArg := lhsC.getArg! 0
          if let some wNat := evalVPrepBv32? wArg then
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
      let f' ← rewriteVPrepStepProof f
      let a' ← rewriteVPrepStepProof a
      return e.updateApp! f' a'
    | .lam _ t b _ =>
      let b' ← rewriteVPrepStepProof b
      return e.updateLambdaE! t b'
    | .letE _ t v b _ =>
      let v' ← rewriteVPrepStepProof v
      let b' ← rewriteVPrepStepProof b
      return e.updateLetE! t v' b'
    | .mdata _ b =>
      let b' ← rewriteVPrepStepProof b
      return e.updateMData! b'
    | _ => return e

local syntax (name := fastDecapsStepsTo) "fast_decaps_steps " "to " num : tactic

@[local tactic fastDecapsStepsTo]
private meta def elabFastDecapsStepsTo : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_decaps_steps to $stopTok:num) => do
    let g ← Lean.Elab.Tactic.getMainGoal
    let mSeg ← g.withContext do
      Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
    Lean.Elab.Tactic.setGoals [mSeg.mvarId!]
    Lean.Elab.Tactic.evalTactic (← `(tactic| decaps_fast_steps to $stopTok))
    let remaining ← Lean.Elab.Tactic.getGoals
    g.withContext do
      let prf ← Lean.instantiateMVars mSeg
      let prfFast ← (rewriteVPrepStepProof prf).run
      g.assign prfFast
    Lean.Elab.Tactic.setGoals remaining
  | _ => Lean.Elab.throwUnsupportedSyntax

public section

open Arm64 (leBytes32 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Dfrac Entails MachineRegs Reaches regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (
  AtomId CodeAtom RelocSite LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_noRelocs
)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
  libcrux_ml_kem_cst16_off5c0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16 decodeAndDecompress)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  dup8x16 PolyVec128 ext_lane16 fin8_cases lane16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdSshl8h simdCmeqZero8h lane16_simdSshl8h simdSshlElem16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress (decodeAndDecompress_poly16_spec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Decode1 (byteDecodeRaw_lt_two_pow)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom zetasAtom decapsulateNeonAtom_len decapsRodata16Ids
  Decaps768Placement Decaps768LoadedCtx Decaps768RodataCtx Decaps768RodataMisc16Ctx
  poly16ToBytes vec32SlotsFrom ptsTo_vec32ToBytes_eq_slots16
  uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc (
  subRelId subAtomRel shiftPlSub shiftPlSub_resolve_atom codeAtomLoaded_subslice
  with_decaps_subAtomRel
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVPure (
  hwDecompress1ByteVec hwDecompress1ByteVec_eq_polyVec128
)

/-! ## 1. Spilled `m'` Stack Layout (`sp + 0x08 .. 0x88`) -/

@[expose] def mWord (m' : List (BitVec 8)) (i : Nat) : BitVec 32 :=
  (m'.getD i 0#8).zeroExtend 32

@[expose] def mSpillSlotsA (sp : BitVec 64) (m' : List (BitVec 8)) : SepProp :=
  ptsTo (sp + 0x08#64) .full (leBytes32 (mWord m' 1) ++ leBytes32 (mWord m' 0)) ∗
  ptsTo (sp + 0x10#64) .full (leBytes32 (mWord m' 3) ++ leBytes32 (mWord m' 2)) ∗
  ptsTo (sp + 0x18#64) .full (leBytes32 (mWord m' 4)) ∗
  ptsTo (sp + 0x1c#64) .full (leBytes32 (mWord m' 5)) ∗
  ptsTo (sp + 0x20#64) .full (leBytes32 (mWord m' 7) ++ leBytes32 (mWord m' 6)) ∗
  ptsTo (sp + 0x28#64) .full (leBytes32 (mWord m' 8) ++ leBytes32 (mWord m' 9)) ∗
  ptsTo (sp + 0x30#64) .full (leBytes32 (mWord m' 11) ++ leBytes32 (mWord m' 10)) ∗
  ptsTo (sp + 0x38#64) .full (leBytes32 (mWord m' 12) ++ leBytes32 (mWord m' 13))

@[expose] def mSpillSlotsB (sp : BitVec 64) (m' : List (BitVec 8)) : SepProp :=
  ptsTo (sp + 0x40#64) .full (leBytes32 (mWord m' 14) ++ leBytes32 (mWord m' 15)) ∗
  ptsTo (sp + 0x48#64) .full (leBytes32 (mWord m' 17) ++ leBytes32 (mWord m' 16)) ∗
  ptsTo (sp + 0x50#64) .full (leBytes32 (mWord m' 18) ++ leBytes32 (mWord m' 19)) ∗
  ptsTo (sp + 0x58#64) .full (leBytes32 (mWord m' 21) ++ leBytes32 (mWord m' 20)) ∗
  ptsTo (sp + 0x60#64) .full (leBytes32 (mWord m' 22) ++ leBytes32 (mWord m' 23)) ∗
  ptsTo (sp + 0x68#64) .full (leBytes32 (mWord m' 25) ++ leBytes32 (mWord m' 24)) ∗
  ptsTo (sp + 0x70#64) .full (leBytes32 (mWord m' 29)) ∗
  ptsTo (sp + 0x74#64) .full (leBytes32 (mWord m' 26) ++ leBytes32 (mWord m' 27)) ∗
  ptsTo (sp + 0x7c#64) .full (leBytes32 (mWord m' 31) ++ leBytes32 (mWord m' 30)) ∗
  ptsTo (sp + 0x84#64) .full (leBytes32 (mWord m' 28))

@[expose] def mSpillSlots (sp : BitVec 64) (m' : List (BitVec 8)) : SepProp :=
  ptsTo (sp + 0x08#64) .full (leBytes32 (mWord m' 1) ++ leBytes32 (mWord m' 0)) ∗
  ptsTo (sp + 0x10#64) .full (leBytes32 (mWord m' 3) ++ leBytes32 (mWord m' 2)) ∗
  ptsTo (sp + 0x18#64) .full (leBytes32 (mWord m' 4)) ∗
  ptsTo (sp + 0x1c#64) .full (leBytes32 (mWord m' 5)) ∗
  ptsTo (sp + 0x20#64) .full (leBytes32 (mWord m' 7) ++ leBytes32 (mWord m' 6)) ∗
  ptsTo (sp + 0x28#64) .full (leBytes32 (mWord m' 8) ++ leBytes32 (mWord m' 9)) ∗
  ptsTo (sp + 0x30#64) .full (leBytes32 (mWord m' 11) ++ leBytes32 (mWord m' 10)) ∗
  ptsTo (sp + 0x38#64) .full (leBytes32 (mWord m' 12) ++ leBytes32 (mWord m' 13)) ∗
  ptsTo (sp + 0x40#64) .full (leBytes32 (mWord m' 14) ++ leBytes32 (mWord m' 15)) ∗
  ptsTo (sp + 0x48#64) .full (leBytes32 (mWord m' 17) ++ leBytes32 (mWord m' 16)) ∗
  ptsTo (sp + 0x50#64) .full (leBytes32 (mWord m' 18) ++ leBytes32 (mWord m' 19)) ∗
  ptsTo (sp + 0x58#64) .full (leBytes32 (mWord m' 21) ++ leBytes32 (mWord m' 20)) ∗
  ptsTo (sp + 0x60#64) .full (leBytes32 (mWord m' 22) ++ leBytes32 (mWord m' 23)) ∗
  ptsTo (sp + 0x68#64) .full (leBytes32 (mWord m' 25) ++ leBytes32 (mWord m' 24)) ∗
  ptsTo (sp + 0x70#64) .full (leBytes32 (mWord m' 29)) ∗
  ptsTo (sp + 0x74#64) .full (leBytes32 (mWord m' 26) ++ leBytes32 (mWord m' 27)) ∗
  ptsTo (sp + 0x7c#64) .full (leBytes32 (mWord m' 31) ++ leBytes32 (mWord m' 30)) ∗
  ptsTo (sp + 0x84#64) .full (leBytes32 (mWord m' 28))

private theorem mSpillSlots_split (sp : BitVec 64) (m' : List (BitVec 8)) :
    mSpillSlots sp m' = (mSpillSlotsA sp m' ∗ mSpillSlotsB sp m') := by
  simp [mSpillSlots, mSpillSlotsA, mSpillSlotsB, AtomSep.sepConj_assoc]

/-! ## 2. Pure `.rodata` Shift-Mask & `Decompress_1` Normalization Lemmas -/

private theorem zext_mWord_trunc16 (m' : List (BitVec 8)) (i : Nat) :
    ((mWord m' i).zeroExtend 64).truncate 16 = (m'.getD i 0#8).zeroExtend 16 := by
  unfold mWord
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hk]

private theorem cst5c0_word :
    word128OfBytesLE libcrux_ml_kem_cst16_off5c0Atom.bytes 0 =
      0xfff9fffafffbfffcfffdfffe00ff0000#128 := by decide

private theorem sshl_cst5c0_eq (v : BitVec 128) :
    simdSshl8h v 0xfff9fffafffbfffcfffdfffe00ff0000#128 =
      simdSshl8h v 0xfff9fffafffbfffcfffdfffeffff0000#128 := by
  apply ext_lane16; intro j
  rw [lane16_simdSshl8h, lane16_simdSshl8h]
  have hj : (lane16 0xfff9fffafffbfffcfffdfffe00ff0000#128 j).truncate 8 =
      (lane16 0xfff9fffafffbfffcfffdfffeffff0000#128 j).truncate 8 := by
    induction j using fin8_cases <;> decide
  unfold simdSshlElem16
  rw [hj]

private theorem hd1_eq (b : BitVec 8) :
    dup8x16 0x0681#16 &&&
      ~~~simdCmeqZero8h
        (simdSshl8h (dup8x16 (b.zeroExtend 16)) 0xfff9fffafffbfffcfffdfffeffff0000#128 &&&
          0x00010001000100010001000100010001#128) =
    hwDecompress1ByteVec b := by
  have h1 : (0x00010001000100010001000100010001#128 : BitVec 128) = dup8x16 1#16 := rfl
  rw [h1]; rfl

private theorem vec32SlotsFrom_add (base : BitVec 64) (dq : Dfrac)
    (vecs : Fin 32 → BitVec 128) (s a b : Nat) :
    vec32SlotsFrom base dq vecs s (a + b) =
      (vec32SlotsFrom base dq vecs s a ∗ vec32SlotsFrom base dq vecs (s + a) b) := by
  induction a generalizing s with
  | zero => simp [vec32SlotsFrom]
  | succ k ih =>
    have hk : k + 1 + b = (k + b) + 1 := by omega
    rw [hk]
    dsimp only [vec32SlotsFrom]
    have hs : s + (k + 1) = (s + 1) + k := by omega
    rw [hs, ih (s + 1), AtomSep.sepConj_assoc]

/-! ## 3. Two-Half Sub-Atom Split (`+0xb814 .. +0xba70` & `+0xba70 .. +0xbc84`) -/

private def prepABytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xb814 0x025c

private def prepARelocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xb814 0x025c

private def prepASubAtom : CodeAtom := subAtomRel 601 prepABytes prepARelocs

private def prepBBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xba70 0x0214

private def prepBRelocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xba70 0x0214

private def prepBSubAtom : CodeAtom := subAtomRel 602 prepBBytes prepBRelocs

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
private theorem hPrepSlices : SlicesMatch decapsulateNeonAtom.bytes
    [(0xb814, prepABytes), (0xba70, prepBBytes)] :=
  checkSlices_sound decapsulateNeonAtom.bytes 0 _ (by decide) rfl

private theorem rodata16_facts {pl : LinkPlacement} (hpl : Decaps768Placement pl) (id : AtomId)
    (hmem : id ∈ decapsRodata16Ids := by decide) :
    (pl.atomAddr id).toNat % 16 = 0 ∧ (pl.atomAddr id).toNat + 16 ≤ 2 ^ 64 :=
  of_decide_eq_true (List.all_eq_true.mp hpl.rodata16_ok id hmem)

private theorem reaches_of_cur_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {Ctx R : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (Ctx ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit pc (Ctx ∗ regsOwn rb ∗ R) post :=
  h rb rfl

section StepIrred
attribute [local irreducible] PolyVec128 decodeAndDecompress hwDecompress1ByteVec mWord

/-- Half 1 (`+0xb814` -> `+0xba70`): copies `e2[0..29]` to `sp + 0x6000..0x61e0` and stores
`Decompress_1(m')[0..7]` to `sp + 0x4b60..0x4be0`. -/
private theorem step_reencV_prep_partA {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (rb0 : MachineRegs) {sp : BitVec 64}
    (e2 : Poly16) (m' : List (BitVec 8))
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_hi : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hrsp : rb0.sp = sp) (hm : m'.length = 32)
    (hNext : ∀ rbM : MachineRegs,
      let mPoly16 : Poly16 := (decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c
      rbM.sp = sp →
      rbM.x8 = 0#64 →
      rbM.x11 = 62209#64 →
      rbM.x12 = 3329#64 →
      rbM.x13 = sp + 0x5800#64 →
      rbM.x19 = rb0.x19 → rbM.x20 = rb0.x20 → rbM.x21 = rb0.x21 → rbM.x22 = rb0.x22 →
      rbM.x23 = rb0.x23 → rbM.x24 = rb0.x24 → rbM.x25 = rb0.x25 → rbM.x26 = rb0.x26 →
      rbM.x27 = rb0.x27 → rbM.x28 = rb0.x28 → rbM.x29 = rb0.x29 → rbM.x30 = rb0.x30 →
      rbM.simd.v0 = 0x00010001000100010001000100010001#128 →
      rbM.simd.v1 = 0xfff9fffafffbfffcfffdfffe00ff0000#128 →
      rbM.simd.v2 = dup8x16 0x0681#16 →
      rbM.simd.v3 = PolyVec128 mPoly16 ⟨9, by decide⟩ →
      rbM.simd.v4 = PolyVec128 mPoly16 ⟨8, by decide⟩ →
      rbM.simd.v5 = PolyVec128 mPoly16 ⟨11, by decide⟩ →
      rbM.simd.v19 =
        (simdSshl8h (dup8x16 ((m'.getD 13 0#8).zeroExtend 16))
          0xfff9fffafffbfffcfffdfffeffff0000#128 &&&
          0x00010001000100010001000100010001#128) →
      rbM.simd.v20 =
        simdCmeqZero8h
          (simdSshl8h (dup8x16 ((m'.getD 10 0#8).zeroExtend 16))
            0xfff9fffafffbfffcfffdfffeffff0000#128 &&&
            0x00010001000100010001000100010001#128) →
      rbM.simd.v23 =
        (simdSshl8h (dup8x16 ((m'.getD 12 0#8).zeroExtend 16))
          0xfff9fffafffbfffcfffdfffeffff0000#128 &&&
          0x00010001000100010001000100010001#128) →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xba70#64)
        (Decaps768LoadedCtx pl ∗
          regsOwn rbM ∗
          mSpillSlotsA sp m' ∗
          vec32SlotsFrom (sp + 0x590#64) .full (PolyVec128 e2) 0 30 ∗
          vec32SlotsFrom (sp + 0x4b60#64) .full (PolyVec128 mPoly16) 0 8 ∗
          vec32SlotsFrom (sp + 0x6000#64) .full (PolyVec128 e2) 0 30 ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xb814#64)
      (Decaps768LoadedCtx pl ∗
        regsOwn rb0 ∗
        mSpillSlotsA sp m' ∗
        vec32SlotsFrom (sp + 0x590#64) .full (PolyVec128 e2) 0 30 ∗
        ptsToUninit (sp + 0x4b60#64) 0x80 ∗
        ptsToUninit (sp + 0x6000#64) 0x1e0 ∗ R) post := by
  let plSub := shiftPlSub pl (subRelId 601) decapsulateNeonAtom.id 0xb814
  obtain ⟨h5c0_al, h5c0_bd⟩ :
      (plSub.atomAddr libcrux_ml_kem_cst16_off5c0Atom.id).toNat % 16 = 0 ∧
      (plSub.atomAddr libcrux_ml_kem_cst16_off5c0Atom.id).toNat + 16 ≤ 2 ^ 64 :=
    rodata16_facts hpl libcrux_ml_kem_cst16_off5c0Atom.id
  have hSub : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded prepASubAtom plSub :=
    codeAtomLoaded_subslice (idx := 601) (start := 0xb814) (len := 0x025c)
      (slice_eq_of_len hPrepSlices.1) rfl (by decide) (by decide) (by decide)
      (by rw [decapsulateNeonAtom_len]; omega)
      (by decide) (by decide) (by decide) (by decide)
  have hCtx : Decaps768LoadedCtx pl ⊢
      ptsTo (plSub.atomAddr libcrux_ml_kem_cst16_off5c0Atom.id) .discarded
        libcrux_ml_kem_cst16_off5c0Atom.bytes := by
    have hRo : RODataAtomLoaded libcrux_ml_kem_cst16_off5c0Atom pl ⊢
        ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off5c0Atom.id) .discarded
          libcrux_ml_kem_cst16_off5c0Atom.bytes :=
      roDataAtomLoaded_noRelocs rfl
    refine Entails.trans ?_ hRo
    unfold Decaps768LoadedCtx Decaps768RodataCtx Decaps768RodataMisc16Ctx
    sep_cancel
  refine with_decaps_subAtomRel (idx := 601) (start := 0xb814) (len := 0x025c) (endOff := 0xba70)
    hSub hCtx (by decide) fun exitSub => ?_
  rw [show ptsToUninit (sp + 0x4b60#64) 0x80 = uninitSlots sp 0x4b60 16 8 from
        ptsToUninit_eq_uninitSlots sp 0x4b60 16 8 (by omega),
      show ptsToUninit (sp + 0x6000#64) 0x1e0 = uninitSlots sp 0x6000 16 30 from
        ptsToUninit_eq_uninitSlots sp 0x6000 16 30 (by omega)]
  dsimp only [mSpillSlotsA, vec32SlotsFrom, uninitSlots]
  rcases rb0 with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pst, fpsr, sr⟩
  dsimp only at hrsp hNext; subst hrsp
  fast_decaps_steps to 0x025c
  simp only [zext_mWord_trunc16, cst5c0_word, sshl_cst5c0_eq, hd1_eq]
  have hmVec : ∀ (k : Nat) (hk : k < 32),
      hwDecompress1ByteVec (m'.getD k 0#8) =
        PolyVec128 ((decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c) ⟨k, hk⟩ :=
    fun k hk => hwDecompress1ByteVec_eq_polyVec128 hm ⟨k, hk⟩
  refine reaches_of_cur_regs ?_; intro rbM hrbM
  have hx13 : rbM.x13 = rsp + 0x5800#64 := by
    subst hrbM; change (rsp + 0x5000#64) + 0x800#64 = _; rw [BitVec.add_assoc]; rfl
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine Reaches.mono_pre ?_
    (hNext rbM
      (by subst hrbM; rfl) (by subst hrbM; rfl) (by subst hrbM; rfl) (by subst hrbM; rfl) hx13
      (by subst hrbM; rfl) (by subst hrbM; rfl) (by subst hrbM; rfl) (by subst hrbM; rfl)
      (by subst hrbM; rfl) (by subst hrbM; rfl) (by subst hrbM; rfl) (by subst hrbM; rfl)
      (by subst hrbM; rfl) (by subst hrbM; rfl) (by subst hrbM; rfl) (by subst hrbM; rfl)
      (by subst hrbM; rfl) (by subst hrbM; rfl) (by subst hrbM; rfl)
      (by subst hrbM; exact hmVec 9 (by decide))
      (by subst hrbM; exact hmVec 8 (by decide))
      (by subst hrbM; exact hmVec 11 (by decide))
      (by subst hrbM; rfl) (by subst hrbM; rfl) (by subst hrbM; rfl))
  simp only [mSpillSlotsA, vec32SlotsFrom, Nat.mul_zero, BitVec.add_zero,
    hmVec 0 (by decide), hmVec 1 (by decide), hmVec 2 (by decide), hmVec 3 (by decide),
    hmVec 4 (by decide), hmVec 5 (by decide), hmVec 6 (by decide), hmVec 7 (by decide)]
  have ha : ∀ (off1 off2 : Nat),
      (rsp + BitVec.ofNat 64 off1) + BitVec.ofNat 64 off2 = rsp + BitVec.ofNat 64 (off1 + off2) := by
    intro off1 off2; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simp only [Nat.reduceMul, ha, Nat.reduceAdd, Nat.reduceMod]
  refine Entails.trans ?_
    (AtomSep.sepConj_elim_right
      (ptsTo (plSub.atomAddr libcrux_ml_kem_cst16_off5c0Atom.id) .discarded
        libcrux_ml_kem_cst16_off5c0Atom.bytes) _)
  sep_perm

/-- Half 2 (`+0xba70` -> `+0xbc84`): copies `e2[30..31]` to `sp + 0x61e0..0x6200`, stores
`Decompress_1(m')[8..27]` to `sp + 0x4be0..0x4d20`, and leaves `28..31` in `v3, v4, v1, v2`. -/
private theorem step_reencV_prep_partB {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (rbM : MachineRegs) {sp : BitVec 64}
    (e2 : Poly16) (m' : List (BitVec 8))
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_hi : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hrsp : rbM.sp = sp) (hm : m'.length = 32)
    (hx8 : rbM.x8 = 0#64) (hx11 : rbM.x11 = 62209#64)
    (hx12 : rbM.x12 = 3329#64) (hx13 : rbM.x13 = sp + 0x5800#64)
    (hv0 : rbM.simd.v0 = 0x00010001000100010001000100010001#128)
    (hv1 : rbM.simd.v1 = 0xfff9fffafffbfffcfffdfffe00ff0000#128)
    (hv2 : rbM.simd.v2 = dup8x16 0x0681#16)
    (hv3 : rbM.simd.v3 = PolyVec128 ((decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c) ⟨9, by decide⟩)
    (hv4 : rbM.simd.v4 = PolyVec128 ((decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c) ⟨8, by decide⟩)
    (hv5 : rbM.simd.v5 = PolyVec128 ((decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c) ⟨11, by decide⟩)
    (hv19 : rbM.simd.v19 =
      (simdSshl8h (dup8x16 ((m'.getD 13 0#8).zeroExtend 16))
        0xfff9fffafffbfffcfffdfffeffff0000#128 &&&
        0x00010001000100010001000100010001#128))
    (hv20 : rbM.simd.v20 =
      simdCmeqZero8h
        (simdSshl8h (dup8x16 ((m'.getD 10 0#8).zeroExtend 16))
          0xfff9fffafffbfffcfffdfffeffff0000#128 &&&
          0x00010001000100010001000100010001#128))
    (hv23 : rbM.simd.v23 =
      (simdSshl8h (dup8x16 ((m'.getD 12 0#8).zeroExtend 16))
        0xfff9fffafffbfffcfffdfffeffff0000#128 &&&
        0x00010001000100010001000100010001#128))
    (hNext : ∀ rb1 : MachineRegs,
      let mPoly16 : Poly16 := (decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c
      rb1.sp = sp →
      rb1.x8 = 0#64 →
      rb1.x9 = pl.atomAddr zetasAtom.id + 134#64 →
      rb1.x10 = sp + 0x16b0#64 →
      rb1.x11 = 62209#64 →
      rb1.x12 = 3329#64 →
      rb1.x13 = sp + 0x5800#64 →
      rb1.x19 = rbM.x19 → rb1.x20 = rbM.x20 → rb1.x21 = rbM.x21 → rb1.x22 = rbM.x22 →
      rb1.x23 = rbM.x23 → rb1.x24 = rbM.x24 → rb1.x25 = rbM.x25 → rb1.x26 = rbM.x26 →
      rb1.x27 = rbM.x27 → rb1.x28 = rbM.x28 → rb1.x29 = rbM.x29 → rb1.x30 = rbM.x30 →
      rb1.simd.v3 = PolyVec128 mPoly16 ⟨28, by decide⟩ →
      rb1.simd.v4 = PolyVec128 mPoly16 ⟨29, by decide⟩ →
      rb1.simd.v1 = PolyVec128 mPoly16 ⟨30, by decide⟩ →
      rb1.simd.v2 = PolyVec128 mPoly16 ⟨31, by decide⟩ →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xbc84#64)
        (Decaps768LoadedCtx pl ∗
          regsOwn rb1 ∗
          mSpillSlotsB sp m' ∗
          ptsTo (sp + 0x780#64) .full (leBytes128 (PolyVec128 e2 ⟨30, by decide⟩)) ∗
          ptsTo (sp + 0x7a0#64) .full (leBytes128 (PolyVec128 e2 ⟨31, by decide⟩)) ∗
          vec32SlotsFrom (sp + 0x4b60#64) .full (PolyVec128 mPoly16) 8 20 ∗
          vec32SlotsFrom (sp + 0x6000#64) .full (PolyVec128 e2) 30 2 ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xba70#64)
      (Decaps768LoadedCtx pl ∗
        regsOwn rbM ∗
        mSpillSlotsB sp m' ∗
        ptsTo (sp + 0x780#64) .full (leBytes128 (PolyVec128 e2 ⟨30, by decide⟩)) ∗
        ptsTo (sp + 0x7a0#64) .full (leBytes128 (PolyVec128 e2 ⟨31, by decide⟩)) ∗
        ptsToUninit (sp + 0x4be0#64) 0x140 ∗
        ptsToUninit (sp + 0x61e0#64) 0x20 ∗ R) post := by
  let plSub := shiftPlSub pl (subRelId 602) decapsulateNeonAtom.id 0xba70
  have hz_al : (plSub.atomAddr zetasAtom.id).toNat % 2 = 0 := hpl.zetas_align
  have hz_bd : (plSub.atomAddr zetasAtom.id).toNat + 256 ≤ 2 ^ 64 := hpl.zetas_bound
  have hSub : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded prepBSubAtom plSub :=
    codeAtomLoaded_subslice (idx := 602) (start := 0xba70) (len := 0x0214)
      (slice_eq_of_len hPrepSlices.2.1) rfl (by decide) (by decide) (by decide)
      (by rw [decapsulateNeonAtom_len]; omega)
      (by decide) (by decide) (by decide) (by decide)
  have hCtx : Decaps768LoadedCtx pl ⊢
      ptsTo (plSub.atomAddr zetasAtom.id) .discarded zetasAtom.bytes := by
    have hRo : RODataAtomLoaded zetasAtom pl ⊢
        ptsTo (pl.atomAddr zetasAtom.id) .discarded zetasAtom.bytes :=
      roDataAtomLoaded_noRelocs rfl
    refine Entails.trans ?_ hRo
    unfold Decaps768LoadedCtx Decaps768RodataCtx
    sep_cancel
  refine with_decaps_subAtomRel (idx := 602) (start := 0xba70) (len := 0x0214) (endOff := 0xbc84)
    hSub hCtx (by decide) fun exitSub => ?_
  rw [show ptsToUninit (sp + 0x4be0#64) 0x140 = uninitSlots sp 0x4be0 16 20 from
        ptsToUninit_eq_uninitSlots sp 0x4be0 16 20 (by omega),
      show ptsToUninit (sp + 0x61e0#64) 0x20 = uninitSlots sp 0x61e0 16 2 from
        ptsToUninit_eq_uninitSlots sp 0x61e0 16 2 (by omega)]
  dsimp only [mSpillSlotsB, uninitSlots]
  rcases rbM with ⟨x0, x1, x2, x3, x4, x5, x6, x7, rx8, x9, x10, rx11, rx12, rx13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pst, fpsr,
    ⟨rv0, rv1, rv2, rv3, rv4, rv5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, rv19, rv20, v21, v22, rv23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hrsp hx8 hx11 hx12 hx13 hv0 hv1 hv2 hv3 hv4 hv5 hv19 hv20 hv23 hNext
  subst hrsp hx8 hx11 hx12 hx13 hv0 hv1 hv2 hv3 hv4 hv5 hv19 hv20 hv23
  fast_decaps_steps to 0x0214
  simp only [zext_mWord_trunc16, sshl_cst5c0_eq, hd1_eq]
  have hmVec : ∀ (k : Nat) (hk : k < 32),
      hwDecompress1ByteVec (m'.getD k 0#8) =
        PolyVec128 ((decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c) ⟨k, hk⟩ :=
    fun k hk => hwDecompress1ByteVec_eq_polyVec128 hm ⟨k, hk⟩
  refine reaches_of_cur_regs ?_; intro rb1 hrb1
  have hx9 : rb1.x9 = pl.atomAddr zetasAtom.id + 134#64 := by
    subst hrb1
    exact shiftPlSub_resolve_atom pl (subRelId 602) decapsulateNeonAtom.id zetasAtom.id 0xba70 134
  have hx10 : rb1.x10 = rsp + 0x16b0#64 := by
    subst hrb1; change (rsp + 0x1000#64) + 0x6b0#64 = _; rw [BitVec.add_assoc]; rfl
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine Reaches.mono_pre ?_
    (hNext rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl) hx9 hx10
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact hmVec 28 (by decide))
      (by subst hrb1; exact hmVec 29 (by decide))
      (by subst hrb1; exact hmVec 30 (by decide))
      (by subst hrb1; exact hmVec 31 (by decide)))
  simp only [mSpillSlotsB, vec32SlotsFrom,
    hmVec 10 (by decide), hmVec 12 (by decide), hmVec 13 (by decide), hmVec 14 (by decide),
    hmVec 15 (by decide), hmVec 16 (by decide), hmVec 17 (by decide), hmVec 18 (by decide),
    hmVec 19 (by decide), hmVec 20 (by decide), hmVec 21 (by decide), hmVec 22 (by decide),
    hmVec 23 (by decide), hmVec 24 (by decide), hmVec 25 (by decide), hmVec 26 (by decide),
    hmVec 27 (by decide)]
  have ha : ∀ (off1 off2 : Nat),
      (rsp + BitVec.ofNat 64 off1) + BitVec.ofNat 64 off2 = rsp + BitVec.ofNat 64 (off1 + off2) := by
    intro off1 off2; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simp only [Nat.reduceMul, ha, Nat.reduceAdd, Nat.reduceMod]
  refine Entails.trans ?_
    (AtomSep.sepConj_elim_right
      (ptsTo (plSub.atomAddr zetasAtom.id) .discarded zetasAtom.bytes) _)
  sep_perm

end StepIrred

section TopIrred
attribute [local irreducible] PolyVec128 decodeAndDecompress vec32SlotsFrom mSpillSlotsA mSpillSlotsB

/-- Full `ReencV` preparation contract (`+0xb814` -> `+0xbc84`). -/
theorem step_reencV_prep {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (rb0 : MachineRegs) {sp : BitVec 64}
    (e2 : Poly16) (m' : List (BitVec 8))
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_hi : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hrsp : rb0.sp = sp) (hm : m'.length = 32)
    (hNext : ∀ rb1 : MachineRegs,
      let mPoly16 : Poly16 := (decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c
      PolyBounded16 3328 mPoly16 →
      PolyRepresents mPoly16 (decodeAndDecompress 1 m') →
      rb1.sp = sp →
      rb1.x8 = 0#64 →
      rb1.x9 = pl.atomAddr zetasAtom.id + 134#64 →
      rb1.x10 = sp + 0x16b0#64 →
      rb1.x11 = 62209#64 →
      rb1.x12 = 3329#64 →
      rb1.x13 = sp + 0x5800#64 →
      rb1.x19 = rb0.x19 →
      rb1.x20 = rb0.x20 →
      rb1.x21 = rb0.x21 →
      rb1.x22 = rb0.x22 →
      rb1.x23 = rb0.x23 →
      rb1.x24 = rb0.x24 →
      rb1.x25 = rb0.x25 →
      rb1.x26 = rb0.x26 →
      rb1.x27 = rb0.x27 →
      rb1.x28 = rb0.x28 →
      rb1.x29 = rb0.x29 →
      rb1.x30 = rb0.x30 →
      rb1.simd.v3 = PolyVec128 mPoly16 ⟨28, by decide⟩ →
      rb1.simd.v4 = PolyVec128 mPoly16 ⟨29, by decide⟩ →
      rb1.simd.v1 = PolyVec128 mPoly16 ⟨30, by decide⟩ →
      rb1.simd.v2 = PolyVec128 mPoly16 ⟨31, by decide⟩ →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xbc84#64)
        (Decaps768LoadedCtx pl ∗
          regsOwn rb1 ∗
          mSpillSlots sp m' ∗
          vec32SlotsFrom (sp + 0x590#64) .full (PolyVec128 e2) 0 30 ∗
          ptsTo (sp + 0x780#64) .full (leBytes128 (PolyVec128 e2 ⟨30, by decide⟩)) ∗
          ptsTo (sp + 0x7a0#64) .full (leBytes128 (PolyVec128 e2 ⟨31, by decide⟩)) ∗
          vec32SlotsFrom (sp + 0x4b60#64) .full (PolyVec128 mPoly16) 0 28 ∗
          ptsTo (sp + 0x6000#64) .full (poly16ToBytes e2) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xb814#64)
      (Decaps768LoadedCtx pl ∗
        regsOwn rb0 ∗
        mSpillSlots sp m' ∗
        vec32SlotsFrom (sp + 0x590#64) .full (PolyVec128 e2) 0 30 ∗
        ptsTo (sp + 0x780#64) .full (leBytes128 (PolyVec128 e2 ⟨30, by decide⟩)) ∗
        ptsTo (sp + 0x7a0#64) .full (leBytes128 (PolyVec128 e2 ⟨31, by decide⟩)) ∗
        ptsToUninit (sp + 0x4b60#64) 0x1c0 ∗
        ptsToUninit (sp + 0x6000#64) 0x200 ∗ R) post := by
  obtain ⟨hm_bnd, hm_rep⟩ := decodeAndDecompress_poly16_spec m' (Or.inl rfl)
    (fun i hi => byteDecodeRaw_lt_two_pow 1 (by decide) m' i hi)
  have hsplit : mSpillSlots sp m' = (mSpillSlotsA sp m' ∗ mSpillSlotsB sp m') :=
    mSpillSlots_split sp m'
  have h4b60 : ptsToUninit (sp + 0x4b60#64) 0x1c0 =
      (ptsToUninit (sp + 0x4b60#64) 0x80 ∗ ptsToUninit (sp + 0x4be0#64) 0x140) := by
    rw [show (0x1c0 : Nat) = 0x80 + 0x140 from rfl,
        AtomSep.ptsToUninit_add (addr := sp + 0x4b60#64) (by decide),
        show (sp + 0x4b60#64) + 0x80#64 = sp + 0x4be0#64 by rw [BitVec.add_assoc]; rfl]
  have h6000 : ptsToUninit (sp + 0x6000#64) 0x200 =
      (ptsToUninit (sp + 0x6000#64) 0x1e0 ∗ ptsToUninit (sp + 0x61e0#64) 0x20) := by
    rw [show (0x200 : Nat) = 0x1e0 + 0x20 from rfl,
        AtomSep.ptsToUninit_add (addr := sp + 0x6000#64) (by decide),
        show (sp + 0x6000#64) + 0x1e0#64 = sp + 0x61e0#64 by rw [BitVec.add_assoc]; rfl]
  rw [hsplit, h4b60, h6000]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_reencV_prep_partA hpl rb0 e2 m' hsp hsp_hi hrsp hm
      fun rbM hspM hx8M hx11M hx12M hx13M a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30
          hv0M hv1M hv2M hv3M hv4M hv5M hv19M hv20M hv23M => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_reencV_prep_partB hpl rbM e2 m' hsp hsp_hi hspM hm hx8M hx11M hx12M hx13M
      hv0M hv1M hv2M hv3M hv4M hv5M hv19M hv20M hv23M
      fun rb1 hsp1 hx8_1 hx9_1 hx10_1 hx11_1 hx12_1 hx13_1
          b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 hv3_1 hv4_1 hv1_1 hv2_1 => ?_)
  let mPoly16 : Poly16 := (decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c
  have hmMerge : (vec32SlotsFrom (sp + 0x4b60#64) .full (PolyVec128 mPoly16) 0 8 ∗
      vec32SlotsFrom (sp + 0x4b60#64) .full (PolyVec128 mPoly16) 8 20) =
      vec32SlotsFrom (sp + 0x4b60#64) .full (PolyVec128 mPoly16) 0 28 :=
    (vec32SlotsFrom_add (sp + 0x4b60#64) .full (PolyVec128 mPoly16) 0 8 20).symm
  have he2Merge : (vec32SlotsFrom (sp + 0x6000#64) .full (PolyVec128 e2) 0 30 ∗
      vec32SlotsFrom (sp + 0x6000#64) .full (PolyVec128 e2) 30 2) =
      ptsTo (sp + 0x6000#64) .full (poly16ToBytes e2) := by
    rw [← vec32SlotsFrom_add (sp + 0x6000#64) .full (PolyVec128 e2) 0 30 2]
    exact (ptsTo_vec32ToBytes_eq_slots16 (sp + 0x6000#64) .full (PolyVec128 e2)).symm
  refine Reaches.mono_pre ?_
    (hNext rb1 hm_bnd hm_rep hsp1 hx8_1 hx9_1 hx10_1 hx11_1 hx12_1 hx13_1
      (b19.trans a19) (b20.trans a20) (b21.trans a21) (b22.trans a22)
      (b23.trans a23) (b24.trans a24) (b25.trans a25) (b26.trans a26)
      (b27.trans a27) (b28.trans a28) (b29.trans a29) (b30.trans a30)
      hv3_1 hv4_1 hv1_1 hv2_1)
  rw [hsplit, ← hmMerge, ← he2Merge]
  refine Entails.trans ?_ (AtomSep.sepConj_elim_right (Decaps768LoadedCtx pl) _)
  refine Entails.trans ?_ (AtomSep.sepConj_elim_right (Decaps768LoadedCtx pl) _)
  sep_perm

end TopIrred

end

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVPrep
