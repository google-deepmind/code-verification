/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSBase -- proof-setup: allow-public-import
import ProofLib
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd
import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd

/-!
# Single-Iteration `sHat` NEON `cbd2` (`KyberKeyGenNoiseSCbd`)

Proves `kg_noiseS_cbd_ok : KgNoiseSCbdSpec` for `+0x3b4c .. +0x4124` (`0x5d8` B, 374 instructions)
of `kyberKeyGenNeonAtom` using `AutoCbdEngine` and `FromSeedCbdBase`.
-/

set_option autoImplicit false
set_option Elab.async false

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSCbd

private theorem kg_fast_word32_eq {xs : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off xs) = w) :
    AsmCore.word32OfBytesLE xs off = w := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]; exact h

private theorem kg_fast_len_eq {xs : List (BitVec 8)} {n : Nat}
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
            return Lean.mkAppN (Lean.mkConst ``kg_fast_word32_eq) #[bsExpr, offExpr, rhs, hFast]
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
                return Lean.mkAppN (Lean.mkConst ``kg_fast_len_eq) #[bsExpr, rhs, hFast]
    match e with
    | .app f a => return e.updateApp! (← rewriteFastStepProof f) (← rewriteFastStepProof a)
    | .lam _ t b _ => return e.updateLambdaE! t (← rewriteFastStepProof b)
    | .letE _ t v b _ => return e.updateLetE! t (← rewriteFastStepProof v) (← rewriteFastStepProof b)
    | .mdata _ b => return e.updateMData! (← rewriteFastStepProof b)
    | _ => return e

local syntax (name := fastNtt768ToTac) "fast_ntt768_to " num : tactic
local syntax (name := kgFastSymBranchTac) "fast_sym_branch " ident : tactic

@[local tactic fastNtt768ToTac]
private meta def elabFastNtt768To : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_ntt768_to $stopStx:num) => Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let mSeg ← g.withContext do Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
    let gRem ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.ntt768ChunkStepsCore
      mSeg.mvarId! (chunkSize := 64) (stopOff? := some stopStx.getNat) (latchMode := .auto)
    g.withContext do
      let prf ← Lean.instantiateMVars mSeg
      let prfFast ← (rewriteFastStepProof prf).run
      g.assign prfFast
    Lean.Elab.Tactic.replaceMainGoal [gRem]
  | _ => Lean.Elab.throwUnsupportedSyntax

@[local tactic kgFastSymBranchTac]
private meta def elabKgFastSymBranch : Lean.Elab.Tactic.Tactic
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

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp Entails MachineRegs Reaches
  ptsTo ptsToUninit regsOwn subPState sepConj_mono sepConj_elim_right pers_dup
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (zetaAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  reaches_enter_named_subAtom reaches_exit_named_subAtom poly32Bytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase (
  cbd2CstSlotsLitDec cbd2CstSlotsLitDec_eq_dec cbdScratch23Uninit ptsToUninit_eq_cbdScratch23
  cbdPoly32Slots_eq_poly32Bytes cbdKgSPartARegs cbd_two_halves_dq
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenLoadedCtx ctx_kyberKeyGenNeon kgCbd2CstSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSBase (
  kgNoiseSLoopHdrOff kgNoiseSPostCbdOff KgSLoopInv KgNoiseSCbdSpec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step (ntt768ChunkStepsTac)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (hwCbd2PartA hwCbd2PartB hwCbd2OutVec)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine (
  fin2_cases pass_hNext cbdUninit32 ptsToUninit_eq_cbdUninit32
  cbdHalfSlots cbdPoly32Slots cbd2CstSlotsDec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16)

private theorem reaches_uninit16_to_vec {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ v : BitVec 128, Reaches onExit pc (ptsTo addr .full (leBytes128 v) ∗ P) post) :
    Reaches onExit pc (ptsToUninit addr 16 ∗ P) post :=
  AtomSep.Reaches.materialize_uninit addr 16 fun bs hbs => by
    have hle : leBytes128 (Arm64.word128OfBytesLE bs 0) = bs := by
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
        List.take_of_length_le (Nat.le_of_eq hbs)]
    simpa only [hle] using h (Arm64.word128OfBytesLE bs 0)

private def vec16N (sp : BitVec 64) (off : Nat) (f : Nat → BitVec 128) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 => ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 (f 0)) ∗
      vec16N sp (off + 16) (fun k => f (k + 1)) n

private def uninit16N (sp : BitVec 64) (off : Nat) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 => ptsToUninit (sp + BitVec.ofNat 64 off) 16 ∗ uninit16N sp (off + 16) n

private theorem reaches_uninit16N_to_vec16N {onExit : ProcessOutcome → Prop}
    {pc sp : BitVec 64} {off n : Nat} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ f : Nat → BitVec 128, Reaches onExit pc (vec16N sp off f n ∗ P) post) :
    Reaches onExit pc (uninit16N sp off n ∗ P) post := by
  induction n generalizing off P with
  | zero => exact h (fun _ => 0#128)
  | succ m ih =>
    dsimp only [uninit16N]
    refine Reaches.mono_pre (by rw [AtomSep.sepConj_assoc]; exact Entails.refl _)
      (reaches_uninit16_to_vec fun v =>
        Reaches.mono_pre (by sep_perm)
          (ih (off := off + 16) (P := ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 v) ∗ P) fun f =>
            Reaches.mono_pre (by dsimp only [vec16N]; sep_perm)
              (h (fun k => match k with | 0 => v | k' + 1 => f k'))))

private theorem reaches_cbdScratch23_to_vecs {onExit : ProcessOutcome → Prop}
    {pc sp : BitVec 64} {off : Nat} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ (f1 f2 : Nat → BitVec 128), Reaches onExit pc
      (vec16N sp off f1 18 ∗ vec16N sp (off + 0x140) f2 3 ∗
        ptsToUninit (sp + BitVec.ofNat 64 (off + 0x120)) 32 ∗ P) post) :
    Reaches onExit pc (cbdScratch23Uninit sp off ∗ P) post := by
  have heq : cbdScratch23Uninit sp off =
      (uninit16N sp off 18 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 0x120)) 32 ∗
        uninit16N sp (off + 0x140) 3) := by
    dsimp only [cbdScratch23Uninit, uninit16N]
    simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, AtomSep.sepConj_assoc]
  rw [heq]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_uninit16N_to_vec16N (off := off) (n := 18) fun f1 =>
      Reaches.mono_pre (by sep_frame; exact Entails.refl _)
        (reaches_uninit16N_to_vec16N (off := off + 0x140) (n := 3) fun f2 =>
          Reaches.mono_pre (by sep_perm) (h f1 f2)))

private theorem kyberKeyGenNeonAtom_len : kyberKeyGenNeonAtom.bytes.length = 29396 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl

private theorem fast_slice_eq {xs sub : List (BitVec 8)} {start len : Nat}
    (hlen : AtomSep.Process.fastLenBytes sub = len)
    (hm : (AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs)).isSome = true) :
    sub = (xs.drop start).take len := by
  cases h : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs) with
  | none => simp [h] at hm
  | some rem =>
    have hdrop := AtomSep.Process.fastMatchBytes_sound sub h
    rw [AtomSep.Process.fastDropBytes_eq_drop] at hdrop
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    rw [hdrop, ← hlen, List.take_left]

private def subKgCbd2SBytes : List (BitVec 8) :=
  slice_atom_bytes%
    rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
    0x3b4c 0x5d8

private def subKgCbd2S : CodeAtom := subAtom 99211 subKgCbd2SBytes

set_option maxRecDepth 8000 in
private theorem subKgCbd2S_eq :
    subKgCbd2S.bytes = (kyberKeyGenNeonAtom.bytes.drop 0x3b4c).take 0x5d8 :=
  fast_slice_eq rfl rfl

private def cbdHalfSlotsAt (dst : BitVec 64) (f : Fin 16 → BitVec 128) : SepProp :=
  ptsTo dst .full (leBytes128 (f ⟨0, by decide⟩)) ∗
  ptsTo (dst + 0x10#64) .full (leBytes128 (f ⟨1, by decide⟩)) ∗
  ptsTo (dst + 0x20#64) .full (leBytes128 (f ⟨2, by decide⟩)) ∗
  ptsTo (dst + 0x30#64) .full (leBytes128 (f ⟨3, by decide⟩)) ∗
  ptsTo (dst + 0x40#64) .full (leBytes128 (f ⟨4, by decide⟩)) ∗
  ptsTo (dst + 0x50#64) .full (leBytes128 (f ⟨5, by decide⟩)) ∗
  ptsTo (dst + 0x60#64) .full (leBytes128 (f ⟨6, by decide⟩)) ∗
  ptsTo (dst + 0x70#64) .full (leBytes128 (f ⟨7, by decide⟩)) ∗
  ptsTo (dst + 0x80#64) .full (leBytes128 (f ⟨8, by decide⟩)) ∗
  ptsTo (dst + 0x90#64) .full (leBytes128 (f ⟨9, by decide⟩)) ∗
  ptsTo (dst + 0xa0#64) .full (leBytes128 (f ⟨10, by decide⟩)) ∗
  ptsTo (dst + 0xb0#64) .full (leBytes128 (f ⟨11, by decide⟩)) ∗
  ptsTo (dst + 0xc0#64) .full (leBytes128 (f ⟨12, by decide⟩)) ∗
  ptsTo (dst + 0xd0#64) .full (leBytes128 (f ⟨13, by decide⟩)) ∗
  ptsTo (dst + 0xe0#64) .full (leBytes128 (f ⟨14, by decide⟩)) ∗
  ptsTo (dst + 0xf0#64) .full (leBytes128 (f ⟨15, by decide⟩))

private theorem cbdHalfSlotsAt_eq (sp : BitVec 64) (off : Nat) (f : Fin 16 → BitVec 128) :
    cbdHalfSlotsAt (sp + BitVec.ofNat 64 off) f = cbdHalfSlots sp off f := by
  dsimp only [cbdHalfSlotsAt, cbdHalfSlots]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero]

private def kgCbdCstNtt (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x660#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗
  ptsTo (sp + 0x670#64) .full (leBytes128 0x03020302030203020100010001000100#128)

private theorem kgCbd2CstSlots_eq_ntt_dec (sp : BitVec 64) :
    kgCbd2CstSlots sp = (kgCbdCstNtt sp ∗ cbd2CstSlotsDec sp 0x7f0) := by
  rw [← cbd2CstSlotsLitDec_eq_dec sp 0x7f0]
  dsimp only [kgCbd2CstSlots, kgCbdCstNtt, cbd2CstSlotsLitDec, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  rw [AtomSep.sepConj_assoc]

private theorem step_kg_cbd2S_partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr : BitVec 64} {dq : Dfrac} {bs64 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x63a0#64) (hr10 : rb0.x10 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbS : MachineRegs,
      Reaches onExit (plSub.atomAddr subKgCbd2S.id + 0x01b4#64)
        (CodeAtomLoaded subKgCbd2S plSub ∗
          regsOwn (cbdKgSPartARegs rb0 rbS (sp + 0x7a0#64) (curPtr + 0x40#64) bs64) ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ ptsTo curPtr dq bs64 ∗
          ptsTo (sp + 0x6358#64) .full (leBytes64 rb0.x8) ∗ R) post) :
    Reaches onExit (plSub.atomAddr subKgCbd2S.id + 0x0090#64)
      (CodeAtomLoaded subKgCbd2S plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x7f0 ∗
        ptsTo curPtr dq bs64 ∗ ptsToUninit (sp + 0x6358#64) 8 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x29 := sp + 0x63a0#64, x10 := curPtr } := by
    cases rb0; simp_all
  dsimp only [subKgCbd2S]; rw [hrb]; dsimp only [cbd2CstSlotsDec, Nat.reduceAdd]
  fast_ntt768_to 0x01b4
  bupd_match_state [cbd2CstSlotsDec] (fun rbS =>
    CodeAtomLoaded (subAtom 99211 subKgCbd2SBytes) plSub ∗
      regsOwn (cbdKgSPartARegs rb0 rbS (sp + 0x7a0#64) (curPtr + 0x40#64) bs64) ∗
      cbd2CstSlotsDec sp 0x7f0 ∗ ptsTo curPtr dq bs64 ∗
      ptsTo (sp + 0x6358#64) .full (leBytes64 rb0.x8) ∗ R)
  rotate_right 1
  · exact hNext _
  · unfold cbdKgSPartARegs; rw [hrsp, hr29]; rfl
  all_goals rfl

set_option maxHeartbeats 800000 in
private theorem step_kg_cbd2S_partB_core {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp x3In nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (initH : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x63a0#64)
    (hr20 : rb0.x20 = sp + 0x0950#64) (hr3 : rb0.x3 = x3In)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr subKgCbd2S.id + 0x05d4#64)
        (CodeAtomLoaded subKgCbd2S plSub ∗
          regsOwn { rb0 with
            x3 := x3In + 0x100#64,
            x5 := (sp + 0x0950#64) + x3In, x10 := nextPtr,
            pstate := subPState (x3In + 0x100#64) 0x200#64,
            simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ cbdScratch23Uninit sp 0x680 ∗
          cbdHalfSlotsAt ((sp + 0x0950#64) + x3In) (hwCbd2OutVec bs64) ∗
          ptsToUninit (sp + 0x6358#64) 8 ∗ R) post) :
    Reaches onExit (plSub.atomAddr subKgCbd2S.id + 0x01b4#64)
      (CodeAtomLoaded subKgCbd2S plSub ∗
        regsOwn (cbdKgSPartARegs rb0 rbSA (sp + 0x7a0#64) nextPtr bs64) ∗
        cbd2CstSlotsDec sp 0x7f0 ∗ cbdScratch23Uninit sp 0x680 ∗
        cbdHalfSlotsAt ((sp + 0x0950#64) + x3In) initH ∗
        ptsTo (sp + 0x6358#64) .full (leBytes64 rb0.x8) ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x29 := sp + 0x63a0#64, x20 := sp + 0x0950#64, x3 := x3In } := by
    cases rb0; simp_all
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_cbdScratch23_to_vecs (sp := sp) (off := 0x680) fun f1 f2 => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢ CodeAtomLoaded subKgCbd2S plSub ∗
    regsOwn (cbdKgSPartARegs rb0 rbSA (sp + 0x7a0#64) nextPtr bs64) ∗
    cbd2CstSlotsDec sp 0x7f0 ∗ vec16N sp 0x680 f1 18 ∗ vec16N sp (0x680 + 0x140) f2 3 ∗
    ptsToUninit (sp + BitVec.ofNat 64 (0x680 + 0x120)) 32 ∗
    cbdHalfSlotsAt ((sp + 0x0950#64) + x3In) initH ∗
    ptsTo (sp + 0x6358#64) .full (leBytes64 rb0.x8) ∗ R) ?_
  dsimp only [subKgCbd2S]; unfold cbdKgSPartARegs; unfold hwCbd2OutVec at hNext; rw [hrb]
  generalize hwCbd2PartA bs64 = pA at hNext ⊢
  rcases pA with ⟨lo0, hi0, ah0, lo1, hi1, ah1⟩
  dsimp only at hNext ⊢
  dsimp only [cbd2CstSlotsDec, vec16N, cbdHalfSlotsAt, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  fast_ntt768_to 0x05d4
  bupd_match_state [cbd2CstSlotsDec, cbdScratch23Uninit, cbdHalfSlotsAt] (fun rbSB =>
    CodeAtomLoaded (subAtom 99211 subKgCbd2SBytes) plSub ∗
      regsOwn { rb0 with
        x3 := x3In + 0x100#64, x5 := (sp + 0x0950#64) + x3In, x10 := nextPtr,
        pstate := subPState (x3In + 0x100#64) 0x200#64, simd := rbSB.simd } ∗
      cbd2CstSlotsDec sp 0x7f0 ∗ cbdScratch23Uninit sp 0x680 ∗
      cbdHalfSlotsAt ((sp + 0x0950#64) + x3In) (hwCbd2PartB lo0 hi0 ah0 lo1 hi1 ah1) ∗
      ptsToUninit (sp + 0x6358#64) 8 ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

private theorem step_kg_cbd2S_partB {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (initH : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x63a0#64)
    (hr20 : rb0.x20 = sp + 0x0950#64) (hr3 : rb0.x3 = BitVec.ofNat 64 (0x100 * half.val))
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr subKgCbd2S.id + if half.val = 0 then 0x0090#64 else 0x05d8#64)
        (CodeAtomLoaded subKgCbd2S plSub ∗
          regsOwn { rb0 with
            x3 := BitVec.ofNat 64 (0x100 * (half.val + 1)),
            x5 := sp + BitVec.ofNat 64 (0x0950 + 0x100 * half.val), x10 := nextPtr,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ cbdScratch23Uninit sp 0x680 ∗
          cbdHalfSlots sp (0x0950 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsToUninit (sp + 0x6358#64) 8 ∗ R) post) :
    Reaches onExit (plSub.atomAddr subKgCbd2S.id + 0x01b4#64)
      (CodeAtomLoaded subKgCbd2S plSub ∗
        regsOwn (cbdKgSPartARegs rb0 rbSA (sp + 0x7a0#64) nextPtr bs64) ∗
        cbd2CstSlotsDec sp 0x7f0 ∗ cbdScratch23Uninit sp 0x680 ∗
        cbdHalfSlots sp (0x0950 + 0x100 * half.val) initH ∗
        ptsTo (sp + 0x6358#64) .full (leBytes64 rb0.x8) ∗ R) post := by
  have hdst : (sp + 0x0950#64) + BitVec.ofNat 64 (0x100 * half.val) =
      sp + BitVec.ofNat 64 (0x0950 + 0x100 * half.val) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [← cbdHalfSlotsAt_eq sp (0x0950 + 0x100 * half.val) initH, ← hdst]
  refine step_kg_cbd2S_partB_core rb0 rbSA bs64 initH hsp hrsp hr29 hr20 hr3 fun rbSB => ?_
  rw [hdst, cbdHalfSlotsAt_eq sp (0x0950 + 0x100 * half.val) (hwCbd2OutVec bs64)]
  rcases fin2_cases half with rfl | rfl <;> (
    dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd,
      BitVec.ofNat_eq_ofNat, Nat.reduceEqDiff, ↓reduceIte] at hNext ⊢
    dsimp only [subKgCbd2S]
    fast_sym_branch hbr
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _)

private theorem step_kg_cbd2S_half {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp curPtr : BitVec 64} {dq : Dfrac} {bs64 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (initH : Fin 16 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x63a0#64) (hr20 : rb0.x20 = sp + 0x0950#64)
    (hr3 : rb0.x3 = BitVec.ofNat 64 (0x100 * half.val)) (hr10 : rb0.x10 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr subKgCbd2S.id + if half.val = 0 then 0x0090#64 else 0x05d8#64)
        (CodeAtomLoaded subKgCbd2S plSub ∗
          regsOwn { rb0 with
            x3 := BitVec.ofNat 64 (0x100 * (half.val + 1)),
            x5 := sp + BitVec.ofNat 64 (0x0950 + 0x100 * half.val), x10 := curPtr + 0x40#64,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ cbdScratch23Uninit sp 0x680 ∗
          cbdHalfSlots sp (0x0950 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsTo curPtr dq bs64 ∗ ptsToUninit (sp + 0x6358#64) 8 ∗ R) post) :
    Reaches onExit (plSub.atomAddr subKgCbd2S.id + 0x0090#64)
      (CodeAtomLoaded subKgCbd2S plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x7f0 ∗ cbdScratch23Uninit sp 0x680 ∗
        cbdHalfSlots sp (0x0950 + 0x100 * half.val) initH ∗
        ptsTo curPtr dq bs64 ∗ ptsToUninit (sp + 0x6358#64) 8 ∗ R) post := by
  refine Reaches.mono_pre (by sep_perm)
    (step_kg_cbd2S_partA (dq := dq)
      (R := cbdScratch23Uninit sp 0x680 ∗ cbdHalfSlots sp (0x0950 + 0x100 * half.val) initH ∗ R)
      rb0 hsp hrsp hr29 hr10 hbs64 fun rbSA =>
      Reaches.mono_pre (by sep_perm)
        (step_kg_cbd2S_partB half (nextPtr := curPtr + 0x40#64) (R := ptsTo curPtr dq bs64 ∗ R)
          rb0 rbSA bs64 initH hsp hrsp hr29 hr20 hr3 fun rbSB =>
          Reaches.mono_pre (by sep_perm) (hNext rbSB)))

section SubCombine
attribute [local irreducible]
  cbd2CstSlotsDec cbdScratch23Uninit cbdHalfSlots cbdPoly32Slots cbdUninit32
  hwCbd2OutVec neonCbd2Poly16 PolyVec128

private theorem step_kg_cbd2S_zero {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp) (hr4 : rb0.x4 = inPtr)
    (hNext : ∀ rbH : MachineRegs,
      Reaches onExit (plSub.atomAddr subKgCbd2S.id + 0x0090#64)
        (CodeAtomLoaded subKgCbd2S plSub ∗
          regsOwn { rb0 with x2 := rb0.x1 + 1#64, x3 := 0#64, x10 := inPtr, simd := rbH.simd } ∗
          cbdHalfSlots sp 0x0950 (fun _ => 0#128) ∗
          cbdHalfSlots sp (0x0950 + 0x100) (fun _ => 0#128) ∗ R) post) :
    Reaches onExit (plSub.atomAddr subKgCbd2S.id)
      (CodeAtomLoaded subKgCbd2S plSub ∗ regsOwn rb0 ∗ cbdUninit32 sp 0x0950 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x4 := inPtr } := by cases rb0; simp_all
  dsimp only [subKgCbd2S]; rw [hrb]; unfold cbdUninit32
  fast_ntt768_to 0x0090
  bupd_match_state [cbdHalfSlots] (fun rbH =>
    CodeAtomLoaded (subAtom 99211 subKgCbd2SBytes) plSub ∗
      regsOwn { rb0 with x2 := rb0.x1 + 1#64, x3 := 0#64, x10 := inPtr, simd := rbH.simd } ∗
      cbdHalfSlots sp 0x0950 (fun _ => 0#128) ∗
      cbdHalfSlots sp (0x0950 + 0x100) (fun _ => 0#128) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [subKgCbd2S]; exact Entails.refl _
  close_bupd_eqs

/-- Discharges `KgNoiseSCbdSpec` (`+0x3b4c → +0x4124`). -/
theorem kg_noiseS_cbd_ok : KgNoiseSCbdSpec := by
  constructor
  intro onExit pl _hpl sp prfPtr outPtr idx dq bs rb R post
    hbs hsp16 _hsp_bnd _hprf_bnd hinv hx1 hx4 hx9 hcont
  dsimp only [kgNoiseSLoopHdrOff, kgNoiseSPostCbdOff] at hcont ⊢
  have ht64 : (bs.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (bs.drop 64).length = 64 := by rw [List.length_drop]; omega
  have hp80 : (prfPtr + 0x40#64) + 0x40#64 = prfPtr + 128#64 := by rw [BitVec.add_assoc]; rfl
  have hctx : KyberKeyGenLoadedCtx pl ⊢
      CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ KyberKeyGenLoadedCtx pl := by
    conv => lhs; rw [pers_dup (KyberKeyGenLoadedCtx pl)]
    exact sepConj_mono (ctx_kyberKeyGenNeon pl) (Entails.refl _)
  refine Reaches.mono_pre (by
    exact (by sep_perm : _ ⊢ KyberKeyGenLoadedCtx pl ∗ _).trans
      ((sepConj_mono hctx (Entails.refl _)).trans (by sep_perm))) ?_
  rw [kgCbd2CstSlots_eq_ntt_dec sp, ptsToUninit_eq_cbdScratch23 sp 0x680,
      ptsToUninit_eq_cbdUninit32 sp 0x0950]
  refine Reaches.mono_pre (by sep_perm)
    (reaches_enter_named_subAtom (rb := rb) (len := 0x5d8)
      (P := KyberKeyGenLoadedCtx pl ∗ kgCbdCstNtt sp ∗ cbd2CstSlotsDec sp 0x7f0 ∗
        cbdScratch23Uninit sp 0x680 ∗ cbdUninit32 sp 0x0950 ∗
        ptsTo prfPtr dq bs ∗ ptsToUninit (sp + 0x6358#64) 8 ∗ R)
      subKgCbd2S rfl kyberKeyGenNeonAtom_len subKgCbd2S_eq fun pl' hlink => ?_)
  rw [BitVec.add_zero]
  refine Reaches.mono_pre (by sep_perm)
    (cbd_two_halves_dq (Cst := cbd2CstSlotsDec sp 0x7f0) (Scratch := cbdScratch23Uninit sp 0x680)
      (ExtraIn := ptsToUninit (sp + 0x6358#64) 8) (ExtraOut := ptsToUninit (sp + 0x6358#64) 8)
      (inPtr := prfPtr) (dq := dq)
      (R := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ KyberKeyGenLoadedCtx pl ∗ kgCbdCstNtt sp ∗ R)
      (mkInit := fun rbH => { rb with x2 := rb.x1 + 1#64, x3 := 0#64, x10 := prfPtr, simd := rbH.simd })
      (mkH0 := fun rb0' => { rb with
        x2 := rb.x1 + 1#64, x3 := 0x100#64, x5 := sp + 0x0950#64, x10 := prfPtr + 0x40#64,
        pstate := subPState 0x100#64 0x200#64, simd := rb0'.simd })
      (mkH1 := fun rb1' => { rb with
        x2 := rb.x1 + 1#64, x3 := 0x200#64, x5 := sp + 0x0a50#64, x10 := prfPtr + 128#64,
        pstate := subPState 0x200#64 0x200#64, simd := rb1'.simd })
      hbs
      (fun R'' h => step_kg_cbd2S_zero rb hsp16 hinv.hsp hx4 h)
      (fun rbH R'' h => Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_perm)
        (step_kg_cbd2S_half ⟨0, by decide⟩ (curPtr := prfPtr) (dq := dq) (R := R'')
          ({ rb with x2 := rb.x1 + 1#64, x3 := 0#64, x10 := prfPtr, simd := rbH.simd })
          (fun _ => 0#128) hsp16 hinv.hsp hinv.hx29 hinv.hx20 rfl rfl ht64
          fun r => Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_perm) (h r)))
      (fun rb0' R'' h => Reaches.mono_pre (by dsimp only [Nat.reduceMul, Nat.reduceAdd]; sep_perm)
        (step_kg_cbd2S_half ⟨1, by decide⟩ (curPtr := prfPtr + 0x40#64) (dq := dq) (R := R'')
          ({ rb with x2 := rb.x1 + 1#64, x3 := 0x100#64, x5 := sp + 0x0950#64,
                     x10 := prfPtr + 0x40#64, pstate := subPState 0x100#64 0x200#64, simd := rb0'.simd })
          (fun _ => 0#128) hsp16 hinv.hsp hinv.hx29 hinv.hx20 rfl rfl hd64
          fun r => Reaches.mono_pre (by dsimp only [Nat.reduceMul, Nat.reduceAdd]; rw [hp80]; sep_perm) (h r)))
      fun rb1' => ?_)
  refine reaches_exit_named_subAtom subKgCbd2S rfl hlink (endOff := 0x4124) (by decide)
    (P' := cbd2CstSlotsDec sp 0x7f0 ∗ cbdScratch23Uninit sp 0x680 ∗
      cbdPoly32Slots sp 0x0950 (PolyVec128 (neonCbd2Poly16 bs)) ∗
      ptsTo prfPtr dq bs ∗ ptsToUninit (sp + 0x6358#64) 8 ∗ KyberKeyGenLoadedCtx pl ∗ kgCbdCstNtt sp ∗ R) ?_
  let rb' : MachineRegs :=
    { rb with x2 := rb.x1 + 1#64, x3 := 0x200#64, x5 := sp + 0x0a50#64,
              x10 := prfPtr + 128#64, pstate := subPState 0x200#64 0x200#64, simd := rb1'.simd }
  have hinv' : KgSLoopInv sp (pl.atomAddr zetaAtom.id) rb' := by
    rcases hinv with ⟨hsp, hx29, hx0, hx6, hx7, hx8, hx11, hx12, hx13, hx14, hx15, hx16, hx17,
      hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx30⟩
    exact ⟨hsp, hx29, hx0, hx6, hx7, hx8, hx11, hx12, hx13, hx14, hx15, hx16, hx17,
      hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx30⟩
  rw [← ptsToUninit_eq_cbdScratch23 sp 0x680, cbdPoly32Slots_eq_poly32Bytes sp 0x0950]
  refine Reaches.mono_pre ?_ (hcont rb' hinv' hx1 (by simp [rb', hx1]) hx4 hx9)
  rw [kgCbd2CstSlots_eq_ntt_dec sp]
  exact (sepConj_elim_right _ _).trans (by sep_perm)

end SubCombine

end

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSCbd
