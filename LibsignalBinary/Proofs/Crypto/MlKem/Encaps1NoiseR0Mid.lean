/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps

/-!
# Phase 2 `rHat` NEON `cbd2` Sampling Loop (`Encaps1NoiseR0Mid`)

Proves the pure SWAR/transpose vector equivalences and symbolic execution `step_ser_p2_cbd2`
(`+0x3638 .. +0x3c2c`) on `encapsulate1SerializedAtom` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0Mid

private meta def evalR0mNat? (e : Lean.Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  match ec with
  | .lit (.natVal n) => some n
  | _ =>
    if ec.isAppOfArity ``OfNat.ofNat 3 then
      match (ec.getArg! 1).cleanupAnnotations with
      | .lit (.natVal n) => some n
      | _ => none
    else none

private meta def evalR0mBv32? (e : Lean.Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``BitVec.ofNat 2 then
    if evalR0mNat? (ec.getArg! 0) == some 32 then evalR0mNat? (ec.getArg! 1) else none
  else if ec.isAppOfArity ``OfNat.ofNat 3 then
    evalR0mNat? (ec.getArg! 1)
  else none

private theorem r0m_fast_word32_eq {xs : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off xs) = w) :
    AsmCore.word32OfBytesLE xs off = w := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]; exact h

private theorem r0m_fast_len_eq {xs : List (BitVec 8)} {n : Nat}
    (h : AtomSep.Process.fastLenBytes xs = n) :
    xs.length = n := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; exact h

private meta partial def rewriteR0mStepProof (e : Lean.Expr) :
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
             (evalR0mNat? offExpr).isSome then
            let bv32Ty := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 32)
            let hFast ← Lean.Meta.mkExpectedTypeHint
              (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) bv32Ty rhs)
              (← Lean.Meta.mkEq (Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.headWord4)
                (Lean.mkApp2 (Lean.mkConst ``AtomSep.Process.fastDropBytes) offExpr bsArg)) rhs)
            return Lean.mkAppN (Lean.mkConst ``r0m_fast_word32_eq) #[bsArg, offExpr, rhs, hFast]
        else if lhsC.isAppOfArity ``List.length 2 then
          let bsArg := lhsC.getArg! 1
          if !bsArg.hasLooseBVars && !bsArg.hasFVar && !rhs.hasLooseBVars &&
             (evalR0mNat? rhs).isSome then
            let hFast ← Lean.Meta.mkExpectedTypeHint
              (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) rhs)
              (← Lean.Meta.mkEq (Lean.mkApp (Lean.mkConst ``AtomSep.Process.fastLenBytes) bsArg) rhs)
            return Lean.mkAppN (Lean.mkConst ``r0m_fast_len_eq) #[bsArg, rhs, hFast]
        else if lhsC.isAppOfArity ``Arm64.decode 1 then
          let wArg := lhsC.getArg! 0
          if let some wNat := evalR0mBv32? wArg then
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
      let f' ← rewriteR0mStepProof f
      let a' ← rewriteR0mStepProof a
      return e.updateApp! f' a'
    | .lam _ t b _ =>
      let b' ← rewriteR0mStepProof b
      return e.updateLambdaE! t b'
    | .letE _ t v b _ =>
      let v' ← rewriteR0mStepProof v
      let b' ← rewriteR0mStepProof b
      return e.updateLetE! t v' b'
    | .mdata _ b =>
      let b' ← rewriteR0mStepProof b
      return e.updateMData! b'
    | _ => return e

local syntax (name := fastR0mNtt768To) "fast_r0m_ntt768_to " num : tactic
local syntax (name := fastR0mNtt768SmTo) "fast_r0m_ntt768_sm_to " num : tactic

@[local tactic fastR0mNtt768To]
private meta def elabFastR0mNtt768To : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_r0m_ntt768_to $stopTok:num) => do
    let g ← Lean.Elab.Tactic.getMainGoal
    let mSeg ← g.withContext do
      Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
    let rem ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.ntt768ChunkStepsCore
      mSeg.mvarId! (chunkSize := 64) (maxChunks := 256) (stopOff? := some stopTok.getNat)
      (latchMode := .never)
    g.withContext do
      let prf ← Lean.instantiateMVars mSeg
      let prfFast ← (rewriteR0mStepProof prf).run
      g.assign prfFast
    Lean.Elab.Tactic.setGoals [rem]
  | _ => Lean.Elab.throwUnsupportedSyntax

@[local tactic fastR0mNtt768SmTo]
private meta def elabFastR0mNtt768SmTo : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_r0m_ntt768_sm_to $stopTok:num) => do
    let g ← Lean.Elab.Tactic.getMainGoal
    let mSeg ← g.withContext do
      Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
    let rem ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.ntt768ChunkStepsCore
      mSeg.mvarId! (chunkSize := 8) (maxChunks := 256) (stopOff? := some stopTok.getNat)
      (latchMode := .never)
    g.withContext do
      let prf ← Lean.instantiateMVars mSeg
      let prfFast ← (rewriteR0mStepProof prf).run
      g.assign prfFast
    Lean.Elab.Tactic.setGoals [rem]
  | _ => Lean.Elab.throwUnsupportedSyntax

public section

open Arm64 (leBytes64 leBytes128 word32OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (MachineRegs SepProp Dfrac Entails Reaches regsOwn ptsTo ptsToUninit ptsTo_append)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  libcrux_ml_kem_cst16_off30Atom libcrux_ml_kem_cst16_off40Atom libcrux_ml_kem_cst16_off50Atom
  libcrux_ml_kem_cst16_off60Atom libcrux_ml_kem_cst16_off70Atom libcrux_ml_kem_cst16_off80Atom
  libcrux_ml_kem_cst16_off90Atom libcrux_ml_kem_cst16_offa0Atom libcrux_ml_kem_cst16_offb0Atom
  libcrux_ml_kem_cst16_offc0Atom libcrux_ml_kem_cst16_offd0Atom libcrux_ml_kem_cst16_offe0Atom
  libcrux_ml_kem_cst16_offf0Atom libcrux_ml_kem_cst16_off100Atom libcrux_ml_kem_cst16_off110Atom
  libcrux_ml_kem_cst16_off120Atom libcrux_ml_kem_cst16_off130Atom libcrux_ml_kem_cst16_off140Atom
  libcrux_ml_kem_cst16_off150Atom libcrux_ml_kem_cst16_off160Atom libcrux_ml_kem_cst16_off170Atom
  libcrux_ml_kem_cst16_off180Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom Encaps1LoadedCtx ctx_ser dup_ctx_roData vecSlotsFrom polySlots128
  uninitSlots16 ptsToUninit_eq_uninitSlots16 cbd2CstSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0Base (
  p2OuterRegs forget_ptsTo_at rw_sep_at sp_uninit_split
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0 (forget_zero8_sp bind_regs stageA_repack)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs simdAdd4s simdUshr4s simdIns32
  simdIns64 simdTbl2_16b simdAddhn4h simdAddhn2_8h pure_lane32_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm (lane8_pack16x8)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step (ntt768ChunkStepsTac)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (
  cbd2SwarByte cbd2CoeffFromByte cbd2SwarSum cbd2CoeffFromWord readU32LE neonCbd2Poly16
  cbd2SwarSum_append4 cbd2CoeffFromWord_eq_byte
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane8 lane16 lane32 lane64 pack8x16 lane16_pack8x16 fin8_cases ext_lane16
  PolyVec128 lane16_polyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdSub8h simdUshr8h simdTrn1_8h simdTrn2_8h simdUzp1_8h simdUzp2_8h simdZip1_8h
  simdZip2_8h lane16_and lane16_simdSub8h lane16_simdUshr8h lane16_simdTrn1_8h lane16_simdTrn2_8h
  lane16_simdUzp1_8h lane16_simdUzp2_8h lane16_simdZip1_8h lane16_simdZip2_8h
)

@[expose] def p2Cbd2Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x3638 0x5f4

private def cbd2Byte16Ok (n : Fin 256) : Bool :=
  let b : BitVec 8 := BitVec.ofNat 8 n.val
  let s : BitVec 16 := (cbd2SwarByte b).zeroExtend 16
  (((s &&& 3#16) - ((s >>> 2) &&& 3#16)) == cbd2CoeffFromByte b 0) &&
  ((((s >>> 4) &&& 3#16) - ((s >>> 6) &&& 3#16)) == cbd2CoeffFromByte b 1) &&
  (((s &&& 0xff03#16) - ((s >>> 2) &&& 0xffc3#16)) == cbd2CoeffFromByte b 0) &&
  ((((s >>> 4) &&& 0xfff3#16) - (s >>> 6)) == cbd2CoeffFromByte b 1)

private theorem cbd2Byte16Ok_all : ∀ n : Fin 256, cbd2Byte16Ok n = true := by decide

private theorem cbd2_pair16_eq (bh bl : BitVec 8) :
    let h : BitVec 16 := cbd2SwarByte bh ++ cbd2SwarByte bl
    ((h &&& 3#16) - ((h >>> 2) &&& 3#16) = cbd2CoeffFromByte bl 0) ∧
    (((h >>> 4) &&& 3#16) - ((h >>> 6) &&& 3#16) = cbd2CoeffFromByte bl 1) ∧
    (((h >>> 8) &&& 0xff03#16) - ((h >>> 10) &&& 0xffc3#16) = cbd2CoeffFromByte bh 0) ∧
    (((h >>> 12) &&& 0xfff3#16) - (h >>> 14) = cbd2CoeffFromByte bh 1) := by
  have hlo (x y : BitVec 8) (sh : Nat) (hsh : sh ≤ 6) :
      ((x ++ y) >>> sh) &&& 3#16 = ((y.zeroExtend 16) >>> sh) &&& 3#16 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hm : (3#16).getLsbD k = decide (k < 2) := by revert hk; revert k; decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
      BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hm]
    by_cases hk2 : k < 2
    · have : sh + k < 8 := by omega
      have : sh + k < 16 := by omega
      simp_all
    · simp [hk2]
  have hhi (x y : BitVec 8) (sh : Nat) :
      (x ++ y) >>> (8 + sh) = (x.zeroExtend 16) >>> sh := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
      BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
    by_cases h1 : 8 + sh + k < 16
    · have h2 : ¬8 + sh + k < 8 := by omega
      have h3 : sh + k < 8 := by omega
      have h4 : sh + k < 16 := by omega
      have h5 : 8 + sh + k - 8 = sh + k := by omega
      simp [h2, h3, h4, h5]
    · have h2 : ¬8 + sh + k < 8 := by omega
      have h5 : 8 + sh + k - 8 = sh + k := by omega
      have h6 : x.getLsbD (sh + k) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [h2, h5, h6]
  have hbl := cbd2Byte16Ok_all ⟨bl.toNat, bl.isLt⟩
  have hbh := cbd2Byte16Ok_all ⟨bh.toNat, bh.isLt⟩
  dsimp only [cbd2Byte16Ok] at hbl hbh
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.and_eq_true, beq_iff_eq] at hbl hbh
  dsimp only
  rw [show (cbd2SwarByte bh ++ cbd2SwarByte bl) &&& 3#16 =
        (((cbd2SwarByte bh ++ cbd2SwarByte bl) >>> 0) &&& 3#16) by simp,
      hlo _ _ 0 (by decide), hlo _ _ 2 (by decide), hlo _ _ 4 (by decide), hlo _ _ 6 (by decide),
      show (cbd2SwarByte bh ++ cbd2SwarByte bl) >>> 8 = _ from hhi _ _ 0,
      show (cbd2SwarByte bh ++ cbd2SwarByte bl) >>> 10 = _ from hhi _ _ 2,
      show (cbd2SwarByte bh ++ cbd2SwarByte bl) >>> 12 = _ from hhi _ _ 4,
      show (cbd2SwarByte bh ++ cbd2SwarByte bl) >>> 14 = _ from hhi _ _ 6]
  simp only [BitVec.ushiftRight_zero]
  exact ⟨hbl.1.1.1, hbl.1.1.2, hbh.1.2, hbh.2⟩

private def swarWord8 (u v : BitVec 128) (i : Fin 8) : BitVec 32 :=
  if h : i.val < 4 then lane32 u ⟨i.val, h⟩ else lane32 v ⟨i.val - 4, by omega⟩

private def soaVec (u v : BitVec 128) (j : Fin 8) : BitVec 128 :=
  pack8x16 fun i => cbd2CoeffFromWord (swarWord8 u v i) j

private theorem stageB_soa_eq (u v : BitVec 128) :
    let m55 := 0x55555555555555555555555555555555#128
    let m03 := 0x00030003000300030003000300030003#128
    let mf03 := 0xff03ff03ff03ff03ff03ff03ff03ff03#128
    let mfc3 := 0xffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3#128
    let mff3 := 0xfff3fff3fff3fff3fff3fff3fff3fff3#128
    let su := simdAdd4s ((simdUshr4s u 1) &&& m55) (u &&& m55)
    let sv := simdAdd4s ((simdUshr4s v 1) &&& m55) (v &&& m55)
    let ev := simdUzp1_8h su sv
    let od := simdUzp2_8h su sv
    let hn := simdAddhn2_8h (simdAddhn4h ((simdUshr4s u 1) &&& m55) (u &&& m55))
      ((simdUshr4s v 1) &&& m55) (v &&& m55)
    (simdSub8h (ev &&& m03) ((simdUshr8h ev 2) &&& m03) = soaVec u v 0) ∧
    (simdSub8h ((simdUshr8h ev 4) &&& m03) ((simdUshr8h ev 6) &&& m03) = soaVec u v 1) ∧
    (simdSub8h ((simdUshr8h ev 8) &&& mf03) ((simdUshr8h ev 10) &&& mfc3) = soaVec u v 2) ∧
    (simdSub8h ((simdUshr8h ev 12) &&& mff3) (simdUshr8h ev 14) = soaVec u v 3) ∧
    (simdSub8h (hn &&& m03) ((simdUshr8h od 2) &&& m03) = soaVec u v 4) ∧
    (simdSub8h ((simdUshr8h od 4) &&& m03) ((simdUshr8h od 6) &&& m03) = soaVec u v 5) ∧
    (simdSub8h ((simdUshr8h od 8) &&& mf03) ((simdUshr8h od 10) &&& mfc3) = soaVec u v 6) ∧
    (simdSub8h ((simdUshr8h od 12) &&& mff3) (simdUshr8h od 14) = soaVec u v 7) := by
  intro m55 m03 mf03 mfc3 mff3 su sv ev od hn
  have hand32 (a b : BitVec 128) (m : Fin 4) : lane32 (a &&& b) m = lane32 a m &&& lane32 b m := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [lane32, hk]
  have hm55 (m : Fin 4) : lane32 m55 m = 0x55555555#32 := by revert m; decide
  have hm03 (i : Fin 8) : lane16 m03 i = 3#16 := by revert i; decide
  have hmf03 (i : Fin 8) : lane16 mf03 i = 0xff03#16 := by revert i; decide
  have hmfc3 (i : Fin 8) : lane16 mfc3 i = 0xffc3#16 := by revert i; decide
  have hmff3 (i : Fin 8) : lane16 mff3 i = 0xfff3#16 := by revert i; decide
  have hsu (x : BitVec 128) (m : Fin 4) :
      lane32 (simdAdd4s ((simdUshr4s x 1) &&& m55) (x &&& m55)) m = cbd2SwarSum (lane32 x m) := by
    simp [hand32, hm55, cbd2SwarSum]
  have hlo16 (x : BitVec 128) (m : Fin 4) :
      lane16 x ⟨2 * m.val, by omega⟩ = (lane32 x m).truncate 16 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [lane16, lane32, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', hk, show k < 32 by omega, decide_true, Bool.true_and]
    congr 1; omega
  have hhi16 (x : BitVec 128) (m : Fin 4) :
      lane16 x ⟨2 * m.val + 1, by omega⟩ = (lane32 x m >>> 16).truncate 16 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [lane16, lane32, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', hk, show 16 + k < 32 by omega,
      decide_true, Bool.true_and]
    congr 1; omega
  have hev (i : Fin 8) : lane16 ev i = (cbd2SwarSum (swarWord8 u v i)).truncate 16 := by
    simp only [ev, lane16_simdUzp1_8h, swarWord8]
    split_ifs with h
    · rw [hlo16 su ⟨i.val, h⟩, hsu]
    · rw [hlo16 sv ⟨i.val - 4, by omega⟩, hsu]
  have hod (i : Fin 8) : lane16 od i = (cbd2SwarSum (swarWord8 u v i) >>> 16).truncate 16 := by
    simp only [od, lane16_simdUzp2_8h, swarWord8]
    split_ifs with h
    · rw [hhi16 su ⟨i.val, h⟩, hsu]
    · rw [hhi16 sv ⟨i.val - 4, by omega⟩, hsu]
  have hhn (i : Fin 8) : lane16 hn i = (cbd2SwarSum (swarWord8 u v i) >>> 16).truncate 16 := by
    simp only [hn, Ntt768SimdBase.lane16_simdAddhn2_8h, Ntt768SimdBase.lane16_simdAddhn4h,
      hand32, Ntt768SimdBase.lane32_simdUshr4s, hm55, swarWord8, cbd2SwarSum]
    split_ifs <;> rfl
  have happ4 (b3 b2 b1 b0 : BitVec 8) : b3 ++ b2 ++ b1 ++ b0 = (b3 ++ b2) ++ (b1 ++ b0) := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_append, Nat.sub_sub]
    by_cases h8 : k < 8
    · simp [h8, show k < 16 by omega]
    · by_cases h16 : k < 16
      · simp [h8, h16, show k - 8 < 8 by omega]
      · by_cases h24 : k < 24
        · simp [h8, h16, show ¬k - 8 < 8 by omega, show k - 16 < 8 by omega]
        · simp [h8, h16, show ¬k - 8 < 8 by omega, show ¬k - 16 < 8 by omega]
  have hw4 (w : BitVec 32) :
      w = w.extractLsb' 24 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 0 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.sub_sub]
    by_cases h8 : k < 8
    · simp [h8]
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
  have htr_lo (b3 b2 b1 b0 : BitVec 8) : (b3 ++ b2 ++ b1 ++ b0).truncate 16 = b1 ++ b0 := by
    rw [happ4]; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hk,
      decide_true, Bool.true_and, ↓reduceIte]
  have htr_hi (b3 b2 b1 b0 : BitVec 8) :
      ((b3 ++ b2 ++ b1 ++ b0) >>> 16).truncate 16 = b3 ++ b2 := by
    rw [happ4]; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append, show k < 16 from hk, show ¬16 + k < 8 + 8 by omega,
      show 16 + k - (8 + 8) = k by omega, decide_true, Bool.true_and, ↓reduceIte]
  have hstep (i : Fin 8) :
      let w := swarWord8 u v i
      let b0 := w.extractLsb' 0 8; let b1 := w.extractLsb' 8 8
      let b2 := w.extractLsb' 16 8; let b3 := w.extractLsb' 24 8
      (cbd2SwarSum w).truncate 16 = cbd2SwarByte b1 ++ cbd2SwarByte b0 ∧
      (cbd2SwarSum w >>> 16).truncate 16 = cbd2SwarByte b3 ++ cbd2SwarByte b2 ∧
      (∀ j : Fin 8, cbd2CoeffFromWord w j = cbd2CoeffFromByte
        (if j.val / 2 = 0 then b0 else if j.val / 2 = 1 then b1 else if j.val / 2 = 2 then b2 else b3)
        ⟨j.val % 2, by omega⟩) := by
    intro w b0 b1 b2 b3; have hw := hw4 w
    refine ⟨?_, ?_, fun j => ?_⟩
    · conv => lhs; rw [hw, cbd2SwarSum_append4, htr_lo]
    · conv => lhs; rw [hw, cbd2SwarSum_append4, htr_hi]
    · conv => lhs; rw [hw, cbd2CoeffFromWord_eq_byte]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    apply ext_lane16; intro i
    rcases hstep i with ⟨hE, hO, hW⟩
    have hp0 := cbd2_pair16_eq ((swarWord8 u v i).extractLsb' 8 8) ((swarWord8 u v i).extractLsb' 0 8)
    have hp1 := cbd2_pair16_eq ((swarWord8 u v i).extractLsb' 24 8) ((swarWord8 u v i).extractLsb' 16 8)
    simp only [soaVec, lane16_pack8x16, lane16_simdSub8h, lane16_and, lane16_simdUshr8h,
      hev, hod, hhn, hE, hO, hW, hm03, hmf03, hmfc3, hmff3]
    first | exact hp0.1 | exact hp0.2.1 | exact hp0.2.2.1 | exact hp0.2.2.2
          | exact hp1.1 | exact hp1.2.1 | exact hp1.2.2.1 | exact hp1.2.2.2)

private theorem lane16_eq_lane64_sub (v : BitVec 128) (i : Fin 8) :
    lane16 v i = (lane64 v ⟨i.val / 4, by omega⟩).extractLsb' (16 * (i.val % 4)) 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [lane16, lane64, BitVec.getLsbD_extractLsb', hk, show 16 * (i.val % 4) + k < 64 by omega,
    decide_true, Bool.true_and]
  congr 1; omega

private theorem lane16_simdIns64_1 (vd vn : BitVec 128) (i : Fin 8) :
    lane16 (simdIns64 vd 1 (lane64 vn 1)) i = if 4 ≤ i.val then lane16 vn i else lane16 vd i := by
  rw [lane16_eq_lane64_sub, Ntt768SimdBase.lane64_simdIns64]
  by_cases h4 : 4 ≤ i.val
  · have hd : i.val / 4 = 1 := by omega
    have hf : (⟨i.val / 4, by omega⟩ : Fin 2) = 1 := by ext; exact hd
    simp only [h4, hd, ↓reduceIte]; rw [← hf, ← lane16_eq_lane64_sub]
  · have hd : i.val / 4 ≠ 1 := by omega
    simp only [h4, hd, ↓reduceIte, ← lane16_eq_lane64_sub]

private theorem lane16_eq_lane32_sub (v : BitVec 128) (i : Fin 8) :
    lane16 v i = (lane32 v ⟨i.val / 2, by omega⟩).extractLsb' (16 * (i.val % 2)) 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [lane16, lane32, BitVec.getLsbD_extractLsb', hk, show 16 * (i.val % 2) + k < 32 by omega,
    decide_true, Bool.true_and]
  congr 1; omega

private theorem lane16_simdIns32_lane32 (vd vn : BitVec 128) (c : Fin 4) (i : Fin 8) :
    lane16 (simdIns32 vd c.val (lane32 vn c)) i =
      if i.val / 2 = c.val then lane16 vn i else lane16 vd i := by
  rw [lane16_eq_lane32_sub, Ntt768SimdBase.lane32_simdIns32]
  split_ifs with h
  · have hc : (⟨i.val / 2, by omega⟩ : Fin 4) = c := by ext; exact h
    rw [← hc, ← lane16_eq_lane32_sub]
  · rw [← lane16_eq_lane32_sub]

private theorem lane16_simdIns32_1 (vd vn : BitVec 128) (i : Fin 8) :
    lane16 (simdIns32 vd 1 (lane32 vn 1)) i = if i.val / 2 = 1 then lane16 vn i else lane16 vd i :=
  lane16_simdIns32_lane32 vd vn 1 i

private theorem lane16_simdIns32_3 (vd vn : BitVec 128) (i : Fin 8) :
    lane16 (simdIns32 vd 3 (lane32 vn 3)) i = if i.val / 2 = 3 then lane16 vn i else lane16 vd i :=
  lane16_simdIns32_lane32 vd vn 3 i

private theorem lane8_pair_eq_lane16 (v : BitVec 128) (r : Fin 8) :
    lane8 v ⟨2 * r.val + 1, by omega⟩ ++ lane8 v ⟨2 * r.val, by omega⟩ = lane16 v r := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; unfold lane8 lane16
  by_cases hk8 : k < 8
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hk, hk8, decide_true,
      Bool.true_and, ↓reduceIte]; congr 1; omega
  · have hk8' : k - 8 < 8 := by omega
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hk, hk8, hk8', decide_true,
      Bool.true_and, ↓reduceIte]; congr 1; omega

private theorem tbl2_pair_at (vm : BitVec 128) (i0 i1 r : Fin 8)
    (hm : (lane8 vm ⟨2 * i0.val, by omega⟩).toNat = 2 * r.val ∧
      (lane8 vm ⟨2 * i0.val + 1, by omega⟩).toNat = 2 * r.val + 1 ∧
      (lane8 vm ⟨2 * i1.val, by omega⟩).toNat = 16 + 2 * r.val ∧
      (lane8 vm ⟨2 * i1.val + 1, by omega⟩).toNat = 16 + 2 * r.val + 1)
    (a b : BitVec 128) :
    lane16 (simdTbl2_16b a b vm) i0 = lane16 a r ∧
    lane16 (simdTbl2_16b a b vm) i1 = lane16 b r := by
  obtain ⟨h0, h1, h2, h3⟩ := hm
  refine ⟨?_, ?_⟩
  · rw [← lane8_pair_eq_lane16 (simdTbl2_16b a b vm) i0, ← lane8_pair_eq_lane16 a r]
    simp only [simdTbl2_16b, lane8_pack16x8, h0, h1]
    split_ifs <;> try omega
    rfl
  · rw [← lane8_pair_eq_lane16 (simdTbl2_16b a b vm) i1, ← lane8_pair_eq_lane16 b r]
    simp only [simdTbl2_16b, lane8_pack16x8, h2, h3]
    split_ifs <;> try omega
    congr 1 <;> (congr 1; ext; dsimp only; omega)

private def trRow (s0 s1 s2 s3 s4 s5 s6 s7 : BitVec 128) (k : Fin 8) : BitVec 128 :=
  pack8x16 fun j =>
    match j.val with
    | 0 => lane16 s0 k | 1 => lane16 s1 k | 2 => lane16 s2 k | 3 => lane16 s3 k
    | 4 => lane16 s4 k | 5 => lane16 s5 k | 6 => lane16 s6 k | _ => lane16 s7 k

private theorem quarter4_eq_trRow {q0 q1 q2 q3 s0 s1 s2 s3 s4 s5 s6 s7 : BitVec 128} {r : Fin 8}
    (h0 : lane16 q0 0 = lane16 s0 r ∧ lane16 q0 1 = lane16 s1 r)
    (h1 : lane16 q1 2 = lane16 s2 r ∧ lane16 q1 3 = lane16 s3 r)
    (h2 : lane16 q2 4 = lane16 s4 r ∧ lane16 q2 5 = lane16 s5 r)
    (h3 : lane16 q3 6 = lane16 s6 r ∧ lane16 q3 7 = lane16 s7 r) :
    simdIns64 (simdIns32 q0 1 (lane32 q1 1)) 1 (lane64 (simdIns32 q2 3 (lane32 q3 3)) 1) =
      trRow s0 s1 s2 s3 s4 s5 s6 s7 r := by
  apply ext_lane16
  refine fin8_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [trRow, lane16_simdIns64_1, lane16_simdIns32_1, lane16_simdIns32_3, h0, h1, h2, h3]

private theorem stageC_transpose_eq (s0 s1 s2 s3 s4 s5 s6 s7 : BitVec 128) :
    (simdIns64 (simdIns32 (simdZip1_8h s0 s1) 1
        (lane32 (simdTbl2_16b s2 s3 0xfffefffefffefffe11100100fffefffe#128) 1)) 1
      (lane64 (simdIns32 (simdTbl2_16b s4 s5 0xfffefffe11100100fffefffefffefffe#128) 3
        (lane32 (simdTbl2_16b s6 s7 0x11100100fffefffefffefffefffefffe#128) 3)) 1) =
      trRow s0 s1 s2 s3 s4 s5 s6 s7 0) ∧
    (simdIns64 (simdIns32 (simdTrn2_8h s0 s1) 1 (lane32 (simdZip1_8h s2 s3) 1)) 1
      (lane64 (simdIns32 (simdTbl2_16b s4 s5 0xfffefffe13120302fffefffefffefffe#128) 3
        (lane32 (simdTbl2_16b s6 s7 0x13120302fffefffefffefffefffefffe#128) 3)) 1) =
      trRow s0 s1 s2 s3 s4 s5 s6 s7 1) ∧
    (simdIns64 (simdIns32 (simdTbl2_16b s0 s1 0xfffefffefffefffefffefffe15140504#128) 1
        (lane32 (simdTrn1_8h s2 s3) 1)) 1
      (lane64 (simdIns32 (simdZip1_8h s4 s5) 3
        (lane32 (simdTbl2_16b s6 s7 0x15140504fffefffefffefffefffefffe#128) 3)) 1) =
      trRow s0 s1 s2 s3 s4 s5 s6 s7 2) ∧
    (simdIns64 (simdIns32 (simdTbl2_16b s0 s1 0xfffefffefffefffefffefffe17160706#128) 1
        (lane32 (simdTrn2_8h s2 s3) 1)) 1
      (lane64 (simdIns32 (simdTbl2_16b s4 s5 0xfffefffe17160706fffefffefffefffe#128) 3
        (lane32 (simdZip1_8h s6 s7) 3)) 1) =
      trRow s0 s1 s2 s3 s4 s5 s6 s7 3) ∧
    (simdIns64 (simdIns32 (simdZip2_8h s0 s1) 1
        (lane32 (simdTbl2_16b s2 s3 0xfffefffefffefffe19180908fffefffe#128) 1)) 1
      (lane64 (simdIns32 (simdTrn1_8h s4 s5) 3
        (lane32 (simdTbl2_16b s6 s7 0x19180908fffefffefffefffefffefffe#128) 3)) 1) =
      trRow s0 s1 s2 s3 s4 s5 s6 s7 4) ∧
    (simdIns64 (simdIns32 (simdTbl2_16b s0 s1 0xfffefffefffefffefffefffe1b1a0b0a#128) 1
        (lane32 (simdZip2_8h s2 s3) 1)) 1
      (lane64 (simdIns32 (simdTrn2_8h s4 s5) 3
        (lane32 (simdTbl2_16b s6 s7 0x1b1a0b0afffefffefffefffefffefffe#128) 3)) 1) =
      trRow s0 s1 s2 s3 s4 s5 s6 s7 5) ∧
    (simdIns64 (simdIns32 (simdTbl2_16b s0 s1 0xfffefffefffefffefffefffe1d1c0d0c#128) 1
        (lane32 (simdTbl2_16b s2 s3 0xfffefffefffefffe1d1c0d0cfffefffe#128) 1)) 1
      (lane64 (simdIns32 (simdZip2_8h s4 s5) 3 (lane32 (simdTrn1_8h s6 s7) 3)) 1) =
      trRow s0 s1 s2 s3 s4 s5 s6 s7 6) ∧
    (simdIns64 (simdIns32 (simdTbl2_16b s0 s1 0xfffefffefffefffefffefffe1f1e0f0e#128) 1
        (lane32 (simdTbl2_16b s2 s3 0xfffefffefffefffe1f1e0f0efffefffe#128) 1)) 1
      (lane64 (simdIns32 (simdTbl2_16b s4 s5 0xfffefffe1f1e0f0efffefffefffefffe#128) 3
        (lane32 (simdZip2_8h s6 s7) 3)) 1) =
      trRow s0 s1 s2 s3 s4 s5 s6 s7 7) := by
  exact
    ⟨quarter4_eq_trRow (by simp) (tbl2_pair_at _ 2 3 0 (by decide) s2 s3)
        (tbl2_pair_at _ 4 5 0 (by decide) s4 s5) (tbl2_pair_at _ 6 7 0 (by decide) s6 s7),
     quarter4_eq_trRow (by simp) (by simp)
        (tbl2_pair_at _ 4 5 1 (by decide) s4 s5) (tbl2_pair_at _ 6 7 1 (by decide) s6 s7),
     quarter4_eq_trRow (tbl2_pair_at _ 0 1 2 (by decide) s0 s1) (by simp) (by simp)
        (tbl2_pair_at _ 6 7 2 (by decide) s6 s7),
     quarter4_eq_trRow (tbl2_pair_at _ 0 1 3 (by decide) s0 s1) (by simp)
        (tbl2_pair_at _ 4 5 3 (by decide) s4 s5) (by simp),
     quarter4_eq_trRow (by simp) (tbl2_pair_at _ 2 3 4 (by decide) s2 s3) (by simp)
        (tbl2_pair_at _ 6 7 4 (by decide) s6 s7),
     quarter4_eq_trRow (tbl2_pair_at _ 0 1 5 (by decide) s0 s1) (by simp) (by simp)
        (tbl2_pair_at _ 6 7 5 (by decide) s6 s7),
     quarter4_eq_trRow (tbl2_pair_at _ 0 1 6 (by decide) s0 s1)
        (tbl2_pair_at _ 2 3 6 (by decide) s2 s3) (by simp) (by simp),
     quarter4_eq_trRow (tbl2_pair_at _ 0 1 7 (by decide) s0 s1)
        (tbl2_pair_at _ 2 3 7 (by decide) s2 s3)
        (tbl2_pair_at _ 4 5 7 (by decide) s4 s5) (by simp)⟩

@[expose] def cbd2HalfVec (bs64 : List (BitVec 8)) (k : Fin 16) : BitVec 128 :=
  pack8x16 fun lane => cbd2CoeffFromWord (readU32LE bs64 k.val) lane

private theorem array_toArray_getD_eq (xs : List (BitVec 8)) (idx : Nat) :
    xs.toArray.getD idx 0#8 = xs.getD idx 0#8 := by
  rcases Nat.lt_or_ge idx xs.length with h | h <;> simp [Array.getD, List.getD, h]

private theorem trRow_soaVec_eq (bs64 : List (BitVec 8)) :
    let c0 := word128OfBytesLE bs64 0; let c1 := word128OfBytesLE bs64 16
    let c2 := word128OfBytesLE bs64 32; let c3 := word128OfBytesLE bs64 48
    (∀ k : Fin 8, trRow (soaVec c0 c1 0) (soaVec c0 c1 1) (soaVec c0 c1 2) (soaVec c0 c1 3)
        (soaVec c0 c1 4) (soaVec c0 c1 5) (soaVec c0 c1 6) (soaVec c0 c1 7) k =
      cbd2HalfVec bs64 ⟨k.val, by omega⟩) ∧
    (∀ k : Fin 8, trRow (soaVec c2 c3 0) (soaVec c2 c3 1) (soaVec c2 c3 2) (soaVec c2 c3 3)
        (soaVec c2 c3 4) (soaVec c2 c3 5) (soaVec c2 c3 6) (soaVec c2 c3 7) k =
      cbd2HalfVec bs64 ⟨8 + k.val, by omega⟩) := by
  have hw32 (q : Nat) (m : Fin 4) :
      lane32 (word128OfBytesLE bs64 (4 * q)) m = readU32LE bs64 (q + m.val) := by
    rw [← pure_lane32_eq, AtomSep.Pure.lane32_word128OfBytesLE bs64 (4 * q) m.isLt]
    dsimp only [word32OfBytesLE, readU32LE]
    simp only [array_toArray_getD_eq]
    have hmul : 4 * q + 4 * m.val = 4 * (q + m.val) := by omega
    rw [hmul]
  have hsw0 (j : Fin 8) :
      swarWord8 (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16) j = readU32LE bs64 j.val := by
    simp only [swarWord8]; split_ifs with h
    · simpa using hw32 0 ⟨j.val, h⟩
    · have hj : 4 + (j.val - 4) = j.val := by omega
      simpa [hj] using hw32 4 ⟨j.val - 4, by omega⟩
  have hsw1 (j : Fin 8) :
      swarWord8 (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48) j =
        readU32LE bs64 (8 + j.val) := by
    simp only [swarWord8]; split_ifs with h
    · simpa using hw32 8 ⟨j.val, h⟩
    · have hj : 12 + (j.val - 4) = 8 + j.val := by omega
      simpa [hj] using hw32 12 ⟨j.val - 4, by omega⟩
  refine ⟨fun k => ?_, fun k => ?_⟩ <;> (
    apply ext_lane16
    refine fin8_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [trRow, soaVec, cbd2HalfVec, hsw0, hsw1])

private def cbd2CstSlotsVec (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x750#64) .full (leBytes128 0xfffefffe1f1e0f0efffefffefffefffe#128) ∗
  ptsTo (sp + 0x760#64) .full (leBytes128 0xfffefffefffefffefffefffe1f1e0f0e#128) ∗
  ptsTo (sp + 0x770#64) .full (leBytes128 0xfffefffefffefffe1f1e0f0efffefffe#128) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 0xfffefffefffefffefffefffe1d1c0d0c#128) ∗
  ptsTo (sp + 0x790#64) .full (leBytes128 0xfffefffefffefffe1d1c0d0cfffefffe#128) ∗
  ptsTo (sp + 0x7a0#64) .full (leBytes128 0x1b1a0b0afffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x7b0#64) .full (leBytes128 0xfffefffefffefffefffefffe1b1a0b0a#128) ∗
  ptsTo (sp + 0x7c0#64) .full (leBytes128 0x19180908fffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x7d0#64) .full (leBytes128 0xfffefffefffefffe19180908fffefffe#128) ∗
  ptsTo (sp + 0x7e0#64) .full (leBytes128 0xfffefffe17160706fffefffefffefffe#128) ∗
  ptsTo (sp + 0x7f0#64) .full (leBytes128 0xfffefffefffefffefffefffe17160706#128) ∗
  ptsTo (sp + 0x800#64) .full (leBytes128 0x15140504fffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x810#64) .full (leBytes128 0xfffefffefffefffefffefffe15140504#128) ∗
  ptsTo (sp + 0x820#64) .full (leBytes128 0xfffefffe13120302fffefffefffefffe#128) ∗
  ptsTo (sp + 0x830#64) .full (leBytes128 0x13120302fffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x840#64) .full (leBytes128 0xfffefffefffefffe11100100fffefffe#128) ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 0xffffff03ffffff02ffffff01ffffff00#128) ∗
  ptsTo (sp + 0x860#64) .full (leBytes128 0xffffff07ffffff06ffffff05ffffff04#128) ∗
  ptsTo (sp + 0x870#64) .full (leBytes128 0xffffff0bffffff0affffff09ffffff08#128) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 0xffffff0fffffff0effffff0dffffff0c#128) ∗
  ptsTo (sp + 0x890#64) .full (leBytes128 0xfffefffe11100100fffefffefffefffe#128) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 0x11100100fffefffefffefffefffefffe#128)

private theorem cbd2CstSlots_eq_vec (sp : BitVec 64) :
    cbd2CstSlots sp = cbd2CstSlotsVec sp := by
  have hc (atom : AtomSep.ObjLink.ObjDataAtom) (v : BitVec 128)
      (h : atom.bytes = leBytes128 v := by decide) := h
  unfold cbd2CstSlots cbd2CstSlotsVec
  rw [hc libcrux_ml_kem_cst16_off180Atom 0xfffefffe1f1e0f0efffefffefffefffe#128,
      hc libcrux_ml_kem_cst16_off170Atom 0xfffefffefffefffefffefffe1f1e0f0e#128,
      hc libcrux_ml_kem_cst16_off160Atom 0xfffefffefffefffe1f1e0f0efffefffe#128,
      hc libcrux_ml_kem_cst16_off150Atom 0xfffefffefffefffefffefffe1d1c0d0c#128,
      hc libcrux_ml_kem_cst16_off140Atom 0xfffefffefffefffe1d1c0d0cfffefffe#128,
      hc libcrux_ml_kem_cst16_off130Atom 0x1b1a0b0afffefffefffefffefffefffe#128,
      hc libcrux_ml_kem_cst16_off120Atom 0xfffefffefffefffefffefffe1b1a0b0a#128,
      hc libcrux_ml_kem_cst16_off110Atom 0x19180908fffefffefffefffefffefffe#128,
      hc libcrux_ml_kem_cst16_off100Atom 0xfffefffefffefffe19180908fffefffe#128,
      hc libcrux_ml_kem_cst16_offf0Atom 0xfffefffe17160706fffefffefffefffe#128,
      hc libcrux_ml_kem_cst16_offe0Atom 0xfffefffefffefffefffefffe17160706#128,
      hc libcrux_ml_kem_cst16_offd0Atom 0x15140504fffefffefffefffefffefffe#128,
      hc libcrux_ml_kem_cst16_offc0Atom 0xfffefffefffefffefffefffe15140504#128,
      hc libcrux_ml_kem_cst16_offb0Atom 0xfffefffe13120302fffefffefffefffe#128,
      hc libcrux_ml_kem_cst16_offa0Atom 0x13120302fffefffefffefffefffefffe#128,
      hc libcrux_ml_kem_cst16_off70Atom 0xfffefffefffefffe11100100fffefffe#128,
      hc libcrux_ml_kem_cst16_off60Atom 0xffffff03ffffff02ffffff01ffffff00#128,
      hc libcrux_ml_kem_cst16_off50Atom 0xffffff07ffffff06ffffff05ffffff04#128,
      hc libcrux_ml_kem_cst16_off40Atom 0xffffff0bffffff0affffff09ffffff08#128,
      hc libcrux_ml_kem_cst16_off30Atom 0xffffff0fffffff0effffff0dffffff0c#128,
      hc libcrux_ml_kem_cst16_off90Atom 0xfffefffe11100100fffefffefffefffe#128,
      hc libcrux_ml_kem_cst16_off80Atom 0x11100100fffefffefffefffefffefffe#128]

private def cbd2HalfOutUninit (outPtr : BitVec 64) : SepProp :=
  ptsToUninit outPtr 32 ∗ ptsToUninit (outPtr + 0x20#64) 32 ∗
  ptsToUninit (outPtr + 0x40#64) 32 ∗ ptsToUninit (outPtr + 0x60#64) 32 ∗
  ptsToUninit (outPtr + 0x80#64) 32 ∗ ptsToUninit (outPtr + 0xa0#64) 32 ∗
  ptsToUninit (outPtr + 0xc0#64) 32 ∗ ptsToUninit (outPtr + 0xe0#64) 32

private def cbd2HalfOutSlots (outPtr : BitVec 64) (bs64 : List (BitVec 8)) : SepProp :=
  ptsTo outPtr .full (leBytes128 (cbd2HalfVec bs64 0) ++ leBytes128 (cbd2HalfVec bs64 1)) ∗
  ptsTo (outPtr + 0x20#64) .full (leBytes128 (cbd2HalfVec bs64 2) ++ leBytes128 (cbd2HalfVec bs64 3)) ∗
  ptsTo (outPtr + 0x40#64) .full (leBytes128 (cbd2HalfVec bs64 4) ++ leBytes128 (cbd2HalfVec bs64 5)) ∗
  ptsTo (outPtr + 0x60#64) .full (leBytes128 (cbd2HalfVec bs64 6) ++ leBytes128 (cbd2HalfVec bs64 7)) ∗
  ptsTo (outPtr + 0x80#64) .full (leBytes128 (cbd2HalfVec bs64 8) ++ leBytes128 (cbd2HalfVec bs64 9)) ∗
  ptsTo (outPtr + 0xa0#64) .full (leBytes128 (cbd2HalfVec bs64 10) ++ leBytes128 (cbd2HalfVec bs64 11)) ∗
  ptsTo (outPtr + 0xc0#64) .full (leBytes128 (cbd2HalfVec bs64 12) ++ leBytes128 (cbd2HalfVec bs64 13)) ∗
  ptsTo (outPtr + 0xe0#64) .full (leBytes128 (cbd2HalfVec bs64 14) ++ leBytes128 (cbd2HalfVec bs64 15))

private theorem forget_slot16 {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {v : BitVec 128} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ptsToUninit addr 16 ∗ R) post)
    (hp : P ⊢ ptsTo addr .full (leBytes128 v) ∗ R := by sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hp ?_
  refine forget_ptsTo_at (addr := addr) (bs := leBytes128 v) ?_
  simpa [AtomSep.length_leBytes128] using hcont

private theorem forget_slot32 {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {a b : BitVec 128} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ptsToUninit addr 32 ∗ R) post)
    (hp : P ⊢ ptsTo addr .full (leBytes128 a ++ leBytes128 b) ∗ R := by
      sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hp ?_
  refine forget_ptsTo_at (addr := addr) (bs := leBytes128 a ++ leBytes128 b) ?_
  simpa [AtomSep.length_leBytes128] using hcont

private theorem step_cbd2_half {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp x0Val x8Save inPtr : BitVec 64} {dqPrf : Dfrac}
    {bs64 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (_hsp_align : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64)
    (_hin_bnd : inPtr.toNat + 64 ≤ 2 ^ 64)
    (_hout_bnd : ((sp + 0x10d0#64) + x0Val).toNat + 256 ≤ 2 ^ 64)
    (hrb_sp : rb.sp = sp) (hrb_x0 : rb.x0 = x0Val) (hrb_x8 : rb.x8 = x8Save)
    (hrb_x9 : rb.x9 = inPtr) (hrb_x20 : rb.x20 = sp + 0x10d0#64)
    (hrb_x29 : rb.x29 = sp + 0x4240#64) (hbs64 : bs64.length = 64)
    (hcont : ∀ rbH : MachineRegs,
      rbH = { rb with
        x0 := x0Val + 0x100#64, x2 := (sp + 0x10d0#64) + x0Val, x8 := x8Save
        x9 := inPtr + 0x40#64, pstate := AtomSep.subPState (x0Val + 0x100#64) 0x200#64
        simd := rbH.simd } →
      Reaches onExit
        ((shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x3638#64)).atomAddr
          (subAtom 220 p2Cbd2Bytes).id + 0x5f0#64)
        (CodeAtomLoaded (subAtom 220 p2Cbd2Bytes)
            (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x3638#64)) ∗
          regsOwn rbH ∗ cbd2CstSlotsVec sp ∗
          uninitSlots16 sp 0x5c0 17 ∗ ptsToUninit (sp + 0x6d0#64) 32 ∗
          ptsToUninit (sp + 0x6f0#64) 32 ∗ uninitSlots16 sp 0x710 4 ∗
          ptsToUninit (sp + 0x41f8#64) 8 ∗ ptsTo inPtr dqPrf bs64 ∗
          cbd2HalfOutSlots ((sp + 0x10d0#64) + x0Val) bs64 ∗ R) post) :
    Reaches onExit
      ((shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x3638#64)).atomAddr
        (subAtom 220 p2Cbd2Bytes).id + 0x90#64)
      (CodeAtomLoaded (subAtom 220 p2Cbd2Bytes)
          (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x3638#64)) ∗
        regsOwn rb ∗ cbd2CstSlotsVec sp ∗
        uninitSlots16 sp 0x5c0 17 ∗ ptsToUninit (sp + 0x6d0#64) 32 ∗
        ptsToUninit (sp + 0x6f0#64) 32 ∗ uninitSlots16 sp 0x710 4 ∗
        ptsToUninit (sp + 0x41f8#64) 8 ∗ ptsTo inPtr dqPrf bs64 ∗
        cbd2HalfOutUninit ((sp + 0x10d0#64) + x0Val) ∗ R) post := by
  have hrb_eq : rb =
      { rb with
        sp := sp, x0 := x0Val, x8 := x8Save, x9 := inPtr
        x20 := sp + 0x10d0#64, x29 := sp + 0x4240#64 } := by
    cases rb; dsimp only at hrb_sp hrb_x0 hrb_x8 hrb_x9 hrb_x20 hrb_x29 ⊢
    rw [hrb_sp, hrb_x0, hrb_x8, hrb_x9, hrb_x20, hrb_x29]
  conv => arg 3; rw [hrb_eq]
  let w0 := word128OfBytesLE bs64 0; let w1 := word128OfBytesLE bs64 16
  let w2 := word128OfBytesLE bs64 32; let w3 := word128OfBytesLE bs64 48
  have hA := stageA_repack w0 w1 w2 w3
  have hB0 := stageB_soa_eq w0 w1; have hB1 := stageB_soa_eq w2 w3
  have hC0 := stageC_transpose_eq (soaVec w0 w1 0) (soaVec w0 w1 1) (soaVec w0 w1 2)
    (soaVec w0 w1 3) (soaVec w0 w1 4) (soaVec w0 w1 5) (soaVec w0 w1 6) (soaVec w0 w1 7)
  have hC1 := stageC_transpose_eq (soaVec w2 w3 0) (soaVec w2 w3 1) (soaVec w2 w3 2)
    (soaVec w2 w3 3) (soaVec w2 w3 4) (soaVec w2 w3 5) (soaVec w2 w3 6) (soaVec w2 w3 7)
  obtain ⟨hT0, hT1⟩ := trRow_soaVec_eq bs64
  dsimp only [cbd2CstSlotsVec, uninitSlots16, cbd2HalfOutUninit]
  fast_r0m_ntt768_to 0x154
  rw [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2]
  fast_r0m_ntt768_to 0x2d4
  rw [hB0.1, hB0.2.1, hB0.2.2.1, hB0.2.2.2.1, hB0.2.2.2.2.1, hB0.2.2.2.2.2.1,
      hB1.1, hB1.2.1, hB1.2.2.1, hB1.2.2.2.1, hB1.2.2.2.2.1, hB1.2.2.2.2.2.1,
      hB1.2.2.2.2.2.2.2]
  fast_r0m_ntt768_to 0x328
  rw [hB0.2.2.2.2.2.2.2, hB1.2.2.2.2.2.2.1, hB0.2.2.2.2.2.2.1]
  fast_r0m_ntt768_to 0x5f0
  refine forget_slot16 (addr := sp + 0x5c0#64) ?_; refine forget_slot16 (addr := sp + 0x5d0#64) ?_
  refine forget_slot16 (addr := sp + 0x5e0#64) ?_; refine forget_slot16 (addr := sp + 0x5f0#64) ?_
  refine forget_slot16 (addr := sp + 0x600#64) ?_; refine forget_slot16 (addr := sp + 0x610#64) ?_
  refine forget_slot16 (addr := sp + 0x620#64) ?_; refine forget_slot16 (addr := sp + 0x630#64) ?_
  refine forget_slot16 (addr := sp + 0x640#64) ?_; refine forget_slot16 (addr := sp + 0x650#64) ?_
  refine forget_slot16 (addr := sp + 0x660#64) ?_; refine forget_slot16 (addr := sp + 0x670#64) ?_
  refine forget_slot16 (addr := sp + 0x680#64) ?_; refine forget_slot16 (addr := sp + 0x690#64) ?_
  refine forget_slot16 (addr := sp + 0x6a0#64) ?_; refine forget_slot16 (addr := sp + 0x6b0#64) ?_
  refine forget_slot16 (addr := sp + 0x6c0#64) ?_
  refine forget_slot32 (addr := sp + 0x6d0#64) ?_; refine forget_slot32 (addr := sp + 0x6f0#64) ?_
  refine forget_slot16 (addr := sp + 0x710#64) ?_; refine forget_slot16 (addr := sp + 0x720#64) ?_
  refine forget_slot16 (addr := sp + 0x730#64) ?_; refine forget_slot16 (addr := sp + 0x740#64) ?_
  refine forget_ptsTo_at (addr := sp + 0x41f8#64) (bs := leBytes64 x8Save) ?_
  rw [AtomSep.length_leBytes64]
  refine bind_regs (by sep_cancel; exact Entails.refl _) fun rbH hrH => ?_
  rw [hC0.1, hC0.2.1, hC0.2.2.1, hC0.2.2.2.1, hC0.2.2.2.2.1, hC0.2.2.2.2.2.1, hC0.2.2.2.2.2.2.1,
      hC0.2.2.2.2.2.2.2,
      hC1.1, hC1.2.1, hC1.2.2.1, hC1.2.2.2.1, hC1.2.2.2.2.1, hC1.2.2.2.2.2.1, hC1.2.2.2.2.2.2.1,
      hC1.2.2.2.2.2.2.2,
      hT0 0, hT0 1, hT0 2, hT0 3, hT0 4, hT0 5, hT0 6, hT0 7,
      hT1 0, hT1 1, hT1 2, hT1 3, hT1 4, hT1 5, hT1 6, hT1 7]
  refine Reaches.mono_pre ?_ (hcont rbH ?_)
  · dsimp only [cbd2CstSlotsVec, uninitSlots16, cbd2HalfOutSlots]; sep_cancel
  · rw [hrH, hrb_eq]; rfl

private theorem cbd2_halves_to_polySlots (sp : BitVec 64) {prfBs : List (BitVec 8)}
    (_hprf : prfBs.length = 128) :
    (cbd2HalfOutSlots ((sp + 0x10d0#64) + 0#64) (prfBs.take 64) ∗
      cbd2HalfOutSlots ((sp + 0x10d0#64) + 0x100#64) (prfBs.drop 64)) =
      polySlots128 (sp + 0x10d0#64) .full (PolyVec128 (neonCbd2Poly16 prfBs)) := by
  have htk (k : Fin 16) :
      cbd2HalfVec (prfBs.take 64) k =
        PolyVec128 (neonCbd2Poly16 prfBs) ⟨k.val, by omega⟩ := by
    apply ext_lane16; intro lane; rw [lane16_polyVec128]
    dsimp only [cbd2HalfVec, neonCbd2Poly16]; rw [lane16_pack8x16]
    have hidx : 8 * k.val + lane.val < 256 := by omega
    have hmod : (⟨lane.val % 8, by omega⟩ : Fin 8) = lane := by
      ext; dsimp only; have := lane.isLt; omega
    have hdiv : (8 * k.val + lane.val) / 8 = k.val := by have := lane.isLt; omega
    rw [show (Array.ofFn (n := 256) fun m =>
          cbd2CoeffFromWord (readU32LE prfBs (m.val / 8)) ⟨m.val % 8, by omega⟩).getD
          (8 * k.val + lane.val) 0#16 =
        cbd2CoeffFromWord (readU32LE prfBs k.val) lane by
      simp [Array.getD, hidx, hdiv, hmod]]
    congr 1; dsimp only [readU32LE]; simp only [array_toArray_getD_eq]
    have hg (idx : Nat) (h64 : idx < 64) : (prfBs.take 64).getD idx 0#8 = prfBs.getD idx 0#8 := by
      simp [List.getD, List.getElem?_take_of_lt h64]
    rw [hg _ (by omega), hg _ (by omega), hg _ (by omega), hg _ (by omega)]
  have hdp (k : Fin 16) :
      cbd2HalfVec (prfBs.drop 64) k =
        PolyVec128 (neonCbd2Poly16 prfBs) ⟨16 + k.val, by omega⟩ := by
    apply ext_lane16; intro lane; rw [lane16_polyVec128]
    dsimp only [cbd2HalfVec, neonCbd2Poly16]; rw [lane16_pack8x16]
    have hidx : 8 * (16 + k.val) + lane.val < 256 := by omega
    have hmod : (⟨lane.val % 8, by omega⟩ : Fin 8) = lane := by
      ext; dsimp only; have := lane.isLt; omega
    have hdiv : (8 * (16 + k.val) + lane.val) / 8 = 16 + k.val := by have := lane.isLt; omega
    rw [show (Array.ofFn (n := 256) fun m =>
          cbd2CoeffFromWord (readU32LE prfBs (m.val / 8)) ⟨m.val % 8, by omega⟩).getD
          (8 * (16 + k.val) + lane.val) 0#16 =
        cbd2CoeffFromWord (readU32LE prfBs (16 + k.val)) lane by
      simp [Array.getD, hidx, hdiv, hmod]]
    congr 1; dsimp only [readU32LE]; simp only [array_toArray_getD_eq]
    have hg (r : Nat) : (prfBs.drop 64).getD (4 * k.val + r) 0#8 =
        prfBs.getD (4 * (16 + k.val) + r) 0#8 := by
      simp only [List.getD, List.getElem?_drop]
      congr 2; omega
    have hg0 : (prfBs.drop 64).getD (4 * k.val) 0#8 = prfBs.getD (4 * (16 + k.val)) 0#8 := by
      simpa using hg 0
    rw [hg 3, hg 2, hg 1, hg0]
  unfold cbd2HalfOutSlots
  simp only [htk, hdp]
  generalize PolyVec128 (neonCbd2Poly16 prfBs) = outV
  have hsp2 (off : Nat) (a b : BitVec 128) :
      ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 a ++ leBytes128 b) =
        (ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 a) ∗
         ptsTo (sp + BitVec.ofNat 64 (off + 16)) .full (leBytes128 b)) := by
    rw [ptsTo_append (by simp), AtomSep.length_leBytes128, BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold polySlots128; dsimp only [vecSlotsFrom]
  simp only [BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add]
  repeat rw [hsp2]
  simp only [AtomSep.sepConj_emp, AtomSep.sepConj_assoc]
  rfl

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

set_option maxRecDepth 8000 in
private theorem ser_len : encapsulate1SerializedAtom.bytes.length = 31732 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl

set_option maxRecDepth 8000 in
private theorem p2Cbd2Bytes_slice :
    p2Cbd2Bytes = (encapsulate1SerializedAtom.bytes.drop 0x3638).take 0x5f4 :=
  fast_slice_eq rfl rfl

/-- NEON `cbd2` loop (`+0x3638 .. +0x3c2c`): zeroes `[sp + 0x10d0 .. 0x12d0]` and executes both
64-byte halves of `cbd2` on `prfBs` (`128` B at `sp + 0x8b0 + 128 * i`), writing
`polySlots128 (sp + 0x10d0#64) .full (PolyVec128 (neonCbd2Poly16 prfBs))` and setting `x18 = i + 1`. -/
theorem step_ser_p2_cbd2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {i : Nat} {dqPrf : Dfrac} {prfBs : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64)
    (hi : i < 3) (hprf : prfBs.length = 128)
    (hcont : ∀ rbC : MachineRegs,
      rbC = { p2OuterRegs rbC pl sp i with x18 := BitVec.ofNat 64 (i + 1) } →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x3c2c#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rbC ∗
          ptsToUninit (sp + 0x5c0#64) 0x190 ∗ cbd2CstSlots sp ∗
          ptsTo ((sp + 0x8b0#64) + BitVec.ofNat 64 (128 * i)) dqPrf prfBs ∗
          polySlots128 (sp + 0x10d0#64) .full (PolyVec128 (neonCbd2Poly16 prfBs)) ∗
          ptsToUninit (sp + 0x41f8#64) 8 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x3638#64)
      (Encaps1LoadedCtx pl ∗ regsOwn (p2OuterRegs rb pl sp i) ∗
        ptsToUninit (sp + 0x5c0#64) 0x190 ∗ cbd2CstSlots sp ∗
        ptsTo ((sp + 0x8b0#64) + BitVec.ofNat 64 (128 * i)) dqPrf prfBs ∗
        ptsToUninit (sp + 0x10d0#64) 0x200 ∗ ptsToUninit (sp + 0x41f8#64) 8 ∗ R) post := by
  have hcode := (ctx_ser pl).trans
    (codeAtomLoaded_subslice_noRelocs (idx := 220) (bs := p2Cbd2Bytes) (start := 0x3638)
      (len := 0x5f4) p2Cbd2Bytes_slice (by decide) (by decide) (by decide)
      (by rw [ser_len]; omega) (by decide))
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (dup_ctx_roData hcode)) ?_
  simp only [AtomSep.sepConj_assoc]
  let plC := shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x3638#64)
  have hpc0 : pl.atomAddr encapsulate1SerializedAtom.id + 0x3638#64 =
      plC.atomAddr (subAtom 220 p2Cbd2Bytes).id := rfl
  conv => arg 2; rw [hpc0]
  rw [show ptsToUninit (sp + 0x10d0#64) 0x200 = uninitSlots16 sp 0x10d0 32 from
        ptsToUninit_eq_uninitSlots16 sp 0x10d0 32 (by decide)]
  dsimp only [p2OuterRegs, uninitSlots16]
  fast_r0m_ntt768_to 0x90
  refine forget_zero8_sp sp 0x10d0 ?_; refine forget_zero8_sp sp 0x1150 ?_
  refine forget_zero8_sp sp 0x11d0 ?_; refine forget_zero8_sp sp 0x1250 ?_
  have hsplit128 (off : Nat) :
      ptsToUninit (sp + BitVec.ofNat 64 off) 128 =
        (ptsToUninit (sp + BitVec.ofNat 64 off) 32 ∗
         ptsToUninit (sp + BitVec.ofNat 64 (off + 32)) 32 ∗
         ptsToUninit (sp + BitVec.ofNat 64 (off + 64)) 32 ∗
         ptsToUninit (sp + BitVec.ofNat 64 (off + 96)) 32) := by
    rw [show (128 : Nat) = 32 + 96 from rfl, sp_uninit_split sp off 32 96,
        show (96 : Nat) = 32 + 64 from rfl, sp_uninit_split sp (off + 32) 32 64,
        show ptsToUninit (sp + BitVec.ofNat 64 (off + 64)) 64 =
          (ptsToUninit (sp + BitVec.ofNat 64 (off + 64)) 32 ∗
           ptsToUninit (sp + BitVec.ofNat 64 (off + 96)) 32) from
          sp_uninit_split sp (off + 64) 32 32]
  have h5c0 : ptsToUninit (sp + 0x5c0#64) 0x190 =
      (uninitSlots16 sp 0x5c0 17 ∗ ptsToUninit (sp + 0x6d0#64) 32 ∗
       ptsToUninit (sp + 0x6f0#64) 32 ∗ uninitSlots16 sp 0x710 4) := by
    rw [show (0x190 : Nat) = 272 + 128 from rfl, sp_uninit_split sp 0x5c0 272 128,
        show (272 : Nat) = 16 * 17 from rfl, ptsToUninit_eq_uninitSlots16 sp 0x5c0 17 (by decide),
        show (128 : Nat) = 32 + 96 from rfl, sp_uninit_split sp 0x6d0 32 96,
        show (96 : Nat) = 32 + 64 from rfl, sp_uninit_split sp 0x6f0 32 64,
        show ptsToUninit (sp + 0x710#64) 64 = uninitSlots16 sp 0x710 4 from
          ptsToUninit_eq_uninitSlots16 sp 0x710 4 (by decide)]
  have hprf_sp : ptsTo ((sp + 0x8b0#64) + BitVec.ofNat 64 (128 * i)) dqPrf prfBs =
      (ptsTo ((sp + 0x8b0#64) + BitVec.ofNat 64 (128 * i)) dqPrf (prfBs.take 64) ∗
       ptsTo (((sp + 0x8b0#64) + BitVec.ofNat 64 (128 * i)) + 0x40#64) dqPrf (prfBs.drop 64)) := by
    have htk_len : (prfBs.take 64).length = 64 := by simp [hprf]
    conv => lhs; rw [← List.take_append_drop 64 prfBs,
      ptsTo_append (by simp [hprf]), htk_len]
  rw [hsplit128 0x10d0, hsplit128 0x1150, hsplit128 0x11d0, hsplit128 0x1250,
      h5c0, hprf_sp, cbd2CstSlots_eq_vec sp]
  simp only [Nat.reduceAdd]
  refine bind_regs (by sep_cancel; exact Entails.refl _) fun rb0 hr0 => ?_
  have h0_out : cbd2HalfOutUninit ((sp + 0x10d0#64) + 0#64) =
      (ptsToUninit (sp + 0x10d0#64) 32 ∗ ptsToUninit (sp + 0x10f0#64) 32 ∗
       ptsToUninit (sp + 0x1110#64) 32 ∗ ptsToUninit (sp + 0x1130#64) 32 ∗
       ptsToUninit (sp + 0x1150#64) 32 ∗ ptsToUninit (sp + 0x1170#64) 32 ∗
       ptsToUninit (sp + 0x1190#64) 32 ∗ ptsToUninit (sp + 0x11b0#64) 32) := by
    unfold cbd2HalfOutUninit; simp only [BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add]
  have h1_out : cbd2HalfOutUninit ((sp + 0x10d0#64) + 0x100#64) =
      (ptsToUninit (sp + 0x11d0#64) 32 ∗ ptsToUninit (sp + 0x11f0#64) 32 ∗
       ptsToUninit (sp + 0x1210#64) 32 ∗ ptsToUninit (sp + 0x1230#64) 32 ∗
       ptsToUninit (sp + 0x1250#64) 32 ∗ ptsToUninit (sp + 0x1270#64) 32 ∗
       ptsToUninit (sp + 0x1290#64) 32 ∗ ptsToUninit (sp + 0x12b0#64) 32) := by
    unfold cbd2HalfOutUninit; simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine Reaches.mono_pre (by rw [h0_out]; sep_cancel; exact Entails.refl _)
    (step_cbd2_half rb0 (sp := sp) (x0Val := 0#64)
      (x8Save := (sp + 0x30d0#64) + BitVec.ofNat 64 (512 * i))
      (inPtr := (sp + 0x8b0#64) + BitVec.ofNat 64 (128 * i)) (bs64 := prfBs.take 64)
      hsp_align hsp_bnd (by bv_omega) (by bv_omega)
      (by rw [hr0]) (by rw [hr0]) (by rw [hr0]) (by simp [hr0]) (by rw [hr0]) (by rw [hr0])
      (by simp [hprf]) fun rb1 hr1 => ?_)
  rw [hr1]; fast_r0m_ntt768_sm_to 0x90
  refine Reaches.mono_pre (by rw [h1_out]; sep_cancel; exact Entails.refl _)
    (step_cbd2_half _ (sp := sp) (x0Val := 0x100#64)
      (x8Save := (sp + 0x30d0#64) + BitVec.ofNat 64 (512 * i))
      (inPtr := ((sp + 0x8b0#64) + BitVec.ofNat 64 (128 * i)) + 0x40#64) (bs64 := prfBs.drop 64)
      hsp_align hsp_bnd (by bv_omega) (by bv_omega)
      (by rw [hr0]) (by simp) rfl rfl (by rw [hr0]) (by rw [hr0])
      (by simp [hprf]) fun rb2 hr2 => ?_)
  rw [hr2]; fast_r0m_ntt768_sm_to 0x5f4
  have hpc_end : plC.atomAddr (subAtom 220 p2Cbd2Bytes).id + 0x5f4#64 =
      pl.atomAddr encapsulate1SerializedAtom.id + 0x3c2c#64 := by
    show (pl.atomAddr encapsulate1SerializedAtom.id + 0x3638#64) + 0x5f4#64 = _
    rw [BitVec.add_assoc]; rfl
  rw [hpc_end]
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  refine rw_sep_at h5c0.symm ?_; refine rw_sep_at hprf_sp.symm ?_
  refine rw_sep_at (cbd2CstSlots_eq_vec sp).symm ?_; refine rw_sep_at (cbd2_halves_to_polySlots sp hprf) ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) fun rbC hrC => ?_
  refine Reaches.mono_pre (by sep_cancel) (hcont rbC ?_)
  rw [hrC, hr0]; dsimp only [p2OuterRegs]
  rw [show Add.add (BitVec.ofNat 64 i) 1#64 = BitVec.ofNat 64 (i + 1) by
    change BitVec.ofNat 64 i + 1#64 = _; simp [BitVec.ofNat_add]]

end

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0Mid
