/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd
import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep

/-!
# `sHat` & `eHat` NEON `cbd2` Steppers (`FromSeedCbd`)

Collapsed `AutoCbdEngine` / `hwCbd2PartA` + `Fin 2` `partB` steppers for both `sHat`
(`+0x37f8 .. +0x3dd0`, `step_cbd2S`) and `eHat` (`+0x500c .. +0x55e4`, `step_cbd2E`) in
`generate_keypair_compressed` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbd

open Arm64 (leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp Entails MachineRegs SimdRegs Reaches
  ptsTo ptsToUninit regsOwn subPState
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  generateKeypairAtom cbd2CstSlots vecSlotsFrom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  generateKeypairAtom_len reaches_enter_named_subAtom reaches_exit_named_subAtom poly32Bytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase (
  cbdCstNtt cbd2CstSlots_eq_ntt_dec cbdScratch23Uninit ptsToUninit_eq_cbdScratch23
  cbdPoly32Slots_eq_poly32Bytes reaches_with_vecSlots reaches_restore_vecSlots
  reaches_poly32_to_cbdUninit32 cbdSPartARegs cbdEPartARegs cbd_two_halves_dq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step (ntt768ChunkStepsTac)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (hwCbd2OutVec)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine (
  fin2_cases pass_hNext cbdUninit32 cbdHalfSlots cbdPoly32Slots cbd2CstSlotsDec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16)

/-! ## 0. Fast Slice, Word-Tree, Fast Stepper, Pre-Materialization, & Parameterized Half Helpers -/

private inductive VerifyBsCbd where
  | err
  | ok (bs : List (BitVec 8))

private noncomputable def fastVerifyNoRelCbd :
    AtomSep.ObjLink.CodeWordTree → Nat → List (BitVec 8) → VerifyBsCbd :=
  @AtomSep.ObjLink.CodeWordTree.rec (fun _ => Nat → List (BitVec 8) → VerifyBsCbd)
    (fun span bs => @Bool.rec (fun _ => VerifyBsCbd) .err (.ok bs) (Nat.beq span 0))
    (fun w? span bs =>
      @Bool.rec (fun _ => VerifyBsCbd) .err
        (@List.rec (BitVec 8) (fun _ => VerifyBsCbd) .err
          (fun b0 bs1 _ => @List.rec (BitVec 8) (fun _ => VerifyBsCbd) .err
            (fun b1 bs2 _ => @List.rec (BitVec 8) (fun _ => VerifyBsCbd) .err
              (fun b2 bs3 _ => @List.rec (BitVec 8) (fun _ => VerifyBsCbd) .err
                (fun b3 bs' _ =>
                  @Option.rec (BitVec 32) (fun _ => VerifyBsCbd) .err
                    (fun w =>
                      @Bool.rec (fun _ => VerifyBsCbd) .err (.ok bs')
                        (Nat.beq
                          (Nat.add b0.toFin.val
                            (Nat.mul 256 (Nat.add b1.toFin.val
                              (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
                          w.toFin.val))
                    w?) bs3) bs2) bs1) bs)
        (Nat.beq span 1))
    (fun w span bs =>
      @Bool.rec (fun _ => VerifyBsCbd) .err
        (@List.rec (BitVec 8) (fun _ => VerifyBsCbd) .err
          (fun b0 bs1 _ => @List.rec (BitVec 8) (fun _ => VerifyBsCbd) .err
            (fun b1 bs2 _ => @List.rec (BitVec 8) (fun _ => VerifyBsCbd) .err
              (fun b2 bs3 _ => @List.rec (BitVec 8) (fun _ => VerifyBsCbd) .err
                (fun b3 bs' _ =>
                  @Bool.rec (fun _ => VerifyBsCbd) .err (.ok bs')
                    (Nat.beq
                      (Nat.add b0.toFin.val
                        (Nat.mul 256 (Nat.add b1.toFin.val
                          (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
                      w.toFin.val)) bs3) bs2) bs1) bs)
        (Nat.beq span 1))
    (fun half _ _ ihl ihr span bs =>
      @Bool.rec (fun _ => VerifyBsCbd) .err
        (@VerifyBsCbd.rec (fun _ => VerifyBsCbd) .err (fun bs1 => ihr (Nat.sub span half) bs1) (ihl half bs))
        (Nat.ble half span))

private theorem shift8_or_eq_add_cbd (a b : Nat) (hb : b < 256) :
    a <<< 8 ||| b = a * 256 + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, show a * 256 + b = 2 ^ 8 * a + b by omega,
      Nat.testBit_two_pow_mul_add a (show b < 2 ^ 8 by omega) i]
  by_cases hi : i < 8
  · simp [hi, show ¬(i ≥ 8) by omega]
  · have hb0 : b.testBit i = false := Nat.testBit_lt_two_pow (by
      have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      omega)
    simp [hi, show i ≥ 8 by omega, hb0]

private theorem fastWordEq_cbd (b0 b1 b2 b3 : BitVec 8) (w : BitVec 32) :
    Nat.beq
      (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
      w.toFin.val = ((b3 ++ b2 ++ b1 ++ b0) == w) := by
  have hval : (b3 ++ b2 ++ b1 ++ b0).toNat =
      b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val)) := by
    simp only [BitVec.toNat_append]
    rw [shift8_or_eq_add_cbd _ _ b2.isLt, shift8_or_eq_add_cbd _ _ b1.isLt, shift8_or_eq_add_cbd _ _ b0.isLt]
    change _ = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)); omega
  change Nat.beq _ w.toNat = ((b3 ++ b2 ++ b1 ++ b0) == w)
  have hbeq : ((b3 ++ b2 ++ b1 ++ b0) == w) = Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat := by
    cases h : ((b3 ++ b2 ++ b1 ++ b0) == w)
    · symm; cases hb : Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat
      · rfl
      · have heq := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb); subst heq; simp at h
    · symm; rw [beq_iff_eq] at h; subst h; exact Nat.beq_refl _
  rw [hbeq, hval]; rfl

private theorem fastVerifyNoRelCbd_sound :
    ∀ (t : AtomSep.ObjLink.CodeWordTree) (span off : Nat) (bs bs' : List (BitVec 8)),
      fastVerifyNoRelCbd t span bs = .ok bs' →
      AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.arm64RelocArch t span off bs [] = some (bs', [])
  | .empty, 0, _, _, _, h => by cases h; rfl
  | .empty, _ + 1, _, _, _, h => by cases h
  | .leaf _, 0, _, _, _, h => by cases h
  | .leaf _, _ + 2, _, _, _, h => by cases h
  | .leaf w?, 1, off, bs, bs', h => by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> try (cases h)
    cases w? with
    | none => cases h
    | some w =>
      change @Bool.rec (fun _ => VerifyBsCbd) .err (.ok rest) (Nat.beq _ w.toFin.val) = .ok bs' at h
      rw [fastWordEq_cbd] at h
      cases hq : ((b3 ++ b2 ++ b1 ++ b0) == w) <;> simp [hq] at h
      subst h
      unfold AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.dropRelocsLtFor AtomSep.ObjLink.noRelocAtHeadFor
      simp [hq]
  | .relocLeaf _, 0, _, _, _, h => by cases h
  | .relocLeaf _, _ + 2, _, _, _, h => by cases h
  | .relocLeaf w, 1, _, bs, bs', h => by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> try (cases h)
    change @Bool.rec (fun _ => VerifyBsCbd) .err (.ok rest) (Nat.beq _ w.toFin.val) = .ok bs' at h
    rw [fastWordEq_cbd] at h
    cases hq : ((b3 ++ b2 ++ b1 ++ b0) == w) <;> simp [hq] at h
    subst h
    unfold AtomSep.ObjLink.verifyCodeWordTreeFor
    simp [hq]
  | .branch half l r, span, off, bs, bs', h => by
    change @Bool.rec (fun _ => VerifyBsCbd) .err
      (@VerifyBsCbd.rec (fun _ => VerifyBsCbd) .err (fun bs1 => fastVerifyNoRelCbd r (Nat.sub span half) bs1)
        (fastVerifyNoRelCbd l half bs)) (Nat.ble half span) = .ok bs' at h
    cases hle : Nat.ble half span
    · rw [hle] at h; cases h
    · rw [hle] at h
      have hle' : half ≤ span := Nat.ble_eq.mp hle
      cases hl : fastVerifyNoRelCbd l half bs with
      | err => rw [hl] at h; cases h
      | ok bs1 =>
        rw [hl] at h
        unfold AtomSep.ObjLink.verifyCodeWordTreeFor
        simp only [hle', ↓reduceIte, fastVerifyNoRelCbd_sound l half off bs bs1 hl]
        exact fastVerifyNoRelCbd_sound r (span - half) (off + 4 * half) bs1 bs' h

private theorem fastVerifyNoRelCbdValid_sound
    (tree : AtomSep.ObjLink.CodeWordTree) (atom : AtomSep.ObjLink.CodeAtom) (nWords : Nat)
    (halign : (Nat.max atom.align 4 % 4 == 0) = true)
    (hnorel : atom.relocs = [])
    (h : (@VerifyBsCbd.rec (fun _ => Bool) false (fun _ => true)
           (fastVerifyNoRelCbd tree nWords atom.bytes)) = true) :
    tree.Valid atom nWords = true := by
  unfold AtomSep.ObjLink.CodeWordTree.Valid AtomSep.ObjLink.CodeWordTree.ValidFor
  change ((Nat.max atom.align 4 % 4 == 0 &&
      AtomSep.ObjLink.relocsSortedFromFor AtomSep.ObjLink.arm64RelocArch 0 atom.relocs &&
      (AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.arm64RelocArch tree nWords 0
        atom.bytes atom.relocs).isSome) = true)
  cases hv : fastVerifyNoRelCbd tree nWords atom.bytes with
  | err => rw [hv] at h; cases h
  | ok bs' =>
    rw [hnorel, fastVerifyNoRelCbd_sound tree nWords 0 atom.bytes bs' hv]
    simp_all [AtomSep.ObjLink.relocsSortedFromFor]

local elab "#derive_wtree_norel_cbd" id:ident : command => do
  let atomDeclName ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
  let atomExpr := Lean.mkConst atomDeclName
  let (words, rawWords, tExpr, nWords) ← Lean.Elab.Command.liftCoreM do
    Lean.withoutExporting do
      Lean.Meta.MetaM.run' do
        let some res ← AtomSep.SymExecImpl.computeAtomWordTreeFromAtom? atomExpr (minWords := 1)
          | throwError "failed to compute CodeWordTree for `{atomDeclName}`"
        return res
  let env ← Lean.getEnv
  let curNs ← Lean.getCurrNamespace
  let userDeclName := (Lean.privateToUserName? atomDeclName).getD atomDeclName
  let baseFull := curNs ++ Lean.Name.mkSimple userDeclName.getString!
  let defName := Lean.mkPrivateName env (baseFull.appendAfter "_wtree")
  let okName := Lean.mkPrivateName env (baseFull.appendAfter "_wtree_ok")
  let validCall := Lean.mkApp3 (Lean.mkConst ``AtomSep.ObjLink.CodeWordTree.Valid)
    (Lean.mkConst defName) atomExpr (Lean.mkNatLit nWords)
  let okTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one])
    (Lean.mkConst ``Bool) validCall (Lean.mkConst ``Bool.true)
  let okPrf := Lean.mkAppN (Lean.mkConst ``fastVerifyNoRelCbdValid_sound)
    #[Lean.mkConst defName, atomExpr, Lean.mkNatLit nWords,
      Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true),
      Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one])
        (Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) (Lean.mkConst ``AtomSep.ObjLink.RelocSite))
        (Lean.mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) (Lean.mkConst ``AtomSep.ObjLink.RelocSite)),
      Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)]
  Lean.Elab.Command.liftCoreM do
    Lean.withExporting (isExporting := false) do
      Lean.addDecl (.defnDecl (Lean.mkDefinitionValEx defName []
        (Lean.mkConst ``AtomSep.ObjLink.CodeWordTree) tExpr (.regular 0) .safe [defName]))
      Lean.enableRealizationsForConst defName
      Lean.Meta.MetaM.run' (Lean.Meta.check okTy)
      Lean.addDecl (.thmDecl { name := okName, levelParams := [], type := okTy, value := okPrf })
      Lean.enableRealizationsForConst okName
      AtomSep.registerCodeWordTreeDecl {
        atomName := atomDeclName
        treeDef := defName
        treeOk := okName
        nWords := nWords
        isPublic := false
      }
    AtomSep.atomWordTreeDataCache.modify fun m => m.insert atomDeclName (some (words, tExpr, nWords))
    AtomSep.SymExecImpl.atomRawWordsCache.modify fun m => m.insert atomDeclName (some rawWords)

private theorem cbd_fast_word32_eq {xs : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off xs) = w) :
    AsmCore.word32OfBytesLE xs off = w := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]; exact h

private theorem cbd_fast_len_eq {xs : List (BitVec 8)} {n : Nat}
    (h : AtomSep.Process.fastLenBytes xs = n) :
    xs.length = n := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; exact h

private meta def evalNatCbd? (e : Lean.Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  match ec with
  | .lit (.natVal n) => some n
  | _ =>
    if ec.isAppOfArity ``OfNat.ofNat 3 then
      match (ec.getArg! 1).cleanupAnnotations with
      | .lit (.natVal n) => some n
      | _ => none
    else none

private meta def evalBv32Cbd? (e : Lean.Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``BitVec.ofNat 2 then
    if evalNatCbd? (ec.getArg! 0) == some 32 then evalNatCbd? (ec.getArg! 1) else none
  else if ec.isAppOfArity ``OfNat.ofNat 3 then evalNatCbd? (ec.getArg! 1)
  else none

private meta def rewriteDecodeFastCoreCbd? (e : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  let fn := e.getAppFn
  let some nm := fn.constName? | return none
  if nm.toString.startsWith "LibsignalBinary.Proofs.Crypto.MlKem.SimdEval.decode_" && e.getAppNumArgs ≥ 2 then
    let wLit := (e.getArg! 0).cleanupAnnotations
    let instExpr := e.getArg! 1
    if wLit.isAppOfArity ``BitVec.ofNat 2 then
      if let some nVal := (wLit.getArg! 1).cleanupAnnotations.rawNatLit? then
        let nLit := Lean.mkRawNatLit nVal
        let optNat := Lean.mkApp (Lean.mkConst ``Option [Lean.Level.zero]) (Lean.mkConst ``Nat)
        let someN := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) (Lean.mkConst ``Nat) nLit
        let encCall := Lean.mkApp (Lean.mkConst ``AtomSep.FastDecode.encodeFastNat) instExpr
        if ← Lean.Meta.isDefEq encCall someN then
          let hEnc ← Lean.Meta.mkExpectedTypeHint
            (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) optNat someN) (← Lean.Meta.mkEq encCall someN)
          return some (Lean.mkApp3 (Lean.mkConst ``AtomSep.FastDecode.decode_of_encodeFastNat) instExpr nLit hEnc)
  return none

private meta partial def rewriteFastCbdProof (e : Lean.Expr) :
    Lean.MonadCacheT Lean.ExprStructEq Lean.Expr Lean.MetaM Lean.Expr :=
  Lean.checkCache (⟨e⟩ : Lean.ExprStructEq) fun _ => do
    if let some prf ← rewriteDecodeFastCoreCbd? e then return prf
    if e.isAppOfArity ``of_decide_eq_true 3 then
      let p := (e.getArg! 0).cleanupAnnotations
      if p.isAppOfArity ``LE.le 4 && (p.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
        let a := p.getArg! 2; let b := p.getArg! 3
        if !a.hasLooseBVars && !b.hasLooseBVars then
          return Lean.mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) a b
            (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
    if e.isAppOfArity ``id 2 then
      let ty := (e.getArg! 0).cleanupAnnotations
      if let some (eqTy, lhs, rhs) := ty.eq? then
        let lhsC := lhs.cleanupAnnotations
        if lhsC.isAppOfArity ``Arm64.decode 1 then
          let wArg := lhsC.getArg! 0
          if let some wNat := evalBv32Cbd? wArg then
            let rhsC := rhs.cleanupAnnotations
            if rhsC.isAppOfArity ``Option.some 2 then
              let instExpr := rhsC.getArg! 1
              let nLit := Lean.mkRawNatLit wNat
              let optNat := Lean.mkApp (Lean.mkConst ``Option [Lean.Level.zero]) (Lean.mkConst ``Nat)
              let someN := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) (Lean.mkConst ``Nat) nLit
              let encCall := Lean.mkApp (Lean.mkConst ``AtomSep.FastDecode.encodeFastNat) instExpr
              if ← Lean.Meta.isDefEq encCall someN then
                let hEnc ← Lean.Meta.mkExpectedTypeHint
                  (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) optNat someN) (← Lean.Meta.mkEq encCall someN)
                return Lean.mkApp3 (Lean.mkConst ``AtomSep.FastDecode.decode_of_encodeFastNat) instExpr nLit hEnc
              if let some prf ← LibsignalBinary.Proofs.Crypto.MlKem.SimdStep.mkFastDecodeProofCore?
                  wNat.toUInt32 wArg instExpr then
                return prf
        else if lhsC.isAppOfArity ``AsmCore.word32OfBytesLE 2 then
          let bsExpr := lhsC.getArg! 0; let offExpr := lhsC.getArg! 1
          if !bsExpr.hasLooseBVars && !bsExpr.hasFVar && !offExpr.hasLooseBVars && !rhs.hasLooseBVars &&
             (evalNatCbd? offExpr).isSome then
            let bv32Ty := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 32)
            let hFast ← Lean.Meta.mkExpectedTypeHint
              (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) bv32Ty rhs)
              (← Lean.Meta.mkEq (Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.headWord4)
                (Lean.mkApp2 (Lean.mkConst ``AtomSep.Process.fastDropBytes) offExpr bsExpr)) rhs)
            return Lean.mkAppN (Lean.mkConst ``cbd_fast_word32_eq) #[bsExpr, offExpr, rhs, hFast]
        else if eqTy.cleanupAnnotations.isConstOf ``Nat && lhsC.isAppOfArity ``List.length 2 then
          let elemTy := (lhsC.getArg! 0).cleanupAnnotations
          let bsExpr := lhsC.getArg! 1
          if elemTy.isAppOfArity ``BitVec 1 && evalNatCbd? (elemTy.getArg! 0) == some 8 &&
             !bsExpr.hasLooseBVars && !bsExpr.hasFVar && !rhs.hasLooseBVars then
            if let some nVal := evalNatCbd? rhs then
              if nVal > 16 then
                let hFast ← Lean.Meta.mkExpectedTypeHint
                  (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) rhs)
                  (← Lean.Meta.mkEq (Lean.mkApp (Lean.mkConst ``AtomSep.Process.fastLenBytes) bsExpr) rhs)
                return Lean.mkAppN (Lean.mkConst ``cbd_fast_len_eq) #[bsExpr, rhs, hFast]
        else if eqTy.cleanupAnnotations.isConstOf ``AtomSep.MachineRegs then
          if !lhs.hasLooseBVars && !rhs.hasLooseBVars then
            if let some prf ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.mkFastWriteRbEq? lhs rhs then
              return prf
    match e with
    | .app f a => return e.updateApp! (← rewriteFastCbdProof f) (← rewriteFastCbdProof a)
    | .lam _ t b _ => return e.updateLambdaE! t (← rewriteFastCbdProof b)
    | .letE _ t v b _ => return e.updateLetE! t (← rewriteFastCbdProof v) (← rewriteFastCbdProof b)
    | .mdata _ b => return e.updateMData! (← rewriteFastCbdProof b)
    | _ => return e

private inductive FastBytePhaseCbd where
  | s0
  | s1 (b0 : Nat)
  | s2 (b0 b1 : Nat)
  | s3 (b0 b1 b2 : Nat)

private noncomputable def fastNttLookupCbd : Ntt768SimdMoves.WordTree → Nat → Nat :=
  @Ntt768SimdMoves.WordTree.rec (fun _ => Nat → Nat)
    (fun w _ => w.toFin.val)
    (fun _ _ ihE ihO idx =>
      @Bool.rec (fun _ => Nat)
        (ihO (Nat.div idx 2))
        (ihE (Nat.div idx 2))
        (Nat.beq (Nat.mod idx 2) 0))

private theorem fastNttLookupCbd_eq : ∀ (t : Ntt768SimdMoves.WordTree) (idx : Nat),
    fastNttLookupCbd t idx = (t.lookup idx).toFin.val
  | .leaf _, _ => rfl
  | .node even odd, idx => by
    change @Bool.rec (fun _ => Nat) (fastNttLookupCbd odd (Nat.div idx 2)) (fastNttLookupCbd even (Nat.div idx 2))
      (Nat.beq (Nat.mod idx 2) 0) = _
    dsimp only [Ntt768SimdMoves.WordTree.lookup]
    cases h : Nat.beq (Nat.mod idx 2) 0
    · have h' : (idx % 2 == 0) = false := h
      rw [h']; exact fastNttLookupCbd_eq odd (idx / 2)
    · have h' : (idx % 2 == 0) = true := h
      rw [h']; exact fastNttLookupCbd_eq even (idx / 2)

private noncomputable def fastCheckNttWTreeCbd (t : Ntt768SimdMoves.WordTree) :
    List (BitVec 8) → FastBytePhaseCbd → Nat → Bool :=
  @List.rec (BitVec 8) (fun _ => FastBytePhaseCbd → Nat → Bool)
    (fun _ _ => true)
    (fun b _ ih phase base =>
      @FastBytePhaseCbd.rec (fun _ => Bool)
        (ih (.s1 b.toFin.val) base)
        (fun b0 => ih (.s2 b0 b.toFin.val) base)
        (fun b0 b1 => ih (.s3 b0 b1 b.toFin.val) base)
        (fun b0 b1 b2 =>
          @Bool.rec (fun _ => Bool)
            false
            (ih .s0 (Nat.succ base))
            (Nat.beq
              (Nat.add b0 (Nat.mul 256 (Nat.add b1 (Nat.mul 256 (Nat.add b2 (Nat.mul 256 b.toFin.val))))))
              (fastNttLookupCbd t base)))
        phase)

private theorem fastCheckNttWTreeCbd_eq (t : Ntt768SimdMoves.WordTree) : ∀ (bs : List (BitVec 8)) (base : Nat),
    fastCheckNttWTreeCbd t bs .s0 base = Ntt768SimdMoves.checkWordTree bs base t
  | b0 :: b1 :: b2 :: b3 :: rest, base => by
    change @Bool.rec (fun _ => Bool) false (fastCheckNttWTreeCbd t rest .s0 (Nat.succ base))
      (Nat.beq
        (Nat.add b0.toFin.val
          (Nat.mul 256 (Nat.add b1.toFin.val
            (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
        (fastNttLookupCbd t base)) = _
    dsimp only [Ntt768SimdMoves.checkWordTree]
    rw [fastNttLookupCbd_eq, fastWordEq_cbd]
    cases ((b3 ++ b2 ++ b1 ++ b0) == t.lookup base)
    · rfl
    · simp only [Bool.true_and]; exact fastCheckNttWTreeCbd_eq t rest (base + 1)
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => rfl

private theorem fastCheckNttWTreeCbd_sound {t : Ntt768SimdMoves.WordTree} {bs : List (BitVec 8)}
    (h : fastCheckNttWTreeCbd t bs .s0 0 = true) :
    Ntt768SimdMoves.checkWordTree bs 0 t = true := by
  rw [← fastCheckNttWTreeCbd_eq]; exact h

private meta partial def buildNttWTreeExprCbd (words : Array Lean.Expr) : Lean.Expr :=
  if _ : words.size ≤ 1 then
    let w := if h0 : 0 < words.size then words[0] else
      Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit 0)
    Lean.mkApp (Lean.mkConst ``Ntt768SimdMoves.WordTree.leaf) w
  else Id.run do
    let mut evens : Array Lean.Expr := #[]
    let mut odds : Array Lean.Expr := #[]
    for i in [0 : words.size] do
      if i % 2 == 0 then evens := evens.push words[i]!
      else odds := odds.push words[i]!
    return Lean.mkApp2 (Lean.mkConst ``Ntt768SimdMoves.WordTree.node)
      (buildNttWTreeExprCbd evens) (buildNttWTreeExprCbd odds)

private meta partial def extractWordsFromNttTreeCbd (t : Lean.Expr) : Array Lean.Expr :=
  let tc := t.cleanupAnnotations
  if tc.isAppOfArity ``Ntt768SimdMoves.WordTree.leaf 1 then #[tc.getArg! 0]
  else if tc.isAppOfArity ``Ntt768SimdMoves.WordTree.node 2 then
    let ev := extractWordsFromNttTreeCbd (tc.getArg! 0)
    let od := extractWordsFromNttTreeCbd (tc.getArg! 1)
    Id.run do
      let mut res : Array Lean.Expr := Array.mkEmpty (ev.size + od.size)
      for i in [0 : ev.size] do
        res := res.push ev[i]!
        if i < od.size then res := res.push od[i]!
      return res
  else #[]

local elab "#derive_ntt_cached_cbd" id:ident : command => do
  let atomDeclName ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
  let atomExpr := Lean.mkConst atomDeclName
  let bytesExpr := Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr
  let (n, treeE) ← Lean.Elab.Command.liftCoreM do
    Lean.withoutExporting do
      Lean.Meta.MetaM.run' do
        let mut cur ← Lean.Meta.whnf bytesExpr
        let mut byteVals : Array Nat := #[]
        while cur.isAppOfArity ``List.cons 3 do
          let some b ← AtomSep.SymExecImpl.evalClosedBitVecNat? 8 (cur.getArg! 1)
            | throwError "derive_ntt_cached_cbd: non-literal byte"
          byteVals := byteVals.push b.toNat
          cur ← Lean.Meta.whnf (cur.getArg! 2)
        let n := byteVals.size
        let nWords := n / 4
        let mut wLits : Array Lean.Expr := Array.mkEmpty nWords
        for k in [0 : nWords] do
          let wNat := byteVals[4 * k]! ||| (byteVals[4 * k + 1]! <<< 8) |||
            (byteVals[4 * k + 2]! <<< 16) ||| (byteVals[4 * k + 3]! <<< 24)
          wLits := wLits.push (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit wNat))
        return (n, buildNttWTreeExprCbd wLits)
  let env ← Lean.getEnv
  let curNs ← Lean.getCurrNamespace
  let userDeclName := (Lean.privateToUserName? atomDeclName).getD atomDeclName
  let baseFull := curNs ++ Lean.Name.mkSimple userDeclName.getString!
  let tNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree")
  let cNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree_ok")
  let lNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_len_symm")
  let aNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_align")
  Lean.Elab.Command.liftCoreM do
    Lean.withExporting (isExporting := false) do
      Lean.addDecl (.defnDecl (Lean.mkDefinitionValEx tNm []
        (Lean.mkConst ``Ntt768SimdMoves.WordTree) treeE (.regular 0) .safe [tNm]))
      Lean.enableRealizationsForConst tNm
      let tConst := Lean.mkConst tNm
      let chkTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Bool)
        (Lean.mkApp3 (Lean.mkConst ``Ntt768SimdMoves.checkWordTree) bytesExpr (Lean.mkNatLit 0) tConst)
        (Lean.mkConst ``Bool.true)
      let chkPrf := Lean.mkAppN (Lean.mkConst ``fastCheckNttWTreeCbd_sound)
        #[tConst, bytesExpr, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)]
      Lean.addDecl (.thmDecl { name := cNm, levelParams := [], type := chkTy, value := chkPrf })
      Lean.enableRealizationsForConst cNm
      let lenExpr := Lean.mkApp2 (Lean.mkConst ``List.length [Lean.Level.zero])
        (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 8)) bytesExpr
      let lenSymmTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n) lenExpr
      let hLenFwd := Lean.mkAppN (Lean.mkConst ``cbd_fast_len_eq)
        #[bytesExpr, Lean.mkNatLit n, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n)]
      let lenSymmPrf := Lean.mkAppN (Lean.mkConst ``Eq.symm [Lean.Level.one])
        #[Lean.mkConst ``Nat, lenExpr, Lean.mkNatLit n, hLenFwd]
      Lean.addDecl (.thmDecl { name := lNm, levelParams := [], type := lenSymmTy, value := lenSymmPrf })
      Lean.enableRealizationsForConst lNm
      let alignTy ← Lean.Meta.MetaM.run' do
        Lean.Meta.mkEq
          (← Lean.Meta.mkAppM ``HMod.hMod #[
            ← Lean.Meta.mkAppM ``Nat.max #[Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.align) atomExpr, Lean.mkNatLit 4],
            Lean.mkNatLit 4])
          (Lean.mkNatLit 0)
      let alignPrf := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit 0)
      Lean.addDecl (.thmDecl { name := aNm, levelParams := [], type := alignTy, value := alignPrf })
      Lean.enableRealizationsForConst aNm

private meta partial def findCodeAtomNamesCbd (e : Lean.Expr) (acc : Array Lean.Name) : Array Lean.Name :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    findCodeAtomNamesCbd (ec.getArg! 1) (findCodeAtomNamesCbd (ec.getArg! 0) acc)
  else if ec.isAppOfArity ``AtomSep.ObjLink.CodeAtomLoaded 2 then
    match (ec.getArg! 0).cleanupAnnotations.constName? with
    | some nm => acc.push nm
    | none => acc
  else acc

private meta def findCachedNttFactsCbd? (mvarId : Lean.MVarId) :
    Lean.MetaM (Option LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.CachedAtomFacts) :=
  mvarId.withContext do
    let goalTy := (← Lean.instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let env ← Lean.getEnv
    let curNs ← Lean.getCurrNamespace
    for atomDeclName in findCodeAtomNamesCbd (goalTy.getArg! 2) #[] do
      let userDeclName := (Lean.privateToUserName? atomDeclName).getD atomDeclName
      let baseFull := curNs ++ Lean.Name.mkSimple userDeclName.getString!
      let tNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree")
      let cNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree_ok")
      let lNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_len_symm")
      let aNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_align")
      if let some (.defnInfo ti) := env.find? tNm then
        if env.contains cNm && env.contains lNm && env.contains aNm then
          let atomExpr := Lean.mkConst atomDeclName
          let bytesExpr := Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr
          let wordLits := extractWordsFromNttTreeCbd ti.value
          return some {
            atomExpr := atomExpr
            bytesExpr := bytesExpr
            atomLen := wordLits.size * 4
            hAtomLenSymm := Lean.mkConst lNm
            hAlignAtom := Lean.mkConst aNm
            wordTree? := some (Lean.mkConst tNm, Lean.mkConst cNm, wordLits)
          }
    return none

private meta def atStopOffCbd (goal : Lean.MVarId) (stopOff : Nat) : Lean.MetaM Bool :=
  goal.withContext do
    let gTy := (← Lean.instantiateMVars (← goal.getType)).cleanupAnnotations
    if gTy.isAppOfArity ``AtomSep.Reaches 4 then
      if let some (_, _, curOff, _) ← AtomSep.SymExecImpl.parseAtomPc? (gTy.getArg! 1) then
        return curOff == stopOff
    return false

private meta def regToExprCbd : Arm64.Reg → Lean.Expr
  | .gpr r => Lean.mkApp (Lean.mkConst ``Arm64.Reg.gpr) (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 5) (Lean.mkNatLit r.toNat))
  | .sp => Lean.mkConst ``Arm64.Reg.sp
  | .xzr => Lean.mkConst ``Arm64.Reg.xzr

private meta def instrToExprCbd? (inst : Arm64.Instr) : Option Lean.Expr :=
  let bE := fun (b : Bool) => if b then Lean.mkConst ``Bool.true else Lean.mkConst ``Bool.false
  let bv := fun (w n : Nat) => Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit w) (Lean.mkNatLit n)
  let am := fun (base : Arm64.Reg) (imm : BitVec 64) => Lean.mkApp2 (Lean.mkConst ``Arm64.AddrMode.Offset) (regToExprCbd base) (bv 64 imm.toNat)
  let qSz := Lean.mkConst ``Arm64.SimdMemSize.Q128
  match inst with
  | .simdThreeSame q u sz rm op rn rd =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdThreeSame) #[bE q, bE u, bv 2 sz.toNat, bv 5 rm.toNat, bv 5 op.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .simdImmShift q u immh immb opc rn rd =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdImmShift) #[bE q, bE u, bv 4 immh.toNat, bv 3 immb.toNat, bv 5 opc.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .simdInsDup q op imm5 imm4 rn rd =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdInsDup) #[bE q, bE op, bv 5 imm5.toNat, bv 4 imm4.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .ldrSimd .Q128 vt (.Offset base imm) => some (Lean.mkApp3 (Lean.mkConst ``Arm64.Instr.ldrSimd) qSz (bv 5 vt.toNat) (am base imm))
  | .strSimd .Q128 vt (.Offset base imm) => some (Lean.mkApp3 (Lean.mkConst ``Arm64.Instr.strSimd) qSz (bv 5 vt.toNat) (am base imm))
  | .ldpSimd .Q128 vt1 vt2 (.Offset base imm) => some (Lean.mkApp4 (Lean.mkConst ``Arm64.Instr.ldpSimd) qSz (bv 5 vt1.toNat) (bv 5 vt2.toNat) (am base imm))
  | .stpSimd .Q128 vt1 vt2 (.Offset base imm) => some (Lean.mkApp4 (Lean.mkConst ``Arm64.Instr.stpSimd) qSz (bv 5 vt1.toNat) (bv 5 vt2.toNat) (am base imm))
  | .moveWide .W32 .MOVZ rd imm16 hw =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.moveWide) #[Lean.mkConst ``Arm64.RegWidth.W32, Lean.mkConst ``Arm64.MoveWideOp.MOVZ, regToExprCbd rd, bv 16 imm16.toNat, Lean.mkNatLit hw])
  | .logicalShift .W64 .ORR rd rn rm .LSL amt =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.logicalShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.LogicalOp.ORR, regToExprCbd rd, regToExprCbd rn, regToExprCbd rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | .addSubImm .W64 .ADD rd rn imm12 sh =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprCbd rd, regToExprCbd rn, bv 12 imm12.toNat, bE sh])
  | .addSubImm .W64 .SUBS .xzr rn imm12 sh =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.SUBS, Lean.mkConst ``Arm64.Reg.xzr, regToExprCbd rn, bv 12 imm12.toNat, bE sh])
  | .addSubShift .W64 .ADD rd rn rm .LSL amt =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprCbd rd, regToExprCbd rn, regToExprCbd rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | _ => none

private meta def buildCachedFastNttCbd? (mvarId : Lean.MVarId) :
    Lean.MetaM (Option LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step.FastNttAtomFacts) :=
  mvarId.withContext do
    let some base ← findCachedNttFactsCbd? mvarId | return none
    let some (treeE, hChk, wordLits) := base.wordTree? | return none
    let mut decoded : Array (Option (Arm64.Instr × Lean.Expr × Lean.Expr)) := Array.mkEmpty wordLits.size
    for wLit in wordLits do
      let some wBv ← AtomSep.SymExecImpl.evalClosedBitVecNat? 32 wLit | return none
      match Arm64.decode wBv >>= fun i => (instrToExprCbd? i).map (i, ·) with
      | some (inst, instExpr) =>
        let hDec ← match ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.mkFastDecodeProof wBv.toNat.toUInt32 wLit instExpr with
          | some h => Pure.pure h
          | none =>
            let optInstr := Lean.mkApp (Lean.mkConst ``Option [Lean.Level.zero]) (Lean.mkConst ``Arm64.Instr)
            let someInst := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) (Lean.mkConst ``Arm64.Instr) instExpr
            Lean.Meta.mkExpectedTypeHint (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) optInstr someInst)
              (← Lean.Meta.mkEq (Lean.mkApp (Lean.mkConst ``Arm64.decode) wLit) someInst)
        decoded := decoded.push (some (inst, instExpr, hDec))
      | none => decoded := decoded.push none
    return some ⟨base, treeE, hChk, wordLits, decoded⟩

local syntax (name := cbdFastNttTac) "fast_cbd_to " num : tactic

@[local tactic cbdFastNttTac]
private meta def elabCbdFastNtt : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_cbd_to $stopStx:num) => Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let stopOff := stopStx.getNat
    let gOut ← AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
      let mut curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace g (etaBareFVar := false)
      let initBaseExpr ← curGoal.withContext do
        let goalTy := (← Lean.instantiateMVars (← curGoal.getType)).cleanupAnnotations
        let some (initPl, initAtomId, _, _) ← AtomSep.SymExecImpl.parseAtomPc? (goalTy.getArg! 1)
          | throwError "fast_cbd_to: bad PC"
        Pure.pure (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) initPl initAtomId)
      let dCache ← IO.mkRef ({} : Lean.ExprMap Lean.Expr)
      let some c ← buildCachedFastNttCbd? curGoal
        | throwError "fast_cbd_to: missing cached NTT facts"
      let bv64Ty := AtomSep.SymExecImpl.bv64Type
      let (gPk0, pkInit) ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.packBalGoalRest? curGoal
      curGoal := gPk0
      let mut isPacked := pkInit
      for _ in [0 : 64] do
        if (← atStopOffCbd curGoal stopOff) then break
        let (nextGoal, stepsDone, reachedStop, nowPacked) ← curGoal.withContext do
          let goalTy := (← Lean.instantiateMVars (← curGoal.getType)).cleanupAnnotations
          let (onExit, pc0, P0, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
          let (mPcNext, mPNext) := (← Lean.Meta.mkFreshExprMVar bv64Ty, ← Lean.Meta.mkFreshExprMVar (Lean.mkConst ``AtomSep.SepProp))
          let midPost := Lean.Expr.lam `pc' bv64Ty (Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj)
            (Lean.mkApp (Lean.mkConst ``AtomSep.pure) (Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) bv64Ty (.bvar 0) mPcNext)) mPNext) .default
          let rawChunkTy := Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) onExit pc0 P0 midPost
          let mChunk ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar rawChunkTy
          let mut subGoal := mChunk.mvarId!; let mut steps := 0; let mut hit := false; let mut pk := isPacked
          while steps < 48 do
            if (← atStopOffCbd subGoal stopOff) then hit := true; break
            let mut steppedFast := false
            if pk then
              let sv ← Lean.saveState
              try
                subGoal ← LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper.stepDirectFast dCache subGoal c
                steppedFast := true
              catch _ => Lean.restoreState sv
            else
              let sv ← Lean.saveState
              try
                let (gRe, didRe) ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.packBalGoalRest? subGoal
                if didRe then
                  subGoal ← LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper.stepDirectFast dCache gRe c
                  pk := true; steppedFast := true
                else
                  Lean.restoreState sv
              catch _ => Lean.restoreState sv
            if !steppedFast then
              if pk then
                subGoal ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.unpackBalGoalRest? subGoal
                pk := false
              subGoal ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.stepSingleNtt768Instr subGoal (some c.base)
            steps := steps + 1
          if (← atStopOffCbd subGoal stopOff) then hit := true
          let (pcEnd, PEnd) ← subGoal.withContext do
            let endTy := (← Lean.instantiateMVars (← subGoal.getType)).cleanupAnnotations
            let (pcE, pE) := (endTy.getArg! 1, endTy.getArg! 2)
            unless (← Lean.Meta.isDefEq mPcNext pcE) && (← Lean.Meta.isDefEq mPNext pE) do
              throwError "fast_cbd_to: chunk unify failed"
            subGoal.assign (Lean.mkApp3 (Lean.mkConst ``AtomSep.Reaches.refl) onExit pcE pE)
            Pure.pure (← Lean.instantiateMVars pcE, ← Lean.instantiateMVars pE)
          let chunkPrf ← (rewriteFastCbdProof (← Lean.instantiateMVars mChunk)).run
          let chunkTy ← Lean.instantiateMVars rawChunkTy
          let mNext ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) onExit pcEnd PEnd post)
          let cutBody := Lean.mkAppN (Lean.mkConst ``AtomSep.Reaches.cut_at) #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
          curGoal.assign (Lean.mkApp (Lean.Expr.lam `_hChunk chunkTy cutBody .default) chunkPrf)
          Pure.pure (mNext.mvarId!, steps, hit, pk)
        curGoal := nextGoal; isPacked := nowPacked
        if reachedStop || stepsDone == 0 then break
      if isPacked then
        curGoal ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.unpackBalGoalRest? curGoal
      curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace curGoal (etaBareFVar := false)
      curGoal ← curGoal.withContext do
        let gTy := (← Lean.instantiateMVars (← curGoal.getType)).cleanupAnnotations
        let targetPc ← Lean.Meta.mkAppM ``HAdd.hAdd #[initBaseExpr, AtomSep.SymExecImpl.mkBv64OfNat stopOff]
        let newTy := Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) (gTy.getArg! 0) targetPc (gTy.getArg! 2) (gTy.getArg! 3)
        curGoal.replaceTargetDefEq newTy
      Pure.pure curGoal
    Lean.Elab.Tactic.replaceMainGoal [gOut]
  | _ => Lean.Elab.throwUnsupportedSyntax

private noncomputable def checkSlicesCbd (xs : List (BitVec 8)) (pos : Nat) :
    List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (off, sub) :: rest =>
    if off < pos then false
    else
      let xs' := AtomSep.Process.fastDropBytes (off - pos) xs
      match AtomSep.Process.fastMatchBytes sub xs' with
      | none => false
      | some rem => checkSlicesCbd rem (off + AtomSep.Process.fastLenBytes sub) rest

private theorem checkSlicesCbd_sound :
    ∀ (specs : List (Nat × List (BitVec 8))) (full xs : List (BitVec 8)) (pos : Nat),
      xs = full.drop pos →
      checkSlicesCbd xs pos specs = true →
      ∀ p ∈ specs, p.2 = (full.drop p.1).take p.2.length
  | [], _, _, _, _, _, _, hmem => by cases hmem
  | (off, sub) :: rest, full, xs, pos, hxs, hchk, p, hmem => by
    unfold checkSlicesCbd at hchk
    by_cases hlt : off < pos
    · simp [hlt] at hchk
    · simp only [hlt, ↓reduceIte] at hchk
      cases hm : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes (off - pos) xs) with
      | none => rw [hm] at hchk; cases hchk
      | some rem =>
        rw [hm] at hchk
        have hdrop : full.drop off = sub ++ rem := by
          have h1 := AtomSep.Process.fastMatchBytes_sound sub hm
          rw [AtomSep.Process.fastDropBytes_eq_drop, hxs, List.drop_drop] at h1
          have hadd : pos + (off - pos) = off := by omega
          rw [hadd] at h1
          exact h1
        have hrem : rem = full.drop (off + AtomSep.Process.fastLenBytes sub) := by
          rw [AtomSep.Process.fastLenBytes_eq_length, ← List.drop_drop, hdrop, List.drop_left]
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · rw [hdrop, List.take_left]
        · exact checkSlicesCbd_sound rest full rem (off + AtomSep.Process.fastLenBytes sub) hrem hchk p hmem'

private theorem reaches_uninit16_to_vec {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ v : BitVec 128, Reaches onExit pc (ptsTo addr .full (leBytes128 v) ∗ P) post) :
    Reaches onExit pc (ptsToUninit addr 16 ∗ P) post :=
  AtomSep.Reaches.materialize_uninit addr 16 fun bs hbs => by
    have hle : leBytes128 (word128OfBytesLE bs 0) = bs := by
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
          List.take_of_length_le (Nat.le_of_eq hbs)]
    simpa only [hle] using h (word128OfBytesLE bs 0)

private def uninit16N (sp : BitVec 64) (off : Nat) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 => ptsToUninit (sp + BitVec.ofNat 64 off) 16 ∗ uninit16N sp (off + 16) n

private def vec16N (sp : BitVec 64) (off : Nat) (f : Nat → BitVec 128) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 => ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 (f 0)) ∗
             vec16N sp (off + 16) (fun k => f (k + 1)) n

private theorem reaches_uninit16N_to_vec16N {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {off n : Nat} {P : SepProp} {post : BitVec 64 → SepProp}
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

private theorem cbdUninit32_eq_uninit16N (sp : BitVec 64) (off : Nat) :
    cbdUninit32 sp off = uninit16N sp off 32 := by
  dsimp only [cbdUninit32, uninit16N]
  simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]

private theorem reaches_cbdScratch23_to_vecs {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {off : Nat} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ (f1 f2 : Nat → BitVec 128),
      Reaches onExit pc
        (vec16N sp off f1 18 ∗
          ptsToUninit (sp + BitVec.ofNat 64 (off + 0x120)) 32 ∗
          vec16N sp (off + 0x140) f2 3 ∗ P) post) :
    Reaches onExit pc (cbdScratch23Uninit sp off ∗ P) post := by
  have heq : cbdScratch23Uninit sp off =
      (uninit16N sp off 18 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 0x120)) 32 ∗
        uninit16N sp (off + 0x140) 3) := by
    dsimp only [cbdScratch23Uninit, uninit16N]
    simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]
    apply Entails.antisymm <;> sep_perm
  rw [heq]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_uninit16N_to_vec16N (off := off) (n := 18) fun f1 =>
      Reaches.mono_pre (by sep_frame; exact Entails.refl _)
        (reaches_uninit16N_to_vec16N (off := off + 0x140) (n := 3) fun f2 =>
          Reaches.mono_pre (by sep_perm) (h f1 f2)))

private def cbdHalfPairsUninit (dst : BitVec 64) : SepProp :=
  ptsToUninit dst 32 ∗ ptsToUninit (dst + 0x20#64) 32 ∗ ptsToUninit (dst + 0x40#64) 32 ∗ ptsToUninit (dst + 0x60#64) 32 ∗
  ptsToUninit (dst + 0x80#64) 32 ∗ ptsToUninit (dst + 0xa0#64) 32 ∗ ptsToUninit (dst + 0xc0#64) 32 ∗ ptsToUninit (dst + 0xe0#64) 32

private def cbdHalfPairsPts (dst : BitVec 64) (f : Fin 16 → BitVec 128) : SepProp :=
  ptsTo dst .full (leBytes128 (f ⟨0, by decide⟩) ++ leBytes128 (f ⟨1, by decide⟩)) ∗ ptsTo (dst + 0x20#64) .full (leBytes128 (f ⟨2, by decide⟩) ++ leBytes128 (f ⟨3, by decide⟩)) ∗
  ptsTo (dst + 0x40#64) .full (leBytes128 (f ⟨4, by decide⟩) ++ leBytes128 (f ⟨5, by decide⟩)) ∗ ptsTo (dst + 0x60#64) .full (leBytes128 (f ⟨6, by decide⟩) ++ leBytes128 (f ⟨7, by decide⟩)) ∗
  ptsTo (dst + 0x80#64) .full (leBytes128 (f ⟨8, by decide⟩) ++ leBytes128 (f ⟨9, by decide⟩)) ∗ ptsTo (dst + 0xa0#64) .full (leBytes128 (f ⟨10, by decide⟩) ++ leBytes128 (f ⟨11, by decide⟩)) ∗
  ptsTo (dst + 0xc0#64) .full (leBytes128 (f ⟨12, by decide⟩) ++ leBytes128 (f ⟨13, by decide⟩)) ∗ ptsTo (dst + 0xe0#64) .full (leBytes128 (f ⟨14, by decide⟩) ++ leBytes128 (f ⟨15, by decide⟩))

private theorem ptsTo_pair16_eq (base : BitVec 64) (u v : BitVec 128) :
    ptsTo base .full (leBytes128 u ++ leBytes128 v) =
      (ptsTo base .full (leBytes128 u) ∗ ptsTo (base + 0x10#64) .full (leBytes128 v)) := by
  rw [AtomSep.ptsTo_append (by simp), AtomSep.length_leBytes128]

private theorem cbdHalfPairsPts_eq_cbdHalfSlots (sp : BitVec 64) (off : Nat) (f : Fin 16 → BitVec 128) :
    cbdHalfPairsPts (sp + BitVec.ofNat 64 off) f = cbdHalfSlots sp off f := by
  dsimp only [cbdHalfPairsPts, cbdHalfSlots]
  simp only [ptsTo_pair16_eq, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero, AtomSep.sepConj_assoc]

private theorem bupd_ptsTo32_cons {addr : BitVec 64} {u v : BitVec 128} {P Q : SepProp}
    (h : P ⊢ |==> Q) :
    (ptsTo addr .full (leBytes128 u ++ leBytes128 v) ∗ P) ⊢ |==> (ptsToUninit addr 32 ∗ Q) := by
  have h1 : ptsTo addr .full (leBytes128 u ++ leBytes128 v) ⊢ |==> ptsToUninit addr 32 := by
    simpa [List.length_append, AtomSep.length_leBytes128] using
      AtomSep.ptsTo_uninit_of_full addr (leBytes128 u ++ leBytes128 v)
  exact AtomSep.Entails.trans (AtomSep.sepConj_mono h1 h) (AtomSep.bupd_sepConj _ _)

private theorem cbdHalfSlots_to_pairsUninit (sp : BitVec 64) (off : Nat) (f : Fin 16 → BitVec 128) :
    cbdHalfSlots sp off f ⊢ |==> cbdHalfPairsUninit (sp + BitVec.ofNat 64 off) := by
  rw [← cbdHalfPairsPts_eq_cbdHalfSlots sp off f]
  dsimp only [cbdHalfPairsPts, cbdHalfPairsUninit]
  repeat refine bupd_ptsTo32_cons ?_
  simpa [List.length_append, AtomSep.length_leBytes128] using
    AtomSep.ptsTo_uninit_of_full ((sp + BitVec.ofNat 64 off) + 0xe0#64)
      (leBytes128 (f ⟨14, by decide⟩) ++ leBytes128 (f ⟨15, by decide⟩))

/-! ## 1. `sHat` & `eHat` Sub-Atoms & Single-Pass Slice Check -/

private def subCbd2SBytes : List (BitVec 8) :=
  slice_atom_bytes%
    rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
    0x37f8 0x5d8

private def subCbd2EBytes : List (BitVec 8) :=
  slice_atom_bytes%
    rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
    0x500c 0x5d8

def subCbd2S : CodeAtom := subAtom 99201 subCbd2SBytes
def subCbd2E : CodeAtom := subAtom 99202 subCbd2EBytes
#derive_wtree_norel_cbd subCbd2S
#derive_wtree_norel_cbd subCbd2E
set_option maxRecDepth 8192 in
#derive_ntt_cached_cbd subCbd2S
set_option maxRecDepth 8192 in
#derive_ntt_cached_cbd subCbd2E

private theorem cbd_all_slices :
    ∀ p ∈ [(0x37f8, subCbd2SBytes), (0x500c, subCbd2EBytes)],
      p.2 = (generateKeypairAtom.bytes.drop p.1).take p.2.length :=
  checkSlicesCbd_sound _ generateKeypairAtom.bytes generateKeypairAtom.bytes 0 (List.drop_zero.symm) rfl

private theorem subCbd2S_slice : subCbd2S.bytes = (generateKeypairAtom.bytes.drop 0x37f8).take 0x5d8 := by
  have hlen : subCbd2SBytes.length = 0x5d8 := by rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
  change subCbd2SBytes = _
  rw [← hlen]
  exact cbd_all_slices (0x37f8, subCbd2SBytes) (by simp)

private theorem subCbd2E_slice : subCbd2E.bytes = (generateKeypairAtom.bytes.drop 0x500c).take 0x5d8 := by
  have hlen : subCbd2EBytes.length = 0x5d8 := by rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
  change subCbd2EBytes = _
  rw [← hlen]
  exact cbd_all_slices (0x500c, subCbd2EBytes) (by simp)

private theorem step_cbd2S_partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr oldX8 : BitVec 64} {dq : Dfrac} {bs64 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x7550#64) (hr9 : rb0.x9 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbS : MachineRegs,
      Reaches onExit (plSub.atomAddr subCbd2S.id + 0x01b4#64)
        (CodeAtomLoaded subCbd2S plSub ∗
          regsOwn (cbdSPartARegs rb0 rbS (sp + 0x720#64) (curPtr + 0x40#64) bs64) ∗
          cbd2CstSlotsDec sp 0x770 ∗ ptsTo curPtr dq bs64 ∗
          ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R) post) :
    Reaches onExit (plSub.atomAddr subCbd2S.id + 0x0090#64)
      (CodeAtomLoaded subCbd2S plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x770 ∗
        ptsTo curPtr dq bs64 ∗ ptsTo (sp + 0x7508#64) .full (leBytes64 oldX8) ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x29 := sp + 0x7550#64, x9 := curPtr } := by
    cases rb0; simp_all
  rw [hrb]; dsimp only [cbd2CstSlotsDec, Nat.reduceAdd]
  fast_cbd_to 0x01b4
  bupd_match_state [cbd2CstSlotsDec] (fun rbS =>
    CodeAtomLoaded subCbd2S plSub ∗
      regsOwn (cbdSPartARegs rb0 rbS (sp + 0x720#64) (curPtr + 0x40#64) bs64) ∗
      cbd2CstSlotsDec sp 0x770 ∗ ptsTo curPtr dq bs64 ∗
      ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R)
  rotate_right 1
  · exact hNext _
  · unfold cbdSPartARegs; rw [hrsp, hr29]; rfl
  all_goals rfl

set_option maxHeartbeats 800000 in
set_option maxRecDepth 500000 in
private theorem step_cbd2S_partB_core {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp dstPtr x3In nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8))
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x7550#64)
    (hr19 : rb0.x19 = dstPtr) (hr3 : rb0.x3 = x3In)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr subCbd2S.id + 0x05d4#64)
        (CodeAtomLoaded subCbd2S plSub ∗
          regsOwn { rb0 with
            x3 := x3In + 0x100#64, x5 := dstPtr + x3In, x9 := nextPtr,
            pstate := subPState (x3In + 0x100#64) 0x200#64, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
          cbdHalfPairsPts (dstPtr + x3In) (hwCbd2OutVec bs64) ∗
          ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R) post) :
    Reaches onExit (plSub.atomAddr subCbd2S.id + 0x01b4#64)
      (CodeAtomLoaded subCbd2S plSub ∗
        regsOwn (cbdSPartARegs rb0 rbSA (sp + 0x720#64) nextPtr bs64) ∗
        cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
        cbdHalfPairsUninit (dstPtr + x3In) ∗
        ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x29 := sp + 0x7550#64, x19 := dstPtr, x3 := x3In } := by
    cases rb0; simp_all
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_cbdScratch23_to_vecs (sp := sp) (off := 0x600) fun f1 f2 => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded subCbd2S plSub ∗ regsOwn (cbdSPartARegs rb0 rbSA (sp + 0x720#64) nextPtr bs64) ∗
      cbd2CstSlotsDec sp 0x770 ∗ vec16N sp 0x600 f1 18 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x600 + 0x120)) 32 ∗
      vec16N sp (0x600 + 0x140) f2 3 ∗
      cbdHalfPairsUninit (dstPtr + x3In) ∗
      ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R) ?_
  unfold cbdSPartARegs; rw [hrb]
  dsimp only [cbd2CstSlotsDec, vec16N, cbdHalfPairsUninit, AtomSep.sepConj_emp,
    Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  fast_cbd_to 0x05d4
  bupd_match_state [cbd2CstSlotsDec, cbdScratch23Uninit, cbdHalfPairsPts] (fun rbSB =>
    CodeAtomLoaded subCbd2S plSub ∗
      regsOwn { rb0 with
        x3 := x3In + 0x100#64, x5 := dstPtr + x3In, x9 := nextPtr,
        pstate := subPState (x3In + 0x100#64) 0x200#64, simd := rbSB.simd } ∗
      cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
      cbdHalfPairsPts (dstPtr + x3In) (hwCbd2OutVec bs64) ∗
      ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

private theorem step_cbd2S_partB {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (initH : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x7550#64)
    (hr19 : rb0.x19 = sp + 0x4410#64) (hr3 : rb0.x3 = BitVec.ofNat 64 (0x100 * half.val))
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr subCbd2S.id + if half.val = 0 then 0x0090#64 else 0x05d8#64)
        (CodeAtomLoaded subCbd2S plSub ∗
          regsOwn { rb0 with
            x3 := BitVec.ofNat 64 (0x100 * (half.val + 1)),
            x5 := sp + BitVec.ofNat 64 (0x4410 + 0x100 * half.val), x9 := nextPtr,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
          cbdHalfSlots sp (0x4410 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R) post) :
    Reaches onExit (plSub.atomAddr subCbd2S.id + 0x01b4#64)
      (CodeAtomLoaded subCbd2S plSub ∗
        regsOwn (cbdSPartARegs rb0 rbSA (sp + 0x720#64) nextPtr bs64) ∗
        cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
        cbdHalfSlots sp (0x4410 + 0x100 * half.val) initH ∗
        ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R) post := by
  have hdst : (sp + 0x4410#64) + BitVec.ofNat 64 (0x100 * half.val) =
      sp + BitVec.ofNat 64 (0x4410 + 0x100 * half.val) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine AtomSep.Reaches.bupd_in_pre (by sep_frame; exact Entails.refl _)
    (cbdHalfSlots_to_pairsUninit sp (0x4410 + 0x100 * half.val) initH) ?_
  rw [← hdst]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_cbd2S_partB_core rb0 rbSA bs64 hsp hrsp hr29 hr19 hr3 fun rbSB => ?_)
  rw [hdst, cbdHalfPairsPts_eq_cbdHalfSlots sp (0x4410 + 0x100 * half.val) (hwCbd2OutVec bs64)]
  rcases fin2_cases half with hHalf | hHalf <;> subst hHalf
  all_goals
    dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd,
      BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at hNext ⊢
    sym_branch hbr
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; sep_perm

private theorem step_cbd2S_half {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp curPtr oldX8 : BitVec 64} {dq : Dfrac} {bs64 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (initH : Fin 16 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x7550#64) (hr19 : rb0.x19 = sp + 0x4410#64)
    (hr3 : rb0.x3 = BitVec.ofNat 64 (0x100 * half.val)) (hr9 : rb0.x9 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr subCbd2S.id + if half.val = 0 then 0x0090#64 else 0x05d8#64)
        (CodeAtomLoaded subCbd2S plSub ∗
          regsOwn { rb0 with
            x3 := BitVec.ofNat 64 (0x100 * (half.val + 1)),
            x5 := sp + BitVec.ofNat 64 (0x4410 + 0x100 * half.val), x9 := curPtr + 0x40#64,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
          cbdHalfSlots sp (0x4410 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsTo curPtr dq bs64 ∗ ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R) post) :
    Reaches onExit (plSub.atomAddr subCbd2S.id + 0x0090#64)
      (CodeAtomLoaded subCbd2S plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
        cbdHalfSlots sp (0x4410 + 0x100 * half.val) initH ∗
        ptsTo curPtr dq bs64 ∗ ptsTo (sp + 0x7508#64) .full (leBytes64 oldX8) ∗ R) post := by
  refine Reaches.mono_pre (by sep_perm)
    (step_cbd2S_partA (dq := dq) (oldX8 := oldX8)
      (R := cbdScratch23Uninit sp 0x600 ∗ cbdHalfSlots sp (0x4410 + 0x100 * half.val) initH ∗ R)
      rb0 hsp hrsp hr29 hr9 hbs64 fun rbSA =>
      Reaches.mono_pre (by sep_perm)
        (step_cbd2S_partB half (nextPtr := curPtr + 0x40#64) (R := ptsTo curPtr dq bs64 ∗ R)
          rb0 rbSA bs64 initH hsp hrsp hr29 hr19 hr3 fun rbSB =>
          Reaches.mono_pre (by sep_perm) (hNext rbSB)))

section SubCombineS
attribute [local irreducible]
  cbd2CstSlotsDec cbdScratch23Uninit cbdHalfSlots cbdPoly32Slots cbdUninit32
  hwCbd2OutVec neonCbd2Poly16 PolyVec128

private theorem step_cbd2S_zero {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp) (hr4 : rb0.x4 = inPtr)
    (hNext : ∀ rbH : MachineRegs,
      Reaches onExit (plSub.atomAddr subCbd2S.id + 0x0090#64)
        (CodeAtomLoaded subCbd2S plSub ∗
          regsOwn { rb0 with x2 := rb0.x1 + 1#64, x3 := 0#64, x9 := inPtr, simd := rbH.simd } ∗
          cbdHalfSlots sp 0x4410 (fun _ => 0#128) ∗
          cbdHalfSlots sp (0x4410 + 0x100) (fun _ => 0#128) ∗ R) post) :
    Reaches onExit (plSub.atomAddr subCbd2S.id)
      (CodeAtomLoaded subCbd2S plSub ∗ regsOwn rb0 ∗ cbdUninit32 sp 0x4410 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x4 := inPtr } := by cases rb0; simp_all
  rw [cbdUninit32_eq_uninit16N]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16N_to_vec16N fun f => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded subCbd2S plSub ∗ regsOwn rb0 ∗ vec16N sp 0x4410 f 32 ∗ R) ?_
  rw [hrb]
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  fast_cbd_to 0x0090
  bupd_match_state [cbdHalfSlots] (fun rbH =>
    CodeAtomLoaded subCbd2S plSub ∗
      regsOwn { rb0 with x2 := rb0.x1 + 1#64, x3 := 0#64, x9 := inPtr, simd := rbH.simd } ∗
      cbdHalfSlots sp 0x4410 (fun _ => 0#128) ∗
      cbdHalfSlots sp (0x4410 + 0x100) (fun _ => 0#128) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

/-- Complete `sHat` `cbd2` (`+0x37f8 .. +0x3dd0`): zeroes `sp + 0x4410 .. 0x4610` and runs both
`64`-byte half-iterations to produce `poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))`. -/
theorem step_cbd2S {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp prfPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} (hbs : bs.length = 128)
    {s23 zInit : Fin 32 → BitVec 128} {old7508 : BitVec 64}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp) (hrb_x29 : rb.x29 = sp + 0x7550#64)
    (hrb_x19 : rb.x19 = sp + 0x4410#64) (hrb_x4 : rb.x4 = prfPtr)
    (hcont : ∀ (simdOut : SimdRegs) (s23' : Fin 32 → BitVec 128),
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x3dd0#64)
        (CodeAtomLoaded generateKeypairAtom pl ∗
         regsOwn { rb with x2 := rb.x1 + 1#64, x3 := 0x200#64, x5 := sp + 0x4510#64,
                           x9 := prfPtr + 128#64, pstate := subPState 0x200#64 0x200#64,
                           simd := simdOut } ∗
         cbd2CstSlots sp ∗ ptsTo prfPtr dq bs ∗ vecSlotsFrom sp .full s23' 0x600 0 23 ∗
         ptsTo (sp + 0x7508#64) .full (leBytes64 rb.x8) ∗
         ptsTo (sp + 0x4410#64) .full (poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))) ∗
         Frame) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x37f8#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗
       cbd2CstSlots sp ∗ ptsTo prfPtr dq bs ∗ vecSlotsFrom sp .full s23 0x600 0 23 ∗
       ptsTo (sp + 0x7508#64) .full (leBytes64 old7508) ∗
       ptsTo (sp + 0x4410#64) .full (poly32Bytes zInit) ∗ Frame) post := by
  have ht64 : (bs.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (bs.drop 64).length = 64 := by rw [List.length_drop]; omega
  have hp80 : (prfPtr + 0x40#64) + 0x40#64 = prfPtr + 128#64 := by rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_restore_vecSlots (sp := sp) (f := s23) 0x600 0 23 (by decide) ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_poly32_to_cbdUninit32 (sp := sp) 0x4410 (by decide) (z := zInit) ?_)
  rw [cbd2CstSlots_eq_ntt_dec sp, show (16 * 23 : Nat) = 0x170 from rfl,
      ptsToUninit_eq_cbdScratch23 sp 0x600]
  refine Reaches.mono_pre (by sep_perm)
    (reaches_enter_named_subAtom (rb := rb) (len := 0x5d8)
      (P := cbdCstNtt sp ∗ cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
        cbdUninit32 sp 0x4410 ∗ ptsTo prfPtr dq bs ∗
        ptsTo (sp + 0x7508#64) .full (leBytes64 old7508) ∗ Frame)
      subCbd2S rfl generateKeypairAtom_len subCbd2S_slice fun pl' hlink => ?_)
  rw [BitVec.add_zero]
  refine Reaches.mono_pre (by sep_perm)
    (cbd_two_halves_dq (Cst := cbd2CstSlotsDec sp 0x770) (Scratch := cbdScratch23Uninit sp 0x600)
      (ExtraIn := ptsTo (sp + 0x7508#64) .full (leBytes64 old7508))
      (ExtraOut := ptsTo (sp + 0x7508#64) .full (leBytes64 rb.x8))
      (inPtr := prfPtr) (dq := dq)
      (R := CodeAtomLoaded generateKeypairAtom pl ∗ cbdCstNtt sp ∗ Frame)
      (mkInit := fun rbH => { rb with x2 := rb.x1 + 1#64, x3 := 0#64, x9 := prfPtr, simd := rbH.simd })
      (mkH0 := fun rb0' => { rb with
        x2 := rb.x1 + 1#64, x3 := 0x100#64, x5 := sp + 0x4410#64, x9 := prfPtr + 0x40#64,
        pstate := subPState 0x100#64 0x200#64, simd := rb0'.simd })
      (mkH1 := fun rb1' => { rb with
        x2 := rb.x1 + 1#64, x3 := 0x200#64, x5 := sp + 0x4510#64, x9 := prfPtr + 128#64,
        pstate := subPState 0x200#64 0x200#64, simd := rb1'.simd })
      hbs
      (fun R'' h => step_cbd2S_zero rb hsp16 hrb_sp hrb_x4 h)
      (fun rbH R'' h => Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_perm)
        (step_cbd2S_half ⟨0, by decide⟩ (curPtr := prfPtr) (dq := dq) (oldX8 := old7508) (R := R'')
          ({ rb with x2 := rb.x1 + 1#64, x3 := 0#64, x9 := prfPtr, simd := rbH.simd })
          (fun _ => 0#128) hsp16 hrb_sp hrb_x29 hrb_x19 rfl rfl ht64
          fun r => Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_perm) (h r)))
      (fun rb0' R'' h => Reaches.mono_pre (by dsimp only [Nat.reduceMul, Nat.reduceAdd]; sep_perm)
        (step_cbd2S_half ⟨1, by decide⟩ (curPtr := prfPtr + 0x40#64) (dq := dq) (oldX8 := rb.x8) (R := R'')
          ({ rb with x2 := rb.x1 + 1#64, x3 := 0x100#64, x5 := sp + 0x4410#64,
                     x9 := prfPtr + 0x40#64, pstate := subPState 0x100#64 0x200#64, simd := rb0'.simd })
          (fun _ => 0#128) hsp16 hrb_sp hrb_x29 hrb_x19 rfl rfl hd64
          fun r => Reaches.mono_pre (by dsimp only [Nat.reduceMul, Nat.reduceAdd]; rw [hp80]; sep_perm) (h r)))
      fun rb1' => ?_)
  refine reaches_exit_named_subAtom subCbd2S rfl hlink (endOff := 0x3dd0) (by decide)
    (P' := cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
      cbdPoly32Slots sp 0x4410 (PolyVec128 (neonCbd2Poly16 bs)) ∗
      ptsTo prfPtr dq bs ∗ ptsTo (sp + 0x7508#64) .full (leBytes64 rb.x8) ∗ cbdCstNtt sp ∗ Frame) ?_
  rw [← ptsToUninit_eq_cbdScratch23 sp 0x600, cbdPoly32Slots_eq_poly32Bytes sp 0x4410]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_with_vecSlots (sp := sp) 0x600 23 (by decide) (by decide) fun s23' => ?_)
  refine Reaches.mono_pre ?_ (hcont rb1'.simd s23')
  rw [cbd2CstSlots_eq_ntt_dec sp]; sep_perm

end SubCombineS

/-! ## 2. `eHat` NEON `cbd2` (`+0x500c .. +0x55e4`, Sub-Atom `99202`) -/

private theorem step_cbd2E_partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr oldX8 : BitVec 64} {dq : Dfrac} {bs64 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x7550#64) (hr9 : rb0.x9 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbS : MachineRegs,
      Reaches onExit (plSub.atomAddr subCbd2E.id + 0x01b4#64)
        (CodeAtomLoaded subCbd2E plSub ∗
          regsOwn (cbdEPartARegs rb0 rbS (sp + 0x720#64) (curPtr + 0x40#64) bs64) ∗
          cbd2CstSlotsDec sp 0x770 ∗ ptsTo curPtr dq bs64 ∗
          ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R) post) :
    Reaches onExit (plSub.atomAddr subCbd2E.id + 0x0090#64)
      (CodeAtomLoaded subCbd2E plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x770 ∗
        ptsTo curPtr dq bs64 ∗ ptsTo (sp + 0x7508#64) .full (leBytes64 oldX8) ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x29 := sp + 0x7550#64, x9 := curPtr } := by
    cases rb0; simp_all
  rw [hrb]; dsimp only [cbd2CstSlotsDec, Nat.reduceAdd]
  fast_cbd_to 0x01b4
  bupd_match_state [cbd2CstSlotsDec] (fun rbS =>
    CodeAtomLoaded subCbd2E plSub ∗
      regsOwn (cbdEPartARegs rb0 rbS (sp + 0x720#64) (curPtr + 0x40#64) bs64) ∗
      cbd2CstSlotsDec sp 0x770 ∗ ptsTo curPtr dq bs64 ∗
      ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R)
  rotate_right 1
  · exact hNext _
  · unfold cbdEPartARegs; rw [hrsp, hr29]; rfl
  all_goals rfl

set_option maxHeartbeats 800000 in
set_option maxRecDepth 500000 in
private theorem step_cbd2E_partB_core {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp dstPtr x18In nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8))
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x7550#64)
    (hr20 : rb0.x20 = dstPtr) (hr18 : rb0.x18 = x18In)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr subCbd2E.id + 0x05d4#64)
        (CodeAtomLoaded subCbd2E plSub ∗
          regsOwn { rb0 with
            x18 := x18In + 0x100#64, x2 := dstPtr + x18In, x9 := nextPtr,
            pstate := subPState (x18In + 0x100#64) 0x200#64, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
          cbdHalfPairsPts (dstPtr + x18In) (hwCbd2OutVec bs64) ∗
          ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R) post) :
    Reaches onExit (plSub.atomAddr subCbd2E.id + 0x01b4#64)
      (CodeAtomLoaded subCbd2E plSub ∗
        regsOwn (cbdEPartARegs rb0 rbSA (sp + 0x720#64) nextPtr bs64) ∗
        cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
        cbdHalfPairsUninit (dstPtr + x18In) ∗
        ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x29 := sp + 0x7550#64, x20 := dstPtr, x18 := x18In } := by
    cases rb0; simp_all
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_cbdScratch23_to_vecs (sp := sp) (off := 0x600) fun f1 f2 => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded subCbd2E plSub ∗ regsOwn (cbdEPartARegs rb0 rbSA (sp + 0x720#64) nextPtr bs64) ∗
      cbd2CstSlotsDec sp 0x770 ∗ vec16N sp 0x600 f1 18 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x600 + 0x120)) 32 ∗
      vec16N sp (0x600 + 0x140) f2 3 ∗
      cbdHalfPairsUninit (dstPtr + x18In) ∗
      ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R) ?_
  unfold cbdEPartARegs; rw [hrb]
  dsimp only [cbd2CstSlotsDec, vec16N, cbdHalfPairsUninit, AtomSep.sepConj_emp,
    Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  fast_cbd_to 0x05d4
  bupd_match_state [cbd2CstSlotsDec, cbdScratch23Uninit, cbdHalfPairsPts] (fun rbSB =>
    CodeAtomLoaded subCbd2E plSub ∗
      regsOwn { rb0 with
        x18 := x18In + 0x100#64, x2 := dstPtr + x18In, x9 := nextPtr,
        pstate := subPState (x18In + 0x100#64) 0x200#64, simd := rbSB.simd } ∗
      cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
      cbdHalfPairsPts (dstPtr + x18In) (hwCbd2OutVec bs64) ∗
      ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

private theorem step_cbd2E_partB {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (initH : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x7550#64)
    (hr20 : rb0.x20 = sp + 0x2730#64) (hr18 : rb0.x18 = BitVec.ofNat 64 (0x100 * half.val))
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr subCbd2E.id + if half.val = 0 then 0x0090#64 else 0x05d8#64)
        (CodeAtomLoaded subCbd2E plSub ∗
          regsOwn { rb0 with
            x18 := BitVec.ofNat 64 (0x100 * (half.val + 1)),
            x2 := sp + BitVec.ofNat 64 (0x2730 + 0x100 * half.val), x9 := nextPtr,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
          cbdHalfSlots sp (0x2730 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R) post) :
    Reaches onExit (plSub.atomAddr subCbd2E.id + 0x01b4#64)
      (CodeAtomLoaded subCbd2E plSub ∗
        regsOwn (cbdEPartARegs rb0 rbSA (sp + 0x720#64) nextPtr bs64) ∗
        cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
        cbdHalfSlots sp (0x2730 + 0x100 * half.val) initH ∗
        ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R) post := by
  have hdst : (sp + 0x2730#64) + BitVec.ofNat 64 (0x100 * half.val) =
      sp + BitVec.ofNat 64 (0x2730 + 0x100 * half.val) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine AtomSep.Reaches.bupd_in_pre (by sep_frame; exact Entails.refl _)
    (cbdHalfSlots_to_pairsUninit sp (0x2730 + 0x100 * half.val) initH) ?_
  rw [← hdst]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_cbd2E_partB_core rb0 rbSA bs64 hsp hrsp hr29 hr20 hr18 fun rbSB => ?_)
  rw [hdst, cbdHalfPairsPts_eq_cbdHalfSlots sp (0x2730 + 0x100 * half.val) (hwCbd2OutVec bs64)]
  rcases fin2_cases half with hHalf | hHalf <;> subst hHalf
  all_goals
    dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd,
      BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at hNext ⊢
    sym_branch hbr
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; sep_perm

private theorem step_cbd2E_half {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp curPtr oldX8 : BitVec 64} {dq : Dfrac} {bs64 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (initH : Fin 16 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x7550#64) (hr20 : rb0.x20 = sp + 0x2730#64)
    (hr18 : rb0.x18 = BitVec.ofNat 64 (0x100 * half.val)) (hr9 : rb0.x9 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr subCbd2E.id + if half.val = 0 then 0x0090#64 else 0x05d8#64)
        (CodeAtomLoaded subCbd2E plSub ∗
          regsOwn { rb0 with
            x18 := BitVec.ofNat 64 (0x100 * (half.val + 1)),
            x2 := sp + BitVec.ofNat 64 (0x2730 + 0x100 * half.val), x9 := curPtr + 0x40#64,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
          cbdHalfSlots sp (0x2730 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsTo curPtr dq bs64 ∗ ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R) post) :
    Reaches onExit (plSub.atomAddr subCbd2E.id + 0x0090#64)
      (CodeAtomLoaded subCbd2E plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
        cbdHalfSlots sp (0x2730 + 0x100 * half.val) initH ∗
        ptsTo curPtr dq bs64 ∗ ptsTo (sp + 0x7508#64) .full (leBytes64 oldX8) ∗ R) post := by
  refine Reaches.mono_pre (by sep_perm)
    (step_cbd2E_partA (dq := dq) (oldX8 := oldX8)
      (R := cbdScratch23Uninit sp 0x600 ∗ cbdHalfSlots sp (0x2730 + 0x100 * half.val) initH ∗ R)
      rb0 hsp hrsp hr29 hr9 hbs64 fun rbSA =>
      Reaches.mono_pre (by sep_perm)
        (step_cbd2E_partB half (nextPtr := curPtr + 0x40#64) (R := ptsTo curPtr dq bs64 ∗ R)
          rb0 rbSA bs64 initH hsp hrsp hr29 hr20 hr18 fun rbSB =>
          Reaches.mono_pre (by sep_perm) (hNext rbSB)))

section SubCombineE
attribute [local irreducible]
  cbd2CstSlotsDec cbdScratch23Uninit cbdHalfSlots cbdPoly32Slots cbdUninit32
  hwCbd2OutVec neonCbd2Poly16 PolyVec128

private theorem step_cbd2E_zero {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp) (hr1 : rb0.x1 = inPtr)
    (hNext : ∀ rbH : MachineRegs,
      Reaches onExit (plSub.atomAddr subCbd2E.id + 0x0090#64)
        (CodeAtomLoaded subCbd2E plSub ∗
          regsOwn { rb0 with x0 := rb0.x17 + 1#64, x18 := 0#64, x9 := inPtr, simd := rbH.simd } ∗
          cbdHalfSlots sp 0x2730 (fun _ => 0#128) ∗
          cbdHalfSlots sp (0x2730 + 0x100) (fun _ => 0#128) ∗ R) post) :
    Reaches onExit (plSub.atomAddr subCbd2E.id)
      (CodeAtomLoaded subCbd2E plSub ∗ regsOwn rb0 ∗ cbdUninit32 sp 0x2730 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x1 := inPtr } := by cases rb0; simp_all
  rw [cbdUninit32_eq_uninit16N]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16N_to_vec16N fun f => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded subCbd2E plSub ∗ regsOwn rb0 ∗ vec16N sp 0x2730 f 32 ∗ R) ?_
  rw [hrb]
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  fast_cbd_to 0x0090
  bupd_match_state [cbdHalfSlots] (fun rbH =>
    CodeAtomLoaded subCbd2E plSub ∗
      regsOwn { rb0 with x0 := rb0.x17 + 1#64, x18 := 0#64, x9 := inPtr, simd := rbH.simd } ∗
      cbdHalfSlots sp 0x2730 (fun _ => 0#128) ∗
      cbdHalfSlots sp (0x2730 + 0x100) (fun _ => 0#128) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

/-- Complete `eHat` `cbd2` (`+0x500c .. +0x55e4`): zeroes `sp + 0x2730 .. 0x2930` and runs both
`64`-byte half-iterations to produce `poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))`. -/
theorem step_cbd2E {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp prfPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} (hbs : bs.length = 128)
    {s23 zInit : Fin 32 → BitVec 128} {old7508 : BitVec 64}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp) (hrb_x29 : rb.x29 = sp + 0x7550#64)
    (hrb_x20 : rb.x20 = sp + 0x2730#64) (hrb_x1 : rb.x1 = prfPtr)
    (hcont : ∀ (simdOut : SimdRegs) (s23' : Fin 32 → BitVec 128),
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x55e4#64)
        (CodeAtomLoaded generateKeypairAtom pl ∗
         regsOwn { rb with x0 := rb.x17 + 1#64, x18 := 0x200#64, x2 := sp + 0x2830#64,
                           x9 := prfPtr + 128#64, pstate := subPState 0x200#64 0x200#64,
                           simd := simdOut } ∗
         cbd2CstSlots sp ∗ ptsTo prfPtr dq bs ∗ vecSlotsFrom sp .full s23' 0x600 0 23 ∗
         ptsTo (sp + 0x7508#64) .full (leBytes64 rb.x8) ∗
         ptsTo (sp + 0x2730#64) .full (poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))) ∗
         Frame) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x500c#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗
       cbd2CstSlots sp ∗ ptsTo prfPtr dq bs ∗ vecSlotsFrom sp .full s23 0x600 0 23 ∗
       ptsTo (sp + 0x7508#64) .full (leBytes64 old7508) ∗
       ptsTo (sp + 0x2730#64) .full (poly32Bytes zInit) ∗ Frame) post := by
  have ht64 : (bs.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (bs.drop 64).length = 64 := by rw [List.length_drop]; omega
  have hp80 : (prfPtr + 0x40#64) + 0x40#64 = prfPtr + 128#64 := by rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_restore_vecSlots (sp := sp) (f := s23) 0x600 0 23 (by decide) ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_poly32_to_cbdUninit32 (sp := sp) 0x2730 (by decide) (z := zInit) ?_)
  rw [cbd2CstSlots_eq_ntt_dec sp, show (16 * 23 : Nat) = 0x170 from rfl,
      ptsToUninit_eq_cbdScratch23 sp 0x600]
  refine Reaches.mono_pre (by sep_perm)
    (reaches_enter_named_subAtom (rb := rb) (len := 0x5d8)
      (P := cbdCstNtt sp ∗ cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
        cbdUninit32 sp 0x2730 ∗ ptsTo prfPtr dq bs ∗
        ptsTo (sp + 0x7508#64) .full (leBytes64 old7508) ∗ Frame)
      subCbd2E rfl generateKeypairAtom_len subCbd2E_slice fun pl' hlink => ?_)
  rw [BitVec.add_zero]
  refine Reaches.mono_pre (by sep_perm)
    (cbd_two_halves_dq (Cst := cbd2CstSlotsDec sp 0x770) (Scratch := cbdScratch23Uninit sp 0x600)
      (ExtraIn := ptsTo (sp + 0x7508#64) .full (leBytes64 old7508))
      (ExtraOut := ptsTo (sp + 0x7508#64) .full (leBytes64 rb.x8))
      (inPtr := prfPtr) (dq := dq)
      (R := CodeAtomLoaded generateKeypairAtom pl ∗ cbdCstNtt sp ∗ Frame)
      (mkInit := fun rbH => { rb with x0 := rb.x17 + 1#64, x18 := 0#64, x9 := prfPtr, simd := rbH.simd })
      (mkH0 := fun rb0' => { rb with
        x0 := rb.x17 + 1#64, x18 := 0x100#64, x2 := sp + 0x2730#64, x9 := prfPtr + 0x40#64,
        pstate := subPState 0x100#64 0x200#64, simd := rb0'.simd })
      (mkH1 := fun rb1' => { rb with
        x0 := rb.x17 + 1#64, x18 := 0x200#64, x2 := sp + 0x2830#64, x9 := prfPtr + 128#64,
        pstate := subPState 0x200#64 0x200#64, simd := rb1'.simd })
      hbs
      (fun R'' h => step_cbd2E_zero rb hsp16 hrb_sp hrb_x1 h)
      (fun rbH R'' h => Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_perm)
        (step_cbd2E_half ⟨0, by decide⟩ (curPtr := prfPtr) (dq := dq) (oldX8 := old7508) (R := R'')
          ({ rb with x0 := rb.x17 + 1#64, x18 := 0#64, x9 := prfPtr, simd := rbH.simd })
          (fun _ => 0#128) hsp16 hrb_sp hrb_x29 hrb_x20 rfl rfl ht64
          fun r => Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_perm) (h r)))
      (fun rb0' R'' h => Reaches.mono_pre (by dsimp only [Nat.reduceMul, Nat.reduceAdd]; sep_perm)
        (step_cbd2E_half ⟨1, by decide⟩ (curPtr := prfPtr + 0x40#64) (dq := dq) (oldX8 := rb.x8) (R := R'')
          ({ rb with x0 := rb.x17 + 1#64, x18 := 0x100#64, x2 := sp + 0x2730#64,
                     x9 := prfPtr + 0x40#64, pstate := subPState 0x100#64 0x200#64, simd := rb0'.simd })
          (fun _ => 0#128) hsp16 hrb_sp hrb_x29 hrb_x20 rfl rfl hd64
          fun r => Reaches.mono_pre (by dsimp only [Nat.reduceMul, Nat.reduceAdd]; rw [hp80]; sep_perm) (h r)))
      fun rb1' => ?_)
  refine reaches_exit_named_subAtom subCbd2E rfl hlink (endOff := 0x55e4) (by decide)
    (P' := cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
      cbdPoly32Slots sp 0x2730 (PolyVec128 (neonCbd2Poly16 bs)) ∗
      ptsTo prfPtr dq bs ∗ ptsTo (sp + 0x7508#64) .full (leBytes64 rb.x8) ∗ cbdCstNtt sp ∗ Frame) ?_
  rw [← ptsToUninit_eq_cbdScratch23 sp 0x600, cbdPoly32Slots_eq_poly32Bytes sp 0x2730]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_with_vecSlots (sp := sp) 0x600 23 (by decide) (by decide) fun s23' => ?_)
  refine Reaches.mono_pre ?_ (hcont rb1'.simd s23')
  rw [cbd2CstSlots_eq_ntt_dec sp]; sep_perm

end SubCombineE

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbd
